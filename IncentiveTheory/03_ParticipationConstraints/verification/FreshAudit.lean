import IncentivesRentExtraction.OutputChoice
import IncentivesRentExtraction.TwoTypeProgram
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Compactness.Compact
import IncentivesRentExtraction.BasicModel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import IncentivesRentExtraction.RiskAverseAgent
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import IncentivesRentExtraction.ContinuumOptimal
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Output choice with ordering constraints and kinked objectives

Laffont and Martimort, Chapter 3. The reduced programs of the chapter are separable in outputs, with
one of two complications: an ordering constraint between two outputs (bunching, Sections 3.2, 3.3)
or a kink, produced by a participation or liability constraint that starts to bind (Sections 3.4,
3.6). Both are solved here without calculus of variations.

* `conc_*`: the facts on `output S c` of `IncentivesRentExtraction.OutputChoice` for a gross surplus
  `S` that need not be increasing (`ConcaveFn S S'`).
* `StrictMax J q`: `q` is the only maximiser of `J` over `q ≥ 0`.
* `orderedMax`, `ordered_max`: maximising `a (S x - c x) + b (S y - d y)` over `x ≥ y ≥ 0`. If
  `c ≤ d` the two outputs are chosen separately, otherwise they are equal and chosen for the average
  cost.
* `kink_low`, `kink_mid`, `kink_high`: maximising `S x - c x - k max(T, x)`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

variable {S S' : ℝ → ℝ}

/-- `output S c` maximises `S(q) - c q` when `S'` falls below `c` somewhere. -/
theorem conc_spec (h : ConcaveFn S S') {c : ℝ} (hb : ∃ b, 0 < b ∧ S' b < c) :
    OutputMax (fun x => S x - c * x) (output S c) := by
  have hex := (h.sub_linear c).exists_max (hb.imp fun _ hx => ⟨hx.1, sub_neg.2 hx.2⟩)
  rw [output, dite_eq_left hex]
  exact hex.choose_spec

/-- A maximiser of `S(q) - c q` equals `output S c`. -/
theorem conc_eq (h : ConcaveFn S S') {c q : ℝ} (hq : OutputMax (fun x => S x - c * x) q) :
    output S c = q := by
  have hex : ∃ q, OutputMax (fun x => S x - c * x) q := ⟨q, hq⟩
  refine (h.sub_linear c).max_unique ?_ hq
  rw [output, dite_eq_left hex]
  exact hex.choose_spec

/-- A positive output maximises `S(q) - c q` iff `S'(q) = c`. -/
theorem conc_iff_foc (h : ConcaveFn S S') {c q : ℝ} (hq : 0 < q) :
    OutputMax (fun x => S x - c * x) q ↔ S' q = c :=
  ((h.sub_linear c).max_iff_foc hq).trans sub_eq_zero

/-- A positive solution of `S'(q) = c` equals `output S c`. -/
theorem conc_eq_of_foc (h : ConcaveFn S S') {c q : ℝ} (hq : 0 < q) (hd : S' q = c) :
    output S c = q := conc_eq h ((conc_iff_foc h hq).2 hd)

/-- The output is positive iff `S'` exceeds the marginal cost somewhere. -/
theorem conc_pos_iff (h : ConcaveFn S S') {c q : ℝ} (hq : OutputMax (fun x => S x - c * x) q) :
    0 < q ↔ ∃ a, 0 < a ∧ c < S' a :=
  ((h.sub_linear c).max_pos_iff hq).trans
    (exists_congr fun _ => and_congr_right fun _ => sub_pos)

/-- Outputs weakly decrease with the marginal cost. -/
theorem conc_anti (h : ConcaveFn S S') {c d q x : ℝ} (hcd : c ≤ d)
    (hq : OutputMax (fun x => S x - c * x) q) (hx : OutputMax (fun x => S x - d * x) x) :
    x ≤ q := by
  rcases hcd.lt_or_eq with hlt | rfl
  · have h1 := hq.2 x hx.1
    have h2 := hx.2 q hq.1
    simp only at h1 h2
    by_contra hc
    nlinarith [not_le.1 hc]
  · exact ((h.sub_linear c).max_unique hx hq).le

/-- A positive output strictly decreases with the marginal cost. -/
theorem conc_strictAnti (h : ConcaveFn S S') {c d q x : ℝ} (hcd : c < d)
    (hq : OutputMax (fun x => S x - c * x) q) (hx : OutputMax (fun x => S x - d * x) x)
    (hq0 : 0 < q) : x < q := by
  refine lt_of_le_of_ne (conc_anti h hcd.le hq hx) ?_
  rintro rfl
  have h1 := (conc_iff_foc h hq0).1 hq
  have h2 := (conc_iff_foc h hq0).1 hx
  linarith

/-- Any other output does strictly worse than `output S c`. -/
theorem conc_strict (h : ConcaveFn S S') {c q x : ℝ}
    (hq : OutputMax (fun x => S x - c * x) q) (hx : 0 ≤ x) (hne : x ≠ q) :
    S x - c * x < S q - c * q := (h.sub_linear c).max_strict hq hx hne

/-- `q` is the only maximiser of `J` over nonnegative outputs. -/
def StrictMax (J : ℝ → ℝ) (q : ℝ) : Prop := 0 ≤ q ∧ ∀ x, 0 ≤ x → x ≠ q → J x < J q

theorem StrictMax.le {J : ℝ → ℝ} {q x : ℝ} (h : StrictMax J q) (hx : 0 ≤ x) : J x ≤ J q := by
  rcases eq_or_ne x q with rfl | hne
  · exact le_rfl
  · exact (h.2 x hx hne).le

theorem StrictMax.eq {J : ℝ → ℝ} {q x : ℝ} (h : StrictMax J q) (hx : 0 ≤ x) (he : J q ≤ J x) :
    x = q := by
  by_contra hne
  exact absurd (h.2 x hx hne) (not_lt.2 he)

/-- A strictly concave surplus net of a linear cost has `output S c` as its strict maximiser. -/
theorem conc_strictMax (h : ConcaveFn S S') {c : ℝ} (hb : ∃ b, 0 < b ∧ S' b < c) :
    StrictMax (fun x => S x - c * x) (output S c) :=
  ⟨(conc_spec h hb).1, fun _ hx hne => conc_strict h (conc_spec h hb) hx hne⟩

/-! ## Two outputs with an ordering constraint -/

/-- The common cost of two pooled outputs: the average of `c` and `d` with weights `a`, `b`. -/
noncomputable def poolCost (a b c d : ℝ) : ℝ := (a * c + b * d) / (a + b)

/-- The output pair `(x, y)`, `x ≥ y`, that maximises `a (S x - c x) + b (S y - d y)`: separate
outputs if `c ≤ d`, a common output for the average cost otherwise. -/
noncomputable def orderedMax (S : ℝ → ℝ) (a b c d : ℝ) : ℝ × ℝ :=
  open Classical in
  if c ≤ d then (output S c, output S d)
  else (output S (poolCost a b c d), output S (poolCost a b c d))

theorem orderedMax_sep {a b c d : ℝ} (hcd : c ≤ d) :
    orderedMax S a b c d = (output S c, output S d) := by
  rw [orderedMax, ite_eq_left hcd]

theorem orderedMax_pool {a b c d : ℝ} (hcd : d < c) :
    orderedMax S a b c d = (output S (poolCost a b c d), output S (poolCost a b c d)) := by
  rw [orderedMax, ite_eq_right (not_le.2 hcd)]

theorem poolCost_between {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hcd : d < c) :
    d < poolCost a b c d ∧ poolCost a b c d < c := by
  have h := add_pos ha hb
  unfold poolCost
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

/-- **Bunching of two outputs.** Let `a, b > 0` and let `S'` fall below both costs somewhere. Among
all pairs `x ≥ y ≥ 0` the pair `orderedMax` is the only maximiser of
`a (S x - c x) + b (S y - d y)`. -/
theorem ordered_max (h : ConcaveFn S S') {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : ∃ z, 0 < z ∧ S' z < c) (hd : ∃ z, 0 < z ∧ S' z < d) :
    (0 ≤ (orderedMax S a b c d).2 ∧ (orderedMax S a b c d).2 ≤ (orderedMax S a b c d).1) ∧
    ∀ x y, 0 ≤ y → y ≤ x →
      a * (S x - c * x) + b * (S y - d * y) ≤
        a * (S (orderedMax S a b c d).1 - c * (orderedMax S a b c d).1) +
          b * (S (orderedMax S a b c d).2 - d * (orderedMax S a b c d).2) ∧
      (a * (S (orderedMax S a b c d).1 - c * (orderedMax S a b c d).1) +
          b * (S (orderedMax S a b c d).2 - d * (orderedMax S a b c d).2) ≤
        a * (S x - c * x) + b * (S y - d * y) →
          x = (orderedMax S a b c d).1 ∧ y = (orderedMax S a b c d).2) := by
  rcases le_or_gt c d with hcd | hcd
  · rw [orderedMax_sep hcd]
    have h1 := conc_strictMax h hc
    have h2 := conc_strictMax h hd
    refine ⟨⟨h2.1, conc_anti h hcd (conc_spec h hc) (conc_spec h hd)⟩, fun x y hy hyx => ?_⟩
    have hx := hy.trans hyx
    have e1 := mul_le_mul_of_nonneg_left (h1.le hx) ha.le
    have e2 := mul_le_mul_of_nonneg_left (h2.le hy) hb.le
    simp only at e1 e2 ⊢
    refine ⟨by linarith, fun he => ⟨h1.eq hx ?_, h2.eq hy ?_⟩⟩
    · exact le_of_mul_le_mul_left (by linarith) ha
    · exact le_of_mul_le_mul_left (by linarith) hb
  · rw [orderedMax_pool hcd]
    have hm := poolCost_between ha hb hcd
    have hab := add_pos ha hb
    have hp : a * c + b * d = poolCost a b c d * (a + b) := by
      unfold poolCost; field_simp
    set p := poolCost a b c d
    have h1 := conc_strictMax h (c := p) (hd.imp fun _ hz => ⟨hz.1, hz.2.trans hm.1⟩)
    refine ⟨⟨h1.1, le_rfl⟩, fun x y hy hyx => ?_⟩
    have hx := hy.trans hyx
    have e1 := mul_le_mul_of_nonneg_left (h1.le hx) ha.le
    have e2 := mul_le_mul_of_nonneg_left (h1.le hy) hb.le
    simp only at e1 e2 ⊢
    set P := output S p
    have k : a * (c - p) = b * (p - d) := by linarith
    have k0 : 0 ≤ a * (c - p) * (x - y) :=
      mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)
    have r1 : a * (S x - c * x) + b * (S y - d * y) =
        a * (S x - p * x) + b * (S y - p * y) - a * (c - p) * (x - y) := by
      linear_combination (-y) * k
    have r2 : a * (S P - c * P) + b * (S P - d * P) =
        a * (S P - p * P) + b * (S P - p * P) := by
      linear_combination (-P) * k
    rw [r1, r2]
    refine ⟨by linarith, fun he => ⟨h1.eq hx ?_, h1.eq hy ?_⟩⟩
    · exact le_of_mul_le_mul_left (by linarith) ha
    · exact le_of_mul_le_mul_left (by linarith) hb

/-! ## A kinked objective -/

/-- The objective `S x - c x - k max(T, x)`: the marginal cost is `c` below the kink `T` and `c + k`
above it. -/
noncomputable def kinkObj (S : ℝ → ℝ) (c k T x : ℝ) : ℝ := S x - c * x - k * max T x

theorem kinkObj_le_right {c k T x : ℝ} (hk : 0 ≤ k) :
    kinkObj S c k T x ≤ S x - (c + k) * x := by
  have := mul_le_mul_of_nonneg_left (le_max_right T x) hk
  unfold kinkObj; linarith

theorem kinkObj_le_left {c k T x : ℝ} (hk : 0 ≤ k) : kinkObj S c k T x ≤ S x - c * x - k * T := by
  have := mul_le_mul_of_nonneg_left (le_max_left T x) hk
  unfold kinkObj; linarith

/-- If the kink lies below the output for the high marginal cost `c + k`, that output is the
maximiser. -/
theorem kink_low (h : ConcaveFn S S') {c k T a : ℝ} (hk : 0 ≤ k)
    (ha : OutputMax (fun x => S x - (c + k) * x) a) (hT : T ≤ a) :
    StrictMax (kinkObj S c k T) a := by
  refine ⟨ha.1, fun x hx hne => ?_⟩
  have h1 := conc_strict h ha hx hne
  have h2 : kinkObj S c k T a = S a - (c + k) * a := by
    unfold kinkObj; rw [max_eq_right hT]; ring
  rw [h2]
  exact (kinkObj_le_right hk).trans_lt h1

/-- If the kink lies above the output for the low marginal cost `c`, that output is the
maximiser. -/
theorem kink_high (h : ConcaveFn S S') {c k T b : ℝ} (hk : 0 ≤ k)
    (hb : OutputMax (fun x => S x - c * x) b) (hT : b ≤ T) : StrictMax (kinkObj S c k T) b := by
  refine ⟨hb.1, fun x hx hne => ?_⟩
  have h1 := conc_strict h hb hx hne
  have h2 : kinkObj S c k T b = S b - c * b - k * T := by
    unfold kinkObj; rw [max_eq_left hT]
  rw [h2]
  exact (kinkObj_le_left hk).trans_lt (by linarith)

/-- `S x - c x` is strictly increasing on `[0, T]` if `S' > c` on `(0, T)`. -/
theorem conc_strictMonoOn (h : ConcaveFn S S') {c T : ℝ} (hd : ∀ x, 0 < x → x < T → c < S' x) :
    StrictMonoOn (fun x => S x - c * x) (Set.Icc 0 T) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
    ((h.sub_linear c).cont.mono fun x hx => hx.1) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [((h.sub_linear c).deriv x hx.1).deriv]
  exact sub_pos.2 (hd x hx.1 hx.2)

/-- If the kink lies above the output `a` for the high marginal cost, and `S'` exceeds the low
marginal cost everywhere below the kink, the maximiser is the kink. -/
theorem kink_mid (h : ConcaveFn S S') {c k T a : ℝ} (hk : 0 ≤ k)
    (ha : OutputMax (fun x => S x - (c + k) * x) a) (hT : a ≤ T)
    (hd : ∀ x, 0 < x → x < T → c < S' x) : StrictMax (kinkObj S c k T) T := by
  have hT0 := ha.1.trans hT
  refine ⟨hT0, fun x hx hne => ?_⟩
  have h2 : kinkObj S c k T T = S T - (c + k) * T := by
    unfold kinkObj; rw [max_self]; ring
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := conc_strictMonoOn h hd ⟨hx, hlt.le⟩ ⟨hT0, le_rfl⟩ hlt
    refine (kinkObj_le_left hk).trans_lt ?_
    rw [h2]; linarith
  · have := (h.sub_linear (c + k)).lt_of_max_lt ha hT hlt
    rw [h2]
    exact (kinkObj_le_right hk).trans_lt this

/-- `S'` exceeds `c` to the left of the output for the marginal cost `c`. -/
theorem conc_deriv_gt (h : ConcaveFn S S') {c b x : ℝ}
    (hb : OutputMax (fun x => S x - c * x) b) (h0 : 0 < x) (hx : x < b) : c < S' x :=
  sub_pos.1 ((h.sub_linear c).deriv_pos_of_lt hb h0 hx)

/-- `S'` is below `c` to the right of the output for the marginal cost `c`. -/
theorem conc_deriv_lt (h : ConcaveFn S S') {c b x : ℝ}
    (hb : OutputMax (fun x => S x - c * x) b) (hx : b < x) : S' x < c :=
  sub_neg.1 ((h.sub_linear c).deriv_neg_of_gt hb hx)

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Three types: Proposition 3.1

Laffont and Martimort, Sections 3.2.1 and 3.2.2 (pp. 94-98). The marginal cost is `θL`, `θL + Δθ` or
`θL + 2 Δθ` (the book's underlined `θ`, `θ` with a hat and `θ` with a bar) with probabilities `νL`,
`νM`, `νH`.

* `ThreeTypeModel`, `TriMenu`, `ThreeTypeModel.Feasible`: all six incentive constraints and all
  three participation constraints, in transfers, with outputs `q ≥ 0`; `equation_3_1_6` gives them
  in rents.
* `claim_3_local_global`: the local constraints imply the global ones.
* `proposition_3_1_optimal_iff`: a menu is optimal among all feasible menus iff it is
  `ThreeTypeModel.sbMenu`. So the optimum exists, is unique, and satisfies all neglected
  constraints; no condition on the probabilities is used. The two regimes and the boundary case are
  `proposition_3_1_separating`, `proposition_3_1_bunching`, `proposition_3_1_boundary`.
* `ThreeTypeModel.MonotoneHazard`, `definition_3_1`: Definition 3.1; it implies separation.

The surplus function only needs a strictly decreasing derivative: `S(0) = 0`, `S' > 0` and the Inada
condition are not used, and outputs may be zero.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **Section 3.2** (Laffont-Martimort, p. 94). Three equally spaced marginal costs `θL`, `θL + Δθ`,
`θL + 2 Δθ` with positive probabilities. `attain`: the first-best output of the efficient type is
finite. -/
structure ThreeTypeModel where
  S : ℝ → ℝ
  S' : ℝ → ℝ
  θL : ℝ
  Δθ : ℝ
  νL : ℝ
  νM : ℝ
  νH : ℝ
  conc : ConcaveFn S S'
  Δθ_pos : 0 < Δθ
  νL_pos : 0 < νL
  νM_pos : 0 < νM
  νH_pos : 0 < νH
  sum_eq : νL + νM + νH = 1
  attain : ∃ b, 0 < b ∧ S' b < θL

/-- A direct mechanism with three types, `{(tL, qL), (tM, qM), (tH, qH)}` (p. 94). -/
structure TriMenu where
  tL : ℝ
  qL : ℝ
  tM : ℝ
  qM : ℝ
  tH : ℝ
  qH : ℝ

namespace ThreeTypeModel

variable (M : ThreeTypeModel)

/-- The intermediate marginal cost. -/
def θM : ℝ := M.θL + M.Δθ

/-- The largest marginal cost. -/
def θH : ℝ := M.θL + 2 * M.Δθ

/-- The rent of the efficient type. -/
def UL (m : TriMenu) : ℝ := m.tL - M.θL * m.qL

/-- The rent of the intermediate type. -/
def UM (m : TriMenu) : ℝ := m.tM - M.θM * m.qM

/-- The rent of the least efficient type. -/
def UH (m : TriMenu) : ℝ := m.tH - M.θH * m.qH

/-- All six incentive constraints: no type prefers the contract of another type. -/
def IC (m : TriMenu) : Prop :=
  (m.tL - M.θL * m.qL ≥ m.tM - M.θL * m.qM ∧ m.tL - M.θL * m.qL ≥ m.tH - M.θL * m.qH) ∧
  (m.tM - M.θM * m.qM ≥ m.tH - M.θM * m.qH ∧ m.tM - M.θM * m.qM ≥ m.tL - M.θM * m.qL) ∧
  (m.tH - M.θH * m.qH ≥ m.tM - M.θH * m.qM ∧ m.tH - M.θH * m.qH ≥ m.tL - M.θH * m.qL)

/-- Incentive feasible menus: nonnegative outputs, incentive compatibility and participation of all
three types. -/
def Feasible (m : TriMenu) : Prop :=
  (0 ≤ m.qL ∧ 0 ≤ m.qM ∧ 0 ≤ m.qH) ∧ M.IC m ∧ 0 ≤ M.UL m ∧ 0 ≤ M.UM m ∧ 0 ≤ M.UH m

/-- The principal's expected payoff. -/
def payoff (m : TriMenu) : ℝ :=
  M.νL * (M.S m.qL - m.tL) + M.νM * (M.S m.qM - m.tM) + M.νH * (M.S m.qH - m.tH)

/-- Optimality among all incentive feasible menus. -/
def Optimal (m : TriMenu) : Prop := IsBest M.Feasible M.payoff m

/-- The virtual cost `θ̂ + (νL/νM) Δθ` of (3.14). -/
noncomputable def cM : ℝ := M.θM + M.νL / M.νM * M.Δθ

/-- The virtual cost `θ̄ + ((νL + νM)/νH) Δθ` of (3.15). -/
noncomputable def cH : ℝ := M.θH + (M.νL + M.νM) / M.νH * M.Δθ

/-- The virtual cost `θ̄ + (2 νL/(νM + νH)) Δθ` of the pooled output, (3.16). -/
noncomputable def cP : ℝ := M.θH + 2 * M.νL / (M.νM + M.νH) * M.Δθ

/-- The outputs of the intermediate and the least efficient type at the optimum. -/
noncomputable def lowOutputs : ℝ × ℝ := orderedMax M.S M.νM M.νH M.cM M.cH

/-- The optimal menu: first-best output for the efficient type, `lowOutputs` for the others, rents
`Δθ (qM + qH)`, `Δθ qH` and `0`. -/
noncomputable def sbMenu : TriMenu :=
  ⟨M.θL * output M.S M.θL + M.Δθ * (M.lowOutputs.1 + M.lowOutputs.2), output M.S M.θL,
    M.θM * M.lowOutputs.1 + M.Δθ * M.lowOutputs.2, M.lowOutputs.1,
    M.θH * M.lowOutputs.2, M.lowOutputs.2⟩

variable {M}

/-- **(3.1)-(3.10)** (Laffont-Martimort, pp. 94-95). The six incentive constraints in terms of the
information rents. -/
theorem equation_3_1_6 {m : TriMenu} : M.IC m ↔
    (M.UL m ≥ M.UM m + M.Δθ * m.qM ∧ M.UL m ≥ M.UH m + 2 * M.Δθ * m.qH) ∧
    (M.UM m ≥ M.UH m + M.Δθ * m.qH ∧ M.UM m ≥ M.UL m - M.Δθ * m.qL) ∧
    (M.UH m ≥ M.UM m - M.Δθ * m.qM ∧ M.UH m ≥ M.UL m - 2 * M.Δθ * m.qL) := by
  unfold IC UL UM UH θM θH
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- **(3.11)** (Laffont-Martimort, p. 95). Incentive compatibility implies `qL ≥ qM ≥ qH`. -/
theorem equation_3_11 {m : TriMenu} (h : M.IC m) : m.qL ≥ m.qM ∧ m.qM ≥ m.qH := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := equation_3_1_6.1 h
  have := M.Δθ_pos
  constructor
  · by_contra hc; nlinarith [mul_pos this (sub_pos.2 (not_le.1 hc))]
  · by_contra hc; nlinarith [mul_pos this (sub_pos.2 (not_le.1 hc))]

/-- **(3.12)** (Laffont-Martimort, p. 96). The two upward local constraints (3.1), (3.3) and
`qM ≥ qH` imply the global upward constraint (3.2). -/
theorem equation_3_12 {m : TriMenu} (h1 : M.UL m ≥ M.UM m + M.Δθ * m.qM)
    (h3 : M.UM m ≥ M.UH m + M.Δθ * m.qH) (hq : m.qM ≥ m.qH) :
    M.UL m ≥ M.UH m + M.Δθ * (m.qM + m.qH) ∧ M.UL m ≥ M.UH m + 2 * M.Δθ * m.qH := by
  have := mul_le_mul_of_nonneg_left hq M.Δθ_pos.le
  constructor <;> linarith

/-- **Local incentive constraints imply global ones** (Laffont-Martimort, pp. 95-98). A menu is
incentive compatible iff the four constraints between adjacent types, (3.1), (3.3), (3.4), (3.5),
hold. -/
theorem claim_3_local_global {m : TriMenu} : M.IC m ↔
    (M.UL m ≥ M.UM m + M.Δθ * m.qM ∧ M.UM m ≥ M.UH m + M.Δθ * m.qH) ∧
      M.UM m ≥ M.UL m - M.Δθ * m.qL ∧ M.UH m ≥ M.UM m - M.Δθ * m.qM := by
  rw [equation_3_1_6]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, h3⟩, h4, h5⟩
  · rintro ⟨⟨h1, h3⟩, h4, h5⟩
    have a : M.Δθ * m.qH ≤ M.Δθ * m.qM := by linarith
    have b : M.Δθ * m.qM ≤ M.Δθ * m.qL := by linarith
    refine ⟨⟨h1, ?_⟩, ⟨h3, h4⟩, h5, ?_⟩ <;> linarith

/-- The payoff as expected social value minus expected rent, the objective of (P), p. 96. -/
theorem payoff_eq (m : TriMenu) : M.payoff m =
    M.νL * (M.S m.qL - M.θL * m.qL - M.UL m) + M.νM * (M.S m.qM - M.θM * m.qM - M.UM m) +
      M.νH * (M.S m.qH - M.θH * m.qH - M.UH m) := by
  unfold payoff UL UM UH; ring

variable (M) in
/-- The objective of (P'), p. 96, in terms of the virtual costs. -/
noncomputable def reduced (x y z : ℝ) : ℝ :=
  M.νL * (M.S x - M.θL * x) + (M.νM * (M.S y - M.cM * y) + M.νH * (M.S z - M.cH * z))

/-- **The program (P')** (Laffont-Martimort, p. 96), with the misprinted `θ̂ q̄` read as `θ̂ q̂`. -/
theorem claim_3_reduced_eq (x y z : ℝ) : M.reduced x y z =
    M.νL * (M.S x - M.θL * x - M.Δθ * (y + z)) + M.νM * (M.S y - M.θM * y - M.Δθ * z) +
      M.νH * (M.S z - M.θH * z) := by
  have h1 := M.νM_pos.ne'
  have h2 := M.νH_pos.ne'
  unfold reduced cM cH; field_simp; ring

/-- Every feasible menu earns at most the reduced objective, with equality iff (3.1), (3.3) and
(3.13) bind. -/
theorem claim_3_reducedProgram {m : TriMenu} (h : M.Feasible m) :
    M.payoff m ≤ M.reduced m.qL m.qM m.qH ∧
      (M.reduced m.qL m.qM m.qH ≤ M.payoff m → M.UL m = M.UM m + M.Δθ * m.qM ∧
        M.UM m = M.UH m + M.Δθ * m.qH ∧ M.UH m = 0) := by
  obtain ⟨-, hIC, -, -, hH⟩ := h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := equation_3_1_6.1 hIC
  rw [payoff_eq, claim_3_reduced_eq]
  have a := mul_nonneg M.νL_pos.le (sub_nonneg.2 h1)
  have b := mul_nonneg (add_pos M.νL_pos M.νM_pos).le (sub_nonneg.2 h3)
  have key : M.νL * (M.S m.qL - M.θL * m.qL - M.Δθ * (m.qM + m.qH)) +
      M.νM * (M.S m.qM - M.θM * m.qM - M.Δθ * m.qH) + M.νH * (M.S m.qH - M.θH * m.qH) -
      (M.νL * (M.S m.qL - M.θL * m.qL - M.UL m) + M.νM * (M.S m.qM - M.θM * m.qM - M.UM m) +
        M.νH * (M.S m.qH - M.θH * m.qH - M.UH m)) =
      M.νL * (M.UL m - (M.UM m + M.Δθ * m.qM)) +
        (M.νL + M.νM) * (M.UM m - (M.UH m + M.Δθ * m.qH)) + M.UH m := by
    linear_combination (M.UH m) * M.sum_eq
  refine ⟨by linarith, fun he => ?_⟩
  have z1 : M.νL * (M.UL m - (M.UM m + M.Δθ * m.qM)) = 0 := by linarith
  have z2 : (M.νL + M.νM) * (M.UM m - (M.UH m + M.Δθ * m.qH)) = 0 := by linarith
  have z3 : M.UH m = 0 := by linarith
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 z1).resolve_left M.νL_pos.ne'),
    sub_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left (add_pos M.νL_pos M.νM_pos).ne'), z3⟩

variable (M) in
theorem θL_lt_cM : M.θL < M.cM := by
  have := M.Δθ_pos
  have := mul_pos (div_pos M.νL_pos M.νM_pos) this
  unfold cM θM; linarith

variable (M) in
theorem θL_lt_cH : M.θL < M.cH := by
  have := M.Δθ_pos
  have := mul_pos (div_pos (add_pos M.νL_pos M.νM_pos) M.νH_pos) this
  unfold cH θH; linarith

theorem attain_of_le {c : ℝ} (hc : M.θL ≤ c) : ∃ b, 0 < b ∧ M.S' b < c :=
  M.attain.imp fun _ h => ⟨h.1, h.2.trans_le hc⟩

/-- The pooled cost of the two less efficient types is the virtual cost of (3.16). -/
theorem poolCost_eq : poolCost M.νM M.νH M.cM M.cH = M.cP := by
  have h1 := M.νM_pos.ne'
  have h2 := M.νH_pos.ne'
  have h3 := (add_pos M.νM_pos M.νH_pos).ne'
  unfold poolCost cM cH cP θM θH; field_simp; ring

/-- The comparison of the virtual costs: `cM < cH` iff `νH νL < νM`, the threshold of
Proposition 3.1. -/
theorem cM_lt_cH_iff : (M.cM < M.cH ↔ M.νH * M.νL < M.νM) ∧
    (M.cH < M.cM ↔ M.νM < M.νH * M.νL) := by
  have h1 := M.νM_pos
  have h2 := M.νH_pos
  have key : (M.cH - M.cM) * (M.νM * M.νH) = M.Δθ * (M.νM - M.νH * M.νL) := by
    have hs := M.sum_eq
    unfold cM cH θM θH; field_simp
    linear_combination (M.νM * M.Δθ) * hs
  have hp := mul_pos h1 h2
  constructor
  · rw [← sub_pos, ← mul_pos_iff_of_pos_right hp, key, mul_pos_iff_of_pos_left M.Δθ_pos, sub_pos]
  · have key' : (M.cM - M.cH) * (M.νM * M.νH) = M.Δθ * (M.νH * M.νL - M.νM) := by linarith
    rw [← sub_pos, ← mul_pos_iff_of_pos_right hp, key', mul_pos_iff_of_pos_left M.Δθ_pos, sub_pos]

/-- The outputs of `sbMenu` are ordered. -/
theorem lowOutputs_order : 0 ≤ M.lowOutputs.2 ∧ M.lowOutputs.2 ≤ M.lowOutputs.1 ∧
    M.lowOutputs.1 ≤ output M.S M.θL := by
  have h := (ordered_max M.conc M.νM_pos M.νH_pos (attain_of_le M.θL_lt_cM.le)
    (attain_of_le M.θL_lt_cH.le)).1
  refine ⟨h.1, h.2, ?_⟩
  have hx := conc_spec M.conc M.attain
  unfold lowOutputs
  rcases le_or_gt M.cM M.cH with hc | hc
  · rw [orderedMax_sep hc]
    exact conc_anti M.conc M.θL_lt_cM.le hx (conc_spec M.conc (attain_of_le M.θL_lt_cM.le))
  · rw [orderedMax_pool hc]
    have hl := (M.θL_lt_cH.trans (poolCost_between M.νM_pos M.νH_pos hc).1).le
    exact conc_anti M.conc hl hx (conc_spec M.conc (attain_of_le hl))

theorem sbMenu_rents : M.UL M.sbMenu = M.Δθ * (M.lowOutputs.1 + M.lowOutputs.2) ∧
    M.UM M.sbMenu = M.Δθ * M.lowOutputs.2 ∧ M.UH M.sbMenu = 0 := by
  unfold UL UM UH sbMenu
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem sbMenu_feasible : M.Feasible M.sbMenu := by
  obtain ⟨h0, h1, h2⟩ := M.lowOutputs_order
  obtain ⟨r1, r2, r3⟩ := M.sbMenu_rents
  have hd := M.Δθ_pos.le
  have a := mul_nonneg hd h0
  have b := mul_le_mul_of_nonneg_left h1 hd
  have c := mul_le_mul_of_nonneg_left h2 hd
  have e1 : M.sbMenu.qL = output M.S M.θL := rfl
  have e2 : M.sbMenu.qM = M.lowOutputs.1 := rfl
  have e3 : M.sbMenu.qH = M.lowOutputs.2 := rfl
  refine ⟨⟨h0.trans (h1.trans h2), h0.trans h1, h0⟩, claim_3_local_global.2 ?_, ?_, ?_, ?_⟩
  · rw [r1, r2, r3, e1, e2, e3]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [r1]; linarith
  · rw [r2]; exact a
  · rw [r3]

/-- **Proposition 3.1** (Laffont-Martimort, pp. 96-97), complete form. A menu is optimal among
**all** menus with nonnegative outputs that satisfy the six incentive and the three participation
constraints iff it is `sbMenu`. This covers existence and uniqueness, both regimes and the boundary
between them, zero outputs, and the constraints neglected in the text. -/
theorem proposition_3_1_optimal_iff {m : TriMenu} : M.Optimal m ↔ m = M.sbMenu := by
  have hL := conc_strictMax M.conc M.attain
  have hO := (ordered_max M.conc M.νM_pos M.νH_pos (attain_of_le M.θL_lt_cM.le)
    (attain_of_le M.θL_lt_cH.le)).2
  have hv : M.payoff M.sbMenu =
      M.reduced (output M.S M.θL) M.lowOutputs.1 M.lowOutputs.2 := by
    obtain ⟨r1, r2, r3⟩ := M.sbMenu_rents
    rw [payoff_eq, r1, r2, r3, claim_3_reduced_eq]
    simp only [sbMenu]; ring
  have hb : ∀ m', M.Feasible m' → M.payoff m' ≤ M.payoff M.sbMenu ∧
      (M.payoff M.sbMenu ≤ M.payoff m' → m' = M.sbMenu) := by
    intro m' hf
    have hr := claim_3_reducedProgram hf
    have hm := equation_3_11 hf.2.1
    have h1 := mul_le_mul_of_nonneg_left (hL.le hf.1.1) M.νL_pos.le
    have h2 := hO m'.qM m'.qH hf.1.2.2 hm.2
    have hle : M.reduced m'.qL m'.qM m'.qH ≤ M.payoff M.sbMenu := by
      rw [hv]; exact add_le_add h1 h2.1
    refine ⟨hr.1.trans hle, fun he => ?_⟩
    obtain ⟨b1, b2, b3⟩ := hr.2 (hle.trans he)
    have he' : M.reduced (output M.S M.θL) M.lowOutputs.1 M.lowOutputs.2 ≤
        M.reduced m'.qL m'.qM m'.qH := by rw [← hv]; exact he.trans hr.1
    unfold reduced at he'
    have q1 : m'.qL = output M.S M.θL := by
      refine hL.eq hf.1.1 (le_of_mul_le_mul_left ?_ M.νL_pos)
      have := h2.1
      unfold lowOutputs at he'
      linarith
    obtain ⟨q2, q3⟩ := h2.2 (by unfold lowOutputs at he'; linarith)
    change m'.qM = M.lowOutputs.1 at q2
    change m'.qH = M.lowOutputs.2 at q3
    obtain ⟨tL, qL, tM, qM, tH, qH⟩ := m'
    simp only [UL, UM, UH] at q1 q2 q3 b1 b2 b3
    subst q1
    unfold sbMenu
    rw [← q2, ← q3]
    simp only [TriMenu.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  constructor
  · intro h; exact (hb m h.1).2 (h.2 _ sbMenu_feasible)
  · rintro rfl; exact ⟨sbMenu_feasible, fun m' h => (hb m' h).1⟩

/-- The optimal menu exists and is unique. -/
theorem proposition_3_1_existsUnique : ∃! m, M.Optimal m :=
  ⟨M.sbMenu, proposition_3_1_optimal_iff.2 rfl, fun _ h => proposition_3_1_optimal_iff.1 h⟩

/-- **Proposition 3.1, first item** (Laffont-Martimort, p. 96). At the optimum the constraints
(3.1), (3.3), (3.13) bind: the rents are `Δθ (qM + qH)`, `Δθ qH` and `0`. No distortion for the
efficient type. -/
theorem proposition_3_1_binding {m : TriMenu} (hm : M.Optimal m) :
    M.UL m = M.UM m + M.Δθ * m.qM ∧ M.UM m = M.UH m + M.Δθ * m.qH ∧ M.UH m = 0 ∧
      M.UL m = M.Δθ * (m.qM + m.qH) ∧ m.qL = output M.S M.θL := by
  obtain rfl := proposition_3_1_optimal_iff.1 hm
  obtain ⟨r1, r2, r3⟩ := M.sbMenu_rents
  rw [r1, r2, r3]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · change _ = _ + M.Δθ * M.lowOutputs.1; ring
  · change _ = _ + M.Δθ * M.lowOutputs.2; ring

/-- **Proposition 3.1, second item** (Laffont-Martimort, p. 97). If `νM > νH νL`, the outputs of the
two less efficient types are the separate maximisers of `S(q) - c q` for the virtual costs of (3.14)
and (3.15). When the intermediate output is positive, monotonicity is strict, both outputs are
strictly below their first-best levels (if `qH = 0` this needs a positive first best), and (3.14)
holds; (3.15) holds when `qH > 0`. -/
theorem proposition_3_1_separating (hν : M.νH * M.νL < M.νM) {m : TriMenu} (hm : M.Optimal m) :
    m.qM = output M.S M.cM ∧ m.qH = output M.S M.cH ∧
    (0 < m.qM → m.qL > m.qM ∧ m.qM > m.qH ∧ m.qM < output M.S M.θM ∧
      M.S' m.qM = M.θM + M.νL / M.νM * M.Δθ) ∧
    (0 < output M.S M.θH → m.qH < output M.S M.θH) ∧
    (0 < m.qH → M.S' m.qH = M.θH + (M.νL + M.νM) / M.νH * M.Δθ) := by
  have hc := cM_lt_cH_iff.1.2 hν
  obtain rfl := proposition_3_1_optimal_iff.1 hm
  have e : M.lowOutputs = (output M.S M.cM, output M.S M.cH) := orderedMax_sep hc.le
  have hd := M.Δθ_pos
  have hML : M.θL < M.θM := by unfold θM; linarith
  have hHL : M.θL < M.θH := by unfold θH; linarith
  have hMc : M.θM < M.cM := by
    have := mul_pos (div_pos M.νL_pos M.νM_pos) hd
    unfold cM; linarith
  have hHc : M.θH < M.cH := by
    have := mul_pos (div_pos (add_pos M.νL_pos M.νM_pos) M.νH_pos) hd
    unfold cH; linarith
  have sL := conc_spec M.conc M.attain
  have sM := conc_spec M.conc (attain_of_le hML.le)
  have sH := conc_spec M.conc (attain_of_le hHL.le)
  have sMc := conc_spec M.conc (attain_of_le M.θL_lt_cM.le)
  have sHc := conc_spec M.conc (attain_of_le M.θL_lt_cH.le)
  have q1 : M.sbMenu.qM = output M.S M.cM := by change M.lowOutputs.1 = _; rw [e]
  have q2 : M.sbMenu.qH = output M.S M.cH := by change M.lowOutputs.2 = _; rw [e]
  rw [q1, q2]
  refine ⟨rfl, rfl, fun h0 => ⟨?_, ?_, ?_, (conc_iff_foc M.conc h0).1 sMc⟩, fun h0 => ?_,
    fun h0 => (conc_iff_foc M.conc h0).1 sHc⟩
  · exact conc_strictAnti M.conc M.θL_lt_cM sL sMc
      (h0.trans_le (conc_anti M.conc M.θL_lt_cM.le sL sMc))
  · exact conc_strictAnti M.conc hc sMc sHc h0
  · exact conc_strictAnti M.conc hMc sM sMc (h0.trans_le (conc_anti M.conc hMc.le sM sMc))
  · exact conc_strictAnti M.conc hHc sH sHc h0

/-- **Proposition 3.1, third item** (Laffont-Martimort, p. 97). If `νM < νH νL`, the two less
efficient types are bunched at the output for the virtual cost `cP`; if it is positive it satisfies
(3.16) and is strictly below the efficient type's output. -/
theorem proposition_3_1_bunching (hν : M.νM < M.νH * M.νL) {m : TriMenu} (hm : M.Optimal m) :
    m.qM = m.qH ∧ m.qH = output M.S M.cP ∧ m.tM = m.tH ∧
      (0 < m.qH → m.qH < m.qL ∧ M.S' m.qH = M.θH + 2 * M.νL / (M.νM + M.νH) * M.Δθ) := by
  have hc := cM_lt_cH_iff.2.2 hν
  obtain rfl := proposition_3_1_optimal_iff.1 hm
  have e : M.lowOutputs = (output M.S M.cP, output M.S M.cP) := by
    rw [← poolCost_eq]; exact orderedMax_pool hc
  have hl : M.θL < M.cP := by
    have hd := M.Δθ_pos
    have := mul_pos (div_pos (mul_pos two_pos M.νL_pos) (add_pos M.νM_pos M.νH_pos)) hd
    unfold cP θH; linarith
  have sL := conc_spec M.conc M.attain
  have sP := conc_spec M.conc (attain_of_le hl.le)
  have q1 : M.sbMenu.qM = output M.S M.cP := by change M.lowOutputs.1 = _; rw [e]
  have q2 : M.sbMenu.qH = output M.S M.cP := by change M.lowOutputs.2 = _; rw [e]
  refine ⟨by rw [q1, q2], q2, ?_, ?_⟩
  · change M.θM * M.lowOutputs.1 + M.Δθ * M.lowOutputs.2 = M.θH * M.lowOutputs.2
    rw [e]; unfold θM θH; ring
  · rw [q2]
    exact fun h0 => ⟨conc_strictAnti M.conc hl sL sP
      (h0.trans_le (conc_anti M.conc hl.le sL sP)), (conc_iff_foc M.conc h0).1 sP⟩

/-- **The boundary case `νM = νH νL`**, which Proposition 3.1 leaves out: the virtual costs (3.14),
(3.15) and (3.16) coincide, and the two less efficient types are bunched. -/
theorem proposition_3_1_boundary (hν : M.νM = M.νH * M.νL) {m : TriMenu} (hm : M.Optimal m) :
    M.cM = M.cH ∧ M.cH = M.cP ∧ m.qM = m.qH ∧ m.qH = output M.S M.cP := by
  have h1 := mt cM_lt_cH_iff.1.1 hν.not_gt
  have h2 := mt cM_lt_cH_iff.2.1 hν.not_lt
  have e := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  have e2 : M.cH = M.cP := by
    have h3 := (add_pos M.νM_pos M.νH_pos).ne'
    rw [← poolCost_eq, e]; unfold poolCost; field_simp
  obtain rfl := proposition_3_1_optimal_iff.1 hm
  have e3 : M.lowOutputs = (output M.S M.cM, output M.S M.cH) := orderedMax_sep e.le
  refine ⟨e, e2, ?_, ?_⟩
  · change M.lowOutputs.1 = M.lowOutputs.2; rw [e3, e]
  · change M.lowOutputs.2 = _; rw [e3, e2]

/-- **p. 97** (Laffont-Martimort). At an optimum with `qL > qM > qH > 0`, the constraints that do
not appear in (P) are slack: (3.2) and the three downward constraints. -/
theorem claim_3_neglected_strict {m : TriMenu} (hm : M.Optimal m) (h1 : m.qL > m.qM)
    (h2 : m.qM > m.qH) : M.UL m > M.UH m + 2 * M.Δθ * m.qH ∧ M.UM m > M.UL m - M.Δθ * m.qL ∧
      M.UH m > M.UM m - M.Δθ * m.qM ∧ M.UH m > M.UL m - 2 * M.Δθ * m.qL := by
  obtain ⟨b1, b2, b3, b4, -⟩ := proposition_3_1_binding hm
  have a := mul_lt_mul_of_pos_left h1 M.Δθ_pos
  have b := mul_lt_mul_of_pos_left h2 M.Δθ_pos
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

variable (M) in
/-- **Definition 3.1** (Laffont-Martimort, p. 97). The monotone hazard rate property for three
types. -/
def MonotoneHazard : Prop := M.νL / M.νM < (M.νL + M.νM) / M.νH

/-- **Definition 3.1, (3.17), and p. 98** (Laffont-Martimort). The monotone hazard rate property is
`νH νL < νM (νL + νM)`. It implies the separation condition `νM > νH νL` of Proposition 3.1 and that
the virtual costs are ranked as the true costs, `θL < cM < cH`. -/
theorem definition_3_1 : (M.MonotoneHazard ↔ M.νH * M.νL < M.νM * (M.νL + M.νM)) ∧
    (M.MonotoneHazard → M.νH * M.νL < M.νM ∧ M.θL < M.cM ∧ M.cM < M.cH) := by
  have h : M.MonotoneHazard ↔ M.νH * M.νL < M.νM * (M.νL + M.νM) := by
    unfold MonotoneHazard
    rw [div_lt_div_iff₀ M.νM_pos M.νH_pos, mul_comm M.νL M.νH, mul_comm (M.νL + M.νM)]
  refine ⟨h, fun hM => ?_⟩
  have h1 : M.νH * M.νL < M.νM := by
    have a := h.1 hM
    have b := mul_pos M.νM_pos M.νH_pos
    have c : M.νM * (M.νL + M.νM) = M.νM - M.νM * M.νH := by
      linear_combination M.νM * M.sum_eq
    linarith
  exact ⟨h1, M.θL_lt_cM, cM_lt_cH_iff.1.2 h1⟩

/-- Under the Inada condition all outputs of the optimal menu are positive. -/
theorem claim_3_inada_positive (hI : Inada M.S') {m : TriMenu} (hm : M.Optimal m) :
    0 < m.qH ∧ 0 < m.qM ∧ 0 < m.qL := by
  have h := equation_3_11 hm.1.2.1
  have key : 0 < m.qH := by
    obtain rfl := proposition_3_1_optimal_iff.1 hm
    change 0 < M.lowOutputs.2
    unfold lowOutputs
    rcases le_or_gt M.cM M.cH with hc | hc
    · rw [orderedMax_sep hc]
      exact (conc_pos_iff M.conc (conc_spec M.conc (attain_of_le M.θL_lt_cH.le))).2
        (hI.exists_gt _)
    · rw [orderedMax_pool hc]
      have hl := (M.θL_lt_cH.trans (poolCost_between M.νM_pos M.νH_pos hc).1).le
      exact (conc_pos_iff M.conc (conc_spec M.conc (attain_of_le hl))).2 (hI.exists_gt _)
  exact ⟨key, key.trans_le h.2, key.trans_le (h.2.trans h.1)⟩

/-- Instance: `S(q) = 2√q`, costs 1, 2, 3. -/
noncomputable def sqrtThree (νL νM νH : ℝ) (h1 : 0 < νL) (h2 : 0 < νM) (h3 : 0 < νH)
    (hs : νL + νM + νH = 1) : ThreeTypeModel :=
  ⟨fun q => 2 * √q, fun q => 1 / √q, 1, 1, νL, νM, νH, sqrtSurplus.1.concaveFn, one_pos, h1, h2, h3,
    hs, sqrtSurplus.2.2.exists_lt one_pos⟩

/-- Both regimes of Proposition 3.1 occur, with positive outputs: equal probabilities satisfy the
monotone hazard rate property, and `(4/9, 1/9, 4/9)` gives bunching. -/
theorem sqrtThree_regimes : (∃ M : ThreeTypeModel, Inada M.S' ∧ M.MonotoneHazard) ∧
    ∃ M : ThreeTypeModel, Inada M.S' ∧ M.νM < M.νH * M.νL := by
  refine ⟨⟨sqrtThree (1 / 3) (1 / 3) (1 / 3) ?_ ?_ ?_ ?_, sqrtSurplus.2.1, ?_⟩,
    sqrtThree (4 / 9) (1 / 9) (4 / 9) ?_ ?_ ?_ ?_, sqrtSurplus.2.1, ?_⟩
  all_goals norm_num [MonotoneHazard, sqrtThree]

end ThreeTypeModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Spence-Mirrlees condition

Laffont and Martimort, Section 3.2.3 (pp. 98-100) and the first part of Appendix 3.2 (p. 142): the
agent has a utility function `U(q, t, θ)` with `U_t > 0`.

* `AgentUtility`: `U` with its partial derivatives; `mrs`: the marginal rate of substitution
  `U_q/U_t`; `equation_3_18`: from the derivative condition (3.18) to monotonicity of `mrs` in `θ`.
* `claim_3_single_crossing`: (3.18) implies that indifference curves of two types cross at most
  once, in the form needed for incentive constraints. The proof follows an indifference curve, so
  it assumes that any change of output can be compensated by a transfer (`AgentUtility.reach`).
* `Crosses`, `claim_3_finite_local_global`: for finitely many ordered types the local incentive
  constraints imply monotone outputs and all global incentive constraints.
* `linearUtility`: the utility `t - θ q` of the book, with `∂(U_q/U_t)/∂θ = -1`.
-/

namespace Incentives.ParticipationConstraints

/-- **Section 3.2.3** (Laffont-Martimort, p. 98). A utility function `u q t θ` on a type set `Θ`,
with partial derivatives `uq` and `ut > 0` in output and transfer. `reach`: every change of output
can be compensated by a transfer. -/
structure AgentUtility (Θ : Set ℝ) (u uq ut : ℝ → ℝ → ℝ → ℝ) : Prop where
  diff : ∀ θ ∈ Θ, ∀ q t, HasStrictFDerivAt (fun p : ℝ × ℝ => u p.1 p.2 θ)
    (uq q t θ • ContinuousLinearMap.fst ℝ ℝ ℝ + ut q t θ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, t)
  ut_pos : ∀ θ ∈ Θ, ∀ q t, 0 < ut q t θ
  reach : ∀ θ ∈ Θ, ∀ q t q', ∃ t', u q' t' θ = u q t θ

/-- The marginal rate of substitution `U_q/U_t` between output and money. -/
noncomputable def mrs (uq ut : ℝ → ℝ → ℝ → ℝ) (q t θ : ℝ) : ℝ := uq q t θ / ut q t θ

/-- **(3.18)** (Laffont-Martimort, p. 98), the case `> 0`: if `∂(U_q/U_t)/∂θ > 0` at every point,
then the marginal rate of substitution is strictly increasing in the type. -/
theorem equation_3_18 {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {m m' : ℝ → ℝ}
    (hd : ∀ θ ∈ Θ, HasDerivAt m (m' θ) θ) (hp : ∀ θ ∈ Θ, 0 < m' θ) : StrictMonoOn m Θ :=
  strictMonoOn_of_deriv_pos hΘ (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
    fun θ hθ => by rw [(hd θ (interior_subset hθ)).deriv]; exact hp θ (interior_subset hθ)

/-- **(3.18)** (Laffont-Martimort, p. 98), the case `< 0`. -/
theorem equation_3_18_neg {Θ : Set ℝ} (hΘ : Convex ℝ Θ) {m m' : ℝ → ℝ}
    (hd : ∀ θ ∈ Θ, HasDerivAt m (m' θ) θ) (hp : ∀ θ ∈ Θ, m' θ < 0) : StrictAntiOn m Θ :=
  strictAntiOn_of_deriv_neg hΘ (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
    fun θ hθ => by rw [(hd θ (interior_subset hθ)).deriv]; exact hp θ (interior_subset hθ)

namespace AgentUtility

variable {Θ : Set ℝ} {u uq ut : ℝ → ℝ → ℝ → ℝ}

/-- The derivative of the utility along a differentiable path `(q(s), t(s))`. -/
theorem path_deriv (h : AgentUtility Θ u uq ut) {θ : ℝ} (hθ : θ ∈ Θ) {q t : ℝ → ℝ} {q' t' s : ℝ}
    {A : Set ℝ} (hq : HasDerivWithinAt q q' A s) (ht : HasDerivWithinAt t t' A s) :
    HasDerivWithinAt (fun s => u (q s) (t s) θ)
      (uq (q s) (t s) θ * q' + ut (q s) (t s) θ * t') A s := by
  have h1 := (h.diff θ hθ (q s) (t s)).hasFDerivAt.comp_hasDerivWithinAt s (hq.prodMk ht)
  exact h1.congr_deriv (by simp)

/-- The utility is strictly increasing in the transfer. -/
theorem strictMono_t (h : AgentUtility Θ u uq ut) {θ : ℝ} (hθ : θ ∈ Θ) (q : ℝ) :
    StrictMono (fun t => u q t θ) := by
  refine strictMono_of_hasDerivAt_pos (f' := fun t => ut q t θ) (fun t => ?_)
    fun t => h.ut_pos θ hθ q t
  have := h.path_deriv hθ (q := fun _ => q) (t := fun s => s) (A := Set.univ)
    (hasDerivWithinAt_const t _ q) (hasDerivWithinAt_id t _)
  simpa [hasDerivWithinAt_univ] using this

/-- The indifference curve of type `θ` through `(q, t)`, as a function of output: it is
differentiable with slope `-U_q/U_t`. -/
theorem exists_indifference (h : AgentUtility Θ u uq ut) {θ : ℝ} (hθ : θ ∈ Θ) (q t : ℝ) :
    ∃ τ : ℝ → ℝ, τ q = t ∧ (∀ s, u s (τ s) θ = u q t θ) ∧
      ∀ s, HasDerivAt τ (-mrs uq ut s (τ s) θ) s := by
  choose τ hτ using h.reach θ hθ q t
  have inj := fun s => (h.strictMono_t hθ s).injective
  refine ⟨τ, inj q (hτ q), hτ, fun s => ?_⟩
  have hs := h.diff θ hθ s (τ s)
  have hpos := h.ut_pos θ hθ s (τ s)
  have hinv : ((uq s (τ s) θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ut s (τ s) θ • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne'), ?_⟩
    ext
    simp
  have e1 := hs.eventually_apply_implicitFunctionOfProdDomain hinv
  have e2 := (hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
  set ψ := hs.implicitFunctionOfProdDomain hinv
  have e3 : ψ =ᶠ[nhds s] τ := by
    filter_upwards [e1] with x hx
    refine inj x ?_
    simp only at hx ⊢
    rw [hx, hτ s, hτ x]
  obtain ⟨d, e4⟩ : ∃ d, HasDerivAt τ d s := ⟨_, e2.congr_of_eventuallyEq e3.symm⟩
  have e5 := h.path_deriv hθ (q := fun s => s) (t := τ) (A := Set.univ) (s := s)
    (hasDerivWithinAt_id s _) e4.hasDerivWithinAt
  have e6 : (fun s => u s (τ s) θ) = fun _ => u q t θ := funext hτ
  rw [hasDerivWithinAt_univ, e6] at e5
  have e7 := e5.unique (hasDerivAt_const s _)
  have : d = -mrs uq ut s (τ s) θ := by
    unfold mrs; field_simp; linarith
  rwa [← this]

/-- **The Spence-Mirrlees condition gives single crossing** (Laffont-Martimort, p. 98 and Figure
3.1). Let the marginal rate of substitution be strictly increasing in the type. If type `θ` weakly
prefers `(q', t')` to `(q, t)` with `q < q'`, then every higher type strictly prefers it. -/
theorem claim_3_single_crossing (h : AgentUtility Θ u uq ut)
    (hsm : ∀ q t, StrictMonoOn (mrs uq ut q t) Θ) {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (hlt : θ < θ') {q t q' t' : ℝ} (hq : q < q') (hp : u q t θ ≤ u q' t' θ) :
    u q t θ' < u q' t' θ' := by
  obtain ⟨τ, h0, h1, h2⟩ := h.exists_indifference hθ q t
  have hd : ∀ s, HasDerivAt (fun s => u s (τ s) θ')
      (ut s (τ s) θ' * (mrs uq ut s (τ s) θ' - mrs uq ut s (τ s) θ)) s := fun s => by
    have e := h.path_deriv hθ' (q := fun s => s) (t := τ) (A := Set.univ) (s := s)
      (hasDerivWithinAt_id s _) (h2 s).hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at e
    convert e using 1
    have := (h.ut_pos θ' hθ' s (τ s)).ne'
    unfold mrs; field_simp; ring
  have hm := strictMono_of_hasDerivAt_pos hd fun s =>
    mul_pos (h.ut_pos θ' hθ' s (τ s)) (sub_pos.2 (hsm s (τ s) hθ hθ' hlt))
  have a := hm hq
  simp only [h0] at a
  refine a.trans_le ((h.strictMono_t hθ' q').monotone ?_)
  refine (h.strictMono_t hθ q').le_iff_le.1 ?_
  simpa [h1 q'] using hp

/-- The mirror image of `claim_3_single_crossing`: if the marginal rate of substitution is strictly
decreasing in the type, then a preference for the larger output is inherited by lower types. -/
theorem claim_3_single_crossing_neg (h : AgentUtility Θ u uq ut)
    (hsm : ∀ q t, StrictAntiOn (mrs uq ut q t) Θ) {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (hlt : θ' < θ) {q t q' t' : ℝ} (hq : q < q') (hp : u q t θ ≤ u q' t' θ) :
    u q t θ' < u q' t' θ' := by
  have h' : AgentUtility {x | -x ∈ Θ} (fun q t x => u q t (-x)) (fun q t x => uq q t (-x))
      (fun q t x => ut q t (-x)) :=
    ⟨fun x hx => h.diff _ hx, fun x hx => h.ut_pos _ hx, fun x hx => h.reach _ hx⟩
  have := h'.claim_3_single_crossing (θ := -θ) (θ' := -θ') (t := t) (t' := t')
    (fun q t x hx y hy hxy => hsm q t hy hx (neg_lt_neg hxy)) (by simpa using hθ)
    (by simpa using hθ') (neg_lt_neg hlt) hq (by simpa using hp)
  simpa using this

end AgentUtility

/-- Ordered types `0, 1, ..., N` with utilities `v i q t`: a type's preference for a larger output
is inherited, strictly, by all types with a smaller index. This is the single crossing property for
finitely many types. -/
def Crosses (v : ℕ → ℝ → ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ i j, i < j → j ≤ N → ∀ q t q' t', q < q' → v j q t ≤ v j q' t' → v i q t < v i q' t'

/-- **Finitely many types: local incentive constraints suffice** (Laffont-Martimort, p. 98). Let the
types `0, ..., N` have the single crossing property and utilities strictly increasing in the
transfer. A direct mechanism `(q, t)` satisfies all incentive constraints iff it satisfies those
between adjacent types; and then outputs are nonincreasing in the index. -/
theorem claim_3_finite_local_global {v : ℕ → ℝ → ℝ → ℝ} {N : ℕ} (hc : Crosses v N)
    (hm : ∀ i ≤ N, ∀ q, StrictMono (v i q)) (q t : ℕ → ℝ) :
    ((∀ i ≤ N, ∀ j ≤ N, v i (q j) (t j) ≤ v i (q i) (t i)) ↔
      ∀ i < N, v i (q (i + 1)) (t (i + 1)) ≤ v i (q i) (t i) ∧
        v (i + 1) (q i) (t i) ≤ v (i + 1) (q (i + 1)) (t (i + 1))) ∧
    ((∀ i ≤ N, ∀ j ≤ N, v i (q j) (t j) ≤ v i (q i) (t i)) →
      ∀ i j, i ≤ j → j ≤ N → q j ≤ q i) := by
  have mono : (∀ i < N, v i (q (i + 1)) (t (i + 1)) ≤ v i (q i) (t i) ∧
      v (i + 1) (q i) (t i) ≤ v (i + 1) (q (i + 1)) (t (i + 1))) →
      ∀ i < N, q (i + 1) ≤ q i := by
    intro h i hi
    by_contra hlt
    exact absurd (h i hi).1 (not_le.2
      (hc i (i + 1) i.lt_succ_self hi _ _ _ _ (not_le.1 hlt) (h i hi).2))
  have adj : (∀ i ≤ N, ∀ j ≤ N, v i (q j) (t j) ≤ v i (q i) (t i)) →
      ∀ i < N, v i (q (i + 1)) (t (i + 1)) ≤ v i (q i) (t i) ∧
        v (i + 1) (q i) (t i) ≤ v (i + 1) (q (i + 1)) (t (i + 1)) :=
    fun h i hi => ⟨h i hi.le _ hi, h _ hi i hi.le⟩
  refine ⟨⟨adj, fun h => ?_⟩, fun h i j hij hj => ?_⟩
  · have up : ∀ i j, i ≤ j → j ≤ N → v i (q j) (t j) ≤ v i (q i) (t i) := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hij ih =>
        intro hj
        refine le_trans ?_ (ih (Nat.le_of_succ_le hj))
        rcases hij.lt_or_eq with hlt | rfl
        · rcases (mono h j hj).lt_or_eq with hq | hq
          · exact (hc i j hlt (Nat.le_of_succ_le hj) _ _ _ _ hq (h j hj).1).le
          · have h1 := (h j hj).1
            rw [hq] at h1 ⊢
            exact (hm i (hij.trans (Nat.le_of_succ_le hj)) _).monotone
              ((hm j (Nat.le_of_succ_le hj) _).le_iff_le.1 h1)
        · exact (h i hj).1
    have down : ∀ k i, i + k ≤ N → v (i + k) (q i) (t i) ≤ v (i + k) (q (i + k)) (t (i + k)) := by
      intro k
      induction k with
      | zero => exact fun _ _ => le_rfl
      | succ k ih =>
        intro i hi
        have h2 := ih (i + 1) (by omega)
        have e : i + 1 + k = i + (k + 1) := by omega
        rw [e] at h2
        refine le_trans ?_ h2
        have hi' : i < N := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact (h i hi').2
        · rcases (mono h i hi').lt_or_eq with hq | hq
          · by_contra hcon
            exact absurd (h i hi').2 (not_le.2
              (hc (i + 1) (i + (k + 1)) (by omega) hi _ _ _ _ hq (not_le.1 hcon).le))
          · have h1 := (h i hi').2
            rw [hq] at h1 ⊢
            exact (hm _ hi _).monotone ((hm (i + 1) hi' _).le_iff_le.1 h1)
    intro i hi j hj
    rcases le_total i j with hij | hij
    · exact up i j hij hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      exact down k j hi
  · induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (mono (adj h) j hj).trans (ih (Nat.le_of_succ_le hj))

/-- **p. 99** (Laffont-Martimort). The utility `t - θ q` satisfies the standing assumptions, its
marginal rate of substitution is `-θ`, and `∂(U_q/U_t)/∂θ = -1`. -/
theorem linearUtility (Θ : Set ℝ) :
    AgentUtility Θ (fun q t θ => t - θ * q) (fun _ _ θ => -θ) (fun _ _ _ => 1) ∧
      (∀ q t θ, mrs (fun _ _ θ => -θ) (fun _ _ _ => 1) q t θ = -θ) ∧
      ∀ q t θ, HasDerivAt (mrs (fun _ _ θ => -θ) (fun _ _ _ => 1) q t) (-1) θ := by
  have e : ∀ q t : ℝ, mrs (fun _ _ θ => -θ) (fun _ _ _ => 1) q t = fun θ => -θ := by
    intro q t; funext θ; simp [mrs]
  refine ⟨⟨fun θ _ q t => ?_, fun _ _ _ _ => one_pos, fun θ _ q t q' =>
    ⟨t - θ * q + θ * q', by ring⟩⟩, fun q t θ => by rw [e], fun q t θ => ?_⟩
  · have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2 - θ * p.1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - θ • ContinuousLinearMap.fst ℝ ℝ ℝ) (q, t) :=
      hasStrictFDerivAt_snd.sub (hasStrictFDerivAt_fst.const_mul θ)
    convert h1 using 1
    ext <;> simp
  · rw [e]; exact hasDerivAt_neg θ

/-- The types `t - θ i q` with increasing marginal costs `θ 0 < ... < θ N` have the single crossing
property. -/
theorem linear_crosses {θ : ℕ → ℝ} {N : ℕ} (h : ∀ i j, i < j → j ≤ N → θ i < θ j) :
    Crosses (fun i q t => t - θ i * q) N := by
  intro i j hij hj q t q' t' hq hp
  have := mul_pos (sub_pos.2 (h i j hij hj)) (sub_pos.2 hq)
  simp only at hp ⊢
  nlinarith

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Spence-Mirrlees condition with a continuum of types

Laffont and Martimort, Appendix 3.2 (pp. 142-143). Types lie in `[a, b]` and `(q, t)` is a direct
mechanism that is continuous on `[a, b]` and differentiable in the interior.

* `equation_3_132`: the local first-order condition; `equation_3_133`: the local second-order
  condition, derived from global incentive compatibility; `equation_3_134`: its form in terms of
  `∂(U_q/U_t)/∂θ`, and its equivalence to `q̇ ≥ 0` under the Spence-Mirrlees condition (3.135).
* `equation_3_138`: the integral identities (3.137) and (3.138).
* `claim_3_continuum_local_global`: under the global Spence-Mirrlees condition, global incentive
  compatibility (3.136) holds iff the first-order condition holds and `q̇ ≥ 0`.
* `claim_3_linear_spence_mirrlees`: the remark on `θ u(q) + t`.

Corrections. In the unnumbered formula between (3.133) and (3.134) the sign of the second term
should be minus. The condition cited as (3.136) at the end of the argument on p. 143 is (3.135).
-/

namespace Incentives.ParticipationConstraints

open scoped Topology

/-- **(3.133)** (Laffont-Martimort, p. 142). Let `V τ θ` be the utility of type `θ` from the report
`τ`, `W = ∂V/∂τ` and `Z = ∂W/∂θ`. If near `θ₀` truth-telling is optimal for `θ₀` and the first-order
condition `W θ θ = 0` holds, and `Z` is continuous at `(θ₀, θ₀)`, then `Z θ₀ θ₀ ≥ 0`. For
`V τ θ = U(q(τ), t(τ), θ)` this is `U_qθ q̇ + U_tθ ṫ ≥ 0`. -/
theorem equation_3_133 {V W Z : ℝ → ℝ → ℝ} {θ₀ : ℝ}
    (hmax : ∀ᶠ τ in 𝓝 θ₀, V τ θ₀ ≤ V θ₀ θ₀) (hfoc : ∀ᶠ τ in 𝓝 θ₀, W τ τ = 0)
    (hV : ∀ᶠ τ in 𝓝 θ₀, HasDerivAt (fun s => V s θ₀) (W τ θ₀) τ)
    (hW : ∀ᶠ p in 𝓝 (θ₀, θ₀), HasDerivAt (fun θ => W p.1 θ) (Z p.1 p.2) p.2)
    (hZ : ContinuousAt (fun p : ℝ × ℝ => Z p.1 p.2) (θ₀, θ₀)) : 0 ≤ Z θ₀ θ₀ := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hW.and (hZ.eventually (gt_mem_nhds hneg)))
  obtain ⟨s, hs, hball2⟩ := Metric.eventually_nhds_iff.1 (hmax.and (hfoc.and hV))
  have hsub : ∀ x y, |x - θ₀| < r → |y - θ₀| < r → HasDerivAt (fun θ => W x θ) (Z x y) y ∧
      Z x y < 0 := fun x y hx hy => by
    refine hball (y := (x, y)) ?_
    rw [Prod.dist_eq]
    exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
  have hd : 0 < min r s / 2 := half_pos (lt_min hr hs)
  have b1 : min r s / 2 < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have b2 : min r s / 2 < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  set d := min r s / 2
  -- `W τ θ₀ > 0` for `τ` slightly above `θ₀`
  have hpos : ∀ τ, θ₀ < τ → τ ≤ θ₀ + d → 0 < W τ θ₀ := by
    intro τ h1 h2
    have hτ : |τ - θ₀| < r := by rw [abs_of_pos (sub_pos.2 h1)]; linarith
    have hin : ∀ y ∈ Set.Icc θ₀ τ, |y - θ₀| < r := fun y hy => by
      rw [abs_of_nonneg (sub_nonneg.2 hy.1)]; linarith [hy.2]
    have ha : StrictAntiOn (fun θ => W τ θ) (Set.Icc θ₀ τ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy =>
        (hsub τ y hτ (hin y hy)).1.continuousAt.continuousWithinAt) fun y hy => ?_
      have hy' := interior_subset hy
      rw [(hsub τ y hτ (hin y hy')).1.deriv]
      exact (hsub τ y hτ (hin y hy')).2
    have h3 := ha ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
    have h4 := (hball2 (y := τ) (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith)).2.1
    simp only at h3
    rwa [h4] at h3
  have hin : ∀ y ∈ Set.Icc θ₀ (θ₀ + d), dist y θ₀ < s := fun y hy => by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]; linarith [hy.2]
  have hm : StrictMonoOn (fun τ => V τ θ₀) (Set.Icc θ₀ (θ₀ + d)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy =>
      (hball2 (hin y hy)).2.2.continuousAt.continuousWithinAt) fun y hy => ?_
    rw [(hball2 (hin y (interior_subset hy))).2.2.deriv]
    rw [interior_Icc] at hy
    exact hpos y hy.1 hy.2.le
  have h5 := hm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θ₀ < θ₀ + d by linarith)
  exact absurd (hball2 (hin (θ₀ + d) ⟨by linarith, le_rfl⟩)).1 (not_le.2 h5)

/-- **(3.134)** (Laffont-Martimort, p. 142). At a point where the first-order condition (3.132)
holds, the left-hand side of (3.133) equals `q̇ U_t ∂(U_q/U_t)/∂θ`; under the Spence-Mirrlees
condition (3.135) at that point, (3.133) is equivalent to `q̇ ≥ 0`. -/
theorem equation_3_134 {uq ut : ℝ → ℝ → ℝ → ℝ} {q t θ uqθ utθ dq dt : ℝ} (hpos : 0 < ut q t θ)
    (h1 : HasDerivAt (fun x => uq q t x) uqθ θ) (h2 : HasDerivAt (fun x => ut q t x) utθ θ)
    (hfoc : uq q t θ * dq + ut q t θ * dt = 0) :
    ∃ D, HasDerivAt (mrs uq ut q t) D θ ∧
      uqθ * dq + utθ * dt = dq * (uqθ - utθ * (uq q t θ / ut q t θ)) ∧
      uqθ * dq + utθ * dt = dq * (ut q t θ * D) ∧
      (0 < D → (0 ≤ uqθ * dq + utθ * dt ↔ 0 ≤ dq)) := by
  have hd := h1.div h2 hpos.ne'
  have e0 : dt = -(uq q t θ / ut q t θ) * dq := by
    field_simp; linarith
  have e1 : uqθ * dq + utθ * dt = dq * (ut q t θ *
      ((uqθ * ut q t θ - uq q t θ * utθ) / ut q t θ ^ 2)) := by
    rw [e0]; field_simp; ring
  refine ⟨_, hd, by rw [e0]; ring, e1, fun hD => ?_⟩
  rw [e1]
  exact mul_nonneg_iff_of_pos_right (mul_pos hpos hD)

namespace AgentUtility

variable {u uq ut : ℝ → ℝ → ℝ → ℝ} {a b : ℝ} {q t q' t' : ℝ → ℝ}

/-- **(3.132)** (Laffont-Martimort, p. 142): the first-order condition of an interior type. -/
theorem equation_3_132 (h : AgentUtility (Set.Icc a b) u uq ut) {θ : ℝ} (hθ : θ ∈ Set.Ioo a b)
    (hq : HasDerivAt q (q' θ) θ) (ht : HasDerivAt t (t' θ) θ)
    (hic : ∀ τ ∈ Set.Icc a b, u (q τ) (t τ) θ ≤ u (q θ) (t θ) θ) :
    uq (q θ) (t θ) θ * q' θ + ut (q θ) (t θ) θ * t' θ = 0 := by
  have hl : IsLocalMax (fun s => u (q s) (t s) θ) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with τ hτ using hic τ ⟨hτ.1.le, hτ.2.le⟩
  have hd := h.path_deriv ⟨hθ.1.le, hθ.2.le⟩ (A := Set.univ) hq.hasDerivWithinAt ht.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at hd
  exact hl.hasDerivAt_eq_zero hd

/-- The derivative of the utility of type `θ` in the report `τ`, when the first-order condition
holds at `τ`: the integrand of (3.138). -/
theorem report_deriv (h : AgentUtility (Set.Icc a b) u uq ut) {θ τ : ℝ} (hθ : θ ∈ Set.Icc a b)
    (hτ : τ ∈ Set.Icc a b) (hq : HasDerivAt q (q' τ) τ) (ht : HasDerivAt t (t' τ) τ)
    (hfoc : uq (q τ) (t τ) τ * q' τ + ut (q τ) (t τ) τ * t' τ = 0) :
    HasDerivAt (fun s => u (q s) (t s) θ) (q' τ * ut (q τ) (t τ) θ *
      (mrs uq ut (q τ) (t τ) θ - mrs uq ut (q τ) (t τ) τ)) τ := by
  have hd := h.path_deriv hθ (A := Set.univ) hq.hasDerivWithinAt ht.hasDerivWithinAt
  rw [hasDerivWithinAt_univ] at hd
  refine hd.congr_deriv ?_
  have p1 := h.ut_pos θ hθ (q τ) (t τ)
  have p2 := h.ut_pos τ hτ (q τ) (t τ)
  have e : t' τ = -(uq (q τ) (t τ) τ / ut (q τ) (t τ) τ) * q' τ := by field_simp; linarith
  rw [e]
  unfold mrs
  field_simp
  ring

/-- **(3.137) and (3.138)** (Laffont-Martimort, p. 142). The gain of type `θ` from the truth over
the report `σ` is the integral of the marginal utility of the report. Here `(q, t)` is continuously
differentiable and `U_q(·, ·, θ)`, `U_t(·, ·, θ)` are continuous. -/
theorem equation_3_138 (h : AgentUtility (Set.Icc a b) u uq ut) {θ σ : ℝ} (hθ : θ ∈ Set.Icc a b)
    (hσ : σ ∈ Set.Icc a b) (hq : ∀ τ ∈ Set.Icc a b, HasDerivAt q (q' τ) τ)
    (ht : ∀ τ ∈ Set.Icc a b, HasDerivAt t (t' τ) τ) (hq' : ContinuousOn q' (Set.Icc a b))
    (ht' : ContinuousOn t' (Set.Icc a b)) (cq : Continuous fun p : ℝ × ℝ => uq p.1 p.2 θ)
    (ct : Continuous fun p : ℝ × ℝ => ut p.1 p.2 θ)
    (hfoc : ∀ τ ∈ Set.Icc a b, uq (q τ) (t τ) τ * q' τ + ut (q τ) (t τ) τ * t' τ = 0) :
    u (q θ) (t θ) θ - u (q σ) (t σ) θ =
        ∫ τ in σ..θ, (uq (q τ) (t τ) θ * q' τ + ut (q τ) (t τ) θ * t' τ) ∧
      u (q θ) (t θ) θ - u (q σ) (t σ) θ = ∫ τ in σ..θ, q' τ * ut (q τ) (t τ) θ *
        (mrs uq ut (q τ) (t τ) θ - mrs uq ut (q τ) (t τ) τ) := by
  have hsub : Set.uIcc σ θ ⊆ Set.Icc a b := Set.uIcc_subset_Icc hσ hθ
  have hqc : ContinuousOn q (Set.uIcc σ θ) := fun τ hτ =>
    (hq τ (hsub hτ)).continuousAt.continuousWithinAt
  have htc : ContinuousOn t (Set.uIcc σ θ) := fun τ hτ =>
    (ht τ (hsub hτ)).continuousAt.continuousWithinAt
  have hint : ContinuousOn (fun τ => uq (q τ) (t τ) θ * q' τ + ut (q τ) (t τ) θ * t' τ)
      (Set.uIcc σ θ) :=
    ((cq.comp_continuousOn (hqc.prodMk htc)).mul (hq'.mono hsub)).add
      ((ct.comp_continuousOn (hqc.prodMk htc)).mul (ht'.mono hsub))
  have hd : ∀ τ ∈ Set.uIcc σ θ, HasDerivAt (fun s => u (q s) (t s) θ)
      (uq (q τ) (t τ) θ * q' τ + ut (q τ) (t τ) θ * t' τ) τ := fun τ hτ => by
    have := h.path_deriv hθ (A := Set.univ) (hq τ (hsub hτ)).hasDerivWithinAt
      (ht τ (hsub hτ)).hasDerivWithinAt
    rwa [hasDerivWithinAt_univ] at this
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint.intervalIntegrable
  refine ⟨h1.symm, h1.symm.trans (intervalIntegral.integral_congr fun τ hτ => ?_)⟩
  exact (hd τ hτ).unique (h.report_deriv hθ (hsub hτ) (hq τ (hsub hτ)) (ht τ (hsub hτ))
    (hfoc τ (hsub hτ)))

/-- **Global incentive compatibility, (3.136) and (3.139)** (Laffont-Martimort, pp. 142-143). Under
the Spence-Mirrlees condition at every `(q, t, θ)`, a mechanism that is continuous on `[a, b]` and
differentiable in the interior is incentive compatible iff the first-order condition (3.132) holds
and `q̇ ≥ 0`. -/
theorem claim_3_continuum_local_global (h : AgentUtility (Set.Icc a b) u uq ut)
    (hsm : ∀ q t, StrictMonoOn (mrs uq ut q t) (Set.Icc a b)) (hqc : ContinuousOn q (Set.Icc a b))
    (htc : ContinuousOn t (Set.Icc a b)) (hq : ∀ τ ∈ Set.Ioo a b, HasDerivAt q (q' τ) τ)
    (ht : ∀ τ ∈ Set.Ioo a b, HasDerivAt t (t' τ) τ) :
    (∀ θ ∈ Set.Icc a b, ∀ τ ∈ Set.Icc a b, u (q τ) (t τ) θ ≤ u (q θ) (t θ) θ) ↔
      ∀ θ ∈ Set.Ioo a b, uq (q θ) (t θ) θ * q' θ + ut (q θ) (t θ) θ * t' θ = 0 ∧ 0 ≤ q' θ := by
  constructor
  · intro hic θ hθ
    refine ⟨h.equation_3_132 hθ (hq θ hθ) (ht θ hθ) (hic θ ⟨hθ.1.le, hθ.2.le⟩), ?_⟩
    have hm : MonotoneOn q (Set.Icc a b) := by
      intro x hx y hy hxy
      rcases hxy.lt_or_eq with hlt | rfl
      · by_contra hcon
        rw [not_le] at hcon
        exact absurd (h.claim_3_single_crossing hsm hx hy hlt hcon (hic x hx y hy))
          (not_lt.2 (hic y hy x hx))
      · exact le_rfl
    have hw := (hasDerivAt_iff_tendsto_slope.1 (hq θ hθ)).mono_left
      (nhdsWithin_mono (s := Set.Ioi θ) _ fun y hy => ne_of_gt hy)
    refine ge_of_tendsto hw ?_
    filter_upwards [Ioo_mem_nhdsGT hθ.2] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hm ⟨hθ.1.le, hθ.2.le⟩ ⟨hθ.1.le.trans hy.1.le, hy.2.le⟩ hy.1.le))
      (sub_nonneg.2 hy.1.le)
  · intro hloc θ hθ τ hτ
    have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s => u (q s) (t s) θ) (q' s * ut (q s) (t s) θ *
        (mrs uq ut (q s) (t s) θ - mrs uq ut (q s) (t s) s)) s := fun s hs =>
      h.report_deriv hθ ⟨hs.1.le, hs.2.le⟩ (hq s hs) (ht s hs) (hloc s hs).1
    have hcont : ContinuousOn (fun s => u (q s) (t s) θ) (Set.Icc a b) := by
      have : Continuous fun p : ℝ × ℝ => u p.1 p.2 θ := continuous_iff_continuousAt.2 fun p =>
        (h.diff θ hθ p.1 p.2).hasFDerivAt.continuousAt
      exact this.comp_continuousOn (hqc.prodMk htc)
    rcases le_total τ θ with hle | hle
    · have hsub : Set.Icc τ θ ⊆ Set.Icc a b := Set.Icc_subset_Icc hτ.1 hθ.2
      have hin : ∀ s ∈ interior (Set.Icc τ θ), s ∈ Set.Ioo a b ∧ s < θ := fun s hs => by
        rw [interior_Icc] at hs
        exact ⟨⟨hτ.1.trans_lt hs.1, hs.2.trans_le hθ.2⟩, hs.2⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ θ) (hcont.mono hsub) (fun s hs =>
        (hd s (hin s hs).1).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      obtain ⟨h1, h2⟩ := hin s hs
      rw [(hd s h1).deriv]
      exact mul_nonneg (mul_nonneg (hloc s h1).2 (h.ut_pos θ hθ _ _).le)
        (sub_nonneg.2 (hsm _ _ ⟨h1.1.le, h1.2.le⟩ hθ h2).le)
    · have hsub : Set.Icc θ τ ⊆ Set.Icc a b := Set.Icc_subset_Icc hθ.1 hτ.2
      have hin : ∀ s ∈ interior (Set.Icc θ τ), s ∈ Set.Ioo a b ∧ θ < s := fun s hs => by
        rw [interior_Icc] at hs
        exact ⟨⟨hθ.1.trans_lt hs.1, hs.2.trans_le hτ.2⟩, hs.1⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc θ τ) (hcont.mono hsub) (fun s hs =>
        (hd s (hin s hs).1).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      obtain ⟨h1, h2⟩ := hin s hs
      rw [(hd s h1).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hloc s h1).2 (h.ut_pos θ hθ _ _).le)
        (sub_nonpos.2 (hsm _ _ hθ ⟨h1.1.le, h1.2.le⟩ h2).le)

end AgentUtility

/-- **The remark on utilities linear in `θ`** (Laffont-Martimort, p. 143). For `θ v(q) + t` the
derivative `∂(U_q/U_t)/∂θ` at `(q(τ), t(τ), θ)` is `v'(q(τ))` for every `θ`; so the condition at the
true types, `τ = θ`, is the same as the condition at all pairs `(τ, θ)`. -/
theorem claim_3_linear_spence_mirrlees (v' q t : ℝ → ℝ) (Θ : Set ℝ) :
    (∀ x y θ, HasDerivAt (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) x y) (v' x) θ) ∧
      ((∀ θ ∈ Θ, 0 < deriv (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) (q θ) (t θ)) θ) ↔
        ∀ τ ∈ Θ, ∀ θ ∈ Θ,
          0 < deriv (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) (q τ) (t τ)) θ) := by
  have hd : ∀ x y θ, HasDerivAt (mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) x y) (v' x) θ := by
    intro x y θ
    have e : mrs (fun q _ θ => θ * v' q) (fun _ _ _ => 1) x y = fun θ => θ * v' x := by
      funext θ; simp [mrs]
    rw [e]
    simpa using (hasDerivAt_id' θ).mul_const (v' x)
  refine ⟨hd, ?_, fun h θ hθ => h θ hθ θ hθ⟩
  intro h τ hτ θ _
  have := h τ hτ
  rw [(hd _ _ _).deriv] at this ⊢
  exact this

/-- Concrete instance: the utility `θ q + t` on the types `[0, 1]` satisfies all the assumptions,
and the mechanism `q(θ) = θ`, `t(θ) = -θ²/2` is incentive compatible. -/
theorem claim_3_continuum_instance :
    AgentUtility (Set.Icc 0 1) (fun q t θ => θ * q + t) (fun _ _ θ => θ) (fun _ _ _ => 1) ∧
      (∀ q t, StrictMonoOn (mrs (fun _ _ θ => θ) (fun _ _ _ => 1) q t) (Set.Icc 0 1)) ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        θ * τ + -(τ ^ 2 / 2) ≤ θ * θ + -(θ ^ 2 / 2) := by
  have h : AgentUtility (Set.Icc 0 1) (fun q t θ => θ * q + t) (fun _ _ θ => θ)
      (fun _ _ _ => 1) := by
    refine ⟨fun θ _ q t => ?_, fun _ _ _ _ => one_pos, fun θ _ q t q' =>
      ⟨θ * q + t - θ * q', by ring⟩⟩
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => θ * p.1 + p.2)
        (θ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (q, t) :=
      (hasStrictFDerivAt_fst.const_mul θ).add hasStrictFDerivAt_snd
    rw [one_smul]
    exact h1
  have hs : ∀ q t, StrictMonoOn (mrs (fun _ _ θ => θ) (fun _ _ _ => 1) q t) (Set.Icc 0 1) :=
    fun q t x _ y _ hxy => by simpa [mrs] using hxy
  refine ⟨h, hs, ?_⟩
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => -(τ ^ 2 / 2)) (-τ) τ := fun τ => by
    have := ((hasDerivAt_pow 2 τ).div_const 2).neg
    exact this.congr_deriv (by push_cast; ring)
  exact (h.claim_3_continuum_local_global hs (q := fun τ => τ) (t := fun τ => -(τ ^ 2 / 2))
    (q' := fun _ => 1) (t' := fun τ => -τ) (by fun_prop) (by fun_prop)
    (fun τ _ => hasDerivAt_id' τ) fun τ _ => hd τ).2 fun θ _ => ⟨by ring, zero_le_one⟩

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Any finite number of types

Laffont and Martimort, pp. 97-98: the features of the three-type optimum "hold for any number of
types", and the remark on the monotone hazard rate property with `n` types. Types are `0, ..., N`,
with increasing marginal costs `θ i` (not necessarily equally spaced) and probabilities `ν i > 0`.

* `ManyTypeModel.claim_3_many_optimal_iff`: a menu is optimal among all menus with nonnegative
  outputs satisfying all incentive and participation constraints iff its rents are
  `∑_{j > i} (θ j - θ (j-1)) q j` and its outputs are nonincreasing and maximise the expected
  virtual surplus among nonincreasing outputs. `claim_3_many_exists`: such a menu exists and its
  outputs are unique.
* `claim_3_many_features`: no distortion for the most efficient type, a strict downward distortion
  for all others, whether or not there is bunching, no rent for the least efficient type, all local
  upward constraints bind.
* `claim_3_many_hazard`: under the monotone hazard rate property and equal spacing there is no
  bunching: every output solves its own first-order condition.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **p. 98** (Laffont-Martimort). A finite number of types `0, ..., N` with marginal costs
`θ 0 < ... < θ N` and probabilities `ν i > 0`. -/
structure ManyTypeModel where
  S : ℝ → ℝ
  S' : ℝ → ℝ
  N : ℕ
  θ : ℕ → ℝ
  ν : ℕ → ℝ
  conc : ConcaveFn S S'
  θ_lt : ∀ i < N, θ i < θ (i + 1)
  ν_pos : ∀ i ≤ N, 0 < ν i
  sum_eq : ∑ i ∈ Finset.range (N + 1), ν i = 1
  attain : ∃ b, 0 < b ∧ S' b < θ 0

namespace ManyTypeModel

variable (M : ManyTypeModel)

/-- `Pr(θ < θ i)`, the probability of the types more efficient than `i`. -/
def cum (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, M.ν k

/-- The cost difference between type `i` and the next more efficient type. -/
def step (i : ℕ) : ℝ := M.θ i - M.θ (i - 1)

/-- The virtual cost `θ i + Pr(θ < θ i)/Pr(θ = θ i) (θ i - θ (i-1))`. -/
noncomputable def virt (i : ℕ) : ℝ := M.θ i + M.cum i / M.ν i * M.step i

/-- The rent of type `i` when all local upward constraints and the participation constraint of the
least efficient type bind. -/
def rent (q : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.Ioc i M.N, M.step j * q j

/-- Nonnegative outputs, all incentive constraints, all participation constraints, for a direct
mechanism `m = (q, t)`. -/
def Feasible (m : (ℕ → ℝ) × (ℕ → ℝ)) : Prop :=
  (∀ i ≤ M.N, 0 ≤ m.1 i) ∧
    (∀ i ≤ M.N, ∀ j ≤ M.N, m.2 j - M.θ i * m.1 j ≤ m.2 i - M.θ i * m.1 i) ∧
      ∀ i ≤ M.N, 0 ≤ m.2 i - M.θ i * m.1 i

/-- The principal's expected payoff. -/
def payoff (m : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (M.N + 1), M.ν i * (M.S (m.1 i) - m.2 i)

/-- Admissible output profiles: nonnegative and nonincreasing. -/
def Adm (q : ℕ → ℝ) : Prop := (∀ i ≤ M.N, 0 ≤ q i) ∧ ∀ i j, i ≤ j → j ≤ M.N → q j ≤ q i

/-- The expected virtual surplus of an output profile. -/
noncomputable def value (q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M.N + 1), M.ν i * (M.S (q i) - M.virt i * q i)

variable {M}

theorem mem_range {i : ℕ} : i ∈ Finset.range (M.N + 1) ↔ i ≤ M.N := by
  rw [Finset.mem_range]; omega

theorem θ_strict {i j : ℕ} (hij : i < j) (hj : j ≤ M.N) : M.θ i < M.θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact M.θ_lt i hj
  | succ j hij ih => exact (ih (Nat.le_of_succ_le hj)).trans (M.θ_lt j hj)

theorem θ_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M.N) : M.θ i ≤ M.θ j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (θ_strict h hj).le
  · exact le_rfl

theorem step_pos {i : ℕ} (h0 : 0 < i) (hi : i ≤ M.N) : 0 < M.step i :=
  sub_pos.2 (θ_strict (by omega) hi)

theorem cum_pos {i : ℕ} (h0 : 0 < i) (hi : i ≤ M.N) : 0 < M.cum i :=
  Finset.sum_pos (fun k hk => M.ν_pos k (by rw [Finset.mem_range] at hk; omega))
    ⟨0, Finset.mem_range.2 h0⟩

theorem cum_zero : M.cum 0 = 0 := Finset.sum_range_zero _

theorem virt_zero : M.virt 0 = M.θ 0 := by simp [virt, cum_zero]

theorem θ_lt_virt {i : ℕ} (h0 : 0 < i) (hi : i ≤ M.N) : M.θ i < M.virt i := by
  have := mul_pos (div_pos (cum_pos h0 hi) (M.ν_pos i hi)) (step_pos h0 hi)
  unfold virt; linarith

theorem θ_le_virt {i : ℕ} (hi : i ≤ M.N) : M.θ i ≤ M.virt i := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact virt_zero.ge
  · exact (θ_lt_virt h hi).le

theorem attain_of_le {c : ℝ} (hc : M.θ 0 ≤ c) : ∃ b, 0 < b ∧ M.S' b < c :=
  M.attain.imp fun _ h => ⟨h.1, h.2.trans_le hc⟩

theorem rent_succ {q : ℕ → ℝ} {i : ℕ} (hi : i < M.N) :
    M.rent q i = M.rent q (i + 1) + M.step (i + 1) * q (i + 1) := by
  unfold rent
  rw [← Finset.sum_Ioc_consecutive _ i.le_succ hi, Nat.Ioc_succ_singleton, Finset.sum_singleton]
  ring

theorem rent_last {q : ℕ → ℝ} : M.rent q M.N = 0 := by simp [rent]

/-- Exchanging the order of summation: the expected rent is the sum of `Pr(θ < θ j)` times the
marginal rents. -/
theorem expected_rent (q : ℕ → ℝ) : ∑ i ∈ Finset.range (M.N + 1), M.ν i * M.rent q i =
    ∑ j ∈ Finset.range (M.N + 1), M.cum j * (M.step j * q j) := by
  simp only [rent, cum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm' fun i j => ?_
  simp only [Finset.mem_range, Finset.mem_Ioc]
  omega

/-- In a feasible menu rents are at least `rent`. -/
theorem rent_le {m : (ℕ → ℝ) × (ℕ → ℝ)} (h : M.Feasible m) {i : ℕ} (hi : i ≤ M.N) :
    M.rent m.1 i ≤ m.2 i - M.θ i * m.1 i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  induction k generalizing i with
  | zero => obtain rfl : i = M.N := by omega
            rw [rent_last]; exact h.2.2 _ le_rfl
  | succ k ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have h2 := h.2.1 i hi (i + 1) (by omega)
    rw [rent_succ (by omega)]
    have e : M.step (i + 1) = M.θ (i + 1) - M.θ i := rfl
    rw [e]; linarith

/-- The payoff of a feasible menu is at most the expected virtual surplus of its outputs, with
equality only if all rents are the minimal ones. -/
theorem payoff_le {m : (ℕ → ℝ) × (ℕ → ℝ)} (h : M.Feasible m) : M.payoff m ≤ M.value m.1 ∧
    (M.value m.1 ≤ M.payoff m → ∀ i ≤ M.N, m.2 i - M.θ i * m.1 i = M.rent m.1 i) := by
  have e : M.value m.1 - M.payoff m =
      ∑ i ∈ Finset.range (M.N + 1), M.ν i * (m.2 i - M.θ i * m.1 i - M.rent m.1 i) := by
    have h1 : ∑ i ∈ Finset.range (M.N + 1), M.ν i * (m.2 i - M.θ i * m.1 i - M.rent m.1 i) =
        ∑ i ∈ Finset.range (M.N + 1), M.ν i * (m.2 i - M.θ i * m.1 i) -
          ∑ i ∈ Finset.range (M.N + 1), M.ν i * M.rent m.1 i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, expected_rent, value, payoff, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (M.ν_pos i (mem_range.1 hi)).ne'
    unfold virt; field_simp; ring
  have hn : ∀ i ∈ Finset.range (M.N + 1),
      0 ≤ M.ν i * (m.2 i - M.θ i * m.1 i - M.rent m.1 i) := fun i hi =>
    mul_nonneg (M.ν_pos i (mem_range.1 hi)).le (sub_nonneg.2 (rent_le h (mem_range.1 hi)))
  have hs := Finset.sum_nonneg hn
  refine ⟨by linarith, fun he i hi => ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (by linarith) i (mem_range.2 hi)
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (M.ν_pos i hi).ne')

/-- Outputs of a feasible menu are admissible. -/
theorem adm_of_feasible {m : (ℕ → ℝ) × (ℕ → ℝ)} (h : M.Feasible m) : M.Adm m.1 :=
  ⟨h.1, (claim_3_finite_local_global (linear_crosses fun _ _ hij hj => θ_strict hij hj)
    (fun _ _ _ _ _ hxy => sub_lt_sub_right hxy _) m.1 m.2).2 h.2.1⟩

variable (M) in
/-- The menu with outputs `q` and minimal rents. -/
def menu (q : ℕ → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) := (q, fun i => M.θ i * q i + M.rent q i)

theorem rent_nonneg {q : ℕ → ℝ} (hq : M.Adm q) (i : ℕ) : 0 ≤ M.rent q i :=
  Finset.sum_nonneg fun j hj => by
    rw [Finset.mem_Ioc] at hj
    exact mul_nonneg (step_pos (by omega) hj.2).le (hq.1 j hj.2)

/-- Every admissible output profile is implementable with the minimal rents. -/
theorem menu_feasible {q : ℕ → ℝ} (hq : M.Adm q) :
    M.Feasible (M.menu q) ∧ M.payoff (M.menu q) = M.value q := by
  have hf : M.Feasible (M.menu q) := by
    refine ⟨hq.1, (claim_3_finite_local_global (linear_crosses fun _ _ hij hj => θ_strict hij hj)
      (fun _ _ _ _ _ hxy => sub_lt_sub_right hxy _) _ _).1.2 fun i hi => ?_, fun i hi => ?_⟩
    · have h1 := rent_succ (q := q) hi
      have h2 : M.step (i + 1) = M.θ (i + 1) - M.θ i := rfl
      have h3 := mul_nonneg (step_pos i.succ_pos hi).le (sub_nonneg.2 (hq.2 i (i + 1) i.le_succ hi))
      rw [h2] at h1 h3
      simp only [menu]
      constructor <;> linarith
    · simp only [menu]
      have := rent_nonneg hq i
      linarith
  refine ⟨hf, le_antisymm (payoff_le hf).1 ?_⟩
  have h1 : M.payoff (M.menu q) = ∑ i ∈ Finset.range (M.N + 1),
      M.ν i * (M.S (q i) - M.θ i * q i) - ∑ i ∈ Finset.range (M.N + 1), M.ν i * M.rent q i := by
    rw [payoff, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [menu]; ring
  rw [h1, expected_rent, value, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i hi => ?_).le
  have := (M.ν_pos i (mem_range.1 hi)).ne'
  unfold virt; field_simp; ring

/-- **The optimal contract with any number of types** (Laffont-Martimort, pp. 97-98). A menu is
optimal among all feasible menus iff it is feasible, its outputs maximise the expected virtual
surplus over the nonincreasing profiles, and every type gets exactly the rent
`∑_{j > i} (θ j - θ (j-1)) q j`. -/
theorem claim_3_many_optimal_iff {m : (ℕ → ℝ) × (ℕ → ℝ)} :
    IsBest M.Feasible M.payoff m ↔ IsBest M.Adm M.value m.1 ∧
      ∀ i ≤ M.N, m.2 i - M.θ i * m.1 i = M.rent m.1 i := by
  constructor
  · intro h
    have ha := adm_of_feasible h.1
    have h1 := h.2 _ (menu_feasible ha).1
    rw [(menu_feasible ha).2] at h1
    refine ⟨⟨ha, fun q hq => ?_⟩, (payoff_le h.1).2 h1⟩
    have h2 := h.2 _ (menu_feasible hq).1
    rw [(menu_feasible hq).2] at h2
    exact h2.trans (payoff_le h.1).1
  · rintro ⟨h1, h2⟩
    have hf := menu_feasible h1.1
    have e : ∀ i ≤ M.N, m.2 i = (M.menu m.1).2 i := fun i hi => by
      simp only [menu]; linarith [h2 i hi]
    have hm : M.Feasible m := by
      refine ⟨h1.1.1, fun i hi j hj => ?_, fun i hi => ?_⟩
      · rw [e i hi, e j hj]; exact hf.1.2.1 i hi j hj
      · rw [e i hi]; exact hf.1.2.2 i hi
    have hp : M.payoff m = M.value m.1 := by
      rw [← hf.2]
      exact Finset.sum_congr rfl fun i hi => by rw [e i (mem_range.1 hi)]; rfl
    refine ⟨hm, fun m' hm' => ?_⟩
    rw [hp]
    exact (payoff_le hm').1.trans (h1.2 _ (adm_of_feasible hm'))

/-- Capping the outputs of the types `≥ i₀` at the output for a cost `c` below all their virtual
costs keeps the profile admissible and does not reduce the expected virtual surplus; it increases
it strictly if the cap is binding for some type. -/
theorem cap_value {q : ℕ → ℝ} (hq : M.Adm q) {i₀ : ℕ} {c L : ℝ}
    (hL : OutputMax (fun x => M.S x - c * x) L)
    (hc : ∀ j, i₀ ≤ j → j ≤ M.N → c ≤ M.virt j) :
    ∃ q', M.Adm q' ∧ (∀ j, i₀ ≤ j → q' j ≤ L) ∧ M.value q ≤ M.value q' ∧
      (∀ j, i₀ ≤ j → j ≤ M.N → L < q j → M.value q < M.value q') := by
  classical
  refine ⟨fun j => if i₀ ≤ j then min (q j) L else q j, ⟨fun i hi => ?_, fun i j hij hj => ?_⟩,
    fun j hj => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_min (hq.1 i hi) hL.1
    · exact hq.1 i hi
  · have h1 := hq.2 i j hij hj
    dsimp only
    split_ifs with h2 h3 h3
    · exact min_le_min_right _ h1
    · exact (min_le_left _ _).trans h1
    · omega
    · exact h1
  · simp only [hj, ite_true]; exact min_le_right _ _
  · have term : ∀ j ≤ M.N, M.ν j * (M.S (q j) - M.virt j * q j) ≤
        M.ν j * (M.S (if i₀ ≤ j then min (q j) L else q j) -
          M.virt j * (if i₀ ≤ j then min (q j) L else q j)) ∧
        (i₀ ≤ j → L < q j → M.ν j * (M.S (q j) - M.virt j * q j) <
          M.ν j * (M.S (if i₀ ≤ j then min (q j) L else q j) -
            M.virt j * (if i₀ ≤ j then min (q j) L else q j))) := by
      intro j hj
      by_cases h : i₀ ≤ j
      · simp only [h, ite_true]
        rcases le_or_gt (q j) L with h1 | h1
        · rw [min_eq_left h1]; exact ⟨le_rfl, fun _ h2 => absurd h2 (not_lt.2 h1)⟩
        · rw [min_eq_right h1.le]
          have h2 := conc_strict M.conc hL (hq.1 j hj) h1.ne'
          have h3 := mul_nonneg (sub_nonneg.2 (hc j h hj)) (sub_pos.2 h1).le
          have h4 : M.S (q j) - M.virt j * q j < M.S L - M.virt j * L := by linarith
          have h5 := mul_lt_mul_of_pos_left h4 (M.ν_pos j hj)
          exact ⟨h5.le, fun _ _ => h5⟩
      · simp only [h, ite_false]; exact ⟨le_rfl, fun h2 => h2.elim⟩
    refine ⟨Finset.sum_le_sum fun j hj => (term j (mem_range.1 hj)).1, fun j h1 h2 h3 => ?_⟩
    exact Finset.sum_lt_sum (fun j hj => (term j (mem_range.1 hj)).1)
      ⟨j, mem_range.2 h2, (term j h2).2 h1 h3⟩

/-- **Existence and uniqueness with any number of types**: there is an optimal menu, and any two
optimal menus have the same outputs and transfers for all types. -/
theorem claim_3_many_exists : (∃ m, IsBest M.Feasible M.payoff m) ∧
    ∀ m m', IsBest M.Feasible M.payoff m → IsBest M.Feasible M.payoff m' →
      ∀ i ≤ M.N, m.1 i = m'.1 i ∧ m.2 i = m'.2 i := by
  have hL := conc_spec M.conc M.attain
  constructor
  · set L := output M.S (M.θ 0)
    let K : Set (ℕ → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 L) ∩
      {q | ∀ i j, i ≤ j → j ≤ M.N → q j ≤ q i}
    have hK : IsCompact K := by
      refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (continuous_apply j) (continuous_apply i)
    have hne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hL.1⟩, fun _ _ _ _ => le_rfl⟩
    have hcont : ContinuousOn M.value K := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
      · exact M.conc.cont.comp (continuous_apply i).continuousOn fun q hq =>
          (hq.1 i (Set.mem_univ i)).1
      · exact (continuous_const.mul (continuous_apply i)).continuousOn
    obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hcont
    have hqa : M.Adm q := ⟨fun i _ => (hq.1 i (Set.mem_univ i)).1, hq.2⟩
    refine ⟨M.menu q, claim_3_many_optimal_iff.2 ⟨⟨hqa, fun p hp => ?_⟩, fun i _ => ?_⟩⟩
    · obtain ⟨p', hp', h1, h2, -⟩ := cap_value (i₀ := 0) hp hL fun j _ hj =>
        (θ_mono j.zero_le hj).trans (θ_le_virt hj)
      refine h2.trans ?_
      classical
      have e : M.value p' = M.value fun i => if i ≤ M.N then p' i else 0 :=
        Finset.sum_congr rfl fun i hi => by simp only [mem_range.1 hi, ite_true]
      rw [e]
      refine hmax ⟨fun i _ => ?_, fun i j hij hj => ?_⟩
      · dsimp only; split_ifs with h
        · exact ⟨hp'.1 i h, h1 i i.zero_le⟩
        · exact ⟨le_rfl, hL.1⟩
      · simp only [hj, hij.trans hj, ite_true]; exact hp'.2 i j hij hj
    · simp only [menu]; ring
  · intro m m' hm hm'
    obtain ⟨⟨a1, a2⟩, a3⟩ := claim_3_many_optimal_iff.1 hm
    obtain ⟨⟨b1, b2⟩, b3⟩ := claim_3_many_optimal_iff.1 hm'
    have hq : ∀ i ≤ M.N, m.1 i = m'.1 i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k, hk, hne⟩ := hcon
      have hadm : M.Adm fun i => 1 / 2 * m.1 i + 1 / 2 * m'.1 i :=
        ⟨fun i hi => by linarith [a1.1 i hi, b1.1 i hi],
          fun i j hij hj => by linarith [a1.2 i j hij hj, b1.2 i j hij hj]⟩
      have hs := M.conc.strictConcaveOn
      have term : ∀ i ≤ M.N, 1 / 2 * (M.ν i * (M.S (m.1 i) - M.virt i * m.1 i)) +
          1 / 2 * (M.ν i * (M.S (m'.1 i) - M.virt i * m'.1 i)) ≤
          M.ν i * (M.S (1 / 2 * m.1 i + 1 / 2 * m'.1 i) -
            M.virt i * (1 / 2 * m.1 i + 1 / 2 * m'.1 i)) := by
        intro i hi
        have h1 := hs.concaveOn.2 (a1.1 i hi) (b1.1 i hi) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (M.ν_pos i hi).le
        linarith
      have strict : 1 / 2 * (M.ν k * (M.S (m.1 k) - M.virt k * m.1 k)) +
          1 / 2 * (M.ν k * (M.S (m'.1 k) - M.virt k * m'.1 k)) <
          M.ν k * (M.S (1 / 2 * m.1 k + 1 / 2 * m'.1 k) -
            M.virt k * (1 / 2 * m.1 k + 1 / 2 * m'.1 k)) := by
        have h1 := hs.2 (a1.1 k hk) (b1.1 k hk) hne (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at h1
        have h2 := mul_lt_mul_of_pos_left h1 (M.ν_pos k hk)
        linarith
      have hsum := Finset.sum_lt_sum (fun i hi => term i (mem_range.1 hi))
        ⟨k, mem_range.2 hk, strict⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have h1 := a2 _ hadm
      have h2 := b2 _ a1
      have h3 := a2 _ b1
      unfold value at h1 h2 h3
      linarith
    refine fun i hi => ⟨hq i hi, ?_⟩
    have h1 := a3 i hi
    have h2 := b3 i hi
    have h3 : M.rent m.1 i = M.rent m'.1 i := Finset.sum_congr rfl fun j hj => by
      rw [hq j (Finset.mem_Ioc.1 hj).2]
    rw [hq i hi] at h1
    linarith

/-- **"These features hold for any number of types"** (Laffont-Martimort, p. 97). At every optimal
menu, with or without bunching: the most efficient type produces his first-best output; every
other type produces strictly less than his first-best output, if that is positive; every local
upward incentive constraint binds; and only the least efficient type gets no rent for sure. -/
theorem claim_3_many_features {m : (ℕ → ℝ) × (ℕ → ℝ)} (hm : IsBest M.Feasible M.payoff m) :
    m.1 0 = output M.S (M.θ 0) ∧
    (∀ i, 0 < i → i ≤ M.N → 0 < output M.S (M.θ i) → m.1 i < output M.S (M.θ i)) ∧
    (∀ i < M.N, m.2 i - M.θ i * m.1 i =
      (m.2 (i + 1) - M.θ (i + 1) * m.1 (i + 1)) + (M.θ (i + 1) - M.θ i) * m.1 (i + 1)) ∧
    m.2 M.N - M.θ M.N * m.1 M.N = 0 := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := claim_3_many_optimal_iff.1 hm
  have hL := conc_spec M.conc M.attain
  have cap : ∀ i₀ ≤ M.N, ∀ c L, OutputMax (fun x => M.S x - c * x) L →
      (∀ j, i₀ ≤ j → j ≤ M.N → c ≤ M.virt j) → m.1 i₀ ≤ L := by
    intro i₀ hi c L hL hc
    by_contra hlt
    obtain ⟨q', hq', -, -, h2⟩ := cap_value a1 hL hc
    exact absurd (a2 q' hq') (not_le.2 (h2 i₀ le_rfl hi (not_le.1 hlt)))
  refine ⟨?_, fun i h0 hi hpos => ?_, fun i hi => ?_, ?_⟩
  · refine le_antisymm (cap 0 (Nat.zero_le _) _ _ hL fun j _ hj =>
      (θ_mono j.zero_le hj).trans (θ_le_virt hj)) ?_
    by_contra hlt
    rw [not_le] at hlt
    classical
    have hadm : M.Adm fun i => if i = 0 then output M.S (M.θ 0) else m.1 i := by
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
      · dsimp only; split_ifs
        · exact hL.1
        · exact a1.1 i hi
      · dsimp only; split_ifs with h1 h2 h2
        · exact le_rfl
        · omega
        · exact (a1.2 0 j j.zero_le hj).trans hlt.le
        · exact a1.2 i j hij hj
    refine absurd (a2 _ hadm) (not_le.2 ?_)
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨0, mem_range.2 (Nat.zero_le _), ?_⟩
    · by_cases h : j = 0
      · subst h; simp only [ite_true, virt_zero]
        exact mul_le_mul_of_nonneg_left (hL.2 _ (a1.1 0 (Nat.zero_le _)))
          (M.ν_pos 0 (Nat.zero_le _)).le
      · simp only [h, ite_false]; exact le_rfl
    · simp only [ite_true, virt_zero]
      exact mul_lt_mul_of_pos_left (conc_strict M.conc hL (a1.1 0 (Nat.zero_le _)) hlt.ne)
        (M.ν_pos 0 (Nat.zero_le _))
  · have hθ := θ_mono i.zero_le hi
    have hs := conc_spec M.conc (attain_of_le hθ)
    obtain ⟨c, hc1, hc2⟩ : ∃ c, M.θ i < c ∧ ∀ j, i ≤ j → j ≤ M.N → c ≤ M.virt j := by
      rcases hi.lt_or_eq with hlt | heq
      · refine ⟨min (M.virt i) (M.θ (i + 1)), lt_min (θ_lt_virt h0 hi) (M.θ_lt i hlt),
          fun j hij hj => ?_⟩
        rcases hij.lt_or_eq with h | rfl
        · exact (min_le_right _ _).trans ((θ_mono h hj).trans (θ_le_virt hj))
        · exact min_le_left _ _
      · refine ⟨M.virt i, θ_lt_virt h0 hi, fun j hij hj => ?_⟩
        obtain rfl : j = i := by omega
        exact le_rfl
    have hsc := conc_spec M.conc (attain_of_le (hθ.trans hc1.le))
    exact (cap i hi c _ hsc hc2).trans_lt (conc_strictAnti M.conc hc1 hs hsc hpos)
  · rw [a3 i hi.le, a3 (i + 1) hi, rent_succ hi]; rfl
  · rw [a3 _ le_rfl, rent_last]

/-- If the virtual costs are nondecreasing in the type, the optimal output of each type is the
output for his own virtual cost. -/
theorem many_separate (hv : ∀ i j, i ≤ j → j ≤ M.N → M.virt i ≤ M.virt j)
    {m : (ℕ → ℝ) × (ℕ → ℝ)} (hm : IsBest M.Feasible M.payoff m) :
    ∀ i ≤ M.N, m.1 i = output M.S (M.virt i) := by
  obtain ⟨⟨a1, a2⟩, -⟩ := claim_3_many_optimal_iff.1 hm
  have hs : ∀ i ≤ M.N, StrictMax (fun x => M.S x - M.virt i * x) (output M.S (M.virt i)) :=
    fun i hi => conc_strictMax M.conc
      (attain_of_le ((θ_mono i.zero_le hi).trans (θ_le_virt hi)))
  have hadm : M.Adm fun i => output M.S (M.virt i) :=
    ⟨fun i hi => (hs i hi).1, fun i j hij hj => conc_anti M.conc (hv i j hij hj)
      (conc_spec M.conc (attain_of_le ((θ_mono i.zero_le (hij.trans hj)).trans
        (θ_le_virt (hij.trans hj)))))
      (conc_spec M.conc (attain_of_le ((θ_mono j.zero_le hj).trans (θ_le_virt hj))))⟩
  intro i hi
  by_contra hne
  refine absurd (a2 _ hadm) (not_le.2 ?_)
  exact Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left
      ((hs j (mem_range.1 hj)).le (a1.1 j (mem_range.1 hj))) (M.ν_pos j (mem_range.1 hj)).le)
    ⟨i, mem_range.2 hi, mul_lt_mul_of_pos_left ((hs i hi).2 _ (a1.1 i hi) hne) (M.ν_pos i hi)⟩

variable (M) in
/-- **Remark, p. 98** (Laffont-Martimort). The monotone hazard rate property with `n` types:
`Pr(θ < θ i)/Pr(θ = θ i)` is increasing in `i`. -/
def MonotoneHazard : Prop := ∀ i < M.N, M.cum i / M.ν i < M.cum (i + 1) / M.ν (i + 1)

/-- **p. 98** (Laffont-Martimort). With equally spaced types and the monotone hazard rate property
the virtual costs are ranked as the true costs, every type produces the output for his own virtual
cost, and there is no bunching: outputs are strictly decreasing where positive. -/
theorem claim_3_many_hazard (hM : M.MonotoneHazard) {d : ℝ}
    (hd : ∀ i < M.N, M.θ (i + 1) - M.θ i = d) {m : (ℕ → ℝ) × (ℕ → ℝ)}
    (hm : IsBest M.Feasible M.payoff m) :
    (∀ i < M.N, M.virt i < M.virt (i + 1)) ∧
    (∀ i ≤ M.N, m.1 i = output M.S (M.virt i) ∧ (0 < m.1 i → M.S' (m.1 i) = M.virt i)) ∧
    ∀ i < M.N, 0 < m.1 i → m.1 (i + 1) < m.1 i := by
  have h1 : ∀ i < M.N, M.virt i < M.virt (i + 1) := by
    intro i hi
    have hθ := M.θ_lt i hi
    have hs : M.step (i + 1) = d := hd i hi
    have hd0 : 0 < d := by rw [← hd i hi]; exact sub_pos.2 hθ
    have hs' : M.cum i / M.ν i * M.step i = M.cum i / M.ν i * d := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp [cum_zero]
      · congr 1
        have := hd (i - 1) (by omega)
        rwa [Nat.sub_add_cancel h0] at this
    have := mul_lt_mul_of_pos_right (hM i hi) hd0
    unfold virt; rw [hs, hs']; linarith
  have h2 : ∀ i j, i ≤ j → j ≤ M.N → M.virt i ≤ M.virt j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hij ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (h1 j hj).le
  have h3 := many_separate h2 hm
  have hsp : ∀ i ≤ M.N, OutputMax (fun x => M.S x - M.virt i * x) (output M.S (M.virt i)) :=
    fun i hi => conc_spec M.conc (attain_of_le ((θ_mono i.zero_le hi).trans (θ_le_virt hi)))
  refine ⟨h1, fun i hi => ⟨h3 i hi, fun h0 => ?_⟩, fun i hi h0 => ?_⟩
  · refine (conc_iff_foc M.conc h0).1 ?_
    rw [h3 i hi]; exact hsp i hi
  · rw [h3 i hi.le] at h0 ⊢
    rw [h3 (i + 1) hi]
    exact conc_strictAnti M.conc (h1 i hi) (hsp i hi.le) (hsp (i + 1) hi) h0

/-- Instance: four equally likely types with costs 1, 2, 3, 4 and `S(q) = 2√q`; the monotone hazard
rate property holds. -/
noncomputable def sqrtMany : ManyTypeModel :=
  ⟨fun q => 2 * √q, fun q => 1 / √q, 3, fun i => i + 1, fun _ => 1 / 4, sqrtSurplus.1.concaveFn,
    fun i _ => by push_cast; linarith, fun _ _ => by norm_num, by norm_num,
    sqrtSurplus.2.2.exists_lt (by norm_num)⟩

theorem sqrtMany_hazard : sqrtMany.MonotoneHazard ∧
    ∀ i < sqrtMany.N, sqrtMany.θ (i + 1) - sqrtMany.θ i = 1 := by
  constructor
  · intro i _
    simp only [cum, sqrtMany, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    linarith
  · intro i _
    simp only [sqrtMany]; push_cast; ring

end ManyTypeModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two-dimensional types: Proposition 3.2

Laffont and Martimort, Sections 3.3.1 and 3.3.2 (pp. 100-106). The agent produces two goods at cost
`θ₁ q₁ + θ₂ q₂`, each `θᵢ` being low or high. The probabilities are `νL` for two low costs, `νM/2`
for each mixed type and `νH` for two high costs.

* `TwoDimModel`, `BiMenu`, `TwoDimModel.Feasible`: arbitrary, possibly asymmetric, direct mechanisms
  with all twelve incentive constraints and all four participation constraints.
* `proposition_3_2_optimal_iff`: a menu is optimal among all feasible menus iff it is `sbMenu`. So
  the symmetry imposed in the book is without loss of generality, and the constraints neglected in
  the book hold. No assumption on the sign of the correlation is needed.
* `proposition_3_2_weak`, `proposition_3_2_strong`: the two regimes.

Corrections. The right-hand sides of (3.28), (3.31) and (3.32) and the threshold (3.29) are
misprinted or miscalculated: `(νL + νM)/νH` in (3.28) and (3.29) should be `(νL + νM)/(2 νH)`, `(2
νL + νM)/νH` in (3.31) should be `(2 νL + νM)/(2 νH)`, and `(νL + νM)/(νM + νH)` in (3.32) should be
`(νL + νM/2)/(νM/2 + νH)`. See `equation_3_28`, `equation_3_29`, `equation_3_31`, `equation_3_32`
and the theorems whose names end in `printed_false`. The last formula is the distortion of the
two-type model with probabilities `νL + νM/2` and `νM/2 + νH` which the book announces on p. 105.
The other announcement on p. 105, that the distortions in (3.27), (3.28) are those of (3.14),
(3.15), is right for the first and wrong for the second.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **Section 3.3.1** (Laffont-Martimort, p. 101). Two goods with separable surplus `S(q₁) + S(q₂)`
and marginal costs in `{θL, θL + Δθ}`; `νL`, `νM`, `νH` are the probabilities of two low costs, of
one low and one high cost, and of two high costs. -/
structure TwoDimModel where
  S : ℝ → ℝ
  S' : ℝ → ℝ
  θL : ℝ
  Δθ : ℝ
  νL : ℝ
  νM : ℝ
  νH : ℝ
  conc : ConcaveFn S S'
  Δθ_pos : 0 < Δθ
  νL_pos : 0 < νL
  νM_pos : 0 < νM
  νH_pos : 0 < νH
  sum_eq : νL + νM + νH = 1
  attain : ∃ b, 0 < b ∧ S' b < θL

/-- A direct mechanism. Types are pairs of Booleans, `true` standing for a high marginal cost of the
corresponding good. -/
structure BiMenu where
  t : Bool → Bool → ℝ
  q1 : Bool → Bool → ℝ
  q2 : Bool → Bool → ℝ

namespace TwoDimModel

variable (M : TwoDimModel)

/-- The marginal cost of a good. -/
def cost (i : Bool) : ℝ := cond i (M.θL + M.Δθ) M.θL

/-- The high marginal cost. -/
def θH : ℝ := M.θL + M.Δθ

/-- The rent of type `(i, j)`. -/
def U (m : BiMenu) (i j : Bool) : ℝ := m.t i j - (M.cost i * m.q1 i j + M.cost j * m.q2 i j)

/-- Incentive compatibility: no type gains by reporting any other type. -/
def IC (m : BiMenu) : Prop := ∀ i j i' j',
  m.t i' j' - (M.cost i * m.q1 i' j' + M.cost j * m.q2 i' j') ≤
  m.t i j - (M.cost i * m.q1 i j + M.cost j * m.q2 i j)

/-- Nonnegative outputs, incentive compatibility and participation of all four types. -/
def Feasible (m : BiMenu) : Prop :=
  (∀ i j, 0 ≤ m.q1 i j ∧ 0 ≤ m.q2 i j) ∧ M.IC m ∧ ∀ i j, 0 ≤ M.U m i j

/-- The principal's net payoff from one type. -/
def net (m : BiMenu) (i j : Bool) : ℝ := M.S (m.q1 i j) + M.S (m.q2 i j) - m.t i j

/-- The principal's expected payoff. -/
noncomputable def payoff (m : BiMenu) : ℝ :=
  M.νL * M.net m false false + M.νM / 2 * M.net m false true + M.νM / 2 * M.net m true false +
    M.νH * M.net m true true

/-- The covariance of the two binary costs (p. 101), `ρ = νL νH - νM²/4`. -/
noncomputable def corr : ℝ := M.νL * M.νH - M.νM ^ 2 / 4

variable {M}

/-- **(3.19)-(3.21)** (Laffont-Martimort, p. 101), for asymmetric menus: the upward incentive
constraints in terms of rents. -/
theorem equation_3_19 {m : BiMenu} (h : M.IC m) :
    (M.U m false false ≥ M.U m false true + M.Δθ * m.q2 false true ∧
      M.U m false false ≥ M.U m true false + M.Δθ * m.q1 true false) ∧
    M.U m false false ≥ M.U m true true + M.Δθ * (m.q1 true true + m.q2 true true) ∧
    M.U m false true ≥ M.U m true true + M.Δθ * m.q1 true true ∧
    M.U m true false ≥ M.U m true true + M.Δθ * m.q2 true true := by
  have h1 := h false false false true
  have h2 := h false false true false
  have h3 := h false false true true
  have h4 := h false true true true
  have h5 := h true false true true
  simp only [cost, U, Bool.cond_true, Bool.cond_false] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- **(3.23), (3.24)** (Laffont-Martimort, p. 102), for asymmetric menus. Adding incentive
constraints for pairs of types. -/
theorem equation_3_23 {m : BiMenu} (h : M.IC m) :
    m.q1 true false ≤ m.q1 false false ∧ m.q2 false true ≤ m.q2 false false ∧
    m.q1 true true + m.q2 true true ≤ m.q1 false false + m.q2 false false ∧
    m.q1 true true ≤ m.q1 false true ∧ m.q2 true true ≤ m.q2 true false ∧
    m.q1 true false + m.q2 false true ≤ m.q1 false true + m.q2 true false := by
  have hd := M.Δθ_pos
  have a1 := h false false true false
  have a2 := h true false false false
  have b1 := h false false false true
  have b2 := h false true false false
  have c1 := h false false true true
  have c2 := h true true false false
  have d1 := h false true true true
  have d2 := h true true false true
  have e1 := h true false true true
  have e2 := h true true true false
  have f1 := h false true true false
  have f2 := h true false false true
  simp only [cost, Bool.cond_true, Bool.cond_false] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ hd <;> linarith

/-- **(3.23), (3.24)** as printed (Laffont-Martimort, p. 102): in a symmetric menu with outputs `q`,
`y₂` (low-cost good of a mixed type), `y₁` (high-cost good of a mixed type) and `z`,
`q ≥ max(y₁, z)` and `y₂ ≥ max(y₁, z)`. -/
theorem equation_3_24 {m : BiMenu} (h : M.IC m) (s1 : ∀ i j, m.q1 i j = m.q2 j i) :
    max (m.q1 true false) (m.q1 true true) ≤ m.q1 false false ∧
      max (m.q1 true false) (m.q1 true true) ≤ m.q1 false true := by
  obtain ⟨a, -, c, d, -, f⟩ := equation_3_23 h
  rw [← s1 true true, ← s1 false false] at c
  rw [← s1 true false, ← s1 false true] at f
  exact ⟨max_le a (by linarith), max_le (by linarith) d⟩

variable (M) in
/-- The virtual cost of the high-cost good of a mixed type when the weight on each local incentive
constraint of the most efficient type is `w`. -/
noncomputable def cHat (w : ℝ) : ℝ := M.θH + 2 * w * M.νL / M.νM * M.Δθ

variable (M) in
/-- The virtual cost of the goods of the least efficient type for the weight `w`. -/
noncomputable def cBar (w : ℝ) : ℝ := M.θH + ((1 - w) * M.νL + M.νM / 2) / M.νH * M.Δθ

variable (M) in
/-- The weight on the constraint `(low, low) → (low, high)` at the optimum. -/
noncomputable def weight : ℝ :=
  min (1 / 2) (M.νM * (M.νL + M.νM / 2) / (M.νL * (2 * M.νH + M.νM)))

variable (M) in
/-- Weak correlation: the corrected condition (3.29). -/
def Weak : Prop := M.νL / M.νM ≤ (M.νL + M.νM) / (2 * M.νH)

/-- **(3.29), corrected** (Laffont-Martimort, p. 103). Weak correlation in terms of `ρ`, and the
comparison of the virtual costs of (3.27) and (3.28) which it expresses. The book prints
`νL/νM ≤ (νL + νM)/νH` and `ρ ≤ νM (νL + (3/4) νM)`. -/
theorem equation_3_29 : (M.Weak ↔ M.corr ≤ M.νM * (2 * M.νL + M.νM) / 4) ∧
    (M.Weak ↔ M.cHat (1 / 2) ≤ M.cBar (1 / 2)) := by
  have h1 := M.νM_pos
  have h2 := M.νH_pos
  have e1 : M.cHat (1 / 2) = M.θH + M.νL / M.νM * M.Δθ := by unfold cHat; ring
  have e2 : M.cBar (1 / 2) = M.θH + (M.νL + M.νM) / (2 * M.νH) * M.Δθ := by
    unfold cBar; field_simp; ring
  constructor
  · unfold Weak corr
    rw [div_le_div_iff₀ h1 (by positivity)]
    constructor <;> intro h <;> nlinarith
  · rw [e1, e2, add_le_add_iff_left, mul_le_mul_iff_left₀ M.Δθ_pos]; rfl

/-- The weight is in `(0, 1/2]`, orders the virtual costs, and equals `1/2` unless they coincide. -/
theorem weight_spec : 0 < M.weight ∧ M.weight ≤ 1 / 2 ∧ M.cHat M.weight ≤ M.cBar M.weight ∧
    (M.Weak → M.weight = 1 / 2) ∧
    (¬ M.Weak → M.weight < 1 / 2 ∧ M.cHat M.weight = M.cBar M.weight) := by
  have h1 := M.νM_pos
  have h2 := M.νH_pos
  have h3 := M.νL_pos
  set r := M.νM * (M.νL + M.νM / 2) / (M.νL * (2 * M.νH + M.νM)) with hr
  have hr0 : 0 < r := by positivity
  have hw : M.Weak ↔ 1 / 2 ≤ r := by
    unfold Weak
    rw [hr, div_le_div_iff₀ h1 (by positivity), div_le_div_iff₀ two_pos (by positivity)]
    constructor <;> intro h <;> nlinarith
  have e : M.weight = min (1 / 2) r := rfl
  have c1 : M.Weak → M.weight = 1 / 2 := fun h => by rw [e, min_eq_left (hw.1 h)]
  have c2 : ¬ M.Weak → M.weight < 1 / 2 ∧ M.cHat M.weight = M.cBar M.weight := fun h => by
    have hlt := not_le.1 (mt hw.2 h)
    have e' : M.weight = r := by rw [e, min_eq_right hlt.le]
    refine ⟨e' ▸ hlt, ?_⟩
    rw [e', hr]; unfold cHat cBar; field_simp; ring
  refine ⟨lt_min one_half_pos hr0, min_le_left _ _, ?_, c1, c2⟩
  by_cases h : M.Weak
  · rw [c1 h]; exact equation_3_29.2.1 h
  · exact (c2 h).2.le

variable (M) in
/-- First-best output of a low-cost good, (3.26). -/
noncomputable def qLow : ℝ := output M.S M.θL

variable (M) in
/-- Optimal output of the high-cost good of a mixed type. -/
noncomputable def qMix : ℝ := output M.S (M.cHat M.weight)

variable (M) in
/-- Optimal output of the least efficient type, for both goods. -/
noncomputable def qBar : ℝ := output M.S (M.cBar M.weight)

variable (M) in
/-- The optimal output of a good whose own cost is `i` when the cost of the other good is `j`. -/
noncomputable def sbOut (i j : Bool) : ℝ := cond i (cond j M.qBar M.qMix) M.qLow

variable (M) in
/-- The optimal rents: `Δθ (qMix + qBar)`, `Δθ qBar` for both mixed types, `0`. -/
noncomputable def sbRent (i j : Bool) : ℝ :=
  cond i (cond j 0 (M.Δθ * M.qBar)) (cond j (M.Δθ * M.qBar) (M.Δθ * (M.qMix + M.qBar)))

variable (M) in
/-- The optimal menu. -/
noncomputable def sbMenu : BiMenu :=
  ⟨fun i j => M.cost i * M.sbOut i j + M.cost j * M.sbOut j i + M.sbRent i j,
    fun i j => M.sbOut i j, fun i j => M.sbOut j i⟩

theorem θL_lt_cHat : M.θL < M.cHat M.weight ∧ M.θL < M.cBar M.weight := by
  have h0 := M.weight_spec.1
  have h1 := M.νM_pos
  have h3 := M.νL_pos
  have hd := M.Δθ_pos
  have : 0 < 2 * M.weight * M.νL / M.νM * M.Δθ := by positivity
  have h4 : M.θL < M.cHat M.weight := by unfold cHat θH; linarith
  exact ⟨h4, h4.trans_le M.weight_spec.2.2.1⟩

theorem attain_of_le {c : ℝ} (hc : M.θL ≤ c) : ∃ b, 0 < b ∧ M.S' b < c :=
  M.attain.imp fun _ h => ⟨h.1, h.2.trans_le hc⟩

theorem outputs_order : 0 ≤ M.qBar ∧ M.qBar ≤ M.qMix ∧ M.qMix ≤ M.qLow := by
  obtain ⟨h1, h2⟩ := M.θL_lt_cHat
  have sH := conc_spec M.conc (attain_of_le h1.le)
  have sB := conc_spec M.conc (attain_of_le h2.le)
  exact ⟨sB.1, conc_anti M.conc M.weight_spec.2.2.1 sH sB,
    conc_anti M.conc h1.le (conc_spec M.conc M.attain) sH⟩

theorem sbMenu_U (i j : Bool) : M.U M.sbMenu i j = M.sbRent i j := by
  unfold U sbMenu; ring

theorem sbMenu_feasible : M.Feasible M.sbMenu := by
  obtain ⟨h0, h1, h2⟩ := M.outputs_order
  have hd := M.Δθ_pos.le
  have a := mul_nonneg hd h0
  have b := mul_le_mul_of_nonneg_left h1 hd
  have c := mul_le_mul_of_nonneg_left h2 hd
  have hx : ∀ i j, 0 ≤ M.sbOut i j := by
    intro i j
    cases i <;> cases j <;> simp only [sbOut, Bool.cond_true, Bool.cond_false] <;> linarith
  refine ⟨fun i j => ⟨hx i j, hx j i⟩, ?_, fun i j => ?_⟩
  · intro i j i' j'
    cases i <;> cases j <;> cases i' <;> cases j' <;>
      simp only [sbMenu, sbOut, sbRent, cost, Bool.cond_true, Bool.cond_false] <;> nlinarith
  · rw [sbMenu_U]
    cases i <;> cases j <;> simp only [sbRent, Bool.cond_true, Bool.cond_false] <;> linarith

variable (M) in
/-- The expected virtual surplus for the weight `w`. -/
noncomputable def virtualValue (w : ℝ) (m : BiMenu) : ℝ :=
  (M.νL * (M.S (m.q1 false false) - M.θL * m.q1 false false) +
    M.νL * (M.S (m.q2 false false) - M.θL * m.q2 false false)) +
  (M.νM / 2 * (M.S (m.q1 false true) - M.θL * m.q1 false true) +
    M.νM / 2 * (M.S (m.q2 false true) - M.cHat w * m.q2 false true)) +
  (M.νM / 2 * (M.S (m.q1 true false) - M.cHat w * m.q1 true false) +
    M.νM / 2 * (M.S (m.q2 true false) - M.θL * m.q2 true false)) +
  (M.νH * (M.S (m.q1 true true) - M.cBar w * m.q1 true true) +
    M.νH * (M.S (m.q2 true true) - M.cBar w * m.q2 true true))

/-- The payoff of any menu is the expected virtual surplus minus a weighted sum of the slacks of the
upward incentive constraints and the rent of the least efficient type. -/
theorem payoff_eq (w : ℝ) (m : BiMenu) : M.payoff m = M.virtualValue w m -
    (M.νL * w * (M.U m false false - M.U m false true - M.Δθ * m.q2 false true) +
      M.νL * w * (M.U m false false - M.U m true false - M.Δθ * m.q1 true false) +
      M.νL * (1 - 2 * w) * (M.U m false false - M.U m true true -
        M.Δθ * (m.q1 true true + m.q2 true true)) +
      (M.νL * w + M.νM / 2) * (M.U m false true - M.U m true true - M.Δθ * m.q1 true true) +
      (M.νL * w + M.νM / 2) * (M.U m true false - M.U m true true - M.Δθ * m.q2 true true) +
      M.U m true true) := by
  have h1 := M.νM_pos.ne'
  have h2 := M.νH_pos.ne'
  have e1 : M.νM / 2 * M.cHat w = M.νM / 2 * M.θH + w * M.νL * M.Δθ := by
    unfold cHat; field_simp
  have e2 : M.νH * M.cBar w = M.νH * M.θH + ((1 - w) * M.νL + M.νM / 2) * M.Δθ := by
    unfold cBar; field_simp
  have hs := M.sum_eq
  simp only [payoff, net, virtualValue, U, cost, Bool.cond_true, Bool.cond_false]
  unfold θH at e1 e2
  linear_combination (m.q2 false true + m.q1 true false) * e1 +
    (m.q1 true true + m.q2 true true) * e2 - (m.t true true - (M.θL + M.Δθ) * m.q1 true true -
      (M.θL + M.Δθ) * m.q2 true true) * hs

/-- **Proposition 3.2** (Laffont-Martimort, p. 106), complete form. A menu is optimal among all
menus with nonnegative outputs, symmetric or not, satisfying the twelve incentive constraints and
the four participation constraints iff it is `sbMenu`. In particular the optimum exists, is unique
and is symmetric. -/
theorem proposition_3_2_optimal_iff {m : BiMenu} :
    IsBest M.Feasible M.payoff m ↔ m = M.sbMenu := by
  obtain ⟨w0, w1, w2, w3, w4⟩ := M.weight_spec
  set w := M.weight with hw
  obtain ⟨c1, c2⟩ := M.θL_lt_cHat
  have sL := conc_strictMax M.conc M.attain
  have sM := conc_strictMax M.conc (attain_of_le c1.le)
  have sH := conc_strictMax M.conc (attain_of_le c2.le)
  have p1 := M.νL_pos
  have p2 := half_pos M.νM_pos
  have p3 := M.νH_pos
  have hv : M.payoff M.sbMenu = M.virtualValue w M.sbMenu := by
    have hz : (1 - 2 * w) * (M.Δθ * (M.qMix + M.qBar) - 0 - M.Δθ * (M.qBar + M.qBar)) = 0 := by
      by_cases h : M.Weak
      · rw [w3 h]; ring
      · have : M.qMix = M.qBar := by unfold qMix qBar; rw [← hw, (w4 h).2]
        rw [this]; ring
    rw [payoff_eq w]
    simp only [sbMenu_U]
    simp only [sbMenu, sbRent, sbOut, Bool.cond_true, Bool.cond_false]
    linear_combination (-M.νL) * hz
  have key : ∀ m', M.Feasible m' → M.payoff m' ≤ M.payoff M.sbMenu ∧
      (M.payoff M.sbMenu ≤ M.payoff m' → m' = M.sbMenu) := by
    intro m' hf
    obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ := equation_3_19 hf.2.1
    have k0 := hf.2.2 true true
    have g1 := mul_pos p1 w0
    have g2 := add_pos g1 p2
    have n1 := mul_nonneg g1.le (sub_nonneg.2 k1)
    have n2 := mul_nonneg g1.le (sub_nonneg.2 k2)
    have n3 := mul_nonneg (mul_nonneg p1.le (by linarith : 0 ≤ 1 - 2 * w)) (sub_nonneg.2 k3)
    have n4 := mul_nonneg g2.le (sub_nonneg.2 k4)
    have n5 := mul_nonneg g2.le (sub_nonneg.2 k5)
    have hp := payoff_eq (M := M) w m'
    have hq := hf.1
    have o1 := mul_le_mul_of_nonneg_left (sL.le (hq false false).1) p1.le
    have o2 := mul_le_mul_of_nonneg_left (sL.le (hq false false).2) p1.le
    have o3 := mul_le_mul_of_nonneg_left (sL.le (hq false true).1) p2.le
    have o4 := mul_le_mul_of_nonneg_left (sM.le (hq false true).2) p2.le
    have o5 := mul_le_mul_of_nonneg_left (sM.le (hq true false).1) p2.le
    have o6 := mul_le_mul_of_nonneg_left (sL.le (hq true false).2) p2.le
    have o7 := mul_le_mul_of_nonneg_left (sH.le (hq true true).1) p3.le
    have o8 := mul_le_mul_of_nonneg_left (sH.le (hq true true).2) p3.le
    have hv' : M.payoff M.sbMenu = (M.νL * (M.S M.qLow - M.θL * M.qLow) +
        M.νL * (M.S M.qLow - M.θL * M.qLow)) +
        (M.νM / 2 * (M.S M.qLow - M.θL * M.qLow) +
          M.νM / 2 * (M.S M.qMix - M.cHat w * M.qMix)) +
        (M.νM / 2 * (M.S M.qMix - M.cHat w * M.qMix) +
          M.νM / 2 * (M.S M.qLow - M.θL * M.qLow)) +
        (M.νH * (M.S M.qBar - M.cBar w * M.qBar) +
          M.νH * (M.S M.qBar - M.cBar w * M.qBar)) := hv
    unfold virtualValue at hp
    change _ ≤ M.νL * (M.S M.qLow - M.θL * M.qLow) at o1 o2
    change _ ≤ M.νM / 2 * (M.S M.qLow - M.θL * M.qLow) at o3 o6
    change _ ≤ M.νM / 2 * (M.S M.qMix - M.cHat w * M.qMix) at o4 o5
    change _ ≤ M.νH * (M.S M.qBar - M.cBar w * M.qBar) at o7 o8
    refine ⟨by linarith, fun he => ?_⟩
    have r1 : m'.q1 false false = M.qLow := sL.eq (hq _ _).1
      (le_of_mul_le_mul_left (by change M.νL * (M.S M.qLow - M.θL * M.qLow) ≤ _; linarith) p1)
    have r2 : m'.q2 false false = M.qLow := sL.eq (hq _ _).2
      (le_of_mul_le_mul_left (by change M.νL * (M.S M.qLow - M.θL * M.qLow) ≤ _; linarith) p1)
    have r3 : m'.q1 false true = M.qLow := sL.eq (hq _ _).1
      (le_of_mul_le_mul_left (by change M.νM / 2 * (M.S M.qLow - M.θL * M.qLow) ≤ _; linarith) p2)
    have r4 : m'.q2 false true = M.qMix := sM.eq (hq _ _).2
      (le_of_mul_le_mul_left
        (by change M.νM / 2 * (M.S M.qMix - M.cHat w * M.qMix) ≤ _; linarith) p2)
    have r5 : m'.q1 true false = M.qMix := sM.eq (hq _ _).1
      (le_of_mul_le_mul_left
        (by change M.νM / 2 * (M.S M.qMix - M.cHat w * M.qMix) ≤ _; linarith) p2)
    have r6 : m'.q2 true false = M.qLow := sL.eq (hq _ _).2
      (le_of_mul_le_mul_left (by change M.νM / 2 * (M.S M.qLow - M.θL * M.qLow) ≤ _; linarith) p2)
    have r7 : m'.q1 true true = M.qBar := sH.eq (hq _ _).1
      (le_of_mul_le_mul_left (by change M.νH * (M.S M.qBar - M.cBar w * M.qBar) ≤ _; linarith) p3)
    have r8 : m'.q2 true true = M.qBar := sH.eq (hq _ _).2
      (le_of_mul_le_mul_left (by change M.νH * (M.S M.qBar - M.cBar w * M.qBar) ≤ _; linarith) p3)
    have z0 : M.U m' true true = 0 := by linarith
    have z1 : M.νL * w * (M.U m' false false - (M.U m' false true + M.Δθ * m'.q2 false true)) =
      0 := by
      linarith
    have z4 : (M.νL * w + M.νM / 2) *
        (M.U m' false true - (M.U m' true true + M.Δθ * m'.q1 true true)) = 0 := by linarith
    have z5 : (M.νL * w + M.νM / 2) *
        (M.U m' true false - (M.U m' true true + M.Δθ * m'.q2 true true)) = 0 := by linarith
    have y1 := (mul_eq_zero.1 z1).resolve_left g1.ne'
    have y4 := (mul_eq_zero.1 z4).resolve_left g2.ne'
    have y5 := (mul_eq_zero.1 z5).resolve_left g2.ne'
    obtain ⟨t, q1, q2⟩ := m'
    simp only [U, cost, Bool.cond_true, Bool.cond_false] at *
    have f1 : q1 = M.sbMenu.q1 := by
      funext i j
      cases i <;> cases j <;> simp only [sbMenu, sbOut, Bool.cond_true,
        Bool.cond_false] <;> assumption
    have f2 : q2 = M.sbMenu.q2 := by
      funext i j
      cases i <;> cases j <;> simp only [sbMenu, sbOut, Bool.cond_true,
        Bool.cond_false] <;> assumption
    have f3 : t = M.sbMenu.t := by
      funext i j
      cases i <;> cases j <;>
        simp only [sbMenu, sbOut, sbRent, cost, Bool.cond_true, Bool.cond_false] <;>
        rw [r7, r8] at * <;> simp only [r1, r2, r3, r4, r5, r6] at * <;> linarith
    rw [f1, f2, f3]
  constructor
  · intro h; exact (key m h.1).2 (h.2 _ sbMenu_feasible)
  · rintro rfl; exact ⟨sbMenu_feasible, fun m' h => (key m' h).1⟩

/-- The common features of both regimes (pp. 101-105): the rents, (3.22), (3.25) and (3.26). The
output of a low-cost good is always at its first-best level, whatever the cost of the other good. -/
theorem proposition_3_2_common {m : BiMenu} (hm : IsBest M.Feasible M.payoff m) :
    M.U m true true = 0 ∧ M.U m false true = M.Δθ * m.q1 true true ∧
    M.U m true false = M.Δθ * m.q1 true true ∧
    M.U m false false = M.Δθ * max (2 * m.q1 true true) (m.q1 true true + m.q1 true false) ∧
    (m.q1 false false = output M.S M.θL ∧ m.q2 false false = output M.S M.θL ∧
      m.q1 false true = output M.S M.θL ∧ m.q2 true false = output M.S M.θL) ∧
    (∀ i j, m.q1 i j = m.q2 j i) ∧ m.q1 true true ≤ m.q1 true false := by
  obtain rfl := proposition_3_2_optimal_iff.1 hm
  obtain ⟨h0, h1, h2⟩ := M.outputs_order
  refine ⟨sbMenu_U _ _, sbMenu_U _ _, sbMenu_U _ _, ?_, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, h1⟩
  rw [sbMenu_U]
  change M.Δθ * (M.qMix + M.qBar) = M.Δθ * max (2 * M.qBar) (M.qBar + M.qMix)
  rw [max_eq_right (by linarith), add_comm]

/-- **Proposition 3.2, weak correlation, with (3.27)** (Laffont-Martimort, pp. 102-103). Under
the corrected condition (3.29) the outputs of the high-cost goods are separate maximisers of virtual
surplus, with (3.27) as printed for a mixed type and (3.28) corrected. -/
theorem proposition_3_2_weak (hw : M.Weak) {m : BiMenu} (hm : IsBest M.Feasible M.payoff m) :
    m.q1 true false = output M.S (M.θH + M.νL / M.νM * M.Δθ) ∧
    m.q1 true true = output M.S (M.θH + (M.νL + M.νM) / (2 * M.νH) * M.Δθ) ∧
    (0 < m.q1 true false → M.S' (m.q1 true false) = M.θH + M.νL / M.νM * M.Δθ) := by
  have hh := M.νH_pos.ne'
  have e1 : M.cHat M.weight = M.θH + M.νL / M.νM * M.Δθ := by
    rw [M.weight_spec.2.2.2.1 hw]; unfold cHat; ring
  have e2 : M.cBar M.weight = M.θH + (M.νL + M.νM) / (2 * M.νH) * M.Δθ := by
    rw [M.weight_spec.2.2.2.1 hw]; unfold cBar; field_simp; ring
  obtain rfl := proposition_3_2_optimal_iff.1 hm
  rw [← e1, ← e2]
  exact ⟨rfl, rfl, fun h0 => (conc_iff_foc M.conc h0).1
    (conc_spec M.conc (attain_of_le M.θL_lt_cHat.1.le))⟩

/-- **(3.28), corrected** (Laffont-Martimort, p. 102). With weak correlation and a positive output,
`S'(q̄) = θ̄ + (νL + νM)/(2 νH) Δθ`. -/
theorem equation_3_28 (hw : M.Weak) {m : BiMenu} (hm : IsBest M.Feasible M.payoff m)
    (h0 : 0 < m.q1 true true) :
    M.S' (m.q1 true true) = M.θH + (M.νL + M.νM) / (2 * M.νH) * M.Δθ := by
  have h := (proposition_3_2_weak hw hm).2.1
  have hc : M.θL ≤ M.θH + (M.νL + M.νM) / (2 * M.νH) * M.Δθ := by
    have h1 := M.νL_pos
    have h2 := M.νM_pos
    have h3 := M.νH_pos
    have h4 := M.Δθ_pos
    have : 0 < (M.νL + M.νM) / (2 * M.νH) * M.Δθ := by positivity
    unfold θH; linarith
  refine (conc_iff_foc M.conc h0).1 ?_
  rw [h]; exact conc_spec M.conc (attain_of_le hc)

/-- **Proposition 3.2, strong correlation, with (3.32) corrected** (Laffont-Martimort, p. 105). If
(3.29), corrected, fails, the high-cost goods are bunched at a common output, whose virtual cost is
that of the two-type model with probabilities `νL + νM/2` and `νM/2 + νH`. -/
theorem equation_3_32 (hw : ¬ M.Weak) {m : BiMenu} (hm : IsBest M.Feasible M.payoff m) :
    m.q1 true false = m.q1 true true ∧
    m.q1 true true = output M.S (M.θH + (M.νL + M.νM / 2) / (M.νM / 2 + M.νH) * M.Δθ) ∧
    (0 < m.q1 true true →
      M.S' (m.q1 true true) = M.θH + (M.νL + M.νM / 2) / (M.νM / 2 + M.νH) * M.Δθ) := by
  have h1 := M.νL_pos
  have h2 := M.νM_pos
  have h3 := M.νH_pos
  have h4 := M.weight_spec.2.2.2.2 hw
  have hr : M.weight = M.νM * (M.νL + M.νM / 2) / (M.νL * (2 * M.νH + M.νM)) := by
    have := h4.1
    unfold weight at this ⊢
    rcases min_choice (1 / 2) (M.νM * (M.νL + M.νM / 2) / (M.νL * (2 * M.νH + M.νM))) with h | h
    · rw [h] at this; exact absurd this (lt_irrefl _)
    · exact h
  have e1 : M.cHat M.weight = M.θH + (M.νL + M.νM / 2) / (M.νM / 2 + M.νH) * M.Δθ := by
    rw [hr]; unfold cHat; field_simp; ring
  have e2 := h4.2 ▸ e1
  obtain rfl := proposition_3_2_optimal_iff.1 hm
  rw [← e2]
  refine ⟨?_, rfl, fun h0 => (conc_iff_foc M.conc h0).1
    (conc_spec M.conc (attain_of_le M.θL_lt_cHat.2.le))⟩
  change M.qMix = M.qBar
  unfold qMix qBar; rw [h4.2]

/-- **Proposition 3.2, strong correlation** (Laffont-Martimort, pp. 105-106): bunching, and both the
constraint towards the mixed types and the global constraint towards the least efficient type bind
for the most efficient type (Figure 3.5). -/
theorem proposition_3_2_strong (hw : ¬ M.Weak) {m : BiMenu} (hm : IsBest M.Feasible M.payoff m) :
    m.q1 true false = m.q1 true true ∧ m.q2 false true = m.q2 true true ∧
    M.U m false false = M.U m true true + M.Δθ * (m.q1 true true + m.q2 true true) ∧
    M.U m false false = M.U m false true + M.Δθ * m.q2 false true := by
  have h1 := (equation_3_32 hw hm).1
  obtain ⟨a, b, -, d, -, s, -⟩ := proposition_3_2_common hm
  have h2 : m.q2 false true = m.q2 true true := by rw [← s, ← s, h1]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [d, a, ← s true true, h1, max_eq_left (by linarith)]; ring
  · rw [d, b, h2, ← s true true, h1, max_eq_left (by linarith)]; ring

/-- **p. 103** (Laffont-Martimort, Figure 3.3). With strict weak correlation the outputs of the
mixed types exceed those of the least efficient type, and the global constraint of the most
efficient type is slack: only local constraints bind. -/
theorem claim_3_weak_local (hw : M.νL / M.νM < (M.νL + M.νM) / (2 * M.νH)) {m : BiMenu}
    (hm : IsBest M.Feasible M.payoff m) (h0 : 0 < m.q1 true false) :
    m.q1 true true < m.q1 true false ∧
    M.U m false false = M.U m false true + M.Δθ * m.q2 false true ∧
    M.U m true true + M.Δθ * (m.q1 true true + m.q2 true true) < M.U m false false := by
  obtain ⟨e1, e2, -⟩ := proposition_3_2_weak hw.le hm
  obtain ⟨a, b, -, d, -, s, -⟩ := proposition_3_2_common hm
  have hlt : M.θH + M.νL / M.νM * M.Δθ < M.θH + (M.νL + M.νM) / (2 * M.νH) * M.Δθ :=
    add_lt_add_right (mul_lt_mul_of_pos_right hw M.Δθ_pos) _
  have hc : M.θL ≤ M.θH + M.νL / M.νM * M.Δθ := by
    have h1 := M.νL_pos
    have h2 := M.νM_pos
    have h4 := M.Δθ_pos
    have : 0 < M.νL / M.νM * M.Δθ := by positivity
    unfold θH; linarith
  have h1 : m.q1 true true < m.q1 true false := by
    rw [e1] at h0 ⊢
    rw [e2]
    exact conc_strictAnti M.conc hlt (conc_spec M.conc (attain_of_le hc))
      (conc_spec M.conc (attain_of_le (hc.trans hlt.le))) h0
  have := mul_lt_mul_of_pos_left h1 M.Δθ_pos
  refine ⟨h1, ?_, ?_⟩
  · rw [d, b, ← s true false, max_eq_right (by linarith)]; ring
  · rw [d, a, ← s true true, max_eq_right (by linarith)]; linarith

/-- **p. 103** (Laffont-Martimort). If the two costs are independent, `ρ = 0`, or negatively
correlated, the correlation is weak, strictly. -/
theorem claim_3_independent_weak (h : M.corr ≤ 0) :
    M.νL / M.νM < (M.νL + M.νM) / (2 * M.νH) := by
  have h1 := M.νL_pos
  have h2 := M.νM_pos
  have h3 := M.νH_pos
  rw [div_lt_div_iff₀ h2 (by positivity)]
  unfold corr at h
  nlinarith [mul_pos h1 h2, mul_pos h2 h2]

/-- **(3.31), corrected, and the contradiction on p. 105** (Laffont-Martimort). If `q̄ ≥ q̂₁`, so
that the global constraint gives the rent `2 Δθ q̄`, the part of (P') that depends on `q̄` is
maximised where `S'(q̄) = θ̄ + (2 νL + νM)/(2 νH) Δθ` and the part that depends on `q̂₁` where
`S'(q̂₁) = θ̄`; then `q̄ < q̂₁`. -/
theorem equation_3_31 {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h1 : OutputMax (fun y => M.νM * (M.S y - M.θH * y)) y)
    (h2 : OutputMax (fun z => M.νH * (2 * M.S z - 2 * M.θH * z) - M.νL * (M.Δθ * (2 * z)) -
      M.νM * (M.Δθ * z)) z) :
    M.S' y = M.θH ∧ M.S' z = M.θH + (2 * M.νL + M.νM) / (2 * M.νH) * M.Δθ ∧ z < y := by
  have p1 := M.νL_pos
  have p2 := M.νM_pos
  have p3 := M.νH_pos
  have p4 := M.Δθ_pos
  have a1 : OutputMax (fun x => M.S x - M.θH * x) y :=
    ⟨h1.1, fun x hx => le_of_mul_le_mul_left (h1.2 x hx) p2⟩
  have e : ∀ z, M.νH * (2 * M.S z - 2 * M.θH * z) - M.νL * (M.Δθ * (2 * z)) - M.νM * (M.Δθ * z) =
      2 * M.νH * (M.S z - (M.θH + (2 * M.νL + M.νM) / (2 * M.νH) * M.Δθ) * z) := by
    intro z; field_simp; ring
  have a2 : OutputMax (fun x => M.S x - (M.θH + (2 * M.νL + M.νM) / (2 * M.νH) * M.Δθ) * x) z := by
    refine ⟨h2.1, fun x hx => le_of_mul_le_mul_left ?_ (mul_pos two_pos p3)⟩
    have := h2.2 x hx
    simp only [e] at this
    exact this
  have : 0 < (2 * M.νL + M.νM) / (2 * M.νH) * M.Δθ := by positivity
  exact ⟨(conc_iff_foc M.conc hy).1 a1, (conc_iff_foc M.conc hz).1 a2,
    conc_strictAnti M.conc (by linarith) a1 a2 hy⟩

/-- Instances: `S(q) = 2√q`, costs 1 and 2. -/
noncomputable def sqrtBi (νL νM νH : ℝ) (h1 : 0 < νL) (h2 : 0 < νM) (h3 : 0 < νH)
    (hs : νL + νM + νH = 1) : TwoDimModel :=
  ⟨fun q => 2 * √q, fun q => 1 / √q, 1, 1, νL, νM, νH, sqrtSurplus.1.concaveFn, one_pos, h1, h2, h3,
    hs, sqrtSurplus.2.2.exists_lt one_pos⟩

/-- Under the Inada condition every output of the optimal menu is positive. -/
theorem claim_3_bi_positive (hI : Inada M.S') : 0 < M.qBar ∧ 0 < M.qMix ∧ 0 < M.qLow := by
  have h := (conc_pos_iff M.conc (conc_spec M.conc (attain_of_le M.θL_lt_cHat.2.le))).2
    (hI.exists_gt _)
  exact ⟨h, h.trans_le M.outputs_order.2.1,
    h.trans_le (M.outputs_order.2.1.trans M.outputs_order.2.2)⟩

/-- **(3.28) as printed is false** (Laffont-Martimort, p. 102). With `S(q) = 2√q`, costs 1 and 2 and
probabilities `1/4, 1/2, 1/4` (independent costs), the optimal output of the least efficient type
satisfies `S'(q̄) = 7/2`, not `θ̄ + ((νL + νM)/νH) Δθ = 5`. -/
theorem equation_3_28_printed_false : ∃ M : TwoDimModel, M.corr = 0 ∧ M.Weak ∧
    ∃ m, IsBest M.Feasible M.payoff m ∧ 0 < m.q1 true true ∧ M.S' (m.q1 true true) = 7 / 2 ∧
      M.θH + (M.νL + M.νM) / M.νH * M.Δθ = 5 := by
  let M := sqrtBi (1 / 4) (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc : M.corr = 0 := by norm_num [corr, M, sqrtBi]
  have hw : M.Weak := (claim_3_independent_weak hc.le).le
  have hm := (proposition_3_2_optimal_iff (M := M)).2 rfl
  have h0 := (claim_3_bi_positive (M := M) sqrtSurplus.2.1).1
  refine ⟨M, hc, hw, M.sbMenu, hm, h0, ?_, ?_⟩
  · rw [equation_3_28 hw hm h0]; norm_num [θH, M, sqrtBi]
  · norm_num [θH, M, sqrtBi]

/-- **(3.29) and (3.32) as printed are false** (Laffont-Martimort, pp. 103, 105). With `S(q) = 2√q`,
costs 1 and 2 and probabilities `2/5, 3/10, 3/10`, both printed forms of (3.29) hold, but the
optimum has bunching, at an output with `S'(qP) = 29/9`; the printed (3.32) would give `19/6`. -/
theorem equation_3_29_printed_false : ∃ M : TwoDimModel,
    M.νL / M.νM ≤ (M.νL + M.νM) / M.νH ∧ M.corr ≤ M.νM * (M.νL + 3 / 4 * M.νM) ∧
    ∃ m, IsBest M.Feasible M.payoff m ∧ 0 < m.q1 true true ∧ m.q1 true false = m.q1 true true ∧
      M.S' (m.q1 true true) = 29 / 9 ∧
      M.θH + (M.νL + M.νM) / (M.νM + M.νH) * M.Δθ = 19 / 6 := by
  let M := sqrtBi (2 / 5) (3 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw : ¬ M.Weak := by norm_num [Weak, M, sqrtBi]
  have hm := (proposition_3_2_optimal_iff (M := M)).2 rfl
  have h0 := (claim_3_bi_positive (M := M) sqrtSurplus.2.1).1
  refine ⟨M, by norm_num [M, sqrtBi], by norm_num [corr, M, sqrtBi], M.sbMenu, hm, h0,
    (equation_3_32 hw hm).1, ?_, by norm_num [θH, M, sqrtBi]⟩
  rw [(equation_3_32 hw hm).2.2 h0]; norm_num [θH, M, sqrtBi]

/-- **"Almost like a 2-type uni-dimensional model"** (Laffont-Martimort, p. 105). The corrected
bunching cost is the virtual cost of the inefficient type in the model of Proposition 2.1 with
probability `νL + νM/2` of the efficient type. -/
theorem claim_3_strong_two_type (B : BasicModel) (h1 : B.θL = M.θL) (h2 : B.θH = M.θH)
    (h3 : B.ν = M.νL + M.νM / 2) :
    B.cV = M.θH + (M.νL + M.νM / 2) / (M.νM / 2 + M.νH) * M.Δθ := by
  have e : 1 - B.ν = M.νM / 2 + M.νH := by rw [h3]; linarith [M.sum_eq]
  have e2 : B.Δθ = M.Δθ := by
    change B.θH - B.θL = _
    rw [h1, h2]; unfold θH; ring
  change B.θH + B.ν / (1 - B.ν) * B.Δθ = _
  rw [e, e2, h2, h3]

/-- **Perfect correlation, `νM = 0`** (Laffont-Martimort, p. 103 and Figure 3.4). With only the
types `(low, low)` (contract `a = (t, q₁, q₂)`) and `(high, high)` (contract `d`), a pair of
contracts is optimal among all feasible pairs iff all outputs of the first type are first best,
those of the second solve the virtual surplus problem for `θ̄ + (νL/νH) Δθ`, the constraint from
`(low, low)` to `(high, high)` binds and the second type gets no rent. -/
theorem claim_3_perfect_correlation {S S' : ℝ → ℝ} (hS : ConcaveFn S S') {θL Δθ ν : ℝ}
    (hd : 0 < Δθ) (h0 : 0 < ν) (h1 : ν < 1) (hb : ∃ b, 0 < b ∧ S' b < θL)
    {K : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    IsBest (fun K : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (0 ≤ K.1.2.1 ∧ 0 ≤ K.1.2.2 ∧ 0 ≤ K.2.2.1 ∧ 0 ≤ K.2.2.2) ∧
        K.2.1 - θL * (K.2.2.1 + K.2.2.2) ≤ K.1.1 - θL * (K.1.2.1 + K.1.2.2) ∧
        K.1.1 - (θL + Δθ) * (K.1.2.1 + K.1.2.2) ≤ K.2.1 - (θL + Δθ) * (K.2.2.1 + K.2.2.2) ∧
        0 ≤ K.1.1 - θL * (K.1.2.1 + K.1.2.2) ∧ 0 ≤ K.2.1 - (θL + Δθ) * (K.2.2.1 + K.2.2.2))
      (fun K => ν * (S K.1.2.1 + S K.1.2.2 - K.1.1) + (1 - ν) * (S K.2.2.1 + S K.2.2.2 - K.2.1)) K ↔
    (K.1.2.1 = output S θL ∧ K.1.2.2 = output S θL) ∧
    (K.2.2.1 = output S (θL + Δθ + ν / (1 - ν) * Δθ) ∧
      K.2.2.2 = output S (θL + Δθ + ν / (1 - ν) * Δθ)) ∧
    K.2.1 = (θL + Δθ) * (K.2.2.1 + K.2.2.2) ∧
    K.1.1 = θL * (K.1.2.1 + K.1.2.2) + Δθ * (K.2.2.1 + K.2.2.2) := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  set cv := θL + Δθ + ν / (1 - ν) * Δθ with hcv
  have hc : θL < cv := by
    have : 0 < ν / (1 - ν) * Δθ := by positivity
    linarith
  have ecv : (1 - ν) * cv = (1 - ν) * (θL + Δθ) + ν * Δθ := by rw [hcv]; field_simp
  have sL := conc_strictMax hS hb
  have sH := conc_strictMax hS (hb.imp fun _ h => ⟨h.1, h.2.trans hc⟩)
  have hord := conc_anti hS hc.le (conc_spec hS hb)
    (conc_spec hS (hb.imp fun _ h => ⟨h.1, h.2.trans hc⟩))
  set x := output S θL
  set z := output S cv
  have hz : 0 ≤ z := sH.1
  have hx : 0 ≤ x := sL.1
  have m1 := mul_le_mul_of_nonneg_left hord hd.le
  have m0 := mul_nonneg hd.le hz
  constructor
  · rintro ⟨⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩, hmax⟩
    have hbest := hmax ((θL * (x + x) + Δθ * (z + z), x, x), ((θL + Δθ) * (z + z), z, z))
      ⟨⟨hx, hx, hz, hz⟩, by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith⟩
    simp only at hbest
    obtain ⟨⟨t, y1, y2⟩, s, z1, z2⟩ := K
    simp only at *
    have o1 := mul_le_mul_of_nonneg_left (sL.le a1) h0.le
    have o2 := mul_le_mul_of_nonneg_left (sL.le a2) h0.le
    have o3 := mul_le_mul_of_nonneg_left (sH.le a3) hn.le
    have o4 := mul_le_mul_of_nonneg_left (sH.le a4) hn.le
    have n1 := mul_nonneg h0.le (sub_nonneg.2 b1)
    have f1 : (1 - ν) * (S z - cv * z) =
        (1 - ν) * S z - ((1 - ν) * (θL + Δθ) + ν * Δθ) * z := by rw [← ecv]; ring
    have f2 : (1 - ν) * (S z1 - cv * z1) =
        (1 - ν) * S z1 - ((1 - ν) * (θL + Δθ) + ν * Δθ) * z1 := by rw [← ecv]; ring
    have f3 : (1 - ν) * (S z2 - cv * z2) =
        (1 - ν) * S z2 - ((1 - ν) * (θL + Δθ) + ν * Δθ) * z2 := by rw [← ecv]; ring
    have g1 : y1 = x := sL.eq a1 (le_of_mul_le_mul_left (by linarith) h0)
    have g2 : y2 = x := sL.eq a2 (le_of_mul_le_mul_left (by linarith) h0)
    have g3 : z1 = z := sH.eq a3 (le_of_mul_le_mul_left (by linarith) hn)
    have g4 : z2 = z := sH.eq a4 (le_of_mul_le_mul_left (by linarith) hn)
    have g5 : s = (θL + Δθ) * (z1 + z2) := by linarith
    have g6 : ν * (t - θL * (y1 + y2) - (s - θL * (z1 + z2))) = 0 := by linarith
    have g7 := (mul_eq_zero.1 g6).resolve_left h0.ne'
    exact ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5, by linarith⟩
  · obtain ⟨⟨t, y1, y2⟩, s, z1, z2⟩ := K
    simp only
    rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨⟨⟨hx, hx, hz, hz⟩, by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith⟩, ?_⟩
    rintro ⟨⟨t, y1, y2⟩, s, z1, z2⟩ ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩
    simp only at *
    have o1 := mul_le_mul_of_nonneg_left (sL.le a1) h0.le
    have o2 := mul_le_mul_of_nonneg_left (sL.le a2) h0.le
    have o3 := mul_le_mul_of_nonneg_left (sH.le a3) hn.le
    have o4 := mul_le_mul_of_nonneg_left (sH.le a4) hn.le
    have n1 := mul_nonneg h0.le (sub_nonneg.2 b1)
    have f1 : ∀ z, (1 - ν) * (S z - cv * z) =
        (1 - ν) * S z - ((1 - ν) * (θL + Δθ) + ν * Δθ) * z := fun z => by rw [← ecv]; ring
    rw [f1, f1] at o3 o4
    linarith

end TwoDimModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two-dimensional private information: the two examples

Laffont and Martimort, p. 106.

* Example 1 (unknown fixed cost): the marginal cost is common knowledge, the fixed cost is `F₁` with
  probability `ν` and `F₂ > F₁` otherwise, and the contract says whether production takes place.
  `claim_3_fixed_cost`: outputs of all active types are efficient, and the only screening device is
  the shut-down of the type with the high fixed cost, which is used iff the surplus of production is
  below `F₂ + ν/(1 - ν) (F₂ - F₁)`.
* Example 2 (unknown cost and demand): a retailer with inverse demand `a - θ₁ - q` and marginal cost
  `θ₂`. `RetailMenu.net_utility`: the change of variables of the book. Because the same quantity is
  sold and produced, only `θ₁ + θ₂` matters: `claim_3_retail_optimal_iff` shows that the optimum
  among all four-type mechanisms is the optimum of the three-type model of Section 3.2, not that of
  Section 3.3. `claim_3_retail_inflexible`: strong correlation gives one quantity for all types but
  one. -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **Example 1: unknown fixed cost** (Laffont-Martimort, p. 106), with a known marginal cost `c`.
An allocation is a pair `(x, q)`: `x` says whether production takes place. The fixed cost is `F₁`
with probability `ν` and `F₂` otherwise; `Φ` is the difference in costs. -/
def fixedCostProgram (S : ℝ → ℝ) (c F₁ F₂ ν : ℝ) : Program (Bool × ℝ) where
  X := {a | 0 ≤ a.2}
  We a := cond a.1 (S a.2 - c * a.2 - F₁) 0
  Wi a := cond a.1 (S a.2 - c * a.2 - F₂) 0
  Φ a := cond a.1 (F₂ - F₁) 0
  ν := ν

/-- **Example 1** (Laffont-Martimort, p. 106). Let `qs` be the efficient output and suppose that
producing it is worthwhile with the low fixed cost. A menu is optimal among all incentive-feasible
menus iff: the low-fixed-cost type produces `qs`; the other type is shut down or produces `qs`,
according to whether the surplus is below or above `F₂ + ν/(1 - ν) (F₂ - F₁)`; the rents are `F₂ -
F₁` or `0` for the first type and `0` for the second. -/
theorem claim_3_fixed_cost {S : ℝ → ℝ} {c F₁ F₂ ν qs : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hF : F₁ < F₂)
    (hq : StrictMax (fun q => S q - c * q) qs) (hs : F₁ < S qs - c * qs)
    {K : RentContract (Bool × ℝ)} :
    (fixedCostProgram S c F₁ F₂ ν).IsOptimal (exPost 0 0) K ↔ K.qe = (true, qs) ∧
      ((K.qi = (true, qs) ∧ F₂ + ν / (1 - ν) * (F₂ - F₁) ≤ S qs - c * qs ∧ K.Ue = F₂ - F₁) ∨
        (K.qi.1 = false ∧ 0 ≤ K.qi.2 ∧ S qs - c * qs ≤ F₂ + ν / (1 - ν) * (F₂ - F₁) ∧ K.Ue = 0)) ∧
      K.Ui = 0 := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  set P := fixedCostProgram S c F₁ F₂ ν with hP
  have hpv : P.PrivateValues 1 := by
    refine ⟨zero_le_one, ?_⟩
    rintro ⟨x, q⟩ -
    cases x
    · change (0 : ℝ) = 0 + 1 * 0; ring
    · change S q - c * q - F₁ = S q - c * q - F₂ + 1 * (F₂ - F₁); ring
  have hdom : ∀ a ∈ P.X, (0 : ℝ) ≤ 0 + P.Φ a := by
    rintro ⟨x, q⟩ -
    cases x
    · exact (add_zero (0 : ℝ)).ge
    · change (0 : ℝ) ≤ 0 + (F₂ - F₁); linarith
  set v := S qs - c * qs with hv
  have hvirt : ∀ x q, P.virtual (x, q) =
      cond x ((1 - ν) * (S q - c * q - (F₂ + ν / (1 - ν) * (F₂ - F₁)))) 0 := by
    intro x q
    cases x
    · change (1 - ν) * 0 - ν * 0 = (0 : ℝ); ring
    · change (1 - ν) * (S q - c * q - F₂) - ν * (F₂ - F₁) = (1 - ν) * _
      field_simp; ring
  have hle : ∀ q, 0 ≤ q → S q - c * q ≤ v := fun q h => hq.le h
  rw [Program.optimal_iff (P := P) h0 h1 hpv hdom]
  have A1 : P.ArgMax P.We K.qe ↔ K.qe = (true, qs) := by
    obtain ⟨x, q⟩ := K.qe
    constructor
    · rintro ⟨hx, hm⟩
      have := hm (true, qs) hq.1
      cases x
      · change v - F₁ ≤ 0 at this; linarith
      · change v - F₁ ≤ S q - c * q - F₁ at this
        rw [hq.eq (x := q) hx (by linarith)]
    · intro h
      rw [h]
      refine ⟨hq.1, ?_⟩
      rintro ⟨x, q⟩ hx
      cases x
      · change 0 ≤ v - F₁; linarith
      · change S q - c * q - F₁ ≤ v - F₁; linarith [hle q hx]
  rw [A1]
  obtain ⟨Ue, qe, Ui, x, q⟩ := K
  simp only
  constructor
  · rintro ⟨h2, ⟨hx, hm⟩, h4, h5⟩
    refine ⟨h2, ?_, h5⟩
    subst h5
    cases x
    · right
      refine ⟨rfl, hx, ?_, ?_⟩
      · have := hm (true, qs) hq.1
        rw [hvirt, hvirt] at this
        simp only [Bool.cond_true, Bool.cond_false] at this
        by_contra hc
        exact absurd this (not_le.2 (mul_pos hn (sub_pos.2 (not_le.1 hc))))
      · rw [h4]; exact add_zero 0
    · left
      have a1 := hm (true, qs) hq.1
      have a2 := hm (false, 0) (le_refl (0 : ℝ))
      rw [hvirt, hvirt] at a1 a2
      simp only [Bool.cond_true, Bool.cond_false] at a1 a2
      have a3 := le_of_mul_le_mul_left a1 hn
      have a4 := (mul_nonneg_iff_of_pos_left hn).1 a2
      have e := hq.eq (x := q) hx (by linarith)
      subst e
      refine ⟨rfl, by linarith, ?_⟩
      rw [h4]; exact zero_add _
  · rintro ⟨h2, h3 | h3, rfl⟩
    · obtain ⟨h4, h5, h6⟩ := h3
      rw [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine ⟨h2, ⟨hq.1, ?_⟩, ?_, rfl⟩
      · rintro ⟨x, y⟩ hy
        rw [hvirt, hvirt]
        cases x <;> simp only [Bool.cond_true, Bool.cond_false]
        · exact mul_nonneg hn.le (by linarith)
        · exact mul_le_mul_of_nonneg_left (by linarith [hle y hy]) hn.le
      · rw [h6]; exact (zero_add _).symm
    · obtain ⟨rfl, h4, h5, h6⟩ := h3
      refine ⟨h2, ⟨h4, ?_⟩, ?_, rfl⟩
      · rintro ⟨x, y⟩ hy
        rw [hvirt, hvirt]
        cases x <;> simp only [Bool.cond_true, Bool.cond_false]
        · exact le_rfl
        · exact mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith [hle y hy])
      · rw [h6]; exact (zero_add _).symm

/-- **Shut-down as a screening device** (p. 106): with `S(q) = 2√q`, marginal cost 1, fixed costs
`1/4` and `3/4` with equal probabilities, production is efficient for both types, but the type with
the high fixed cost is shut down at every optimal menu. -/
theorem claim_3_fixed_cost_shutdown : ∃ qs : ℝ, StrictMax (fun q => 2 * √q - 1 * q) qs ∧
    3 / 4 < 2 * √qs - 1 * qs ∧ ∀ K : RentContract (Bool × ℝ),
      (fixedCostProgram (fun q => 2 * √q) 1 (1 / 4) (3 / 4) (1 / 2)).IsOptimal (exPost 0 0) K →
        K.qe = (true, qs) ∧ K.qi.1 = false := by
  have hs : StrictMax (fun q => 2 * √q - 1 * q) 1 := by
    have h := conc_strictMax sqrtSurplus.1.concaveFn (sqrtSurplus.2.2.exists_lt one_pos)
    have e : output (fun q => 2 * √q) 1 = 1 := by
      refine conc_eq_of_foc sqrtSurplus.1.concaveFn one_pos ?_
      norm_num
    rwa [e] at h
  refine ⟨1, hs, by norm_num, fun K hK => ?_⟩
  obtain ⟨h1, h2, -⟩ := (claim_3_fixed_cost (S := fun q => 2 * √q) (by norm_num) (by norm_num)
    (by norm_num) hs (by norm_num)).1 hK
  refine ⟨h1, ?_⟩
  rcases h2 with h2 | h2
  · have := h2.2.1
    norm_num at this
  · exact h2.1

/-- **Example 2: unknown cost and demand** (Laffont-Martimort, p. 106). A mechanism for the
retailer: payments `s` from the manufacturer to the retailer (the book's `t` with a tilde) and
quantities, for each pair of a demand parameter `θ₁` and a cost parameter `θ₂`, high if `true`. -/
structure RetailMenu where
  s : Bool → Bool → ℝ
  q : Bool → Bool → ℝ

/-- The retailer's profit `s + (a - θ₁ - q) q - θ₂ q`. -/
def retailProfit (a s q x y : ℝ) : ℝ := s + (a - x - q) * q - y * q

/-- **The change of variables of Example 2** (Laffont-Martimort, p. 106). With `t = s + a q - q²`
the retailer's profit is `t - (θ₁ + θ₂) q` and the manufacturer's payoff `-s` is `a q - q² - t`. -/
theorem claim_3_retail_change (a s q x y : ℝ) :
    retailProfit a s q x y = (s + a * q - q ^ 2) - (x + y) * q ∧
      -s = (a * q - q ^ 2) - (s + a * q - q ^ 2) := by
  unfold retailProfit; constructor <;> ring

namespace RetailMenu

/-- The parameter value: low `x` or high `x + d`. -/
def par (x d : ℝ) (i : Bool) : ℝ := cond i (x + d) x

/-- Incentive feasible menus for the four types: nonnegative quantities, all incentive constraints,
nonnegative profits. -/
def Feasible (a x d : ℝ) (m : RetailMenu) : Prop :=
  (∀ i j, 0 ≤ m.q i j) ∧
  (∀ i j i' j', retailProfit a (m.s i' j') (m.q i' j') (par x d i) (par x d j) ≤
    retailProfit a (m.s i j) (m.q i j) (par x d i) (par x d j)) ∧
  ∀ i j, 0 ≤ retailProfit a (m.s i j) (m.q i j) (par x d i) (par x d j)

/-- The manufacturer's expected payoff. -/
noncomputable def payoff (νL νM νH : ℝ) (m : RetailMenu) : ℝ :=
  -(νL * m.s false false + νM / 2 * m.s false true + νM / 2 * m.s true false + νH * m.s true true)

end RetailMenu

/-- `S(q) = a q - q²` has a strictly decreasing derivative. It is not increasing on `[0, ∞)`, so it
is not a surplus function in the sense of Chapter 2. -/
theorem retail_concave (a : ℝ) : ConcaveFn (fun q => a * q - q ^ 2) (fun q => a - 2 * q) where
  cont := by fun_prop
  deriv q _ := by
    have h1 := (hasDerivAt_id' q).const_mul a
    have h2 := hasDerivAt_pow 2 q
    exact (h1.sub h2).congr_deriv (by norm_num)
  anti := fun x _ y _ hxy => by simp only; linarith

/-- The three-type model in the sum `θ₁ + θ₂` to which Example 2 reduces. -/
def retailModel (a x d νL νM νH : ℝ) (hd : 0 < d) (h1 : 0 < νL) (h2 : 0 < νM) (h3 : 0 < νH)
    (hs : νL + νM + νH = 1) : ThreeTypeModel :=
  ⟨fun q => a * q - q ^ 2, fun q => a - 2 * q, 2 * x, d, νL, νM, νH, retail_concave a, hd, h1, h2,
    h3,
    hs, ⟨max 1 (a - 2 * x), lt_of_lt_of_le one_pos (le_max_left _ _), by
      have h4 := le_max_left (1 : ℝ) (a - 2 * x)
      have h5 := le_max_right (1 : ℝ) (a - 2 * x)
      linarith⟩⟩

/-- **Example 2 solved** (Laffont-Martimort, p. 106). A menu for the four types is optimal among all
incentive-feasible ones iff types with the same sum `θ₁ + θ₂` get the same contract, and quantities
and transfers `s + a q - q²` are those of the optimal menu of the three-type model of Proposition
3.1 with costs `2x`, `2x + d`, `2x + 2d`. (The book refers to the solution of Section 3.3.2, in
which the two quantities can differ.) -/
theorem claim_3_retail_optimal_iff {a x d νL νM νH : ℝ} (hd : 0 < d) (h1 : 0 < νL) (h2 : 0 < νM)
    (h3 : 0 < νH) (hs : νL + νM + νH = 1) {m : RetailMenu} :
    let T := (retailModel a x d νL νM νH hd h1 h2 h3 hs).sbMenu
    IsBest (RetailMenu.Feasible a x d) (RetailMenu.payoff νL νM νH) m ↔
      (m.q false false = T.qL ∧ m.s false false + a * m.q false false - m.q false false ^ 2 =
        T.tL) ∧
      (m.q false true = T.qM ∧ m.s false true + a * m.q false true - m.q false true ^ 2 = T.tM) ∧
      (m.q true false = T.qM ∧ m.s true false + a * m.q true false - m.q true false ^ 2 = T.tM) ∧
      (m.q true true = T.qH ∧ m.s true true + a * m.q true true - m.q true true ^ 2 = T.tH) := by
  intro T
  set M := retailModel a x d νL νM νH hd h1 h2 h3 hs with hM
  let tr : RetailMenu → Bool → Bool → ℝ := fun m i j => m.s i j + a * m.q i j - m.q i j ^ 2
  let tri : RetailMenu → Bool → TriMenu := fun m i =>
    ⟨tr m false false, m.q false false, tr m i (!i), m.q i (!i), tr m true true, m.q true true⟩
  have hpay : ∀ m, RetailMenu.payoff νL νM νH m =
      1 / 2 * (M.payoff (tri m false) + M.payoff (tri m true)) := by
    intro m
    simp only [RetailMenu.payoff, ThreeTypeModel.payoff, tri, tr, hM, retailModel, Bool.not_true,
      Bool.not_false]
    ring
  have hfea : ∀ m, RetailMenu.Feasible a x d m → ∀ i, M.Feasible (tri m i) := by
    rintro m ⟨f1, f2, f3⟩ i
    simp only [(claim_3_retail_change a _ _ _ _).1] at f2 f3
    have g1 := f2 false false i (!i)
    have g2 := f2 false false true true
    have g3 := f2 i (!i) true true
    have g4 := f2 i (!i) false false
    have g5 := f2 true true i (!i)
    have g6 := f2 true true false false
    have k1 := f3 false false
    have k2 := f3 i (!i)
    have k3 := f3 true true
    refine ⟨⟨f1 _ _, f1 _ _, f1 _ _⟩, ?_, ?_, ?_, ?_⟩ <;>
      cases i <;> simp only [RetailMenu.par, Bool.cond_true, Bool.cond_false, Bool.not_true,
        Bool.not_false] at * <;>
      simp only [ThreeTypeModel.IC, ThreeTypeModel.UL, ThreeTypeModel.UM, ThreeTypeModel.UH,
        ThreeTypeModel.θM, ThreeTypeModel.θH, tri, tr, hM, retailModel, Bool.not_true,
        Bool.not_false]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    all_goals linarith
  have hopt := ThreeTypeModel.proposition_3_1_optimal_iff (M := M) (m := M.sbMenu)|>.2 rfl
  have hchar : (tri m false = T ∧ tri m true = T) ↔
      (m.q false false = T.qL ∧ m.s false false + a * m.q false false - m.q false false ^ 2 =
        T.tL) ∧
      (m.q false true = T.qM ∧ m.s false true + a * m.q false true - m.q false true ^ 2 = T.tM) ∧
      (m.q true false = T.qM ∧ m.s true false + a * m.q true false - m.q true false ^ 2 = T.tM) ∧
      (m.q true true = T.qH ∧ m.s true true + a * m.q true true - m.q true true ^ 2 = T.tH) := by
    generalize T = T'
    obtain ⟨tL, qL, tM, qM, tH, qH⟩ := T'
    simp only [tri, tr, TriMenu.mk.injEq, Bool.not_true, Bool.not_false]
    tauto
  rw [← hchar]
  have hT : ∃ m₀, RetailMenu.Feasible a x d m₀ ∧ tri m₀ false = T ∧ tri m₀ true = T := by
    let g : Bool → Bool → ℝ := fun i j => cond i (cond j T.qH T.qM) (cond j T.qM T.qL)
    let k : Bool → Bool → ℝ := fun i j => cond i (cond j T.tH T.tM) (cond j T.tM T.tL)
    refine ⟨⟨fun i j => k i j - a * g i j + g i j ^ 2, g⟩, ?_, ?_, ?_⟩
    · obtain ⟨⟨f1, f2, f3⟩, ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩, p1, p2, p3⟩ := hopt.1
      change 0 ≤ T.qL at f1
      change 0 ≤ T.qM at f2
      change 0 ≤ T.qH at f3
      change T.tL - 2 * x * T.qL ≥ T.tM - 2 * x * T.qM at c1
      change T.tL - 2 * x * T.qL ≥ T.tH - 2 * x * T.qH at c2
      change T.tM - (2 * x + d) * T.qM ≥ T.tH - (2 * x + d) * T.qH at c3
      change T.tM - (2 * x + d) * T.qM ≥ T.tL - (2 * x + d) * T.qL at c4
      change T.tH - (2 * x + 2 * d) * T.qH ≥ T.tM - (2 * x + 2 * d) * T.qM at c5
      change T.tH - (2 * x + 2 * d) * T.qH ≥ T.tL - (2 * x + 2 * d) * T.qL at c6
      change 0 ≤ T.tL - 2 * x * T.qL at p1
      change 0 ≤ T.tM - (2 * x + d) * T.qM at p2
      change 0 ≤ T.tH - (2 * x + 2 * d) * T.qH at p3
      refine ⟨fun i j => ?_, fun i j i' j' => ?_, fun i j => ?_⟩
      · cases i <;> cases j <;> assumption
      · cases i <;> cases j <;> cases i' <;> cases j' <;>
          simp only [retailProfit, RetailMenu.par, g, k, Bool.cond_true, Bool.cond_false] <;>
          linarith
      · cases i <;> cases j <;>
          simp only [retailProfit, RetailMenu.par, g, k, Bool.cond_true, Bool.cond_false] <;>
          linarith
    · change _ = (⟨T.tL, T.qL, T.tM, T.qM, T.tH, T.qH⟩ : TriMenu)
      simp only [tri, tr, g, k, TriMenu.mk.injEq, Bool.not_false, Bool.cond_true, Bool.cond_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
    · change _ = (⟨T.tL, T.qL, T.tM, T.qM, T.tH, T.qH⟩ : TriMenu)
      simp only [tri, tr, g, k, TriMenu.mk.injEq, Bool.not_true, Bool.cond_true, Bool.cond_false]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  obtain ⟨m₀, hf0, e1, e2⟩ := hT
  have hv : RetailMenu.payoff νL νM νH m₀ = M.payoff T := by rw [hpay, e1, e2]; ring
  constructor
  · intro h
    have k1 := hopt.2 _ (hfea m h.1 false)
    have k2 := hopt.2 _ (hfea m h.1 true)
    have k3 := h.2 m₀ hf0
    rw [hv, hpay m] at k3
    change _ ≤ M.payoff T at k1 k2
    have u : ∀ i, M.payoff T ≤ M.payoff (tri m i) → tri m i = T := fun i hi =>
      ThreeTypeModel.proposition_3_1_optimal_iff.1
        ⟨hfea m h.1 i, fun m' hm' => (hopt.2 m' hm').trans hi⟩
    exact ⟨u false (by linarith), u true (by linarith)⟩
  · rintro ⟨i1, i2⟩
    have em : m = m₀ := by
      have j1 := hchar.1 ⟨i1, i2⟩
      have a1 : tri m false = tri m₀ false := i1.trans e1.symm
      have a2 : tri m true = tri m₀ true := i2.trans e2.symm
      simp only [tri, tr, TriMenu.mk.injEq, Bool.not_true, Bool.not_false] at a1 a2
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a1
      obtain ⟨-, -, b7, b8, -, -⟩ := a2
      obtain ⟨s, q⟩ := m
      obtain ⟨s', q'⟩ := m₀
      simp only at b1 b2 b3 b4 b5 b6 b7 b8
      have fq : q = q' := by
        funext i j; cases i <;> cases j <;> assumption
      subst fq
      have fs : s = s' := by
        funext i j; cases i <;> cases j <;> linarith
      rw [fs]
    rw [em]
    refine ⟨hf0, fun m' hm' => ?_⟩
    have k1 := hopt.2 _ (hfea m' hm' false)
    have k2 := hopt.2 _ (hfea m' hm' true)
    change _ ≤ M.payoff T at k1 k2
    rw [hv, hpay m']; linarith

/-- **"A relatively inflexible contract"** (Laffont-Martimort, p. 106). If mixed parameter pairs are
unlikely, `νM < νH νL` (which implies `ρ > 0`), the optimal menu of Example 2 has a single quantity
and a single payment for all types except the one with two low parameters. -/
theorem claim_3_retail_inflexible {a x d νL νM νH : ℝ} (hd : 0 < d) (h1 : 0 < νL) (h2 : 0 < νM)
    (h3 : 0 < νH) (hs : νL + νM + νH = 1) (hν : νM < νH * νL) {m : RetailMenu}
    (hm : IsBest (RetailMenu.Feasible a x d) (RetailMenu.payoff νL νM νH) m) :
    0 < νL * νH - νM ^ 2 / 4 ∧
      (m.q false true = m.q true true ∧ m.q true false = m.q true true) ∧
      m.s false true = m.s true true ∧ m.s true false = m.s true true := by
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩, d1, d2⟩ := (claim_3_retail_optimal_iff hd h1 h2 h3 hs).1 hm
  obtain ⟨e1, -, e2, -⟩ := ThreeTypeModel.proposition_3_1_bunching
    (M := retailModel a x d νL νM νH hd h1 h2 h3 hs) hν
    (ThreeTypeModel.proposition_3_1_optimal_iff.2 rfl)
  rw [e1, ← d1] at b1 c1
  rw [e2, ← d2] at b2 c2
  rw [b1] at b2
  rw [c1] at c2
  refine ⟨?_, ⟨b1, c1⟩, by linarith, by linarith⟩
  have : νM < 1 := by linarith
  nlinarith

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Shut-down with a continuum of two-dimensional types

Laffont and Martimort, Section 3.3.3 (p. 107). Types `θ = (θ₁, θ₂)` lie in a square `[lo, hi]²` and
their distribution has a bounded density: `μ A ≤ B · volume A`. The agent's utility is
`t - θ₁ q₁ - θ₂ q₂` and the principal's payoff `V(q₁, q₂) - t`.

* `ScreenTwo`: incentive compatible, individually rational mechanisms with nonnegative outputs.
* `cutTransfer`, `cutOutput`: all transfers are lowered by `e` and the types whose rent was below
  `e` are shut down.
* `claim_3_exclusion`: if the least efficient type `(hi, hi)` produces a positive amount of both
  goods, then for every small `e > 0` the modified mechanism is feasible and strictly better.
* `claim_3_exclusion_not_optimal`: so no such mechanism is optimal.

This is the argument of the book, with the loss bounded by a multiple of `e²` and the gain equal to
`e` up to terms of the order `e³`. The hypothesis on the least efficient type is needed for the
order `e²`: only then is the set of excluded types contained in a rectangle with both sides of order
`e`. The book concludes that shut-down of a set of types with positive measure is always optimal;
what the argument proves is that a mechanism in which the least efficient type produces both goods
is never optimal.
-/

namespace Incentives.ParticipationConstraints

open MeasureTheory

/-- The rent of a type under a mechanism `(t, q₁, q₂)`. -/
def rentTwo (t q₁ q₂ : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : ℝ := t θ - (θ.1 * q₁ θ + θ.2 * q₂ θ)

/-- The square of types. -/
def square (lo hi : ℝ) : Set (ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.Icc lo hi

variable (μ : Measure (ℝ × ℝ)) (V : ℝ → ℝ → ℝ) (lo hi : ℝ) in
/-- **Section 3.3.3** (Laffont-Martimort, p. 107). Feasible mechanisms: measurable, nonnegative
outputs, incentive compatible and individually rational on the square, with an integrable payoff for
the principal. -/
structure ScreenTwo (t q₁ q₂ : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable t ∧ Measurable q₁ ∧ Measurable q₂
  nonneg : ∀ θ, 0 ≤ q₁ θ ∧ 0 ≤ q₂ θ
  ic : ∀ θ ∈ square lo hi, ∀ s ∈ square lo hi, t s - (θ.1 * q₁ s + θ.2 * q₂ s) ≤ rentTwo t q₁ q₂ θ
  ir : ∀ θ ∈ square lo hi, 0 ≤ rentTwo t q₁ q₂ θ
  integrable : Integrable (fun θ => V (q₁ θ) (q₂ θ) - t θ) μ

/-- Outputs after types with a rent below `e` have been shut down. -/
noncomputable def cutOutput (e : ℝ) (t q₁ q₂ q : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Set.indicator {θ | e ≤ rentTwo t q₁ q₂ θ} q

/-- Transfers lowered by `e`, and zero for the types that are shut down. -/
noncomputable def cutTransfer (e : ℝ) (t q₁ q₂ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Set.indicator {θ | e ≤ rentTwo t q₁ q₂ θ} fun θ => t θ - e

/-- **Shut-down of some types is profitable** (Laffont-Martimort, p. 107). Let the types be
distributed on the square with a density bounded by `B`, let no production have value 0, and let the
social surplus be bounded by `K`. If a feasible mechanism has positive outputs of both goods for the
least efficient type `(hi, hi)`, then for every sufficiently small `e > 0` lowering all transfers by
`e` and shutting down the types with a rent below `e` is feasible and strictly raises the
principal's expected payoff. -/
theorem claim_3_exclusion {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {V : ℝ → ℝ → ℝ}
    {lo hi B K : ℝ} (hlh : lo < hi) (hμ : ∀ᵐ θ ∂μ, θ ∈ square lo hi) (hB : 0 ≤ B)
    (hd : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal B * volume A) (hV : V 0 0 = 0)
    (hK : ∀ x y, 0 ≤ x → 0 ≤ y → V x y - lo * (x + y) ≤ K) {t q₁ q₂ : ℝ × ℝ → ℝ}
    (h : ScreenTwo μ V lo hi t q₁ q₂) (h1 : 0 < q₁ (hi, hi)) (h2 : 0 < q₂ (hi, hi)) :
    ∃ e₀, 0 < e₀ ∧ ∀ e, 0 < e → e < e₀ →
      ScreenTwo μ V lo hi (cutTransfer e t q₁ q₂) (cutOutput e t q₁ q₂ q₁)
        (cutOutput e t q₁ q₂ q₂) ∧
      ∫ θ, (V (q₁ θ) (q₂ θ) - t θ) ∂μ < ∫ θ, (V (cutOutput e t q₁ q₂ q₁ θ)
        (cutOutput e t q₁ q₂ q₂ θ) - cutTransfer e t q₁ q₂ θ) ∂μ := by
  classical
  set a := q₁ (hi, hi)
  set b := q₂ (hi, hi)
  have hK0 : 0 ≤ K := by have := hK 0 0 le_rfl le_rfl; rw [hV] at this; linarith
  have hab := mul_pos h1 h2
  have hden : 0 < (K + 1) * B + 1 := by positivity
  refine ⟨min 1 (a * b / ((K + 1) * B + 1)), lt_min one_pos (div_pos hab hden), fun e he hlt => ?_⟩
  have he1 : e < 1 := hlt.trans_le (min_le_left _ _)
  have he2 : e * ((K + 1) * B + 1) < a * b :=
    (lt_div_iff₀ hden).1 (hlt.trans_le (min_le_right _ _))
  have htop : (hi, hi) ∈ square lo hi := ⟨⟨hlh.le, le_rfl⟩, hlh.le, le_rfl⟩
  have hUm : Measurable (rentTwo t q₁ q₂) := by
    unfold rentTwo
    exact h.meas.1.sub ((measurable_fst.mul h.meas.2.1).add (measurable_snd.mul h.meas.2.2))
  have hE : MeasurableSet {θ | e ≤ rentTwo t q₁ q₂ θ} := measurableSet_le measurable_const hUm
  have cin : ∀ θ q, e ≤ rentTwo t q₁ q₂ θ → cutOutput e t q₁ q₂ q θ = q θ := fun θ q hθ =>
    Set.indicator_of_mem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ q
  have cout : ∀ θ q, ¬ e ≤ rentTwo t q₁ q₂ θ → cutOutput e t q₁ q₂ q θ = 0 := fun θ q hθ =>
    Set.indicator_of_notMem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ q
  have tin : ∀ θ, e ≤ rentTwo t q₁ q₂ θ → cutTransfer e t q₁ q₂ θ = t θ - e := fun θ hθ =>
    Set.indicator_of_mem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ _
  have tout : ∀ θ, ¬ e ≤ rentTwo t q₁ q₂ θ → cutTransfer e t q₁ q₂ θ = 0 := fun θ hθ =>
    Set.indicator_of_notMem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ _
  have hnew : (fun θ => V (cutOutput e t q₁ q₂ q₁ θ) (cutOutput e t q₁ q₂ q₂ θ) -
      cutTransfer e t q₁ q₂ θ) = Set.indicator {θ | e ≤ rentTwo t q₁ q₂ θ}
        fun θ => V (q₁ θ) (q₂ θ) - t θ + e := by
    funext θ
    by_cases hθ : e ≤ rentTwo t q₁ q₂ θ
    · rw [cin _ _ hθ, cin _ _ hθ, tin _ hθ, Set.indicator_of_mem (by exact hθ)]; ring
    · rw [cout _ _ hθ, cout _ _ hθ, tout _ hθ, Set.indicator_of_notMem (by exact hθ), hV, sub_zero]
  have hint : Integrable (fun θ => V (cutOutput e t q₁ q₂ q₁ θ) (cutOutput e t q₁ q₂ q₂ θ) -
      cutTransfer e t q₁ q₂ θ) μ := by
    rw [hnew]; exact (h.integrable.add (integrable_const e)).indicator hE
  have rentnew : ∀ θ, rentTwo (cutTransfer e t q₁ q₂) (cutOutput e t q₁ q₂ q₁)
      (cutOutput e t q₁ q₂ q₂) θ = max 0 (rentTwo t q₁ q₂ θ - e) := by
    intro θ
    by_cases hθ : e ≤ rentTwo t q₁ q₂ θ
    · rw [max_eq_right (sub_nonneg.2 hθ)]
      change cutTransfer e t q₁ q₂ θ - _ = t θ - _ - e
      rw [cin _ _ hθ, cin _ _ hθ, tin _ hθ]; ring
    · rw [max_eq_left (by linarith)]
      change cutTransfer e t q₁ q₂ θ - _ = 0
      rw [cout _ _ hθ, cout _ _ hθ, tout _ hθ]; ring
  refine ⟨⟨⟨(h.meas.1.sub_const e).indicator hE, h.meas.2.1.indicator hE,
    h.meas.2.2.indicator hE⟩, fun θ => ?_, fun θ hθ s hs => ?_, fun θ _ => ?_, hint⟩, ?_⟩
  · exact ⟨Set.indicator_nonneg (fun θ _ => (h.nonneg θ).1) θ,
      Set.indicator_nonneg (fun θ _ => (h.nonneg θ).2) θ⟩
  · rw [rentnew]
    by_cases hs' : e ≤ rentTwo t q₁ q₂ s
    · rw [cin _ _ hs', cin _ _ hs', tin _ hs']
      have := h.ic θ hθ s hs
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [cout _ _ hs', cout _ _ hs', tout _ hs']
      exact le_trans (by linarith) (le_max_left _ _)
  · rw [rentnew]; exact le_max_left _ _
  · -- the excluded types lie in a small rectangle
    set R : Set (ℝ × ℝ) := Set.Icc (hi - e / a) hi ×ˢ Set.Icc (hi - e / b) hi with hR
    have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hRv : μ.real R ≤ B * (e / a * (e / b)) := by
      have hvol : volume R = ENNReal.ofReal (e / a * (e / b)) := by
        rw [hR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          sub_sub_cancel, sub_sub_cancel, ENNReal.ofReal_mul (by positivity)]
      have := hd R hRm
      rw [hvol, ← ENNReal.ofReal_mul hB] at this
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    have hin : ∀ θ ∈ square lo hi, ¬ e ≤ rentTwo t q₁ q₂ θ → θ ∈ R := by
      rintro ⟨x, y⟩ hθ hlt'
      obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hθ
      have k1 := h.ic (x, y) ⟨⟨x1, x2⟩, y1, y2⟩ (hi, hi) htop
      have k2 := h.ir (hi, hi) htop
      unfold rentTwo at k2
      simp only at k1 k2 x1 x2 y1 y2
      have n1 := mul_nonneg (sub_nonneg.2 x2) h1.le
      have n2 := mul_nonneg (sub_nonneg.2 y2) h2.le
      change t (hi, hi) - (x * a + y * b) ≤ _ at k1
      change 0 ≤ t (hi, hi) - (hi * a + hi * b) at k2
      have m1 : (hi - x) * a ≤ e := by linarith
      have m2 : (hi - y) * b ≤ e := by linarith
      have m3 := (le_div_iff₀ h1).2 m1
      have m4 := (le_div_iff₀ h2).2 m2
      exact ⟨⟨by simp only; linarith, x2⟩, ⟨by simp only; linarith, y2⟩⟩
    have hpt : ∀ᵐ θ ∂μ, e - R.indicator (fun _ => K + e) θ ≤
        (V (cutOutput e t q₁ q₂ q₁ θ) (cutOutput e t q₁ q₂ q₂ θ) - cutTransfer e t q₁ q₂ θ) -
          (V (q₁ θ) (q₂ θ) - t θ) := by
      filter_upwards [hμ] with θ hθ
      have hKe : 0 ≤ K + e := by linarith
      by_cases hc : e ≤ rentTwo t q₁ q₂ θ
      · rw [cin _ _ hc, cin _ _ hc, tin _ hc]
        have : 0 ≤ R.indicator (fun _ => K + e) θ := Set.indicator_nonneg (fun _ _ => hKe) θ
        linarith
      · rw [cout _ _ hc, cout _ _ hc, tout _ hc, Set.indicator_of_mem (hin θ hθ hc), hV]
        obtain ⟨n1, n2⟩ := h.nonneg θ
        have k1 := h.ir θ hθ
        have k2 := hK _ _ n1 n2
        unfold rentTwo at k1
        have k3 := mul_le_mul_of_nonneg_right hθ.1.1 n1
        have k4 := mul_le_mul_of_nonneg_right hθ.2.1 n2
        linarith
    have hI := integral_mono_ae (((integrable_const e).sub
      ((integrable_const (K + e)).indicator hRm))) (hint.sub h.integrable) hpt
    simp only [Pi.sub_apply] at hI
    rw [integral_sub (integrable_const e) ((integrable_const (K + e)).indicator hRm),
      integral_sub hint h.integrable, integral_const, integral_indicator_const _ hRm] at hI
    simp only [probReal_univ, smul_eq_mul, one_mul] at hI
    have hfin : μ.real R * (K + e) < e := by
      have s1 : μ.real R * (K + e) ≤ B * (e / a * (e / b)) * (K + 1) :=
        mul_le_mul hRv (by linarith) (by linarith) (by positivity)
      have s2 : B * (e / a * (e / b)) * (K + 1) = e * (e * ((K + 1) * B) / (a * b)) := by
        field_simp
      have s3 : e * ((K + 1) * B) / (a * b) < 1 := by
        rw [div_lt_one hab]; linarith
      rw [s2] at s1
      exact s1.trans_lt (by simpa using mul_lt_mul_of_pos_left s3 he)
    linarith

/-- **"The shut-down of a subset of types is always optimal"** (Laffont-Martimort, p. 107), precise
form: a mechanism in which the least efficient type produces positive amounts of both goods is not
optimal among the feasible mechanisms. -/
theorem claim_3_exclusion_not_optimal {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {V : ℝ → ℝ → ℝ} {lo hi B K : ℝ} (hlh : lo < hi)
    (hμ : ∀ᵐ θ ∂μ, θ ∈ square lo hi) (hB : 0 ≤ B)
    (hd : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal B * volume A) (hV : V 0 0 = 0)
    (hK : ∀ x y, 0 ≤ x → 0 ≤ y → V x y - lo * (x + y) ≤ K) {t q₁ q₂ : ℝ × ℝ → ℝ}
    (h : ScreenTwo μ V lo hi t q₁ q₂)
    (hopt : ∀ t' q₁' q₂', ScreenTwo μ V lo hi t' q₁' q₂' →
      ∫ θ, (V (q₁' θ) (q₂' θ) - t' θ) ∂μ ≤ ∫ θ, (V (q₁ θ) (q₂ θ) - t θ) ∂μ) :
    q₁ (hi, hi) = 0 ∨ q₂ (hi, hi) = 0 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨n1, n2⟩ := h.nonneg (hi, hi)
  obtain ⟨e₀, he₀, H⟩ := claim_3_exclusion hlh hμ hB hd hV hK h
    (lt_of_le_of_ne n1 (Ne.symm hc.1)) (lt_of_le_of_ne n2 (Ne.symm hc.2))
  obtain ⟨h1, h2⟩ := H (e₀ / 2) (half_pos he₀) (half_lt_self he₀)
  exact absurd (hopt _ _ _ h1) (not_le.2 h2)

/-- Instance: types uniform on `[1, 2]²`, `V(q₁, q₂) = 100 q₁/(1 + q₁) + 100 q₂/(1 + q₂)`, and the
contract `q₁ = q₂ = 1`, `t = 4` for all types. All hypotheses of `claim_3_exclusion` hold, and the
principal's payoff is positive, so the gain from exclusion is not due to a loss-making mechanism. -/
theorem claim_3_exclusion_instance : ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ),
    let V : ℝ → ℝ → ℝ := fun x y => 100 * x / (1 + x) + 100 * y / (1 + y)
    (∀ᵐ θ ∂μ, θ ∈ square 1 2) ∧
    (∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal 1 * volume A) ∧ V 0 0 = 0 ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → V x y - 1 * (x + y) ≤ 200) ∧
    ScreenTwo μ V 1 2 (fun _ => 4) (fun _ => 1) (fun _ => 1) ∧
    0 < ∫ _ : ℝ × ℝ, (V 1 1 - 4) ∂μ := by
  have hsq : MeasurableSet (square 1 2) := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume (square 1 2) = 1 := by
    unfold square
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have hp : IsProbabilityMeasure (volume.restrict (square 1 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, hv]⟩
  have hbd : ∀ x : ℝ, 0 ≤ x → 100 * x / (1 + x) ≤ 100 := fun x hx => by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨volume.restrict (square 1 2), hp, ae_restrict_mem hsq, fun A _ => ?_, by norm_num,
    fun x y hx hy => ?_, ⟨⟨measurable_const, measurable_const, measurable_const⟩,
      fun _ => ⟨zero_le_one, zero_le_one⟩, fun θ _ s _ => ?_, fun θ hθ => ?_,
      integrable_const _⟩, ?_⟩
  · rw [ENNReal.ofReal_one, one_mul]; exact Measure.restrict_apply_le _ _
  · have := hbd x hx
    have := hbd y hy
    simp only; linarith
  · exact le_rfl
  · unfold rentTwo
    have := hθ.1.2
    have := hθ.2.2
    simp only; linarith
  · rw [integral_const, probReal_univ]; norm_num

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Type-dependent participation constraints and countervailing incentives

Laffont and Martimort, Section 3.4.1 (pp. 108-112). The efficient type has a better outside option:
the participation constraints are `U_e ≥ u + U0` and `U_i ≥ u` (the book has `u = 0`; the general
`u` serves the applications of Section 3.4.2).

* `OutsideModel`: gross surplus `G` with strictly decreasing derivative, costs `cL < cH`. The book's
  model is `OutsideModel.ofBasic`. Neither the sign of the costs nor `G' > 0` is needed, which
  allows the application to bypass.
* `outside_optimal_iff`: the optimal contracts are described by two separate problems with one kink
  each, at `T = U0/Δθ`.
* `claim_3_case_1`, ..., `claim_3_case_5`: the five regimes, each as a characterisation of the
  optimal contracts among all incentive-feasible ones, with the binding constraints.
* `claim_3_outside_exists`: for every value of `U0` there is exactly one optimal contract.

Corrections and additions. Case 4 needs the upper bound `U0 ≤ Δθ qCI`, which appears in the book
only through the definition of Case 5. The statement on p. 112 that for `U0 > Δθ q*` the inefficient
type "captures a strictly positive rent" is false in Case 4, where his rent is zero
(`claim_3_case_4_rent_printed_false`); the rent is positive exactly in Case 5. The output `qCI` of
(3.35) exists only if `S'` falls below `θ - ((1 - ν)/ν) Δθ`; otherwise Case 5 does not occur and
Case 4 covers all `U0 ≥ Δθ q*`. For large `U0` the principal prefers not to employ the efficient
type at all (`claim_3_exclude_efficient`); the five cases describe the best contract that employs
both types. -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- A two-type model with gross surplus `G`, marginal costs `cL < cH`, probability `ν` of the
efficient type. `attain`: the first-best output of the efficient type is finite. -/
structure OutsideModel where
  G : ℝ → ℝ
  G' : ℝ → ℝ
  cL : ℝ
  cH : ℝ
  ν : ℝ
  conc : ConcaveFn G G'
  c_lt : cL < cH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  attain : ∃ b, 0 < b ∧ G' b < cL

namespace OutsideModel

/-- The model of Chapter 2. -/
def ofBasic (B : BasicModel) : OutsideModel :=
  ⟨B.S, B.S', B.θL, B.θH, B.ν, B.surplus.concaveFn, B.θ_lt, B.ν_pos, B.ν_lt, B.attain⟩

variable (M : OutsideModel)

/-- The cost difference. -/
def Δ : ℝ := M.cH - M.cL

/-- The program in rents and outputs. -/
def prog : Program ℝ :=
  Menu.program (Set.Ici 0) M.G M.G (fun q => M.cL * q) (fun q => M.cH * q) M.ν

/-- The efficient type's first-best output `q*`. -/
noncomputable def qL : ℝ := output M.G M.cL

/-- The inefficient type's first-best output. -/
noncomputable def qH : ℝ := output M.G M.cH

/-- The inefficient type's second-best output without type-dependent outside options. -/
noncomputable def qSB : ℝ := output M.G (M.cH + M.ν / (1 - M.ν) * M.Δ)

/-- The virtual cost `θ - ((1 - ν)/ν) Δθ` of (3.35). -/
noncomputable def cCI : ℝ := M.cL - (1 - M.ν) / M.ν * M.Δ

/-- The efficient type's output under countervailing incentives, (3.35). -/
noncomputable def qCI : ℝ := output M.G M.cCI

variable {M}

theorem Δ_pos : 0 < M.Δ := sub_pos.2 M.c_lt

theorem k_pos : 0 < M.ν / (1 - M.ν) * M.Δ :=
  mul_pos (div_pos M.ν_pos (sub_pos.2 M.ν_lt)) M.Δ_pos

theorem k'_pos : 0 < (1 - M.ν) / M.ν * M.Δ :=
  mul_pos (div_pos (sub_pos.2 M.ν_lt) M.ν_pos) M.Δ_pos

theorem attain_of_le {c : ℝ} (hc : M.cL ≤ c) : ∃ b, 0 < b ∧ M.G' b < c :=
  M.attain.imp fun _ h => ⟨h.1, h.2.trans_le hc⟩

theorem qL_spec : OutputMax (fun x => M.G x - M.cL * x) M.qL := conc_spec M.conc M.attain

theorem qH_spec : OutputMax (fun x => M.G x - M.cH * x) M.qH :=
  conc_spec M.conc (attain_of_le M.c_lt.le)

theorem qSB_spec : OutputMax (fun x => M.G x - (M.cH + M.ν / (1 - M.ν) * M.Δ) * x) M.qSB :=
  conc_spec M.conc (attain_of_le (by linarith [M.c_lt, M.k_pos]))

/-- `q̄SB ≤ q̄* ≤ q*`, strictly where positive. -/
theorem outputs_order : 0 ≤ M.qSB ∧ M.qSB ≤ M.qH ∧ M.qH ≤ M.qL ∧
    (0 < M.qH → M.qSB < M.qH ∧ M.qH < M.qL) := by
  have hk := M.k_pos
  have h1 := M.qL_spec
  have h2 := M.qH_spec
  have h3 := M.qSB_spec
  have h4 := conc_anti M.conc M.c_lt.le h1 h2
  exact ⟨h3.1, conc_anti M.conc (by linarith) h2 h3, h4, fun h =>
    ⟨conc_strictAnti M.conc (by linarith) h2 h3 h,
      conc_strictAnti M.conc M.c_lt h1 h2 (h.trans_le h4)⟩⟩

/-- Reduction to two problems with a kink. If `xs` and `ys ≤ xs` are the strict maximisers of the
two kinked objectives with kink at `T = U0/Δ`, there is exactly one optimal contract; it has the
outputs `xs`, `ys` and the smallest compatible rents. -/
theorem outside_optimal_iff {U0 u xs ys : ℝ}
    (hx : StrictMax (kinkObj M.G M.cCI ((1 - M.ν) / M.ν * M.Δ) (U0 / M.Δ)) xs)
    (hy : StrictMax (kinkObj M.G M.cH (M.ν / (1 - M.ν) * M.Δ) (U0 / M.Δ)) ys) (hxy : ys ≤ xs)
    {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔ K.qe = xs ∧ K.qi = ys ∧
      K.Ue = u + max U0 (M.Δ * ys) ∧ K.Ui = u + max 0 (U0 - M.Δ * xs) := by
  have hν := M.ν_pos
  have hn : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have hD := M.Δ_pos
  have hmax : ∀ z, max U0 (M.Δ * z) = M.Δ * max (U0 / M.Δ) z := by
    intro z
    rw [mul_max_of_nonneg _ _ hD.le, mul_div_cancel₀ _ hD.ne']
  have hΦ : ∀ z, M.prog.Φ z = M.Δ * z := fun z => by
    change M.cH * z - M.cL * z = _; unfold Δ; ring
  have hr1 : ∀ z, max (u + U0) (u + M.prog.Φ z) = u + max U0 (M.Δ * z) := fun z => by
    rw [hΦ, max_add_add_left]
  have hr2 : ∀ z, max u (u + U0 - M.prog.Φ z) = u + max 0 (U0 - M.Δ * z) := fun z => by
    rw [hΦ, ← max_add_add_left, add_zero]; congr 1; ring
  have hred : ∀ x y, M.prog.reduced (u + U0) u x y =
      M.ν * kinkObj M.G M.cCI ((1 - M.ν) / M.ν * M.Δ) (U0 / M.Δ) x +
        (1 - M.ν) * kinkObj M.G M.cH (M.ν / (1 - M.ν) * M.Δ) (U0 / M.Δ) y - u := by
    intro x y
    have e : max 0 (U0 - M.Δ * x) = M.Δ * max (U0 / M.Δ) x - M.Δ * x := by
      rw [← hmax, ← sub_self (M.Δ * x), max_sub_sub_right, max_comm]
    unfold Program.reduced
    rw [hr1, hr2, e, hmax]
    change M.ν * (M.G x - M.cL * x - _) + (1 - M.ν) * (M.G y - M.cH * y - _) = _
    unfold kinkObj cCI
    field_simp
    ring
  have hord : ∀ x y : ℝ, M.prog.Φ y ≤ M.prog.Φ x ↔ y ≤ x := fun x y => by
    rw [hΦ, hΦ, mul_le_mul_iff_right₀ hD]
  rw [Program.optimal_outside_iff (P := M.prog) M.ν_pos M.ν_lt, hr1, hr2]
  constructor
  · rintro ⟨⟨⟨h1, h2, -⟩, h3⟩, h4, h5⟩
    have h6 := h3 xs hx.1 ys hy.1 ((hord _ _).2 hxy)
    rw [hred, hred] at h6
    have a1 := mul_le_mul_of_nonneg_left (hx.le h1) hν.le
    have a2 := mul_le_mul_of_nonneg_left (hy.le h2) hn.le
    have b1 := hx.eq h1 (le_of_mul_le_mul_left (by linarith) hν)
    have b2 := hy.eq h2 (le_of_mul_le_mul_left (by linarith) hn)
    rw [b2] at h4
    rw [b1] at h5
    exact ⟨b1, b2, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2]
    refine ⟨⟨⟨hx.1, hy.1, (hord _ _).2 hxy⟩, fun x hx' y hy' _ => ?_⟩, h3, h4⟩
    rw [hred, hred]
    have a1 := mul_le_mul_of_nonneg_left (hx.le hx') hν.le
    have a2 := mul_le_mul_of_nonneg_left (hy.le hy') hn.le
    linarith

/-- The efficient type's output problem when `U0 ≤ Δ q*`: first best. -/
theorem efficient_low {T : ℝ} (hT : T ≤ M.qL) :
    StrictMax (kinkObj M.G M.cCI ((1 - M.ν) / M.ν * M.Δ) T) M.qL := by
  refine kink_low M.conc k'_pos.le ?_ hT
  have e : M.cCI + (1 - M.ν) / M.ν * M.Δ = M.cL := by unfold cCI; ring
  rw [e]; exact qL_spec

/-- The efficient type's output problem in the intermediate range: the output is at the kink. -/
theorem efficient_mid {T : ℝ} (hT : M.qL ≤ T) (h : ∀ x, 0 < x → x < T → M.cCI < M.G' x) :
    StrictMax (kinkObj M.G M.cCI ((1 - M.ν) / M.ν * M.Δ) T) T := by
  refine kink_mid M.conc k'_pos.le ?_ hT h
  have e : M.cCI + (1 - M.ν) / M.ν * M.Δ = M.cL := by unfold cCI; ring
  rw [e]; exact qL_spec

/-- **Case 1, irrelevance of the outside opportunity** (Laffont-Martimort, p. 108): `U0 ≤ Δθ q̄SB`.
The optimal contract is the one of Proposition 2.1: the efficient type's incentive constraint and
the inefficient type's participation constraint bind, and (3.33) holds, strictly if `U0 < Δθ q̄SB`.
-/
theorem claim_3_case_1 {U0 u : ℝ} (hU : U0 ≤ M.Δ * M.qSB) {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔ K.qe = M.qL ∧ K.qi = M.qSB ∧
      K.Ue = K.Ui + M.Δ * M.qSB ∧ K.Ui = u := by
  obtain ⟨o1, o2, o3, -⟩ := M.outputs_order
  have hD := M.Δ_pos
  have hT : U0 / M.Δ ≤ M.qSB := (div_le_iff₀' hD).2 hU
  rw [outside_optimal_iff (efficient_low (hT.trans (o2.trans o3)))
    (kink_low M.conc k_pos.le qSB_spec hT) (o2.trans o3), max_eq_right hU,
    max_eq_left (by linarith [mul_le_mul_of_nonneg_left (o2.trans o3) hD.le]), add_zero]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨a, b, ?_, d⟩ <;> rw [c, d]

/-- **Case 2, outside opportunity and incentive constraint both bind** (Laffont-Martimort,
pp. 108-109): `Δθ q̄SB ≤ U0 ≤ Δθ q̄*`. The inefficient type's output is `U0/Δθ`, between the
second-best and the first-best level; (2.20), (3.33) and (3.34) bind. -/
theorem claim_3_case_2 {U0 u : ℝ} (h1 : M.Δ * M.qSB ≤ U0) (h2 : U0 ≤ M.Δ * M.qH)
    {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔ K.qe = M.qL ∧ M.Δ * K.qi = U0 ∧ K.Ue = u + U0 ∧
      K.Ue = K.Ui + M.Δ * K.qi ∧ K.Ui = u := by
  obtain ⟨o1, o2, o3, -⟩ := M.outputs_order
  have hD := M.Δ_pos
  have t1 : M.qSB ≤ U0 / M.Δ := (le_div_iff₀' hD).2 h1
  have t2 : U0 / M.Δ ≤ M.qH := (div_le_iff₀' hD).2 h2
  have e : M.Δ * (U0 / M.Δ) = U0 := mul_div_cancel₀ _ hD.ne'
  rw [outside_optimal_iff (efficient_low (t2.trans o3))
    (kink_mid M.conc k_pos.le qSB_spec t1 fun x h0 hx =>
      conc_deriv_gt M.conc qH_spec h0 (hx.trans_le t2)) (t2.trans o3), e, max_self,
    max_eq_left (by linarith [mul_le_mul_of_nonneg_left o3 hD.le]), add_zero]
  constructor
  · rintro ⟨a, b, c, d⟩; rw [b, e]; exact ⟨a, rfl, c, by rw [c, d], d⟩
  · rintro ⟨a, b, c, -, d⟩; exact ⟨a, by rw [eq_div_iff hD.ne', mul_comm, b], c, d⟩

/-- **Case 3, both participation constraints bind** (Laffont-Martimort, p. 109):
`Δθ q̄* ≤ U0 ≤ Δθ q*`. Both outputs are first best and both types get their reservation utility. -/
theorem claim_3_case_3 {U0 u : ℝ} (h1 : M.Δ * M.qH ≤ U0) (h2 : U0 ≤ M.Δ * M.qL)
    {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔
      K.qe = M.qL ∧ K.qi = M.qH ∧ K.Ue = u + U0 ∧ K.Ui = u := by
  have hD := M.Δ_pos
  rw [outside_optimal_iff (efficient_low ((div_le_iff₀' hD).2 h2))
    (kink_high M.conc k_pos.le qH_spec ((le_div_iff₀' hD).2 h1)) M.outputs_order.2.2.1,
    max_eq_left h1, max_eq_left (by linarith), add_zero]

/-- **Case 4, the inefficient type's incentive constraint binds** (Laffont-Martimort, pp. 109-110):
`U0 ≥ Δθ q*`, and `S'` exceeds the virtual cost `θ - ((1 - ν)/ν) Δθ` below `U0/Δθ`. The efficient
type's output is `U0/Δθ`, distorted upwards; both participation constraints bind. -/
theorem claim_3_case_4 {U0 u : ℝ} (h1 : M.Δ * M.qL ≤ U0)
    (h2 : ∀ x, 0 < x → x < U0 / M.Δ → M.cCI < M.G' x) {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔ M.Δ * K.qe = U0 ∧ K.qi = M.qH ∧ K.Ue = u + U0 ∧
      K.Ui = u ∧ K.Ui = K.Ue - M.Δ * K.qe := by
  obtain ⟨o1, o2, o3, -⟩ := M.outputs_order
  have hD := M.Δ_pos
  have t1 : M.qL ≤ U0 / M.Δ := (le_div_iff₀' hD).2 h1
  have e : M.Δ * (U0 / M.Δ) = U0 := mul_div_cancel₀ _ hD.ne'
  rw [outside_optimal_iff (efficient_mid t1 h2)
    (kink_high M.conc k_pos.le qH_spec (o3.trans t1)) (o3.trans t1), e, sub_self, max_self,
    max_eq_left ((mul_le_mul_of_nonneg_left o3 hD.le).trans h1), add_zero]
  constructor
  · rintro ⟨a, b, c, d⟩
    rw [a, e]; exact ⟨rfl, b, c, d, by rw [c, d]; ring⟩
  · rintro ⟨a, b, c, d, -⟩; exact ⟨by rw [eq_div_iff hD.ne', mul_comm, a], b, c, d⟩

/-- `qCI` solves (3.35): it is the output for the cost `cCI`, larger than the first-best output. -/
theorem qCI_spec (h : ∃ b, 0 < b ∧ M.G' b < M.cCI) :
    OutputMax (fun x => M.G x - M.cCI * x) M.qCI ∧ M.qL ≤ M.qCI ∧
      (0 < M.qCI → M.qL < M.qCI ∧ M.G' M.qCI = M.cL - (1 - M.ν) / M.ν * M.Δ) := by
  have h1 := conc_spec M.conc h
  have hc : M.cCI < M.cL := by have := M.k'_pos; unfold cCI; linarith
  exact ⟨h1, conc_anti M.conc hc.le h1 qL_spec,
    fun h0 => ⟨conc_strictAnti M.conc hc h1 qL_spec h0, (conc_iff_foc M.conc h0).1 h1⟩⟩

/-- Case 4 when `qCI` exists: the range is `Δθ q* ≤ U0 ≤ Δθ qCI`. -/
theorem claim_3_case_4_range (h : ∃ b, 0 < b ∧ M.G' b < M.cCI) {U0 u : ℝ}
    (h1 : M.Δ * M.qL ≤ U0) (h2 : U0 ≤ M.Δ * M.qCI) {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔ M.Δ * K.qe = U0 ∧ K.qi = M.qH ∧ K.Ue = u + U0 ∧
      K.Ui = u ∧ K.Ui = K.Ue - M.Δ * K.qe :=
  claim_3_case_4 h1 fun _ h0 hx => conc_deriv_gt M.conc (qCI_spec h).1 h0
    (hx.trans_le ((div_le_iff₀' M.Δ_pos).2 h2))

/-- **Case 5, countervailing incentives, (3.35)** (Laffont-Martimort, pp. 110-111):
`U0 ≥ Δθ qCI`. The efficient type's participation constraint and the inefficient type's incentive
constraint bind; the inefficient type's output is first best and his rent is `U0 - Δθ qCI`. -/
theorem claim_3_case_5 (h : ∃ b, 0 < b ∧ M.G' b < M.cCI) {U0 u : ℝ} (hU : M.Δ * M.qCI ≤ U0)
    {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost (u + U0) u) K ↔ K.qe = M.qCI ∧ K.qi = M.qH ∧ K.Ue = u + U0 ∧
      K.Ui = u + (U0 - M.Δ * M.qCI) := by
  obtain ⟨o1, o2, o3, -⟩ := M.outputs_order
  obtain ⟨s1, s2, -⟩ := qCI_spec h
  have hD := M.Δ_pos
  have t1 : M.qCI ≤ U0 / M.Δ := (le_div_iff₀' hD).2 hU
  rw [outside_optimal_iff (kink_high M.conc k'_pos.le s1 t1)
    (kink_high M.conc k_pos.le qH_spec ((o3.trans s2).trans t1)) (o3.trans s2),
    max_eq_left ((mul_le_mul_of_nonneg_left (o3.trans s2) hD.le).trans hU),
    max_eq_right (by linarith)]

/-- **Existence and uniqueness** for every value of the outside opportunity, positive or not. -/
theorem claim_3_outside_exists (U0 u : ℝ) :
    ∃! K, M.prog.IsOptimal (exPost (u + U0) u) K := by
  obtain ⟨o1, o2, o3, -⟩ := M.outputs_order
  have hD := M.Δ_pos
  obtain ⟨xs, hx, hx1⟩ : ∃ xs, StrictMax (kinkObj M.G M.cCI ((1 - M.ν) / M.ν * M.Δ) (U0 / M.Δ)) xs ∧
      M.qL ≤ xs := by
    rcases le_total (U0 / M.Δ) M.qL with hT | hT
    · exact ⟨_, efficient_low hT, le_rfl⟩
    · by_cases h : ∀ x, 0 < x → x < U0 / M.Δ → M.cCI < M.G' x
      · exact ⟨_, efficient_mid hT h, hT⟩
      · push Not at h
        obtain ⟨x, x0, x1, x2⟩ := h
        have hb : ∃ b, 0 < b ∧ M.G' b < M.cCI :=
          ⟨U0 / M.Δ, x0.trans x1, (M.conc.anti x0 (x0.trans x1) x1).trans_le x2⟩
        obtain ⟨s1, s2, -⟩ := qCI_spec hb
        refine ⟨_, kink_high M.conc k'_pos.le s1 ?_, s2⟩
        by_contra hc
        exact absurd (conc_deriv_gt M.conc s1 x0 (x1.trans (not_le.1 hc))) (not_lt.2 x2)
  obtain ⟨ys, hy, hy1⟩ : ∃ ys, StrictMax (kinkObj M.G M.cH (M.ν / (1 - M.ν) * M.Δ) (U0 / M.Δ)) ys ∧
      ys ≤ M.qH := by
    rcases le_total (U0 / M.Δ) M.qSB with hT | hT
    · exact ⟨_, kink_low M.conc k_pos.le qSB_spec hT, o2⟩
    · rcases le_total (U0 / M.Δ) M.qH with hT' | hT'
      · exact ⟨_, kink_mid M.conc k_pos.le qSB_spec hT fun x h0 hx =>
          conc_deriv_gt M.conc qH_spec h0 (hx.trans_le hT'), hT'⟩
      · exact ⟨_, kink_high M.conc k_pos.le qH_spec hT', le_rfl⟩
  have key := fun K => outside_optimal_iff (u := u) hx hy (hy1.trans (o3.trans hx1)) (K := K)
  refine ⟨⟨u + max U0 (M.Δ * ys), xs, u + max 0 (U0 - M.Δ * xs), ys⟩,
    (key _).2 ⟨rfl, rfl, rfl, rfl⟩, fun K hK => ?_⟩
  obtain ⟨a, b, c, d⟩ := (key K).1 hK
  obtain ⟨Ue, qe, Ui, qi⟩ := K
  simp only at a b c d
  rw [a, b, c, d]

/-- The optimal contract in transfers: the statements above concern the menus with rents
`t_e - cL q_e` and `t_i - cH q_i`. -/
theorem claim_3_outside_transfers {ue ui : ℝ} {m : Menu ℝ} :
    m.IsOptimal (Set.Ici 0) M.G M.G (fun q => M.cL * q) (fun q => M.cH * q) M.ν (exPost ue ui) ↔
      M.prog.IsOptimal (exPost ue ui) (m.toRent (fun q => M.cL * q) (fun q => M.cH * q)) :=
  Menu.isOptimal_iff _ _ _ _ _ _ _ _

/-- **The inefficient type's rent in Case 4** (Laffont-Martimort, p. 112). The book says that for
`U0 > Δθ q*` the inefficient type captures a strictly positive rent. With `S(q) = 100 q/(1 + q)`,
costs 1 and 4, `ν = 9/10` and `U0 = 30 > Δθ q* = 27` his rent at every optimal contract is zero. -/
theorem claim_3_case_4_rent_printed_false : ∃ (M : OutsideModel) (U0 : ℝ), M.Δ * M.qL < U0 ∧
    (∃ K, M.prog.IsOptimal (exPost U0 0) K) ∧
    ∀ K, M.prog.IsOptimal (exPost U0 0) K → K.Ui = 0 := by
  let M := ofBasic (BasicModel.satModel 1 4 (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by
    norm_num))
  have hq : M.qL = 9 := conc_eq_of_foc M.conc (by norm_num) (by norm_num [M, ofBasic,
    BasicModel.satModel])
  have hD : M.Δ = 3 := by norm_num [Δ, M, ofBasic, BasicModel.satModel]
  have hc : M.cCI = 2 / 3 := by unfold cCI; rw [hD]; norm_num [M, ofBasic, BasicModel.satModel]
  have h2 : ∀ x : ℝ, 0 < x → x < 30 / M.Δ → M.cCI < M.G' x := by
    intro x h0 hx
    rw [hD] at hx
    rw [hc]
    change 2 / 3 < 100 / (1 + x) ^ 2
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h1 : M.Δ * M.qL ≤ 30 := by rw [hD, hq]; norm_num
  have key := fun K => claim_3_case_4 (u := 0) h1 h2 (K := K)
  have ex := M.claim_3_outside_exists 30 0
  rw [zero_add] at key ex
  exact ⟨M, 30, by rw [hD, hq]; norm_num, ex.exists, fun K hK => ((key K).1 hK).2.2.2.1⟩

/-- The inefficient type's rent is positive exactly in Case 5: at an optimal contract
`U_i > u` iff `qCI` exists and `U0 > Δθ qCI`. -/
theorem claim_3_rent_positive_iff {U0 u : ℝ} {K : RentContract ℝ}
    (hK : M.prog.IsOptimal (exPost (u + U0) u) K) :
    u < K.Ui ↔ (∃ b, 0 < b ∧ M.G' b < M.cCI) ∧ M.Δ * M.qCI < U0 := by
  have hD := M.Δ_pos
  obtain ⟨o1, o2, o3, -⟩ := M.outputs_order
  constructor
  · intro h
    have hL : M.Δ * M.qL < U0 := by
      by_contra hc
      rw [not_lt] at hc
      rcases le_total U0 (M.Δ * M.qSB) with h1 | h1
      · exact h.ne' ((claim_3_case_1 h1).1 hK).2.2.2
      · rcases le_total U0 (M.Δ * M.qH) with h2 | h2
        · exact h.ne' ((claim_3_case_2 h1 h2).1 hK).2.2.2.2
        · exact h.ne' ((claim_3_case_3 h2 hc).1 hK).2.2.2
    have hb : ∃ b, 0 < b ∧ M.G' b < M.cCI := by
      by_contra hc
      push Not at hc
      refine h.ne' ((claim_3_case_4 hL.le fun x h0 _ => ?_).1 hK).2.2.2.1
      exact (hc (x + 1) (by linarith)).trans_lt
        (M.conc.anti h0 (show (0 : ℝ) < x + 1 by linarith) (by linarith))
    refine ⟨hb, ?_⟩
    by_contra hc
    exact h.ne' ((claim_3_case_4_range hb hL.le (not_lt.1 hc)).1 hK).2.2.2.1
  · rintro ⟨hb, h⟩
    rw [((claim_3_case_5 hb h.le).1 hK).2.2.2]; linarith

/-- **Excluding the efficient type.** If `U0` exceeds `ν (S(x) - cL x) + (1 - ν) Δθ x` for all
outputs `x`, then every incentive-feasible contract that employs both types is worse for the
principal than employing the inefficient type alone at his first-best output, a contract the
efficient type (who would get `Δθ q̄* ≤ U0` from it) does not take. The five cases of the book do
not consider this possibility; it is mentioned for the bypass example on p. 113. -/
theorem claim_3_exclude_efficient {U0 : ℝ}
    (hU : ∀ x, 0 ≤ x → M.ν * (M.G x - M.cL * x) + (1 - M.ν) * (M.Δ * x) < U0)
    {K : RentContract ℝ} (hK : M.prog.Feasible (exPost U0 0) K) :
    M.prog.payoff K < (1 - M.ν) * (M.G M.qH - M.cH * M.qH) := by
  obtain ⟨⟨h1, h2⟩, ⟨-, h4⟩, h5, -⟩ := hK
  have hn : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have a := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h2) hn.le
  have b := hU _ h1
  change K.Ue - (M.cH * K.qe - M.cL * K.qe) ≤ K.Ui at h4
  have c := mul_le_mul_of_nonneg_left h4 hn.le
  have d := mul_le_mul_of_nonneg_left h5 M.ν_pos.le
  have e := mul_le_mul_of_nonneg_left h5 hn.le
  change M.ν * (M.G K.qe - M.cL * K.qe - K.Ue) + (1 - M.ν) * (M.G K.qi - M.cH * K.qi - K.Ui) < _
  simp only at a
  unfold Δ at b
  linarith

/-- Instance in which all five cases occur: `S(q) = 100 q/(1 + q)`, costs 1 and 4, `ν = 9/10`. The
thresholds are ordered and `qCI` exists. -/
theorem claim_3_five_cases_instance : ∃ M : OutsideModel, 0 < M.qSB ∧ M.qSB < M.qH ∧ M.qH < M.qL ∧
    (∃ b, 0 < b ∧ M.G' b < M.cCI) ∧ M.qL < M.qCI := by
  let M := ofBasic (BasicModel.satModel 1 4 (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by
    norm_num))
  have hD : M.Δ = 3 := by norm_num [Δ, M, ofBasic, BasicModel.satModel]
  have hc : M.cCI = 2 / 3 := by unfold cCI; rw [hD]; norm_num [M, ofBasic, BasicModel.satModel]
  have hb : ∃ b, 0 < b ∧ M.G' b < M.cCI := ⟨19, by norm_num, by
    rw [hc]; norm_num [M, ofBasic, BasicModel.satModel]⟩
  have h0 : 0 < M.qSB := by
    refine (conc_pos_iff M.conc M.qSB_spec).2 ⟨1 / 10, by norm_num, ?_⟩
    rw [hD]; norm_num [M, ofBasic, BasicModel.satModel]
  obtain ⟨-, o2, -, o4⟩ := M.outputs_order
  obtain ⟨p1, p2⟩ := o4 (h0.trans_le o2)
  obtain ⟨-, s2, s3⟩ := qCI_spec hb
  exact ⟨M, h0, p1, p2, hb, (s3 (((h0.trans p1).trans p2).trans_le s2)).1⟩

end OutsideModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Countervailing incentives with three types

Laffont and Martimort, p. 113: with more than two types and type-dependent reservation utilities, an
intermediate type may attract both the more efficient and the less efficient type; the two
distortions conflict with the monotonicity of outputs, and intermediate types are pooled. The book
gives no formal statement. Here it is proved in the three-type model of Section 3.2, when the
reservation utilities are `0`, `0` and `-R` with `R` large: the least efficient type has a worse
outside option, so the intermediate type's participation constraint is the one that matters.

* `claim_3_countervailing_three_iff`: for `νL ≥ νH` a menu is optimal among all feasible menus iff
  it is `attractMenu`: the participation constraint of the intermediate type binds, and he attracts
  both other types.
* `claim_3_countervailing_pooling`: if `νL - νH > νM`, the intermediate and the least efficient type
  are pooled, although this can never happen under the monotone hazard rate property when the
  reservation utilities are equal; `claim_3_countervailing_pooling_instance`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

namespace ThreeTypeModel

variable (M : ThreeTypeModel)

/-- Feasible menus when the least efficient type has the reservation utility `-R`. -/
def LowFeasible (R : ℝ) (m : TriMenu) : Prop :=
  (0 ≤ m.qL ∧ 0 ≤ m.qM ∧ 0 ≤ m.qH) ∧ M.IC m ∧ 0 ≤ M.UL m ∧ 0 ≤ M.UM m ∧ -R ≤ M.UH m

/-- The virtual cost of the intermediate type when he attracts both other types: a higher output
raises the rent of the efficient type and lowers that of the least efficient type. -/
noncomputable def cAttract : ℝ := M.θM + (M.νL - M.νH) / M.νM * M.Δθ

/-- The outputs of the intermediate and the least efficient type. -/
noncomputable def attractOutputs : ℝ × ℝ := orderedMax M.S M.νM M.νH M.cAttract M.θH

/-- The optimal menu: the rents are `Δθ qM`, `0` and `-Δθ qM`. -/
noncomputable def attractMenu : TriMenu :=
  ⟨M.θL * output M.S M.θL + M.Δθ * M.attractOutputs.1, output M.S M.θL,
    M.θM * M.attractOutputs.1, M.attractOutputs.1,
    M.θH * M.attractOutputs.2 - M.Δθ * M.attractOutputs.1, M.attractOutputs.2⟩

variable {M}

theorem attract_cost (h : M.νH ≤ M.νL) : M.θL ≤ M.cAttract ∧ M.θL ≤ M.θH := by
  have hd := M.Δθ_pos
  have := mul_nonneg (div_nonneg (sub_nonneg.2 h) M.νM_pos.le) hd.le
  unfold cAttract θM θH
  constructor <;> linarith

theorem attract_order (h : M.νH ≤ M.νL) : 0 ≤ M.attractOutputs.2 ∧
    M.attractOutputs.2 ≤ M.attractOutputs.1 ∧ M.attractOutputs.1 ≤ output M.S M.θL := by
  obtain ⟨h1, h2⟩ := attract_cost h
  have ho := (ordered_max M.conc M.νM_pos M.νH_pos (attain_of_le h1) (attain_of_le h2)).1
  refine ⟨ho.1, ho.2, ?_⟩
  have hx := conc_spec M.conc M.attain
  unfold attractOutputs
  rcases le_or_gt M.cAttract M.θH with hc | hc
  · rw [orderedMax_sep hc]
    exact conc_anti M.conc h1 hx (conc_spec M.conc (attain_of_le h1))
  · rw [orderedMax_pool hc]
    have hl := h2.trans (poolCost_between M.νM_pos M.νH_pos hc).1.le
    exact conc_anti M.conc hl hx (conc_spec M.conc (attain_of_le hl))

/-- **An intermediate type who attracts both neighbours** (Laffont-Martimort, p. 113). Let the
reservation utilities be `0`, `0` and `-R` with `R ≥ Δθ q*`, and `νL ≥ νH`. A menu is optimal among
all incentive-feasible menus iff it is `attractMenu`; there the participation constraint of the
intermediate type and the incentive constraints of both other types towards him bind. -/
theorem claim_3_countervailing_three_iff (h : M.νH ≤ M.νL) {R : ℝ}
    (hR : M.Δθ * output M.S M.θL ≤ R) {m : TriMenu} :
    IsBest (M.LowFeasible R) M.payoff m ↔ m = M.attractMenu := by
  have hd := M.Δθ_pos.le
  obtain ⟨c1, c2⟩ := attract_cost h
  obtain ⟨o0, o1, o2⟩ := attract_order h
  have r1 : M.UL M.attractMenu = M.Δθ * M.attractOutputs.1 := by unfold UL attractMenu; ring
  have r2 : M.UM M.attractMenu = 0 := by unfold UM attractMenu; ring
  have r3 : M.UH M.attractMenu = -(M.Δθ * M.attractOutputs.1) := by unfold UH attractMenu; ring
  have hf : M.LowFeasible R M.attractMenu := by
    have a0 := mul_nonneg hd o0
    have a1 := mul_le_mul_of_nonneg_left o1 hd
    have a2 := mul_le_mul_of_nonneg_left o2 hd
    refine ⟨⟨o0.trans (o1.trans o2), o0.trans o1, o0⟩, claim_3_local_global.2 ?_, ?_, ?_, ?_⟩
    · rw [r1, r2, r3]
      simp only [attractMenu]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [r1]; linarith
    · rw [r2]
    · rw [r3]; linarith
  have hL := conc_strictMax M.conc M.attain
  have hO := (ordered_max M.conc M.νM_pos M.νH_pos (attain_of_le c1) (attain_of_le c2)).2
  -- the payoff in terms of the slacks of the three constraints
  have key : ∀ m', M.payoff m' = M.νL * (M.S m'.qL - M.θL * m'.qL) +
      (M.νM * (M.S m'.qM - M.cAttract * m'.qM) + M.νH * (M.S m'.qH - M.θH * m'.qH)) -
      (M.νL * (M.UL m' - (M.UM m' + M.Δθ * m'.qM)) +
        M.νH * (M.UH m' - (M.UM m' - M.Δθ * m'.qM)) + M.UM m') := fun m' => by
    have h1 := M.νM_pos.ne'
    rw [payoff_eq]
    unfold cAttract; field_simp
    linear_combination (-(M.UM m')) * M.sum_eq
  have hb : ∀ m', M.LowFeasible R m' → M.payoff m' ≤ M.payoff M.attractMenu ∧
      (M.payoff M.attractMenu ≤ M.payoff m' → m' = M.attractMenu) := by
    intro m' hm'
    obtain ⟨⟨n1, n2, n3⟩, hic, -, u2, -⟩ := hm'
    obtain ⟨⟨i1, -⟩, -, i5, -⟩ := equation_3_1_6.1 hic
    have s1 := mul_nonneg M.νL_pos.le (sub_nonneg.2 i1)
    have s2 := mul_nonneg M.νH_pos.le (sub_nonneg.2 i5)
    have e1 := mul_le_mul_of_nonneg_left (hL.le n1) M.νL_pos.le
    have e2 := hO m'.qM m'.qH n3 (equation_3_11 hic).2
    have hv := key M.attractMenu
    rw [r1, r2, r3] at hv
    simp only [attractMenu] at hv
    change M.payoff M.attractMenu = _ at hv
    have e3 := e2.1
    have e4 := e2.2
    change _ ≤ M.νM * (M.S M.attractOutputs.1 - M.cAttract * M.attractOutputs.1) +
      M.νH * (M.S M.attractOutputs.2 - M.θH * M.attractOutputs.2) at e3
    change M.νM * (M.S M.attractOutputs.1 - M.cAttract * M.attractOutputs.1) +
      M.νH * (M.S M.attractOutputs.2 - M.θH * M.attractOutputs.2) ≤ _ → m'.qM =
        M.attractOutputs.1 ∧ m'.qH = M.attractOutputs.2 at e4
    have hk := key m'
    refine ⟨by linarith, fun he => ?_⟩
    have q1 := hL.eq n1 (le_of_mul_le_mul_left (by linarith) M.νL_pos)
    obtain ⟨q2, q3⟩ := e4 (by linarith)
    have t1 := (mul_eq_zero.1 (by linarith : M.νL * (M.UL m' - (M.UM m' + M.Δθ * m'.qM)) =
      0)).resolve_left M.νL_pos.ne'
    have t2 := (mul_eq_zero.1 (by linarith : M.νH * (M.UH m' - (M.UM m' - M.Δθ * m'.qM)) =
      0)).resolve_left M.νH_pos.ne'
    have t3 : M.UM m' = 0 := by linarith
    obtain ⟨tL, qL, tM, qM, tH, qH⟩ := m'
    simp only [UL, UM, UH] at q1 q2 q3 t1 t2 t3
    subst q1
    unfold attractMenu
    rw [← q2, ← q3]
    simp only [TriMenu.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  constructor
  · intro hm; exact (hb m hm.1).2 (hm.2 _ hf)
  · rintro rfl; exact ⟨hf, fun m' hm' => (hb m' hm').1⟩

/-- **Pooling caused by countervailing incentives** (Laffont-Martimort, p. 113). In the same model
let `νL - νH > νM`. At the optimum the intermediate type's output, distorted downwards because he
attracts the efficient type, would fall below that of the least efficient type; so the two types are
pooled, at the output for the average of their virtual costs. If `νH < νL` but `νL - νH < νM` they
are separated whenever the intermediate output is positive. -/
theorem claim_3_countervailing_pooling (h : M.νH ≤ M.νL) {R : ℝ}
    (hR : M.Δθ * output M.S M.θL ≤ R) {m : TriMenu} (hm : IsBest (M.LowFeasible R) M.payoff m) :
    (M.νM < M.νL - M.νH → m.qM = m.qH ∧
      m.qM = output M.S (poolCost M.νM M.νH M.cAttract M.θH)) ∧
    (M.νL - M.νH < M.νM → m.qM = output M.S M.cAttract ∧ m.qH = output M.S M.θH ∧
      (0 < m.qM → m.qH < m.qM)) := by
  have hd := M.Δθ_pos
  have hM := M.νM_pos
  obtain ⟨c1, c2⟩ := attract_cost h
  rw [(claim_3_countervailing_three_iff h hR).1 hm]
  simp only [attractMenu, attractOutputs]
  constructor
  · intro hlt
    have hc : M.θH < M.cAttract := by
      have := mul_lt_mul_of_pos_right ((one_lt_div hM).2 hlt) hd
      unfold cAttract θH θM; linarith
    rw [orderedMax_pool hc]
    exact ⟨rfl, rfl⟩
  · intro hlt
    have hc : M.cAttract < M.θH := by
      have := mul_lt_mul_of_pos_right ((div_lt_one hM).2 hlt) hd
      unfold cAttract θH θM; linarith
    rw [orderedMax_sep hc.le]
    exact ⟨rfl, rfl, fun h0 => conc_strictAnti M.conc hc (conc_spec M.conc (attain_of_le c1))
      (conc_spec M.conc (attain_of_le c2)) h0⟩

/-- Instance: `S(q) = 2√q`, costs 1, 2, 3 and probabilities `6/10, 3/10, 1/10`. The monotone hazard
rate property holds, so with equal reservation utilities all outputs differ; but with
the reservation utilities `0, 0, -1` the two less efficient types are pooled, at an output `q > 0`
with `S'(q) = 7/2`. -/
theorem claim_3_countervailing_pooling_instance : ∃ M : ThreeTypeModel, M.MonotoneHazard ∧
    (∀ m, M.Optimal m → m.qH < m.qM ∧ m.qM < m.qL) ∧
    ∀ m, IsBest (M.LowFeasible 1) M.payoff m → m.qM = m.qH ∧ m.qM = 4 / 49 := by
  have h1 : (0 : ℝ) < 6 / 10 := by norm_num
  have h2 : (0 : ℝ) < 3 / 10 := by norm_num
  have h3 : (0 : ℝ) < 1 / 10 := by norm_num
  set M := sqrtThree (6 / 10) (3 / 10) (1 / 10) h1 h2 h3 (by norm_num) with hMdef
  have hz : M.MonotoneHazard := by norm_num [MonotoneHazard, hMdef, sqrtThree]
  have hout : ∀ c : ℝ, 0 < c → output M.S (1 / c) = c ^ 2 := fun c hc =>
    conc_eq_of_foc M.conc (by positivity) (by
      change 1 / √(c ^ 2) = 1 / c
      rw [Real.sqrt_sq hc.le])
  refine ⟨M, hz, fun m hm => ?_, fun m hm => ?_⟩
  · have hp := (claim_3_inada_positive sqrtSurplus.2.1 hm).2.1
    obtain ⟨-, -, h, -⟩ := proposition_3_1_separating (definition_3_1.2 hz).1 hm
    exact ⟨(h hp).2.1, (h hp).1⟩
  · have hR : M.Δθ * output M.S M.θL ≤ 1 := by
      have := hout 1 one_pos
      rw [show (1 : ℝ) / 1 = M.θL by norm_num [hMdef, sqrtThree]] at this
      rw [this]; norm_num [hMdef, sqrtThree]
    obtain ⟨e1, e2⟩ := (claim_3_countervailing_pooling (M := M)
      (by norm_num [hMdef, sqrtThree]) hR hm).1 (by norm_num [hMdef, sqrtThree])
    refine ⟨e1, ?_⟩
    rw [e2, show poolCost M.νM M.νH M.cAttract M.θH = 1 / (2 / 7) by
      norm_num [hMdef, sqrtThree, poolCost, cAttract, θM, θH], hout _ (by norm_num)]
    norm_num

end ThreeTypeModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Applications of type-dependent participation constraints

Laffont and Martimort, Section 3.4.2 (pp. 112-116).

* State dependent fixed costs: `equation_3_36`.
* Bypass: `bypassModel`, `claim_3_bypass_range`, `claim_3_bypass_no_countervailing`.
* Downsizing the public sector: `equation_3_44` (the change to full costs),
  `claim_3_downsizing_iff`, `claim_3_downsizing_exists`, `claim_3_downsizing_smaller`.
* International trade and protection: `equation_3_50`, `claim_3_trade_case_3`.

Corrections. The middle terms of (3.42) and (3.43) are misprinted, and `Δθ` in (3.46), (3.47) should
be the difference of the full costs; `equation_3_44` has the correct forms. On p. 115 the rent of
the worker with the high full cost depends on the employment probability `p` of the *other* worker,
not on `p̄`, and it is `p` that is increased. In the second case on p. 115 (the worker with the low
production cost has the higher full cost) the text says that `p̄` is decreased; since the roles of
the types are exchanged, `p̄` is increased, which agrees with the conclusion of the text that
downsizing decreases. -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **State dependent fixed costs, (3.36), (3.37)** (Laffont-Martimort, p. 112). With fixed costs
`FL` and `FH` the participation constraints are `U_e ≥ FL`, `U_i ≥ FH`. A contract is optimal iff
the contract with both rents reduced by `FH` is optimal in the model of Section 3.4.1 with
`U0 = FL - FH`. So all five cases apply. -/
theorem equation_3_36 {M : OutsideModel} {FL FH : ℝ} {K : RentContract ℝ} :
    M.prog.IsOptimal (exPost FL FH) K ↔
      M.prog.IsOptimal (exPost (FL - FH) 0) ⟨K.Ue - FH, K.qe, K.Ui - FH, K.qi⟩ := by
  have hf : ∀ K : RentContract ℝ, M.prog.Feasible (exPost FL FH) K ↔
      M.prog.Feasible (exPost (FL - FH) 0) ⟨K.Ue - FH, K.qe, K.Ui - FH, K.qi⟩ := by
    intro K
    unfold Program.Feasible Program.IC exPost
    simp only
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
      exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hp : ∀ K : RentContract ℝ, M.prog.payoff ⟨K.Ue - FH, K.qe, K.Ui - FH, K.qi⟩ =
      M.prog.payoff K + FH := fun K => by unfold Program.payoff; ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hf K).1 h1, fun K' hK' => ?_⟩
    have e : K' = ⟨(K'.Ue + FH) - FH, K'.qe, (K'.Ui + FH) - FH, K'.qi⟩ := by
      obtain ⟨a, b, c, d⟩ := K'; simp
    have h3 := h2 ⟨K'.Ue + FH, K'.qe, K'.Ui + FH, K'.qi⟩ ((hf _).2 (by simpa using hK'))
    have h4 := hp ⟨K'.Ue + FH, K'.qe, K'.Ui + FH, K'.qi⟩
    simp only at h4
    rw [← e] at h4
    rw [hp K, h4]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨(hf K).2 h1, fun K' hK' => ?_⟩
    have := h2 _ ((hf K').1 hK')
    rw [hp, hp] at this
    linarith

/-- **Bypass** (Laffont-Martimort, p. 113). Consumers have utility `θ v(q) - t`, with taste `θ₁`
(the low value) or `θ₂ > θ₁`; the variable is `x = v(q)`, `g(x)` is the quantity that gives `v(q) =
x`, and the network's cost is `c q`. The consumer with the high taste has the role of the efficient
type: the network's profit from a consumer is `(-c g(x)) - (-θ) x - U`. `ν` is the probability of
the high taste. -/
def bypassModel (g g' : ℝ → ℝ) (hg : ConcaveFn (fun x => -g x) (fun x => -g' x)) (c θ₁ θ₂ ν : ℝ)
    (hc : 0 < c) (hθ : θ₁ < θ₂) (h0 : 0 < ν) (h1 : ν < 1) (ha : ∃ b, 0 < b ∧ θ₂ < c * g' b) :
    OutsideModel :=
  ⟨fun x => c * -g x, fun x => c * -g' x, -θ₂, -θ₁, ν, hg.const_mul hc, neg_lt_neg hθ, h0, h1,
    ha.imp fun b hb => ⟨hb.1, by linarith [hb.2]⟩⟩

/-- **(3.38), (3.39)** (Laffont-Martimort, p. 113). The bypass technology has fixed cost `s` and
marginal cost `d`; `x₁`, `x₂` are the choices of the two consumers when they use it. The difference
`U0` of their bypass utilities lies between `(θ₂ - θ₁) x₁` and `(θ₂ - θ₁) x₂`; the fixed cost
cancels. -/
theorem claim_3_bypass_range {g : ℝ → ℝ} {d s θ₁ θ₂ x₁ x₂ : ℝ}
    (h1 : OutputMax (fun x => θ₁ * x - s - d * g x) x₁)
    (h2 : OutputMax (fun x => θ₂ * x - s - d * g x) x₂) :
    (θ₂ - θ₁) * x₁ ≤ (θ₂ * x₂ - s - d * g x₂) - (θ₁ * x₁ - s - d * g x₁) ∧
      (θ₂ * x₂ - s - d * g x₂) - (θ₁ * x₁ - s - d * g x₁) ≤ (θ₂ - θ₁) * x₂ := by
  have a := h1.2 x₂ h2.1
  have b := h2.2 x₁ h1.1
  simp only at a b
  constructor <;> linarith

/-- **When bypass causes countervailing incentives** (Laffont-Martimort, p. 113). If the marginal
cost `d` of the bypass technology is at least the network's marginal cost `c`, then at every optimal
menu that serves both consumers, the consumer with the low taste gets only his bypass utility: there
are no countervailing incentives. They require a network that is less efficient at the margin. -/
theorem claim_3_bypass_no_countervailing {g g' : ℝ → ℝ}
    {hg : ConcaveFn (fun x => -g x) (fun x => -g' x)} {c d s θ₁ θ₂ ν : ℝ} {hc : 0 < c}
    {hθ : θ₁ < θ₂} {h0 : 0 < ν} {h1 : ν < 1} {ha : ∃ b, 0 < b ∧ θ₂ < c * g' b}
    (hm : StrictMonoOn g (Set.Ici 0)) (hcd : c ≤ d) {x₁ x₂ : ℝ}
    (hx₁ : OutputMax (fun x => θ₁ * x - s - d * g x) x₁)
    (hx₂ : OutputMax (fun x => θ₂ * x - s - d * g x) x₂) {K : RentContract ℝ}
    (hK : (bypassModel g g' hg c θ₁ θ₂ ν hc hθ h0 h1 ha).prog.IsOptimal
      (exPost (θ₂ * x₂ - s - d * g x₂) (θ₁ * x₁ - s - d * g x₁)) K) :
    K.Ui = θ₁ * x₁ - s - d * g x₁ := by
  set M := bypassModel g g' hg c θ₁ θ₂ ν hc hθ h0 h1 ha with hM
  set S₁ := θ₁ * x₁ - s - d * g x₁
  set S₂ := θ₂ * x₂ - s - d * g x₂
  have hr : S₂ - S₁ ≤ (θ₂ - θ₁) * x₂ := (claim_3_bypass_range hx₁ hx₂).2
  have hq := M.qL_spec
  have hle : x₂ ≤ M.qL := by
    have a1 : c * -g x₂ - -θ₂ * x₂ ≤ c * -g M.qL - -θ₂ * M.qL := hq.2 x₂ hx₂.1
    have a2 := hx₂.2 M.qL hq.1
    simp only at a2
    rcases hcd.lt_or_eq with h | h
    · by_contra hlt
      have a3 := hm hq.1 hx₂.1 (not_le.1 hlt)
      have a4 := mul_pos (sub_pos.2 h) (sub_pos.2 a3)
      nlinarith
    · subst h
      refine le_of_eq (conc_eq M.conc (c := M.cL) (q := x₂) ⟨hx₂.1, fun x hx => ?_⟩).symm
      have a3 := hx₂.2 x hx
      simp only at a3
      change c * -g x - -θ₂ * x ≤ c * -g x₂ - -θ₂ * x₂
      linarith
  have hD : M.Δ = θ₂ - θ₁ := by change -θ₁ - -θ₂ = _; ring
  have e : S₂ = S₁ + (S₂ - S₁) := by ring
  rw [e] at hK
  by_contra hne
  have hlt : S₁ < K.Ui := lt_of_le_of_ne hK.1.2.2.2 (Ne.symm hne)
  obtain ⟨h2, h3⟩ := (OutsideModel.claim_3_rent_positive_iff hK).1 hlt
  have h4 := mul_le_mul_of_nonneg_left (hle.trans (OutsideModel.qCI_spec h2).2.1) M.Δ_pos.le
  rw [hD] at h3 h4
  linarith

/-- Instance of the bypass model: `v(q) = √q`, so that `g(x) = x²`. -/
theorem claim_3_bypass_instance : ConcaveFn (fun x : ℝ => -x ^ 2) (fun x => -(2 * x)) ∧
    StrictMonoOn (fun x : ℝ => x ^ 2) (Set.Ici 0) ∧ ∃ b : ℝ, 0 < b ∧ 2 < 1 * (2 * b) := by
  refine ⟨⟨by fun_prop, fun q _ => ?_, fun x _ y _ h => by linarith⟩,
    fun x hx y _ h => pow_lt_pow_left₀ h hx two_ne_zero, 2, by norm_num, by norm_num⟩
  have := (hasDerivAt_pow 2 q).neg
  exact this.congr_deriv (by norm_num)

/-- **Downsizing: the change to full costs, (3.40)-(3.49)** (Laffont-Martimort, p. 114), with the
misprints of (3.42), (3.43), (3.46), (3.47) corrected. A worker with production cost `θL` has the
outside utility `v`, one with cost `θH` the outside utility `0`; `(tL, pL)`, `(tH, pH)` are
transfers and employment probabilities. With the full cost `f = θL + v` and the net rents `U = tL -
pL f`, `Uh = tH - pH θH`, the constraints are those of Section 3.4.1. -/
theorem equation_3_44 {θL θH v rL rH tL pL tH pH : ℝ} :
    (tL - pL * θL + (1 - pL) * v ≥ rL ↔ tL - pL * (θL + v) ≥ rL - v) ∧
    (tL - pL * θL + (1 - pL) * v ≥ tH - pH * θL + (1 - pH) * v ↔
      tL - pL * (θL + v) ≥ (tH - pH * θH) + pH * (θH - (θL + v))) ∧
    (tH - pH * θH ≥ tL - pL * θH ↔
      tH - pH * θH ≥ (tL - pL * (θL + v)) - pL * (θH - (θL + v))) ∧
    rL - v = rH + (rL - rH - v) := by
  refine ⟨?_, ?_, ?_, by ring⟩ <;> constructor <;> intro h <;> linarith

/-- **p. 114** (Laffont-Martimort). If the public firm's rents differ by the difference in
production costs, `rL - rH = θH - θL`, then `U0` is the difference of the full costs: the
reservation utility of the worker with the low full cost exceeds the other's by exactly `θH - (θL +
v)`. If this is negative, the same holds with the roles of the workers exchanged. -/
theorem claim_3_downsizing_reservation {θL θH v rL rH : ℝ} (h : rL - rH = θH - θL) :
    rL - v = rH + (θH - (θL + v)) ∧ rH = (rL - v) + ((θL + v) - θH) := by
  constructor <;> linarith

/-- Downsizing: contracts `(U₁, p₁)` for the worker with the low full cost `k₁` and `(U₂, p₂)` for
the worker with the high full cost `k₂`, in net rents; employment probabilities in `[0, 1]`;
reservation utilities `u + (k₂ - k₁)` and `u`. -/
def DownsizingFeasible (k₁ k₂ u : ℝ) (K : RentContract ℝ) : Prop :=
  ((0 ≤ K.qe ∧ K.qe ≤ 1) ∧ 0 ≤ K.qi ∧ K.qi ≤ 1) ∧
  (K.Ui + (k₂ - k₁) * K.qi ≤ K.Ue ∧ K.Ue - (k₂ - k₁) * K.qe ≤ K.Ui) ∧
  u + (k₂ - k₁) ≤ K.Ue ∧ u ≤ K.Ui

/-- The public firm's objective: the value `R` of total employment minus expected payments. -/
def downsizingPayoff (R : ℝ → ℝ) (k₁ k₂ ν : ℝ) (K : RentContract ℝ) : ℝ :=
  R (ν * K.qe + (1 - ν) * K.qi) - ν * (K.Ue + k₁ * K.qe) - (1 - ν) * (K.Ui + k₂ * K.qi)

/-- **Downsizing under complete information** (Laffont-Martimort, p. 115). If `ν p*` maximises
`R(n) - k₁ n` and `p* ≤ 1`, the first best employs a proportion `p*` of the workers with the low
full cost and none of the others. -/
theorem claim_3_downsizing_firstBest {R : ℝ → ℝ} {k₁ k₂ ν ps : ℝ} (h0 : 0 < ν) (h1 : ν < 1)
    (hk : k₁ < k₂) (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps)) {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (hne : (p₁, p₂) ≠ (ps, 0)) :
    R (ν * p₁ + (1 - ν) * p₂) - ν * (k₁ * p₁) - (1 - ν) * (k₂ * p₂) <
      R (ν * ps + (1 - ν) * 0) - ν * (k₁ * ps) - (1 - ν) * (k₂ * 0) := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hz : 0 ≤ ν * p₁ + (1 - ν) * p₂ := add_nonneg (mul_nonneg h0.le hp₁) (mul_nonneg hn.le hp₂)
  have a := hs.le hz
  rw [mul_zero, add_zero]
  rcases hp₂.lt_or_eq with h | h
  · have := mul_pos (mul_pos hn (sub_pos.2 hk)) h
    linarith
  · subst h
    have h2 : p₁ ≠ ps := fun h => hne (by rw [h])
    have h3 : ν * p₁ + (1 - ν) * 0 ≠ ν * ps := by
      rw [mul_zero, add_zero]; exact fun h => h2 (mul_left_cancel₀ h0.ne' h)
    have b := hs.2 _ hz h3
    simp only at b
    linarith

/-- **Downsizing under asymmetric information** (Laffont-Martimort, pp. 114-115 and Figure 3.10). A
contract is optimal among all incentive-feasible contracts iff no worker with the high full cost
is employed, the employment probability of the others maximises `R(ν p) - ν k₁ p + (1 - ν) Δ p` on
`[0, 1]`, and the rents are `u + Δ` for the worker with the low full cost and `u + Δ (1 - p)` for
the other, where `Δ = k₂ - k₁`: the inefficient type's incentive constraint always binds. -/
theorem claim_3_downsizing_iff {R R' : ℝ → ℝ} (hR : ConcaveFn R R') {k₁ k₂ u ν ps : ℝ} (h0 : 0 < ν)
    (h1 : ν < 1) (hk : k₁ < k₂) (hps : ps ≤ 1) (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps))
    {K : RentContract ℝ} :
    IsBest (DownsizingFeasible k₁ k₂ u) (downsizingPayoff R k₁ k₂ ν) K ↔
      K.qi = 0 ∧ (0 ≤ K.qe ∧ K.qe ≤ 1) ∧
      (∀ p, 0 ≤ p → p ≤ 1 → R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p ≤
        R (ν * K.qe) - ν * k₁ * K.qe + (1 - ν) * (k₂ - k₁) * K.qe) ∧
      K.Ue = u + (k₂ - k₁) ∧ K.Ui = u + (k₂ - k₁) * (1 - K.qe) := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < k₂ - k₁ := sub_pos.2 hk
  have hnD := mul_pos hn hD
  have cand : ∀ p, 0 ≤ p → p ≤ 1 →
      DownsizingFeasible k₁ k₂ u ⟨u + (k₂ - k₁), p, u + (k₂ - k₁) * (1 - p), 0⟩ ∧
      downsizingPayoff R k₁ k₂ ν ⟨u + (k₂ - k₁), p, u + (k₂ - k₁) * (1 - p), 0⟩ =
        R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p - (u + (k₂ - k₁)) := by
    intro p p0 p1
    have a := mul_nonneg hD.le p0
    have b := mul_nonneg hD.le (sub_nonneg.2 p1)
    refine ⟨⟨⟨⟨p0, p1⟩, le_rfl, zero_le_one⟩, ⟨?_, ?_⟩, le_rfl, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only; linarith
    · simp only [downsizingPayoff, mul_zero, add_zero]; ring
  have bound : ∀ K, DownsizingFeasible k₁ k₂ u K → ∃ p, 0 ≤ p ∧ p ≤ 1 ∧
      downsizingPayoff R k₁ k₂ ν K + ν * (K.Ue - (u + (k₂ - k₁))) +
        (1 - ν) * (K.Ui - (u + (k₂ - k₁) * (1 - K.qe))) + (1 - ν) * (k₂ - k₁) * K.qi ≤
        R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p - (u + (k₂ - k₁)) := by
    rintro ⟨U1, p1, U2, p2⟩ ⟨⟨⟨a1, a2⟩, a3, a4⟩, -, -, -⟩
    simp only at a1 a2 a3 a4 ⊢
    have n0 : 0 ≤ ν * p1 + (1 - ν) * p2 := add_nonneg (mul_nonneg h0.le a1) (mul_nonneg hn.le a3)
    rcases le_or_gt (ν * p1 + (1 - ν) * p2) ν with hle | hgt
    · refine ⟨(ν * p1 + (1 - ν) * p2) / ν, div_nonneg n0 h0.le, (div_le_one h0).2 hle, ?_⟩
      have e : ν * ((ν * p1 + (1 - ν) * p2) / ν) = ν * p1 + (1 - ν) * p2 := by field_simp
      have e2 : p1 ≤ (ν * p1 + (1 - ν) * p2) / ν := by
        rw [le_div_iff₀ h0]; linarith [mul_nonneg hn.le a3]
      have e3 := mul_le_mul_of_nonneg_left e2 hnD.le
      have e4 : ν * k₁ * ((ν * p1 + (1 - ν) * p2) / ν) = k₁ * (ν * p1 + (1 - ν) * p2) := by
        field_simp
      rw [e, e4]
      simp only [downsizingPayoff]
      linarith
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      have c1 : R (ν * p1 + (1 - ν) * p2) - k₁ * (ν * p1 + (1 - ν) * p2) ≤ R ν - k₁ * ν := by
        have hc := (hR.sub_linear k₁).strictConcaveOn.concaveOn
        have h3 : ν * ps ≤ ν := by linarith [mul_le_mul_of_nonneg_left hps h0.le]
        have h4 := hc.min_le_of_mem_Icc (x := ν * ps) (y := ν * p1 + (1 - ν) * p2) (z := ν)
          hs.1 n0 ⟨h3, hgt.le⟩
        rwa [min_eq_right (hs.le n0)] at h4
      have c2 := mul_le_mul_of_nonneg_left a2 hnD.le
      simp only [downsizingPayoff]
      rw [mul_one]
      linarith
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨p, p0, p1, hp⟩ := bound K hf
    have h2 := hmax _ (cand p p0 p1).1
    rw [(cand p p0 p1).2] at h2
    obtain ⟨⟨a1, a2, a3⟩, ⟨-, a4⟩, a5, -⟩ := id hf
    have b1 := mul_nonneg h0.le (sub_nonneg.2 a5)
    have b0 : u + (k₂ - k₁) * (1 - K.qe) ≤ K.Ui := by linarith
    have b2 := mul_nonneg hn.le (sub_nonneg.2 b0)
    have b3 := mul_nonneg hnD.le a2
    have c1 := (mul_eq_zero.1 (show ν * (K.Ue - (u + (k₂ - k₁))) =
      0 by linarith)).resolve_left h0.ne'
    have c2 := (mul_eq_zero.1 (show (1 - ν) * (K.Ui - (u + (k₂ - k₁) * (1 - K.qe))) = 0 by
      linarith)).resolve_left hn.ne'
    have c3 := (mul_eq_zero.1 (show (1 - ν) * (k₂ - k₁) * K.qi =
      0 by linarith)).resolve_left hnD.ne'
    refine ⟨c3, a1, fun x x0 x1 => ?_, sub_eq_zero.1 c1, sub_eq_zero.1 c2⟩
    have h3 := hmax _ (cand x x0 x1).1
    rw [(cand x x0 x1).2] at h3
    have e : K = ⟨u + (k₂ - k₁), K.qe, u + (k₂ - k₁) * (1 - K.qe), 0⟩ := by
      obtain ⟨a, b, c, d⟩ := K
      simp only at c1 c2 c3
      simp only [RentContract.mk.injEq, true_and]
      exact ⟨sub_eq_zero.1 c1, sub_eq_zero.1 c2, c3⟩
    rw [e, (cand K.qe a1.1 a1.2).2] at h3
    linarith
  · rintro ⟨a1, a2, a3, a4, a5⟩
    have e : K = ⟨u + (k₂ - k₁), K.qe, u + (k₂ - k₁) * (1 - K.qe), 0⟩ := by
      obtain ⟨a, b, c, d⟩ := K
      simp only [RentContract.mk.injEq, true_and]
      exact ⟨a4, a5, a1⟩
    have hc := cand K.qe a2.1 a2.2
    rw [← e] at hc
    refine ⟨hc.1, fun K' hf => ?_⟩
    obtain ⟨p, p0, p1, hp⟩ := bound K' hf
    obtain ⟨⟨-, b2, -⟩, ⟨-, b4⟩, b5, -⟩ := hf
    have d1 := mul_nonneg h0.le (sub_nonneg.2 b5)
    have d0 : u + (k₂ - k₁) * (1 - K'.qe) ≤ K'.Ui := by linarith
    have d2 := mul_nonneg hn.le (sub_nonneg.2 d0)
    have d3 := mul_nonneg hnD.le b2
    rw [hc.2]
    have := a3 p p0 p1
    linarith

/-- An optimal downsizing contract exists. -/
theorem claim_3_downsizing_exists {R R' : ℝ → ℝ} (hR : ConcaveFn R R') {k₁ k₂ u ν ps : ℝ}
    (h0 : 0 < ν) (h1 : ν < 1) (hk : k₁ < k₂) (hps : ps ≤ 1)
    (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps)) :
    ∃ K, IsBest (DownsizingFeasible k₁ k₂ u) (downsizingPayoff R k₁ k₂ ν) K := by
  have hc : ContinuousOn (fun p => R (ν * p) - ν * k₁ * p + (1 - ν) * (k₂ - k₁) * p)
      (Set.Icc 0 1) := by
    refine ((hR.cont.comp (by fun_prop) fun p hp => mul_nonneg h0.le hp.1).sub (by fun_prop)).add
      (by fun_prop)
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hc
  exact ⟨⟨u + (k₂ - k₁), p, u + (k₂ - k₁) * (1 - p), 0⟩,
    (claim_3_downsizing_iff hR h0 h1 hk hps hs).2
      ⟨rfl, hp, fun x x0 x1 => hmax ⟨x0, x1⟩, rfl, rfl⟩⟩

/-- **"Downsizing decreases under asymmetric information"** (Laffont-Martimort, p. 115). If the
first best keeps a proportion `p* ∈ (0, 1)` of the workers with the low full cost, every optimal
contract under asymmetric information keeps strictly more of them, and none of the others; the
worker with the high full cost gets the rent `u + Δ (1 - p)`. By `claim_3_downsizing_reservation`
this applies both when the worker with the low production cost has the lower full cost and when he
has the higher one. -/
theorem claim_3_downsizing_smaller {R R' : ℝ → ℝ} (hR : ConcaveFn R R') {k₁ k₂ u ν ps : ℝ}
    (h0 : 0 < ν) (h1 : ν < 1) (hk : k₁ < k₂) (hp0 : 0 < ps) (hps : ps < 1)
    (hs : StrictMax (fun n => R n - k₁ * n) (ν * ps)) {K : RentContract ℝ}
    (hK : IsBest (DownsizingFeasible k₁ k₂ u) (downsizingPayoff R k₁ k₂ ν) K) :
    ps < K.qe ∧ K.qi = 0 ∧ K.Ui = u + (k₂ - k₁) * (1 - K.qe) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := (claim_3_downsizing_iff hR h0 h1 hk hps.le hs).1 hK
  have hnD : 0 < (1 - ν) * (k₂ - k₁) := mul_pos (sub_pos.2 h1) (sub_pos.2 hk)
  refine ⟨?_, a1, a5⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h | h
  · have b1 := a3 ps hp0.le hps.le
    have b2 := hs.le (mul_nonneg h0.le a2.1)
    have b3 := mul_lt_mul_of_pos_left h hnD
    linarith
  · rw [h] at a3
    have hd1 := (hR.deriv (ν * ps) (mul_pos h0 hp0)).comp ps ((hasDerivAt_id' ps).const_mul ν)
    have hd2 := (hd1.sub ((hasDerivAt_id' ps).const_mul (ν * k₁))).add
      ((hasDerivAt_id' ps).const_mul ((1 - ν) * (k₂ - k₁)))
    have hl : IsLocalMax (((R ∘ fun p => ν * p) - fun p => ν * k₁ * p) +
        fun p => (1 - ν) * (k₂ - k₁) * p) ps := by
      filter_upwards [Ioo_mem_nhds hp0 hps] with p hp
      exact a3 p hp.1.le hp.2.le
    have e := hl.hasDerivAt_eq_zero hd2
    have hf : R' (ν * ps) = k₁ :=
      (conc_iff_foc hR (mul_pos h0 hp0)).1 ⟨hs.1, fun x hx => hs.le hx⟩
    rw [hf] at e
    linarith

/-- **International trade** (Laffont-Martimort, pp. 115-116). For each type: a rent `U`, domestic
output `q` and imports `z`. The regulator's payoff is
`S(q + z) - pw z - θ q²/2 - w U` with `w = 1 - α` the net social cost of rents. -/
structure TradeContract where
  Ue : ℝ
  qe : ℝ
  ze : ℝ
  Ui : ℝ
  qi : ℝ
  zi : ℝ

/-- Feasible trade contracts: nonnegative quantities, incentive constraints for the cost
`θ q²/2`, and participation with reservation utilities `ue`, `ui`. -/
def TradeFeasible (θL θH ue ui : ℝ) (K : TradeContract) : Prop :=
  ((0 ≤ K.qe ∧ 0 ≤ K.ze) ∧ 0 ≤ K.qi ∧ 0 ≤ K.zi) ∧
  (K.Ui + (θH - θL) * (K.qi ^ 2 / 2) ≤ K.Ue ∧ K.Ue - (θH - θL) * (K.qe ^ 2 / 2) ≤ K.Ui) ∧
  ue ≤ K.Ue ∧ ui ≤ K.Ui

/-- The regulator's expected payoff. -/
noncomputable def tradePayoff (S : ℝ → ℝ) (pw θL θH ν w : ℝ) (K : TradeContract) : ℝ :=
  ν * (S (K.qe + K.ze) - pw * K.ze - θL * (K.qe ^ 2 / 2) - w * K.Ue) +
    (1 - ν) * (S (K.qi + K.zi) - pw * K.zi - θH * (K.qi ^ 2 / 2) - w * K.Ui)

/-- `p q - a q²/2` is maximised at `q = p/a`, with value `p²/(2a)`, and only there. -/
theorem quad_max {p a : ℝ} (ha : 0 < a) (q : ℝ) : p * q - a * (q ^ 2 / 2) ≤ p ^ 2 / (2 * a) ∧
    (p ^ 2 / (2 * a) ≤ p * q - a * (q ^ 2 / 2) → q = p / a) := by
  have e : p ^ 2 / (2 * a) - (p * q - a * (q ^ 2 / 2)) = a / 2 * (q - p / a) ^ 2 := by
    field_simp; ring
  have h := mul_nonneg (half_pos ha).le (sq_nonneg (q - p / a))
  refine ⟨by linarith, fun h2 => ?_⟩
  have h3 : a / 2 * (q - p / a) ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h3).resolve_left (half_pos ha).ne'))

/-- The value of consumption and imports: for domestic output `q` and imports `z`,
`S(q + z) - pw z ≤ (S(Q) - pw Q) + pw q`, with equality iff `q + z = Q`. -/
theorem import_max {S : ℝ → ℝ} {pw Q : ℝ} (hQ : StrictMax (fun x => S x - pw * x) Q) {q z : ℝ}
    (h : 0 ≤ q + z) : S (q + z) - pw * z ≤ S Q - pw * Q + pw * q ∧
      (S Q - pw * Q + pw * q ≤ S (q + z) - pw * z → z = Q - q) := by
  have a := hQ.le h
  refine ⟨by linarith, fun h2 => ?_⟩
  have := hQ.eq h (by linarith)
  linarith

/-- **A public enterprise without outside option, (3.50)** (Laffont-Martimort, p. 116). Let `Q` be
national consumption at the world price and suppose that some goods are imported (`pw/θL ≤ Q`). With
`0 < w = 1 - α`, a contract is optimal iff `qe = pw/θL` (first best),
`(θH + ν/(1 - ν) w Δθ) qi = pw`, imports fill the gap to `Q`, and the rents are `Δθ qi²/2` and `0`.
-/
theorem equation_3_50 {S : ℝ → ℝ} {pw Q θL θH ν w : ℝ} (hp : 0 < pw) (hL : 0 < θL) (hH : θL < θH)
    (h0 : 0 < ν) (h1 : ν < 1) (hw : 0 < w) (hQ : StrictMax (fun x => S x - pw * x) Q)
    (hz : pw / θL ≤ Q) {K : TradeContract} :
    IsBest (TradeFeasible θL θH 0 0) (tradePayoff S pw θL θH ν w) K ↔
      K.qe = pw / θL ∧ K.qi = pw / (θH + ν / (1 - ν) * w * (θH - θL)) ∧
      K.ze = Q - K.qe ∧ K.zi = Q - K.qi ∧
      K.Ue = (θH - θL) * (K.qi ^ 2 / 2) ∧ K.Ui = 0 := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < θH - θL := sub_pos.2 hH
  set a := θH + ν / (1 - ν) * w * (θH - θL) with ha
  have hk : 0 < ν / (1 - ν) * w * (θH - θL) := by positivity
  have haL : θL < a := by linarith
  have ha0 : 0 < a := hL.trans haL
  have ea : (1 - ν) * a = (1 - ν) * θH + ν * w * (θH - θL) := by rw [ha]; field_simp
  clear_value a
  have hy : pw / a ≤ pw / θL := div_le_div_of_nonneg_left hp.le hL haL.le
  have hy0 : 0 < pw / a := div_pos hp ha0
  set C := S Q - pw * Q
  let K₀ : TradeContract := ⟨(θH - θL) * ((pw / a) ^ 2 / 2), pw / θL, Q - pw / θL, 0, pw / a,
    Q - pw / a⟩
  have hsq : (pw / a) ^ 2 ≤ (pw / θL) ^ 2 := pow_le_pow_left₀ hy0.le hy 2
  have hf0 : TradeFeasible θL θH 0 0 K₀ := by
    refine ⟨⟨⟨(div_pos hp hL).le, sub_nonneg.2 hz⟩, hy0.le, sub_nonneg.2 (hy.trans hz)⟩, ⟨?_, ?_⟩,
      by positivity, le_rfl⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith [mul_le_mul_of_nonneg_left hsq hD.le]
  have hv : tradePayoff S pw θL θH ν w K₀ =
      ν * (C + pw ^ 2 / (2 * θL)) + (1 - ν) * (C + pw ^ 2 / (2 * a)) := by
    have e1 : pw * (pw / θL) - θL * ((pw / θL) ^ 2 / 2) = pw ^ 2 / (2 * θL) := by
      field_simp; ring
    have e2 : pw * (pw / a) - a * ((pw / a) ^ 2 / 2) = pw ^ 2 / (2 * a) := by field_simp; ring
    rw [← e1, ← e2]
    simp only [tradePayoff, K₀, add_sub_cancel]
    linear_combination ((pw / a) ^ 2 / 2) * ea
  have key : ∀ K, TradeFeasible θL θH 0 0 K →
      tradePayoff S pw θL θH ν w K ≤ tradePayoff S pw θL θH ν w K₀ ∧
      (tradePayoff S pw θL θH ν w K₀ ≤ tradePayoff S pw θL θH ν w K → K = K₀) := by
    rintro ⟨Ue, qe, ze, Ui, qi, zi⟩ ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨c1, -⟩, -, c4⟩
    simp only at b1 b2 b3 b4 c1 c4
    obtain ⟨d1, d2⟩ := import_max hQ (add_nonneg b1 b2)
    obtain ⟨d3, d4⟩ := import_max hQ (add_nonneg b3 b4)
    obtain ⟨f1, f2⟩ := quad_max (p := pw) hL qe
    obtain ⟨f3, f4⟩ := quad_max (p := pw) ha0 qi
    have hνw := mul_pos h0 hw
    have g1 := mul_le_mul_of_nonneg_left d1 h0.le
    have g2 := mul_le_mul_of_nonneg_left d3 hn.le
    have g3 := mul_le_mul_of_nonneg_left f1 h0.le
    have g4 := mul_le_mul_of_nonneg_left f3 hn.le
    have g5 := mul_nonneg hνw.le (sub_nonneg.2 c1)
    have g6 := mul_nonneg hw.le c4
    have e4 : (1 - ν) * (pw * qi - a * (qi ^ 2 / 2)) =
        (1 - ν) * (pw * qi) - ((1 - ν) * θH + ν * w * (θH - θL)) * (qi ^ 2 / 2) := by
      rw [← ea]; ring
    rw [hv]
    simp only [tradePayoff]
    refine ⟨by linarith, fun he => ?_⟩
    have r1 := d2 (le_of_mul_le_mul_left (by linarith) h0)
    have r2 := d4 (le_of_mul_le_mul_left (by linarith) hn)
    have r3 := f2 (le_of_mul_le_mul_left (by linarith) h0)
    have r4 := f4 (le_of_mul_le_mul_left (by linarith) hn)
    have r5 := (mul_eq_zero.1 (show ν * w * (Ue - (Ui + (θH - θL) * (qi ^ 2 / 2))) = 0 by
      linarith)).resolve_left hνw.ne'
    have r6 := (mul_eq_zero.1 (show w * Ui = 0 by linarith)).resolve_left hw.ne'
    subst r6
    have r7 : Ue = (θH - θL) * (qi ^ 2 / 2) := by linarith
    simp only [K₀, r1, r2, r7, r3, r4]
  constructor
  · intro h
    rw [(key K h.1).2 (h.2 _ hf0)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨Ue, qe, ze, Ui, qi, zi⟩ := K
    simp only
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hf0, fun K' h => (key K' h).1⟩

/-- **A private enterprise that can move abroad, (3.51), (3.52)** (Laffont-Martimort, p. 116). The
reservation utilities are the competitive profits `max_q pw q - θ q²/2 = pw²/(2θ)`. Their difference
`U0` lies strictly between the rents generated by the two first-best outputs, and we are in Case 3:
a contract is optimal iff both outputs are first best, imports fill the gap, and both types get
exactly their reservation utility. -/
theorem claim_3_trade_case_3 {S : ℝ → ℝ} {pw Q θL θH ν w : ℝ} (hp : 0 < pw) (hL : 0 < θL)
    (hH : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) (hw : 0 < w)
    (hQ : StrictMax (fun x => S x - pw * x) Q) (hz : pw / θL ≤ Q) :
    ((θH - θL) * ((pw / θH) ^ 2 / 2) < pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) ∧
      pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) < (θH - θL) * ((pw / θL) ^ 2 / 2) ∧
      pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) = pw ^ 2 * (θH - θL) / (2 * θH * θL)) ∧
    ∀ K, IsBest (TradeFeasible θL θH (pw ^ 2 / (2 * θL)) (pw ^ 2 / (2 * θH)))
      (tradePayoff S pw θL θH ν w) K ↔
        K = ⟨pw ^ 2 / (2 * θL), pw / θL, Q - pw / θL, pw ^ 2 / (2 * θH), pw / θH, Q - pw / θH⟩ := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < θH - θL := sub_pos.2 hH
  have hH0 : 0 < θH := hL.trans hH
  have e0 : pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) = pw ^ 2 * (θH - θL) / (2 * θH * θL) := by
    field_simp
  have i1 : (θH - θL) * ((pw / θH) ^ 2 / 2) < pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) := by
    have : pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) - (θH - θL) * ((pw / θH) ^ 2 / 2) =
        pw ^ 2 * (θH - θL) ^ 2 / (2 * θL * θH ^ 2) := by field_simp
    have h2 : 0 < pw ^ 2 * (θH - θL) ^ 2 / (2 * θL * θH ^ 2) := by positivity
    linarith
  have i2 : pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH) < (θH - θL) * ((pw / θL) ^ 2 / 2) := by
    have : (θH - θL) * ((pw / θL) ^ 2 / 2) - (pw ^ 2 / (2 * θL) - pw ^ 2 / (2 * θH)) =
        pw ^ 2 * (θH - θL) ^ 2 / (2 * θH * θL ^ 2) := by field_simp
    have h2 : 0 < pw ^ 2 * (θH - θL) ^ 2 / (2 * θH * θL ^ 2) := by positivity
    linarith
  refine ⟨⟨i1, i2, e0⟩, ?_⟩
  set C := S Q - pw * Q
  set K₀ : TradeContract :=
    ⟨pw ^ 2 / (2 * θL), pw / θL, Q - pw / θL, pw ^ 2 / (2 * θH), pw / θH, Q - pw / θH⟩ with hK₀
  have hf0 : TradeFeasible θL θH (pw ^ 2 / (2 * θL)) (pw ^ 2 / (2 * θH)) K₀ := by
    have hy : pw / θH ≤ pw / θL := div_le_div_of_nonneg_left hp.le hL hH.le
    refine ⟨⟨⟨(div_pos hp hL).le, sub_nonneg.2 hz⟩, (div_pos hp hH0).le,
      sub_nonneg.2 (hy.trans hz)⟩, ⟨?_, ?_⟩, le_rfl, le_rfl⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith
  have hv : tradePayoff S pw θL θH ν w K₀ =
      ν * (C + pw ^ 2 / (2 * θL) - w * (pw ^ 2 / (2 * θL))) +
        (1 - ν) * (C + pw ^ 2 / (2 * θH) - w * (pw ^ 2 / (2 * θH))) := by
    simp only [tradePayoff, K₀, add_sub_cancel, C]
    field_simp
    ring
  have key : ∀ K, TradeFeasible θL θH (pw ^ 2 / (2 * θL)) (pw ^ 2 / (2 * θH)) K →
      tradePayoff S pw θL θH ν w K ≤ tradePayoff S pw θL θH ν w K₀ ∧
      (tradePayoff S pw θL θH ν w K₀ ≤ tradePayoff S pw θL θH ν w K → K = K₀) := by
    rintro ⟨Ue, qe, ze, Ui, qi, zi⟩ ⟨⟨⟨b1, b2⟩, b3, b4⟩, -, c3, c4⟩
    simp only at b1 b2 b3 b4 c3 c4
    obtain ⟨d1, d2⟩ := import_max hQ (add_nonneg b1 b2)
    obtain ⟨d3, d4⟩ := import_max hQ (add_nonneg b3 b4)
    obtain ⟨f1, f2⟩ := quad_max (p := pw) hL qe
    obtain ⟨f3, f4⟩ := quad_max (p := pw) hH0 qi
    have hνw := mul_pos h0 hw
    have hnw := mul_pos hn hw
    have g1 := mul_le_mul_of_nonneg_left d1 h0.le
    have g2 := mul_le_mul_of_nonneg_left d3 hn.le
    have g3 := mul_le_mul_of_nonneg_left f1 h0.le
    have g4 := mul_le_mul_of_nonneg_left f3 hn.le
    have g5 := mul_le_mul_of_nonneg_left c3 hνw.le
    have g6 := mul_le_mul_of_nonneg_left c4 hnw.le
    rw [hv]
    simp only [tradePayoff]
    refine ⟨by linarith, fun he => ?_⟩
    have r1 := d2 (le_of_mul_le_mul_left (by linarith) h0)
    have r2 := d4 (le_of_mul_le_mul_left (by linarith) hn)
    have r3 := f2 (le_of_mul_le_mul_left (by linarith) h0)
    have r4 := f4 (le_of_mul_le_mul_left (by linarith) hn)
    have r5 := le_antisymm (le_of_mul_le_mul_left (by linarith) hνw) c3
    have r6 := le_antisymm (le_of_mul_le_mul_left (by linarith) hnw) c4
    rw [hK₀, r1, r2, r5, r6, r3, r4]
  intro K
  constructor
  · intro h; exact (key K h.1).2 (h.2 _ hf0)
  · rintro rfl; exact ⟨hf0, fun K' h => (key K' h).1⟩

/-- Instance for the downsizing results: `R(n) = 2√n`, `ν = 1/2`, costs `2` and `3`: the first best
employs half of the workers with the low full cost. -/
theorem claim_3_downsizing_instance : ConcaveFn (fun q => 2 * √q) (fun q => 1 / √q) ∧
    StrictMax (fun n => 2 * √n - 2 * n) (1 / 2 * (1 / 2)) := by
  have hc := sqrtSurplus.1.concaveFn
  refine ⟨hc, ?_⟩
  have h := conc_strictMax hc (sqrtSurplus.2.2.exists_lt two_pos)
  have e : output (fun q => 2 * √q) 2 = 1 / 2 * (1 / 2) := by
    refine conc_eq_of_foc hc (by norm_num) ?_
    rw [Real.sqrt_mul_self (by norm_num)]; norm_num
  rwa [e] at h

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Insurance contracts offered by a monopolist

Laffont and Martimort, Section 3.4.2, "Insurance Contracts" (pp. 116-121). An agent with wealth `w`
suffers a damage `d` with probability `θ₁` (low risk, probability `1 - ν`) or `θ₂ > θ₁` (high risk,
probability `ν`). The insurer is a risk-neutral monopolist.

* `InsuranceModel`, `InsuranceMenu`, `InsuranceModel.Feasible`: contracts in transfers with all four
  constraints (3.53)-(3.56).
* `claim_3_insurance_firstBest`: full insurance under complete information, which is not incentive
  compatible.
* `claim_3_insurance_optimal_iff`: a menu is optimal among all feasible menus iff it is the one
  given by the utility spread `spread`, the unique minimiser of a strictly convex function on `[0,
  D]`, `D = u(w) - u(w - d)`. The existence of the optimum, its uniqueness, the constraints
  neglected in the book and the range of the inverse utility are proved, not assumed.
* `equation_3_65`, `equation_3_66`, `equation_3_68`: the first-order condition, `spread > 0`, and
  the condition under which the participation constraint of the high-risk agent is slack.
* `equation_3_67`: the corrected approximation for a small difference in risks, as a limit.

Corrections. The displayed ratio on p. 117 is `U_ta/U_tn`, not `U_tn/U_ta`
(`claim_3_insurance_mrs`). The full insurance contracts satisfy `w - d + t_a = w - t_n`; the book
omits `w`. On p. 120 the difference `u(w - d) - u(w)`, twice, should be `u(w) - u(w - d)`, which is
positive. (3.67) lacks the factor `1/(θ₁ (1 - θ₁))` (`equation_3_67_printed_false`). In (3.59) and
(3.60) the multiplier `μ` should be multiplied by `θ₁` and `1 - θ₁` (`equation_3_59`).
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **Section 3.4.2** (Laffont-Martimort, pp. 116-117). The insurance model. -/
structure InsuranceModel where
  u : ℝ → ℝ
  u' : ℝ → ℝ
  w : ℝ
  d : ℝ
  θ₁ : ℝ
  θ₂ : ℝ
  ν : ℝ
  util : UtilityFn u u'
  d_pos : 0 < d
  θ₁_pos : 0 < θ₁
  θ_lt : θ₁ < θ₂
  θ₂_lt : θ₂ < 1
  ν_pos : 0 < ν
  ν_lt : ν < 1

/-- A menu: reimbursement `a` and premium `n` for the low-risk agent, `A` and `N` for the high-risk
agent. -/
structure InsuranceMenu where
  a : ℝ
  n : ℝ
  A : ℝ
  N : ℝ

namespace InsuranceModel

variable (M : InsuranceModel)

/-- The expected utility of risk `θ` from the contract with reimbursement `x` and premium `y`. -/
def EU (θ x y : ℝ) : ℝ := θ * M.u (M.w - M.d + x) + (1 - θ) * M.u (M.w - y)

/-- The reservation utility: no insurance. -/
def res (θ : ℝ) : ℝ := θ * M.u (M.w - M.d) + (1 - θ) * M.u M.w

/-- The constraints (3.53)-(3.56). -/
def Feasible (m : InsuranceMenu) : Prop :=
  (M.EU M.θ₁ m.a m.n ≥ M.EU M.θ₁ m.A m.N ∧ M.EU M.θ₂ m.A m.N ≥ M.EU M.θ₂ m.a m.n) ∧
    M.EU M.θ₁ m.a m.n ≥ M.res M.θ₁ ∧ M.EU M.θ₂ m.A m.N ≥ M.res M.θ₂

/-- The insurer's expected profit. -/
def profit (m : InsuranceMenu) : ℝ :=
  (1 - M.ν) * (-M.θ₁ * m.a + (1 - M.θ₁) * m.n) + M.ν * (-M.θ₂ * m.A + (1 - M.θ₂) * m.N)

/-- The inverse `h` of the utility function. -/
noncomputable def h : ℝ → ℝ := Function.invFun M.u

/-- The derivative of `h`. -/
noncomputable def h' (y : ℝ) : ℝ := 1 / M.u' (M.h y)

/-- The utility loss from an uninsured damage, `u(w) - u(w - d)`. -/
def D : ℝ := M.u M.w - M.u (M.w - M.d)

variable {M}

theorem h_u (x : ℝ) : M.h (M.u x) = x := Function.leftInverse_invFun M.util.strictMono.injective x

/-- Every utility level below an attained one is attained: a strictly concave increasing function on
the line is unbounded below. -/
theorem exists_u {c y : ℝ} (hy : y ≤ M.u c) : ∃ x, x ≤ c ∧ M.u x = y := by
  have hp := M.util.pos c
  set x₀ := c + (y - M.u c) / M.u' c
  have h1 : M.u x₀ ≤ y := by
    have := M.util.le_tangent c x₀
    have e : M.u' c * (x₀ - c) = y - M.u c := by simp only [x₀]; field_simp; ring
    linarith
  have h2 : x₀ ≤ c := by
    have : (y - M.u c) / M.u' c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    simp only [x₀]; linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc h2 M.util.continuous.continuousOn ⟨h1, hy⟩
  exact ⟨x, hx.2, he⟩

theorem u_h {c y : ℝ} (hy : y ≤ M.u c) : M.u (M.h y) = y := by
  obtain ⟨x, -, rfl⟩ := exists_u hy
  rw [h_u]

theorem h'_pos (y : ℝ) : 0 < M.h' y := one_div_pos.2 (M.util.pos _)

theorem h_lt {c x y : ℝ} (hy : y ≤ M.u c) (hxy : x < y) : M.h x < M.h y := by
  rw [← M.util.strictMono.lt_iff_lt, u_h hy, u_h (hxy.le.trans hy)]; exact hxy

theorem h_le {c x y : ℝ} (hy : y ≤ M.u c) (hxy : x ≤ y) : M.h x ≤ M.h y := by
  rcases hxy.lt_or_eq with h | rfl
  · exact (h_lt hy h).le
  · exact le_rfl

theorem h'_lt {c x y : ℝ} (hy : y ≤ M.u c) (hxy : x < y) : M.h' x < M.h' y :=
  one_div_lt_one_div_of_lt (M.util.pos _) (M.util.anti (h_lt hy hxy))

/-- `h` is differentiable at every attained utility level, with derivative `1/u'(h y)`. -/
theorem h_deriv {c y : ℝ} (hy : y ≤ M.u c) : HasDerivAt M.h (M.h' y) y := by
  have hlt : y < M.u (c + 1) := hy.trans_lt (M.util.strictMono (by linarith))
  have hmono : StrictMonoOn M.h (Set.Iio (M.u (c + 1))) :=
    fun a _ b hb hab => h_lt (le_of_lt hb) hab
  have hc : ContinuousAt M.h y := by
    refine hmono.continuousAt_of_image_mem_nhds (Iio_mem_nhds hlt) ?_
    have : M.h '' Set.Iio (M.u (c + 1)) = Set.Iio (c + 1) := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        have := h_lt le_rfl ha
        rwa [h_u] at this
      · intro hx; exact ⟨M.u x, M.util.strictMono hx, h_u x⟩
    rw [this]
    refine Iio_mem_nhds ?_
    have := h_lt le_rfl hlt
    rwa [h_u] at this
  have := HasDerivAt.of_local_left_inverse hc (M.util.deriv (M.h y)) (M.util.pos _).ne'
    (by filter_upwards [Iio_mem_nhds hlt] with z hz using u_h (le_of_lt hz))
  rwa [← one_div] at this

/-- Strict Jensen inequality for `h`. -/
theorem h_jensen {c θ x y : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hx : x ≤ M.u c) (hy : y ≤ M.u c) :
    M.h (θ * x + (1 - θ) * y) ≤ θ * M.h x + (1 - θ) * M.h y ∧
      (x ≠ y → M.h (θ * x + (1 - θ) * y) < θ * M.h x + (1 - θ) * M.h y) := by
  obtain ⟨p, -, rfl⟩ := exists_u hx
  obtain ⟨q, -, rfl⟩ := exists_u hy
  obtain ⟨j1, j2⟩ := M.util.jensen h0 h1 p q
  rw [h_u, h_u]
  constructor
  · have := h_le le_rfl j1
    rwa [h_u] at this
  · intro hne
    have := h_lt le_rfl (j2 fun h => hne (by rw [h]))
    rwa [h_u] at this

theorem D_pos : 0 < M.D := sub_pos.2 (M.util.strictMono (by linarith [M.d_pos]))

theorem Δθ_pos : 0 < M.θ₂ - M.θ₁ := sub_pos.2 M.θ_lt

/-- **p. 117** (Laffont-Martimort). The low-risk agent has the higher reservation utility:
`res θ₁ - res θ₂ = Δθ D > 0`. -/
theorem claim_3_insurance_reservation : M.res M.θ₁ - M.res M.θ₂ = (M.θ₂ - M.θ₁) * M.D ∧
    M.res M.θ₂ < M.res M.θ₁ := by
  have e : M.res M.θ₁ - M.res M.θ₂ = (M.θ₂ - M.θ₁) * M.D := by unfold res D; ring
  exact ⟨e, by have := mul_pos M.Δθ_pos M.D_pos; linarith⟩

theorem res_le (θ : ℝ) (h0 : 0 ≤ θ) : M.res θ ≤ M.u M.w := by
  have := mul_nonneg h0 M.D_pos.le
  unfold res; unfold D at this; linarith

/-- **p. 117** (Laffont-Martimort). The marginal rate of substitution
`U_ta/U_tn = -(θ/(1 - θ)) u'(w - d + t_a)/u'(w - t_n)` is strictly decreasing in `θ`: the
Spence-Mirrlees property. (The book writes `U_tn/U_ta` for this ratio.) -/
theorem claim_3_insurance_mrs {x y : ℝ} : StrictAntiOn
    (fun θ => θ * M.u' (M.w - M.d + x) / (-((1 - θ) * M.u' (M.w - y)))) (Set.Ioo 0 1) := by
  intro s hs t ht hst
  have p := M.util.pos (M.w - M.d + x)
  have q := M.util.pos (M.w - y)
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  simp only [div_neg]
  rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_pos (mul_pos p q) (sub_pos.2 hst)
  nlinarith

/-- **Complete information** (Laffont-Martimort, p. 117). For an agent with known risk `θ`, the
unique most profitable contract that he accepts gives full insurance at the certainty equivalent of
his uninsured wealth, `w - d + t_a = w - t_n = h(res θ)`. Offered as a menu, the two contracts are
not incentive compatible: the high-risk agent prefers the contract of the low-risk agent. -/
theorem claim_3_insurance_firstBest :
    (∀ θ, 0 < θ → θ < 1 → ∀ x y, M.res θ ≤ M.EU θ x y →
      -θ * x + (1 - θ) * y ≤
        -θ * (M.h (M.res θ) - M.w + M.d) + (1 - θ) * (M.w - M.h (M.res θ)) ∧
      (-θ * (M.h (M.res θ) - M.w + M.d) + (1 - θ) * (M.w - M.h (M.res θ)) ≤
        -θ * x + (1 - θ) * y →
          M.w - M.d + x = M.h (M.res θ) ∧ M.w - y = M.h (M.res θ))) ∧
    M.EU M.θ₂ (M.h (M.res M.θ₂) - M.w + M.d) (M.w - M.h (M.res M.θ₂)) <
      M.EU M.θ₂ (M.h (M.res M.θ₁) - M.w + M.d) (M.w - M.h (M.res M.θ₁)) := by
  constructor
  · intro θ h0 h1 x y hr
    set c := max (M.w - M.d + x) (M.w - y)
    have b1 : M.u (M.w - M.d + x) ≤ M.u c := M.util.strictMono.monotone (le_max_left _ _)
    have b2 : M.u (M.w - y) ≤ M.u c := M.util.strictMono.monotone (le_max_right _ _)
    obtain ⟨j1, j2⟩ := h_jensen h0 h1 b1 b2
    rw [h_u, h_u] at j1 j2
    have b3 : M.EU θ x y ≤ M.u c := by
      unfold EU
      have := mul_le_mul_of_nonneg_left b1 h0.le
      have := mul_le_mul_of_nonneg_left b2 (sub_pos.2 h1).le
      linarith
    have j3 := h_le b3 hr
    change M.h (M.EU θ x y) ≤ _ at j1
    refine ⟨by linarith, fun he => ?_⟩
    have e : M.u (M.w - M.d + x) = M.u (M.w - y) := by
      by_contra hne
      have := j2 hne
      change M.h (M.EU θ x y) < _ at this
      linarith
    have e2 := M.util.strictMono.injective e
    have e3 : M.EU θ x y = M.u (M.w - y) := by unfold EU; rw [e]; ring
    rw [e3, h_u] at j3
    obtain rfl : x = M.d - y := by linarith
    constructor <;> linarith
  · have r1 := M.res_le M.θ₁ M.θ₁_pos.le
    have r2 := M.res_le M.θ₂ (M.θ₁_pos.trans M.θ_lt).le
    have e : ∀ θ z, M.EU θ (z - M.w + M.d) (M.w - z) = M.u z := by
      intro θ z
      unfold EU
      rw [show M.w - M.d + (z - M.w + M.d) = z by ring, sub_sub_cancel]; ring
    rw [e, e, u_h r1, u_h r2]
    exact claim_3_insurance_reservation.2

variable (M) in
/-- The expected wealth given to the agents, in terms of the spread `δ` between the low-risk agent's
utilities without and with an accident, when (3.57) and (3.58) bind. -/
noncomputable def cost (δ : ℝ) : ℝ :=
  (1 - M.ν) * (M.θ₁ * M.h (M.res M.θ₁ - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (M.res M.θ₁ +
    M.θ₁ * δ)) +
    M.ν * M.h (M.res M.θ₁ - (M.θ₂ - M.θ₁) * δ)

variable (M) in
/-- The derivative of `cost`. -/
noncomputable def cost' (δ : ℝ) : ℝ :=
  (1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) *
      (M.h' (M.res M.θ₁ + M.θ₁ * δ) - M.h' (M.res M.θ₁ - (1 - M.θ₁) * δ)) -
    M.ν * (M.θ₂ - M.θ₁) * M.h' (M.res M.θ₁ - (M.θ₂ - M.θ₁) * δ)

theorem args_le {δ : ℝ} (h0 : 0 ≤ δ) (hD : δ ≤ M.D) :
    M.res M.θ₁ - (1 - M.θ₁) * δ ≤ M.u M.w ∧ M.res M.θ₁ + M.θ₁ * δ ≤ M.u M.w ∧
      M.res M.θ₁ - (M.θ₂ - M.θ₁) * δ ≤ M.u M.w := by
  have h1 := M.res_le M.θ₁ M.θ₁_pos.le
  have h2 := mul_nonneg (sub_pos.2 (M.θ_lt.trans M.θ₂_lt)).le h0
  have h3 := mul_nonneg M.Δθ_pos.le h0
  have h4 := mul_le_mul_of_nonneg_left hD M.θ₁_pos.le
  have h5 : M.res M.θ₁ + M.θ₁ * M.D = M.u M.w := by unfold res D; ring
  exact ⟨by linarith, by linarith, by linarith⟩

theorem cost_deriv {δ : ℝ} (h0 : 0 ≤ δ) (hD : δ ≤ M.D) : HasDerivAt M.cost (M.cost' δ) δ := by
  obtain ⟨a1, a2, a3⟩ := args_le h0 hD
  have b1 := (h_deriv a1).comp δ (((hasDerivAt_id' δ).const_mul (1 - M.θ₁)).const_sub (M.res M.θ₁))
  have b2 := (h_deriv a2).comp δ (((hasDerivAt_id' δ).const_mul M.θ₁).const_add (M.res M.θ₁))
  have b3 := (h_deriv a3).comp δ
    (((hasDerivAt_id' δ).const_mul (M.θ₂ - M.θ₁)).const_sub (M.res M.θ₁))
  have := (((b1.const_mul M.θ₁).add (b2.const_mul (1 - M.θ₁))).const_mul (1 - M.ν)).add
    (b3.const_mul M.ν)
  refine HasDerivAt.congr_deriv this ?_
  unfold cost'; ring

theorem cost'_strictMono : StrictMonoOn M.cost' (Set.Icc 0 M.D) := by
  intro x hx y hy hxy
  obtain ⟨a1, a2, a3⟩ := args_le hx.1 hx.2
  obtain ⟨b1, b2, b3⟩ := args_le hy.1 hy.2
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t3 := M.Δθ_pos
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have c1 := h'_lt a1 (show M.res M.θ₁ - (1 - M.θ₁) * y < M.res M.θ₁ - (1 - M.θ₁) * x by
    linarith [mul_lt_mul_of_pos_left hxy t2])
  have c2 := h'_lt b2 (show M.res M.θ₁ + M.θ₁ * x < M.res M.θ₁ + M.θ₁ * y by
    linarith [mul_lt_mul_of_pos_left hxy t1])
  have c3 := h'_lt a3 (show M.res M.θ₁ - (M.θ₂ - M.θ₁) * y < M.res M.θ₁ - (M.θ₂ - M.θ₁) * x by
    linarith [mul_lt_mul_of_pos_left hxy t3])
  have p1 : 0 < (1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) := by positivity
  have p2 : 0 < M.ν * (M.θ₂ - M.θ₁) := by positivity
  have q1 := mul_lt_mul_of_pos_left (sub_lt_sub c2 c1) p1
  have q2 := mul_lt_mul_of_pos_left c3 p2
  unfold cost'
  linarith

theorem cost_continuousOn : ContinuousOn M.cost (Set.Icc 0 M.D) := fun _ hx =>
  (cost_deriv hx.1 hx.2).continuousAt.continuousWithinAt

theorem cost_strictConvex : StrictConvexOn ℝ (Set.Icc 0 M.D) M.cost := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) cost_continuousOn ?_
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(cost_deriv hx.1.le hx.2.le).deriv, (cost_deriv hy.1.le hy.2.le).deriv]
  exact cost'_strictMono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

/-- The strictly convex cost has a unique minimiser on `[0, D]`. -/
theorem exists_spread : ∃ δ, (0 ≤ δ ∧ δ ≤ M.D) ∧ ∀ x, 0 ≤ x → x ≤ M.D → x ≠ δ →
    M.cost δ < M.cost x := by
  obtain ⟨δ, hδ, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, M.D_pos.le⟩
    (M.cost_continuousOn)
  refine ⟨δ, hδ, fun x h0 h1 hne => lt_of_le_of_ne (hmin ⟨h0, h1⟩) fun he => ?_⟩
  have hs := cost_strictConvex.2 hδ (show x ∈ Set.Icc 0 M.D from ⟨h0, h1⟩) hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm : M.cost δ ≤ M.cost ((1 / 2 : ℝ) • δ + (1 / 2 : ℝ) • x) :=
    hmin ⟨by simp only [smul_eq_mul]; linarith [hδ.1], by simp only [smul_eq_mul]; linarith [hδ.2]⟩
  simp only [smul_eq_mul] at hs hm
  linarith

variable (M) in
/-- The second-best utility spread of the low-risk agent, `Δu^SB` in the book. -/
noncomputable def spread : ℝ := Classical.choose M.exists_spread

theorem spread_mem : 0 ≤ M.spread ∧ M.spread ≤ M.D := (Classical.choose_spec M.exists_spread).1

theorem spread_min {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ M.D) :
    M.cost M.spread ≤ M.cost x ∧ (M.cost x ≤ M.cost M.spread → x = M.spread) := by
  have h := (Classical.choose_spec M.exists_spread).2 x h0 h1
  change x ≠ M.spread → M.cost M.spread < M.cost x at h
  constructor
  · rcases eq_or_ne x M.spread with e | e
    · rw [e]
    · exact (h e).le
  · intro hle; by_contra e; exact absurd (h e) (not_lt.2 hle)

/-- **(3.66)** (Laffont-Martimort, p. 120). The low-risk agent bears some risk: `spread > 0`. -/
theorem equation_3_66 : 0 < M.spread := by
  refine lt_of_le_of_ne M.spread_mem.1 fun he => ?_
  have hd := cost_deriv (M := M) le_rfl M.D_pos.le
  have hneg : M.cost' 0 < 0 := by
    have : 0 < M.ν * (M.θ₂ - M.θ₁) * M.h' (M.res M.θ₁) :=
      mul_pos (mul_pos M.ν_pos M.Δθ_pos) (h'_pos _)
    unfold cost'
    simp only [mul_zero, add_zero, sub_zero, sub_self]
    linarith
  obtain ⟨x, hx, hlt⟩ : ∃ x, x ∈ Set.Ioo 0 M.D ∧ M.cost x < M.cost 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
    have h2 := (h1.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsGT M.D_pos)
    obtain ⟨x, h3, h4⟩ := h2.exists
    refine ⟨x, h4, ?_⟩
    rw [slope_def_field, sub_zero, div_lt_iff₀ h4.1, zero_mul] at h3
    linarith
  have := (spread_min hx.1.le hx.2.le).1
  rw [← he] at this
  linarith

/-- **(3.65)** (Laffont-Martimort, p. 119). When the participation constraint of the high-risk agent
is slack, `spread < D`, the spread solves the first-order condition of the book. -/
theorem equation_3_65 (h : M.spread < M.D) :
    M.ν * (M.θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
        M.h' (-(M.θ₂ - M.θ₁) * M.spread + M.res M.θ₁) =
      M.h' (M.res M.θ₁ + M.θ₁ * M.spread) - M.h' (M.res M.θ₁ - (1 - M.θ₁) * M.spread) := by
  have h0 := M.equation_3_66
  have hl : IsLocalMin M.cost M.spread := by
    filter_upwards [Ioo_mem_nhds h0 h] with x hx using (spread_min hx.1.le hx.2.le).1
  have e := hl.hasDerivAt_eq_zero (cost_deriv h0.le h.le)
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  unfold cost' at e
  rw [show -(M.θ₂ - M.θ₁) * M.spread + M.res M.θ₁ = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread by ring]
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linarith

/-- **(3.68)** (Laffont-Martimort, p. 120). The participation constraint of the high-risk agent is
slack at the optimum, `spread < D`, iff
`ν Δθ/((1 - ν) θ₁ (1 - θ₁)) h'(θ₂ u(w - d) + (1 - θ₂) u(w)) < h'(u(w)) - h'(u(w - d))`. -/
theorem equation_3_68 : M.spread < M.D ↔
    M.ν * (M.θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
        M.h' (M.θ₂ * M.u (M.w - M.d) + (1 - M.θ₂) * M.u M.w) <
      M.h' (M.u M.w) - M.h' (M.u (M.w - M.d)) := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have hD := M.D_pos
  have e1 : M.res M.θ₁ + M.θ₁ * M.D = M.u M.w := by unfold res D; ring
  have e2 : M.res M.θ₁ - (1 - M.θ₁) * M.D = M.u (M.w - M.d) := by unfold res D; ring
  have e3 : M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.D =
      M.θ₂ * M.u (M.w - M.d) + (1 - M.θ₂) * M.u M.w := by unfold res D; ring
  have key : 0 < M.cost' M.D ↔ M.ν * (M.θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
        M.h' (M.θ₂ * M.u (M.w - M.d) + (1 - M.θ₂) * M.u M.w) <
      M.h' (M.u M.w) - M.h' (M.u (M.w - M.d)) := by
    unfold cost'
    rw [e1, e2, e3, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), sub_pos]
    constructor <;> intro h <;> linarith
  rw [← key]
  constructor
  · intro h
    have h0 := M.equation_3_66
    have hl : IsLocalMin M.cost M.spread := by
      filter_upwards [Ioo_mem_nhds h0 h] with x hx using (spread_min hx.1.le hx.2.le).1
    have e := hl.hasDerivAt_eq_zero (cost_deriv h0.le h.le)
    rw [← e]
    exact cost'_strictMono ⟨h0.le, h.le⟩ ⟨hD.le, le_rfl⟩ h
  · intro hpos
    refine lt_of_le_of_ne M.spread_mem.2 fun he => ?_
    have hd := cost_deriv (M := M) hD.le le_rfl
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (s := Set.Iio M.D) _ fun y hy => ne_of_lt hy)
    have h2 := (h1.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsLT hD)
    obtain ⟨x, h3, h4⟩ := h2.exists
    rw [slope_def_field] at h3
    have h5 : M.cost x < M.cost M.D := by
      have h6 : x - M.D < 0 := sub_neg.2 h4.2
      by_contra hc
      exact absurd h3 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) h6.le))
    have := (spread_min h4.1.le h4.2.le).1
    rw [he] at this
    linarith

variable (M) in
/-- The second-best menu, for the spread `δ = spread`: utilities `res θ₁ - (1 - θ₁) δ` and
`res θ₁ + θ₁ δ` for the low-risk agent, and full insurance at `res θ₁ - Δθ δ` for the high-risk
agent. -/
noncomputable def sbMenu : InsuranceMenu :=
  ⟨M.h (M.res M.θ₁ - (1 - M.θ₁) * M.spread) - M.w + M.d, M.w - M.h (M.res M.θ₁ + M.θ₁ * M.spread),
    M.h (M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread) - M.w + M.d,
    M.w - M.h (M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread)⟩

/-- **(3.58), (3.63), (3.64), (3.66)** (Laffont-Martimort, pp. 119-120): the utilities of the
second-best menu. The high-risk agent is fully insured. -/
theorem sbMenu_utilities :
    M.u (M.w - M.d + M.sbMenu.a) = M.res M.θ₁ - (1 - M.θ₁) * M.spread ∧
    M.u (M.w - M.sbMenu.n) = M.res M.θ₁ + M.θ₁ * M.spread ∧
    M.u (M.w - M.d + M.sbMenu.A) = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread ∧
    M.u (M.w - M.sbMenu.N) = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread := by
  obtain ⟨a1, a2, a3⟩ := args_le M.spread_mem.1 M.spread_mem.2
  have e : ∀ z, M.w - M.d + (z - M.w + M.d) = z := fun z => by ring
  unfold sbMenu
  simp only [e, sub_sub_cancel]
  exact ⟨u_h a1, u_h a2, u_h a3, u_h a3⟩

/-- **The constraints at the second-best menu** (Laffont-Martimort, pp. 119-120). The menu is
feasible; the low-risk participation constraint and the high-risk incentive constraint bind, the
low-risk incentive constraint is slack, and the high-risk participation constraint binds iff `spread
= D`. -/
theorem sbMenu_feasible : M.Feasible M.sbMenu ∧
    M.EU M.θ₁ M.sbMenu.a M.sbMenu.n = M.res M.θ₁ ∧
    M.EU M.θ₂ M.sbMenu.A M.sbMenu.N = M.EU M.θ₂ M.sbMenu.a M.sbMenu.n ∧
    M.EU M.θ₁ M.sbMenu.A M.sbMenu.N < M.EU M.θ₁ M.sbMenu.a M.sbMenu.n ∧
    (M.EU M.θ₂ M.sbMenu.A M.sbMenu.N = M.res M.θ₂ ↔ M.spread = M.D) := by
  obtain ⟨e1, e2, e3, e4⟩ := M.sbMenu_utilities
  obtain ⟨m1, m2⟩ := M.spread_mem
  have hr := M.claim_3_insurance_reservation.1
  have hp := mul_pos M.Δθ_pos M.equation_3_66
  have hq := mul_le_mul_of_nonneg_left m2 M.Δθ_pos.le
  have f1 : M.EU M.θ₁ M.sbMenu.a M.sbMenu.n = M.res M.θ₁ := by unfold EU; rw [e1, e2]; ring
  have f2 : M.EU M.θ₂ M.sbMenu.a M.sbMenu.n = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread := by
    unfold EU; rw [e1, e2]; ring
  have f3 : ∀ θ, M.EU θ M.sbMenu.A M.sbMenu.N = M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread := by
    intro θ; unfold EU; rw [e3, e4]; ring
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, f1, by rw [f3, f2], by rw [f3, f1]; linarith, ?_⟩
  · rw [f3, f1]; linarith
  · rw [f3, f2]
  · rw [f1]
  · rw [f3]; linarith
  · rw [f3]
    constructor
    · intro h; exact mul_left_cancel₀ M.Δθ_pos.ne' (by linarith)
    · intro h; rw [h]; linarith

/-- The cost of a spread for the low-risk contract alone. -/
theorem low_cost_mono {δ : ℝ} (h0 : 0 ≤ δ) {c V η : ℝ} (hV : M.res M.θ₁ ≤ V)
    (h1 : V - (1 - M.θ₁) * η ≤ M.u c) (h2 : V + M.θ₁ * η ≤ M.u c) (hη : δ ≤ η) :
    M.θ₁ * M.h (M.res M.θ₁ - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (M.res M.θ₁ + M.θ₁ * δ) ≤
      M.θ₁ * M.h (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * M.h (V + M.θ₁ * η) ∧
    (M.θ₁ * M.h (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * M.h (V + M.θ₁ * η) ≤
      M.θ₁ * M.h (M.res M.θ₁ - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (M.res M.θ₁ + M.θ₁ * δ) →
        V = M.res M.θ₁ ∧ η = δ) := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have hc : ∀ x ≤ M.u c, ∀ y ≤ M.u c, M.h y + M.h' y * (x - y) ≤ M.h x ∧
      (x ≠ y → M.h y + M.h' y * (x - y) < M.h x) := by
    intro x hx y hy
    obtain ⟨p, -, rfl⟩ := exists_u hx
    obtain ⟨q, -, rfl⟩ := exists_u hy
    unfold h'
    rw [h_u, h_u]
    have hq := M.util.pos q
    have e : ∀ z, q + 1 / M.u' q * z = q + z / M.u' q := fun z => by ring
    rw [e]
    constructor
    · have := M.util.le_tangent q p
      have h3 : (M.u p - M.u q) / M.u' q ≤ p - q := by rw [div_le_iff₀ hq]; linarith
      linarith
    · intro hne
      have := M.util.lt_tangent (q := q) (x := p) fun h => hne (by rw [h])
      have h3 : (M.u p - M.u q) / M.u' q < p - q := by rw [div_lt_iff₀ hq]; linarith
      linarith
  set x := M.res M.θ₁ - (1 - M.θ₁) * δ with hx
  set y := M.res M.θ₁ + M.θ₁ * δ with hy
  have hxy : x ≤ y := by rw [hx, hy]; linarith
  have ay : y ≤ M.u c := by
    have := mul_le_mul_of_nonneg_left hη t1.le
    linarith
  have ax : x ≤ M.u c := hxy.trans ay
  obtain ⟨c1, c2⟩ := hc _ h1 x ax
  obtain ⟨c3, c4⟩ := hc _ h2 y ay
  have hh : M.h' x ≤ M.h' y := by
    rcases hxy.lt_or_eq with h | h
    · exact (h'_lt ay h).le
    · rw [h]
  have px := M.h'_pos x
  have py := M.h'_pos y
  have w0 : 0 ≤ V - M.res M.θ₁ := sub_nonneg.2 hV
  have w1 : 0 ≤ η - δ := sub_nonneg.2 hη
  have lin : M.θ₁ * (M.h' x * (V - (1 - M.θ₁) * η - x)) + (1 - M.θ₁) * (M.h' y * (V +
    M.θ₁ * η - y)) =
      (M.θ₁ * M.h' x + (1 - M.θ₁) * M.h' y) * (V - M.res M.θ₁) +
        M.θ₁ * (1 - M.θ₁) * ((M.h' y - M.h' x) * (η - δ)) := by rw [hx, hy]; ring
  have q0 : 0 < M.θ₁ * M.h' x + (1 - M.θ₁) * M.h' y := by positivity
  have q1 := mul_nonneg q0.le w0
  have q2 := mul_nonneg (mul_pos t1 t2).le (mul_nonneg (sub_nonneg.2 hh) w1)
  have d1 := mul_le_mul_of_nonneg_left c1 t1.le
  have d3 := mul_le_mul_of_nonneg_left c3 t2.le
  refine ⟨by linarith, fun he => ?_⟩
  have f1 : V - (1 - M.θ₁) * η = x := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (c2 hne) t1
    linarith
  have f2 : V + M.θ₁ * η = y := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (c4 hne) t2
    linarith
  constructor
  · rw [hx] at f1; rw [hy] at f2; linear_combination M.θ₁ * f1 + (1 - M.θ₁) * f2
  · rw [hx] at f1; rw [hy] at f2; linear_combination f2 - f1

/-- **The optimal insurance menu** (Laffont-Martimort, pp. 118-120). A menu maximises the insurer's
expected profit among **all** menus satisfying (3.53)-(3.56) iff it is `sbMenu`: full insurance for
the high-risk agent, partial insurance, with utility spread `spread`, for the low-risk agent. The
optimum exists and is unique, whether or not (3.68) holds. -/
theorem claim_3_insurance_optimal_iff {m : InsuranceMenu} :
    IsBest M.Feasible M.profit m ↔ m = M.sbMenu := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t3 := M.Δθ_pos
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have t6 := t1.trans M.θ_lt
  have hD := M.D_pos
  set R := M.res M.θ₁ with hR
  have hr := M.claim_3_insurance_reservation.1
  have pay : ∀ m, M.profit m = (1 - M.ν) * (M.w - M.θ₁ * M.d) + M.ν * (M.w - M.θ₂ * M.d) -
      ((1 - M.ν) * (M.θ₁ * (M.w - M.d + m.a) + (1 - M.θ₁) * (M.w - m.n)) +
        M.ν * (M.θ₂ * (M.w - M.d + m.A) + (1 - M.θ₂) * (M.w - m.N))) := by
    intro m; unfold profit; ring
  have hsb : M.profit M.sbMenu =
      (1 - M.ν) * (M.w - M.θ₁ * M.d) + M.ν * (M.w - M.θ₂ * M.d) - M.cost M.spread := by
    rw [pay]; unfold sbMenu cost; ring
  have key : ∀ m, M.Feasible m → M.profit m ≤ M.profit M.sbMenu ∧
      (M.profit M.sbMenu ≤ M.profit m → m = M.sbMenu) := by
    rintro ⟨a, n, A, N⟩ ⟨⟨-, hIC⟩, hL, hH⟩
    simp only at hIC hL hH
    set c := max (max (M.w - M.d + a) (M.w - n)) (max (M.w - M.d + A) (M.w - N)) with hc
    have mono := M.util.strictMono.monotone
    have b1 : M.u (M.w - M.d + a) ≤ M.u c := mono ((le_max_left _ _).trans (le_max_left _ _))
    have b2 : M.u (M.w - n) ≤ M.u c := mono ((le_max_right _ _).trans (le_max_left _ _))
    have b3 : M.u (M.w - M.d + A) ≤ M.u c := mono ((le_max_left _ _).trans (le_max_right _ _))
    have b4 : M.u (M.w - N) ≤ M.u c := mono ((le_max_right _ _).trans (le_max_right _ _))
    set V := M.EU M.θ₁ a n with hV
    set η := M.u (M.w - n) - M.u (M.w - M.d + a) with hη
    have v1 : M.u (M.w - M.d + a) = V - (1 - M.θ₁) * η := by rw [hV, hη]; unfold EU; ring
    have v2 : M.u (M.w - n) = V + M.θ₁ * η := by rw [hV, hη]; unfold EU; ring
    have v3 : M.EU M.θ₂ a n = V - (M.θ₂ - M.θ₁) * η := by rw [hV, hη]; unfold EU; ring
    -- the high-risk contract
    have w3 : M.EU M.θ₂ A N ≤ M.u c := by
      unfold EU
      have := mul_le_mul_of_nonneg_left b3 t6.le
      have := mul_le_mul_of_nonneg_left b4 (sub_pos.2 M.θ₂_lt).le
      linarith
    obtain ⟨j1, j2⟩ := h_jensen t6 M.θ₂_lt b3 b4
    rw [h_u, h_u] at j1 j2
    change M.h (M.EU M.θ₂ A N) ≤ _ at j1
    change _ → M.h (M.EU M.θ₂ A N) < _ at j2
    -- the projection of the spread on `[0, D]`
    obtain ⟨δ, d0, d1, low, high⟩ : ∃ δ, 0 ≤ δ ∧ δ ≤ M.D ∧
        ((M.θ₁ * M.h (R - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (R + M.θ₁ * δ) ≤
          M.θ₁ * (M.w - M.d + a) + (1 - M.θ₁) * (M.w - n)) ∧
        (M.θ₁ * (M.w - M.d + a) + (1 - M.θ₁) * (M.w - n) ≤
          M.θ₁ * M.h (R - (1 - M.θ₁) * δ) + (1 - M.θ₁) * M.h (R + M.θ₁ * δ) → V = R ∧ η = δ)) ∧
        R - (M.θ₂ - M.θ₁) * δ ≤ M.EU M.θ₂ A N := by
      have ha : M.w - M.d + a = M.h (V - (1 - M.θ₁) * η) := by rw [← v1, h_u]
      have hn : M.w - n = M.h (V + M.θ₁ * η) := by rw [← v2, h_u]
      rw [v1] at b1
      rw [v2] at b2
      rcases le_total η 0 with h | h
      · refine ⟨0, le_rfl, hD.le, ?_, ?_⟩
        · have hVc : V ≤ M.u c := by
            have e : V = M.θ₁ * (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * (V + M.θ₁ * η) := by ring
            rw [e]
            have := mul_le_mul_of_nonneg_left b1 t1.le
            have := mul_le_mul_of_nonneg_left b2 t2.le
            linarith
          obtain ⟨k1, k2⟩ := h_jensen t1 (M.θ_lt.trans M.θ₂_lt) b1 b2
          rw [show M.θ₁ * (V - (1 - M.θ₁) * η) + (1 - M.θ₁) * (V + M.θ₁ * η) = V by ring] at k1 k2
          have k3 := h_le hVc hL
          rw [ha, hn]
          simp only [mul_zero, sub_zero, add_zero]
          refine ⟨by linarith, fun he => ?_⟩
          have k4 : η = 0 := by
            by_contra hne
            have := k2 fun h => hne (by linear_combination -h)
            linarith
          refine ⟨le_antisymm (not_lt.1 fun hlt => ?_) hL, k4⟩
          have := h_lt hVc hlt
          linarith
        · have := mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 t3.le)
          rw [v3] at hIC
          linarith
      · rcases le_total η M.D with h' | h'
        · refine ⟨η, h, h', ?_, by rw [v3] at hIC; linarith⟩
          have := low_cost_mono h hL b1 b2 le_rfl
          rw [ha, hn]; exact this
        · refine ⟨M.D, hD.le, le_rfl, ?_, by linarith⟩
          have := low_cost_mono hD.le hL b1 b2 h'
          rw [ha, hn]; exact this
    have g1 := h_le w3 high
    obtain ⟨s1, s2⟩ := spread_min d0 d1
    have g2 := mul_le_mul_of_nonneg_left low.1 t4.le
    have g3 := mul_le_mul_of_nonneg_left (g1.trans j1) t5.le
    have ecost : M.cost δ = (1 - M.ν) * (M.θ₁ * M.h (R - (1 - M.θ₁) * δ) +
        (1 - M.θ₁) * M.h (R + M.θ₁ * δ)) + M.ν * M.h (R - (M.θ₂ - M.θ₁) * δ) := rfl
    rw [hsb, pay]
    simp only
    refine ⟨by linarith, fun he => ?_⟩
    have e1 := s2 (by linarith)
    obtain ⟨e2, e3⟩ := low.2 (le_of_mul_le_mul_left (by linarith) t4)
    have e4 : M.θ₂ * (M.w - M.d + A) + (1 - M.θ₂) * (M.w - N) ≤ M.h (R - (M.θ₂ - M.θ₁) * δ) :=
      le_of_mul_le_mul_left (by linarith) t5
    have e5 : M.u (M.w - M.d + A) = M.u (M.w - N) := by
      by_contra hne
      have := j2 hne
      linarith
    have e6 : M.EU M.θ₂ A N = M.u (M.w - N) := by unfold EU; rw [e5]; ring
    have e7 := M.util.strictMono.injective e5
    rw [e6, h_u] at g1
    have e8 : M.w - N = M.h (R - (M.θ₂ - M.θ₁) * δ) := by
      refine le_antisymm ?_ g1
      rw [e7] at e4; linarith
    have e9 : M.w - M.d + a = M.h (R - (1 - M.θ₁) * δ) := by
      rw [← h_u (M := M) (M.w - M.d + a), v1, e2, e3]
    have e10 : M.w - n = M.h (R + M.θ₁ * δ) := by rw [← h_u (M := M) (M.w - n), v2, e2, e3]
    unfold sbMenu
    rw [← e1]
    simp only [InsuranceMenu.mk.injEq]
    exact ⟨by rw [← e9]; ring, by rw [← e10]; ring, by rw [← e8, ← e7]; ring, by rw [← e8]; ring⟩
  constructor
  · intro h'; exact (key m h'.1).2 (h'.2 _ M.sbMenu_feasible.1)
  · rintro rfl; exact ⟨M.sbMenu_feasible.1, fun m' h => (key m' h).1⟩

/-- **When (3.68) fails** (Laffont-Martimort, p. 120), the participation constraints of both types
and the incentive constraint of the high-risk agent bind, and `spread = u(w) - u(w - d)`: the
low-risk agent gets no insurance at all. -/
theorem claim_3_insurance_corner (hD : M.spread = M.D) :
    M.sbMenu.a = 0 ∧ M.sbMenu.n = 0 ∧ M.EU M.θ₂ M.sbMenu.A M.sbMenu.N = M.res M.θ₂ := by
  obtain ⟨e1, e2, -, -⟩ := M.sbMenu_utilities
  have f1 : M.res M.θ₁ + M.θ₁ * M.D = M.u M.w := by unfold res D; ring
  have f2 : M.res M.θ₁ - (1 - M.θ₁) * M.D = M.u (M.w - M.d) := by unfold res D; ring
  rw [hD, f2] at e1
  rw [hD, f1] at e2
  have g1 := M.util.strictMono.injective e1
  have g2 := M.util.strictMono.injective e2
  exact ⟨by linarith, by linarith, M.sbMenu_feasible.2.2.2.2.2 hD⟩

/-- Both regimes occur, for every utility function, wealth, damage and pair of risks: (3.68) holds
for some proportion of high risks and fails for another. -/
theorem claim_3_insurance_regimes {u u' : ℝ → ℝ} (hu : UtilityFn u u') {w d θ₁ θ₂ : ℝ} (hd : 0 < d)
    (h1 : 0 < θ₁) (h2 : θ₁ < θ₂) (h3 : θ₂ < 1) :
    (∃ ν : ℝ, ∃ (a : 0 < ν) (b : ν < 1),
      (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).spread <
        (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).D) ∧
    ∃ ν : ℝ, ∃ (a : 0 < ν) (b : ν < 1),
      (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).spread =
        (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).D := by
  let M₀ : InsuranceModel := ⟨u, u', w, d, θ₁, θ₂, 1 / 2, hu, hd, h1, h2, h3, by norm_num,
    by norm_num⟩
  set x := (θ₂ - θ₁) / (θ₁ * (1 - θ₁)) * M₀.h' (θ₂ * u (w - d) + (1 - θ₂) * u w) with hx
  set r := M₀.h' (u w) - M₀.h' (u (w - d)) with hr
  have t2 : 0 < 1 - θ₁ := by linarith
  have x0 : 0 < x := mul_pos (div_pos (by linarith) (mul_pos h1 t2)) (M₀.h'_pos _)
  have r0 : 0 < r := sub_pos.2 (h'_lt (M := M₀) (c := w) le_rfl (hu.strictMono (by linarith)))
  have gen : ∀ q : ℝ, 0 < q → ∃ ν : ℝ, ∃ (_ : 0 < ν) (_ : ν < 1), ν / (1 - ν) = q := by
    intro q hq
    refine ⟨q / (1 + q), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
    field_simp; ring
  have crit : ∀ ν (a : 0 < ν) (b : ν < 1),
      (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).spread <
        (⟨u, u', w, d, θ₁, θ₂, ν, hu, hd, h1, h2, h3, a, b⟩ : InsuranceModel).D ↔
      ν / (1 - ν) * x < r := by
    intro ν a b
    rw [equation_3_68]
    have hν : 0 < 1 - ν := by linarith
    change ν * (θ₂ - θ₁) / ((1 - ν) * θ₁ * (1 - θ₁)) * M₀.h' (θ₂ * u (w - d) +
      (1 - θ₂) * u w) < r ↔ _
    have e : ν * (θ₂ - θ₁) / ((1 - ν) * θ₁ * (1 - θ₁)) * M₀.h' (θ₂ * u (w - d) + (1 - θ₂) * u w) =
        ν / (1 - ν) * x := by rw [hx]; field_simp
    rw [e]
  constructor
  · obtain ⟨ν, a, b, e⟩ := gen (r / (2 * x)) (by positivity)
    refine ⟨ν, a, b, (crit ν a b).2 ?_⟩
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos r0 x0]
  · obtain ⟨ν, a, b, e⟩ := gen (r / x) (by positivity)
    refine ⟨ν, a, b, le_antisymm (spread_mem).2 (not_lt.1 fun h => ?_)⟩
    have := (crit ν a b).1 h
    rw [e, div_mul_cancel₀ _ x0.ne'] at this
    exact lt_irrefl _ this

/-- **(3.59)-(3.62)** (Laffont-Martimort, p. 119), corrected. When the participation constraint of
the high-risk agent is slack, the second-best utilities satisfy the first-order conditions with the
multipliers `l = ν h'(ū) > 0` of (3.57) and `m = ν h'(ū) + (1 - ν)(θ₁ h'(u_a) + (1 - θ₁) h'(u_n)) >
0` of (3.58). In (3.59) and (3.60) the book prints `μ` where `θ₁ μ` and `(1 - θ₁) μ` are needed. -/
theorem equation_3_59 (h : M.spread < M.D) :
    let ua := M.res M.θ₁ - (1 - M.θ₁) * M.spread
    let un := M.res M.θ₁ + M.θ₁ * M.spread
    let ub := M.res M.θ₁ - (M.θ₂ - M.θ₁) * M.spread
    let l := M.ν * M.h' ub
    let m := M.ν * M.h' ub + (1 - M.ν) * (M.θ₁ * M.h' ua + (1 - M.θ₁) * M.h' un)
    0 < l ∧ 0 < m ∧
      -M.θ₁ * (1 - M.ν) * M.h' ua - M.θ₂ * l + M.θ₁ * m = 0 ∧
      -(1 - M.θ₁) * (1 - M.ν) * M.h' un - (1 - M.θ₂) * l + (1 - M.θ₁) * m = 0 ∧
      -M.θ₂ * M.ν * M.h' ub + M.θ₂ * l = 0 ∧ -(1 - M.θ₂) * M.ν * M.h' ub + (1 - M.θ₂) * l = 0 := by
  intro ua un ub l m
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have e := M.equation_3_65 h
  rw [show -(M.θ₂ - M.θ₁) * M.spread + M.res M.θ₁ = ub by simp only [ub]; ring,
    div_mul_eq_mul_div, div_eq_iff (by positivity)] at e
  change M.ν * (M.θ₂ - M.θ₁) * M.h' ub = (M.h' un - M.h' ua) * _ at e
  have p1 := M.h'_pos ua
  have p2 := M.h'_pos un
  have p3 := M.h'_pos ub
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · simp only [l, m]; linear_combination -e
  · simp only [l, m]; linear_combination e
  · simp only [l]; ring
  · simp only [l]; ring

variable (M) in
/-- The same insurance problem with another risk of the high-risk agent. -/
def withRisk (θ₂ : ℝ) (h1 : M.θ₁ < θ₂) (h2 : θ₂ < 1) : InsuranceModel :=
  ⟨M.u, M.u', M.w, M.d, M.θ₁, θ₂, M.ν, M.util, M.d_pos, M.θ₁_pos, h1, h2, M.ν_pos, M.ν_lt⟩

/-- `h` is twice differentiable where `u'` is differentiable at the corresponding wealth, with
`h'' = -u''/u'³`. -/
theorem h'_deriv {c y s : ℝ} (hy : y ≤ M.u c) (hs : HasDerivAt M.u' s (M.h y)) :
    HasDerivAt M.h' (-s / M.u' (M.h y) ^ 3) y := by
  have hp := (M.util.pos (M.h y)).ne'
  have := (hs.comp y (h_deriv hy)).inv hp
  have e : M.h' = (M.u' ∘ M.h)⁻¹ := by funext z; simp [h']
  rw [e]
  refine this.congr_deriv ?_
  unfold h'; simp only [Function.comp_apply]; field_simp

/-- **(3.67), corrected** (Laffont-Martimort, p. 120). Let `h` be twice differentiable at `res θ₁`
with `h'' > 0`. As the difference in risks `Δθ` tends to 0, the participation constraint of the
high-risk agent becomes slack and `spread/Δθ` tends to `ν h'/((1 - ν) θ₁ (1 - θ₁) h'')`. The book
omits the factor `θ₁ (1 - θ₁)`. -/
theorem equation_3_67 {s : ℝ} (hs : HasDerivAt M.h' s (M.res M.θ₁)) (hs0 : 0 < s) {ε : ℝ}
    (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ θ₂ (h1 : M.θ₁ < θ₂) (h2 : θ₂ < 1), θ₂ - M.θ₁ < η →
      (M.withRisk θ₂ h1 h2).spread < M.D ∧
      |(M.withRisk θ₂ h1 h2).spread / (θ₂ - M.θ₁) -
        M.ν * M.h' (M.res M.θ₁) / ((1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) * s)| < ε := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  have hD := M.D_pos
  set R := M.res M.θ₁ with hR
  set c := (1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) with hc
  have c0 : 0 < c := by positivity
  let g : ℝ → ℝ := fun δ => M.h' (R + M.θ₁ * δ) - M.h' (R - (1 - M.θ₁) * δ)
  have hg : HasDerivAt g s 0 := by
    have a1 : HasDerivAt (fun δ : ℝ => R + M.θ₁ * δ) M.θ₁ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul M.θ₁).const_add R
    have a2 : HasDerivAt (fun δ : ℝ => R - (1 - M.θ₁) * δ) (-(1 - M.θ₁)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (1 - M.θ₁)).const_sub R
    have b1 := HasDerivAt.comp (0 : ℝ) (h₂ := M.h') (by simpa using hs) a1
    have b2 := HasDerivAt.comp (0 : ℝ) (h₂ := M.h') (by simpa using hs) a2
    exact (b1.sub b2).congr_deriv (by ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hq : Filter.Tendsto (fun δ => g δ / δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds s) := by
    have := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
    refine this.congr fun δ => ?_
    rw [slope_def_field, hg0, sub_zero, sub_zero]
  have hz : Filter.Tendsto (fun z => M.h' (R - z)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.h' R)) := by
    have h1 : ContinuousAt (fun z => M.h' (R - z)) 0 :=
      ContinuousAt.comp (g := M.h') (by simpa using hs.continuousAt) (by fun_prop)
    have := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hL : Filter.Tendsto (fun p : ℝ × ℝ => M.ν * M.h' (R - p.2) / (c * (g p.1 / p.1)))
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.ν * M.h' R / (c * s))) :=
    ((hz.comp Filter.tendsto_snd).const_mul _).div ((hq.comp Filter.tendsto_fst).const_mul _)
      (mul_pos c0 hs0).ne'
  have hev := hL.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hev
  obtain ⟨x₁, x1, hx₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hA
  obtain ⟨x₂, x2, hx₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hB
  have x1 : 0 < x₁ := x1
  have x2 : 0 < x₂ := x2
  set δ₀ := min (min x₁ x₂) M.D / 2 with hδ₀
  have m0 : 0 < min (min x₁ x₂) M.D := lt_min (lt_min x1 x2) hD
  have d0 : 0 < δ₀ := half_pos m0
  have d1 : δ₀ < x₁ := (half_lt_self m0).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ₀ < x₂ := (half_lt_self m0).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ₀ < M.D := (half_lt_self m0).trans_le (min_le_right _ _)
  have gmono : ∀ x y, 0 ≤ x → x < y → y ≤ M.D → g x < g y := by
    intro x y h0 hxy hy
    obtain ⟨a1, -, -⟩ := args_le h0 (hxy.le.trans hy)
    obtain ⟨-, b2, -⟩ := args_le (h0.trans hxy.le) hy
    exact sub_lt_sub (h'_lt b2 (by linarith [mul_lt_mul_of_pos_left hxy t1]))
      (h'_lt a1 (by linarith [mul_lt_mul_of_pos_left hxy t2]))
  have g0 : 0 < g δ₀ := by have := gmono 0 δ₀ le_rfl d0 d3.le; rwa [hg0] at this
  have hR' := M.h'_pos R
  refine ⟨min 1 (c * g δ₀ / (M.ν * M.h' R)), lt_min one_pos (by positivity),
    fun θ₂ h1 h2 hlt => ?_⟩
  set N := M.withRisk θ₂ h1 h2 with hN
  have hΔ : 0 < θ₂ - M.θ₁ := sub_pos.2 h1
  have k1 : θ₂ - M.θ₁ < 1 := hlt.trans_le (min_le_left _ _)
  have k2 : (θ₂ - M.θ₁) * (M.ν * M.h' R) < c * g δ₀ :=
    (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_right _ _))
  have hRu : R ≤ M.u M.w := M.res_le M.θ₁ t1.le
  have hbound : ∀ x, 0 < x → M.ν * (θ₂ - M.θ₁) * M.h' (R - x) < c * g δ₀ := by
    intro x hx
    have := h'_lt hRu (show R - x < R by linarith)
    have := mul_lt_mul_of_pos_left this (mul_pos t5 hΔ)
    linarith
  have hsl : N.spread < M.D := by
    refine N.equation_3_68.2 ?_
    change M.ν * (θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
      M.h' (θ₂ * M.u (M.w - M.d) + (1 - θ₂) * M.u M.w) < M.h' (M.u M.w) - M.h' (M.u (M.w - M.d))
    have e1 : R + M.θ₁ * M.D = M.u M.w := by rw [hR]; unfold res D; ring
    have e2 : R - (1 - M.θ₁) * M.D = M.u (M.w - M.d) := by rw [hR]; unfold res D; ring
    have e3 : θ₂ * M.u (M.w - M.d) + (1 - θ₂) * M.u M.w = R - (θ₂ - M.θ₁) * M.D := by
      rw [hR]; unfold res D; ring
    have := hbound _ (mul_pos hΔ hD)
    have h5 := mul_lt_mul_of_pos_left (gmono δ₀ M.D d0.le d3 le_rfl) c0
    rw [e3, ← e2, ← e1, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    change _ < g M.D * _
    calc _ < c * g M.D := this.trans h5
      _ = _ := by rw [hc]; ring
  have hsp : 0 < N.spread := N.equation_3_66
  have foc : M.ν * (θ₂ - M.θ₁) * M.h' (R - (θ₂ - M.θ₁) * N.spread) = c * g N.spread := by
    have e := N.equation_3_65 hsl
    change M.ν * (θ₂ - M.θ₁) / ((1 - M.ν) * M.θ₁ * (1 - M.θ₁)) *
      M.h' (-(θ₂ - M.θ₁) * N.spread + R) = g N.spread at e
    rw [show -(θ₂ - M.θ₁) * N.spread + R = R - (θ₂ - M.θ₁) * N.spread by ring,
      div_mul_eq_mul_div, div_eq_iff (by positivity)] at e
    rw [e, hc]; ring
  have hzp := mul_pos hΔ hsp
  have hs1 : N.spread < δ₀ := by
    by_contra hcon
    have h6 : g δ₀ ≤ g N.spread := by
      rcases (not_lt.1 hcon).lt_or_eq with h | h
      · exact (gmono _ _ d0.le h hsl.le).le
      · rw [h]
    have := hbound _ hzp
    rw [foc] at this
    exact absurd (mul_le_mul_of_nonneg_left h6 c0.le) (not_le.2 this)
  have hz1 : (θ₂ - M.θ₁) * N.spread < x₂ := by
    have := mul_lt_mul_of_pos_right k1 hsp
    linarith
  refine ⟨hsl, ?_⟩
  have hmem := @hAB (N.spread, (θ₂ - M.θ₁) * N.spread)
    ⟨hx₁ ⟨hsp, hs1.trans d1⟩, hx₂ ⟨hzp, hz1⟩⟩
  have hgp : 0 < g N.spread := by have := gmono 0 _ le_rfl hsp hsl.le; rwa [hg0] at this
  have e : M.ν * M.h' (R - (θ₂ - M.θ₁) * N.spread) / (c * (g N.spread / N.spread)) =
      N.spread / (θ₂ - M.θ₁) := by
    rw [div_eq_div_iff (by positivity) hΔ.ne']
    calc _ = M.ν * (θ₂ - M.θ₁) * M.h' (R - (θ₂ - M.θ₁) * N.spread) := by ring
      _ = _ := by rw [foc]; field_simp
  change dist (M.ν * M.h' (R - (θ₂ - M.θ₁) * N.spread) / (c * (g N.spread / N.spread)))
    (M.ν * M.h' R / (c * s)) < ε at hmem
  rwa [e, Real.dist_eq] at hmem

/-- **(3.67) as printed is false** (Laffont-Martimort, p. 120): whenever `h''(res θ₁) > 0`, the
ratio `spread/Δθ` stays bounded away from the printed value `ν h'/((1 - ν) h'')` as `Δθ` tends to 0.
-/
theorem equation_3_67_printed_false {s : ℝ} (hs : HasDerivAt M.h' s (M.res M.θ₁)) (hs0 : 0 < s) :
    ∃ ε η, 0 < ε ∧ 0 < η ∧ ∀ θ₂ (h1 : M.θ₁ < θ₂) (h2 : θ₂ < 1), θ₂ - M.θ₁ < η →
      M.ν / (1 - M.ν) * (M.h' (M.res M.θ₁) / s) + ε <
        (M.withRisk θ₂ h1 h2).spread / (θ₂ - M.θ₁) := by
  have t1 := M.θ₁_pos
  have t2 : 0 < 1 - M.θ₁ := sub_pos.2 (M.θ_lt.trans M.θ₂_lt)
  have t4 : 0 < 1 - M.ν := sub_pos.2 M.ν_lt
  have t5 := M.ν_pos
  set P := M.ν / (1 - M.ν) * (M.h' (M.res M.θ₁) / s) with hP
  have P0 : 0 < P := mul_pos (div_pos t5 t4) (div_pos (M.h'_pos _) hs0)
  have e : M.ν * M.h' (M.res M.θ₁) / ((1 - M.ν) * (M.θ₁ * (1 - M.θ₁)) * s) =
      P / (M.θ₁ * (1 - M.θ₁)) := by rw [hP]; field_simp
  have hq : M.θ₁ * (1 - M.θ₁) ≤ 1 / 4 := by nlinarith [sq_nonneg (M.θ₁ - 1 / 2)]
  have h4 : 4 * P ≤ P / (M.θ₁ * (1 - M.θ₁)) := by
    rw [le_div_iff₀ (mul_pos t1 t2)]
    nlinarith
  obtain ⟨η, η0, H⟩ := M.equation_3_67 hs hs0 P0
  refine ⟨P, η, P0, η0, fun θ₂ h1 h2 hlt => ?_⟩
  have h5 := (abs_lt.1 (H θ₂ h1 h2 hlt).2).1
  rw [e] at h5
  linarith

/-- Instance for (3.67): constant absolute risk aversion, wealth 1, damage 1, risks 1/4 and 1/2. -/
theorem equation_3_67_instance : ∃ (M : InsuranceModel) (s : ℝ),
    HasDerivAt M.h' s (M.res M.θ₁) ∧ 0 < s := by
  let M : InsuranceModel := ⟨_, _, 1, 1, 1 / 4, 1 / 2, 1 / 2, caraUtility one_pos, one_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h1 : ∀ x, HasDerivAt M.u' (-1 * Real.exp (-1 * x)) x := fun x => by
    have h2 : HasDerivAt (fun x : ℝ => -1 * x) (-1) x := by
      simpa using (hasDerivAt_id x).const_mul (-1)
    exact h2.exp.congr_deriv (by ring)
  refine ⟨M, _, h'_deriv (M.res_le M.θ₁ M.θ₁_pos.le) (h1 _), ?_⟩
  have := M.util.pos (M.h (M.res M.θ₁))
  have := Real.exp_pos (-1 * M.h (M.res M.θ₁))
  exact div_pos (by linarith) (by positivity)

end InsuranceModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random participation constraints: Proposition 3.3

Laffont and Martimort, Section 3.5 (pp. 121-123). The reservation utility of the agent is a random
variable with values in `[-e, e]` and distribution function `G`, so that a type with rent `U`
accepts the contract with probability `G(U)`.

* `Noise G e`: distribution functions on `[-e, e]`; `SmallNoise B e`: the explicit meaning given
  here to "`e` small enough". `claim_3_small_noise`: if the second-best output `q̄SB` is positive,
  it holds for all sufficiently small `e`, uniformly in `G`.
* `randomPayoff`: both types may refuse the contract. The book sets `G(U_e) = 1` at once; this is
  proved.
* `proposition_3_3_optimal_iff`: characterisation of the optimal contracts among all contracts that
  satisfy (3.71) and (3.72); `proposition_3_3_exists`; `proposition_3_3`: the constraint (3.71)
  binds, (3.73) holds, and (3.74) holds **if** `U_i < e`. No quasi-concavity is assumed.
* `claim_3_random_limit`: convergence of the output to `q̄SB` as `e → 0`.

Corrections. (3.74) is the first-order condition for an interior rent, and for small `e` the optimum
can be at the corner `U_i = e` where the inefficient type accepts with probability one. With a
uniform distribution this is always so for small `e` (`claim_3_uniform_corner`,
`proposition_3_3_printed_false`). If the density vanishes at `e` the rent is interior
(`claim_3_interior_rent`). The condition at the end of the section for a participation probability
below one has the wrong sign (`claim_3_participation_lt_one`). The first remark after the
proposition should say that, conditionally on trade, an efficient agent is relatively *more* likely
(`claim_3_posterior`). The claim that the rent `U_i` is positive as soon as `S(q̄) - θ̄ q̄ > 0` is
false in general (`claim_3_positive_rent_printed_false`); it holds for small `e` if `G(0) ≤ 1/2`
(`claim_3_positive_rent`). -/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- **p. 122** (Laffont-Martimort). A continuous distribution function supported on `[-e, e]`. -/
structure Noise (G : ℝ → ℝ) (e : ℝ) : Prop where
  pos : 0 < e
  mono : Monotone G
  cont : Continuous G
  low : ∀ x, x ≤ -e → G x = 0
  high : ∀ x, e ≤ x → G x = 1

theorem Noise.mem {G : ℝ → ℝ} {e : ℝ} (h : Noise G e) (x : ℝ) : 0 ≤ G x ∧ G x ≤ 1 := by
  constructor
  · rw [← h.low (min x (-e)) (min_le_right _ _)]; exact h.mono (min_le_left _ _)
  · rw [← h.high (max x e) (le_max_right _ _)]; exact h.mono (le_max_left _ _)

/-- The expected payoff of the principal when each type accepts with probability `G` of his rent. -/
def randomPayoff (B : BasicModel) (G : ℝ → ℝ) (K : RentContract ℝ) : ℝ :=
  B.ν * (G K.Ue * (B.S K.qe - B.θL * K.qe - K.Ue)) +
    (1 - B.ν) * (G K.Ui * (B.S K.qi - B.θH * K.qi - K.Ui))

/-- Nonnegative outputs and the incentive constraints (3.71), (3.72). -/
def RandomFeasible (B : BasicModel) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ K.Ui + B.Δθ * K.qi ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe ≤ K.Ui

/-- The reduced objective of the program (P), p. 122: the efficient type accepts for sure and his
incentive constraint binds. -/
noncomputable def randomReduced (B : BasicModel) (G : ℝ → ℝ) (U q : ℝ) : ℝ :=
  B.ν * (B.S B.qL - B.θL * B.qL - U - B.Δθ * q) + (1 - B.ν) * (G U * (B.S q - B.θH * q - U))

/-- The virtual surplus of the inefficient type's output at `q̄SB`:
`(1 - ν)(S(q̄SB) - θ̄ q̄SB) - ν Δθ q̄SB`. -/
noncomputable def virtualSB (B : BasicModel) : ℝ :=
  (1 - B.ν) * (B.S B.qSB - B.θH * B.qSB) - B.ν * (B.Δθ * B.qSB)

/-- "`e` is small enough": `2 e/Δθ ≤ q̄*` and
`2 e + (1 - ν)(S - θ̄ ·)(2 e/Δθ) < (1 - ν)(S(q̄SB) - θ̄ q̄SB) - ν Δθ q̄SB`. -/
def SmallNoise (B : BasicModel) (e : ℝ) : Prop :=
  2 * e / B.Δθ ≤ B.qH ∧
    2 * e + (1 - B.ν) * (B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ)) < virtualSB B

variable {B : BasicModel} {G : ℝ → ℝ} {e : ℝ}

/-- The virtual surplus is maximal at `q̄SB`, and only there. -/
theorem virtual_strict {q : ℝ} (hq : 0 ≤ q) (hne : q ≠ B.qSB) :
    (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) < virtualSB B := by
  have hn := B.one_sub_ν_pos
  have h := mul_lt_mul_of_pos_left
    (conc_strict B.surplus.concaveFn B.qSB_spec hq hne) hn
  have e1 : ∀ q, (1 - B.ν) * (B.S q - B.cV * q) =
      (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) := by
    intro q; unfold BasicModel.cV; field_simp; ring
  rw [e1, e1] at h
  exact h

theorem virtual_le {q : ℝ} (hq : 0 ≤ q) :
    (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) ≤ virtualSB B := by
  rcases eq_or_ne q B.qSB with rfl | h
  · exact le_rfl
  · exact (virtual_strict hq h).le

/-- `S(q) - θ̄ q` is increasing up to `q̄*`, hence nonnegative there. -/
theorem high_value_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ B.qH) :
    B.S x - B.θH * x ≤ B.S y - B.θH * y ∧ 0 ≤ B.S x - B.θH * x := by
  have hm := conc_strictMonoOn B.surplus.concaveFn (c := B.θH) (T := B.qH) fun z h0 hz =>
    conc_deriv_gt B.surplus.concaveFn B.qH_spec h0 hz
  refine ⟨hm.monotoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy, ?_⟩
  have := hm.monotoneOn ⟨le_rfl, hx.trans (hxy.trans hy)⟩ ⟨hx, hxy.trans hy⟩ hx
  simpa [B.surplus.zero] using this

/-- **"`e` small enough" makes sense**: if the second-best output is positive, `SmallNoise` holds
for all sufficiently small `e > 0`; the bound does not depend on the distribution `G`. -/
theorem claim_3_small_noise (h : 0 < B.qSB) : 0 < virtualSB B ∧
    ∃ e₀, 0 < e₀ ∧ ∀ e, 0 < e → e < e₀ → SmallNoise B e := by
  have hV : 0 < virtualSB B := by
    have := virtual_strict (B := B) le_rfl h.ne
    simpa [B.surplus.zero] using this
  refine ⟨hV, ?_⟩
  have hD := B.Δθ_pos
  have hq : 0 < B.qH := h.trans_le (conc_anti B.surplus.concaveFn B.θH_lt_cV.le B.qH_spec
    B.qSB_spec)
  have hc : ContinuousWithinAt (fun q => 2 * (B.Δθ * q / 2) + (1 - B.ν) * (B.S q - B.θH * q))
      (Set.Ici 0) 0 := by
    have h1 := B.surplus.concaveFn.cont 0 Set.self_mem_Ici
    exact ContinuousWithinAt.add (by fun_prop) (continuousWithinAt_const.mul (h1.sub (by fun_prop)))
  have h0 : (fun q => 2 * (B.Δθ * q / 2) + (1 - B.ν) * (B.S q - B.θH * q)) 0 < virtualSB B := by
    simpa [B.surplus.zero] using hV
  have hev := hc.eventually (gt_mem_nhds h0)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min (B.Δθ * r / 2) (B.Δθ * B.qH / 2), lt_min (by positivity) (by positivity),
    fun e he hlt => ?_⟩
  have h1 := hlt.trans_le (min_le_left _ _)
  have h2 := hlt.trans_le (min_le_right _ _)
  have hx : 0 < 2 * e / B.Δθ := by positivity
  refine ⟨(div_le_iff₀ hD).2 (by linarith), ?_⟩
  have h3 : 2 * e / B.Δθ ∈ Metric.ball (0 : ℝ) r ∩ Set.Ici 0 := by
    refine ⟨?_, hx.le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx, div_lt_iff₀ hD]
    linarith
  have h4 := hsub h3
  have h5 : 2 * (B.Δθ * (2 * e / B.Δθ) / 2) = 2 * e := by field_simp
  change 2 * (B.Δθ * (2 * e / B.Δθ) / 2) + _ < _ at h4
  rwa [h5] at h4

/-- The first-best payoff with the efficient type is nonnegative. -/
theorem low_value_nonneg : 0 ≤ B.S B.qL - B.θL * B.qL := by
  have := B.qL_spec.2 0 le_rfl
  simpa [B.surplus.zero] using this

/-- An upper bound for the payoff when the inefficient type's output is at most `2 e/Δθ`. -/
theorem small_output_bound (hG : Noise G e) (hs : SmallNoise B e) {U₁ U₂ x y : ℝ} (hx : 0 ≤ x)
    (h1 : -e ≤ U₁) (h2 : -e ≤ U₂) (hy : 0 ≤ y) (hy2 : B.Δθ * y ≤ 2 * e) :
    B.ν * (G U₁ * (B.S x - B.θL * x - U₁)) + (1 - B.ν) * (G U₂ * (B.S y - B.θH * y - U₂)) <
      B.ν * (B.S B.qL - B.θL * B.qL) + virtualSB B - e := by
  have hD := B.Δθ_pos
  have he := hG.pos
  have hy3 : y ≤ 2 * e / B.Δθ := (le_div_iff₀' hD).2 hy2
  obtain ⟨m1, m2⟩ := high_value_mono hy hy3 hs.1
  have p1 := B.qL_spec.2 x hx
  simp only at p1
  have g : ∀ U a b, 0 ≤ b → a ≤ b → G U * a ≤ b := fun U a b hb hab => by
    obtain ⟨g0, g1⟩ := hG.mem U
    calc G U * a ≤ G U * b := mul_le_mul_of_nonneg_left hab g0
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right g1 hb
      _ = b := one_mul b
  have q1 := mul_le_mul_of_nonneg_left (g U₁ (B.S x - B.θL * x - U₁)
    (B.S B.qL - B.θL * B.qL + e) (by linarith [low_value_nonneg (B := B)]) (by linarith)) B.ν_pos.le
  have q2 := mul_le_mul_of_nonneg_left (g U₂ (B.S y - B.θH * y - U₂)
    (B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ) + e) (by linarith) (by linarith))
    B.one_sub_ν_pos.le
  have := hs.2
  linarith

/-- Restricting the reduced objective: rents outside `[-e, e]` and the lower bound given by the
contract with `U_i = e`, `q_i = q̄SB`. -/
theorem reduced_at_e (hG : Noise G e) : randomReduced B G e B.qSB =
    B.ν * (B.S B.qL - B.θL * B.qL) + virtualSB B - e := by
  unfold randomReduced virtualSB
  rw [hG.high e le_rfl]; ring

/-- A maximiser of the reduced objective over rents in `[-e, e]` and outputs `q ≥ 0`. -/
def RandomMax (B : BasicModel) (G : ℝ → ℝ) (e U q : ℝ) : Prop :=
  ((-e ≤ U ∧ U ≤ e) ∧ 0 ≤ q) ∧ ∀ U' q', -e ≤ U' → U' ≤ e → 0 ≤ q' →
    randomReduced B G U' q' ≤ randomReduced B G U q

theorem randomMax_exists (hG : Noise G e) : ∃ U q, RandomMax B G e U q := by
  have hn := B.one_sub_ν_pos
  have hD := B.Δθ_pos
  have hc : ContinuousOn (fun p : ℝ × ℝ => randomReduced B G p.1 p.2)
      (Set.Icc (-e) e ×ˢ Set.Icc 0 B.qH) := by
    unfold randomReduced
    have h1 : ContinuousOn (fun p : ℝ × ℝ => B.S p.2) (Set.Icc (-e) e ×ˢ Set.Icc 0 B.qH) :=
      B.surplus.concaveFn.cont.comp continuousOn_snd fun p hp => hp.2.1
    have h2 : ContinuousOn (fun p : ℝ × ℝ => G p.1) (Set.Icc (-e) e ×ˢ Set.Icc 0 B.qH) :=
      (hG.cont.comp continuous_fst).continuousOn
    refine ContinuousOn.add (by fun_prop) (continuousOn_const.mul (h2.mul ((h1.sub ?_).sub ?_)))
    · fun_prop
    · fun_prop
  obtain ⟨⟨U, q⟩, ⟨hU, hq⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(e, 0), ⟨by linarith [hG.pos], le_rfl⟩, le_rfl, B.qH_nonneg⟩ hc
  refine ⟨U, q, ⟨hU, hq.1⟩, fun U' q' h1 h2 h3 => ?_⟩
  have h4 : randomReduced B G U' q' ≤ randomReduced B G U' (min q' B.qH) := by
    rcases le_total q' B.qH with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have a := B.qH_spec.2 q' h3
      simp only at a
      have b := mul_le_mul_of_nonneg_left h (mul_pos B.ν_pos hD).le
      have c := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_right a U') (hG.mem U').1) hn.le
      unfold randomReduced; linarith
  exact h4.trans (hmax (a := (U', min q' B.qH)) ⟨⟨h1, h2⟩, le_min h3 B.qH_nonneg, min_le_right _ _⟩)

/-- Properties of a maximiser for small noise: the efficient type's rent exceeds `e`, the
inefficient type participates with positive probability, produces, and leaves a positive surplus. -/
theorem randomMax_facts (hG : Noise G e) (hs : SmallNoise B e) {U q : ℝ}
    (h : RandomMax B G e U q) : e < U + B.Δθ * q ∧ 0 < q ∧ 0 < G U ∧ -e < U ∧ q ≤ B.qSB ∧
      virtualSB B - e + B.ν * e ≤ (1 - B.ν) * (B.S q - B.θH * q - U) := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have he := hG.pos
  have hv := h4 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  rw [reduced_at_e hG] at hv
  have a1 : e < U + B.Δθ * q := by
    by_contra hc
    rw [not_lt] at hc
    have b := small_output_bound (U₁ := e) hG hs B.qL_nonneg (by linarith) h1 h3 (by linarith)
    rw [hG.high e le_rfl] at b
    have c : randomReduced B G U q ≤ B.ν * (B.S B.qL - B.θL * B.qL - U) +
        (1 - B.ν) * (G U * (B.S q - B.θH * q - U)) := by
      have := mul_nonneg hν.le (mul_nonneg hD.le h3)
      unfold randomReduced; linarith
    obtain ⟨m1, m2⟩ := high_value_mono h3 ((le_div_iff₀' hD).2 (by linarith : B.Δθ * q ≤
      2 * e)) hs.1
    have g : G U * (B.S q - B.θH * q - U) ≤ B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ) + e := by
      obtain ⟨g0, g1⟩ := hG.mem U
      calc _ ≤ G U * (B.S (2 * e / B.Δθ) - B.θH * (2 * e / B.Δθ) + e) :=
            mul_le_mul_of_nonneg_left (by linarith) g0
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right g1 (by linarith)
        _ = _ := one_mul _
    have g' := mul_le_mul_of_nonneg_left g hn.le
    have g2 := mul_le_mul_of_nonneg_left h1 hν.le
    have := hs.2
    linarith
  have a2 : 0 < q := by
    by_contra hc
    have : q = 0 := le_antisymm (not_lt.1 hc) h3
    rw [this] at a1; linarith
  have a3 : virtualSB B - e + B.ν * e ≤ (1 - B.ν) * (G U * (B.S q - B.θH * q - U)) := by
    have := mul_le_mul_of_nonneg_left a1.le hν.le
    unfold randomReduced at hv
    linarith
  have hVe : 0 < virtualSB B - e + B.ν * e := by
    have := hs.2
    have := mul_nonneg hn.le (high_value_mono (B := B) (by positivity) le_rfl hs.1).2
    have := mul_pos hν he
    linarith
  have a4 : 0 < G U := by
    refine lt_of_le_of_ne (hG.mem U).1 fun h0 => ?_
    rw [← h0, zero_mul, mul_zero] at a3
    linarith
  have a5 : 0 < B.S q - B.θH * q - U := by
    have := (mul_pos_iff_of_pos_left hn).1 (hVe.trans_le a3)
    exact (mul_pos_iff_of_pos_left a4).1 this
  refine ⟨a1, a2, a4, ?_, ?_, a3.trans (mul_le_mul_of_nonneg_left ?_ hn.le)⟩
  · refine lt_of_le_of_ne h1 fun h0 => ?_
    rw [hG.low U h0.ge] at a4
    exact lt_irrefl _ a4
  · by_contra hc
    rw [not_le] at hc
    have b1 := h4 U B.qSB h1 h2 B.qSB_nonneg
    have b2 := virtual_strict (B := B) h3 hc.ne'
    unfold virtualSB at b2
    unfold randomReduced at b1
    obtain ⟨g0, g1⟩ := hG.mem U
    have b3 := mul_lt_mul_of_pos_left b2 a4
    have b4 := mul_le_mul_of_nonneg_right g1
      (mul_nonneg hν.le (mul_nonneg hD.le (sub_nonneg.2 hc.le)))
    linarith
  · exact mul_le_of_le_one_left a5.le (hG.mem U).2

/-- **Proposition 3.3, complete characterisation** (Laffont-Martimort, pp. 122-123). For small noise
a contract is optimal among all contracts with nonnegative outputs satisfying (3.71) and (3.72) iff
the efficient type's output is first best, his incentive constraint binds, and `(U_i, q_i)`
maximises the reduced objective. Both types' participation decisions are taken into account. -/
theorem proposition_3_3_optimal_iff (hG : Noise G e) (hs : SmallNoise B e) {K : RentContract ℝ} :
    IsBest (RandomFeasible B) (randomPayoff B G) K ↔
      K.qe = B.qL ∧ K.Ue = K.Ui + B.Δθ * K.qi ∧ RandomMax B G e K.Ui K.qi := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have he := hG.pos
  obtain ⟨U, q, hM⟩ := randomMax_exists (B := B) hG
  -- contracts built from a maximiser
  have cand : ∀ U q, RandomMax B G e U q →
      RandomFeasible B ⟨U + B.Δθ * q, B.qL, U, q⟩ ∧
        randomPayoff B G ⟨U + B.Δθ * q, B.qL, U, q⟩ = randomReduced B G U q := by
    intro U q hM
    obtain ⟨a1, a2, -, -, a5, -⟩ := randomMax_facts hG hs hM
    have hql : q ≤ B.qL := a5.trans ((conc_anti B.surplus.concaveFn B.θH_lt_cV.le B.qH_spec
      B.qSB_spec).trans BasicModel.claim_2_firstBest_order.1)
    refine ⟨⟨⟨B.qL_nonneg, a2.le⟩, le_rfl, ?_⟩, ?_⟩
    · simp only; linarith [mul_le_mul_of_nonneg_left hql hD.le]
    · simp only [randomPayoff, randomReduced]
      rw [hG.high _ a1.le]; ring
  have hv : B.ν * (B.S B.qL - B.θL * B.qL) + virtualSB B - e ≤ randomReduced B G U q := by
    rw [← reduced_at_e hG]; exact hM.2 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  -- the payoff of an arbitrary feasible contract
  have key : ∀ K, RandomFeasible B K → randomPayoff B G K ≤ randomReduced B G U q ∧
      (randomReduced B G U q ≤ randomPayoff B G K →
        K.qe = B.qL ∧ K.Ue = K.Ui + B.Δθ * K.qi ∧ RandomMax B G e K.Ui K.qi) := by
    rintro ⟨Ue, x, Ui, y⟩ ⟨⟨h1, h2⟩, h3, -⟩
    simp only at h1 h2 h3
    have hy := mul_nonneg hD.le h2
    simp only [randomPayoff]
    rcases le_or_gt Ue e with hle | hgt
    · -- the efficient type may refuse
      have hlt : B.ν * (G Ue * (B.S x - B.θL * x - Ue)) +
          (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) < randomReduced B G U q := by
        refine lt_of_lt_of_le ?_ hv
        have z : ∀ V, V ≤ -e → G V = 0 := hG.low
        have hb0 := small_output_bound hG hs h1 le_rfl le_rfl le_rfl (by linarith : B.Δθ * 0 ≤
          2 * e)
        rcases le_or_gt Ui (-e) with h5 | h5
        · rw [z Ui h5]
          rcases le_or_gt Ue (-e) with h6 | h6
          · rw [z Ue h6]
            rw [z (-e) le_rfl] at hb0
            simpa using hb0
          · have := small_output_bound (U₂ := -e) hG hs h1 h6.le le_rfl le_rfl
              (by linarith : B.Δθ * 0 ≤ 2 * e)
            rw [z (-e) le_rfl] at this
            simpa using this
        · exact small_output_bound hG hs h1 (by linarith) h5.le h2 (by linarith)
      exact ⟨hlt.le, fun h => absurd h (not_le.2 hlt)⟩
    · rw [hG.high Ue hgt.le, one_mul]
      have p1 := B.qL_spec.2 x h1
      simp only at p1
      have p2 := mul_le_mul_of_nonneg_left p1 hν.le
      have p3 := mul_le_mul_of_nonneg_left h3 hν.le
      have r1 : B.ν * (B.S x - B.θL * x - Ue) + (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) ≤
          randomReduced B G Ui y := by unfold randomReduced; linarith
      have concl : randomReduced B G Ui y ≤ randomReduced B G U q →
          (-e ≤ Ui ∧ Ui ≤ e ∨ randomReduced B G Ui y < randomReduced B G U q) →
          B.ν * (B.S x - B.θL * x - Ue) + (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) ≤
            randomReduced B G U q ∧
          (randomReduced B G U q ≤ B.ν * (B.S x - B.θL * x - Ue) +
            (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) →
            x = B.qL ∧ Ue = Ui + B.Δθ * y ∧ RandomMax B G e Ui y) := by
        intro c1 c2
        refine ⟨r1.trans c1, fun hge => ?_⟩
        rcases c2 with c2 | c2
        · have c3 : randomReduced B G U q ≤ randomReduced B G Ui y := hge.trans r1
          unfold randomReduced at hge c1 c3
          have d1 : x = B.qL := by
            by_contra hne
            have := mul_lt_mul_of_pos_left
              (conc_strict B.surplus.concaveFn B.qL_spec h1 hne) hν
            linarith
          have d2 : Ue = Ui + B.Δθ * y := by
            refine le_antisymm (le_of_mul_le_mul_left ?_ hν) h3
            linarith
          refine ⟨d1, d2, ⟨c2, h2⟩, fun U' q' k1 k2 k3 => (hM.2 U' q' k1 k2 k3).trans ?_⟩
          unfold randomReduced; exact c3
        · linarith
      rcases lt_or_ge Ui (-e) with h5 | h5
      · -- the inefficient type never accepts
        have hlt : B.ν * (B.S x - B.θL * x - Ue) + (1 - B.ν) * (G Ui * (B.S y - B.θH * y - Ui)) <
            randomReduced B G U q := by
          refine lt_of_lt_of_le ?_ hv
          have := small_output_bound (U₂ := -e) hG hs h1 (by linarith : -e ≤ e) le_rfl le_rfl
            (by linarith : B.Δθ * 0 ≤ 2 * e)
          rw [hG.low (-e) le_rfl, hG.high e le_rfl] at this
          rw [hG.low Ui h5.le]
          have := mul_lt_mul_of_pos_left hgt hν
          linarith
        exact ⟨hlt.le, fun h => absurd h (not_le.2 hlt)⟩
      · rcases le_or_gt Ui e with h6 | h6
        · exact concl (hM.2 Ui y h5 h6 h2) (Or.inl ⟨h5, h6⟩)
        · have hlt : randomReduced B G Ui y < randomReduced B G U q := by
            refine lt_of_lt_of_le ?_ (hM.2 e y (by linarith) le_rfl h2)
            unfold randomReduced
            rw [hG.high Ui h6.le, hG.high e le_rfl]
            linarith
          exact concl hlt.le (Or.inr hlt)
  constructor
  · intro h
    have := h.2 _ (cand U q hM).1
    rw [(cand U q hM).2] at this
    exact (key K h.1).2 this
  · obtain ⟨Ue, x, Ui, y⟩ := K
    simp only
    rintro ⟨rfl, rfl, h3⟩
    refine ⟨(cand Ui y h3).1, fun K' hK' => ?_⟩
    rw [(cand Ui y h3).2]
    exact (key K' hK').1.trans (h3.2 U q hM.1.1.1 hM.1.1.2 hM.1.2)

/-- For small noise an optimal contract exists. -/
theorem proposition_3_3_exists (hG : Noise G e) (hs : SmallNoise B e) :
    ∃ K, IsBest (RandomFeasible B) (randomPayoff B G) K := by
  obtain ⟨U, q, hM⟩ := randomMax_exists (B := B) hG
  exact ⟨⟨U + B.Δθ * q, B.qL, U, q⟩, (proposition_3_3_optimal_iff hG hs).2 ⟨rfl, rfl, hM⟩⟩

/-- **Proposition 3.3** (Laffont-Martimort, pp. 122-123), corrected. For small noise, at every
optimal contract: the efficient type accepts for sure and his output is first best; (3.71) binds;
(3.73) holds, so that the output is at most `q̄SB`, and below it if the inefficient type
participates with probability less than one; and **if** `U_i < e` and `G` has the density `g > 0` at
`U_i`, then (3.74) holds. -/
theorem proposition_3_3 (hG : Noise G e) (hs : SmallNoise B e) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) :
    (G K.Ue = 1 ∧ K.qe = B.qL) ∧ K.Ue = K.Ui + B.Δθ * K.qi ∧
    (0 < G K.Ui ∧ 0 < K.qi ∧
      B.S' K.qi = B.θH + B.ν * B.Δθ / ((1 - B.ν) * G K.Ui)) ∧
    (K.qi ≤ B.qSB ∧ (G K.Ui < 1 → K.qi < B.qSB)) ∧ (-e < K.Ui ∧ K.Ui ≤ e) ∧
    ∀ g, 0 < g → K.Ui < e → HasDerivAt G g K.Ui →
      B.S K.qi - B.θH * K.qi = K.Ui + (B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * g) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  obtain ⟨h1, h2, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := randomMax_facts hG hs hM
  obtain ⟨Ue, x, U, q⟩ := K
  simp only at *
  have hfoc : OutputMax (fun x => B.S x - (B.θH + B.ν * B.Δθ / ((1 - B.ν) * G U)) * x) q := by
    refine ⟨a2.le, fun y hy => ?_⟩
    have := hM.2 U y hM.1.1.1 hM.1.1.2 hy
    unfold randomReduced at this
    refine le_of_mul_le_mul_left ?_ (mul_pos hn a3)
    have e1 : ∀ z, (1 - B.ν) * G U * (B.S z - (B.θH + B.ν * B.Δθ / ((1 - B.ν) * G U)) * z) =
        (1 - B.ν) * (G U * (B.S z - B.θH * z)) - B.ν * (B.Δθ * z) := by
      intro z; field_simp; ring
    simp only
    rw [e1, e1]; linarith
  refine ⟨⟨hG.high _ (by rw [h2]; exact a1.le), h1⟩, h2,
    ⟨a3, a2, (conc_iff_foc B.surplus.concaveFn a2).1 hfoc⟩, ⟨a5, fun hlt => ?_⟩,
    ⟨a4, hM.1.1.2⟩, fun g hg hlt hd => ?_⟩
  · refine conc_strictAnti B.surplus.concaveFn ?_ B.qSB_spec hfoc (a2.trans_le a5)
    unfold BasicModel.cV
    rw [div_mul_eq_mul_div, add_lt_add_iff_left, div_lt_div_iff_of_pos_left (by positivity) hn
      (by positivity)]
    nlinarith
  · have hl : IsLocalMax (fun V => randomReduced B G V q) U := by
      filter_upwards [Ioo_mem_nhds a4 hlt] with V hV using hM.2 V q hV.1.le hV.2.le a2.le
    have hd1 : HasDerivAt (fun V => randomReduced B G V q)
        (B.ν * -1 + (1 - B.ν) * (g * (B.S q - B.θH * q - U) + G U * -1)) U := by
      have d1 : HasDerivAt (fun V => B.S B.qL - B.θL * B.qL - V - B.Δθ * q) (-1) U :=
        ((hasDerivAt_id' U).const_sub _).sub_const _
      have d2 : HasDerivAt (fun V => B.S q - B.θH * q - V) (-1) U := (hasDerivAt_id' U).const_sub _
      exact (d1.const_mul B.ν).add ((hd.mul d2).const_mul (1 - B.ν))
    have e1 := hl.hasDerivAt_eq_zero hd1
    have : (B.ν + (1 - B.ν) * G U) / ((1 - B.ν) * g) = B.S q - B.θH * q - U := by
      rw [div_eq_iff (by positivity)]; linarith
    rw [this]; ring

/-- **p. 123** (Laffont-Martimort). Conditionally on trade the probability of an efficient agent is
`ν/(ν + (1 - ν) G(U_i))`, which is *larger* than `ν` when `G(U_i) < 1`. The book says "less likely".
-/
theorem claim_3_posterior {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : B.ν < B.ν / (B.ν + (1 - B.ν) * p) :=
  by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos hν (mul_pos hn (sub_pos.2 h1))]

/-- **Convergence to the second best** (Laffont-Martimort, p. 123). As the support `[-e, e]` of the
random reservation utility shrinks to 0, the inefficient type's rent and output at every optimal
contract converge to `0` and `q̄SB`, uniformly in the distribution. -/
theorem claim_3_random_limit (hq : 0 < B.qSB) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀, 0 < e₀ ∧ ∀ e, e < e₀ → ∀ G, Noise G e →
      ∀ K, IsBest (RandomFeasible B) (randomPayoff B G) K → |K.qi - B.qSB| < ε ∧ |K.Ui| < ε := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  obtain ⟨-, e₁, he₁, hs⟩ := claim_3_small_noise hq
  obtain ⟨γ, hγ, H⟩ : ∃ γ, 0 < γ ∧ ∀ q, 0 ≤ q → q ≤ B.qSB →
      virtualSB B - γ < (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) → B.qSB - ε < q := by
    by_cases h : B.qSB - ε < 0
    · exact ⟨1, one_pos, fun q h0 _ _ => h.trans_le h0⟩
    · rw [not_lt] at h
      have h1 := virtual_strict (B := B) h (by linarith)
      refine ⟨virtualSB B - ((1 - B.ν) * (B.S (B.qSB - ε) - B.θH * (B.qSB - ε)) -
        B.ν * (B.Δθ * (B.qSB - ε))), sub_pos.2 h1, fun q h0 h2 h3 => ?_⟩
      by_contra hc
      rw [not_lt] at hc
      have hm := conc_strictMonoOn B.surplus.concaveFn (c := B.cV) (T := B.qSB) fun z z0 hz =>
        conc_deriv_gt B.surplus.concaveFn B.qSB_spec z0 hz
      have h4 := mul_le_mul_of_nonneg_left
        (hm.monotoneOn ⟨h0, h2⟩ ⟨h, by linarith⟩ hc) hn.le
      have e1 : ∀ q, (1 - B.ν) * (B.S q - B.cV * q) =
          (1 - B.ν) * (B.S q - B.θH * q) - B.ν * (B.Δθ * q) := by
        intro q; unfold BasicModel.cV; field_simp; ring
      rw [e1, e1] at h4
      linarith
  refine ⟨min e₁ (min (γ / 2) ε), lt_min he₁ (lt_min (half_pos hγ) hε), fun e hlt G hG K hK => ?_⟩
  have he := hG.pos
  have l1 := hlt.trans_le (min_le_left _ _)
  have l2 := (hlt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have l3 := (hlt.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hsm := hs e he l1
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hsm).1 hK
  obtain ⟨-, a2, a3, a4, a5, a6⟩ := randomMax_facts hG hsm hM
  have hv := hM.2 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  rw [reduced_at_e hG] at hv
  have hpos : 0 ≤ B.S K.qi - B.θH * K.qi - K.Ui := by
    have h1 := hsm.2
    have h2 := mul_nonneg hn.le (high_value_mono (B := B) (by positivity) le_rfl hsm.1).2
    have h3 := mul_pos hν he
    exact ((mul_pos_iff_of_pos_left hn).1 (lt_of_lt_of_le (by linarith) a6)).le
  have h5 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpos (hG.mem K.Ui).2) hn.le
  unfold randomReduced at hv
  have h6 := H K.qi a2.le a5 (by linarith)
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, ?_⟩⟩
  exact hM.1.1.2.trans_lt l3

/-- **The corner solution.** If `G` is linear between `-e` and `e` (a uniform distribution) and
`3 e < virtualSB B`, then at every optimal contract the inefficient type gets the rent `e`, accepts
with probability one, and produces `q̄SB`. -/
theorem claim_3_uniform_corner (hG : Noise G e) (hu : ∀ x, -e < x → x < e → G x = (x + e) / (2 * e))
    (hs : SmallNoise B e) (h3 : 3 * e < virtualSB B) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) :
    K.Ui = e ∧ G K.Ui = 1 ∧ K.qi = B.qSB := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, a3, a4, a5, a6⟩ := randomMax_facts hG hs hM
  have hU : K.Ui = e := by
    by_contra hne
    have hlt : K.Ui < e := lt_of_le_of_ne hM.1.1.2 hne
    have hd : HasDerivAt G (1 / (2 * e)) K.Ui := by
      have : HasDerivAt (fun x : ℝ => (x + e) / (2 * e)) (1 / (2 * e)) K.Ui :=
        ((hasDerivAt_id' K.Ui).add_const e).div_const _
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds a4 hlt] with x hx using hu x hx.1 hx.2
    have h := (proposition_3_3 hG hs hK).2.2.2.2.2 _ (by positivity) hlt hd
    have h1 : B.S K.qi - B.θH * K.qi - K.Ui =
        (B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * (1 / (2 * e))) := by linarith
    rw [h1] at a6
    have h2 : (1 - B.ν) * ((B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * (1 / (2 * e)))) =
        2 * e * (B.ν + (1 - B.ν) * G K.Ui) := by field_simp
    have h4 := mul_le_mul_of_nonneg_left (hG.mem K.Ui).2 (mul_pos he hn).le
    have := mul_pos hν he
    rw [h2] at a6
    linarith
  have hG1 : G K.Ui = 1 := by rw [hU]; exact hG.high e le_rfl
  refine ⟨hU, hG1, ?_⟩
  by_contra hne
  have h1 := hM.2 K.Ui B.qSB hM.1.1.1 hM.1.1.2 B.qSB_nonneg
  have h2 := virtual_strict (B := B) a2.le hne
  unfold virtualSB at h2
  unfold randomReduced at h1
  rw [hG1] at h1
  linarith

/-- **When some inefficient agents do not participate** (Laffont-Martimort, p. 123), with the
corrected sign. If `G` has the (left) density `g > 0` at `e` and
`S(q̄SB) - θ̄ q̄SB < e + 1/((1 - ν) g)`, then `U_i < e` at every optimal contract. The book has the
opposite inequality. -/
theorem claim_3_participation_lt_one (hG : Noise G e) (hs : SmallNoise B e) {g : ℝ} (hg : 0 < g)
    (hd : HasDerivWithinAt G g (Set.Iio e) e)
    (h : B.S B.qSB - B.θH * B.qSB < e + 1 / ((1 - B.ν) * g)) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) : K.Ui < e := by
  have hn := B.one_sub_ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, -, -, -, -⟩ := randomMax_facts hG hs hM
  refine lt_of_le_of_ne hM.1.1.2 fun hU => ?_
  have hG1 : G e = 1 := hG.high e le_rfl
  have hq : K.qi = B.qSB := by
    by_contra hne
    have h1 := hM.2 K.Ui B.qSB hM.1.1.1 hM.1.1.2 B.qSB_nonneg
    have h2 := virtual_strict (B := B) a2.le hne
    unfold virtualSB at h2
    unfold randomReduced at h1
    rw [hU, hG1] at h1
    linarith
  have hd1 : HasDerivWithinAt (fun V => randomReduced B G V B.qSB)
      (B.ν * -1 + (1 - B.ν) * (g * (B.S B.qSB - B.θH * B.qSB - e) + G e * -1)) (Set.Iio e) e := by
    have d1 : HasDerivAt (fun V => B.S B.qL - B.θL * B.qL - V - B.Δθ * B.qSB) (-1) e :=
      ((hasDerivAt_id' e).const_sub _).sub_const _
    have d2 : HasDerivAt (fun V => B.S B.qSB - B.θH * B.qSB - V) (-1) e :=
      (hasDerivAt_id' e).const_sub _
    exact (d1.hasDerivWithinAt.const_mul B.ν).add
      ((hd.mul d2.hasDerivWithinAt).const_mul (1 - B.ν))
  have hneg : B.ν * -1 + (1 - B.ν) * (g * (B.S B.qSB - B.θH * B.qSB - e) + G e * -1) < 0 := by
    have h2 : (B.S B.qSB - B.θH * B.qSB - e) * ((1 - B.ν) * g) < 1 := by
      rw [← lt_div_iff₀ (by positivity)]; linarith
    rw [hG1]; linarith
  have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd1
  rw [Set.sdiff_singleton_eq_self (by simp)] at h1
  obtain ⟨x, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hneg)).and
    (Ioo_mem_nhdsLT (show -e < e by linarith))).exists
  rw [slope_def_field] at h3
  have h5 := hM.2 x B.qSB h4.1.le h4.2.le B.qSB_nonneg
  rw [hU, hq] at h5
  exact absurd h3 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [h4.2])))

/-- If the density of the reservation utility vanishes at the upper end `e` of its support, the rent
`U_i` is interior, `U_i < e`, at every optimal contract. -/
theorem claim_3_interior_rent (hG : Noise G e) (hs : SmallNoise B e) (hd : HasDerivAt G 0 e)
    {K : RentContract ℝ} (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) : K.Ui < e := by
  have hn := B.one_sub_ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  refine lt_of_le_of_ne hM.1.1.2 fun hU => ?_
  have hd1 : HasDerivAt (fun V => randomReduced B G V K.qi)
      (B.ν * -1 + (1 - B.ν) * (0 * (B.S K.qi - B.θH * K.qi - e) + G e * -1)) e := by
    have d1 : HasDerivAt (fun V => B.S B.qL - B.θL * B.qL - V - B.Δθ * K.qi) (-1) e :=
      ((hasDerivAt_id' e).const_sub _).sub_const _
    have d2 : HasDerivAt (fun V => B.S K.qi - B.θH * K.qi - V) (-1) e :=
      (hasDerivAt_id' e).const_sub _
    exact (d1.const_mul B.ν).add ((hd.mul d2).const_mul (1 - B.ν))
  have hneg : B.ν * -1 + (1 - B.ν) * (0 * (B.S K.qi - B.θH * K.qi - e) + G e * -1) < 0 := by
    rw [hG.high e le_rfl]; linarith
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd1).mono_left
    (nhdsWithin_mono (s := Set.Iio e) _ fun y hy => ne_of_lt hy)
  obtain ⟨x, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hneg)).and
    (Ioo_mem_nhdsLT (show -e < e by linarith))).exists
  rw [slope_def_field] at h3
  have h5 := hM.2 x K.qi h4.1.le h4.2.le hM.1.2
  rw [hU] at h5
  exact absurd h3 (not_lt.2 (div_nonneg_of_nonpos (by linarith) (by linarith [h4.2])))

/-- **"A strictly positive rent"** (Laffont-Martimort, p. 123), with sufficient conditions: if
`G(0) ≤ 1/2` and `4 e < virtualSB B`, the inefficient type's rent is positive at every optimal
contract. -/
theorem claim_3_positive_rent (hG : Noise G e) (hs : SmallNoise B e) (h0 : G 0 ≤ 1 / 2)
    (h4 : 4 * e < virtualSB B) {K : RentContract ℝ}
    (hK : IsBest (RandomFeasible B) (randomPayoff B G) K) : 0 < K.Ui := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have he := hG.pos
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, -, a4, -, a6⟩ := randomMax_facts hG hs hM
  by_contra hc
  rw [not_lt] at hc
  have hv := hM.2 e B.qSB (by linarith) le_rfl B.qSB_nonneg
  rw [reduced_at_e hG] at hv
  have hp : 0 ≤ B.S K.qi - B.θH * K.qi - K.Ui := by
    refine (mul_nonneg_iff_of_pos_left hn).1 (le_trans ?_ a6)
    have := mul_pos hν he
    linarith
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((hG.mono hc).trans h0) hp) hn.le
  have h2 := virtual_le (B := B) a2.le
  have h3 := mul_nonneg hν.le (mul_nonneg B.Δθ_pos.le a2.le)
  have h5 := mul_lt_mul_of_pos_left a4 hν
  have h6 := mul_lt_mul_of_pos_left a4 hn
  unfold randomReduced at hv
  linarith

/-- The distribution function that is linear between `a` and `b`. -/
noncomputable def rampCdf (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

theorem rampCdf_high {a b x : ℝ} (h2 : a < b) (hx : b ≤ x) : rampCdf a b x = 1 := by
  unfold rampCdf
  rw [min_eq_left ((one_le_div (sub_pos.2 h2)).2 (by linarith)), max_eq_right zero_le_one]

theorem rampCdf_noise {a b e : ℝ} (h1 : -e ≤ a) (h2 : a < b) (h3 : b ≤
  e) : Noise (rampCdf a b) e := by
  have hd : 0 < b - a := sub_pos.2 h2
  refine ⟨by linarith, fun x y hxy => ?_, by unfold rampCdf; fun_prop, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact max_le_max_left _ (min_le_min_left _
      ((div_le_div_iff_of_pos_right hd).2 (sub_le_sub_right hxy a)))
  · exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  · exact rampCdf_high h2 (h3.trans hx)

theorem rampCdf_mid {a b x : ℝ} (h1 : a < x) (h2 : x < b) : rampCdf a b x = (x - a) / (b - a) := by
  have hd : 0 < b - a := by linarith
  unfold rampCdf
  rw [min_eq_right ((div_le_one hd).2 (by linarith)),
    max_eq_right (div_nonneg (by linarith) hd.le)]

/-- The example used below: `S(q) = 2√q`, costs 1 and 2, `ν = 1/2`, `e = 1/100`. -/
theorem random_example : let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    B.qSB = 1 / 9 ∧ virtualSB B = 1 / 6 ∧ SmallNoise B (1 / 100) := by
  intro B
  have hD : B.Δθ = 1 := by norm_num [B, BasicModel.sqrtModel, BasicModel.Δθ]
  have hS : ∀ q, B.S q = 2 * √q := fun _ => rfl
  have hH : B.θH = 2 := rfl
  have hν : B.ν = 1 / 2 := rfl
  have hq : B.qSB = 1 / 9 := by
    refine conc_eq_of_foc B.surplus.concaveFn (by norm_num) ?_
    change 1 / √(1 / 9) = B.cV
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold BasicModel.cV; rw [hD, hH, hν]; norm_num
  have hqH : B.qH = 1 / 4 := by
    refine conc_eq_of_foc B.surplus.concaveFn (by norm_num) ?_
    change 1 / √(1 / 4) = 2
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hV : virtualSB B = 1 / 6 := by
    unfold virtualSB
    rw [hq, hS, hH, hν, hD, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hq, hV, ?_, ?_⟩
  · rw [hD, hqH]; norm_num
  · rw [hV, hD, hS, hH, hν]
    have : √(2 * (1 / 100) / 1) ≤ 3 / 20 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    norm_num at this ⊢
    linarith

/-- **Proposition 3.3 as printed is false** (Laffont-Martimort, p. 123). With `S(q) = 2√q`, costs 1
and 2, `ν = 1/2` and a reservation utility uniform on `[-1/100, 1/100]` (density 50), an optimal
contract exists, and at every optimal contract the inefficient type participates with probability
one although `S(q̄SB) - θ̄ q̄SB = 4/9` exceeds `e + 1/((1 - ν) g) = 1/20`; the left-hand side of
(3.74) is `4/9`, its right-hand side `1/20`. -/
theorem proposition_3_3_printed_false : ∃ (B : BasicModel) (G : ℝ → ℝ), Noise G (1 / 100) ∧
    SmallNoise B (1 / 100) ∧ (∀ x, -(1 / 100) < x → x < 1 / 100 → HasDerivAt G 50 x) ∧
    (∃ K, IsBest (RandomFeasible B) (randomPayoff B G) K) ∧
    ∀ K, IsBest (RandomFeasible B) (randomPayoff B G) K → G K.Ui = 1 ∧
      B.S K.qi - B.θH * K.qi = 4 / 9 ∧
      K.Ui + (B.ν + (1 - B.ν) * G K.Ui) / ((1 - B.ν) * 50) = 1 / 20 := by
  let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hq, hV, hs⟩ := random_example
  have hG : Noise (rampCdf (-(1 / 100)) (1 / 100)) (1 / 100) :=
    rampCdf_noise le_rfl (by norm_num) le_rfl
  refine ⟨B, _, hG, hs, fun x h1 h2 => ?_, proposition_3_3_exists hG hs, fun K hK => ?_⟩
  · have : HasDerivAt (fun x : ℝ => (x - -(1 / 100)) / (1 / 100 - -(1 / 100))) 50 x :=
      (((hasDerivAt_id' x).sub_const _).div_const _).congr_deriv (by norm_num)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy using rampCdf_mid hy.1 hy.2
  · obtain ⟨c1, c2, c3⟩ := claim_3_uniform_corner hG
      (fun x h1 h2 => by rw [rampCdf_mid h1 h2]; norm_num) hs (by rw [hV]; norm_num) hK
    refine ⟨c2, ?_, ?_⟩
    · rw [c3, hq]
      change 2 * √(1 / 9) - 2 * (1 / 9) = 4 / 9
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    · rw [c2, c1]
      change 1 / 100 + (1 / 2 + (1 - 1 / 2) * 1) / ((1 - 1 / 2) * 50) = (1 / 20 : ℝ)
      norm_num

/-- **"`U_i` is strictly positive when `S(q̄) - θ̄ q̄ > 0`" is false** (Laffont-Martimort, p. 123).
In the same model let the reservation utility be uniform on `[-1/100, -1/200]`, a subset of the
allowed interval. At every optimal contract the surplus is positive and the rent `U_i` is negative.
-/
theorem claim_3_positive_rent_printed_false : ∃ (B : BasicModel) (G : ℝ → ℝ), Noise G (1 / 100) ∧
    SmallNoise B (1 / 100) ∧ (∃ K, IsBest (RandomFeasible B) (randomPayoff B G) K) ∧
    ∀ K, IsBest (RandomFeasible B) (randomPayoff B G) K →
      0 < B.S K.qi - B.θH * K.qi ∧ K.Ui < 0 := by
  let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hq, hV, hs⟩ := random_example
  have hG : Noise (rampCdf (-(1 / 100)) (-(1 / 200))) (1 / 100) :=
    rampCdf_noise le_rfl (by norm_num) (by norm_num)
  refine ⟨B, _, hG, hs, proposition_3_3_exists hG hs, fun K hK => ?_⟩
  obtain ⟨-, -, hM⟩ := (proposition_3_3_optimal_iff hG hs).1 hK
  obtain ⟨-, a2, -, a4, -, a6⟩ := randomMax_facts hG hs hM
  have hν : B.ν = 1 / 2 := rfl
  constructor
  · change virtualSB B - 1 / 100 + B.ν * (1 / 100) ≤ (1 - B.ν) * _ at a6
    change virtualSB B = _ at hV
    rw [hV, hν] at a6
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have one : ∀ x : ℝ, -(1 / 200) ≤ x → rampCdf (-(1 / 100)) (-(1 / 200)) x = 1 := fun x hx =>
      rampCdf_high (by norm_num) hx
    have h1 := hM.2 (-(1 / 200)) K.qi (by norm_num) (by norm_num) a2.le
    unfold randomReduced at h1
    rw [one _ le_rfl, one _ (by linarith)] at h1
    linarith

/-- Instance for the interior case: a distribution on `[-e, e]` with a density that is positive on
`(-e, e)` and vanishes at `e`. So Proposition 3.3 with (3.74) is not vacuous. -/
theorem claim_3_interior_instance (he : 0 < e) : ∃ G g : ℝ → ℝ, Noise G e ∧ HasDerivAt G 0 e ∧
    ∀ x, -e < x → x < e → 0 < g x ∧ HasDerivAt G (g x) x := by
  let p : ℝ → ℝ := fun x => (x + e) / (2 * e)
  let f : ℝ → ℝ := fun t => 3 * t ^ 2 - 2 * t ^ 3
  have hp : ∀ x, HasDerivAt p (1 / (2 * e)) x := fun x =>
    ((hasDerivAt_id' x).add_const e).div_const _
  have hf : ∀ t, HasDerivAt f (6 * t * (1 - t)) t := fun t => by
    have := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
    exact this.congr_deriv (by push_cast; ring)
  have hp1 : p e = 1 := by simp only [p]; field_simp; ring
  have hp0 : p (-e) = 0 := by simp only [p]; simp
  let G : ℝ → ℝ := fun x => f (max 0 (min 1 (p x)))
  have hmid : ∀ x, -e < x → x < e → G x = f (p x) := by
    intro x h1 h2
    have a1 : 0 ≤ p x := div_nonneg (by linarith) (by linarith)
    have a2 : p x ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    simp only [G]; rw [min_eq_right a2, max_eq_right a1]
  have hhigh : ∀ x, e ≤ x → G x = 1 := by
    intro x hx
    have : 1 ≤ p x := (one_le_div (by linarith)).2 (by linarith)
    simp only [G]; rw [min_eq_left this, max_eq_right zero_le_one]; simp only [f]; norm_num
  have hlow : ∀ x, x ≤ -e → G x = 0 := by
    intro x hx
    have : p x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp only [G]; rw [max_eq_left ((min_le_right _ _).trans this)]; simp only [f]; norm_num
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hf t).deriv]
    exact mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨G, fun x => 6 * p x * (1 - p x) * (1 / (2 * e)), ⟨he, fun x y hxy => ?_, ?_, hlow, hhigh⟩,
    ?_, fun x h1 h2 => ⟨?_, ?_⟩⟩
  · have a : p x ≤ p y := (div_le_div_iff_of_pos_right (by linarith)).2 (by linarith)
    exact hmono ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      (max_le_max_left _ (min_le_min_left _ a))
  · simp only [G, f, p]; fun_prop
  · have h1 : HasDerivWithinAt G 0 (Set.Iic e) e := by
      have h2 := (hf (p e)).comp e (hp e)
      rw [hp1] at h2
      have h3 : HasDerivAt (f ∘ p) 0 e := h2.congr_deriv (by ring)
      refine h3.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (show -e < e by linarith))] with x hx hx2
        rcases (show x ≤ e from hx).lt_or_eq with h | h
        · exact hmid x hx2 h
        · rw [h, hhigh e le_rfl, Function.comp_apply, hp1]; simp only [f]; norm_num
      · rw [hhigh e le_rfl, Function.comp_apply, hp1]; simp only [f]; norm_num
    have h4 : HasDerivWithinAt G 0 (Set.Ici e) e :=
      (hasDerivWithinAt_const e _ (1 : ℝ)).congr (fun x hx => hhigh x hx) (hhigh e le_rfl)
    have := h1.union h4
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have a1 : 0 < p x := div_pos (by linarith) (by linarith)
    have a2 : p x < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have a3 : 0 < 1 - p x := sub_pos.2 a2
    positivity
  · refine ((hf (p x)).comp x (hp x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy using hmid y hy.1 hy.2

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Ex ante contracting with limited liability: Propositions 3.4 and 3.5

Laffont and Martimort, Section 3.6 (pp. 124-127) and Appendix 3.3 (pp. 144-146). The agent accepts
the contract before he learns his type (3.80), and is protected by limited liability of extent `l`,
either on rents, (3.77), (3.78), or on transfers, (3.75), (3.76).

* `LiabilityRents`, `LiabilityTransfers`: feasible contracts, with both incentive constraints.
* `proposition_3_4_optimal_iff` and `proposition_3_4_first`, `_second`, `_third`: Proposition 3.4
  for every real `l`, as printed, with the ex ante rent `max(0, ν Δθ q̄L - l)`.
* `proposition_3_5_first`, `_second`, `_third`: Proposition 3.5, with the first threshold corrected,
  for every real `l`. In all regimes the ex ante participation constraint binds
  (`proposition_3_5_rent`).

Corrections. In Proposition 3.5 (and on p. 145) the first best is attained iff
`l ≥ -(ν θ + (1 - ν) θ̄) q̄*`, not iff `l ≥ -(ν θ q* + (1 - ν) θ̄ q̄*)`: the printed threshold
ignores that (3.76), (3.79) and (3.80) together require `l ≥ -(ν θ + (1 - ν) θ̄) q̄`; see
`proposition_3_5_printed_false`. In the first regimes the constraint (3.79) need not bind: the rents
are not unique there. On p. 144 the condition `q̄ ≥ q̄*` should be `q̄ ≤ q̄*`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-- The expected rent `ν U_e + (1 - ν) U_i`. -/
def expectedRent (B : BasicModel) (K : RentContract ℝ) : ℝ := B.ν * K.Ue + (1 - B.ν) * K.Ui

/-- The principal's payoff (2.19) in the basic model. -/
def liabilityPayoff (B : BasicModel) (K : RentContract ℝ) : ℝ :=
  B.ν * (B.S K.qe - B.θL * K.qe - K.Ue) + (1 - B.ν) * (B.S K.qi - B.θH * K.qi - K.Ui)

/-- Feasible contracts with limited liability on rents: nonnegative outputs, incentive constraints
((3.79) and that of the inefficient type), (3.80), (3.77) and (3.78). -/
def LiabilityRents (B : BasicModel) (l : ℝ) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (K.Ui + B.Δθ * K.qi ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe ≤ K.Ui) ∧
    0 ≤ expectedRent B K ∧ -l ≤ K.Ue ∧ -l ≤ K.Ui

/-- Feasible contracts with limited liability on transfers: as before, with (3.75) and (3.76), that
is, (3.140) and (3.141), in place of (3.77) and (3.78). -/
def LiabilityTransfers (B : BasicModel) (l : ℝ) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (K.Ui + B.Δθ * K.qi ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe ≤ K.Ui) ∧
    0 ≤ expectedRent B K ∧ -l ≤ K.Ue + B.θL * K.qe ∧ -l ≤ K.Ui + B.θH * K.qi

variable {B : BasicModel} {l : ℝ}

theorem liabilityPayoff_eq (K : RentContract ℝ) : liabilityPayoff B K =
    B.ν * (B.S K.qe - B.θL * K.qe) + (1 - B.ν) * (B.S K.qi - B.θH * K.qi) - expectedRent B K := by
  unfold liabilityPayoff expectedRent; ring

/-- The monotonicity condition `q̄ ≤ q`. -/
theorem ic_order {K : RentContract ℝ} (h1 : K.Ui + B.Δθ * K.qi ≤ K.Ue)
    (h2 : K.Ue - B.Δθ * K.qe ≤ K.Ui) : K.qi ≤ K.qe :=
  le_of_mul_le_mul_left (by linarith) B.Δθ_pos

/-- **Limited liability on rents, general form.** If `ys ≤ q̄*` is the strict maximiser of
`S(y) - θ̄ y - (ν/(1 - ν)) Δθ max(l/(ν Δθ), y)`, a contract is optimal iff the outputs are `q*`,
`ys`, the expected rent is `max(0, ν Δθ ys - l)`, and the contract is feasible. -/
theorem proposition_3_4_optimal_iff {ys : ℝ}
    (hy : StrictMax (kinkObj B.S B.θH (B.ν / (1 - B.ν) * B.Δθ) (l / (B.ν * B.Δθ))) ys)
    (hle : ys ≤ B.qH) {K : RentContract ℝ} :
    IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔ LiabilityRents B l K ∧ K.qe = B.qL ∧
      K.qi = ys ∧ expectedRent B K = max 0 (B.ν * B.Δθ * ys - l) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hνD := mul_pos hν hD
  have hyL : ys ≤ B.qL := hle.trans BasicModel.claim_2_firstBest_order.1
  have hkink : ∀ y, (1 - B.ν) * (B.S y - B.θH * y) - max 0 (B.ν * B.Δθ * y - l) =
      (1 - B.ν) * kinkObj B.S B.θH (B.ν / (1 - B.ν) * B.Δθ) (l / (B.ν * B.Δθ)) y + l := by
    intro y
    have e : B.ν * B.Δθ * max (l / (B.ν * B.Δθ)) y = l + max 0 (B.ν * B.Δθ * y - l) := by
      rw [mul_max_of_nonneg _ _ hνD.le, mul_div_cancel₀ _ hνD.ne', ← max_add_add_left]
      congr 1 <;> ring
    have e2 : max 0 (B.ν * B.Δθ * y - l) = B.ν * B.Δθ * max (l / (B.ν * B.Δθ)) y - l := by
      rw [e]; ring
    rw [e2]; unfold kinkObj; field_simp; ring
  have hrent : ∀ K, LiabilityRents B l K → max 0 (B.ν * B.Δθ * K.qi - l) ≤ expectedRent B K := by
    rintro K ⟨-, ⟨h1, -⟩, h2, -, h3⟩
    refine max_le h2 ?_
    have := mul_le_mul_of_nonneg_left h1 hν.le
    unfold expectedRent; linarith
  have bound : ∀ K, LiabilityRents B l K → liabilityPayoff B K ≤
        B.ν * (B.S B.qL - B.θL * B.qL) + ((1 - B.ν) * (B.S ys - B.θH * ys) -
          max 0 (B.ν * B.Δθ * ys - l)) ∧
      (B.ν * (B.S B.qL - B.θL * B.qL) + ((1 - B.ν) * (B.S ys - B.θH * ys) -
          max 0 (B.ν * B.Δθ * ys - l)) ≤ liabilityPayoff B K →
        K.qe = B.qL ∧ K.qi = ys ∧ expectedRent B K = max 0 (B.ν * B.Δθ * ys - l)) := by
    intro K hK
    have h1 := hrent K hK
    have h2 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
    have h3 := mul_le_mul_of_nonneg_left (hy.le hK.1.2) hn.le
    have h4 := hkink K.qi
    have h5 := hkink ys
    simp only at h2
    rw [liabilityPayoff_eq]
    refine ⟨by linarith, fun he => ?_⟩
    have c1 : K.qe = B.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec hK.1.1 hne) hν
      linarith
    have c2 : K.qi = ys := hy.eq hK.1.2 (le_of_mul_le_mul_left (by linarith) hn)
    rw [c2] at h1 h4
    exact ⟨c1, c2, le_antisymm (by rw [c1, c2] at he; linarith) h1⟩
  -- a feasible contract that attains the bound
  set E := max 0 (B.ν * B.Δθ * ys - l) with hE
  have hE0 : 0 ≤ E := le_max_left _ _
  have hE1 : B.ν * B.Δθ * ys - l ≤ E := le_max_right _ _
  have m0 := mul_nonneg hD.le hy.1
  have m1 := mul_le_mul_of_nonneg_left hyL hD.le
  have hc : LiabilityRents B l ⟨E + (1 - B.ν) * (B.Δθ * ys), B.qL, E - B.ν * (B.Δθ * ys), ys⟩ := by
    refine ⟨⟨B.qL_nonneg, hy.1⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · unfold expectedRent; simp only; linarith
    · simp only; linarith
    · simp only; linarith
  have hv : liabilityPayoff B ⟨E + (1 - B.ν) * (B.Δθ * ys), B.qL, E - B.ν * (B.Δθ * ys), ys⟩ =
      B.ν * (B.S B.qL - B.θL * B.qL) + ((1 - B.ν) * (B.S ys - B.θH * ys) - E) := by
    unfold liabilityPayoff; ring
  constructor
  · intro h
    have := h.2 _ hc
    rw [hv] at this
    exact ⟨h.1, (bound K h.1).2 this⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
    rw [liabilityPayoff_eq, h2, h3, h4]; ring

/-- **Proposition 3.4, first item** (Laffont-Martimort, p. 125): `l ≥ ν Δθ q̄*`. The first best is
attained: a contract is optimal iff it is feasible with first-best outputs and zero expected rent.
The contract with the rents of Section 2.12.1, `(1 - ν) Δθ q̄*` and `-ν Δθ q̄*`, is optimal. -/
theorem proposition_3_4_first (h : B.ν * B.Δθ * B.qH ≤ l) :
    (∀ K, IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔ LiabilityRents B l K ∧ K.qe = B.qL ∧
      K.qi = B.qH ∧ expectedRent B K = 0) ∧
    IsBest (LiabilityRents B l) (liabilityPayoff B)
      ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ := by
  have hνD := mul_pos B.ν_pos B.Δθ_pos
  have hk := (mul_pos B.odds_pos B.Δθ_pos).le
  have hy := kink_high B.surplus.concaveFn hk B.qH_spec ((le_div_iff₀' hνD).2 h)
  have key : ∀ K, IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔ LiabilityRents B l K ∧
      K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0 := fun K => by
    rw [proposition_3_4_optimal_iff hy le_rfl, max_eq_left (by linarith)]
  refine ⟨key, (key _).2 ⟨⟨⟨B.qL_nonneg, B.qH_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩⟩
  · simp only; linarith
  · simp only
    linarith [mul_le_mul_of_nonneg_left (BasicModel.claim_2_firstBest_order (M := B)).1 B.Δθ_pos.le]
  · unfold expectedRent; simp only; linarith
  · have := mul_nonneg B.Δθ_pos.le B.qH_nonneg
    simp only; linarith
  · simp only; linarith
  · unfold expectedRent; simp only; ring

/-- **Proposition 3.4, second item, with (3.81)** (Laffont-Martimort, p. 125):
`ν Δθ q̄SB ≤ l ≤ ν Δθ q̄*`. The optimal contract is unique; `l = ν Δθ q̄L`, and (3.79), (3.80),
(3.78) bind. -/
theorem proposition_3_4_second (h1 : B.ν * B.Δθ * B.qSB ≤ l) (h2 : l ≤ B.ν * B.Δθ * B.qH)
    {K : RentContract ℝ} : IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔
      K.qe = B.qL ∧ l = B.ν * B.Δθ * K.qi ∧ K.Ui = -l ∧ K.Ue = K.Ui + B.Δθ * K.qi := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hνD := mul_pos hν hD
  have hk := (mul_pos B.odds_pos hD).le
  have t1 := (le_div_iff₀' hνD).2 h1
  have t2 := (div_le_iff₀' hνD).2 h2
  have hy := kink_mid B.surplus.concaveFn (T := l / (B.ν * B.Δθ)) hk B.qSB_spec t1 fun x h0 hx =>
    conc_deriv_gt B.surplus.concaveFn B.qH_spec h0 (hx.trans_le t2)
  have e : B.ν * B.Δθ * (l / (B.ν * B.Δθ)) = l := mul_div_cancel₀ _ hνD.ne'
  rw [proposition_3_4_optimal_iff hy t2, e, sub_self, max_self]
  constructor
  · rintro ⟨⟨-, ⟨a1, -⟩, -, -, a2⟩, b1, b2, b3⟩
    have b4 : l = B.ν * B.Δθ * K.qi := by rw [b2, e]
    have c1 := mul_le_mul_of_nonneg_left a1 hν.le
    unfold expectedRent at b3
    have c2 : K.Ui = -l := by linarith
    refine ⟨b1, b4, c2, ?_⟩
    have : B.ν * K.Ue = B.ν * (K.Ui + B.Δθ * K.qi) := by linarith
    exact mul_left_cancel₀ hν.ne' this
  · rintro ⟨b1, b2, b3, b4⟩
    have b5 : K.qi = l / (B.ν * B.Δθ) := by rw [eq_div_iff hνD.ne']; linarith
    have b6 : 0 ≤ K.qi := by rw [b5]; exact hy.1
    have b7 : K.qi ≤ K.qe := by
      rw [b5, b1]; exact t2.trans BasicModel.claim_2_firstBest_order.1
    have b8 := mul_nonneg hD.le b6
    have b9 := mul_le_mul_of_nonneg_left b7 hD.le
    have b10 : expectedRent B K = 0 := by
      unfold expectedRent; rw [b4, b3]; linarith
    exact ⟨⟨⟨b6.trans b7, b6⟩, ⟨b4.ge, by linarith⟩, b10.ge, by linarith, by linarith⟩, b1, b5, b10⟩

/-- **Proposition 3.4, third item** (Laffont-Martimort, pp. 125-126): `l < ν Δθ q̄SB`. The optimal
contract is unique, with the second-best output of the case of ex post participation constraints;
(3.79) and (3.78) bind and the agent's ex ante rent is `-l + ν Δθ q̄SB > 0`. -/
theorem proposition_3_4_third (h : l < B.ν * B.Δθ * B.qSB) {K : RentContract ℝ} :
    (IsBest (LiabilityRents B l) (liabilityPayoff B) K ↔
      K.qe = B.qL ∧ K.qi = B.qSB ∧ K.Ui = -l ∧ K.Ue = -l + B.Δθ * B.qSB) ∧
    (IsBest (LiabilityRents B l) (liabilityPayoff B) K →
      expectedRent B K = -l + B.ν * B.Δθ * B.qSB ∧ 0 < expectedRent B K) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hνD := mul_pos hν hD
  have hk := (mul_pos B.odds_pos hD).le
  have t1 := (div_le_iff₀' hνD).2 h.le
  have hy := kink_low B.surplus.concaveFn hk B.qSB_spec t1
  have hSB : B.qSB ≤ B.qH := conc_anti B.surplus.concaveFn B.θH_lt_cV.le B.qH_spec B.qSB_spec
  have hr : max 0 (B.ν * B.Δθ * B.qSB - l) = B.ν * B.Δθ * B.qSB - l :=
    max_eq_right (by linarith)
  have main := proposition_3_4_optimal_iff hy hSB (K := K)
  rw [hr] at main
  refine ⟨?_, fun hK => ?_⟩
  · rw [main]
    constructor
    · rintro ⟨⟨-, ⟨a1, -⟩, -, -, a2⟩, b1, b2, b3⟩
      rw [b2] at a1
      have c1 := mul_le_mul_of_nonneg_left a1 hν.le
      unfold expectedRent at b3
      have c2 : K.Ui = -l := by linarith
      refine ⟨b1, b2, c2, ?_⟩
      have : B.ν * K.Ue = B.ν * (-l + B.Δθ * B.qSB) := by rw [c2] at b3; linarith
      exact mul_left_cancel₀ hν.ne' this
    · rintro ⟨b1, b2, b3, b4⟩
      have b8 := mul_nonneg hD.le B.qSB_nonneg
      have b9 := mul_le_mul_of_nonneg_left
        (hSB.trans (BasicModel.claim_2_firstBest_order (M := B)).1) hD.le
      have b10 : expectedRent B K = B.ν * B.Δθ * B.qSB - l := by
        unfold expectedRent; rw [b4, b3]; ring
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, b1, b2, b10⟩
      · rw [b1]; exact B.qL_nonneg
      · rw [b2]; exact B.qSB_nonneg
      · rw [b2, b3, b4]
      · rw [b1, b3, b4]; linarith
      · rw [b10]; linarith
      · rw [b4]; linarith
      · rw [b3]
  · have := (main.1 hK).2.2.2
    exact ⟨by rw [this]; ring, by rw [this]; linarith⟩

/-- The expected marginal cost `ν θ + (1 - ν) θ̄`. -/
def meanCost (B : BasicModel) : ℝ := B.ν * B.θL + (1 - B.ν) * B.θH

theorem meanCost_pos : 0 < meanCost B :=
  add_pos (mul_pos B.ν_pos B.θL_pos) (mul_pos B.one_sub_ν_pos B.θH_pos)

/-- **(3.79), (3.80), (3.84)** (Laffont-Martimort, pp. 124-126): the expected rent under limited
liability on transfers is at least `max(0, -l - (ν θ + (1 - ν) θ̄) q̄)`. -/
theorem equation_3_84 {K : RentContract ℝ} (h : LiabilityTransfers B l K) :
    0 ≤ expectedRent B K ∧ -l - meanCost B * K.qi ≤ expectedRent B K := by
  obtain ⟨-, ⟨h1, -⟩, h2, -, h3⟩ := h
  refine ⟨h2, ?_⟩
  have := mul_le_mul_of_nonneg_left h1 B.ν_pos.le
  unfold BasicModel.Δθ at this
  unfold expectedRent meanCost; linarith

/-- `S(q) - θ q` strictly decreases above the efficient output. -/
theorem value_strictAnti {c b : ℝ} (hb : OutputMax (fun x => B.S x - c * x) b) {x y : ℝ}
    (hx : b ≤ x) (hxy : x < y) : B.S y - c * y < B.S x - c * x := by
  have hc := (B.surplus.concaveFn.sub_linear c).strictConcaveOn
  by_contra hcon
  rw [not_lt] at hcon
  have hb0 : 0 ≤ b := hb.1
  rcases hx.lt_or_eq with h | rfl
  · have h3 := conc_strict B.surplus.concaveFn hb (hb0.trans (hx.trans hxy.le)) (h.trans hxy).ne'
    have hyb : 0 < y - b := by linarith
    have v1 : 0 < (y - x) / (y - b) := div_pos (by linarith) hyb
    have v2 : 0 < (x - b) / (y - b) := div_pos (by linarith) hyb
    have hs := hc.2 hb0 (hb0.trans (hx.trans hxy.le)) (h.trans hxy).ne v1 v2
      (by field_simp; ring)
    have e : ((y - x) / (y - b)) • b + ((x - b) / (y - b)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at hs
    simp only [smul_eq_mul] at hs
    have w3 : (x - b) / (y - b) = 1 - (y - x) / (y - b) := by field_simp; ring
    rw [w3] at hs
    nlinarith [mul_pos v1 (sub_pos.2 h3)]
  · exact absurd (conc_strict B.surplus.concaveFn hb (hb0.trans hxy.le) hxy.ne') (not_lt.2 hcon)

/-- **Proposition 3.5, first item, with the corrected threshold** (Laffont-Martimort, p. 126):
`l ≥ -(ν θ + (1 - ν) θ̄) q̄*`. The first best is attained: a contract is optimal iff it is feasible
with first-best outputs and zero expected rent, and such a contract exists. -/
theorem proposition_3_5_first (h : -(meanCost B * B.qH) ≤ l) :
    (∀ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ LiabilityTransfers B l K ∧
      K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0) ∧
    IsBest (LiabilityTransfers B l) (liabilityPayoff B)
      ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hHL := (BasicModel.claim_2_firstBest_order (M := B)).1
  have hc : LiabilityTransfers B l
      ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ := by
    have a1 := mul_le_mul_of_nonneg_left hHL hD.le
    have a2 := mul_le_mul_of_nonneg_left hHL B.θL_pos.le
    unfold meanCost at h
    refine ⟨⟨B.qL_nonneg, B.qH_nonneg⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · unfold expectedRent; simp only; linarith
    · simp only; unfold BasicModel.Δθ; linarith
    · simp only; unfold BasicModel.Δθ; linarith
  have hr : expectedRent B ⟨(1 - B.ν) * (B.Δθ * B.qH), B.qL, -(B.ν * (B.Δθ * B.qH)), B.qH⟩ = 0 := by
    unfold expectedRent; ring
  have bound : ∀ K, LiabilityTransfers B l K → liabilityPayoff B K ≤
      B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S B.qH - B.θH * B.qH) ∧
      (B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S B.qH - B.θH * B.qH) ≤
        liabilityPayoff B K → K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0) := by
    intro K hK
    have h1 := hK.2.2.1
    have h2 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
    have h3 := mul_le_mul_of_nonneg_left (B.qH_spec.2 K.qi hK.1.2) hn.le
    simp only at h2 h3
    rw [liabilityPayoff_eq]
    refine ⟨by linarith, fun he => ⟨?_, ?_, by linarith⟩⟩
    · by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec hK.1.1 hne) hν
      linarith
    · by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec hK.1.2 hne) hn
      linarith
  have key : ∀ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔
      LiabilityTransfers B l K ∧ K.qe = B.qL ∧ K.qi = B.qH ∧ expectedRent B K = 0 := by
    intro K
    constructor
    · intro hK
      have := hK.2 _ hc
      rw [liabilityPayoff_eq, hr, sub_zero] at this
      exact ⟨hK.1, (bound K hK.1).2 this⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
      rw [liabilityPayoff_eq, h2, h3, h4, sub_zero]
  exact ⟨key, (key _).2 ⟨hc, rfl, rfl, hr⟩⟩

/-- **Proposition 3.5, second item, with (3.82)** (Laffont-Martimort, p. 126), for the corrected
range `-(ν θ + (1 - ν) θ̄) q* ≤ l ≤ -(ν θ + (1 - ν) θ̄) q̄*`. The optimal contract is unique:
`q = q*`, `l = -(ν θ + (1 - ν) θ̄) q̄L`, and (3.79), (3.80), (3.76) bind. The output `q̄L` lies
between `q̄*` and `q*`: it is distorted upwards. -/
theorem proposition_3_5_second (h1 : -(meanCost B * B.qL) ≤ l) (h2 : l ≤ -(meanCost B * B.qH))
    {K : RentContract ℝ} :
    (IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K.qe = B.qL ∧
      l = -(meanCost B * K.qi) ∧ K.Ui + B.θH * K.qi = -l ∧ K.Ue = K.Ui + B.Δθ * K.qi) ∧
    (l = -(meanCost B * K.qi) → B.qH ≤ K.qi ∧ K.qi ≤ B.qL ∧
      (l < -(meanCost B * B.qH) → B.qH < K.qi) ∧ (-(meanCost B * B.qL) < l → K.qi < B.qL)) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hm := meanCost_pos (B := B)
  set p := -l / meanCost B with hp
  have ep : meanCost B * p = -l := mul_div_cancel₀ _ hm.ne'
  have p1 : B.qH ≤ p := (le_div_iff₀' hm).2 (by linarith)
  have p2 : p ≤ B.qL := (div_le_iff₀' hm).2 (by linarith)
  have p0 : 0 ≤ p := B.qH_nonneg.trans p1
  have hmdef : meanCost B = B.ν * B.θL + (1 - B.ν) * B.θH := rfl
  let K₀ : RentContract ℝ := ⟨-l - B.θH * p + B.Δθ * p, B.qL, -l - B.θH * p, p⟩
  have hr : expectedRent B K₀ = 0 := by
    unfold expectedRent; simp only [K₀]; unfold BasicModel.Δθ
    rw [hmdef] at ep; linarith
  have hc : LiabilityTransfers B l K₀ := by
    have a1 := mul_le_mul_of_nonneg_left p2 hD.le
    have a2 := mul_le_mul_of_nonneg_left p2 B.θL_pos.le
    refine ⟨⟨B.qL_nonneg, p0⟩, ⟨le_rfl, ?_⟩, hr.ge, ?_, ?_⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; unfold BasicModel.Δθ; linarith
    · simp only [K₀]; linarith
  have bound : ∀ K, LiabilityTransfers B l K → liabilityPayoff B K ≤
      B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S p - B.θH * p) ∧
      (B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S p - B.θH * p) ≤ liabilityPayoff B K →
        K = K₀) := by
    intro K hK
    obtain ⟨r1, r2⟩ := equation_3_84 hK
    have q1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
    simp only at q1
    have low : K.qi ≠ p →
        (1 - B.ν) * (B.S K.qi - B.θH * K.qi) - expectedRent B K <
          (1 - B.ν) * (B.S p - B.θH * p) := by
      intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have a1 := mul_lt_mul_of_pos_left (B.surplus.strictMonoOn hK.1.2 p0 hlt) hn
        have a2 := mul_lt_mul_of_pos_left hlt (mul_pos hν B.θL_pos)
        rw [hmdef] at r2 ep
        linarith
      · have := mul_lt_mul_of_pos_left (value_strictAnti B.qH_spec p1 hgt) hn
        linarith
    rw [liabilityPayoff_eq]
    refine ⟨?_, fun he => ?_⟩
    · rcases eq_or_ne K.qi p with h | h
      · rw [h]; linarith
      · linarith [low h]
    · have c2 : K.qi = p := by
        by_contra h
        linarith [low h]
      have c1 : K.qe = B.qL := by
        by_contra hne
        have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec hK.1.1 hne) hν
        rw [c2] at he
        linarith
      rw [c1, c2] at he
      have c3 : expectedRent B K = 0 := by linarith
      obtain ⟨-, ⟨d1, -⟩, -, -, d2⟩ := hK
      rw [c2] at d1 d2
      have d3 := mul_le_mul_of_nonneg_left d1 hν.le
      unfold expectedRent at c3
      unfold expectedRent at hr
      simp only [K₀] at hr
      have d4 : K.Ui = -l - B.θH * p := by linarith
      have d5 : B.ν * K.Ue = B.ν * (-l - B.θH * p + B.Δθ * p) := by rw [d4] at c3; linarith
      have d6 := mul_left_cancel₀ hν.ne' d5
      obtain ⟨a, b, c, d⟩ := K
      simp only at c1 c2 d4 d6
      simp only [K₀, c1, c2, d4, d6]
  have hv : liabilityPayoff B K₀ =
      B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S p - B.θH * p) := by
    rw [liabilityPayoff_eq, hr, sub_zero]
  have hchar : IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K = K₀ := by
    constructor
    · intro hK
      have := hK.2 _ hc
      rw [hv] at this
      exact (bound K hK.1).2 this
    · rintro rfl
      exact ⟨hc, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩
  constructor
  · rw [hchar]
    constructor
    · rintro rfl
      exact ⟨rfl, by change l = -(meanCost B * p); rw [ep]; ring, by simp only [K₀]; ring, rfl⟩
    · rintro ⟨a1, a2, a3, a4⟩
      have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
      obtain ⟨a, b, c, d⟩ := K
      simp only at a1 a3 a4 a5
      subst a5
      simp only [K₀, RentContract.mk.injEq, and_true]
      exact ⟨by linarith, a1, by linarith⟩
  · intro h
    have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
    rw [a5]
    exact ⟨p1, p2, fun h => (lt_div_iff₀' hm).2 (by linarith),
      fun h => (div_lt_iff₀' hm).2 (by linarith)⟩

/-- **Proposition 3.5, third item, with (3.83)** (Laffont-Martimort, p. 126):
`l < -(ν θ + (1 - ν) θ̄) q*`. The optimal contract is unique: both types produce `qL` with
`l = -(ν θ + (1 - ν) θ̄) qL` and receive the transfer `-l`; (3.75), (3.76), (3.79), (3.80) bind, and
`qL` exceeds both first-best outputs. Because `S' > 0` there is no further regime with a positive
rent. -/
theorem proposition_3_5_third (h : l < -(meanCost B * B.qL)) {K : RentContract ℝ} :
    (IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K.qe = K.qi ∧
      l = -(meanCost B * K.qi) ∧ K.Ue + B.θL * K.qe = -l ∧ K.Ui + B.θH * K.qi = -l) ∧
    (l = -(meanCost B * K.qi) → B.qL < K.qi) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hm := meanCost_pos (B := B)
  set p := -l / meanCost B with hp
  have ep : meanCost B * p = -l := mul_div_cancel₀ _ hm.ne'
  have p2 : B.qL < p := (lt_div_iff₀' hm).2 (by linarith)
  have hHL := (BasicModel.claim_2_firstBest_order (M := B)).1
  have p0 : 0 ≤ p := B.qL_nonneg.trans p2.le
  have hmdef : meanCost B = B.ν * B.θL + (1 - B.ν) * B.θH := rfl
  let K₀ : RentContract ℝ := ⟨-l - B.θL * p, p, -l - B.θH * p, p⟩
  have hr : expectedRent B K₀ = 0 := by
    unfold expectedRent; simp only [K₀]
    rw [hmdef] at ep; linarith
  have hc : LiabilityTransfers B l K₀ := by
    refine ⟨⟨p0, p0⟩, ⟨?_, ?_⟩, hr.ge, ?_, ?_⟩
    · simp only [K₀]; unfold BasicModel.Δθ; linarith
    · simp only [K₀]; unfold BasicModel.Δθ; linarith
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith
  have hv : liabilityPayoff B K₀ = B.S p + l := by
    rw [liabilityPayoff_eq, hr, sub_zero]
    simp only [K₀]
    rw [hmdef] at ep; linarith
  have bound : ∀ K, LiabilityTransfers B l K → liabilityPayoff B K ≤ B.S p + l ∧
      (B.S p + l ≤ liabilityPayoff B K → K = K₀) := by
    intro K hK
    obtain ⟨r1, r2⟩ := equation_3_84 hK
    have hord := ic_order hK.2.1.1 hK.2.1.2
    have hpe : B.S p + l =
        B.ν * (B.S p - B.θL * p) + (1 - B.ν) * (B.S p - B.θH * p) := by
      rw [hmdef] at ep; linarith
    rw [liabilityPayoff_eq]
    rcases lt_or_ge K.qi p with hlt | hge
    · have hstrict : B.ν * (B.S K.qe - B.θL * K.qe) + (1 - B.ν) * (B.S K.qi - B.θH * K.qi) -
          expectedRent B K < B.S p + l := by
        rw [hmdef] at r2
        rcases le_total B.qL K.qi with h1 | h1
        · have a1 : B.S K.qe - B.θL * K.qe ≤ B.S K.qi - B.θL * K.qi := by
            rcases hord.lt_or_eq with h2 | h2
            · exact (value_strictAnti B.qL_spec h1 h2).le
            · rw [h2]
          have a2 := mul_le_mul_of_nonneg_left a1 hν.le
          have a3 := B.surplus.strictMonoOn hK.1.2 p0 hlt
          linarith
        · have a1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe hK.1.1) hν.le
          simp only at a1
          have a2 := mul_lt_mul_of_pos_left (B.surplus.strictMonoOn B.qL_nonneg p0 p2) hν
          have a3 := mul_lt_mul_of_pos_left (B.surplus.strictMonoOn hK.1.2 p0 hlt) hn
          have a4 := mul_le_mul_of_nonneg_left h1 (mul_pos hν B.θL_pos).le
          linarith
      exact ⟨hstrict.le, fun he => absurd he (not_le.2 hstrict)⟩
    · have b1 : p ≤ K.qe := hge.trans hord
      have a1 : K.qe ≠ p → B.S K.qe - B.θL * K.qe < B.S p - B.θL * p := fun hne =>
        value_strictAnti B.qL_spec p2.le (lt_of_le_of_ne b1 (Ne.symm hne))
      have a2 : K.qi ≠ p → B.S K.qi - B.θH * K.qi < B.S p - B.θH * p := fun hne =>
        value_strictAnti B.qH_spec (hHL.trans p2.le) (lt_of_le_of_ne hge (Ne.symm hne))
      have a3 : B.S K.qe - B.θL * K.qe ≤ B.S p - B.θL * p := by
        rcases eq_or_ne K.qe p with h | h
        · rw [h]
        · exact (a1 h).le
      have a4 : B.S K.qi - B.θH * K.qi ≤ B.S p - B.θH * p := by
        rcases eq_or_ne K.qi p with h | h
        · rw [h]
        · exact (a2 h).le
      have a5 := mul_le_mul_of_nonneg_left a3 hν.le
      have a6 := mul_le_mul_of_nonneg_left a4 hn.le
      rw [hpe]
      refine ⟨by linarith, fun he => ?_⟩
      have c1 : K.qe = p := by
        by_contra hne
        linarith [mul_lt_mul_of_pos_left (a1 hne) hν]
      have c2 : K.qi = p := by
        by_contra hne
        linarith [mul_lt_mul_of_pos_left (a2 hne) hn]
      rw [c1, c2] at he
      have c3 : expectedRent B K = 0 := by linarith
      obtain ⟨-, -, -, d1, d2⟩ := hK
      rw [c1] at d1
      rw [c2] at d2
      have d3 := mul_le_mul_of_nonneg_left d1 hν.le
      have d4 := mul_le_mul_of_nonneg_left d2 hn.le
      unfold expectedRent at c3
      rw [hmdef] at ep
      have d5 : B.ν * K.Ue = B.ν * (-l - B.θL * p) := by linarith
      have d6 : (1 - B.ν) * K.Ui = (1 - B.ν) * (-l - B.θH * p) := by linarith
      have d7 := mul_left_cancel₀ hν.ne' d5
      have d8 := mul_left_cancel₀ hn.ne' d6
      obtain ⟨a, b, c, d⟩ := K
      simp only at c1 c2 d7 d8
      simp only [K₀, c1, c2, d7, d8]
  have hchar : IsBest (LiabilityTransfers B l) (liabilityPayoff B) K ↔ K = K₀ := by
    constructor
    · intro hK
      have := hK.2 _ hc
      rw [hv] at this
      exact (bound K hK.1).2 this
    · rintro rfl
      exact ⟨hc, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩
  constructor
  · rw [hchar]
    constructor
    · rintro rfl
      exact ⟨rfl, by change l = -(meanCost B * p); rw [ep]; ring, by simp only [K₀]; ring,
        by simp only [K₀]; ring⟩
    · rintro ⟨a1, a2, a3, a4⟩
      have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
      obtain ⟨a, b, c, d⟩ := K
      simp only at a1 a3 a4 a5
      subst a1; subst a5
      simp only [K₀, RentContract.mk.injEq, and_true, true_and]
      exact ⟨by linarith, by linarith⟩
  · intro h
    have a5 : K.qi = p := by rw [hp, eq_div_iff hm.ne']; linarith
    rw [a5]; exact p2

/-- With limited liability on transfers the agent never gets an ex ante rent: (3.80) binds at every
optimal contract, for every `l`; and an optimal contract exists. -/
theorem proposition_3_5_rent : (∃ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K) ∧
    ∀ K, IsBest (LiabilityTransfers B l) (liabilityPayoff B) K → expectedRent B K = 0 := by
  have hm := meanCost_pos (B := B)
  have hmdef : meanCost B = B.ν * B.θL + (1 - B.ν) * B.θH := rfl
  have e1 : meanCost B * (-l / meanCost B) = -l := mul_div_cancel₀ _ hm.ne'
  rcases le_total (-(meanCost B * B.qH)) l with h | h
  · obtain ⟨h1, h2⟩ := proposition_3_5_first h
    exact ⟨⟨_, h2⟩, fun K hK => ((h1 K).1 hK).2.2.2⟩
  · rcases le_or_gt (-(meanCost B * B.qL)) l with h' | h'
    · refine ⟨⟨⟨-l - B.θH * (-l / meanCost B) + B.Δθ * (-l / meanCost B), B.qL,
        -l - B.θH * (-l / meanCost B), -l / meanCost B⟩, (proposition_3_5_second h' h).1.2
          ⟨rfl, by simp only; rw [e1]; ring, by simp only; ring, rfl⟩⟩, fun K hK => ?_⟩
      obtain ⟨-, a1, a2, a3⟩ := (proposition_3_5_second h' h).1.1 hK
      rw [hmdef] at a1
      unfold expectedRent
      rw [a3]; unfold BasicModel.Δθ
      linarith
    · refine ⟨⟨⟨-l - B.θL * (-l / meanCost B), -l / meanCost B, -l - B.θH * (-l / meanCost B),
        -l / meanCost B⟩, (proposition_3_5_third h').1.2
          ⟨rfl, by simp only; rw [e1]; ring, by simp only; ring, by simp only; ring⟩⟩,
        fun K hK => ?_⟩
      obtain ⟨a0, a1, a2, a3⟩ := (proposition_3_5_third h').1.1 hK
      rw [a0] at a2
      rw [hmdef] at a1
      have b1 : K.Ue = -l - B.θL * K.qi := by linarith
      have b2 : K.Ui = -l - B.θH * K.qi := by linarith
      unfold expectedRent
      rw [b1, b2]; linarith

/-- **Proposition 3.5 as printed is false** (Laffont-Martimort, p. 126). With `S(q) = 100 q/(1 +
q)`, costs 1 and 4 and `ν = 1/2` the first-best outputs are 9 and 4. For `l = -11` the printed
condition `l ≥ -(ν θ q* + (1 - ν) θ̄ q̄*) = -25/2` holds, but at every optimal contract the output
of the inefficient type is `22/5`, not 4. -/
theorem proposition_3_5_printed_false : ∃ B : BasicModel, B.qL = 9 ∧ B.qH = 4 ∧
    -(B.ν * B.θL * B.qL + (1 - B.ν) * B.θH * B.qH) ≤ -11 ∧
    (∃ K, IsBest (LiabilityTransfers B (-11)) (liabilityPayoff B) K) ∧
    ∀ K, IsBest (LiabilityTransfers B (-11)) (liabilityPayoff B) K → K.qi = 22 / 5 := by
  let B := BasicModel.satModel 1 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : B.qL = 9 := ((BasicModel.equation_2_4 (M := B) (by norm_num)).2
    (by norm_num [B, BasicModel.satModel])).symm
  have h2 : B.qH = 4 := ((BasicModel.equation_2_5 (M := B) (by norm_num)).2
    (by norm_num [B, BasicModel.satModel])).symm
  have hm : meanCost B = 5 / 2 := by norm_num [meanCost, B, BasicModel.satModel]
  refine ⟨B, h1, h2, ?_, proposition_3_5_rent.1, fun K hK => ?_⟩
  · rw [h1, h2]; norm_num [B, BasicModel.satModel]
  · have := ((proposition_3_5_second (B := B) (l := -11) (by rw [hm, h1]; norm_num)
      (by rw [hm, h2]; norm_num)).1.1 hK).2.1
    rw [hm] at this
    linarith

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Audit mechanisms: Proposition 3.6

Laffont and Martimort, Sections 3.7.1 and 3.7.2 (pp. 127-131). The principal observes the true type
with probability `p` at the cost `c(p)` and punishes a detected lie.

* `AuditCost c c'`: `c(0) = 0`, `c' > 0`, `c'` strictly increasing, `c'(0) = 0`, `c'(1) = +∞`.
* `claim_3_audit_revelation`: the Revelation Principle for mechanisms with audit.
* `AuditFeasible P`: (3.85), (3.86), (3.91), (3.92) and the bounds on punishments, either
  (3.87)-(3.88) (`Punishments.exogenous`) or (3.89)-(3.90) (`Punishments.endogenous`).
* `audit_exogenous`, `proposition_3_6_exogenous`: exogenous punishments when
  (3.91) is slack or just binds, as printed. `proposition_3_6_exogenous_binding`: the other case,
  which the book only describes: a smaller distortion and a lower probability of audit.
* `proposition_3_6_endogenous_optimal_iff`, `proposition_3_6_endogenous`: endogenous punishments;
  the reduced problem is not jointly concave, so existence is proved by compactness and (3.95),
  (3.97) are necessary conditions.
* `claim_3_audit_commitment`: the remark on commitment (p. 131).

Optimality is among all mechanisms with nonnegative outputs and audit probabilities in `[0, 1]`; the
two constraints dropped in the book are kept. Punishments have no sign restriction: with endogenous
punishments (3.90) can force a negative `P̄`, because `t - θ̄ q < 0` at the optimum; since `p = 0`
this is immaterial. For endogenous punishments the statement needs a positive output of the
inefficient type, which holds if `q̄SB > 0`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open scoped Topology

/-- **p. 127** (Laffont-Martimort). The cost of auditing with probability `p`: increasing, strictly
convex, with the Inada conditions `c'(0) = 0` and `c'(1) = +∞`. -/
structure AuditCost (c c' : ℝ → ℝ) : Prop where
  zero : c 0 = 0
  cont : ContinuousOn c (Set.Icc 0 1)
  deriv : ∀ p, 0 < p → p < 1 → HasDerivAt c (c' p) p
  mono : StrictMonoOn c' (Set.Ioo 0 1)
  low : Filter.Tendsto c' (𝓝[>] 0) (𝓝 0)
  high : Filter.Tendsto c' (𝓝[<] 1) Filter.atTop

namespace AuditCost

variable {c c' : ℝ → ℝ} (h : AuditCost c c')

include h

/-- The convex function `c` lies strictly above its tangents. -/
theorem tangent {p x : ℝ} (h0 : 0 < p) (h1 : p < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne : x ≠ p) :
    c p + c' p * (x - p) < c x := by
  have hd : ∀ y, 0 < y → y < 1 → HasDerivAt (fun y => c y - c' p * y) (c' y - c' p) y :=
    fun y y0 y1 => ((h.deriv y y0 y1).sub ((hasDerivAt_id' y).const_mul (c' p))).congr_deriv (by
      ring)
  have hc : ContinuousOn (fun y => c y - c' p * y) (Set.Icc 0 1) := h.cont.sub (by fun_prop)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha : StrictAntiOn (fun y => c y - c' p * y) (Set.Icc 0 p) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hc.mono (Set.Icc_subset_Icc_right h1.le)) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y hy.1 (hy.2.trans h1)).deriv]
      exact sub_neg.2 (h.mono ⟨hy.1, hy.2.trans h1⟩ ⟨h0, h1⟩ hy.2)
    have := ha ⟨hx0, hlt.le⟩ ⟨h0.le, le_rfl⟩ hlt
    simp only at this
    linarith
  · have ha : StrictMonoOn (fun y => c y - c' p * y) (Set.Icc p 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hc.mono (Set.Icc_subset_Icc_left h0.le)) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y (h0.trans hy.1) hy.2).deriv]
      exact sub_pos.2 (h.mono ⟨h0, h1⟩ ⟨h0.trans hy.1, hy.2⟩ hy.1)
    have := ha ⟨le_rfl, h1.le⟩ ⟨hgt.le, hx1⟩ hgt
    simp only at this
    linarith

/-- The marginal cost of audit is positive. -/
theorem marginal_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < c' p := by
  have h2 : (0 : ℝ) ≤ c' (p / 2) := by
    refine le_of_tendsto h.low ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos h0)] with y hy
    exact (h.mono ⟨hy.1, by linarith [hy.2]⟩ ⟨half_pos h0, by linarith⟩ hy.2).le
  exact h2.trans_lt (h.mono ⟨half_pos h0, by linarith⟩ ⟨h0, h1⟩ (half_lt_self h0))

/-- An audit with positive probability is costly. -/
theorem pos {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) : 0 < c p := by
  have hq : 0 < p / 2 := half_pos h0
  have hq1 : p / 2 < 1 := by linarith
  have a := h.tangent hq hq1 le_rfl zero_le_one hq.ne
  have b := h.tangent hq hq1 h0.le h1 (by linarith)
  have d := h.marginal_pos hq hq1
  have e : 0 < c (p / 2) := by
    have h2 := half_pos hq
    have a' := h.tangent h2 (by linarith) hq.le hq1.le (by linarith)
    have b' := h.marginal_pos h2 (by linarith)
    have hm : MonotoneOn c (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.cont (fun y hy => ?_) fun y hy => ?_
      · rw [interior_Icc] at hy
        exact (h.deriv y hy.1 hy.2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hy
        rw [(h.deriv y hy.1 hy.2).deriv]; exact (h.marginal_pos hy.1 hy.2).le
    have g := hm ⟨le_rfl, zero_le_one⟩ ⟨h2.le, by linarith⟩ h2.le
    rw [h.zero] at g
    have := mul_pos b' (show 0 < p / 2 - p / 2 / 2 by linarith)
    linarith
  have := mul_pos d (show 0 < p - p / 2 by linarith)
  linarith

theorem nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ c p := by
  rcases h0.lt_or_eq with h2 | h2
  · exact (h.pos h2 h1).le
  · rw [← h2, h.zero]

/-- The Inada conditions keep the audit probability interior: if the gross benefit `f` increases at
least linearly near 0 and at most linearly near 1, a maximiser of `f - c` on `[0, 1]` lies in `(0,
1)`. -/
theorem interior {f : ℝ → ℝ} {p a r M : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ x, 0 ≤ x → x ≤ 1 → f x - c x ≤ f p - c p) (ha : 0 < a) (hr : 0 < r)
    (h0 : ∀ x, 0 < x → x < r → a * x ≤ f x - f 0)
    (h1 : ∀ x, 1 / 2 ≤ x → x < 1 → f 1 - f x ≤ M * (1 - x)) : 0 < p ∧ p < 1 := by
  constructor
  · refine lt_of_le_of_ne hp.1 fun he => ?_
    obtain ⟨x, hx1, hx2⟩ := ((h.low.eventually (gt_mem_nhds ha)).and
      (Ioo_mem_nhdsGT (lt_min hr one_pos))).exists
    have x1 := hx2.2.trans_le (min_le_left _ _)
    have x2 := hx2.2.trans_le (min_le_right _ _)
    have b1 := h.tangent hx2.1 x2 le_rfl zero_le_one hx2.1.ne
    have b2 := hmax x hx2.1.le x2.le
    have b3 := h0 x hx2.1 x1
    have b4 := mul_lt_mul_of_pos_right hx1 hx2.1
    rw [← he] at b2
    rw [h.zero] at b1 b2
    linarith
  · refine lt_of_le_of_ne hp.2 fun he => ?_
    obtain ⟨x, hx1, hx2⟩ := ((h.high.eventually (Filter.eventually_gt_atTop M)).and
      (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
    have b1 := h.tangent (by linarith [hx2.1]) hx2.2 zero_le_one le_rfl hx2.2.ne'
    have b2 := hmax x (by linarith [hx2.1]) hx2.2.le
    have b3 := h1 x hx2.1.le hx2.2
    have b4 := mul_lt_mul_of_pos_right hx1 (sub_pos.2 hx2.2)
    rw [he] at b2
    linarith

/-- For a marginal benefit `k > 0` the equation `c'(p) = k` has exactly one solution in `(0, 1)`,
and it is the strict maximiser of `k p - c(p)` on `[0, 1]`. -/
theorem exists_foc {k : ℝ} (hk : 0 < k) : ∃ p, 0 < p ∧ p < 1 ∧ c' p = k := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, le_rfl, zero_le_one⟩ (f := fun x => k * x - c x) ((by fun_prop : ContinuousOn _ _).sub
      h.cont)
  obtain ⟨p0, p1⟩ := h.interior (f := fun x => k * x) (a := k) (r := 1) (M := k) hp
    (fun x x0 x1 => hmax (a := x) ⟨x0, x1⟩) hk one_pos (fun x _ _ => by simp) fun x _ _ => by
      linarith
  refine ⟨p, p0, p1, ?_⟩
  have hl : IsLocalMax (fun x => k * x - c x) p := by
    filter_upwards [Ioo_mem_nhds p0 p1] with x hx using hmax (a := x) ⟨hx.1.le, hx.2.le⟩
  have := hl.hasDerivAt_eq_zero (((hasDerivAt_id' p).const_mul k).sub (h.deriv p p0 p1))
  linarith

theorem strict_max {k p x : ℝ} (h0 : 0 < p) (h1 : p < 1) (hk : c' p = k) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ p) : k * x - c x < k * p - c p := by
  have := h.tangent h0 h1 hx0 hx1 hne
  rw [hk] at this
  linarith

theorem le_max {k p x : ℝ} (h0 : 0 < p) (h1 : p < 1) (hk : c' p = k) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    k * x - c x ≤ k * p - c p := by
  rcases eq_or_ne x p with rfl | hne
  · exact le_rfl
  · exact (h.strict_max h0 h1 hk hx0 hx1 hne).le

end AuditCost

/-- Instance: `c(p) = 1 - √(1 - p²)` satisfies all the assumptions. -/
theorem auditCost_circle :
    AuditCost (fun p => 1 - √(1 - p ^ 2)) (fun p => p / √(1 - p ^ 2)) := by
  have hpos : ∀ p : ℝ, 0 < p → p < 1 → 0 < 1 - p ^ 2 := fun p h0 h1 => by nlinarith
  refine ⟨by simp, by fun_prop, fun p h0 h1 => ?_, fun p hp q hq hpq => ?_, ?_, ?_⟩
  · have h2 := hpos p h0 h1
    have h3 : HasDerivAt (fun p : ℝ => 1 - p ^ 2) (-(2 * p)) p := by
      have := (hasDerivAt_pow 2 p).const_sub 1
      exact this.congr_deriv (by push_cast; ring)
    refine ((h3.sqrt h2.ne').const_sub 1).congr_deriv ?_
    have := Real.sqrt_pos.2 h2
    field_simp
  · have h2 := hpos q hq.1 hq.2
    exact div_lt_div₀ hpq (Real.sqrt_le_sqrt (by nlinarith [hp.1])) hq.1.le (Real.sqrt_pos.2 h2)
  · have : ContinuousAt (fun p : ℝ => p / √(1 - p ^ 2)) 0 :=
      continuousAt_id.div (by fun_prop) (by simp)
    have h2 := this.tendsto
    simp only [zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : Filter.Tendsto (fun p : ℝ => √(1 - p ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun p : ℝ => √(1 - p ^ 2)) 1 := by fun_prop
        have h2 := this.tendsto
        simp only [one_pow, sub_self, Real.sqrt_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp
        exact Real.sqrt_pos.2 (hpos p hp.1 hp.2)
    have h2 : Filter.Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    refine (h2.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)).congr fun p => ?_
    rw [Function.comp_apply, div_eq_mul_inv]

/-- **The Revelation Principle with audit** (Laffont-Martimort, p. 128). In an arbitrary mechanism
with message space `M` a report `m` leads to the transfer `t m`, the output `q m`, an audit with
probability `p m`, and a punishment `P θ m` in `[0, l]` if the audit reveals the type `θ`. If `s` is
an optimal reporting strategy, there is a direct mechanism with the same outputs and audit
probabilities, with punishments at most `l` that are zero after a truthful report, in which
truth-telling is optimal and every type gets the same utility. -/
theorem claim_3_audit_revelation {Θ M : Type*} (cost : Θ → ℝ) (t q p : M → ℝ) (P : Θ → M →
  ℝ) (l : ℝ)
    (hP : ∀ θ m, 0 ≤ P θ m ∧ P θ m ≤ l) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1) (s : Θ → M)
    (hs : ∀ θ m, t m - cost θ * q m - p m * P θ m ≤
      t (s θ) - cost θ * q (s θ) - p (s θ) * P θ (s θ)) :
    ∃ (T : Θ → ℝ) (R : Θ → Θ → ℝ), (∀ θ, R θ θ = 0) ∧ (∀ θ θ', R θ θ' ≤ l) ∧
      (∀ θ, T θ ≤ t (s θ)) ∧
      ∀ θ, T θ - cost θ * q (s θ) = t (s θ) - cost θ * q (s θ) - p (s θ) * P θ (s θ) ∧
        ∀ θ', T θ' - cost θ * q (s θ') - p (s θ') * R θ θ' ≤ T θ - cost θ * q (s θ) := by
  refine ⟨fun θ => t (s θ) - p (s θ) * P θ (s θ), fun θ θ' => P θ (s θ') - P θ' (s θ'),
    fun θ => sub_self _, fun θ θ' => ?_, fun θ => ?_, fun θ => ⟨by ring, fun θ' => ?_⟩⟩
  · linarith [(hP θ (s θ')).2, (hP θ' (s θ')).1]
  · linarith [mul_nonneg (hp (s θ)).1 (hP θ (s θ)).1]
  · have := hs θ (s θ')
    simp only
    linarith

/-- An audit mechanism in rents and outputs, p. 127. `pe`, `pi` are the probabilities of auditing a
report "efficient", "inefficient"; `Pe` is the punishment of an efficient agent who lies (it applies
after the report "inefficient") and `Pi` that of an inefficient agent who lies. -/
structure AuditMechanism where
  Ue : ℝ
  qe : ℝ
  pe : ℝ
  Pe : ℝ
  Ui : ℝ
  qi : ℝ
  pi : ℝ
  Pi : ℝ

/-- The upper bounds on the punishments `Pe` and `Pi` as functions of the mechanism. -/
structure Punishments where
  e : AuditMechanism → ℝ
  i : AuditMechanism → ℝ

/-- (3.87) and (3.88): exogenous punishments. -/
def Punishments.exogenous (l : ℝ) : Punishments := ⟨fun _ => l, fun _ => l⟩

/-- (3.89) and (3.90): a lying agent can lose at most his benefit from the lie, `t̄ - θ q̄ = Ū + Δθ
q̄` and `t - θ̄ q = U - Δθ q`. -/
def Punishments.endogenous (B : BasicModel) : Punishments :=
  ⟨fun K => K.Ui + B.Δθ * K.qi, fun K => K.Ue - B.Δθ * K.qe⟩

/-- Incentive-feasible audit mechanisms: nonnegative outputs, probabilities, (3.85), (3.86), the
bounds on punishments, (3.91), (3.92). -/
def AuditFeasible (B : BasicModel) (R : Punishments) (K : AuditMechanism) : Prop :=
  ((0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (0 ≤ K.pe ∧ K.pe ≤ 1) ∧ (0 ≤ K.pi ∧ K.pi ≤ 1)) ∧
    (K.Ui + B.Δθ * K.qi - K.pi * K.Pe ≤ K.Ue ∧ K.Ue - B.Δθ * K.qe - K.pe * K.Pi ≤ K.Ui) ∧
    (K.Pe ≤ R.e K ∧ K.Pi ≤ R.i K) ∧ 0 ≤ K.Ue ∧ 0 ≤ K.Ui

/-- The principal's expected payoff net of the audit costs. -/
def auditPayoff (B : BasicModel) (c : ℝ → ℝ) (K : AuditMechanism) : ℝ :=
  B.ν * (B.S K.qe - B.θL * K.qe - K.Ue - c K.pe) +
    (1 - B.ν) * (B.S K.qi - B.θH * K.qi - K.Ui - c K.pi)

variable {B : BasicModel} {c c' : ℝ → ℝ}

/-! ## Exogenous punishments -/

/-- **Exogenous punishments: sufficiency of the Kuhn-Tucker conditions.** Let `0 < m ≤ ν` (the
multiplier of the constraints on the efficient type's rent) and let `y`, `p` satisfy `S'(y) = θ̄ + m
Δθ/(1 - ν)` (as a maximiser), `c'(p) = m l/(1 - ν)`, `Δθ y - l p ≥ 0` with complementary slackness.
Then a mechanism is optimal iff it is feasible with `q = q*`, `q̄ = y`, `p̄ = p`, `p = 0`, `Ū = 0`,
`U = Δθ y - l p`; and such a mechanism exists. In every optimal mechanism the punishment `P` is
maximal. -/
theorem audit_exogenous (hc : AuditCost c c') {l m y p : ℝ} (hm : 0 < m)
    (hmν : m ≤ B.ν) (hy : OutputMax (fun x => B.S x - (B.θH + m * B.Δθ / (1 - B.ν)) * x) y)
    (hp0 : 0 < p) (hp1 : p < 1) (hp : c' p = m * l / (1 - B.ν)) (hU : 0 ≤ B.Δθ * y - l * p)
    (hcs : (B.ν - m) * (B.Δθ * y - l * p) = 0) :
    (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
      AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * y - l * p) ∧
    IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c)
      ⟨B.Δθ * y - l * p, B.qL, 0, l, 0, y, p, l⟩ ∧
    ∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K → K.Pe = l := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hyL : y ≤ B.qL := by
    refine (conc_anti B.surplus.concaveFn ?_ B.qH_spec hy).trans
      (BasicModel.claim_2_firstBest_order (M := B)).1
    have := div_nonneg (mul_pos hm hD).le hn.le
    linarith
  set V := B.ν * (B.S B.qL - B.θL * B.qL) + (1 - B.ν) * (B.S y - B.θH * y - c p) -
    B.ν * (B.Δθ * y - l * p) with hV
  have e1 : ∀ x, (1 - B.ν) * (B.S x - (B.θH + m * B.Δθ / (1 - B.ν)) * x) =
      (1 - B.ν) * (B.S x - B.θH * x) - m * (B.Δθ * x) := by intro x; field_simp; ring
  have e2 : ∀ x, (1 - B.ν) * (m * l / (1 - B.ν) * x - c x) =
      m * (l * x) - (1 - B.ν) * c x := by intro x; field_simp
  have bound : ∀ K, AuditFeasible B (.exogenous l) K → auditPayoff B c K ≤ V ∧
      (V ≤ auditPayoff B c K → (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * y - l * p) := by
    rintro K ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩, ⟨b1, -⟩, ⟨b2, -⟩, b3, b4⟩
    change K.Pe ≤ l at b2
    have r1 := mul_le_mul_of_nonneg_left b2 a5
    have r2 : K.Ui + B.Δθ * K.qi - l * K.pi ≤ K.Ue := by linarith
    have r3 := mul_le_mul_of_nonneg_left r2 hm.le
    have r4 := mul_nonneg (sub_nonneg.2 hmν) b3
    have q1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe a1) hν.le
    have q2 := mul_le_mul_of_nonneg_left (hy.2 K.qi a2) hn.le
    have q3 := mul_le_mul_of_nonneg_left (hc.le_max hp0 hp1 hp a5 a6) hn.le
    have q4 := mul_nonneg hν.le (hc.nonneg a3 a4)
    have q5 := mul_nonneg hn.le b4
    have q6 := mul_nonneg hm.le b4
    simp only at q1 q2
    rw [e1, e1] at q2
    rw [e2, e2] at q3
    unfold auditPayoff
    refine ⟨by linarith, fun he => ?_⟩
    have c1 : K.qe = B.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec a1 hne) hν
      linarith
    have c2 : K.qi = y := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn hy a2 hne) hn
      rw [e1, e1] at this
      linarith
    have c3 : K.pi = p := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (hc.strict_max hp0 hp1 hp a5 a6 hne) hn
      rw [e2, e2] at this
      linarith
    have c4 : K.pe = 0 := by
      by_contra hne
      have := mul_pos hν (hc.pos (lt_of_le_of_ne a3 (Ne.symm hne)) a4)
      linarith
    have c5 : K.Ui = 0 := by
      by_contra hne
      have := mul_pos hn (lt_of_le_of_ne b4 (Ne.symm hne))
      linarith
    rw [c1, c2, c3, c4, c5, hc.zero] at he
    rw [c2, c3, c5] at r2
    refine ⟨⟨c1, c2⟩, ⟨c4, c3⟩, c5, le_antisymm (le_of_mul_le_mul_left ?_ hν) (by linarith)⟩
    linarith
  have hf : AuditFeasible B (.exogenous l) ⟨B.Δθ * y - l * p, B.qL, 0, l, 0, y, p, l⟩ := by
    refine ⟨⟨⟨B.qL_nonneg, hy.1⟩, ⟨le_rfl, zero_le_one⟩, hp0.le, hp1.le⟩, ⟨?_, ?_⟩,
      ⟨le_rfl, le_rfl⟩, hU, le_rfl⟩
    · simp only; linarith
    · have hl : 0 < l := by
        have := hc.marginal_pos hp0 hp1
        rw [hp, div_pos_iff_of_pos_right hn] at this
        exact (mul_pos_iff_of_pos_left hm).1 this
      have := mul_pos hl hp0
      have := mul_le_mul_of_nonneg_left hyL hD.le
      simp only; linarith
  have hv : auditPayoff B c ⟨B.Δθ * y - l * p, B.qL, 0, l, 0, y, p, l⟩ = V := by
    unfold auditPayoff; simp only [hc.zero]; rw [hV]; ring
  have key : ∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
      AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * y - l * p := by
    intro K
    constructor
    · intro hK
      have := hK.2 _ hf
      rw [hv] at this
      exact ⟨hK.1, (bound K hK.1).2 this⟩
    · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩
      refine ⟨h1, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
      unfold auditPayoff
      rw [h2, h3, h4, h5, h6, h7, hc.zero, hV]; ring
  refine ⟨key, (key _).2 ⟨hf, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, fun K hK => ?_⟩
  obtain ⟨⟨-, ⟨b1, -⟩, ⟨b2, -⟩, -⟩, ⟨-, h3⟩, ⟨-, h5⟩, h6, h7⟩ := (key K).1 hK
  rw [h3, h5, h6, h7] at b1
  exact le_antisymm b2 (le_of_mul_le_mul_left (by linarith) hp0)

/-- **Proposition 3.6, exogenous punishments** (Laffont-Martimort, pp. 129-131). For `l > 0` let `p`
be the solution of (3.96), `c'(p) = ν l/(1 - ν)`, and assume `l p ≤ Δθ q̄SB` (with `<`, (3.91) is
slack). The optimal mechanisms are the feasible ones with `q = q*`, `q̄ = q̄SB` as without audit, no
audit of the efficient type, `p̄ = p`, `Ū = 0` and `U = Δθ q̄SB - l p`; one exists, and `P = l`. -/
theorem proposition_3_6_exogenous (hc : AuditCost c c') {l p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : c' p = B.ν / (1 - B.ν) * l) (hU : l * p ≤ B.Δθ * B.qSB) :
    (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
      AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = B.qSB) ∧ (K.pe = 0 ∧ K.pi = p) ∧
        K.Ui = 0 ∧ K.Ue = B.Δθ * B.qSB - l * p) ∧
    (∃ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K) ∧
    (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K → K.Pe = l) ∧
    (0 < B.qSB → B.S' B.qSB = B.θH + B.ν / (1 - B.ν) * B.Δθ) := by
  have hs : OutputMax (fun x => B.S x - (B.θH + B.ν * B.Δθ / (1 - B.ν)) * x) B.qSB := by
    have := B.qSB_spec
    unfold BasicModel.cV at this
    rwa [div_mul_eq_mul_div] at this
  obtain ⟨h1, h2, h3⟩ := audit_exogenous hc B.ν_pos le_rfl hs hp0 hp1
    (hp.trans (div_mul_eq_mul_div _ _ _)) (sub_nonneg.2 hU) (by rw [sub_self, zero_mul])
  exact ⟨h1, ⟨_, h2⟩, h3, fun h => (conc_iff_foc B.surplus.concaveFn h).1 B.qSB_spec⟩

/-- **Exogenous punishments when (3.91) binds** (Laffont-Martimort, pp. 130-131, stated there in
words). Let `p` solve (3.96) and suppose `Δθ q̄SB < l p` and `q̄* > 0`. The optimal mechanisms leave
no rent, `U = Ū = 0`; the output `y` and the audit probability `r` are given by `Δθ y = l r` and
`S'(y) = θ̄ + (Δθ/l) c'(r)`; the output distortion is smaller, `q̄SB < y < q̄*`, and the probability
of audit is lower, `r < p`. -/
theorem proposition_3_6_exogenous_binding (hc : AuditCost c c') {l p : ℝ} (hl : 0 < l) (hp0 : 0 < p)
    (hp1 : p < 1) (hp : c' p = B.ν / (1 - B.ν) * l) (hU : B.Δθ * B.qSB < l * p) (hH : 0 < B.qH) :
    ∃ y r, (B.Δθ * y = l * r ∧ B.S' y = B.θH + B.Δθ / l * c' r) ∧ (B.qSB < y ∧ y < B.qH) ∧
      (0 < r ∧ r < p) ∧
      (∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K ↔
        AuditFeasible B (.exogenous l) K ∧ (K.qe = B.qL ∧ K.qi = y) ∧ (K.pe = 0 ∧ K.pi = r) ∧
          K.Ui = 0 ∧ K.Ue = 0) ∧
      (∃ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K) ∧
      ∀ K, IsBest (AuditFeasible B (.exogenous l)) (auditPayoff B c) K → K.Pe = l := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hS := B.surplus.concaveFn
  set k := l / B.Δθ with hk
  have k0 : 0 < k := div_pos hl hD
  have hWH : 0 < B.S B.qH - B.θH * B.qH := by
    have := conc_strict hS B.qH_spec le_rfl hH.ne
    simpa [B.surplus.zero] using this
  let f : ℝ → ℝ := fun x => B.S (k * x) - B.θH * (k * x)
  have hfc : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact hS.cont.comp (by fun_prop) fun x hx => mul_nonneg k0.le hx.1
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc (0 : ℝ) 1)
    ⟨0, le_rfl, zero_le_one⟩ (hfc.sub hc.cont)
  obtain ⟨r0, r1⟩ := hc.interior (f := f) (a := k * ((B.S B.qH - B.θH * B.qH) / B.qH))
    (r := B.qH / k) (M := B.S' (k * (1 / 2)) * k) hr (fun x x0 x1 => hmax (a := x) ⟨x0, x1⟩)
    (by positivity) (by positivity) (fun x x0 x1 => by
      have a1 : 0 < k * x := by positivity
      have a2 : k * x < B.qH := (lt_div_iff₀' k0).1 x1
      have a3 := (hS.sub_linear B.θH).strictConcaveOn.concaveOn.2 hH.le
        (Set.self_mem_Ici (a := (0 : ℝ))) (show 0 ≤ k * x / B.qH by positivity)
        (sub_nonneg.2 ((div_le_one hH).2 a2.le)) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, B.surplus.zero, sub_zero] at a3
      rw [div_mul_cancel₀ _ hH.ne'] at a3
      simp only [f, mul_zero, B.surplus.zero, sub_zero]
      calc _ = k * x / B.qH * (B.S B.qH - B.θH * B.qH) := by ring
        _ ≤ _ := a3) fun x x0 x1 => by
      have a0 : 0 < k * x := mul_pos k0 (by linarith)
      have a1 := hS.le_tangent a0 (show (0 : ℝ) ≤ k * 1 by linarith)
      have a2 : B.S' (k * x) ≤ B.S' (k * (1 / 2)) :=
        hS.anti.antitoneOn (show 0 < k * (1 / 2) by positivity) a0
          (mul_le_mul_of_nonneg_left x0 k0.le)
      have a3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ k * (1 - x) by
        exact mul_nonneg k0.le (by linarith))
      have a4 := mul_nonneg B.θH_pos.le (mul_nonneg k0.le (sub_nonneg.2 x1.le))
      simp only [f]
      linarith
  have hy0 : 0 < k * r := mul_pos k0 r0
  have hfoc : c' r = (B.S' (k * r) - B.θH) * k := by
    have hl : IsLocalMax (fun x => f x - c x) r := by
      filter_upwards [Ioo_mem_nhds r0 r1] with x hx using hmax (a := x) ⟨hx.1.le, hx.2.le⟩
    have d1 : HasDerivAt (fun x => k * x) k r := by simpa using (hasDerivAt_id' r).const_mul k
    have d2 : HasDerivAt f ((B.S' (k * r) - B.θH) * k) r :=
      ((hS.sub_linear B.θH).deriv _ hy0).comp r d1
    have := hl.hasDerivAt_eq_zero (d2.sub (hc.deriv r r0 r1))
    linarith
  set m := (1 - B.ν) * c' r / l with hm
  have hm0 : 0 < m := div_pos (mul_pos hn (hc.marginal_pos r0 r1)) hl
  have e1 : B.S' (k * r) = B.θH + m * B.Δθ / (1 - B.ν) := by
    have : m * B.Δθ / (1 - B.ν) = c' r / k := by rw [hm, hk]; field_simp
    rw [this, hfoc]; field_simp; ring
  have e2 : c' r = m * l / (1 - B.ν) := by rw [hm]; field_simp
  have e3 : B.Δθ * (k * r) = l * r := by rw [hk]; field_simp
  clear_value m
  have hmax2 := (conc_iff_foc hS hy0).2 e1
  have hmν : m < B.ν := by
    by_contra hcon
    rw [not_lt] at hcon
    have b1 : p ≤ r := by
      refine (hc.mono.le_iff_le ⟨hp0, hp1⟩ ⟨r0, r1⟩).1 ?_
      rw [hp, e2, div_mul_eq_mul_div]
      gcongr
    have b2 : k * r ≤ B.qSB := by
      refine conc_anti hS ?_ B.qSB_spec hmax2
      unfold BasicModel.cV
      rw [div_mul_eq_mul_div]
      gcongr
    have b3 := mul_le_mul_of_nonneg_left b2 hD.le
    have b4 := mul_le_mul_of_nonneg_left b1 hl.le
    linarith
  obtain ⟨h1, h2, h3⟩ := audit_exogenous hc hm0 hmν.le hmax2 r0 r1 e2
    (by rw [e3, sub_self]) (by rw [e3, sub_self, mul_zero])
  rw [e3, sub_self] at h1 h2
  refine ⟨k * r, r, ⟨e3, ?_⟩, ⟨?_, ?_⟩, ⟨r0, ?_⟩, h1, ⟨_, h2⟩, h3⟩
  · rw [hfoc, hk]; field_simp; ring
  · by_contra hcon
    rw [not_lt] at hcon
    have := conc_strictAnti hS (c := B.θH + m * B.Δθ / (1 - B.ν)) (d := B.cV) (by
      unfold BasicModel.cV
      rw [div_mul_eq_mul_div]
      gcongr) hmax2 B.qSB_spec hy0
    linarith
  · refine conc_strictAnti hS ?_ B.qH_spec hmax2 hH
    have : 0 < m * B.Δθ / (1 - B.ν) := by positivity
    linarith
  · refine (hc.mono.lt_iff_lt ⟨r0, r1⟩ ⟨hp0, hp1⟩).1 ?_
    rw [hp, e2, div_mul_eq_mul_div]
    gcongr

/-! ## Endogenous punishments -/

/-- The part of the reduced problem (P') that depends on the inefficient type's output and audit
probability, with endogenous punishments. -/
def endogenousValue (B : BasicModel) (c : ℝ → ℝ) (y p : ℝ) : ℝ :=
  (1 - B.ν) * (B.S y - B.θH * y - c p) - B.ν * ((1 - p) * (B.Δθ * y))

/-- `(y, p)` maximises the reduced problem over `y ≥ 0`, `0 ≤ p ≤ 1`. -/
def EndogenousMax (B : BasicModel) (c : ℝ → ℝ) (y p : ℝ) : Prop :=
  (0 ≤ y ∧ 0 ≤ p ∧ p ≤ 1) ∧ ∀ y' p', 0 ≤ y' → 0 ≤ p' → p' ≤ 1 →
    endogenousValue B c y' p' ≤ endogenousValue B c y p

/-- Outputs above `q̄*` are not better than `q̄*`, and worse unless equal. -/
theorem endogenousValue_cut {y p : ℝ} (h1 : p ≤ 1) (hy : B.qH < y) :
    endogenousValue B c y p < endogenousValue B c B.qH p := by
  have a := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec
    (B.qH_nonneg.trans hy.le) hy.ne') B.one_sub_ν_pos
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy.le
    B.Δθ_pos.le) (sub_nonneg.2 h1)) B.ν_pos.le
  unfold endogenousValue; linarith

theorem endogenousMax_exists (hc : AuditCost c c') : ∃ y p, EndogenousMax B c y p := by
  have hcont : ContinuousOn (fun x : ℝ × ℝ => endogenousValue B c x.1 x.2)
      (Set.Icc 0 B.qH ×ˢ Set.Icc 0 1) := by
    unfold endogenousValue
    have h1 : ContinuousOn (fun x : ℝ × ℝ => B.S x.1) (Set.Icc 0 B.qH ×ˢ Set.Icc 0 1) :=
      B.surplus.concaveFn.cont.comp continuousOn_fst fun x hx => hx.1.1
    have h2 : ContinuousOn (fun x : ℝ × ℝ => c x.2) (Set.Icc 0 B.qH ×ˢ Set.Icc 0 1) :=
      hc.cont.comp continuousOn_snd fun x hx => hx.2
    refine ContinuousOn.sub (continuousOn_const.mul ((h1.sub ?_).sub h2)) ?_
    · fun_prop
    · fun_prop
  obtain ⟨⟨y, p⟩, ⟨hy, hp⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, B.qH_nonneg⟩, le_rfl, zero_le_one⟩ hcont
  refine ⟨y, p, ⟨hy.1, hp.1, hp.2⟩, fun y' p' h1 h2 h3 => ?_⟩
  rcases le_or_gt y' B.qH with h | h
  · exact hmax (a := (y', p')) ⟨⟨h1, h⟩, h2, h3⟩
  · exact (endogenousValue_cut h3 h).le.trans
      (hmax (a := (B.qH, p')) ⟨⟨B.qH_nonneg, le_rfl⟩, h2, h3⟩)

/-- **Endogenous punishments, complete characterisation** (Laffont-Martimort, pp. 129-130). A
mechanism is optimal iff it is feasible, `q = q*`, the efficient type is not audited, `Ū = 0`,
`U = (1 - p̄) Δθ q̄`, and `(q̄, p̄)` maximises the reduced problem. An optimal mechanism exists. -/
theorem proposition_3_6_endogenous_optimal_iff (hc : AuditCost c c') :
    (∀ K, IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K ↔
      AuditFeasible B (.endogenous B) K ∧ (K.qe = B.qL ∧ K.pe = 0) ∧
        (K.Ui = 0 ∧ K.Ue = (1 - K.pi) * (B.Δθ * K.qi)) ∧ EndogenousMax B c K.qi K.pi) ∧
    ∃ K, IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  obtain ⟨y, p, ⟨y0, p0, p1⟩, hmax⟩ := endogenousMax_exists (B := B) hc
  have hyL : y ≤ B.qL := by
    refine (not_lt.1 fun h => ?_ : y ≤ B.qH).trans (BasicModel.claim_2_firstBest_order (M := B)).1
    exact absurd (hmax B.qH p B.qH_nonneg p0 p1) (not_le.2 (endogenousValue_cut p1 h))
  set V := B.ν * (B.S B.qL - B.θL * B.qL) + endogenousValue B c y p with hV
  have bound : ∀ K, AuditFeasible B (.endogenous B) K → auditPayoff B c K ≤ V ∧
      (V ≤ auditPayoff B c K → (K.qe = B.qL ∧ K.pe = 0) ∧
        (K.Ui = 0 ∧ K.Ue = (1 - K.pi) * (B.Δθ * K.qi)) ∧ EndogenousMax B c K.qi K.pi) := by
    rintro K ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩, ⟨b1, -⟩, ⟨b2, -⟩, b3, b4⟩
    change K.Pe ≤ K.Ui + B.Δθ * K.qi at b2
    have r1 := mul_le_mul_of_nonneg_left b2 a5
    have r0 := mul_nonneg (sub_nonneg.2 a6) b4
    have r2 : (1 - K.pi) * (B.Δθ * K.qi) ≤ K.Ue := by linarith
    have r3 := mul_le_mul_of_nonneg_left r2 hν.le
    have q1 := mul_le_mul_of_nonneg_left (B.qL_spec.2 K.qe a1) hν.le
    have q2 := hmax K.qi K.pi a2 a5 a6
    have q4 := mul_nonneg hν.le (hc.nonneg a3 a4)
    have q5 := mul_nonneg hn.le b4
    simp only at q1
    have q6 : auditPayoff B c K ≤ B.ν * (B.S B.qL - B.θL * B.qL) + endogenousValue B c K.qi K.pi :=
      by
      unfold auditPayoff endogenousValue; linarith
    refine ⟨by linarith, fun he => ?_⟩
    have c0 : endogenousValue B c K.qi K.pi = endogenousValue B c y p := by linarith
    have he' : B.ν * (B.S B.qL - B.θL * B.qL) + endogenousValue B c K.qi K.pi ≤
      auditPayoff B c K := by rw [c0]; exact he
    unfold auditPayoff endogenousValue at he'
    have c1 : K.qe = B.qL := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec a1 hne) hν
      linarith
    have c4 : K.pe = 0 := by
      by_contra hne
      have := mul_pos hν (hc.pos (lt_of_le_of_ne a3 (Ne.symm hne)) a4)
      linarith
    have c5 : K.Ui = 0 := by
      by_contra hne
      have := mul_pos hn (lt_of_le_of_ne b4 (Ne.symm hne))
      linarith
    rw [c1, c4, c5, hc.zero] at he'
    exact ⟨⟨c1, c4⟩, ⟨c5, le_antisymm (le_of_mul_le_mul_left (by linarith) hν) r2⟩,
      ⟨a2, a5, a6⟩, fun y' p' h1 h2 h3 => (hmax y' p' h1 h2 h3).trans c0.ge⟩
  let K₀ : AuditMechanism := ⟨(1 - p) * (B.Δθ * y), B.qL, 0, B.Δθ * y, 0, y, p,
    (1 - p) * (B.Δθ * y) - B.Δθ * B.qL⟩
  have hf : AuditFeasible B (.endogenous B) K₀ := by
    have m0 := mul_nonneg hD.le y0
    have m1 := mul_nonneg p0 m0
    have m2 := mul_le_mul_of_nonneg_left hyL hD.le
    refine ⟨⟨⟨B.qL_nonneg, y0⟩, ⟨le_rfl, zero_le_one⟩, p0, p1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, le_rfl⟩
    · simp only [K₀]; linarith
    · simp only [K₀]; linarith
    · change B.Δθ * y ≤ 0 + B.Δθ * y; linarith
    · exact le_rfl
    · exact mul_nonneg (sub_nonneg.2 p1) m0
  have hv : auditPayoff B c K₀ = V := by
    unfold auditPayoff; simp only [K₀, hc.zero]; rw [hV]; unfold endogenousValue; ring
  refine ⟨fun K => ⟨fun hK => ?_, ?_⟩, K₀, hf, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩
  · have := hK.2 _ hf
    rw [hv] at this
    exact ⟨hK.1, (bound K hK.1).2 this⟩
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    refine ⟨h1, fun K' hK' => (bound K' hK').1.trans ?_⟩
    have := h6.2 y p y0 p0 p1
    have e : auditPayoff B c K = B.ν * (B.S B.qL - B.θL * B.qL) +
        endogenousValue B c K.qi K.pi := by
      unfold auditPayoff; rw [h2, h3, h4, h5, hc.zero]; unfold endogenousValue; ring
    rw [e]; linarith

/-- **Proposition 3.6, endogenous punishments, with (3.93), (3.95), (3.97)** (Laffont-Martimort,
pp. 129-130). At every optimal mechanism in which the inefficient type produces, in particular
whenever `q̄SB > 0`: the punishment is maximal, `P = Δθ q̄`; the inefficient type is audited with a
probability in `(0, 1)` given by (3.97); (3.95) holds; and `q̄SB ≤ q̄ < q̄*`, with `q̄SB < q̄` if
`q̄SB > 0`. -/
theorem proposition_3_6_endogenous (hc : AuditCost c c') {K : AuditMechanism}
    (hK : IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K) :
    (K.qe = B.qL ∧ K.pe = 0) ∧ (B.qSB ≤ K.qi ∧ (0 < B.qSB → B.qSB < K.qi)) ∧
    (0 < K.qi → K.Pe = B.Δθ * K.qi ∧ (0 < K.pi ∧ K.pi < 1) ∧ K.qi < B.qH ∧
      B.S' K.qi = B.θH + B.ν / (1 - B.ν) * ((1 - K.pi) * B.Δθ) ∧
      c' K.pi = B.ν / (1 - B.ν) * (B.Δθ * K.qi)) := by
  have hn := B.one_sub_ν_pos
  have hν := B.ν_pos
  have hD := B.Δθ_pos
  have hS := B.surplus.concaveFn
  obtain ⟨hf, h1, ⟨h2, h3⟩, ⟨y0, p0, p1⟩, hmax⟩ :=
    ((proposition_3_6_endogenous_optimal_iff hc).1 K).1 hK
  have hy : OutputMax (fun x => B.S x - (B.θH + B.ν / (1 - B.ν) * ((1 - K.pi) * B.Δθ)) * x)
      K.qi := by
    refine ⟨y0, fun x hx => le_of_mul_le_mul_left ?_ hn⟩
    have e : ∀ x, (1 - B.ν) * (B.S x - (B.θH + B.ν / (1 - B.ν) * ((1 - K.pi) * B.Δθ)) * x) =
        endogenousValue B c x K.pi + (1 - B.ν) * c K.pi := by
      intro x; unfold endogenousValue; field_simp; ring
    simp only
    rw [e, e]
    linarith [hmax x K.pi hx p0 p1]
  have ho := B.odds_pos
  have hle : B.qSB ≤ K.qi := by
    refine conc_anti hS ?_ hy B.qSB_spec
    unfold BasicModel.cV
    have := mul_nonneg ho.le (mul_nonneg p0 hD.le)
    linarith
  have main : 0 < K.qi → 0 < K.pi ∧ K.pi < 1 ∧ c' K.pi = B.ν / (1 - B.ν) * (B.Δθ * K.qi) := by
    intro hq
    obtain ⟨r, r0, r1, hr⟩ := hc.exists_foc (mul_pos ho (mul_pos hD hq))
    have : K.pi = r := by
      by_contra hne
      have a := mul_lt_mul_of_pos_left (hc.strict_max r0 r1 hr p0 p1 hne) hn
      have b := hmax K.qi r y0 r0.le r1.le
      have e : ∀ x, (1 - B.ν) * (B.ν / (1 - B.ν) * (B.Δθ * K.qi) * x - c x) =
          endogenousValue B c K.qi x - (1 - B.ν) * (B.S K.qi - B.θH * K.qi) +
            B.ν * (B.Δθ * K.qi) := by
        intro x; unfold endogenousValue; field_simp; ring
      rw [e, e] at a
      linarith
    rw [this]; exact ⟨r0, r1, hr⟩
  refine ⟨h1, ⟨hle, fun h => ?_⟩, fun hq => ?_⟩
  · have hq := h.trans_le hle
    obtain ⟨a1, a2, -⟩ := main hq
    refine conc_strictAnti hS ?_ hy B.qSB_spec hq
    unfold BasicModel.cV
    have := mul_pos ho (mul_pos a1 hD)
    linarith
  · obtain ⟨a1, a2, a3⟩ := main hq
    have hH : 0 < B.qH := by
      refine hq.trans_le (conc_anti hS ?_ B.qH_spec hy)
      have := mul_pos ho (mul_pos (sub_pos.2 a2) hD)
      linarith
    refine ⟨?_, ⟨a1, a2⟩, ?_, (conc_iff_foc hS hq).1 hy, a3⟩
    · obtain ⟨-, ⟨b1, -⟩, ⟨b2, -⟩, -⟩ := hf
      change K.Pe ≤ K.Ui + B.Δθ * K.qi at b2
      rw [h2, zero_add] at b1 b2
      rw [h3] at b1
      exact le_antisymm b2 (le_of_mul_le_mul_left (by linarith) a1)
    · refine conc_strictAnti hS ?_ B.qH_spec hy hH
      have := mul_pos ho (mul_pos (sub_pos.2 a2) hD)
      linarith

/-- **The commitment assumption** (Laffont-Martimort, p. 131). At an optimal mechanism with
endogenous punishments and `q̄ > 0`, not carrying out the audit after the report "inefficient" would
raise the principal's payoff by `(1 - ν) c(p̄) > 0`; but if the efficient type anticipates that, he
gains from lying: (3.85) with `p̄ = 0` fails. -/
theorem claim_3_audit_commitment (hc : AuditCost c c') {K : AuditMechanism}
    (hK : IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K) (hq : 0 < K.qi) :
    auditPayoff B c { K with pi := 0 } = auditPayoff B c K + (1 - B.ν) * c K.pi ∧
      0 < (1 - B.ν) * c K.pi ∧ K.Ue < K.Ui + B.Δθ * K.qi := by
  obtain ⟨-, ⟨a1, a2⟩, -⟩ := (proposition_3_6_endogenous hc hK).2.2 hq
  obtain ⟨-, -, ⟨h2, h3⟩, -⟩ := ((proposition_3_6_endogenous_optimal_iff hc).1 K).1 hK
  refine ⟨?_, mul_pos B.one_sub_ν_pos (hc.pos a1 a2.le), ?_⟩
  · unfold auditPayoff; simp only [hc.zero]; ring
  · rw [h2, h3]
    have := mul_pos a1 (mul_pos B.Δθ_pos hq)
    linarith

/-- Concrete instance for both kinds of punishments: `S(q) = 2√q`, costs 1 and 2, `ν = 1/2`,
`c(p) = 1 - √(1 - p²)`. With `l = 1/10` the optimal mechanism with exogenous punishments has the
output `q̄SB = 1/9` and a positive rent; with endogenous punishments the optimal output exceeds
`1/9`. -/
theorem claim_3_audit_instance : let B := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)
    let c : ℝ → ℝ := fun p => 1 - √(1 - p ^ 2)
    (∃ K, IsBest (AuditFeasible B (.exogenous (1 / 10))) (auditPayoff B c) K ∧ K.qi = 1 / 9 ∧
      0 < K.Ue ∧ 0 < K.pi) ∧
    ∃ K, IsBest (AuditFeasible B (.endogenous B)) (auditPayoff B c) K ∧ 1 / 9 < K.qi ∧
      0 < K.pi := by
  intro B c
  have hc := auditCost_circle
  have hD : B.Δθ = 1 := by norm_num [B, BasicModel.sqrtModel, BasicModel.Δθ]
  have hν : B.ν = 1 / 2 := rfl
  have hH : B.θH = 2 := rfl
  have hq : B.qSB = 1 / 9 := by
    refine conc_eq_of_foc B.surplus.concaveFn (by norm_num) ?_
    change 1 / √(1 / 9) = B.cV
    rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold BasicModel.cV; rw [hD, hH, hν]; norm_num
  constructor
  · obtain ⟨p, p0, p1, hp⟩ := hc.exists_foc (k := B.ν / (1 - B.ν) * (1 / 10)) (by
      rw [hν]; norm_num)
    obtain ⟨h1, ⟨K, hK⟩, -⟩ := proposition_3_6_exogenous (B := B) hc p0 p1 hp (by
      rw [hD, hq]; linarith)
    obtain ⟨-, ⟨-, h3⟩, ⟨-, h5⟩, -, h7⟩ := (h1 K).1 hK
    refine ⟨K, hK, h3.trans hq, ?_, by rw [h5]; exact p0⟩
    rw [h7, hD, hq]; linarith
  · obtain ⟨K, hK⟩ := (proposition_3_6_endogenous_optimal_iff (B := B) hc).2
    obtain ⟨-, ⟨-, h2⟩, h3⟩ := proposition_3_6_endogenous hc hK
    have h4 := h2 (by rw [hq]; norm_num)
    rw [hq] at h4
    exact ⟨K, hK, h4, (h3 (by linarith)).2.1.1⟩

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Financial contracting and the threat of termination

Laffont and Martimort, Sections 3.7.3 and 3.7.4 (pp. 131-135). A cashless borrower privately
observes a profit `θ̄` (probability `ν`) or `θ < θ̄`.

* `claim_3_financial_optimal_iff`: the optimal contract with costly state verification and
  endogenous punishments (3.98)-(3.100).
* `RefinanceFeasible`: (3.101)-(3.106). `claim_3_termination_bound`: the reduced program (P');
  `claim_3_termination_optimal_iff`: under (3.107) the optimal contract is unique, the project is
  always refinanced after a high profit and never after a low profit.
  `claim_3_termination_refinance`: with the reverse strict inequality it is always refinanced.
* `claim_3_termination_firstBest`, `claim_3_termination_values`: comparison with the verifiable case
  and with asking for `θ` in each period.

Corrections. On p. 132 the high-profit borrower is not audited, so `p̄ = 0`, not 1. On p. 134 more
constraints bind than the two mentioned: (3.102) always binds with (3.101), and under (3.107) also
(3.104) (`claim_3_termination_binding`). The lender's payoff is `(θ - F) + ν (ν θ̄ + (1 - ν) θ -
F)`; the printed formula lacks the factor `ν` (`claim_3_termination_value_printed_false`), since the
project is refinanced only after a high profit. With the corrected value the comparison on p. 135
holds.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction

/-! ## Costly state verification -/

/-- A debt contract with audit: repayment `tH`, `tL` and audit probability `pH`, `pL` after each
report, and the punishments `PH`, `PL` of a high- or low-profit borrower who is found to have lied.
-/
structure DebtContract where
  tH : ℝ
  pH : ℝ
  PH : ℝ
  tL : ℝ
  pL : ℝ
  PL : ℝ

/-- (3.98), the low-profit borrower's incentive constraint, (3.99), the high-profit borrower's
participation constraint, (3.100) and its analogue for the low-profit borrower. -/
def DebtFeasible (θL θH : ℝ) (K : DebtContract) : Prop :=
  ((0 ≤ K.pH ∧ K.pH ≤ 1) ∧ 0 ≤ K.pL ∧ K.pL ≤ 1) ∧
    (θH - K.tL - K.pL * K.PH ≤ θH - K.tH ∧ θL - K.tH - K.pH * K.PL ≤ θL - K.tL) ∧
    (0 ≤ θL - K.tL ∧ 0 ≤ θH - K.tH) ∧ K.PH ≤ θH - K.tL ∧ K.PL ≤ θL - K.tH

/-- The lender's payoff, p. 132. -/
def debtPayoff (ν : ℝ) (c : ℝ → ℝ) (K : DebtContract) : ℝ :=
  ν * (K.tH - c K.pH) + (1 - ν) * (K.tL - c K.pL)

/-- **The optimal financial contract** (Laffont-Martimort, p. 132). Let `p` be the solution of
`c'(p) = ν/(1 - ν) (θ̄ - θ)`; it exists and lies in `(0, 1)`. A contract is optimal iff it is
feasible and `t = θ`, `t̄ = θ̄ - (1 - p) Δθ`, `P = Δθ`, the low-profit borrower is audited with
probability `p` and the high-profit borrower is not audited; such a contract exists. -/
theorem claim_3_financial_optimal_iff {θL θH ν : ℝ} {c c' : ℝ → ℝ} (hc : AuditCost c c')
    (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    ∃ p, (0 < p ∧ p < 1 ∧ c' p = ν / (1 - ν) * (θH - θL)) ∧
      (∀ K, IsBest (DebtFeasible θL θH) (debtPayoff ν c) K ↔ DebtFeasible θL θH K ∧
        K.tL = θL ∧ K.tH = θH - (1 - p) * (θH - θL) ∧ K.PH = θH - θL ∧ K.pL = p ∧ K.pH = 0) ∧
      ∃ K, IsBest (DebtFeasible θL θH) (debtPayoff ν c) K := by
  have hn : 0 < 1 - ν := sub_pos.2 h1
  have hD : 0 < θH - θL := sub_pos.2 hθ
  obtain ⟨p, p0, p1, hp⟩ := hc.exists_foc (mul_pos (div_pos h0 hn) hD)
  set V := ν * (θH - (1 - p) * (θH - θL)) + (1 - ν) * (θL - c p) with hV
  have e : ∀ x, (1 - ν) * (ν / (1 - ν) * (θH - θL) * x - c x) =
      ν * (x * (θH - θL)) - (1 - ν) * c x := by intro x; field_simp
  have bound : ∀ K, DebtFeasible θL θH K → debtPayoff ν c K ≤ V ∧ (V ≤ debtPayoff ν c K →
      K.tL = θL ∧ K.tH = θH - (1 - p) * (θH - θL) ∧ K.PH = θH - θL ∧ K.pL = p ∧ K.pH = 0) := by
    rintro K ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, -⟩, ⟨b2, -⟩, b3, -⟩
    have r1 := mul_le_mul_of_nonneg_left b3 a3
    have r2 := mul_nonneg (sub_nonneg.2 a4) b2
    have r3 : K.tH ≤ θL + K.pL * (θH - θL) := by linarith
    have r4 := mul_le_mul_of_nonneg_left r3 h0.le
    have r5 := mul_le_mul_of_nonneg_left (hc.le_max p0 p1 hp a3 a4) hn.le
    have r6 := mul_nonneg h0.le (hc.nonneg a1 a2)
    have r7 := mul_nonneg hn.le b2
    rw [e, e] at r5
    unfold debtPayoff
    refine ⟨by linarith, fun he => ?_⟩
    have c1 : K.tL = θL := by
      by_contra hne
      have := mul_pos hn (lt_of_le_of_ne b2 fun h => hne (by linarith))
      linarith
    have c2 : K.pH = 0 := by
      by_contra hne
      have := mul_pos h0 (hc.pos (lt_of_le_of_ne a1 (Ne.symm hne)) a2)
      linarith
    have c3 : K.pL = p := by
      by_contra hne
      have := mul_lt_mul_of_pos_left (hc.strict_max p0 p1 hp a3 a4 hne) hn
      rw [e, e] at this
      linarith
    rw [c1, c2, c3, hc.zero] at he
    rw [c3] at r3
    have c4 : K.tH = θH - (1 - p) * (θH - θL) :=
      le_antisymm (by linarith) (le_of_mul_le_mul_left (by linarith) h0)
    rw [c1, c3, c4] at b1
    rw [c1] at b3
    exact ⟨c1, c4, le_antisymm b3 (le_of_mul_le_mul_left (by linarith) p0), c3, c2⟩
  let K₀ : DebtContract := ⟨θH - (1 - p) * (θH - θL), 0, θH - θL, θL, p,
    θL - (θH - (1 - p) * (θH - θL))⟩
  have hf : DebtFeasible θL θH K₀ := by
    have m1 := mul_pos p0 hD
    have m2 := mul_pos (sub_pos.2 p1) hD
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, p0.le, p1.le⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [K₀] <;> linarith
  have hv : debtPayoff ν c K₀ = V := by unfold debtPayoff; simp only [K₀, hc.zero]; rw [hV]; ring
  refine ⟨p, ⟨p0, p1, hp⟩, fun K => ⟨fun hK => ?_, ?_⟩, K₀, hf, fun K' hK' => ?_⟩
  · have := hK.2 _ hf
    rw [hv] at this
    exact ⟨hK.1, (bound K hK.1).2 this⟩
  · rintro ⟨h2, h3, h4, -, h5, h6⟩
    refine ⟨h2, fun K' hK' => (bound K' hK').1.trans (le_of_eq ?_)⟩
    unfold debtPayoff; rw [h3, h4, h5, h6, hc.zero, hV]; ring
  · rw [hv]; exact (bound K' hK').1

/-! ## The threat of termination -/

/-- The data of the refinancing model, p. 133: profits `θL < θH`, probability `ν` of the high
profit, and the investment `F < θL` needed in each of the two periods. -/
structure RefinanceModel where
  θL : ℝ
  θH : ℝ
  ν : ℝ
  F : ℝ
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  F_lt : F < θL

/-- First-period repayments and probabilities of **not** refinancing after each report. -/
structure RefinanceContract where
  tH : ℝ
  pH : ℝ
  tL : ℝ
  pL : ℝ

namespace RefinanceModel

variable (A : RefinanceModel)

/-- `Δθ = θ̄ - θ`. -/
def Δ : ℝ := A.θH - A.θL

/-- The expected profit `ν θ̄ + (1 - ν) θ`. -/
def mean : ℝ := A.ν * A.θH + (1 - A.ν) * A.θL

/-- (3.101)-(3.106), with probabilities in `[0, 1]`. -/
def Feasible (K : RefinanceContract) : Prop :=
  ((0 ≤ K.pH ∧ K.pH ≤ 1) ∧ 0 ≤ K.pL ∧ K.pL ≤ 1) ∧
    (A.θH - K.tL + (1 - K.pL) * (A.ν * A.Δ) ≤ A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) ∧
      A.θL - K.tH + (1 - K.pH) * (A.ν * A.Δ) ≤ A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ)) ∧
    (0 ≤ A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) ∧
      0 ≤ A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ)) ∧
    0 ≤ A.θH - K.tH ∧ 0 ≤ A.θL - K.tL

/-- The lender's payoff, p. 134. -/
def payoff (K : RefinanceContract) : ℝ :=
  A.ν * (K.tH + (1 - K.pH) * (A.θL - A.F)) + (1 - A.ν) * (K.tL + (1 - K.pL) * (A.θL - A.F)) - A.F

/-- The objective of the reduced program (P'), p. 134. -/
def reducedPayoff (pH pL : ℝ) : ℝ :=
  A.ν * (A.θL + (1 - pH) * (A.mean - A.F) - (1 - pL) * (A.ν * A.Δ)) +
    (1 - A.ν) * (A.θL + (1 - pL) * (A.θL - A.F)) - A.F

theorem Δ_pos : 0 < A.Δ := sub_pos.2 A.θ_lt

theorem mean_gt : A.F < A.mean ∧ A.mean = A.θL + A.ν * A.Δ := by
  have e : A.mean = A.θL + A.ν * A.Δ := by unfold mean Δ; ring
  have := mul_pos A.ν_pos A.Δ_pos
  exact ⟨by rw [e]; linarith [A.F_lt], e⟩

/-- **The second period** (Laffont-Martimort, p. 133). Without a further period no information can
be elicited: truthful repayments are equal, at most `θ`, and the borrower's expected rent is at
least `ν Δθ`, with equality when he repays `θ`. -/
theorem claim_3_last_period {tH tL : ℝ} (h1 : A.θH - tL ≤ A.θH - tH) (h2 : A.θL - tH ≤ A.θL - tL)
    (h3 : 0 ≤ A.θL - tL) : tH = tL ∧ tL ≤ A.θL ∧
      A.ν * A.Δ ≤ A.ν * (A.θH - tH) + (1 - A.ν) * (A.θL - tL) ∧
      (tL = A.θL → A.ν * (A.θH - tH) + (1 - A.ν) * (A.θL - tL) = A.ν * A.Δ) := by
  have e : tH = tL := by linarith
  subst e
  refine ⟨rfl, by linarith, ?_, fun h => ?_⟩
  · unfold Δ; linarith
  · unfold Δ; rw [h]; ring

/-- **The reduced program (P')** (Laffont-Martimort, p. 134): the payoff is at most the reduced
payoff, with equality iff (3.101) and (3.106) bind; and for all probabilities with `pH ≤ pL` the
repayments `t = θ`, `t̄ = θ + (p - p̄) ν Δθ` are feasible. -/
theorem claim_3_termination_bound :
    (∀ K, A.Feasible K → A.payoff K ≤ A.reducedPayoff K.pH K.pL ∧
      (A.payoff K = A.reducedPayoff K.pH K.pL ↔
        K.tL = A.θL ∧ K.tH = A.θL + (K.pL - K.pH) * (A.ν * A.Δ))) ∧
    ∀ pH pL, 0 ≤ pH → pH ≤ pL → pL ≤ 1 →
      A.Feasible ⟨A.θL + (pL - pH) * (A.ν * A.Δ), pH, A.θL, pL⟩ := by
  have hD := A.Δ_pos
  have hνD := mul_pos A.ν_pos hD
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  have em := A.mean_gt.2
  constructor
  · rintro K ⟨-, ⟨b1, -⟩, -, -, b2⟩
    have r1 : K.tH ≤ K.tL + (K.pL - K.pH) * (A.ν * A.Δ) := by linarith
    have r2 := mul_le_mul_of_nonneg_left r1 A.ν_pos.le
    have r3 := mul_nonneg hn.le b2
    have r4 : A.payoff K = A.reducedPayoff K.pH K.pL - (A.θL - K.tL) -
        A.ν * (K.tL + (K.pL - K.pH) * (A.ν * A.Δ) - K.tH) := by
      unfold payoff reducedPayoff; rw [em]; ring
    refine ⟨by rw [r4]; linarith, fun h => ?_, ?_⟩
    · rw [r4] at h
      have c1 : K.tL = A.θL := by linarith
      refine ⟨c1, ?_⟩
      rw [c1] at h r1
      exact le_antisymm r1 (le_of_mul_le_mul_left (by linarith) A.ν_pos)
    · rintro ⟨c1, c2⟩
      rw [r4, c1, c2]; ring
  · intro pH pL h1 h2 h3
    have m1 : (pL - pH) * (A.ν * A.Δ) ≤ 1 * (A.ν * A.Δ) :=
      mul_le_mul_of_nonneg_right (by linarith) hνD.le
    have m2 : A.ν * A.Δ ≤ 1 * A.Δ := mul_le_mul_of_nonneg_right A.ν_lt.le hD.le
    have m3 := mul_nonneg (sub_nonneg.2 (h2.trans h3)) hνD.le
    have m4 := mul_nonneg (sub_nonneg.2 h3) hνD.le
    have m5 : A.Δ = A.θH - A.θL := rfl
    refine ⟨⟨⟨h1, h2.trans h3⟩, h1.trans h2, h3⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only <;> linarith

/-- The reduced payoff as a function of the two probabilities. -/
theorem reducedPayoff_eq (pH pL : ℝ) : A.reducedPayoff pH pL =
    A.θL - A.F + A.ν * (A.mean - A.F) - pH * (A.ν * (A.mean - A.F)) -
      (1 - pL) * ((1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F))) := by
  have hn : 1 - A.ν ≠ 0 := (sub_pos.2 A.ν_lt).ne'
  have e : (1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F)) =
      A.ν ^ 2 * A.Δ - (1 - A.ν) * (A.θL - A.F) := by field_simp
  rw [e]; unfold reducedPayoff; ring

/-- **The optimal contract under (3.107)** (Laffont-Martimort, p. 134). If `θ - ν²/(1 - ν) Δθ - F <
0`, the optimal contract is unique: after a high profit the project is always refinanced (`p̄ = 0`),
after a low profit never (`p = 1`), with `t = θ` and `t̄ = θ + ν Δθ`. -/
theorem claim_3_termination_optimal_iff (h : A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0)
    {K : RefinanceContract} : IsBest A.Feasible A.payoff K ↔
      K = ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  obtain ⟨hb, hf⟩ := A.claim_3_termination_bound
  have hf0 := hf 0 1 le_rfl zero_le_one le_rfl
  rw [sub_zero, one_mul] at hf0
  have hv : A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ = A.reducedPayoff 0 1 :=
    (hb _ hf0).2.2 ⟨rfl, by simp only; ring⟩
  have k1 : 0 < A.ν * (A.mean - A.F) := mul_pos A.ν_pos (sub_pos.2 A.mean_gt.1)
  have k2 : 0 < (1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F)) :=
    mul_pos hn (by linarith)
  have hr : ∀ K, A.Feasible K → A.reducedPayoff K.pH K.pL ≤ A.reducedPayoff 0 1 ∧
      (A.reducedPayoff 0 1 ≤ A.reducedPayoff K.pH K.pL → K.pH = 0 ∧ K.pL = 1) := by
    rintro K ⟨⟨⟨a1, -⟩, -, a2⟩, -⟩
    rw [reducedPayoff_eq, reducedPayoff_eq]
    have m1 := mul_nonneg a1 k1.le
    have m2 := mul_nonneg (sub_nonneg.2 a2) k2.le
    refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
    · by_contra hne
      have := mul_pos (lt_of_le_of_ne a1 (Ne.symm hne)) k1
      linarith
    · by_contra hne
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne a2 hne)) k2
      linarith
  constructor
  · intro hK
    have h1 := hK.2 _ hf0
    rw [hv] at h1
    obtain ⟨b1, b2⟩ := hb K hK.1
    obtain ⟨c1, c2⟩ := hr K hK.1
    obtain ⟨d1, d2⟩ := c2 (h1.trans b1)
    obtain ⟨d3, d4⟩ := b2.1 (le_antisymm b1 (c1.trans h1))
    rw [d1, d2, sub_zero, one_mul] at d4
    obtain ⟨a, b, c, d⟩ := K
    simp only at d1 d2 d3 d4
    rw [d1, d2, d3, d4]
  · rintro rfl
    refine ⟨hf0, fun K' hK' => ?_⟩
    rw [hv]; exact (hb K' hK').1.trans (hr K' hK').1

/-- If (3.107) holds with the reverse strict inequality, the project is always refinanced and the
repayment is `θ` after both reports: termination is then too costly for the lender. -/
theorem claim_3_termination_refinance (h : 0 < A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F)
    {K : RefinanceContract} : IsBest A.Feasible A.payoff K ↔ K = ⟨A.θL, 0, A.θL, 0⟩ := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  obtain ⟨hb, hf⟩ := A.claim_3_termination_bound
  have hf0 := hf 0 0 le_rfl le_rfl zero_le_one
  rw [sub_zero, zero_mul, add_zero] at hf0
  have hv : A.payoff ⟨A.θL, 0, A.θL, 0⟩ = A.reducedPayoff 0 0 :=
    (hb _ hf0).2.2 ⟨rfl, by simp only; ring⟩
  have k1 : 0 < A.ν * (A.mean - A.F) := mul_pos A.ν_pos (sub_pos.2 A.mean_gt.1)
  have k2 : 0 < (1 - A.ν) * ((A.θL - A.F) - A.ν ^ 2 / (1 - A.ν) * A.Δ) :=
    mul_pos hn (by linarith)
  have hr : ∀ K, A.Feasible K → A.reducedPayoff K.pH K.pL ≤ A.reducedPayoff 0 0 ∧
      (A.reducedPayoff 0 0 ≤ A.reducedPayoff K.pH K.pL → K.pH = 0 ∧ K.pL = 0) := by
    rintro K ⟨⟨⟨a1, -⟩, a2, -⟩, -⟩
    rw [reducedPayoff_eq, reducedPayoff_eq]
    have m1 := mul_nonneg a1 k1.le
    have m2 := mul_nonneg a2 k2.le
    refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
    · by_contra hne
      have := mul_pos (lt_of_le_of_ne a1 (Ne.symm hne)) k1
      linarith
    · by_contra hne
      have := mul_pos (lt_of_le_of_ne a2 (Ne.symm hne)) k2
      linarith
  constructor
  · intro hK
    have h1 := hK.2 _ hf0
    rw [hv] at h1
    obtain ⟨b1, b2⟩ := hb K hK.1
    obtain ⟨c1, c2⟩ := hr K hK.1
    obtain ⟨d1, d2⟩ := c2 (h1.trans b1)
    obtain ⟨d3, d4⟩ := b2.1 (le_antisymm b1 (c1.trans h1))
    rw [d1, d2, sub_zero, zero_mul, add_zero] at d4
    obtain ⟨a, b, c, d⟩ := K
    simp only at d1 d2 d3 d4
    rw [d1, d2, d3, d4]
  · rintro rfl
    refine ⟨hf0, fun K' hK' => ?_⟩
    rw [hv]; exact (hb K' hK').1.trans (hr K' hK').1

/-- **Which constraints bind** (Laffont-Martimort, p. 134), corrected. At the optimal contract under
(3.107) the constraints (3.101), (3.106) bind, but so do (3.102) and (3.104); (3.103) and (3.105)
are slack. -/
theorem claim_3_termination_binding : let K : RefinanceContract := ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩
    (A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) = A.θH - K.tL + (1 - K.pL) * (A.ν * A.Δ) ∧
      A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ) = A.θL - K.tH + (1 - K.pH) * (A.ν * A.Δ)) ∧
    (A.θL - K.tL + (1 - K.pL) * (A.ν * A.Δ) = 0 ∧ A.θL - K.tL = 0) ∧
    0 < A.θH - K.tH + (1 - K.pH) * (A.ν * A.Δ) ∧ 0 < A.θH - K.tH := by
  have hD := A.Δ_pos
  have hνD := mul_pos A.ν_pos hD
  have m2 : A.ν * A.Δ < 1 * A.Δ := mul_lt_mul_of_pos_right A.ν_lt hD
  have m5 : A.Δ = A.θH - A.θL := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- **Verifiable profits** (Laffont-Martimort, p. 135). If the lender observes the profits and can
only take what the borrower has, `t̄ ≤ θ̄`, `t ≤ θ`, so that a refinanced project yields the
expected profit in the second period, his payoff is at most `V^FB = 2 (ν θ̄ + (1 - ν) θ - F)`, which
is attained. -/
theorem claim_3_termination_firstBest :
    (∀ K : RefinanceContract, 0 ≤ K.pH → 0 ≤ K.pL → K.tH ≤ A.θH → K.tL ≤ A.θL →
      A.ν * (K.tH + (1 - K.pH) * (A.mean - A.F)) +
        (1 - A.ν) * (K.tL + (1 - K.pL) * (A.mean - A.F)) - A.F ≤ 2 * (A.mean - A.F)) ∧
    A.ν * (A.θH + (1 - 0) * (A.mean - A.F)) +
        (1 - A.ν) * (A.θL + (1 - 0) * (A.mean - A.F)) - A.F = 2 * (A.mean - A.F) := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  have hm := sub_pos.2 A.mean_gt.1
  have e : A.mean = A.ν * A.θH + (1 - A.ν) * A.θL := rfl
  refine ⟨fun K h1 h2 h3 h4 => ?_, by rw [e]; ring⟩
  have a1 := mul_le_mul_of_nonneg_left h3 A.ν_pos.le
  have a2 := mul_le_mul_of_nonneg_left h4 hn.le
  have a3 := mul_nonneg A.ν_pos.le (mul_nonneg h1 hm.le)
  have a4 := mul_nonneg hn.le (mul_nonneg h2 hm.le)
  linarith

/-- **The value of the relationship** (Laffont-Martimort, pp. 134-135), corrected. Under (3.107) the
lender's payoff is `V^SB = (θ - F) + ν (ν θ̄ + (1 - ν) θ - F)`. It is lower than `V^FB` and higher
than `2 (θ - F)`, the payoff from asking for `θ` in both periods. -/
theorem claim_3_termination_values (h : A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0) :
    A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ = A.θL - A.F + A.ν * (A.mean - A.F) ∧
    A.payoff ⟨A.θL, 0, A.θL, 0⟩ = 2 * (A.θL - A.F) ∧
    A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ < 2 * (A.mean - A.F) ∧
    2 * (A.θL - A.F) < A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ := by
  have hn : 0 < 1 - A.ν := sub_pos.2 A.ν_lt
  obtain ⟨m1, m2⟩ := A.mean_gt
  have hνD := mul_pos A.ν_pos A.Δ_pos
  have e1 : A.payoff ⟨A.θL + A.ν * A.Δ, 0, A.θL, 1⟩ = A.θL - A.F + A.ν * (A.mean - A.F) := by
    unfold payoff; simp only; rw [m2]; ring
  have k2 := mul_pos hn (show 0 < A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F) by linarith)
  have e : (1 - A.ν) * (A.ν ^ 2 / (1 - A.ν) * A.Δ - (A.θL - A.F)) =
      A.ν ^ 2 * A.Δ - (1 - A.ν) * (A.θL - A.F) := by field_simp
  have k3 := mul_lt_mul_of_pos_right A.ν_lt (sub_pos.2 m1)
  refine ⟨e1, ?_, ?_, ?_⟩
  · unfold payoff; ring
  · rw [e1]; linarith
  · rw [e1, m2]; rw [e] at k2; linarith

/-- **The printed value of `V^SB` is false** (Laffont-Martimort, p. 134): with profits 2 and 6,
`ν = 1/2` and `F = 1`, (3.107) holds and the optimal payoff is `5/2`, not
`ν θ̄ + (1 - ν) θ - F + θ - F = 4`. -/
theorem claim_3_termination_value_printed_false : ∃ A : RefinanceModel,
    A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0 ∧
    (∃ K, IsBest A.Feasible A.payoff K) ∧
    ∀ K, IsBest A.Feasible A.payoff K → A.payoff K = 5 / 2 ∧ A.mean - A.F + (A.θL - A.F) = 4 := by
  let A : RefinanceModel := ⟨2, 6, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h : A.θL - A.ν ^ 2 / (1 - A.ν) * A.Δ - A.F < 0 := by norm_num [A, Δ]
  refine ⟨A, h, ⟨_, (A.claim_3_termination_optimal_iff h).2 rfl⟩, fun K hK => ?_⟩
  rw [(A.claim_3_termination_optimal_iff h).1 hK, (A.claim_3_termination_values h).1]
  constructor <;> norm_num [A, mean]

end RefinanceModel

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Redistribution under adverse selection: Proposition 3.7

Laffont and Martimort, Section 3.8 (pp. 135-138). A government maximises `ν G(U) + (1 - ν) G(Ū)` for
a strictly increasing and strictly concave `G`, subject to the budget constraint (3.109) with a
fixed spending `g` (footnote 11), and under asymmetric information to (3.112) and (3.113).

* `claim_3_redistribution_firstBest`: (3.110), (3.111); `claim_3_redistribution_violated`: the first
  best violates (3.112).
* `proposition_3_7`: existence and uniqueness of the second best, `q = q*`, `0 < q̄ < q̄*`, both
  (3.109) and (3.112) bind, (3.113) is slack, the wedge `U > Ū`, and (3.119).
* `equation_3_114`: the multipliers (3.114)-(3.118), both positive.
* `equation_3_120`: the approximation for small `Δθ`, as a limit:
  `(S'(q̄) - θ̄)/Δθ² → -ν (G''(U*)/G'(U*)) q̄*` along any sequence of economies with `Δθ → 0`.

`G` has the normalisation `G(0) = 0` of `UtilityFn`, which does not matter. The assumption `q̄* > 0`
is needed for a distortion. Correction: on p. 137, "`Ū > U` is necessary to satisfy (3.112)" should
read `U > Ū`. In (3.120) the output on the right-hand side is replaced by its limit `q̄*`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open scoped Topology

/-- The production surplus net of the fixed spending, the left-hand side of (3.109) minus `g`. -/
def netProduct (B : BasicModel) (g qe qi : ℝ) : ℝ :=
  B.ν * (B.S qe - B.θL * qe) + (1 - B.ν) * (B.S qi - B.θH * qi) - g

/-- Nonnegative outputs and the budget constraint (3.109). -/
def BudgetFeasible (B : BasicModel) (g : ℝ) (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ B.ν * K.Ue + (1 - B.ν) * K.Ui ≤ netProduct B g K.qe K.qi

/-- (3.109) together with the incentive constraints (3.112), (3.113). -/
def RedistributionFeasible (B : BasicModel) (g : ℝ) (K : RentContract ℝ) : Prop :=
  BudgetFeasible B g K ∧ B.Δθ * K.qi ≤ K.Ue - K.Ui ∧ -(B.Δθ * K.qe) ≤ K.Ui - K.Ue

/-- The social objective. -/
def socialValue (B : BasicModel) (G : ℝ → ℝ) (K : RentContract ℝ) : ℝ :=
  B.ν * G K.Ue + (1 - B.ν) * G K.Ui

variable {B : BasicModel} {G G' : ℝ → ℝ} {g : ℝ}

/-- (3.108) and (3.109) are the same constraint. -/
theorem equation_3_109 (qe qi te ti : ℝ) :
    B.ν * te + (1 - B.ν) * ti + g ≤ B.ν * B.S qe + (1 - B.ν) * B.S qi ↔
      B.ν * (te - B.θL * qe) + (1 - B.ν) * (ti - B.θH * qi) ≤ netProduct B g qe qi := by
  unfold netProduct
  constructor <;> intro h <;> linarith

theorem netProduct_le {qe qi : ℝ} (h1 : 0 ≤ qe) (h2 : 0 ≤ qi) :
    netProduct B g qe qi ≤ netProduct B g B.qL B.qH ∧
      (netProduct B g qe qi = netProduct B g B.qL B.qH → qe = B.qL ∧ qi = B.qH) := by
  have a := mul_le_mul_of_nonneg_left (B.qL_spec.2 qe h1) B.ν_pos.le
  have b := mul_le_mul_of_nonneg_left (B.qH_spec.2 qi h2) B.one_sub_ν_pos.le
  simp only at a b
  unfold netProduct
  refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
  · by_contra hne
    have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec h1 hne) B.ν_pos
    linarith
  · by_contra hne
    have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec h2 hne)
      B.one_sub_ν_pos
    linarith

/-- **Complete information, (3.110) and (3.111)** (Laffont-Martimort, p. 136). The optimal
redistribution is unique: first-best outputs, and every type gets `U* = E(S(q*) - θ q*) - g`. -/
theorem claim_3_redistribution_firstBest (hG : UtilityFn G G') {K : RentContract ℝ} :
    IsBest (BudgetFeasible B g) (socialValue B G) K ↔
      K = ⟨netProduct B g B.qL B.qH, B.qL, netProduct B g B.qL B.qH, B.qH⟩ := by
  set U := netProduct B g B.qL B.qH with hU
  have hf : BudgetFeasible B g ⟨U, B.qL, U, B.qH⟩ :=
    ⟨⟨B.qL_nonneg, B.qH_nonneg⟩, by simp only; rw [← hU]; linarith⟩
  have hv : socialValue B G ⟨U, B.qL, U, B.qH⟩ = G U := by unfold socialValue; ring
  have bound : ∀ K, BudgetFeasible B g K → socialValue B G K ≤ G U ∧
      (G U ≤ socialValue B G K → K = ⟨U, B.qL, U, B.qH⟩) := by
    rintro ⟨Ue, x, Ui, y⟩ ⟨⟨h1, h2⟩, h3⟩
    simp only at h1 h2 h3
    obtain ⟨n1, n2⟩ := netProduct_le (B := B) (g := g) h1 h2
    have j := hG.jensen B.ν_pos B.ν_lt Ue Ui
    have m := hG.strictMono.monotone (h3.trans n1)
    unfold socialValue
    simp only
    refine ⟨j.1.trans m, fun he => ?_⟩
    have c1 : Ue = Ui := by
      by_contra hne
      exact absurd (he.trans_lt (j.2 hne)) (not_lt.2 m)
    subst c1
    have c2 : U ≤ Ue := hG.strictMono.le_iff_le.1 (by linarith)
    have c3 : netProduct B g x y = U := le_antisymm n1 (by linarith)
    obtain ⟨rfl, rfl⟩ := n2 c3
    have c4 : Ue = U := le_antisymm (by linarith) c2
    rw [c4]
  constructor
  · intro hK
    have := hK.2 _ hf
    rw [hv] at this
    exact (bound K hK.1).2 this
  · rintro rfl
    exact ⟨hf, fun K' hK' => by rw [hv]; exact (bound K' hK').1⟩

/-- The first best violates the efficient type's incentive constraint (3.112) if `q̄* > 0`
(Laffont-Martimort, p. 136). -/
theorem claim_3_redistribution_violated (hG : UtilityFn G G') (hH : 0 < B.qH) {K : RentContract ℝ}
    (hK : IsBest (BudgetFeasible B g) (socialValue B G) K) : K.Ue - K.Ui < B.Δθ * K.qi := by
  rw [(claim_3_redistribution_firstBest hG).1 hK]
  simp only
  rw [sub_self]
  exact mul_pos B.Δθ_pos hH

/-- A larger nonnegative spread of utilities with the same mean lowers the objective. -/
theorem spreadUtility_strictAnti (hG : UtilityFn G G') {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) {d e m : ℝ}
    (hd : 0 ≤ d) (hde : d < e) : spreadUtility ν G e m < spreadUtility ν G d m := by
  have hn := sub_pos.2 h1
  have he := sub_pos.2 hde
  have a := mul_lt_mul_of_pos_left (hG.lt_tangent (q := m + (1 - ν) * d) (x := m + (1 - ν) * e)
    (by have := mul_pos hn he; intro h; linarith)) h0
  have b := mul_lt_mul_of_pos_left (hG.lt_tangent (q := m - ν * d) (x := m - ν * e)
    (by have := mul_pos h0 he; intro h; linarith)) hn
  have c : G' (m + (1 - ν) * d) ≤ G' (m - ν * d) := hG.anti.antitone (by linarith)
  have d' := mul_le_mul_of_nonneg_left c (mul_pos (mul_pos h0 hn) he).le
  unfold spreadUtility
  linarith

/-- The value of the inefficient type's output `y` when (3.109) and (3.112) bind and `q = q*`. -/
noncomputable def redistributionValue (B : BasicModel) (G : ℝ → ℝ) (g y : ℝ) : ℝ :=
  spreadUtility B.ν G (B.Δθ * y) (netProduct B g B.qL y)

/-- The contract with `q = q*`, output `y` and binding constraints (3.109), (3.112). -/
noncomputable def redistributionMenu (B : BasicModel) (g y : ℝ) : RentContract ℝ :=
  ⟨netProduct B g B.qL y + (1 - B.ν) * (B.Δθ * y), B.qL,
    netProduct B g B.qL y - B.ν * (B.Δθ * y), y⟩

/-- Every incentive-feasible policy is dominated by the policy with the same `q̄`, `q = q*` and
binding constraints. -/
theorem redistribution_bound (hG : UtilityFn G G') {K : RentContract ℝ}
    (hK : RedistributionFeasible B g K) :
    socialValue B G K ≤ redistributionValue B G g K.qi ∧
      (redistributionValue B G g K.qi ≤ socialValue B G K → K = redistributionMenu B g K.qi) := by
  obtain ⟨Ue, x, Ui, y⟩ := K
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, -⟩ := hK
  simp only at h1 h2 h3 h4
  have hν := B.ν_pos
  have hy := mul_nonneg B.Δθ_pos.le h2
  have e : socialValue B G ⟨Ue, x, Ui, y⟩ =
      spreadUtility B.ν G (Ue - Ui) (B.ν * Ue + (1 - B.ν) * Ui) := by
    unfold socialValue spreadUtility
    rw [show B.ν * Ue + (1 - B.ν) * Ui + (1 - B.ν) * (Ue - Ui) = Ue by ring,
      show B.ν * Ue + (1 - B.ν) * Ui - B.ν * (Ue - Ui) = Ui by ring]
  have hx := mul_le_mul_of_nonneg_left (B.qL_spec.2 x h1) hν.le
  simp only at hx
  have hN : netProduct B g x y ≤ netProduct B g B.qL y := by unfold netProduct; linarith
  have hm := hG.spreadUtility_strictMono hν B.ν_lt
  have s1 : spreadUtility B.ν G (Ue - Ui) (B.ν * Ue + (1 - B.ν) * Ui) ≤
      spreadUtility B.ν G (Ue - Ui) (netProduct B g B.qL y) :=
    (hm _).monotone (h3.trans hN)
  have s2 : spreadUtility B.ν G (Ue - Ui) (netProduct B g B.qL y) ≤
      spreadUtility B.ν G (B.Δθ * y) (netProduct B g B.qL y) := by
    rcases h4.lt_or_eq with h | h
    · exact (spreadUtility_strictAnti hG hν B.ν_lt hy h).le
    · rw [h]
  rw [e]
  unfold redistributionValue
  refine ⟨s1.trans s2, fun he => ?_⟩
  simp only at he
  have c1 : B.Δθ * y = Ue - Ui := by
    by_contra hne
    have := spreadUtility_strictAnti hG hν B.ν_lt hy (lt_of_le_of_ne h4 hne)
      (m := netProduct B g B.qL y)
    linarith
  have c2 : B.ν * Ue + (1 - B.ν) * Ui = netProduct B g B.qL y := by
    by_contra hne
    have := hm (Ue - Ui) (lt_of_le_of_ne (h3.trans hN) hne)
    linarith
  have c3 : x = B.qL := by
    by_contra hne
    have := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qL_spec h1 hne) hν
    have h5 : netProduct B g x y < netProduct B g B.qL y := by unfold netProduct; linarith
    linarith
  unfold redistributionMenu
  simp only
  rw [← c2, c1, c3]
  congr 1 <;> ring

theorem redistributionMenu_spec {y : ℝ} (hy : 0 ≤ y) (hyH : y ≤ B.qH) :
    RedistributionFeasible B g (redistributionMenu B g y) ∧
      socialValue B G (redistributionMenu B g y) = redistributionValue B G g y := by
  refine ⟨⟨⟨⟨B.qL_nonneg, hy⟩, ?_⟩, ?_, ?_⟩, rfl⟩
  · simp only [redistributionMenu]; linarith
  · simp only [redistributionMenu]; linarith
  · have := mul_le_mul_of_nonneg_left
      (hyH.trans (BasicModel.claim_2_firstBest_order (M := B)).1) B.Δθ_pos.le
    simp only [redistributionMenu]; linarith

/-- Outputs above `q̄*` are worse than `q̄*`. -/
theorem redistributionValue_cut (hG : UtilityFn G G') {y : ℝ} (hy : B.qH < y) :
    redistributionValue B G g y < redistributionValue B G g B.qH := by
  have hν := B.ν_pos
  have a := mul_lt_mul_of_pos_left (conc_strict B.surplus.concaveFn B.qH_spec
    (B.qH_nonneg.trans hy.le) hy.ne') B.one_sub_ν_pos
  have h1 : netProduct B g B.qL y < netProduct B g B.qL B.qH := by unfold netProduct; linarith
  exact (spreadUtility_strictAnti hG hν B.ν_lt (mul_nonneg B.Δθ_pos.le B.qH_nonneg)
    (mul_lt_mul_of_pos_left hy B.Δθ_pos)).trans
      (hG.spreadUtility_strictMono hν B.ν_lt _ h1)

/-- The derivative of the reduced objective. -/
theorem redistributionValue_deriv (hG : UtilityFn G G') {y : ℝ} (hy : 0 < y) :
    HasDerivAt (redistributionValue B G g) ((1 - B.ν) * ((B.S' y - B.θH) *
      (B.ν * G' (redistributionMenu B g y).Ue + (1 - B.ν) * G' (redistributionMenu B g y).Ui) -
        B.ν * B.Δθ * (G' (redistributionMenu B g y).Ui - G' (redistributionMenu B g y).Ue))) y := by
  have d0 : HasDerivAt (fun y => netProduct B g B.qL y) ((1 - B.ν) * (B.S' y - B.θH)) y :=
    ((((B.surplus.concaveFn.sub_linear B.θH).deriv y hy).const_mul (1 - B.ν)).const_add
      _).sub_const g
  have d1 : HasDerivAt (fun y => B.Δθ * y) B.Δθ y := by
    simpa using (hasDerivAt_id' y).const_mul B.Δθ
  have d2 := (hG.deriv _).comp y (d0.add (d1.const_mul (1 - B.ν)))
  have d3 := (hG.deriv _).comp y (d0.sub (d1.const_mul B.ν))
  refine ((d2.const_mul B.ν).add (d3.const_mul (1 - B.ν))).congr_deriv ?_
  change B.ν * (G' (redistributionMenu B g y).Ue * _) +
    (1 - B.ν) * (G' (redistributionMenu B g y).Ui * _) = _
  ring

/-- If `q̄* > 0`, shutting down the inefficient type is not optimal. -/
theorem redistributionValue_pos (hG : UtilityFn G G') (hH : 0 < B.qH) :
    ∃ y, 0 < y ∧ y < B.qH ∧ redistributionValue B G g 0 < redistributionValue B G g y := by
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have hD := B.Δθ_pos
  set κ := (B.S B.qH - B.θH * B.qH) / B.qH with hκ
  have hW : 0 < B.S B.qH - B.θH * B.qH := by
    have := conc_strict B.surplus.concaveFn B.qH_spec le_rfl hH.ne
    simpa [B.surplus.zero] using this
  have k0 : 0 < κ := div_pos hW hH
  set m := netProduct B g B.qL 0 with hm
  let H : ℝ → ℝ := fun y => B.ν * G (m + (1 - B.ν) * (κ + B.Δθ) * y) +
    (1 - B.ν) * G (m + ((1 - B.ν) * κ - B.ν * B.Δθ) * y)
  have hH0 : H 0 = redistributionValue B G g 0 := by
    simp only [H, redistributionValue, spreadUtility, mul_zero, add_zero, sub_zero]; rw [hm]
  have hd : HasDerivAt H ((1 - B.ν) * κ * G' m) 0 := by
    have a : ∀ k : ℝ, HasDerivAt (fun y => G (m + k * y)) (G' m * k) 0 := fun k => by
      have h1 : HasDerivAt (fun y : ℝ => m + k * y) k 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul k).const_add m
      have h2 := (hG.deriv (m + k * 0)).comp 0 h1
      rw [mul_zero, add_zero] at h2
      exact h2
    refine (((a _).const_mul B.ν).add ((a _).const_mul (1 - B.ν))).congr_deriv ?_
    ring
  have hpos : 0 < (1 - B.ν) * κ * G' m := mul_pos (mul_pos hn k0) (hG.pos m)
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
  obtain ⟨y, h3, h4⟩ := ((h1.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hH)).exists
  rw [slope_def_field, sub_zero] at h3
  have h5 : H 0 < H y := sub_pos.1 ((div_pos_iff_of_pos_right h4.1).1 h3)
  refine ⟨y, h4.1, h4.2, ?_⟩
  rw [← hH0]
  refine h5.trans_le ?_
  -- concavity: the net surplus at `y` is at least `κ y`
  have h6 : κ * y ≤ B.S y - B.θH * y := by
    have a3 := (B.surplus.concaveFn.sub_linear B.θH).strictConcaveOn.concaveOn.2 hH.le
      (Set.self_mem_Ici (a := (0 : ℝ))) (show 0 ≤ y / B.qH from div_nonneg h4.1.le hH.le)
      (sub_nonneg.2 ((div_le_one hH).2 h4.2.le)) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, B.surplus.zero, sub_zero] at a3
    rw [div_mul_cancel₀ _ hH.ne'] at a3
    calc κ * y = y / B.qH * (B.S B.qH - B.θH * B.qH) := by rw [hκ]; ring
      _ ≤ _ := a3
  have h7 : m + (1 - B.ν) * (κ * y) ≤ netProduct B g B.qL y := by
    have := mul_le_mul_of_nonneg_left h6 hn.le
    rw [hm]; unfold netProduct; rw [B.surplus.zero]; linarith
  refine le_trans (le_of_eq ?_)
    ((hG.spreadUtility_strictMono hν B.ν_lt (B.Δθ * y)).monotone h7)
  simp only [H, spreadUtility]
  congr 3 <;> ring

/-- Two different optimal policies would have a better average, by strict concavity of `S` and `G`.
-/
theorem redistribution_unique (hG : UtilityFn G G') {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hmy : ∀ x, 0 ≤ x → redistributionValue B G g x ≤ redistributionValue B G g y)
    (he : redistributionValue B G g z = redistributionValue B G g y) : y = z := by
  by_contra hne
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have h1 := (B.surplus.concaveFn.sub_linear B.θH).strictConcaveOn.2 hy hz hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  set w := 1 / 2 * y + 1 / 2 * z with hw
  have hw0 : 0 ≤ w := by positivity
  have h2 : 1 / 2 * netProduct B g B.qL y + 1 / 2 * netProduct B g B.qL z <
      netProduct B g B.qL w := by
    have := mul_lt_mul_of_pos_left h1 hn
    unfold netProduct; linarith
  have h3 := hG.spreadUtility_strictMono hν B.ν_lt (B.Δθ * w) h2
  have hc := hG.strictConcaveOn.concaveOn
  have mid : ∀ a b, 1 / 2 * G a + 1 / 2 * G b ≤ G (1 / 2 * a + 1 / 2 * b) := fun a b => by
    have := hc.2 (Set.mem_univ a) (Set.mem_univ b) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simpa only [smul_eq_mul] using this
  have m1 := mul_le_mul_of_nonneg_left (mid (netProduct B g B.qL y + (1 - B.ν) * (B.Δθ * y))
    (netProduct B g B.qL z + (1 - B.ν) * (B.Δθ * z))) hν.le
  have m2 := mul_le_mul_of_nonneg_left (mid (netProduct B g B.qL y - B.ν * (B.Δθ * y))
    (netProduct B g B.qL z - B.ν * (B.Δθ * z))) hn.le
  have h4 : 1 / 2 * redistributionValue B G g y + 1 / 2 * redistributionValue B G g z ≤
      spreadUtility B.ν G (B.Δθ * w) (1 / 2 * netProduct B g B.qL y +
        1 / 2 * netProduct B g B.qL z) := by
    unfold redistributionValue spreadUtility
    rw [show 1 / 2 * netProduct B g B.qL y + 1 / 2 * netProduct B g B.qL z +
        (1 - B.ν) * (B.Δθ * w) = 1 / 2 * (netProduct B g B.qL y + (1 - B.ν) * (B.Δθ * y)) +
          1 / 2 * (netProduct B g B.qL z + (1 - B.ν) * (B.Δθ * z)) by rw [hw]; ring,
      show 1 / 2 * netProduct B g B.qL y + 1 / 2 * netProduct B g B.qL z -
        B.ν * (B.Δθ * w) = 1 / 2 * (netProduct B g B.qL y - B.ν * (B.Δθ * y)) +
          1 / 2 * (netProduct B g B.qL z - B.ν * (B.Δθ * z)) by rw [hw]; ring]
    linarith
  have h5 := hmy w hw0
  have h6 : spreadUtility B.ν G (B.Δθ * w) (netProduct B g B.qL w) =
    redistributionValue B G g w := rfl
  rw [h6] at h3
  linarith

/-- **Proposition 3.7, with (3.119)** (Laffont-Martimort, p. 137). If `q̄* > 0`, the optimal
redistributive policy under asymmetric information exists and is unique. It has `q = q*`, a downward
distortion `0 < q̄ < q̄*` given by (3.119), and a positive wedge `U > Ū`; the budget constraint and
(3.112) bind, and the inefficient type's incentive constraint (3.113) is slack. -/
theorem proposition_3_7 (hG : UtilityFn G G') (hH : 0 < B.qH) :
    ∃ K, (∀ K', IsBest (RedistributionFeasible B g) (socialValue B G) K' ↔ K' = K) ∧
      (K.qe = B.qL ∧ 0 < K.qi ∧ K.qi < B.qH) ∧ K.Ui < K.Ue ∧
      B.S' K.qi = B.θH + B.ν * ((G' K.Ui - G' K.Ue) /
        (B.ν * G' K.Ue + (1 - B.ν) * G' K.Ui)) * B.Δθ ∧
      (B.ν * K.Ue + (1 - B.ν) * K.Ui = netProduct B g K.qe K.qi ∧ K.Ue - K.Ui = B.Δθ * K.qi) ∧
      -(B.Δθ * K.qe) < K.Ui - K.Ue := by
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have hD := B.Δθ_pos
  have hcont : ContinuousOn (redistributionValue B G g) (Set.Icc 0 B.qH) := by
    have h1 : ContinuousOn (fun y => netProduct B g B.qL y) (Set.Icc 0 B.qH) := by
      unfold netProduct
      exact (continuousOn_const.add (continuousOn_const.mul
        ((B.surplus.concaveFn.cont.mono fun x hx => hx.1).sub (by fun_prop)))).sub
          continuousOn_const
    unfold redistributionValue spreadUtility
    exact (continuousOn_const.mul (hG.continuous.comp_continuousOn (h1.add (by fun_prop)))).add
      (continuousOn_const.mul (hG.continuous.comp_continuousOn (h1.sub (by fun_prop))))
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, B.qH_nonneg⟩ hcont
  have hglob : ∀ x, 0 ≤ x → redistributionValue B G g x ≤ redistributionValue B G g y := by
    intro x hx
    rcases le_or_gt x B.qH with h | h
    · exact hmax (a := x) ⟨hx, h⟩
    · exact (redistributionValue_cut hG h).le.trans (hmax (a := B.qH) ⟨B.qH_nonneg, le_rfl⟩)
  have hy0 : 0 < y := by
    refine lt_of_le_of_ne hy.1 fun h => ?_
    obtain ⟨z, z0, -, hz⟩ := redistributionValue_pos (g := g) hG hH
    rw [h] at hz
    exact absurd (hglob z z0.le) (not_le.2 hz)
  have hwedge : (redistributionMenu B g y).Ui < (redistributionMenu B g y).Ue := by
    have := mul_pos hD hy0
    simp only [redistributionMenu]; linarith
  have hfoc : (B.S' y - B.θH) * (B.ν * G' (redistributionMenu B g y).Ue +
      (1 - B.ν) * G' (redistributionMenu B g y).Ui) =
        B.ν * B.Δθ * (G' (redistributionMenu B g y).Ui - G' (redistributionMenu B g y).Ue) := by
    have hl : IsLocalMax (redistributionValue B G g) y := by
      filter_upwards [Ioi_mem_nhds hy0] with x hx using hglob x (le_of_lt hx)
    have := hl.hasDerivAt_eq_zero (redistributionValue_deriv hG hy0)
    have := (mul_eq_zero.1 this).resolve_left hn.ne'
    linarith
  have hden : 0 < B.ν * G' (redistributionMenu B g y).Ue +
      (1 - B.ν) * G' (redistributionMenu B g y).Ui :=
    add_pos (mul_pos hν (hG.pos _)) (mul_pos hn (hG.pos _))
  have hdif := sub_pos.2 (hG.anti hwedge)
  have h119 : B.S' y = B.θH + B.ν * ((G' (redistributionMenu B g y).Ui -
      G' (redistributionMenu B g y).Ue) / (B.ν * G' (redistributionMenu B g y).Ue +
        (1 - B.ν) * G' (redistributionMenu B g y).Ui)) * B.Δθ := by
    have : B.S' y - B.θH = B.ν * B.Δθ * (G' (redistributionMenu B g y).Ui -
        G' (redistributionMenu B g y).Ue) / (B.ν * G' (redistributionMenu B g y).Ue +
          (1 - B.ν) * G' (redistributionMenu B g y).Ui) := (eq_div_iff hden.ne').2 hfoc
    rw [show B.S' y = B.S' y - B.θH + B.θH by ring, this]; ring
  have hyH : y < B.qH := by
    refine conc_strictAnti B.surplus.concaveFn ?_ B.qH_spec
      ((conc_iff_foc B.surplus.concaveFn hy0).2 rfl) hH
    rw [h119]
    have := mul_pos (mul_pos hν (div_pos hdif hden)) hD
    linarith
  obtain ⟨hf, hv⟩ := redistributionMenu_spec (G := G) (g := g) hy0.le hyH.le
  refine ⟨redistributionMenu B g y, fun K' => ⟨fun hK' => ?_, ?_⟩, ⟨rfl, hy0, hyH⟩, hwedge, h119,
    ⟨?_, ?_⟩, ?_⟩
  · have h1 := hK'.2 _ hf
    rw [hv] at h1
    obtain ⟨b1, b2⟩ := redistribution_bound hG hK'.1
    have h2 := hglob K'.qi hK'.1.1.1.2
    have h4 := redistribution_unique hG hy0.le hK'.1.1.1.2 hglob
      (le_antisymm h2 (h1.trans b1))
    rw [b2 (h2.trans h1), ← h4]
  · rintro rfl
    refine ⟨hf, fun K'' hK'' => ?_⟩
    rw [hv]
    exact (redistribution_bound hG hK'').1.trans (hglob _ hK''.1.1.2)
  · simp only [redistributionMenu]; ring
  · simp only [redistributionMenu]; ring
  · have := mul_lt_mul_of_pos_left
      (hyH.trans_le (BasicModel.claim_2_firstBest_order (M := B)).1) hD
    simp only [redistributionMenu]; linarith

/-- **The multipliers, (3.114)-(3.118)** (Laffont-Martimort, p. 137). At the optimal policy the
numbers `μ` of (3.116) and `l` of (3.117) satisfy the first-order conditions (3.114), (3.115), both
are positive, and (3.118) holds. -/
theorem equation_3_114 (hG : UtilityFn G G') (hH : 0 < B.qH) {K : RentContract ℝ}
    (hK : IsBest (RedistributionFeasible B g) (socialValue B G) K) :
    ∃ μ l, 0 < μ ∧ 0 < l ∧ B.ν * G' K.Ue = μ * B.ν - l ∧ (1 - B.ν) * G' K.Ui = μ * (1 - B.ν) + l ∧
      μ = B.ν * G' K.Ue + (1 - B.ν) * G' K.Ui ∧ l = B.ν * (1 - B.ν) * (G' K.Ui - G' K.Ue) ∧
      B.S' K.qi = B.θH + l / ((1 - B.ν) * μ) * B.Δθ := by
  obtain ⟨K₀, h1, -, h3, h4, -⟩ := proposition_3_7 (B := B) (g := g) hG hH
  obtain rfl := (h1 K).1 hK
  have hν := B.ν_pos
  have hn := B.one_sub_ν_pos
  have hden : 0 < B.ν * G' K.Ue + (1 - B.ν) * G' K.Ui :=
    add_pos (mul_pos hν (hG.pos _)) (mul_pos hn (hG.pos _))
  refine ⟨_, _, hden, mul_pos (mul_pos hν hn) (sub_pos.2 (hG.anti h3)), by ring, by ring, rfl, rfl,
    ?_⟩
  rw [h4]; field_simp

/-- **(3.120)** (Laffont-Martimort, p. 138), as a limit theorem. Let `B n` be economies with the
same surplus `S`, probability `ν` and cost `θ̄` and with `Δθ_n → 0`, let `K n` be the optimal
policies, and let `G'` be strictly differentiable with derivative `G₂` at `U* = S(q̄*) - θ̄ q̄* - g`
(for instance, let `G` be twice continuously differentiable). Then `q̄_n → q̄*` and
`(S'(q̄_n) - θ̄)/Δθ_n² → -ν (G₂/G'(U*)) q̄*`. -/
theorem equation_3_120 (hG : UtilityFn G G') {S S' : ℝ → ℝ} {θ ν q G₂ : ℝ} {A : ℕ → BasicModel}
    (hS : ∀ n, (A n).S = S ∧ (A n).S' = S') (hθ : ∀ n, (A n).θH = θ ∧ (A n).ν = ν)
    (hq : OutputMax (fun x => S x - θ * x) q) (hq0 : 0 < q)
    (hD : Filter.Tendsto (fun n => (A n).Δθ) Filter.atTop (𝓝 0))
    (hG₂ : HasStrictDerivAt G' G₂ (S q - θ * q - g)) {K : ℕ → RentContract ℝ}
    (hK : ∀ n, IsBest (RedistributionFeasible (A n) g) (socialValue (A n) G) (K n)) :
    Filter.Tendsto (fun n => (K n).qi) Filter.atTop (𝓝 q) ∧
    Filter.Tendsto (fun n => (S' (K n).qi - θ) / (A n).Δθ ^ 2) Filter.atTop
      (𝓝 (-ν * (G₂ / G' (S q - θ * q - g)) * q)) := by
  have hc : ConcaveFn S S' := by have := (A 0).surplus.concaveFn; rwa [(hS 0).1, (hS 0).2] at this
  have hν0 : 0 < ν := by rw [← (hθ 0).2]; exact (A 0).ν_pos
  have hν1 : 0 < 1 - ν := by rw [← (hθ 0).2]; exact (A 0).one_sub_ν_pos
  have hqH : ∀ n, (A n).qH = q := fun n => by
    refine conc_eq (A n).surplus.concaveFn ?_
    rw [(hS n).1, (hθ n).1]; exact hq
  have P : ∀ n, (K n).qe = (A n).qL ∧ (0 < (K n).qi ∧ (K n).qi < q) ∧ (K n).Ui < (K n).Ue ∧
      S' (K n).qi = θ + ν * ((G' (K n).Ui - G' (K n).Ue) /
        (ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui)) * (A n).Δθ ∧
      ν * (K n).Ue + (1 - ν) * (K n).Ui = netProduct (A n) g (K n).qe (K n).qi ∧
        (K n).Ue - (K n).Ui = (A n).Δθ * (K n).qi := by
    intro n
    obtain ⟨K₀, h1, ⟨h2, h3, h4⟩, h5, h6, h7, -⟩ := proposition_3_7 (B := A n) (g := g) hG
      (by rw [hqH n]; exact hq0)
    obtain rfl := (h1 (K n)).1 (hK n)
    rw [(hS n).2, (hθ n).1, (hθ n).2] at h6
    rw [(hθ n).2] at h7
    rw [hqH n] at h4
    exact ⟨h2, ⟨h3, h4⟩, h5, h6, h7⟩
  have hDp : ∀ n, 0 < (A n).Δθ := fun n => (A n).Δθ_pos
  -- the marginal surplus tends to `θ`, hence the outputs tend to `q`
  have hS' : ∀ n, θ < S' (K n).qi ∧ S' (K n).qi ≤ θ + ν / (1 - ν) * (A n).Δθ := by
    intro n
    obtain ⟨-, ⟨h1, h2⟩, h3, h4, -⟩ := P n
    refine ⟨conc_deriv_gt hc hq h1 h2, ?_⟩
    rw [h4]
    have g1 := hG.pos (K n).Ue
    have g2 := hG.pos (K n).Ui
    have : (G' (K n).Ui - G' (K n).Ue) / (ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui) ≤
        1 / (1 - ν) := by
      rw [div_le_div_iff₀ (by positivity) hν1]
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hν0.le) (hDp n).le
    rw [mul_one_div] at this
    linarith
  have hlimS : Filter.Tendsto (fun n => S' (K n).qi) Filter.atTop (𝓝 θ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hS' n).1.le)
      fun n => (hS' n).2
    simpa using (hD.const_mul (ν / (1 - ν))).const_add θ
  have hlimq : Filter.Tendsto (fun n => (K n).qi) Filter.atTop (𝓝 q) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Filter.Eventually.of_forall fun n =>
      (P n).2.1.2.trans ha⟩
    rcases le_or_gt a 0 with h | h
    · exact Filter.Eventually.of_forall fun n => h.trans_lt (P n).2.1.1
    · filter_upwards [hlimS.eventually (gt_mem_nhds (conc_deriv_gt hc hq h ha))] with n hn
      exact (hc.anti.lt_iff_gt (P n).2.1.1 h).1 hn
  refine ⟨hlimq, ?_⟩
  -- the mean utility tends to `U*`
  have hW : ∀ n, S q - θ * q ≤ (A n).S (A n).qL - (A n).θL * (A n).qL ∧
      (A n).S (A n).qL - (A n).θL * (A n).qL ≤ S q - θ * q + (A n).Δθ * (A n).qL := by
    intro n
    have h1 := (A n).qL_spec.2 q hq.1
    have h2 := hq.2 (A n).qL (A n).qL_nonneg
    simp only at h1 h2
    have h3 : (A n).θL = θ - (A n).Δθ := by rw [← (hθ n).1]; unfold BasicModel.Δθ; ring
    rw [(hS n).1] at h1 ⊢
    rw [h3] at h1 ⊢
    have := mul_nonneg (hDp n).le hq.1
    constructor <;> linarith
  have hWlim : Filter.Tendsto (fun n => (A n).S (A n).qL - (A n).θL * (A n).qL) Filter.atTop
      (𝓝 (S q - θ * q)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n => S q - θ * q +
      (A n).Δθ * (A 0).qL) tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun n => (hW n).1) ?_
    · simpa using (hD.mul_const (A 0).qL).const_add (S q - θ * q)
    · filter_upwards [hD.eventually (gt_mem_nhds (hDp 0))] with n hn
      refine (hW n).2.trans ?_
      have h1 : (A n).qL ≤ (A 0).qL := by
        have a1 := (A n).qL_spec
        have a2 := (A 0).qL_spec
        rw [(hS n).1] at a1
        rw [(hS 0).1] at a2
        refine conc_anti hc ?_ a2 a1
        unfold BasicModel.Δθ at hn
        rw [(hθ n).1, (hθ 0).1] at hn
        linarith
      have := mul_le_mul_of_nonneg_left h1 (hDp n).le
      linarith
  have hSq : Filter.Tendsto (fun n => S (K n).qi) Filter.atTop (𝓝 (S q)) :=
    (hc.deriv q hq0).continuousAt.tendsto.comp hlimq
  have hmean : Filter.Tendsto (fun n => ν * (K n).Ue + (1 - ν) * (K n).Ui) Filter.atTop
      (𝓝 (S q - θ * q - g)) := by
    have h1 : Filter.Tendsto (fun n => ν * ((A n).S (A n).qL - (A n).θL * (A n).qL) +
        (1 - ν) * (S (K n).qi - θ * (K n).qi) - g) Filter.atTop
        (𝓝 (ν * (S q - θ * q) + (1 - ν) * (S q - θ * q) - g)) :=
      ((hWlim.const_mul ν).add ((hSq.sub (hlimq.const_mul θ)).const_mul (1 - ν))).sub_const g
    rw [show ν * (S q - θ * q) + (1 - ν) * (S q - θ * q) - g = S q - θ * q - g by ring] at h1
    refine h1.congr fun n => ?_
    obtain ⟨h2, -, -, -, h5, -⟩ := P n
    rw [h5, h2]
    unfold netProduct
    rw [(hθ n).2, (hθ n).1, (hS n).1]
  have hgap : Filter.Tendsto (fun n => (K n).Ue - (K n).Ui) Filter.atTop (𝓝 0) := by
    have := hD.mul hlimq
    rw [zero_mul] at this
    exact this.congr fun n => (P n).2.2.2.2.2.symm
  set U := S q - θ * q - g with hU
  have hUe : Filter.Tendsto (fun n => (K n).Ue) Filter.atTop (𝓝 U) := by
    have := hmean.add (hgap.const_mul (1 - ν))
    rw [mul_zero, add_zero] at this
    exact this.congr fun n => by ring
  have hUi : Filter.Tendsto (fun n => (K n).Ui) Filter.atTop (𝓝 U) := by
    have := hmean.sub (hgap.const_mul ν)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun n => by ring
  have hslope : Filter.Tendsto (fun n => (G' (K n).Ui - G' (K n).Ue) / ((K n).Ui - (K n).Ue))
      Filter.atTop (𝓝 G₂) := by
    have h1 := hG₂.hasStrictFDerivAt.isLittleO.tendsto_div_nhds_zero.comp
      (show Filter.Tendsto (fun n => ((K n).Ui, (K n).Ue)) Filter.atTop (𝓝 (U, U)) from
        hUi.prodMk_nhds hUe)
    have h2 := h1.add_const G₂
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    have h3 : (K n).Ui - (K n).Ue ≠ 0 := (sub_neg.2 (P n).2.2.1).ne
    simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    field_simp
    ring
  have hGc : ContinuousAt G' U := hG₂.hasDerivAt.continuousAt
  have hden : Filter.Tendsto (fun n => ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui) Filter.atTop
      (𝓝 (G' U)) := by
    have := ((hGc.tendsto.comp hUe).const_mul ν).add ((hGc.tendsto.comp hUi).const_mul (1 - ν))
    rwa [show ν * G' U + (1 - ν) * G' U = G' U by ring] at this
  have hfin := ((hslope.mul hlimq.neg).const_mul ν).div hden (hG.pos U).ne'
  rw [show ν * (G₂ * -q) / G' U = -ν * (G₂ / G' U) * q by ring] at hfin
  refine hfin.congr fun n => ?_
  obtain ⟨-, ⟨h1, -⟩, h3, h4, -, h6⟩ := P n
  have h7 : (K n).Ui - (K n).Ue = -((A n).Δθ * (K n).qi) := by linarith
  have h8 : ν * G' (K n).Ue + (1 - ν) * G' (K n).Ui ≠ 0 :=
    (add_pos (mul_pos hν0 (hG.pos _)) (mul_pos hν1 (hG.pos _))).ne'
  have h9 := (hDp n).ne'
  simp only [Pi.div_apply]
  rw [h4, h7]
  field_simp
  ring

/-- Concrete instance for Proposition 3.7 and (3.120): `S(q) = 100 q/(1 + q)`, `θ̄ = 4`, `ν = 1/2`,
`θ_n = 4 - 1/(n + 1)`, `G(x) = 1 - e^{-x}` and no spending. Then `q̄* = 4`, and the limit in (3.120)
is `2`, as the degree of inequality aversion is 1. -/
theorem equation_3_120_instance : ∃ (A : ℕ → BasicModel) (K : ℕ → RentContract ℝ),
    (∀ n, IsBest (RedistributionFeasible (A n) 0)
      (socialValue (A n) fun x => (1 - Real.exp (-1 * x)) / 1) (K n)) ∧
    (∀ n, (A n).qH = 4 ∧ (K n).qi < 4 ∧ (K n).Ui < (K n).Ue) ∧
    Filter.Tendsto (fun n => ((A n).S' (K n).qi - 4) / (A n).Δθ ^ 2) Filter.atTop (𝓝 2) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let A : ℕ → BasicModel := fun n => BasicModel.satModel (4 - 1 / ((n : ℝ) + 1)) 4 (1 / 2)
    (by linarith [(hpos n).2]) (by linarith [(hpos n).1]) (by norm_num) (by norm_num)
  have hG := caraUtility (one_pos : (0 : ℝ) < 1)
  have hq : ∀ n, OutputMax (fun x => (A n).S x - 4 * x) 4 := fun n =>
    (conc_iff_foc (A n).surplus.concaveFn (by norm_num)).2 (by
      change 100 / (1 + 4) ^ 2 = (4 : ℝ); norm_num)
  have hqH : ∀ n, (A n).qH = 4 := fun n => conc_eq (A n).surplus.concaveFn (hq n)
  choose K hK using fun n => proposition_3_7 (B := A n) (g := 0) hG (by rw [hqH n]; norm_num)
  have hb := fun n => ((hK n).1 (K n)).2 rfl
  refine ⟨A, K, hb, fun n => ⟨hqH n, by rw [← hqH n]; exact (hK n).2.1.2.2, (hK n).2.2.1⟩, ?_⟩
  have hD : Filter.Tendsto (fun n => (A n).Δθ) Filter.atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_
    change _ = 4 - (4 - 1 / ((n : ℝ) + 1)); ring
  have hd : HasStrictDerivAt (fun x : ℝ => Real.exp (-1 * x))
      (Real.exp (-1 * ((A 0).S 4 - 4 * 4 - 0)) * -1) ((A 0).S 4 - 4 * 4 - 0) := by
    have h1 : HasStrictDerivAt (fun x : ℝ => -1 * x) (-1) ((A 0).S 4 - 4 * 4 - 0) := by
      simpa using (hasStrictDerivAt_id ((A 0).S 4 - 4 * 4 - 0)).const_mul (-1 : ℝ)
    exact h1.exp
  have h := (equation_3_120 (A := A) (S := (A 0).S) (S' := (A 0).S') (θ := 4) (ν := 1 / 2) hG
    (fun n => ⟨rfl, rfl⟩) (fun n => ⟨rfl, rfl⟩) (hq 0) (by norm_num) hD hd hb).2
  have e : -(1 / 2 : ℝ) * (Real.exp (-1 * ((A 0).S 4 - 4 * 4 - 0)) * -1 /
      Real.exp (-1 * ((A 0).S 4 - 4 * 4 - 0))) * 4 = 2 := by
    have := Real.exp_pos (-1 * ((A 0).S 4 - 4 * 4 - 0))
    field_simp; norm_num
  rw [e] at h
  exact h

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Integration of a monotone schedule by levels

Tools for Appendix 3.1 of Laffont and Martimort (pp. 139-141). A nonincreasing output schedule `q`
on `[lo, hi]` is described by the marginal type `levelCut lo hi q s` of the `s`-th unit: the types
below it produce more than `s`, the types above it at most `s`. `layer_cake` exchanges the order of
integration over types and units.

* `conc_deriv_continuous`: the derivative of a strictly concave differentiable function is
  continuous.
* `integral_deriv_eq`: `S(q) = ∫_0^q S'`.
* `integral_cost_eq`: `∫_{lo}^x (θ f + F) = x F(x)`, used on p. 140 to pass from (3.130) to (3.131).
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open MeasureTheory
open scoped Topology

/-- The derivative of a strictly concave function is continuous on the positive outputs. -/
theorem conc_deriv_continuous {S S' : ℝ → ℝ} (h : ConcaveFn S S') : ContinuousOn S' (Set.Ioi 0) :=
  by
  intro x hx
  have hx0 : 0 < x := hx
  refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x hx0)).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) _ fun y hy => ne_of_gt hy)
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have ht0' : 0 < t := ht0
    have hc : ContinuousAt (fun y => t⁻¹ • (S (y + t) - S y)) x := by
      have c1 : ContinuousAt (fun y => S (y + t)) x :=
        ((h.deriv (x + t) (by linarith)).continuousAt).comp (f := fun y => y + t) (by fun_prop)
      exact (c1.sub (h.deriv x hx0).continuousAt).const_smul t⁻¹
    filter_upwards [hc.eventually (lt_mem_nhds ht), Ioi_mem_nhds hx0] with y hy hy0
    refine hy.trans_le ?_
    have := h.le_tangent (q := y) (x := y + t) hy0 (by have : 0 < y := hy0; linarith)
    rw [smul_eq_mul, inv_mul_le_iff₀ ht0']
    linarith
  · have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (h.deriv x hx0)).mono_left
      (nhdsWithin_mono (s := Set.Iio 0) _ fun y hy => ne_of_lt hy)
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (gt_mem_nhds ha)).and
      (Ioo_mem_nhdsLT (show -(x / 2) < 0 by linarith))).exists
    have hc : ContinuousAt (fun y => t⁻¹ • (S (y + t) - S y)) x := by
      have c1 : ContinuousAt (fun y => S (y + t)) x :=
        ((h.deriv (x + t) (by linarith [ht0.1])).continuousAt).comp (f := fun y => y + t)
          (by fun_prop)
      exact (c1.sub (h.deriv x hx0).continuousAt).const_smul t⁻¹
    filter_upwards [hc.eventually (gt_mem_nhds ht), Ioi_mem_nhds (half_lt_self hx0)] with y hy hy0
    refine lt_of_le_of_lt ?_ hy
    have hy1 : x / 2 < y := hy0
    have := h.le_tangent (q := y) (x := y + t) (by linarith) (by linarith [ht0.1])
    rw [smul_eq_mul, ← sub_nonneg]
    have e : t⁻¹ * (S (y + t) - S y) - S' y = -t⁻¹ * (S y + S' y * (y + t - y) - S (y + t)) := by
      have := ht0.2.ne
      field_simp
      ring
    rw [e]
    exact mul_nonneg (neg_nonneg.2 (inv_nonpos.2 ht0.2.le)) (sub_nonneg.2 this)

/-- `S` is the integral of its derivative, which may be infinite at 0. -/
theorem integral_deriv_eq {S S' : ℝ → ℝ} (hS : SurplusFn S S') {Q : ℝ} (hQ : 0 ≤ Q) :
    IntervalIntegrable S' volume 0 Q ∧ ∫ s in (0 : ℝ)..Q, S' s = S Q := by
  have hc : ContinuousOn S (Set.Icc 0 Q) := hS.cont.mono fun x hx => hx.1
  have hi : IntervalIntegrable S' volume 0 Q := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := S)
      (by rwa [Set.uIcc_of_le hQ]) (fun x hx => ?_) fun x hx => ?_
    · rw [min_eq_left hQ] at hx; exact hS.deriv x hx.1
    · rw [min_eq_left hQ] at hx; exact (hS.pos x hx.1).le
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hQ hc (fun x hx => hS.deriv x hx.1) hi,
    hS.zero, sub_zero]

/-- The marginal type of the `s`-th unit under the schedule `q`: `sup {θ : q(θ) > s}`, and `lo` if
no type produces more than `s`. -/
noncomputable def levelCut (lo hi : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (insert lo {θ | θ ∈ Set.Icc lo hi ∧ s < q θ})

theorem levelCut_facts {lo hi : ℝ} (hle : lo ≤ hi) (q : ℝ → ℝ) (s : ℝ) :
    levelCut lo hi q s ∈ Set.Icc lo hi ∧
      (∀ θ ∈ Set.Icc lo hi, s < q θ → θ ≤ levelCut lo hi q s) ∧
      ∀ θ, lo ≤ θ → θ < levelCut lo hi q s → ∃ x ∈ Set.Icc lo hi, θ < x ∧ s < q x := by
  have hb : BddAbove (insert lo {θ | θ ∈ Set.Icc lo hi ∧ s < q θ}) :=
    ⟨hi, by rintro x (rfl | hx); exacts [hle, hx.1.2]⟩
  refine ⟨⟨le_csSup hb (Set.mem_insert _ _), csSup_le ⟨lo, Set.mem_insert _ _⟩ ?_⟩,
    fun θ hθ h => le_csSup hb (Set.mem_insert_of_mem _ ⟨hθ, h⟩), fun θ h0 h => ?_⟩
  · rintro x (rfl | hx)
    exacts [hle, hx.1.2]
  · obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup ⟨lo, Set.mem_insert _ _⟩ h
    rcases hx with rfl | hx
    · exact absurd hlt (not_lt.2 h0)
    · exact ⟨x, hx.1, hlt, hx.2⟩

/-- For a nonincreasing schedule all types below the marginal type produce more than `s`. -/
theorem levelCut_below {lo hi : ℝ} (hle : lo ≤ hi) {q : ℝ → ℝ} (hq : AntitoneOn q (Set.Icc lo hi))
    {s θ : ℝ} (h0 : lo ≤ θ) (h : θ < levelCut lo hi q s) : s < q θ := by
  obtain ⟨x, hx, h1, h2⟩ := (levelCut_facts hle q s).2.2 θ h0 h
  exact h2.trans_le (hq ⟨h0, h1.le.trans hx.2⟩ hx h1.le)

/-- **Exchange of the order of integration.** For a nonincreasing schedule `0 ≤ q ≤ Q` on `[lo,
hi]`, `∫ (∫_0^{q(θ)} w) g(θ) dθ = ∫_0^Q w(s) (∫_{lo}^{levelCut s} g) ds`. -/
theorem layer_cake {lo hi Q : ℝ} (hle : lo ≤ hi) (hQ : 0 ≤ Q) {q w g : ℝ → ℝ}
    (hq : AntitoneOn q (Set.Icc lo hi)) (h0 : ∀ θ ∈ Set.Icc lo hi, 0 ≤ q θ ∧ q θ ≤ Q)
    (hw : IntervalIntegrable w volume 0 Q) (hg : IntervalIntegrable g volume lo hi) :
    IntervalIntegrable (fun s => w s * ∫ θ in lo..levelCut lo hi q s, g θ) volume 0 Q ∧
      ∫ θ in lo..hi, (∫ s in (0 : ℝ)..q θ, w s) * g θ =
        ∫ s in (0 : ℝ)..Q, w s * ∫ θ in lo..levelCut lo hi q s, g θ := by
  let p : ℝ → ℝ := fun θ => q (max lo (min hi θ))
  have hin : ∀ θ, max lo (min hi θ) ∈ Set.Icc lo hi := fun θ =>
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  have hp : Antitone p := fun x y hxy =>
    hq (hin x) (hin y) (max_le_max_left _ (min_le_min_left _ hxy))
  have hpq : ∀ θ ∈ Set.Icc lo hi, p θ = q θ := fun θ hθ => by
    simp only [p]; rw [min_eq_right hθ.2, max_eq_right hθ.1]
  have hw' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hQ).1 hw
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hg
  let A : Set (ℝ × ℝ) := {x | x.2 < p x.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd (hp.measurable.comp measurable_fst)
  let F : ℝ × ℝ → ℝ := A.indicator fun x => g x.1 * w x.2
  have hF : Integrable F ((volume.restrict (Set.Ioc lo hi)).prod
      (volume.restrict (Set.Ioc 0 Q))) := (hg'.mul_prod hw').indicator hA
  have in1 : ∀ θ ∈ Set.Ioc lo hi, ∫ s in Set.Ioc 0 Q, F (θ, s) =
      (∫ s in (0 : ℝ)..q θ, w s) * g θ := by
    intro θ hθ
    have hθ' := Set.Ioc_subset_Icc_self hθ
    have e : (fun s => F (θ, s)) = (Set.Iio (q θ)).indicator fun s => g θ * w s := by
      funext s
      simp only [F, A, Set.indicator_apply, Set.mem_Iio]
      change (if s < p θ then _ else _) = _
      rw [hpq θ hθ']
    rw [e, setIntegral_indicator measurableSet_Iio]
    have e2 : Set.Ioc 0 Q ∩ Set.Iio (q θ) = Set.Ioo 0 (q θ) := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans (h0 θ hθ').2⟩, h2⟩
    rw [e2, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (h0 θ hθ').1, mul_comm]
  have in2 : ∀ s, ∫ θ in Set.Ioc lo hi, F (θ, s) = w s * ∫ θ in lo..levelCut lo hi q s, g θ := by
    intro s
    obtain ⟨hc, h1, -⟩ := levelCut_facts hle q s
    have hms : MeasurableSet {θ | s < p θ} := measurableSet_lt measurable_const hp.measurable
    have e : (fun θ => F (θ, s)) = {θ | s < p θ}.indicator fun θ => g θ * w s := by
      funext θ
      simp only [F, A, Set.indicator_apply]
      rfl
    rw [e, setIntegral_indicator hms, integral_mul_const, mul_comm,
      intervalIntegral.integral_of_le hc.1]
    congr 1
    refine setIntegral_congr_set ?_
    have hne : ∀ᵐ θ : ℝ, θ ≠ levelCut lo hi q s := by rw [ae_iff]; simp
    filter_upwards [hne] with θ hθ
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h2, h3⟩
      have h3' : s < p θ := h3
      rw [hpq θ (Set.Ioc_subset_Icc_self h2)] at h3'
      exact ⟨h2.1, h1 θ (Set.Ioc_subset_Icc_self h2) h3'⟩
    · rintro ⟨h2, h3⟩
      refine ⟨⟨h2, h3.trans hc.2⟩, ?_⟩
      change s < p θ
      rw [hpq θ ⟨h2.le, h3.trans hc.2⟩]
      exact levelCut_below hle hq h2.le (lt_of_le_of_ne h3 hθ)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hQ]
    exact hF.integral_prod_right.congr (Filter.Eventually.of_forall in2)
  · rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hQ,
      ← setIntegral_congr_fun measurableSet_Ioc in1,
      integral_integral_swap (f := fun θ s => F (θ, s)) hF]
    exact integral_congr_ae (Filter.Eventually.of_forall in2)

/-- A function whose increments are bounded by the products of the increments of a monotone function
and a continuous monotone function is constant. -/
theorem const_of_cross {a b : ℝ} (hab : a ≤ b) {G k F : ℝ → ℝ} (hk : MonotoneOn k (Set.Icc a b))
    (hF : ContinuousOn F (Set.Icc a b)) (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      |G y - G x| ≤ (k y - k x) * (F y - F x)) : ∀ x ∈ Set.Icc a b, G x = G a := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have key : ∀ ε, 0 < ε → ∀ x ∈ Set.Icc a b, |G x - G a| ≤ (k x - k a) * ε := by
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hF) ε hε
    have step : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → y - x < δ →
        |G y - G x| ≤ (k y - k x) * ε := fun x hx y hy hxy hd => by
      have h1 := hu y hy x hx (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)])
      rw [Real.dist_eq] at h1
      exact (h x hx y hy hxy).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1.le)
        (sub_nonneg.2 (hk hx hy hxy)))
    have ind : ∀ n : ℕ, ∀ x ∈ Set.Icc a b, x - a ≤ n * (δ / 2) → |G x - G a| ≤ (k x - k a) * ε := by
      intro n
      induction n with
      | zero =>
        intro x hx hn
        have : x = a := le_antisymm (by simpa using hn) hx.1
        rw [this]; simp
      | succ n ih =>
        intro x hx hn
        push_cast at hn
        have hz : max a (x - δ / 2) ∈ Set.Icc a b :=
          ⟨le_max_left _ _, max_le hab (by linarith [hx.2])⟩
        have hzx : max a (x - δ / 2) ≤ x := max_le hx.1 (by linarith)
        have h1 := ih _ hz (by
          rw [← max_sub_sub_right, sub_self]
          exact max_le (by positivity) (by linarith))
        have h2 := step _ hz x hx hzx (by linarith [le_max_right a (x - δ / 2)])
        have h3 := abs_add_le (G x - G (max a (x - δ / 2))) (G (max a (x - δ / 2)) - G a)
        rw [sub_add_sub_cancel] at h3
        linarith
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ((x - a) / (δ / 2))
    exact ind n x hx ((div_le_iff₀ (half_pos hδ)).1 hn)
  intro x hx
  have hk0 := sub_nonneg.2 (hk ha hx hx.1)
  have h0 : |G x - G a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 : (0 : ℝ) < k x - k a + 1 := by linarith
    have h2 := key (η / (k x - k a + 1)) (div_pos hη h1) x hx
    have h3 : (k x - k a) * (η / (k x - k a + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ h1]
      nlinarith
    linarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

/-- The distribution function is strictly increasing on the type set. -/
theorem cdf_strictMonoOn (D : MWG.MechanismDesign.TypeDensity) :
    StrictMonoOn D.cdf (Set.Icc D.lo D.hi) ∧ ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi,
      ∫ u in x..y, D.dens u = D.cdf y - D.cdf x := by
  have hd : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi,
      ∫ u in x..y, D.dens u = D.cdf y - D.cdf x := fun x _ y _ =>
    (intervalIntegral.integral_interval_sub_left D.integrable_dens.intervalIntegrable
      D.integrable_dens.intervalIntegrable).symm
  refine ⟨fun x hx y hy hxy => ?_, hd⟩
  rw [← sub_pos, ← hd x hx y hy]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on D.integrable_dens.intervalIntegrable
    (fun u hu => D.dens_pos u ⟨hx.1.trans hu.1.le, hu.2.le.trans hy.2⟩) hxy

/-- **Integration by parts on p. 140** (Laffont-Martimort): `∫_{lo}^x (u f(u) + F(u)) du = x F(x)`.
-/
theorem integral_cost_eq (D : MWG.MechanismDesign.TypeDensity) :
    IntervalIntegrable (fun u => u * D.dens u + D.cdf u) volume D.lo D.hi ∧
      ∀ x ∈ Set.Icc D.lo D.hi, ∫ u in D.lo..x, (u * D.dens u + D.cdf u) = x * D.cdf x := by
  have hle := D.lo_lt_hi.le
  have hF := cdf_continuousOn D
  obtain ⟨hmono, hdif⟩ := cdf_strictMonoOn D
  have i1 : IntervalIntegrable (fun u => u * D.dens u) volume D.lo D.hi :=
    D.intervalIntegrable_dens.continuousOn_mul (g := fun u => u) continuousOn_id
  have i2 : IntervalIntegrable D.cdf volume D.lo D.hi := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hle]
  have sub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, Set.uIcc x y ⊆
      Set.uIcc D.lo D.hi := fun x hx y hy => by
    rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hx hy
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  refine ⟨i1.add i2, fun x hx => ?_⟩
  have h := const_of_cross hle (G := fun x => x * D.cdf x - ∫ u in D.lo..x,
    (u * D.dens u + D.cdf u)) (k := fun x => x) (F := D.cdf) (fun _ _ _ _ h => h) hF ?_ x hx
  · simp only [intervalIntegral.integral_same, (cdf_ends D).1, mul_zero, sub_zero] at h
    linarith
  · intro x hx y hy hxy
    have e1 : (∫ u in D.lo..y, (u * D.dens u + D.cdf u)) - ∫ u in D.lo..x, (u * D.dens u +
      D.cdf u) =
        (∫ u in x..y, u * D.dens u) + ∫ u in x..y, D.cdf u := by
      rw [intervalIntegral.integral_interval_sub_left ((i1.add i2).mono_set (sub _ hlo y hy))
        ((i1.add i2).mono_set (sub _ hlo x hx)),
        intervalIntegral.integral_add (i1.mono_set (sub x hx y hy)) (i2.mono_set (sub x hx y hy))]
    have j3 : IntervalIntegrable D.dens volume x y := D.integrable_dens.intervalIntegrable
    have b1 : x * (D.cdf y - D.cdf x) ≤ ∫ u in x..y, u * D.dens u := by
      rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hxy (j3.const_mul x) (i1.mono_set (sub x hx y hy))
        fun u hu => mul_le_mul_of_nonneg_right hu.1 (D.dens_nonneg u)
    have b2 : ∫ u in x..y, u * D.dens u ≤ y * (D.cdf y - D.cdf x) := by
      rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hxy (i1.mono_set (sub x hx y hy)) (j3.const_mul y)
        fun u hu => mul_le_mul_of_nonneg_right hu.2 (D.dens_nonneg u)
    have b3 : (y - x) * D.cdf x ≤ ∫ u in x..y, D.cdf u := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
        (i2.mono_set (sub x hx y hy)) fun u hu =>
          hmono.monotoneOn hx ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1
    have b4 : ∫ u in x..y, D.cdf u ≤ (y - x) * D.cdf y := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hxy (i2.mono_set (sub x hx y hy))
        intervalIntegrable_const fun u hu =>
          hmono.monotoneOn ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hy hu.2
    rw [abs_le]
    constructor <;> linarith

/-- The integral of `(k - c(u)) f(u)`, with `c` the virtual cost, up to the type `x`. -/
theorem integral_virtual_eq (D : MWG.MechanismDesign.TypeDensity) (k : ℝ) :
    IntervalIntegrable (fun u => (k - virtualCost D u) * D.dens u) volume D.lo D.hi ∧
      ∀ x ∈ Set.Icc D.lo D.hi, ∫ u in D.lo..x, (k - virtualCost D u) * D.dens u =
        (k - x) * D.cdf x := by
  have hle := D.lo_lt_hi.le
  obtain ⟨i1, h1⟩ := integral_cost_eq D
  have e : ∀ u ∈ Set.Icc D.lo D.hi, k * D.dens u - (u * D.dens u + D.cdf u) =
      (k - virtualCost D u) * D.dens u := fun u hu => by
    have := (D.dens_pos u hu).ne'
    unfold virtualCost; field_simp
  have i2 := (D.intervalIntegrable_dens.const_mul k).sub i1
  refine ⟨i2.congr fun u hu => e u ?_, fun x hx => ?_⟩
  · rw [Set.uIoc_of_le hle] at hu; exact Set.Ioc_subset_Icc_self hu
  · have sub : Set.uIcc D.lo x ⊆ Set.uIcc D.lo D.hi := by
      rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ hx
    rw [intervalIntegral.integral_congr (g := fun u => k * D.dens u - (u * D.dens u + D.cdf u))
      fun u hu => (e u (by rw [Set.uIcc_of_le hx.1] at hu; exact ⟨hu.1, hu.2.trans hx.2⟩)).symm,
      intervalIntegral.integral_sub ((D.intervalIntegrable_dens.const_mul k).mono_set sub)
        (i1.mono_set sub), h1 x hx, intervalIntegral.integral_const_mul]
    unfold MWG.MechanismDesign.TypeDensity.cdf
    ring

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bunching with a continuum of types: the optimal contract without the hazard rate assumption

Laffont and Martimort, Appendix 3.1 (pp. 139-141), in the framework of Appendix 2.1. If `F/f` is not
monotone, the pointwise second best `qSB` may violate the monotonicity condition. The book uses the
Pontryagin principle under tacit regularity assumptions; here the program is solved completely, for
a measurable positive density and among all incentive-feasible mechanisms.

The surplus of a nonincreasing schedule is computed unit by unit: the `s`-th unit is produced by the
types up to `levelCut s`, and contributes `(S'(s) - x) F(x)` with `x = levelCut s`. So each unit
should have a marginal type that maximises `(S'(s) - x) F(x)` over the type set (`IsCut`).

* `claim_3_ironing_optimal_iff`: a mechanism is optimal iff it is feasible, every unit has an
  optimal marginal type and the least efficient type has no rent.
* `claim_3_ironing_exists`: an optimal mechanism exists. `claim_3_ironing_unique`: the outputs of
  two optimal mechanisms agree at almost every type, and their rents agree at every type.
* `claim_3_ironing_no_bunching`: with a monotone hazard rate this is the second best of Appendix
  2.1.

Correction: (3.122) should read `q̇(θ) ≤ 0`, as in (3.125).
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open MeasureTheory
open scoped Topology

/-- `x` is an optimal marginal type for a unit of marginal surplus `k`: it maximises
`(k - x) F(x)` over the type set. -/
def IsCut (D : MWG.MechanismDesign.TypeDensity) (k x : ℝ) : Prop :=
  x ∈ Set.Icc D.lo D.hi ∧ ∀ y ∈ Set.Icc D.lo D.hi, (k - y) * D.cdf y ≤ (k - x) * D.cdf x

/-- The nonnegative nonincreasing schedules, (3.122). -/
def Schedule (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ) : Prop :=
  AntitoneOn q (Set.Icc D.lo D.hi) ∧ ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ q θ

/-- The objective of the program (P'), p. 139: the expected virtual surplus. -/
noncomputable def virtualValue (S : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ) : ℝ :=
  ∫ θ in D.lo..D.hi, (S (q θ) - virtualCost D θ * q θ) * D.dens θ

variable {S S' : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity}

theorem isCut_exists (D : MWG.MechanismDesign.TypeDensity) (k : ℝ) : ∃ x, IsCut D k x := by
  obtain ⟨x, hx, h⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc D.lo D.hi)
    ⟨D.lo, le_rfl, D.lo_lt_hi.le⟩ (f := fun x => (k - x) * D.cdf x)
    ((by fun_prop : ContinuousOn (fun x : ℝ => k - x) _).mul (cdf_continuousOn D))
  exact ⟨x, hx, fun y hy => h hy⟩

/-- Optimal marginal types increase with the marginal surplus. -/
theorem isCut_mono {k k' x x' : ℝ} (hk : k < k') (h : IsCut D k x) (h' : IsCut D k' x') :
    x ≤ x' := by
  by_contra hc
  rw [not_le] at hc
  have a := h.2 x' h'.1
  have b := h'.2 x h.1
  have c := mul_lt_mul_of_pos_left ((cdf_strictMonoOn D).1 h'.1 h.1 hc) (sub_pos.2 hk)
  linarith

/-- A unit of marginal surplus at most `lo` is not produced. -/
theorem isCut_low {k : ℝ} (hk : k ≤ D.lo) {x : ℝ} : IsCut D k x ↔ x = D.lo := by
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  have key : ∀ x, IsCut D k x → x = D.lo := fun x hx => by
    by_contra hne
    have h1 := lt_of_le_of_ne hx.1.1 (Ne.symm hne)
    have h2 := hx.2 D.lo hlo
    rw [(cdf_ends D).1, mul_zero] at h2
    exact absurd h2 (not_le.2 (mul_neg_of_neg_of_pos (by linarith) (cdf_pos D h1 hx.1.2)))
  refine ⟨key x, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := isCut_exists D k
  rwa [key y hy] at hy

/-- Optimal marginal types are stable under limits. -/
theorem isCut_limit {ι : Type*} {l : Filter ι} [l.NeBot] {k x : ι → ℝ} {k₀ x₀ : ℝ}
    (hk : Filter.Tendsto k l (𝓝 k₀)) (hx : Filter.Tendsto x l (𝓝 x₀))
    (h : ∀ᶠ i in l, IsCut D (k i) (x i)) : IsCut D k₀ x₀ := by
  have hmem : x₀ ∈ Set.Icc D.lo D.hi := isClosed_Icc.mem_of_tendsto hx (h.mono fun i hi => hi.1)
  refine ⟨hmem, fun y hy => ?_⟩
  have h1 : Filter.Tendsto (fun i => D.cdf (x i)) l (𝓝 (D.cdf x₀)) :=
    (cdf_continuousOn D x₀ hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx, h.mono fun i hi => hi.1⟩)
  exact le_of_tendsto_of_tendsto ((hk.sub_const y).mul_const _) ((hk.sub hx).mul h1)
    (h.mono fun i hi => hi.2 y hy)

/-- **The surplus unit by unit.** For a schedule `0 ≤ q ≤ Q` the expected virtual surplus is
`∫_0^Q (S'(s) - x(s)) F(x(s)) ds` with `x(s)` the marginal type of the `s`-th unit. -/
theorem virtualValue_units (hS : SurplusFn S S') {q : ℝ → ℝ} (hq : Schedule D q) {Q : ℝ}
    (hQ : q D.lo ≤ Q) :
    IntervalIntegrable (fun s => (S' s - levelCut D.lo D.hi q s) *
      D.cdf (levelCut D.lo D.hi q s)) volume 0 Q ∧
    virtualValue S D q = ∫ s in (0 : ℝ)..Q, (S' s - levelCut D.lo D.hi q s) *
      D.cdf (levelCut D.lo D.hi q s) := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  have hQ0 : 0 ≤ Q := (hq.2 _ hlo).trans hQ
  have hb : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ q θ ∧ q θ ≤ Q := fun θ hθ =>
    ⟨hq.2 θ hθ, (hq.1 hlo hθ hθ.1).trans hQ⟩
  obtain ⟨iS, -⟩ := integral_deriv_eq hS hQ0
  obtain ⟨iv, hv⟩ := integral_virtual_eq D 0
  obtain ⟨i1, e1⟩ := layer_cake hle hQ0 hq.1 hb iS D.intervalIntegrable_dens
  obtain ⟨i2, e2⟩ := layer_cake hle hQ0 hq.1 hb (intervalIntegrable_const (c := (1 : ℝ))) iv
  have hcut := fun s => (levelCut_facts hle q s).1
  have e3 : ∀ s, S' s * (∫ θ in D.lo..levelCut D.lo D.hi q s, D.dens θ) +
      1 * (∫ θ in D.lo..levelCut D.lo D.hi q s, (0 - virtualCost D θ) * D.dens θ) =
        (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s) := fun s => by
    rw [hv _ (hcut s)]
    change S' s * D.cdf _ + _ = _
    ring
  refine ⟨(i1.add i2).congr fun s _ => e3 s, ?_⟩
  have hSq : AntitoneOn (fun θ => S (q θ)) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    hS.strictMonoOn.monotoneOn (hq.2 y hy) (hq.2 x hx) (hq.1 hx hy hxy)
  have j1 := antitone_mul_dens D hSq
  have j2 := (virtual_integrable hS D hq.1 hq.2).2.2.2
  have f1 : ∫ θ in D.lo..D.hi, S (q θ) * D.dens θ =
      ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..q θ, S' s) * D.dens θ :=
    intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le hle] at hθ
      rw [(integral_deriv_eq hS (hq.2 θ hθ)).2]
  have f2 : ∫ θ in D.lo..D.hi, ((S (q θ) - virtualCost D θ * q θ) * D.dens θ -
      S (q θ) * D.dens θ) =
        ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..q θ, (1 : ℝ)) * ((0 - virtualCost D θ) * D.dens θ) :=
    intervalIntegral.integral_congr fun θ _ => by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  rw [intervalIntegral.integral_sub j2 j1] at f2
  rw [← intervalIntegral.integral_congr fun s _ => e3 s, intervalIntegral.integral_add i1 i2,
    ← e1, ← e2, ← f1, ← f2]
  unfold virtualValue
  ring

/-- If `q ≤ s` everywhere, the marginal type of the `s`-th unit is `lo`. -/
theorem levelCut_top {q : ℝ → ℝ} {s : ℝ} (h : ∀ θ ∈ Set.Icc D.lo D.hi, q θ ≤ s) :
    levelCut D.lo D.hi q s = D.lo := by
  obtain ⟨h1, -, h2⟩ := levelCut_facts D.lo_lt_hi.le q s
  by_contra hne
  obtain ⟨x, hx, -, h3⟩ := h2 D.lo le_rfl (lt_of_le_of_ne h1.1 (Ne.symm hne))
  exact absurd (h x hx) (not_le.2 h3)

/-- **Construction of the optimal schedule**: there is a nonincreasing schedule for which every unit
has an optimal marginal type. -/
theorem ironing_schedule (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo) :
    ∃ q, Schedule D q ∧ ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s) := by
  obtain ⟨b, b0, hbl⟩ := hb
  have hle := D.lo_lt_hi.le
  choose A hA using fun s => isCut_exists D (S' s)
  have hanti : ∀ s t, 0 < s → s < t → A t ≤ A s := fun s t hs hst =>
    isCut_mono (hS.anti hs (hs.trans hst) hst) (hA t) (hA s)
  have hhigh : ∀ s, b ≤ s → S' s < D.lo := fun s hs =>
    (hS.anti.antitoneOn b0 (b0.trans_le hs) hs).trans_lt hbl
  let E : ℝ → Set ℝ := fun θ => {s | 0 ≤ s ∧ s ≤ b ∧ (s = 0 ∨ θ ≤ A s)}
  have hne : ∀ θ, (0 : ℝ) ∈ E θ := fun θ => ⟨le_rfl, b0.le, Or.inl rfl⟩
  have hbd : ∀ θ, BddAbove (E θ) := fun θ => ⟨b, fun s hs => hs.2.1⟩
  let q : ℝ → ℝ := fun θ => sSup (E θ)
  have hq0 : ∀ θ, 0 ≤ q θ := fun θ => le_csSup (hbd θ) (hne θ)
  have hqb : ∀ θ, q θ ≤ b := fun θ => csSup_le ⟨0, hne θ⟩ fun s hs => hs.2.1
  refine ⟨q, ⟨fun x _ y _ hxy => csSup_le_csSup (hbd x) ⟨0, hne y⟩ fun s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.imp_right hxy.trans⟩, fun θ _ => hq0 θ⟩, fun s hs => ?_⟩
  rcases le_or_gt b s with h | h
  · rw [levelCut_top fun θ _ => (hqb θ).trans h]
    exact (isCut_low (hhigh s h).le).2 rfl
  · obtain ⟨c1, c2, c3⟩ := levelCut_facts hle q s
    -- `A t ≤ levelCut s` for `s < t < b`, and `levelCut s ≤ sup A t`
    have low : ∀ t, s < t → t ≤ b → A t ≤ levelCut D.lo D.hi q s := fun t h1 h2 =>
      c2 _ (hA t).1 (h1.trans_le (le_csSup (hbd _) ⟨(hs.trans h1).le, h2, Or.inr le_rfl⟩))
    have up : ∀ η, η < levelCut D.lo D.hi q s → D.lo ≤ η → ∃ t, s < t ∧ t ≤ b ∧ η < A t := by
      intro η h1 h2
      obtain ⟨x, hx, h3, h4⟩ := c3 η h2 h1
      obtain ⟨t, ht, h5⟩ := exists_lt_of_lt_csSup ⟨0, hne x⟩ h4
      rcases ht.2.2 with h6 | h6
      · linarith
      · exact ⟨t, h5, ht.2.1, h3.trans_le h6⟩
    have hx : Filter.Tendsto A (𝓝[>] s) (𝓝 (levelCut D.lo D.hi q s)) := by
      refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
      · rcases lt_or_ge η D.lo with h1 | h1
        · exact Filter.Eventually.of_forall fun t => h1.trans_le (hA t).1.1
        · obtain ⟨t, h2, h3, h4⟩ := up η hη h1
          filter_upwards [Ioo_mem_nhdsGT h2] with r hr
          exact h4.trans_le (hanti r t (hs.trans hr.1) hr.2)
      · filter_upwards [Ioo_mem_nhdsGT h] with r hr
        exact (low r hr.1 hr.2.le).trans_lt hη
    have hk : Filter.Tendsto S' (𝓝[>] s) (𝓝 (S' s)) :=
      ((conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds hs)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact isCut_limit hk hx (Filter.Eventually.of_forall hA)

/-- If every unit of `q` has an optimal marginal type, `q` maximises the expected virtual surplus.
-/
theorem ironing_sufficient (hS : SurplusFn S S') {q p : ℝ → ℝ} (hq : Schedule D q)
    (hcut : ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s)) (hp : Schedule D p) :
    virtualValue S D p ≤ virtualValue S D q := by
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, D.lo_lt_hi.le⟩
  obtain ⟨i1, e1⟩ := virtualValue_units hS hp (le_max_left (p D.lo) (q D.lo))
  obtain ⟨i2, e2⟩ := virtualValue_units hS hq (le_max_right (p D.lo) (q D.lo))
  rw [e1, e2]
  exact intervalIntegral.integral_mono_on_of_le_Ioo ((hp.2 _ hlo).trans (le_max_left _ _)) i1 i2
    fun s hs => (hcut s hs.1).2 _ (levelCut_facts D.lo_lt_hi.le p s).1

/-- If `q` maximises the expected virtual surplus, every unit has an optimal marginal type. -/
theorem ironing_necessary (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo) {q : ℝ → ℝ}
    (hq : Schedule D q) (hopt : ∀ p, Schedule D p → virtualValue S D p ≤ virtualValue S D q) :
    ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s) := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  obtain ⟨p, hp, hpc⟩ := ironing_schedule hS hb
  obtain ⟨b, b0, hbl⟩ := hb
  set Q := max (max (p D.lo) (q D.lo)) b with hQ
  have hQ0 : 0 < Q := b0.trans_le (le_max_right _ _)
  obtain ⟨i1, e1⟩ := virtualValue_units hS hp ((le_max_left _ _).trans (le_max_left _ b) :
    p D.lo ≤ Q)
  obtain ⟨i2, e2⟩ := virtualValue_units hS hq ((le_max_right _ _).trans (le_max_left _ b) :
    q D.lo ≤ Q)
  have h0 := hopt p hp
  have hnn : ∀ s, 0 < s → 0 ≤ (S' s - levelCut D.lo D.hi p s) * D.cdf (levelCut D.lo D.hi p s) -
      (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s) := fun s hs =>
    sub_nonneg.2 ((hpc s hs).2 _ (levelCut_facts hle q s).1)
  have hz : ∫ s in (0 : ℝ)..Q, ((S' s - levelCut D.lo D.hi p s) *
      D.cdf (levelCut D.lo D.hi p s) -
        (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s)) = 0 := by
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..Q, ((S' s - levelCut D.lo D.hi p s) *
        D.cdf (levelCut D.lo D.hi p s) -
          (S' s - levelCut D.lo D.hi q s) * D.cdf (levelCut D.lo D.hi q s)) := by
      rw [intervalIntegral.integral_of_le hQ0.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs => hnn s hs.1
    rw [intervalIntegral.integral_sub i1 i2] at h1 ⊢
    linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hQ0.le ((ae_restrict_iff'
    measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => hnn s hs.1)) (i1.sub i2),
    Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hz
  have hgood : ∀ᵐ s : ℝ, s ∈ Set.Ioc 0 Q → IsCut D (S' s) (levelCut D.lo D.hi q s) := by
    filter_upwards [hz] with s hs hmem
    have h1 := sub_eq_zero.1 (hs hmem)
    exact ⟨(levelCut_facts hle q s).1, fun y hy => by rw [← h1]; exact (hpc s hmem.1).2 y hy⟩
  intro s hs
  rcases le_or_gt Q s with h | h
  · rw [levelCut_top fun θ hθ => ((hq.1 hlo hθ hθ.1).trans
      ((le_max_right _ _).trans (le_max_left _ b))).trans h]
    have hbs : b ≤ s := (le_max_right _ _).trans h
    exact (isCut_low ((hS.anti.antitoneOn b0 (b0.trans_le hbs) hbs).trans hbl.le)).2 rfl
  · obtain ⟨c1, c2, c3⟩ := levelCut_facts hle q s
    have hx : Filter.Tendsto (levelCut D.lo D.hi q) (𝓝[>] s) (𝓝 (levelCut D.lo D.hi q s)) := by
      refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
      · rcases lt_or_ge η D.lo with h1 | h1
        · exact Filter.Eventually.of_forall fun t => h1.trans_le (levelCut_facts hle q t).1.1
        · obtain ⟨x, hx, h2, h3⟩ := c3 η h1 hη
          filter_upwards [Ioo_mem_nhdsGT h3] with r hr
          exact h2.trans_le ((levelCut_facts hle q r).2.1 x hx hr.2)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        refine lt_of_le_of_lt ?_ hη
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨x, hx, h2, h3⟩ := (levelCut_facts hle q r).2.2 _ c1.1 hcon
        exact absurd (c2 x hx (lt_trans hr h3)) (not_le.2 h2)
    have hk : Filter.Tendsto S' (𝓝[>] s) (𝓝 (S' s)) :=
      ((conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds hs)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hF : Filter.Tendsto (fun r => D.cdf (levelCut D.lo D.hi q r)) (𝓝[>] s)
        (𝓝 (D.cdf (levelCut D.lo D.hi q s))) :=
      (cdf_continuousOn D _ c1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx,
        Filter.Eventually.of_forall fun r => (levelCut_facts hle q r).1⟩)
    refine ⟨c1, fun y hy => ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have hev := ((hk.sub hx).mul hF).eventually_lt ((hk.sub_const y).mul_const (D.cdf y)) hcon
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have hu' : s < u := hu
    obtain ⟨r, hr, h1, h2⟩ := (Measure.dense_of_ae hgood).exists_between (lt_min hu' h)
    have h3 := (hr ⟨hs.trans h1, h2.le.trans (min_le_right _ _)⟩).2 y hy
    exact absurd (hsub ⟨h1, h2.trans_le (min_le_left _ _)⟩) (not_lt.2 h3)

/-- A schedule with the transfers that leave no rent to the least efficient type is feasible. -/
theorem schedule_mechanism (hS : SurplusFn S S') {q : ℝ → ℝ} (hq : Schedule D q) :
    ScreenFeasible D (q, rentTransfer q D.hi 0) ∧
      screenPayoff S D (q, rentTransfer q D.hi 0) = virtualValue S D q := by
  have hIC := rentTransfer_IC hq.1 0
  have hU : rentTransfer q D.hi 0 D.hi - D.hi * q D.hi = 0 := by
    unfold rentTransfer; rw [intervalIntegral.integral_same]; ring
  refine ⟨⟨hq.2, hIC, (equation_2_138 D.lo_lt_hi.le hq.2 hIC).2 hU.ge⟩, ?_⟩
  rw [equation_2_142 hS D (m := (q, rentTransfer q D.hi 0)) hq.2 hIC]
  simp only
  rw [hU, sub_zero]; rfl

/-- **The optimal contract with bunching** (Laffont-Martimort, Appendix 3.1), complete
characterisation. A mechanism is optimal among all incentive-feasible mechanisms iff it is feasible,
for every unit `s > 0` the marginal type `sup {θ : q(θ) > s}` maximises `(S'(s) - x) F(x)` over the
type set, and `U(θ̄) = 0`. -/
theorem claim_3_ironing_optimal_iff (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} : IsBest (ScreenFeasible D) (screenPayoff S D) m ↔
      ScreenFeasible D m ∧ (∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi m.1 s)) ∧
        m.2 D.hi - D.hi * m.1 D.hi = 0 := by
  have hhi : D.hi ∈ Set.Icc D.lo D.hi := ⟨D.lo_lt_hi.le, le_rfl⟩
  have sched : ∀ m, ScreenFeasible D m → Schedule D m.1 := fun m hm =>
    ⟨(equation_2_126 hm.2.1).2, hm.1⟩
  have pay : ∀ m, ScreenFeasible D m → screenPayoff S D m =
      virtualValue S D m.1 - (m.2 D.hi - D.hi * m.1 D.hi) := fun m hm =>
    equation_2_142 hS D hm.1 hm.2.1
  constructor
  · intro h
    have hU := h.1.2.2 D.hi hhi
    have h1 : ∀ p, Schedule D p → virtualValue S D p ≤
        virtualValue S D m.1 - (m.2 D.hi - D.hi * m.1 D.hi) := fun p hp => by
      obtain ⟨h2, h3⟩ := schedule_mechanism hS hp
      rw [← h3, ← pay m h.1]; exact h.2 _ h2
    refine ⟨h.1, ironing_necessary hS hb (sched m h.1) fun p hp => (h1 p hp).trans (by linarith),
      ?_⟩
    linarith [h1 _ (sched m h.1)]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun m' hm' => ?_⟩
    rw [pay m h1, pay m' hm', h3]
    have := ironing_sufficient hS (sched m h1) h2 (sched m' hm')
    linarith [hm'.2.2 D.hi hhi]

/-- **Existence** of an optimal contract, without any assumption on the hazard rate or continuity of
the density (Laffont-Martimort, Appendix 3.1). -/
theorem claim_3_ironing_exists (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo) :
    ∃ m, IsBest (ScreenFeasible D) (screenPayoff S D) m := by
  obtain ⟨q, hq, hc⟩ := ironing_schedule hS hb
  refine ⟨(q, rentTransfer q D.hi 0), (claim_3_ironing_optimal_iff hS hb).2
    ⟨(schedule_mechanism hS hq).1, hc, ?_⟩⟩
  simp only [rentTransfer, intervalIntegral.integral_same]; ring

/-- **Uniqueness** (Laffont-Martimort, Appendix 3.1): two optimal contracts give the same output to
almost every type and the same rent to every type. -/
theorem claim_3_ironing_unique (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m m' : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m)
    (hm' : IsBest (ScreenFeasible D) (screenPayoff S D) m') :
    (∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = m'.1 θ) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, m.2 θ - θ * m.1 θ = m'.2 θ - θ * m'.1 θ := by
  have hle := D.lo_lt_hi.le
  obtain ⟨f1, c1, u1⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  obtain ⟨f2, c2, u2⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm'
  have s1 : Schedule D m.1 := ⟨(equation_2_126 f1.2.1).2, f1.1⟩
  have s2 : Schedule D m'.1 := ⟨(equation_2_126 f2.2.1).2, f2.1⟩
  set p : ℝ → ℝ := fun θ => 1 / 2 * m.1 θ + 1 / 2 * m'.1 θ with hp
  have sp : Schedule D p := ⟨fun x hx y hy hxy => by
    have a := s1.1 hx hy hxy
    have b := s2.1 hx hy hxy
    simp only [hp]; linarith, fun θ hθ => by
    have a := s1.2 θ hθ
    have b := s2.2 θ hθ
    simp only [hp]; linarith⟩
  have v1 := ironing_sufficient hS s1 c1 sp
  have v2 := ironing_sufficient hS s2 c2 sp
  have i0 := (virtual_integrable hS D sp.1 sp.2).2.2.2
  have i1 := (virtual_integrable hS D s1.1 s1.2).2.2.2
  have i2 := (virtual_integrable hS D s2.1 s2.2).2.2.2
  have i3 := i0.sub ((i1.const_mul (1 / 2)).add (i2.const_mul (1 / 2)))
  have gap : ∀ θ ∈ Set.Icc D.lo D.hi, (S (p θ) - virtualCost D θ * p θ) * D.dens θ -
      (1 / 2 * ((S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) +
        1 / 2 * ((S (m'.1 θ) - virtualCost D θ * m'.1 θ) * D.dens θ)) =
      (S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ))) * D.dens θ := fun θ _ => by
    simp only [hp]; ring
  have conc : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ)) ∧
      (m.1 θ ≠ m'.1 θ → 0 < S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ))) := by
    intro θ hθ
    have h2 : m.1 θ ≠ m'.1 θ → 0 < S (p θ) - (1 / 2 * S (m.1 θ) + 1 / 2 * S (m'.1 θ)) := by
      intro hne
      have := hS.concaveFn.strictConcaveOn.2 (s1.2 θ hθ) (s2.2 θ hθ) hne
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at this
      exact sub_pos.2 this
    refine ⟨?_, h2⟩
    rcases eq_or_ne (m.1 θ) (m'.1 θ) with h | h
    · simp only [hp]; rw [h, show 1 / 2 * m'.1 θ + 1 / 2 * m'.1 θ = m'.1 θ by ring]; linarith
    · exact (h2 h).le
  have nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ (S (p θ) - virtualCost D θ * p θ) * D.dens θ -
      (1 / 2 * ((S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) +
        1 / 2 * ((S (m'.1 θ) - virtualCost D θ * m'.1 θ) * D.dens θ)) := fun θ hθ => by
    rw [gap θ hθ]; exact mul_nonneg (conc θ hθ).1 (D.dens_nonneg θ)
  have hz : ∫ θ in D.lo..D.hi, ((S (p θ) - virtualCost D θ * p θ) * D.dens θ -
      (1 / 2 * ((S (m.1 θ) - virtualCost D θ * m.1 θ) * D.dens θ) +
        1 / 2 * ((S (m'.1 θ) - virtualCost D θ * m'.1 θ) * D.dens θ))) = 0 := by
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hle nn
    rw [intervalIntegral.integral_sub i0 ((i1.const_mul (1 / 2)).add (i2.const_mul (1 / 2))),
      intervalIntegral.integral_add (i1.const_mul (1 / 2)) (i2.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1 ⊢
    unfold virtualValue at v1 v2
    linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle ((ae_restrict_iff'
    measurableSet_Ioc).2 (Filter.Eventually.of_forall fun θ hθ =>
      nn θ (Set.Ioc_subset_Icc_self hθ))) i3, Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ioc] at hz
  have hae : ∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = m'.1 θ := by
    have hne : ∀ᵐ θ : ℝ, θ ≠ D.lo := by rw [ae_iff]; simp
    filter_upwards [hz, hne] with θ h1 h2 hθ
    have h3 := h1 ⟨lt_of_le_of_ne hθ.1 (Ne.symm h2), hθ.2⟩
    rw [Pi.zero_apply, gap θ hθ] at h3
    by_contra hcon
    exact (mul_pos ((conc θ hθ).2 hcon) (D.dens_pos θ hθ)).ne' h3
  refine ⟨hae, fun θ hθ => ?_⟩
  rw [(typeIC_iff.1 f1.2.1).2 θ hθ, (typeIC_iff.1 f2.2.1).2 θ hθ, u1, u2]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx hmem
  rw [Set.uIoc_of_le hθ.2] at hmem
  exact hx ⟨hθ.1.trans hmem.1.le, hmem.2⟩

/-- With a monotone hazard rate there is no bunching: the optimal outputs are those of Appendix 2.1
at almost every type (Laffont-Martimort, p. 140). -/
theorem claim_3_ironing_no_bunching (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    (hM : RentExtraction.MonotoneHazard D) {m : (ℝ → ℝ) × (ℝ → ℝ)}
    (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) :
    ∀ᵐ θ, θ ∈ Set.Icc D.lo D.hi → m.1 θ = sbOutput S D θ :=
  (((claim_2_continuum_optimal_iff hS hb hM).2 m).1 hm).2.1

end Incentives.ParticipationConstraints

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bunching intervals and the Pontryagin conditions

Laffont and Martimort, Appendix 3.1 (pp. 139-141): the conditions that the book derives from the
Pontryagin principle, proved here for every optimal contract of `Ironing`.

* `equation_3_128`: at a type where the schedule is not flat, the output is the pointwise second
  best.
* `claim_3_bunching_ends`, `equation_3_129`, `equation_3_130`, `equation_3_131`: the output of a
  bunching interval `(θ₀, θ₁)`; `claim_3_bunching_boundary`: `q̄ = qSB(θ₀) = qSB(θ₁)`.
* `ironMultiplier`: the multiplier `μ` of (3.124); `equation_3_127`: its derivative.
  `claim_3_multiplier`: at an optimal contract `μ ≥ 0`, with `μ = 0` at all types that are not
  interior to a bunching interval; `claim_3_pontryagin_iff`: for contracts with positive outputs
  these conditions are necessary and sufficient for optimality.
* `claim_3_bunching`, `claim_3_bunching_example`: a type distribution for which `qSB` is not
  monotone and every optimal contract has the bunching interval `(7/4, 17/8)`.

Corrections. (3.127) has the wrong sign: from (3.126), `μ̇ = -∂H/∂q = -(S'(q) - θ - F/f) f`. With
the printed sign the multiplier would be negative on bunching intervals. (3.128) at the ends of a
bunching interval requires a density that is continuous there and an upper end below `θ̄`.
-/

namespace Incentives.ParticipationConstraints

open Incentives.RentExtraction
open MeasureTheory
open scoped Topology

variable {S S' : ℝ → ℝ} {D : MWG.MechanismDesign.TypeDensity} {q : ℝ → ℝ}

/-- The marginal type of the unit `c`, if the schedule exceeds `c` below `θ` but not above `θ`. -/
theorem levelCut_eq {θ c : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (h1 : ∀ x ∈ Set.Icc D.lo D.hi, x < θ → c < q x)
    (h2 : ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x ≤ c) : levelCut D.lo D.hi q c = θ := by
  obtain ⟨c1, c2, c3⟩ := levelCut_facts D.lo_lt_hi.le q c
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · obtain ⟨x, hx, h3, h4⟩ := c3 θ hθ.1 h
    exact absurd (h2 x hx h3) (not_le.2 h4)
  · obtain ⟨x, h3, h4⟩ := exists_between h
    have hx : x ∈ Set.Icc D.lo D.hi := ⟨c1.1.trans h3.le, h4.le.trans hθ.2⟩
    exact absurd (c2 x hx (h1 x hx h4)) (not_le.2 h3)

/-- If the schedule is at least `c > s` below `θ`, the marginal type of the unit `s` is at least
`θ`. -/
theorem levelCut_ge {θ s : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi)
    (h1 : ∀ x ∈ Set.Icc D.lo D.hi, x < θ → s < q x) : θ ≤ levelCut D.lo D.hi q s := by
  refine not_lt.1 fun h => ?_
  obtain ⟨c1, c2, -⟩ := levelCut_facts D.lo_lt_hi.le q s
  obtain ⟨x, h3, h4⟩ := exists_between h
  have hx : x ∈ Set.Icc D.lo D.hi := ⟨c1.1.trans h3.le, h4.le.trans hθ.2⟩
  exact absurd (c2 x hx (h1 x hx h4)) (not_le.2 h3)

/-- If the schedule is at least `c > 0` below `θ` and less than `c` above `θ`, and every unit has an
optimal marginal type, then `θ` is an optimal marginal type for the unit `c`. -/
theorem isCut_of_right (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hcut : ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s)) {θ c : ℝ} (hc : 0 < c)
    (hθ : θ ∈ Set.Icc D.lo D.hi) (h1 : ∀ x ∈ Set.Icc D.lo D.hi, x < θ → c ≤ q x)
    (h2 : ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x < c) : IsCut D (S' c) θ := by
  have hle := D.lo_lt_hi.le
  have hx : Filter.Tendsto (levelCut D.lo D.hi q) (𝓝[<] c) (𝓝 θ) := by
    refine tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hη.trans_le (levelCut_ge hθ fun x hx h3 => lt_of_lt_of_le hs (h1 x hx h3))
    · rcases lt_or_ge D.hi η with h | h
      · exact Filter.Eventually.of_forall fun s => (levelCut_facts hle q s).1.2.trans_lt h
      · obtain ⟨y, h3, h4⟩ := exists_between hη
        have hyI : y ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans h3.le, h4.le.trans h⟩
        filter_upwards [Ioo_mem_nhdsLT (h2 y hyI h3)] with s hs
        refine lt_of_le_of_lt (not_lt.1 fun h5 => ?_) h4
        obtain ⟨x, hx, h6, h7⟩ := (levelCut_facts hle q s).2.2 y hyI.1 h5
        exact absurd h7 (not_lt.2 ((hq hyI hx h6.le).trans hs.1.le))
  have hk : Filter.Tendsto S' (𝓝[<] c) (𝓝 (S' c)) :=
    ((conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds hc)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact isCut_limit hk hx (by filter_upwards [Ioo_mem_nhdsLT hc] with s hs using hcut s hs.1)

/-- The distribution function is differentiable where the density is continuous. -/
theorem cdf_hasDerivAt {θ : ℝ} (hc : ContinuousAt D.dens θ) : HasDerivAt D.cdf (D.dens θ) θ :=
  intervalIntegral.integral_hasDerivAt_right D.integrable_dens.intervalIntegrable
    D.measurable_dens.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- The first-order condition of an interior optimal marginal type: its virtual cost is the marginal
surplus. -/
theorem isCut_foc {k θ : ℝ} (h : IsCut D k θ) (hθ : θ ∈ Set.Ioo D.lo D.hi)
    (hc : ContinuousAt D.dens θ) : k = virtualCost D θ := by
  have hl : IsLocalMax (fun x => (k - x) * D.cdf x) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with y hy using h.2 y ⟨hy.1.le, hy.2.le⟩
  have h1 := hl.hasDerivAt_eq_zero (((hasDerivAt_id' θ).const_sub k).mul (cdf_hasDerivAt hc))
  have h2 := D.dens_pos θ ⟨hθ.1.le, hθ.2.le⟩
  unfold virtualCost
  field_simp
  linarith

/-- **(3.128)** (Laffont-Martimort, p. 140). Let `m` be an optimal contract and `θ` an interior type
with a positive output, at which the density is continuous, and which is not interior to a flat part
of the schedule: all lower types produce more, or all higher types produce less. Then
`S'(q(θ)) = θ + F(θ)/f(θ)`, so that `q(θ) = qSB(θ)`. -/
theorem equation_3_128 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo D.lo D.hi) (hq0 : 0 < m.1 θ) (hc : ContinuousAt D.dens θ)
    (hflat : (∀ x ∈ Set.Icc D.lo D.hi, x < θ → m.1 θ < m.1 x) ∨
      ∀ x ∈ Set.Icc D.lo D.hi, θ < x → m.1 x < m.1 θ) :
    S' (m.1 θ) = virtualCost D θ ∧ m.1 θ = sbOutput S D θ := by
  obtain ⟨f1, c1, -⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  have hq := (equation_2_126 f1.2.1).2
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have h : IsCut D (S' (m.1 θ)) θ := by
    rcases hflat with h | h
    · have := c1 _ hq0
      rwa [levelCut_eq hθ' h fun x hx hlt => hq hθ' hx hlt.le] at this
    · exact isCut_of_right hS hq c1 hq0 hθ' (fun x hx hlt => hq hx hθ' hlt.le) h
  have h2 := isCut_foc h hθ hc
  exact ⟨h2, (conc_eq_of_foc hS.concaveFn hq0 h2).symm⟩

/-- A bunching interval of a schedule: `q = c` on `(θ₀, θ₁)`, larger before and smaller after. -/
def Bunching (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ) (θ₀ θ₁ c : ℝ) : Prop :=
  (D.lo ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ D.hi) ∧ (∀ x ∈ Set.Ioo θ₀ θ₁, q x = c) ∧
    (∀ x ∈ Set.Icc D.lo D.hi, x < θ₀ → c < q x) ∧ ∀ x ∈ Set.Icc D.lo D.hi, θ₁ < x → q x < c

/-- **The ends of a bunching interval** (Laffont-Martimort, p. 140). At an optimal contract with the
bunching interval `(θ₀, θ₁)` and the output `c > 0`, both ends are optimal marginal types for the
unit `c`; and the most efficient types are never bunched, `θ₀ > θ̲`. -/
theorem claim_3_bunching_ends (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    IsCut D (S' c) θ₀ ∧ IsCut D (S' c) θ₁ ∧ D.lo < θ₀ := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
  obtain ⟨f1, c1, -⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  have hq := (equation_2_126 f1.2.1).2
  have h0 : θ₀ ∈ Set.Icc D.lo D.hi := ⟨a1, a2.le.trans a3⟩
  have h1 : θ₁ ∈ Set.Icc D.lo D.hi := ⟨a1.trans a2.le, a3⟩
  have k0 : IsCut D (S' c) θ₀ := by
    have := c1 _ hc
    rwa [levelCut_eq h0 b2 fun x hx hlt => by
      obtain ⟨y, h2, h3⟩ := exists_between (lt_min hlt a2)
      rw [← b1 y ⟨h2, h3.trans_le (min_le_right _ _)⟩]
      exact hq ⟨a1.trans h2.le, (h3.le.trans (min_le_left _ _)).trans hx.2⟩ hx
        (h3.le.trans (min_le_left _ _))] at this
  have k1 : IsCut D (S' c) θ₁ := by
    refine isCut_of_right hS hq c1 hc h1 (fun x hx hlt => ?_) b3
    obtain ⟨y, h2, h3⟩ := exists_between (max_lt hlt a2)
    rw [← b1 y ⟨(le_max_right _ _).trans_lt h2, h3⟩]
    exact hq hx ⟨hx.1.trans ((le_max_left _ _).trans h2.le), h3.le.trans a3⟩
      ((le_max_left _ _).trans h2.le)
  refine ⟨k0, k1, lt_of_le_of_ne a1 fun he => ?_⟩
  -- if `θ₀ = lo`, the value is zero, so `S'(c) = θ₁`, but then lower cuts are better
  have e1 := k0.2 θ₁ h1
  have e2 := k1.2 θ₀ h0
  rw [← he, (cdf_ends D).1, mul_zero] at e1 e2
  have hF := cdf_pos D (he ▸ a2) a3
  have e3 : S' c - θ₁ = 0 := (mul_eq_zero.1 (le_antisymm e1 e2)).resolve_right hF.ne'
  obtain ⟨y, h2, h3⟩ := exists_between a2
  have hyI : y ∈ Set.Icc D.lo D.hi := ⟨a1.trans h2.le, h3.le.trans a3⟩
  have e4 := k0.2 y hyI
  rw [← he, (cdf_ends D).1, mul_zero] at e4
  exact absurd e4 (not_le.2 (mul_pos (by linarith) (cdf_pos D (he ▸ h2) hyI.2)))

/-- **(3.131)** (Laffont-Martimort, p. 140): the output of a bunching interval of an optimal
contract satisfies `S'(q̄) = (θ₁ F(θ₁) - θ₀ F(θ₀))/(F(θ₁) - F(θ₀))`. -/
theorem equation_3_131 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    S' c = (θ₁ * D.cdf θ₁ - θ₀ * D.cdf θ₀) / (D.cdf θ₁ - D.cdf θ₀) := by
  obtain ⟨k0, k1, -⟩ := claim_3_bunching_ends hS hb hm hc h
  have h1 := (cdf_strictMonoOn D).1 k0.1 k1.1 h.1.2.1
  rw [eq_div_iff (sub_pos.2 h1).ne']
  linarith [k0.2 θ₁ k1.1, k1.2 θ₀ k0.1]

/-- **(3.129)** (Laffont-Martimort, p. 140): on average over a bunching interval the marginal
surplus equals the virtual cost; and up to any type `θ` in the interval the average virtual cost is
at least the marginal surplus, which is the sign condition `μ ≥ 0`. -/
theorem equation_3_129 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    ∫ u in θ₀..θ₁, (S' c - virtualCost D u) * D.dens u = 0 ∧
      ∀ θ ∈ Set.Icc θ₀ θ₁, ∫ u in θ₀..θ, (S' c - virtualCost D u) * D.dens u ≤ 0 := by
  obtain ⟨k0, k1, -⟩ := claim_3_bunching_ends hS hb hm hc h
  obtain ⟨i, hi⟩ := integral_virtual_eq D (S' c)
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  have e : ∀ θ ∈ Set.Icc D.lo D.hi, ∫ u in θ₀..θ, (S' c - virtualCost D u) * D.dens u =
      (S' c - θ) * D.cdf θ - (S' c - θ₀) * D.cdf θ₀ := fun θ hθ => by
    have sub : ∀ x ∈ Set.Icc D.lo D.hi, Set.uIcc D.lo x ⊆ Set.uIcc D.lo D.hi := fun x hx => by
      rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hlo hx
    rw [← hi θ hθ, ← hi θ₀ k0.1, intervalIntegral.integral_interval_sub_left
      (i.mono_set (sub θ hθ)) (i.mono_set (sub θ₀ k0.1))]
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [e θ₁ k1.1]; linarith [k0.2 θ₁ k1.1, k1.2 θ₀ k0.1]
  · have hθ' : θ ∈ Set.Icc D.lo D.hi := ⟨k0.1.1.trans hθ.1, hθ.2.trans k1.1.2⟩
    rw [e θ hθ']; linarith [k0.2 θ hθ']

/-- **(3.130)** (Laffont-Martimort, p. 140):
`S'(q̄) = (∫_{θ₀}^{θ₁} (u f(u) + F(u)) du)/(∫_{θ₀}^{θ₁} f(u) du)`. -/
theorem equation_3_130 (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    S' c = (∫ u in θ₀..θ₁, (u * D.dens u + D.cdf u)) / ∫ u in θ₀..θ₁, D.dens u := by
  obtain ⟨k0, k1, -⟩ := claim_3_bunching_ends hS hb hm hc h
  obtain ⟨i, hi⟩ := integral_cost_eq D
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  have sub : ∀ x ∈ Set.Icc D.lo D.hi, Set.uIcc D.lo x ⊆ Set.uIcc D.lo D.hi := fun x hx => by
    rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hlo hx
  rw [equation_3_131 hS hb hm hc h, (cdf_strictMonoOn D).2 θ₀ k0.1 θ₁ k1.1, ← hi θ₁ k1.1,
    ← hi θ₀ k0.1, intervalIntegral.integral_interval_sub_left (i.mono_set (sub θ₁ k1.1))
      (i.mono_set (sub θ₀ k0.1))]

/-- **The equations for `θ₀`, `θ₁`, `q̄`** (Laffont-Martimort, p. 140): if the density is continuous
at the ends of a bunching interval, `q̄ = qSB(θ₀)`, and `q̄ = qSB(θ₁)` if `θ₁ < θ̄`. -/
theorem claim_3_bunching_boundary (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h : Bunching D m.1 θ₀ θ₁ c) :
    (ContinuousAt D.dens θ₀ → S' c = virtualCost D θ₀ ∧ c = sbOutput S D θ₀) ∧
      (θ₁ < D.hi → ContinuousAt D.dens θ₁ → S' c = virtualCost D θ₁ ∧ c = sbOutput S D θ₁) := by
  obtain ⟨k0, k1, h0⟩ := claim_3_bunching_ends hS hb hm hc h
  constructor
  · intro hd
    have := isCut_foc k0 ⟨h0, h.1.2.1.trans_le h.1.2.2⟩ hd
    exact ⟨this, (conc_eq_of_foc hS.concaveFn hc this).symm⟩
  · intro h1 hd
    have := isCut_foc k1 ⟨h0.trans h.1.2.1, h1⟩ hd
    exact ⟨this, (conc_eq_of_foc hS.concaveFn hc this).symm⟩

/-! ## The multiplier -/

/-- The multiplier `μ` of (3.124): `μ(θ) = -∫_{θ̲}^θ (S'(q(u)) - u - F(u)/f(u)) f(u) du`. -/
noncomputable def ironMultiplier (S' : ℝ → ℝ) (D : MWG.MechanismDesign.TypeDensity) (q : ℝ → ℝ)
    (θ : ℝ) : ℝ := ∫ u in D.lo..θ, (virtualCost D u - S' (q u)) * D.dens u

/-- `S' ∘ q` is nondecreasing, and the integrand of the multiplier is integrable. -/
theorem ironMultiplier_integrable (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ) :
    MonotoneOn (fun θ => S' (q θ)) (Set.Icc D.lo D.hi) ∧
      IntervalIntegrable (fun u => S' (q u) * D.dens u) volume D.lo D.hi ∧
      IntervalIntegrable (fun u => (virtualCost D u - S' (q u)) * D.dens u) volume D.lo D.hi := by
  have hm : MonotoneOn (fun θ => S' (q θ)) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    hS.anti.antitoneOn (hq0 y hy) (hq0 x hx) (hq hx hy hxy)
  have i1 : IntervalIntegrable (fun u => S' (q u) * D.dens u) volume D.lo D.hi := by
    refine (antitone_mul_dens D (g := fun θ => -S' (q θ)) hm.neg).neg.congr fun u _ => ?_
    simp
  refine ⟨hm, i1, ((integral_virtual_eq D 0).1.neg.sub i1).congr fun u _ => ?_⟩
  simp only [Pi.neg_apply]
  ring

/-- **(3.127) with the corrected sign** (Laffont-Martimort, p. 139): at a type where the density and
the output are continuous, `μ̇ = -(S'(q) - θ - F/f) f = -∂H/∂q`. -/
theorem equation_3_127 (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ) {θ : ℝ} (hθ : θ ∈ Set.Ioo D.lo D.hi)
    (hf : ContinuousAt D.dens θ) (hqc : ContinuousAt q θ) :
    HasDerivAt (ironMultiplier S' D q) (-((S' (q θ) - virtualCost D θ) * D.dens θ)) θ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  obtain ⟨-, -, i⟩ := ironMultiplier_integrable hS hq hq0
  have hsub : Set.uIcc D.lo θ ⊆ Set.uIcc D.lo D.hi := by
    rw [Set.uIcc_of_le D.lo_lt_hi.le]; exact Set.uIcc_subset_Icc ⟨le_rfl, D.lo_lt_hi.le⟩ hθ'
  have hd0 := D.dens_pos θ hθ'
  have hc : ContinuousAt (fun u => (virtualCost D u - S' (q u)) * D.dens u) θ := by
    refine ContinuousAt.mul (ContinuousAt.sub ?_ ?_) hf
    · unfold virtualCost
      exact continuousAt_id.add ((cdf_hasDerivAt hf).continuousAt.div hf hd0.ne')
    · exact ContinuousAt.comp (f := q) ((conc_deriv_continuous hS.concaveFn).continuousAt
        (Ioi_mem_nhds (hq0 θ hθ'))) hqc
  have hmeas : StronglyMeasurableAtFilter (fun u => (virtualCost D u - S' (q u)) * D.dens u)
      (𝓝 θ) volume := ⟨Set.Ioc D.lo D.hi, Filter.mem_of_superset (Ioo_mem_nhds hθ.1 hθ.2)
        Set.Ioo_subset_Ioc_self,
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le D.lo_lt_hi.le).1 i).aestronglyMeasurable⟩
  exact (intervalIntegral.integral_hasDerivAt_right (i.mono_set hsub) hmeas hc).congr_deriv (by
    ring)

/-- **The multiplier of the monotonicity constraint** (Laffont-Martimort, pp. 139-140), necessity.
At an optimal contract with positive outputs, `μ(θ)` is the loss from cutting the unit `q(θ)` at `θ`
instead of at an optimal marginal type; so `μ ≥ 0`, and `μ(θ) = 0` iff `θ` is an optimal marginal
type for the unit `q(θ)`. This is so at `θ̲`, at `θ̄` and at every type that is not interior to a
flat part. -/
theorem claim_3_multiplier (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ)
    (hcut : ∀ s, 0 < s → IsCut D (S' s) (levelCut D.lo D.hi q s)) :
    (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D q θ ∧
      (ironMultiplier S' D q θ = 0 ↔ IsCut D (S' (q θ)) θ)) ∧
    ∀ θ ∈ Set.Icc D.lo D.hi, ((∀ x ∈ Set.Icc D.lo D.hi, x < θ → q θ < q x) ∨
      ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x < q θ) → ironMultiplier S' D q θ = 0 := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  obtain ⟨hk, i1, i2⟩ := ironMultiplier_integrable hS hq hq0
  obtain ⟨hF, hdif⟩ := cdf_strictMonoOn D
  choose A hA using fun θ => isCut_exists D (S' (q θ))
  let M : ℝ → ℝ := fun θ => (S' (q θ) - A θ) * D.cdf (A θ)
  have hMle : ∀ θ, ∀ y ∈ Set.Icc D.lo D.hi, (S' (q θ) - y) * D.cdf y ≤ M θ := fun θ => (hA θ).2
  have hMeq : ∀ θ y, IsCut D (S' (q θ)) y → M θ = (S' (q θ) - y) * D.cdf y := fun θ y hy =>
    le_antisymm (hy.2 _ (hA θ).1) ((hA θ).2 y hy.1)
  have sub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, Set.uIcc x y ⊆
      Set.uIcc D.lo D.hi := fun x hx y hy => by
    rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hx hy
  -- the multiplier in terms of `∫ S'(q) f`
  have eμ : ∀ θ ∈ Set.Icc D.lo D.hi, ironMultiplier S' D q θ =
      θ * D.cdf θ - ∫ u in D.lo..θ, S' (q u) * D.dens u := fun θ hθ => by
    obtain ⟨j1, j2⟩ := integral_virtual_eq D 0
    have e : ironMultiplier S' D q θ = ∫ u in D.lo..θ,
        (-((0 - virtualCost D u) * D.dens u) - S' (q u) * D.dens u) :=
      intervalIntegral.integral_congr fun u _ => by ring
    have jn : IntervalIntegrable (fun u => -((0 - virtualCost D u) * D.dens u)) volume
        D.lo D.hi := j1.neg
    rw [e, intervalIntegral.integral_sub (jn.mono_set (sub _ hlo θ hθ))
      (i1.mono_set (sub _ hlo θ hθ)), intervalIntegral.integral_neg, j2 θ hθ]
    ring
  have hconst := const_of_cross hle (G := fun θ => M θ - S' (q θ) * D.cdf θ +
    ∫ u in D.lo..θ, S' (q u) * D.dens u) hk (cdf_continuousOn D) (fun x hx y hy hxy => by
      have hkxy : S' (q x) ≤ S' (q y) := hk hx hy hxy
      -- bounds for the change of `M`
      have b1 : M y - M x ≤ (S' (q y) - S' (q x)) * D.cdf y := by
        have h1 := hcut (q y) (hq0 y hy)
        have h2 : levelCut D.lo D.hi q (q y) ≤ y := by
          refine not_lt.1 fun h => ?_
          obtain ⟨z, hz, h3, h4⟩ := (levelCut_facts hle q (q y)).2.2 y hy.1 h
          exact absurd (hq hy hz h3.le) (not_le.2 h4)
        have h3 := hMle x _ h1.1
        have h4 := mul_le_mul_of_nonneg_left (hF.monotoneOn h1.1 hy h2) (sub_nonneg.2 hkxy)
        rw [hMeq y _ h1]; linarith
      have b2 : (S' (q y) - S' (q x)) * D.cdf x ≤ M y - M x := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hct := (conc_deriv_continuous hS.concaveFn).continuousAt (Ioi_mem_nhds (hq0 x hx))
        have hev := (hct.eventually (gt_mem_nhds (show S' (q x) < S' (q x) + ε by linarith)))
        obtain ⟨s, h5, h6⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (hq0 x hx))).exists
        have h1 := hcut s h6.1
        have h2 : x ≤ levelCut D.lo D.hi q s := (levelCut_facts hle q s).2.1 x hx h6.2
        have h3 := hMle y _ h1.1
        have h4 := mul_le_mul_of_nonneg_left (hF.monotoneOn hx h1.1 h2) (sub_nonneg.2 hkxy)
        have h7 := h1.2 _ (hA x).1
        have h8 : S' (q x) ≤ S' s := hS.anti.antitoneOn h6.1 (hq0 x hx) h6.2.le
        have f0 : 0 ≤ D.cdf (A x) := by
          rw [← (cdf_ends D).1]; exact hF.monotoneOn hlo (hA x).1 (hA x).1.1
        have f1 : D.cdf (levelCut D.lo D.hi q s) ≤ 1 := by
          rw [← (cdf_ends D).2]; exact hF.monotoneOn h1.1 ⟨hle, le_rfl⟩ h1.1.2
        have h9 := mul_le_mul_of_nonneg_left f1 (sub_nonneg.2 h8)
        have h10 := mul_nonneg (sub_nonneg.2 h8) f0
        have e : M x = (S' (q x) - A x) * D.cdf (A x) := rfl
        rw [e]
        linarith
      have j : IntervalIntegrable D.dens volume x y := D.integrable_dens.intervalIntegrable
      have b3 : S' (q x) * (D.cdf y - D.cdf x) ≤ ∫ u in x..y, S' (q u) * D.dens u := by
        rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hxy (j.const_mul _) (i1.mono_set (sub x hx y hy))
          fun u hu => mul_le_mul_of_nonneg_right (hk hx ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1)
            (D.dens_nonneg u)
      have b4 : ∫ u in x..y, S' (q u) * D.dens u ≤ S' (q y) * (D.cdf y - D.cdf x) := by
        rw [← hdif x hx y hy, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hxy (i1.mono_set (sub x hx y hy)) (j.const_mul _)
          fun u hu => mul_le_mul_of_nonneg_right (hk ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hy hu.2)
            (D.dens_nonneg u)
      rw [← intervalIntegral.integral_interval_sub_left (i1.mono_set (sub _ hlo y hy))
        (i1.mono_set (sub _ hlo x hx))] at b3 b4
      rw [abs_le]
      constructor <;> linarith)
  have hM0 : M D.lo = 0 := by
    have h1 := hcut (q D.lo) (hq0 _ hlo)
    rw [levelCut_top fun θ hθ => hq hlo hθ hθ.1] at h1
    rw [hMeq _ _ h1, (cdf_ends D).1, mul_zero]
  have main : ∀ θ ∈ Set.Icc D.lo D.hi, ironMultiplier S' D q θ =
      M θ - (S' (q θ) - θ) * D.cdf θ := fun θ hθ => by
    have h1 := hconst θ hθ
    simp only [hM0, (cdf_ends D).1, intervalIntegral.integral_same, mul_zero, sub_zero,
      add_zero] at h1
    rw [eμ θ hθ]; linarith
  have hiff : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D q θ ∧
      (ironMultiplier S' D q θ = 0 ↔ IsCut D (S' (q θ)) θ) := fun θ hθ => by
    rw [main θ hθ]
    refine ⟨sub_nonneg.2 (hMle θ θ hθ), fun h => ⟨hθ, fun y hy => ?_⟩, fun h => ?_⟩
    · rw [← sub_eq_zero.1 h]; exact hMle θ y hy
    · rw [hMeq θ θ h, sub_self]
  refine ⟨hiff, fun θ hθ hflat => (hiff θ hθ).2.2 ?_⟩
  rcases hflat with h | h
  · have := hcut _ (hq0 θ hθ)
    rwa [levelCut_eq hθ h fun x hx hlt => hq hθ hx hlt.le] at this
  · exact isCut_of_right hS hq hcut (hq0 θ hθ) hθ (fun x hx hlt => hq hx hθ hlt.le) h

/-- **Sufficiency of the Pontryagin conditions.** If `μ ≥ 0` and `μ = 0` at every type that is not
interior to a flat part, the schedule maximises the expected virtual surplus. -/
theorem multiplier_sufficient (hS : SurplusFn S S') (hq : AntitoneOn q (Set.Icc D.lo D.hi))
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < q θ)
    (h1 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D q θ)
    (h2 : ∀ θ ∈ Set.Icc D.lo D.hi, ((∀ x ∈ Set.Icc D.lo D.hi, x < θ → q θ < q x) ∨
      ∀ x ∈ Set.Icc D.lo D.hi, θ < x → q x < q θ) → ironMultiplier S' D q θ = 0)
    {p : ℝ → ℝ} (hp : Schedule D p) : virtualValue S D p ≤ virtualValue S D q := by
  have hle := D.lo_lt_hi.le
  have hlo : D.lo ∈ Set.Icc D.lo D.hi := ⟨le_rfl, hle⟩
  obtain ⟨-, -, i⟩ := ironMultiplier_integrable hS hq hq0
  have hqs : Schedule D q := ⟨hq, fun θ hθ => (hq0 θ hθ).le⟩
  set Q := max (p D.lo) (q D.lo) with hQ
  have hQ0 : 0 ≤ Q := (hp.2 _ hlo).trans (le_max_left _ _)
  obtain ⟨a1, a2⟩ := layer_cake hle hQ0 hp.1 (fun θ hθ => ⟨hp.2 θ hθ, (hp.1 hlo hθ hθ.1).trans
    (le_max_left _ _)⟩) (intervalIntegrable_const (c := (1 : ℝ))) i
  obtain ⟨b1, b2⟩ := layer_cake hle hQ0 hq (fun θ hθ => ⟨(hq0 θ hθ).le, (hq hlo hθ hθ.1).trans
    (le_max_right _ _)⟩) (intervalIntegrable_const (c := (1 : ℝ))) i
  have hbz : ∀ s, 1 * ∫ θ in D.lo..levelCut D.lo D.hi q s,
      (virtualCost D θ - S' (q θ)) * D.dens θ = 0 := fun s => by
    obtain ⟨c1, c2, c3⟩ := levelCut_facts hle q s
    rw [one_mul]
    refine h2 _ c1 ?_
    rcases lt_or_ge s (q (levelCut D.lo D.hi q s)) with h | h
    · refine Or.inr fun x hx hlt => lt_of_le_of_lt (not_lt.1 fun h3 => ?_) h
      exact absurd (c2 x hx h3) (not_le.2 hlt)
    · exact Or.inl fun x hx hlt => h.trans_lt (levelCut_below hle hq hx.1 hlt)
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => hbz s,
    intervalIntegral.integral_zero] at b2
  have ha : 0 ≤ ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..p θ, (1 : ℝ)) *
      ((virtualCost D θ - S' (q θ)) * D.dens θ) := by
    rw [a2]
    refine intervalIntegral.integral_nonneg hQ0 fun s _ => ?_
    rw [one_mul]
    exact h1 _ (levelCut_facts hle p s).1
  have ip := (virtual_integrable hS D hp.1 hp.2).2.2.2
  have iq := (virtual_integrable hS D hqs.1 hqs.2).2.2.2
  have hbd : ∀ r, Schedule D r → IntervalIntegrable (fun θ => (∫ s in (0 : ℝ)..r θ, (1 : ℝ)) *
      ((virtualCost D θ - S' (q θ)) * D.dens θ)) volume D.lo D.hi := fun r hr => by
    have hri : IntervalIntegrable r volume D.lo D.hi := by
      apply AntitoneOn.intervalIntegrable; rw [Set.uIcc_of_le hle]; exact hr.1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at i hri ⊢
    refine Integrable.bdd_mul (c := r D.lo) i ?_ ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx => ?_))
    · refine hri.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x => ?_)
      simp
    · have hx' := Set.Ioc_subset_Icc_self hx
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      rw [Real.norm_eq_abs, abs_of_nonneg (hr.2 x hx')]
      exact hr.1 hlo hx' hx'.1
  have hmain : virtualValue S D p - virtualValue S D q ≤
      -(∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..p θ, (1 : ℝ)) *
        ((virtualCost D θ - S' (q θ)) * D.dens θ)) +
      ∫ θ in D.lo..D.hi, (∫ s in (0 : ℝ)..q θ, (1 : ℝ)) *
        ((virtualCost D θ - S' (q θ)) * D.dens θ) := by
    have hn : IntervalIntegrable (fun θ => -((∫ s in (0 : ℝ)..p θ, (1 : ℝ)) *
        ((virtualCost D θ - S' (q θ)) * D.dens θ))) volume D.lo D.hi := (hbd p hp).neg
    unfold virtualValue
    rw [← intervalIntegral.integral_sub ip iq, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hn (hbd q hqs)]
    refine intervalIntegral.integral_mono_on hle (ip.sub iq) (hn.add (hbd q hqs))
      fun θ hθ => ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have h3 := mul_le_mul_of_nonneg_right (hS.concaveFn.le_tangent (hq0 θ hθ) (hp.2 θ hθ))
      (D.dens_nonneg θ)
    linarith
  rw [b2] at hmain
  linarith

/-- **Equivalence with the first-order conditions** (Laffont-Martimort, pp. 139-140). For a feasible
mechanism with positive outputs, optimality is equivalent to the Pontryagin conditions: `U(θ̄) = 0`,
the multiplier `μ` is nonnegative, and it vanishes at every type that is not interior to a flat part
of the schedule (so at `θ̲` and `θ̄`, the transversality conditions). -/
theorem claim_3_pontryagin_iff (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : ScreenFeasible D m)
    (hq0 : ∀ θ ∈ Set.Icc D.lo D.hi, 0 < m.1 θ) :
    IsBest (ScreenFeasible D) (screenPayoff S D) m ↔ m.2 D.hi - D.hi * m.1 D.hi = 0 ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ ironMultiplier S' D m.1 θ) ∧
      ∀ θ ∈ Set.Icc D.lo D.hi, ((∀ x ∈ Set.Icc D.lo D.hi, x < θ → m.1 θ < m.1 x) ∨
        ∀ x ∈ Set.Icc D.lo D.hi, θ < x → m.1 x < m.1 θ) → ironMultiplier S' D m.1 θ = 0 := by
  have hq := (equation_2_126 hm.2.1).2
  rw [claim_3_ironing_optimal_iff hS hb]
  constructor
  · rintro ⟨-, h1, h2⟩
    obtain ⟨a1, a2⟩ := claim_3_multiplier hS hq hq0 h1
    exact ⟨h2, fun θ hθ => (a1 θ hθ).1, a2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hm, ironing_necessary hS hb ⟨hq, fun θ hθ => (hq0 θ hθ).le⟩ fun p hp =>
      multiplier_sufficient hS hq hq0 h2 h3 hp, h1⟩

/-! ## An example with bunching -/

/-- **When there is bunching.** If two types `θ₀ < θ₁` are both optimal marginal types for the unit
`c > 0`, every optimal contract gives the output `c` to all types between them. -/
theorem claim_3_bunching (hS : SurplusFn S S') (hb : ∃ b, 0 < b ∧ S' b < D.lo)
    {m : (ℝ → ℝ) × (ℝ → ℝ)} (hm : IsBest (ScreenFeasible D) (screenPayoff S D) m) {θ₀ θ₁ c : ℝ}
    (hc : 0 < c) (h0 : IsCut D (S' c) θ₀) (h1 : IsCut D (S' c) θ₁) :
    ∀ θ ∈ Set.Ioo θ₀ θ₁, m.1 θ = c := by
  intro θ hθ
  obtain ⟨f1, c1, -⟩ := (claim_3_ironing_optimal_iff hS hb).1 hm
  have hq := (equation_2_126 f1.2.1).2
  have hle := D.lo_lt_hi.le
  have hθ' : θ ∈ Set.Icc D.lo D.hi := ⟨h0.1.1.trans hθ.1.le, hθ.2.le.trans h1.1.2⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_)
    (le_of_forall_lt_imp_le_of_dense fun s hs => ?_)
  · have hs0 := hc.trans hs
    have h2 := isCut_mono (hS.anti hc hs0 hs) (c1 s hs0) h0
    refine not_lt.1 fun h3 => ?_
    exact absurd ((levelCut_facts hle m.1 s).2.1 θ hθ' h3) (not_le.2 (h2.trans_lt hθ.1))
  · rcases le_or_gt s 0 with h | hs0
    · exact h.trans (f1.1 θ hθ')
    · have h2 := isCut_mono (hS.anti hs0 hc hs) h1 (c1 s hs0)
      exact (levelCut_below hle hq hθ'.1 (hθ.2.trans_le h2)).le

/-- A density on `[1, 3]`: `1/5` up to 2 and `4/5` above 2. -/
noncomputable def stepDens (x : ℝ) : ℝ :=
  (Set.Icc (1 : ℝ) 3).indicator (fun x => if x ≤ 2 then 1 / 5 else 4 / 5) x

theorem stepDens_integral : (∀ x, 1 ≤ x → x ≤ 2 → ∫ u in (1 : ℝ)..x, stepDens u = (x - 1) / 5) ∧
    ∀ x, 2 ≤ x → x ≤ 3 → ∫ u in (1 : ℝ)..x, stepDens u = 4 / 5 * (x - 7 / 4) := by
  have e1 : ∀ x, x ≤ 2 → ∀ u ∈ Set.Ioc 1 x, stepDens u = 1 / 5 := fun x hx u hu => by
    unfold stepDens
    rw [Set.indicator_of_mem (show u ∈ Set.Icc (1 : ℝ) 3 from ⟨hu.1.le, by linarith [hu.2]⟩),
      ite_eq_left (hu.2.trans hx)]
  have e2 : ∀ x, x ≤ 3 → ∀ u ∈ Set.Ioc 2 x, stepDens u = 4 / 5 := fun x hx u hu => by
    unfold stepDens
    rw [Set.indicator_of_mem (show u ∈ Set.Icc (1 : ℝ) 3 from
      ⟨by linarith [hu.1], hu.2.trans hx⟩), ite_eq_right (not_le.2 hu.1)]
  have c1 : ∀ x, 1 ≤ x → x ≤ 2 → IntervalIntegrable stepDens volume 1 x ∧
      ∫ u in (1 : ℝ)..x, stepDens u = (x - 1) / 5 := fun x h1 h2 => by
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
      exact (integrableOn_const (C := (1 / 5 : ℝ)) (by simp)).congr_fun
        (fun u hu => (e1 x h2 u hu).symm) measurableSet_Ioc
    · rw [intervalIntegral.integral_of_le h1, setIntegral_congr_fun measurableSet_Ioc (e1 x h2),
        ← intervalIntegral.integral_of_le h1, intervalIntegral.integral_const, smul_eq_mul]
      ring
  refine ⟨fun x h1 h2 => (c1 x h1 h2).2, fun x h1 h2 => ?_⟩
  have i2 : IntervalIntegrable stepDens volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
    exact (integrableOn_const (C := (4 / 5 : ℝ)) (by simp)).congr_fun
      (fun u hu => (e2 x h2 u hu).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals (c1 2 one_le_two le_rfl).1 i2,
    (c1 2 one_le_two le_rfl).2, intervalIntegral.integral_of_le h1,
    setIntegral_congr_fun measurableSet_Ioc (e2 x h2), ← intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The type distribution with density `stepDens`. -/
noncomputable def stepDensity : MWG.MechanismDesign.TypeDensity where
  lo := 1
  hi := 3
  lo_lt_hi := by norm_num
  dens := stepDens
  measurable_dens := (Measurable.ite measurableSet_Iic measurable_const
    measurable_const).indicator measurableSet_Icc
  dens_pos := fun x hx => by
    unfold stepDens
    rw [Set.indicator_of_mem hx]
    split_ifs <;> norm_num
  dens_eq_zero := fun _ hx => Set.indicator_of_notMem hx _
  integral_dens := by
    rw [stepDens_integral.2 3 (by norm_num) le_rfl]; norm_num

/-- **Example of bunching** (Laffont-Martimort, Appendix 3.1, Figure 3.13). With `S(q) = 2√q` and
the density `1/5` on `[1, 2]`, `4/5` on `(2, 3]`, the pointwise second best `qSB` is not monotone.
An optimal contract exists, and every optimal contract gives the output `4/25` to all types in
`(7/4, 17/8)`; this is `qSB` at both ends of the interval. -/
theorem claim_3_bunching_example : let D := stepDensity
    let S : ℝ → ℝ := fun q => 2 * √q
    ¬ AntitoneOn (sbOutput S D) (Set.Icc D.lo D.hi) ∧
    (sbOutput S D (7 / 4) = 4 / 25 ∧ sbOutput S D (17 / 8) = 4 / 25) ∧
    (∃ m, IsBest (ScreenFeasible D) (screenPayoff S D) m) ∧
    ∀ m, IsBest (ScreenFeasible D) (screenPayoff S D) m →
      ∀ θ ∈ Set.Ioo (7 / 4 : ℝ) (17 / 8), m.1 θ = 4 / 25 := by
  intro D S
  have hS := sqrtSurplus.1
  have hb : ∃ b : ℝ, 0 < b ∧ 1 / √b < D.lo := by
    refine ⟨4, by norm_num, ?_⟩
    change 1 / √4 < (1 : ℝ)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have F1 : ∀ x, 1 ≤ x → x ≤ 2 → D.cdf x = (x - 1) / 5 := stepDens_integral.1
  have F2 : ∀ x, 2 ≤ x → x ≤ 3 → D.cdf x = 4 / 5 * (x - 7 / 4) := stepDens_integral.2
  have d1 : ∀ x, 1 ≤ x → x ≤ 2 → D.dens x = 1 / 5 := fun x h1 h2 => by
    change stepDens x = _
    unfold stepDens
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (1 : ℝ) 3 from ⟨h1, by linarith⟩), ite_eq_left h2]
  have d2 : ∀ x, 2 < x → x ≤ 3 → D.dens x = 4 / 5 := fun x h1 h2 => by
    change stepDens x = _
    unfold stepDens
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (1 : ℝ) 3 from ⟨by linarith, h2⟩),
      ite_eq_right (not_le.2 h1)]
  have sb : ∀ x c : ℝ, 0 < c → virtualCost D x = 1 / c → sbOutput S D x = c ^ 2 :=
    fun x c hc h => by
    unfold sbOutput
    refine conc_eq_of_foc hS.concaveFn (by positivity) ?_
    rw [h, Real.sqrt_sq hc.le]
  have s1 : sbOutput S D (7 / 4) = 4 / 25 := by
    rw [sb (7 / 4) (2 / 5) (by norm_num) (by
      unfold virtualCost
      rw [F1 _ (by norm_num) (by norm_num), d1 _ (by norm_num) (by norm_num)]; norm_num)]
    norm_num
  have s2 : sbOutput S D (17 / 8) = 4 / 25 := by
    rw [sb (17 / 8) (2 / 5) (by norm_num) (by
      unfold virtualCost
      rw [F2 _ (by norm_num) (by norm_num), d2 _ (by norm_num) (by norm_num)]; norm_num)]
    norm_num
  have s3 : sbOutput S D 2 = 1 / 9 := by
    rw [sb 2 (1 / 3) (by norm_num) (by
      unfold virtualCost
      rw [F1 _ (by norm_num) le_rfl, d1 _ (by norm_num) le_rfl]; norm_num)]
    norm_num
  refine ⟨fun h => ?_, ⟨s1, s2⟩, claim_3_ironing_exists hS hb, fun m hm => ?_⟩
  · have := h (show (2 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num)
      (show (17 / 8 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num) (by norm_num)
    rw [s2, s3] at this
    norm_num at this
  · have hk : 1 / √(4 / 25 : ℝ) = 5 / 2 := by
      rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have bound : ∀ y ∈ Set.Icc (1 : ℝ) 3, (5 / 2 - y) * D.cdf y ≤ 9 / 80 := fun y hy => by
      rcases le_total y 2 with h | h
      · rw [F1 y hy.1 h]; nlinarith [sq_nonneg (y - 7 / 4)]
      · rw [F2 y h hy.2]; nlinarith [sq_nonneg (y - 17 / 8)]
    refine claim_3_bunching hS hb hm (by norm_num) (θ₀ := 7 / 4) (θ₁ := 17 / 8) ?_ ?_
    · refine ⟨show (7 / 4 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num, fun y hy => ?_⟩
      rw [hk, F1 (7 / 4) (by norm_num) (by norm_num)]
      exact (bound y hy).trans (by norm_num)
    · refine ⟨show (17 / 8 : ℝ) ∈ Set.Icc (1 : ℝ) 3 by constructor <;> norm_num, fun y hy => ?_⟩
      rw [hk, F2 (17 / 8) (by norm_num) (by norm_num)]
      exact (bound y hy).trans (by norm_num)

end Incentives.ParticipationConstraints

set_option linter.style.longLine false
#print axioms Incentives.ParticipationConstraints.conc_spec
#print axioms Incentives.ParticipationConstraints.conc_eq
#print axioms Incentives.ParticipationConstraints.conc_iff_foc
#print axioms Incentives.ParticipationConstraints.conc_eq_of_foc
#print axioms Incentives.ParticipationConstraints.conc_pos_iff
#print axioms Incentives.ParticipationConstraints.conc_anti
#print axioms Incentives.ParticipationConstraints.conc_strictAnti
#print axioms Incentives.ParticipationConstraints.conc_strict
#print axioms Incentives.ParticipationConstraints.StrictMax
#print axioms Incentives.ParticipationConstraints.StrictMax.le
#print axioms Incentives.ParticipationConstraints.StrictMax.eq
#print axioms Incentives.ParticipationConstraints.conc_strictMax
#print axioms Incentives.ParticipationConstraints.poolCost
#print axioms Incentives.ParticipationConstraints.orderedMax
#print axioms Incentives.ParticipationConstraints.orderedMax_sep
#print axioms Incentives.ParticipationConstraints.orderedMax_pool
#print axioms Incentives.ParticipationConstraints.poolCost_between
#print axioms Incentives.ParticipationConstraints.ordered_max
#print axioms Incentives.ParticipationConstraints.kinkObj
#print axioms Incentives.ParticipationConstraints.kinkObj_le_right
#print axioms Incentives.ParticipationConstraints.kinkObj_le_left
#print axioms Incentives.ParticipationConstraints.kink_low
#print axioms Incentives.ParticipationConstraints.kink_high
#print axioms Incentives.ParticipationConstraints.conc_strictMonoOn
#print axioms Incentives.ParticipationConstraints.kink_mid
#print axioms Incentives.ParticipationConstraints.conc_deriv_gt
#print axioms Incentives.ParticipationConstraints.conc_deriv_lt
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.mk
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.S
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.S'
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.θL
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.Δθ
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.νL
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.νM
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.νH
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.conc
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.Δθ_pos
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.νL_pos
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.νM_pos
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.νH_pos
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.sum_eq
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.attain
#print axioms Incentives.ParticipationConstraints.TriMenu
#print axioms Incentives.ParticipationConstraints.TriMenu.mk
#print axioms Incentives.ParticipationConstraints.TriMenu.tL
#print axioms Incentives.ParticipationConstraints.TriMenu.qL
#print axioms Incentives.ParticipationConstraints.TriMenu.tM
#print axioms Incentives.ParticipationConstraints.TriMenu.qM
#print axioms Incentives.ParticipationConstraints.TriMenu.tH
#print axioms Incentives.ParticipationConstraints.TriMenu.qH
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.θM
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.θH
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.UL
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.UM
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.UH
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.IC
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.Feasible
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.payoff
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.Optimal
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.cM
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.cH
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.cP
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.lowOutputs
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.sbMenu
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.equation_3_1_6
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.equation_3_11
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.equation_3_12
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_local_global
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.payoff_eq
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.reduced
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_reduced_eq
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_reducedProgram
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.θL_lt_cM
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.θL_lt_cH
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.attain_of_le
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.poolCost_eq
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.cM_lt_cH_iff
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.lowOutputs_order
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.sbMenu_rents
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.sbMenu_feasible
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.proposition_3_1_optimal_iff
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.proposition_3_1_existsUnique
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.proposition_3_1_binding
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.proposition_3_1_separating
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.proposition_3_1_bunching
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.proposition_3_1_boundary
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_neglected_strict
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.MonotoneHazard
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.definition_3_1
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_inada_positive
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.sqrtThree
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.sqrtThree_regimes
#print axioms Incentives.ParticipationConstraints.AgentUtility
#print axioms Incentives.ParticipationConstraints.AgentUtility.mk
#print axioms Incentives.ParticipationConstraints.AgentUtility.diff
#print axioms Incentives.ParticipationConstraints.AgentUtility.ut_pos
#print axioms Incentives.ParticipationConstraints.AgentUtility.reach
#print axioms Incentives.ParticipationConstraints.mrs
#print axioms Incentives.ParticipationConstraints.equation_3_18
#print axioms Incentives.ParticipationConstraints.equation_3_18_neg
#print axioms Incentives.ParticipationConstraints.AgentUtility.path_deriv
#print axioms Incentives.ParticipationConstraints.AgentUtility.strictMono_t
#print axioms Incentives.ParticipationConstraints.AgentUtility.exists_indifference
#print axioms Incentives.ParticipationConstraints.AgentUtility.claim_3_single_crossing
#print axioms Incentives.ParticipationConstraints.AgentUtility.claim_3_single_crossing_neg
#print axioms Incentives.ParticipationConstraints.Crosses
#print axioms Incentives.ParticipationConstraints.claim_3_finite_local_global
#print axioms Incentives.ParticipationConstraints.linearUtility
#print axioms Incentives.ParticipationConstraints.linear_crosses
#print axioms Incentives.ParticipationConstraints.equation_3_133
#print axioms Incentives.ParticipationConstraints.equation_3_134
#print axioms Incentives.ParticipationConstraints.AgentUtility.equation_3_132
#print axioms Incentives.ParticipationConstraints.AgentUtility.report_deriv
#print axioms Incentives.ParticipationConstraints.AgentUtility.equation_3_138
#print axioms Incentives.ParticipationConstraints.AgentUtility.claim_3_continuum_local_global
#print axioms Incentives.ParticipationConstraints.claim_3_linear_spence_mirrlees
#print axioms Incentives.ParticipationConstraints.claim_3_continuum_instance
#print axioms Incentives.ParticipationConstraints.ManyTypeModel
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.mk
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.S
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.S'
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.N
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.θ
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.ν
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.conc
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.θ_lt
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.ν_pos
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.sum_eq
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.attain
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.cum
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.step
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.virt
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.rent
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.Feasible
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.payoff
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.Adm
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.value
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.mem_range
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.θ_strict
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.θ_mono
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.step_pos
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.cum_pos
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.cum_zero
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.virt_zero
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.θ_lt_virt
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.θ_le_virt
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.attain_of_le
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.rent_succ
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.rent_last
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.expected_rent
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.rent_le
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.payoff_le
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.adm_of_feasible
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.menu
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.rent_nonneg
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.menu_feasible
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.claim_3_many_optimal_iff
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.cap_value
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.claim_3_many_exists
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.claim_3_many_features
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.many_separate
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.MonotoneHazard
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.claim_3_many_hazard
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.sqrtMany
#print axioms Incentives.ParticipationConstraints.ManyTypeModel.sqrtMany_hazard
#print axioms Incentives.ParticipationConstraints.TwoDimModel
#print axioms Incentives.ParticipationConstraints.TwoDimModel.mk
#print axioms Incentives.ParticipationConstraints.TwoDimModel.S
#print axioms Incentives.ParticipationConstraints.TwoDimModel.S'
#print axioms Incentives.ParticipationConstraints.TwoDimModel.θL
#print axioms Incentives.ParticipationConstraints.TwoDimModel.Δθ
#print axioms Incentives.ParticipationConstraints.TwoDimModel.νL
#print axioms Incentives.ParticipationConstraints.TwoDimModel.νM
#print axioms Incentives.ParticipationConstraints.TwoDimModel.νH
#print axioms Incentives.ParticipationConstraints.TwoDimModel.conc
#print axioms Incentives.ParticipationConstraints.TwoDimModel.Δθ_pos
#print axioms Incentives.ParticipationConstraints.TwoDimModel.νL_pos
#print axioms Incentives.ParticipationConstraints.TwoDimModel.νM_pos
#print axioms Incentives.ParticipationConstraints.TwoDimModel.νH_pos
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sum_eq
#print axioms Incentives.ParticipationConstraints.TwoDimModel.attain
#print axioms Incentives.ParticipationConstraints.BiMenu
#print axioms Incentives.ParticipationConstraints.BiMenu.mk
#print axioms Incentives.ParticipationConstraints.BiMenu.t
#print axioms Incentives.ParticipationConstraints.BiMenu.q1
#print axioms Incentives.ParticipationConstraints.BiMenu.q2
#print axioms Incentives.ParticipationConstraints.TwoDimModel.cost
#print axioms Incentives.ParticipationConstraints.TwoDimModel.θH
#print axioms Incentives.ParticipationConstraints.TwoDimModel.U
#print axioms Incentives.ParticipationConstraints.TwoDimModel.IC
#print axioms Incentives.ParticipationConstraints.TwoDimModel.Feasible
#print axioms Incentives.ParticipationConstraints.TwoDimModel.net
#print axioms Incentives.ParticipationConstraints.TwoDimModel.payoff
#print axioms Incentives.ParticipationConstraints.TwoDimModel.corr
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_19
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_23
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_24
#print axioms Incentives.ParticipationConstraints.TwoDimModel.cHat
#print axioms Incentives.ParticipationConstraints.TwoDimModel.cBar
#print axioms Incentives.ParticipationConstraints.TwoDimModel.weight
#print axioms Incentives.ParticipationConstraints.TwoDimModel.Weak
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_29
#print axioms Incentives.ParticipationConstraints.TwoDimModel.weight_spec
#print axioms Incentives.ParticipationConstraints.TwoDimModel.qLow
#print axioms Incentives.ParticipationConstraints.TwoDimModel.qMix
#print axioms Incentives.ParticipationConstraints.TwoDimModel.qBar
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sbOut
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sbRent
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sbMenu
#print axioms Incentives.ParticipationConstraints.TwoDimModel.θL_lt_cHat
#print axioms Incentives.ParticipationConstraints.TwoDimModel.attain_of_le
#print axioms Incentives.ParticipationConstraints.TwoDimModel.outputs_order
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sbMenu_U
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sbMenu_feasible
#print axioms Incentives.ParticipationConstraints.TwoDimModel.virtualValue
#print axioms Incentives.ParticipationConstraints.TwoDimModel.payoff_eq
#print axioms Incentives.ParticipationConstraints.TwoDimModel.proposition_3_2_optimal_iff
#print axioms Incentives.ParticipationConstraints.TwoDimModel.proposition_3_2_common
#print axioms Incentives.ParticipationConstraints.TwoDimModel.proposition_3_2_weak
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_28
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_32
#print axioms Incentives.ParticipationConstraints.TwoDimModel.proposition_3_2_strong
#print axioms Incentives.ParticipationConstraints.TwoDimModel.claim_3_weak_local
#print axioms Incentives.ParticipationConstraints.TwoDimModel.claim_3_independent_weak
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_31
#print axioms Incentives.ParticipationConstraints.TwoDimModel.sqrtBi
#print axioms Incentives.ParticipationConstraints.TwoDimModel.claim_3_bi_positive
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_28_printed_false
#print axioms Incentives.ParticipationConstraints.TwoDimModel.equation_3_29_printed_false
#print axioms Incentives.ParticipationConstraints.TwoDimModel.claim_3_strong_two_type
#print axioms Incentives.ParticipationConstraints.TwoDimModel.claim_3_perfect_correlation
#print axioms Incentives.ParticipationConstraints.fixedCostProgram
#print axioms Incentives.ParticipationConstraints.claim_3_fixed_cost
#print axioms Incentives.ParticipationConstraints.claim_3_fixed_cost_shutdown
#print axioms Incentives.ParticipationConstraints.RetailMenu
#print axioms Incentives.ParticipationConstraints.RetailMenu.mk
#print axioms Incentives.ParticipationConstraints.RetailMenu.s
#print axioms Incentives.ParticipationConstraints.RetailMenu.q
#print axioms Incentives.ParticipationConstraints.retailProfit
#print axioms Incentives.ParticipationConstraints.claim_3_retail_change
#print axioms Incentives.ParticipationConstraints.RetailMenu.par
#print axioms Incentives.ParticipationConstraints.RetailMenu.Feasible
#print axioms Incentives.ParticipationConstraints.RetailMenu.payoff
#print axioms Incentives.ParticipationConstraints.retail_concave
#print axioms Incentives.ParticipationConstraints.retailModel
#print axioms Incentives.ParticipationConstraints.claim_3_retail_optimal_iff
#print axioms Incentives.ParticipationConstraints.claim_3_retail_inflexible
#print axioms Incentives.ParticipationConstraints.rentTwo
#print axioms Incentives.ParticipationConstraints.square
#print axioms Incentives.ParticipationConstraints.ScreenTwo
#print axioms Incentives.ParticipationConstraints.ScreenTwo.mk
#print axioms Incentives.ParticipationConstraints.ScreenTwo.meas
#print axioms Incentives.ParticipationConstraints.ScreenTwo.nonneg
#print axioms Incentives.ParticipationConstraints.ScreenTwo.ic
#print axioms Incentives.ParticipationConstraints.ScreenTwo.ir
#print axioms Incentives.ParticipationConstraints.ScreenTwo.integrable
#print axioms Incentives.ParticipationConstraints.cutOutput
#print axioms Incentives.ParticipationConstraints.cutTransfer
#print axioms Incentives.ParticipationConstraints.claim_3_exclusion
#print axioms Incentives.ParticipationConstraints.claim_3_exclusion_not_optimal
#print axioms Incentives.ParticipationConstraints.claim_3_exclusion_instance
#print axioms Incentives.ParticipationConstraints.OutsideModel
#print axioms Incentives.ParticipationConstraints.OutsideModel.mk
#print axioms Incentives.ParticipationConstraints.OutsideModel.G
#print axioms Incentives.ParticipationConstraints.OutsideModel.G'
#print axioms Incentives.ParticipationConstraints.OutsideModel.cL
#print axioms Incentives.ParticipationConstraints.OutsideModel.cH
#print axioms Incentives.ParticipationConstraints.OutsideModel.ν
#print axioms Incentives.ParticipationConstraints.OutsideModel.conc
#print axioms Incentives.ParticipationConstraints.OutsideModel.c_lt
#print axioms Incentives.ParticipationConstraints.OutsideModel.ν_pos
#print axioms Incentives.ParticipationConstraints.OutsideModel.ν_lt
#print axioms Incentives.ParticipationConstraints.OutsideModel.attain
#print axioms Incentives.ParticipationConstraints.OutsideModel.ofBasic
#print axioms Incentives.ParticipationConstraints.OutsideModel.Δ
#print axioms Incentives.ParticipationConstraints.OutsideModel.prog
#print axioms Incentives.ParticipationConstraints.OutsideModel.qL
#print axioms Incentives.ParticipationConstraints.OutsideModel.qH
#print axioms Incentives.ParticipationConstraints.OutsideModel.qSB
#print axioms Incentives.ParticipationConstraints.OutsideModel.cCI
#print axioms Incentives.ParticipationConstraints.OutsideModel.qCI
#print axioms Incentives.ParticipationConstraints.OutsideModel.Δ_pos
#print axioms Incentives.ParticipationConstraints.OutsideModel.k_pos
#print axioms Incentives.ParticipationConstraints.OutsideModel.k'_pos
#print axioms Incentives.ParticipationConstraints.OutsideModel.attain_of_le
#print axioms Incentives.ParticipationConstraints.OutsideModel.qL_spec
#print axioms Incentives.ParticipationConstraints.OutsideModel.qH_spec
#print axioms Incentives.ParticipationConstraints.OutsideModel.qSB_spec
#print axioms Incentives.ParticipationConstraints.OutsideModel.outputs_order
#print axioms Incentives.ParticipationConstraints.OutsideModel.outside_optimal_iff
#print axioms Incentives.ParticipationConstraints.OutsideModel.efficient_low
#print axioms Incentives.ParticipationConstraints.OutsideModel.efficient_mid
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_1
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_2
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_3
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_4
#print axioms Incentives.ParticipationConstraints.OutsideModel.qCI_spec
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_4_range
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_5
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_outside_exists
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_outside_transfers
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_case_4_rent_printed_false
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_rent_positive_iff
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_exclude_efficient
#print axioms Incentives.ParticipationConstraints.OutsideModel.claim_3_five_cases_instance
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.LowFeasible
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.cAttract
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.attractOutputs
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.attractMenu
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.attract_cost
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.attract_order
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_countervailing_three_iff
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_countervailing_pooling
#print axioms Incentives.ParticipationConstraints.ThreeTypeModel.claim_3_countervailing_pooling_instance
#print axioms Incentives.ParticipationConstraints.equation_3_36
#print axioms Incentives.ParticipationConstraints.bypassModel
#print axioms Incentives.ParticipationConstraints.claim_3_bypass_range
#print axioms Incentives.ParticipationConstraints.claim_3_bypass_no_countervailing
#print axioms Incentives.ParticipationConstraints.claim_3_bypass_instance
#print axioms Incentives.ParticipationConstraints.equation_3_44
#print axioms Incentives.ParticipationConstraints.claim_3_downsizing_reservation
#print axioms Incentives.ParticipationConstraints.DownsizingFeasible
#print axioms Incentives.ParticipationConstraints.downsizingPayoff
#print axioms Incentives.ParticipationConstraints.claim_3_downsizing_firstBest
#print axioms Incentives.ParticipationConstraints.claim_3_downsizing_iff
#print axioms Incentives.ParticipationConstraints.claim_3_downsizing_exists
#print axioms Incentives.ParticipationConstraints.claim_3_downsizing_smaller
#print axioms Incentives.ParticipationConstraints.TradeContract
#print axioms Incentives.ParticipationConstraints.TradeContract.mk
#print axioms Incentives.ParticipationConstraints.TradeContract.Ue
#print axioms Incentives.ParticipationConstraints.TradeContract.qe
#print axioms Incentives.ParticipationConstraints.TradeContract.ze
#print axioms Incentives.ParticipationConstraints.TradeContract.Ui
#print axioms Incentives.ParticipationConstraints.TradeContract.qi
#print axioms Incentives.ParticipationConstraints.TradeContract.zi
#print axioms Incentives.ParticipationConstraints.TradeFeasible
#print axioms Incentives.ParticipationConstraints.tradePayoff
#print axioms Incentives.ParticipationConstraints.quad_max
#print axioms Incentives.ParticipationConstraints.import_max
#print axioms Incentives.ParticipationConstraints.equation_3_50
#print axioms Incentives.ParticipationConstraints.claim_3_trade_case_3
#print axioms Incentives.ParticipationConstraints.claim_3_downsizing_instance
#print axioms Incentives.ParticipationConstraints.InsuranceModel
#print axioms Incentives.ParticipationConstraints.InsuranceModel.mk
#print axioms Incentives.ParticipationConstraints.InsuranceModel.u
#print axioms Incentives.ParticipationConstraints.InsuranceModel.u'
#print axioms Incentives.ParticipationConstraints.InsuranceModel.w
#print axioms Incentives.ParticipationConstraints.InsuranceModel.d
#print axioms Incentives.ParticipationConstraints.InsuranceModel.θ₁
#print axioms Incentives.ParticipationConstraints.InsuranceModel.θ₂
#print axioms Incentives.ParticipationConstraints.InsuranceModel.ν
#print axioms Incentives.ParticipationConstraints.InsuranceModel.util
#print axioms Incentives.ParticipationConstraints.InsuranceModel.d_pos
#print axioms Incentives.ParticipationConstraints.InsuranceModel.θ₁_pos
#print axioms Incentives.ParticipationConstraints.InsuranceModel.θ_lt
#print axioms Incentives.ParticipationConstraints.InsuranceModel.θ₂_lt
#print axioms Incentives.ParticipationConstraints.InsuranceModel.ν_pos
#print axioms Incentives.ParticipationConstraints.InsuranceModel.ν_lt
#print axioms Incentives.ParticipationConstraints.InsuranceMenu
#print axioms Incentives.ParticipationConstraints.InsuranceMenu.mk
#print axioms Incentives.ParticipationConstraints.InsuranceMenu.a
#print axioms Incentives.ParticipationConstraints.InsuranceMenu.n
#print axioms Incentives.ParticipationConstraints.InsuranceMenu.A
#print axioms Incentives.ParticipationConstraints.InsuranceMenu.N
#print axioms Incentives.ParticipationConstraints.InsuranceModel.EU
#print axioms Incentives.ParticipationConstraints.InsuranceModel.res
#print axioms Incentives.ParticipationConstraints.InsuranceModel.Feasible
#print axioms Incentives.ParticipationConstraints.InsuranceModel.profit
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h'
#print axioms Incentives.ParticipationConstraints.InsuranceModel.D
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h_u
#print axioms Incentives.ParticipationConstraints.InsuranceModel.exists_u
#print axioms Incentives.ParticipationConstraints.InsuranceModel.u_h
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h'_pos
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h_lt
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h_le
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h'_lt
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h_deriv
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h_jensen
#print axioms Incentives.ParticipationConstraints.InsuranceModel.D_pos
#print axioms Incentives.ParticipationConstraints.InsuranceModel.Δθ_pos
#print axioms Incentives.ParticipationConstraints.InsuranceModel.claim_3_insurance_reservation
#print axioms Incentives.ParticipationConstraints.InsuranceModel.res_le
#print axioms Incentives.ParticipationConstraints.InsuranceModel.claim_3_insurance_mrs
#print axioms Incentives.ParticipationConstraints.InsuranceModel.claim_3_insurance_firstBest
#print axioms Incentives.ParticipationConstraints.InsuranceModel.cost
#print axioms Incentives.ParticipationConstraints.InsuranceModel.cost'
#print axioms Incentives.ParticipationConstraints.InsuranceModel.args_le
#print axioms Incentives.ParticipationConstraints.InsuranceModel.cost_deriv
#print axioms Incentives.ParticipationConstraints.InsuranceModel.cost'_strictMono
#print axioms Incentives.ParticipationConstraints.InsuranceModel.cost_continuousOn
#print axioms Incentives.ParticipationConstraints.InsuranceModel.cost_strictConvex
#print axioms Incentives.ParticipationConstraints.InsuranceModel.exists_spread
#print axioms Incentives.ParticipationConstraints.InsuranceModel.spread
#print axioms Incentives.ParticipationConstraints.InsuranceModel.spread_mem
#print axioms Incentives.ParticipationConstraints.InsuranceModel.spread_min
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_66
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_65
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_68
#print axioms Incentives.ParticipationConstraints.InsuranceModel.sbMenu
#print axioms Incentives.ParticipationConstraints.InsuranceModel.sbMenu_utilities
#print axioms Incentives.ParticipationConstraints.InsuranceModel.sbMenu_feasible
#print axioms Incentives.ParticipationConstraints.InsuranceModel.low_cost_mono
#print axioms Incentives.ParticipationConstraints.InsuranceModel.claim_3_insurance_optimal_iff
#print axioms Incentives.ParticipationConstraints.InsuranceModel.claim_3_insurance_corner
#print axioms Incentives.ParticipationConstraints.InsuranceModel.claim_3_insurance_regimes
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_59
#print axioms Incentives.ParticipationConstraints.InsuranceModel.withRisk
#print axioms Incentives.ParticipationConstraints.InsuranceModel.h'_deriv
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_67
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_67_printed_false
#print axioms Incentives.ParticipationConstraints.InsuranceModel.equation_3_67_instance
#print axioms Incentives.ParticipationConstraints.Noise
#print axioms Incentives.ParticipationConstraints.Noise.mk
#print axioms Incentives.ParticipationConstraints.Noise.pos
#print axioms Incentives.ParticipationConstraints.Noise.mono
#print axioms Incentives.ParticipationConstraints.Noise.cont
#print axioms Incentives.ParticipationConstraints.Noise.low
#print axioms Incentives.ParticipationConstraints.Noise.high
#print axioms Incentives.ParticipationConstraints.Noise.mem
#print axioms Incentives.ParticipationConstraints.randomPayoff
#print axioms Incentives.ParticipationConstraints.RandomFeasible
#print axioms Incentives.ParticipationConstraints.randomReduced
#print axioms Incentives.ParticipationConstraints.virtualSB
#print axioms Incentives.ParticipationConstraints.SmallNoise
#print axioms Incentives.ParticipationConstraints.virtual_strict
#print axioms Incentives.ParticipationConstraints.virtual_le
#print axioms Incentives.ParticipationConstraints.high_value_mono
#print axioms Incentives.ParticipationConstraints.claim_3_small_noise
#print axioms Incentives.ParticipationConstraints.low_value_nonneg
#print axioms Incentives.ParticipationConstraints.small_output_bound
#print axioms Incentives.ParticipationConstraints.reduced_at_e
#print axioms Incentives.ParticipationConstraints.RandomMax
#print axioms Incentives.ParticipationConstraints.randomMax_exists
#print axioms Incentives.ParticipationConstraints.randomMax_facts
#print axioms Incentives.ParticipationConstraints.proposition_3_3_optimal_iff
#print axioms Incentives.ParticipationConstraints.proposition_3_3_exists
#print axioms Incentives.ParticipationConstraints.proposition_3_3
#print axioms Incentives.ParticipationConstraints.claim_3_posterior
#print axioms Incentives.ParticipationConstraints.claim_3_random_limit
#print axioms Incentives.ParticipationConstraints.claim_3_uniform_corner
#print axioms Incentives.ParticipationConstraints.claim_3_participation_lt_one
#print axioms Incentives.ParticipationConstraints.claim_3_interior_rent
#print axioms Incentives.ParticipationConstraints.claim_3_positive_rent
#print axioms Incentives.ParticipationConstraints.rampCdf
#print axioms Incentives.ParticipationConstraints.rampCdf_high
#print axioms Incentives.ParticipationConstraints.rampCdf_noise
#print axioms Incentives.ParticipationConstraints.rampCdf_mid
#print axioms Incentives.ParticipationConstraints.random_example
#print axioms Incentives.ParticipationConstraints.proposition_3_3_printed_false
#print axioms Incentives.ParticipationConstraints.claim_3_positive_rent_printed_false
#print axioms Incentives.ParticipationConstraints.claim_3_interior_instance
#print axioms Incentives.ParticipationConstraints.expectedRent
#print axioms Incentives.ParticipationConstraints.liabilityPayoff
#print axioms Incentives.ParticipationConstraints.LiabilityRents
#print axioms Incentives.ParticipationConstraints.LiabilityTransfers
#print axioms Incentives.ParticipationConstraints.liabilityPayoff_eq
#print axioms Incentives.ParticipationConstraints.ic_order
#print axioms Incentives.ParticipationConstraints.proposition_3_4_optimal_iff
#print axioms Incentives.ParticipationConstraints.proposition_3_4_first
#print axioms Incentives.ParticipationConstraints.proposition_3_4_second
#print axioms Incentives.ParticipationConstraints.proposition_3_4_third
#print axioms Incentives.ParticipationConstraints.meanCost
#print axioms Incentives.ParticipationConstraints.meanCost_pos
#print axioms Incentives.ParticipationConstraints.equation_3_84
#print axioms Incentives.ParticipationConstraints.value_strictAnti
#print axioms Incentives.ParticipationConstraints.proposition_3_5_first
#print axioms Incentives.ParticipationConstraints.proposition_3_5_second
#print axioms Incentives.ParticipationConstraints.proposition_3_5_third
#print axioms Incentives.ParticipationConstraints.proposition_3_5_rent
#print axioms Incentives.ParticipationConstraints.proposition_3_5_printed_false
#print axioms Incentives.ParticipationConstraints.AuditCost
#print axioms Incentives.ParticipationConstraints.AuditCost.mk
#print axioms Incentives.ParticipationConstraints.AuditCost.zero
#print axioms Incentives.ParticipationConstraints.AuditCost.cont
#print axioms Incentives.ParticipationConstraints.AuditCost.deriv
#print axioms Incentives.ParticipationConstraints.AuditCost.mono
#print axioms Incentives.ParticipationConstraints.AuditCost.low
#print axioms Incentives.ParticipationConstraints.AuditCost.high
#print axioms Incentives.ParticipationConstraints.AuditCost.tangent
#print axioms Incentives.ParticipationConstraints.AuditCost.marginal_pos
#print axioms Incentives.ParticipationConstraints.AuditCost.pos
#print axioms Incentives.ParticipationConstraints.AuditCost.nonneg
#print axioms Incentives.ParticipationConstraints.AuditCost.interior
#print axioms Incentives.ParticipationConstraints.AuditCost.exists_foc
#print axioms Incentives.ParticipationConstraints.AuditCost.strict_max
#print axioms Incentives.ParticipationConstraints.AuditCost.le_max
#print axioms Incentives.ParticipationConstraints.auditCost_circle
#print axioms Incentives.ParticipationConstraints.claim_3_audit_revelation
#print axioms Incentives.ParticipationConstraints.AuditMechanism
#print axioms Incentives.ParticipationConstraints.AuditMechanism.mk
#print axioms Incentives.ParticipationConstraints.AuditMechanism.Ue
#print axioms Incentives.ParticipationConstraints.AuditMechanism.qe
#print axioms Incentives.ParticipationConstraints.AuditMechanism.pe
#print axioms Incentives.ParticipationConstraints.AuditMechanism.Pe
#print axioms Incentives.ParticipationConstraints.AuditMechanism.Ui
#print axioms Incentives.ParticipationConstraints.AuditMechanism.qi
#print axioms Incentives.ParticipationConstraints.AuditMechanism.pi
#print axioms Incentives.ParticipationConstraints.AuditMechanism.Pi
#print axioms Incentives.ParticipationConstraints.Punishments
#print axioms Incentives.ParticipationConstraints.Punishments.mk
#print axioms Incentives.ParticipationConstraints.Punishments.e
#print axioms Incentives.ParticipationConstraints.Punishments.i
#print axioms Incentives.ParticipationConstraints.Punishments.exogenous
#print axioms Incentives.ParticipationConstraints.Punishments.endogenous
#print axioms Incentives.ParticipationConstraints.AuditFeasible
#print axioms Incentives.ParticipationConstraints.auditPayoff
#print axioms Incentives.ParticipationConstraints.audit_exogenous
#print axioms Incentives.ParticipationConstraints.proposition_3_6_exogenous
#print axioms Incentives.ParticipationConstraints.proposition_3_6_exogenous_binding
#print axioms Incentives.ParticipationConstraints.endogenousValue
#print axioms Incentives.ParticipationConstraints.EndogenousMax
#print axioms Incentives.ParticipationConstraints.endogenousValue_cut
#print axioms Incentives.ParticipationConstraints.endogenousMax_exists
#print axioms Incentives.ParticipationConstraints.proposition_3_6_endogenous_optimal_iff
#print axioms Incentives.ParticipationConstraints.proposition_3_6_endogenous
#print axioms Incentives.ParticipationConstraints.claim_3_audit_commitment
#print axioms Incentives.ParticipationConstraints.claim_3_audit_instance
#print axioms Incentives.ParticipationConstraints.DebtContract
#print axioms Incentives.ParticipationConstraints.DebtContract.mk
#print axioms Incentives.ParticipationConstraints.DebtContract.tH
#print axioms Incentives.ParticipationConstraints.DebtContract.pH
#print axioms Incentives.ParticipationConstraints.DebtContract.PH
#print axioms Incentives.ParticipationConstraints.DebtContract.tL
#print axioms Incentives.ParticipationConstraints.DebtContract.pL
#print axioms Incentives.ParticipationConstraints.DebtContract.PL
#print axioms Incentives.ParticipationConstraints.DebtFeasible
#print axioms Incentives.ParticipationConstraints.debtPayoff
#print axioms Incentives.ParticipationConstraints.claim_3_financial_optimal_iff
#print axioms Incentives.ParticipationConstraints.RefinanceModel
#print axioms Incentives.ParticipationConstraints.RefinanceModel.mk
#print axioms Incentives.ParticipationConstraints.RefinanceModel.θL
#print axioms Incentives.ParticipationConstraints.RefinanceModel.θH
#print axioms Incentives.ParticipationConstraints.RefinanceModel.ν
#print axioms Incentives.ParticipationConstraints.RefinanceModel.F
#print axioms Incentives.ParticipationConstraints.RefinanceModel.θ_lt
#print axioms Incentives.ParticipationConstraints.RefinanceModel.ν_pos
#print axioms Incentives.ParticipationConstraints.RefinanceModel.ν_lt
#print axioms Incentives.ParticipationConstraints.RefinanceModel.F_lt
#print axioms Incentives.ParticipationConstraints.RefinanceContract
#print axioms Incentives.ParticipationConstraints.RefinanceContract.mk
#print axioms Incentives.ParticipationConstraints.RefinanceContract.tH
#print axioms Incentives.ParticipationConstraints.RefinanceContract.pH
#print axioms Incentives.ParticipationConstraints.RefinanceContract.tL
#print axioms Incentives.ParticipationConstraints.RefinanceContract.pL
#print axioms Incentives.ParticipationConstraints.RefinanceModel.Δ
#print axioms Incentives.ParticipationConstraints.RefinanceModel.mean
#print axioms Incentives.ParticipationConstraints.RefinanceModel.Feasible
#print axioms Incentives.ParticipationConstraints.RefinanceModel.payoff
#print axioms Incentives.ParticipationConstraints.RefinanceModel.reducedPayoff
#print axioms Incentives.ParticipationConstraints.RefinanceModel.Δ_pos
#print axioms Incentives.ParticipationConstraints.RefinanceModel.mean_gt
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_last_period
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_bound
#print axioms Incentives.ParticipationConstraints.RefinanceModel.reducedPayoff_eq
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_optimal_iff
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_refinance
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_binding
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_firstBest
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_values
#print axioms Incentives.ParticipationConstraints.RefinanceModel.claim_3_termination_value_printed_false
#print axioms Incentives.ParticipationConstraints.netProduct
#print axioms Incentives.ParticipationConstraints.BudgetFeasible
#print axioms Incentives.ParticipationConstraints.RedistributionFeasible
#print axioms Incentives.ParticipationConstraints.socialValue
#print axioms Incentives.ParticipationConstraints.equation_3_109
#print axioms Incentives.ParticipationConstraints.netProduct_le
#print axioms Incentives.ParticipationConstraints.claim_3_redistribution_firstBest
#print axioms Incentives.ParticipationConstraints.claim_3_redistribution_violated
#print axioms Incentives.ParticipationConstraints.spreadUtility_strictAnti
#print axioms Incentives.ParticipationConstraints.redistributionValue
#print axioms Incentives.ParticipationConstraints.redistributionMenu
#print axioms Incentives.ParticipationConstraints.redistribution_bound
#print axioms Incentives.ParticipationConstraints.redistributionMenu_spec
#print axioms Incentives.ParticipationConstraints.redistributionValue_cut
#print axioms Incentives.ParticipationConstraints.redistributionValue_deriv
#print axioms Incentives.ParticipationConstraints.redistributionValue_pos
#print axioms Incentives.ParticipationConstraints.redistribution_unique
#print axioms Incentives.ParticipationConstraints.proposition_3_7
#print axioms Incentives.ParticipationConstraints.equation_3_114
#print axioms Incentives.ParticipationConstraints.equation_3_120
#print axioms Incentives.ParticipationConstraints.equation_3_120_instance
#print axioms Incentives.ParticipationConstraints.conc_deriv_continuous
#print axioms Incentives.ParticipationConstraints.integral_deriv_eq
#print axioms Incentives.ParticipationConstraints.levelCut
#print axioms Incentives.ParticipationConstraints.levelCut_facts
#print axioms Incentives.ParticipationConstraints.levelCut_below
#print axioms Incentives.ParticipationConstraints.layer_cake
#print axioms Incentives.ParticipationConstraints.const_of_cross
#print axioms Incentives.ParticipationConstraints.cdf_strictMonoOn
#print axioms Incentives.ParticipationConstraints.integral_cost_eq
#print axioms Incentives.ParticipationConstraints.integral_virtual_eq
#print axioms Incentives.ParticipationConstraints.IsCut
#print axioms Incentives.ParticipationConstraints.Schedule
#print axioms Incentives.ParticipationConstraints.virtualValue
#print axioms Incentives.ParticipationConstraints.isCut_exists
#print axioms Incentives.ParticipationConstraints.isCut_mono
#print axioms Incentives.ParticipationConstraints.isCut_low
#print axioms Incentives.ParticipationConstraints.isCut_limit
#print axioms Incentives.ParticipationConstraints.virtualValue_units
#print axioms Incentives.ParticipationConstraints.levelCut_top
#print axioms Incentives.ParticipationConstraints.ironing_schedule
#print axioms Incentives.ParticipationConstraints.ironing_sufficient
#print axioms Incentives.ParticipationConstraints.ironing_necessary
#print axioms Incentives.ParticipationConstraints.schedule_mechanism
#print axioms Incentives.ParticipationConstraints.claim_3_ironing_optimal_iff
#print axioms Incentives.ParticipationConstraints.claim_3_ironing_exists
#print axioms Incentives.ParticipationConstraints.claim_3_ironing_unique
#print axioms Incentives.ParticipationConstraints.claim_3_ironing_no_bunching
#print axioms Incentives.ParticipationConstraints.levelCut_eq
#print axioms Incentives.ParticipationConstraints.levelCut_ge
#print axioms Incentives.ParticipationConstraints.isCut_of_right
#print axioms Incentives.ParticipationConstraints.cdf_hasDerivAt
#print axioms Incentives.ParticipationConstraints.isCut_foc
#print axioms Incentives.ParticipationConstraints.equation_3_128
#print axioms Incentives.ParticipationConstraints.Bunching
#print axioms Incentives.ParticipationConstraints.claim_3_bunching_ends
#print axioms Incentives.ParticipationConstraints.equation_3_131
#print axioms Incentives.ParticipationConstraints.equation_3_129
#print axioms Incentives.ParticipationConstraints.equation_3_130
#print axioms Incentives.ParticipationConstraints.claim_3_bunching_boundary
#print axioms Incentives.ParticipationConstraints.ironMultiplier
#print axioms Incentives.ParticipationConstraints.ironMultiplier_integrable
#print axioms Incentives.ParticipationConstraints.equation_3_127
#print axioms Incentives.ParticipationConstraints.claim_3_multiplier
#print axioms Incentives.ParticipationConstraints.multiplier_sufficient
#print axioms Incentives.ParticipationConstraints.claim_3_pontryagin_iff
#print axioms Incentives.ParticipationConstraints.claim_3_bunching
#print axioms Incentives.ParticipationConstraints.stepDens
#print axioms Incentives.ParticipationConstraints.stepDens_integral
#print axioms Incentives.ParticipationConstraints.stepDensity
#print axioms Incentives.ParticipationConstraints.claim_3_bunching_example
