/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.TwoTypeProgram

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
