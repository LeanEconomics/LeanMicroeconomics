/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.BasicModel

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
