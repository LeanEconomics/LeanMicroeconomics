/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesParticipationConstraints.OutputTools
import IncentivesRentExtraction.BasicModel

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
