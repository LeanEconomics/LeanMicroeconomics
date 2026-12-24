/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OptimalContract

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
