/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OutputChoice
import IncentivesRentExtraction.TwoTypeProgram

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
