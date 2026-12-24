/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesMixedModels.EffortThenScreening
import IncentivesRentExtraction.OptimalContract

/-!
# Effort, screening and limited liability (Section 7.3.3)

Laffont and Martimort, pp. 283-285. A risk-neutral agent with no wealth chooses an unobservable
effort, learns his cost, and must have a nonnegative rent for each cost. This is the full-commitment
benchmark for models in which the principal cannot commit.

* `LimitedFeasible`: the constraints (7.64)-(7.69); `equation_7_69_slack`: (7.69) is implied, with
  slack at least `ν₀ ψ/Δν`;
* `limited_optimal_iff`: the unique optimum among all feasible contracts, for all parameters:
  `Ū = 0`, `U = max(Δθ q̄, ψ/Δν)`, `q = max(q*, ψ/(ΔνΔθ))`, and `q̄` is `ψ/(ΔνΔθ)` moved into the
  interval from the second-best output of pure adverse selection to the first-best one;
* `proposition_7_4`: the three regimes; `proposition_7_4_fourth_regime`: the regime that the list
  omits;
* `limited_firstBest`: when the first best is attained;
* `noEffort_optimal`, `claim_7_fourth_regime_no_effort`: the optimal contract without effort, and
  why the fourth regime never arises when the principal chooses the effort;
* `proposition_7_5`: a precise form of the comparison with pure adverse selection.

Corrections.
* Proposition 7.4: at the common endpoint `ψ/Δν = Δθ q̄*` of the second and third regimes the output
  is first best, not distorted. For `ψ/Δν > Δθ q*`, (7.67) binds and the output of the low-cost
  agent is distorted upward. (7.63) excludes this.
* p. 283: limited liability does not make the first best impossible when `ν₀ = 0` and the third
  regime applies.
* Proposition 7.5: in the first regime nothing changes, and without (7.63) a distortion can appear
  that pure adverse selection does not have.
-/

namespace Incentives.MixedModels

open Incentives.RentExtraction Incentives.MoralHazard

namespace MixedModel

variable (M : MixedModel)

/-- **(7.64)-(7.69)** (Laffont-Martimort, p. 283). -/
structure LimitedFeasible (K : RentContract ℝ) : Prop where
  qe_nonneg : 0 ≤ K.qe
  qi_nonneg : 0 ≤ K.qi
  equation_7_64 : 0 ≤ K.Ue
  equation_7_65 : 0 ≤ K.Ui
  equation_7_66 : K.Ue ≥ K.Ui + M.Δθ * K.qi
  equation_7_67 : K.Ui ≥ K.Ue - M.Δθ * K.qe
  equation_7_68 : K.Ue - K.Ui ≥ M.reward
  equation_7_69 : 0 ≤ M.effort.p1 * K.Ue + (1 - M.effort.p1) * K.Ui - M.effort.psi

/-- An optimal contract that induces effort: best among all feasible contracts. -/
def LimitedOptimal (K : RentContract ℝ) : Prop := IsBest M.LimitedFeasible (M.payoff true) K

/-- **The ex ante participation constraint is redundant.** Limited liability and the effort
constraint leave the agent at least the expected rent `ν₀ ψ/Δν`. -/
theorem equation_7_69_slack {K : RentContract ℝ} (h1 : 0 ≤ K.Ui) (h2 : K.Ue - K.Ui ≥ M.reward) :
    M.effort.p0 * M.reward ≤ M.effort.p1 * K.Ue + (1 - M.effort.p1) * K.Ui - M.effort.psi := by
  have h3 := M.dp_mul_reward
  have h4 := mul_le_mul_of_nonneg_left h2 M.effort.p1_pos.le
  rw [Binary.dp] at h3
  nlinarith

/-- The output at which the adverse selection rent is just the reward needed for effort. -/
noncomputable def effortOutput : ℝ := M.reward / M.Δθ

theorem effortOutput_pos : 0 < M.effortOutput := div_pos M.reward_pos M.Δθ_pos

theorem effortOutput_mul : M.Δθ * M.effortOutput = M.reward := mul_div_cancel₀ _ M.Δθ_pos.ne'

theorem effortOutput_le_iff (q : ℝ) : M.effortOutput ≤ q ↔ M.reward ≤ M.Δθ * q := by
  rw [effortOutput, div_le_iff₀ M.Δθ_pos, mul_comm]

theorem effortOutput_lt_iff (q : ℝ) : M.effortOutput < q ↔ M.reward < M.Δθ * q := by
  rw [effortOutput, div_lt_iff₀ M.Δθ_pos, mul_comm]

/-- The second-best output `q̄^SB(ν₁)` of pure adverse selection, (7.70). -/
noncomputable def qSB : ℝ := M.base.qSB

/-- The surplus at the high cost net of the rent it costs. -/
def virtualH (q : ℝ) : ℝ := (1 - M.effort.p1) * M.surplusH q - M.effort.p1 * (M.Δθ * q)

theorem virtualH_eq (q : ℝ) :
    M.virtualH q = (1 - M.effort.p1) * (M.S q - M.base.cV * q) := by
  have h : (1 - M.effort.p1) * M.base.cV = (1 - M.effort.p1) * M.θH + M.effort.p1 * M.Δθ := by
    have := (sub_pos.2 M.effort.p1_lt_one).ne'
    simp only [BasicModel.cV, BasicModel.Δθ, base, Δθ]
    field_simp
  simp only [virtualH, surplusH]
  linear_combination q * h

theorem qSB_spec : OutputMax (fun q => M.S q - M.base.cV * q) M.qSB := M.base.qSB_spec

theorem qSB_nonneg : 0 ≤ M.qSB := M.qSB_spec.1

/-- `q̄^SB(ν₁) ≤ q̄*`, strictly if `q̄* > 0`. -/
theorem qSB_le_qH : M.qSB ≤ M.qH ∧ (0 < M.qH → M.qSB < M.qH) :=
  ⟨M.surplus.output_anti M.base.θH_lt_cV.le M.qH_spec M.qSB_spec,
    fun h => M.surplus.output_strictAnti M.base.θH_lt_cV M.qH_spec M.qSB_spec h⟩

/-- **(7.70)** (Laffont-Martimort, p. 284). -/
theorem equation_7_70 (h : 0 < M.qSB) :
    M.S' M.qSB = M.θH + M.effort.p1 / (1 - M.effort.p1) * M.Δθ :=
  (M.surplus.output_iff_foc h).1 M.qSB_spec

/-- The optimal output at the high cost: `ψ/(ΔνΔθ)` moved into the interval `[q̄^SB(ν₁), q̄*]`. -/
noncomputable def qiOpt : ℝ := max M.qSB (min M.effortOutput M.qH)

/-- The optimal output at the low cost. -/
noncomputable def qeOpt : ℝ := max M.qL M.effortOutput

/-- The optimal contract with effort. -/
noncomputable def limitedContract : RentContract ℝ :=
  ⟨max (M.Δθ * M.qiOpt) M.reward, M.qeOpt, 0, M.qiOpt⟩

theorem qiOpt_mem : M.qSB ≤ M.qiOpt ∧ M.qiOpt ≤ M.qH :=
  ⟨le_max_left _ _, max_le M.qSB_le_qH.1 (min_le_right _ _)⟩

theorem virtualH_lt {q x y : ℝ} (hq : M.qSB ≤ x) (h : x < y) (hx : x = q) :
    M.virtualH y < M.virtualH q := by
  subst hx
  rw [virtualH_eq, virtualH_eq]
  exact mul_lt_mul_of_pos_left ((M.surplus.net M.base.cV).lt_of_max_lt M.qSB_spec hq h)
    (sub_pos.2 M.effort.p1_lt_one)

/-- The reduced objective in the output of the high-cost agent has the unique maximiser `qiOpt`. -/
theorem qiOpt_best {q : ℝ} (hq : 0 ≤ q) :
    let J : ℝ → ℝ := fun q =>
      (1 - M.effort.p1) * M.surplusH q - M.effort.p1 * max (M.Δθ * q) M.reward
    J q ≤ J M.qiOpt ∧ (J M.qiOpt ≤ J q → q = M.qiOpt) := by
  intro J
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have j1 : ∀ x, J x ≤ M.virtualH x := fun x =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) p1.le) _
  have j2 : ∀ x, J x ≤ (1 - M.effort.p1) * M.surplusH x - M.effort.p1 * M.reward := fun x =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) p1.le) _
  have j3 : ∀ x, M.effortOutput ≤ x → J x = M.virtualH x := fun x h => by
    simp only [J, virtualH, max_eq_left ((M.effortOutput_le_iff x).1 h)]
  have j4 : ∀ x, x ≤ M.effortOutput →
      J x = (1 - M.effort.p1) * M.surplusH x - M.effort.p1 * M.reward := fun x h => by
    have : M.Δθ * x ≤ M.reward := by
      rw [← M.effortOutput_mul]; exact mul_le_mul_of_nonneg_left h M.Δθ_pos.le
    simp only [J, max_eq_right this]
  suffices h : q ≠ M.qiOpt → J q < J M.qiOpt by
    by_cases he : q = M.qiOpt
    · rw [he]; exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨(h he).le, fun h' => absurd (h he) (not_lt.2 h')⟩
  intro hne
  have hH := M.qSB_le_qH.1
  have up : ∀ x y, 0 ≤ x → x < y → y ≤ M.qH →
      (1 - M.effort.p1) * M.surplusH x < (1 - M.effort.p1) * M.surplusH y := fun x y h0 h h' =>
    mul_lt_mul_of_pos_left (M.surplusH_concave.lt_of_lt_max M.qH_spec h0 h h') p2
  rcases le_or_gt M.effortOutput M.qSB with h1 | h1
  · have e : M.qiOpt = M.qSB := max_eq_left ((min_le_left _ _).trans h1)
    rw [e] at hne ⊢
    rw [j3 _ h1]
    refine (j1 q).trans_lt ?_
    rw [virtualH_eq, virtualH_eq]
    exact mul_lt_mul_of_pos_left
      ((M.surplus.net M.base.cV).max_strict M.qSB_spec hq hne) p2
  · rcases le_or_gt M.effortOutput M.qH with h2 | h2
    · have e : M.qiOpt = M.effortOutput := by
        rw [qiOpt, min_eq_left h2, max_eq_right h1.le]
      rw [e] at hne ⊢
      rcases lt_or_gt_of_ne hne with h3 | h3
      · rw [j4 _ le_rfl]
        exact (j2 q).trans_lt (sub_lt_sub_right (up _ _ hq h3 h2) _)
      · rw [j3 _ le_rfl]
        exact (j1 q).trans_lt (M.virtualH_lt h1.le h3 rfl)
    · have e : M.qiOpt = M.qH := by rw [qiOpt, min_eq_right h2.le, max_eq_right hH]
      rw [e] at hne ⊢
      rw [j4 _ h2.le]
      exact (j2 q).trans_lt (sub_lt_sub_right (mul_lt_mul_of_pos_left
        (M.surplusH_concave.max_strict M.qH_spec hq hne) p2) _)

/-- Outputs of the low-cost agent that are at least `ψ/(ΔνΔθ)`: `qeOpt` is the unique best one. -/
theorem qeOpt_best {q : ℝ} (h : M.effortOutput ≤ q) :
    M.surplusL q ≤ M.surplusL M.qeOpt ∧ (M.surplusL M.qeOpt ≤ M.surplusL q → q = M.qeOpt) := by
  have hq : 0 ≤ q := M.effortOutput_pos.le.trans h
  suffices hs : q ≠ M.qeOpt → M.surplusL q < M.surplusL M.qeOpt by
    by_cases he : q = M.qeOpt
    · rw [he]; exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨(hs he).le, fun h' => absurd (hs he) (not_lt.2 h')⟩
  intro hne
  rcases le_total M.effortOutput M.qL with h1 | h1
  · have e : M.qeOpt = M.qL := max_eq_left h1
    rw [e] at hne ⊢
    exact M.surplusL_concave.max_strict M.qL_spec hq hne
  · have e : M.qeOpt = M.effortOutput := max_eq_right h1
    rw [e] at hne ⊢
    exact M.surplusL_concave.lt_of_max_lt M.qL_spec h1 (lt_of_le_of_ne h (Ne.symm hne))

theorem limitedContract_feasible : M.LimitedFeasible M.limitedContract := by
  have h0 : 0 ≤ M.qiOpt := M.qSB_nonneg.trans M.qiOpt_mem.1
  have hx := M.reward_pos
  have h1 : M.reward ≤ M.Δθ * M.qeOpt := (M.effortOutput_le_iff _).1 (le_max_right _ _)
  have h2 : M.Δθ * M.qiOpt ≤ M.Δθ * M.qeOpt :=
    mul_le_mul_of_nonneg_left ((M.qiOpt_mem.2.trans M.qH_le_qL).trans (le_max_left _ _))
      M.Δθ_pos.le
  have h3 : M.reward ≤ M.limitedContract.Ue := le_max_right _ _
  have h4 : M.limitedContract.Ue - M.limitedContract.Ui ≥ M.reward := by
    change M.reward ≤ M.limitedContract.Ue - 0; linarith
  refine ⟨M.qL_spec.1.trans (le_max_left _ _), h0, hx.le.trans h3, le_rfl, ?_, ?_, h4, ?_⟩
  · change 0 + M.Δθ * M.qiOpt ≤ _
    rw [zero_add]; exact le_max_left _ _
  · change max (M.Δθ * M.qiOpt) M.reward - M.Δθ * M.qeOpt ≤ 0
    exact sub_nonpos.2 (max_le h2 h1)
  · exact (mul_nonneg M.effort.p0_nonneg hx.le).trans (M.equation_7_69_slack le_rfl h4)

/-- **The optimal contract with effort, limited liability and private information**
(Laffont-Martimort, pp. 283-284), for all parameter values: among all contracts that satisfy
(7.64)-(7.69) the only optimal one is `limitedContract`. -/
theorem limited_optimal_iff (K : RentContract ℝ) :
    M.LimitedOptimal K ↔ K = M.limitedContract := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hf := M.limitedContract_feasible
  have key : ∀ x, M.LimitedFeasible x → M.payoff true x ≤ M.payoff true M.limitedContract ∧
      (M.payoff true M.limitedContract ≤ M.payoff true x → x = M.limitedContract) := by
    rintro ⟨Ue, qe, Ui, qi⟩ h
    have h2 := h.qi_nonneg
    have h4 := h.equation_7_65
    have h5 := h.equation_7_66
    have h6 := h.equation_7_67
    have h7 := h.equation_7_68
    simp only at h2 h4 h5 h6 h7
    have hU : max (M.Δθ * qi) M.reward ≤ Ue := max_le (by linarith) (by linarith)
    have hqe : M.effortOutput ≤ qe := (M.effortOutput_le_iff _).2 (by linarith)
    obtain ⟨a1, a2⟩ := M.qiOpt_best h2
    obtain ⟨b1, b2⟩ := M.qeOpt_best hqe
    have k1 := mul_le_mul_of_nonneg_left b1 p1.le
    have k2 := mul_le_mul_of_nonneg_left hU p1.le
    have k3 := mul_nonneg p2.le h4
    simp only at a1 a2
    simp only [payoff, limitedContract, Binary.prob, ↓reduceIte]
    refine ⟨by linarith, fun hw => ?_⟩
    have c1 := a2 (by linarith)
    have c2 := b2 (le_of_mul_le_mul_left (by linarith) p1)
    have c3 : Ui = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith) p2) h4
    have c4 : Ue = max (M.Δθ * qi) M.reward :=
      le_antisymm (le_of_mul_le_mul_left (by linarith) p1) hU
    rw [c4, c1, c2, c3]
  constructor
  · exact fun h => (key K h.1).2 (h.2 _ hf)
  · rintro rfl
    exact ⟨hf, fun x hx => (key x hx).1⟩

/-- Existence and uniqueness of the optimal contract. -/
theorem limited_existsUnique : ∃! K, M.LimitedOptimal K :=
  ⟨_, (M.limited_optimal_iff _).2 rfl, fun _ h => (M.limited_optimal_iff _).1 h⟩

/-- **Proposition 7.4** (Laffont-Martimort, p. 284), at the optimal contract `K`. In all regimes
(7.65) binds.

1. `ψ/Δν ≤ Δθ q̄^SB(ν₁)`: (7.66) binds, `q = q*`, `q̄ = q̄^SB(ν₁)`.
2. `Δθ q̄^SB(ν₁) ≤ ψ/Δν ≤ Δθ q̄*`: (7.66) and (7.68) bind, `q = q*`, `q̄ = ψ/(ΔθΔν)`; this is below
   `q̄*` iff `ψ/Δν < Δθ q̄*`.
3. `Δθ q̄* ≤ ψ/Δν ≤ Δθ q*`: (7.68) binds and both outputs are first best. -/
theorem proposition_7_4 {K : RentContract ℝ} (h : M.LimitedOptimal K) : K.Ui = 0 ∧
    (M.reward ≤ M.Δθ * M.qSB →
      K.Ue = K.Ui + M.Δθ * K.qi ∧ K.qe = M.qL ∧ K.qi = M.qSB) ∧
    (M.Δθ * M.qSB ≤ M.reward → M.reward ≤ M.Δθ * M.qH →
      K.Ue = K.Ui + M.Δθ * K.qi ∧ K.Ue - K.Ui = M.reward ∧ K.qe = M.qL ∧
        K.qi = M.effort.psi / (M.Δθ * M.effort.dp) ∧
        (K.qi < M.qH ↔ M.reward < M.Δθ * M.qH)) ∧
    (M.Δθ * M.qH ≤ M.reward → M.reward ≤ M.Δθ * M.qL →
      K.Ue - K.Ui = M.reward ∧ K.qe = M.qL ∧ K.qi = M.qH) := by
  rw [(M.limited_optimal_iff K).1 h]
  have hH := M.qSB_le_qH.1
  have hL := M.qH_le_qL
  have hD := M.Δθ_pos
  have hge : ∀ q, M.Δθ * q ≤ M.reward → q ≤ M.effortOutput := fun q h => by
    rw [← M.effortOutput_mul] at h; exact le_of_mul_le_mul_left h hD
  have hz : M.effortOutput = M.effort.psi / (M.Δθ * M.effort.dp) := by
    rw [effortOutput, reward, div_div, mul_comm]
  refine ⟨rfl, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have z1 := (M.effortOutput_le_iff _).2 h1
    have e1 : M.qiOpt = M.qSB := max_eq_left ((min_le_left _ _).trans z1)
    have e2 : M.qeOpt = M.qL := max_eq_left ((z1.trans hH).trans hL)
    simp only [limitedContract, e1, e2, max_eq_left h1, zero_add, and_self]
  · have z1 := hge _ h1
    have z2 := (M.effortOutput_le_iff _).2 h2
    have e1 : M.qiOpt = M.effortOutput := by rw [qiOpt, min_eq_left z2, max_eq_right z1]
    have e2 : M.qeOpt = M.qL := max_eq_left (z2.trans hL)
    simp only [limitedContract, e1, e2, M.effortOutput_mul, max_self, zero_add, sub_zero, ← hz,
      true_and]
    exact M.effortOutput_lt_iff _
  · have z1 := hge _ h1
    have z2 := (M.effortOutput_le_iff _).2 h2
    have e1 : M.qiOpt = M.qH := by rw [qiOpt, min_eq_right z1, max_eq_right hH]
    have e2 : M.qeOpt = M.qL := max_eq_left z2
    simp only [limitedContract, e1, e2, max_eq_right h1, sub_zero, and_self]

/-- **The regime missing in Proposition 7.4** (Laffont-Martimort, p. 284). If `ψ/Δν > Δθ q*`,
(7.65), (7.67) and (7.68) bind; the high-cost agent produces the first-best output and the low-cost
agent more than the first-best output. Under (7.63) this cannot happen. -/
theorem proposition_7_4_fourth_regime :
    (M.EffortEfficient → M.reward < M.Δθ * M.qL) ∧
      ∀ K, M.LimitedOptimal K → M.Δθ * M.qL < M.reward →
        K.Ui = 0 ∧ K.Ui = K.Ue - M.Δθ * K.qe ∧ K.Ue - K.Ui = M.reward ∧
          K.qe = M.effort.psi / (M.Δθ * M.effort.dp) ∧ M.qL < K.qe ∧ K.qi = M.qH := by
  refine ⟨fun h => (M.equation_7_63.2.2 h).1, fun K h h1 => ?_⟩
  rw [(M.limited_optimal_iff K).1 h]
  have hD := M.Δθ_pos
  have z1 : M.qL < M.effortOutput := by
    rw [← M.effortOutput_mul] at h1; exact lt_of_mul_lt_mul_left h1 hD.le
  have hz : M.effortOutput = M.effort.psi / (M.Δθ * M.effort.dp) := by
    rw [effortOutput, reward, div_div, mul_comm]
  have e1 : M.qiOpt = M.qH := by
    rw [qiOpt, min_eq_right (M.qH_le_qL.trans z1.le), max_eq_right M.qSB_le_qH.1]
  have e2 : M.qeOpt = M.effortOutput := max_eq_right z1.le
  have h2 : M.Δθ * M.qH ≤ M.reward :=
    (mul_le_mul_of_nonneg_left M.qH_le_qL hD.le).trans h1.le
  simp only [limitedContract, e1, e2, max_eq_right h2, M.effortOutput_mul]
  exact ⟨trivial, (sub_self _).symm, sub_zero _, hz, z1, trivial⟩

/-- **Proposition 7.4 as printed fails at `ψ/Δν = Δθ q̄*`** (Laffont-Martimort, p. 284): the second
regime includes this value and claims `q̄ < q̄*`, but there the output is first best. The example
satisfies (7.63). -/
theorem proposition_7_4_printed_false : ∃ M : MixedModel, M.EffortEfficient ∧ 0 < M.qH ∧
    M.Δθ * M.qSB ≤ M.reward ∧ M.reward ≤ M.Δθ * M.qH ∧
      ∀ K, M.LimitedOptimal K → ¬ K.qi < M.qH := by
  have h : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨-, a2, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values h
  refine ⟨sqrtMixed _ h, a8.2 (by norm_num), by rw [a2]; norm_num, ?_, ?_, fun K hK => ?_⟩
  · rw [qSB, a3, a4, a5]; norm_num
  · rw [a2, a4, a5]; norm_num
  · have := ((sqrtMixed _ h).proposition_7_4 hK).2.2.1 (by rw [qSB, a3, a4, a5]; norm_num)
      (by rw [a2, a4, a5]; norm_num)
    rw [this.2.2.2.2, a2, a4, a5]; norm_num

/-- **The three regimes occur under (7.63)**, and the fourth occurs without it: in the example they
are `ψ ≤ 1/36`, `1/36 ≤ ψ ≤ 1/16`, `1/16 ≤ ψ < 1/8`, and `ψ > 1/4`. -/
theorem proposition_7_4_regimes_occur : (∃ M : MixedModel, M.EffortEfficient ∧
      M.reward < M.Δθ * M.qSB) ∧
    (∃ M : MixedModel, M.EffortEfficient ∧ M.Δθ * M.qSB < M.reward ∧ M.reward < M.Δθ * M.qH) ∧
    (∃ M : MixedModel, M.EffortEfficient ∧ M.Δθ * M.qH < M.reward) ∧
    ∃ M : MixedModel, M.Δθ * M.qL < M.reward := by
  refine ⟨⟨sqrtMixed (1 / 40) (by norm_num), ?_⟩, ⟨sqrtMixed (1 / 20) (by norm_num), ?_⟩,
    ⟨sqrtMixed (1 / 10) (by norm_num), ?_⟩, ⟨sqrtMixed 1 (by norm_num), ?_⟩⟩
  · obtain ⟨-, -, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 40) (by norm_num)
    refine ⟨a8.2 (by norm_num), ?_⟩
    rw [qSB, a3, a4, a5]; norm_num
  · obtain ⟨-, a2, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 20) (by norm_num)
    refine ⟨a8.2 (by norm_num), ?_, ?_⟩
    · rw [qSB, a3, a4, a5]; norm_num
    · rw [a2, a4, a5]; norm_num
  · obtain ⟨-, a2, -, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 10) (by norm_num)
    refine ⟨a8.2 (by norm_num), ?_⟩
    rw [a2, a4, a5]; norm_num
  · obtain ⟨a1, -, -, a4, a5, -⟩ := sqrtMixed_values (ψ := 1) (by norm_num)
    rw [a1, a4, a5]; norm_num

/-! ### Comparison with the first best -/

/-- **Limited liability and the first best** (Laffont-Martimort, p. 283). Every feasible contract
gives the principal at most the first-best value minus `ν₀ ψ/Δν`. Under (7.63) the optimum reaches
the first best iff `ν₀ = 0` and `ψ/Δν ≥ Δθ q̄*`. -/
theorem limited_firstBest :
    (∀ K, M.LimitedFeasible K →
      M.payoff true K ≤ M.firstBestValue - M.effort.p0 * M.reward) ∧
    (M.EffortEfficient → (M.payoff true M.limitedContract = M.firstBestValue ↔
      M.effort.p0 = 0 ∧ M.Δθ * M.qH ≤ M.reward)) := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hx := M.dp_mul_reward
  rw [Binary.dp] at hx
  have key : ∀ K, M.LimitedFeasible K →
      M.payoff true K ≤ M.firstBestValue - M.effort.p0 * M.reward ∧
      (M.payoff true K = M.firstBestValue - M.effort.p0 * M.reward →
        K.qi = M.qH ∧ K.Ui = 0 ∧ K.Ue = M.reward) := by
    intro K h
    have k1 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h.qe_nonneg) p1.le
    have k2 := mul_le_mul_of_nonneg_left (M.qH_spec.2 _ h.qi_nonneg) p2.le
    have h5 := h.equation_7_65
    have h7 := h.equation_7_68
    have k3 := mul_le_mul_of_nonneg_left (show M.reward ≤ K.Ue by linarith) p1.le
    have k4 := mul_nonneg p2.le h5
    simp only [payoff, firstBestValue, Binary.prob, ↓reduceIte]
    refine ⟨by linarith, fun hw => ?_⟩
    have c1 : K.Ui = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith) p2) h5
    refine ⟨?_, c1, le_antisymm (le_of_mul_le_mul_left (by linarith) p1) (by linarith)⟩
    by_contra hne
    have := mul_lt_mul_of_pos_left
      (M.surplusH_concave.max_strict M.qH_spec h.qi_nonneg hne) p2
    linarith
  refine ⟨fun K h => (key K h).1, fun h63 => ⟨fun h => ?_, ?_⟩⟩
  · have hf := M.limitedContract_feasible
    have k := key _ hf
    have h0 := mul_nonneg M.effort.p0_nonneg M.reward_pos.le
    have h1 : M.effort.p0 * M.reward = 0 := le_antisymm (by linarith [k.1]) h0
    obtain ⟨c1, c2, c3⟩ := k.2 (by rw [h, h1, sub_zero])
    refine ⟨(mul_eq_zero.1 h1).resolve_right M.reward_pos.ne', ?_⟩
    have := hf.equation_7_66
    rw [c1, c2, c3, zero_add] at this
    exact this
  · rintro ⟨h0, h1⟩
    obtain ⟨e0, -, -, e⟩ := M.proposition_7_4 ((M.limited_optimal_iff _).2 rfl)
    obtain ⟨e1, e2, e3⟩ := e h1 (M.equation_7_63.2.2 h63).1.le
    rw [e0, sub_zero] at e1
    rw [h0, sub_zero] at hx
    simp only [payoff, e0, e1, e2, e3, firstBestValue, Binary.prob, ↓reduceIte]
    linarith

/-- **p. 283, "no longer optimal", is false in general**: with `ν₀ = 0` limited liability can cost
the principal nothing although the agent has no wealth. -/
theorem claim_7_limited_liability_printed_false : ∃ M : MixedModel, M.EffortEfficient ∧
    M.payoff true M.limitedContract = M.firstBestValue := by
  have h : (0 : ℝ) < 1 / 5 := by norm_num
  obtain ⟨a1, a2, -, a4, -, a6, a7, -⟩ := sqrtMixed_values h
  have b5 : (sqrtMixedZero _ h).reward = 2 / 5 := by
    simp only [reward, Binary.dp, sqrtMixedZero]; norm_num
  have b1 : (sqrtMixedZero _ h).qL = 1 := a1
  have b2 : (sqrtMixedZero _ h).qH = 1 / 4 := a2
  have b4 : (sqrtMixedZero _ h).Δθ = 1 := a4
  have b6 : (sqrtMixedZero _ h).surplusL 1 = 1 := a6
  have b7 : (sqrtMixedZero _ h).surplusH (1 / 4) = 1 / 2 := a7
  have h63 : (sqrtMixedZero _ h).EffortEfficient := by
    rw [(equation_7_63 _).2.1, b1, b2, b5, b6, b7]; norm_num
  exact ⟨_, h63, ((limited_firstBest _).2 h63).2 ⟨rfl, by rw [b2, b4, b5]; norm_num⟩⟩

/-! ### The optimal contract without effort -/

/-- The constraints when the principal does not induce effort: limited liability, truthful reports,
and the agent prefers no effort. -/
def NoEffortFeasible (K : RentContract ℝ) : Prop :=
  (0 ≤ K.qe ∧ 0 ≤ K.qi) ∧ (0 ≤ K.Ue ∧ 0 ≤ K.Ui) ∧
    (K.Ue ≥ K.Ui + M.Δθ * K.qi ∧ K.Ui ≥ K.Ue - M.Δθ * K.qe) ∧ K.Ue - K.Ui ≤ M.reward

/-- The virtual cost of the high-cost agent at the probability `ν₀`. -/
noncomputable def costZero : ℝ := M.θH + M.effort.p0 / (1 - M.effort.p0) * M.Δθ

/-- The output of the high-cost agent without effort. -/
noncomputable def qiZero : ℝ := min (output M.S M.costZero) M.effortOutput

/-- The optimal contract without effort. -/
noncomputable def noEffortContract : RentContract ℝ := ⟨M.Δθ * M.qiZero, M.qL, 0, M.qiZero⟩

/-- **The optimum without effort.** The high-cost agent produces the second-best output at the
probability `ν₀`, unless the rent `Δθ q̄` would then induce effort: it is at most `ψ/(ΔνΔθ)`. -/
theorem noEffort_optimal : IsBest M.NoEffortFeasible (M.payoff false) M.noEffortContract := by
  have p2 := sub_pos.2 M.effort.p0_lt_one
  have p0 := M.effort.p0_nonneg
  have hc : M.θH ≤ M.costZero :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg p0 p2.le) M.Δθ_pos.le)
  have hs : OutputMax (fun q => M.S q - M.costZero * q) (output M.S M.costZero) :=
    M.surplus.output_spec (M.base.attain_of_le (M.θ_lt.le.trans hc))
  have hle : M.qiZero ≤ M.qL :=
    ((min_le_left _ _).trans (M.surplus.output_anti hc M.qH_spec hs)).trans M.qH_le_qL
  have h0 : 0 ≤ M.qiZero := le_min hs.1 M.effortOutput_pos.le
  have hD := M.Δθ_pos
  have hv : ∀ q, (1 - M.effort.p0) * M.surplusH q - M.effort.p0 * (M.Δθ * q) =
      (1 - M.effort.p0) * (M.S q - M.costZero * q) := fun q => by
    have : (1 - M.effort.p0) * M.costZero = (1 - M.effort.p0) * M.θH + M.effort.p0 * M.Δθ := by
      simp only [costZero]; field_simp
    simp only [surplusH]
    linear_combination q * this
  refine ⟨⟨⟨M.qL_spec.1, h0⟩, ⟨mul_nonneg hD.le h0, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp [noEffortContract]
  · have := mul_le_mul_of_nonneg_left hle hD.le
    simp only [noEffortContract]; linarith
  · simp only [noEffortContract, sub_zero]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans M.effortOutput_mul.le
  · rintro ⟨Ue, qe, Ui, qi⟩ ⟨⟨h1, h2⟩, ⟨-, h4⟩, ⟨h5, -⟩, h7⟩
    simp only at h1 h2 h4 h5 h7
    have hz : qi ≤ M.effortOutput := by
      have : M.Δθ * qi ≤ M.Δθ * M.effortOutput := by rw [M.effortOutput_mul]; linarith
      exact le_of_mul_le_mul_left this hD
    have hJ : M.S qi - M.costZero * qi ≤ M.S M.qiZero - M.costZero * M.qiZero := by
      rcases le_total (output M.S M.costZero) M.effortOutput with h | h
      · rw [qiZero, min_eq_left h]; exact hs.2 _ h2
      · rw [qiZero, min_eq_right h]
        rcases hz.eq_or_lt with h' | h'
        · rw [h']
        · exact ((M.surplus.net M.costZero).lt_of_lt_max hs h2 h' h).le
    have k1 := mul_le_mul_of_nonneg_left hJ p2.le
    rw [← hv, ← hv] at k1
    have k2 := mul_le_mul_of_nonneg_left (M.qL_spec.2 _ h1) p0
    have k3 := mul_le_mul_of_nonneg_left h5 p0
    simp only [payoff, noEffortContract, Binary.prob, Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **Whether effort is worth inducing.** Among all contracts, with or without effort,
`limitedContract` is best iff its payoff is at least that of `noEffortContract`. (7.63) alone does
not decide this. -/
theorem limited_effort_choice :
    ((∀ K, M.LimitedFeasible K → M.payoff true K ≤ M.payoff true M.limitedContract) ∧
      ∀ K, M.NoEffortFeasible K → M.payoff false K ≤ M.payoff true M.limitedContract) ↔
    M.payoff false M.noEffortContract ≤ M.payoff true M.limitedContract :=
  ⟨fun h => h.2 _ M.noEffort_optimal.1, fun h =>
    ⟨((M.limited_optimal_iff _).2 rfl).2, fun K hK => (M.noEffort_optimal.2 K hK).trans h⟩⟩

/-- **The fourth regime never arises when the principal chooses the effort.** If `ψ/Δν > Δθ q*`, the
best contract without effort is strictly better than the best contract with effort. -/
theorem claim_7_fourth_regime_no_effort (h : M.Δθ * M.qL < M.reward) :
    M.payoff true M.limitedContract < M.payoff false M.noEffortContract := by
  have p1 := M.effort.p1_pos
  have p2 := sub_pos.2 M.effort.p1_lt_one
  have hD := M.Δθ_pos
  have hx := M.reward_pos
  obtain ⟨g1, g2, g3⟩ := M.surplus_gap
  have hq := M.qH_spec.1
  have hle : M.Δθ * M.qH ≤ M.Δθ * M.qL := mul_le_mul_of_nonneg_left M.qH_le_qL hD.le
  have hf : M.NoEffortFeasible ⟨M.Δθ * M.qH, M.qL, 0, M.qH⟩ := by
    refine ⟨⟨M.qL_spec.1, hq⟩, ⟨mul_nonneg hD.le hq, le_rfl⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only <;>
      linarith
  refine lt_of_lt_of_le ?_ (M.noEffort_optimal.2 _ hf)
  have k0 := mul_nonneg M.effort.p0_nonneg
    (show 0 ≤ M.surplusL M.qL - M.Δθ * M.qH - M.surplusH M.qH by linarith)
  have h1 : M.payoff true M.limitedContract < M.surplusH M.qH := by
    have hc := M.limitedContract_feasible
    have a1 := M.qL_spec.2 _ hc.qe_nonneg
    have a2 := M.qH_spec.2 _ hc.qi_nonneg
    have a3 := hc.equation_7_65
    have a4 := hc.equation_7_68
    have k1 := mul_lt_mul_of_pos_left
      (show M.surplusL M.limitedContract.qe - M.limitedContract.Ue < M.surplusH M.qH by linarith) p1
    have k2 := mul_le_mul_of_nonneg_left
      (show M.surplusH M.limitedContract.qi - M.limitedContract.Ui ≤ M.surplusH M.qH by linarith)
      p2.le
    simp only [payoff, Binary.prob, ↓reduceIte]
    linarith
  refine h1.trans_le ?_
  simp only [payoff, Binary.prob, Bool.false_eq_true, ↓reduceIte]
  linarith

/-! ### Comparison with pure adverse selection -/

/-- **Proposition 7.5, precise form** (Laffont-Martimort, p. 285). Let (7.63) hold. Compared with
the optimal contract of pure adverse selection at the same probability `ν₁`, which has the outputs
`q*`, `q̄^SB(ν₁)` and the rents `Δθ q̄^SB(ν₁)`, `0`:

* the output at the low cost is the same (first best), the output at the high cost lies between
  `q̄^SB(ν₁)` and `q̄*`, and the surplus is at least as high;
* the rents are at least as high;
* if `ψ/Δν ≤ Δθ q̄^SB(ν₁)` the two contracts are the same;
* if `ψ/Δν > Δθ q̄^SB(ν₁)` the rent is strictly higher, and the output is strictly higher when
  `q̄* > 0`. -/
theorem proposition_7_5 (h63 : M.EffortEfficient) {K : RentContract ℝ} (h : M.LimitedOptimal K) :
    (K.qe = M.qL ∧ M.qSB ≤ K.qi ∧ K.qi ≤ M.qH ∧ M.surplusH M.qSB ≤ M.surplusH K.qi) ∧
      (K.Ui = 0 ∧ M.Δθ * M.qSB ≤ K.Ue) ∧
      (M.reward ≤ M.Δθ * M.qSB → K = ⟨M.Δθ * M.qSB, M.qL, 0, M.qSB⟩) ∧
      (M.Δθ * M.qSB < M.reward → M.Δθ * M.qSB < K.Ue ∧ (0 < M.qH → M.qSB < K.qi)) := by
  have hr := (M.equation_7_63.2.2 h63).1
  obtain ⟨e0, r1, -, -⟩ := M.proposition_7_4 h
  have hf := h.1
  rw [(M.limited_optimal_iff K).1 h] at *
  obtain ⟨m1, m2⟩ := M.qiOpt_mem
  have e2 : M.limitedContract.qe = M.qL := max_eq_left ((M.effortOutput_le_iff _).2 hr.le)
  have hU : M.Δθ * M.qiOpt ≤ M.limitedContract.Ue := le_max_left _ _
  refine ⟨⟨e2, m1, m2, ?_⟩, ⟨e0, (mul_le_mul_of_nonneg_left m1 M.Δθ_pos.le).trans hU⟩,
    fun h1 => ?_, fun h1 => ⟨h1.trans_le (le_max_right _ _), fun h2 => ?_⟩⟩
  · rcases m1.eq_or_lt with h' | h'
    · exact (congrArg M.surplusH h').le
    · exact (M.surplusH_concave.lt_of_lt_max M.qH_spec M.qSB_nonneg h' m2).le
  · obtain ⟨a1, -, a3⟩ := r1 h1
    have a3' : M.qiOpt = M.qSB := a3
    have a2' : M.qeOpt = M.qL := e2
    simp only [limitedContract, a3', a2', max_eq_left h1]
  · have z1 : M.qSB < M.effortOutput := by
      rw [← M.effortOutput_mul] at h1; exact lt_of_mul_lt_mul_left h1 M.Δθ_pos.le
    exact (lt_min z1 (M.qSB_le_qH.2 h2)).trans_le (le_max_right _ _)

/-- The contract used as the benchmark in `proposition_7_5` is the optimum of pure adverse selection
with limited liability: it is best among all contracts that satisfy (7.64)-(7.67). -/
theorem proposition_7_5_benchmark :
    M.base.prog.IsOptimal (exPost 0 0) ⟨M.Δθ * M.qSB, M.qL, 0, M.qSB⟩ := by
  have := M.base.sbMenu_optimal
  rw [M.base.optimal_iff_rent] at this
  have e : M.base.sbMenu.toRent (fun q => M.base.θL * q) (fun q => M.base.θH * q) =
      ⟨M.Δθ * M.qSB, M.qL, 0, M.qSB⟩ := by
    simp only [BasicModel.sbMenu, Menu.toRent, RentContract.mk.injEq]
    exact ⟨by change _ = M.base.Δθ * M.base.qSB; ring, rfl, by ring, rfl⟩
  rwa [e] at this

/-- **Proposition 7.5 as an unconditional statement is false** (Laffont-Martimort, p. 285). First,
without (7.63) the need to induce effort distorts the output of the low-cost agent, which pure
adverse selection leaves at the first best. Second, under (7.63) the mixed model can coincide with
pure adverse selection, with neither less distortion nor higher rents. -/
theorem proposition_7_5_printed_false :
    (∃ M : MixedModel, ∀ K, M.LimitedOptimal K → M.qL < K.qe) ∧
      ∃ M : MixedModel, M.EffortEfficient ∧ 0 < M.qSB ∧
        ∀ K, M.LimitedOptimal K → K.qi = M.qSB ∧ K.Ue = M.Δθ * M.qSB := by
  constructor
  · obtain ⟨a1, -, -, a4, a5, -⟩ := sqrtMixed_values (ψ := 1) (by norm_num)
    exact ⟨_, fun K hK => ((sqrtMixed 1 _).proposition_7_4_fourth_regime.2 K hK
      (by rw [a1, a4, a5]; norm_num)).2.2.2.2.1⟩
  · obtain ⟨-, -, a3, a4, a5, -, -, a8⟩ := sqrtMixed_values (ψ := 1 / 40) (by norm_num)
    have h63 := a8.2 (by norm_num)
    refine ⟨_, h63, by rw [qSB, a3]; norm_num, fun K hK => ?_⟩
    rw [((sqrtMixed (1 / 40) _).proposition_7_5 h63 hK).2.2.1
      (by rw [qSB, a3, a4, a5]; norm_num)]
    exact ⟨rfl, rfl⟩

end MixedModel

end Incentives.MixedModels
