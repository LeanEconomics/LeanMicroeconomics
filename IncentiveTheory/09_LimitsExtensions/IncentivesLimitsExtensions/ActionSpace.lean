/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OutputChoice
import IncentivesRentExtraction.TwoTypeProgram

/-!
# Extending the action space (Section 9.7.1)

Laffont and Martimort, pp. 355-357. A principal buys one unit of a good. The seller can send a
costly signal `s`, at the cost `c(s, θ)`, here `cL(s)` for the type `θL` and `cH(s)` for the type
`θH`.

* `equation_9_64`: without signals, the choice of the price.
* `SignalModel`, `SignalModel.Feasible`: the model and all constraints (9.65)-(9.68).
* `SignalModel.equation_9_69`: monotonicity of signals.
* `SignalModel.claim_9_signal_optimal`: the optimal contract among all feasible contracts when the
  incentive constraint of the type `θL` binds; `SignalModel.claim_9_countervailing`: the other case.
* `SignalModel.equation_9_71`: the corrected first-order condition;
  `SignalModel.equation_9_71_printed_false`, `SignalModel.claim_9_inada_printed_false`: the printed
  one, and the printed Inada conditions, under which there is no signal.
* `SignalModel.equation_9_72_73`: when both types trade.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction

/-- The principal's payoff from the posted price `x` for one unit of value `V`: the type `θ` sells
iff `x ≥ θ`. -/
noncomputable def priceValue (V θL θH ν x : ℝ) : ℝ :=
  ν * (if θL ≤ x then V - x else 0) + (1 - ν) * (if θH ≤ x then V - x else 0)

/-- **(9.64)** (Laffont-Martimort, p. 355). The price `θL` gives `ν (V - θL)` and the price `θH`
gives `ν (V - θL) + (1 - ν)(V - θH) - ν Δθ`. The latter is larger iff `V - θH > ν/(1-ν) Δθ`. No
other price does better than the best of these two and no trade. -/
theorem equation_9_64 {V θL θH ν : ℝ} (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    priceValue V θL θH ν θL = ν * (V - θL) ∧
      priceValue V θL θH ν θH =
        ν * (V - θL) + (1 - ν) * (V - θH) - ν * (θH - θL) ∧
      (priceValue V θL θH ν θL < priceValue V θL θH ν θH ↔
        V - θH > ν / (1 - ν) * (θH - θL)) ∧
      ∀ x, priceValue V θL θH ν x ≤
        max 0 (max (priceValue V θL θH ν θL) (priceValue V θL θH ν θH)) := by
  have hν' : 0 < 1 - ν := by linarith
  have e1 : priceValue V θL θH ν θL = ν * (V - θL) := by
    simp [priceValue, hθ.not_ge]
  have e2 : priceValue V θL θH ν θH = ν * (V - θL) + (1 - ν) * (V - θH) - ν * (θH - θL) := by
    simp only [priceValue, hθ.le, le_refl, ↓reduceIte]; ring
  refine ⟨e1, e2, ?_, fun x => ?_⟩
  · rw [e1, e2, gt_iff_lt, div_mul_eq_mul_div, div_lt_iff₀ hν']
    constructor <;> intro h <;> linarith
  · rcases lt_or_ge x θL with h | h
    · simp only [priceValue, h.not_ge, (h.trans hθ).not_ge, ↓reduceIte, mul_zero, add_zero]
      exact le_max_left _ _
    · refine le_max_of_le_right ?_
      rcases lt_or_ge x θH with h2 | h2
      · refine le_max_of_le_left ?_
        rw [e1]
        simp only [priceValue, h, h2.not_ge, ↓reduceIte, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith) h0.le
      · refine le_max_of_le_right ?_
        rw [e2]
        simp only [priceValue, h, h2, ↓reduceIte]
        linarith

/-- **The model with signals** (Laffont-Martimort, p. 355). `cL_gt` is the Spence-Mirrlees property
`c_θs < 0`: the marginal cost of the signal is higher for the type `θL`. `concave` is the strict
concavity of the principal's problem that the book states before (9.70); `bounded` makes the
optimal signal finite. The Inada conditions of the book are not imposed, see
`claim_9_inada_printed_false`. -/
structure SignalModel where
  /-- The value of the unit. -/
  V : ℝ
  /-- The low production cost. -/
  θL : ℝ
  /-- The high production cost. -/
  θH : ℝ
  /-- The probability of the low cost. -/
  ν : ℝ
  /-- The signalling cost of the type `θL`. -/
  cL : ℝ → ℝ
  /-- The marginal signalling cost of the type `θL`. -/
  cL' : ℝ → ℝ
  /-- The signalling cost of the type `θH`. -/
  cH : ℝ → ℝ
  /-- The marginal signalling cost of the type `θH`. -/
  cH' : ℝ → ℝ
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1
  cL_zero : cL 0 = 0
  cH_zero : cH 0 = 0
  cL_cont : ContinuousOn cL (Set.Ici 0)
  cH_cont : ContinuousOn cH (Set.Ici 0)
  cL_deriv : ∀ s, 0 < s → HasDerivAt cL (cL' s) s
  cH_deriv : ∀ s, 0 < s → HasDerivAt cH (cH' s) s
  cH_pos : ∀ s, 0 < s → 0 < cH' s
  cL_gt : ∀ s, 0 < s → cH' s < cL' s
  concave : StrictAntiOn (fun s => ν * cL' s - cH' s) (Set.Ioi 0)
  bounded : ∃ s, 0 < s ∧ ν * cL' s - cH' s < 0

/-- A contract in rents and signals; both types trade. -/
structure SignalContract where
  /-- The rent of the type `θL`. -/
  UL : ℝ
  /-- The signal of the type `θL`. -/
  sL : ℝ
  /-- The rent of the type `θH`. -/
  UH : ℝ
  /-- The signal of the type `θH`. -/
  sH : ℝ

namespace SignalModel

variable (M : SignalModel)

/-- The spread of production costs. -/
def Δθ : ℝ := M.θH - M.θL

/-- The difference of signalling costs `c(s, θL) - c(s, θH)`. -/
def gap (s : ℝ) : ℝ := M.cL s - M.cH s

/-- The gain from the signal of the type `θH`, up to the constant `-ν Δθ`: rent saved minus cost. -/
def gain (s : ℝ) : ℝ := M.ν * M.cL s - M.cH s

/-- All constraints, with (9.66) corrected: **(9.65)-(9.68)** (Laffont-Martimort, p. 356). -/
structure Feasible (K : SignalContract) : Prop where
  sL_nonneg : 0 ≤ K.sL
  sH_nonneg : 0 ≤ K.sH
  equation_9_65 : K.UL ≥ K.UH + M.Δθ + M.cH K.sH - M.cL K.sH
  equation_9_66 : K.UH ≥ K.UL - M.Δθ + M.cL K.sL - M.cH K.sL
  equation_9_67 : 0 ≤ K.UL
  equation_9_68 : 0 ≤ K.UH

/-- The principal's payoff when both types trade. -/
def payoff (K : SignalContract) : ℝ :=
  M.ν * (M.V - M.θL - M.cL K.sL - K.UL) + (1 - M.ν) * (M.V - M.θH - M.cH K.sH - K.UH)

variable {M}

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt

theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem gain_concave : ConcaveFn M.gain fun s => M.ν * M.cL' s - M.cH' s where
  cont := (continuousOn_const.mul M.cL_cont).sub M.cH_cont
  deriv s hs := ((M.cL_deriv s hs).const_mul M.ν).sub (M.cH_deriv s hs)
  anti := M.concave

theorem cH_strictMonoOn : StrictMonoOn M.cH (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) M.cH_cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(M.cH_deriv x hx).deriv]
  exact M.cH_pos x hx

theorem gap_continuousOn : ContinuousOn M.gap (Set.Ici 0) := M.cL_cont.sub M.cH_cont

theorem gap_strictMonoOn : StrictMonoOn M.gap (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) gap_continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have h : HasDerivAt M.gap (M.cL' x - M.cH' x) x := (M.cL_deriv x hx).sub (M.cH_deriv x hx)
  rw [h.deriv]
  exact sub_pos.2 (M.cL_gt x hx)

theorem gap_zero : M.gap 0 = 0 := by simp [gap, M.cL_zero, M.cH_zero]

theorem gain_zero : M.gain 0 = 0 := by simp [gain, M.cL_zero, M.cH_zero]

theorem cH_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ M.cH s := by
  have := (cH_strictMonoOn (M := M)).monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  rwa [M.cH_zero] at this

/-- **The type that signals cheaply** (Laffont-Martimort, p. 355). Under `c_θs < 0` every signal is
cheaper for the **inefficient** type `θH`, not for the efficient one as the text says; and it
relaxes the constraint (9.65), as stated on p. 356. -/
theorem claim_9_signal_cost {s : ℝ} (hs : 0 < s) :
    M.cH s < M.cL s ∧ M.cH s - M.cL s < 0 := by
  have := gap_strictMonoOn (M := M) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.le) hs
  rw [gap_zero, gap] at this
  constructor <;> linarith

/-- The incentive constraints as printed cannot be right: in (9.66) the last two terms cancel. The
constraint of the type `θH` says that he does not gain by taking the contract of the type `θL`. -/
theorem equation_9_66 (K : SignalContract) (tL : ℝ) (ht : K.UL = tL - M.θL - M.cL K.sL) :
    tL - M.θH - M.cH K.sL = K.UL - M.Δθ + M.cL K.sL - M.cH K.sL := by
  rw [ht, Δθ]; ring

/-- **(9.69)** (Laffont-Martimort, p. 356): incentive compatibility requires
`c(s̄, θL) - c(s̄, θH) ≥ c(s̲, θL) - c(s̲, θH)`, hence `s̄ ≥ s̲`. -/
theorem equation_9_69 {K : SignalContract} (h : M.Feasible K) :
    M.cL K.sH - M.cH K.sH ≥ M.cL K.sL - M.cH K.sL ∧ K.sL ≤ K.sH := by
  have h1 : M.cL K.sH - M.cH K.sH ≥ M.cL K.sL - M.cH K.sL := by
    linarith [h.equation_9_65, h.equation_9_66]
  exact ⟨h1, (gap_strictMonoOn.le_iff_le (Set.mem_Ici.2 h.sL_nonneg)
    (Set.mem_Ici.2 h.sH_nonneg)).1 h1⟩

/-- The signal `s̄^SB`, the maximiser of `ν c(s, θL) - c(s, θH)`, exists and is unique. -/
theorem signal_existsUnique : ∃! s, OutputMax M.gain s := gain_concave.existsUnique_max M.bounded

/-- The payoff of every feasible contract is at most that of a contract with the same signal of the
type `θH`, no signal of the type `θL` and minimal rents. -/
theorem payoff_le {K : SignalContract} (h : M.Feasible K) :
    M.payoff K ≤ M.ν * (M.V - M.θL) + (1 - M.ν) * (M.V - M.θH) - (1 - M.ν) * M.cH K.sH -
        M.ν * max 0 (M.Δθ - M.gap K.sH) ∧
      (M.ν * (M.V - M.θL) + (1 - M.ν) * (M.V - M.θH) - (1 - M.ν) * M.cH K.sH -
        M.ν * max 0 (M.Δθ - M.gap K.sH) ≤ M.payoff K →
          K.sL = 0 ∧ K.UH = 0 ∧ K.UL = max 0 (M.Δθ - M.gap K.sH)) := by
  have hν := M.ν_pos
  have hν' := one_sub_ν_pos (M := M)
  have h1 : max 0 (M.Δθ - M.gap K.sH) ≤ K.UL := by
    refine max_le h.equation_9_67 ?_
    unfold gap
    linarith [h.equation_9_65, h.equation_9_68]
  have hcL : 0 ≤ M.cL K.sL ∧ (K.sL ≠ 0 → 0 < M.cL K.sL) := by
    rcases h.sL_nonneg.eq_or_lt with e | e
    · rw [← e, M.cL_zero]; exact ⟨le_rfl, fun h => absurd rfl h⟩
    · have := (claim_9_signal_cost (M := M) e).1
      have h2 := cH_nonneg (M := M) h.sL_nonneg
      exact ⟨by linarith, fun _ => by linarith⟩
  have h2 := mul_le_mul_of_nonneg_left h1 hν.le
  have h3 := mul_nonneg hν.le hcL.1
  have h4 := mul_nonneg hν'.le h.equation_9_68
  unfold payoff
  refine ⟨by linarith, fun h5 => ⟨?_, ?_, ?_⟩⟩
  · by_contra hne
    linarith [mul_pos hν (hcL.2 hne)]
  · by_contra hne
    linarith [mul_pos hν' (lt_of_le_of_ne h.equation_9_68 (Ne.symm hne))]
  · by_contra hne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 (Ne.symm hne)) hν]

theorem minimal_feasible {s : ℝ} (hs : 0 ≤ s) :
    M.Feasible ⟨max 0 (M.Δθ - M.gap s), 0, 0, s⟩ := by
  have h1 := le_max_right 0 (M.Δθ - M.gap s)
  refine ⟨le_rfl, hs, ?_, ?_, le_max_left _ _, le_rfl⟩
  · unfold gap at h1 ⊢
    simp only
    linarith
  · simp only [M.cL_zero, M.cH_zero]
    have h2 : max 0 (M.Δθ - M.gap s) ≤ M.Δθ := by
      refine max_le Δθ_pos.le ?_
      have := (gap_strictMonoOn (M := M)).monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
      rw [gap_zero] at this
      linarith
    linarith

theorem minimal_payoff (s : ℝ) : M.payoff ⟨max 0 (M.Δθ - M.gap s), 0, 0, s⟩ =
    M.ν * (M.V - M.θL) + (1 - M.ν) * (M.V - M.θH) - (1 - M.ν) * M.cH s -
      M.ν * max 0 (M.Δθ - M.gap s) := by
  simp only [payoff, M.cL_zero]; ring

/-- **The optimal contract with signals, (9.70)** (Laffont-Martimort, p. 356). Let `s` maximise the
gain `ν c(s, θL) - c(s, θH)`, and suppose that `c(s, θL) - c(s, θH) ≤ Δθ`, the case on which the
book focuses. Among all contracts that satisfy (9.65)-(9.68) exactly one is optimal: the type `θL`
sends no signal and has the rent `Δθ - (c(s, θL) - c(s, θH))`, the type `θH` sends `s` and has no
rent. So (9.65) and (9.68) bind; the book prints (9.67) in place of (9.68). -/
theorem claim_9_signal_optimal {s : ℝ} (hs : OutputMax M.gain s) (hgap : M.gap s ≤ M.Δθ)
    (K : SignalContract) :
    IsBest M.Feasible M.payoff K ↔ K = ⟨M.Δθ - M.gap s, 0, 0, s⟩ := by
  have hν := M.ν_pos
  have e : max 0 (M.Δθ - M.gap s) = M.Δθ - M.gap s := max_eq_right (by linarith)
  have hf := minimal_feasible (M := M) hs.1
  have hv := minimal_payoff (M := M) s
  rw [e] at hf hv
  -- the reduced objective
  have hred : ∀ x, 0 ≤ x → (1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≥
      (1 - M.ν) * M.cH s + M.ν * (M.Δθ - M.gap s) ∧
      ((1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≤
        (1 - M.ν) * M.cH s + M.ν * (M.Δθ - M.gap s) → x = s) := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (M.Δθ - M.gap x)) hν.le
    have h2 := hs.2 x hx
    have e2 : ∀ y, (1 - M.ν) * M.cH y + M.ν * (M.Δθ - M.gap y) = M.ν * M.Δθ - M.gain y := by
      intro y; unfold gap gain; ring
    have e3 := e2 x
    have e4 := e2 s
    refine ⟨by linarith, fun h3 => ?_⟩
    by_contra hne
    linarith [gain_concave.max_strict hs hx hne]
  constructor
  · intro h
    have h1 := h.2 _ hf
    rw [hv] at h1
    obtain ⟨h2, h3⟩ := payoff_le h.1
    obtain ⟨h4, h5⟩ := hred K.sH h.1.sH_nonneg
    obtain ⟨a1, a2, a3⟩ := h3 (by linarith)
    have a4 := h5 (by linarith)
    rw [a4, e] at a3
    obtain ⟨UL, sL, UH, sH⟩ := K
    simp only at a1 a2 a3 a4
    rw [a1, a2, a3, a4]
  · rintro rfl
    refine ⟨hf, fun K hK => ?_⟩
    rw [hv]
    linarith [(payoff_le hK).1, (hred K.sH hK.sH_nonneg).1]

/-- **Countervailing incentives** (Laffont-Martimort, p. 356), the case that the book sets aside. If
`c(s, θL) - c(s, θH) > Δθ` at the maximiser `s` of the gain, there is a signal `s₀ < s` with
`c(s₀, θL) - c(s₀, θH) = Δθ`, and the only optimal contract has this signal for the type `θH`, no
signal for the type `θL`, and no rent for either type. -/
theorem claim_9_countervailing {s : ℝ} (hs : OutputMax M.gain s) (hgap : M.Δθ < M.gap s) :
    ∃ s0, 0 < s0 ∧ s0 < s ∧ M.gap s0 = M.Δθ ∧
      ∀ K, IsBest M.Feasible M.payoff K ↔ K = ⟨0, 0, 0, s0⟩ := by
  have hν := M.ν_pos
  have hν' := one_sub_ν_pos (M := M)
  obtain ⟨s0, hs0, hg0⟩ := intermediate_value_Icc hs.1
    (gap_continuousOn (M := M) |>.mono fun x hx => Set.mem_Ici.2 hx.1)
    (show M.Δθ ∈ Set.Icc (M.gap 0) (M.gap s) from ⟨by rw [gap_zero]; exact Δθ_pos.le, hgap.le⟩)
  have h0 : 0 < s0 := by
    rcases hs0.1.eq_or_lt with e | e
    · rw [← e, gap_zero] at hg0; linarith [Δθ_pos (M := M)]
    · exact e
  have h1 : s0 < s := by
    rcases hs0.2.eq_or_lt with e | e
    · rw [e] at hg0; linarith
    · exact e
  have e : max 0 (M.Δθ - M.gap s0) = 0 := by rw [hg0, sub_self, max_self]
  have hf := minimal_feasible (M := M) h0.le
  have hv := minimal_payoff (M := M) s0
  rw [e] at hf hv
  have hred : ∀ x, 0 ≤ x → (1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≥
      (1 - M.ν) * M.cH s0 ∧ ((1 - M.ν) * M.cH x + M.ν * max 0 (M.Δθ - M.gap x) ≤
        (1 - M.ν) * M.cH s0 → x = s0) := by
    intro x hx
    rcases lt_trichotomy x s0 with h2 | h2 | h2
    · have h3 := gain_concave.lt_of_lt_max hs hx h2 h1.le
      have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (M.Δθ - M.gap x)) hν.le
      have e2 : ∀ y, (1 - M.ν) * M.cH y + M.ν * (M.Δθ - M.gap y) = M.ν * M.Δθ - M.gain y := by
        intro y; unfold gap gain; ring
      have e3 := e2 x
      have e4 := e2 s0
      rw [hg0, sub_self, mul_zero, add_zero] at e4
      exact ⟨by linarith, fun h => by linarith⟩
    · subst h2
      rw [e, mul_zero, add_zero]
      exact ⟨le_rfl, fun _ => rfl⟩
    · have h3 := mul_lt_mul_of_pos_left (cH_strictMonoOn (M := M) (Set.mem_Ici.2 h0.le)
        (Set.mem_Ici.2 hx) h2) hν'
      have h4 := mul_nonneg hν.le (le_max_left 0 (M.Δθ - M.gap x))
      exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨s0, h0, h1, hg0, fun K => ⟨fun h => ?_, ?_⟩⟩
  · have h1 := h.2 _ hf
    rw [hv] at h1
    obtain ⟨h2, h3⟩ := payoff_le h.1
    obtain ⟨h4, h5⟩ := hred K.sH h.1.sH_nonneg
    obtain ⟨a1, a2, a3⟩ := h3 (by linarith)
    have a4 := h5 (by linarith)
    rw [a4, e] at a3
    obtain ⟨UL, sL, UH, sH⟩ := K
    simp only at a1 a2 a3 a4
    rw [a1, a2, a3, a4]
  · rintro rfl
    refine ⟨hf, fun K hK => ?_⟩
    rw [hv]
    linarith [(payoff_le hK).1, (hred K.sH hK.sH_nonneg).1]

/-- **(9.71), corrected** (Laffont-Martimort, p. 356). A positive signal `s` is `s̄^SB` iff
`c_s(s, θH) = ν/(1-ν) (c_s(s, θL) - c_s(s, θH))`. The signal is positive iff
`ν c_s(s, θL) > c_s(s, θH)` for some `s > 0`. -/
theorem equation_9_71 : (∀ s, 0 < s → (OutputMax M.gain s ↔
      M.cH' s = M.ν / (1 - M.ν) * (M.cL' s - M.cH' s))) ∧
    ∀ s, OutputMax M.gain s → (0 < s ↔ ∃ x, 0 < x ∧ M.cH' x < M.ν * M.cL' x) := by
  have hν' := one_sub_ν_pos (M := M)
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [gain_concave.max_iff_foc hs, div_mul_eq_mul_div, eq_div_iff hν'.ne']
    constructor <;> intro h <;> linarith
  · rw [gain_concave.max_pos_iff hs]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith

/-- **(9.71) as printed is false** (Laffont-Martimort, p. 356): with the factor `-ν/(1-ν)` the
right-hand side is negative at every positive signal, while the left-hand side is positive. So no `s
> 0` satisfies the printed equation. -/
theorem equation_9_71_printed_false {s : ℝ} (hs : 0 < s) :
    -M.ν / (1 - M.ν) * (M.cL' s - M.cH' s) < 0 ∧
      M.cH' s ≠ -M.ν / (1 - M.ν) * (M.cL' s - M.cH' s) := by
  have h1 : -M.ν / (1 - M.ν) * (M.cL' s - M.cH' s) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos M.ν_pos) one_sub_ν_pos)
      (sub_pos.2 (M.cL_gt s hs))
  exact ⟨h1, fun h => by linarith [M.cH_pos s hs]⟩

/-- A strictly decreasing function on `(0, ∞)` that tends to `0` at `0` is negative. -/
theorem neg_of_tendsto_zero {f : ℝ → ℝ} (hf : StrictAntiOn f (Set.Ioi 0))
    (h0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) {s : ℝ} (hs : 0 < s) : f s < 0 := by
  have h1 : f (s / 2) ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with x hx
    exact (hf hx.1 (Set.mem_Ioi.2 (half_pos hs)) hx.2).le
  exact (hf (Set.mem_Ioi.2 (half_pos hs)) (Set.mem_Ioi.2 hs) (half_lt_self hs)).trans_le h1

/-- **The Inada conditions of p. 355 exclude signals** (Laffont-Martimort, pp. 355-356). If
`c_s(0, θL) = c_s(0, θH) = 0`, then in the strictly concave problem the optimal signal is `s̄^SB =
0`, contrary to "the inefficient type is induced to send a positive signal". -/
theorem claim_9_inada_printed_false
    (hL : Filter.Tendsto M.cL' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hH : Filter.Tendsto M.cH' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : OutputMax M.gain 0 := by
  obtain ⟨s, hs, -⟩ := signal_existsUnique (M := M)
  have h1 : Filter.Tendsto (fun s => M.ν * M.cL' s - M.cH' s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by simpa using (hL.const_mul M.ν).sub hH
  have h2 := (gain_concave.max_zero_iff hs).2 fun a ha =>
    (neg_of_tendsto_zero M.concave h1 ha).le
  rwa [h2] at hs

/-- **The assumptions of p. 355 contradict each other** (Laffont-Martimort). Let `d(s)` be the
difference `c_s(s, θL) - c_s(s, θH)`. `c_θss > 0` makes `d` strictly decreasing, the two Inada
conditions give `d(0) = 0`, and then `d < 0`, whereas `c_θs < 0` requires `d > 0`. -/
theorem claim_9_assumptions_inconsistent : ¬ ∃ d : ℝ → ℝ, StrictAntiOn d (Set.Ioi 0) ∧
    Filter.Tendsto d (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ ∀ s, 0 < s → 0 < d s := by
  rintro ⟨d, h1, h2, h3⟩
  exact lt_asymm (neg_of_tendsto_zero h1 h2 one_pos) (h3 1 one_pos)

/-- **(9.72)-(9.73)** (Laffont-Martimort, p. 357). In the case of `claim_9_signal_optimal`, trading
with both types and using the signal is strictly better than trading with the type `θL` alone at the
price `θL` iff (9.73) holds. The right-hand side of (9.73) is at most that of (9.64), and strictly
smaller iff the optimal signal is positive. -/
theorem equation_9_72_73 {s : ℝ} (hs : OutputMax M.gain s) :
    (M.ν * (M.V - M.θL) < M.payoff ⟨M.Δθ - M.gap s, 0, 0, s⟩ ↔
      M.V - M.θH > M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) + M.ν / (1 - M.ν) * M.Δθ) ∧
    M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) + M.ν / (1 - M.ν) * M.Δθ ≤
      M.ν / (1 - M.ν) * M.Δθ ∧
    (M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) + M.ν / (1 - M.ν) * M.Δθ <
      M.ν / (1 - M.ν) * M.Δθ ↔ 0 < s) := by
  have hν' := one_sub_ν_pos (M := M)
  have e : M.cH s + M.ν / (1 - M.ν) * (M.cH s - M.cL s) = -(M.gain s / (1 - M.ν)) := by
    unfold gain; field_simp; ring
  have h0 := hs.2 0 le_rfl
  rw [gain_zero] at h0
  refine ⟨?_, ?_, ?_⟩
  · have e2 : M.payoff ⟨M.Δθ - M.gap s, 0, 0, s⟩ = M.ν * (M.V - M.θL) +
        (1 - M.ν) * (M.V - M.θH - (-(M.gain s / (1 - M.ν)) + M.ν / (1 - M.ν) * M.Δθ)) := by
      simp only [payoff, M.cL_zero, gap, gain]; field_simp; ring
    rw [e, e2]
    constructor
    · intro h
      have := pos_of_mul_pos_right (by linarith : 0 < (1 - M.ν) * (M.V - M.θH -
        (-(M.gain s / (1 - M.ν)) + M.ν / (1 - M.ν) * M.Δθ))) hν'.le
      linarith
    · intro h
      have := mul_pos hν' (by linarith : 0 < M.V - M.θH -
        (-(M.gain s / (1 - M.ν)) + M.ν / (1 - M.ν) * M.Δθ))
      linarith
  · rw [e]
    linarith [div_nonneg h0 hν'.le]
  · rw [e]
    constructor
    · intro h
      rcases hs.1.eq_or_lt with e3 | e3
      · rw [← e3, gain_zero, zero_div] at h; linarith
      · exact e3
    · intro h
      have h1 := gain_concave.max_strict hs le_rfl h.ne
      rw [gain_zero] at h1
      linarith [div_pos h1 hν']

/-- An instance: `c(s, θH) = s²/2` and `c(s, θL) = s + s²/2`. Here only `c_s(0, θH) = 0`. -/
noncomputable def signalExample (V θL θH ν : ℝ) (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    SignalModel where
  V := V
  θL := θL
  θH := θH
  ν := ν
  cL := fun s => s + s ^ 2 / 2
  cL' := fun s => 1 + s
  cH := fun s => s ^ 2 / 2
  cH' := fun s => s
  θ_lt := hθ
  ν_pos := h0
  ν_lt := h1
  cL_zero := by norm_num
  cH_zero := by norm_num
  cL_cont := by fun_prop
  cH_cont := by fun_prop
  cL_deriv := fun s _ => ((hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
    (by norm_num)
  cH_deriv := fun s _ => ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by norm_num)
  cH_pos := fun _ h => h
  cL_gt := fun s _ => by linarith
  concave := fun x _ y _ hxy => by
    have := mul_lt_mul_of_pos_left hxy (sub_pos.2 h1)
    simp only
    linarith
  bounded := ⟨1 / (1 - ν), one_div_pos.2 (by linarith), by
    have : (1 - ν) * (1 / (1 - ν)) = 1 := mul_one_div_cancel (by linarith)
    linarith⟩

/-- In the instance `s̄^SB = ν/(1-ν) > 0` and `c(s, θL) - c(s, θH) = s`; the case of
`claim_9_signal_optimal` is `ν/(1-ν) ≤ Δθ`, and that of `claim_9_countervailing` is `ν/(1-ν) > Δθ`.
-/
theorem signalExample_facts {V θL θH ν : ℝ} (hθ : θL < θH) (h0 : 0 < ν) (h1 : ν < 1) :
    OutputMax (signalExample V θL θH ν hθ h0 h1).gain (ν / (1 - ν)) ∧ 0 < ν / (1 - ν) ∧
      (signalExample V θL θH ν hθ h0 h1).gap (ν / (1 - ν)) = ν / (1 - ν) ∧
      (signalExample V θL θH ν hθ h0 h1).Δθ = θH - θL := by
  have hp : 0 < ν / (1 - ν) := div_pos h0 (by linarith)
  refine ⟨(equation_9_71.1 _ hp).2 ?_, hp, ?_, rfl⟩
  · change ν / (1 - ν) = ν / (1 - ν) * (1 + ν / (1 - ν) - ν / (1 - ν))
    ring
  · simp only [gap, signalExample]; ring

end SignalModel

end Incentives.LimitsExtensions
