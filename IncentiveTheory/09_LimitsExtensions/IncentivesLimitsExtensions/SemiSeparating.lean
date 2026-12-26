/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.Renegotiation

/-!
# Partial revelation in the two-period model (Section 9.4, Remarks 1 and 2)

Laffont and Martimort, pp. 341-342. In period 1 the efficient type reveals himself with probability
`α` and otherwise takes the contract of the inefficient type, after which the principal updates his
belief to `ν(1-α)/(1-να)` and the menu for period 2 has to be renegotiation-proof at this belief.

* `PartialContract.Feasible`: this class of contracts, for a given `α`.
* `claim_9_partial_value`: the best contract for a given `α` and its value `partialValue M δ α`; the
  values for `α = 0` and `α = 1` are those of pooling and separation.
* `claim_9_partial_beats_pooling`: complete pooling is never optimal.
* `claim_9_partial_interior`: for `δ ≥ δ₀` every optimal `α` is strictly between `0` and `1`.
* `claim_9_partial_printed_false`: for a smaller `δ` complete separation can be the only optimum.
* `claim_9_revelation_speed`: the optimal `α` weakly decreases with `δ` (Remark 1).
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction Incentives.NonVerifiability

/-- A long-term contract with partial revelation: outputs and total rent after revelation, the
first-period output and the second-period menu of the pool, and the first-period transfer of the
pool. -/
structure PartialContract where
  /-- First-period output after revelation. -/
  x1 : ℝ
  /-- Second-period output after revelation. -/
  x2 : ℝ
  /-- Total discounted transfer after revelation. -/
  tx : ℝ
  /-- First-period output of the pool. -/
  y1 : ℝ
  /-- First-period transfer of the pool. -/
  ty : ℝ
  /-- Second-period menu of the pool. -/
  m : Menu ℝ

/-- The belief after the pool's choice, by Bayes' rule. -/
noncomputable def poolBelief (ν α : ℝ) : ℝ := ν * (1 - α) / (1 - ν * α)

namespace PartialContract

variable (M : BasicModel) (δ α : ℝ) (K : PartialContract)

/-- The rent of the efficient type who reveals himself. -/
def rentReveal : ℝ := K.tx - M.θL * (K.x1 + δ * K.x2)

/-- The rent of the efficient type who joins the pool. -/
def rentJoin : ℝ := K.ty - M.θL * K.y1 + δ * (K.m.te - M.θL * K.m.qe)

/-- The rent of the inefficient type. -/
def rentHigh : ℝ := K.ty - M.θH * K.y1 + δ * (K.m.ti - M.θH * K.m.qi)

/-- Contracts that implement revelation with probability `α` (Laffont-Martimort, p. 342): the
efficient type is willing to reveal himself if `α > 0` and willing to join the pool if `α < 1`; the
inefficient type participates; the second-period output after revelation is efficient; the menu of
the pool is renegotiation-proof at the updated belief. -/
structure Feasible : Prop where
  nonneg : (0 ≤ K.x1 ∧ 0 ≤ K.x2) ∧ 0 ≤ K.y1
  reveal : 0 < α → K.rentJoin M δ ≤ K.rentReveal M δ
  join : α < 1 → K.rentReveal M δ ≤ K.rentJoin M δ
  high : 0 ≤ K.rentHigh M δ
  honest : K.rentReveal M δ - M.Δθ * (K.x1 + δ * K.x2) ≤ K.rentHigh M δ
  known : LongContract.KnownProof M M.θL K.x2 0
  pool : LongContract.BeliefProof M (poolBelief M.ν α) K.m

/-- The principal's payoff. -/
def value : ℝ :=
  M.ν * (α * (M.S K.x1 + δ * M.S K.x2 - K.tx) +
      (1 - α) * (M.S K.y1 - K.ty + δ * (M.S K.m.qe - K.m.te))) +
    (1 - M.ν) * (M.S K.y1 - K.ty + δ * (M.S K.m.qi - K.m.ti))

end PartialContract

namespace BasicModelPartial

variable (M : BasicModel)

/-- The virtual cost at the belief after the pool's choice. -/
noncomputable def poolCost (α : ℝ) : ℝ := M.θH + M.ν * (1 - α) / (1 - M.ν) * M.Δθ

/-- The virtual cost of the pool's first-period output. -/
noncomputable def firstCost (α : ℝ) : ℝ := M.θH + M.ν * α / (1 - M.ν * α) * M.Δθ

/-- The pool's first-period output. -/
noncomputable def q1 (α : ℝ) : ℝ := output M.S (firstCost M α)

/-- The inefficient type's second-period output. -/
noncomputable def q2 (α : ℝ) : ℝ := output M.S (poolCost M α)

/-- The value of period 1. -/
noncomputable def firstValue (α : ℝ) : ℝ :=
  M.ν * α * (M.S M.qL - M.θL * M.qL) +
    (1 - M.ν * α) * (M.S (q1 M α) - firstCost M α * q1 M α)

/-- The value of period 2. -/
noncomputable def secondValue (α : ℝ) : ℝ := LongContract.staticValue M M.qL (q2 M α)

/-- The value of the best contract with revelation probability `α`. -/
noncomputable def partialValue (δ α : ℝ) : ℝ := firstValue M α + δ * secondValue M α

variable {M} {α : ℝ}

theorem one_sub_mul_pos (h1 : α ≤ 1) : 0 < 1 - M.ν * α := by
  have h2 := M.ν_pos
  have h3 := M.ν_lt
  nlinarith

theorem poolBelief_mem (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 ≤ poolBelief M.ν α ∧ poolBelief M.ν α ≤ M.ν ∧ 1 - poolBelief M.ν α =
      (1 - M.ν) / (1 - M.ν * α) ∧ 0 < 1 - poolBelief M.ν α := by
  have h := one_sub_mul_pos (M := M) h1
  have h2 := M.ν_pos
  have h3 := M.one_sub_ν_pos
  have e : 1 - poolBelief M.ν α = (1 - M.ν) / (1 - M.ν * α) := by
    unfold poolBelief
    field_simp
    ring
  refine ⟨div_nonneg (mul_nonneg h2.le (by linarith)) h.le, ?_, e, e ▸ div_pos h3 h⟩
  unfold poolBelief
  rw [div_le_iff₀ h]
  nlinarith [mul_nonneg h2.le (mul_nonneg h0 h3.le)]

theorem firstCost_ge (h0 : 0 ≤ α) (h1 : α ≤ 1) : M.θH ≤ firstCost M α := by
  have := mul_nonneg (div_nonneg (mul_nonneg M.ν_pos.le h0) (one_sub_mul_pos (M := M) h1).le)
    M.Δθ_pos.le
  unfold firstCost
  linarith

theorem poolCost_mem (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    M.θH ≤ poolCost M α ∧ poolCost M α ≤ M.cV := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hΔ := M.Δθ_pos
  unfold poolCost BasicModel.cV
  constructor
  · have := mul_nonneg (div_nonneg (mul_nonneg hν.le (sub_nonneg.2 h1)) hν'.le) hΔ.le
    linarith
  · have h2 : M.ν * (1 - α) / (1 - M.ν) ≤ M.ν / (1 - M.ν) :=
      div_le_div_of_nonneg_right (by nlinarith) hν'.le
    linarith [mul_le_mul_of_nonneg_right h2 hΔ.le]

theorem q1_spec (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    OutputMax (fun x => M.S x - firstCost M α * x) (q1 M α) :=
  M.surplus.output_spec (M.attain_of_le (M.θ_lt.le.trans (firstCost_ge h0 h1)))

theorem q2_spec (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    OutputMax (fun x => M.S x - poolCost M α * x) (q2 M α) :=
  M.surplus.output_spec (M.attain_of_le (M.θ_lt.le.trans (poolCost_mem h0 h1).1))

/-- The second-period output of the inefficient type lies between `q̄^SB` and `q̄*`. -/
theorem q2_mem (h0 : 0 ≤ α) (h1 : α ≤ 1) : M.qSB ≤ q2 M α ∧ q2 M α ≤ M.qH :=
  ⟨M.surplus.output_anti (poolCost_mem h0 h1).2 (q2_spec h0 h1) M.qSB_spec,
    M.surplus.output_anti (poolCost_mem h0 h1).1 M.qH_spec (q2_spec h0 h1)⟩

/-- With no revelation the values are those of pooling, with complete revelation those of
separation. -/
theorem partialValue_ends (δ : ℝ) : partialValue M δ 0 = LongContract.poolingValue M δ ∧
    partialValue M δ 1 = LongContract.separatingValue M δ := by
  have hν' := M.one_sub_ν_pos.ne'
  have a1 : q1 M 0 = M.qH := by simp [q1, firstCost, BasicModel.qH]
  have a2 : q2 M 0 = M.qSB := by simp [q2, poolCost, BasicModel.qSB, BasicModel.cV]
  have a3 : q1 M 1 = M.qSB := by simp [q1, firstCost, BasicModel.qSB, BasicModel.cV]
  have a4 : q2 M 1 = M.qH := by simp [q2, poolCost, BasicModel.qH]
  constructor
  · rw [partialValue, firstValue, secondValue, a1, a2, LongContract.poolingValue,
      LongContract.staticValue_pool]
    simp [firstCost]
  · rw [partialValue, firstValue, secondValue, a3, a4, LongContract.separatingValue,
      LongContract.staticValue_virtual M M.qL M.qSB]
    simp [firstCost, BasicModel.cV]

/-- The period-1 objective of the pool: the virtual surplus with `firstCost`. -/
theorem firstValue_pool (h1 : α ≤ 1) (y : ℝ) :
    M.ν * (1 - α) * (M.S y - M.θL * y) + (1 - M.ν) * (M.S y - M.θH * y) - M.ν * M.Δθ * y =
      (1 - M.ν * α) * (M.S y - firstCost M α * y) := by
  have := (one_sub_mul_pos (M := M) h1).ne'
  unfold firstCost
  rw [BasicModel.Δθ]
  field_simp
  ring

/-- The period-2 objective at the belief of the pool. -/
theorem pool_objective (h0 : 0 ≤ α) (h1 : α ≤ 1) (y : ℝ) :
    (1 - poolBelief M.ν α) * (M.S y - M.θH * y) - poolBelief M.ν α * M.Δθ * y =
      (1 - poolBelief M.ν α) * (M.S y - poolCost M α * y) := by
  have h2 := (one_sub_mul_pos (M := M) h1).ne'
  have h3 := M.one_sub_ν_pos.ne'
  rw [(poolBelief_mem (M := M) h0 h1).2.2.1]
  unfold poolCost poolBelief
  field_simp
  ring

/-- **Renegotiation-proofness at the updated belief** forces the inefficient type's second-period
output up to at least the output that is optimal at that belief (Laffont-Martimort, p. 342). -/
theorem beliefProof_output (h0 : 0 ≤ α) (h1 : α ≤ 1) {m : Menu ℝ}
    (h : LongContract.BeliefProof M (poolBelief M.ν α) m) : q2 M α ≤ m.qi := by
  by_contra hc
  push Not at hc
  obtain ⟨b0, -, -, b1⟩ := poolBelief_mem (M := M) h0 h1
  obtain ⟨⟨⟨hz, hw⟩, ⟨i1, i2⟩, -⟩, hbest⟩ := h
  have hz' : 0 ≤ m.qe := hz
  have hw' : 0 ≤ m.qi := hw
  have hΔ := M.Δθ_pos
  have e : M.Δθ = M.θH - M.θL := rfl
  have hmon : m.qi ≤ m.qe := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hΔ]
  have hs := q2_spec (M := M) h0 h1
  have hgain := (M.surplus.net (poolCost M α)).max_strict hs hw' hc.ne
  have hgain' := mul_lt_mul_of_pos_left hgain b1
  rw [← pool_objective h0 h1, ← pool_objective h0 h1] at hgain'
  have hr : 0 ≤ poolBelief M.ν α * (M.Δθ * (q2 M α - m.qi)) :=
    mul_nonneg b0 (mul_nonneg hΔ.le (by linarith))
  -- the new output of the efficient type
  obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, q2 M α ≤ z ∧ M.S m.qe - M.θL * m.qe ≤ M.S z - M.θL * z ∧
      m.qe ≤ z := by
    rcases le_total (q2 M α) m.qe with h2 | h2
    · exact ⟨m.qe, h2, le_rfl, le_rfl⟩
    · have h3 := (q2_mem (M := M) h0 h1).2.trans M.claim_2_firstBest_order.1
      exact ⟨M.qL, h3, M.qL_spec.2 _ hz', h2.trans h3⟩
  set a := max (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi + M.Δθ * q2 M α) with ha
  have ha1 : a ≤ m.te - M.θL * m.qe + M.Δθ * (q2 M α - m.qi) := by
    refine max_le ?_ ?_
    · have := mul_nonneg hΔ.le (sub_nonneg.2 hc.le)
      linarith
    · rw [e]; linarith
  have h5 := hbest ⟨a + M.θL * z, z, m.ti - M.θH * m.qi + M.θH * q2 M α, q2 M α⟩ (by
      refine ⟨⟨hs.1.trans hz1, hs.1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · have h6 := le_max_right (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi + M.Δθ * q2 M α)
        rw [← ha, e] at h6
        simp only
        linarith
      · have h6 : a ≤ m.ti - M.θH * m.qi + M.Δθ * z := by
          refine max_le ?_ ?_
          · have := mul_le_mul_of_nonneg_left hz3 hΔ.le
            rw [e] at this ⊢
            linarith
          · linarith [mul_le_mul_of_nonneg_left hz1 hΔ.le]
        rw [e] at h6
        simp only
        linarith
      · have h6 := le_max_left (m.te - M.θL * m.qe) (m.ti - M.θH * m.qi + M.Δθ * q2 M α)
        simp only
        linarith
      · simp only; linarith)
  simp only [Menu.payoff] at h5
  have h9 := mul_le_mul_of_nonneg_left hz2 b0
  have h10 := mul_le_mul_of_nonneg_left ha1 b0
  linarith

variable (M α) (δ : ℝ)

/-- The best contract with revelation probability `α`. -/
noncomputable def partialContract : PartialContract :=
  ⟨M.qL, M.qL, M.θL * (M.qL + δ * M.qL) + M.Δθ * (q1 M α + δ * q2 M α), q1 M α, M.θH * q1 M α,
    ⟨M.Δθ * q2 M α + M.θL * M.qL, M.qL, M.θH * q2 M α, q2 M α⟩⟩

variable {M α δ}

/-- The pool's menu of the best contract is renegotiation-proof at the updated belief. -/
theorem partialMenu_proof (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    LongContract.BeliefProof M (poolBelief M.ν α) (partialContract M α δ).m := by
  obtain ⟨b0, -, -, b1⟩ := poolBelief_mem (M := M) h0 h1
  have hΔ := M.Δθ_pos
  have hs := q2_spec (M := M) h0 h1
  have h3 := (q2_mem (M := M) h0 h1).2.trans M.claim_2_firstBest_order.1
  refine ⟨⟨⟨M.qL_nonneg, hs.1⟩, ⟨?_, ?_⟩, le_rfl, le_rfl⟩, ?_⟩
  · simp only [partialContract, BasicModel.Δθ]; apply le_of_eq; ring
  · have := mul_le_mul_of_nonneg_left h3 hΔ.le
    simp only [partialContract]
    rw [BasicModel.Δθ] at this ⊢
    linarith
  · rintro m' ⟨⟨hz, hw⟩, ⟨i1, -⟩, p1, p2⟩
    simp only [partialContract] at i1 p1 p2
    have e : M.Δθ = M.θH - M.θL := rfl
    have h4 : M.Δθ * m'.qi ≤ m'.te - M.θL * m'.qe := by rw [e]; linarith
    have h5 : 0 ≤ m'.ti - M.θH * m'.qi := by linarith
    have h6 := M.qL_spec.2 _ hz
    have h7 := mul_le_mul_of_nonneg_left (hs.2 _ hw) b1.le
    simp only at h6 h7
    rw [← pool_objective h0 h1, ← pool_objective h0 h1] at h7
    have h8 := mul_le_mul_of_nonneg_left h4 b0
    have h9 := mul_le_mul_of_nonneg_left h6 b0
    have h10 := mul_nonneg b1.le h5
    simp only [Menu.payoff, partialContract]
    linarith

/-- **The best contract with partial revelation** (Laffont-Martimort, p. 342). For every `α ∈ [0,
1]`, `partialContract M α δ` is feasible with revelation probability `α`, gives `partialValue M δ
α`, and no feasible contract with this probability gives more. The efficient type is indifferent
between revealing himself and joining the pool. -/
theorem claim_9_partial_value (hδ : 0 ≤ δ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (partialContract M α δ).Feasible M δ α ∧
      (partialContract M α δ).value M δ α = partialValue M δ α ∧
      (partialContract M α δ).rentReveal M δ = (partialContract M α δ).rentJoin M δ ∧
      ∀ K : PartialContract, K.Feasible M δ α → K.value M δ α ≤ partialValue M δ α := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hΔ := M.Δθ_pos
  have hs1 := q1_spec (M := M) h0 h1
  have hs2 := q2_spec (M := M) h0 h1
  have m2 := q2_mem (M := M) h0 h1
  have hHL := M.claim_2_firstBest_order.1
  have m1 : q1 M α ≤ M.qH := M.surplus.output_anti (firstCost_ge h0 h1) M.qH_spec hs1
  have hval : ∀ y w, M.ν * (α * ((M.S M.qL - M.θL * M.qL) + δ * (M.S M.qL - M.θL * M.qL)) +
        (1 - α) * ((M.S y - M.θL * y) + δ * (M.S M.qL - M.θL * M.qL))) +
      (1 - M.ν) * ((M.S y - M.θH * y) + δ * (M.S w - M.θH * w)) - M.ν * M.Δθ * (y + δ * w) =
      M.ν * α * (M.S M.qL - M.θL * M.qL) + (1 - M.ν * α) * (M.S y - firstCost M α * y) +
        δ * LongContract.staticValue M M.qL w := by
    intro y w
    rw [← firstValue_pool h1, LongContract.staticValue_eq]
    ring
  have hrent : (partialContract M α δ).rentReveal M δ = (partialContract M α δ).rentJoin M δ := by
    simp only [PartialContract.rentReveal, PartialContract.rentJoin, partialContract,
      BasicModel.Δθ]
    ring
  refine ⟨⟨⟨⟨M.qL_nonneg, M.qL_nonneg⟩, hs1.1⟩, fun _ => hrent.ge, fun _ => hrent.le, ?_, ?_,
    (claim_6_efficient_bargaining le_rfl M.qL_nonneg).1.2 rfl, partialMenu_proof h0 h1⟩, ?_, hrent,
    ?_⟩
  · simp only [PartialContract.rentHigh, partialContract]; apply le_of_eq; ring
  · simp only [PartialContract.rentHigh, PartialContract.rentReveal, partialContract]
    have h2 := mul_le_mul_of_nonneg_left (m1.trans hHL) hΔ.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (m2.2.trans hHL) hδ) hΔ.le
    linarith
  · rw [partialValue, firstValue, secondValue, ← hval]
    simp only [PartialContract.value, partialContract, BasicModel.Δθ]
    ring
  · intro K hK
    have hx1 := M.qL_spec.2 _ hK.nonneg.1.1
    have hx2 := M.qL_spec.2 _ hK.nonneg.1.2
    have hz := M.qL_spec.2 _ hK.pool.1.1.1
    have hw := beliefProof_output h0 h1 hK.pool
    have i1 := hK.pool.1.2.1.1
    have hh := hK.high
    have hA : α * K.rentJoin M δ ≤ α * K.rentReveal M δ := by
      rcases h0.eq_or_lt with e | e
      · rw [← e]; simp
      · exact mul_le_mul_of_nonneg_left (hK.reveal e) h0
    have hJ : K.rentHigh M δ + M.Δθ * (K.y1 + δ * K.m.qi) ≤ K.rentJoin M δ := by
      have := mul_le_mul_of_nonneg_left i1 hδ
      simp only [PartialContract.rentHigh, PartialContract.rentJoin, BasicModel.Δθ]
      linarith
    have hy := mul_le_mul_of_nonneg_left (hs1.2 _ hK.nonneg.2) (one_sub_mul_pos (M := M) h1).le
    have hW : LongContract.staticValue M M.qL K.m.qi ≤
        LongContract.staticValue M M.qL (q2 M α) := by
      simp only [LongContract.staticValue_virtual]
      rcases hw.eq_or_lt with e | e
      · rw [e]
      · have := mul_lt_mul_of_pos_left ((M.surplus.net M.cV).lt_of_max_lt M.qSB_spec m2.1 e) hν'
        linarith
    have hW' := mul_le_mul_of_nonneg_left hW hδ
    have hv : K.value M δ α = M.ν * (α * ((M.S K.x1 - M.θL * K.x1) +
          δ * (M.S K.x2 - M.θL * K.x2) - K.rentReveal M δ) +
        (1 - α) * ((M.S K.y1 - M.θL * K.y1) + δ * (M.S K.m.qe - M.θL * K.m.qe) -
          K.rentJoin M δ)) + (1 - M.ν) * ((M.S K.y1 - M.θH * K.y1) +
            δ * (M.S K.m.qi - M.θH * K.m.qi) - K.rentHigh M δ) := by
      simp only [PartialContract.value, PartialContract.rentReveal, PartialContract.rentJoin,
        PartialContract.rentHigh]
      ring
    have h2 := hval K.y1 K.m.qi
    simp only at hx1 hx2 hz hy
    have b1 := mul_le_mul_of_nonneg_left hx1 (mul_nonneg hν.le h0)
    have b2 := mul_le_mul_of_nonneg_left hx2 (mul_nonneg (mul_nonneg hν.le h0) hδ)
    have b3 := mul_le_mul_of_nonneg_left hz
      (mul_nonneg (mul_nonneg hν.le (sub_nonneg.2 h1)) hδ)
    have b4 := mul_le_mul_of_nonneg_left hA hν.le
    have b5 := mul_le_mul_of_nonneg_left hJ hν.le
    rw [hv, partialValue, firstValue, secondValue]
    linarith

/-- **Complete pooling is never optimal** (Laffont-Martimort, p. 342): if `q̄* > 0`, a small
probability of revelation gives the principal more than the best pooling contract. The gain in
period 1 is of the order of `α`, the loss in period 2 of smaller order. -/
theorem claim_9_partial_beats_pooling (hq : 0 < M.qH) (hδ : 0 ≤ δ) :
    ∃ α, 0 < α ∧ α < 1 ∧ partialValue M δ 0 < partialValue M δ α := by
  have hν := M.ν_pos
  have hν' := M.one_sub_ν_pos
  have hΔ := M.Δθ_pos
  set G := (M.S M.qL - M.θL * M.qL) - (M.S M.qH - M.θL * M.qH) with hG
  have hG0 : 0 < G := sub_pos.2
    ((M.surplus.net M.θL).max_strict M.qL_spec M.qH_spec.1 (M.qH_lt_qL hq).ne)
  -- second-period outputs converge to the second best
  have hc : Filter.Tendsto (poolCost M) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.cV) := by
    have h1 : Continuous (poolCost M) := by unfold poolCost; fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [poolCost, BasicModel.cV] using h2
  have hI : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT one_pos
  have hlim : Filter.Tendsto (q2 M) (nhdsWithin 0 (Set.Ioi 0)) (nhds M.qSB) :=
    M.surplus.output_tendsto hc (Filter.eventually_of_mem hI fun a ha => q2_spec ha.1.le ha.2.le)
      M.qSB_spec
  have hlim2 : Filter.Tendsto (fun a => δ * (M.Δθ * (q2 M a - M.qSB)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((hlim.sub_const M.qSB).const_mul M.Δθ).const_mul δ
  obtain ⟨a, ha1, ha2⟩ := ((hlim2.eventually (gt_mem_nhds hG0)).and
    (Filter.eventually_of_mem hI fun _ h => h)).exists
  refine ⟨a, ha2.1, ha2.2, ?_⟩
  have hs1 := q1_spec (M := M) ha2.1.le ha2.2.le
  have hs2 := q2_spec (M := M) ha2.1.le ha2.2.le
  have h1 := mul_le_mul_of_nonneg_left (hs1.2 M.qH M.qH_spec.1)
    (one_sub_mul_pos (M := M) ha2.2.le).le
  simp only at h1
  rw [← firstValue_pool ha2.2.le] at h1
  have h2 := mul_le_mul_of_nonneg_left (hs2.2 M.qSB M.qSB_spec.1) hν'.le
  have e : ∀ y, (1 - M.ν) * (M.S y - poolCost M a * y) =
      (1 - M.ν) * (M.S y - M.cV * y) + M.ν * a * M.Δθ * y := by
    intro y
    unfold poolCost BasicModel.cV
    field_simp
    ring
  simp only [e] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hδ
  have h4 := mul_lt_mul_of_pos_left ha1 (mul_pos hν ha2.1)
  rw [(partialValue_ends δ).1, partialValue, firstValue, secondValue, LongContract.poolingValue,
    LongContract.staticValue_pool, LongContract.staticValue_virtual,
    LongContract.staticValue_virtual]
  rw [hG, BasicModel.Δθ] at h4
  rw [BasicModel.Δθ] at h1 h3
  linarith

theorem partialValue_continuousOn (δ : ℝ) :
    ContinuousOn (partialValue M δ) (Set.Icc 0 1) := by
  have c1 : ContinuousOn (firstCost M) (Set.Icc 0 1) := by
    unfold firstCost
    refine continuousOn_const.add (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => ?_) continuousOn_const)
    exact (one_sub_mul_pos (M := M) hx.2).ne'
  have c2 : ContinuousOn (poolCost M) (Set.Icc 0 1) := by
    unfold poolCost; fun_prop
  have k1 : ContinuousOn (q1 M) (Set.Icc 0 1) := fun x hx =>
    M.surplus.output_tendsto (c1 x hx)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha => q1_spec ha.1 ha.2)
      (q1_spec hx.1 hx.2)
  have k2 : ContinuousOn (q2 M) (Set.Icc 0 1) := fun x hx =>
    M.surplus.output_tendsto (c2 x hx)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha => q2_spec ha.1 ha.2)
      (q2_spec hx.1 hx.2)
  have s1 := M.surplus.cont.comp k1 fun x hx => Set.mem_Ici.2 (q1_spec hx.1 hx.2).1
  have s2 := M.surplus.cont.comp k2 fun x hx => Set.mem_Ici.2 (q2_spec hx.1 hx.2).1
  unfold partialValue firstValue secondValue LongContract.staticValue
  refine ContinuousOn.add (ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
    (s1.sub (c1.mul k1)))) (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul ((s2.sub (continuousOn_const.mul k2)).sub
        (continuousOn_const.mul k2)))))

/-- **Randomization is optimal when pooling is at least as good as separation** (Laffont-Martimort,
p. 342). An optimal probability of revelation exists for every `δ ≥ 0`, it is never `0`, and for
`δ ≥ δ₀` it lies strictly between `0` and `1`: the efficient type must randomize. -/
theorem claim_9_partial_interior (hq : 0 < M.qH) (hδ : 0 ≤ δ) :
    (∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ β ≤ partialValue M δ α) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, (∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ β ≤ partialValue M δ α) →
        0 < α ∧ (LongContract.criticalDiscount M ≤ δ → α < 1) := by
  obtain ⟨b, hb0, hb1, hb⟩ := claim_9_partial_beats_pooling (M := M) hq hδ
  constructor
  · obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
      (partialValue_continuousOn (M := M) δ)
    exact ⟨a, ha, fun β hβ => hmax hβ⟩
  · intro α hα hmax
    have h1 := hmax b ⟨hb0.le, hb1.le⟩
    refine ⟨?_, fun hc => ?_⟩
    · rcases hα.1.eq_or_lt with e | e
      · rw [← e] at h1; linarith
      · exact e
    · rcases hα.2.eq_or_lt with e | e
      · exfalso
        obtain ⟨h2, h3⟩ := (LongContract.equation_9_38 M).2 hq
        rw [LongContract.criticalDiscount, div_le_iff₀ (by linarith)] at hc
        rw [e, (partialValue_ends δ).2] at h1
        rw [(partialValue_ends δ).1] at hb
        simp only [LongContract.poolingValue, LongContract.separatingValue] at h1 hb
        linarith
      · exact e

/-- The value of period 1 increases strictly with the probability of revelation. -/
theorem firstValue_strictMono (hq : 0 < M.qH) {α' : ℝ} (h0 : 0 ≤ α) (h : α < α') (h1 : α' ≤ 1) :
    firstValue M α < firstValue M α' := by
  have hs := q1_spec (M := M) h0 (h.le.trans h1)
  have hs' := q1_spec (M := M) (h0.trans h.le) h1
  have m1 := M.surplus.output_anti (firstCost_ge h0 (h.le.trans h1)) M.qH_spec hs
  have h2 := mul_le_mul_of_nonneg_left (hs'.2 (q1 M α) hs.1) (one_sub_mul_pos (M := M) h1).le
  simp only at h2
  rw [← firstValue_pool h1] at h2
  have h3 := (M.surplus.net M.θL).max_strict M.qL_spec hs.1 (m1.trans_lt (M.qH_lt_qL hq)).ne
  have h4 := mul_lt_mul_of_pos_left h3 (mul_pos M.ν_pos (sub_pos.2 h))
  unfold firstValue
  rw [← firstValue_pool (h.le.trans h1)]
  linarith

/-- **Remark 1** (Laffont-Martimort, p. 341): revelation is slower the larger the discount factor.
If `q̄* > 0`, `α` is an optimal probability of revelation for `δ` and `α'` one for `δ' > δ`, then
`α' ≤ α`. -/
theorem claim_9_revelation_speed (hq : 0 < M.qH) {δ' α' : ℝ} (hδ : δ < δ')
    (h : α ∈ Set.Icc (0 : ℝ) 1) (h' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ β ≤ partialValue M δ α)
    (hm' : ∀ β ∈ Set.Icc (0 : ℝ) 1, partialValue M δ' β ≤ partialValue M δ' α') : α' ≤ α := by
  by_contra hc
  push Not at hc
  have h1 := hm α' h'
  have h2 := hm' α h
  unfold partialValue at h1 h2
  have h3 : secondValue M α ≤ secondValue M α' := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hcost : poolCost M α' < poolCost M α := by
    have h4 : M.ν * (1 - α') / (1 - M.ν) < M.ν * (1 - α) / (1 - M.ν) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) M.ν_pos) M.one_sub_ν_pos
    unfold poolCost
    linarith [mul_lt_mul_of_pos_right h4 M.Δθ_pos]
  have m1 := q2_mem (M := M) h.1 h.2
  have hs := q2_spec (M := M) h.1 h.2
  have hs' := q2_spec (M := M) h'.1 h'.2
  have h5 : q2 M α < q2 M α' := by
    refine lt_of_le_of_ne (M.surplus.output_anti hcost.le hs' hs) fun he => ?_
    have h7 : secondValue M α = secondValue M α' := by rw [secondValue, secondValue, he]
    have h8 := firstValue_strictMono hq h.1 hc h'.2
    rw [h7] at h1
    linarith
  have h6 := mul_lt_mul_of_pos_left ((M.surplus.net M.cV).lt_of_max_lt M.qSB_spec m1.1 h5)
    M.one_sub_ν_pos
  simp only [secondValue, LongContract.staticValue_virtual] at h3
  linarith

/-- **"It is optimal to randomize" is not true for every `δ`** (Laffont-Martimort, p. 342). In the
example of Chapter 2 with `ν = 1/2`, for every `δ ≤ 1` complete separation gives strictly more than
any smaller probability of revelation. -/
theorem claim_9_partial_printed_false {δ α : ℝ} (hδ1 : δ ≤ 1) (h0 : 0 ≤ α)
    (h1 : α < 1) :
    partialValue (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) δ α <
      partialValue (BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num)) δ 1 := by
  set N := BasicModel.sqrtModel (1 / 2) (by norm_num) (by norm_num) with hN
  have hout : ∀ c : ℝ, 0 < c → output N.S c = 1 / c ^ 2 := fun c hc =>
    sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output hc).1 (sqrtSurplus_output hc).2
  have hS : ∀ c : ℝ, 0 < c → N.S (1 / c ^ 2) = 2 / c := by
    intro c hc
    have : N.S (1 / c ^ 2) = 2 * √(1 / c ^ 2) := rfl
    rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc.le]
    ring
  have hν : N.ν = 1 / 2 := rfl
  have hL : N.θL = 1 := rfl
  have hH : N.θH = 2 := rfl
  have hW : N.S N.qL - N.θL * N.qL = 1 := by
    rw [BasicModel.qL, hL, hout 1 one_pos, hS 1 one_pos]; norm_num
  have hA : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → firstValue N a = 2 / (4 - a) := by
    intro a ha0 ha1
    have h2 : (0 : ℝ) < 2 - a := by linarith
    have h4 : (0 : ℝ) < 4 - a := by linarith
    have e : firstCost N a = (4 - a) / (2 - a) := by
      rw [firstCost, BasicModel.Δθ, hν, hL, hH]
      field_simp
      ring
    have hc : 0 < firstCost N a := e ▸ div_pos h4 h2
    rw [firstValue, hW, hν, q1, hout _ hc, hS _ hc, e]
    field_simp
    ring
  have hB : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      secondValue N a = 1 / 2 + 1 / 2 * (2 / (3 - a) - 3 / (3 - a) ^ 2) := by
    intro a ha0 ha1
    have h3 : (0 : ℝ) < 3 - a := by linarith
    have e : poolCost N a = 3 - a := by
      rw [poolCost, BasicModel.Δθ, hν, hL, hH]; ring
    rw [secondValue, LongContract.staticValue_eq, hW, q2, e, hout _ h3, hS _ h3, BasicModel.Δθ, hν,
      hL, hH]
    field_simp
    ring
  unfold partialValue
  rw [hA α h0 h1.le, hA 1 zero_le_one le_rfl, hB α h0 h1.le, hB 1 zero_le_one le_rfl]
  have h3 : (0 : ℝ) < 3 - α := by linarith
  have h4 : (0 : ℝ) < 4 - α := by linarith
  have e1 : 2 / (4 - (1 : ℝ)) - 2 / (4 - α) = 2 * (1 - α) / (3 * (4 - α)) := by
    field_simp
    ring
  have e2 : (2 / (3 - α) - 3 / (3 - α) ^ 2) - (2 / (3 - 1) - 3 / (3 - (1 : ℝ)) ^ 2) =
      (1 - α) * (3 + α) / (4 * (3 - α) ^ 2) := by
    field_simp
    ring
  have hx : 0 < 1 - α := by linarith
  have k1 : (1 - α) / 6 ≤ 2 * (1 - α) / (3 * (4 - α)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have k2 : (1 - α) * (3 + α) / (4 * (3 - α) ^ 2) ≤ (1 - α) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 3 + α ≤ (3 - α) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hx.le]
  have k3 : 0 ≤ (1 - α) * (3 + α) / (4 * (3 - α) ^ 2) := by positivity
  have k4 := mul_le_mul_of_nonneg_right hδ1 k3
  rw [← e2] at k2 k4
  generalize 2 / (3 - α) - 3 / (3 - α) ^ 2 = u at *
  generalize 2 / (3 - 1) - 3 / (3 - (1 : ℝ)) ^ 2 = v at *
  nlinarith

end BasicModelPartial

end Incentives.LimitsExtensions
