/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.ExPostBargaining
import IncentivesRentExtraction.NonResponsiveness
import IncentivesRentExtraction.RiskAverseAgent

/-!
# Incentive compatible contracts signed ex ante

Laffont and Martimort, Section 6.3 (pp. 234-236).

* `equation_6_4`: a nonlinear price `t(q)` and a menu describe the same contracts.
* `claim_6_exAnte_firstBest`, `footnote_6_2`: with a risk-neutral agent the first best is attained
  ex ante (bridge to Section 2.12.1), but not with the transfers offered ex post.
* `claim_6_residual_claimant`: any number of types and any cost function `C(q, θ)`. If the
  principal's surplus `S(q)` does not depend on the state, selling the firm to the agent implements
  the first best. **No Spence-Mirrlees condition is needed.** The statement on p. 236 that the
  result generalises only if `C_θq > 0` is therefore false as printed
  (`claim_6_spenceMirrlees_printed_false`).
* `claim_6_implementable_two_types`: what matters is whether the first-best outputs are
  implementable; with two types this is one inequality. It can fail when the principal's surplus
  depends on the state (`claim_6_nonresponsive`, bridge to Section 2.11).
* `claim_6_riskAverse_inefficient`: with a risk-averse agent every incentive compatible contract
  loses surplus.
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

/-- **(6.4)** (Laffont-Martimort, p. 235). Outputs `q(θ)` and transfers `t(θ)` can be obtained from
a nonlinear price `τ`, defined on some set `D` of outputs, from which each type chooses his best
output, iff the menu `{(t(θ), q(θ))}` is incentive compatible (the revelation principle in this
setting). -/
theorem equation_6_4 {Θ : Set ℝ} {q t : Θ → ℝ} :
    (∃ (D : Set ℝ) (τ : ℝ → ℝ), (∀ θ, q θ ∈ D ∧ τ (q θ) = t θ) ∧
      ∀ θ : Θ, ∀ x ∈ D, τ (q θ) - θ * q θ ≥ τ x - θ * x) ↔
    ∀ θ θ' : Θ, t θ - θ * q θ ≥ t θ' - θ * q θ' := by
  constructor
  · rintro ⟨D, τ, h1, h2⟩ θ θ'
    have := h2 θ (q θ') (h1 θ').1
    rwa [(h1 θ).2, (h1 θ').2] at this
  · intro h
    have hw : ∀ θ θ', q θ = q θ' → t θ = t θ' := fun θ θ' e => by
      have h1 := h θ θ'
      have h2 := h θ' θ
      rw [e] at h1 h2
      linarith
    classical
    refine ⟨Set.range q, fun x => if hx : ∃ θ, q θ = x then t hx.choose else 0, fun θ => ?_, ?_⟩
    · have hx : ∃ θ', q θ' = q θ := ⟨θ, rfl⟩
      refine ⟨⟨θ, rfl⟩, ?_⟩
      simp only [hx, ↓reduceDIte]
      exact hw _ _ hx.choose_spec
    · rintro θ _ ⟨θ', rfl⟩
      have hx : ∀ θ, ∃ θ', q θ' = q θ := fun θ => ⟨θ, rfl⟩
      simp only [hx, ↓reduceDIte]
      rw [hw _ _ (hx θ).choose_spec, hw _ _ (hx θ').choose_spec]
      exact h θ θ'

/-- **p. 235** (Laffont-Martimort), from Section 2.12.1: with a risk-neutral agent and two types
there is an incentive compatible menu, signed ex ante, that has the first-best outputs, is optimal
for the principal, and gives him the whole first-best expected surplus. -/
theorem claim_6_exAnte_firstBest (M : BasicModel) :
    ∃ m : Menu ℝ, m.qe = M.qL ∧ m.qi = M.qH ∧ IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ∧
      M.payoff m = M.firstBestValue :=
  ⟨_, rfl, rfl, BasicModel.equation_2_61.1,
    BasicModel.claim_2_exAnte_optimal_iff.2 BasicModel.equation_2_61.1⟩

/-- **Footnote 2 and pp. 235-236** (Laffont-Martimort). The transfers offered when there is no ex
ante contract, `θ q*(θ)`, are not incentive compatible: the efficient type gets
`0 = θL qL - θL qL < θH qH - θL qH = Δθ qH`. So they are not those of any optimal ex ante menu. -/
theorem footnote_6_2 {M : BasicModel} (h : 0 < M.qH) :
    M.θL * M.qL - M.θL * M.qL = 0 ∧ 0 < M.θH * M.qH - M.θL * M.qH ∧
      M.θH * M.qH - M.θL * M.qH = M.Δθ * M.qH ∧
      ¬ IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff M.firstBestMenu := by
  have h1 := mul_pos M.Δθ_pos h
  have h2 : M.θH * M.qH - M.θL * M.qH = M.Δθ * M.qH := by unfold BasicModel.Δθ; ring
  refine ⟨sub_self _, h2 ▸ h1, h2, fun hb => ?_⟩
  have h3 := hb.1.2.1.1
  have h4 := (BasicModel.claim_2_firstBest_not_IC h).2.1
  linarith

/-! ### Selling the firm, with any number of types and any costs -/

/-- **Section 6.3** (Laffont-Martimort, p. 236), corrected. Finitely many types with probabilities
`p`, an arbitrary cost function `C(q, θ)`, and a surplus `S(q)` that does not depend on the type.
Let `qs θ` maximise `S(q) - C(q, θ)` over `q ≥ 0` and let `F` be the first-best expected surplus.
The nonlinear price `S(q) - F` makes every type choose `qs θ`, leaves no expected rent, gives the
principal `F` in every state, and `F` is the most he can get from any contract, incentive compatible
or not, that satisfies the ex ante participation constraint. -/
theorem claim_6_residual_claimant {Θ : Type*} [Fintype Θ] {p : Θ → ℝ} (hp : ∀ θ, 0 ≤ p θ)
    (hp1 : ∑ θ, p θ = 1) {S : ℝ → ℝ} {C : ℝ → Θ → ℝ} {qs : Θ → ℝ}
    (hq : ∀ θ, OutputMax (fun q => S q - C q θ) (qs θ)) :
    let F := ∑ θ, p θ * (S (qs θ) - C (qs θ) θ)
    (∀ θ x, 0 ≤ x → S (qs θ) - F - C (qs θ) θ ≥ S x - F - C x θ) ∧
      ∑ θ, p θ * (S (qs θ) - F - C (qs θ) θ) = 0 ∧
      (∀ θ, S (qs θ) - (S (qs θ) - F) = F) ∧
      ∀ q t : Θ → ℝ, (∀ θ, 0 ≤ q θ) → 0 ≤ ∑ θ, p θ * (t θ - C (q θ) θ) →
        ∑ θ, p θ * (S (q θ) - t θ) ≤ F := by
  intro F
  refine ⟨fun θ x hx => ?_, ?_, fun θ => by ring, fun q t h0 h1 => ?_⟩
  · have := (hq θ).2 x hx
    simp only at this
    linarith
  · have : ∀ θ, p θ * (S (qs θ) - F - C (qs θ) θ) =
        p θ * (S (qs θ) - C (qs θ) θ) - p θ * F := fun θ => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    exact sub_self F
  · calc ∑ θ, p θ * (S (q θ) - t θ)
        ≤ ∑ θ, p θ * (S (q θ) - t θ) + ∑ θ, p θ * (t θ - C (q θ) θ) := by linarith
      _ = ∑ θ, p θ * (S (q θ) - C (q θ) θ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun θ _ => by ring
      _ ≤ F := Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ((hq θ).2 _ (h0 θ)) (hp θ)

/-- **p. 236** (Laffont-Martimort), as printed: "this result generalizes to several types and more
general utility functions `U = t - C(q, θ)` for the agent only if the Spence-Mirrlees condition
`C_θq > 0` is satisfied." Counterexample: `S(q) = 2√q`, `C(q, θ) = (3 - θ) q`, types 1 and 2. Here
`C_θq = -1` everywhere, but a nonlinear price implements the first-best outputs with zero expected
rent. -/
theorem claim_6_spenceMirrlees_printed_false {ν : ℝ} :
    ∃ (S S' : ℝ → ℝ) (C Cq : ℝ → ℝ → ℝ) (q1 q2 : ℝ) (τ : ℝ → ℝ), SurplusFn S S' ∧
      (∀ q θ, HasDerivAt (fun x => C x θ) (Cq q θ) q) ∧ (∀ q θ, HasDerivAt (Cq q) (-1) θ) ∧
      OutputMax (fun q => S q - C q 1) q1 ∧ OutputMax (fun q => S q - C q 2) q2 ∧ q1 ≠ q2 ∧
      (∀ x, 0 ≤ x → τ q1 - C q1 1 ≥ τ x - C x 1) ∧ (∀ x, 0 ≤ x → τ q2 - C q2 2 ≥ τ x - C x 2) ∧
      ν * (τ q1 - C q1 1) + (1 - ν) * (τ q2 - C q2 2) = 0 := by
  have hS := sqrtSurplus.1
  have h1 : OutputMax (fun q => 2 * √q - (3 - 1) * q) (1 / 4) := by
    refine (hS.output_iff_foc (by norm_num)).2 ?_
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h2 : OutputMax (fun q => 2 * √q - (3 - 2) * q) 1 := by
    refine (hS.output_iff_foc (by norm_num)).2 ?_
    norm_num
  set F := ν * (2 * √(1 / 4) - (3 - 1) * (1 / 4)) + (1 - ν) * (2 * √1 - (3 - 2) * 1) with hF
  refine ⟨_, _, fun q θ => (3 - θ) * q, fun _ θ => 3 - θ, 1 / 4, 1, fun q => 2 * √q - F, hS,
    fun q θ => ?_, fun q θ => ?_, h1, h2, by norm_num, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · simpa using (hasDerivAt_id q).const_mul (3 - θ)
  · simpa using (hasDerivAt_id θ).const_sub 3
  · have := h1.2 x hx
    simp only at this ⊢
    linarith
  · have := h2.2 x hx
    simp only at this ⊢
    linarith
  · simp only
    rw [hF]
    ring

/-- **pp. 235-236** (Laffont-Martimort). With two types, costs `Ce`, `Ci`, and outputs `x` of the
first and `y` of the second type, transfers that make the pair incentive compatible exist iff
`Ci(y) - Ce(y) ≤ Ci(x) - Ce(x)`. The principal's objective plays no role. -/
theorem claim_6_implementable_two_types {Ce Ci : ℝ → ℝ} {x y : ℝ} :
    (∃ te ti, Menu.IncentiveCompatible Ce Ci ⟨te, x, ti, y⟩) ↔ Ci y - Ce y ≤ Ci x - Ce x := by
  constructor
  · rintro ⟨te, ti, h1, h2⟩
    simp only at h1 h2
    linarith
  · intro h
    exact ⟨Ce x + (Ci y - Ce y), Ci y, by simp only; linarith, by simp only; linarith⟩

/-- **p. 236** (Laffont-Martimort), from Section 2.11: when the principal's surplus depends on the
state and `S_qθ > 1` (non-responsiveness), no incentive compatible menu has the first-best outputs,
and with ex ante contracting each one gives the principal strictly less than the first-best expected
surplus. -/
theorem claim_6_nonresponsive {M : CommonModel} (hs : M.Steep) {qs qbs : ℝ}
    (h1 : OutputMax M.WL qs) (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) :
    (¬ ∃ te ti, Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q)
      ⟨te, qs, ti, qbs⟩) ∧
      ∀ m : Menu ℝ, m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q)
        (exAnte M.ν 0) → M.payoff m < M.ν * M.WL qs + (1 - M.ν) * M.WH qbs :=
  ⟨(CommonModel.claim_2_firstBest_reversed hs h1 h2 h0).2,
    fun _ hm => CommonModel.claim_2_exAnte_nonresponsive hs h1 h2 h0 hm⟩

/-- **pp. 236, 251** (Laffont-Martimort), from Section 2.12.2: with a risk-averse agent and valuable
trade in the inefficient state, every incentive compatible menu that the agent accepts ex ante gives
the principal strictly less than the first-best expected surplus. -/
theorem claim_6_riskAverse_inefficient {M : BasicModel} {u u' : ℝ → ℝ} (hu : UtilityFn u u')
    (hH : 0 < M.qH) {m : Menu ℝ} (hm : M.ExAnteFeasible (BasicModel.exAnteU M.ν u) m) :
    M.payoff m < M.firstBestValue := by
  obtain ⟨b, hb, -⟩ := BasicModel.proposition_2_4_existsUnique (M := M) hu
  refine (hb.2 m hm).trans_lt ?_
  obtain ⟨e1, -, e3, -, -, e6, -, e8, e9⟩ := BasicModel.proposition_2_4 hu hb hH
  have hj := (hu.jensen M.ν_pos M.ν_lt (b.te - M.θL * b.qe) (b.ti - M.θH * b.qi)).2
    (by linarith)
  rw [e6, ← hu.zero] at hj
  have h1 := hu.strictMono.lt_iff_lt.1 hj
  have h2 := M.qH_spec.2 b.qi hb.1.1.2
  simp only at h2
  have h3 := mul_le_mul_of_nonneg_left h2 M.one_sub_ν_pos.le
  rw [BasicModel.equation_2_19, e1, BasicModel.firstBestValue]
  rw [e1] at h1
  linarith

end Incentives.NonVerifiability
