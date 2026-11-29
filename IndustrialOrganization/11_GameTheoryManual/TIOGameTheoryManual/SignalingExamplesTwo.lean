/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.SignalingExamples
import Mathlib.Analysis.Real.Sqrt

/-!
# Example 2: limit pricing as sequential Cournot signalling (Gal-Or)

Tirole, §11.6.2.2, Example 2 (pp. 450-452), equations (11.18)-(11.23) and footnotes 36-37.

* **Model** (`galOr`): `Π^i = [t₁ − (q₁ + q₂)]q_i`, `t₁ ∈ {L, H}`; full information
  (`claim_11_6_t`); firm 2's reaction `R₂(q₁) = (E − q₁)/2` (`claim_11_6_u`,
  `claim_11_6_u_mono`); monotonicity (`claim_11_6_v`, `claim_11_6_v_pbe`); Spence-Mirrlees
  (`footnote_11_36`).
* **Separating PBE**: `H` plays `H/2` (`claim_11_6_w`, `footnote_11_37`); (11.18)
  (`eq_11_18`); (11.19) iff `L > H/3` (`claim_11_6_x`, `eq_11_19`); `q₁(L) ≤ s < L/2`
  (`claim_11_6_y`, `galS`, `galS_factor`); (11.20) (`eq_11_20`, `eq_11_20_max`); `q₁(L) ∈ [r, s]`
  (`claim_11_6_z`, `galR`) and conversely (`claim_11_6_aa`); elimination of weakly dominated
  strategies selects `s` with best responses (`claim_11_6_bb`) but has no bite read literally
  (`galOr_not_weakDom`, `claim_11_6_bb_literal`, `claim_11_6_bb_printed_false`).
* **Pooling PBE**: (11.21)-(11.22) (`eq_11_21_22`, `galOr_pool_payoff`), interval structure
  (`claim_11_6_cc`), the numerical interval for `H = 4`, `L = 3`, `α = 0.8`
  (`claim_11_6_cc_example`); (11.23) (`eq_11_23`, `galQ'`) and the intuitive criterion
  eliminates every pooling PBE (`claim_11_6_dd`, `galOr_failsIC_of_dev`).

Departures: quantities are real numbers with Tirole's formulas on all of `ℝ` (so
`max_x` is over `ℝ`); the necessity of (11.20)-(11.21) uses `H ≤ 2L` (the maximiser `L − H/2` is
then a nonnegative output, as in the numerical example); the elimination result needs
Definition 1 read with best responses.
-/

namespace TIO.GameTheoryManual

open MWG.AdverseSelection

/-! ### The model and full information -/

/-- **Example 2** (Tirole, §11.6.2.2, pp. 450-451; Gal-Or 1987). Firm 1 (who knows the demand
intercept `t₁ ∈ {L, H}`) chooses `a₁ = q₁`; firm 2 observes `q₁` and chooses `a₂ = q₂`;
`Π^i = [t₁ − (q₁ + q₂)]q_i`. Quantities are real numbers (the payoff formulas are used on all of
`ℝ`, as Tirole's `max_x`). -/
def galOr (L H : ℝ) : TSigGame Bool ℝ ℝ where
  pay1 q₁ q₂ t := (spTy L H t - (q₁ + q₂)) * q₁
  pay2 q₁ q₂ t := (spTy L H t - (q₁ + q₂)) * q₂

/-- Firm 2's reaction `R₂(q₁) = (E − q₁)/2` to the belief `η(q₁) = p̃₁(L | q₁)`, where
`E = ηL + (1 − η)H`. -/
noncomputable def galResp (L H : ℝ) (η : ℝ → ℝ) (q : ℝ) : ℝ :=
  (η q * L + (1 - η q) * H - q) / 2

/-- Firm 2's expected profit is `q₂(E − q₁ − q₂)`. -/
theorem galOr_expPay2 (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (q b : ℝ) :
    (galOr L H).expPay2 μ q b = (μ false * L + μ true * H - q - b) * b := by
  simp only [TSigGame.expPay2, galOr, Fintype.sum_bool, spTy, ite_true, Bool.false_eq_true,
    ite_false]
  linear_combination (-(q + b) * b) * hμ

/-- **Claim** (Tirole, p. 451). Firm 2 maximises `q₂({η(q₁)L + [1 − η(q₁)]H} − q₁ − q₂)`; its
unique optimal reaction is `R₂(q₁) = {η(q₁)L + [1 − η(q₁)]H − q₁}/2`, which grows with firm 2's
belief that demand is high (`1 − η`). -/
theorem claim_11_6_u (L H : ℝ) (μ : Bool → ℝ) (hμ : μ false + μ true = 1) (q b : ℝ) :
    b ∈ (galOr L H).BR μ q ↔ b = (μ false * L + μ true * H - q) / 2 := by
  simp only [TSigGame.BR, Set.mem_ofPred_eq, galOr_expPay2 L H μ hμ]
  set E := μ false * L + μ true * H
  constructor
  · intro h
    have := h ((E - q) / 2)
    nlinarith [sq_nonneg (b - (E - q) / 2)]
  · rintro rfl c
    nlinarith [sq_nonneg (c - (E - q) / 2)]

/-- **Claim** (Tirole, p. 451), monotonicity of the reaction: `R₂` decreases in `η`, i.e. it
increases with the belief `1 − η` that demand is high. -/
theorem claim_11_6_u_mono {L H : ℝ} (hLH : L < H) (q η η' : ℝ) (h : η < η') :
    galResp L H (fun _ => η') q < galResp L H (fun _ => η) q := by
  unfold galResp
  nlinarith

/-- **Claim** (Tirole, p. 451; full information). With `t₁` common knowledge, firm 2's unique
best reaction is `R₂(q₁) = (t₁ − q₁)/2`; firm 1's profit `[t₁ − q₁ − R₂(q₁)]q₁` is uniquely
maximised at `q₁ = t₁/2`; then `q₂ = t₁/4`, `Π¹ = t₁²/8`, `Π² = t₁²/16`. -/
theorem claim_11_6_t (t q₁ : ℝ) :
    (∀ q₂, (∀ x, (t - (q₁ + x)) * x ≤ (t - (q₁ + q₂)) * q₂) ↔ q₂ = (t - q₁) / 2) ∧
      (∀ x, (t - x - (t - x) / 2) * x ≤ (t - t / 2 - (t - t / 2) / 2) * (t / 2)) ∧
      (∀ x, (t - x - (t - x) / 2) * x = (t - t / 2 - (t - t / 2) / 2) * (t / 2) → x = t / 2) ∧
      (t - t / 2) / 2 = t / 4 ∧ (t - t / 2 - (t - t / 2) / 2) * (t / 2) = t ^ 2 / 8 ∧
      (t - (t / 2 + t / 4)) * (t / 4) = t ^ 2 / 16 := by
  refine ⟨fun q₂ => ?_, fun x => ?_, fun x hx => ?_, by ring, by ring, by ring⟩
  · constructor
    · intro h
      have := h ((t - q₁) / 2)
      nlinarith [sq_nonneg (q₂ - (t - q₁) / 2)]
    · rintro rfl x
      nlinarith [sq_nonneg (x - (t - q₁) / 2)]
  · nlinarith [sq_nonneg (x - t / 2)]
  · nlinarith [sq_nonneg (x - t / 2)]

/-! ### Perfect Bayesian equilibria -/

/-- Type `t₁`'s profit when firm 2 expects the intercept `E` and reacts `(E − q₁)/2`:
`q₁(2t₁ − E − q₁)/2`. -/
theorem galOr_pay_E (L H E q : ℝ) (t : Bool) :
    (galOr L H).pay1 q ((E - q) / 2) t = q * (2 * spTy L H t - E - q) / 2 := by
  simp only [galOr]
  ring

/-- A reaction in `BR(T₁, q₁)` is `(E − q₁)/2` for some `E ∈ [L, H]`. -/
theorem galOr_BRon_univ {L H : ℝ} (hLH : L < H) {K : Set Bool} {q b : ℝ}
    (hb : b ∈ (galOr L H).BRon K q) : ∃ E, L ≤ E ∧ E ≤ H ∧ b = (E - q) / 2 := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have hμ' : SignalingGame.IsBeliefOn Set.univ μ := ⟨hμ.1, hμ.2.1, fun _ _ => trivial⟩
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH hμ'
  exact ⟨_, hL, hH, (claim_11_6_u L H μ h1 q b).1 hbr⟩

/-- With beliefs concentrated on `L` (`I = T₁ − {H}`) firm 2 reacts `(L − q₁)/2`. -/
theorem galOr_BRon_L {L H : ℝ} {q b : ℝ} (hb : b ∈ (galOr L H).BRon {true}ᶜ q) :
    b = (L - q) / 2 := by
  obtain ⟨μ, hμ, hbr⟩ := hb
  have h0 : μ true = 0 :=
    le_antisymm (not_lt.1 fun hp => hμ.2.2 true hp rfl) (hμ.1 true)
  have h1 : μ false = 1 := by have := hμ.2.1; rw [Fintype.sum_bool] at this; linarith
  rw [(claim_11_6_u L H μ (by rw [h0, h1]; norm_num) q b).1 hbr, h0, h1]
  ring

/-- With beliefs concentrated on type `t₁ ∈ I`, `(t₁ − q₁)/2 ∈ BR(I, q₁)`. -/
theorem galOr_mem_BRon {L H : ℝ} {K : Set Bool} {t : Bool} (ht : t ∈ K) (q : ℝ) :
    (spTy L H t - q) / 2 ∈ (galOr L H).BRon K q := by
  refine ⟨_, spence_pointBelief K t ht, (claim_11_6_u L H _ (by cases t <;> simp) q _).2 ?_⟩
  cases t <;> simp [spTy]

/-- **Construction of a PBE** of Example 2 from beliefs `η(q₁) ∈ [0, 1]`, firm 2 reacting
`R₂(q₁) = {η(q₁)L + [1 − η(q₁)]H − q₁}/2`. -/
theorem galOr_isSigPBE_of {L H α : ℝ} {aS : Bool → ℝ} {η : ℝ → ℝ}
    (hη : ∀ q, 0 ≤ η q ∧ η q ≤ 1)
    (hP2 : ∀ t q, (galOr L H).pay1 q (galResp L H η q) t ≤
      (galOr L H).pay1 (aS t) (galResp L H η (aS t)) t)
    (hB : ∀ q, sigBayesAt (spPrior α) aS q (spBelief (η q))) :
    (galOr L H).IsSigPBE (spPrior α) aS (galResp L H η) (fun q => spBelief (η q)) := by
  refine ⟨fun q => ?_, hP2, fun q => spBelief_isBelief (hη q).1 (hη q).2, hB⟩
  rw [claim_11_6_u L H _ (by simp [spBelief]) q]
  simp [galResp, spBelief]

/-- Under the response `galResp`, type `t₁`'s profit is `q₁(2t₁ − E − q₁)/2`. -/
theorem galOr_pay_resp (L H : ℝ) (η : ℝ → ℝ) (q : ℝ) (t : Bool) :
    (galOr L H).pay1 q (galResp L H η q) t =
      q * (2 * spTy L H t - (η q * L + (1 - η q) * H) - q) / 2 := by
  rw [galResp, galOr_pay_E]

/-- In a PBE firm 2 reacts `(E − q₁)/2` to every `q₁`, `E` the posterior mean. -/
theorem galOr_pbe_resp {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (q : ℝ) :
    sS q = (μ q false * L + μ q true * H - q) / 2 ∧ L ≤ μ q false * L + μ q true * H ∧
      μ q false * L + μ q true * H ≤ H := by
  obtain ⟨h1, hL, hH⟩ := spence_mean_mem hLH (h.2.2.1 q)
  exact ⟨(claim_11_6_u L H _ h1 q _).1 (h.1 q), hL, hH⟩

/-- In a PBE, deviating to `x ≥ 0` gives type `t₁` at least `x(2t₁ − H − x)/2` (the most
pessimistic belief). -/
theorem galOr_pbe_dev {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) {x : ℝ} (hx : 0 ≤ x)
    (t : Bool) : x * (2 * spTy L H t - H - x) / 2 ≤ (galOr L H).eqPay aS sS t := by
  obtain ⟨hr, -, hH⟩ := galOr_pbe_resp hLH h x
  have := h.2.1 t x
  rw [hr, galOr_pay_E] at this
  refine le_trans ?_ this
  have : x * H ≥ x * (μ x false * L + μ x true * H) := mul_le_mul_of_nonneg_left hH hx
  nlinarith

/-- In a separating PBE (`0 < α < 1`) firm 2 learns the type: the equilibrium profits are
`q(L)(L − q(L))/2` and `q(H)(H − q(H))/2`. -/
theorem galOr_sep_eqPay {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    sS (aS false) = (L - aS false) / 2 ∧ sS (aS true) = (H - aS true) / 2 ∧
      (galOr L H).eqPay aS sS false = aS false * (L - aS false) / 2 ∧
      (galOr L H).eqPay aS sS true = aS true * (H - aS true) / 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := spence_pbe_sep_beliefs hα0 hα1 h hne
  have rL := (galOr_pbe_resp hLH h (aS false)).1
  have rH := (galOr_pbe_resp hLH h (aS true)).1
  rw [b1, b2] at rL
  rw [b3, b4] at rH
  have rL' : sS (aS false) = (L - aS false) / 2 := by rw [rL]; ring
  have rH' : sS (aS true) = (H - aS true) / 2 := by rw [rH]; ring
  refine ⟨rL', rH', ?_, ?_⟩
  · rw [TSigGame.eqPay, rL', galOr_pay_E]; simp only [spTy, Bool.false_eq_true, ite_false]; ring
  · rw [TSigGame.eqPay, rH', galOr_pay_E]; simp only [spTy, ite_true]; ring

/-- **Claim** (Tirole, p. 451), the monotonicity property: if `q₁` and `q₁'` are optimal for `L`
and `H` against firm 2's reaction `R₂`, adding the two incentive constraints gives
`(q₁' − q₁)(H − L) ≥ 0`, so `q₁' ≥ q₁`. -/
theorem claim_11_6_v {L H : ℝ} (hLH : L < H) (R₂ : ℝ → ℝ) {q q' : ℝ}
    (hL : q' * (L - q' - R₂ q') ≤ q * (L - q - R₂ q))
    (hH : q * (H - q - R₂ q) ≤ q' * (H - q' - R₂ q')) : q ≤ q' := by
  have : 0 ≤ (q' - q) * (H - L) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_right (sub_pos.2 hLH)).1 this]

/-- **Claim** (Tirole, p. 451), in every PBE: `a₁*(L) ≤ a₁*(H)`. -/
theorem claim_11_6_v_pbe {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) : aS false ≤ aS true := by
  refine claim_11_6_v hLH sS ?_ ?_
  · have := h.2.1 false (aS true)
    simp only [galOr, spTy, Bool.false_eq_true, ite_false] at this
    linarith
  · have := h.2.1 true (aS false)
    simp only [galOr, spTy, ite_true] at this
    linarith

/-- **Footnote 36** (Tirole, p. 451). The Spence-Mirrlees condition
`∂/∂t₁(∂Π¹/∂q₁) > 0`: here `∂Π¹/∂q₁ = t₁ − 2q₁ − q₂`, whose derivative in `t₁` is `1`; in
difference form, `Π¹(q₁', q₂', H) − Π¹(q₁, q₂, H) − [Π¹(q₁', q₂', L) − Π¹(q₁, q₂, L)] =
(q₁' − q₁)(H − L)`. -/
theorem footnote_11_36 (L H t q₁ q₂ q₁' q₂' : ℝ) :
    HasDerivAt (fun q => (t - (q + q₂)) * q) (t - 2 * q₁ - q₂) q₁ ∧
      HasDerivAt (fun s => s - 2 * q₁ - q₂) 1 t ∧
      (galOr L H).pay1 q₁' q₂' true - (galOr L H).pay1 q₁ q₂ true -
          ((galOr L H).pay1 q₁' q₂' false - (galOr L H).pay1 q₁ q₂ false) =
        (q₁' - q₁) * (H - L) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun q => t - (q + q₂)) (-1) q₁ := by
      simpa using ((hasDerivAt_id q₁).add_const q₂).const_sub t
    exact (h1.mul (hasDerivAt_id' q₁)).congr_deriv (by ring)
  · simpa using ((hasDerivAt_id t).sub_const (2 * q₁)).sub_const q₂
  · simp only [galOr, spTy, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- **Footnote 37** (Tirole, p. 451). If type `H` played `q₁` its profit (being recognised) would
be `q₁(H − q₁ − (H − q₁)/2) ≤ (H/2)(H − H/2 − (H − H/2)/2) ≤ (H/2)(H − H/2 − (t̃₁ − H/2)/2)`
whenever the posterior mean `t̃₁` after `H/2` does not exceed `H`. -/
theorem footnote_11_37 (H q₁ Et : ℝ) (hEt : Et ≤ H) (hH : 0 ≤ H) :
    q₁ * (H - q₁ - (H - q₁) / 2) ≤ H / 2 * (H - H / 2 - (H - H / 2) / 2) ∧
      H / 2 * (H - H / 2 - (H - H / 2) / 2) ≤ H / 2 * (H - H / 2 - (Et - H / 2) / 2) :=
  ⟨by nlinarith [sq_nonneg (q₁ - H / 2)], by nlinarith⟩

/-- **Claim** (Tirole, p. 451; footnote 37). In a separating PBE (`0 < α < 1`, `H > 0`) type `H`
plays its full-information quantity `H/2` (and so type `L` does not). -/
theorem claim_11_6_w {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS true = H / 2 ∧ aS false ≠ H / 2 := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, -, -, hU⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
  have hdev := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
  rw [hU] at hdev
  simp only [spTy, ite_true] at hdev
  have : aS true = H / 2 := by nlinarith [sq_nonneg (aS true - H / 2)]
  exact ⟨this, fun h' => hne (h'.trans this.symm)⟩

/-- **(11.18)** (Tirole, p. 451). In a separating PBE type `H` does not want to play type `L`'s
quantity: `H²/8 ≥ q₁(H − q₁ − (L − q₁)/2)`. -/
theorem eq_11_18 {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    aS false * (H - aS false - (L - aS false) / 2) ≤ H ^ 2 / 8 := by
  obtain ⟨rL, -, -, hU⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
  obtain ⟨hw, -⟩ := claim_11_6_w hL hLH hα0 hα1 h hne
  have := h.2.1 true (aS false)
  rw [rL] at this
  change _ ≤ (galOr L H).eqPay aS sS true at this
  rw [hU, hw] at this
  simp only [galOr, spTy, ite_true] at this
  nlinarith

/-- **(11.19)** and **Claim** (Tirole, pp. 451-452): "(11.19) is satisfied if `L` is sufficiently
close to `H`". Precisely, `H²/8 < (L/2)(H − 3L/4)` iff `L > H/3`, since the difference is
`(3L − H)(H − L)/8`. -/
theorem claim_11_6_x {L H : ℝ} (hLH : L < H) :
    H ^ 2 / 8 < L / 2 * (H - 3 * L / 4) ↔ H / 3 < L := by
  have : L / 2 * (H - 3 * L / 4) - H ^ 2 / 8 = (3 * L - H) * (H - L) / 8 := by ring
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith
  · intro h
    nlinarith

/-- **(11.19)** (Tirole, p. 451) holds for `H = 4`, `L = 3`: `2 < 21/8`. -/
theorem eq_11_19 : (4 : ℝ) ^ 2 / 8 < 3 / 2 * (4 - 3 * 3 / 4) := by norm_num

/-- **Definition** (Tirole, p. 452). The roots `s ≤ s'` of (11.18) with equality,
`q(H − q − (L − q)/2) = H²/8`: `s = [(2H − L) − √((H − L)(3H − L))]/2`. -/
noncomputable def galS (L H : ℝ) : ℝ := (2 * H - L - Real.sqrt ((H - L) * (3 * H - L))) / 2

/-- The larger root `s'` of (11.18). -/
noncomputable def galS' (L H : ℝ) : ℝ := (2 * H - L + Real.sqrt ((H - L) * (3 * H - L))) / 2

/-- **(11.18)** factorised: `H²/8 − q(H − q − (L − q)/2) = (q − s)(q − s')/2`. -/
theorem galS_factor {L H : ℝ} (hL : 0 < L) (hLH : L < H) (q : ℝ) :
    H ^ 2 / 8 - q * (H - q - (L - q) / 2) = (q - galS L H) * (q - galS' L H) / 2 := by
  have hD : 0 ≤ (H - L) * (3 * H - L) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hD
  unfold galS galS'
  linear_combination (1 / 8) * hs

/-- Properties of `s`: `0 < s`, `s ≤ s'`, `H/2 < s'` and `s + s' = 2H − L`. -/
theorem galS_props {L H : ℝ} (hL : 0 < L) (hLH : L < H) :
    0 < galS L H ∧ galS L H ≤ galS' L H ∧ H / 2 < galS' L H ∧
      galS L H + galS' L H = 2 * H - L := by
  have hD : 0 ≤ (H - L) * (3 * H - L) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hD
  have h0 := Real.sqrt_nonneg ((H - L) * (3 * H - L))
  unfold galS galS'
  refine ⟨?_, by linarith, by linarith, by ring⟩
  have : Real.sqrt ((H - L) * (3 * H - L)) < 2 * H - L := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- **Claim** (Tirole, p. 452). Under (11.19), monotonicity and (11.18) imply that type `L`'s
separating output does not exceed `s`, the smallest root of (11.18), and `s < L/2`; for
`H = 4`, `L = 3`, `s = 1`. -/
theorem claim_11_6_y {L H : ℝ} (hL : 0 < L) (hLH : L < H)
    (h19 : H ^ 2 / 8 < L / 2 * (H - 3 * L / 4)) :
    galS L H < L / 2 ∧ (∀ α (aS : Bool → ℝ) (sS : ℝ → ℝ) (μ : ℝ → Bool → ℝ), 0 < α → α < 1 →
      (galOr L H).IsSigPBE (spPrior α) aS sS μ → aS false ≠ aS true → aS false ≤ galS L H) ∧
      galS 3 4 = 1 := by
  obtain ⟨-, hss', hs'H, -⟩ := galS_props hL hLH
  have hf := galS_factor hL hLH (L / 2)
  refine ⟨?_, fun α aS sS μ hα0 hα1 h hne => ?_, ?_⟩
  · have hneg : (L / 2 - galS L H) * (L / 2 - galS' L H) < 0 := by nlinarith
    by_contra hge
    push Not at hge
    nlinarith
  · have h18 := eq_11_18 hL hLH hα0 hα1 h hne
    have hmono := claim_11_6_v_pbe hLH h
    rw [(claim_11_6_w hL hLH hα0 hα1 h hne).1] at hmono
    have hf' := galS_factor hL hLH (aS false)
    have hnn : 0 ≤ (aS false - galS L H) * (aS false - galS' L H) := by linarith
    by_contra hgt
    push Not at hgt
    nlinarith
  · unfold galS
    rw [show ((4 : ℝ) - 3) * (3 * 4 - 3) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **(11.20)**, right-hand side (Tirole, p. 452): `max_x x(L − x − (H − x)/2) = (2L − H)²/8`,
attained at `x = L − H/2`. -/
theorem eq_11_20_max (L H x : ℝ) :
    x * (L - x - (H - x) / 2) ≤ (2 * L - H) ^ 2 / 8 ∧
      (L - H / 2) * (L - (L - H / 2) - (H - (L - H / 2)) / 2) = (2 * L - H) ^ 2 / 8 :=
  ⟨by nlinarith [sq_nonneg (x - (L - H / 2))], by ring⟩

/-- **(11.20)** (Tirole, p. 452), a necessary condition: in a separating PBE (`0 < α < 1`,
`H ≤ 2L`) type `L` does not want to deviate to `x = L − H/2` even under the most pessimistic
belief: `q₁(L − q₁ − (L − q₁)/2) ≥ max_x x(L − x − (H − x)/2) = (2L − H)²/8`. -/
theorem eq_11_20 {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hLH : L < H) (hα0 : 0 < α) (hα1 : α < 1) (h2L : H ≤ 2 * L)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hne : aS false ≠ aS true) :
    (2 * L - H) ^ 2 / 8 ≤ aS false * (L - aS false - (L - aS false) / 2) := by
  obtain ⟨-, -, hU, -⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
  have := galOr_pbe_dev hLH h (x := L - H / 2) (by linarith) false
  rw [hU] at this
  simp only [spTy, Bool.false_eq_true, ite_false] at this
  nlinarith

/-- **Definition** (Tirole, p. 452). The roots `r ≤ r'` of (11.20) with equality,
`q(L − q)/2 = (2L − H)²/8`: `r = [L − √((H − L)(3L − H))]/2` (real when `3L ≥ H`). -/
noncomputable def galR (L H : ℝ) : ℝ := (L - Real.sqrt ((H - L) * (3 * L - H))) / 2

/-- The larger root `r'` of (11.20). -/
noncomputable def galR' (L H : ℝ) : ℝ := (L + Real.sqrt ((H - L) * (3 * L - H))) / 2

/-- **(11.20)** factorised (`H ≤ 3L`): `q(L − q)/2 − (2L − H)²/8 = −(q − r)(q − r')/2`; and
`0 ≤ r ≤ L/2 ≤ r'`. -/
theorem galR_factor {L H : ℝ} (hLH : L < H) (h3 : H ≤ 3 * L) (q : ℝ) :
    q * (L - q - (L - q) / 2) - (2 * L - H) ^ 2 / 8 = -((q - galR L H) * (q - galR' L H)) / 2 ∧
      0 ≤ galR L H ∧ galR L H ≤ L / 2 ∧ L / 2 ≤ galR' L H := by
  have hD : 0 ≤ (H - L) * (3 * L - H) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sq_sqrt hD
  have h0 := Real.sqrt_nonneg ((H - L) * (3 * L - H))
  unfold galR galR'
  refine ⟨by linear_combination (-1 / 8) * hs, ?_, by linarith, by linarith⟩
  have : Real.sqrt ((H - L) * (3 * L - H)) ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (2 * L - H)]
  linarith

/-- **Claim** (Tirole, p. 452): "(11.20) and our previous analysis imply that `q₁` must belong to
some interval `[r, s]`"; for `H = 4`, `L = 3`, `r = (3 − √5)/2 ∈ (0, 1)`. (Assumptions:
(11.19), i.e. `L > H/3`, and `H ≤ 2L`, which make `r` real and (11.20)'s maximiser
nonnegative.) -/
theorem claim_11_6_z {L H : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L) (h2L : H ≤ 2 * L) :
    (∀ α (aS : Bool → ℝ) (sS : ℝ → ℝ) (μ : ℝ → Bool → ℝ), 0 < α → α < 1 →
      (galOr L H).IsSigPBE (spPrior α) aS sS μ → aS false ≠ aS true →
        galR L H ≤ aS false ∧ aS false ≤ galS L H) ∧
      galR 3 4 = (3 - Real.sqrt 5) / 2 ∧ 0 < galR 3 4 ∧ galR 3 4 < 1 := by
  refine ⟨fun α aS sS μ hα0 hα1 h hne => ⟨?_, (claim_11_6_y hL hLH
    ((claim_11_6_x hLH).2 h19)).2.1 α aS sS μ hα0 hα1 h hne⟩, ?_, ?_, ?_⟩
  · have h20 := eq_11_20 hLH hα0 hα1 h2L h hne
    obtain ⟨hf, -, hrL, hLr'⟩ := galR_factor hLH (by linarith) (aS false)
    by_contra hlt
    push Not at hlt
    have : 0 < (aS false - galR L H) * (aS false - galR' L H) := by nlinarith
    linarith
  · unfold galR; norm_num
  · have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold galR
    norm_num
    linarith
  · have : 1 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold galR
    norm_num
    linarith

/-- The separating profile of Example 2: `L` plays `q`, `H` plays `H/2`. -/
noncomputable def galSep (H q : ℝ) (t : Bool) : ℝ := if t then H / 2 else q

/-- The separating beliefs (Tirole, p. 452): low demand after `q`, high demand after every
other quantity. -/
noncomputable def galSepη (q : ℝ) (x : ℝ) : ℝ := if x = q then 1 else 0

/-- **Claim** (Tirole, p. 452): "conversely, any `q₁` in `[r, s]` is type `L`'s output of a
separating PBE", with beliefs "demand is high" after `q₁' ∉ {q₁, H/2}`: a continuum of
separating PBE. -/
theorem claim_11_6_aa {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L)
    {q : ℝ} (hr : galR L H ≤ q) (hs : q ≤ galS L H) :
    (galOr L H).IsSigPBE (spPrior α) (galSep H q) (galResp L H (galSepη q))
      (fun x => spBelief (galSepη q x)) := by
  have hH : 0 < H := hL.trans hLH
  have hsL := (claim_11_6_y hL hLH ((claim_11_6_x hLH).2 h19)).1
  obtain ⟨-, hss', hs'H, -⟩ := galS_props hL hLH
  obtain ⟨hfr, -, hrL, hLr'⟩ := galR_factor hLH (by linarith) q
  have hqH : q ≠ H / 2 := by intro h; linarith
  have hne : galSep H q false ≠ galSep H q true := by simpa [galSep] using hqH
  have hη1 : galSepη q (galSep H q false) = 1 := by simp [galSepη, galSep]
  have hη0 : galSepη q (galSep H q true) = 0 := by simp [galSepη, galSep, Ne.symm hqH]
  refine galOr_isSigPBE_of (fun x => ⟨by unfold galSepη; split_ifs <;> norm_num,
    by unfold galSepη; split_ifs <;> norm_num⟩) (fun t x => ?_) (spence_bayes_sep hne hη1 hη0)
  rw [galOr_pay_resp, galOr_pay_resp]
  have hfs := galS_factor hL hLH q
  by_cases hx : x = q
  · subst hx
    cases t
    · exact le_rfl
    · simp only [galSepη, galSep, ite_true, Ne.symm hqH, ite_false, spTy]
      nlinarith
  · have hηx : galSepη q x = 0 := by simp [galSepη, hx]
    rw [hηx]
    cases t
    · simp only [galSepη, galSep, ite_true, Bool.false_eq_true, ite_false, spTy]
      nlinarith [sq_nonneg (x - (L - H / 2))]
    · have hηH : galSepη q (H / 2) = 0 := by simp [galSepη, Ne.symm hqH]
      simp only [galSep, ite_true, spTy, hηH]
      nlinarith [sq_nonneg (x - H / 2)]

/-! ### Elimination of weakly dominated strategies in Example 2 -/

/-- **Definition 1 with best responses** in Example 2: a quantity `0 ≤ x < s` is weakly
dominated for `H` by `H/2` (it gives `H` less than `H²/8` whatever firm 2 believes, while `H/2`
gives at least `H²/8`). -/
theorem galOr_domBR_H_of {L H : ℝ} (hL : 0 < L) (hLH : L < H) {x : ℝ} (hx0 : 0 ≤ x)
    (hxs : x < galS L H) : (galOr L H).WeakDomBR x true := by
  have hH : 0 < H := hL.trans hLH
  obtain ⟨-, hss', -, -⟩ := galS_props hL hLH
  have hf := galS_factor hL hLH x
  have hlow : ∀ b ∈ (galOr L H).BRon Set.univ x, (galOr L H).pay1 x b true < H ^ 2 / 8 := by
    intro b hb
    obtain ⟨E, hE1, -, rfl⟩ := galOr_BRon_univ hLH hb
    rw [galOr_pay_E]
    simp only [spTy, ite_true]
    have : x * E ≥ x * L := mul_le_mul_of_nonneg_left hE1 hx0
    nlinarith
  have hhigh : ∀ b' ∈ (galOr L H).BRon Set.univ (H / 2),
      H ^ 2 / 8 ≤ (galOr L H).pay1 (H / 2) b' true := by
    intro b' hb'
    obtain ⟨E, -, hE2, rfl⟩ := galOr_BRon_univ hLH hb'
    rw [galOr_pay_E]
    simp only [spTy, ite_true]
    nlinarith
  have hb := galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) x
  have hb' := galOr_mem_BRon (L := L) (H := H) (Set.mem_univ true) (H / 2)
  exact ⟨H / 2, fun b hb₁ b' hb₁' => (hlow b hb₁).le.trans (hhigh b' hb₁'), _, hb, _, hb',
    (hlow _ hb).trans_le (hhigh _ hb')⟩

/-- **Definition 1 with best responses** in Example 2: a quantity strictly between the roots
`r < x < r'` of (11.20) is not weakly dominated for `L` (believed to be `L` it gives more than
`(2L − H)²/8`, which bounds `L`'s profit from any action believed to be `H`). -/
theorem galOr_not_domBR_L {L H : ℝ} (hLH : L < H) (h3 : H ≤ 3 * L) {x : ℝ}
    (hr : galR L H < x) (hr' : x < galR' L H) : ¬ (galOr L H).WeakDomBR x false := by
  rintro ⟨x', h1, -⟩
  have hle := h1 _ (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) x) _
    (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ true) x')
  rw [galOr_pay_E, galOr_pay_E] at hle
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at hle
  obtain ⟨hf, -⟩ := galR_factor hLH h3 x
  have hmax := (eq_11_20_max L H x').1
  have : 0 < -((x - galR L H) * (x - galR' L H)) := by nlinarith
  nlinarith

/-- If `x` is weakly dominated for `H` (with best responses), then `H`'s profit from `x` when
believed to be `L` is at most `H²/8`. -/
theorem galOr_domBR_H_bound {L H : ℝ} {x : ℝ}
    (h : (galOr L H).WeakDomBR x true) : x * (2 * H - L - x) / 2 ≤ H ^ 2 / 8 := by
  obtain ⟨x', h1, -⟩ := h
  have hle := h1 _ (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) x) _
    (galOr_mem_BRon (L := L) (H := H) (Set.mem_univ true) x')
  rw [galOr_pay_E, galOr_pay_E] at hle
  simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at hle
  nlinarith [sq_nonneg (x' - H / 2)]

/-- `L`'s full-information profit `x(L − x)/2` is at most `s(L − s)/2` when `x ≤ s` or
`x ≥ s'` (since `s ≤ L/2` and `s + s' ≥ L`). -/
theorem galOr_L_le_s {L H : ℝ} (hL : 0 < L) (hLH : L < H) (hsL : galS L H < L / 2) {x : ℝ}
    (hx : x ≤ galS L H ∨ galS' L H ≤ x) :
    x * (L - x) / 2 ≤ galS L H * (L - galS L H) / 2 := by
  obtain ⟨-, -, -, hsum⟩ := galS_props hL hLH
  rcases hx with hx | hx
  · nlinarith
  · nlinarith

open Classical in
/-- The beliefs supporting the least-cost separating PBE of Example 2 against elimination of
weakly dominated strategies: `L` after `s`, `H` after `H/2`, `L` after an off-path quantity
dominated for `H` but not for `L`, and `H` otherwise. -/
noncomputable def galSurvη (L H : ℝ) (x : ℝ) : ℝ :=
  if x = galS L H then 1 else if x = H / 2 then 0 else
    if (galOr L H).WeakDomBR x true ∧ ¬ (galOr L H).WeakDomBR x false then 1 else 0

/-- **Claim** (Tirole, p. 452), with Definition 1 read with best responses: "the elimination of
weakly dominated strategies leaves us with a unique separating equilibrium: the least-cost
separating one at `s`" — among the separating outcomes `q₁ ∈ [r, s]`, exactly `q₁ = s` survives
(`q₁ < s` is dominated by `H/2` for type `H`, so firm 2 believes demand is low after `q₁` slightly
below `s`, and `L` gains by producing it). Assumptions: (11.19) (`L > H/3`) and
`0 < α < 1`. -/
theorem claim_11_6_bb {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L)
    (hα0 : 0 < α) (hα1 : α < 1) {q : ℝ} (hr : galR L H ≤ q)
    (hs : q ≤ galS L H) :
    (galOr L H).SurvivesDom (galOr L H).WeakDomBR (spPrior α) (galSep H q) ↔ q = galS L H := by
  have hH : 0 < H := hL.trans hLH
  have hsL := (claim_11_6_y hL hLH ((claim_11_6_x hLH).2 h19)).1
  obtain ⟨hs0, hss', hs'H, hsum⟩ := galS_props hL hLH
  obtain ⟨-, hr0, hrL, hLr'⟩ := galR_factor hLH (by linarith) q
  have hqH : q ≠ H / 2 := by intro h; linarith
  have hne : galSep H q false ≠ galSep H q true := by simpa [galSep] using hqH
  constructor
  · rintro ⟨sS, μ, h, hR⟩
    by_contra hqs
    have hlt : q < galS L H := lt_of_le_of_ne hs hqs
    set x := (q + galS L H) / 2 with hx
    have hxq : q < x := by rw [hx]; linarith
    have hxs : x < galS L H := by rw [hx]; linarith
    have hoff : ∀ t, galSep H q t ≠ x := fun t => by
      cases t
      · simp only [galSep, Bool.false_eq_true, ite_false]; exact hxq.ne
      · simp only [galSep, ite_true]; intro h'; linarith
    have hμ := hR x hoff ⟨false, galOr_not_domBR_L hLH (by linarith) (by linarith)
      (by linarith)⟩ true (galOr_domBR_H_of hL hLH (by linarith) hxs)
    obtain ⟨hresp, -, -⟩ := galOr_pbe_resp hLH h x
    have h1 : μ x false = 1 := by
      have := (h.2.2.1 x).2.1
      rw [Fintype.sum_bool, hμ] at this
      linarith
    rw [h1, hμ] at hresp
    obtain ⟨-, -, hUL, -⟩ := galOr_sep_eqPay hLH hα0 hα1 h hne
    have hdev := h.2.1 false x
    change _ ≤ (galOr L H).eqPay (galSep H q) sS false at hdev
    rw [hUL, hresp, show (1 * L + 0 * H - x) / 2 = (L - x) / 2 by ring, galOr_pay_E] at hdev
    simp only [galSep, spTy, Bool.false_eq_true, ite_false] at hdev
    nlinarith
  · rintro rfl
    classical
    have hηs : galSurvη L H (galS L H) = 1 := by simp [galSurvη]
    have hηH : galSurvη L H (H / 2) = 0 := by simp [galSurvη, Ne.symm hqH]
    have hη01 : ∀ x, 0 ≤ galSurvη L H x ∧ galSurvη L H x ≤ 1 := fun x => by
      unfold galSurvη; split_ifs <;> norm_num
    have hη0or1 : ∀ x, galSurvη L H x = 0 ∨ galSurvη L H x = 1 := fun x => by
      unfold galSurvη; split_ifs <;> simp
    obtain ⟨hfr, -, -, -⟩ := galR_factor hLH (by linarith) (galS L H)
    have hUL' : (2 * L - H) ^ 2 / 8 ≤ galS L H * (L - galS L H) / 2 := by
      have : 0 ≤ -((galS L H - galR L H) * (galS L H - galR' L H)) := by nlinarith
      nlinarith
    have hfs := galS_factor hL hLH (galS L H)
    have hpbe : (galOr L H).IsSigPBE (spPrior α) (galSep H (galS L H)) (galResp L H (galSurvη L H))
        (fun x => spBelief (galSurvη L H x)) := by
      refine galOr_isSigPBE_of hη01 (fun t x => ?_) (spence_bayes_sep hne
        (by simpa [galSep] using hηs) (by simpa [galSep] using hηH))
      rw [galOr_pay_resp, galOr_pay_resp]
      have hon : ∀ t', galSurvη L H (galSep H (galS L H) t') = if t' then 0 else 1 := fun t' => by
        cases t' <;> simp [galSep, hηs, hηH]
      rw [hon]
      by_cases hxs : x = galS L H
      · subst hxs
        rw [hηs]
        cases t
        · exact le_of_eq (by simp [galSep])
        · simp only [galSep, ite_true, spTy]
          nlinarith
      by_cases hxH : x = H / 2
      · subst hxH
        rw [hηH]
        cases t
        · simp only [galSep, Bool.false_eq_true, ite_false, spTy]
          nlinarith [(eq_11_20_max L H (H / 2)).1]
        · simp [galSep]
      rcases hη0or1 x with h0 | h1
      · rw [h0]
        cases t
        · simp only [galSep, Bool.false_eq_true, ite_false, spTy]
          nlinarith [(eq_11_20_max L H x).1]
        · simp only [galSep, ite_true, spTy]
          nlinarith [sq_nonneg (x - H / 2)]
      · rw [h1]
        have hD : (galOr L H).WeakDomBR x true ∧ ¬ (galOr L H).WeakDomBR x false := by
          by_contra hn
          simp [galSurvη, hxs, hxH, hn] at h1
        have hb := galOr_domBR_H_bound hD.1
        cases t
        · simp only [galSep, Bool.false_eq_true, ite_false, spTy]
          have hfx := galS_factor hL hLH x
          have hor : x ≤ galS L H ∨ galS' L H ≤ x := by
            by_contra hn
            push Not at hn
            nlinarith
          have := galOr_L_le_s hL hLH hsL hor
          nlinarith
        · simp only [galSep, ite_true, spTy]
          nlinarith
    refine ⟨_, _, hpbe, fun x hoff hnd t hDt => ?_⟩
    have hxs : x ≠ galS L H := fun h' => hoff false (by simp [galSep, h'])
    have hxH : x ≠ H / 2 := fun h' => hoff true (by simp [galSep, h'])
    by_cases hD : (galOr L H).WeakDomBR x true ∧ ¬ (galOr L H).WeakDomBR x false
    · have h1 : galSurvη L H x = 1 := by simp [galSurvη, hxs, hxH, hD]
      cases t
      · exact absurd hDt hD.2
      · simp [spBelief, h1]
    · have h0 : galSurvη L H x = 0 := by simp [galSurvη, hxs, hxH, hD]
      cases t
      · simp [spBelief, h0]
      · obtain ⟨t', ht'⟩ := hnd
        cases t'
        · exact absurd ⟨hDt, ht'⟩ hD
        · exact absurd hDt ht'

/-- **Definition 1 read literally** (all `q₂, q₂' ∈ ℝ`) has no bite in Example 2: no quantity is
weakly dominated, because firm 2's quantity can make any `q₁ ≠ 0` arbitrarily profitable or
unprofitable. -/
theorem galOr_not_weakDom (L H q : ℝ) (t : Bool) : ¬ (galOr L H).WeakDom q t := by
  rintro ⟨q', h1, b, b', h2⟩
  simp only [galOr] at h1 h2
  by_cases hq : q = 0
  · subst hq
    by_cases hq' : q' = 0
    · subst hq'
      simp at h2
    · have := h1 0 (spTy L H t - q' + 1 / q')
      field_simp at this
      nlinarith [this]
  · set P := (spTy L H t - (q' + 0)) * q'
    have := h1 (spTy L H t - q - (P + 1) / q) 0
    rw [show spTy L H t - (q + (spTy L H t - q - (P + 1) / q)) = (P + 1) / q by ring,
      div_mul_cancel₀ _ hq] at this
    linarith

/-- **Claim** (Tirole, p. 452), Definition 1 read literally: every separating outcome
`q₁ ∈ [r, s]` survives (`galOr_not_weakDom`). -/
theorem claim_11_6_bb_literal {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h19 : H / 3 < L)
    {q : ℝ} (hr : galR L H ≤ q) (hs : q ≤ galS L H) :
    (galOr L H).SurvivesDom (galOr L H).WeakDom (spPrior α) (galSep H q) :=
  ⟨_, _, claim_11_6_aa hL hLH h19 hr hs, fun x _ _ t hD => absurd hD (galOr_not_weakDom L H x t)⟩

/-- **Correction** (Tirole, p. 452): read literally, Definition 1 does not select the least-cost
separating equilibrium of Example 2: for `H = 4`, `L = 3` both `q₁ = r` and `q₁ = s = 1` survive,
and `r < s`. -/
theorem claim_11_6_bb_printed_false (α : ℝ) :
    galR 3 4 < galS 3 4 ∧
      (galOr 3 4).SurvivesDom (galOr 3 4).WeakDom (spPrior α) (galSep 4 (galR 3 4)) ∧
      (galOr 3 4).SurvivesDom (galOr 3 4).WeakDom (spPrior α) (galSep 4 (galS 3 4)) := by
  obtain ⟨-, -, -, hr1⟩ := claim_11_6_z (L := 3) (H := 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs1 := (claim_11_6_y (L := 3) (H := 4) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hrs : galR 3 4 < galS 3 4 := by rw [hs1]; exact hr1
  exact ⟨hrs, claim_11_6_bb_literal (by norm_num) (by norm_num) (by norm_num) le_rfl hrs.le,
    claim_11_6_bb_literal (by norm_num) (by norm_num) (by norm_num) hrs.le le_rfl⟩

/-! ### Pooling equilibria of Example 2 -/

/-- The pooling profile: both types produce `q`. -/
def galPool (q : ℝ) (_t : Bool) : ℝ := q

/-- The pooling beliefs (Tirole, p. 452): the prior after `q`, high demand after any `q₁' ≠ q`. -/
noncomputable def galPoolη (α q : ℝ) (x : ℝ) : ℝ := if x = q then α else 0

/-- **Claim** (Tirole, p. 452). Under pooling firm 2's posterior mean is `M = αL + (1 − α)H`,
and type `t₁`'s profit is `q₁(t₁ − q₁ − (M − q₁)/2) = q₁(t₁ − M/2 − q₁/2)`. -/
theorem galOr_pool_payoff (L H α q : ℝ) (t : Bool) :
    (galOr L H).pay1 q (galResp L H (galPoolη α q) q) t =
      q * (spTy L H t - q - (spMean L H α - q) / 2) ∧
      q * (spTy L H t - q - (spMean L H α - q) / 2) =
        q * (spTy L H t - spMean L H α / 2 - q / 2) := by
  refine ⟨?_, by ring⟩
  rw [galOr_pay_resp]
  simp only [galPoolη, ite_true, spMean]
  ring

/-- **(11.21)-(11.22)** (Tirole, p. 452): "`q₁` will indeed be a pooling equilibrium output if
and only if" `q₁(L − M/2 − q₁/2) ≥ max_x x(L − x − (H − x)/2) = (2L − H)²/8` and
`q₁(H − M/2 − q₁/2) ≥ max_x x(H − x − (H − x)/2) = H²/8` (with `H ≤ 2L`, so that the maximiser
`L − H/2` is a nonnegative output). -/
theorem eq_11_21_22 {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h2L : H ≤ 2 * L) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (q : ℝ) :
    (∃ sS μ, (galOr L H).IsSigPBE (spPrior α) (galPool q) sS μ) ↔
      (2 * L - H) ^ 2 / 8 ≤ q * (L - spMean L H α / 2 - q / 2) ∧
        H ^ 2 / 8 ≤ q * (H - spMean L H α / 2 - q / 2) := by
  have hH : 0 < H := hL.trans hLH
  constructor
  · rintro ⟨sS, μ, h⟩
    have h' : (galOr L H).IsSigPBE (spPrior α) (fun _ => q) sS μ := h
    obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
    have hr := (galOr_pbe_resp hLH h q).1
    rw [hb1, hb2] at hr
    have hU : ∀ t, (galOr L H).eqPay (galPool q) sS t =
        q * (spTy L H t - spMean L H α / 2 - q / 2) := fun t => by
      simp only [TSigGame.eqPay, galPool]
      rw [hr, galOr_pay_E]
      unfold spMean
      ring
    have dL := galOr_pbe_dev hLH h (x := L - H / 2) (by linarith) false
    have dH := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
    rw [hU] at dL dH
    simp only [spTy, Bool.false_eq_true, ite_false, ite_true] at dL dH
    constructor <;> nlinarith
  · rintro ⟨h21, h22⟩
    have hη01 : ∀ x, 0 ≤ galPoolη α q x ∧ galPoolη α q x ≤ 1 := fun x => by
      unfold galPoolη; split_ifs <;> constructor <;> linarith
    refine ⟨_, _, galOr_isSigPBE_of (η := galPoolη α q) hη01 (fun t x => ?_)
      (spence_bayes_pool (by simp [galPoolη]))⟩
    change _ ≤ (galOr L H).pay1 q (galResp L H (galPoolη α q) q) t
    rw [(galOr_pool_payoff L H α q t).1, (galOr_pool_payoff L H α q t).2]
    by_cases hx : x = q
    · subst hx
      rw [(galOr_pool_payoff L H α x t).1, (galOr_pool_payoff L H α x t).2]
    · have hη : galPoolη α q x = 0 := by simp [galPoolη, hx]
      rw [galOr_pay_resp, hη]
      cases t
      · simp only [spTy, Bool.false_eq_true, ite_false] at h21 ⊢
        nlinarith [sq_nonneg (x - (L - H / 2))]
      · simp only [spTy, ite_true] at h22 ⊢
        nlinarith [sq_nonneg (x - H / 2)]

/-- **Claim** (Tirole, p. 452): "(11.22) defines an interval of allowable `q₁` that includes
`H/2`" (when `M ≤ H`), and "(11.21) also defines an interval located to the right of `r`"
(for `H/3 < L`, `H ≤ 2L`, `M ≥ L`, (11.21) implies (11.20), so `r ≤ q₁`). -/
theorem claim_11_6_cc {L H α : ℝ} (hL : 0 < L) (hLH : L < H) (h2L : H ≤ 2 * L) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    Set.OrdConnected {q : ℝ | H ^ 2 / 8 ≤ q * (H - spMean L H α / 2 - q / 2)} ∧
      H ^ 2 / 8 ≤ H / 2 * (H - spMean L H α / 2 - H / 2 / 2) ∧
      Set.OrdConnected {q : ℝ | (2 * L - H) ^ 2 / 8 ≤ q * (L - spMean L H α / 2 - q / 2)} ∧
      ∀ q, (2 * L - H) ^ 2 / 8 ≤ q * (L - spMean L H α / 2 - q / 2) → galR L H ≤ q := by
  have hH : 0 < H := hL.trans hLH
  have hM1 : L ≤ spMean L H α := by unfold spMean; nlinarith
  have hM2 : spMean L H α ≤ H := by unfold spMean; nlinarith
  have conn : ∀ c d : ℝ, Set.OrdConnected {q : ℝ | d ≤ q * (c - q / 2)} := fun c d =>
    ⟨fun x hx y hy z hz => by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      obtain ⟨hxz, hzy⟩ := hz
      rcases eq_or_lt_of_le (hxz.trans hzy) with hxy | hxy
      · have h1 : z = x := le_antisymm (hxy ▸ hzy) hxz
        rw [h1]; exact hx
      · have key : (y - x) * (z * (c - z / 2) - d) = (y - z) * (x * (c - x / 2) - d) +
            (z - x) * (y * (c - y / 2) - d) + (y - x) * (z - x) * (y - z) / 2 := by ring
        have h2 : 0 ≤ (y - x) * (z * (c - z / 2) - d) := by
          rw [key]
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 hxy.le) (sub_nonneg.2 hxz))
            (sub_nonneg.2 hzy)
          nlinarith [mul_nonneg (sub_nonneg.2 hzy) (sub_nonneg.2 hx),
            mul_nonneg (sub_nonneg.2 hxz) (sub_nonneg.2 hy)]
        have := (mul_nonneg_iff_of_pos_left (sub_pos.2 hxy)).1 h2
        linarith⟩
  refine ⟨?_, by nlinarith, ?_, fun q hq => ?_⟩
  · convert conn (H - spMean L H α / 2) (H ^ 2 / 8) using 3
  · convert conn (L - spMean L H α / 2) ((2 * L - H) ^ 2 / 8) using 3
  · have hq0 : 0 ≤ q := by
      by_contra hneg
      push Not at hneg
      have : 0 < L - spMean L H α / 2 - q / 2 := by linarith
      nlinarith [sq_nonneg (2 * L - H)]
    obtain ⟨hf, -, hrL, hLr'⟩ := galR_factor hLH (by linarith) q
    have h20 : (2 * L - H) ^ 2 / 8 ≤ q * (L - q - (L - q) / 2) := by nlinarith
    by_contra hlt
    push Not at hlt
    have : 0 < (q - galR L H) * (q - galR' L H) := by nlinarith
    linarith

/-- **Claim** (Tirole, p. 452), numerical case `H = 4`, `L = 3`, `α = 0.8` (`M = 3.2`): the
pooling outputs form the interval `[2.4 − √1.76, 1.4 + √0.96] ≈ [1.07, 2.38]`, which contains
`H/2 = 2`. -/
theorem claim_11_6_cc_example :
    {q : ℝ | ∃ sS μ, (galOr 3 4).IsSigPBE (spPrior (4 / 5)) (galPool q) sS μ} =
      Set.Icc (12 / 5 - Real.sqrt (44 / 25)) (7 / 5 + Real.sqrt (24 / 25)) ∧
      (2 : ℝ) ∈ Set.Icc (12 / 5 - Real.sqrt (44 / 25)) (7 / 5 + Real.sqrt (24 / 25)) := by
  have hM : spMean (3 : ℝ) 4 (4 / 5) = 16 / 5 := by norm_num [spMean]
  have sqiff : ∀ c d q : ℝ, 0 ≤ d → ((q - c) ^ 2 ≤ d ↔ c - Real.sqrt d ≤ q ∧
      q ≤ c + Real.sqrt d) := by
    intro c d q hd
    constructor
    · intro h
      have := abs_le.1 (Real.abs_le_sqrt h)
      constructor <;> linarith [this.1, this.2]
    · rintro ⟨h1, h2⟩
      have habs : |q - c| ≤ Real.sqrt d := abs_le.2 ⟨by linarith, by linarith⟩
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt hd] at this
  set a := Real.sqrt (24 / 25) with ha
  set b := Real.sqrt (44 / 25) with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (by norm_num)
  have ha35 : 3 / 5 ≤ a := by rw [ha, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hba : b ≤ 1 + a := by
    rw [hb, Real.sqrt_le_left (by linarith)]
    nlinarith
  have hb25 : 2 / 5 ≤ b := by rw [hb, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  refine ⟨Set.ext fun q => ?_, ⟨by linarith, by linarith⟩⟩
  rw [Set.mem_ofPred_eq, eq_11_21_22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), hM, Set.mem_Icc]
  have e1 : (2 * 3 - 4 : ℝ) ^ 2 / 8 ≤ q * (3 - 16 / 5 / 2 - q / 2) ↔ (q - 7 / 5) ^ 2 ≤ 24 / 25 := by
    constructor <;> intro h <;> nlinarith
  have e2 : (4 : ℝ) ^ 2 / 8 ≤ q * (4 - 16 / 5 / 2 - q / 2) ↔ (q - 12 / 5) ^ 2 ≤ 44 / 25 := by
    constructor <;> intro h <;> nlinarith
  rw [e1, e2, sqiff _ _ _ (by norm_num), sqiff _ _ _ (by norm_num)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩

/-! ### The intuitive criterion in Example 2: (11.23) -/

/-- **The intuitive criterion in Example 2.** A PBE fails the (corrected) intuitive criterion if
some off-path `y ≥ 0` gives `H` less than its equilibrium profit even when believed to be `L`,
while `L`, believed to be `L`, gains: take `J = {H}`. -/
theorem galOr_failsIC_of_dev {L H : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ}
    (hLH : L < H) (y : ℝ) (hoff : ∀ t, aS t ≠ y) (hy0 : 0 ≤ y)
    (hHd : y * (2 * H - L - y) / 2 < (galOr L H).eqPay aS sS true)
    (hLd : (galOr L H).eqPay aS sS false < y * (L - y) / 2) :
    (galOr L H).FailsIC ((galOr L H).eqPay aS sS) aS := by
  have hlow : ∀ b ∈ (galOr L H).BRon Set.univ y,
      (galOr L H).pay1 y b true < (galOr L H).eqPay aS sS true := by
    intro b hb
    obtain ⟨E, hE1, -, rfl⟩ := galOr_BRon_univ hLH hb
    rw [galOr_pay_E]
    simp only [spTy, ite_true]
    have : y * E ≥ y * L := mul_le_mul_of_nonneg_left hE1 hy0
    nlinarith
  refine ⟨y, hoff, {true}, ⟨false, by simp⟩, fun t ht => ?_, fun b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    have hb := galOr_mem_BRon (L := L) (H := H) (Set.mem_univ false) y
    exact ⟨fun b hb' => (hlow b hb').le, _, hb, hlow _ hb⟩
  · rw [galOr_BRon_L hb]
    refine ⟨false, by simp, ?_⟩
    rw [galOr_pay_E]
    simp only [spTy, Bool.false_eq_true, ite_false]
    linarith

/-- The smallest root `q₁'` of (11.23): `q₁'(H − q₁' − (L − q₁')/2) = u`, i.e.
`q₁' = [(2H − L) − √((2H − L)² − 8u)]/2`. -/
noncomputable def galQ' (L H u : ℝ) : ℝ := (2 * H - L - Real.sqrt ((2 * H - L) ^ 2 - 8 * u)) / 2

/-- In a pooling PBE of Example 2 the pooled output is positive, firm 2 reacts `(M − q)/2`, and
the profits are `q(2t₁ − M − q)/2`. -/
theorem galOr_pool_facts {L H α : ℝ} {q : ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α)
    (h : (galOr L H).IsSigPBE (spPrior α) (galPool q) sS μ) :
    0 < q ∧ ∀ t, (galOr L H).eqPay (galPool q) sS t =
      q * (2 * spTy L H t - spMean L H α - q) / 2 := by
  have hH : 0 < H := hL.trans hLH
  have h' : (galOr L H).IsSigPBE (spPrior α) (fun _ => q) sS μ := h
  obtain ⟨hb1, hb2⟩ := spence_pbe_pool_beliefs h'
  have hr := (galOr_pbe_resp hLH h q).1
  rw [hb1, hb2] at hr
  have hU : ∀ t, (galOr L H).eqPay (galPool q) sS t =
      q * (2 * spTy L H t - spMean L H α - q) / 2 := fun t => by
    simp only [TSigGame.eqPay, galPool]
    rw [hr, galOr_pay_E]
    unfold spMean
    ring
  refine ⟨?_, hU⟩
  have dH := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
  rw [hU] at dH
  simp only [spTy, ite_true] at dH
  have hM2 : spMean L H α ≤ H := by unfold spMean; nlinarith
  by_contra hq
  push Not at hq
  have : 0 ≤ 2 * H - spMean L H α - q := by linarith
  nlinarith [mul_nonneg (neg_nonneg.2 hq) this, sq_nonneg H]

/-- **(11.23)** (Tirole, p. 452). For a pooling output `q₁` (`0 < α < 1`), the smallest root
`q₁' = galQ'` of `q₁'(H − q₁' − (L − q₁')/2) = q₁(H − q₁ − (M − q₁)/2)` exists and satisfies
`0 < q₁' < q₁` (the left side is `0` at `0` and exceeds the right side at `q₁` because `M > L`). -/
theorem eq_11_23 {L H α : ℝ} {q : ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) (galPool q) sS μ) :
    let u := q * (H - q - (spMean L H α - q) / 2)
    galQ' L H u * (H - galQ' L H u - (L - galQ' L H u) / 2) = u ∧ 0 < galQ' L H u ∧
      galQ' L H u < q ∧ galQ' L H u < (2 * H - L) / 2 ∧
      ∀ x, x * (H - x - (L - x) / 2) = u → galQ' L H u ≤ x := by
  intro u
  have hu' : u = q * (H - q - (spMean L H α - q) / 2) := rfl
  clear_value u
  have hH : 0 < H := hL.trans hLH
  obtain ⟨hq0, hU⟩ := galOr_pool_facts hL hLH hα0 h
  have hML : L < spMean L H α := by unfold spMean; nlinarith
  have hu : u = q * (2 * H - spMean L H α - q) / 2 := by rw [hu']; ring
  have hupos : 0 < u := by
    have := hU true
    have dH := galOr_pbe_dev hLH h (x := H / 2) (by linarith) true
    rw [this] at dH
    simp only [spTy, ite_true] at dH this
    rw [hu]
    nlinarith
  have hψq : u < q * (2 * H - L - q) / 2 := by rw [hu]; nlinarith
  have hΔ : 0 < (2 * H - L) ^ 2 - 8 * u := by nlinarith [sq_nonneg (q - (2 * H - L) / 2)]
  have hs := Real.sq_sqrt hΔ.le
  have hs0 := Real.sqrt_pos.2 hΔ
  have hsl : Real.sqrt ((2 * H - L) ^ 2 - 8 * u) < 2 * H - L := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have hroot : galQ' L H u * (H - galQ' L H u - (L - galQ' L H u) / 2) = u := by
    unfold galQ'
    linear_combination (-1 / 8) * hs
  have hfac : ∀ x, x * (H - x - (L - x) / 2) - u = -((x - galQ' L H u) *
      (x - (2 * H - L + Real.sqrt ((2 * H - L) ^ 2 - 8 * u)) / 2)) / 2 := fun x => by
    unfold galQ'
    linear_combination (-1 / 8) * hs
  have hpos : 0 < galQ' L H u := by unfold galQ'; linarith
  have hvert : galQ' L H u < (2 * H - L) / 2 := by unfold galQ'; linarith
  refine ⟨hroot, hpos, ?_, hvert, fun x hx => ?_⟩
  · by_contra hge
    push Not at hge
    have h1 : 0 ≤ galQ' L H u - q := by linarith
    have h2 : 0 < 2 * H - L - galQ' L H u - q := by linarith
    have h3 := mul_nonneg h1 h2.le
    have e1 : galQ' L H u * (2 * H - L - galQ' L H u) / 2 - q * (2 * H - L - q) / 2 =
        (galQ' L H u - q) * (2 * H - L - galQ' L H u - q) / 2 := by ring
    have e2 : galQ' L H u * (2 * H - L - galQ' L H u) / 2 =
        galQ' L H u * (H - galQ' L H u - (L - galQ' L H u) / 2) := by ring
    linarith
  · have := hfac x
    rw [hx, sub_self] at this
    by_contra hlt
    push Not at hlt
    have : x - (2 * H - L + Real.sqrt ((2 * H - L) ^ 2 - 8 * u)) / 2 < 0 := by
      unfold galQ' at hlt; linarith
    nlinarith

/-- **Claim** (Tirole, p. 452): "playing `q₁' − ε` is equilibrium dominated for type `H`, but not
for type `L`. So firm 2's posterior beliefs should put all the weight on type `L` following
output `q₁' − ε`. But, from (11.23), type `L` prefers playing `q₁' − ε` to playing `q₁`. Thus,
`q₁` is not a pooling output anymore": every pooling PBE of Example 2 (`0 < α < 1`) fails the
intuitive criterion. -/
theorem claim_11_6_dd {L H α : ℝ} {aS : Bool → ℝ} {sS : ℝ → ℝ} {μ : ℝ → Bool → ℝ}
    (hL : 0 < L) (hLH : L < H) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (h : (galOr L H).IsSigPBE (spPrior α) aS sS μ) (hpool : aS false = aS true) :
    (galOr L H).FailsIC ((galOr L H).eqPay aS sS) aS := by
  have hH : 0 < H := hL.trans hLH
  have haS : aS = galPool (aS true) := by
    funext t; cases t
    · exact hpool
    · rfl
  rw [haS] at h ⊢
  set q := aS true
  obtain ⟨hq0, hU⟩ := galOr_pool_facts hL hLH hα0 h
  obtain ⟨hroot, hpos, hlt, hvert, -⟩ := eq_11_23 hL hLH hα0 hα1 h
  set u := q * (H - q - (spMean L H α - q) / 2) with hu
  set q' := galQ' L H u with hq'
  set κ := (H - L) * (q - q') with hκ
  have hκ0 : 0 < κ := mul_pos (by linarith) (by linarith)
  set ε := min (q' / 2) (κ / (2 * H - L)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos hκ0 (by linarith))
  have hε1 : ε ≤ q' / 2 := min_le_left _ _
  have hε2 : ε * (2 * H - L) ≤ κ := by
    have := min_le_right (q' / 2) (κ / (2 * H - L))
    rw [← hε, le_div_iff₀ (by linarith)] at this
    exact this
  have hUH : (galOr L H).eqPay (galPool q) sS true = u := by
    rw [hU]; simp only [spTy, ite_true, hu]; ring
  have hUL : (galOr L H).eqPay (galPool q) sS false = u - (H - L) * q := by
    rw [hU]; simp only [spTy, Bool.false_eq_true, ite_false, hu]; ring
  set y := q' - ε with hy
  have hroot' : q' * (2 * H - L - q') / 2 = u := by
    have : q' * (2 * H - L - q') / 2 = q' * (H - q' - (L - q') / 2) := by ring
    linarith
  have hdiff : u - y * (2 * H - L - y) / 2 = ε * (2 * H - L - q' - y) / 2 := by
    rw [← hroot', hy]; ring
  refine galOr_failsIC_of_dev hLH y (fun t ht => ?_) (by linarith) ?_ ?_
  · simp only [galPool] at ht
    linarith
  · rw [hUH]
    have : 0 < ε * (2 * H - L - q' - y) := mul_pos hε0 (by linarith)
    linarith
  · rw [hUL]
    have h1 : y * (L - y) / 2 = y * (2 * H - L - y) / 2 - (H - L) * y := by ring
    have h2 : ε * (2 * H - L - q' - y) ≤ ε * (2 * H - L) := by
      apply mul_le_mul_of_nonneg_left _ hε0.le
      linarith
    have h3 : (H - L) * q - (H - L) * y = κ + (H - L) * ε := by rw [hκ, hy]; ring
    have h4 : 0 < (H - L) * ε := mul_pos (by linarith) hε0
    linarith

end TIO.GameTheoryManual
