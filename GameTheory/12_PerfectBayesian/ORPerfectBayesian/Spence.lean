/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.SignalingExamples
import MWGAdverseSelection.EducationIC

/-!
# Spence's model of education (Examples 237.2 and 246.1)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.1 (pp. 237-238: the
Spence motivation, claim 12.3.r, and Example 237.2) and §12.4 (p. 246: Example 246.1).

* **The receiver's best response** (`claim_12_3_r`, `claim_12_3_r_general`): the expected
  value of `−(w − θ₁)²` under a belief is maximised exactly at `w = E(θ₁)`.
* **The game.** `SpenceGame` (types `θᴸ < θᴴ` with probabilities `pᴸ, pᴴ`, `Valid`), the worker's
  payoff `w − e/θ` (`workerPay`), the employer's `−(w − θ)²` (`empPay`). Education is a
  continuum, so Definition 232.1 (stated for finite games) is specialised by hand:
  `IsSpencePBE eS wS μ` (pure strategies `eS`, `wS`, beliefs `μ(e)` = probability of `θᴴ`) is
  sequential rationality of both players, beliefs that are probabilities and Bayesian updating
  on the path; correct initial and action-determined beliefs hold by construction. The
  agreement with Definition 232.1 on finite discretisations is in `ORPerfectBayesian.SpenceSE`.
* **Bridge to MWG 13.C** (`isSpencePBE_iff`): a PBE is a wage schedule `w(e) = E_µ(θ₁)` and a
  reduced-form PBE (`IsPBERed`) of MWG's model `spenceMWG θᴸ θᴴ pᴸ` (Tirole 11's instance of
  MWG's `SigModel`: `c(e, θ) = e/θ`, `r = 0`, `λ = pᴴ`); also a PBE of MWG's two-firm game
  (`isSpencePBE_iff_mwg`).
* **Example 237.2.** Pooling (`example_237_2_pooling`: `e*` is a pooling level iff
  `e* ≤ θᴸpᴴ(θᴴ − θᴸ)`, through MWG's `pooling_interval` via Tirole's `claim_11_6_o_mwg`; the wage
  is `w*`; the book's supporting beliefs), separating (`example_237_2_separating`: `eᴸ = 0` and
  `eᴴ ∈ [θᴸ(θᴴ − θᴸ), θᴴ(θᴴ − θᴸ)]`, through `separating_interval` via `claim_11_6_m_mwg`; the
  book's inequalities; the book's beliefs; existence) and the classification
  `example_237_2_classify`.
* **Example 246.1.** `FailsIntuitive`: some education level `e` is worse for type `θᴸ` than
  her equilibrium payoff even at the wage `θᴴ`, and better for `θᴴ` at the wage `θᴴ` (the book's
  argument). (a) every pooling PBE fails it; (b) a separating PBE with
  `θᴴ − eᴴ/θᴸ < θᴸ` fails it; (c) every PBE that survives is separating with `eᴸ = 0`,
  `eᴴ = θᴸ(θᴴ − θᴸ)`, and the least-cost separating PBE of Example 237.2 survives. Bridge:
  `FailsIntuitive` is MWG's intuitive criterion (13.AA.4) (`failsIntuitive_iff_violatesIC`),
  so (c) also follows from MWG's `education_IC_unique`
  (`example_246_1_c_mwg`); MWG's reasonable-belief versions `refined_separating` and
  `pooling_eliminated` give `example_246_1_b_mwg` and `example_246_1_a_mwg`.

## Departures

* O&R leave `e ≥ 0` and `θᴸ > 0` implicit (needed for `w − e/θ`); `Valid` assumes them.
* Sequential rationality of the worker is checked against pure deviations: with a continuum of
  messages O&R's behavioral strategies are not defined (§6.2 lotteries are finite); against any
  finitely supported mixture the expected payoff is a convex combination of pure ones.
* Relation to Tirole 11 (`spence`, `claim_11_6_k`): Tirole's worker demands `(e, w)` and a passive
  firm accepts or rejects (accepts iff `w ≤ E(θ₁ | e, w)`, `claim_11_6_k_BR`); O&R's employer sets
  the wage with payoff `−(w − θ₁)²` (best reply `w = E(θ₁ | e)`, `claim_12_3_r`). The extensive
  forms differ but the reduced forms coincide: both are MWG's `IsPBERed` for `spenceMWG`, which is
  how the thresholds `spS = θᴸ(θᴴ − θᴸ)`, `spR = θᴴ(θᴴ − θᴸ)`, `spV` are shared.
-/

namespace OR.PerfectBayesian

open MWG.AdverseSelection TIO.GameTheoryManual

/-! ### Claim 12.3.r: the receiver's best response -/

/-- The variance decomposition `∑ µ(t)(w − x(t))² = (w − E x)² + ∑ µ(t)(E x − x(t))²` for a
probability `µ` on a finite set. -/
theorem spence_sum_sq {T : Type*} [Fintype T] (μ x : T → ℝ) (hμ : ∑ t, μ t = 1) (w : ℝ) :
    ∑ t, μ t * (w - x t) ^ 2 =
      (w - ∑ t, μ t * x t) ^ 2 + ∑ t, μ t * ((∑ s, μ s * x s) - x t) ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ t, μ t * x t := ⟨_, rfl⟩
  rw [← hE]
  have h0 : ∑ t, μ t * (E - x t) = 0 := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, hE, sub_self]
  have hterm : ∀ t, μ t * (w - x t) ^ 2 =
      μ t * (w - E) ^ 2 + μ t * (E - x t) ^ 2 + 2 * (w - E) * (μ t * (E - x t)) :=
    fun t => by ring
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hμ, ← Finset.mul_sum, h0]
  ring

/-- **Claim** (O&R, §12.3.1, pp. 237-238), general form. For a probability `µ` on finitely many
values `x(t)` of `θ₁`, the expected payoff `E_µ[−(w − θ₁)²]` of the employer is maximised exactly
at `w = E_µ(θ₁)`: `w₀` is a best response iff `w₀ = ∑ µ(t) x(t)`. -/
theorem claim_12_3_r_general {T : Type*} [Fintype T] (μ x : T → ℝ) (hμ : ∑ t, μ t = 1)
    (w₀ : ℝ) :
    (∀ w, ∑ t, μ t * (-(w - x t) ^ 2) ≤ ∑ t, μ t * (-(w₀ - x t) ^ 2)) ↔
      w₀ = ∑ t, μ t * x t := by
  have key : ∀ w, ∑ t, μ t * (-(w - x t) ^ 2) =
      -((w - ∑ t, μ t * x t) ^ 2 + ∑ t, μ t * ((∑ s, μ s * x s) - x t) ^ 2) := by
    intro w
    rw [← spence_sum_sq μ x hμ w, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  constructor
  · intro h
    have h1 := h (∑ t, μ t * x t)
    rw [key, key, sub_self] at h1
    have h2 : (w₀ - ∑ t, μ t * x t) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
  · rintro rfl w
    rw [key, key, sub_self]
    nlinarith [sq_nonneg (w - ∑ t, μ t * x t)]

/-! ### The game -/

/-- **Example 237.2** (O&R, pp. 237-238). The data of Spence's model of education: the worker's
talents `θᴸ` and `θᴴ` and their probabilities `pᴸ` and `pᴴ`. -/
structure SpenceGame where
  /-- The low talent `θᴸ`. -/
  θL : ℝ
  /-- The high talent `θᴴ`. -/
  θH : ℝ
  /-- The probability `pᴸ` of `θᴸ`. -/
  pL : ℝ
  /-- The probability `pᴴ` of `θᴴ`. -/
  pH : ℝ

namespace SpenceGame

/-- **Example 237.2** (O&R, pp. 237-238). The assumptions: `0 < θᴸ < θᴴ` (`θᴸ > 0` is implicit in
the payoff `w − e/θ`) and a prior with full support (Definition 231.1). -/
structure Valid (D : SpenceGame) : Prop where
  θL_pos : 0 < D.θL
  lt : D.θL < D.θH
  pL_pos : 0 < D.pL
  pH_pos : 0 < D.pH
  sum : D.pL + D.pH = 1

/-- The talent of type `b` (`true` = `θᴴ`). -/
def θ (D : SpenceGame) (b : Bool) : ℝ := if b then D.θH else D.θL

/-- The prior probability of type `b`. -/
def prior (D : SpenceGame) (b : Bool) : ℝ := if b then D.pH else D.pL

/-- **Example 237.2** (O&R, p. 238). The worker's payoff `w − e/θ` when she is of type `b`,
obtains education `e` and is paid `w`. -/
noncomputable def workerPay (D : SpenceGame) (b : Bool) (e w : ℝ) : ℝ := w - e / D.θ b

/-- **Example 237.2** (O&R, p. 238). The employer's payoff `−(w − θ₁)²`. -/
def empPay (D : SpenceGame) (b : Bool) (w : ℝ) : ℝ := -(w - D.θ b) ^ 2

/-- The employer's expected payoff from the wage `w` when she believes the worker is of type
`θᴴ` with probability `m`. -/
def expPay (D : SpenceGame) (m w : ℝ) : ℝ := m * D.empPay true w + (1 - m) * D.empPay false w

/-- The expected talent `E_m(θ₁) = mθᴴ + (1 − m)θᴸ` under the belief `m`. -/
def mean (D : SpenceGame) (m : ℝ) : ℝ := m * D.θH + (1 - m) * D.θL

/-- **Example 237.2** (O&R, p. 238). The pooling wage `w* = pᴴθᴴ + pᴸθᴸ`. -/
def wStar (D : SpenceGame) : ℝ := D.pH * D.θH + D.pL * D.θL

/-- The model as MWG's education signaling model (Section 13.C), in Tirole 11's instance
`spenceMWG`: `c(e, θ) = e/θ`, no home production (`r = 0`), `λ = 1 − pᴸ`. -/
noncomputable def toMWG (D : SpenceGame) : SigModel := spenceMWG D.θL D.θH D.pL

/-- An instance: `θᴸ = 1`, `θᴴ = 2`, `pᴸ = pᴴ = 1/2`. -/
noncomputable def ex : SpenceGame := ⟨1, 2, 1 / 2, 1 / 2⟩

theorem ex_valid : ex.Valid := ⟨by norm_num [ex], by norm_num [ex], by norm_num [ex],
  by norm_num [ex], by norm_num [ex]⟩

variable {D : SpenceGame}

theorem θ_true (D : SpenceGame) : D.θ true = D.θH := rfl
theorem θ_false (D : SpenceGame) : D.θ false = D.θL := rfl

theorem Valid.θH_pos (hD : D.Valid) : 0 < D.θH := hD.θL_pos.trans hD.lt

theorem Valid.θ_pos (hD : D.Valid) (b : Bool) : 0 < D.θ b := by
  cases b
  · exact hD.θL_pos
  · exact hD.θH_pos

theorem Valid.pL_lt (hD : D.Valid) : D.pL < 1 := by linarith [hD.pH_pos, hD.sum]

theorem Valid.toMWG_valid (hD : D.Valid) : D.toMWG.Valid :=
  spenceMWG_valid hD.θL_pos hD.lt hD.pL_pos hD.pL_lt

theorem toMWG_expProd (D : SpenceGame) (m : ℝ) : D.toMWG.expProd m = D.mean m := rfl
theorem toMWG_θL (D : SpenceGame) : D.toMWG.θL = D.θL := rfl
theorem toMWG_θH (D : SpenceGame) : D.toMWG.θH = D.θH := rfl
theorem toMWG_lam (D : SpenceGame) : D.toMWG.lam = 1 - D.pL := rfl
theorem toMWG_r (D : SpenceGame) : D.toMWG.r = 0 := rfl
theorem toMWG_c (D : SpenceGame) (e t : ℝ) : D.toMWG.c e t = e / t := rfl
theorem toMWG_θ (D : SpenceGame) (b : Bool) : D.toMWG.θ b = D.θ b := by
  cases b <;> rfl

/-- `θᴸ ≤ E_m(θ₁) ≤ θᴴ` for `m ∈ [0, 1]`. -/
theorem Valid.mean_mem (hD : D.Valid) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    D.θL ≤ D.mean m ∧ D.mean m ≤ D.θH := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  unfold mean
  constructor <;> nlinarith

theorem mean_one (D : SpenceGame) : D.mean 1 = D.θH := by simp [mean]
theorem mean_zero (D : SpenceGame) : D.mean 0 = D.θL := by simp [mean]

theorem Valid.mean_pH (hD : D.Valid) : D.mean D.pH = D.wStar := by
  unfold mean wStar
  rw [show 1 - D.pH = D.pL by linarith [hD.sum]]

/-- `θᴸ < w* < θᴴ`; precisely `θᴴ − w* = pᴸ(θᴴ − θᴸ)` and `w* − θᴸ = pᴴ(θᴴ − θᴸ)`. -/
theorem Valid.wStar_gaps (hD : D.Valid) :
    D.θH - D.wStar = D.pL * (D.θH - D.θL) ∧ D.wStar - D.θL = D.pH * (D.θH - D.θL) := by
  unfold wStar
  constructor
  · linear_combination (-D.θH) * hD.sum
  · linear_combination D.θL * hD.sum

/-- The employer's expected payoff is `−(w − E_m(θ₁))² − m(1 − m)(θᴴ − θᴸ)²`. -/
theorem expPay_eq (D : SpenceGame) (m w : ℝ) :
    D.expPay m w = -(w - D.mean m) ^ 2 - m * (1 - m) * (D.θH - D.θL) ^ 2 := by
  simp only [expPay, empPay, θ_true, θ_false, mean]
  ring

/-- **Claim** (O&R, §12.3.1, pp. 237-238). The employer's payoff `−(w − θ₁)²` "the expectation
of which is maximized when `w = E(θ₁)`": under the belief `m` (probability of `θᴴ`), `w₀` is a
best response iff `w₀ = E_m(θ₁)` (for every real `m`). -/
theorem bestResponse_iff (D : SpenceGame) (m w₀ : ℝ) :
    (∀ w, D.expPay m w ≤ D.expPay m w₀) ↔ w₀ = D.mean m := by
  constructor
  · intro h
    have h1 := h (D.mean m)
    rw [expPay_eq, expPay_eq, sub_self] at h1
    have h2 : (w₀ - D.mean m) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
  · rintro rfl w
    rw [expPay_eq, expPay_eq, sub_self]
    nlinarith [sq_nonneg (w - D.mean m)]

/-- **Claim** (O&R, §12.3.1, p. 237), the competing-employers story: the expected payoff of a
wage `w` is maximal at the mean, and `E_m(θ₁) = ∑ µ(θ) θ` in the general form. -/
theorem mean_eq_sum (D : SpenceGame) (m : ℝ) :
    D.mean m = ∑ b : Bool, (if b then m else 1 - m) * D.θ b := by
  simp [mean, θ_true, θ_false]

/-! ### Perfect Bayesian equilibrium of the Spence game -/

open Classical in
/-- **Example 237.2** with **Definition 232.1** (O&R, pp. 232-233, 237-238), specialised to
pure strategies of the Spence game. The worker's education `eS(θ)`, the employer's wage `wS(e)`
after education `e` and her belief `µ(e)` that the worker is of type `θᴴ` form a perfect Bayesian
equilibrium if
* educations are `≥ 0` and beliefs are probabilities;
* **sequential rationality**: each type's education is optimal against `wS`, and after every
  `e ≥ 0` the wage `wS(e)` maximises the employer's expected payoff under `µ(e)`;
* **Bayesian updating**: after an education chosen by some type,
  `µ(e)(pᴸ[eS(θᴸ) = e] + pᴴ[eS(θᴴ) = e]) = pᴴ[eS(θᴴ) = e]`.
Correct initial beliefs (`µ(∅)` = prior) and action-determined beliefs (the belief after
`(e, w)` is the belief after `e`) hold by construction of the representation. -/
structure IsSpencePBE (D : SpenceGame) (eS : Bool → ℝ) (wS : ℝ → ℝ) (μ : ℝ → ℝ) : Prop where
  educ_nonneg : ∀ b, 0 ≤ eS b
  belief : ∀ e, 0 ≤ μ e ∧ μ e ≤ 1
  sender : ∀ b e, 0 ≤ e → D.workerPay b e (wS e) ≤ D.workerPay b (eS b) (wS (eS b))
  receiver : ∀ e, 0 ≤ e → ∀ w, D.expPay (μ e) w ≤ D.expPay (μ e) (wS e)
  bayes : ∀ e, (∃ b, eS b = e) →
    μ e * ((if eS false = e then D.pL else 0) + (if eS true = e then D.pH else 0)) =
      if eS true = e then D.pH else 0

/-- MWG's reduced payoff `max(E_µ θ, 0) − e/θ` is `E_µ θ − e/θ`. -/
theorem Valid.redPay_eq (hD : D.Valid) {μ : ℝ → ℝ} {e : ℝ} (hμ : 0 ≤ μ e ∧ μ e ≤ 1)
    (b : Bool) : D.toMWG.redPay μ b e = D.mean (μ e) - e / D.θ b := by
  unfold SigModel.redPay
  rw [toMWG_expProd, toMWG_r, max_eq_left (hD.θL_pos.le.trans (hD.mean_mem hμ.1 hμ.2).1),
    toMWG_θ, toMWG_c]

open Classical in
/-- Bayesian updating in O&R's form is MWG's `BayesOnPath` (p. 452). -/
theorem Valid.bayes_iff (hD : D.Valid) {eS : Bool → ℝ} {μ : ℝ → ℝ} :
    (∀ e, (∃ b, eS b = e) →
      μ e * ((if eS false = e then D.pL else 0) + (if eS true = e then D.pH else 0)) =
        if eS true = e then D.pH else 0) ↔ D.toMWG.BayesOnPath eS μ := by
  have hL := hD.pL_pos
  have hH := hD.pH_pos
  have hs := hD.sum
  constructor
  · intro h
    refine ⟨fun hne => ⟨?_, ?_⟩, fun heq => ?_⟩
    · have h1 := h (eS true) ⟨true, rfl⟩
      simp only [hne, ↓reduceIte, zero_add] at h1
      have h2 : (μ (eS true) - 1) * D.pH = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · linarith
      · linarith
    · have h1 := h (eS false) ⟨false, rfl⟩
      simp only [Ne.symm hne, ↓reduceIte, add_zero] at h1
      rcases mul_eq_zero.mp h1 with h3 | h3
      · exact h3
      · linarith
    · have h1 := h (eS true) ⟨true, rfl⟩
      simp only [heq, ↓reduceIte, hs, mul_one] at h1
      rw [toMWG_lam, h1]
      linarith
  · rintro ⟨h1, h2⟩ e ⟨b, rfl⟩
    by_cases hne : eS false = eS true
    · have h3 : μ (eS true) = 1 - D.pL := h2 hne
      cases b
      · simp only [hne, ↓reduceIte, hs, mul_one, h3]
        linarith
      · simp only [hne, ↓reduceIte, hs, mul_one, h3]
        linarith
    · obtain ⟨hT, hF⟩ := h1 hne
      cases b
      · simp only [Ne.symm hne, ↓reduceIte, hF, zero_mul]
      · simp only [hne, ↓reduceIte, hT, one_mul, zero_add]

/-- **Bridge to MWG** (MWG, Section 13.C, pp. 452-453). `(eS, wS, µ)` is a PBE of the Spence game
iff the wage after every `e ≥ 0` is the expected talent `E_{µ(e)}(θ₁)` and `(eS, µ)` is a
reduced-form PBE (`IsPBERed`) of MWG's education model `spenceMWG θᴸ θᴴ pᴸ`. -/
theorem Valid.isSpencePBE_iff (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ} :
    D.IsSpencePBE eS wS μ ↔ (∀ e, 0 ≤ e → wS e = D.mean (μ e)) ∧ D.toMWG.IsPBERed eS μ := by
  constructor
  · intro h
    have hw : ∀ e, 0 ≤ e → wS e = D.mean (μ e) := fun e he =>
      (bestResponse_iff D _ _).mp (h.receiver e he)
    refine ⟨hw, h.educ_nonneg, h.belief, fun b e he => ?_, hD.bayes_iff.mp h.bayes⟩
    rw [hD.redPay_eq (h.belief e), hD.redPay_eq (h.belief _), ← hw e he,
      ← hw _ (h.educ_nonneg b)]
    exact h.sender b e he
  · rintro ⟨hw, h0, hμ, hopt, hB⟩
    refine ⟨h0, hμ, fun b e he => ?_, fun e he => ?_, hD.bayes_iff.mpr hB⟩
    · have h1 := hopt b e he
      rw [hD.redPay_eq (hμ e), hD.redPay_eq (hμ _), ← hw e he, ← hw _ (h0 b)] at h1
      exact h1
    · exact (bestResponse_iff D _ _).mpr (hw e he)

/-- Strategies `eS` and beliefs `µ` are part of a PBE of the Spence game iff they form a
reduced-form PBE of MWG's model (the wage is then `E_µ(θ₁)`). -/
theorem Valid.exists_isSpencePBE_iff (hD : D.Valid) (eS : Bool → ℝ) (μ : ℝ → ℝ) :
    (∃ wS, D.IsSpencePBE eS wS μ) ↔ D.toMWG.IsPBERed eS μ :=
  ⟨fun ⟨_, h⟩ => (hD.isSpencePBE_iff.mp h).2,
    fun h => ⟨fun e => D.mean (μ e), hD.isSpencePBE_iff.mpr ⟨fun _ _ => rfl, h⟩⟩⟩

/-- **Bridge to MWG** (MWG, Section 13.C, p. 452): the strategies and beliefs of a PBE of O&R's
one-employer game are those of a PBE of MWG's game with two Bertrand firms, and conversely. -/
theorem Valid.isSpencePBE_iff_mwg (hD : D.Valid) (eS : Bool → ℝ) (μ : ℝ → ℝ) :
    (∃ wS, D.IsSpencePBE eS wS μ) ↔ ∃ wO, D.toMWG.IsPBE eS μ wO :=
  (hD.exists_isSpencePBE_iff eS μ).trans (hD.toMWG_valid.exists_isPBE_iff eS μ).symm

end SpenceGame

open SpenceGame

variable {D : SpenceGame}

/-- **Claim** (O&R, §12.3.1, pp. 237-238). The employer's payoff `−(w − θ₁)²`, "the expectation
of which is maximized when `w = E(θ₁)`": under the belief `m` (probability of `θᴴ`), `w₀` is a
best response iff `w₀ = E_m(θ₁) = mθᴴ + (1 − m)θᴸ` (for every real `m`), the expectation of
`θ₁` (`mean_eq_sum`; `claim_12_3_r_general` for any finite type set). -/
theorem claim_12_3_r (D : SpenceGame) (m w₀ : ℝ) :
    (∀ w, D.expPay m w ≤ D.expPay m w₀) ↔ w₀ = D.mean m :=
  bestResponse_iff D m w₀

/-! ### Example 237.2: pooling equilibria -/

/-- **Example 237.2** (O&R, p. 238), pooling wage: in a pooling PBE (`eᴸ = eᴴ = e*`) the wage is
`w* = pᴴθᴴ + pᴸθᴸ`. -/
theorem example_237_2_pooling_wage (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hpool : eS false = eS true) :
    μ (eS true) = D.pH ∧ wS (eS true) = D.wStar := by
  have hB := (hD.bayes_iff.mp h.bayes).2 hpool
  rw [toMWG_lam, show 1 - D.pL = D.pH by linarith [hD.sum]] at hB
  refine ⟨hB, ?_⟩
  rw [(hD.isSpencePBE_iff.mp h).1 _ (h.educ_nonneg true), hB, hD.mean_pH]

/-- **Example 237.2** (O&R, p. 238), pooling equilibria: both types choosing `e* ≥ 0` is (the
education strategy of) a PBE iff `e* ≤ θᴸpᴴ(θᴴ − θᴸ)`. Through MWG's `pooling_interval` (via
Tirole's `claim_11_6_o_mwg`, `spV θᴸ θᴴ pᴸ = θᴸpᴴ(θᴴ − θᴸ)`). -/
theorem example_237_2_pooling (hD : D.Valid) {e : ℝ} (he : 0 ≤ e) :
    (∃ wS μ, D.IsSpencePBE (fun _ => e) wS μ) ↔ e ≤ D.θL * D.pH * (D.θH - D.θL) := by
  have hV : spV D.θL D.θH D.pL = D.θL * D.pH * (D.θH - D.θL) := by
    unfold spV spMean
    linear_combination (-(D.θL * (D.θH - D.θL))) * hD.sum
  rw [← hV, ← claim_11_6_o_mwg hD.θL_pos hD.lt hD.pL_pos hD.pL_lt he]
  constructor
  · rintro ⟨wS, μ, h⟩
    exact ⟨μ, (hD.exists_isSpencePBE_iff _ μ).mp ⟨wS, h⟩⟩
  · rintro ⟨μ, h⟩
    obtain ⟨wS, h'⟩ := (hD.exists_isSpencePBE_iff _ μ).mpr h
    exact ⟨wS, μ, h'⟩

/-- **Example 237.2** (O&R, p. 238), the book's derivation: the pooling condition
`θᴸ ≤ w* − e*/θᴸ` (type `θᴸ`'s most profitable deviation is `e = 0`) is equivalent to
`e* ≤ θᴸpᴴ(θᴴ − θᴸ)`. -/
theorem example_237_2_pooling_ineq (hD : D.Valid) (e : ℝ) :
    D.θL ≤ D.wStar - e / D.θL ↔ e ≤ D.θL * D.pH * (D.θH - D.θL) := by
  have hg := hD.wStar_gaps.2
  have h1 : D.θL ≤ D.wStar - e / D.θL ↔ e / D.θL ≤ D.wStar - D.θL := by
    constructor <;> intro h <;> linarith
  rw [h1, div_le_iff₀ hD.θL_pos, hg]
  constructor <;> intro h <;> linarith

/-- **Example 237.2** (O&R, p. 238), the supporting beliefs: if `0 ≤ e* ≤ θᴸpᴴ(θᴴ − θᴸ)`, then
both types choosing `e*`, the wage `w*` after `e*` and `w(e) = θᴸ` after every `e ≠ e*` (the
employer believes every deviation comes from type `θᴸ`) is a PBE. -/
theorem example_237_2_pooling_support (hD : D.Valid) {e : ℝ} (he : 0 ≤ e)
    (hb : e ≤ D.θL * D.pH * (D.θH - D.θL)) :
    D.IsSpencePBE (fun _ => e) (fun x => if x = e then D.wStar else D.θL)
      (fun x => if x = e then D.pH else 0) := by
  classical
  have hL := (example_237_2_pooling_ineq hD e).mpr hb
  have hθ := hD.θ_pos
  refine ⟨fun _ => he, fun x => ?_, fun b x hx => ?_, fun x _ => ?_, fun x ⟨_, hx⟩ => ?_⟩
  · split_ifs
    · exact ⟨hD.pH_pos.le, by linarith [hD.pL_pos, hD.sum]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · unfold workerPay
    by_cases hxe : x = e
    · rw [hxe]
    · simp only [hxe, ↓reduceIte]
      have h1 : 0 ≤ x / D.θ b := div_nonneg hx (hθ b).le
      have h2 : e / D.θ b ≤ e / D.θL := by
        cases b
        · exact le_rfl
        · exact div_le_div_of_nonneg_left he hD.θL_pos hD.lt.le
      linarith
  · refine (bestResponse_iff D _ _).mpr ?_
    by_cases hxe : x = e
    · simp only [hxe, ↓reduceIte, hD.mean_pH]
    · simp only [hxe, ↓reduceIte, mean_zero]
  · subst hx
    simp only [↓reduceIte, hD.sum, mul_one]

/-! ### Example 237.2: separating equilibria -/

/-- **Example 237.2** (O&R, p. 238), separating equilibria: in a PBE in which the types choose
different educations, `eᴸ = 0` (MWG's Lemma 13.C.2), the wages are `θᴸ` and `θᴴ` (Lemma 13.C.1),
and neither type wants to mimic the other: `θᴸ ≥ θᴴ − eᴴ/θᴸ` and `θᴴ − eᴴ/θᴴ ≥ θᴸ`. -/
theorem example_237_2_separating_facts (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ}
    {μ : ℝ → ℝ} (h : D.IsSpencePBE eS wS μ) (hsep : eS false ≠ eS true) :
    eS false = 0 ∧ wS (eS false) = D.θL ∧ wS (eS true) = D.θH ∧
      D.θH - eS true / D.θL ≤ D.θL ∧ D.θL ≤ D.θH - eS true / D.θH := by
  obtain ⟨hw, hred⟩ := hD.isSpencePBE_iff.mp h
  have h0 := SigModel.lemma_13_C_2 hD.toMWG_valid hred hsep
  obtain ⟨hT, hF⟩ := hred.2.2.2.1 hsep
  have hwL : wS (eS false) = D.θL := by rw [hw _ (h.educ_nonneg false), hF, mean_zero]
  have hwH : wS (eS true) = D.θH := by rw [hw _ (h.educ_nonneg true), hT, mean_one]
  have hsL := h.sender false (eS true) (h.educ_nonneg true)
  have hsH := h.sender true 0 le_rfl
  simp only [workerPay, hwL, hwH, θ_true, θ_false] at hsL hsH
  rw [h0, zero_div, sub_zero] at hsL
  rw [zero_div, sub_zero] at hsH
  have hw0 : D.θL ≤ wS 0 := by
    rw [hw 0 le_rfl]
    exact (hD.mean_mem (h.belief 0).1 (h.belief 0).2).1
  exact ⟨h0, hwL, hwH, hsL, by linarith⟩

/-- **Example 237.2** (O&R, p. 238): the two no-mimicking inequalities `θᴸ ≥ θᴴ − eᴴ/θᴸ` and
`θᴴ − eᴴ/θᴴ ≥ θᴸ` are equivalent to `θᴸ(θᴴ − θᴸ) ≤ eᴴ ≤ θᴴ(θᴴ − θᴸ)`. -/
theorem example_237_2_separating_ineqs (hD : D.Valid) (eH : ℝ) :
    (D.θH - eH / D.θL ≤ D.θL ∧ D.θL ≤ D.θH - eH / D.θH) ↔
      D.θL * (D.θH - D.θL) ≤ eH ∧ eH ≤ D.θH * (D.θH - D.θL) := by
  have h1 : D.θH - eH / D.θL ≤ D.θL ↔ D.θL * (D.θH - D.θL) ≤ eH := by
    have e1 : D.θH - eH / D.θL ≤ D.θL ↔ D.θH - D.θL ≤ eH / D.θL := by
      constructor <;> intro h <;> linarith
    rw [e1, le_div_iff₀ hD.θL_pos]
    constructor <;> intro h <;> linarith
  have h2 : D.θL ≤ D.θH - eH / D.θH ↔ eH ≤ D.θH * (D.θH - D.θL) := by
    have e1 : D.θL ≤ D.θH - eH / D.θH ↔ eH / D.θH ≤ D.θH - D.θL := by
      constructor <;> intro h <;> linarith
    rw [e1, div_le_iff₀ hD.θH_pos]
    constructor <;> intro h <;> linarith
  rw [h1, h2]

/-- **Example 237.2** (O&R, p. 238), separating equilibria: `eᴸ = 0`, `eᴴ ≥ 0` separate in some
PBE iff `θᴸ(θᴴ − θᴸ) ≤ eᴴ ≤ θᴴ(θᴴ − θᴸ)`. Through MWG's `separating_interval` (via Tirole's
`claim_11_6_m_mwg`). -/
theorem example_237_2_separating (hD : D.Valid) {eH : ℝ} (he : 0 ≤ eH) :
    ((∃ wS μ, D.IsSpencePBE (fun b => if b then eH else 0) wS μ) ∧ eH ≠ 0) ↔
      D.θL * (D.θH - D.θL) ≤ eH ∧ eH ≤ D.θH * (D.θH - D.θL) := by
  rw [show D.θL * (D.θH - D.θL) = spS D.θL D.θH from rfl,
    show D.θH * (D.θH - D.θL) = spR D.θL D.θH from rfl,
    ← claim_11_6_m_mwg hD.θL_pos hD.lt hD.pL_pos hD.pL_lt he]
  have hsep : SigModel.Separating (fun b : Bool => if b then eH else 0) ↔ eH ≠ 0 := by
    simp only [SigModel.Separating, Bool.false_eq_true, ↓reduceIte]
    exact ne_comm
  rw [hsep]
  constructor
  · rintro ⟨⟨wS, μ, h⟩, hne⟩
    exact ⟨μ, (hD.exists_isSpencePBE_iff _ μ).mp ⟨wS, h⟩, hne⟩
  · rintro ⟨μ, h, hne⟩
    obtain ⟨wS, h'⟩ := (hD.exists_isSpencePBE_iff _ μ).mpr h
    exact ⟨⟨wS, μ, h'⟩, hne⟩

/-- **Example 237.2** (O&R, p. 238), the supporting beliefs: for `eᴴ` in
`[θᴸ(θᴴ − θᴸ), θᴴ(θᴴ − θᴸ)]`, the messages `eᴸ = 0`, `eᴴ` with the wage `θᴴ` after `eᴴ` and `θᴸ`
after every other education ("any action other than `eᴴ` leads the employer to conclude that the
worker's type is `θᴸ`") form a PBE. -/
theorem example_237_2_separating_support (hD : D.Valid) {eH : ℝ}
    (h1 : D.θL * (D.θH - D.θL) ≤ eH) (h2 : eH ≤ D.θH * (D.θH - D.θL)) :
    D.IsSpencePBE (fun b => if b then eH else 0) (fun x => if x = eH then D.θH else D.θL)
      (fun x => if x = eH then 1 else 0) := by
  classical
  obtain ⟨hL, hH⟩ := (example_237_2_separating_ineqs hD eH).mpr ⟨h1, h2⟩
  have hpos : 0 < eH := lt_of_lt_of_le (mul_pos hD.θL_pos (by linarith [hD.lt])) h1
  have hne : (0 : ℝ) ≠ eH := hpos.ne
  have hθ := hD.θ_pos
  refine ⟨fun b => ?_, fun x => ?_, fun b x hx => ?_, fun x _ => ?_, fun x ⟨b, hx⟩ => ?_⟩
  · cases b
    · exact le_rfl
    · exact hpos.le
  · split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hx' : 0 ≤ x / D.θ b := div_nonneg hx (hθ b).le
    cases b
    · simp only [workerPay, Bool.false_eq_true, ↓reduceIte, hne, zero_div, sub_zero, θ_false]
      by_cases hxe : x = eH
      · simp only [hxe, ↓reduceIte]
        exact hL
      · simp only [hxe, ↓reduceIte]
        simp only [θ_false] at hx'
        linarith
    · simp only [workerPay, ↓reduceIte, θ_true]
      by_cases hxe : x = eH
      · simp only [hxe, ↓reduceIte, le_refl]
      · simp only [hxe, ↓reduceIte]
        simp only [θ_true] at hx'
        linarith
  · refine (bestResponse_iff D _ _).mpr ?_
    by_cases hxe : x = eH
    · simp only [hxe, ↓reduceIte, mean_one]
    · simp only [hxe, ↓reduceIte, mean_zero]
  · subst hx
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hne, Ne.symm hne, zero_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, hne, zero_add, one_mul]

/-- **Example 237.2** (O&R, p. 238): "a separating equilibrium thus always exists" (the interval
is nonempty since `θᴴ > θᴸ`). -/
theorem example_237_2_separating_exists (hD : D.Valid) :
    ∃ eH wS μ, eH ≠ 0 ∧ D.IsSpencePBE (fun b => if b then eH else 0) wS μ := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  refine ⟨D.θL * (D.θH - D.θL), _, _, (mul_pos hD.θL_pos hg).ne',
    example_237_2_separating_support hD le_rfl ?_⟩
  exact mul_le_mul_of_nonneg_right hD.lt.le hg.le

/-- **Example 237.2** (O&R, p. 238): "this game has two types of perfect Bayesian equilibrium":
in every pure PBE either both types choose the same `e* ≤ θᴸpᴴ(θᴴ − θᴸ)` and are paid `w*`, or
`eᴸ = 0`, `eᴴ ∈ [θᴸ(θᴴ − θᴸ), θᴴ(θᴴ − θᴸ)]` and the wages are `θᴸ` and `θᴴ`. -/
theorem example_237_2_classify (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) :
    (eS false = eS true ∧ eS true ≤ D.θL * D.pH * (D.θH - D.θL) ∧ wS (eS true) = D.wStar) ∨
      (eS false = 0 ∧ D.θL * (D.θH - D.θL) ≤ eS true ∧ eS true ≤ D.θH * (D.θH - D.θL) ∧
        wS (eS false) = D.θL ∧ wS (eS true) = D.θH) := by
  by_cases hpool : eS false = eS true
  · refine Or.inl ⟨hpool, ?_, (example_237_2_pooling_wage hD h hpool).2⟩
    have hfun : (fun _ : Bool => eS true) = eS := by
      funext b
      cases b
      · exact hpool.symm
      · rfl
    exact (example_237_2_pooling hD (h.educ_nonneg true)).mp ⟨wS, μ, hfun ▸ h⟩
  · obtain ⟨h0, hwL, hwH, hL, hH⟩ := example_237_2_separating_facts hD h hpool
    obtain ⟨h1, h2⟩ := (example_237_2_separating_ineqs hD _).mp ⟨hL, hH⟩
    exact Or.inr ⟨h0, h1, h2, hwL, hwH⟩

namespace SpenceGame

/-! ### Example 246.1: the refinement -/

/-- Type `b`'s equilibrium payoff `w(eS(b)) − eS(b)/θ_b`. -/
noncomputable def eqPayoff (D : SpenceGame) (eS : Bool → ℝ) (wS : ℝ → ℝ) (b : Bool) : ℝ :=
  D.workerPay b (eS b) (wS (eS b))

/-- **Example 246.1** (O&R, p. 246), the argument "like those in the previous example" (the
intuitive criterion of Cho and Kreps): an equilibrium is eliminated if some education `e ≥ 0`
leaves type `θᴸ` worse off than in the equilibrium even if she is paid `θᴴ`, while type `θᴴ` is
better off if paid `θᴴ` (the employer should then attribute `e` to `θᴴ` and pay `θᴴ`). -/
def FailsIntuitive (D : SpenceGame) (eS : Bool → ℝ) (wS : ℝ → ℝ) : Prop :=
  ∃ e, 0 ≤ e ∧ D.θH - e / D.θL < D.eqPayoff eS wS false ∧
    D.eqPayoff eS wS true < D.θH - e / D.θH

end SpenceGame

/-- **Example 246.1** (O&R, p. 246), (a), the deviation: for a pooling PBE at `e*` (wage `w*`),
`e` satisfies `w* − e*/θᴸ > θᴴ − e/θᴸ` and `w* − e*/θᴴ < θᴴ − e/θᴴ` iff
`e* + θᴸ(θᴴ − w*) < e < e* + θᴴ(θᴴ − w*)`; this interval is nonempty ("such a value of `e`
clearly exists") and lies above `e*`. -/
theorem example_246_1_a_interval (hD : D.Valid) (e0 e : ℝ) :
    (D.wStar - e0 / D.θL > D.θH - e / D.θL ∧ D.wStar - e0 / D.θH < D.θH - e / D.θH) ↔
      e0 + D.θL * (D.θH - D.wStar) < e ∧ e < e0 + D.θH * (D.θH - D.wStar) := by
  have hL : D.wStar - e0 / D.θL > D.θH - e / D.θL ↔ e0 + D.θL * (D.θH - D.wStar) < e := by
    have e1 : D.wStar - e0 / D.θL > D.θH - e / D.θL ↔ D.θH - D.wStar < (e - e0) / D.θL := by
      rw [sub_div]
      constructor <;> intro h <;> linarith
    rw [e1, lt_div_iff₀ hD.θL_pos]
    constructor <;> intro h <;> linarith
  have hH : D.wStar - e0 / D.θH < D.θH - e / D.θH ↔ e < e0 + D.θH * (D.θH - D.wStar) := by
    have e1 : D.wStar - e0 / D.θH < D.θH - e / D.θH ↔ (e - e0) / D.θH < D.θH - D.wStar := by
      rw [sub_div]
      constructor <;> intro h <;> linarith
    rw [e1, div_lt_iff₀ hD.θH_pos]
    constructor <;> intro h <;> linarith
  rw [hL, hH]

/-- **Example 246.1** (O&R, p. 246), (a): every pooling PBE (`eᴸ = eᴴ = e*`, wage `w*`) is
eliminated: there is `e > e*` with `w* − e*/θᴸ > θᴴ − e/θᴸ` and `w* − e*/θᴴ < θᴴ − e/θᴴ`, so the
equilibrium fails the test. -/
theorem example_246_1_a (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hpool : eS false = eS true) :
    (∃ e, eS true < e ∧ D.wStar - eS true / D.θL > D.θH - e / D.θL ∧
      D.wStar - eS true / D.θH < D.θH - e / D.θH) ∧ D.FailsIntuitive eS wS := by
  have hw := (example_237_2_pooling_wage hD h hpool).2
  have hgap : 0 < D.θH - D.wStar := by
    rw [hD.wStar_gaps.1]
    exact mul_pos hD.pL_pos (by linarith [hD.lt])
  set e := eS true + (D.θL + D.θH) / 2 * (D.θH - D.wStar) with he
  have hin : eS true + D.θL * (D.θH - D.wStar) < e ∧ e < eS true + D.θH * (D.θH - D.wStar) := by
    constructor <;> nlinarith [hD.lt]
  have hboth := (example_246_1_a_interval hD (eS true) e).mpr hin
  have hlt : eS true < e := by nlinarith [hD.θL_pos]
  refine ⟨⟨e, hlt, hboth⟩, e, (h.educ_nonneg true).trans hlt.le, ?_, ?_⟩
  · simp only [eqPayoff, workerPay, hpool, hw, θ_false]
    exact hboth.1
  · simp only [eqPayoff, workerPay, hw, θ_true]
    exact hboth.2

/-- **Example 246.1** (O&R, p. 246), (b): in a separating PBE `eᴸ = 0` and
`θᴴ − eᴴ/θᴸ ≤ θᴸ`; if the inequality is strict, type `θᴴ` can deviate to a slightly smaller
education that type `θᴸ` would not choose whatever the wage, so the equilibrium fails the test. -/
theorem example_246_1_b (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hsep : eS false ≠ eS true) :
    eS false = 0 ∧ D.θH - eS true / D.θL ≤ D.θL ∧
      (D.θH - eS true / D.θL < D.θL → D.FailsIntuitive eS wS) := by
  obtain ⟨h0, hwL, hwH, hL, -⟩ := example_237_2_separating_facts hD h hsep
  refine ⟨h0, hL, fun hlt => ?_⟩
  set et := D.θL * (D.θH - D.θL) with het
  have hgt : et < eS true := by
    have : D.θH - D.θL < eS true / D.θL := by linarith
    rw [lt_div_iff₀ hD.θL_pos] at this
    rw [het]
    linarith
  have het0 : 0 ≤ et := mul_nonneg hD.θL_pos.le (by linarith [hD.lt])
  refine ⟨(et + eS true) / 2, by linarith, ?_, ?_⟩
  · simp only [eqPayoff, workerPay, θ_false]
    rw [hwL, h0, zero_div, sub_zero]
    have : D.θH - D.θL < (et + eS true) / 2 / D.θL := by
      rw [lt_div_iff₀ hD.θL_pos, het]
      linarith
    linarith
  · simp only [eqPayoff, workerPay, hwH, θ_true]
    have : (et + eS true) / 2 / D.θH < eS true / D.θH :=
      div_lt_div_of_pos_right (by linarith) hD.θH_pos
    linarith

/-- **Example 246.1** (O&R, p. 246), (c): "in all sequential equilibria that survive this
argument" the types separate, `eᴸ = 0` and `θᴴ − eᴴ/θᴸ = θᴸ`, i.e. `eᴴ = θᴸ(θᴴ − θᴸ)`. -/
theorem example_246_1_c (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hn : ¬ D.FailsIntuitive eS wS) :
    eS false ≠ eS true ∧ eS false = 0 ∧ D.θH - eS true / D.θL = D.θL ∧
      eS true = D.θL * (D.θH - D.θL) := by
  have hsep : eS false ≠ eS true := fun hpool => hn (example_246_1_a hD h hpool).2
  obtain ⟨h0, hle, hstrict⟩ := example_246_1_b hD h hsep
  have heq : D.θH - eS true / D.θL = D.θL :=
    le_antisymm hle (not_lt.mp fun hlt => hn (hstrict hlt))
  refine ⟨hsep, h0, heq, ?_⟩
  have : eS true / D.θL = D.θH - D.θL := by linarith
  rw [div_eq_iff hD.θL_pos.ne'] at this
  rw [this]
  ring

/-- **Example 246.1** (O&R, p. 246), (c), existence: the least-cost separating PBE
(`eᴴ = θᴸ(θᴴ − θᴸ)`, with the beliefs of Example 237.2) survives the argument. -/
theorem example_246_1_c_exists (hD : D.Valid) :
    D.IsSpencePBE (fun b => if b then D.θL * (D.θH - D.θL) else 0)
        (fun x => if x = D.θL * (D.θH - D.θL) then D.θH else D.θL)
        (fun x => if x = D.θL * (D.θH - D.θL) then 1 else 0) ∧
      ¬ D.FailsIntuitive (fun b => if b then D.θL * (D.θH - D.θL) else 0)
        (fun x => if x = D.θL * (D.θH - D.θL) then D.θH else D.θL) := by
  classical
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  refine ⟨example_237_2_separating_support hD le_rfl
    (mul_le_mul_of_nonneg_right hD.lt.le hg.le), ?_⟩
  rintro ⟨e, he, hL, hH⟩
  simp only [eqPayoff, workerPay, Bool.false_eq_true, ↓reduceIte, θ_false, θ_true] at hL hH
  have hne : (0 : ℝ) ≠ D.θL * (D.θH - D.θL) := (mul_pos hD.θL_pos hg).ne
  simp only [hne, ↓reduceIte, zero_div, sub_zero] at hL
  have h1 : D.θH - D.θL < e / D.θL := by linarith
  rw [lt_div_iff₀ hD.θL_pos] at h1
  have h2 : e / D.θH < D.θL * (D.θH - D.θL) / D.θH := by linarith
  have h3 := (div_lt_div_iff_of_pos_right hD.θH_pos).mp h2
  linarith

/-! ### Example 246.1 through MWG's intuitive criterion -/

/-- Each type gets at least `θᴸ` in a PBE (education `0` earns at least `θᴸ`). -/
theorem eqPayoff_ge (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (b : Bool) : D.θL ≤ D.eqPayoff eS wS b := by
  have h1 := h.sender b 0 le_rfl
  have h2 := (bestResponse_iff D _ _).mp (h.receiver 0 le_rfl)
  have h3 := (hD.mean_mem (h.belief 0).1 (h.belief 0).2).1
  simp only [workerPay, zero_div, sub_zero] at h1
  unfold eqPayoff workerPay
  linarith

/-- MWG's equilibrium payoffs `eqPay` (Appendix A) are the worker's equilibrium payoffs. -/
theorem SpenceGame.Valid.eqPay_eq (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (b : Bool) : D.toMWG.eqPay eS μ b = D.eqPayoff eS wS b := by
  unfold SigModel.eqPay eqPayoff workerPay
  rw [hD.redPay_eq (h.belief _), (hD.isSpencePBE_iff.mp h).1 _ (h.educ_nonneg b)]

/-- **Example 246.1** (O&R, p. 246), bridge to MWG (Appendix A, (13.AA.4), p. 471): for a PBE,
the book's test fails iff MWG's intuitive criterion is violated in the education game. -/
theorem failsIntuitive_iff_violatesIC (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ}
    {μ : ℝ → ℝ} (h : D.IsSpencePBE eS wS μ) :
    D.FailsIntuitive eS wS ↔ D.toMWG.ViolatesICEd (D.toMWG.eqPay eS μ) := by
  have hM := hD.toMWG_valid
  have hpay : D.toMWG.eqPay eS μ = D.eqPayoff eS wS := funext fun b => hD.eqPay_eq h b
  rw [hpay]
  have hmax : ∀ m ∈ Set.Icc (0 : ℝ) 1, max (D.toMWG.expProd m) D.toMWG.r ≤ D.θH :=
    fun m hm => by
      rw [toMWG_expProd, toMWG_r]
      exact max_le (hD.mean_mem hm.1 hm.2).2 hD.θH_pos.le
  constructor
  · rintro ⟨e, he, hL, hH⟩
    refine SigModel.violates_of_high hM he (fun m hm => ?_) ?_
    · rw [toMWG_θ, toMWG_c, θ_false]
      linarith [hmax m hm]
    · rw [toMWG_c, toMWG_θH]
      exact hH
  · rintro ⟨b, e, he, hv⟩
    have hge := eqPayoff_ge hD h
    by_cases hF : false ∈ D.toMWG.icSetEd (D.eqPayoff eS wS) e
    · have h1 := hv 0 ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 (lt_irrefl _), fun _ => hF⟩
      rw [toMWG_expProd, toMWG_r, mean_zero, max_eq_left hD.θL_pos.le, toMWG_θ, toMWG_c] at h1
      have := div_nonneg he (hD.θ_pos b).le
      linarith [hge b]
    · have hne : (D.toMWG.notEqDomEd (D.eqPayoff eS wS) e).Nonempty := by
        by_contra hne
        apply hF
        simp only [SigModel.icSetEd, hne, ↓reduceIte, Set.mem_univ]
      have hset : D.toMWG.icSetEd (D.eqPayoff eS wS) e =
          D.toMWG.notEqDomEd (D.eqPayoff eS wS) e := by
        simp only [SigModel.icSetEd, hne, ↓reduceIte]
      rw [hset] at hF
      have hdom : D.toMWG.EqDomEd (D.eqPayoff eS wS) e false := by
        by_contra hd
        exact hF hd
      have hT : true ∈ D.toMWG.icSetEd (D.eqPayoff eS wS) e := by
        obtain ⟨b', hb'⟩ := hne
        cases b'
        · exact absurd hb' (hset ▸ hF)
        · rw [hset]
          exact hb'
      have h1 := hv 1 ⟨⟨zero_le_one, le_rfl⟩, fun _ => hT, fun h0 => absurd h0 (lt_irrefl _)⟩
      have hdom1 := hdom 1 ⟨zero_le_one, le_rfl⟩
      rw [toMWG_expProd, toMWG_r, mean_one, max_eq_left hD.θH_pos.le, toMWG_θ,
        toMWG_c] at h1 hdom1
      rw [θ_false] at hdom1
      cases b
      · rw [θ_false] at h1
        linarith
      · exact ⟨e, he, hdom1, h1⟩

/-- **Example 246.1** (O&R, p. 246), (c) obtained through MWG: every PBE that survives the test
is the least-cost separating equilibrium (MWG's `education_IC_unique`, p. 471, with
`c(e, θ) = e/θ`, `r = 0`, `ẽ = θᴸ(θᴴ − θᴸ)`). -/
theorem example_246_1_c_mwg (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hn : ¬ D.FailsIntuitive eS wS) :
    eS false ≠ eS true ∧ eS false = 0 ∧ eS true = D.θL * (D.θH - D.θL) := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  have hunb : ∀ K, ∃ e, 0 ≤ e ∧ K ≤ D.toMWG.c e D.toMWG.θL := fun K =>
    ⟨|K| * D.θL, mul_nonneg (abs_nonneg K) hD.θL_pos.le, by
      rw [toMWG_c, toMWG_θL, mul_div_assoc, div_self hD.θL_pos.ne', mul_one]
      exact le_abs_self K⟩
  have hcet : D.toMWG.c (D.θL * (D.θH - D.θL)) D.toMWG.θL = D.toMWG.θH - D.toMWG.θL := by
    rw [toMWG_c, toMWG_θL, toMWG_θH, mul_div_cancel_left₀ _ hD.θL_pos.ne']
  exact SigModel.education_IC_unique hD.toMWG_valid rfl hunb
    (mul_nonneg hD.θL_pos.le hg.le) hcet (hD.isSpencePBE_iff.mp h).2
    (fun hv => hn ((failsIntuitive_iff_violatesIC hD h).mpr hv))

/-- **Example 246.1** (O&R, p. 246), (b) under MWG's reasonable beliefs (p. 458,
`refined_separating`, via Tirole's `claim_11_6_n_mwg`): in a separating PBE in which every
education above `θᴸ(θᴴ − θᴸ)` is attributed to `θᴴ`, `eᴴ = θᴸ(θᴴ − θᴸ)`. -/
theorem example_246_1_b_mwg (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hsep : eS false ≠ eS true)
    (hμ : ∀ x, D.θL * (D.θH - D.θL) < x → μ x = 1) : eS true = D.θL * (D.θH - D.θL) :=
  claim_11_6_n_mwg hD.θL_pos hD.lt hD.pL_pos hD.pL_lt (hD.isSpencePBE_iff.mp h).2 hsep hμ

/-- **Example 246.1** (O&R, p. 246), (a) under MWG's reasonable beliefs (p. 458,
`pooling_eliminated`): in a pooling PBE in which every education above `θᴸ(θᴴ − θᴸ)` is
attributed to `θᴴ`, type `θᴴ` gets at least `θᴴ − θᴸ(θᴴ − θᴸ)/θᴴ`. (Unlike O&R's test, which is
relative to the equilibrium payoffs, this belief restriction eliminates pooling only when
`w* − e*/θᴴ` is below that bound.) -/
theorem example_246_1_a_mwg (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) (hpool : eS false = eS true)
    (hμ : ∀ x, D.θL * (D.θH - D.θL) < x → μ x = 1) :
    D.θH - D.θL * (D.θH - D.θL) / D.θH ≤ D.eqPayoff eS wS true := by
  have hg : 0 < D.θH - D.θL := by linarith [hD.lt]
  have hfun : (fun _ : Bool => eS true) = eS := by
    funext b
    cases b
    · exact hpool.symm
    · rfl
  have hred := (hD.isSpencePBE_iff.mp h).2
  rw [← hfun] at hred
  have := SigModel.pooling_eliminated hD.toMWG_valid (mul_nonneg hD.θL_pos.le hg.le) hred hμ
  rw [toMWG_c, toMWG_θH, hD.redPay_eq (h.belief _), ← (hD.isSpencePBE_iff.mp h).1 _
    (h.educ_nonneg true)] at this
  exact this

end OR.PerfectBayesian
