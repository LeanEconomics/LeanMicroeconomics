/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bilateral monopoly pricing and the ex post volume of trade

Tirole, *The Theory of the Firm*, §1.3, pp. 22-24, with footnotes 25 and 26.

A supplier with cost `c` and a buyer with value `v` may trade one unit at date 2.

* `claim_1_3_a`: under symmetric information bargaining is efficient (a price in `(c, v)` is a
  Pareto improvement when `v > c`; trade hurts one party when `v < c`).
* `eq_1`: the first-order condition (1) of the supplier's take-it-or-leave-it offer when the
  buyer's value has distribution `F` with density `f` on `[v̲, v̄]`.
* `claim_1_3_b`: at a solution of (1) the price exceeds cost and efficient trades are lost with
  positive probability ("the volume of trade is suboptimal").
* `hazard_hasDerivAt`, `footnote_25`, `footnote_25_counterexample`: footnote 25 as printed
  ("the local second-order condition is satisfied if and only if the hazard rate is increasing")
  is false; the true statement is that, given (1), the local second-order condition holds iff
  `h'(p) ≥ -h(p)²`, so an increasing hazard rate is sufficient but not necessary.
* `footnote_26_efficient`, `footnote_26_inefficient`: when it is common knowledge that there are
  gains from trade (`v̲ > c`), the supplier's optimal offer may or may not be efficient.
* `claim_1_3_c`: giving the price decision to the informed buyer (`c` known) yields efficient
  trade; the buyer offers `p = c`. This is also the fixed-price contract of p. 24.
* `claim_1_3_d`, `claim_1_3_e`: the rigid norm (trade at a fixed price whatever `v` and `c`) is
  efficient iff the parties are ex ante certain that there are gains from trade, and it can then
  be strictly superior to giving one party the right to choose the price.
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- **Claim** (Tirole, §1.3, p. 22). Bargaining under symmetric information is efficient: if
`v > c`, every price in `(c, v)` leaves both parties a strictly positive surplus, so both prefer
it to no trade; if `v < c`, any trade at any price gives one party a negative surplus. -/
theorem claim_1_3_a {v c : ℝ} :
    (c < v → ∀ p, c < p → p < v → 0 < v - p ∧ 0 < p - c) ∧
      (v < c → ∀ p, v - p < 0 ∨ p - c < 0) := by
  refine ⟨fun _ p h1 h2 => ⟨by linarith, by linarith⟩, fun h p => ?_⟩
  rcases lt_or_ge (v - p) 0 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- The supplier's expected profit `(p - c)[1 - F(p)]` from a take-it-or-leave-it offer `p` when
the buyer accepts iff `v ≥ p` (Tirole, p. 22). It is monopoly profit for demand
`D(p) = 1 - F(p)` (p. 23). -/
def tiolProfit (F : ℝ → ℝ) (c p : ℝ) : ℝ := (p - c) * (1 - F p)

/-- **Equation (1)** (Tirole, §1.3, p. 22). If `F` has density `f` on `(v̲, v̄)` and the offer
`p ∈ (v̲, v̄)` maximizes the supplier's expected profit over `[v̲, v̄]`, then
`1 - F(p) - (p - c) f(p) = 0`. -/
theorem eq_1 {F f : ℝ → ℝ} {vl vh c p : ℝ}
    (hF : ∀ x ∈ Set.Ioo vl vh, HasDerivAt F (f x) x) (hp : p ∈ Set.Ioo vl vh)
    (hmax : ∀ p' ∈ Set.Icc vl vh, tiolProfit F c p' ≤ tiolProfit F c p) :
    1 - F p - (p - c) * f p = 0 := by
  have hd : HasDerivAt (tiolProfit F c) (1 * (1 - F p) + (p - c) * (0 - f p)) p :=
    ((hasDerivAt_id p).sub_const c).mul ((hasDerivAt_const p 1).sub (hF p hp))
  have hloc : IsLocalMax (tiolProfit F c) p :=
    Filter.eventually_of_mem (Icc_mem_nhds hp.1 hp.2) hmax
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **Claim** (Tirole, §1.3, p. 23). Let `v̲ < c`. At a price `p` satisfying (1) with `F(p) < 1`
and `f(p) > 0`, the price exceeds cost, `p > c`; if moreover `F` is strictly increasing on
`[v̲, v̄]` and `p ≤ v̄`, the efficient trades with `c ≤ v < p` are lost with positive probability
`F(p) - F(c) > 0`. -/
theorem claim_1_3_b {F f : ℝ → ℝ} {vl vh c p : ℝ} (hfoc : 1 - F p - (p - c) * f p = 0)
    (hF1 : F p < 1) (hf : 0 < f p) (hvc : vl < c) (hpv : p ≤ vh)
    (hmono : StrictMonoOn F (Set.Icc vl vh)) : c < p ∧ 0 < F p - F c := by
  have hpc : c < p := by
    by_contra h
    replace h := not_lt.mp h
    have : (p - c) * f p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hf.le
    linarith
  refine ⟨hpc, sub_pos.2 (hmono ⟨hvc.le, (hpc.le.trans hpv)⟩ ⟨hvc.le.trans hpc.le, hpv⟩ hpc)⟩

/-- The derivative of the hazard rate `h = f/(1 - F)`:
`h' = (f'(1 - F) + f²)/(1 - F)²` (Tirole, footnote 25, p. 22). -/
theorem hazard_hasDerivAt {F f : ℝ → ℝ} {p df : ℝ} (hF : HasDerivAt F (f p) p)
    (hf : HasDerivAt f df p) (h1 : F p ≠ 1) :
    HasDerivAt (fun x => f x / (1 - F x)) ((df * (1 - F p) + f p ^ 2) / (1 - F p) ^ 2) p := by
  have hden : (1 - F p) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hd : HasDerivAt (fun x => 1 - F x) (0 - f p) p := (hasDerivAt_const p (1 : ℝ)).sub hF
  have := hf.div hd hden
  convert this using 1
  ring

/-- **Footnote 25** (Tirole, p. 22), corrected. Suppose (1) holds at `p`, with `F(p) < 1`,
`f(p) > 0` and `f'(p) = df`. The local second-order condition `-2f(p) - (p - c)f'(p) ≤ 0` holds
if and only if the hazard rate `h = f/(1 - F)` satisfies `h'(p) ≥ -h(p)²`. In particular a
nondecreasing hazard rate (`h'(p) ≥ 0`) gives the strict second-order condition. -/
theorem footnote_25 {Fp fp df c p : ℝ} (hfoc : 1 - Fp - (p - c) * fp = 0) (hF1 : Fp < 1)
    (hf : 0 < fp) :
    (-2 * fp - (p - c) * df ≤ 0 ↔
        -(fp / (1 - Fp)) ^ 2 ≤ (df * (1 - Fp) + fp ^ 2) / (1 - Fp) ^ 2) ∧
      (0 ≤ (df * (1 - Fp) + fp ^ 2) / (1 - Fp) ^ 2 → -2 * fp - (p - c) * df < 0) := by
  have hS : 0 < 1 - Fp := by linarith
  have hpc : p - c = (1 - Fp) / fp := by field_simp; linarith
  rw [hpc]
  have hS2 : 0 < (1 - Fp) ^ 2 := by positivity
  constructor
  · rw [neg_le, ← neg_div, div_pow, div_le_div_iff_of_pos_right hS2]
    constructor
    · intro h
      have : -2 * fp * fp - (1 - Fp) * df ≤ 0 := by
        have := mul_le_mul_of_nonneg_right h hf.le
        rw [show (-2 * fp - (1 - Fp) / fp * df) * fp = -2 * fp * fp - (1 - Fp) * df by
          field_simp] at this
        linarith
      nlinarith
    · intro h
      have h' : -2 * fp * fp - (1 - Fp) * df ≤ 0 := by nlinarith
      have : (-2 * fp - (1 - Fp) / fp * df) * fp ≤ 0 := by
        rw [show (-2 * fp - (1 - Fp) / fp * df) * fp = -2 * fp * fp - (1 - Fp) * df by
          field_simp]
        exact h'
      exact nonpos_of_mul_nonpos_left this hf
  · intro h
    have h1 : 0 ≤ df * (1 - Fp) + fp ^ 2 := by
      have := mul_le_mul_of_nonneg_right h hS2.le
      rwa [div_mul_cancel₀ _ hS2.ne', zero_mul] at this
    have : (-2 * fp - (1 - Fp) / fp * df) * fp < 0 := by
      rw [show (-2 * fp - (1 - Fp) / fp * df) * fp = -2 * fp * fp - (1 - Fp) * df by
        field_simp]
      nlinarith
    exact neg_of_mul_neg_left this hf.le

/-- The distribution function on `[0, 3]` of the counterexample to footnote 25:
`F(x) = 1 - (16/(1 + x)² - 1)/15`. -/
noncomputable def fn25F (x : ℝ) : ℝ := 1 - (16 * ((1 + x) ^ 2)⁻¹ - 1) / 15

/-- Its density `f(x) = 32/(15(1 + x)³)`. -/
noncomputable def fn25f (x : ℝ) : ℝ := 32 / 15 * ((1 + x) ^ 3)⁻¹

/-- `F' = f` on `x > -1`. -/
theorem fn25F_hasDerivAt {x : ℝ} (hx : -1 < x) : HasDerivAt fn25F (fn25f x) x := by
  have h0 : (1 + x) ≠ 0 := by linarith
  have hpow : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + x) ^ 1 * 1) x :=
    ((hasDerivAt_id x).const_add 1).pow 2
  have hinv := hpow.inv (pow_ne_zero 2 h0)
  have := ((hinv.const_mul 16).sub_const 1).div_const 15
  have := (hasDerivAt_const x (1 : ℝ)).sub this
  unfold fn25F fn25f
  convert this using 1
  field_simp
  ring

/-- `f' = -32/(5(1 + x)⁴)` on `x > -1`. -/
theorem fn25f_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt fn25f (-32 / 5 * ((1 + x) ^ 4)⁻¹) x := by
  have h0 : (1 + x) ≠ 0 := by linarith
  have hpow : HasDerivAt (fun y => (1 + y) ^ 3) (3 * (1 + x) ^ 2 * 1) x :=
    ((hasDerivAt_id x).const_add 1).pow 3
  have := (hpow.inv (pow_ne_zero 3 h0)).const_mul (32 / 15)
  unfold fn25f
  convert this using 1
  field_simp
  ring

/-- **Footnote 25** (Tirole, p. 22): counterexample to the printed "only if". The distribution
`fn25F` on `[0, 3]` has `F(0) = 0`, `F(3) = 1` and a positive density on `[0, 3]`. With cost
`c = 1/4` (so `v̲ < c < v̄`), the price `p = 1` satisfies the first-order condition (1) and the
local second-order condition strictly, yet the hazard rate is strictly decreasing at `p`. -/
theorem footnote_25_counterexample :
    fn25F 0 = 0 ∧ fn25F 3 = 1 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 3, 0 < fn25f x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 3, HasDerivAt fn25F (fn25f x) x) ∧
      1 - fn25F 1 - (1 - 1 / 4) * fn25f 1 = 0 ∧
      -2 * fn25f 1 - (1 - 1 / 4) * (-32 / 5 * ((1 + 1) ^ 4)⁻¹) < 0 ∧
      HasDerivAt (fun x => fn25f x / (1 - fn25F x)) (-2 / 9) 1 := by
  refine ⟨by norm_num [fn25F], by norm_num [fn25F], fun x hx => ?_,
    fun x hx => fn25F_hasDerivAt (by linarith [hx.1]), by norm_num [fn25F, fn25f],
    by norm_num [fn25f], ?_⟩
  · have : 0 < 1 + x := by linarith [hx.1]
    unfold fn25f; positivity
  · have h := hazard_hasDerivAt (fn25F_hasDerivAt (by norm_num : (-1 : ℝ) < 1))
      (fn25f_hasDerivAt (by norm_num : (-1 : ℝ) < 1)) (by norm_num [fn25F])
    convert h using 1
    norm_num [fn25F, fn25f]

/-- The probability `P(v ≥ p)` that a buyer with value uniform on `[a, b]` accepts the price
`p`. -/
noncomputable def uniformSurvival (a b p : ℝ) : ℝ :=
  if p ≤ a then 1 else if p ≤ b then (b - p) / (b - a) else 0

/-- **Footnote 26** (Tirole, p. 23), first case. Value uniform on `[2, 3]`, cost `c = 1/2 < v̲`:
the price `p = 2 = v̲` maximizes `(p - c) P(v ≥ p)`, and at it trade always occurs, so the
volume of trade is efficient. -/
theorem footnote_26_efficient :
    (∀ p, (p - 1 / 2) * uniformSurvival 2 3 p ≤ (2 - 1 / 2) * uniformSurvival 2 3 2) ∧
      uniformSurvival 2 3 2 = 1 := by
  refine ⟨fun p => ?_, by norm_num [uniformSurvival]⟩
  unfold uniformSurvival
  norm_num
  split_ifs with h1 h2
  · linarith
  · nlinarith [not_le.mp h1]
  · linarith

/-- **Footnote 26** (Tirole, p. 23), second case. Value uniform on `[1, 2]`, cost
`c = 1/2 < v̲`: gains from trade are certain, yet every optimal price exceeds `v̲ = 1`, so the
buyer refuses with positive probability `1 - P(v ≥ p) > 0`: the volume of trade is inefficient. -/
theorem footnote_26_inefficient {p : ℝ}
    (hp : ∀ p', (p' - 1 / 2) * uniformSurvival 1 2 p' ≤ (p - 1 / 2) * uniformSurvival 1 2 p) :
    1 < p ∧ 0 < 1 - uniformSurvival 1 2 p := by
  have h54 := hp (5 / 4)
  have hval : (5 / 4 - 1 / 2) * uniformSurvival 1 2 (5 / 4) = 9 / 16 := by
    norm_num [uniformSurvival]
  rw [hval] at h54
  unfold uniformSurvival at h54 ⊢
  split_ifs at h54 ⊢ with h1 h2
  · linarith
  · norm_num at h54 ⊢
    constructor <;> nlinarith
  · norm_num at h54

/-- **Claim** (Tirole, §1.3, p. 23, "Contracting"). If `c` is known and the informed buyer has
the right to choose the price, then for every value `v ≥ c` the offer `p = c` maximizes the
buyer's payoff `(v - p) 1{p ≥ c}` given that the supplier accepts exactly the prices `p ≥ c`, and
trade occurs exactly when `v ≥ c`: no inefficiency arises, and the buyer appropriates all the
gains. (This is also the fixed-price contract of p. 24: the buyer picks the quantity at price
`c`.) -/
theorem claim_1_3_c {v c : ℝ} (hv : c ≤ v) :
    (∀ p, (if c ≤ p then v - p else 0) ≤ (if c ≤ c then v - c else 0)) ∧
      (if c ≤ c then v - c else 0) = v - c := by
  refine ⟨fun p => ?_, by simp⟩
  simp only [le_refl, ↓reduceIte]
  split_ifs with h
  · linarith
  · linarith

/-- **Claim** (Tirole, §1.3, p. 24). The rigid norm (always trade at an agreed price) attains the
efficient expected surplus `E[max(v - c, 0)]` if and only if the parties are ex ante certain that
there are gains from trade (`v ≥ c` almost surely). Here `(v, c)` has any joint distribution `P`
with integrable `v - c`. -/
theorem claim_1_3_d (P : Measure (ℝ × ℝ)) (hint : Integrable (fun z : ℝ × ℝ => z.1 - z.2) P) :
    ∫ z, (z.1 - z.2) ∂P = ∫ z, max (z.1 - z.2) 0 ∂P ↔ ∀ᵐ z ∂P, z.2 ≤ z.1 := by
  have hmax : Integrable (fun z : ℝ × ℝ => max (z.1 - z.2) 0) P := hint.pos_part
  have hdiff : Integrable (fun z : ℝ × ℝ => max (z.1 - z.2) 0 - (z.1 - z.2)) P :=
    hmax.sub hint
  have hnn : 0 ≤ᵐ[P] fun z : ℝ × ℝ => max (z.1 - z.2) 0 - (z.1 - z.2) :=
    Filter.Eventually.of_forall fun z => by
      simp only [Pi.zero_apply]
      linarith [le_max_left (z.1 - z.2) 0]
  rw [eq_comm, ← sub_eq_zero, ← integral_sub hmax hint, integral_eq_zero_iff_of_nonneg_ae hnn hdiff]
  constructor
  · intro h
    filter_upwards [h] with z hz
    simp only [Pi.zero_apply] at hz
    have : 0 ≤ z.1 - z.2 := by
      have := le_max_right (z.1 - z.2) 0
      linarith
    linarith
  · intro h
    filter_upwards [h] with z hz
    simp only [Pi.zero_apply]
    rw [max_eq_left (by linarith)]
    ring

/-- **Claim** (Tirole, §1.3, p. 24): when the parties are ex ante certain of gains from trade,
"the rigid norm is generally strictly superior to giving either party the right to choose the
price". In the example of `footnote_26_inefficient` (value uniform on `[1, 2]`, cost `1/2`) the
rigid norm trades with probability one, while at every optimal take-it-or-leave-it price of the
supplier trade fails with positive probability although `v > c` always. -/
theorem claim_1_3_e {p : ℝ}
    (hp : ∀ p', (p' - 1 / 2) * uniformSurvival 1 2 p' ≤ (p - 1 / 2) * uniformSurvival 1 2 p) :
    uniformSurvival 1 2 p < 1 := by
  linarith [(footnote_26_inefficient hp).2]

end TIO.TheoryOfTheFirm
