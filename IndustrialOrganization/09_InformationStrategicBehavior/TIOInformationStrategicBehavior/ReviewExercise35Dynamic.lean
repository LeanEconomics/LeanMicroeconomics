/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.ReviewExercises

/-!
# Review Exercise 35(ii): pooling, hybrid equilibria and the intuitive criterion

Tirole, Review Exercise 35(ii), p. 470: "If you are courageous, solve for the dynamic
equilibrium." The separating equilibria are characterised in `ReviewExercises`
(`IsRE35SepPBE`). This module treats the whole symmetric equilibrium set.

* **Second period with arbitrary beliefs.** After first-period prices with posterior
  probabilities `μ₁`, `μ₂` of low cost, the continuation equilibrium exists and is unique and
  only depends on the believed mean costs (`review_exercise_35_ii_stage2_beliefs`); a firm's
  second-period payoff is `re35G`.
* **Symmetric perfect Bayesian equilibria with finitely supported mixed first-period strategies**
  (`IsRE35MixPBE`). The rival's continuation enters a firm's incentives only through the prior
  mean, because posterior means average to the prior (`re35MixPay_eq`): every equilibrium is an
  equilibrium of the reduced signalling problem with payoff `re35R` (`isRE35MixPBE_iff`).
* **(a) Pooling.** A pooling price `p` is an equilibrium price for some beliefs iff it is one for
  the most pessimistic beliefs (low cost after every deviation) iff
  `b (p − BR_t(p))² ≤ δ (G_t(c̄) − G_t(c_L))` for both types (`review_exercise_35_ii_pool_iff`);
  pooling equilibria exist iff `b(c_H − c_L) ≤ √(4bδΔ_L) + √(4bδΔ_H)`
  (`review_exercise_35_ii_pool_exists_iff`); instances of existence and nonexistence
  (`review_exercise_35_ii_pool_instance`, `review_exercise_35_ii_no_pool_instance`).
* **(b) Hybrid equilibria.** Support structure: the difference of the two types' payoffs is
  affine (`re35R_diff`), so every price of the low type has a weakly lower index `re35Psi` than
  every price of the high type and all shared prices have the same index
  (`review_exercise_35_ii_sorting`, `review_exercise_35_ii_shared_psi`); a price played only by
  the low type is its one-period best response (`review_exercise_35_ii_low_only`); the prices
  played only by the high type are symmetric about its one-period best response
  (`review_exercise_35_ii_high_only`); a shared price has an interior posterior
  (`re35Mix_shared_mu`). A semi-separating equilibrium exists
  (`review_exercise_35_ii_hybrid_instance`).
* **(c) Selection.** The Cho-Kreps intuitive criterion for this game (`RE35Intuitive`). Every
  equilibrium with a shared price that passes it satisfies `Y(c) ≤ 2x + κ(c)`
  (`review_exercise_35_ii_shared_intuitive`); for pooling this is an iff
  (`review_exercise_35_ii_pool_intuitive_iff`). Single crossing fails globally in this model
  (being taken for high cost is worth more to the LOW type, whose margin is larger); under the
  parameter condition `RE35SC` (implied by `re35SC_of`) the least-cost separating equilibrium
  `re35LCL`, `re35LCH` is the unique outcome passing the criterion
  (`review_exercise_35_ii_intuitive`; among separating outcomes no condition is needed,
  `review_exercise_35_ii_intuitive_sep`), and it does pass it whenever it is an equilibrium
  (`review_exercise_35_ii_least_cost`; it is an `IsRE35SepPBE`,
  `review_exercise_35_ii_least_cost_sep`). Instances: the criterion selects the least-cost
  outcome (`review_exercise_35_ii_intuitive_instance`); without `RE35SC` uniqueness fails, a
  pooling equilibrium and the least-cost separating equilibrium both pass the criterion
  (`review_exercise_35_ii_intuitive_counter`).
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition Finset

variable {a b d cL cH δ : ℝ}

/-! ### The second period with arbitrary beliefs -/

/-- The margin term `a + d P₂(c̄, c') − b c` of a firm with cost `c` that the rival believes has
mean cost `c'`, the rival's own believed mean cost being the prior mean `c̄ = (c_L + c_H)/2`. -/
noncomputable def re35X (a b d cL cH c' c : ℝ) : ℝ :=
  a + d * re35P2 a b d ((cL + cH) / 2) c' - b * c

/-- The slope `e = d² b/(4b² − d²)` of the margin `re35X` in the believed cost. -/
noncomputable def re35E (b d : ℝ) : ℝ := d ^ 2 * b / (4 * b ^ 2 - d ^ 2)

/-- The expected second-period profit of a firm with cost `c` whose rival believes it has mean
cost `ci`, when it believes the rival has mean cost `cj`: the rival's expected price is the
complete-information price `P₂(cj, ci)` and the firm best-responds to it. -/
noncomputable def re35G (a b d c ci cj : ℝ) : ℝ :=
  saiProfit a b d c (saiBR a b d c (re35P2 a b d cj ci)) (re35P2 a b d cj ci)

/-- `re35G` in closed form: the squared margin over `4b`. -/
theorem re35G_eq (hb : 0 < b) (c ci cj : ℝ) :
    re35G a b d c ci cj = (a + d * re35P2 a b d cj ci - b * c) ^ 2 / (4 * b) :=
  saiProfit_saiBR hb _

/-- The margin is affine in the believed cost with slope `re35E`. -/
theorem re35X_sub (hd : d ^ 2 < 4 * b ^ 2) (c₁ c₂ c : ℝ) :
    re35X a b d cL cH c₂ c - re35X a b d cL cH c₁ c = re35E b d * (c₂ - c₁) := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  unfold re35X re35E re35P2
  field_simp
  ring

/-- `0 ≤ re35E`. -/
theorem re35E_nonneg (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) : 0 ≤ re35E b d :=
  div_nonneg (mul_nonneg (sq_nonneg d) hb.le) (by linarith)

/-- `0 < re35E` when `d ≠ 0`. -/
theorem re35E_pos (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hd0 : d ≠ 0) : 0 < re35E b d :=
  div_pos (mul_pos (by positivity) hb) (by linarith)

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the second period after ANY first-period
beliefs. Firm 2 believes firm 1 has low cost with probability `μ₁`, firm 1 believes firm 2 has
low cost with probability `μ₂` (any numbers; in an equilibrium they are posteriors). The
second-period prices `σ₁ σ₂ : Bool → ℝ` (by own type) form a Bayesian equilibrium of the
subgame (every type best-responds to the expected price of the rival, which is what its expected
profit depends on) iff each type `t` charges `(a + d P + b c_t)/(2b)` with `P` the
complete-information price of a rival with the rival's believed mean cost against a firm with
the firm's believed mean cost: the continuation equilibrium exists, is unique and depends on the
beliefs only through the believed mean costs `saiExpCost μᵢ c_L c_H`. -/
theorem review_exercise_35_ii_stage2_beliefs (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    (μ₁ μ₂ : ℝ) (σ₁ σ₂ : Bool → ℝ) :
    (∀ t, IsBestResp (saiProfit a b d (saiCost cL cH t)) (μ₂ * σ₂ true + (1 - μ₂) * σ₂ false)
          (σ₁ t) ∧
        IsBestResp (saiProfit a b d (saiCost cL cH t)) (μ₁ * σ₁ true + (1 - μ₁) * σ₁ false)
          (σ₂ t)) ↔
      ∀ t, σ₁ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH)) ∧
        σ₂ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH)) := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  have hb2 : (2 * b) ≠ 0 := by positivity
  simp only [eq_9_1 hb]
  constructor
  · intro h
    set y := μ₂ * σ₂ true + (1 - μ₂) * σ₂ false with hy
    set x := μ₁ * σ₁ true + (1 - μ₁) * σ₁ false with hx
    have ex : x = saiBR a b d (saiExpCost μ₁ cL cH) y := by
      rw [hx, (h true).1, (h false).1]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    have ey : y = saiBR a b d (saiExpCost μ₂ cL cH) x := by
      rw [hy, (h true).2, (h false).2]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    have ey' : y = re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH) := by
      rw [ex] at ey
      unfold saiBR at ey
      unfold re35P2
      rw [eq_div_iff hden]
      field_simp at ey
      linear_combination ey
    have ex' : x = re35P2 a b d (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH) := by
      rw [ex, ey', ← re35P2_fix hb hd]
    exact fun t => ⟨by rw [(h t).1, ey'], by rw [(h t).2, ex']⟩
  · intro h t
    have ey : μ₂ * σ₂ true + (1 - μ₂) * σ₂ false =
        re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH) := by
      rw [(h true).2, (h false).2, re35P2_fix hb hd (saiExpCost μ₂ cL cH)]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    have ex : μ₁ * σ₁ true + (1 - μ₁) * σ₁ false =
        re35P2 a b d (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH) := by
      rw [(h true).1, (h false).1, re35P2_fix hb hd (saiExpCost μ₁ cL cH)]
      simp only [saiBR, saiCost, saiExpCost, ↓reduceIte, Bool.false_eq_true]
      field_simp
      ring
    exact ⟨by rw [ey]; exact (h t).1, by rw [ex]; exact (h t).2⟩

/-- In the continuation equilibrium of `review_exercise_35_ii_stage2_beliefs`, firm 1 of type `t`
earns `re35G` (its expected profit is linear in the rival's price). -/
theorem review_exercise_35_ii_stage2_payoff (μ₁ μ₂ : ℝ) (σ₂ : Bool → ℝ) (t : Bool)
    (h2 : μ₂ * σ₂ true + (1 - μ₂) * σ₂ false =
      re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH)) :
    μ₂ * saiProfit a b d (saiCost cL cH t) (saiBR a b d (saiCost cL cH t)
        (re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH))) (σ₂ true) +
      (1 - μ₂) * saiProfit a b d (saiCost cL cH t) (saiBR a b d (saiCost cL cH t)
        (re35P2 a b d (saiExpCost μ₂ cL cH) (saiExpCost μ₁ cL cH))) (σ₂ false) =
      re35G a b d (saiCost cL cH t) (saiExpCost μ₁ cL cH) (saiExpCost μ₂ cL cH) := by
  unfold re35G
  rw [← h2]
  unfold saiProfit
  ring

/-! ### The reduced first-period problem -/

/-- The reduced payoff of type `t` (`true` = low cost) that charges `q` in period 1 when the
rival's mean first-period price is `m` and the rival then believes its mean cost is `c'`:
first-period profit plus `δ` times the second-period profit against a rival believed to have the
prior mean cost. -/
noncomputable def re35R (a b d cL cH δ m : ℝ) (t : Bool) (q c' : ℝ) : ℝ :=
  saiProfit a b d (saiCost cL cH t) q m + δ * re35G a b d (saiCost cL cH t) c' ((cL + cH) / 2)

/-- Completing the square in `re35R`. -/
theorem re35R_sq (hb : 0 < b) (m : ℝ) (t : Bool) (q c' : ℝ) :
    re35R a b d cL cH δ m t q c' = (a + d * m - b * saiCost cL cH t) ^ 2 / (4 * b) -
      b * (q - saiBR a b d (saiCost cL cH t) m) ^ 2 +
      δ * (re35X a b d cL cH c' (saiCost cL cH t) ^ 2 / (4 * b)) := by
  unfold re35R
  rw [saiProfit_eq_sub_sq hb.ne', saiProfit_saiBR hb, re35G_eq hb]
  rfl

/-- The low type's margin exceeds the high type's by `b (c_H − c_L)`. -/
theorem re35X_true_false (c' : ℝ) :
    re35X a b d cL cH c' cL = re35X a b d cL cH c' cH + b * (cH - cL) := by
  unfold re35X; ring

/-- Margins are nonnegative for all believed costs in `[c_L, c_H]` and both types when the high
type's margin is nonnegative when it is believed to have low cost. -/
theorem re35X_nonneg (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {c' : ℝ} (hc' : cL ≤ c') (t : Bool) :
    0 ≤ re35X a b d cL cH c' (saiCost cL cH t) := by
  have h1 := re35X_sub (cL := cL) (cH := cH) (a := a) hd cL c' cH
  have h2 := re35E_nonneg hb hd
  have h3 := mul_nonneg h2 (sub_nonneg.2 hc')
  cases t
  · simp only [saiCost, Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [saiCost, ↓reduceIte]
    rw [re35X_true_false]
    nlinarith

/-- Being believed to have a higher cost is (weakly) good for every type: `re35R` is monotone in
the believed cost on `[c_L, c_H]` (for either sign of `d`, the effect is a multiple of `d²`). -/
theorem re35R_mono (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (m : ℝ) (t : Bool) (q : ℝ) {c₁ c₂ : ℝ}
    (h1 : cL ≤ c₁) (h12 : c₁ ≤ c₂) :
    re35R a b d cL cH δ m t q c₁ ≤ re35R a b d cL cH δ m t q c₂ := by
  rw [re35R_sq hb, re35R_sq hb]
  have hX := re35X_nonneg hb hd hc hm h1 t
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c₁ c₂ (saiCost cL cH t)
  have he := mul_nonneg (re35E_nonneg hb hd) (sub_nonneg.2 h12)
  have hsq : re35X a b d cL cH c₁ (saiCost cL cH t) ^ 2 ≤
      re35X a b d cL cH c₂ (saiCost cL cH t) ^ 2 := by nlinarith
  have h4b : 0 < 4 * b := by linarith
  have := div_le_div_of_nonneg_right hsq h4b.le
  have := mul_le_mul_of_nonneg_left this hδ
  linarith

/-- The believed cost lies in `[c_L, c_H]`. -/
theorem re35ExpCost_mem (hc : cL ≤ cH) {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) :
    cL ≤ saiExpCost ν cL cH ∧ saiExpCost ν cL cH ≤ cH := by
  unfold saiExpCost; constructor <;> nlinarith

/-- The index `ψ(q, c') = b q − a − d m − δ (X_L(c') + X_H(c'))/4`, which the high type values
relatively more than the low type (`re35R_diff`). It increases in the price and decreases in the
believed cost. -/
noncomputable def re35Psi (a b d cL cH δ m q c' : ℝ) : ℝ :=
  b * q - a - d * m - δ * (re35X a b d cL cH c' cL + re35X a b d cL cH c' cH) / 4

/-- The difference of the two types' reduced payoffs is `(c_H − c_L) ψ`: affine in the price and
in the believed cost. -/
theorem re35R_diff (hb : 0 < b) (m q c' : ℝ) :
    re35R a b d cL cH δ m false q c' - re35R a b d cL cH δ m true q c' =
      (cH - cL) * re35Psi a b d cL cH δ m q c' := by
  unfold re35R re35Psi
  rw [re35G_eq hb, re35G_eq hb]
  have hb4 : (4 * b) ≠ 0 := by positivity
  simp only [saiCost, saiProfit, Bool.false_eq_true, ↓reduceIte, re35X]
  field_simp
  ring

/-- `re35G` against a rival believed to have the prior mean cost, as a squared margin. -/
theorem re35G_eq_X (hb : 0 < b) (c c' : ℝ) :
    re35G a b d c c' ((cL + cH) / 2) = re35X a b d cL cH c' c ^ 2 / (4 * b) :=
  re35G_eq hb _ _ _

/-- The second-period payoff increases with the believed cost on `[c_L, c_H]`. -/
theorem re35G_mono (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH)
    (hm : 0 ≤ re35X a b d cL cH cL cH) (t : Bool) {c₁ c₂ : ℝ} (h1 : cL ≤ c₁) (h12 : c₁ ≤ c₂) :
    re35G a b d (saiCost cL cH t) c₁ ((cL + cH) / 2) ≤
      re35G a b d (saiCost cL cH t) c₂ ((cL + cH) / 2) := by
  rw [re35G_eq_X hb, re35G_eq_X hb]
  have hX := re35X_nonneg hb hd hc hm h1 t
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c₁ c₂ (saiCost cL cH t)
  have he := mul_nonneg (re35E_nonneg hb hd) (sub_nonneg.2 h12)
  have hsq : re35X a b d cL cH c₁ (saiCost cL cH t) ^ 2 ≤
      re35X a b d cL cH c₂ (saiCost cL cH t) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right hsq (by linarith)

/-- Completing the square in `re35R`, keeping the second-period payoff `re35G`. -/
theorem re35R_sq' (hb : 0 < b) (m : ℝ) (t : Bool) (q c' : ℝ) :
    re35R a b d cL cH δ m t q c' = (a + d * m - b * saiCost cL cH t) ^ 2 / (4 * b) -
      b * (q - saiBR a b d (saiCost cL cH t) m) ^ 2 +
      δ * re35G a b d (saiCost cL cH t) c' ((cL + cH) / 2) := by
  unfold re35R
  rw [saiProfit_eq_sub_sq hb.ne', saiProfit_saiBR hb]

/-- The one-period best response maximises the reduced payoff at a given belief. -/
theorem re35R_le_BR (hb : 0 < b) (m : ℝ) (t : Bool) (q c' : ℝ) :
    re35R a b d cL cH δ m t q c' ≤
      re35R a b d cL cH δ m t (saiBR a b d (saiCost cL cH t) m) c' := by
  rw [re35R_sq' hb, re35R_sq' hb]
  nlinarith [sq_nonneg (q - saiBR a b d (saiCost cL cH t) m)]

/-- Belief "low cost for sure". -/
theorem re35ExpCost_one : saiExpCost 1 cL cH = cL := by unfold saiExpCost; ring

/-- Belief "high cost for sure". -/
theorem re35ExpCost_zero : saiExpCost 0 cL cH = cH := by unfold saiExpCost; ring

/-- The prior belief. -/
theorem re35ExpCost_half : saiExpCost (1 / 2) cL cH = (cL + cH) / 2 := by unfold saiExpCost; ring

/-- The two types' one-period best responses differ by `(c_H − c_L)/2`. -/
theorem re35BR_sub (hb : 0 < b) (m : ℝ) :
    saiBR a b d cH m = saiBR a b d cL m + (cH - cL) / 2 := by
  unfold saiBR; field_simp; ring

/-! ### Symmetric perfect Bayesian equilibria with mixed first-period strategies -/

/-- A symmetric first-period profile with finite support `S`: type `t` (`true` = low cost)
charges `p` with probability `σ t p`, and after the first-period price `p` the rival believes
the firm has low cost with probability `μ p`. Consistency: probabilities, beliefs in `[0, 1]`,
and Bayes' rule at every price of `S` (`μ p (σ L p + σ H p) = σ L p`, the prior being `1/2`). -/
def RE35MixProfile (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  (∀ t p, 0 ≤ σ t p) ∧ (∀ t, ∑ p ∈ S, σ t p = 1) ∧ (∀ p, 0 ≤ μ p ∧ μ p ≤ 1) ∧
    ∀ p ∈ S, μ p * (σ true p + σ false p) = σ true p

/-- The rival's expected first-period price (each type with probability `1/2`). -/
noncomputable def re35MixMean (S : Finset ℝ) (σ : Bool → ℝ → ℝ) : ℝ :=
  (∑ p ∈ S, σ true p * p + ∑ p ∈ S, σ false p * p) / 2

/-- The expected second-period payoff of a firm with cost `c` whose rival believes its mean cost
is `ci`, the rival's own first-period price (and so the firm's posterior about it) being drawn
from the profile: `re35G` averaged over the rival's type and price. -/
noncomputable def re35MixCont (a b d cL cH : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ)
    (μ : ℝ → ℝ) (c ci : ℝ) : ℝ :=
  (∑ p ∈ S, σ true p * re35G a b d c ci (saiExpCost (μ p) cL cH) +
    ∑ p ∈ S, σ false p * re35G a b d c ci (saiExpCost (μ p) cL cH)) / 2

/-- The variance of the posterior mean cost of the rival under the profile. -/
noncomputable def re35MixVar (cL cH : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : ℝ :=
  (∑ p ∈ S, σ true p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2 +
    ∑ p ∈ S, σ false p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2) / 2

/-- The two-period payoff of type `t` charging `q` in period 1 when the rival then holds the
belief `ν` (probability of low cost) about it: first-period expected profit against the rival's
profile plus `δ` times the expected continuation payoff (the continuation equilibrium of
`review_exercise_35_ii_stage2_beliefs`). -/
noncomputable def re35MixPay (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ)
    (μ : ℝ → ℝ) (t : Bool) (q ν : ℝ) : ℝ :=
  saiProfit a b d (saiCost cL cH t) q (re35MixMean S σ) +
    δ * re35MixCont a b d cL cH S σ μ (saiCost cL cH t) (saiExpCost ν cL cH)

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the dynamic game: a symmetric perfect Bayesian
equilibrium with finitely supported (possibly mixed) first-period strategies. The profile is
consistent (`RE35MixProfile`), the continuation equilibrium of
`review_exercise_35_ii_stage2_beliefs` is played after every pair of first-period prices, and no
type gains by deviating from a price it plays with positive probability to any price `q`
(evaluated at the belief `μ q`). Pure separating, pure pooling and hybrid equilibria are special
cases. -/
def IsRE35MixPBE (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  RE35MixProfile S σ μ ∧ ∀ t, ∀ p ∈ S, 0 < σ t p → ∀ q,
    re35MixPay a b d cL cH δ S σ μ t q (μ q) ≤ re35MixPay a b d cL cH δ S σ μ t p (μ p)

/-- Posterior means average to the prior mean (from Bayes' rule). -/
theorem re35Mix_martingale {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) :
    ∑ p ∈ S, σ true p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) +
      ∑ p ∈ S, σ false p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) = 0 := by
  rw [← Finset.sum_add_distrib]
  have e : ∀ p ∈ S, σ true p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) +
      σ false p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) =
      σ true p * cL + σ false p * cH - (σ true p + σ false p) * ((cL + cH) / 2) := by
    intro p hp
    have hB := h.2.2.2 p hp
    unfold saiExpCost
    linear_combination (cL - cH) * hB
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h.2.1 true,
    h.2.1 false]
  ring

/-- `re35G` is quadratic in the rival's believed cost. -/
theorem re35G_expand (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (c ci cj c₀ : ℝ) :
    re35G a b d c ci cj = re35G a b d c ci c₀ +
      2 * (a + d * re35P2 a b d c₀ ci - b * c) * (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) /
        (4 * b) * (cj - c₀) +
      (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * (cj - c₀) ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  rw [re35G_eq hb, re35G_eq hb]
  unfold re35P2
  rw [← hD]
  field_simp
  ring

/-- The continuation payoff is the payoff against a rival believed to have the prior mean cost,
plus a term proportional to the variance of the rival's posterior mean that does not depend on
the firm's own type or reputation. -/
theorem re35MixCont_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (h : RE35MixProfile S σ μ) (c ci : ℝ) :
    re35MixCont a b d cL cH S σ μ c ci = re35G a b d c ci ((cL + cH) / 2) +
      (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MixVar cL cH S σ μ := by
  set k₁ := 2 * (a + d * re35P2 a b d ((cL + cH) / 2) ci - b * c) *
    (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) / (4 * b)
  set k₂ := (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b)
  have e : ∀ t p, σ t p * re35G a b d c ci (saiExpCost (μ p) cL cH) =
      re35G a b d c ci ((cL + cH) / 2) * σ t p +
        k₁ * (σ t p * (saiExpCost (μ p) cL cH - (cL + cH) / 2)) +
        k₂ * (σ t p * (saiExpCost (μ p) cL cH - (cL + cH) / 2) ^ 2) := by
    intro t p
    rw [re35G_expand hb hd c ci _ ((cL + cH) / 2)]
    ring
  unfold re35MixCont re35MixVar
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h.2.1 true, h.2.1 false]
  have hm := re35Mix_martingale (cL := cL) (cH := cH) h
  linear_combination k₁ / 2 * hm

/-- **Reduction.** The two-period payoff of `IsRE35MixPBE` is the reduced payoff `re35R` at the
rival's mean price, plus a constant (the same for both types and all prices and beliefs). -/
theorem re35MixPay_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (h : RE35MixProfile S σ μ) (t : Bool) (q ν : ℝ) :
    re35MixPay a b d cL cH δ S σ μ t q ν =
      re35R a b d cL cH δ (re35MixMean S σ) t q (saiExpCost ν cL cH) +
        δ * ((2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * re35MixVar cL cH S σ μ) := by
  unfold re35MixPay re35R
  rw [re35MixCont_eq hb hd h]
  ring

/-- **Review Exercise 35(ii)**, reduction: a profile is a symmetric PBE iff it is consistent and
no type gains in the reduced signalling problem `re35R` (rival's mean price `m`, reputation =
believed mean cost). -/
theorem isRE35MixPBE_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (S : Finset ℝ)
    (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) :
    IsRE35MixPBE a b d cL cH δ S σ μ ↔ RE35MixProfile S σ μ ∧ ∀ t, ∀ p ∈ S, 0 < σ t p → ∀ q,
      re35R a b d cL cH δ (re35MixMean S σ) t q (saiExpCost (μ q) cL cH) ≤
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
  constructor
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t p hp hσ q => ?_⟩
    have := hIC t p hp hσ q
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h] at this
    linarith
  · rintro ⟨h, hIC⟩
    refine ⟨h, fun t p hp hσ q => ?_⟩
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h]
    linarith [hIC t p hp hσ q]

/-! ### (b) The support structure of equilibria -/

/-- A price played only by the low type reveals it (`μ = 1`). -/
theorem re35Mix_low_only_mu {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : σ false p = 0) :
    μ p = 1 := by
  have hB := h.2.2.2 p hp
  rw [hH, add_zero] at hB
  have : (μ p - 1) * σ true p = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hL.ne'

/-- A price played only by the high type reveals it (`μ = 0`). -/
theorem re35Mix_high_only_mu {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) {p : ℝ} (hp : p ∈ S) (hL : σ true p = 0) (hH : 0 < σ false p) :
    μ p = 0 := by
  have hB := h.2.2.2 p hp
  rw [hL, zero_add] at hB
  rcases mul_eq_zero.1 hB with h1 | h1
  · exact h1
  · exact absurd h1 hH.ne'

/-- A price played by both types has an interior posterior, `0 < μ < 1`. -/
theorem re35Mix_shared_mu {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) :
    0 < μ p ∧ μ p < 1 := by
  have hB := h.2.2.2 p hp
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- In an equilibrium every type is indifferent among the prices it plays. -/
theorem re35Mix_indiff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {S : Finset ℝ}
    {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {t : Bool}
    {p p' : ℝ} (hp : p ∈ S) (hσ : 0 < σ t p) (hp' : p' ∈ S) (hσ' : 0 < σ t p') :
    re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) =
      re35R a b d cL cH δ (re35MixMean S σ) t p' (saiExpCost (μ p') cL cH) := by
  obtain ⟨_, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  exact le_antisymm (hIC t p' hp' hσ' p) (hIC t p hp hσ p')

/-- In an equilibrium, a type's distortion at any price it plays is bounded by its reputation
gain over the worst belief: `b (p − BR_t(m))² ≤ δ (G_t(c(p)) − G_t(c_L))`. -/
theorem re35Mix_dev_bound (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {t : Bool} {p : ℝ} (hp : p ∈ S)
    (hσ : 0 < σ t p) :
    b * (p - saiBR a b d (saiCost cL cH t) (re35MixMean S σ)) ^ 2 ≤
      δ * (re35G a b d (saiCost cL cH t) (saiExpCost (μ p) cL cH) ((cL + cH) / 2) -
        re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2)) := by
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  set m := re35MixMean S σ
  set q := saiBR a b d (saiCost cL cH t) m
  have h1 := hIC t p hp hσ q
  have hq := re35ExpCost_mem hc (h.2.2.1 q).1 (h.2.2.1 q).2
  have h2 := re35R_mono (δ := δ) hb hd hc hδ hm m t q le_rfl hq.1
  rw [re35R_sq' hb, re35R_sq' hb] at h1 h2
  simp only [q, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] at h1 h2
  linarith

/-- **Review Exercise 35(ii)**, support structure (sorting). Since the high type's payoff minus
the low type's is `(c_H − c_L) ψ` (`re35R_diff`), every price the low type plays has a weakly
lower index `ψ(p, c(p))` than every price the high type plays (`c(p)` the believed mean cost
after `p`). -/
theorem review_exercise_35_ii_sorting (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p p' : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hp' : p' ∈ S) (hH : 0 < σ false p') :
    re35Psi a b d cL cH δ (re35MixMean S σ) p (saiExpCost (μ p) cL cH) ≤
      re35Psi a b d cL cH δ (re35MixMean S σ) p' (saiExpCost (μ p') cL cH) := by
  obtain ⟨_, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have h1 := hIC true p hp hL p'
  have h2 := hIC false p' hp' hH p
  have e1 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb (re35MixMean S σ) p
    (saiExpCost (μ p) cL cH)
  have e2 := re35R_diff (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb (re35MixMean S σ) p'
    (saiExpCost (μ p') cL cH)
  have : (cH - cL) * re35Psi a b d cL cH δ (re35MixMean S σ) p (saiExpCost (μ p) cL cH) ≤
      (cH - cL) * re35Psi a b d cL cH δ (re35MixMean S σ) p' (saiExpCost (μ p') cL cH) := by
    linarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- **Review Exercise 35(ii)**, support structure: all prices played by both types have the same
index `ψ` (the largest index among the low type's prices and the smallest among the high
type's). -/
theorem review_exercise_35_ii_shared_psi (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL < cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p p' : ℝ} (hp : p ∈ S) (hL : 0 < σ true p) (hH : 0 < σ false p) (hp' : p' ∈ S)
    (hL' : 0 < σ true p') (hH' : 0 < σ false p') :
    re35Psi a b d cL cH δ (re35MixMean S σ) p (saiExpCost (μ p) cL cH) =
      re35Psi a b d cL cH δ (re35MixMean S σ) p' (saiExpCost (μ p') cL cH) :=
  le_antisymm (review_exercise_35_ii_sorting hb hd hc hE hp hL hp' hH')
    (review_exercise_35_ii_sorting hb hd hc hE hp' hL' hp hH)

/-- **Review Exercise 35(ii)**, support structure: a price played only by the low type is its
one-period best response to the rival's mean price (it is revealed, and being revealed as low
cost is the worst reputation, so it does not distort). In particular the low type has at most one
such price. -/
theorem review_exercise_35_ii_low_only (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ) {p : ℝ} (hp : p ∈ S)
    (hL : 0 < σ true p) (hH : σ false p = 0) :
    p = saiBR a b d cL (re35MixMean S σ) := by
  have h := re35Mix_dev_bound hb hd hc hδ hm hE hp hL
  rw [re35Mix_low_only_mu hE.1 hp hL hH, re35ExpCost_one] at h
  simp only [saiCost, ↓reduceIte, sub_self, mul_zero] at h
  have : (p - saiBR a b d cL (re35MixMean S σ)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p - saiBR a b d cL (re35MixMean S σ))]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

/-- **Review Exercise 35(ii)**, support structure: the prices played only by the high type are at
the same distance from its one-period best response (so there are at most two of them). -/
theorem review_exercise_35_ii_high_only (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    {p p' : ℝ} (hp : p ∈ S) (hL : σ true p = 0) (hH : 0 < σ false p) (hp' : p' ∈ S)
    (hL' : σ true p' = 0) (hH' : 0 < σ false p') :
    (p - saiBR a b d cH (re35MixMean S σ)) ^ 2 = (p' - saiBR a b d cH (re35MixMean S σ)) ^ 2 := by
  have h := re35Mix_indiff hb hd hE hp hH hp' hH'
  rw [re35Mix_high_only_mu hE.1 hp hL hH, re35Mix_high_only_mu hE.1 hp' hL' hH',
    re35R_sq' hb, re35R_sq' hb] at h
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h
  nlinarith

/-- The hybrid strategies: the low type charges `ps` with probability `1 − λ` and `qL` with
probability `λ`; the high type charges `ps`. -/
noncomputable def re35HybSigma (lam qL ps : ℝ) : Bool → ℝ → ℝ := fun t p =>
  if t then (if p = ps then 1 - lam else if p = qL then lam else 0) else (if p = ps then 1 else 0)

/-- The hybrid beliefs: Bayes' rule `(1 − λ)/(2 − λ)` after `ps`, low cost after every other
price. -/
noncomputable def re35HybBel (lam ps : ℝ) : ℝ → ℝ := fun p =>
  if p = ps then (1 - lam) / (2 - lam) else 1

/-- **Review Exercise 35(ii)**, semi-separating equilibria: sufficient conditions. The low type
randomises between its one-period best response `qL` (revealing itself) and the price `ps` of the
high type, at which the posterior is `(1 − λ)/(2 − λ)`. The profile is an equilibrium if `qL` is
the low type's best response to the mean price, the low type is indifferent, and the high type
prefers `ps` (with the pooled reputation) to its best response with the worst reputation. -/
theorem review_exercise_35_ii_hybrid_suff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2)
    {lam qL ps : ℝ} (hne : qL ≠ ps) (h0 : 0 < lam) (h1 : lam < 1)
    (hq : qL = saiBR a b d cL ((lam * qL + (1 - lam) * ps + ps) / 2))
    (hind : re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true ps
        (saiExpCost ((1 - lam) / (2 - lam)) cL cH) =
      re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true qL cL)
    (hH : re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) false
        (saiBR a b d cH ((lam * qL + (1 - lam) * ps + ps) / 2)) cL ≤
      re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) false ps
        (saiExpCost ((1 - lam) / (2 - lam)) cL cH)) :
    IsRE35MixPBE a b d cL cH δ {qL, ps} (re35HybSigma lam qL ps) (re35HybBel lam ps) := by
  have h2 : 0 < 2 - lam := by linarith
  have hmean : re35MixMean {qL, ps} (re35HybSigma lam qL ps) =
      (lam * qL + (1 - lam) * ps + ps) / 2 := by
    unfold re35MixMean re35HybSigma
    rw [Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [hne, ↓reduceIte, Bool.false_eq_true]
    ring
  have hprof : RE35MixProfile {qL, ps} (re35HybSigma lam qL ps) (re35HybBel lam ps) := by
    refine ⟨fun t p => ?_, fun t => ?_, fun p => ?_, fun p hp => ?_⟩
    · cases t <;> simp only [re35HybSigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        linarith
    · rw [Finset.sum_pair hne]
      cases t <;> simp only [re35HybSigma, hne, ↓reduceIte, Bool.false_eq_true] <;> ring
    · simp only [re35HybBel]
      split_ifs
      · exact ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).2 (by linarith)⟩
      · norm_num
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp only [re35HybBel, re35HybSigma, hne, ↓reduceIte, Bool.false_eq_true]
        ring
      · rw [Finset.mem_singleton.1 hp]
        simp only [re35HybBel, re35HybSigma, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
  refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨hprof, ?_⟩
  rw [hmean]
  intro t p hp hσ q
  have hbel : ∀ q, q ≠ ps → saiExpCost (re35HybBel lam ps q) cL cH = cL := by
    intro q hq
    simp only [re35HybBel, hq, ↓reduceIte, re35ExpCost_one]
  cases t
  · -- the high type plays only `ps`
    have hpps : p = ps := by
      by_contra hpne
      simp [re35HybSigma, hpne] at hσ
    subst hpps
    by_cases hqs : q = p
    · rw [hqs]
    · rw [hbel q hqs]
      simp only [re35HybBel, ↓reduceIte]
      exact (re35R_le_BR hb _ false q cL).trans hH
  · have hU : re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true p
        (saiExpCost (re35HybBel lam ps p) cL cH) =
        re35R a b d cL cH δ ((lam * qL + (1 - lam) * ps + ps) / 2) true qL cL := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [hbel p hne]
      · rw [Finset.mem_singleton.1 hp]
        simp only [re35HybBel, ↓reduceIte]
        exact hind
    rw [hU]
    by_cases hqs : q = ps
    · rw [hqs]
      simp only [re35HybBel, ↓reduceIte]
      exact hind.le
    · rw [hbel q hqs]
      have := re35R_le_BR (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
        ((lam * qL + (1 - lam) * ps + ps) / 2) true q cL
      simp only [saiCost, ↓reduceIte] at this
      rw [← hq] at this
      exact this

/-! ### (a) Pooling equilibria -/

/-- The most pessimistic pooling beliefs: the prior after the pooling price `p`, low cost (the
worst reputation, `re35R_mono`) after every other price. -/
noncomputable def re35PoolBel (p : ℝ) : ℝ → ℝ := fun q => if q = p then 1 / 2 else 1

/-- The rival's mean price in a pooling profile is the pooling price. -/
theorem re35Pool_mean (p : ℝ) : re35MixMean {p} (fun _ _ => 1) = p := by
  simp only [re35MixMean, Finset.sum_singleton]
  ring

/-- Bayes' rule at the pooling price: the prior. -/
theorem re35Pool_mu {p : ℝ} {μ : ℝ → ℝ} (h : RE35MixProfile {p} (fun _ _ => 1) μ) :
    μ p = 1 / 2 := by
  have := h.2.2.2 p (Finset.mem_singleton_self p)
  linarith

/-- The pooling condition at `p`: for both types, the gain from the one-period best response to
`p` is at most the reputation loss from being taken for low cost,
`b (p − BR_t(p))² ≤ δ (G_t(c̄) − G_t(c_L))`. -/
def RE35PoolCond (a b d cL cH δ p : ℝ) : Prop :=
  ∀ t, b * (p - saiBR a b d (saiCost cL cH t) p) ^ 2 ≤
    δ * (re35G a b d (saiCost cL cH t) ((cL + cH) / 2) ((cL + cH) / 2) -
      re35G a b d (saiCost cL cH t) cL ((cL + cH) / 2))

/-- Necessity of `RE35PoolCond` for a pooling equilibrium at `p` with any beliefs. -/
theorem re35Pool_necessary (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {p : ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) : RE35PoolCond a b d cL cH δ p := by
  intro t
  have h := re35Mix_dev_bound (t := t) hb hd hc hδ hm hE (Finset.mem_singleton_self p) zero_lt_one
  rwa [re35Pool_mean, re35Pool_mu hE.1, re35ExpCost_half] at h

/-- Sufficiency of `RE35PoolCond`: pooling at `p` with the pessimistic beliefs is an
equilibrium. -/
theorem re35Pool_sufficient (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) {p : ℝ}
    (h : RE35PoolCond a b d cL cH δ p) :
    IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) (re35PoolBel p) := by
  have hp : re35PoolBel p p = 1 / 2 := by simp [re35PoolBel]
  refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨⟨fun _ _ => zero_le_one, fun t => by simp,
    fun q => ?_, fun q hq => ?_⟩, ?_⟩
  · simp only [re35PoolBel]
    split_ifs <;> norm_num
  · rw [Finset.mem_singleton.1 hq, hp]
    norm_num
  · intro t p' hp' _ q
    rw [Finset.mem_singleton.1 hp', re35Pool_mean, hp, re35ExpCost_half]
    by_cases hq : q = p
    · rw [hq, hp, re35ExpCost_half]
    · have h1 : re35PoolBel p q = 1 := by simp [re35PoolBel, hq]
      rw [h1, re35ExpCost_one, re35R_sq' hb, re35R_sq' hb]
      have := h t
      nlinarith [sq_nonneg (q - saiBR a b d (saiCost cL cH t) p)]

/-- **Review Exercise 35(ii)**, pooling equilibria, characterisation. Pooling at `p` is an
equilibrium for SOME beliefs iff it is one for the most pessimistic beliefs `re35PoolBel p` iff
`RE35PoolCond` holds: for both types, `b (p − BR_t(p))² ≤ δ (G_t(c̄) − G_t(c_L))`. -/
theorem review_exercise_35_ii_pool_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL ≤ cH)
    (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) (p : ℝ) :
    ((∃ μ, IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) ↔ RE35PoolCond a b d cL cH δ p) ∧
      (IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) (re35PoolBel p) ↔
        RE35PoolCond a b d cL cH δ p) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  exact ⟨⟨fun ⟨_, hE⟩ => re35Pool_necessary hb hd hc hδ hm hE,
      fun h => ⟨_, re35Pool_sufficient hb hd h⟩⟩,
    ⟨re35Pool_necessary hb hd hc hδ hm, re35Pool_sufficient hb hd⟩⟩

/-- The pooling inequality in terms of `u = (2b − d) p − a − b c = 2b (p − BR_c(p))`. -/
theorem re35Pool_u_iff (hb : 0 < b) (p c K : ℝ) :
    b * (p - saiBR a b d c p) ^ 2 ≤ K ↔ ((2 * b - d) * p - a - b * c) ^ 2 ≤ 4 * b * K := by
  have e : b * (p - saiBR a b d c p) ^ 2 = ((2 * b - d) * p - a - b * c) ^ 2 / (4 * b) := by
    unfold saiBR; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Review Exercise 35(ii)**, existence of pooling equilibria: some pooling equilibrium exists
iff `b (c_H − c_L) ≤ √(4bδΔ_L) + √(4bδΔ_H)`, `Δ_t = G_t(c̄) − G_t(c_L)` the value to type `t` of
the prior reputation over the worst one (the two intervals of admissible pooling prices, centred
at `(a + b c_t)/(2b − d)`, overlap). -/
theorem review_exercise_35_ii_pool_exists_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL ≤ cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (∃ p μ, IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) ↔
      b * (cH - cL) ≤
        √(4 * b * (δ * (re35G a b d cL ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d cL cL ((cL + cH) / 2)))) +
        √(4 * b * (δ * (re35G a b d cH ((cL + cH) / 2) ((cL + cH) / 2) -
          re35G a b d cH cL ((cL + cH) / 2)))) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hcm : cL ≤ (cL + cH) / 2 := by linarith
  have gL := re35G_mono hb hd hc hm true le_rfl hcm
  have gH := re35G_mono hb hd hc hm false le_rfl hcm
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at gL gH
  set KL := 4 * b * (δ * (re35G a b d cL ((cL + cH) / 2) ((cL + cH) / 2) -
    re35G a b d cL cL ((cL + cH) / 2)))
  set KH := 4 * b * (δ * (re35G a b d cH ((cL + cH) / 2) ((cL + cH) / 2) -
    re35G a b d cH cL ((cL + cH) / 2)))
  have hKL : 0 ≤ KL := mul_nonneg (by positivity) (mul_nonneg hδ (by linarith))
  have hKH : 0 ≤ KH := mul_nonneg (by positivity) (mul_nonneg hδ (by linarith))
  constructor
  · rintro ⟨p, μ, hE⟩
    have hcond := re35Pool_necessary hb hd hc hδ hm hE
    have h1 := hcond true
    have h2 := hcond false
    simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    rw [re35Pool_u_iff hb] at h1 h2
    have a1 := Real.abs_le_sqrt h1
    have a2 := Real.abs_le_sqrt h2
    have e : ((2 * b - d) * p - a - b * cL) - ((2 * b - d) * p - a - b * cH) = b * (cH - cL) := by
      ring
    linarith [le_abs_self ((2 * b - d) * p - a - b * cL),
      neg_abs_le ((2 * b - d) * p - a - b * cH)]
  · intro h
    set D := b * (cH - cL)
    have hD : 0 ≤ D := mul_nonneg hb.le (by linarith)
    set uH := -min (√KH) D
    have h2bd : 0 < 2 * b - d := by linarith
    refine ⟨(uH + a + b * cH) / (2 * b - d), _, re35Pool_sufficient hb hd (fun t => ?_)⟩
    have eH : (2 * b - d) * ((uH + a + b * cH) / (2 * b - d)) - a - b * cH = uH := by
      field_simp; ring
    have eL : (2 * b - d) * ((uH + a + b * cH) / (2 * b - d)) - a - b * cL = uH + D := by
      field_simp; ring
    have sL := Real.sq_sqrt hKL
    have sH := Real.sq_sqrt hKH
    have r0 := Real.sqrt_nonneg KH
    have r1 := Real.sqrt_nonneg KL
    have m1 := min_le_left (√KH) D
    have m2 := min_le_right (√KH) D
    have m0 : 0 ≤ min (√KH) D := le_min r0 hD
    cases t
    · simp only [saiCost, Bool.false_eq_true, ↓reduceIte]
      rw [re35Pool_u_iff hb, eH]
      nlinarith
    · simp only [saiCost, ↓reduceIte]
      rw [re35Pool_u_iff hb, eL]
      have hup : uH + D ≤ √KL := by
        rcases le_total (√KH) D with hle | hle
        · rw [show uH = -√KH from by simp [uH, min_eq_left hle]]; linarith
        · rw [show uH = -D from by simp [uH, min_eq_right hle]]; linarith
      have hlo : 0 ≤ uH + D := by simp only [uH]; linarith
      nlinarith

/-- **Review Exercise 35(ii)**, a pooling equilibrium: `a = b = 1`, `d = 1/2`, `c_L = 0`,
`c_H = 1/10`, `δ = 1` (the parameters of `review_exercise_35_ii_distort_instance`): both types
charging `7/10` is an equilibrium with the pessimistic beliefs. -/
theorem review_exercise_35_ii_pool_instance :
    IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) 1 {7 / 10} (fun _ _ => 1) (re35PoolBel (7 / 10)) :=
  re35Pool_sufficient (by norm_num) (by norm_num) (fun t => by
    cases t <;> norm_num [re35G, saiProfit, saiBR, re35P2, saiCost])

/-- **Review Exercise 35(ii)**, nonexistence of pooling equilibria: with `a = b = 1`, `d = 1/2`,
`c_L = 0`, `c_H = 1/2`, `δ = 1` (the parameters of `review_exercise_35_ii_one_period_instance`)
there is no pooling equilibrium at any price with any beliefs. -/
theorem review_exercise_35_ii_no_pool_instance :
    ¬ ∃ p μ, IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 2) 1 {p} (fun _ _ => 1) μ := by
  rintro ⟨p, μ, hE⟩
  have hc := re35Pool_necessary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [re35X, re35P2]) hE
  have h1 := hc true
  have h2 := hc false
  norm_num [re35G, saiProfit, saiBR, re35P2, saiCost] at h1 h2
  nlinarith [sq_nonneg (3 * p / 2 - 5 / 4)]

/-! ### (c) The intuitive criterion -/

/-- **The Cho-Kreps intuitive criterion** (MWG (13.AA.4), Cho and Kreps 1987) for the
first-period signalling of Review Exercise 35(ii), with two types. At an off-path price `q`
(played by no type): if `q` is equilibrium-dominated for the low type (it earns less than its
equilibrium payoff, at the price `pL` it plays, under EVERY belief `ν ∈ [0, 1]`), the belief
after `q` must be concentrated on the high type (`ν = 0`), and the high type must then not gain
over its equilibrium payoff (at the price `pH` it plays); and symmetrically with the types
exchanged. (With two types, the cases in which `q` is equilibrium-dominated for both types or for
neither impose nothing beyond the perfect Bayesian equilibrium conditions.) -/
def RE35Intuitive (a b d cL cH δ : ℝ) (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ) : Prop :=
  ∀ q, (∀ t, q ∈ S → σ t q = 0) → ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S σ μ true q ν <
        re35MixPay a b d cL cH δ S σ μ true pL (μ pL)) →
      re35MixPay a b d cL cH δ S σ μ false q 0 ≤
        re35MixPay a b d cL cH δ S σ μ false pH (μ pH)) ∧
    ((∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S σ μ false q ν <
        re35MixPay a b d cL cH δ S σ μ false pH (μ pH)) →
      re35MixPay a b d cL cH δ S σ μ true q 1 ≤
        re35MixPay a b d cL cH δ S σ μ true pL (μ pL))

/-- The intuitive criterion in the reduced problem: since the best belief for every type is
"high cost" (`re35R_mono`), `q` is equilibrium-dominated for a type iff its reduced payoff at
`q` with reputation `c_H` is below its equilibrium payoff. -/
theorem re35Intuitive_iff (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (h : RE35MixProfile S σ μ) :
    RE35Intuitive a b d cL cH δ S σ μ ↔ ∀ q, (∀ t, q ∈ S → σ t q = 0) →
      ∀ pL ∈ S, 0 < σ true pL → ∀ pH ∈ S, 0 < σ false pH →
      (re35R a b d cL cH δ (re35MixMean S σ) true q cH <
          re35R a b d cL cH δ (re35MixMean S σ) true pL (saiExpCost (μ pL) cL cH) →
        re35R a b d cL cH δ (re35MixMean S σ) false q cH ≤
          re35R a b d cL cH δ (re35MixMean S σ) false pH (saiExpCost (μ pH) cL cH)) ∧
      (re35R a b d cL cH δ (re35MixMean S σ) false q cH <
          re35R a b d cL cH δ (re35MixMean S σ) false pH (saiExpCost (μ pH) cL cH) →
        re35R a b d cL cH δ (re35MixMean S σ) true q cL ≤
          re35R a b d cL cH δ (re35MixMean S σ) true pL (saiExpCost (μ pL) cL cH)) := by
  have hdom : ∀ t q p, (∀ ν, 0 ≤ ν → ν ≤ 1 → re35MixPay a b d cL cH δ S σ μ t q ν <
      re35MixPay a b d cL cH δ S σ μ t p (μ p)) ↔
      re35R a b d cL cH δ (re35MixMean S σ) t q cH <
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    simp only [re35MixPay_eq hb hd h]
    constructor
    · intro H
      have := H 0 le_rfl zero_le_one
      rw [re35ExpCost_zero] at this
      linarith
    · intro H ν h0 h1
      have hmem := re35ExpCost_mem hc h0 h1
      have := re35R_mono (δ := δ) hb hd hc hδ hm (re35MixMean S σ) t q hmem.1 hmem.2
      linarith
  have e0 : ∀ t q p, re35MixPay a b d cL cH δ S σ μ t q 0 ≤
      re35MixPay a b d cL cH δ S σ μ t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S σ) t q cH ≤
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h, re35ExpCost_zero]
    constructor <;> intro H <;> linarith
  have e1 : ∀ t q p, re35MixPay a b d cL cH δ S σ μ t q 1 ≤
      re35MixPay a b d cL cH δ S σ μ t p (μ p) ↔
      re35R a b d cL cH δ (re35MixMean S σ) t q cL ≤
        re35R a b d cL cH δ (re35MixMean S σ) t p (saiExpCost (μ p) cL cH) := by
    intro t q p
    rw [re35MixPay_eq hb hd h, re35MixPay_eq hb hd h, re35ExpCost_one]
    constructor <;> intro H <;> linarith
  unfold RE35Intuitive
  simp only [hdom, e0, e1]

/-- In every equilibrium the second clause of the intuitive criterion holds (the low type cannot
gain with the worst reputation). -/
theorem re35Mix_clause2 (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) (q : ℝ) {pL : ℝ} (hpL : pL ∈ S)
    (hσ : 0 < σ true pL) :
    re35R a b d cL cH δ (re35MixMean S σ) true q cL ≤
      re35R a b d cL cH δ (re35MixMean S σ) true pL (saiExpCost (μ pL) cL cH) := by
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hmem := re35ExpCost_mem hc (h.2.2.1 q).1 (h.2.2.1 q).2
  exact (re35R_mono hb hd hc hδ hm _ true q le_rfl hmem.1).trans (hIC true pL hpL hσ q)

/-- `κ(c) = δ e (c_H − c)/(2b)`: the low type's extra gain (per unit of `c_H − c_L`) from moving
the reputation from `c` to `c_H`. -/
noncomputable def re35Kap (b d cH δ c : ℝ) : ℝ := δ * re35E b d * (cH - c) / (2 * b)

/-- `Y(c) = (X_H(c_H) + X_H(c))/(2b)`: the high type's average second-period margin between
reputations `c` and `c_H`. -/
noncomputable def re35Y (a b d cL cH c : ℝ) : ℝ :=
  (re35X a b d cL cH cH cH + re35X a b d cL cH c cH) / (2 * b)

/-- The payoff changes from `(p, c)` to `(q, c_H)` for both types, in terms of the high type's
distortions `x = p − BR_H(m)`, `y = q − BR_H(m)`: for the high type `b (x² + κY − y²)`, for the
low type `b (x² + κY − y² + (c_H − c_L)(x + κ − y))`. -/
theorem re35R_shared_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (m p q c : ℝ) :
    re35R a b d cL cH δ m false q cH - re35R a b d cL cH δ m false p c =
        b * ((p - saiBR a b d cH m) ^ 2 + re35Kap b d cH δ c * re35Y a b d cL cH c -
          (q - saiBR a b d cH m) ^ 2) ∧
      re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true p c =
        b * ((p - saiBR a b d cH m) ^ 2 + re35Kap b d cH δ c * re35Y a b d cL cH c -
          (q - saiBR a b d cH m) ^ 2 + (cH - cL) * ((p - saiBR a b d cH m) +
            re35Kap b d cH δ c - (q - saiBR a b d cH m))) := by
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd c cH cH
  have hs' := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) cH
  have hs'' := re35X_true_false (a := a) (b := b) (d := d) (cL := cL) (cH := cH) c
  have hBR := re35BR_sub (a := a) (d := d) (cL := cL) (cH := cH) hb m
  rw [re35R_sq hb, re35R_sq hb, re35R_sq hb, re35R_sq hb]
  simp only [saiCost, ↓reduceIte, Bool.false_eq_true]
  have hX : re35X a b d cL cH cH cH = re35X a b d cL cH c cH + re35E b d * (cH - c) := by
    linarith
  unfold re35Kap re35Y
  rw [hBR, hs', hs'', hX]
  constructor <;> field_simp <;> ring

/-- **Review Exercise 35(ii)**, the intuitive criterion against shared prices. If an equilibrium
passes the intuitive criterion, every price `p` played by both types (with posterior mean cost
`c`) satisfies `Y(c) ≤ 2x + κ(c)`, `x = p − BR_H(m)` the high type's distortion. Otherwise a
price slightly above the low type's indifference point at reputation `c_H` is
equilibrium-dominated for the low type but profitable for the high type. -/
theorem review_exercise_35_ii_shared_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ S σ μ)
    (hI : RE35Intuitive a b d cL cH δ S σ μ) {p : ℝ} (hp : p ∈ S) (hL : 0 < σ true p)
    (hH : 0 < σ false p) :
    re35Y a b d cL cH (saiExpCost (μ p) cL cH) ≤
      2 * (p - saiBR a b d cH (re35MixMean S σ)) + re35Kap b d cH δ (saiExpCost (μ p) cL cH) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, _⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  set m := re35MixMean S σ
  set c := saiExpCost (μ p) cL cH with hcdef
  by_contra hlt
  push Not at hlt
  have hμ := re35Mix_shared_mu h hp hL hH
  have hcL : cL ≤ c := (re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2).1
  have hcH : c < cH := by rw [hcdef]; unfold saiExpCost; nlinarith
  have he := re35E_pos hb hd hd0
  have hκ : 0 < re35Kap b d cH δ c := by
    unfold re35Kap; exact div_pos (mul_pos (mul_pos hδ he) (by linarith)) (by linarith)
  have hY : 0 ≤ re35Y a b d cL cH c := by
    unfold re35Y
    have h1 := re35X_nonneg hb hd hc.le hm hc.le false
    have h2 := re35X_nonneg hb hd hc.le hm hcL false
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h1 h2
    positivity
  set x := p - saiBR a b d cH m
  set κ := re35Kap b d cH δ c
  set Y := re35Y a b d cL cH c
  set ρ := √(x ^ 2 + κ * Y)
  have hρ2 : ρ ^ 2 = x ^ 2 + κ * Y := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hxk : (x + κ) ^ 2 < ρ ^ 2 := by rw [hρ2]; nlinarith
  have hxρ : |x + κ| < ρ := abs_lt_of_sq_lt_sq hxk hρ0
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hxρ
  have hγ : 0 < ρ - (x + κ) := by linarith [le_abs_self (x + κ)]
  set γ := ρ - (x + κ)
  set Δ := cH - cL
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hden : 0 < 2 * ρ + Δ := by linarith
  set ε := min ρ (Δ * γ / (2 * ρ + Δ)) / 2
  have hε0 : 0 < ε := by
    have : 0 < min ρ (Δ * γ / (2 * ρ + Δ)) := lt_min hρpos (div_pos (mul_pos hΔ hγ) hden)
    simp only [ε]; linarith
  have hερ : ε ≤ ρ / 2 := by
    have := min_le_left ρ (Δ * γ / (2 * ρ + Δ)); simp only [ε]; linarith
  have hεγ : ε * (2 * ρ + Δ) ≤ Δ * γ / 2 := by
    have h1 := min_le_right ρ (Δ * γ / (2 * ρ + Δ))
    have h2 : Δ * γ / (2 * ρ + Δ) * (2 * ρ + Δ) = Δ * γ := div_mul_cancel₀ _ hden.ne'
    have h3 : ε ≤ Δ * γ / (2 * ρ + Δ) / 2 := by simp only [ε]; linarith
    nlinarith
  set q := saiBR a b d cH m + (ρ - ε)
  obtain ⟨eH, eL⟩ := re35R_shared_eq (δ := δ) (a := a) (cL := cL) (cH := cH) hb hd m p q c
  have hqy : q - saiBR a b d cH m = ρ - ε := by simp only [q]; ring
  rw [hqy] at eH eL
  have hRH : re35R a b d cL cH δ m false p c < re35R a b d cL cH δ m false q cH := by
    have : 0 < b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2) := by
      apply mul_pos hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 = ε * (2 * ρ - ε) := by ring
      rw [e]
      exact mul_pos hε0 (by linarith)
    linarith
  have hRL : re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true p c := by
    have : b * ((p - saiBR a b d cH m) ^ 2 + κ * Y - (ρ - ε) ^ 2 +
        Δ * ((p - saiBR a b d cH m) + κ - (ρ - ε))) < 0 := by
      apply mul_neg_of_pos_of_neg hb
      have : (p - saiBR a b d cH m) ^ 2 + κ * Y = ρ ^ 2 := hρ2.symm
      rw [this]
      have : (p - saiBR a b d cH m) + κ = ρ - γ := by simp only [γ, x]; ring
      rw [this]
      have e : ρ ^ 2 - (ρ - ε) ^ 2 + Δ * (ρ - γ - (ρ - ε)) = ε * (2 * ρ + Δ) - ε ^ 2 - Δ * γ := by
        ring
      rw [e]
      have h1 := sq_nonneg ε
      have h2 := mul_pos hΔ hγ
      linarith
    linarith
  have hLq : q ∈ S → σ true q = 0 := by
    intro hqS
    by_contra hne
    have hpos : 0 < σ true q := lt_of_le_of_ne (h.1 true q) (Ne.symm hne)
    have hind := re35Mix_indiff hb hd hE hqS hpos hp hL
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 q).1 (h.2.2.1 q).2
    have := re35R_mono (δ := δ) hb hd hc.le hδ.le hm m true q hmem.1 hmem.2
    linarith
  have hoff : ∀ t, q ∈ S → σ t q = 0 := by
    intro t hqS
    cases t
    · by_contra hne
      have hpos : 0 < σ false q := lt_of_le_of_ne (h.1 false q) (Ne.symm hne)
      have hind := re35Mix_indiff hb hd hE hqS hpos hp hH
      rw [re35Mix_high_only_mu h hqS (hLq hqS) hpos, re35ExpCost_zero] at hind
      linarith
    · exact hLq hqS
  have := (((re35Intuitive_iff hb hd hc.le hδ.le hm h).1 hI) q hoff p hp hL p hp hH).1 hRL
  linarith

/-- **Review Exercise 35(ii)**, the intuitive criterion and pooling: a pooling equilibrium at `p`
passes the intuitive criterion iff `Y(c̄) ≤ 2 (p − BR_H(p)) + κ(c̄)`. -/
theorem review_exercise_35_ii_pool_intuitive_iff (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH) {p : ℝ}
    {μ : ℝ → ℝ} (hE : IsRE35MixPBE a b d cL cH δ {p} (fun _ _ => 1) μ) :
    RE35Intuitive a b d cL cH δ {p} (fun _ _ => 1) μ ↔
      re35Y a b d cL cH ((cL + cH) / 2) ≤
        2 * (p - saiBR a b d cH p) + re35Kap b d cH δ ((cL + cH) / 2) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hμ := re35Pool_mu hE.1
  constructor
  · intro hI
    have := review_exercise_35_ii_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hE hI
      (Finset.mem_singleton_self p) zero_lt_one zero_lt_one
    rwa [hμ, re35ExpCost_half, re35Pool_mean] at this
  · intro hcond
    rw [re35Intuitive_iff hb hd hc.le hδ.le hm hE.1]
    intro q _ pL hpL _ pH hpH _
    rw [Finset.mem_singleton.1 hpL, Finset.mem_singleton.1 hpH, hμ, re35ExpCost_half,
      re35Pool_mean]
    refine ⟨fun hlt => ?_, fun _ => ?_⟩
    · by_contra hgt
      push Not at hgt
      obtain ⟨eH, eL⟩ := re35R_shared_eq (δ := δ) (a := a) (cL := cL) (cH := cH) hb hd p p q
        ((cL + cH) / 2)
      have hκ : 0 ≤ re35Kap b d cH δ ((cL + cH) / 2) := by
        unfold re35Kap
        exact div_nonneg (mul_nonneg (mul_nonneg hδ.le (re35E_nonneg hb hd)) (by linarith))
          (by linarith)
      have hY : 0 ≤ re35Y a b d cL cH ((cL + cH) / 2) := by
        unfold re35Y
        have h1 := re35X_nonneg hb hd hc.le hm hc.le false
        have h2 := re35X_nonneg hb hd hc.le hm (c' := (cL + cH) / 2) (by linarith) false
        simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h1 h2
        positivity
      set x := p - saiBR a b d cH p
      set y := q - saiBR a b d cH p
      set κ := re35Kap b d cH δ ((cL + cH) / 2)
      set Y := re35Y a b d cL cH ((cL + cH) / 2)
      have h1 : y ^ 2 < x ^ 2 + κ * Y := by nlinarith
      have h2 : x ^ 2 + κ * Y ≤ (x + κ) ^ 2 := by nlinarith
      have h3 : 0 ≤ x + κ := by nlinarith
      have h4 : y < x + κ := by
        have := abs_lt_of_sq_lt_sq (lt_of_lt_of_le h1 h2) h3
        linarith [le_abs_self y]
      have : 0 < b * (x ^ 2 + κ * Y - y ^ 2 + (cH - cL) * (x + κ - y)) := by
        apply mul_pos hb
        nlinarith
      linarith
    · have := re35Mix_clause2 hb hd hc.le hδ.le hm hE q (Finset.mem_singleton_self p) zero_lt_one
      rwa [hμ, re35ExpCost_half, re35Pool_mean] at this

/-! ### (c) Single crossing and the least-cost separating equilibrium -/

/-- **The single-crossing condition used for the selection.** Single crossing fails globally in
this model: being taken for high cost raises the rival's second-period price, which is worth more
to the LOW type (its margin is larger), so the two types' indifference curves in (price,
reputation) can cross twice (`re35R_diff`: the difference of payoffs is affine). The condition:
at every interior reputation `c ∈ [c_L, c_H)` and every distortion `x` of the high type that is
compatible with equilibrium (`b x² ≤ δ (G_H(c) − G_H(c_L))`, `re35Mix_dev_bound`),
`2x + κ(c) < Y(c)` (the high type's indifference curve is the flatter one where it matters). -/
def RE35SC (a b d cL cH δ : ℝ) : Prop :=
  ∀ c, cL ≤ c → c < cH → ∀ x, b * x ^ 2 ≤ δ * (re35G a b d cH c ((cL + cH) / 2) -
      re35G a b d cH cL ((cL + cH) / 2)) →
    2 * x + re35Kap b d cH δ c < re35Y a b d cL cH c

/-- A checkable sufficient condition for `RE35SC`: `κ(c_L) < Y(c_L)` and
`4δ (G_H(c_H) − G_H(c_L)) < b (Y(c_L) − κ(c_L))²`. -/
theorem re35SC_of (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH)
    (h1 : re35Kap b d cH δ cL < re35Y a b d cL cH cL)
    (h2 : 4 * (δ * (re35G a b d cH cH ((cL + cH) / 2) - re35G a b d cH cL ((cL + cH) / 2))) <
      b * (re35Y a b d cL cH cL - re35Kap b d cH δ cL) ^ 2) :
    RE35SC a b d cL cH δ := by
  intro c hc1 hc2 x hx
  have gm := re35G_mono hb hd hc hm false hc1 hc2.le
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at gm
  have h3 : b * (2 * x) ^ 2 < b * (re35Y a b d cL cH cL - re35Kap b d cH δ cL) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left gm hδ]
  have h4 := lt_of_mul_lt_mul_left h3 hb.le
  have h5 : 2 * x < re35Y a b d cL cH cL - re35Kap b d cH δ cL := by
    have := abs_lt_of_sq_lt_sq h4 (by linarith)
    linarith [le_abs_self (2 * x)]
  have hs := re35X_sub (cL := cL) (cH := cH) (a := a) hd cL c cH
  have he := re35E_nonneg hb hd
  have hXc : re35X a b d cL cH c cH = re35X a b d cL cH cL cH + re35E b d * (c - cL) := by
    linarith
  have key : re35Y a b d cL cH c - re35Kap b d cH δ c -
      (re35Y a b d cL cH cL - re35Kap b d cH δ cL) =
      re35E b d * (c - cL) * (1 + δ) / (2 * b) := by
    unfold re35Y re35Kap
    rw [hXc]
    field_simp
    ring
  have : 0 ≤ re35E b d * (c - cL) * (1 + δ) / (2 * b) :=
    div_nonneg (mul_nonneg (mul_nonneg he (by linarith)) (by linarith)) (by linarith)
  linarith

/-- The least-cost distance between the two types' prices: `max((c_H − c_L)/2, s)`,
`s = √(δ (G_L(c_H) − G_L(c_L))/b)` the distance at which the low type is indifferent between its
best response revealed and mimicking. -/
noncomputable def re35Gap (a b d cL cH δ : ℝ) : ℝ :=
  max ((cH - cL) / 2)
    √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)

/-- The low type's price in the least-cost separating equilibrium,
`(a + b c_L + d·gap/2)/(2b − d)` (its one-period best response to the mean price). -/
noncomputable def re35LCL (a b d cL cH δ : ℝ) : ℝ :=
  (a + b * cL + d * re35Gap a b d cL cH δ / 2) / (2 * b - d)

/-- The high type's price in the least-cost separating equilibrium: `re35LCL + gap`. -/
noncomputable def re35LCH (a b d cL cH δ : ℝ) : ℝ :=
  re35LCL a b d cL cH δ + re35Gap a b d cL cH δ

/-- The high type's incentive constraint in the least-cost separating profile: its distortion
`gap − (c_H − c_L)/2` from the one-period best response is worth the reputation. -/
def RE35HIC (a b d cL cH δ : ℝ) : Prop :=
  b * (re35Gap a b d cL cH δ - (cH - cL) / 2) ^ 2 ≤
    δ * (re35G a b d cH cH ((cL + cH) / 2) - re35G a b d cH cL ((cL + cH) / 2))

/-- If the high type's price `qL + z` is feasible (`s² ≤ z²`) and beats every price that is
equilibrium-dominated for the low type (`s² < w²`), then `z = max(h, s)`. -/
theorem re35_gap_eq {h s z : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hz : s ^ 2 ≤ z ^ 2)
    (hIC : ∀ w, s ^ 2 < w ^ 2 → (z - h) ^ 2 ≤ (w - h) ^ 2) : z = max h s := by
  rcases lt_or_ge s h with hsh | hsh
  · have h1 := hIC h (by nlinarith)
    rw [max_eq_left hsh.le]
    have : (z - h) ^ 2 = 0 := le_antisymm (by simpa using h1) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  · rw [max_eq_right hsh]
    have hle : (z - h) ^ 2 ≤ (s - h) ^ 2 := by
      by_contra hlt
      push Not at hlt
      set g := (z - h) ^ 2 - (s - h) ^ 2
      have hg : 0 < g := by simp only [g]; linarith
      have hC : 0 < 2 * (s - h) + 1 := by linarith
      set ε := min 1 (g / (2 * (2 * (s - h) + 1)))
      have hε0 : 0 < ε := lt_min one_pos (div_pos hg (by linarith))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hεg : ε * (2 * (s - h) + 1) ≤ g / 2 := by
        have h1 := min_le_right 1 (g / (2 * (2 * (s - h) + 1)))
        have h2 : g / (2 * (2 * (s - h) + 1)) * (2 * (s - h) + 1) = g / 2 := by
          field_simp
        nlinarith
      have h1 := hIC (s + ε) (by nlinarith)
      nlinarith
    have habs : s ≤ |z| := by
      have := sq_le_sq.1 hz
      rwa [abs_of_nonneg hs] at this
    rcases le_abs'.1 habs with hz' | hz'
    · nlinarith
    · nlinarith

/-- The least-cost price beats every price that is equilibrium-dominated for the low type. -/
theorem re35_gap_le {h s w : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hw : s ^ 2 < w ^ 2) :
    (max h s - h) ^ 2 ≤ (w - h) ^ 2 := by
  rcases le_total s h with hsh | hsh
  · rw [max_eq_left hsh, sub_self]
    simpa using sq_nonneg (w - h)
  · rw [max_eq_right hsh]
    have := sq_lt_sq.1 hw
    rw [abs_of_nonneg hs] at this
    rcases lt_abs.1 this with hw' | hw'
    · nlinarith
    · nlinarith

/-- The low type's payoff change from `(qL, c_L)`, `qL` its one-period best response, to
`(q, c_H)`: `b (s² − (q − qL)²)`. -/
theorem re35_low_eq (hb : 0 < b) (m q : ℝ) :
    re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true (saiBR a b d cL m) cL =
      b * (δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b -
        (q - saiBR a b d cL m) ^ 2) := by
  rw [re35R_sq' hb, re35R_sq' hb]
  simp only [saiCost, ↓reduceIte]
  field_simp
  ring

/-- **Review Exercise 35(ii)**, the intuitive criterion among separating outcomes (no single
crossing needed). In every equilibrium passing the intuitive criterion in which no price is
played by both types, the low type charges `re35LCL` and the high type `re35LCH`, each with
probability one, and `RE35HIC` holds: the criterion selects the least-cost separating
equilibrium among all separating ones. -/
theorem review_exercise_35_ii_intuitive_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) (hI : RE35Intuitive a b d cL cH δ S σ μ)
    (hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0) :
    re35LCL a b d cL cH δ ∈ S ∧ re35LCH a b d cL cH δ ∈ S ∧ σ true (re35LCL a b d cL cH δ) = 1 ∧
      σ false (re35LCH a b d cL cH δ) = 1 ∧ RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, hIC⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  have hLp : ∀ p ∈ S, 0 < σ true p → p = saiBR a b d cL (re35MixMean S σ) := fun p hp hL =>
    review_exercise_35_ii_low_only hb hd hc.le hδ hm hE hp hL (hns p hp hL)
  set m := re35MixMean S σ with hmdef
  set qL := saiBR a b d cL m with hqLdef
  -- the low type plays `qL` for sure
  have hL0 : ∀ p ∈ S, p ≠ qL → σ true p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hLp p hp (hpos true p h0))
  have hqLS : qL ∈ S := by
    by_contra hq
    have := h.2.1 true
    rw [Finset.sum_eq_zero (fun p hp => hL0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσL : σ true qL = 1 := by
    have := h.2.1 true
    rwa [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => hL0 p hp hne)] at this
  have hσLpos : 0 < σ true qL := by rw [hσL]; norm_num
  have hμL : μ qL = 1 := re35Mix_low_only_mu h hqLS hσLpos (hns qL hqLS hσLpos)
  -- the high type plays `qL + gap` for sure
  have hBRH : saiBR a b d cH m = qL + (cH - cL) / 2 := re35BR_sub hb m
  have hGL := re35G_mono hb hd hc.le hm true le_rfl hc.le
  simp only [saiCost, ↓reduceIte] at hGL
  set s := √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)
    with hsdef
  have hs2 : s ^ 2 =
      δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ (by linarith)) hb.le)
  have eL : ∀ q, re35R a b d cL cH δ m true q cH - re35R a b d cL cH δ m true qL cL =
      b * (s ^ 2 - (q - qL) ^ 2) := by
    intro q
    rw [hs2]
    exact re35_low_eq hb m q
  have hgapS : ∀ p ∈ S, 0 < σ false p → p = qL + re35Gap a b d cL cH δ := by
    intro p hp hH
    have hLp0 : σ true p = 0 := by
      by_contra h0
      have := hns p hp (hpos true p h0)
      linarith
    have hμp := re35Mix_high_only_mu h hp hLp0 hH
    have hf := hIC true qL hqLS hσLpos p
    rw [hμp, hμL, re35ExpCost_zero, re35ExpCost_one] at hf
    have hic : ∀ q, re35R a b d cL cH δ m true q cH < re35R a b d cL cH δ m true qL cL →
        re35R a b d cL cH δ m false q cH ≤ re35R a b d cL cH δ m false p cH := by
      intro q hq
      by_cases hoff : ∀ t, q ∈ S → σ t q = 0
      · have := (((re35Intuitive_iff hb hd hc.le hδ hm h).1 hI) q hoff qL hqLS hσLpos p hp
          hH).1
        rw [hμL, hμp, re35ExpCost_one, re35ExpCost_zero] at this
        exact this hq
      · push Not at hoff
        obtain ⟨t, hqS, hne⟩ := hoff
        cases t
        · have hHq := hpos false q hne
          have hLq0 : σ true q = 0 := by
            by_contra h0
            have := hns q hqS (hpos true q h0)
            linarith
          have hμq := re35Mix_high_only_mu h hqS hLq0 hHq
          have := re35Mix_indiff hb hd hE hqS hHq hp hH
          rw [hμq, hμp, re35ExpCost_zero] at this
          exact this.le
        · have := hLp q hqS (hpos true q hne)
          rw [this] at hq
          have := re35R_mono (δ := δ) hb hd hc.le hδ hm m true qL le_rfl hc.le
          linarith
    have hz : s ^ 2 ≤ (p - qL) ^ 2 := by
      have := eL p
      have : b * (s ^ 2 - (p - qL) ^ 2) ≤ b * 0 := by linarith
      have := le_of_mul_le_mul_left this hb
      linarith
    have hw : ∀ w, s ^ 2 < w ^ 2 → (p - qL - (cH - cL) / 2) ^ 2 ≤ (w - (cH - cL) / 2) ^ 2 := by
      intro w hw
      have h1 := eL (qL + w)
      have h2 := hic (qL + w) (by
        have : b * (s ^ 2 - (qL + w - qL) ^ 2) < 0 :=
          mul_neg_of_pos_of_neg hb (by ring_nf; nlinarith)
        linarith)
      rw [re35R_sq' hb, re35R_sq' hb] at h2
      simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at h2
      rw [hBRH] at h2
      have h3 : b * (p - (qL + (cH - cL) / 2)) ^ 2 ≤ b * (qL + w - (qL + (cH - cL) / 2)) ^ 2 := by
        linarith
      have h4 := le_of_mul_le_mul_left h3 hb
      have e1 : (p - (qL + (cH - cL) / 2)) ^ 2 = (p - qL - (cH - cL) / 2) ^ 2 := by ring
      have e2 : (qL + w - (qL + (cH - cL) / 2)) ^ 2 = (w - (cH - cL) / 2) ^ 2 := by ring
      linarith
    have := re35_gap_eq (by linarith) (Real.sqrt_nonneg _) hz hw
    unfold re35Gap
    rw [← hsdef]
    linarith
  set gap := re35Gap a b d cL cH δ with hgapdef
  have hgap0 : 0 < gap := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set qH := qL + gap with hqHdef
  have hH0 : ∀ p ∈ S, p ≠ qH → σ false p = 0 := fun p hp hne => by
    by_contra h0
    exact hne (hgapS p hp (hpos false p h0))
  have hqHS : qH ∈ S := by
    by_contra hq
    have := h.2.1 false
    rw [Finset.sum_eq_zero (fun p hp => hH0 p hp (fun e => hq (e ▸ hp)))] at this
    norm_num at this
  have hσH : σ false qH = 1 := by
    have := h.2.1 false
    rwa [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => hH0 p hp hne)] at this
  have hσHpos : 0 < σ false qH := by rw [hσH]; norm_num
  -- the mean price and the fixed point
  have hmean : m = (qL + qH) / 2 := by
    have e1 : ∑ p ∈ S, σ true p * p = qL := by
      rw [Finset.sum_eq_single_of_mem qL hqLS (fun p hp hne => by rw [hL0 p hp hne, zero_mul]),
        hσL, one_mul]
    have e2 : ∑ p ∈ S, σ false p * p = qH := by
      rw [Finset.sum_eq_single_of_mem qH hqHS (fun p hp hne => by rw [hH0 p hp hne, zero_mul]),
        hσH, one_mul]
    rw [hmdef]
    unfold re35MixMean
    rw [e1, e2]
  have hLC : qL = re35LCL a b d cL cH δ := by
    have hq : qL = saiBR a b d cL m := hqLdef
    rw [hmean, hqHdef] at hq
    unfold saiBR at hq
    unfold re35LCL
    rw [← hgapdef, eq_div_iff (by linarith)]
    field_simp at hq
    linarith
  have hLCH : qH = re35LCH a b d cL cH δ := by
    unfold re35LCH
    rw [← hLC, ← hgapdef]
  -- the high type's incentive constraint
  have hLqH : σ true qH = 0 := hL0 qH hqHS (by simp only [qH]; linarith)
  have hx := re35Mix_dev_bound (t := false) hb hd hc.le hδ hm hE hqHS hσHpos
  rw [re35Mix_high_only_mu h hqHS hLqH hσHpos, re35ExpCost_zero] at hx
  simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
  rw [← hmdef, hBRH] at hx
  refine ⟨hLC ▸ hqLS, hLCH ▸ hqHS, hLC ▸ hσL, hLCH ▸ hσH, ?_⟩
  unfold RE35HIC
  rw [← hgapdef]
  have e : qH - (qL + (cH - cL) / 2) = gap - (cH - cL) / 2 := by simp only [qH]; ring
  rwa [e] at hx

/-- **Review Exercise 35(ii)**, the selection. Under the single-crossing condition `RE35SC`
(with `d ≠ 0`, `δ > 0`, `c_L < c_H`), every symmetric equilibrium (possibly mixed) that passes the
intuitive criterion is the least-cost separating equilibrium: the low type charges `re35LCL`
and the high type `re35LCH`, each with probability one, and the least-cost profile satisfies the
high type's incentive constraint `RE35HIC`. Pooling, hybrid and all other separating
equilibria fail the criterion. -/
theorem review_exercise_35_ii_intuitive (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 < δ) (hd0 : d ≠ 0) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hSC : RE35SC a b d cL cH δ) {S : Finset ℝ} {σ : Bool → ℝ → ℝ} {μ : ℝ → ℝ}
    (hE : IsRE35MixPBE a b d cL cH δ S σ μ) (hI : RE35Intuitive a b d cL cH δ S σ μ) :
    re35LCL a b d cL cH δ ∈ S ∧ re35LCH a b d cL cH δ ∈ S ∧ σ true (re35LCL a b d cL cH δ) = 1 ∧
      σ false (re35LCH a b d cL cH δ) = 1 ∧ RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨h, -⟩ := (isRE35MixPBE_iff hb hd S σ μ).1 hE
  have hpos : ∀ t p, σ t p ≠ 0 → 0 < σ t p := fun t p hne =>
    lt_of_le_of_ne (h.1 t p) (Ne.symm hne)
  -- no price is played by both types
  have hns : ∀ p ∈ S, 0 < σ true p → σ false p = 0 := by
    intro p hp hL
    by_contra hne
    have hH := hpos false p hne
    have h1 := review_exercise_35_ii_shared_intuitive hb hd1 hd2 hc hδ hd0 hm hE hI hp hL hH
    have hμ := re35Mix_shared_mu h hp hL hH
    have hmem := re35ExpCost_mem hc.le (h.2.2.1 p).1 (h.2.2.1 p).2
    have hcH : saiExpCost (μ p) cL cH < cH := by unfold saiExpCost; nlinarith
    have hx := re35Mix_dev_bound (t := false) hb hd hc.le hδ.le hm hE hp hH
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    have := hSC _ hmem.1 hcH _ hx
    linarith
  exact review_exercise_35_ii_intuitive_sep hb hd1 hd2 hc hδ.le hm hE hI hns

/-- The least-cost separating strategies: the low type charges `re35LCL`, the high type
`re35LCH`. -/
noncomputable def re35LCSigma (a b d cL cH δ : ℝ) : Bool → ℝ → ℝ := fun t p =>
  if t then (if p = re35LCL a b d cL cH δ then 1 else 0)
  else (if p = re35LCH a b d cL cH δ then 1 else 0)

/-- The least-cost separating beliefs: high cost after `re35LCH`, low cost after every other
price (the most pessimistic beliefs). -/
noncomputable def re35LCBel (a b d cL cH δ : ℝ) : ℝ → ℝ := fun p =>
  if p = re35LCH a b d cL cH δ then 0 else 1

/-- The properties of the least-cost separating profile, at the mean price
`m = (re35LCL + re35LCH)/2`: the two prices differ; the low type's price is its one-period best
response; the low type does not mimic; `RE35HIC` is the high type's incentive constraint against
its best response with the worst reputation; and every price that is equilibrium-dominated for
the low type is worse for the high type than its own price. -/
theorem re35LC_facts (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (hc : cL < cH) (hδ : 0 ≤ δ)
    (hm : 0 ≤ re35X a b d cL cH cL cH) :
    re35LCL a b d cL cH δ ≠ re35LCH a b d cL cH δ ∧
    saiBR a b d cL ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) =
      re35LCL a b d cL cH δ ∧
    re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true
        (re35LCH a b d cL cH δ) cH ≤
      re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true
        (re35LCL a b d cL cH δ) cL ∧
    (RE35HIC a b d cL cH δ ↔
      re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false
          (saiBR a b d cH ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2)) cL ≤
        re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false
          (re35LCH a b d cL cH δ) cH) ∧
    ∀ q, re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true q cH <
        re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) true
          (re35LCL a b d cL cH δ) cL →
      re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false q cH ≤
        re35R a b d cL cH δ ((re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2) false
          (re35LCH a b d cL cH δ) cH := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  set gap := re35Gap a b d cL cH δ with hgapdef
  set qL := re35LCL a b d cL cH δ with hqLdef
  have hqH : re35LCH a b d cL cH δ = qL + gap := rfl
  rw [hqH]
  set s := √(δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b)
    with hsdef
  have hgs : s ≤ gap := le_max_right _ _
  have hgh : (cH - cL) / 2 ≤ gap := le_max_left _ _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hGL := re35G_mono hb hd hc.le hm true le_rfl hc.le
  simp only [saiCost, ↓reduceIte] at hGL
  have hs2 : s ^ 2 =
      δ * (re35G a b d cL cH ((cL + cH) / 2) - re35G a b d cL cL ((cL + cH) / 2)) / b :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hδ (by linarith)) hb.le)
  have hBRL : saiBR a b d cL ((qL + (qL + gap)) / 2) = qL := by
    obtain ⟨E, hE⟩ : ∃ E, E = 2 * b - d := ⟨_, rfl⟩
    have hE0 : E ≠ 0 := by rw [hE]; linarith
    rw [hqLdef]
    unfold saiBR re35LCL
    rw [← hgapdef, ← hE]
    field_simp
    rw [hE]
    ring
  have hBRH : saiBR a b d cH ((qL + (qL + gap)) / 2) = qL + (cH - cL) / 2 := by
    rw [re35BR_sub hb, hBRL]
  have eL : ∀ q, re35R a b d cL cH δ ((qL + (qL + gap)) / 2) true q cH -
      re35R a b d cL cH δ ((qL + (qL + gap)) / 2) true qL cL = b * (s ^ 2 - (q - qL) ^ 2) := by
    intro q
    have := re35_low_eq (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
      ((qL + (qL + gap)) / 2) q
    rw [hBRL] at this
    rw [this, hs2]
  have eH : ∀ q c, re35R a b d cL cH δ ((qL + (qL + gap)) / 2) false q c =
      (a + d * ((qL + (qL + gap)) / 2) - b * cH) ^ 2 / (4 * b) -
        b * (q - (qL + (cH - cL) / 2)) ^ 2 +
        δ * re35G a b d cH c ((cL + cH) / 2) := by
    intro q c
    rw [re35R_sq' hb]
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte]
    rw [hBRH]
  refine ⟨by linarith, hBRL, ?_, ?_, fun q hq => ?_⟩
  · have h1 := eL (qL + gap)
    have h2 : s ^ 2 ≤ gap ^ 2 := pow_le_pow_left₀ hs0 hgs 2
    have e : (qL + gap - qL) ^ 2 = gap ^ 2 := by ring
    rw [e] at h1
    have : b * (s ^ 2 - gap ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
    linarith
  · unfold RE35HIC
    rw [← hgapdef, eH, eH, hBRH]
    constructor <;> intro H
    · have e : (qL + gap - (qL + (cH - cL) / 2)) ^ 2 = (gap - (cH - cL) / 2) ^ 2 := by ring
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, e]
      linarith
    · have e : (qL + gap - (qL + (cH - cL) / 2)) ^ 2 = (gap - (cH - cL) / 2) ^ 2 := by ring
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, e] at H
      linarith
  · have hw : s ^ 2 < (q - qL) ^ 2 := by
      have := eL q
      have : b * (s ^ 2 - (q - qL) ^ 2) < b * 0 := by linarith
      have := lt_of_mul_lt_mul_left this hb.le
      linarith
    have := re35_gap_le (h := (cH - cL) / 2) (by linarith) hs0 hw
    rw [eH, eH]
    have e1 : (q - (qL + (cH - cL) / 2)) ^ 2 = (q - qL - (cH - cL) / 2) ^ 2 := by ring
    have e2 : (qL + gap - (qL + (cH - cL) / 2)) ^ 2 = (gap - (cH - cL) / 2) ^ 2 := by ring
    have e3 : max ((cH - cL) / 2) s = gap := rfl
    rw [e3] at this
    rw [e1, e2]
    nlinarith

/-- **Review Exercise 35(ii)**, the least-cost separating equilibrium. The profile `re35LCSigma`
with the pessimistic beliefs `re35LCBel` is an equilibrium iff the high type's incentive
constraint `RE35HIC` holds, and then it passes the intuitive criterion (no single-crossing
condition is needed for this direction). -/
theorem review_exercise_35_ii_least_cost (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH) :
    (IsRE35MixPBE a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ) ∧
      RE35Intuitive a b d cL cH δ {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
        (re35LCSigma a b d cL cH δ) (re35LCBel a b d cL cH δ)) ↔ RE35HIC a b d cL cH δ := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨hne, hBRL, hmim, hHIC, hdom⟩ := re35LC_facts hb hd1 hd2 hc hδ hm
  have hne' : re35LCH a b d cL cH δ ≠ re35LCL a b d cL cH δ := fun e => hne e.symm
  have hmean : re35MixMean {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
      (re35LCSigma a b d cL cH δ) =
      (re35LCL a b d cL cH δ + re35LCH a b d cL cH δ) / 2 := by
    unfold re35MixMean re35LCSigma
    rw [Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [hne, hne', ↓reduceIte, Bool.false_eq_true]
    ring
  have hbel : ∀ q, q ≠ re35LCH a b d cL cH δ →
      saiExpCost (re35LCBel a b d cL cH δ q) cL cH = cL := by
    intro q hq
    simp only [re35LCBel, hq, ↓reduceIte, re35ExpCost_one]
  have hbelH : saiExpCost (re35LCBel a b d cL cH δ (re35LCH a b d cL cH δ)) cL cH = cH := by
    simp only [re35LCBel, ↓reduceIte, re35ExpCost_zero]
  have hσL : ∀ p, 0 < re35LCSigma a b d cL cH δ true p → p = re35LCL a b d cL cH δ := by
    intro p hp
    by_contra hpne
    simp [re35LCSigma, hpne] at hp
  have hσH : ∀ p, 0 < re35LCSigma a b d cL cH δ false p → p = re35LCH a b d cL cH δ := by
    intro p hp
    by_contra hpne
    simp [re35LCSigma, hpne] at hp
  have hσH1 : 0 < re35LCSigma a b d cL cH δ false (re35LCH a b d cL cH δ) := by simp [re35LCSigma]
  have hprof : RE35MixProfile {re35LCL a b d cL cH δ, re35LCH a b d cL cH δ}
      (re35LCSigma a b d cL cH δ)
      (re35LCBel a b d cL cH δ) := by
    refine ⟨fun t p => ?_, fun t => ?_, fun p => ?_, fun p hp => ?_⟩
    · cases t <;> simp only [re35LCSigma, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        norm_num
    · rw [Finset.sum_pair hne]
      cases t <;> simp [re35LCSigma, hne, hne']
    · simp only [re35LCBel]
      split_ifs <;> norm_num
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simp [re35LCBel, re35LCSigma, hne]
      · rw [Finset.mem_singleton.1 hp]
        simp [re35LCBel, re35LCSigma, hne']
  set qL := re35LCL a b d cL cH δ
  set qH := re35LCH a b d cL cH δ
  have hPBE : RE35HIC a b d cL cH δ →
      IsRE35MixPBE a b d cL cH δ {qL, qH} (re35LCSigma a b d cL cH δ)
        (re35LCBel a b d cL cH δ) := by
    intro hH
    refine (isRE35MixPBE_iff hb hd _ _ _).2 ⟨hprof, ?_⟩
    rw [hmean]
    intro t p _ hσ q
    cases t
    · rw [hσH p hσ, hbelH]
      by_cases hq : q = qH
      · rw [hq, hbelH]
      · rw [hbel q hq]
        exact (re35R_le_BR hb _ false q cL).trans (hHIC.1 hH)
    · rw [hσL p hσ, hbel qL hne]
      by_cases hq : q = qH
      · rw [hq, hbelH]
        exact hmim
      · rw [hbel q hq]
        have := re35R_le_BR (δ := δ) (cL := cL) (cH := cH) (a := a) (d := d) hb
          ((qL + qH) / 2) true q cL
        simp only [saiCost, ↓reduceIte] at this
        rwa [hBRL] at this
  constructor
  · rintro ⟨hE, _⟩
    have hx := re35Mix_dev_bound (t := false) hb hd hc.le hδ hm hE
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self qH)) hσH1
    rw [hmean, hbelH] at hx
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hx
    apply hHIC.2
    rw [re35R_sq' hb, re35R_sq' hb]
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    linarith
  · intro hH
    have hE := hPBE hH
    refine ⟨hE, ?_⟩
    rw [re35Intuitive_iff hb hd hc.le hδ hm hprof]
    intro q _ pL hpL hσL' pH hpH hσH'
    have h1 := re35Mix_clause2 hb hd hc.le hδ hm hE q hpL hσL'
    rw [hσL pL hσL', hσH pH hσH', hmean, hbel qL hne, hbelH] at *
    exact ⟨hdom q, fun _ => h1⟩

/-- The separating continuation payoff `re35W` of `ReviewExercises` is `re35G` against a rival at
the prior mean plus the constant variance term (the rival's type is revealed). -/
theorem re35W_eq (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (t t' : Bool) :
    re35W a b d cL cH t t' =
      re35G a b d (saiCost cL cH t) (saiCost cL cH t') ((cL + cH) / 2) +
        (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * ((cH - cL) / 2) ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  unfold re35W
  rw [saiProfit_saiBR hb, saiProfit_saiBR hb, re35G_eq hb]
  generalize saiCost cL cH t = c
  generalize saiCost cL cH t' = c'
  unfold re35P2
  rw [← hD]
  field_simp
  ring

/-- **Review Exercise 35(ii)**, the least-cost separating equilibrium is a separating PBE in the
sense of `IsRE35SepPBE` (with the beliefs `re35Bel`) whenever `RE35HIC` holds. -/
theorem review_exercise_35_ii_least_cost_sep (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) (hδ : 0 ≤ δ) (hm : 0 ≤ re35X a b d cL cH cL cH)
    (hH : RE35HIC a b d cL cH δ) :
    IsRE35SepPBE a b d cL cH δ
      (fun t => if t then re35LCL a b d cL cH δ else re35LCH a b d cL cH δ)
      (re35Bel fun t => if t then re35LCL a b d cL cH δ else re35LCH a b d cL cH δ) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨hne, hBRL, hmim, hHIC, -⟩ := re35LC_facts hb hd1 hd2 hc hδ hm
  have hH' := hHIC.1 hH
  set K := (2 * b ^ 2 * d / (4 * b ^ 2 - d ^ 2)) ^ 2 / (4 * b) * ((cH - cL) / 2) ^ 2
  refine review_exercise_35_ii_suff hb ?_ ?_ ?_ ?_
  · simp only [↓reduceIte, Bool.false_eq_true]
    exact hBRL.symm
  · simpa using hne
  · unfold RE35NoMimic
    rw [re35Interim_eq, re35Interim_eq, re35W_eq hb hd, re35W_eq hb hd]
    simp only [↓reduceIte, Bool.false_eq_true, saiCost]
    unfold re35R at hmim
    simp only [saiCost, ↓reduceIte] at hmim
    linarith [mul_add δ (re35G a b d cL cH ((cL + cH) / 2)) K,
      mul_add δ (re35G a b d cL cL ((cL + cH) / 2)) K]
  · rw [re35Interim_eq, re35Interim_eq, re35W_eq hb hd, re35W_eq hb hd]
    simp only [↓reduceIte, Bool.false_eq_true, saiCost]
    unfold re35R at hH'
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hH'
    linarith [mul_add δ (re35G a b d cH cL ((cL + cH) / 2)) K,
      mul_add δ (re35G a b d cH cH ((cL + cH) / 2)) K]

/-! ### Instances -/

/-- **Review Exercise 35(ii)**, a semi-separating (hybrid) equilibrium: `a = b = 1`, `d = 1/2`,
`c_L = 0`, `c_H = 1/10`, `δ = 2025/2428`. The low type charges its one-period best response
`163/240` (revealing itself) or the high type's price `35/48` with probability `1/2` each; the
high type charges `35/48`, its one-period best response to the mean price `43/60`; the posterior
after `35/48` is `1/3`. It fails the intuitive criterion. -/
theorem review_exercise_35_ii_hybrid_instance :
    IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) {163 / 240, 35 / 48}
        (re35HybSigma (1 / 2) (163 / 240) (35 / 48)) (re35HybBel (1 / 2) (35 / 48)) ∧
      ¬ RE35Intuitive 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) {163 / 240, 35 / 48}
        (re35HybSigma (1 / 2) (163 / 240) (35 / 48)) (re35HybBel (1 / 2) (35 / 48)) := by
  have hE : IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (2025 / 2428) {163 / 240, 35 / 48}
      (re35HybSigma (1 / 2) (163 / 240) (35 / 48)) (re35HybBel (1 / 2) (35 / 48)) := by
    refine review_exercise_35_ii_hybrid_suff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_
    · norm_num [saiBR]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost, saiExpCost]
    · norm_num [re35R, re35G, saiProfit, saiBR, re35P2, saiCost, saiExpCost]
  refine ⟨hE, fun hI => ?_⟩
  have hne : (163 / 240 : ℝ) ≠ 35 / 48 := by norm_num
  have := review_exercise_35_ii_shared_intuitive (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2]) hE hI
    (p := 35 / 48) (by simp) (by norm_num [re35HybSigma]) (by norm_num [re35HybSigma])
  simp only [re35MixMean, Finset.sum_pair hne] at this
  norm_num [re35Y, re35Kap, re35E, re35X, re35P2, saiBR, re35HybSigma, re35HybBel,
    saiExpCost] at this

/-- **Review Exercise 35(ii)**, the selection at work: `a = b = 1`, `d = 1/2`, `c_L = 0`,
`c_H = 1/10`, `δ = 80/81`. The single-crossing condition `RE35SC` holds, the least-cost gap is
`1/15 > (c_H − c_L)/2` (the high type distorts upwards), the least-cost separating prices are
`61/90` and `67/90`, the least-cost profile is an equilibrium passing the intuitive criterion, and
every equilibrium passing the criterion has these prices (so the pooling equilibria that exist at
these parameters, as in `review_exercise_35_ii_pool_instance`, are eliminated). -/
theorem review_exercise_35_ii_intuitive_instance :
    RE35SC 1 1 (1 / 2) 0 (1 / 10) (80 / 81) ∧
      re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 61 / 90 ∧
      re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 67 / 90 ∧
      (IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (80 / 81)
          {re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81), re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81)}
          (re35LCSigma 1 1 (1 / 2) 0 (1 / 10) (80 / 81))
          (re35LCBel 1 1 (1 / 2) 0 (1 / 10) (80 / 81)) ∧
        RE35Intuitive 1 1 (1 / 2) 0 (1 / 10) (80 / 81)
          {re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81), re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81)}
          (re35LCSigma 1 1 (1 / 2) 0 (1 / 10) (80 / 81))
          (re35LCBel 1 1 (1 / 2) 0 (1 / 10) (80 / 81))) ∧
      ∀ (S : Finset ℝ) (σ : Bool → ℝ → ℝ) (μ : ℝ → ℝ),
        IsRE35MixPBE 1 1 (1 / 2) 0 (1 / 10) (80 / 81) S σ μ →
        RE35Intuitive 1 1 (1 / 2) 0 (1 / 10) (80 / 81) S σ μ →
        (61 / 90 : ℝ) ∈ S ∧ (67 / 90 : ℝ) ∈ S ∧ σ true (61 / 90) = 1 ∧ σ false (67 / 90) = 1 := by
  have hsq : √((80 / 81 : ℝ) * (re35G 1 1 (1 / 2) 0 (1 / 10) ((0 + 1 / 10) / 2) -
      re35G 1 1 (1 / 2) 0 0 ((0 + 1 / 10) / 2)) / 1) = 1 / 15 := by
    rw [show (80 / 81 : ℝ) * (re35G 1 1 (1 / 2) 0 (1 / 10) ((0 + 1 / 10) / 2) -
      re35G 1 1 (1 / 2) 0 0 ((0 + 1 / 10) / 2)) / 1 = (1 / 15) ^ 2 by
        norm_num [re35G, saiProfit, saiBR, re35P2]]
    exact Real.sqrt_sq (by norm_num)
  have hgap : re35Gap 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 1 / 15 := by
    unfold re35Gap
    rw [hsq]
    norm_num
  have hLCL : re35LCL 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 61 / 90 := by
    unfold re35LCL
    rw [hgap]
    norm_num
  have hLCH : re35LCH 1 1 (1 / 2) 0 (1 / 10) (80 / 81) = 67 / 90 := by
    unfold re35LCH
    rw [hLCL, hgap]
    norm_num
  have hSC : RE35SC 1 1 (1 / 2) 0 (1 / 10) (80 / 81) :=
    re35SC_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])
      (by norm_num [re35Kap, re35Y, re35E, re35X, re35P2])
      (by norm_num [re35G, saiProfit, saiBR, re35P2, re35Y, re35Kap, re35E, re35X])
  have hHIC : RE35HIC 1 1 (1 / 2) 0 (1 / 10) (80 / 81) := by
    unfold RE35HIC
    rw [hgap]
    norm_num [re35G, saiProfit, saiBR, re35P2]
  refine ⟨hSC, hLCL, hLCH, (review_exercise_35_ii_least_cost (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2])).2 hHIC,
    fun S σ μ hE hI => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := review_exercise_35_ii_intuitive (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [re35X, re35P2]) hSC
    hE hI
  rw [hLCL] at h1 h3
  rw [hLCH] at h2 h4
  exact ⟨h1, h2, h3, h4⟩

/-- **Review Exercise 35(ii)**, uniqueness fails without single crossing: `a = b = 1`, `d = 1`,
`c_L = 0`, `c_H = 1/2`, `δ = 16`. Pooling at `3` (with the pessimistic beliefs) is an equilibrium
that passes the intuitive criterion, and so is the least-cost separating equilibrium (gap `√3`):
two equilibrium outcomes pass the criterion, and `RE35SC` fails. -/
theorem review_exercise_35_ii_intuitive_counter :
    (IsRE35MixPBE 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3) ∧
        RE35Intuitive 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3)) ∧
      (IsRE35MixPBE 1 1 1 0 (1 / 2) 16
          {re35LCL 1 1 1 0 (1 / 2) 16, re35LCH 1 1 1 0 (1 / 2) 16}
          (re35LCSigma 1 1 1 0 (1 / 2) 16) (re35LCBel 1 1 1 0 (1 / 2) 16) ∧
        RE35Intuitive 1 1 1 0 (1 / 2) 16
          {re35LCL 1 1 1 0 (1 / 2) 16, re35LCH 1 1 1 0 (1 / 2) 16}
          (re35LCSigma 1 1 1 0 (1 / 2) 16) (re35LCBel 1 1 1 0 (1 / 2) 16)) ∧
      ¬ RE35SC 1 1 1 0 (1 / 2) 16 := by
  have hm : 0 ≤ re35X 1 1 1 0 (1 / 2) 0 (1 / 2) := by norm_num [re35X, re35P2]
  have hEp : IsRE35MixPBE 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3) :=
    re35Pool_sufficient (by norm_num) (by norm_num) (fun t => by
      cases t <;> norm_num [re35G, saiProfit, saiBR, re35P2, saiCost])
  have hIp : RE35Intuitive 1 1 1 0 (1 / 2) 16 {3} (fun _ _ => 1) (re35PoolBel 3) :=
    (review_exercise_35_ii_pool_intuitive_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hm hEp).2
      (by norm_num [re35Y, re35Kap, re35E, re35X, re35P2, saiBR])
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hsq : √((16 : ℝ) * (re35G 1 1 1 0 (1 / 2) ((0 + 1 / 2) / 2) -
      re35G 1 1 1 0 0 ((0 + 1 / 2) / 2)) / 1) = √3 := by
    congr 1
    norm_num [re35G, saiProfit, saiBR, re35P2]
  have hgap : re35Gap 1 1 1 0 (1 / 2) 16 = √3 := by
    unfold re35Gap
    rw [hsq]
    apply max_eq_right
    nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]
  have hHIC : RE35HIC 1 1 1 0 (1 / 2) 16 := by
    unfold RE35HIC
    rw [hgap]
    norm_num [re35G, saiProfit, saiBR, re35P2]
    nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]
  refine ⟨⟨hEp, hIp⟩, (review_exercise_35_ii_least_cost (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hm).2 hHIC, fun hSC => ?_⟩
  have h := (review_exercise_35_ii_intuitive (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hm hSC hEp hIp).1
  rw [Finset.mem_singleton] at h
  unfold re35LCL at h
  rw [hgap] at h
  norm_num at h
  nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg 3]

end TIO.InformationStrategicBehavior
