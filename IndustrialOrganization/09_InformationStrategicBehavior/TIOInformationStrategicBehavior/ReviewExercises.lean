/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.StaticAsymmetricInformation
import TIOInformationStrategicBehavior.PredationMergerReputation
import TIOProductDifferentiation.LinearCity

/-!
# Review Exercises 35-38 (first tag [9])

Tirole, Review Exercises, pp. 469-470: Exercises 35 [9]**, 36 [9]*, 37 [9]** and 38 [9, 11]**.

* **Exercise 35.** Linear differentiated Bertrand duopoly `qᵢ = a − b pᵢ + d pⱼ` (`saiProfit` of
  §9.1) with two-sided private costs `c_L`, `c_H` (equal probabilities, independent).
  (i) The Bayesian equilibrium exists, is unique and symmetric:
  `pᵢ(c) = (a + d pᵉ + b c)/(2b)`, `pᵉ = (a + b cᵉ)/(2b − d)` (`review_exercise_35_i`), and it is
  MWG's Bayesian Nash equilibrium of the corresponding Bayesian game (`re35_isBNE_iff`).
  (ii) With `d = 0` the one-period prices are the first-period prices of every optimal plan,
  whatever the rival's reaction (`review_exercise_35_ii_d_zero`); with `d ≠ 0` and a rival whose
  second-period price is its §9.1 equilibrium price given a perceived cost that increases with the
  first-period price, the one-period price is not optimal and the firm gains by raising its
  first-period price, for either sign of `d` (`review_exercise_35_ii_signal`). The dynamic
  equilibrium, as a symmetric pure-strategy separating PBE with point beliefs
  (`IsRE35SepPBE`; the second-period continuation is the unique Bayesian equilibrium of each
  subgame, `review_exercise_35_ii_stage2`): the one-period prices are first-period equilibrium
  prices iff the low type does not want to mimic the high type at them
  (`review_exercise_35_ii_one_period`); otherwise in every separating PBE the low type is
  undistorted and the high type distorts (`review_exercise_35_ii_distort`); sufficiency
  `review_exercise_35_ii_suff`; instances for both signs of `d`
  (`review_exercise_35_ii_one_period_instance`, `review_exercise_35_ii_distort_instance`).
  Pooling, mixed (hybrid) equilibria and the intuitive-criterion selection are in
  `ReviewExercise35Dynamic`.
* **Exercise 36** is verbal.
* **Exercise 37.** The linear city of Chapter 7 (`cityDemand`, `linCost`) with valuation `v`,
  `t ≤ v ≤ 3t/2`. (i) Monopoly profit `v²/4t` (`review_exercise_37_i_monopoly`); the symmetric
  duopoly equilibrium price `v − t/2` and profit `½(v − t/2)` (`review_exercise_37_i_duopoly`),
  the only symmetric equilibrium (`review_exercise_37_i_symm_unique`). (ii) The Milgrom-Roberts
  model as an instance `re37LP` of §9.4's `LPModel`: necessary conditions for a separating PBE
  (`review_exercise_37_ii_a`, `review_exercise_37_ii_b`), sufficiency
  (`review_exercise_37_ii_b_suff`), the comparison with `v̲/2` (`review_exercise_37_ii_b_lt`,
  `review_exercise_37_ii_b_ge`) and, for `δ = 1`, `v̄ = 3t/2`, the unique (hence least-cost)
  separating price `t/2 ≤ v̲/2` (`review_exercise_37_ii_c`).
* **Exercise 38.** The entry game is §9.6's chain-store game (`ChainStore`) for (i)-(ii) and the
  two-market game (`TwoMarket`) for (iii)-(iv): unique perfect equilibrium (E, A)
  (`review_exercise_38_i`), (E, A) in both periods (`review_exercise_38_ii`), the weak incumbent
  preys with positive probability in period 1 (`review_exercise_38_iii`), and the full
  characterisation of the PBE for `α ≤ 1/2` and `α > 1/2` (`review_exercise_38_iv_le`,
  `review_exercise_38_iv_gt`), with a further threshold `α = 3/4` for first-period entry.

Departures (see the corrections file): Exercise 37(i) also has asymmetric equilibria
(`review_exercise_37_i_asymm`), so "the duopoly price" is the symmetric one; in 37(ii)(c) the
strict `t/2 < v̲/2` needs `v̲ > t` (`review_exercise_37_ii_c_counter`); in 38(iii)-(iv) the
"enjoys preying" type is assumed to prey always (weakly dominant, `review_exercise_38_iii_strong`)
and the two periods have two short-lived entrants, as in §9.6.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition TIO.ProductDifferentiation LPModel

/-! ### Review Exercise 35 -/

/-- **Review Exercise 35** (Tirole, p. 469), the model. The interim expected profit of a firm with
unit cost `c` charging `p` when the rival charges `r true` if its cost is low and `r false` if it
is high, each with probability `1/2`. -/
noncomputable def re35Interim (a b d c p : ℝ) (r : Bool → ℝ) : ℝ :=
  (saiProfit a b d c p (r true) + saiProfit a b d c p (r false)) / 2

/-- **Review Exercise 35** (Tirole, p. 469). The Bayesian (price) equilibrium with two-sided
private costs: every type of every firm plays a global best response to the rival's strategy
(`true` = low cost `c_L`, `false` = high cost `c_H`). -/
def IsRE35Eqm (a b d cL cH : ℝ) (s₁ s₂ : Bool → ℝ) : Prop :=
  ∀ t, IsBestResp (re35Interim a b d (saiCost cL cH t)) s₂ (s₁ t) ∧
    IsBestResp (re35Interim a b d (saiCost cL cH t)) s₁ (s₂ t)

/-- The equilibrium expected price `pᵉ = (a + b cᵉ)/(2b − d)`, `cᵉ = (c_L + c_H)/2`. -/
noncomputable def re35Pe (a b d cL cH : ℝ) : ℝ := (a + b * ((cL + cH) / 2)) / (2 * b - d)

/-- The equilibrium strategy `p(c) = (a + d pᵉ + b c)/(2b)`. -/
noncomputable def re35Strat (a b d cL cH : ℝ) : Bool → ℝ :=
  fun t => saiBR a b d (saiCost cL cH t) (re35Pe a b d cL cH)

variable {a b d cL cH : ℝ}

/-- The interim profit is the ex post profit at the rival's expected price. -/
theorem re35Interim_eq (a b d c p : ℝ) (r : Bool → ℝ) :
    re35Interim a b d c p r = saiProfit a b d c p ((r true + r false) / 2) := by
  unfold re35Interim saiProfit; ring

/-- A type's global best response is the reaction (9.1) to the rival's expected price. -/
theorem re35_bestResp_iff (hb : 0 < b) (c p : ℝ) (r : Bool → ℝ) :
    IsBestResp (re35Interim a b d c) r p ↔ p = saiBR a b d c ((r true + r false) / 2) := by
  have e : IsBestResp (re35Interim a b d c) r p ↔
      IsBestResp (saiProfit a b d c) ((r true + r false) / 2) p := by
    unfold IsBestResp; simp only [re35Interim_eq]
  rw [e, eq_9_1 hb]

/-- **Review Exercise 35(i)** (Tirole, p. 469). For `b > 0` and `−b ≤ d ≤ b`, the one-period
Bayesian price equilibrium exists and is unique: both firms play
`pᵢ(c) = (a + d pᵉ + b c)/(2b)` with `pᵉ = (a + b cᵉ)/(2b − d)`. -/
theorem review_exercise_35_i (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) (s₁ s₂ : Bool → ℝ) :
    IsRE35Eqm a b d cL cH s₁ s₂ ↔
      s₁ = re35Strat a b d cL cH ∧ s₂ = re35Strat a b d cL cH := by
  have hb2 : (2 * b) ≠ 0 := by positivity
  have hden : 2 * b - d ≠ 0 := by intro h; linarith
  have hpe : re35Pe a b d cL cH * (2 * b - d) = a + b * ((cL + cH) / 2) := by
    unfold re35Pe; exact div_mul_cancel₀ _ hden
  have hmean : (re35Strat a b d cL cH true + re35Strat a b d cL cH false) / 2 =
      re35Pe a b d cL cH := by
    simp only [re35Strat, saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]
    rw [← add_div, div_div, div_eq_iff (by positivity)]
    linear_combination (-2) * hpe
  simp only [IsRE35Eqm, re35_bestResp_iff hb]
  constructor
  · intro h
    have k1T : s₁ true * (2 * b) = a + d * ((s₂ true + s₂ false) / 2) + b * cL := by
      rw [(h true).1]; simp only [saiBR, saiCost, ↓reduceIte]; field_simp
    have k1F : s₁ false * (2 * b) = a + d * ((s₂ true + s₂ false) / 2) + b * cH := by
      rw [(h false).1]; simp only [saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]; field_simp
    have k2T : s₂ true * (2 * b) = a + d * ((s₁ true + s₁ false) / 2) + b * cL := by
      rw [(h true).2]; simp only [saiBR, saiCost, ↓reduceIte]; field_simp
    have k2F : s₂ false * (2 * b) = a + d * ((s₁ true + s₁ false) / 2) + b * cH := by
      rw [(h false).2]; simp only [saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]; field_simp
    have hM : (s₁ true + s₁ false) - (s₂ true + s₂ false) = 0 := by
      have e : ((s₁ true + s₁ false) - (s₂ true + s₂ false)) * (2 * b + d) = 0 := by
        linear_combination k1T + k1F - k2T - k2F
      rcases mul_eq_zero.1 e with e | e
      · exact e
      · exfalso; linarith
    have hP1 : (s₁ true + s₁ false) / 2 = re35Pe a b d cL cH := by
      unfold re35Pe
      rw [eq_div_iff hden]
      linear_combination (k1T + k1F) / 2 - d / 2 * hM
    have hP2 : (s₂ true + s₂ false) / 2 = re35Pe a b d cL cH := by
      rw [← hP1]; linarith
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · rw [(h t).1, hP2]; rfl
    · rw [(h t).2, hP1]; rfl
  · rintro ⟨rfl, rfl⟩ t
    rw [hmean]
    exact ⟨rfl, rfl⟩

/-- The equilibrium of Review Exercise 35(i) exists (an instance of `review_exercise_35_i`). -/
theorem review_exercise_35_i_exists (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b) :
    IsRE35Eqm a b d cL cH (re35Strat a b d cL cH) (re35Strat a b d cL cH) :=
  (review_exercise_35_i hb hd1 hd2 _ _).2 ⟨rfl, rfl⟩

open MWG.SimultaneousMoveGames in
/-- **Review Exercise 35** (Tirole, p. 469) as an MWG Bayesian game (Section 8.E): players `0` and
`1`, prices as actions, independent types with probability `1/4` for each type profile. -/
noncomputable def re35BayesGame (a b d cL cH : ℝ) :
    BayesianGame (Fin 2) (fun _ => ℝ) (fun _ => Bool) where
  prior _ := 1 / 4
  payoff i s θ := if i = 0 then saiProfit a b d (saiCost cL cH (θ 0)) (s 0) (s 1)
    else saiProfit a b d (saiCost cL cH (θ 1)) (s 1) (s 0)

open MWG.SimultaneousMoveGames in
theorem re35BayesGame_isPrior : (re35BayesGame a b d cL cH).IsPrior := by
  refine ⟨fun _ => by simp [re35BayesGame], ?_⟩
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [re35BayesGame]

open MWG.SimultaneousMoveGames in
theorem re35BayesGame_expectedPayoff_zero (s : Fin 2 → Bool → ℝ) :
    (re35BayesGame a b d cL cH).expectedPayoff s 0 =
      (re35Interim a b d cL (s 0 true) (s 1) + re35Interim a b d cH (s 0 false) (s 1)) / 2 := by
  unfold BayesianGame.expectedPayoff BayesianGame.play
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [re35BayesGame, Fintype.sum_prod_type, saiCost, re35Interim]
  ring

open MWG.SimultaneousMoveGames in
theorem re35BayesGame_expectedPayoff_one (s : Fin 2 → Bool → ℝ) :
    (re35BayesGame a b d cL cH).expectedPayoff s 1 =
      (re35Interim a b d cL (s 1 true) (s 0) + re35Interim a b d cH (s 1 false) (s 0)) / 2 := by
  unfold BayesianGame.expectedPayoff BayesianGame.play
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp]
  simp [re35BayesGame, Fintype.sum_prod_type, saiCost, re35Interim]
  ring

open MWG.SimultaneousMoveGames in
/-- **Review Exercise 35(i)**, bridge: the equilibrium of `IsRE35Eqm` is exactly MWG's Bayesian
Nash equilibrium (Definition 8.E.1) of `re35BayesGame`. -/
theorem re35_isBNE_iff (s₁ s₂ : Bool → ℝ) :
    IsRE35Eqm a b d cL cH s₁ s₂ ↔ (re35BayesGame a b d cL cH).IsBNE ![s₁, s₂] := by
  rw [BayesianGame.isBNE_iff]
  constructor
  · intro h i s'
    fin_cases i
    · simp only [Fin.zero_eta, re35BayesGame_expectedPayoff_zero, Function.update_self,
        ne_eq, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true,
        Function.update_of_ne]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 := (h true).1 (s' true)
      have e2 := (h false).1 (s' false)
      simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at e1 e2
      linarith
    · simp only [Fin.mk_one, re35BayesGame_expectedPayoff_one, Function.update_self,
        ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 := (h true).2 (s' true)
      have e2 := (h false).2 (s' false)
      simp only [saiCost, ↓reduceIte, Bool.false_eq_true] at e1 e2
      linarith
  · intro h t
    refine ⟨fun p => ?_, fun p => ?_⟩
    · have := h 0 (Function.update s₁ t p)
      cases t <;>
        simp [re35BayesGame_expectedPayoff_zero, saiCost] at this ⊢ <;>
        linarith
    · have := h 1 (Function.update s₂ t p)
      cases t <;>
        simp [re35BayesGame_expectedPayoff_one, saiCost] at this ⊢ <;>
        linarith

/-- With `d = 0` the rival's price does not affect a firm's profit. -/
theorem saiProfit_d_zero (a b c p q : ℝ) : saiProfit a b 0 c p q = saiProfit a b 0 c p 0 := by
  simp [saiProfit]

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the case `d = 0`. Firm `i` with cost `c` faces
a rival charging `q₁` in period 1 and `g p₁` in period 2, where `g` is ANY reaction to firm `i`'s
first-period price (for instance through the rival's beliefs); the firm plans `p₁` and a
second-period price `σ p₁` and discounts by `δ > 0`. With `d = 0` a plan is optimal iff both
prices are the one-period equilibrium price `(a + b c)/(2b)`: the one-period equilibrium gives
the first-period prices. -/
theorem review_exercise_35_ii_d_zero (hb : 0 < b) {δ c q₁ p₁ : ℝ} (hδ : 0 < δ) (g σ : ℝ → ℝ) :
    (∀ p₁' (σ' : ℝ → ℝ), saiProfit a b 0 c p₁' q₁ + δ * saiProfit a b 0 c (σ' p₁') (g p₁') ≤
        saiProfit a b 0 c p₁ q₁ + δ * saiProfit a b 0 c (σ p₁) (g p₁)) ↔
      p₁ = (a + b * c) / (2 * b) ∧ σ p₁ = (a + b * c) / (2 * b) := by
  have hR : saiBR a b 0 c 0 = (a + b * c) / (2 * b) := by unfold saiBR; ring_nf
  have key := fun p => saiProfit_eq_sub_sq (a := a) (d := 0) (c := c) hb.ne' p 0
  simp only [saiProfit_d_zero a b c _ q₁, saiProfit_d_zero a b c _ (g _)]
  rw [← hR]
  set R := saiBR a b 0 c 0
  set F := saiProfit a b 0 c R 0
  constructor
  · intro h
    have h1 := h R (fun _ => R)
    rw [key p₁, key (σ p₁), key R, sub_self] at h1
    have hx := mul_nonneg hb.le (sq_nonneg (p₁ - R))
    have hy := mul_nonneg hb.le (sq_nonneg (σ p₁ - R))
    have hy' := mul_nonneg hδ.le hy
    have hp : b * (p₁ - R) ^ 2 = 0 := le_antisymm (by nlinarith) hx
    have hs : b * (σ p₁ - R) ^ 2 = 0 := by
      have : δ * (b * (σ p₁ - R) ^ 2) = 0 := le_antisymm (by nlinarith) hy'
      exact (mul_eq_zero.1 this).resolve_left hδ.ne'
    have e1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 hp).resolve_left hb.ne')
    have e2 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 hs).resolve_left hb.ne')
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ p₁' σ'
    rw [key p₁', key (σ' p₁'), key p₁, key (σ p₁), h2, h1]
    nlinarith [sq_nonneg (p₁' - R), sq_nonneg (σ' p₁' - R), mul_nonneg hb.le (sq_nonneg (p₁' - R)),
      mul_nonneg hb.le (sq_nonneg (σ' p₁' - R))]

/-- With `d = 0` the one-period equilibrium of Review Exercise 35(i) is `(a + b c)/(2b)`. -/
theorem re35Strat_d_zero (hb : 0 < b) (t : Bool) :
    re35Strat a b 0 cL cH t = (a + b * saiCost cL cH t) / (2 * b) := by
  have : b ≠ 0 := hb.ne'
  simp only [re35Strat, saiBR]
  ring

/-- Firm `i`'s two-period payoff in Review Exercise 35(ii) when it charges `p` in period 1 against
the rival's `q₁`, the rival then perceives firm `i`'s expected cost as `φ p` and charges its §9.1
equilibrium price (9.4) `p₂*(φ p)`, and firm `i` best-responds in period 2 (discount `δ`). -/
noncomputable def re35Total (a b d c c₂ δ q₁ : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  saiProfit a b d c p q₁ + δ * saiProfit a b d c (saiBR a b d c (saiP2Star a b d c₂ (φ p)))
    (saiP2Star a b d c₂ (φ p))

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the case `d ≠ 0`. Suppose that, as in a
separating equilibrium, the rival's second-period price is its equilibrium price (9.4) given a
perceived expected cost `φ(p₁)` of firm `i` that increases with firm `i`'s first-period price
(`φ' > 0`). At the one-period price `p₁ = (a + d q₁ + b c)/(2b)` the two-period payoff has
derivative `δ · d (p₂ − c) · bdφ'/(4b² − d²) > 0`: the one-period equilibrium price is NOT
optimal in period 1, and the firm gains by raising it (to look high-cost). The sign of `d` makes
no qualitative difference: the derivative involves `d²`. -/
theorem review_exercise_35_ii_signal (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hd0 : d ≠ 0)
    {δ c c₂ q₁ p₁ φ' : ℝ} {φ : ℝ → ℝ} (hδ : 0 < δ) (hp₁ : p₁ = saiBR a b d c q₁)
    (hφ : HasDerivAt φ φ' p₁) (hφ' : 0 < φ')
    (hm : c < saiBR a b d c (saiP2Star a b d c₂ (φ p₁))) :
    HasDerivAt (re35Total a b d c c₂ δ q₁ φ)
        (δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
          (b * d * φ' / (4 * b ^ 2 - d ^ 2))) p₁ ∧
      0 < δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
          (b * d * φ' / (4 * b ^ 2 - d ^ 2)) ∧
      ¬ ∀ p, re35Total a b d c c₂ δ q₁ φ p ≤ re35Total a b d c c₂ δ q₁ φ p₁ := by
  have hden : 0 < 4 * b ^ 2 - d ^ 2 := by linarith
  have hS : HasDerivAt (fun p => saiProfit a b d c p q₁) 0 p₁ := by
    have := claim_9_1_a (a := a) (b := b) (d := d) (c := c) p₁ q₁
    rwa [(claim_9_1_a_foc hb p₁ q₁).2 hp₁] at this
  have hh : HasDerivAt (fun p => saiP2Star a b d c₂ (φ p))
      (b * d * φ' / (4 * b ^ 2 - d ^ 2)) p₁ := by
    have := ((hφ.const_mul (b * d)).const_add (2 * a * b + 2 * b ^ 2 * c₂ + a * d)).div_const
      (4 * b ^ 2 - d ^ 2)
    unfold saiP2Star
    convert this using 1
  have hT : re35Total a b d c c₂ δ q₁ φ = fun p => saiProfit a b d c p q₁ +
      δ * ((a + d * saiP2Star a b d c₂ (φ p) - b * c) ^ 2 / (4 * b)) := by
    funext p; unfold re35Total; rw [saiProfit_saiBR hb]
  have hD := hS.add (((((hh.const_mul d).const_add a).sub_const (b * c)).pow 2).div_const
    (4 * b) |>.const_mul δ)
  have hderiv : HasDerivAt (re35Total a b d c c₂ δ q₁ φ)
      (δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
        (b * d * φ' / (4 * b ^ 2 - d ^ 2))) p₁ := by
    rw [hT]
    convert hD using 1
    unfold saiBR
    field_simp
    ring
  have hd2 : 0 < d ^ 2 := by
    rcases lt_or_gt_of_ne hd0 with h | h <;> nlinarith
  have hm' : 0 < saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c := sub_pos.2 hm
  have hpos : 0 < δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
      (b * d * φ' / (4 * b ^ 2 - d ^ 2)) := by
    have e : δ * (d * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)) *
        (b * d * φ' / (4 * b ^ 2 - d ^ 2)) = δ * (saiBR a b d c (saiP2Star a b d c₂ (φ p₁)) - c)
          * b * φ' * d ^ 2 / (4 * b ^ 2 - d ^ 2) := by ring
    rw [e]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hδ hm') hb) hφ') hd2) hden
  refine ⟨hderiv, hpos, fun hmax => ?_⟩
  have hloc : IsLocalMax (re35Total a b d c c₂ δ q₁ φ) p₁ := Filter.Eventually.of_forall hmax
  have := hloc.hasDerivAt_eq_zero hderiv
  linarith

/-! ### Review Exercise 35(ii): a dynamic (separating) equilibrium -/

/-- The complete-information Bertrand price `(2b(a + b cᵢ) + d(a + b cⱼ))/(4b² − d²)` of a firm
with cost `cᵢ` against a rival with cost `cⱼ`. -/
noncomputable def re35P2 (a b d ci cj : ℝ) : ℝ :=
  (2 * b * (a + b * ci) + d * (a + b * cj)) / (4 * b ^ 2 - d ^ 2)

/-- `re35P2` is the best response to the rival's `re35P2`: it is the complete-information
equilibrium. -/
theorem re35P2_fix (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (ci cj : ℝ) :
    re35P2 a b d ci cj = saiBR a b d ci (re35P2 a b d cj ci) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * b ^ 2 - d ^ 2 := ⟨_, rfl⟩
  have hden : D ≠ 0 := by rw [hD]; linarith
  unfold re35P2
  rw [← hD]
  unfold saiBR
  field_simp
  rw [hD]
  ring

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the second period. After the first-period
prices, firm 1 believes firm 2's type is `β₂` and firm 2 believes firm 1's type is `β₁` (point
beliefs, as in a separating equilibrium; they are wrong only after a deviation). The
second-period strategies `σ₁ σ₂ : Bool → ℝ` (price by own type) form a Bayesian equilibrium of
this subgame (every type best-responds globally to the price of the rival's believed type) iff
`σᵢ(t) = (a + d p_j + b c_t)/(2b)` with `p_j` the complete-information price of the rival's
believed type against `βᵢ`: the continuation equilibrium exists and is unique. -/
theorem review_exercise_35_ii_stage2 (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (β₁ β₂ : Bool)
    (σ₁ σ₂ : Bool → ℝ) :
    (∀ t, IsBestResp (saiProfit a b d (saiCost cL cH t)) (σ₂ β₂) (σ₁ t) ∧
        IsBestResp (saiProfit a b d (saiCost cL cH t)) (σ₁ β₁) (σ₂ t)) ↔
      ∀ t, σ₁ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiCost cL cH β₂) (saiCost cL cH β₁)) ∧
        σ₂ t = saiBR a b d (saiCost cL cH t)
          (re35P2 a b d (saiCost cL cH β₁) (saiCost cL cH β₂)) := by
  have hden : 4 * b ^ 2 - d ^ 2 ≠ 0 := by linarith
  simp only [eq_9_1 hb]
  constructor
  · intro h
    have hx := (h β₁).1
    have hy := (h β₂).2
    have e1 : σ₁ β₁ = re35P2 a b d (saiCost cL cH β₁) (saiCost cL cH β₂) := by
      rw [hy] at hx
      unfold saiBR at hx
      unfold re35P2
      rw [eq_div_iff hden]
      field_simp at hx
      linear_combination hx
    have e2 : σ₂ β₂ = re35P2 a b d (saiCost cL cH β₂) (saiCost cL cH β₁) := by
      rw [hy, e1, ← re35P2_fix hb hd]
    exact fun t => ⟨by rw [(h t).1, e2], by rw [(h t).2, e1]⟩
  · intro h t
    have e1 : σ₁ β₁ = re35P2 a b d (saiCost cL cH β₁) (saiCost cL cH β₂) := by
      rw [(h β₁).1, ← re35P2_fix hb hd]
    have e2 : σ₂ β₂ = re35P2 a b d (saiCost cL cH β₂) (saiCost cL cH β₁) := by
      rw [(h β₂).2, ← re35P2_fix hb hd]
    exact ⟨by rw [e2]; exact (h t).1, by rw [e1]; exact (h t).2⟩

/-- Firm `i`'s expected second-period profit when its type is `t`, the rival (whose type `u` is
revealed, each with probability `1/2`) believes it is of type `t'`, and both play the
continuation equilibrium of `review_exercise_35_ii_stage2`: the rival charges
`re35P2 c_u c_{t'}` and firm `i` best-responds. -/
noncomputable def re35W (a b d cL cH : ℝ) (t t' : Bool) : ℝ :=
  (saiProfit a b d (saiCost cL cH t)
      (saiBR a b d (saiCost cL cH t) (re35P2 a b d cL (saiCost cL cH t')))
      (re35P2 a b d cL (saiCost cL cH t')) +
    saiProfit a b d (saiCost cL cH t)
      (saiBR a b d (saiCost cL cH t) (re35P2 a b d cH (saiCost cL cH t')))
      (re35P2 a b d cH (saiCost cL cH t'))) / 2

/-- **Review Exercise 35(ii)** (Tirole, p. 470), the dynamic game. A symmetric pure-strategy
separating perfect Bayesian equilibrium with point beliefs: in period 1 each firm charges `s t`
when its type is `t`; after the first-period price `p` the rival believes the firm's type is
`β p`, with Bayes' rule on the path (`β (s t) = t`, `s L ≠ s H`); in period 2 the continuation
equilibrium of `review_exercise_35_ii_stage2` is played after every history; and no type gains
from any first-period deviation `p` (first-period interim profit against the rival's `s` plus `δ`
times the continuation payoff `re35W`). -/
def IsRE35SepPBE (a b d cL cH δ : ℝ) (s : Bool → ℝ) (β : ℝ → Bool) : Prop :=
  s true ≠ s false ∧ β (s true) = true ∧ β (s false) = false ∧
    ∀ t p, re35Interim a b d (saiCost cL cH t) p s + δ * re35W a b d cL cH t (β p) ≤
      re35Interim a b d (saiCost cL cH t) (s t) s + δ * re35W a b d cL cH t t

/-- The low type's no-mimicking constraint at a separating profile `s`: charging the high type's
price and being taken for high cost does not pay. -/
def RE35NoMimic (a b d cL cH δ : ℝ) (s : Bool → ℝ) : Prop :=
  re35Interim a b d cL (s false) s + δ * re35W a b d cL cH true false ≤
    re35Interim a b d cL (s true) s + δ * re35W a b d cL cH true true

/-- The beliefs used below: high cost after the high type's price, low cost after every other
price. -/
noncomputable def re35Bel (s : Bool → ℝ) : ℝ → Bool := fun p => if p = s false then false else true

/-- Being taken for high cost is (weakly) good for every type: with `c_L ≤ c_H`, `d² < 4b²` and
nonnegative second-period margins, `W(t, L) ≤ W(t, H)` (the rival's price moves by
`bd(c_H − c_L)/(4b² − d²)`, which changes the firm's profit by a multiple of `d²`, whatever the
sign of `d`). -/
theorem re35W_le (hb : 0 < b) (hd : d ^ 2 < 4 * b ^ 2) (hc : cL ≤ cH) (t : Bool)
    (hm : ∀ cu ∈ ({cL, cH} : Set ℝ), 0 ≤ a + d * re35P2 a b d cu cL - b * saiCost cL cH t) :
    re35W a b d cL cH t true ≤ re35W a b d cL cH t false := by
  have hden : 0 < 4 * b ^ 2 - d ^ 2 := by linarith
  have key : ∀ cu ∈ ({cL, cH} : Set ℝ), (a + d * re35P2 a b d cu cL - b * saiCost cL cH t) ^ 2
      ≤ (a + d * re35P2 a b d cu cH - b * saiCost cL cH t) ^ 2 := by
    intro cu hcu
    have hX := hm cu hcu
    have hdiff : d * re35P2 a b d cu cH - d * re35P2 a b d cu cL =
        d ^ 2 * b * (cH - cL) / (4 * b ^ 2 - d ^ 2) := by
      unfold re35P2; rw [← mul_sub, ← sub_div]; ring
    have hpos : 0 ≤ d ^ 2 * b * (cH - cL) / (4 * b ^ 2 - d ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) hb.le) (by linarith)) hden.le
    nlinarith
  unfold re35W
  simp only [saiProfit_saiBR hb, saiCost, ↓reduceIte, Bool.false_eq_true]
  have k1 := key cL (by simp)
  have k2 := key cH (by simp)
  simp only [saiCost] at k1 k2
  have h4b : 0 < 4 * b := by linarith
  have := div_le_div_of_nonneg_right k1 h4b.le
  have := div_le_div_of_nonneg_right k2 h4b.le
  linarith

/-- **Review Exercise 35(ii)** (Tirole, p. 470), sufficiency. If the low type charges its
one-period best response to the mean of `s`, `s L ≠ s H`, the low type does not want to mimic
(`RE35NoMimic`), and the high type prefers `s H` (taken for high cost) to its one-period best
response taken for low cost, then `s` with the beliefs `re35Bel s` is a separating PBE. -/
theorem review_exercise_35_ii_suff (hb : 0 < b) {δ : ℝ} {s : Bool → ℝ}
    (hL : s true = saiBR a b d cL ((s true + s false) / 2)) (hne : s true ≠ s false)
    (hmim : RE35NoMimic a b d cL cH δ s)
    (hH : re35Interim a b d cH (saiBR a b d cH ((s true + s false) / 2)) s +
        δ * re35W a b d cL cH false true ≤
      re35Interim a b d cH (s false) s + δ * re35W a b d cL cH false false) :
    IsRE35SepPBE a b d cL cH δ s (re35Bel s) := by
  have hbT : re35Bel s (s true) = true := by simp [re35Bel, hne]
  have hbF : re35Bel s (s false) = false := by simp [re35Bel]
  refine ⟨hne, hbT, hbF, fun t p => ?_⟩
  cases t
  · have hbr := (re35_bestResp_iff (a := a) (d := d) hb cH
      (saiBR a b d cH ((s true + s false) / 2)) s).2 rfl p
    by_cases hp : p = s false
    · rw [hp, hbF]
    · have hb' : re35Bel s p = true := by simp [re35Bel, hp]
      rw [hb']
      simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
      linarith
  · have hbr := (re35_bestResp_iff (a := a) (d := d) hb cL (s true) s).2 hL p
    by_cases hp : p = s false
    · rw [hp, hbF]
      simp only [saiCost, ↓reduceIte]
      exact hmim
    · have hb' : re35Bel s p = true := by simp [re35Bel, hp]
      rw [hb']
      simp only [saiCost, ↓reduceIte] at hbr ⊢
      linarith

/-- **Review Exercise 35(ii)** (Tirole, p. 470): "does the previous one-period equilibrium yield
the first-period equilibrium prices?" Answer: exactly when the low type does not want to mimic
the high type at the one-period prices. If `RE35NoMimic` holds at `re35Strat` (and the
second-period margins are nonnegative), the one-period equilibrium prices with the beliefs
`re35Bel` are a separating PBE of the two-period game; conversely, if they are the first-period
prices of some separating PBE, `RE35NoMimic` holds at them. -/
theorem review_exercise_35_ii_one_period (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL < cH) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ cu ∈ ({cL, cH} : Set ℝ), 0 ≤ a + d * re35P2 a b d cu cL - b * cH) :
    (∃ β, IsRE35SepPBE a b d cL cH δ (re35Strat a b d cL cH) β) ↔
      RE35NoMimic a b d cL cH δ (re35Strat a b d cL cH) := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  have hmean : (re35Strat a b d cL cH true + re35Strat a b d cL cH false) / 2 =
      re35Pe a b d cL cH := by
    obtain ⟨E, hE⟩ : ∃ E, E = 2 * b - d := ⟨_, rfl⟩
    have hE0 : E ≠ 0 := by rw [hE]; linarith
    have hpe : re35Pe a b d cL cH = (a + b * ((cL + cH) / 2)) / E := by rw [hE]; rfl
    simp only [re35Strat, hpe, saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]
    field_simp
    rw [hE]
    ring
  have hS : ∀ t, re35Strat a b d cL cH t =
      saiBR a b d (saiCost cL cH t) ((re35Strat a b d cL cH true +
        re35Strat a b d cL cH false) / 2) := by
    intro t; rw [hmean]; rfl
  have hne : re35Strat a b d cL cH true ≠ re35Strat a b d cL cH false := by
    simp only [re35Strat, saiBR, saiCost, ↓reduceIte, Bool.false_eq_true]
    intro h
    have hb2 : (2 * b) ≠ 0 := by positivity
    field_simp at h
    nlinarith
  constructor
  · rintro ⟨β, _, _, hβF, hIC⟩
    have := hIC true (re35Strat a b d cL cH false)
    rw [hβF] at this
    simpa [RE35NoMimic, saiCost] using this
  · intro hmim
    refine ⟨_, review_exercise_35_ii_suff hb (hS true) hne hmim ?_⟩
    have hS' := hS false
    simp only [saiCost, Bool.false_eq_true, ↓reduceIte] at hS'
    rw [← hS']
    have := re35W_le (a := a) hb hd hc.le false (fun cu hcu => by simpa [saiCost] using hm cu hcu)
    have := mul_le_mul_of_nonneg_left this hδ
    linarith

/-- **Review Exercise 35(ii)** (Tirole, p. 470): "if not, explain what happens". If the low type
would mimic the high type at the one-period prices (`¬ RE35NoMimic` at `re35Strat`), then in
EVERY separating PBE the low type still charges its one-period best response to the mean
first-period price, but the high type does NOT: it distorts its first-period price away from its
one-period best response (to separate), so the one-period equilibrium does not give the
first-period prices. -/
theorem review_exercise_35_ii_distort (hb : 0 < b) (hd1 : -b ≤ d) (hd2 : d ≤ b)
    (hc : cL ≤ cH) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ cu ∈ ({cL, cH} : Set ℝ), 0 ≤ a + d * re35P2 a b d cu cL - b * cL)
    (hfail : ¬ RE35NoMimic a b d cL cH δ (re35Strat a b d cL cH)) {s : Bool → ℝ}
    {β : ℝ → Bool} (h : IsRE35SepPBE a b d cL cH δ s β) :
    s true = saiBR a b d cL ((s true + s false) / 2) ∧
      s false ≠ saiBR a b d cH ((s true + s false) / 2) ∧ s ≠ re35Strat a b d cL cH := by
  have hd : d ^ 2 < 4 * b ^ 2 := by nlinarith
  obtain ⟨_, hβT, hβF, hIC⟩ := h
  have hW := re35W_le (a := a) hb hd hc true (fun cu hcu => by simpa [saiCost] using hm cu hcu)
  have hWd := mul_le_mul_of_nonneg_left hW hδ
  have hL : s true = saiBR a b d cL ((s true + s false) / 2) := by
    rw [← re35_bestResp_iff hb]
    intro p
    have := hIC true p
    simp only [saiCost, ↓reduceIte] at this
    cases hβ : β p
    · rw [hβ] at this; linarith
    · rw [hβ] at this; linarith
  have hnot : s ≠ re35Strat a b d cL cH := by
    intro hs
    apply hfail
    have := hIC true (s false)
    rw [hβF] at this
    simp only [saiCost, ↓reduceIte] at this
    rw [← hs]
    exact this
  refine ⟨hL, fun hH => hnot ?_, hnot⟩
  have hE : IsRE35Eqm a b d cL cH s s := by
    intro t
    have : IsBestResp (re35Interim a b d (saiCost cL cH t)) s (s t) := by
      rw [re35_bestResp_iff hb]
      cases t
      · exact hH
      · exact hL
    exact ⟨this, this⟩
  exact ((review_exercise_35_i hb hd1 hd2 s s).1 hE).1

/-- **Review Exercise 35(ii)** (Tirole, p. 470), instance where the one-period equilibrium gives
the first-period prices: `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/2`, `δ = 1` (one-period
prices `17/24` and `23/24`). -/
theorem review_exercise_35_ii_one_period_instance :
    RE35NoMimic 1 1 (1 / 2) 0 (1 / 2) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 2)) ∧
      ∃ β, IsRE35SepPBE 1 1 (1 / 2) 0 (1 / 2) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 2)) β := by
  have hmim : RE35NoMimic 1 1 (1 / 2) 0 (1 / 2) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 2)) := by
    simp only [RE35NoMimic, re35Interim, re35W, re35Strat, re35Pe, re35P2, saiBR, saiProfit,
      saiCost, ↓reduceIte, Bool.false_eq_true]
    norm_num
  refine ⟨hmim, (review_exercise_35_ii_one_period (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun cu hcu => ?_)).2 hmim⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcu
  rcases hcu with rfl | rfl <;> norm_num [re35P2]

/-- **Review Exercise 35(ii)** (Tirole, p. 470), instances of first-period distortion, for both
signs of `d`. (i) `a = b = 1`, `d = 1/2`, `c_L = 0`, `c_H = 1/10`, `δ = 1`: the low type would
mimic at the one-period prices `27/40`, `29/40`; the prices `19/28` (low) and `3/4` (high) with
`re35Bel` form a separating PBE in which the high type's price is not its one-period best
response. (ii) The same with `d = −1/2`, `c_H = 1/5`, `δ = 4` (one-period prices `39/100`,
`49/100`; equilibrium prices `23/60` and `11/20`). -/
theorem review_exercise_35_ii_distort_instance :
    (¬ RE35NoMimic 1 1 (1 / 2) 0 (1 / 10) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 10)) ∧
      IsRE35SepPBE 1 1 (1 / 2) 0 (1 / 10) 1 (fun t => if t then 19 / 28 else 3 / 4)
        (re35Bel fun t => if t then 19 / 28 else 3 / 4) ∧
      (3 / 4 : ℝ) ≠ saiBR 1 1 (1 / 2) (1 / 10) ((19 / 28 + 3 / 4) / 2)) ∧
    (¬ RE35NoMimic 1 1 (-(1 / 2)) 0 (1 / 5) 4 (re35Strat 1 1 (-(1 / 2)) 0 (1 / 5)) ∧
      IsRE35SepPBE 1 1 (-(1 / 2)) 0 (1 / 5) 4 (fun t => if t then 23 / 60 else 11 / 20)
        (re35Bel fun t => if t then 23 / 60 else 11 / 20) ∧
      (11 / 20 : ℝ) ≠ saiBR 1 1 (-(1 / 2)) (1 / 5) ((23 / 60 + 11 / 20) / 2)) := by
  have f1 : ¬ RE35NoMimic 1 1 (1 / 2) 0 (1 / 10) 1 (re35Strat 1 1 (1 / 2) 0 (1 / 10)) := by
    simp only [RE35NoMimic, re35Interim, re35W, re35Strat, re35Pe, re35P2, saiBR, saiProfit,
      saiCost, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have f2 : ¬ RE35NoMimic 1 1 (-(1 / 2)) 0 (1 / 5) 4 (re35Strat 1 1 (-(1 / 2)) 0 (1 / 5)) := by
    simp only [RE35NoMimic, re35Interim, re35W, re35Strat, re35Pe, re35P2, saiBR, saiProfit,
      saiCost, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have e1 : IsRE35SepPBE 1 1 (1 / 2) 0 (1 / 10) 1 (fun t => if t then 19 / 28 else 3 / 4)
      (re35Bel fun t => if t then 19 / 28 else 3 / 4) := by
    refine review_exercise_35_ii_suff (by norm_num) ?_ (by norm_num) ?_ ?_
    · simp only [saiBR, ↓reduceIte, Bool.false_eq_true]; norm_num
    · simp only [RE35NoMimic, re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    · simp only [re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
  have e2 : IsRE35SepPBE 1 1 (-(1 / 2)) 0 (1 / 5) 4 (fun t => if t then 23 / 60 else 11 / 20)
      (re35Bel fun t => if t then 23 / 60 else 11 / 20) := by
    refine review_exercise_35_ii_suff (by norm_num) ?_ (by norm_num) ?_ ?_
    · simp only [saiBR, ↓reduceIte, Bool.false_eq_true]; norm_num
    · simp only [RE35NoMimic, re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
    · simp only [re35Interim, re35W, re35P2, saiBR, saiProfit, saiCost, ↓reduceIte,
        Bool.false_eq_true]
      norm_num
  have hm : ∀ {d cH : ℝ}, 0 ≤ 1 + d * re35P2 1 1 d 0 0 - 1 * 0 →
      0 ≤ 1 + d * re35P2 1 1 d cH 0 - 1 * 0 →
      ∀ cu ∈ ({0, cH} : Set ℝ), 0 ≤ 1 + d * re35P2 1 1 d cu 0 - 1 * 0 := by
    intro d cH h0 h1 cu hcu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcu
    rcases hcu with rfl | rfl
    · exact h0
    · exact h1
  have d1 := review_exercise_35_ii_distort (a := 1) (b := 1) (d := 1 / 2) (cL := 0)
    (cH := 1 / 10) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hm (by norm_num [re35P2]) (by norm_num [re35P2])) f1 e1
  have d2 := review_exercise_35_ii_distort (a := 1) (b := 1) (d := -(1 / 2)) (cL := 0)
    (cH := 1 / 5) (δ := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hm (by norm_num [re35P2]) (by norm_num [re35P2])) f2 e2
  exact ⟨⟨f1, e1, by simpa using d1.2.1⟩, ⟨f2, e2, by simpa using d2.2.1⟩⟩

/-! ### Review Exercise 37(i): the linear city with unit demand -/

/-- **Review Exercise 37(i)** (Tirole, p. 470). Firm 1's demand as a monopolist at the left end of
the line: the consumers in `[0, 1]` with `p + t x ≤ v` (Chapter 7's `cityDemand` with no rival). -/
noncomputable def re37MonoDemand (v t p : ℝ) : ℝ := cityDemand v (linCost t p 0) (fun _ => v)

/-- Firm 1's monopoly profit (production costs are `0`). -/
noncomputable def re37Mono (v t p : ℝ) : ℝ := p * re37MonoDemand v t p

/-- Firm 1's duopoly profit at the left end, against firm 2 at the right end charging `q`. -/
noncomputable def re37Profit1 (v t p q : ℝ) : ℝ := p * cityDemand v (linCost t p 0) (linCost t q 1)

/-- Firm 2's duopoly profit at the right end charging `q`, against firm 1 charging `p`. -/
noncomputable def re37Profit2 (v t q p : ℝ) : ℝ := q * cityDemand v (linCost t q 1) (linCost t p 0)

/-- The closed form of a firm's duopoly demand: `clamp01(min((q − p + t)/2t, (v − p)/t))`. -/
noncomputable def re37Q (v t p q : ℝ) : ℝ := clamp01 (min ((q - p + t) / (2 * t)) ((v - p) / t))

/-- The duopoly profit `½(v − t/2)` of Review Exercise 37(i). -/
noncomputable def re37Duo (v t : ℝ) : ℝ := (v - t / 2) / 2

variable {v t : ℝ}

theorem re37MonoDemand_eq (ht : 0 < t) (v p : ℝ) :
    re37MonoDemand v t p = clamp01 ((v - p) / t) := by
  unfold re37MonoDemand cityDemand
  rw [lc_set_congr (Q := fun x => x ≤ (v - p) / t) (fun x hx => ?_), lc_vol_le]
  simp only [linCost, sub_zero, abs_of_nonneg hx.1, and_self, le_div_iff₀ ht]
  constructor <;> intro h <;> linarith

theorem re37Demand1_eq (ht : 0 < t) (v p q : ℝ) :
    cityDemand v (linCost t p 0) (linCost t q 1) = re37Q v t p q := by
  unfold cityDemand re37Q
  rw [lc_set_congr (Q := fun x => x ≤ min ((q - p + t) / (2 * t)) ((v - p) / t))
    (fun x hx => ?_), lc_vol_le]
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos h1, le_min_iff,
    le_div_iff₀ ht, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem re37Demand2_eq (ht : 0 < t) (v p q : ℝ) :
    cityDemand v (linCost t q 1) (linCost t p 0) = re37Q v t q p := by
  unfold cityDemand re37Q
  rw [lc_set_congr (Q := fun x => 1 - min ((p - q + t) / (2 * t)) ((v - q) / t) ≤ x)
    (fun x hx => ?_), lc_vol_ge, sub_sub_cancel]
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [linCost, sub_zero, abs_of_nonneg hx.1, abs_of_nonpos h1]
  rw [sub_le_comm, le_min_iff, le_div_iff₀ ht, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

/-- `p · clamp01 z ≤ max(0, p z)` for `p ≥ 0`. -/
theorem re37_mul_clamp_le {p : ℝ} (hp : 0 ≤ p) (z : ℝ) : p * clamp01 z ≤ max 0 (p * z) := by
  rcases le_total z 0 with hz | hz
  · rw [clamp01_of_nonpos hz, mul_zero]; exact le_max_left _ _
  · have : clamp01 z ≤ z := max_le (min_le_right _ _) hz
    exact (mul_le_mul_of_nonneg_left this hp).trans (le_max_right _ _)

theorem re37Mono_eq (ht : 0 < t) (v p : ℝ) : re37Mono v t p = p * clamp01 ((v - p) / t) := by
  rw [re37Mono, re37MonoDemand_eq ht]

/-- On `[v − t, v]` the monopolist sells to `(v − p)/t` consumers. -/
theorem re37Mono_mid (ht : 0 < t) {p : ℝ} (h1 : v - t ≤ p) (h2 : p ≤ v) :
    4 * t * re37Mono v t p = 4 * p * (v - p) := by
  rw [re37Mono_eq ht, clamp01_of_mem (div_nonneg (by linarith) ht.le)
    ((div_le_one ht).2 (by linarith))]
  field_simp

/-- At prices `p ≥ v` nobody buys. -/
theorem re37Mono_high (ht : 0 < t) {p : ℝ} (h : v ≤ p) : re37Mono v t p = 0 := by
  rw [re37Mono_eq ht, clamp01_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le),
    mul_zero]

/-- At prices `p ≤ v − t` the whole market buys. -/
theorem re37Mono_low (ht : 0 < t) {p : ℝ} (h : p ≤ v - t) : re37Mono v t p = p := by
  rw [re37Mono_eq ht, clamp01_of_one_le ((one_le_div ht).2 (by linarith)), mul_one]

theorem re37Mono_half (ht : 0 < t) (hv : 0 ≤ v) (hv2 : v ≤ 2 * t) :
    re37Mono v t (v / 2) = v ^ 2 / (4 * t) := by
  rw [re37Mono_eq ht, clamp01_of_mem (div_nonneg (by linarith) ht.le)
    ((div_le_one ht).2 (by linarith))]
  field_simp
  ring

theorem re37Mono_lt (ht : 0 < t) (hv : 0 < v) {p : ℝ} (hp : p ≠ v / 2) :
    re37Mono v t p < v ^ 2 / (4 * t) := by
  rw [re37Mono_eq ht]
  have hpos : 0 < v ^ 2 / (4 * t) := by positivity
  rcases le_or_gt p 0 with h | h
  · have := clamp01_nonneg ((v - p) / t)
    nlinarith [mul_nonneg (neg_nonneg.2 h) this]
  · refine (re37_mul_clamp_le h.le _).trans_lt (max_lt hpos ?_)
    have hne : p - v / 2 ≠ 0 := sub_ne_zero.2 hp
    have hsq : 0 < (p - v / 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
    rw [mul_div_assoc', div_lt_div_iff₀ ht (by positivity)]
    nlinarith [mul_pos ht hsq]

theorem re37Mono_le (ht : 0 < t) (hv : 0 < v) (hv2 : v ≤ 2 * t) (p : ℝ) :
    re37Mono v t p ≤ v ^ 2 / (4 * t) := by
  by_cases hp : p = v / 2
  · rw [hp, re37Mono_half ht hv.le hv2]
  · exact (re37Mono_lt ht hv hp).le

/-- **Review Exercise 37(i)** (Tirole, p. 470), monopoly. For `t ≤ v ≤ 3t/2`, if firm 2 does not
enter, firm 1's monopoly profit is `v²/4t`, earned at the unique optimal price `v/2`. -/
theorem review_exercise_37_i_monopoly (ht : 0 < t) (hv1 : t ≤ v) (hv2 : v ≤ 3 * t / 2) :
    (∀ p, re37Mono v t p ≤ v ^ 2 / (4 * t)) ∧ re37Mono v t (v / 2) = v ^ 2 / (4 * t) ∧
      ∀ p, re37Mono v t p = v ^ 2 / (4 * t) → p = v / 2 := by
  have hv : 0 < v := by linarith
  refine ⟨re37Mono_le ht hv (by linarith), re37Mono_half ht hv.le (by linarith), fun p hp => ?_⟩
  by_contra hne
  exact (re37Mono_lt ht hv hne).ne hp

/-- A price on the "kink" `p + q = 2v − t` (the marginal consumer gets zero surplus) is a global
best response to `q` when `v/2 ≤ p` (raising the price as a local monopolist does not pay) and
`2p ≤ q + t` (cutting it to steal customers does not pay). -/
theorem re37_kink_br (ht : 0 < t) (hv : 0 < v) (hv2 : v ≤ 2 * t) {p q : ℝ}
    (hk : p + q = 2 * v - t) (h1 : v / 2 ≤ p) (h2 : 2 * p ≤ q + t) :
    re37Q v t p q = (v - p) / t ∧ ∀ p', p' * re37Q v t p' q ≤ p * re37Q v t p q := by
  have hpv : p ≤ v := by linarith
  have hB : (q - p + t) / (2 * t) = (v - p) / t := by
    rw [show q - p + t = 2 * (v - p) by linarith, mul_div_mul_left _ _ two_ne_zero]
  have hQ : re37Q v t p q = (v - p) / t := by
    unfold re37Q
    rw [hB, min_self, clamp01_of_mem (div_nonneg (by linarith) ht.le)
      ((div_le_one ht).2 (by linarith))]
  refine ⟨hQ, fun p' => ?_⟩
  rw [hQ]
  have h0 : 0 ≤ p * ((v - p) / t) := mul_nonneg (by linarith) (div_nonneg (by linarith) ht.le)
  rcases le_or_gt p' 0 with hp' | hp'
  · have := clamp01_nonneg (min ((q - p' + t) / (2 * t)) ((v - p') / t))
    unfold re37Q
    nlinarith [mul_nonneg (neg_nonneg.2 hp') this]
  · unfold re37Q
    refine (re37_mul_clamp_le hp'.le _).trans (max_le h0 ?_)
    rcases le_total p p' with hpp | hpp
    · calc p' * min ((q - p' + t) / (2 * t)) ((v - p') / t) ≤ p' * ((v - p') / t) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hp'.le
        _ ≤ p * ((v - p) / t) := by
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_nonneg (sub_nonneg.2 hpp) (by linarith : 0 ≤ p' + p - v)]) ht.le
    · calc p' * min ((q - p' + t) / (2 * t)) ((v - p') / t) ≤ p' * ((q - p' + t) / (2 * t)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hp'.le
        _ ≤ p * ((q - p + t) / (2 * t)) := by
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right
              (by nlinarith [mul_nonneg (sub_nonneg.2 hpp) (by linarith : 0 ≤ q + t - p - p')])
              (by positivity)
        _ = p * ((v - p) / t) := by rw [hB]

/-- Every price pair on the kink `p + q = 2v − t` with `v/2 ≤ p, q` and `2p ≤ q + t`,
`2q ≤ p + t` is a Nash equilibrium of the duopoly (global best responses). -/
theorem re37_kink_nash (ht : 0 < t) (hv : 0 < v) (hv2 : v ≤ 2 * t) {p q : ℝ}
    (hk : p + q = 2 * v - t) (h1 : v / 2 ≤ p) (h2 : 2 * p ≤ q + t) (h3 : v / 2 ≤ q)
    (h4 : 2 * q ≤ p + t) :
    IsNashPair (re37Profit1 v t) (re37Profit2 v t) p q := by
  unfold IsNashPair
  simp only [re37Profit1, re37Profit2, re37Demand1_eq ht, re37Demand2_eq ht]
  exact ⟨(re37_kink_br ht hv hv2 hk h1 h2).2, (re37_kink_br ht hv hv2 (by linarith) h3 h4).2⟩

/-- **Review Exercise 37(i)** (Tirole, p. 470), duopoly. For `t ≤ v ≤ 3t/2`, if firm 2 enters,
both firms charging `v − t/2` is a Nash equilibrium (global best responses) and each firm's
duopoly profit is `½(v − t/2)`. -/
theorem review_exercise_37_i_duopoly (ht : 0 < t) (hv1 : t ≤ v) (hv2 : v ≤ 3 * t / 2) :
    IsNashPair (re37Profit1 v t) (re37Profit2 v t) (v - t / 2) (v - t / 2) ∧
      re37Profit1 v t (v - t / 2) (v - t / 2) = re37Duo v t ∧
      re37Profit2 v t (v - t / 2) (v - t / 2) = re37Duo v t := by
  have hv : 0 < v := by linarith
  have hk := re37_kink_br ht hv (by linarith) (p := v - t / 2) (q := v - t / 2) (by ring)
    (by linarith) (by linarith)
  have hval : (v - t / 2) * ((v - (v - t / 2)) / t) = re37Duo v t := by
    unfold re37Duo; field_simp; ring
  refine ⟨re37_kink_nash ht hv (by linarith) (by ring) (by linarith) (by linarith)
    (by linarith) (by linarith), ?_, ?_⟩
  · rw [re37Profit1, re37Demand1_eq ht, hk.1, hval]
  · rw [re37Profit2, re37Demand2_eq ht, hk.1, hval]

/-- **Review Exercise 37(i)** (Tirole, p. 470): `v − t/2` is the only symmetric duopoly
equilibrium price (for `t ≤ v ≤ 3t/2`). -/
theorem review_exercise_37_i_symm_unique (ht : 0 < t) (hv1 : t ≤ v) (hv2 : v ≤ 3 * t / 2)
    {p : ℝ} (h : IsNashPair (re37Profit1 v t) (re37Profit2 v t) p p) : p = v - t / 2 := by
  have hd := h.1
  simp only [re37Profit1, re37Demand1_eq ht] at hd
  have hhalf : (p - p + t) / (2 * t) = 1 / 2 := by
    rw [sub_self, zero_add]; field_simp
  have hQpp : re37Q v t p p = clamp01 (min (1 / 2) ((v - p) / t)) := by
    unfold re37Q; rw [hhalf]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hA : 1 / 2 < (v - p) / t := by rw [lt_div_iff₀ ht]; linarith
    have hQ : re37Q v t p p = 1 / 2 := by
      rw [hQpp, min_eq_left hA.le, clamp01_of_mem (by norm_num) (by norm_num)]
    rcases lt_or_ge p 0 with hp0 | hp0
    · have h1 := hd v
      have hv0 : re37Q v t v p = 0 := by
        unfold re37Q; rw [sub_self, zero_div]; exact clamp01_of_nonpos (min_le_right _ _)
      rw [hQ, hv0] at h1
      linarith
    · rcases lt_or_eq_of_le hv2 with hv3 | hv3
      · have h1 := hd (v - t / 2)
        have hz : re37Q v t (v - t / 2) p = (p - (v - t / 2) + t) / (2 * t) := by
          unfold re37Q
          rw [min_eq_left, clamp01_of_mem]
          · exact div_nonneg (by linarith) (by positivity)
          · exact (div_le_one (by positivity)).2 (by linarith)
          · rw [div_le_div_iff₀ (by positivity) ht]; nlinarith
        rw [hQ, hz, mul_div_assoc', div_le_iff₀ (by positivity)] at h1
        nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < t - (v - t / 2)), ht]
      · have hpt : p < t := by linarith
        have h1 := hd ((p + t) / 2)
        have hB : (p - (p + t) / 2 + t) / (2 * t) = (p + t) / (4 * t) := by
          field_simp; ring
        have hz : re37Q v t ((p + t) / 2) p = (p + t) / (4 * t) := by
          unfold re37Q
          rw [hB, min_eq_left, clamp01_of_mem]
          · exact div_nonneg (by linarith) (by positivity)
          · exact (div_le_one (by positivity)).2 (by linarith)
          · rw [div_le_div_iff₀ (by positivity) ht]
            nlinarith [mul_le_mul_of_nonneg_left hpt.le ht.le]
        have he : (p + t) / 2 * ((p + t) / (4 * t)) = (p + t) ^ 2 / (8 * t) := by
          field_simp; ring
        rw [hQ, hz, he, div_le_iff₀ (by positivity)] at h1
        nlinarith [mul_pos (sub_pos.2 hpt) (sub_pos.2 hpt)]
  · have hA : (v - p) / t < 1 / 2 := by rw [div_lt_iff₀ ht]; linarith
    have hQ : re37Q v t p p = clamp01 ((v - p) / t) := by rw [hQpp, min_eq_right hA.le]
    have h1 := hd (v - t / 2)
    have hz : re37Q v t (v - t / 2) p = 1 / 2 := by
      unfold re37Q
      have e : (v - (v - t / 2)) / t = 1 / 2 := by field_simp; ring
      rw [e, min_eq_right, clamp01_of_mem (by norm_num) (by norm_num)]
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hz, hQ] at h1
    have hp0 : 0 < p := by linarith
    have hb := re37_mul_clamp_le hp0.le ((v - p) / t)
    have hm : max 0 (p * ((v - p) / t)) < (v - t / 2) * (1 / 2) := by
      apply max_lt (by nlinarith)
      rw [mul_div_assoc', div_lt_iff₀ ht]
      nlinarith [mul_pos (sub_pos.2 hgt) (by linarith : 0 < p - t / 2)]
    linarith

/-- **Review Exercise 37(i)**, departure: the duopoly also has ASYMMETRIC equilibria. With
`t = 4`, `v = 5` (so `t ≤ v ≤ 3t/2`) the prices `(14/5, 16/5)` form a Nash equilibrium; the
symmetric price is `v − t/2 = 3`. -/
theorem review_exercise_37_i_asymm :
    IsNashPair (re37Profit1 5 4) (re37Profit2 5 4) (14 / 5) (16 / 5) ∧ (4 : ℝ) ≤ 5 ∧
      (5 : ℝ) ≤ 3 * 4 / 2 ∧ (14 / 5 : ℝ) ≠ 16 / 5 :=
  ⟨re37_kink_nash (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num, by norm_num⟩

/-! ### Review Exercise 37(ii): Milgrom-Roberts limit pricing on the line -/

/-- The demand parameter of type `b` (`true` = `v̲`, the type that does not attract entry). -/
def re37Val (vl vh : ℝ) (b : Bool) : ℝ := if b then vl else vh

/-- **Review Exercise 37(ii)** (Tirole, p. 470). The Milgrom-Roberts game of §9.4 (`LPModel`) for
the linear city: type `true` has demand parameter `v̲`, type `false` has `v̄`; first-period
monopoly profit `re37Mono v`, monopoly price `v/2`, second-period duopoly profit `½(v − t/2)`
for the incumbent and for the entrant (who learns `v` before competing), the entrant's net of
the entry cost `f`, discount factor `δ`. -/
noncomputable def re37LP (vl vh t f δ : ℝ) : LPModel where
  M b p := re37Mono (re37Val vl vh b) t p
  pm b := re37Val vl vh b / 2
  D1 b := re37Duo (re37Val vl vh b) t
  D2 b := re37Duo (re37Val vl vh b) t - f
  δ := δ

/-- The assumptions of Review Exercise 37(ii): `t ≤ v̲`, `v̄ ≤ 3t/2`, the entry cost strictly
between `½(v̲ − t/2)` and `½(v̄ − t/2)` (so `v̲ < v̄`), and `δ > 0`. -/
structure RE37Hyp (vl vh t f δ : ℝ) : Prop where
  t_pos : 0 < t
  t_le : t ≤ vl
  le_vh : vh ≤ 3 * t / 2
  f_lo : re37Duo vl t < f
  f_hi : f < re37Duo vh t
  δ_pos : 0 < δ

/-- An instance of `RE37Hyp`: `t = 2`, `v̲ = 2`, `v̄ = 3`, `f = 3/4`, `δ = 1`. -/
theorem re37Hyp_instance : RE37Hyp 2 3 2 (3 / 4) 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num [re37Duo], by norm_num [re37Duo],
    by norm_num⟩

variable {vl vh f δ : ℝ}

theorem RE37Hyp.lt (h : RE37Hyp vl vh t f δ) : vl < vh := by
  have := h.f_lo; have := h.f_hi; unfold re37Duo at *; linarith

/-- `M(v) − D(v) = (v − t)²/4t`: the gain from monopolising the second period. -/
theorem re37_gap (ht : 0 < t) (v : ℝ) : v ^ 2 / (4 * t) - re37Duo v t = (v - t) ^ 2 / (4 * t) := by
  unfold re37Duo; field_simp; ring

/-- The conditions of Review Exercise 37(ii)(b) in polynomial form. -/
theorem re37_poly (ht : 0 < t) (v M δ : ℝ) :
    (δ * (v ^ 2 / (4 * t) - re37Duo v t) ≤ v ^ 2 / (4 * t) - M ↔
        δ * (v - t) ^ 2 ≤ v ^ 2 - 4 * t * M) ∧
      (v ^ 2 / (4 * t) - M ≤ δ * (v ^ 2 / (4 * t) - re37Duo v t) ↔
        v ^ 2 - 4 * t * M ≤ δ * (v - t) ^ 2) := by
  have e1 : δ * (v ^ 2 / (4 * t) - re37Duo v t) = δ * (v - t) ^ 2 / (4 * t) := by
    rw [re37_gap ht, mul_div_assoc']
  have e2 : v ^ 2 / (4 * t) - M = (v ^ 2 - 4 * t * M) / (4 * t) := by field_simp
  have h4 : (0 : ℝ) < 4 * t := by positivity
  rw [e1, e2, div_le_div_iff_of_pos_right h4, div_le_div_iff_of_pos_right h4]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem RE37Hyp.val_ge (h : RE37Hyp vl vh t f δ) (b : Bool) : t ≤ re37Val vl vh b := by
  cases b
  · simp only [re37Val, Bool.false_eq_true, ↓reduceIte]; linarith [h.lt, h.t_le]
  · exact h.t_le

theorem RE37Hyp.val_le (h : RE37Hyp vl vh t f δ) (b : Bool) : re37Val vl vh b ≤ 3 * t / 2 := by
  cases b
  · exact h.le_vh
  · simp only [re37Val, ↓reduceIte]; linarith [h.lt, h.le_vh]

/-- In `re37LP`, `Mᵗ = v²/4t`. -/
theorem re37LP_Mm (h : RE37Hyp vl vh t f δ) (b : Bool) :
    (re37LP vl vh t f δ).Mm b = re37Val vl vh b ^ 2 / (4 * t) :=
  re37Mono_half h.t_pos (by linarith [h.val_ge b, h.t_pos]) (by linarith [h.val_le b, h.t_pos])

/-- The incumbent's total payoff in `re37LP`. -/
theorem re37LP_pay (h : RE37Hyp vl vh t f δ) (b : Bool) (p : ℝ) (c : Bool) :
    (re37LP vl vh t f δ).pay b p c = re37Mono (re37Val vl vh b) t p +
      δ * (if c then re37Duo (re37Val vl vh b) t else re37Val vl vh b ^ 2 / (4 * t)) := by
  unfold LPModel.pay; rw [re37LP_Mm h]; rfl

/-- The entrant's expected profit in `re37LP`. -/
theorem re37LP_entProfit (ν : ℝ) :
    (re37LP vl vh t f δ).entProfit ν = ν * (re37Duo vl t - f) + (1 - ν) * (re37Duo vh t - f) :=
  rfl

/-- Necessary conditions for a separating PBE of `re37LP` (Review Exercise 37(ii)(a),(b)). -/
theorem re37_nec (h : RE37Hyp vl vh t f δ) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool} {μ : ℝ → ℝ}
    (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    s false = vh / 2 ∧ e (s false) = true ∧ e (s true) = false ∧
      δ * (vh ^ 2 / (4 * t) - re37Duo vh t) ≤ vh ^ 2 / (4 * t) - re37Mono vh t (s true) ∧
      vl ^ 2 / (4 * t) - re37Mono vl t (s true) ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t) := by
  have ht := h.t_pos
  obtain ⟨h1, h0⟩ := (LPModel.claim_9_4_c hp).1 hs
  have hgap : ∀ v, re37Duo v t ≤ v ^ 2 / (4 * t) := fun v => by
    have := re37_gap ht v
    have : 0 ≤ (v - t) ^ 2 / (4 * t) := by positivity
    linarith
  have eH : e (s false) = true := by
    have hb := (hp.2.2.2.2 (s false)).2.2.2
    rw [h0, re37LP_entProfit] at hb
    cases he : e (s false)
    · have := hb he; have := h.f_hi; linarith
    · rfl
  have eL : e (s true) = false := by
    have hb := (hp.2.2.2.2 (s true)).2.2.1
    rw [h1, re37LP_entProfit] at hb
    cases he : e (s true)
    · rfl
    · have := hb he; have := h.f_lo; linarith
  have hvh : 0 < vh := by linarith [h.lt, h.t_le]
  have hvl : 0 < vl := by linarith [h.t_le]
  have hite : ∀ v (c : Bool), δ * re37Duo v t ≤
      δ * (if c = true then re37Duo v t else v ^ 2 / (4 * t)) := by
    intro v c
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (hgap v) h.δ_pos.le
  have dH := hp.1 false (vh / 2)
  rw [eH] at dH
  simp only [re37LP_pay h, re37Val, Bool.false_eq_true, ↓reduceIte] at dH
  rw [re37Mono_half ht hvh.le (by linarith [h.le_vh])] at dH
  have := hite vh (e (vh / 2))
  have hsF : s false = vh / 2 := by
    by_contra hne
    have := re37Mono_lt ht hvh hne
    linarith
  have d99 := hp.1 false (s true)
  rw [eL, eH] at d99
  simp only [re37LP_pay h, re37Val, Bool.false_eq_true, ↓reduceIte] at d99
  rw [hsF, re37Mono_half ht hvh.le (by linarith [h.le_vh])] at d99
  have d910 := hp.1 true (vl / 2)
  rw [eL] at d910
  simp only [re37LP_pay h, re37Val, Bool.false_eq_true, ↓reduceIte] at d910
  rw [re37Mono_half ht hvl.le (by linarith [h.lt, h.le_vh])] at d910
  have := hite vl (e (vl / 2))
  refine ⟨hsF, eH, eL, by nlinarith, by nlinarith⟩

/-- **Review Exercise 37(ii)(a)** (Tirole, p. 470). In every separating PBE the high-demand type
`v̄` charges its monopoly price `v̄/2` (and entry follows), while the price of type `v̲` deters
entry. -/
theorem review_exercise_37_ii_a (h : RE37Hyp vl vh t f δ) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    s false = vh / 2 ∧ e (s false) = true ∧ e (s true) = false :=
  let ⟨a1, a2, a3, _⟩ := re37_nec h hp hs; ⟨a1, a2, a3⟩

/-- **Review Exercise 37(ii)(b)** (Tirole, p. 470), the conditions on the price `p₁` of type `v̲`
in every separating PBE, the analogues of (9.9) and (9.10):
`M(v̄) − M_{v̄}(p₁) ≥ δ(M(v̄) − D(v̄))` and `M(v̲) − M_{v̲}(p₁) ≤ δ(M(v̲) − D(v̲))`, with
`M(v) = v²/4t`, `D(v) = ½(v − t/2)`. -/
theorem review_exercise_37_ii_b (h : RE37Hyp vl vh t f δ) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    δ * (vh ^ 2 / (4 * t) - re37Duo vh t) ≤ vh ^ 2 / (4 * t) - re37Mono vh t (s true) ∧
      vl ^ 2 / (4 * t) - re37Mono vl t (s true) ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t) :=
  let ⟨_, _, _, a4, a5⟩ := re37_nec h hp hs; ⟨a4, a5⟩

/-- **Review Exercise 37(ii)(b)** (Tirole, p. 470), sufficiency: every price `p₁` satisfying the
two conditions is the price of type `v̲` in a separating PBE (type `v̄` at `v̄/2`, off-path belief
`v = v̄`, entry iff `p ≠ p₁`), for every prior `x`. -/
theorem review_exercise_37_ii_b_suff (h : RE37Hyp vl vh t f δ) {pL : ℝ}
    (h99 : δ * (vh ^ 2 / (4 * t) - re37Duo vh t) ≤ vh ^ 2 / (4 * t) - re37Mono vh t pL)
    (h910 : vl ^ 2 / (4 * t) - re37Mono vl t pL ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t))
    (x : ℝ) :
    (re37LP vl vh t f δ).IsLPPBE x (LPModel.sepStrat (m := re37LP vl vh t f δ) pL)
        (LPModel.sepEntry pL) (LPModel.sepBel pL) ∧
      IsSeparating (LPModel.sepStrat (m := re37LP vl vh t f δ) pL) := by
  have ht := h.t_pos
  have hvh : 0 < vh := by linarith [h.lt, h.t_le]
  have hvl : 0 < vl := by linarith [h.t_le]
  have hMh := re37Mono_half ht hvh.le (by linarith [h.le_vh])
  have hgH : 0 < δ * (vh ^ 2 / (4 * t) - re37Duo vh t) := by
    rw [re37_gap ht]
    have : 0 < vh - t := by linarith [h.lt, h.t_le]
    exact mul_pos h.δ_pos (div_pos (pow_pos this 2) (by positivity))
  have hne : vh / 2 ≠ pL := by
    intro heq
    rw [← heq, hMh] at h99
    linarith
  have hst : LPModel.sepStrat (m := re37LP vl vh t f δ) pL true = pL := rfl
  have hsf : LPModel.sepStrat (m := re37LP vl vh t f δ) pL false = vh / 2 := rfl
  have eL : LPModel.sepEntry pL pL = false := by simp [LPModel.sepEntry]
  have eH : LPModel.sepEntry pL (vh / 2) = true := by simp [LPModel.sepEntry, hne]
  have hmaxH := re37Mono_le ht hvh (by linarith [h.le_vh])
  have hmaxL := re37Mono_le ht hvl (by linarith [h.lt, h.le_vh])
  have hgapL : 0 ≤ δ * (vl ^ 2 / (4 * t) - re37Duo vl t) := by
    rw [re37_gap ht]; exact mul_nonneg h.δ_pos.le (by positivity)
  refine ⟨⟨fun b p => ?_, fun p h1 h2 => ?_, fun p h1 _ => ?_, fun p h1 h2 => ?_,
    fun p => ?_⟩, ?_⟩
  · by_cases hp : p = pL
    · subst hp
      cases b
      · rw [hsf, eH, eL, re37LP_pay h, re37LP_pay h]
        simp only [re37Val, Bool.false_eq_true, ↓reduceIte]
        rw [hMh]; linarith
      · rw [hst]
    · have he : LPModel.sepEntry pL p = true := by simp [LPModel.sepEntry, hp]
      rw [he]
      cases b
      · rw [hsf, eH, re37LP_pay h, re37LP_pay h]
        simp only [re37Val, Bool.false_eq_true, ↓reduceIte]
        rw [hMh]; linarith [hmaxH p]
      · rw [hst, eL, re37LP_pay h, re37LP_pay h]
        simp only [re37Val, Bool.false_eq_true, ↓reduceIte]
        linarith [hmaxL p]
  · rw [hst] at h1; rw [hsf] at h2; exact absurd (h2.trans h1.symm) hne
  · rw [hst] at h1; simp [LPModel.sepBel, ← h1]
  · rw [hsf] at h1; rw [hst] at h2; simp [LPModel.sepBel, ← h1, hne]
  · by_cases hp : p = pL
    · simp only [LPModel.sepBel, LPModel.sepEntry, hp, ↓reduceIte, re37LP_entProfit]
      refine ⟨zero_le_one, le_rfl, fun h' => absurd h' (by decide), fun _ => ?_⟩
      have := h.f_lo; linarith
    · simp only [LPModel.sepBel, LPModel.sepEntry, hp, ↓reduceIte, re37LP_entProfit]
      refine ⟨le_rfl, zero_le_one, fun _ => ?_, fun h' => absurd h' (by decide)⟩
      have := h.f_hi; linarith
  · exact fun heq => hne heq.symm

/-- **Review Exercise 37(ii)(b)** (Tirole, p. 470): how `p₁` compares with `v̲/2`. If the
full-information price `v̲/2` does not separate, i.e. `(v̄ − v̲)² < δ(v̄ − t)²` (the analogue of
(9.11)), then in every separating PBE type `v̲` charges strictly less than `v̲/2`: limit pricing
(for `δ ≤ 1`). -/
theorem review_exercise_37_ii_b_lt (h : RE37Hyp vl vh t f δ) (hδ1 : δ ≤ 1)
    (h911 : (vh - vl) ^ 2 < δ * (vh - t) ^ 2) {x : ℝ} {s : Bool → ℝ} {e : ℝ → Bool}
    {μ : ℝ → ℝ} (hp : (re37LP vl vh t f δ).IsLPPBE x s e μ) (hs : IsSeparating s) :
    s true < vl / 2 := by
  have ht := h.t_pos
  have hlt := h.lt
  have htl := h.t_le
  have hle := h.le_vh
  obtain ⟨hA, hB⟩ := review_exercise_37_ii_b h hp hs
  rw [(re37_poly ht _ _ _).1] at hA
  rw [(re37_poly ht _ _ _).2] at hB
  by_contra hge
  rw [not_lt] at hge
  have hδ0 := h.δ_pos
  rcases le_or_gt (s true) (vh / 2) with h1 | h1
  · rw [re37Mono_mid ht (by linarith) (by linarith)] at hA
    nlinarith [mul_nonneg (by linarith : 0 ≤ vh - 2 * s true) (by linarith : 0 ≤ 2 * s true - vl)]
  · rcases le_or_gt (s true) vl with h2 | h2
    · rw [re37Mono_mid ht (by linarith) (by linarith)] at hA
      rw [re37Mono_mid ht (by linarith) (by linarith)] at hB
      have k1 : δ * (vl - t) ^ 2 ≤ δ * (vh - t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hδ0.le
      nlinarith [mul_pos (by linarith : 0 < vh - vl) (by linarith : 0 < 4 * s true - vl - vh)]
    · rw [re37Mono_high ht h2.le] at hB
      have k1 : δ * (vl - t) ^ 2 ≤ (vl - t) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hδ1
      nlinarith [mul_pos ht (by linarith : 0 < 2 * vl - t)]

/-- **Review Exercise 37(ii)(b)**, converse: if `δ(v̄ − t)² ≤ (v̄ − v̲)²`, the full-information
monopoly price `v̲/2` is itself the price of type `v̲` in a separating PBE (no limit pricing). -/
theorem review_exercise_37_ii_b_ge (h : RE37Hyp vl vh t f δ)
    (h911 : δ * (vh - t) ^ 2 ≤ (vh - vl) ^ 2) (x : ℝ) :
    (re37LP vl vh t f δ).IsLPPBE x (LPModel.sepStrat (m := re37LP vl vh t f δ) (vl / 2))
        (LPModel.sepEntry (vl / 2)) (LPModel.sepBel (vl / 2)) ∧
      IsSeparating (LPModel.sepStrat (m := re37LP vl vh t f δ) (vl / 2)) := by
  have ht := h.t_pos
  have hlt := h.lt
  have htl := h.t_le
  have hle := h.le_vh
  refine review_exercise_37_ii_b_suff h ?_ ?_ x
  · rw [(re37_poly ht _ _ _).1, re37Mono_mid ht (by linarith) (by linarith)]
    nlinarith
  · rw [(re37_poly ht _ _ _).2, re37Mono_mid ht (by linarith) (by linarith)]
    nlinarith [mul_nonneg h.δ_pos.le (sq_nonneg (vl - t))]

/-- **Review Exercise 37(ii)(c)** (Tirole, p. 470). For `δ = 1` and `v̄ = 3t/2`: `t/2` is the
price of type `v̲` in a separating PBE, it is the ONLY separating price (so it is the least-cost
separating price), type `v̄` charges `3t/4`, and `t/2 ≤ v̲/2`, with `t/2 < v̲/2` iff `v̲ > t`. -/
theorem review_exercise_37_ii_c (h : RE37Hyp vl vh t f δ) (hδ : δ = 1) (hvh : vh = 3 * t / 2)
    (x : ℝ) :
    ((re37LP vl vh t f δ).IsLPPBE x (LPModel.sepStrat (m := re37LP vl vh t f δ) (t / 2))
        (LPModel.sepEntry (t / 2)) (LPModel.sepBel (t / 2)) ∧
      IsSeparating (LPModel.sepStrat (m := re37LP vl vh t f δ) (t / 2))) ∧
      (∀ s e μ, (re37LP vl vh t f δ).IsLPPBE x s e μ → IsSeparating s →
        s true = t / 2 ∧ s false = 3 * t / 4) ∧
      t / 2 ≤ vl / 2 ∧ (t / 2 < vl / 2 ↔ t < vl) := by
  have ht := h.t_pos
  have hlt := h.lt
  have htl := h.t_le
  refine ⟨review_exercise_37_ii_b_suff h ?_ ?_ x, fun s e μ hp hs => ?_, by linarith,
    ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
  · rw [(re37_poly ht _ _ _).1, re37Mono_mid ht (by linarith) (by linarith), hδ, hvh]
    nlinarith
  · rw [(re37_poly ht _ _ _).2, re37Mono_mid ht (by linarith) (by linarith), hδ]
    nlinarith
  · have hsF := (review_exercise_37_ii_a h hp hs).1
    refine ⟨?_, by rw [hsF, hvh]; ring⟩
    obtain ⟨hA, hB⟩ := review_exercise_37_ii_b h hp hs
    rw [(re37_poly ht _ _ _).1, hδ, hvh] at hA
    rw [(re37_poly ht _ _ _).2, hδ] at hB
    set p := s true
    rcases le_or_gt p (vl - t) with h1 | h1
    · rw [re37Mono_low ht h1] at hB
      nlinarith
    rcases le_or_gt p vl with h2 | h2
    · rw [re37Mono_mid ht h1.le h2] at hB
      have hp1 : t / 2 ≤ p := by
        by_contra hc
        rw [not_le] at hc
        nlinarith [mul_pos (by linarith : 0 < t / 2 - p) (by linarith : 0 < vl - t / 2 - p)]
      have hp2 : p ≤ vl - t / 2 := by
        by_contra hc
        rw [not_le] at hc
        nlinarith [mul_pos (by linarith : 0 < p - t / 2) (by linarith : 0 < p - (vl - t / 2))]
      rw [re37Mono_mid ht (by linarith) (by linarith)] at hA
      by_contra hc
      have hp3 : t / 2 < p := lt_of_le_of_ne hp1 (Ne.symm hc)
      nlinarith [mul_pos (by linarith : 0 < p - t / 2) (by linarith : 0 < t - p)]
    · rw [re37Mono_high ht h2.le] at hB
      nlinarith

/-- **Review Exercise 37(ii)(c)**, correction: the printed strict `p₁ = t/2 < v̲/2` fails at the
admissible boundary `v̲ = t`. With `t = 2`, `v̲ = 2`, `v̄ = 3 = 3t/2`, `f = 3/4`, `δ = 1` all
assumptions hold, and in every separating PBE type `v̲` charges `t/2 = 1 = v̲/2`. -/
theorem review_exercise_37_ii_c_counter (x : ℝ) :
    RE37Hyp 2 3 2 (3 / 4) 1 ∧
      (∀ s e μ, (re37LP 2 3 2 (3 / 4) 1).IsLPPBE x s e μ → IsSeparating s → s true = 2 / 2) ∧
      ¬ ((2 : ℝ) / 2 < 2 / 2) :=
  ⟨re37Hyp_instance,
    fun s e μ hp hs => ((review_exercise_37_ii_c re37Hyp_instance rfl (by norm_num) x).2.1
      s e μ hp hs).1, lt_irrefl _⟩

/-- **Review Exercise 37(ii)(c)**, bridge: for a nondegenerate prior the equilibrium at `t/2` is
MWG's perfect Bayesian equilibrium (Appendix A to Chapter 13) of the signalling game `lpGame`. -/
theorem review_exercise_37_ii_c_isPBE (h : RE37Hyp vl vh t f δ) (hδ : δ = 1)
    (hvh : vh = 3 * t / 2) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (lpGame (re37LP vl vh t f δ)).IsPBE (lpPrior x)
      (LPModel.sepStrat (m := re37LP vl vh t f δ) (t / 2))
      (fun a _ => LPModel.sepEntry (t / 2) a) (lpBel (LPModel.sepBel (t / 2))) :=
  (isLPPBE_iff_isPBE _ hx0 hx1 _ _ _).1 (review_exercise_37_ii_c h hδ hvh x).1.1

/-! ### Review Exercise 38 -/

/-- **Review Exercise 38** (Tirole, p. 470). The entry game as Chapter 9's chain-store game: the
entrant earns `1` if the incumbent acquiesces and `−1` if it preys; the incumbent earns `4` without
entry, `2` after acquiescence and `1 = 2 − 1` after predation. -/
def re38Chain : ChainStore := ⟨1, 1, 4, 2, 1⟩

/-- **Review Exercise 38(i)** (Tirole, p. 470). The perfect equilibrium of the one-shot game is
unique: the entrant enters and the incumbent acquiesces; payoffs `(2, 1)`. -/
theorem review_exercise_38_i :
    (∀ ent pr, re38Chain.IsSPE 1 ent pr → ent [] = true ∧ pr [] = false) ∧
      re38Chain.IsSPE 1 (fun _ => true) (fun _ => false) ∧
      re38Chain.incVal (fun _ => true) (fun _ => false) 1 [] = 2 ∧
      re38Chain.entPay (fun _ => false) [] true = 1 := by
  refine ⟨fun ent pr hs => ChainStore.footnote_9_47 (by norm_num [re38Chain])
    (by norm_num [re38Chain]) hs [] (by simp), ChainStore.footnote_9_47_exists
    (by norm_num [re38Chain]) (by norm_num [re38Chain]) 1, ?_, ?_⟩
  · simp [ChainStore.incVal, re38Chain]
  · simp [ChainStore.entPay, re38Chain]

/-- **Review Exercise 38(ii)** (Tirole, p. 470). Repeated twice (`δ = 1`) under complete
information, every perfect equilibrium has entry and acquiescence after every history (Selten's
chain-store paradox), and that profile is a perfect equilibrium. -/
theorem review_exercise_38_ii :
    (∀ ent pr, re38Chain.IsSPE 2 ent pr →
        ∀ h : List (Option Bool), h.length < 2 → ent h = true ∧ pr h = false) ∧
      re38Chain.IsSPE 2 (fun _ => true) (fun _ => false) :=
  ⟨fun _ _ hs h hh => ChainStore.footnote_9_47 (by norm_num [re38Chain])
    (by norm_num [re38Chain]) hs h hh, ChainStore.footnote_9_47_exists
    (by norm_num [re38Chain]) (by norm_num [re38Chain]) 2⟩

/-- **Review Exercise 38(iii)** (Tirole, p. 470). The game of (iii) as §9.6's two-market game:
with probability `1 − α` the incumbent "enjoys preying" (and preys), with probability `α` it has
the payoffs of (i). -/
def re38TM (α : ℝ) : TwoMarket := ⟨1 - α, 1, 1, 4, 2, 1⟩

theorem re38TM_hyp {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : (re38TM α).Hyp :=
  ⟨by simp only [re38TM]; linarith, by simp only [re38TM]; linarith, by norm_num [re38TM],
    by norm_num [re38TM], by norm_num [re38TM], by norm_num [re38TM]⟩

/-- **Review Exercise 38(iii)** (Tirole, p. 470), the incumbent that enjoys preying: preying is
strictly better in period 2 (`3 > 2`) and weakly dominant in period 1, whatever the entry
probabilities `e_P`, `e_A` after predation and acquiescence (it then preys if entry occurs). -/
theorem review_exercise_38_iii_strong {eP eA : ℝ} (hP : eP ≤ 1) (hA : 0 ≤ eA) :
    (2 : ℝ) < 3 ∧ 2 + (eA * 3 + (1 - eA) * 4) ≤ 3 + (eP * 3 + (1 - eP) * 4) :=
  ⟨by norm_num, by linarith⟩

/-- **Review Exercise 38(iii)** (Tirole, p. 470). The incumbent with the payoffs of (i) does NOT
play as in (ii) (always acquiesce): in every PBE it preys with positive probability in period 1. -/
theorem review_exercise_38_iii {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) : 0 < P.σ1 :=
  TwoMarket.claim_9_6_a (re38TM_hyp h0 h1) (by norm_num [re38TM]) hP

/-- In every PBE of the game of Review Exercise 38(iii), if the weak incumbent acquiesces with
positive probability in period 1, then `α σ₁ = 1 − α`, the posterior after predation is `1/2`,
the second entrant then enters with probability `1/2`, and after acquiescence it knows the
incumbent is weak and enters. -/
theorem re38_interior {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) (hσ : P.σ1 < 1) :
    α * P.σ1 = 1 - α ∧ P.μ (some true) = 1 / 2 ∧ P.e2 (some true) = 1 / 2 ∧
      P.μ (some false) = 0 ∧ P.e2 (some false) = 1 := by
  have hG := re38TM_hyp h0 h1
  have hσ2 := fun h => TwoMarket.claim_9_6_a_market2 hG hP h
  have hpos := review_exercise_38_iii h0 h1 hP
  obtain ⟨hμF, he2F, hwF⟩ := TwoMarket.tm_after_acq hG hP hσ
  obtain ⟨_, hS1, hE2, _, hBT, _, _, _⟩ := id hP
  have hwT : (re38TM α).weak2 P (some true) = 4 - 2 * P.e2 (some true) := by
    simp only [TwoMarket.weak2, re38TM, hσ2]; ring
  have hw3 : (re38TM α).weak2 P (some true) = 3 := by
    have a1 := hS1.2.2.1 hpos
    have a2 := hS1.2.2.2 hσ
    rw [hwF] at a1 a2
    rw [show (re38TM α).duo = 2 from rfl, show (re38TM α).f = 1 from rfl] at a1 a2
    linarith
  have he : P.e2 (some true) = 1 / 2 := by linarith
  have hent : (re38TM α).ent2Profit P (some true) = 1 - 2 * P.μ (some true) := by
    simp only [TwoMarket.ent2Profit, re38TM, hσ2]; ring
  have hμ : P.μ (some true) = 1 / 2 := by
    have a1 := (hE2 (some true)).2.2.1 (by rw [he]; norm_num)
    have a2 := (hE2 (some true)).2.2.2 (by rw [he]; norm_num)
    rw [hent] at a1 a2
    linarith
  have hB : P.μ (some true) * ((1 - α) + α * P.σ1) = 1 - α := by
    unfold BayesRule at hBT; simp only [re38TM] at hBT; linear_combination hBT
  rw [hμ] at hB
  exact ⟨by linarith, hμ, he, hμF, he2F⟩

/-- Bayes' rule when no entry occurred in period 1: the posterior is the prior `1 − α`. -/
theorem re38_none {α : ℝ} {P : TMProfile} (hP : (re38TM α).IsTMPBE P) : P.μ none = 1 - α := by
  have hBN := hP.2.2.2.2.2.2.1
  unfold BayesRule at hBN; simp only [re38TM] at hBN; linear_combination hBN

/-- **Review Exercise 38(iv)** (Tirole, p. 470), the case `α ≤ 1/2`. In every PBE the weak
incumbent preys for sure in period 1, so predation reveals nothing (posterior `1 − α`, the prior),
the first entrant stays out, and with no entry in period 1 the entrant does not learn the type;
for `α < 1/2` the second entrant also stays out. -/
theorem review_exercise_38_iv_le {α : ℝ} (h0 : 0 < α) (hα : α ≤ 1 / 2) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) :
    P.σ1 = 1 ∧ P.e1 = 0 ∧ P.μ (some true) = 1 - α ∧ P.μ none = 1 - α ∧
      (α < 1 / 2 → P.e2 none = 0) := by
  have h1 : α < 1 := by linarith
  have hG := re38TM_hyp h0 h1
  have hσ2 := fun h => TwoMarket.claim_9_6_a_market2 hG hP h
  obtain ⟨hE1, hS1, hE2, _, hBT, _, _, _⟩ := id hP
  have hσ : P.σ1 = 1 := by
    rcases eq_or_lt_of_le hS1.2.1 with e | e
    · exact e
    · have := (re38_interior h0 h1 hP e).1
      nlinarith
  have hμT : P.μ (some true) = 1 - α := by
    unfold BayesRule at hBT; simp only [re38TM] at hBT; rw [hσ] at hBT; linear_combination hBT
  have hent1 : (re38TM α).ent1Profit P = -1 := by
    simp only [TwoMarket.ent1Profit, re38TM, hσ]; ring
  have he1 : P.e1 = 0 := by
    rcases eq_or_lt_of_le hE1.1 with e | e
    · exact e.symm
    · have := hE1.2.2.1 e; rw [hent1] at this; linarith
  refine ⟨hσ, he1, hμT, re38_none hP, fun hlt => ?_⟩
  have hent : (re38TM α).ent2Profit P none = 2 * α - 1 := by
    simp only [TwoMarket.ent2Profit, re38TM, hσ2, re38_none hP]; ring
  rcases eq_or_lt_of_le (hE2 none).1 with e | e
  · exact e.symm
  · have := (hE2 none).2.2.1 e; rw [hent] at this; linarith

/-- **Review Exercise 38(iv)** (Tirole, p. 470), the case `α > 1/2`. In every PBE the weak
incumbent preys in period 1 with probability `σ₁ = (1 − α)/α ∈ (0, 1)`; after predation the
entrant's posterior is `1/2` (partial learning) and it enters with probability `1/2`; after
acquiescence it learns that the incumbent is weak and enters. With no entry in period 1 the
second entrant enters for sure. The first entrant's expected profit is `4α − 3`, so it stays out
for `α < 3/4` and enters for `α > 3/4` (a further threshold). -/
theorem review_exercise_38_iv_gt {α : ℝ} (hα : 1 / 2 < α) (h1 : α < 1) {P : TMProfile}
    (hP : (re38TM α).IsTMPBE P) :
    P.σ1 = (1 - α) / α ∧ P.μ (some true) = 1 / 2 ∧ P.e2 (some true) = 1 / 2 ∧
      P.μ (some false) = 0 ∧ P.e2 (some false) = 1 ∧ P.μ none = 1 - α ∧ P.e2 none = 1 ∧
      (re38TM α).ent1Profit P = 4 * α - 3 ∧ (α < 3 / 4 → P.e1 = 0) ∧ (3 / 4 < α → P.e1 = 1) := by
  have h0 : 0 < α := by linarith
  have hG := re38TM_hyp h0 h1
  have hσ2 := fun h => TwoMarket.claim_9_6_a_market2 hG hP h
  have hpos := review_exercise_38_iii h0 h1 hP
  obtain ⟨hE1, hS1, hE2, _, hBT, _, _, _⟩ := id hP
  have hσ : P.σ1 < 1 := by
    rcases eq_or_lt_of_le hS1.2.1 with e | e
    · exfalso
      have hμT : P.μ (some true) = 1 - α := by
        unfold BayesRule at hBT; simp only [re38TM] at hBT; rw [e] at hBT
        linear_combination hBT
      have hent : (re38TM α).ent2Profit P (some true) = 2 * α - 1 := by
        simp only [TwoMarket.ent2Profit, re38TM, hσ2, hμT]; ring
      have he2 : P.e2 (some true) = 1 := by
        rcases eq_or_lt_of_le (hE2 (some true)).2.1 with e' | e'
        · exact e'
        · have := (hE2 (some true)).2.2.2 e'; rw [hent] at this; linarith
      have hwT : (re38TM α).weak2 P (some true) = 2 := by
        simp only [TwoMarket.weak2, re38TM, hσ2, he2]; ring
      have hwF : 2 ≤ (re38TM α).weak2 P (some false) := by
        have := (hE2 (some false)).2.1
        simp only [TwoMarket.weak2, re38TM, hσ2]; nlinarith
      have a1 := hS1.2.2.1 hpos
      rw [hwT] at a1
      simp only [re38TM] at a1 hwF
      linarith
    · exact e
  obtain ⟨hk, hμT, he2T, hμF, he2F⟩ := re38_interior h0 h1 hP hσ
  have hσv : P.σ1 = (1 - α) / α := by rw [eq_div_iff h0.ne']; linarith
  have hN := re38_none hP
  have hentN : (re38TM α).ent2Profit P none = 2 * α - 1 := by
    simp only [TwoMarket.ent2Profit, re38TM, hσ2, hN]; ring
  have he2N : P.e2 none = 1 := by
    rcases eq_or_lt_of_le (hE2 none).2.1 with e' | e'
    · exact e'
    · have := (hE2 none).2.2.2 e'; rw [hentN] at this; linarith
  have hent1 : (re38TM α).ent1Profit P = 4 * α - 3 := by
    simp only [TwoMarket.ent1Profit, re38TM]; linear_combination (-2) * hk
  refine ⟨hσv, hμT, he2T, hμF, he2F, hN, he2N, hent1, fun hlt => ?_, fun hgt => ?_⟩
  · rcases eq_or_lt_of_le hE1.1 with e | e
    · exact e.symm
    · have := hE1.2.2.1 e; rw [hent1] at this; linarith
  · rcases eq_or_lt_of_le hE1.2.1 with e | e
    · exact e
    · have := hE1.2.2.2 e; rw [hent1] at this; linarith

/-- **Review Exercise 38(iv)** (Tirole, p. 470): a PBE exists for every `0 < α < 1` (Chapter 9's
`claim_9_6_a_exists`), so the characterisations above describe the equilibrium. -/
theorem review_exercise_38_iv_exists {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ P, (re38TM α).IsTMPBE P :=
  (TwoMarket.claim_9_6_a_exists (re38TM_hyp h0 h1) (by norm_num [re38TM])).imp fun _ h => h.1

end TIO.InformationStrategicBehavior
