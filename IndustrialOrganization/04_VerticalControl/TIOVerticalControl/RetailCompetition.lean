/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.IntrabrandCompetition
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Retail competition, delegation and insurance

Tirole, §4.6 (introduction), §4.6.1, §4.6.1.1 and §4.6.1.2 up to Exercise 4.7, pp. 187-191, and
the Answer to Exercise 4.7, p. 201.

**Model.** Uncertainty is a finite state space `Ω` with probabilities (`RCDist`, expectation
`RCDist.expect`); in state `ω` demand is `D(p, d ω)` and the common retail cost per unit is
`γ ω`. The manufacturer offers the `n` retailers a two-part tariff `T(q) = A + p_w q`
(Assumptions 1-3) together with either retail competition or exclusive territories
(Assumption 4). A retailer's profit is `(p − p_w − γ)q − A` (`rcRetailerProfit`), the
manufacturer's `n(A + p_w q) − c(nq)` (`rcManufacturerProfit`). Under competition the retail
price is `p_w + γ` and each retailer sells `D/n`; under exclusive territories each retailer
chooses his price ex post against `D/n` (`IsRCTerritoryChoice`). Retailers accept when
(4.6) `E U(profit) ≥ U(0)` holds (`IsRCParticipating`); infinite risk aversion is the
worst-case criterion (`IsRCParticipatingMin`). The sets of manufacturer profits the two
arrangements can achieve are `rcCompProfits` and `rcTerritoryProfits`.

**Results.**
* `claim_4_6_1_noUncertainty_et`, `claim_4_6_1_noUncertainty_rpm`: without uncertainty
  exclusive territories (with `p_w = c` and a fee) give the integrated profit, an upper bound for
  every arrangement, and RPM at the prevailing price duplicates any outcome.
* `claim_4_6_1_a`: `D = d − p` gives `pᵐ(d, γ) = (d + c + γ)/2`.
* `claim_4_6_1_b` (MWG Proposition 12.C.1 via `claim_4_3_5_a_bertrand`),
  `claim_4_6_1_b_linear`: competition prices at `p_w + γ`, unresponsive to `d`, full
  pass-through of `γ` (one half for the linear integrated price).
* `claim_4_6_1_c`, `rc_territoryChoice_iff`: under exclusive territories with `p_w = c` each
  retailer chooses `pᵐ(d, γ)`.
* `claim_4_6_1_d`: competing retailers are perfectly insured; `claim_4_6_1_e`: exclusive
  territories with `p_w = c` leave the manufacturer a deterministic profit `nA`.
* `eq_4_6`, `claim_4_6_1_f`: the participation constraint binds at the optimal fee.
* `footnote_4_42` (Jensen), `footnote_4_42_pratt` (`−U₁''/U₁' ≥ −U₂''/U₂'` gives
  `U₁ = h ∘ U₂` with `h` concave), `footnote_4_42_exp`, `footnote_4_42_exp_index`: the
  Arrow-Pratt theorem and the exponential family `U = −e^{−ξx}`.
* Proposition 1 (`claim_4_6_1_prop1`, alias `rc_proposition_1`): `claim_4_6_1_g`
  (competition profits do not depend on risk aversion; fee zero, `claim_4_6_1_g_fee`),
  `claim_4_6_1_h` (exclusive-territory profits fall with risk aversion), `claim_4_6_1_i`,
  `claim_4_6_1_i_strict` (risk neutrality: exclusive territories reach the expected integrated
  profit and beat competition), `claim_4_6_1_prop1_linear` (the sufficient conditions hold for
  `D = d − p`) and `exercise_4_7` with `exercise_4_7_fee`, `exercise_4_7_demand_bound`,
  `exercise_4_7_instance` (infinite risk aversion: competition with no fee and
  `p_w' = pᵐ(p_w + γ̄, d̲) − γ̄` beats exclusive territories).
* Instances of every hypothesis bundle: `claim_4_6_1_b_instance`, `claim_4_6_1_f_instance`,
  `claim_4_6_1_prop1_instance`, `exercise_4_7_instance`; `rc_sufficient_of_deriv` turns the
  derivative conditions of Proposition 1 into the monotone ones used.

**Departures.** Expectations are over a finite state space. Prices are positive, as in Ch 1's
monopoly price. Competition is Bertrand among identical retailers sharing demand equally; the
competitive arrangements compared are those with positive retail prices. "Proposition 1" is
made precise with achievable-profit sets: the competitive set is the same for all strictly
increasing `U`, the exclusive-territory set shrinks as `U` becomes more risk-averse (in the
`U₁ = h ∘ U₂` sense), and the difference of maxima grows. Exercise 4.7 assumes that a worst state
(lowest `d`, highest `γ`) has positive probability, demand is positive there at the
exclusive-territory price, and `p_w ≥ c` (as the Answer's chain uses).
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### Finite uncertainty -/

/-- A finite probability distribution over the states of nature `Ω` (Tirole, §4.6.1.1, p. 187:
the realizations of demand and retail cost; our departure: finitely many states). -/
structure RCDist (Ω : Type*) [Fintype Ω] where
  /-- The probability of each state. -/
  prob : Ω → ℝ
  /-- Probabilities are non-negative. -/
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to one. -/
  prob_sum : ∑ ω, prob ω = 1

variable {Ω : Type*} [Fintype Ω]

/-- The expectation `E f = Σ_ω P(ω) f(ω)` (Tirole, fn 38, p. 188: `E` over `d` and `γ`). -/
def RCDist.expect (P : RCDist Ω) (f : Ω → ℝ) : ℝ := ∑ ω, P.prob ω * f ω

/-- The expectation of a constant is the constant. -/
theorem rc_expect_const (P : RCDist Ω) (a : ℝ) : P.expect (fun _ => a) = a := by
  simp only [RCDist.expect, ← Finset.sum_mul, P.prob_sum, one_mul]

/-- The expectation is monotone. -/
theorem rc_expect_le (P : RCDist Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.prob_nonneg ω)

/-- The expectation is additive. -/
theorem rc_expect_add (P : RCDist Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp only [RCDist.expect, mul_add, Finset.sum_add_distrib]

/-- The expectation of a difference. -/
theorem rc_expect_sub (P : RCDist Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  simp only [RCDist.expect, mul_sub, Finset.sum_sub_distrib]

/-- The expectation commutes with multiplication by a constant. -/
theorem rc_expect_const_mul (P : RCDist Ω) (a : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => a * f ω) = a * P.expect f := by
  rw [RCDist.expect, RCDist.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Some state has positive probability. -/
theorem rc_exists_pos (P : RCDist Ω) : ∃ ω, 0 < P.prob ω := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ ω, P.prob ω = 0 :=
    Finset.sum_eq_zero fun ω _ => le_antisymm (hcon ω) (P.prob_nonneg ω)
  rw [P.prob_sum] at h0
  exact one_ne_zero h0

/-- A certainty equivalent `z` with `U(z) = E U(x)` exists for a continuous nondecreasing `U`
(Tirole, fn 42, p. 190). -/
theorem rc_exists_certaintyEquiv (P : RCDist Ω) {U : ℝ → ℝ} (hc : Continuous U) (hm : Monotone U)
    (x : Ω → ℝ) : ∃ z, U z = P.expect (fun ω => U (x ω)) := by
  obtain ⟨ω₀, -⟩ := rc_exists_pos P
  have hne : (Finset.univ : Finset Ω).Nonempty := ⟨ω₀, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ x hne
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ x hne
  have h1 : U (x a) ≤ P.expect (fun ω => U (x ω)) := by
    calc U (x a) = P.expect (fun _ => U (x a)) := (rc_expect_const P _).symm
      _ ≤ _ := rc_expect_le P fun ω => hm (ha ω (Finset.mem_univ _))
  have h2 : P.expect (fun ω => U (x ω)) ≤ U (x b) := by
    calc _ ≤ P.expect (fun _ => U (x b)) :=
          rc_expect_le P fun ω => hm (hb ω (Finset.mem_univ _))
      _ = U (x b) := rc_expect_const P _
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (ha b (Finset.mem_univ _)) hc.continuousOn ⟨h1, h2⟩
  exact ⟨z, hz⟩

/-- Jensen's inequality for `U₁ = h ∘ U₂` with `h` concave: `E U₁(x) ≤ h(E U₂(x))`. -/
theorem rc_jensen (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (x : Ω → ℝ) :
    P.expect (fun ω => U₁ (x ω)) ≤ h (P.expect (fun ω => U₂ (x ω))) := by
  have hJ := hh.le_map_sum (t := Finset.univ) (w := P.prob) (p := fun ω => U₂ (x ω))
    (fun ω _ => P.prob_nonneg ω) P.prob_sum (fun ω _ => hs _)
  simp only [smul_eq_mul] at hJ
  simpa only [RCDist.expect, hcomp] using hJ

/-! ### Footnote 42: the Arrow-Pratt theorem -/

/-- **Footnote 42** (Tirole, p. 190; Arrow 1970, Pratt 1964). If `U₁` is more risk-averse than
`U₂`, in the form `U₁ = h ∘ U₂` with `h` concave, then for every (finitely supported) random
income `x` the certainty equivalent `x̄₁`, `U₁(x̄₁) = E U₁(x)`, is at most the certainty
equivalent `x̄₂`, `U₂(x̄₂) = E U₂(x)`. -/
theorem footnote_4_42 (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁) (x : Ω → ℝ)
    {z₁ z₂ : ℝ} (hz₁ : U₁ z₁ = P.expect (fun ω => U₁ (x ω)))
    (hz₂ : U₂ z₂ = P.expect (fun ω => U₂ (x ω))) : z₁ ≤ z₂ := by
  have h1 : U₁ z₁ ≤ U₁ z₂ := by
    rw [hz₁, hcomp z₂, hz₂]
    exact rc_jensen P hh hs hcomp x
  exact hU₁.le_iff_le.mp h1

/-- **Footnote 42, the Arrow-Pratt index** (Tirole, p. 190). If `U₁, U₂` are twice
differentiable with `U₁', U₂' > 0` and `−U₁''/U₁' ≥ −U₂''/U₂'` everywhere (`U₁` more
risk-averse), then `U₁ = h ∘ U₂` for some `h` concave on the range of `U₂`. -/
theorem footnote_4_42_pratt {U₁ U₂ U₁' U₂' U₁'' U₂'' : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt U₁ (U₁' x) x) (h₂ : ∀ x, HasDerivAt U₂ (U₂' x) x)
    (h₁' : ∀ x, HasDerivAt U₁' (U₁'' x) x) (h₂' : ∀ x, HasDerivAt U₂' (U₂'' x) x)
    (hp₁ : ∀ x, 0 < U₁' x) (hp₂ : ∀ x, 0 < U₂' x)
    (hra : ∀ x, -U₂'' x / U₂' x ≤ -U₁'' x / U₁' x) :
    ∃ h : ℝ → ℝ, ConcaveOn ℝ (Set.range U₂) h ∧ ∀ y, U₁ y = h (U₂ y) := by
  -- the ratio `g = U₁'/U₂'` is antitone
  have hgd : ∀ x, HasDerivAt (fun t => U₁' t / U₂' t)
      ((U₁'' x * U₂' x - U₁' x * U₂'' x) / U₂' x ^ 2) x :=
    fun x => (h₁' x).div (h₂' x) (hp₂ x).ne'
  have hg : Antitone (fun t => U₁' t / U₂' t) := by
    refine antitone_of_hasDerivAt_nonpos hgd fun x => ?_
    have h := hra x
    rw [div_le_div_iff₀ (hp₂ x) (hp₁ x)] at h
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hmono : StrictMono U₂ := strictMono_of_hasDerivAt_pos h₂ hp₂
  have hc₁ : Continuous U₁ := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  have hc₂ : Continuous U₂ := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
  have hord : (Set.range U₂).OrdConnected := (isPreconnected_range hc₂).ordConnected
  have hk : ∀ t, U₁ (Function.invFun U₂ (U₂ t)) = U₁ t := fun t => by
    rw [Function.leftInverse_invFun hmono.injective t]
  -- the slope of `U₁` against `U₂` on `[a, b]` is a value of `g` inside `(a, b)`
  have hslope : ∀ a b, a < b → ∃ t ∈ Set.Ioo a b,
      (U₁ b - U₁ a) / (U₂ b - U₂ a) = U₁' t / U₂' t := by
    intro a b hab
    obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope U₁ U₁' hab hc₁.continuousOn
      (fun t _ => h₁ t) U₂ U₂' hc₂.continuousOn (fun t _ => h₂ t)
    refine ⟨t, ht, ?_⟩
    have hD : 0 < U₂ b - U₂ a := sub_pos.2 (hmono hab)
    rw [div_eq_div_iff hD.ne' (hp₂ t).ne']
    linarith
  refine ⟨fun y => U₁ (Function.invFun U₂ y), ?_, fun y => (hk y).symm⟩
  refine concaveOn_of_slope_anti_adjacent hord.convex ?_
  intro x y z hx hz hxy hyz
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hord.out ⟨a, rfl⟩ ⟨c, rfl⟩ ⟨hxy.le, hyz.le⟩
  simp only [hk]
  have hab : a < b := hmono.lt_iff_lt.mp hxy
  have hbc : b < c := hmono.lt_iff_lt.mp hyz
  obtain ⟨t, ht, het⟩ := hslope a b hab
  obtain ⟨u, hu, heu⟩ := hslope b c hbc
  rw [het, heu]
  exact hg (ht.2.trans hu.1).le

/-- The exponential utility `U(x) = −e^{−ξx}` (Tirole, fn 42, p. 190). -/
noncomputable def rcExpUtility (ξ x : ℝ) : ℝ := -Real.exp (-(ξ * x))

/-- **Footnote 42, the exponential family** (Tirole, p. 190). `U(x) = −e^{−ξx}` has
`U' = ξe^{−ξx}`, `U'' = −ξ²e^{−ξx}`, so its index of absolute risk aversion `−U''/U'` is `ξ`. -/
theorem footnote_4_42_exp_index (ξ x : ℝ) :
    HasDerivAt (rcExpUtility ξ) (ξ * Real.exp (-(ξ * x))) x ∧
      HasDerivAt (fun y => ξ * Real.exp (-(ξ * y))) (-(ξ ^ 2 * Real.exp (-(ξ * x)))) x ∧
      (ξ ≠ 0 → -(-(ξ ^ 2 * Real.exp (-(ξ * x)))) / (ξ * Real.exp (-(ξ * x))) = ξ) := by
  have h0 : HasDerivAt (fun y => -(ξ * y)) (-ξ) x := by
    have h := (hasDerivAt_id x).const_mul (-ξ)
    convert h using 1
    · ext y
      simp only [id]
      ring
    · ring
  refine ⟨?_, ?_, fun hξ => ?_⟩
  · have h := h0.exp.const_mul (-1)
    have hf : rcExpUtility ξ = fun y => -1 * Real.exp (-(ξ * y)) := by
      ext y
      simp only [rcExpUtility]
      ring
    rw [hf]
    convert h using 1
    ring
  · have h := h0.exp.const_mul ξ
    convert h using 1
    ring
  · have he := Real.exp_pos (-(ξ * x))
    field_simp

/-- **Footnote 42, exponential family ordered by `ξ`** (Tirole, p. 190). For `0 < ξ₂ ≤ ξ₁`, the
certainty equivalent of any finitely supported income under `−e^{−ξ₁x}` is at most that under
`−e^{−ξ₂x}`. -/
theorem footnote_4_42_exp (P : RCDist Ω) {ξ₁ ξ₂ : ℝ} (hξ₂ : 0 < ξ₂) (hξ : ξ₂ ≤ ξ₁) (x : Ω → ℝ)
    {z₁ z₂ : ℝ} (hz₁ : rcExpUtility ξ₁ z₁ = P.expect (fun ω => rcExpUtility ξ₁ (x ω)))
    (hz₂ : rcExpUtility ξ₂ z₂ = P.expect (fun ω => rcExpUtility ξ₂ (x ω))) : z₁ ≤ z₂ := by
  have hξ₁ : 0 < ξ₁ := hξ₂.trans_le hξ
  have e₁ := fun t => footnote_4_42_exp_index ξ₁ t
  have e₂ := fun t => footnote_4_42_exp_index ξ₂ t
  have hp : ∀ ξ : ℝ, 0 < ξ → ∀ t, 0 < ξ * Real.exp (-(ξ * t)) :=
    fun ξ hξ t => mul_pos hξ (Real.exp_pos _)
  obtain ⟨h, hh, hcomp⟩ := footnote_4_42_pratt (fun t => (e₁ t).1) (fun t => (e₂ t).1)
    (fun t => (e₁ t).2.1) (fun t => (e₂ t).2.1) (hp ξ₁ hξ₁) (hp ξ₂ hξ₂)
    (fun t => by rw [(e₁ t).2.2 hξ₁.ne', (e₂ t).2.2 hξ₂.ne']; exact hξ)
  exact footnote_4_42 P hh (fun y => ⟨y, rfl⟩) hcomp
    (strictMono_of_hasDerivAt_pos (fun t => (e₁ t).1) (hp ξ₁ hξ₁)) x hz₁ hz₂

/-! ### The retail model (§4.6.1.1-§4.6.1.2) -/

/-- A retailer's profit `(p − p_w − γ)q − A` when he sells `q` at retail price `p`, wholesale
price `p_w`, retail cost `γ` per unit and franchise fee `A` (Tirole, §4.6.1.2, p. 190; fn 38,
p. 188). -/
def rcRetailerProfit (pw γ A p q : ℝ) : ℝ := (p - pw - γ) * q - A

/-- The manufacturer's profit `n(A + p_w q) − c(nq)` from `n` retailers each buying `q` under
the two-part tariff `T(q) = A + p_w q` at unit cost `c` (Tirole, §4.6.1.2, p. 190). -/
def rcManufacturerProfit (n : ℕ) (c pw A q : ℝ) : ℝ := n * (A + pw * q) - c * (n * q)

/-- The participation constraint (4.6) `E U((p − p_w − γ)q − A) ≥ U(0)` for the random profit
`y` (Tirole, §4.6.1.2, p. 190). -/
def IsRCParticipating (P : RCDist Ω) (U : ℝ → ℝ) (y : Ω → ℝ) : Prop :=
  U 0 ≤ P.expect (fun ω => U (y ω))

/-- Participation under infinite risk aversion, `E U(x) = min x` (Tirole, p. 190): the profit is
non-negative in every state of positive probability. -/
def IsRCParticipatingMin (P : RCDist Ω) (y : Ω → ℝ) : Prop := ∀ ω, 0 < P.prob ω → 0 ≤ y ω

/-- Under exclusive territories a retailer, knowing `(d, γ)`, chooses a positive price `p`
maximising `(p − p_w − γ)D(p, d)/n − A` (Tirole, §4.6.1.1, p. 188). -/
def IsRCTerritoryChoice (D : ℝ → ℝ → ℝ) (n : ℕ) (pw γ d A p : ℝ) : Prop :=
  0 < p ∧ ∀ p', 0 < p' → rcRetailerProfit pw γ A p' (D p' d / n) ≤
    rcRetailerProfit pw γ A p (D p d / n)

/-- The manufacturer's profits achievable under retail competition (Tirole, §4.6.1.2, p. 190):
a two-part tariff `(A, w)`, Bertrand retail price `w + γ` (positive) in every state, each retailer
selling `D/n`, retailers accepting by (4.6). -/
def rcCompProfits (P : RCDist Ω) (U : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ) (c : ℝ) :
    Set ℝ :=
  {x | ∃ w A, (∀ ω, 0 < w + γ ω) ∧
    IsRCParticipating P U (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (D (w + γ ω) (d ω) / n))
    ∧ x = P.expect (fun ω => rcManufacturerProfit n c w A (D (w + γ ω) (d ω) / n))}

/-- The manufacturer's profits achievable under exclusive territories (Tirole, §4.6.1.2,
p. 190): a two-part tariff `(A, p_w)`, retail prices chosen ex post by the territorial
monopolists, retailers accepting by (4.6). -/
def rcTerritoryProfits (P : RCDist Ω) (U : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ)
    (c : ℝ) : Set ℝ :=
  {x | ∃ pw A, ∃ p : Ω → ℝ, (∀ ω, IsRCTerritoryChoice D n pw (γ ω) (d ω) A (p ω)) ∧
    IsRCParticipating P U (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (D (p ω) (d ω) / n)) ∧
    x = P.expect (fun ω => rcManufacturerProfit n c pw A (D (p ω) (d ω) / n))}

/-- With `n` retailers each selling `Q/n`, the manufacturer's profit is `nA + (p_w − c)Q`. -/
theorem rc_manufacturerProfit_eq {n : ℕ} (hn : 0 < n) (c pw A Q : ℝ) :
    rcManufacturerProfit n c pw A (Q / n) = n * A + (pw - c) * Q := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [rcManufacturerProfit]
  field_simp
  ring

/-- The manufacturer's plus the retailers' profits: `(p − c − γ)Q`. -/
theorem rc_profit_split {n : ℕ} (hn : 0 < n) (c pw γ A p Q : ℝ) :
    rcManufacturerProfit n c pw A (Q / n) =
      (p - c - γ) * Q - n * rcRetailerProfit pw γ A p (Q / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rc_manufacturerProfit_eq hn]
  simp only [rcRetailerProfit]
  field_simp
  ring

/-- A competing retailer's profit is `−A`: his margin is zero. -/
theorem rc_comp_retailerProfit (w γ A q : ℝ) : rcRetailerProfit w γ A (w + γ) q = -A := by
  simp only [rcRetailerProfit]
  ring

/-- The exclusive-territory choice at wholesale price `p_w` is Tirole Ch 1's monopoly price at
marginal cost `p_w + γ` (Tirole, §4.6.1.1, p. 188). -/
theorem rc_territoryChoice_iff {D : ℝ → ℝ → ℝ} {n : ℕ} (hn : 0 < n) {pw γ d A p : ℝ} :
    IsRCTerritoryChoice D n pw γ d A p ↔ IsIntegratedPrice (pw + γ) (fun x => D x d) p := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have k : ∀ x, rcRetailerProfit pw γ A x (D x d / n) =
      Monopoly.priceProfit (fun x => D x d) (fun q => (pw + γ) * q) x / n - A := by
    intro x
    simp only [rcRetailerProfit, Monopoly.priceProfit]
    ring
  have e : ∀ x y, rcRetailerProfit pw γ A x (D x d / n) ≤ rcRetailerProfit pw γ A y (D y d / n) ↔
      Monopoly.priceProfit (fun x => D x d) (fun q => (pw + γ) * q) x ≤
        Monopoly.priceProfit (fun x => D x d) (fun q => (pw + γ) * q) y := by
    intro x y
    rw [k, k, sub_le_sub_iff_right, div_le_div_iff_of_pos_right hn']
  unfold IsRCTerritoryChoice IsIntegratedPrice Monopoly.IsMonopolyPrice
  exact ⟨fun ⟨hp, h⟩ => ⟨hp, fun x hx => (e x p).1 (h x hx)⟩,
    fun ⟨hp, h⟩ => ⟨hp, fun x hx => (e x p).2 (h x hx)⟩⟩

/-! ### §4.6.1: no uncertainty -/

/-- **Claim** (Tirole, §4.6.1, p. 187). Without uncertainty exclusive territories cannot hurt
the manufacturer: with `p_w = c` each territorial retailer chooses the integrated price `pᵐ`, the
fee `A = Πᵐ/n` leaves him zero, and the manufacturer earns the integrated profit
`Πᵐ = (pᵐ − c − γ)D(pᵐ)`, which bounds his profit under any arrangement in which the `n`
retailers sell `D(p)/n` each at some price `p > 0` and accept. -/
theorem claim_4_6_1_noUncertainty_et {D : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {c γ pm : ℝ}
    (hpm : IsIntegratedPrice (c + γ) D pm) :
    IsRCTerritoryChoice (fun p _ => D p) n c γ 0 ((pm - c - γ) * D pm / n) pm ∧
      rcRetailerProfit c γ ((pm - c - γ) * D pm / n) pm (D pm / n) = 0 ∧
      rcManufacturerProfit n c c ((pm - c - γ) * D pm / n) (D pm / n) = (pm - c - γ) * D pm ∧
      ∀ pw A p, 0 < p → 0 ≤ rcRetailerProfit pw γ A p (D p / n) →
        rcManufacturerProfit n c pw A (D p / n) ≤ (pm - c - γ) * D pm := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨(rc_territoryChoice_iff hn).2 hpm, ?_, ?_, fun pw A p hp hacc => ?_⟩
  · simp only [rcRetailerProfit]
    field_simp
    ring
  · rw [rc_manufacturerProfit_eq hn]
    field_simp
    ring
  · rw [rc_profit_split hn c pw γ A p]
    have h1 := hpm.2 p hp
    simp only [Monopoly.priceProfit] at h1
    have h2 : 0 ≤ (n : ℝ) * rcRetailerProfit pw γ A p (D p / n) :=
      mul_nonneg (Nat.cast_nonneg n) hacc
    nlinarith

/-- **Claim** (Tirole, §4.6.1, p. 187). Without uncertainty RPM cannot hurt the manufacturer
either: imposing the retail price `p` that prevails under a contract `K` leaves `p` the
retailer's (unique) choice, so the outcome is duplicated. -/
theorem claim_4_6_1_noUncertainty_rpm {D : ℝ → ℝ} {K : Contract} {p : ℝ}
    (hp : IsRetailerChoice D K p) :
    IsRetailerChoice D (K.rpm p) p ∧ ∀ p', IsRetailerChoice D (K.rpm p) p' → p' = p := by
  refine ⟨⟨⟨hp.1, rfl⟩, hp.2.1, fun p' hp' _ => ?_⟩, fun p' hp' => hp'.1.2⟩
  have h : p' = p := hp'.2
  rw [h]

/-! ### §4.6.1.1 Delegation -/

/-- **Claim** (Tirole, §4.6.1.1, p. 188). For linear demand `D(p, d) = d − p` the ex post
integrated price is `pᵐ(d, γ) = (d + c + γ)/2` (when positive); it grows with `d` and `γ`. -/
theorem claim_4_6_1_a {c γ d : ℝ} (hpos : 0 < d + c + γ) :
    IsIntegratedPrice (c + γ) (fun p => d - p) ((d + c + γ) / 2) := by
  refine ⟨by linarith, fun p _ => ?_⟩
  simp only [Monopoly.priceProfit]
  nlinarith [sq_nonneg (p - (d + c + γ) / 2)]

/-- **Claim** (Tirole, §4.6.1.1, p. 188). Under retail competition the price is driven to the
retailers' marginal cost `p = p_w + γ`: with Bertrand competition (MWG Proposition 12.C.1, via
`claim_4_3_5_a_bertrand`), `p_w + γ` is the unique Nash equilibrium price in every demand
state `d`, and the margin `p − p_w − γ` is zero. -/
theorem claim_4_6_1_b {D : ℝ → ℝ → ℝ} {pbar w γ d : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand (fun p => D p d) pbar) (hc : 0 < w + γ)
    (hxc : 0 < D (w + γ) d) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame (Fin 2) (fun p => D p d) (w + γ)) (fun _ => w + γ) ∧
      (∀ p : Fin 2 → ℝ, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame (Fin 2) (fun p => D p d) (w + γ)) p →
          p = fun _ => w + γ) ∧
      (w + γ) - w - γ = 0 := by
  obtain ⟨h1, h2, -⟩ := claim_4_3_5_a_bertrand hx hc hxc
  exact ⟨h1, h2, by ring⟩

/-- **Claim** (Tirole, §4.6.1.1, p. 188). The competitive price `p_w + γ` does not respond to the
demand parameter and passes the retail cost through fully, whereas the linear-demand integrated
price `(d + c + γ)/2` responds to `d` and passes through only half (50 percent) of the cost. -/
theorem claim_4_6_1_b_linear (c w d d' γ γ' : ℝ) :
    ((w + γ') - (w + γ) = γ' - γ) ∧
      ((d' + c + γ) / 2 - (d + c + γ) / 2 = (d' - d) / 2) ∧
      ((d + c + γ') / 2 - (d + c + γ) / 2 = (γ' - γ) / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The demand `max(d − p, 0)` is an MWG Bertrand demand with choke price `d`. -/
theorem rc_maxLinear_bertrand (d : ℝ) :
    MWG.MarketPower.IsBertrandDemand (fun p => max (d - p) 0) d where
  cont := (continuous_const.sub continuous_id).max continuous_const
  nonneg _ := le_max_right _ _
  strictAnti p p' hpp' hpos := by
    have h1 : 0 < d - p' := by
      rcases lt_max_iff.mp hpos with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    rw [max_eq_left h1.le, max_eq_left (by linarith)]
    linarith
  zero p hp := max_eq_right (by linarith)

/-- Instance of `claim_4_6_1_b`: demand `max(3 − p, 0)`, `p_w = 1`, `γ = 1`. -/
theorem claim_4_6_1_b_instance :
    ∀ p : Fin 2 → ℝ, MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) (fun p => max (3 - p) 0) (1 + 1)) p ↔
        p = fun _ => 1 + 1 := by
  have h := claim_4_6_1_b (D := fun p d => max (d - p) 0) (rc_maxLinear_bertrand 3)
    (by norm_num : (0 : ℝ) < 1 + 1) (by norm_num)
  intro p
  exact ⟨h.2.1 p, fun hp => hp ▸ h.1⟩

/-- **Claim** (Tirole, §4.6.1.1, p. 188). Under exclusive territories with `p_w = c`, each
retailer maximising `(p − c − γ)D(p, d)/n − A` chooses the right retail price `pᵐ(d, γ)`. -/
theorem claim_4_6_1_c {D : ℝ → ℝ → ℝ} {n : ℕ} (hn : 0 < n) {c γ d A p : ℝ} :
    IsRCTerritoryChoice D n c γ d A p ↔ IsIntegratedPrice (c + γ) (fun x => D x d) p :=
  rc_territoryChoice_iff hn

/-! ### §4.6.1.1 Insurance -/

/-- **Claim** (Tirole, §4.6.1.1, pp. 188-189). Competing retailers are perfectly insured: their
margin `p − p_w − γ` is zero in every state, so their profit is the deterministic `−A` and their
expected utility is `U(−A)`, whatever their quantities and their utility function. -/
theorem claim_4_6_1_d (P : RCDist Ω) (U : ℝ → ℝ) (γ q : Ω → ℝ) (w A : ℝ) :
    (∀ ω, (w + γ ω) - w - γ ω = 0) ∧
      (∀ ω, rcRetailerProfit w (γ ω) A (w + γ ω) (q ω) = -A) ∧
      P.expect (fun ω => U (rcRetailerProfit w (γ ω) A (w + γ ω) (q ω))) = U (-A) := by
  refine ⟨fun ω => by ring, fun ω => rc_comp_retailerProfit _ _ _ _, ?_⟩
  simp only [rc_comp_retailerProfit]
  exact rc_expect_const P _

omit [Fintype Ω] in
/-- **Claim** (Tirole, §4.6.1.1, p. 189). Under exclusive territories with `p_w = c` the
manufacturer bears no risk, his profit being `nA` in every state, while the retailers bear all
fluctuations: the difference of a retailer's profits between two states is `1/n` of the
difference of the vertical structure's profits `(p − c − γ)D(p, d)`. -/
theorem claim_4_6_1_e {D : ℝ → ℝ → ℝ} {n : ℕ} (hn : 0 < n) (c A : ℝ) (d γ p : Ω → ℝ) :
    (∀ ω, rcManufacturerProfit n c c A (D (p ω) (d ω) / n) = n * A) ∧
      ∀ ω ω', rcRetailerProfit c (γ ω) A (p ω) (D (p ω) (d ω) / n) -
          rcRetailerProfit c (γ ω') A (p ω') (D (p ω') (d ω') / n) =
        ((p ω - c - γ ω) * D (p ω) (d ω) - (p ω' - c - γ ω') * D (p ω') (d ω')) / n := by
  refine ⟨fun ω => by rw [rc_manufacturerProfit_eq hn]; ring, fun ω ω' => ?_⟩
  simp only [rcRetailerProfit]
  ring

/-! ### §4.6.1.2 The participation constraint (4.6) -/

/-- **Equation (4.6)** (Tirole, §4.6.1.2, p. 190). The retailer accepts the contract when
`E U((p − p_w − γ)q − A) ≥ U(0)`, the expectation being over `d` and `γ`. -/
theorem eq_4_6 (P : RCDist Ω) (U : ℝ → ℝ) (pw A : ℝ) (γ p q : Ω → ℝ) :
    IsRCParticipating P U (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (q ω)) ↔
      U 0 ≤ ∑ ω, P.prob ω * U ((p ω - pw - γ ω) * q ω - A) :=
  Iff.rfl

/-- **Claim** (Tirole, §4.6.1.2, p. 190). In equilibrium (4.6) holds with equality: if the fee
`A` maximises the manufacturer's profit `nA + R` (`R` not depending on `A`, `n > 0`) among fees
satisfying (4.6), and `U` is continuous (Tirole: `U' > 0`), then
`E U(y − A) = U(0)`. -/
theorem claim_4_6_1_f (P : RCDist Ω) {U : ℝ → ℝ} (hUc : Continuous U) (y : Ω → ℝ) {n : ℕ}
    (hn : 0 < n) (R : ℝ) {A : ℝ}
    (hA : IsRCParticipating P U (fun ω => y ω - A))
    (hmax : ∀ A', IsRCParticipating P U (fun ω => y ω - A') → (n : ℝ) * A' + R ≤ n * A + R) :
    P.expect (fun ω => U (y ω - A)) = U 0 := by
  refine le_antisymm ?_ hA
  by_contra hlt
  push Not at hlt
  have hF : Continuous fun a => P.expect (fun ω => U (y ω - a)) := by
    unfold RCDist.expect
    fun_prop
  have hev : ∀ᶠ a in 𝓝 A, U 0 < P.expect (fun ω => U (y ω - a)) :=
    hF.continuousAt.eventually (lt_mem_nhds hlt)
  obtain ⟨a, ha1, ha2⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi A))).and self_mem_nhdsWithin).exists
  have h := hmax a ha1.le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : (n : ℝ) * A < n * a := mul_lt_mul_of_pos_left ha2 hn'
  linarith

/-- Instance of `claim_4_6_1_f`: risk-neutral retailers (`U = id`), one retailer, the fee
`A = E y` is optimal. -/
theorem claim_4_6_1_f_instance (P : RCDist Ω) (y : Ω → ℝ) :
    IsRCParticipating P id (fun ω => y ω - P.expect y) ∧
      ∀ A', IsRCParticipating P id (fun ω => y ω - A') →
        ((1 : ℕ) : ℝ) * A' + 0 ≤ ((1 : ℕ) : ℝ) * P.expect y + 0 := by
  have key : ∀ a, P.expect (fun ω => id (y ω - a)) = P.expect y - a := fun a => by
    simp only [id, rc_expect_sub, rc_expect_const]
  refine ⟨?_, fun A' hA' => ?_⟩
  · unfold IsRCParticipating
    rw [key]
    simp
  · unfold IsRCParticipating at hA'
    rw [key] at hA'
    simp only [id] at hA'
    simp only [Nat.cast_one, one_mul, add_zero]
    linarith

/-! ### Proposition 1 -/

/-- Competing retailers accept the tariff `(A, w)` iff `A ≤ 0`, for any strictly increasing `U`
(Tirole, §4.6.1.2, p. 191). -/
theorem rc_comp_participating_iff (P : RCDist Ω) {U : ℝ → ℝ} (hU : StrictMono U)
    (γ q : Ω → ℝ) (w A : ℝ) :
    IsRCParticipating P U (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (q ω)) ↔ A ≤ 0 := by
  unfold IsRCParticipating
  rw [(claim_4_6_1_d P U γ q w A).2.2, hU.le_iff_le]
  constructor <;> intro h <;> linarith

/-- **Proposition 1 (a)** (Tirole, p. 191). Under competition the manufacturer's achievable
profits do not depend on the retailers' risk aversion: they are the same for any two strictly
increasing utility functions. -/
theorem claim_4_6_1_g (P : RCDist Ω) {U₁ U₂ : ℝ → ℝ} (h₁ : StrictMono U₁) (h₂ : StrictMono U₂)
    (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ) (c : ℝ) :
    rcCompProfits P U₁ D d γ n c = rcCompProfits P U₂ D d γ n c := by
  ext x
  simp only [rcCompProfits, Set.mem_ofPred_eq, rc_comp_participating_iff P h₁,
    rc_comp_participating_iff P h₂]

/-- **Proposition 1 (a), the fee** (Tirole, p. 191: "the franchise fee is zero"). For a given
wholesale price `w`, the manufacturer's best competitive profit is obtained with `A = 0` and
equals `E[(w − c)D(w + γ, d)]`, for every strictly increasing `U`. -/
theorem claim_4_6_1_g_fee (P : RCDist Ω) {U : ℝ → ℝ} (hU : StrictMono U) (D : ℝ → ℝ → ℝ)
    (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w : ℝ) :
    IsGreatest {x | ∃ A, IsRCParticipating P U
        (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (D (w + γ ω) (d ω) / n)) ∧
        x = P.expect (fun ω => rcManufacturerProfit n c w A (D (w + γ ω) (d ω) / n))}
      (P.expect (fun ω => (w - c) * D (w + γ ω) (d ω))) := by
  have hval : ∀ A, P.expect (fun ω => rcManufacturerProfit n c w A (D (w + γ ω) (d ω) / n)) =
      n * A + P.expect (fun ω => (w - c) * D (w + γ ω) (d ω)) := fun A => by
    simp only [rc_manufacturerProfit_eq hn, rc_expect_add, rc_expect_const]
  refine ⟨⟨0, (rc_comp_participating_iff P hU γ _ w 0).2 le_rfl, by rw [hval]; ring⟩, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  rw [hval]
  have := (rc_comp_participating_iff P hU γ _ w A).1 hA
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- A more risk-averse retailer (`U₁ = h ∘ U₂`, `h` concave) accepts only random profits that a
less risk-averse one accepts (Tirole, p. 191, via the Arrow-Pratt theorem of fn 42). -/
theorem rc_participating_of_moreRiskAverse (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ}
    (hh : ConcaveOn ℝ s h) (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y))
    (hU₁ : StrictMono U₁) (hc₂ : Continuous U₂) (hm₂ : Monotone U₂) {y : Ω → ℝ}
    (hy : IsRCParticipating P U₁ y) : IsRCParticipating P U₂ y := by
  obtain ⟨z, hz⟩ := rc_exists_certaintyEquiv P hc₂ hm₂ y
  have hJ := rc_jensen P hh hs hcomp y
  rw [← hz, ← hcomp] at hJ
  have h0 : 0 ≤ z := hU₁.le_iff_le.mp (le_trans hy hJ)
  unfold IsRCParticipating
  rw [← hz]
  exact hm₂ h0

/-- **Proposition 1 (b)** (Tirole, p. 191). Under exclusive territories the manufacturer's
profit decreases with risk aversion: every profit achievable when retailers have utility `U₁`
is achievable when they have the less risk-averse `U₂` (`U₁ = h ∘ U₂`, `h` concave). -/
theorem claim_4_6_1_h (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁)
    (hc₂ : Continuous U₂) (hm₂ : Monotone U₂) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ) (c : ℝ) :
    rcTerritoryProfits P U₁ D d γ n c ⊆ rcTerritoryProfits P U₂ D d γ n c := by
  rintro x ⟨pw, A, p, hch, hpart, rfl⟩
  exact ⟨pw, A, p, hch,
    rc_participating_of_moreRiskAverse P hh hs hcomp hU₁ hc₂ hm₂ hpart, rfl⟩

/-- **Proposition 1** (Tirole, p. 190). The difference between the manufacturer's profits under
competition and under exclusive territories grows with the retailers' risk aversion: for
`U₁ = h ∘ U₂` (`h` concave, both strictly increasing, `U₂` continuous), the competitive profit
sets coincide, the exclusive-territory set shrinks, and the difference of the best profits is
larger for `U₁`. -/
theorem claim_4_6_1_prop1 (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁)
    (hU₂ : StrictMono U₂) (hc₂ : Continuous U₂) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ)
    (c : ℝ) :
    rcCompProfits P U₁ D d γ n c = rcCompProfits P U₂ D d γ n c ∧
      rcTerritoryProfits P U₁ D d γ n c ⊆ rcTerritoryProfits P U₂ D d γ n c ∧
      ∀ k₁ k₂ e₁ e₂, IsGreatest (rcCompProfits P U₁ D d γ n c) k₁ →
        IsGreatest (rcCompProfits P U₂ D d γ n c) k₂ →
        IsGreatest (rcTerritoryProfits P U₁ D d γ n c) e₁ →
        IsGreatest (rcTerritoryProfits P U₂ D d γ n c) e₂ → k₂ - e₂ ≤ k₁ - e₁ := by
  have hg := claim_4_6_1_g P hU₁ hU₂ D d γ n c
  have hsub := claim_4_6_1_h P hh hs hcomp hU₁ hc₂ hU₂.monotone D d γ n c
  refine ⟨hg, hsub, fun k₁ k₂ e₁ e₂ hk₁ hk₂ he₁ he₂ => ?_⟩
  rw [hg] at hk₁
  have hk : k₁ = k₂ := hk₁.unique hk₂
  have he : e₁ ≤ e₂ := he₂.2 (hsub he₁.1)
  linarith

/-- **Proposition 1** (Tirole, p. 190), descriptive alias of `claim_4_6_1_prop1`. -/
theorem rc_proposition_1 (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁)
    (hU₂ : StrictMono U₂) (hc₂ : Continuous U₂) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ)
    (c : ℝ) :
    rcCompProfits P U₁ D d γ n c = rcCompProfits P U₂ D d γ n c ∧
      rcTerritoryProfits P U₁ D d γ n c ⊆ rcTerritoryProfits P U₂ D d γ n c ∧
      ∀ k₁ k₂ e₁ e₂, IsGreatest (rcCompProfits P U₁ D d γ n c) k₁ →
        IsGreatest (rcCompProfits P U₂ D d γ n c) k₂ →
        IsGreatest (rcTerritoryProfits P U₁ D d γ n c) e₁ →
        IsGreatest (rcTerritoryProfits P U₂ D d γ n c) e₂ → k₂ - e₂ ≤ k₁ - e₁ :=
  claim_4_6_1_prop1 P hh hs hcomp hU₁ hU₂ hc₂ D d γ n c

/-- Instance of the risk-aversion ordering used in Proposition 1: `U₁ = −e^{−2x}` is more
risk-averse than `U₂ = −e^{−x}`, and the risk-averse `U₁` is more risk-averse than risk
neutrality `U₂ = id` (both via `footnote_4_42_pratt`). -/
theorem claim_4_6_1_prop1_instance :
    (∃ h : ℝ → ℝ, ConcaveOn ℝ (Set.range (rcExpUtility 1)) h ∧
      ∀ y, rcExpUtility 2 y = h (rcExpUtility 1 y)) ∧
    (∃ h : ℝ → ℝ, ConcaveOn ℝ (Set.range id) h ∧ ∀ y, rcExpUtility 1 y = h (id y)) ∧
    StrictMono (rcExpUtility 2) ∧ StrictMono (rcExpUtility 1) ∧ Continuous (rcExpUtility 1) := by
  have e := fun ξ t => footnote_4_42_exp_index ξ t
  have hp : ∀ ξ : ℝ, 0 < ξ → ∀ t, 0 < ξ * Real.exp (-(ξ * t)) :=
    fun ξ hξ t => mul_pos hξ (Real.exp_pos _)
  refine ⟨footnote_4_42_pratt (fun t => (e 2 t).1) (fun t => (e 1 t).1) (fun t => (e 2 t).2.1)
      (fun t => (e 1 t).2.1) (hp 2 two_pos) (hp 1 one_pos)
      (fun t => by rw [(e 2 t).2.2 two_ne_zero, (e 1 t).2.2 one_ne_zero]; norm_num), ?_,
    strictMono_of_hasDerivAt_pos (fun t => (e 2 t).1) (hp 2 two_pos),
    strictMono_of_hasDerivAt_pos (fun t => (e 1 t).1) (hp 1 one_pos),
    continuous_iff_continuousAt.2 fun t => (e 1 t).1.continuousAt⟩
  refine footnote_4_42_pratt (fun t => (e 1 t).1) (U₂' := fun _ => 1) (U₂'' := fun _ => 0)
    (fun t => hasDerivAt_id t) (fun t => (e 1 t).2.1) (fun t => hasDerivAt_const t 1)
    (hp 1 one_pos) (fun _ => one_pos) (fun t => ?_)
  rw [(e 1 t).2.2 one_ne_zero]
  norm_num

/-- **Proposition 1 (c)** (Tirole, p. 191). Under risk neutrality (`U = id`) exclusive
territories with `p_w = c` and the fee `A = E Πᵐ/n` give the manufacturer the expected
vertically integrated profit `E Πᵐ = E[(pᵐ − c − γ)D(pᵐ, d)]`, the best achievable under exclusive
territories, and at least any profit achievable under competition. -/
theorem claim_4_6_1_i (P : RCDist Ω) {D : ℝ → ℝ → ℝ} {d γ pm : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hpm : ∀ ω, IsIntegratedPrice (c + γ ω) (fun p => D p (d ω)) (pm ω)) :
    IsGreatest (rcTerritoryProfits P id D d γ n c)
        (P.expect (fun ω => (pm ω - c - γ ω) * D (pm ω) (d ω))) ∧
      ∀ x ∈ rcCompProfits P id D d γ n c,
        x ≤ P.expect (fun ω => (pm ω - c - γ ω) * D (pm ω) (d ω)) := by
  set EP := P.expect (fun ω => (pm ω - c - γ ω) * D (pm ω) (d ω)) with hEP
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  -- the vertical structure's profit at any positive price is at most `Πᵐ`
  have hbound : ∀ ω p, 0 < p → (p - c - γ ω) * D p (d ω) ≤ (pm ω - c - γ ω) * D (pm ω) (d ω) := by
    intro ω p hp
    have h := (hpm ω).2 p hp
    simp only [Monopoly.priceProfit] at h
    linarith
  have hsplit : ∀ pw A (p : Ω → ℝ),
      P.expect (fun ω => rcManufacturerProfit n c pw A (D (p ω) (d ω) / n)) =
        P.expect (fun ω => (p ω - c - γ ω) * D (p ω) (d ω)) -
          n * P.expect (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (D (p ω) (d ω) / n)) := by
    intro pw A p
    rw [← rc_expect_const_mul, ← rc_expect_sub]
    unfold RCDist.expect
    exact Finset.sum_congr rfl fun ω _ => by
      dsimp only
      rw [rc_profit_split hn c pw (γ ω) A (p ω)]
  refine ⟨⟨⟨c, EP / n, pm, fun ω => (rc_territoryChoice_iff hn).2 (hpm ω), ?_, ?_⟩, ?_⟩, ?_⟩
  · unfold IsRCParticipating
    simp only [id, rcRetailerProfit, rc_expect_sub, rc_expect_const]
    have : P.expect (fun ω => (pm ω - c - γ ω) * (D (pm ω) (d ω) / n)) = EP / n := by
      rw [hEP]
      unfold RCDist.expect
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this, sub_self]
  · simp only [rc_manufacturerProfit_eq hn, sub_self, zero_mul, add_zero, rc_expect_const]
    field_simp
  · rintro x ⟨pw, A, p, hch, hpart, rfl⟩
    rw [hsplit]
    unfold IsRCParticipating at hpart
    simp only [id] at hpart
    have h1 : P.expect (fun ω => (p ω - c - γ ω) * D (p ω) (d ω)) ≤ EP :=
      rc_expect_le P fun ω => hbound ω (p ω) ((rc_territoryChoice_iff hn).1 (hch ω)).1
    have h2 : 0 ≤ (n : ℝ) * P.expect
        (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (D (p ω) (d ω) / n)) :=
      mul_nonneg (Nat.cast_nonneg n) hpart
    linarith
  · rintro x ⟨w, A, hw, hpart, rfl⟩
    rw [hsplit]
    unfold IsRCParticipating at hpart
    simp only [id] at hpart
    have h1 : P.expect (fun ω => (w + γ ω - c - γ ω) * D (w + γ ω) (d ω)) ≤ EP :=
      rc_expect_le P fun ω => hbound ω (w + γ ω) (hw ω)
    have h2 : 0 ≤ (n : ℝ) * P.expect
        (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (D (w + γ ω) (d ω) / n)) :=
      mul_nonneg (Nat.cast_nonneg n) hpart
    linarith

/-- The two-state distribution with probability `1/2` each. -/
noncomputable def rcCoin : RCDist (Fin 2) where
  prob _ := 1 / 2
  prob_nonneg _ := by norm_num
  prob_sum := by simp only [Fin.sum_univ_two]; norm_num

/-- **Proposition 1 (c), strict instance** (Tirole, p. 191: "more profits"). Linear demand
`D = d − p`, `d ∈ {1, 3}` equally likely, `c = γ = 0`, one retailer: exclusive territories give
`E Πᵐ = 5/4`, while every competitive profit is at most `1`. -/
theorem claim_4_6_1_i_strict :
    IsGreatest (rcTerritoryProfits rcCoin id (fun p d => d - p) ![1, 3] (fun _ => 0) 1 0)
        (5 / 4) ∧
      ∀ x ∈ rcCompProfits rcCoin id (fun p d => d - p) ![1, 3] (fun _ => 0) 1 0, x ≤ 1 := by
  have hpm : ∀ ω : Fin 2, IsIntegratedPrice (0 + 0) (fun p => (![1, 3] : Fin 2 → ℝ) ω - p)
      (((![1, 3] : Fin 2 → ℝ) ω) / 2) := by
    intro ω
    have h := claim_4_6_1_a (c := 0) (γ := 0) (d := (![1, 3] : Fin 2 → ℝ) ω)
      (by fin_cases ω <;> simp)
    simpa using h
  obtain ⟨hET, -⟩ := claim_4_6_1_i rcCoin (D := fun p d => d - p) (d := ![1, 3])
    (γ := fun _ => 0) (pm := fun ω => (![1, 3] : Fin 2 → ℝ) ω / 2) (n := 1) one_pos (c := 0) hpm
  have hval : rcCoin.expect (fun ω => ((![1, 3] : Fin 2 → ℝ) ω / 2 - 0 - 0) *
      ((![1, 3] : Fin 2 → ℝ) ω - (![1, 3] : Fin 2 → ℝ) ω / 2)) = 5 / 4 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hval] using hET
  · rintro x ⟨w, A, hw, hpart, rfl⟩
    rw [(rc_comp_participating_iff rcCoin strictMono_id _ _ w A)] at hpart
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two, rc_manufacturerProfit_eq one_pos]
    norm_num
    nlinarith [sq_nonneg (w - 1)]

/-! ### The sufficient conditions and Exercise 4.7 -/

/-- **Claim** (Tirole, §4.6.1.2, p. 190). The sufficient conditions of Proposition 1 hold for
linear demand `D(p, d) = d − p` with `pᵐ(c, d) = (d + c)/2`: `D` is nondecreasing in `d`
(`∂D/∂d = 1`), `pᵐ` is nondecreasing in `d` and responds by `1/2 ≤ 1` to the marginal cost. -/
theorem claim_4_6_1_prop1_linear :
    (∀ p, Monotone fun d : ℝ => d - p) ∧ (∀ k, Monotone fun d : ℝ => (d + k) / 2) ∧
      (∀ d k k' : ℝ, k ≤ k' → (d + k') / 2 - (d + k) / 2 ≤ k' - k) ∧
      (∀ d k : ℝ, HasDerivAt (fun d' => (d' + k) / 2) (1 / 2) d ∧
        HasDerivAt (fun k' => (d + k') / 2) (1 / 2) k) := by
  refine ⟨fun p a b hab => by simp only; linarith, fun k a b hab => by simp only; linarith,
    fun d k k' hk => by linarith, fun d k => ⟨?_, ?_⟩⟩
  · simpa using ((hasDerivAt_id d).add_const k).div_const 2
  · simpa using ((hasDerivAt_id k).const_add d).div_const 2

/-- The derivative form of the sufficient conditions gives the monotone form used in
Exercise 4.7 (Tirole, p. 190): `∂pᵐ/∂c ≤ 1` gives `pᵐ(c') − pᵐ(c) ≤ c' − c` for `c ≤ c'`, and
`∂f/∂d ≥ 0` gives `f` nondecreasing. -/
theorem rc_sufficient_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) :
    ((∀ x, f' x ≤ 1) → ∀ k k', k ≤ k' → f k' - f k ≤ k' - k) ∧
      ((∀ x, 0 ≤ f' x) → Monotone f) := by
  refine ⟨fun h1 k k' hk => ?_, fun h0 => monotone_of_hasDerivAt_nonneg hf h0⟩
  have hanti : Antitone fun x => f x - x :=
    antitone_of_hasDerivAt_nonpos (fun x => (hf x).sub (hasDerivAt_id x))
      fun x => by simp only [Pi.zero_apply]; linarith [h1 x]
  have := hanti hk
  simp only at this
  linarith

/-- **Answer to Exercise 4.7, the demand bound** (Tirole, p. 201). With `D` nonincreasing in `p`
and nondecreasing in `d`, `pᵐ` nondecreasing in `d` and responding less than fully to cost,
`D(pᵐ(p_w + γ, d), d) ≤ D(pᵐ(p_w + γ̄, d̲) − γ̄ + γ, d)` for `d̲ ≤ d`, `γ ≤ γ̄`. -/
theorem exercise_4_7_demand_bound {D : ℝ → ℝ → ℝ} {pm : ℝ → ℝ → ℝ}
    (hDp : ∀ d, Antitone fun p => D p d) (hpmd : ∀ k, Monotone (pm k))
    (hpmc : ∀ d k k', k ≤ k' → pm k' d - pm k d ≤ k' - k) {pw γ γbar d dlow : ℝ}
    (hd : dlow ≤ d) (hγ : γ ≤ γbar) :
    D (pm (pw + γ) d) d ≤ D (pm (pw + γbar) dlow - γbar + γ) d := by
  apply hDp d
  have h1 := hpmc dlow (pw + γ) (pw + γbar) (by linarith)
  have h2 := hpmd (pw + γ) hd
  linarith

/-- **Answer to Exercise 4.7, the fee** (Tirole, p. 201). Under infinite risk aversion the
retailers accept the exclusive-territory tariff `(A, p_w)` iff the fee is at most the profit in
the worst state `(d̲, γ̄)`, `(pᵐ(p_w + γ̄, d̲) − p_w − γ̄)D(pᵐ(p_w + γ̄, d̲), d̲)/n`. -/
theorem exercise_4_7_fee (P : RCDist Ω) {D : ℝ → ℝ → ℝ} {pm : ℝ → ℝ → ℝ} {d γ : Ω → ℝ}
    {n : ℕ} (hn : 0 < n) {pw A : ℝ} {ω₀ : Ω} (hDd : ∀ p, Monotone (D p))
    (hD0 : ∀ p d, 0 ≤ D p d)
    (hpm : ∀ ω, IsIntegratedPrice (pw + γ ω) (fun p => D p (d ω)) (pm (pw + γ ω) (d ω)))
    (hω₀ : 0 < P.prob ω₀) (hworst : ∀ ω, d ω₀ ≤ d ω ∧ γ ω ≤ γ ω₀)
    (hpos : 0 < D (pm (pw + γ ω₀) (d ω₀)) (d ω₀)) :
    IsRCParticipatingMin P (fun ω => rcRetailerProfit pw (γ ω) A (pm (pw + γ ω) (d ω))
        (D (pm (pw + γ ω) (d ω)) (d ω) / n)) ↔
      A ≤ (pm (pw + γ ω₀) (d ω₀) - pw - γ ω₀) * D (pm (pw + γ ω₀) (d ω₀)) (d ω₀) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set P0 := pm (pw + γ ω₀) (d ω₀)
  -- the worst-state price covers the marginal cost
  have hk : pw + γ ω₀ ≤ P0 := by
    have h := (hpm ω₀).2 (max (pw + γ ω₀) 0 + 1) (by positivity)
    simp only [Monopoly.priceProfit] at h
    have h3 := hD0 (max (pw + γ ω₀) 0 + 1) (d ω₀)
    have h4 : 0 ≤ (max (pw + γ ω₀) 0 + 1 - (pw + γ ω₀)) := by
      have := le_max_left (pw + γ ω₀) 0
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg h4 h3]
  -- the gross profit in every state is at least the worst-state one
  have hge : ∀ ω, (P0 - pw - γ ω₀) * D P0 (d ω₀) ≤
      (pm (pw + γ ω) (d ω) - pw - γ ω) * D (pm (pw + γ ω) (d ω)) (d ω) := by
    intro ω
    have h := (hpm ω).2 P0 (hpm ω₀).1
    simp only [Monopoly.priceProfit] at h
    have h1 : P0 - pw - γ ω₀ ≤ P0 - pw - γ ω := by linarith [(hworst ω).2]
    have h2 : D P0 (d ω₀) ≤ D P0 (d ω) := hDd P0 (hworst ω).1
    have h3 : (P0 - pw - γ ω₀) * D P0 (d ω₀) ≤ (P0 - pw - γ ω) * D P0 (d ω) :=
      mul_le_mul h1 h2 (hD0 _ _) (by linarith [(hworst ω).2])
    linarith
  unfold IsRCParticipatingMin rcRetailerProfit
  constructor
  · intro h
    have := h ω₀ hω₀
    rw [mul_div_assoc]
    linarith
  · intro h ω _
    dsimp only
    have h5 := div_le_div_of_nonneg_right (hge ω) hn'.le
    simp only [mul_div_assoc] at h5 h
    linarith

/-- **Exercise 4.7** (Tirole, p. 191; Answer p. 201). Under the sufficient conditions of
Proposition 1 (`D` nonincreasing in `p`, nondecreasing in `d`; `pᵐ` nondecreasing in `d`,
responding less than fully to cost) and infinite risk aversion, every exclusive-territory
arrangement `(A, p_w)` with `p_w ≥ c` yields the manufacturer at most the profit of the
competitive arrangement with no franchise fee and wholesale price
`pᵐ(p_w + γ̄, d̲) − γ̄` (the exclusive-territory retail price in the worst state minus the
highest retail cost), which the retailers accept. -/
theorem exercise_4_7 (P : RCDist Ω) {D : ℝ → ℝ → ℝ} {pm : ℝ → ℝ → ℝ} {d γ : Ω → ℝ}
    {n : ℕ} (hn : 0 < n) {c pw A : ℝ} {ω₀ : Ω} (hDp : ∀ d, Antitone fun p => D p d)
    (hDd : ∀ p, Monotone (D p)) (hD0 : ∀ p d, 0 ≤ D p d) (hpmd : ∀ k, Monotone (pm k))
    (hpmc : ∀ d k k', k ≤ k' → pm k' d - pm k d ≤ k' - k)
    (hpm : ∀ ω, IsIntegratedPrice (pw + γ ω) (fun p => D p (d ω)) (pm (pw + γ ω) (d ω)))
    (hcw : c ≤ pw) (hω₀ : 0 < P.prob ω₀) (hworst : ∀ ω, d ω₀ ≤ d ω ∧ γ ω ≤ γ ω₀)
    (hpos : 0 < D (pm (pw + γ ω₀) (d ω₀)) (d ω₀))
    (hA : IsRCParticipatingMin P (fun ω => rcRetailerProfit pw (γ ω) A (pm (pw + γ ω) (d ω))
        (D (pm (pw + γ ω) (d ω)) (d ω) / n))) :
    IsRCParticipatingMin P (fun ω => rcRetailerProfit (pm (pw + γ ω₀) (d ω₀) - γ ω₀) (γ ω) 0
        (pm (pw + γ ω₀) (d ω₀) - γ ω₀ + γ ω)
        (D (pm (pw + γ ω₀) (d ω₀) - γ ω₀ + γ ω) (d ω) / n)) ∧
      P.expect (fun ω => rcManufacturerProfit n c pw A (D (pm (pw + γ ω) (d ω)) (d ω) / n)) ≤
        P.expect (fun ω => rcManufacturerProfit n c (pm (pw + γ ω₀) (d ω₀) - γ ω₀) 0
          (D (pm (pw + γ ω₀) (d ω₀) - γ ω₀ + γ ω) (d ω) / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set P0 := pm (pw + γ ω₀) (d ω₀) with hP0
  have hfee := (exercise_4_7_fee P hn hDd hD0 hpm hω₀ hworst hpos).1 hA
  have hk : pw + γ ω₀ ≤ P0 := by
    have h := (hpm ω₀).2 (max (pw + γ ω₀) 0 + 1) (by positivity)
    simp only [Monopoly.priceProfit] at h
    have h3 := hD0 (max (pw + γ ω₀) 0 + 1) (d ω₀)
    have h4 : 0 ≤ (max (pw + γ ω₀) 0 + 1 - (pw + γ ω₀)) := by
      have := le_max_left (pw + γ ω₀) 0
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg h4 h3]
  refine ⟨fun ω _ => ?_, ?_⟩
  · dsimp only
    rw [rc_comp_retailerProfit]
    simp
  apply rc_expect_le P
  intro ω
  rw [rc_manufacturerProfit_eq hn, rc_manufacturerProfit_eq hn]
  have hb := exercise_4_7_demand_bound (pw := pw) hDp hpmd hpmc (hworst ω).1 (hworst ω).2
  -- the worst-state demand is below every competitive demand
  have hlow : D P0 (d ω₀) ≤ D (P0 - γ ω₀ + γ ω) (d ω) :=
    (hDd P0 (hworst ω).1).trans (hDp (d ω) (by linarith [(hworst ω).2]))
  have hnA : (n : ℝ) * A ≤ (P0 - pw - γ ω₀) * D P0 (d ω₀) := by
    rw [le_div_iff₀ hn'] at hfee
    linarith
  have h1 : (P0 - pw - γ ω₀) * D P0 (d ω₀) ≤ (P0 - pw - γ ω₀) * D (P0 - γ ω₀ + γ ω) (d ω) :=
    mul_le_mul_of_nonneg_left hlow (by linarith)
  have h2 : (pw - c) * D (pm (pw + γ ω) (d ω)) (d ω) ≤ (pw - c) * D (P0 - γ ω₀ + γ ω) (d ω) :=
    mul_le_mul_of_nonneg_left hb (by linarith)
  nlinarith

/-- The demand `max(d − p, 0)` has integrated price `(d + k)/2` at marginal cost `k` when
`k < d` and `d + k > 0`. -/
theorem rc_maxLinear_integrated {k d : ℝ} (hkd : k < d) (hpos : 0 < d + k) :
    IsIntegratedPrice k (fun p => max (d - p) 0) ((d + k) / 2) := by
  refine ⟨by linarith, fun p _ => ?_⟩
  simp only [Monopoly.priceProfit]
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ d - (d + k) / 2)]
  rcases le_total 0 (d - p) with h | h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (p - (d + k) / 2)]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (d - k)]

/-- **Exercise 4.7, instance of its hypotheses** (Tirole, p. 191). Demand `max(d − p, 0)`,
`pᵐ(k, d) = (d + k)/2`, two equally likely states `(d, γ) = (2, 1/2)` (the worst, state `0`) and
`(4, 0)`, `c = p_w = 0`, two retailers and fee `A = 0`: every hypothesis of `exercise_4_7`
holds. -/
theorem exercise_4_7_instance :
    (∀ d, Antitone fun p : ℝ => max (d - p) 0) ∧ (∀ p : ℝ, Monotone fun d : ℝ => max (d - p) 0) ∧
      (∀ p d : ℝ, 0 ≤ max (d - p) 0) ∧ (∀ k : ℝ, Monotone fun d : ℝ => (d + k) / 2) ∧
      (∀ d k k' : ℝ, k ≤ k' → (d + k') / 2 - (d + k) / 2 ≤ k' - k) ∧
      (∀ ω : Fin 2, IsIntegratedPrice (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)
        (fun p => max ((![2, 4] : Fin 2 → ℝ) ω - p) 0)
        (((![2, 4] : Fin 2 → ℝ) ω + (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)) / 2)) ∧
      (0 : ℝ) ≤ 0 ∧ 0 < rcCoin.prob 0 ∧
      (∀ ω : Fin 2, (![2, 4] : Fin 2 → ℝ) 0 ≤ (![2, 4] : Fin 2 → ℝ) ω ∧
        (![1 / 2, 0] : Fin 2 → ℝ) ω ≤ (![1 / 2, 0] : Fin 2 → ℝ) 0) ∧
      0 < max ((![2, 4] : Fin 2 → ℝ) 0 -
        ((![2, 4] : Fin 2 → ℝ) 0 + (0 + (![1 / 2, 0] : Fin 2 → ℝ) 0)) / 2) 0 ∧
      IsRCParticipatingMin rcCoin (fun ω => rcRetailerProfit 0 ((![1 / 2, 0] : Fin 2 → ℝ) ω) 0
        (((![2, 4] : Fin 2 → ℝ) ω + (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)) / 2)
        (max ((![2, 4] : Fin 2 → ℝ) ω -
          ((![2, 4] : Fin 2 → ℝ) ω + (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)) / 2) 0 / (2 : ℕ))) := by
  refine ⟨fun d a b hab => max_le_max (by linarith) le_rfl,
    fun p a b hab => max_le_max (by linarith) le_rfl, fun p d => le_max_right _ _,
    fun k a b hab => by simp only; linarith, fun d k k' hk => by linarith, fun ω => ?_, le_rfl,
    by norm_num [rcCoin], fun ω => by fin_cases ω <;> norm_num, by norm_num, fun ω _ => ?_⟩
  · fin_cases ω
    · exact rc_maxLinear_integrated (by norm_num) (by norm_num)
    · exact rc_maxLinear_integrated (by norm_num) (by norm_num)
  · simp only [rcRetailerProfit]
    fin_cases ω <;> norm_num

end TIO.VerticalControl
