/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.StaticAsymmetricInformation
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Dynamics, accommodation and tacit collusion

Tirole, §9.2 (pp. 364-365) and §9.3 (pp. 365-367), equations (9.5)-(9.7), footnotes 14-23.

* **§9.2.** Footnote 14's sorting condition: the cross partial
  `∂/∂cᵢ ∂/∂pᵢ[(pᵢ − cᵢ)Dᵢ]` equals `−∂Dᵢ/∂pᵢ`, positive iff residual demand falls with the own
  price (`footnote_9_14`). The signal-extraction problem of the signal-jamming model:
  a rival's demand observation cannot separate the demand intercept from the hidden price
  (`claim_9_2_a`).
* **Ortega-Reichert (pp. 365-366).** First-order stochastic dominance in a parameter
  (`IsFOSDParam`, footnote 17); the exponential family `F(c|λ) = 1 − e^{−λc}` is FOSD-ordered and
  has the monotone likelihood ratio property; Tirole's gamma density integrates to one; with the
  gamma prior the posterior of `λ` given a cost `c` is gamma `(r + 1, Δ + c)` with mean
  `(r + 1)/(Δ + c)`, strictly decreasing in `c`: a low cost signals a high `λ` (footnotes 17-18).
  Ortega-Reichert's closed-form perfect Bayesian equilibrium is cited, not derived (OPEN).
* **Riordan-type model (pp. 366-367).** Zero cost, demand `qᵢ = a − pᵢ + pⱼ`, unknown intercept
  `a` with law `μ` on `ℝ` (`RjIntercept`: probability measure with finite second moment, instance
  `rjIntercept_gaussian`). One period: unique (global) best response `(aᵉ + pⱼ)/2` and unique
  Bertrand equilibrium `aᵉ`. Two periods: (9.5), the conjectural variation `γ = 1`, the
  second-period best response, the envelope theorem, (9.6), and (9.7): with `δ < 4` (the global
  second-order condition of footnote 22) the symmetric equilibrium exists and is unique, with
  first-period price `α = aᵉ(1 + δ)` (`rj_symmetric_eqm_iff`, `eq_9_7_eqm`); each deviation is
  strictly unprofitable. For `δ > 4` there is no symmetric equilibrium
  (`footnote_9_22_counter`). Footnote 23 is proved for the Cournot analogue: the conjectural
  variation is `−1/3`.

Departures (recorded in the corrections file): the intercept `a` ranges over `ℝ` and demand may be
negative (as Tirole says, "for simplicity"); `δ` is any real with `δ < 4` (Tirole: a discount
factor); the equilibrium is written as the symmetric equilibrium of the signal-jamming game with
firm `j` holding the point belief `ã` (on path it learns `a` exactly); the gamma facts hold for
all `r > 0` (Tirole: `r ≥ 2`); footnote 23 is proved in a linear Cournot analogue.
-/

namespace TIO.InformationStrategicBehavior

open TIO.ShortRunPriceCompetition MeasureTheory ProbabilityTheory

/-! ### §9.2 Dynamics: a heuristic approach (pp. 364-365) -/

/-- **Footnote 14** (Tirole, §9.2, p. 365). The sorting condition. Let firm `i`'s residual
demand `p ↦ D p` (rivals' prices fixed) have derivative `D'` at `pᵢ`. The marginal profit is
`∂/∂pᵢ[(pᵢ − cᵢ)D] = D(pᵢ) + (pᵢ − cᵢ)D'`, its derivative in `cᵢ` is `−D'`, and the sorting
condition `∂/∂cᵢ(∂/∂pᵢ[(pᵢ − cᵢ)D]) > 0` holds iff `D' < 0`; then raising the price is marginally
less costly to a higher-cost firm. -/
theorem footnote_9_14 {D : ℝ → ℝ} {D' p c : ℝ} (hD : HasDerivAt D D' p) :
    HasDerivAt (fun p => (p - c) * D p) (D p + (p - c) * D') p ∧
      HasDerivAt (fun c => D p + (p - c) * D') (-D') c ∧ (0 < -D' ↔ D' < 0) ∧
        (D' < 0 → ∀ c', c < c' → D p + (p - c) * D' < D p + (p - c') * D') := by
  refine ⟨?_, ?_, neg_pos, fun h c' hc => by nlinarith⟩
  · convert ((hasDerivAt_id' p).sub_const c).mul hD using 1
    ring
  · convert (((hasDerivAt_id' c).const_sub p).mul_const D').const_add (D p) using 1
    ring

/-- **Footnote 14** (Tirole, p. 365), linear instance: for `Dᵢ = a − b pᵢ + d pⱼ` (§9.1) the
sorting cross partial is `b`, so the sorting condition holds iff `b > 0`. -/
theorem footnote_9_14_linear (a b d q p c : ℝ) :
    HasDerivAt (fun c => (a - b * p + d * q) + (p - c) * (-b)) b c := by
  have h := (footnote_9_14 (c := c) ((((hasDerivAt_id' p).const_mul b).const_sub a).add_const
    (d * q))).2.1
  simpa using h

/-- Demand `qᵢ = a − pᵢ + pⱼ` of the Riordan-type model (Tirole, §9.3, p. 366). -/
def rjDemand (a p q : ℝ) : ℝ := a - p + q

/-- **Claim** (Tirole, §9.2, p. 365): the signal-extraction problem of the signal-jamming model.
Firm 2 observes only its demand `a − p₂ + p₁`, which depends on the demand state `a` and firm 1's
unobserved price `p₁` only through `a + p₁`: a lower price `p₁ − t` is indistinguishable from a
lower demand state `a − t`. Once `p₁` is known, the observation reveals `a`. -/
theorem claim_9_2_a (a p₁ p₂ t : ℝ) :
    rjDemand (a - t) p₂ p₁ = rjDemand a p₂ (p₁ - t) ∧
      ∀ a', rjDemand a p₂ p₁ = rjDemand a' p₂ p₁ → a = a' := by
  refine ⟨by unfold rjDemand; ring, fun a' h => ?_⟩
  unfold rjDemand at h
  linarith

/-! ### §9.3 Ortega-Reichert's model: stochastic dominance (pp. 365-366, fns 17-18) -/

/-- **Footnote 17** (Tirole, §9.3, p. 366). `λ` is a parameter of first-order stochastic
dominance for the family of cdfs `F(c|λ)` (on the parameter set `Λ` and cost set `C`): `λ > λ'`
implies `F(c|λ) ≥ F(c|λ')` for all `c`, i.e. a higher `λ` puts more weight on low costs. -/
def IsFOSDParam (F : ℝ → ℝ → ℝ) (Λ C : Set ℝ) : Prop :=
  ∀ lam ∈ Λ, ∀ lam' ∈ Λ, lam' < lam → ∀ c ∈ C, F c lam' ≤ F c lam

/-- **Footnote 18** (Tirole, p. 366). The exponential cdf `F(c|λ) = 1 − e^{−λc}` (`c, λ > 0`). -/
noncomputable def orExpCDF (c lam : ℝ) : ℝ := 1 - Real.exp (-(lam * c))

/-- **Footnote 18** (Tirole, p. 366). The exponential density `f(c|λ) = λ e^{−λc}`. -/
noncomputable def orExpDens (lam c : ℝ) : ℝ := lam * Real.exp (-(lam * c))

/-- **Footnote 18** (Tirole, p. 366). The gamma density
`g(λ) = Δʳ λ^{r−1} e^{−Δλ}/Γ(r)`. -/
noncomputable def orGammaDens (Δ r lam : ℝ) : ℝ :=
  Δ ^ r * lam ^ (r - 1) * Real.exp (-(Δ * lam)) / Real.Gamma r

/-- **Footnote 18** (Tirole, p. 366): `f(c|λ) = λe^{−λc}` is the density of `F(c|λ)`. -/
theorem footnote_9_18_density (c lam : ℝ) :
    HasDerivAt (fun c => orExpCDF c lam) (orExpDens lam c) c := by
  have e : (fun c => orExpCDF c lam) = fun c => 1 - Real.exp (-lam * c) := by
    funext c; unfold orExpCDF; ring_nf
  rw [e]
  convert (((hasDerivAt_id' c).const_mul (-lam)).exp).const_sub 1 using 1
  unfold orExpDens
  ring_nf

/-- **Footnotes 17-18** (Tirole, p. 366): the exponential family is ordered by first-order
stochastic dominance in `λ > 0` on costs `c ≥ 0` (strictly for `c > 0`). -/
theorem footnote_9_18_fosd :
    IsFOSDParam orExpCDF (Set.Ioi 0) (Set.Ici 0) ∧
      ∀ lam lam' c : ℝ, lam' < lam → 0 < c → orExpCDF c lam' < orExpCDF c lam := by
  refine ⟨fun lam _ lam' _ hl c hc => ?_, fun lam lam' c hl hc => ?_⟩
  · have hc' : (0 : ℝ) ≤ c := hc
    unfold orExpCDF
    have := Real.exp_le_exp.mpr (show -(lam * c) ≤ -(lam' * c) by nlinarith)
    linarith
  · unfold orExpCDF
    have := Real.exp_lt_exp.mpr (show -(lam * c) < -(lam' * c) by nlinarith)
    linarith

/-- **Footnote 17** (Tirole, p. 366), precise form of "a low cost signals a high `λ`": the
exponential family has the strict monotone likelihood ratio property. For `λ' < λ` and costs
`c < c'`, `f(c|λ) f(c'|λ') > f(c|λ') f(c'|λ)`: the likelihood ratio `f(·|λ)/f(·|λ')` strictly
decreases in the cost. -/
theorem footnote_9_17_mlrp {lam lam' c c' : ℝ} (hl' : 0 < lam') (hl : lam' < lam) (hc : c < c') :
    orExpDens lam' c * orExpDens lam c' < orExpDens lam c * orExpDens lam' c' := by
  unfold orExpDens
  have hlam : 0 < lam := hl'.trans hl
  have e1 : lam' * Real.exp (-(lam' * c)) * (lam * Real.exp (-(lam * c'))) =
      lam * lam' * Real.exp (-(lam' * c) + -(lam * c')) := by rw [Real.exp_add]; ring
  have e2 : lam * Real.exp (-(lam * c)) * (lam' * Real.exp (-(lam' * c'))) =
      lam * lam' * Real.exp (-(lam * c) + -(lam' * c')) := by rw [Real.exp_add]; ring
  rw [e1, e2]
  have := Real.exp_lt_exp.mpr (show -(lam' * c) + -(lam * c') < -(lam * c) + -(lam' * c') by
    nlinarith)
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- Tirole's gamma density is Mathlib's `gammaPDFReal r Δ` (shape `r`, rate `Δ`) on `λ ≥ 0`. -/
theorem orGammaDens_eq_gammaPDFReal {Δ r lam : ℝ} (hl : 0 ≤ lam) :
    orGammaDens Δ r lam = gammaPDFReal r Δ lam := by
  unfold orGammaDens gammaPDFReal
  simp only [hl, ↓reduceIte]
  ring

/-- **Footnote 18** (Tirole, p. 366): the gamma density integrates to one over `λ > 0` (for all
`Δ > 0`, `r > 0`; Tirole takes `r ≥ 2`). -/
theorem footnote_9_18_gamma {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) :
    ∫ lam in Set.Ioi 0, orGammaDens Δ r lam = 1 := by
  have e : (fun lam => orGammaDens Δ r lam) =
      fun lam => Δ ^ r / Real.Gamma r * (lam ^ (r - 1) * Real.exp (-(Δ * lam))) := by
    funext lam
    unfold orGammaDens
    ring
  rw [e, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hr hΔ,
    Real.div_rpow zero_le_one hΔ.le, Real.one_rpow]
  have h1 : 0 < Δ ^ r := Real.rpow_pos_of_pos hΔ r
  have h2 : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  field_simp

/-- Bayes' rule in the exponential-gamma model (Tirole, fn 18, p. 366): likelihood times prior
is the marginal density `r Δʳ/(Δ + c)^{r+1}` times the gamma `(r + 1, Δ + c)` density. -/
theorem orExp_mul_gamma {Δ r c lam : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (hc : 0 ≤ c) (hl : 0 < lam) :
    orExpDens lam c * orGammaDens Δ r lam =
      r * Δ ^ r / (Δ + c) ^ (r + 1) * orGammaDens (Δ + c) (r + 1) lam := by
  unfold orExpDens orGammaDens
  have hΔc : 0 < Δ + c := by linarith
  rw [Real.Gamma_add_one hr.ne', show r + 1 - 1 = r - 1 + 1 by ring,
    Real.rpow_add_one hl.ne', Real.rpow_add_one hΔc.ne']
  have e : Real.exp (-(lam * c)) * Real.exp (-(Δ * lam)) = Real.exp (-((Δ + c) * lam)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : 0 < (Δ + c) ^ r := Real.rpow_pos_of_pos hΔc r
  have h2 : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  rw [← e]
  field_simp

/-- The mean of the gamma `(k, β)` distribution is `k/β`. -/
theorem orGamma_mean {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    ∫ lam in Set.Ioi 0, lam * orGammaDens β k lam = k / β := by
  have e : ∀ lam ∈ Set.Ioi (0 : ℝ), lam * orGammaDens β k lam =
      k / β * orGammaDens β (k + 1) lam := by
    intro lam hl
    have hl : (0 : ℝ) < lam := hl
    unfold orGammaDens
    rw [Real.Gamma_add_one hk.ne', show k + 1 - 1 = k - 1 + 1 by ring,
      Real.rpow_add_one hl.ne', Real.rpow_add_one hβ.ne']
    have h1 : 0 < β ^ k := Real.rpow_pos_of_pos hβ k
    have h2 : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    footnote_9_18_gamma hβ (by linarith), mul_one]

/-- **Footnotes 17-18** (Tirole, p. 366), precise form of "a low `cᵢᴬ` signals that `λ` is likely
to be high" in the exponential-gamma model. With prior `g = Gamma(r, Δ)` and observed cost `c ≥ 0`,
(i) the posterior density `f(c|λ)g(λ)/m(c)` is the `Gamma(r + 1, Δ + c)` density, where
`m(c) = r Δʳ/(Δ + c)^{r+1}` is the marginal density of `c` (it integrates out correctly), and
(ii) the posterior mean of `λ` is `(r + 1)/(Δ + c)`, strictly decreasing in `c`. -/
theorem footnote_9_17_posterior {Δ r c : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ lam in Set.Ioi 0, orExpDens lam c * orGammaDens Δ r lam) = r * Δ ^ r / (Δ + c) ^ (r + 1) ∧
      (∀ lam, 0 < lam → orExpDens lam c * orGammaDens Δ r lam /
        (r * Δ ^ r / (Δ + c) ^ (r + 1)) = orGammaDens (Δ + c) (r + 1) lam) ∧
      (∫ lam in Set.Ioi 0, lam * orGammaDens (Δ + c) (r + 1) lam) = (r + 1) / (Δ + c) ∧
      ∀ c', c < c' → (r + 1) / (Δ + c') < (r + 1) / (Δ + c) := by
  have hΔc : 0 < Δ + c := by linarith
  have hm : 0 < r * Δ ^ r / (Δ + c) ^ (r + 1) := by
    have := Real.rpow_pos_of_pos hΔ r
    have := Real.rpow_pos_of_pos hΔc (r + 1)
    positivity
  refine ⟨?_, fun lam hl => ?_, orGamma_mean hΔc (by linarith), fun c' hc' => ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun lam hl => orExp_mul_gamma hΔ hr hc hl),
      integral_const_mul, footnote_9_18_gamma hΔc (by linarith), mul_one]
  · rw [orExp_mul_gamma hΔ hr hc hl]
    field_simp
  · exact div_lt_div_of_pos_left (by linarith) hΔc (by linarith)

/-! ### §9.3 The Riordan-type model: one period (p. 366) -/

/-- Profit with zero marginal cost, `pᵢ(a − pᵢ + pⱼ)`, is §9.1's `saiProfit a 1 1 0`. -/
theorem rjProfit_eq (a p q : ℝ) : saiProfit a 1 1 0 p q = rjDemand a p q * p := by
  unfold saiProfit rjDemand
  ring

/-- **The model** (Tirole, §9.3, p. 366): the law `μ` of the unknown intercept `a` on the real
line, with finite mean `aᵉ = ∫ a dμ` and finite second moment. -/
structure RjIntercept (μ : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  int1 : Integrable (fun a => a) μ
  int2 : Integrable (fun a => a ^ 2) μ

/-- Instance: a normal intercept `a ~ N(m, v)` ("distributed along the real line"). -/
theorem rjIntercept_gaussian (m : ℝ) (v : NNReal) : RjIntercept (gaussianReal m v) where
  isProb := inferInstance
  int1 := (memLp_id_gaussianReal 1).integrable le_rfl
  int2 := (memLp_id_gaussianReal 2).integrable_sq

/-- Expected one-period profit `E[(a − pᵢ + pⱼ)pᵢ]` (Tirole, p. 366). -/
noncomputable def rjExpProfit (μ : Measure ℝ) (p q : ℝ) : ℝ := ∫ a, saiProfit a 1 1 0 p q ∂μ

/-- **Footnote 21** (Tirole, §9.3, p. 367) and the one-period reaction curve (p. 366): with
known intercept `a`, `p` is a (global) best response to `q` iff `p = (a + q)/2`. -/
theorem rj_bestResp_iff (a p q : ℝ) :
    IsBestResp (saiProfit a 1 1 0) q p ↔ p = (a + q) / 2 := by
  have e : saiBR a 1 1 0 q = (a + q) / 2 := by unfold saiBR; ring
  rw [eq_9_1 one_pos, e]

/-- **Footnote 21** (Tirole, §9.3, p. 367). With known intercept `a`, the reaction curves are
`pᵢᴮ = (a + pⱼᴮ)/2`, and the unique (Bertrand) equilibrium is `pᵢᴮ = pⱼᴮ = a`. -/
theorem footnote_9_21 (a p q : ℝ) :
    IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) p q ↔ p = a ∧ q = a := by
  rw [isNashPair_iff_bestResp, rj_bestResp_iff, rj_bestResp_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- **Claim** (Tirole, §9.3, p. 366). One-period model: firm `i`'s expected profit is
`E(a − pᵢ + pⱼ)pᵢ = (aᵉ − pᵢ + pⱼ)pᵢ`, and it is maximised (globally, uniquely) at
`pᵢ = (aᵉ + pⱼ)/2`. -/
theorem claim_9_3_c {μ : Measure ℝ} (h : RjIntercept μ) (p q : ℝ) :
    rjExpProfit μ p q = saiProfit (∫ a, a ∂μ) 1 1 0 p q ∧
      (IsBestResp (rjExpProfit μ) q p ↔ p = ((∫ a, a ∂μ) + q) / 2) := by
  have := h.isProb
  have key : ∀ p q, rjExpProfit μ p q = saiProfit (∫ a, a ∂μ) 1 1 0 p q := by
    intro p q
    have e : (fun a => saiProfit a 1 1 0 p q) = fun a => a * p + (q - p) * p := by
      funext a; unfold saiProfit; ring
    unfold rjExpProfit
    rw [e, integral_add (h.int1.mul_const p) (integrable_const _), integral_mul_const,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    unfold saiProfit
    ring
  have e : rjExpProfit μ = saiProfit (∫ a, a ∂μ) 1 1 0 := funext fun p => funext (key p)
  exact ⟨key p q, by rw [e, rj_bestResp_iff]⟩

/-- **Claim** (Tirole, §9.3, p. 366). By symmetry, the static Bertrand equilibrium under
incomplete information is `p₁ = p₂ = aᵉ`, and it is the unique equilibrium. -/
theorem claim_9_3_d {μ : Measure ℝ} (h : RjIntercept μ) (p₁ p₂ : ℝ) :
    IsNashPair (rjExpProfit μ) (rjExpProfit μ) p₁ p₂ ↔ p₁ = ∫ a, a ∂μ ∧ p₂ = ∫ a, a ∂μ := by
  have e : rjExpProfit μ = saiProfit (∫ a, a ∂μ) 1 1 0 :=
    funext fun p => funext fun q => (claim_9_3_c h p q).1
  rw [e, footnote_9_21]

/-! ### §9.3 The Riordan-type model: two periods (p. 367) -/

/-- **Claim** (Tirole, §9.3, p. 367). On the equilibrium path both firms charge `α` in period A
and firm `i` observes `Dᵢᴬ = a − α + α = a`: it learns the intercept perfectly, and the
second-period game is one of complete information, whose Bertrand equilibrium has both firms
charging `a` (footnote 21). -/
theorem claim_9_3_e (a α : ℝ) :
    rjDemand a α α = a ∧ (∀ a', rjDemand a α α = rjDemand a' α α → a = a') ∧
      IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) a a := by
  refine ⟨by unfold rjDemand; ring, fun a' h' => by unfold rjDemand at h'; linarith, ?_⟩
  exact (footnote_9_21 a a a).2 ⟨rfl, rfl⟩

/-- **(9.5)** (Tirole, p. 367). Firm `j`'s perception `ã(pᵢᴬ) = a + (pᵢᴬ − α)` of the intercept
after firm `i` secretly charges `pᵢᴬ` while `j` expects `α`. -/
def rjPerceived (a α p : ℝ) : ℝ := a + (p - α)

/-- **Claim** (Tirole, §9.3, p. 367). If firm `i` deviates to `pᵢᴬ`, firm `j` observes
`Dⱼᴬ = a − α + pᵢᴬ`; its perception `ã` solves `a − α + pᵢᴬ = ã − α + α`, and it is erroneous
exactly when `i` deviated. -/
theorem claim_9_3_f (a α p : ℝ) :
    rjDemand a α p = a - α + p ∧ rjDemand (rjPerceived a α p) α α = rjDemand a α p ∧
      (rjPerceived a α p ≠ a ↔ p ≠ α) := by
  refine ⟨by unfold rjDemand; ring, by unfold rjDemand rjPerceived; ring, ?_⟩
  unfold rjPerceived
  constructor
  · intro h1 h2
    exact h1 (by rw [h2]; ring)
  · intro h1 h2
    exact h1 (by linarith)

/-- **(9.5)** (Tirole, p. 367). The perception `ã` solving `a − α + pᵢᴬ = ã − α + α` is unique and
equals `ã(pᵢᴬ) = a + (pᵢᴬ − α)`. -/
theorem eq_9_5 (a α p at' : ℝ) :
    rjDemand a α p = rjDemand at' α α ↔ at' = rjPerceived a α p := by
  unfold rjDemand rjPerceived
  constructor <;> intro h <;> linarith

/-- **Claim** (Tirole, §9.3, p. 367). In period B firm `j` believes it plays the
complete-information game with intercept `ã(pᵢᴬ)`, whose unique Bertrand equilibrium has both
firms charging `ã(pᵢᴬ)`; so it charges `pⱼᴮ = ã(pᵢᴬ)`, and the "conjectural variation" is
`dpⱼᴮ/dpᵢᴬ = γ = 1`. -/
theorem claim_9_3_g (a α p : ℝ) :
    (∀ q₁ q₂, IsNashPair (saiProfit (rjPerceived a α p) 1 1 0)
        (saiProfit (rjPerceived a α p) 1 1 0) q₁ q₂ ↔
          q₁ = rjPerceived a α p ∧ q₂ = rjPerceived a α p) ∧
      HasDerivAt (fun p => rjPerceived a α p) 1 p := by
  refine ⟨fun q₁ q₂ => footnote_9_21 _ q₁ q₂, ?_⟩
  unfold rjPerceived
  simpa using ((hasDerivAt_id' p).sub_const α).const_add a

/-- Firm `i`'s second-period price `a + (pᵢᴬ − α)/2` after a first-period price `pᵢᴬ`. -/
noncomputable def rjBR2 (a α p : ℝ) : ℝ := a + (p - α) / 2

/-- **Claim** (Tirole, §9.3, p. 367). Firm `i`, not fooled about `a`, maximises
`[a − pᵢᴮ + ã(pᵢᴬ)]pᵢᴮ`; its unique (global) best response is
`pᵢᴮ = (a + ã(pᵢᴬ))/2 = a + (pᵢᴬ − α)/2`. -/
theorem claim_9_3_h (a α p pB : ℝ) :
    (IsBestResp (saiProfit a 1 1 0) (rjPerceived a α p) pB ↔ pB = rjBR2 a α p) ∧
      rjBR2 a α p = (a + rjPerceived a α p) / 2 := by
  have e : (a + rjPerceived a α p) / 2 = rjBR2 a α p := by unfold rjPerceived rjBR2; ring
  rw [rj_bestResp_iff, e]
  exact ⟨Iff.rfl, rfl⟩

/-- Firm `i`'s maximised second-period profit after a first-period price `pᵢᴬ`. -/
noncomputable def rjValue2 (a α p : ℝ) : ℝ :=
  saiProfit a 1 1 0 (rjBR2 a α p) (rjPerceived a α p)

theorem rjValue2_eq (a α p : ℝ) :
    rjValue2 a α p = a ^ 2 + ((p - α) * a + (p - α) ^ 2 / 4) := by
  unfold rjValue2 saiProfit rjBR2 rjPerceived
  ring

/-- **Claim** (Tirole, §9.3, p. 367): the envelope theorem. The second-period profit holding
`pᵢᴮ` fixed has derivative `pᵢᴮ · dã/dpᵢᴬ = pᵢᴮ` in `pᵢᴬ`; the maximised second-period profit
`V(pᵢᴬ) = (pᵢᴮ)²` has the same derivative `pᵢᴮ = a + (pᵢᴬ − α)/2`; and its expectation over `a`
is `aᵉ + (pᵢᴬ − α)/2`. -/
theorem claim_9_3_i {μ : Measure ℝ} (h : RjIntercept μ) (a α p pB : ℝ) :
    HasDerivAt (fun p => saiProfit a 1 1 0 pB (rjPerceived a α p)) pB p ∧
      rjValue2 a α p = rjBR2 a α p ^ 2 ∧
      HasDerivAt (fun p => rjValue2 a α p) (rjBR2 a α p) p ∧
      ∫ a, rjBR2 a α p ∂μ = (∫ a, a ∂μ) + (p - α) / 2 := by
  have := h.isProb
  refine ⟨?_, by unfold rjValue2 saiProfit rjBR2 rjPerceived; ring, ?_, ?_⟩
  · have e : (fun p => saiProfit a 1 1 0 pB (rjPerceived a α p)) =
        fun p => pB * (2 * a - pB - α) + pB * p := by
      funext p; unfold saiProfit rjPerceived; ring
    rw [e]
    convert ((hasDerivAt_id' p).const_mul pB).const_add (pB * (2 * a - pB - α)) using 1
    ring
  · have hf : HasDerivAt (fun p => a + (p - α) / 2) (1 / 2) p := by
      simpa using (((hasDerivAt_id' p).sub_const α).div_const 2).const_add a
    have e : (fun p => rjValue2 a α p) = fun p => (a + (p - α) / 2) * (a + (p - α) / 2) := by
      funext p
      unfold rjValue2 saiProfit rjBR2 rjPerceived
      ring
    rw [e]
    convert hf.mul hf using 1
    unfold rjBR2
    ring
  · unfold rjBR2
    rw [integral_add h.int1 (integrable_const _), integral_const]
    simp

/-- Firm `i`'s expected discounted two-period profit when firm `j` charges `α` in period A and
`ã(pᵢᴬ)` in period B, and `i` charges `pᵢᴬ` and then plays its second-period best response. -/
noncomputable def rjPayoff (μ : Measure ℝ) (δ α p : ℝ) : ℝ :=
  ∫ a, saiProfit a 1 1 0 p α ∂μ + δ * ∫ a, rjValue2 a α p ∂μ

theorem rjValue2_integrable {μ : Measure ℝ} (h : RjIntercept μ) (α p : ℝ) :
    Integrable (fun a => rjValue2 a α p) μ := by
  have := h.isProb
  have e : (fun a => rjValue2 a α p) = fun a => a ^ 2 + ((p - α) * a + (p - α) ^ 2 / 4) :=
    funext fun a => rjValue2_eq a α p
  rw [e]
  exact h.int2.add ((h.int1.const_mul _).add (integrable_const _))

/-- Closed form of the two-period payoff: with `x = pᵢᴬ − α`,
`W(pᵢᴬ) = W(α) + x (aᵉ − α + δaᵉ) − (1 − δ/4) x²`. -/
theorem rjPayoff_sub {μ : Measure ℝ} (h : RjIntercept μ) (δ α p : ℝ) :
    rjPayoff μ δ α p = rjPayoff μ δ α α + (p - α) * ((∫ a, a ∂μ) - α + δ * ∫ a, a ∂μ) -
      (1 - δ / 4) * (p - α) ^ 2 := by
  have := h.isProb
  have hW : ∀ p, rjPayoff μ δ α p = ((∫ a, a ∂μ) - p + α) * p +
      δ * ((∫ a, a ^ 2 ∂μ) + ((p - α) * (∫ a, a ∂μ) + (p - α) ^ 2 / 4)) := by
    intro p
    unfold rjPayoff
    have e1 : (fun a => saiProfit a 1 1 0 p α) = fun a => a * p + (α - p) * p := by
      funext a; unfold saiProfit; ring
    have e2 : (fun a => rjValue2 a α p) = fun a => a ^ 2 + ((p - α) * a + (p - α) ^ 2 / 4) :=
      funext fun a => rjValue2_eq a α p
    have hI1 : Integrable (fun a => (p - α) * a) μ := h.int1.const_mul _
    have hI2 : Integrable (fun a => (p - α) * a + (p - α) ^ 2 / 4) μ :=
      hI1.add (integrable_const _)
    rw [e1, e2, integral_add (h.int1.mul_const p) (integrable_const _), integral_mul_const,
      integral_const, integral_add h.int2 hI2, integral_add hI1 (integrable_const _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [hW p, hW α]
  ring

/-- **(9.6)** (Tirole, p. 367). Firm `i`'s first-order condition in period A: the derivative of
the expected discounted profit is the first-period marginal profit
`d/dpᵢᴬ[(aᵉ − pᵢᴬ + α)pᵢᴬ]` plus `δ` times the expected second-period marginal profit,
`aᵉ − 2pᵢᴬ + α + δ(aᵉ + (pᵢᴬ − α)/2)`. -/
theorem eq_9_6 {μ : Measure ℝ} (h : RjIntercept μ) (δ α p : ℝ) :
    HasDerivAt (rjPayoff μ δ α)
      ((∫ a, a ∂μ) - 2 * p + α + δ * ((∫ a, a ∂μ) + (p - α) / 2)) p := by
  set ae := ∫ a, a ∂μ
  have e : rjPayoff μ δ α = fun p => rjPayoff μ δ α α + ((p - α) * (ae - α + δ * ae) -
      (1 - δ / 4) * ((p - α) * (p - α))) := by
    funext p; rw [rjPayoff_sub h δ α]; ring
  rw [e]
  have hx : HasDerivAt (fun p : ℝ => p - α) 1 p := (hasDerivAt_id' p).sub_const α
  have h2 : HasDerivAt (fun p => rjPayoff μ δ α α + ((p - α) * (ae - α + δ * ae) -
      (1 - δ / 4) * ((p - α) * (p - α))))
      (1 * (ae - α + δ * ae) - (1 - δ / 4) * (1 * (p - α) + (p - α) * 1)) p :=
    ((hx.mul_const (ae - α + δ * ae)).sub ((hx.mul hx).const_mul (1 - δ / 4))).const_add
      (rjPayoff μ δ α α)
  convert h2 using 1
  ring

/-- **Footnote 22** (Tirole, p. 367): the second-order condition. The derivative in (9.6) has
slope `−2 + δ/2` in `pᵢᴬ`, negative iff `δ < 4`; in particular it holds for every discount factor
`0 ≤ δ ≤ 1`. -/
theorem footnote_9_22 (ae α δ p : ℝ) :
    HasDerivAt (fun p => ae - 2 * p + α + δ * (ae + (p - α) / 2)) (-2 + δ / 2) p ∧
      (-2 + δ / 2 < 0 ↔ δ < 4) ∧ (δ ≤ 1 → -2 + δ / 2 < 0) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith, fun h => by linarith⟩
  have e : (fun p => ae - 2 * p + α + δ * (ae + (p - α) / 2)) =
      fun p => (ae + α + δ * ae - δ * α / 2) + (-2 + δ / 2) * p := by
    funext p; ring
  rw [e]
  simpa using ((hasDerivAt_id' p).const_mul (-2 + δ / 2)).const_add
    (ae + α + δ * ae - δ * α / 2)

/-- **(9.7)** (Tirole, p. 367). In a symmetric equilibrium `pᵢᴬ = α`; then (9.6) reads
`aᵉ − α + δaᵉ = 0`, whose unique solution is `α = aᵉ(1 + δ)`. -/
theorem eq_9_7 (ae α δ : ℝ) :
    ae - 2 * α + α + δ * (ae + (α - α) / 2) = 0 ↔ α = ae * (1 + δ) := by
  constructor <;> intro h <;> linarith

/-- **(9.7)** (Tirole, p. 367), global version. Under the second-order condition `δ < 4`
(footnote 22), the first-period price `α` is a global best response for firm `i` (when firm `j`
charges `α` in period A and `ã` in period B and `i` best-responds in period B) iff
`α = aᵉ(1 + δ)`; then every deviation `pᵢᴬ ≠ α` is strictly unprofitable. -/
theorem eq_9_7_eqm {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : δ < 4) (α : ℝ) :
    ((∀ p, rjPayoff μ δ α p ≤ rjPayoff μ δ α α) ↔ α = (∫ a, a ∂μ) * (1 + δ)) ∧
      (α = (∫ a, a ∂μ) * (1 + δ) → ∀ p, p ≠ α → rjPayoff μ δ α p < rjPayoff μ δ α α) := by
  set ae := ∫ a, a ∂μ
  have hs : 0 < 1 - δ / 4 := by linarith
  set s := 1 - δ / 4
  set D := ae - α + δ * ae
  have hsub : ∀ p, rjPayoff μ δ α p = rjPayoff μ δ α α + (p - α) * D - s * (p - α) ^ 2 :=
    rjPayoff_sub h δ α
  have hD : α = ae * (1 + δ) ↔ D = 0 := by
    constructor <;> intro h' <;> simp only [D] at * <;> linarith
  refine ⟨⟨fun hall => ?_, fun hα p => ?_⟩, fun hα p hp => ?_⟩
  · rw [hD]
    have h1 := hall (α + D / (2 * s))
    rw [hsub] at h1
    have key : (α + D / (2 * s) - α) * D - s * (α + D / (2 * s) - α) ^ 2 = D ^ 2 / (4 * s) := by
      field_simp
      ring
    have h2 : D ^ 2 / (4 * s) ≤ 0 := by linarith
    have h3 : D ^ 2 ≤ 0 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s)).1 h2
      linarith
    nlinarith [sq_nonneg D]
  · rw [hsub p, hD.1 hα]
    nlinarith [sq_nonneg (p - α)]
  · rw [hsub p, hD.1 hα]
    have : 0 < (p - α) ^ 2 := by
      have : p - α ≠ 0 := sub_ne_zero.mpr hp
      positivity
    nlinarith

/-- **Footnote 22** (Tirole, p. 367), failure of the global second-order condition: for `δ > 4`
no first-period price `α` is a symmetric equilibrium (every `α` admits a profitable
deviation). -/
theorem footnote_9_22_counter {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : 4 < δ)
    (α : ℝ) : ∃ p, rjPayoff μ δ α α < rjPayoff μ δ α p := by
  set D := (∫ a, a ∂μ) - α + δ * ∫ a, a ∂μ
  rcases le_or_gt 0 D with hD | hD
  · refine ⟨α + 1, ?_⟩
    rw [rjPayoff_sub h δ α (α + 1)]
    nlinarith
  · refine ⟨α - 1, ?_⟩
    rw [rjPayoff_sub h δ α (α - 1)]
    nlinarith

/-- **The two-period model** (Tirole, §9.3, p. 367): the symmetric equilibrium of the
signal-jamming game in which both firms charge `α` in period A. (i) Firm `i` has no profitable
first-period deviation `pᵢᴬ`, given that `j` charges `α` in A and `ã(pᵢᴬ)` in B and `i`
best-responds in B; (ii) in period B firm `i` (knowing `a` and its own deviation) best-responds
to `ã(pᵢᴬ)` with `rjBR2`; (iii) firm `j`, which has not observed the deviation, holds the point
belief `ã(pᵢᴬ)` and charges its complete-information Bertrand price, a best response to the
price `ã(pᵢᴬ)` it expects from `i` in the game with intercept `ã(pᵢᴬ)`; (iv) on the equilibrium
path both charge `a` in period B, the complete-information Bertrand equilibrium. -/
def IsRjSymEqm (μ : Measure ℝ) (δ α : ℝ) : Prop :=
  (∀ p, rjPayoff μ δ α p ≤ rjPayoff μ δ α α) ∧
    (∀ a p, IsBestResp (saiProfit a 1 1 0) (rjPerceived a α p) (rjBR2 a α p)) ∧
    (∀ a p, IsBestResp (saiProfit (rjPerceived a α p) 1 1 0) (rjPerceived a α p)
      (rjPerceived a α p)) ∧
    ∀ a, IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) (rjBR2 a α α) (rjPerceived a α α)

/-- Using the second-period best response in `rjPayoff` is without loss: for `δ ≥ 0`, any
integrable second-period pricing plan `s(a)` of firm `i` earns at most `rjPayoff`. -/
theorem rj_plan_le {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : 0 ≤ δ) (α p : ℝ)
    (s : ℝ → ℝ) (hs : Integrable (fun a => saiProfit a 1 1 0 (s a) (rjPerceived a α p)) μ) :
    ∫ a, saiProfit a 1 1 0 p α ∂μ + δ * ∫ a, saiProfit a 1 1 0 (s a) (rjPerceived a α p) ∂μ ≤
      rjPayoff μ δ α p := by
  unfold rjPayoff
  have hle : ∫ a, saiProfit a 1 1 0 (s a) (rjPerceived a α p) ∂μ ≤ ∫ a, rjValue2 a α p ∂μ :=
    integral_mono hs (rjValue2_integrable h α p)
      fun a => ((claim_9_3_h a α p (rjBR2 a α p)).1.2 rfl) (s a)
  nlinarith

/-- **(9.7)** (Tirole, p. 367): existence and uniqueness of the symmetric equilibrium. Under the
second-order condition `δ < 4` (footnote 22), `α` is a symmetric equilibrium first-period price
iff `α = aᵉ(1 + δ)`. -/
theorem rj_symmetric_eqm_iff {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : δ < 4)
    (α : ℝ) : IsRjSymEqm μ δ α ↔ α = (∫ a, a ∂μ) * (1 + δ) := by
  have h2 : ∀ a p, IsBestResp (saiProfit a 1 1 0) (rjPerceived a α p) (rjBR2 a α p) :=
    fun a p => (claim_9_3_h a α p _).1.2 rfl
  have h3 : ∀ a p, IsBestResp (saiProfit (rjPerceived a α p) 1 1 0) (rjPerceived a α p)
      (rjPerceived a α p) := fun a p => ((footnote_9_21 _ _ _).2 ⟨rfl, rfl⟩).1
  have h4 : ∀ a, IsNashPair (saiProfit a 1 1 0) (saiProfit a 1 1 0) (rjBR2 a α α)
      (rjPerceived a α α) := fun a =>
    (footnote_9_21 a _ _).2 ⟨by unfold rjBR2; ring, by unfold rjPerceived; ring⟩
  constructor
  · exact fun hE => ((eq_9_7_eqm h hδ α).1).1 hE.1
  · exact fun hα => ⟨((eq_9_7_eqm h hδ α).1).2 hα, h2, h3, h4⟩

/-- **Claim** (Tirole, §9.3, p. 367). Each firm charges `aᵉ(1 + δ)` in the first period rather
than `aᵉ`, the static (single-period) equilibrium price under incomplete information
(`claim_9_3_d`), which is also the average complete-information price (footnote 21); the
first-period price exceeds `aᵉ` iff `δ aᵉ > 0` (e.g. `δ > 0`, `aᵉ > 0`). -/
theorem claim_9_3_j {μ : Measure ℝ} (h : RjIntercept μ) {δ : ℝ} (hδ : δ < 4) :
    IsRjSymEqm μ δ ((∫ a, a ∂μ) * (1 + δ)) ∧
      IsNashPair (rjExpProfit μ) (rjExpProfit μ) (∫ a, a ∂μ) (∫ a, a ∂μ) ∧
      ((∫ a, a ∂μ) < (∫ a, a ∂μ) * (1 + δ) ↔ 0 < δ * ∫ a, a ∂μ) := by
  refine ⟨(rj_symmetric_eqm_iff h hδ _).2 rfl, (claim_9_3_d h _ _).2 ⟨rfl, rfl⟩, ?_⟩
  constructor <;> intro h' <;> nlinarith

/-- Instance: with a normal intercept `a ~ N(1, 1)` and `δ = 1/2`, the symmetric equilibrium
first-period price is `3/2 > 1 = aᵉ`. -/
theorem rj_eqm_instance : IsRjSymEqm (gaussianReal 1 1) (1 / 2) (3 / 2) := by
  have h := (rj_symmetric_eqm_iff (rjIntercept_gaussian 1 1) (δ := 1 / 2) (by norm_num)
    (3 / 2)).2
  rw [integral_id_gaussianReal] at h
  exact h (by norm_num)

/-! ### Footnote 23: quantity competition -/

/-- Firm `j`'s perception of the intercept in the Cournot analogue: inverse demand
`pⱼ = a − qⱼ − qᵢ`; on path both produce `β`, and if `i` secretly produces `qᵢᴬ`, `j` observes
`a − β − qᵢᴬ = ã − β − β`, so `ã = a − (qᵢᴬ − β)`. -/
def rjqPerceived (a β q : ℝ) : ℝ := a - (q - β)

/-- **Footnote 23** (Tirole, §9.3, p. 367), precise version in a Riordan-type Cournot analogue
(zero cost, inverse demand `pᵢ = a − qᵢ − qⱼ`, §9.1's `cqProfit`). (i) `j`'s perception solves
its price observation; (ii) with known intercept `A` the unique Cournot equilibrium is
`q₁ = q₂ = A/3`; so `j` produces `ã/3` in period B, and (iii) the conjectural variation
`dqⱼᴮ/dqᵢᴬ = −1/3` is negative. -/
theorem footnote_9_23 (a β q : ℝ) :
    (∀ at', a - β - q = at' - β - β ↔ at' = rjqPerceived a β q) ∧
      (∀ A q₁ q₂, IsNashPair (cqProfit A 0) (cqProfit A 0) q₁ q₂ ↔ q₁ = A / 3 ∧ q₂ = A / 3) ∧
      HasDerivAt (fun q => rjqPerceived a β q / 3) (-1 / 3) q := by
  refine ⟨fun at' => by unfold rjqPerceived; constructor <;> intro h <;> linarith,
    fun A q₁ q₂ => ?_, ?_⟩
  · rw [isNashPair_iff_bestResp, cq_bestResp_iff, cq_bestResp_iff]
    unfold cqBR
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      constructor <;> ring
  · unfold rjqPerceived
    convert ((((hasDerivAt_id' q).sub_const β).const_sub a).div_const 3) using 1

end TIO.InformationStrategicBehavior
