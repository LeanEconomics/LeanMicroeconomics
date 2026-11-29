/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIODynamicPriceCompetition.SecretPriceCuts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Green-Porter quantity collusion: `q⁺` versus `q^m` and the vanishing-noise limit
(Tirole, Exercise 6.9 (iii), p. 264)

Exercise 6.9 (iii) says that "intuitively `q⁺ > q^m`" (at `q⁺ = q^m` the temptation
`∂Πⁱ/∂qᵢ > 0` is of first order while the cost of raising `q⁺` in `V⁺` is of second order) and
that `q⁺ → q^m` as the noise vanishes. Here `q⁺` is an optimum of the program of (ii):
maximise `V⁺` over `(q⁺, p⁺, T)` subject to the first-order incentive constraint
(`GpFeasible`, `IsGpOptimal`, `gpV`; `gpV_eq` writes `V⁺ = gpValue` with `s = δ(1 − δ^T)`).

**The intuition, made precise.** `gp_value_hasDerivAt`: along a feasible locus
`q ↦ (q, A(q))` the derivative of `V⁺` at `q^m` is `−(Π(q^m) − Π(q^c))A'(q^m)s/D²`, so outputs
just above `q^m` are better iff the war probability falls along the locus
(`exercise_6_9_iii_local_right`; mirror `exercise_6_9_iii_local_left`). With the two
properties the book's intuition uses, (H1) below `q^m` the required war probability is no
lower and (H2) at `q^m` a feasible locus with `A'(q^m) < 0` exists, every optimum has
`q⁺ > q^m` (`exercise_6_9_iii_gt`).

**Counterexample.** `θ = 1 + εη`, `η` uniform on `[−1, 1]` (`gpUnif`, c.d.f. `gpCdf`), with
`P(Q) = 1 − Q`, `c = 0` (`q^m = 1/4`, `q^c = 1/3`). Wherever the trigger is in the support the
marginal war probability is of order `1/ε` (`gp_unif_dwar`), so the incentive constraint
forces a stake `Π(q⁺) − Π(q^c)` of order `ε`: every feasible point beating Cournot has
`1/6 < q⁺ ≤ 1/6 + 2ε/(δ(1 − δ)(1 − ε))` and `V⁺ ≤ Π(q^c)/(1 − δ) + O(ε)` (`gp_unif_bound`);
such points exist (`gp_unif_witness`). Hence for small `ε` every optimum has `q⁺ < q^m`
(`exercise_6_9_iii_counterexample`, `_optimal`, `_instance` with `δ = 1/2`, `ε = 1/100`), and as
`ε → 0` optimal outputs converge to `1/6`, not to `q^m`, with `V⁺ → Π(q^c)/(1 − δ)`
(`exercise_6_9_iii_limit`, `exercise_6_9_iii_limit_optimal`).

**What is true.** The first-order program misses the best equilibrium: with the trigger at the
lower edge of the support of the price at `q^m`, `p⁺ = (1 − ε)/2`, and `T = ∞`, there are no
wars on path, `V⁺ = Π(q^m)/(1 − δ)` (the largest value of any trigger profile,
`gp_unif_vplus_le`), and no one-shot deviation is profitable for `0 < ε ≤ 1/20`,
`3/5 ≤ δ < 1` (`exercise_6_9_iii_kink`): `q⁺ = q^m` exactly for all small `ε`, at a point
where `α(·, q^m)` has a kink and the program's differentiability fails.
-/

namespace TIO.DynamicPriceCompetition

open MeasureTheory Set Filter Topology

/-- The uniform law of `θ = 1 + εη`, `η` uniform on `[−1, 1]`: density `1/(2ε)` on
`[1 − ε, 1 + ε]`. -/
noncomputable def gpUnif (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * ε)) • volume.restrict (Icc (1 - ε) (1 + ε))

/-- `μ_ε(−∞, y] = (1/(2ε)) · λ([1 − ε, min y (1 + ε)])`. -/
theorem gpUnif_Iic (ε y : ℝ) : gpUnif ε (Iic y) =
    ENNReal.ofReal (1 / (2 * ε)) * ENNReal.ofReal (min y (1 + ε) - (1 - ε)) := by
  have hs : Iic y ∩ Icc (1 - ε) (1 + ε) = Icc (1 - ε) (min y (1 + ε)) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  simp [gpUnif, Measure.restrict_apply measurableSet_Iic, hs, Real.volume_Icc]

/-- `μ_ε` is a probability measure for `ε > 0`. -/
theorem gpUnif_isProb {ε : ℝ} (hε : 0 < ε) : IsProbabilityMeasure (gpUnif ε) := by
  constructor
  simp only [gpUnif, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have : 1 / (2 * ε) * (1 + ε - (1 - ε)) = 1 := by field_simp; ring
  rw [this, ENNReal.ofReal_one]

/-- The c.d.f. of `μ_ε`: `F_ε(y) = max 0 (min y (1 + ε) − (1 − ε))/(2ε)`. -/
theorem gpUnif_cdf {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ProbabilityTheory.cdf (gpUnif ε) y = max 0 (min y (1 + ε) - (1 - ε)) / (2 * ε) := by
  have := gpUnif_isProb hε
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, gpUnif_Iic,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal']
  rw [max_comm]; ring

/-- `θ` is integrable under `μ_ε`. -/
theorem gpUnif_integrable (ε : ℝ) : Integrable (fun θ : ℝ => θ) (gpUnif ε) := by
  unfold gpUnif
  have h : Integrable (fun θ : ℝ => θ) (volume.restrict (Icc (1 - ε) (1 + ε))) :=
    continuous_id.integrableOn_Icc
  exact h.smul_measure ENNReal.ofReal_ne_top

/-- `E_ε[θ] = 1`. -/
theorem gpUnif_mean {ε : ℝ} (hε : 0 < ε) : ∫ θ, θ ∂(gpUnif ε) = 1 := by
  unfold gpUnif
  rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_id,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The c.d.f. of `μ_ε` as an explicit function: `F_ε(y) = max 0 (min y (1 + ε) − (1 − ε))/(2ε)`
(`gpUnif_cdf`). -/
noncomputable def gpCdf (ε y : ℝ) : ℝ := max 0 (min y (1 + ε) - (1 - ε)) / (2 * ε)

/-- `F_ε = 0` below the support. -/
theorem gpCdf_zero {ε y : ℝ} (hy : y ≤ 1 - ε) : gpCdf ε y = 0 := by
  unfold gpCdf
  rw [max_eq_left (by have := min_le_left y (1 + ε); linarith), zero_div]

/-- `F_ε = 1` above the support. -/
theorem gpCdf_one {ε y : ℝ} (hε : 0 < ε) (hy : 1 + ε ≤ y) : gpCdf ε y = 1 := by
  unfold gpCdf
  rw [min_eq_right hy, max_eq_right (by linarith)]
  field_simp; ring

/-- `F_ε(y) = (y − (1 − ε))/(2ε)` on the support. -/
theorem gpCdf_lin {ε y : ℝ} (hy0 : 1 - ε ≤ y) (hy1 : y ≤ 1 + ε) :
    gpCdf ε y = (y - (1 - ε)) / (2 * ε) := by
  unfold gpCdf
  rw [min_eq_left hy1, max_eq_right (by linarith)]

/-- Profits in the uniform family with `P(Q) = 1 − Q`, `c = 0`: `Πⁱ(qᵢ, qⱼ) = (1 − qᵢ − qⱼ)qᵢ`
(`E_ε[θ] = 1`). -/
theorem gpUnif_profit {ε : ℝ} (hε : 0 < ε) (qi qj : ℝ) :
    spQProfit (gpUnif ε) (fun Q => 1 - Q) 0 qi qj = (1 - (qi + qj)) * qi := by
  have := gpUnif_isProb hε
  rw [spQProfit_eq _ (gpUnif_integrable ε), gpUnif_mean hε]
  ring

/-- The war probability in the uniform family: `α(qᵢ, qⱼ) = F_ε(p⁺/(1 − qᵢ − qⱼ))`. -/
theorem gpUnif_war {ε : ℝ} (hε : 0 < ε) (pplus qi qj : ℝ) :
    spQWar (gpUnif ε) (fun Q => 1 - Q) pplus qi qj = gpCdf ε (pplus / (1 - (qi + qj))) := by
  unfold spQWar
  rw [gpUnif_cdf hε]
  rfl

/-- The derivative of `qᵢ ↦ p/(1 − qᵢ − q)` at `q` (`2q < 1`). -/
theorem gp_ratio_deriv (pplus q : ℝ) (hq : q + q < 1) :
    HasDerivAt (fun x => pplus / (1 - (x + q))) (pplus / (1 - (q + q)) ^ 2) q := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  have h2 := (hasDerivAt_const q pplus).div h1 (by linarith)
  convert h2 using 1
  ring

/-- **The marginal war probability in the uniform family.** If `qᵢ ↦ α(qᵢ, q)` is
differentiable at `q` (`2q < 1`, `0 < ε < 1`) with a nonzero derivative `α'`, then the trigger
`y = p⁺/(1 − 2q)` lies in the support, `1 − ε ≤ y ≤ 1 + ε`, and `α' = y/(2ε(1 − 2q))`
(the density `1/(2ε)` times `∂y/∂qᵢ`). At the edges of the support the two-sided derivative
forces the one-sided slope from inside. -/
theorem gp_unif_dwar {ε pplus q dWar : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hq : q + q < 1)
    (hd : HasDerivAt (fun x => spQWar (gpUnif ε) (fun Q => 1 - Q) pplus x q) dWar q)
    (hne : dWar ≠ 0) :
    1 - ε ≤ pplus / (1 - (q + q)) ∧ pplus / (1 - (q + q)) ≤ 1 + ε ∧
      dWar = pplus / (1 - (q + q)) / (2 * ε * (1 - (q + q))) := by
  simp only [gpUnif_war hε] at hd
  set r : ℝ → ℝ := fun x => pplus / (1 - (x + q)) with hr
  have hden : 0 < 1 - (q + q) := by linarith
  have hrd := gp_ratio_deriv pplus q hq
  have hrc : ContinuousAt r q := hrd.continuousAt
  set y0 := r q with hy0
  have hy0' : y0 = pplus / (1 - (q + q)) := rfl
  -- outside the support the war probability is locally constant
  have hconst : ∀ k : ℝ, (∀ᶠ x in 𝓝 q, gpCdf ε (r x) = k) → False := by
    intro k hk
    have h0 : HasDerivAt (fun x => gpCdf ε (r x)) 0 q :=
      (hasDerivAt_const q k).congr_of_eventuallyEq hk
    exact hne (hd.unique h0)
  have hlo : 1 - ε ≤ y0 := by
    by_contra h
    replace h := lt_of_not_ge h
    refine hconst 0 ?_
    filter_upwards [hrc.eventually (gt_mem_nhds h)] with x hx
    exact gpCdf_zero hx.le
  have hhi : y0 ≤ 1 + ε := by
    by_contra h
    replace h := lt_of_not_ge h
    refine hconst 1 ?_
    filter_upwards [hrc.eventually (lt_mem_nhds h)] with x hx
    exact gpCdf_one hε hx.le
  have hp : 0 < pplus := by
    have : 0 < y0 := by linarith
    rw [hy0'] at this
    exact (div_pos_iff_of_pos_right hden).1 this
  -- inside: the slope from the appropriate side
  set L : ℝ → ℝ := fun x => (r x - (1 - ε)) / (2 * ε) with hL
  have hLd : HasDerivAt L (pplus / (1 - (q + q)) ^ 2 / (2 * ε)) q :=
    (hrd.sub_const (1 - ε)).div_const (2 * ε)
  have hval : pplus / (1 - (q + q)) ^ 2 / (2 * ε) =
      pplus / (1 - (q + q)) / (2 * ε * (1 - (q + q))) := by
    field_simp
  have hden_ev : ∀ᶠ x in 𝓝 q, 0 < 1 - (x + q) := by
    have hc : ContinuousAt (fun x : ℝ => 1 - (x + q)) q := by fun_prop
    exact hc.eventually (lt_mem_nhds hden)
  refine ⟨hlo, hhi, ?_⟩
  rw [← hval]
  rcases lt_or_eq_of_le hhi with hlt | heq
  · -- right side: `r` increases from `y0 ∈ [1 − ε, 1 + ε)`
    have hev : (fun x => gpCdf ε (r x)) =ᶠ[𝓝[Ici q] q] L := by
      have h1 : ∀ᶠ x in 𝓝[Ici q] q, x ∈ Ici q := self_mem_nhdsWithin
      have h2 : ∀ᶠ x in 𝓝[Ici q] q, r x < 1 + ε :=
        nhdsWithin_le_nhds (hrc.eventually (gt_mem_nhds hlt))
      have h3 : ∀ᶠ x in 𝓝[Ici q] q, 0 < 1 - (x + q) := nhdsWithin_le_nhds hden_ev
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have hmono : y0 ≤ r x := by
        simp only [hy0', hr]
        exact div_le_div_of_nonneg_left hp.le hx3 (by simp only [mem_Ici] at hx1; linarith)
      exact gpCdf_lin (by linarith) hx2.le
    have h1 : HasDerivWithinAt (fun x => gpCdf ε (r x))
        (pplus / (1 - (q + q)) ^ 2 / (2 * ε)) (Ici q) q :=
      hLd.hasDerivWithinAt.congr_of_eventuallyEq hev (gpCdf_lin hlo hhi)
    exact (uniqueDiffWithinAt_Ici q).eq_deriv _ hd.hasDerivWithinAt h1
  · -- left side: `r` decreases to `y0 = 1 + ε` from the left
    have hgt : 1 - ε < y0 := by linarith
    have hev : (fun x => gpCdf ε (r x)) =ᶠ[𝓝[Iic q] q] L := by
      have h1 : ∀ᶠ x in 𝓝[Iic q] q, x ∈ Iic q := self_mem_nhdsWithin
      have h2 : ∀ᶠ x in 𝓝[Iic q] q, 1 - ε < r x :=
        nhdsWithin_le_nhds (hrc.eventually (lt_mem_nhds hgt))
      have h3 : ∀ᶠ x in 𝓝[Iic q] q, 0 < 1 - (x + q) := nhdsWithin_le_nhds hden_ev
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      have hmono : r x ≤ y0 := by
        simp only [hy0', hr]
        exact div_le_div_of_nonneg_left hp.le hden (by simp only [mem_Iic] at hx1; linarith)
      exact gpCdf_lin hx2.le (by linarith)
    have h1 : HasDerivWithinAt (fun x => gpCdf ε (r x))
        (pplus / (1 - (q + q)) ^ 2 / (2 * ε)) (Iic q) q :=
      hLd.hasDerivWithinAt.congr_of_eventuallyEq hev (gpCdf_lin hlo hhi)
    exact (uniqueDiffWithinAt_Iic q).eq_deriv _ hd.hasDerivWithinAt h1

/-! ### The program of Exercise 6.9 (ii) -/

/-- `V⁺` in closed form as a function of the war probability `α` and of `s = δ(1 − δ^T)`:
`b/(1 − δ) + (a − b)/(1 − δ + αs)` (collusive reward `a`, punishment reward `b`). -/
noncomputable def gpValue (δ b a α s : ℝ) : ℝ := b / (1 - δ) + (a - b) / (1 - δ + α * s)

/-- `V⁺(q⁺, p⁺, T)`: the collusive value of Exercise 6.9 with collusive output `q⁺`, trigger
price `p⁺`, `T` periods of Cournot punishment at `q^c`. -/
noncomputable def gpV (μ : Measure ℝ) (P : ℝ → ℝ) (c qc δ q pplus : ℝ) (T : ℕ∞) : ℝ :=
  spVplus (spQWar μ P pplus q q) δ (spQSym μ P c q) (spQSym μ P c qc) T

/-- The feasible set of the program in Exercise 6.9 (ii): `qᵢ ↦ Πⁱ(qᵢ, q⁺)` and
`qᵢ ↦ α(qᵢ, q⁺)` are differentiable at `q⁺` and the printed incentive constraint (the
first-order condition of the deviation problem, `exercise_6_9_ii`) holds. -/
def GpFeasible (μ : Measure ℝ) (P : ℝ → ℝ) (c qc δ q pplus : ℝ) (T : ℕ∞) : Prop :=
  ∃ dProf dWar, HasDerivAt (fun x => spQProfit μ P c x q) dProf q ∧
    HasDerivAt (fun x => spQWar μ P pplus x q) dWar q ∧
    dProf = δ * dWar * ((spQSym μ P c q - spQSym μ P c qc) /
      (1 - spQWar μ P pplus q q * (δ * spPow δ T) - (1 - spQWar μ P pplus q q) * δ)) *
        (1 - spPow δ T)

/-- `(q⁺, p⁺, T)` solves the program of Exercise 6.9 (ii): it is feasible and no feasible
`(q', p', T')` gives a higher `V⁺`. -/
def IsGpOptimal (μ : Measure ℝ) (P : ℝ → ℝ) (c qc δ q pplus : ℝ) (T : ℕ∞) : Prop :=
  GpFeasible μ P c qc δ q pplus T ∧
    ∀ q' p' T', GpFeasible μ P c qc δ q' p' T' → gpV μ P c qc δ q' p' T' ≤ gpV μ P c qc δ q pplus T

/-- `V⁺ = gpValue` with `α = α(q⁺, q⁺)` and `s = δ(1 − δ^T)` (`exercise_6_9_i`). -/
theorem gpV_eq (μ : Measure ℝ) (P : ℝ → ℝ) (c qc q pplus : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (T : ℕ∞) :
    gpV μ P c qc δ q pplus T = gpValue δ (spQSym μ P c qc) (spQSym μ P c q)
      (spQWar μ P pplus q q) (δ * (1 - spPow δ T)) := by
  rw [gpV, exercise_6_9_i μ P c pplus q qc hδ0 hδ1 T, gpValue]
  congr 2
  ring

/-- The denominator `1 − δ + αs` lies in `[1 − δ, 1]` for `α ∈ [0, 1]`, `s = δ(1 − δ^T)`. -/
theorem gp_den_bounds {δ α : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (T : ℕ∞) : 1 - δ ≤ 1 - δ + α * (δ * (1 - spPow δ T)) ∧
      1 - δ + α * (δ * (1 - spPow δ T)) ≤ 1 := by
  have h0 := spPow_nonneg hδ0 T
  have h1 := spPow_le_one hδ0 hδ1.le T
  have hs0 : 0 ≤ δ * (1 - spPow δ T) := mul_nonneg hδ0 (by linarith)
  have hs1 : δ * (1 - spPow δ T) ≤ δ := by nlinarith
  constructor <;> nlinarith [mul_nonneg hα0 hs0, mul_le_mul_of_nonneg_right hα1 hs0]

/-- The first-order effect of `q⁺` on `V⁺` along a feasible locus `q ↦ (q, α = A(q))`: at a
maximiser `q^m` of `Π` (`Π'(q^m) = 0`), only the change in the war probability counts,
`dV⁺/dq = −(Π(q^m) − Π(q^c)) A'(q^m) s/(1 − δ + A(q^m)s)²`. -/
theorem gp_value_hasDerivAt {Pi A : ℝ → ℝ} {qm b δ s dA : ℝ} (hPi : HasDerivAt Pi 0 qm)
    (hA : HasDerivAt A dA qm) (hD : 1 - δ + A qm * s ≠ 0) :
    HasDerivAt (fun q => gpValue δ b (Pi q) (A q) s)
      (-((Pi qm - b) * (dA * s)) / (1 - δ + A qm * s) ^ 2) qm := by
  have h := ((hPi.sub_const b).div ((hA.mul_const s).const_add (1 - δ)) hD).const_add
    (b / (1 - δ))
  unfold gpValue
  convert h using 1
  field_simp
  ring

/-- **Exercise 6.9 (iii), the book's first- vs second-order argument, made precise.** Along a
feasible locus `q ↦ (q, A(q))` through `q^m` on which the war probability falls to first order
(`A'(q^m) < 0`), with `Π(q^m) > Π(q^c)` and `s = δ(1 − δ^T) > 0`, outputs slightly ABOVE
`q^m` give a strictly higher `V⁺`: the loss in `Π` is of second order, the gain from fewer
wars of first order. -/
theorem exercise_6_9_iii_local_right {Pi A : ℝ → ℝ} {qm b δ s dA : ℝ}
    (hPi : HasDerivAt Pi 0 qm) (hA : HasDerivAt A dA qm) (hdA : dA < 0) (hs : 0 < s)
    (hgain : b < Pi qm) (hD : 0 < 1 - δ + A qm * s) :
    ∀ᶠ q in 𝓝[>] qm, gpValue δ b (Pi qm) (A qm) s < gpValue δ b (Pi q) (A q) s := by
  have hd := gp_value_hasDerivAt (b := b) hPi hA hD.ne'
  have hpos : 0 < -((Pi qm - b) * (dA * s)) / (1 - δ + A qm * s) ^ 2 := by
    apply div_pos _ (by positivity)
    have : dA * s < 0 := mul_neg_of_neg_of_pos hdA hs
    nlinarith
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have ht' := nhdsWithin_mono qm (fun x (hx : x ∈ Ioi qm) => ne_of_gt hx) ht
  filter_upwards [ht', self_mem_nhdsWithin] with q hq hq'
  rw [slope_def_field] at hq
  have hq'' : 0 < q - qm := sub_pos.2 hq'
  have := (div_pos_iff_of_pos_right hq'').1 hq
  linarith

/-- The mirror image of `exercise_6_9_iii_local_right`: if the war probability RISES along the
feasible locus (`A'(q^m) > 0`), outputs slightly BELOW `q^m` give a strictly higher `V⁺`. So
`q^m` is never optimal when the locus is transversal, and the side of `q^m` on which the
optimum lies is the side on which the required war probability falls. -/
theorem exercise_6_9_iii_local_left {Pi A : ℝ → ℝ} {qm b δ s dA : ℝ}
    (hPi : HasDerivAt Pi 0 qm) (hA : HasDerivAt A dA qm) (hdA : 0 < dA) (hs : 0 < s)
    (hgain : b < Pi qm) (hD : 0 < 1 - δ + A qm * s) :
    ∀ᶠ q in 𝓝[<] qm, gpValue δ b (Pi qm) (A qm) s < gpValue δ b (Pi q) (A q) s := by
  have hd := gp_value_hasDerivAt (b := b) hPi hA hD.ne'
  have hneg : -((Pi qm - b) * (dA * s)) / (1 - δ + A qm * s) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    have : 0 < dA * s := mul_pos hdA hs
    nlinarith
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hneg)
  have ht' := nhdsWithin_mono qm (fun x (hx : x ∈ Iio qm) => ne_of_lt hx) ht
  filter_upwards [ht', self_mem_nhdsWithin] with q hq hq'
  rw [slope_def_field] at hq
  have hq'' : q - qm < 0 := sub_neg.2 hq'
  have := (div_neg_iff.1 hq)
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264), correct version.** Let `q^m` be the
unique maximiser of `Π`, differentiable there, with `Π(q^m) > Π(q^c)` and a positive
temptation `∂Πⁱ/∂qᵢ(q^m, q^m) > 0` (`exercise_6_9_iii_temptation`). Assume the two properties
the book's intuition uses:
(H1) below `q^m` the required punishment is larger: every feasible `(q, p, T)` with `q < q^m`
can be matched by a feasible `(q^m, p', T)` with no higher war probability;
(H2) at `q^m` the required punishment falls with output: through every feasible `(q^m, p, T)`
runs a feasible locus `q ↦ (q, p'(q), T)`, `q > q^m`, whose war probability `A(q)` has
`A'(q^m) < 0`.
Then every solution `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii) has `q⁺ > q^m`. Neither
(H1) nor (H2) holds in general: see `exercise_6_9_iii_counterexample`. -/
theorem exercise_6_9_iii_gt {μ : Measure ℝ} {P : ℝ → ℝ} {c qc qm δ dm : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hm : ∀ q, q ≠ qm → spQSym μ P c q < spQSym μ P c qm)
    (hPi : HasDerivAt (fun q => spQSym μ P c q) 0 qm)
    (hcm : spQSym μ P c qc < spQSym μ P c qm)
    (hdm : HasDerivAt (fun x => spQProfit μ P c x qm) dm qm) (hdm0 : 0 < dm)
    (H1 : ∀ q p T, q < qm → GpFeasible μ P c qc δ q p T →
      ∃ p', GpFeasible μ P c qc δ qm p' T ∧ spQWar μ P p' qm qm ≤ spQWar μ P p q q)
    (H2 : ∀ p T, GpFeasible μ P c qc δ qm p T → ∃ A : ℝ → ℝ, ∃ dA, HasDerivAt A dA qm ∧
      dA < 0 ∧ A qm = spQWar μ P p qm qm ∧
      ∀ᶠ q in 𝓝[>] qm, ∃ p', GpFeasible μ P c qc δ q p' T ∧ spQWar μ P p' q q = A q)
    {q pplus : ℝ} {T : ℕ∞} (hopt : IsGpOptimal μ P c qc δ q pplus T) : qm < q := by
  obtain ⟨hfeas, hbest⟩ := hopt
  rcases lt_trichotomy q qm with hlt | heq | hgt
  · exfalso
    obtain ⟨p', hf', hα'⟩ := H1 q pplus T hlt hfeas
    have hle := hbest qm p' T hf'
    rw [gpV_eq μ P c qc qm p' hδ0 hδ1 T, gpV_eq μ P c qc q pplus hδ0 hδ1 T] at hle
    have hPq := hm q hlt.ne
    have hα0 := ProbabilityTheory.cdf_nonneg μ (p' / P (qm + qm))
    have hα1 := ProbabilityTheory.cdf_le_one μ (pplus / P (q + q))
    have hα0' := ProbabilityTheory.cdf_nonneg μ (pplus / P (q + q))
    have hα1' := ProbabilityTheory.cdf_le_one μ (p' / P (qm + qm))
    unfold spQWar at hα'
    obtain ⟨hD1, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1' T
    obtain ⟨hD2, -⟩ := gp_den_bounds hδ0 hδ1 hα0' hα1 T
    have hs0 : 0 ≤ δ * (1 - spPow δ T) :=
      mul_nonneg hδ0 (by linarith [spPow_le_one hδ0 hδ1.le T])
    unfold gpValue spQWar at hle
    set D1 := 1 - δ + ProbabilityTheory.cdf μ (p' / P (qm + qm)) * (δ * (1 - spPow δ T))
    set D2 := 1 - δ + ProbabilityTheory.cdf μ (pplus / P (q + q)) * (δ * (1 - spPow δ T))
    have hD12 : D1 ≤ D2 := by
      simp only [D1, D2]; nlinarith [mul_le_mul_of_nonneg_right hα' hs0]
    have hpos1 : 0 < D1 := by linarith
    have hpos2 : 0 < D2 := by linarith
    have key : (spQSym μ P c q - spQSym μ P c qc) / D2 <
        (spQSym μ P c qm - spQSym μ P c qc) / D1 := by
      calc (spQSym μ P c q - spQSym μ P c qc) / D2
          < (spQSym μ P c qm - spQSym μ P c qc) / D2 :=
            div_lt_div_of_pos_right (by linarith) hpos2
        _ ≤ (spQSym μ P c qm - spQSym μ P c qc) / D1 :=
            div_le_div_of_nonneg_left (by linarith) hpos1 hD12
    linarith
  · exfalso
    subst heq
    obtain ⟨dProf, dWar, hP', hW', hfoc⟩ := hfeas
    have hdp : dProf = dm := hP'.unique hdm
    -- the punishment must bite: `s = δ(1 − δ^T) > 0`
    have hs : 0 < δ * (1 - spPow δ T) := by
      have h1 := spPow_le_one hδ0 hδ1.le T
      rcases (mul_nonneg hδ0 (sub_nonneg.2 h1)).lt_or_eq with h | h
      · exact h
      · exfalso
        have : dProf = 0 := by
          rw [hfoc]
          have : δ * dWar * ((spQSym μ P c q - spQSym μ P c qc) / (1 - spQWar μ P pplus q q *
              (δ * spPow δ T) - (1 - spQWar μ P pplus q q) * δ)) * (1 - spPow δ T) =
              (δ * (1 - spPow δ T)) * (dWar * ((spQSym μ P c q - spQSym μ P c qc) /
              (1 - spQWar μ P pplus q q * (δ * spPow δ T) -
                (1 - spQWar μ P pplus q q) * δ))) := by ring
          rw [this, ← h, zero_mul]
        linarith
    obtain ⟨A, dA, hA, hdA, hA0, hloc⟩ := H2 pplus T ⟨dProf, dWar, hP', hW', hfoc⟩
    have hα0 := ProbabilityTheory.cdf_nonneg μ (pplus / P (q + q))
    have hα1 := ProbabilityTheory.cdf_le_one μ (pplus / P (q + q))
    obtain ⟨hD, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
    have hD' : 0 < 1 - δ + A q * (δ * (1 - spPow δ T)) := by
      rw [hA0]; unfold spQWar; linarith
    have himp := exercise_6_9_iii_local_right (b := spQSym μ P c qc) hPi hA hdA hs hcm hD'
    obtain ⟨q', ⟨p', hf', hwar⟩, hlt⟩ := (hloc.and himp).exists
    have hle := hbest q' p' T hf'
    rw [gpV_eq μ P c qc q' p' hδ0 hδ1 T, gpV_eq μ P c qc q pplus hδ0 hδ1 T, hwar, ← hA0] at hle
    linarith
  · exact hgt

/-! ### The uniform family: `P(Q) = 1 − Q`, `c = 0`, `θ = 1 + εη`, `η ∼ U[−1, 1]` -/

/-- `Π(q) = (1 − 2q)q` in the uniform family (`q^m = 1/4`, `Π(q^m) = 1/8`; `q^c = 1/3`,
`Π(q^c) = 1/9`). -/
theorem gpUnif_sym {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    spQSym (gpUnif ε) (fun Q => 1 - Q) 0 q = (1 - (q + q)) * q :=
  gpUnif_profit hε q q

/-- `q^c = 1/3` is the symmetric Cournot output of the uniform family. -/
theorem gpUnif_cournot {ε : ℝ} (hε : 0 < ε) :
    IsSpCournot (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) := by
  intro q
  rw [gpUnif_profit hε, gpUnif_profit hε]
  nlinarith [sq_nonneg (q - 1 / 3)]

/-- The own marginal profit `∂Πⁱ/∂qᵢ(q, q) = 1 − 3q` in the uniform family. -/
theorem gpUnif_dprof {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    HasDerivAt (fun x => spQProfit (gpUnif ε) (fun Q => 1 - Q) 0 x q) (1 - 3 * q) q := by
  have h : (fun x => spQProfit (gpUnif ε) (fun Q => 1 - Q) 0 x q) =
      fun x => (1 - (x + q)) * x := funext fun x => gpUnif_profit hε x q
  rw [h]
  have h1 : HasDerivAt (fun x : ℝ => 1 - (x + q)) (-1) q := by
    simpa using ((hasDerivAt_id q).add_const q).const_sub 1
  convert h1.mul (hasDerivAt_id' q) using 1
  ring

/-- `δ^T ≤ δ` for a punishment of positive length `T ≠ 0`. -/
theorem gp_spPow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {T : ℕ∞} (hT : T ≠ 0) :
    spPow δ T ≤ δ := by
  induction T using ENat.recTopCoe with
  | top => simpa using hδ0
  | coe n =>
    have hn : n ≠ 0 := by exact_mod_cast hT
    simpa using pow_le_of_le_one hδ0 hδ1 hn

/-- **The program of Exercise 6.9 (ii) in the uniform family: bounds.** For `0 < ε < 1`,
`0 < δ < 1`, every feasible `(q⁺, p⁺, T)` that beats the Cournot value `Π(q^c)/(1 − δ)`
has `1/6 < q⁺ ≤ 1/6 + 2ε/(δ(1 − δ)(1 − ε))` and
`V⁺ ≤ Π(q^c)/(1 − δ) + 2ε/(3δ(1 − δ)(1 − ε))`. The density `1/(2ε)` makes the marginal war
probability of order `1/ε` wherever the trigger lies in the support, so the first-order
condition can only hold with a stake `Π(q⁺) − Π(q^c)` of order `ε`. -/
theorem gp_unif_bound {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hf : GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T)
    (hV : 1 / 9 / (1 - δ) < gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) :
    1 / 6 < q ∧ q ≤ 1 / 6 + 2 * ε / (δ * (1 - δ) * (1 - ε)) ∧
      gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤
        1 / 9 / (1 - δ) + 2 * ε / (3 * (δ * (1 - δ) * (1 - ε))) := by
  have hsym := gpUnif_sym hε
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  obtain ⟨dProf, dWar, hP, hW, hfoc⟩ := hf
  have hdp : dProf = 1 - 3 * q := hP.unique (gpUnif_dprof hε q)
  set α := spQWar (gpUnif ε) (fun Q => 1 - Q) pplus q q with hα
  set sp := spPow δ T with hsp
  set s := δ * (1 - sp) with hs
  have hα0 : 0 ≤ α := ProbabilityTheory.cdf_nonneg _ _
  have hα1 : α ≤ 1 := ProbabilityTheory.cdf_le_one _ _
  have hsp0 : 0 ≤ sp := spPow_nonneg hδ0.le T
  have hsp1 : sp ≤ 1 := spPow_le_one hδ0.le hδ1.le T
  obtain ⟨hD0, hD1⟩ := gp_den_bounds hδ0.le hδ1 hα0 hα1 T
  set D := 1 - δ + α * s with hD
  have hDpos : 0 < D := by linarith
  have hDeq : 1 - α * (δ * sp) - (1 - α) * δ = D := by rw [hD, hs]; ring
  rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpValue, h13, hsym] at hV ⊢
  rw [← hD] at hV ⊢
  rw [hdp, hsym, h13, hDeq] at hfoc
  set N := (1 - (q + q)) * q - 1 / 9 with hN
  have hND : 0 < N / D := by linarith
  have hNpos : 0 < N := (div_pos_iff_of_pos_right hDpos).1 hND
  have hprod : 0 < (1 / 3 - q) * (q - 1 / 6) := by rw [hN] at hNpos; nlinarith
  have hq6 : 1 / 6 < q := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  have hq3 : q < 1 / 3 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  -- the multiplied first-order condition `(1 − 3q)D = dWar · s · N`
  have hfoc' : (1 - 3 * q) * D = dWar * s * N := by
    rw [hfoc, hs]; field_simp
  have hW0 : dWar ≠ 0 := by
    intro h0
    rw [h0] at hfoc'
    nlinarith
  obtain ⟨hy0, -, hdW⟩ := gp_unif_dwar hε hε1 (by linarith) hW hW0
  have hden : 0 < 1 - (q + q) := by linarith
  -- `4εα' ≥ 3(1 − ε)`
  have hdWy : dWar * (2 * ε * (1 - (q + q))) = pplus / (1 - (q + q)) := by
    rw [hdW]; field_simp
  have hdWpos : 0 < dWar := by
    rw [hdW]; apply div_pos (by linarith) (by positivity)
  have hX : 3 * (1 - ε) ≤ 4 * ε * dWar := by nlinarith
  have hspos : 0 < s := by
    have : 0 < dWar * s * N := by rw [← hfoc']; nlinarith
    have h1 : 0 < dWar * s := (pos_iff_pos_of_mul_pos this).2 hNpos
    exact (pos_iff_pos_of_mul_pos h1).1 hdWpos
  have hT : T ≠ 0 := by
    intro h0
    have h1 : spPow δ 0 = 1 := by simpa using spPow_natCast δ 0
    rw [hs, hsp, h0, h1] at hspos
    simp at hspos
  have hs1 : δ * (1 - δ) ≤ s := by
    rw [hs]; have := gp_spPow_le hδ0.le hδ1.le hT; nlinarith
  -- cancel `1/3 − q`: `3D = 2 · dWar · s · (q − 1/6)`
  have hkey : 3 * D = 2 * dWar * s * (q - 1 / 6) := by
    have h1 : (1 / 3 - q) * (3 * D) = (1 / 3 - q) * (2 * dWar * s * (q - 1 / 6)) := by
      rw [hN] at hfoc'; linear_combination hfoc'
    exact mul_left_cancel₀ (by linarith) h1
  have hδ1' : 0 < 1 - δ := by linarith
  have hε1' : 0 < 1 - ε := by linarith
  have hB : 0 < δ * (1 - δ) * (1 - ε) := by positivity
  have hXs : 3 * (1 - ε) * (δ * (1 - δ)) ≤ 4 * ε * dWar * s :=
    mul_le_mul hX hs1 (by positivity) (by positivity)
  have hu : 0 < q - 1 / 6 := by linarith
  -- the core inequality `(q − 1/6)δ(1 − δ)(1 − ε) ≤ 2εD`
  have hcore : (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) ≤ 2 * ε * D := by
    have h1 := mul_le_mul_of_nonneg_left hXs hu.le
    have h2 : (q - 1 / 6) * (4 * ε * dWar * s) = 6 * ε * D := by
      linear_combination (-2 * ε) * hkey
    linarith
  refine ⟨hq6, ?_, ?_⟩
  · have h2 : (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) ≤ 2 * ε := by
      have := mul_le_mul_of_nonneg_left hD1 (by linarith : (0 : ℝ) ≤ 2 * ε)
      linarith
    have : q - 1 / 6 ≤ 2 * ε / (δ * (1 - δ) * (1 - ε)) := by
      rw [le_div_iff₀ hB]; exact h2
    linarith
  · have hNeq : N = 2 * (1 / 3 - q) * (q - 1 / 6) := by rw [hN]; ring
    have h3 : N / D ≤ 2 * ε / (3 * (δ * (1 - δ) * (1 - ε))) := by
      rw [div_le_div_iff₀ hDpos (by positivity), hNeq]
      have h4 : 2 * (1 / 3 - q) * (q - 1 / 6) * (3 * (δ * (1 - δ) * (1 - ε))) ≤
          (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) := by
        have h5 : 0 ≤ (q - 1 / 6) * (δ * (1 - δ) * (1 - ε)) := by positivity
        have h6 : 6 * (1 / 3 - q) ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_right h6 h5
        linarith
      linarith
    linarith

/-- The collusive output of an explicit feasible point of the uniform program:
`q₀ = 1/6 + 2εk/(δ + 6εk)`, `k = 1 − δ/2` (trigger at the median, `α = 1/2`, `T = ∞`). -/
noncomputable def gpWitness (ε δ : ℝ) : ℝ :=
  1 / 6 + 2 * ε * (1 - δ / 2) / (δ + 6 * ε * (1 - δ / 2))

/-- **A feasible point beating Cournot.** For `0 < ε < δ/6`, `0 < δ < 1`, the output
`q₀ = gpWitness ε δ` with trigger `p⁺ = P(2q₀)` (war iff `θ ≤ 1`, probability `1/2`) and
`T = ∞` satisfies the incentive constraint of Exercise 6.9 (ii) and gives
`V⁺ > Π(q^c)/(1 − δ)`; `1/6 < q₀ < 1/3`. -/
theorem gp_unif_witness {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεδ : ε < δ / 6) :
    GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
        (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ∧
      1 / 9 / (1 - δ) < gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
        (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ∧
      1 / 6 < gpWitness ε δ ∧ gpWitness ε δ < 1 / 3 := by
  set k := 1 - δ / 2 with hk
  have hk0 : 0 < k := by linarith
  have hk1 : k ≤ 1 := by linarith
  set v := 2 * ε * k / (δ + 6 * ε * k) with hvdef
  have hpos : 0 < δ + 6 * ε * k := by positivity
  have hv : v * (δ + 6 * ε * k) = 2 * ε * k := by rw [hvdef]; field_simp
  have hv0 : 0 < v := by positivity
  have hv6 : v < 1 / 6 := by
    rw [hvdef, div_lt_iff₀ hpos]; nlinarith
  have hq : gpWitness ε δ = 1 / 6 + v := rfl
  set q := gpWitness ε δ
  clear_value q v
  set den := 1 - (q + q) with hden
  have hden0 : 0 < den := by rw [hden, hq]; linarith
  have hsym := gpUnif_sym hε
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  have hr1 : den / (1 - (q + q)) = 1 := by rw [← hden]; exact div_self hden0.ne'
  have hα : spQWar (gpUnif ε) (fun Q => 1 - Q) den q q = 1 / 2 := by
    rw [gpUnif_war hε, hr1, gpCdf_lin (by linarith) (by linarith)]
    field_simp; ring
  -- the war probability is affine in the trigger ratio near `q`
  have hrd := gp_ratio_deriv den q (by linarith)
  have hW : HasDerivAt (fun x => spQWar (gpUnif ε) (fun Q => 1 - Q) den x q)
      (den / (1 - (q + q)) ^ 2 / (2 * ε)) q := by
    have hL := (hrd.sub_const (1 - ε)).div_const (2 * ε)
    apply hL.congr_of_eventuallyEq
    have hc := hrd.continuousAt
    rw [ContinuousAt, hr1] at hc
    filter_upwards [hc.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ))),
      hc.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with x h1 h2
    rw [gpUnif_war hε, gpCdf_lin h1.le h2.le]
  refine ⟨⟨1 - 3 * q, _, gpUnif_dprof hε q, hW, ?_⟩, ?_, by linarith, by linarith⟩
  · rw [h13, hsym, hα, spPow_top, ← hden]
    have hden' : den = 2 / 3 - 2 * v := by rw [hden, hq]; ring
    rw [hden', hq]
    have h1 : (2 / 3 - 2 * v) ≠ 0 := by linarith
    have h2 : (1 - 1 / 2 * (δ * 0) - (1 - 1 / 2) * δ) = k := by rw [hk]; ring
    rw [h2]
    have h3 : 1 - v * 3 ≠ 0 := by linarith
    field_simp
    ring_nf
    field_simp
    linear_combination (-54 * (1 - 6 * v)) * hv
  · rw [gpV_eq _ _ _ _ _ _ hδ0.le hδ1, gpValue, h13, hsym, hα, spPow_top]
    have hD : 1 - δ + 1 / 2 * (δ * (1 - 0)) = k := by rw [hk]; ring
    rw [hD]
    have hN : 0 < (1 - (q + q)) * q - 1 / 9 := by rw [hq]; nlinarith
    have := div_pos hN hk0
    linarith

/-- **Exercise 6.9 (iii), "`q⁺ > q^m`" (Tirole, p. 264): counterexample.** In the uniform
family (`P(Q) = 1 − Q`, `c = 0`, `q^m = 1/4`, `q^c = 1/3`) with `0 < ε < min(1, δ/6)` and
`2ε/(δ(1 − δ)(1 − ε)) < 1/12`, every feasible `(q⁺, p⁺, T)` of the program of Exercise 6.9 (ii)
that does at least as well as the explicit feasible point `gp_unif_witness` has `q⁺ < q^m`;
and that point exists, so the claim is not vacuous. In particular every optimum (and every
sufficiently good near-optimum) has `q⁺ < q^m`. -/
theorem exercise_6_9_iii_counterexample {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hεδ : ε < δ / 6) (hsmall : 2 * ε / (δ * (1 - δ) * (1 - ε)) < 1 / 12) :
    (GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
        (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ∧ gpWitness ε δ < 1 / 4) ∧
      ∀ q pplus T, GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T →
        gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (gpWitness ε δ)
            (1 - (gpWitness ε δ + gpWitness ε δ)) ⊤ ≤
          gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T → q < 1 / 4 := by
  obtain ⟨hf0, hV0, -, -⟩ := gp_unif_witness hε hδ0 hδ1 hεδ
  have key : ∀ q pplus T, GpFeasible (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T →
      1 / 9 / (1 - δ) < gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T → q < 1 / 4 :=
    fun q pplus T hf hV => by
      have := (gp_unif_bound hε hε1 hδ0 hδ1 hf hV).2.1
      linarith
  exact ⟨⟨hf0, key _ _ _ hf0 hV0⟩, fun q pplus T hf hle => key q pplus T hf (by linarith)⟩

/-- **Exercise 6.9 (iii), counterexample, optimal form.** Under the hypotheses of
`exercise_6_9_iii_counterexample`, every solution of the program of Exercise 6.9 (ii) has
`q⁺ < q^m = 1/4`. -/
theorem exercise_6_9_iii_counterexample_optimal {ε δ q pplus : ℝ} {T : ℕ∞} (hε : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεδ : ε < δ / 6)
    (hsmall : 2 * ε / (δ * (1 - δ) * (1 - ε)) < 1 / 12)
    (hopt : IsGpOptimal (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T) : q < 1 / 4 := by
  obtain ⟨⟨hf0, -⟩, h⟩ := exercise_6_9_iii_counterexample hε hε1 hδ0 hδ1 hεδ hsmall
  exact h q pplus T hopt.1 (hopt.2 _ _ _ hf0)

/-- **Exercise 6.9 (iii), counterexample, an instance:** `δ = 1/2`, `ε = 1/100` (`θ` uniform on
`[0.99, 1.01]`): every optimum of the program has `q⁺ < q^m = 1/4`, and the feasible point
`gp_unif_witness` (`q₀ ≈ 0.177`) beats Cournot. -/
theorem exercise_6_9_iii_counterexample_instance :
    (GpFeasible (gpUnif (1 / 100)) (fun Q => 1 - Q) 0 (1 / 3) (1 / 2) (gpWitness (1 / 100) (1 / 2))
        (1 - (gpWitness (1 / 100) (1 / 2) + gpWitness (1 / 100) (1 / 2))) ⊤ ∧
      gpWitness (1 / 100) (1 / 2) < 1 / 4) ∧
    ∀ q pplus T, IsGpOptimal (gpUnif (1 / 100)) (fun Q => 1 - Q) 0 (1 / 3) (1 / 2) q pplus T →
      q < 1 / 4 := by
  have h := exercise_6_9_iii_counterexample (ε := 1 / 100) (δ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, fun q pplus T hopt => exercise_6_9_iii_counterexample_optimal (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hopt⟩

/-- **Exercise 6.9 (iii), "`q⁺ → q^m` as the noise vanishes" (Tirole, p. 264): false in the
uniform family.** Let `ε → 0` along any filter, and let `(q⁺, p⁺, T)` be feasible for the
program of Exercise 6.9 (ii) at noise `ε` and beat the Cournot value (as every optimum and
every sufficiently good near-optimum does, `exercise_6_9_iii_limit_optimal`). Then
`q⁺ → 1/6` (not `q^m = 1/4`) and `V⁺ → Π(q^c)/(1 − δ)`: the first-order program's collusion
collapses to the Cournot payoff. -/
theorem exercise_6_9_iii_limit {ι : Type*} {l : Filter ι} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i) (hlim : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ i in l, GpFeasible (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) ∧
      1 / 9 / (1 - δ) < gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) :
    Tendsto q l (𝓝 (1 / 6)) ∧
      Tendsto (fun i => gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 9 / (1 - δ))) := by
  have hε1 : ∀ᶠ i in l, ε i < 1 := hlim.eventually (gt_mem_nhds one_pos)
  have hb : ∀ i, 0 < ε i → ε i < 1 →
      (GpFeasible (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) ∧
        1 / 9 / (1 - δ) < gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) →
      1 / 6 < q i ∧ q i ≤ 1 / 6 + 2 * ε i / (δ * (1 - δ) * (1 - ε i)) ∧
        gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) ≤
          1 / 9 / (1 - δ) + 2 * ε i / (3 * (δ * (1 - δ) * (1 - ε i))) :=
    fun i h1 h2 h3 => gp_unif_bound h1 h2 hδ0 hδ1 h3.1 h3.2
  have hden : Tendsto (fun i => δ * (1 - δ) * (1 - ε i)) l (𝓝 (δ * (1 - δ) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim)
  have hne : δ * (1 - δ) * (1 - 0) ≠ 0 := by
    have : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
    simpa using this.ne'
  have hup1 : Tendsto (fun i => 1 / 6 + 2 * ε i / (δ * (1 - δ) * (1 - ε i))) l (𝓝 (1 / 6)) := by
    have := ((hlim.const_mul 2).div hden hne).const_add (1 / 6)
    simpa using this
  have hup2 : Tendsto (fun i => 1 / 9 / (1 - δ) + 2 * ε i / (3 * (δ * (1 - δ) * (1 - ε i)))) l
      (𝓝 (1 / 9 / (1 - δ))) := by
    have hne3 : 3 * (δ * (1 - δ) * (1 - 0)) ≠ 0 := mul_ne_zero (by norm_num) hne
    have := ((hlim.const_mul 2).div (hden.const_mul 3) hne3).const_add (1 / 9 / (1 - δ))
    simpa using this
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup1 ?_ ?_
    · filter_upwards [hε, hε1, h] with i h1 h2 h3
      exact (hb i h1 h2 h3).1.le
    · filter_upwards [hε, hε1, h] with i h1 h2 h3
      exact (hb i h1 h2 h3).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup2 ?_ ?_
    · filter_upwards [h] with i h3
      exact h3.2.le
    · filter_upwards [hε, hε1, h] with i h1 h2 h3
      exact (hb i h1 h2 h3).2.2

/-- **Exercise 6.9 (iii), the vanishing-noise limit of the optimum (uniform family).** If
`(q⁺(ε), p⁺(ε), T(ε))` solves the program of Exercise 6.9 (ii) at noise `ε` and `ε → 0`, then
`q⁺(ε) → 1/6`, so `q⁺(ε)` does NOT converge to `q^m = 1/4`, and `V⁺(ε) → Π(q^c)/(1 − δ)`. -/
theorem exercise_6_9_iii_limit_optimal {ι : Type*} {l : Filter ι} [l.NeBot] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ε q pplus : ι → ℝ) (T : ι → ℕ∞) (hε : ∀ᶠ i in l, 0 < ε i)
    (hlim : Tendsto ε l (𝓝 0))
    (hopt : ∀ᶠ i in l, IsGpOptimal (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i)) :
    Tendsto q l (𝓝 (1 / 6)) ∧ ¬ Tendsto q l (𝓝 (1 / 4)) ∧
      Tendsto (fun i => gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i)) l
        (𝓝 (1 / 9 / (1 - δ))) := by
  have hεδ : ∀ᶠ i in l, ε i < δ / 6 := hlim.eventually (gt_mem_nhds (by linarith))
  have h : ∀ᶠ i in l, GpFeasible (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i)
      (T i) ∧
      1 / 9 / (1 - δ) < gpV (gpUnif (ε i)) (fun Q => 1 - Q) 0 (1 / 3) δ (q i) (pplus i) (T i) := by
    filter_upwards [hε, hεδ, hopt] with i h1 h2 h3
    obtain ⟨hf0, hV0, -, -⟩ := gp_unif_witness h1 hδ0 hδ1 h2
    exact ⟨h3.1, lt_of_lt_of_le hV0 (h3.2 _ _ _ hf0)⟩
  obtain ⟨h1, h2⟩ := exercise_6_9_iii_limit hδ0 hδ1 ε q pplus T hε hlim h
  refine ⟨h1, fun h4 => ?_, h2⟩
  have := tendsto_nhds_unique h1 h4
  norm_num at this

/-- No trigger profile beats monopoly in the uniform family: `V⁺ ≤ Π(q^m)/(1 − δ) = 1/(8(1 − δ))`
for every `(q⁺, p⁺, T)` (feasible or not). -/
theorem gp_unif_vplus_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (q pplus : ℝ)
    (T : ℕ∞) : gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ q pplus T ≤ 1 / 8 / (1 - δ) := by
  have hsym := gpUnif_sym hε
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  rw [gpV_eq _ _ _ _ _ _ hδ0 hδ1, gpValue, h13, hsym]
  have hα0 := ProbabilityTheory.cdf_nonneg (gpUnif ε) (pplus / (1 - (q + q)))
  have hα1 := ProbabilityTheory.cdf_le_one (gpUnif ε) (pplus / (1 - (q + q)))
  obtain ⟨hD0, -⟩ := gp_den_bounds hδ0 hδ1 hα0 hα1 T
  unfold spQWar
  set D := 1 - δ + ProbabilityTheory.cdf (gpUnif ε) (pplus / (1 - (q + q))) *
    (δ * (1 - spPow δ T))
  have hd : 0 < 1 - δ := by linarith
  have hDpos : 0 < D := by linarith
  have hq : (1 - (q + q)) * q ≤ 1 / 8 := by nlinarith [sq_nonneg (q - 1 / 4)]
  have h1 : ((1 - (q + q)) * q - 1 / 9) / D ≤ (1 / 8 - 1 / 9) / (1 - δ) := by
    rcases le_or_gt ((1 - (q + q)) * q - 1 / 9) 0 with h | h
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg h hDpos.le) (by positivity)
    · calc ((1 - (q + q)) * q - 1 / 9) / D ≤ (1 / 8 - 1 / 9) / D :=
            div_le_div_of_nonneg_right (by linarith) hDpos.le
        _ ≤ (1 / 8 - 1 / 9) / (1 - δ) := div_le_div_of_nonneg_left (by norm_num) hd hD0
  have h2 : 1 / 9 / (1 - δ) + (1 / 8 - 1 / 9) / (1 - δ) = 1 / 8 / (1 - δ) := by
    field_simp; ring
  linarith

/-- **Exercise 6.9 (iii), what is true: monopoly output at the edge of the support.** In the
uniform family with `0 < ε ≤ 1/20` and `3/5 ≤ δ < 1`, put the trigger price at the bottom of
the support of the price at `q^m`, `p⁺ = (1 − ε)P(2q^m) = (1 − ε)/2`, and punish forever
(`T = ∞`). Then on the collusive path there is never a war (`α⁺ = 0`), so
`V⁺ = Π(q^m)/(1 − δ) = 1/(8(1 − δ))`, the largest value of any trigger profile
(`gp_unif_vplus_le`), and NO one-shot deviation `qᵢ` in the collusive phase is profitable,
while Cournot `q^c = 1/3` is a stage equilibrium in the punishment phase. So `q⁺ = q^m` exactly
for all small `ε`. This point is not in the program of Exercise 6.9 (ii): `qᵢ ↦ α(qᵢ, q^m)` has
a kink at `q^m` (zero slope to the left, slope of order `1/ε` to the right). -/
theorem exercise_6_9_iii_kink {ε δ : ℝ} (hε : 0 < ε) (hε20 : ε ≤ 1 / 20) (hδ : 3 / 5 ≤ δ)
    (hδ1 : δ < 1) :
    spQWar (gpUnif ε) (fun Q => 1 - Q) ((1 - ε) / 2) (1 / 4) (1 / 4) = 0 ∧
      spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 4) = 1 / 8 ∧
      spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 ∧
      spVplus 0 δ (1 / 8) (1 / 9) ⊤ = 1 / 8 / (1 - δ) ∧
      gpV (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) δ (1 / 4) ((1 - ε) / 2) ⊤ = 1 / 8 / (1 - δ) ∧
      (∀ qi, spQDev (gpUnif ε) (fun Q => 1 - Q) 0 ((1 - ε) / 2) (1 / 4) δ
          (spVplus 0 δ (1 / 8) (1 / 9) ⊤) (spVminus 0 δ (1 / 8) (1 / 9) ⊤) qi ≤
        spQDev (gpUnif ε) (fun Q => 1 - Q) 0 ((1 - ε) / 2) (1 / 4) δ
          (spVplus 0 δ (1 / 8) (1 / 9) ⊤) (spVminus 0 δ (1 / 8) (1 / 9) ⊤) (1 / 4)) ∧
      IsSpCournot (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) := by
  have hsym := gpUnif_sym hε
  have h14 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 4) = 1 / 8 := by rw [hsym]; norm_num
  have h13 : spQSym (gpUnif ε) (fun Q => 1 - Q) 0 (1 / 3) = 1 / 9 := by rw [hsym]; norm_num
  have hα : spQWar (gpUnif ε) (fun Q => 1 - Q) ((1 - ε) / 2) (1 / 4) (1 / 4) = 0 := by
    rw [gpUnif_war hε]
    exact gpCdf_zero (le_of_eq (by ring))
  have hd : 0 < 1 - δ := by linarith
  obtain ⟨hVp, hVd⟩ := sp_vplus_closed (α := 0) (a := 1 / 8) (b := 1 / 9) le_rfl zero_le_one
    (by linarith) hδ1 ⊤
  simp only [spPow_top, mul_zero, sub_zero, one_mul, mul_one] at hVp hVd
  have hVp' : spVplus 0 δ (1 / 8) (1 / 9) ⊤ = 1 / 8 / (1 - δ) := by
    rw [hVp]; field_simp; ring
  refine ⟨hα, h14, h13, hVp', ?_, ?_, gpUnif_cournot hε⟩
  · rw [gpV, hα, h14, h13, hVp']
  intro qi
  set Vp := spVplus 0 δ (1 / 8) (1 / 9) ⊤
  set Vm := spVminus 0 δ (1 / 8) (1 / 9) ⊤
  have hdiff : Vp - Vm = 1 / 72 / (1 - δ) := by rw [hVd]; norm_num
  set w := spQWar (gpUnif ε) (fun Q => 1 - Q) ((1 - ε) / 2) qi (1 / 4) with hw
  have hw0 : 0 ≤ w := ProbabilityTheory.cdf_nonneg _ _
  -- reduce to: current gain `≤ δ w (V⁺ − V⁻)`
  suffices hs : (1 - (qi + 1 / 4)) * qi - 1 / 8 ≤ δ * w * (1 / 72 / (1 - δ)) by
    simp only [spQDev, gpUnif_profit hε, ← hw, hα]
    have : δ * w * (1 / 72 / (1 - δ)) = δ * w * (Vp - Vm) := by rw [hdiff]
    nlinarith
  have hR0 : 0 ≤ δ * w * (1 / 72 / (1 - δ)) := by positivity
  rcases le_or_gt qi (1 / 4) with h1 | h1
  · nlinarith
  rcases le_or_gt (1 / 2) qi with h2 | h2
  · nlinarith
  -- `1/4 < qᵢ < 1/2`: the deviation raises the war probability
  set d := 3 / 4 - qi with hd'
  have hd0 : 1 / 4 < d := by linarith
  have hd1 : d < 1 / 2 := by linarith
  have hy : (1 - ε) / 2 / (1 - (qi + 1 / 4)) = (1 - ε) / (2 * d) := by
    rw [hd']; field_simp; ring
  rw [hw, gpUnif_war hε, hy]
  have hygt : 1 - ε + 2 * (1 - ε) * (qi - 1 / 4) ≤ (1 - ε) / (2 * d) := by
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ (1 - ε) * (qi - 1 / 4) * (1 - 2 * d) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  rcases le_or_gt (1 + ε) ((1 - ε) / (2 * d)) with h3 | h3
  · rw [gpCdf_one hε h3, mul_one]
    have hg : (1 - (qi + 1 / 4)) * qi - 1 / 8 ≤ 1 / 64 := by nlinarith [sq_nonneg (qi - 3 / 8)]
    have : 1 / 64 ≤ δ * (1 / 72 / (1 - δ)) := by
      rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith
    linarith
  · rw [gpCdf_lin (by nlinarith) h3.le]
    have hlow : 2 * (1 - ε) * (qi - 1 / 4) / (2 * ε) ≤
        ((1 - ε) / (2 * d) - (1 - ε)) / (2 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hm : δ * (2 * (1 - ε) * (qi - 1 / 4) / (2 * ε)) * (1 / 72 / (1 - δ)) ≤
        δ * (((1 - ε) / (2 * d) - (1 - ε)) / (2 * ε)) * (1 / 72 / (1 - δ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlow (by linarith)
    have hfin : (1 - (qi + 1 / 4)) * qi - 1 / 8 ≤
        δ * (2 * (1 - ε) * (qi - 1 / 4) / (2 * ε)) * (1 / 72 / (1 - δ)) := by
      have e : δ * (2 * (1 - ε) * (qi - 1 / 4) / (2 * ε)) * (1 / 72 / (1 - δ)) =
          δ * (1 - ε) * (qi - 1 / 4) / (72 * ε * (1 - δ)) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have hq : 0 < qi - 1 / 4 := by linarith
      have k1 : 72 * ε * (1 - δ) * (1 / 2 - qi) ≤ δ * (1 - ε) := by
        have ka : ε * (1 - δ) ≤ 1 / 20 * (2 / 5) :=
          mul_le_mul hε20 (by linarith) hd.le (by norm_num)
        have kb : ε * (1 - δ) * (1 / 2 - qi) ≤ 1 / 20 * (2 / 5) * (1 / 4) :=
          mul_le_mul ka (by linarith) (by linarith) (by norm_num)
        have kc : 3 / 5 * (19 / 20) ≤ δ * (1 - ε) :=
          mul_le_mul hδ (by linarith) (by norm_num) (by linarith)
        linarith
      have : (1 - (qi + 1 / 4)) * qi - 1 / 8 = (qi - 1 / 4) * (1 / 2 - qi) := by ring
      rw [this]
      linarith [mul_le_mul_of_nonneg_left k1 hq.le]
    linarith

end TIO.DynamicPriceCompetition
