/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.DownstreamMoralHazard
import MWGMarketPower.BertrandCosts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intrabrand competition

Tirole, §4.3, pp. 181-185, Exercise 4.6 with its Answer (p. 200), and the verbal §4.4-§4.5
(pp. 185-186).

**Model (§4.3.1, Caillaud-Rey).** The services model of `DownstreamMoralHazard` (`D(p, s)`,
per-unit service cost `Φ(s)`, integrated `(pᵐ, sᵐ)` = `IsMHIntegrated`), with identical consumers
whose net surplus `S(p, s)` has `∂S/∂p = −D` (`ccr_surplus_hasDerivAt_price` for
`S = ∫_p^∞ D`). Retail competition at the wholesale price `p_w` (`IsCompetitiveRetail`) picks
the package maximising `S` subject to zero profit `p = p_w + Φ(s)`.

**Results.**
* `eq_4_4`, `eq_4_5`: the integrated and the competitive first-order conditions for services.
* `claim_4_3_1_a` (differentiation under the integral, dominated hypotheses),
  `claim_4_3_1_a_separable`, `claim_4_3_1_a_instance`: `∂S/∂s = ∫_p^∞ ∂D/∂s`.
* `claim_4_3_1_b`: at the fictitious wholesale price `pᵐ − Φ(sᵐ)` the competitive objective has
  slope "marginal surplus − marginal revenue" at `sᵐ`, so competition moves services up or down;
  `claim_4_3_1_b_tooMany`, `claim_4_3_1_b_tooFew`: explicit instances of each direction.
* `claim_4_3_1_c`: competition maximises welfare given `p_w`;
  `claim_4_3_1_c_integrationWorse`, `claim_4_3_1_c_integrationBetter`: the welfare effect of
  vertical integration is ambiguous (two instances, with the monopolist choosing `p_w`).
* `footnote_4_23`, `footnote_4_23_instance`: the fictitious wholesale price; exclusive
  territories with a franchise fee give `Πᵐ`; eliminating retail competition can raise profit.
* `exercise_4_6_i_fee`, `exercise_4_6_i`, `exercise_4_6_i_instance`: under competition the fee is
  driven to zero, and a franchise fee is sufficient only if linear pricing already is.
* `exercise_4_6_ii`, `exercise_4_6_ii_instance`: RPM at `pᵐ` with `p_w = pᵐ − Φ(sᵐ)` is
  sufficient; `exercise_4_6_ii_quantityFixing`: so is quantity fixing.
* `claim_4_3_2_a`, `claim_4_3_2_a_instance` (§4.3.2): in the polar free-riding model (two
  retailers, `hxProfit`) every Bertrand equilibrium has `p = p_w` and no services.
* `claim_4_3_5_a_bertrand` (MWG Proposition 12.C.1, imported), `claim_4_3_5_a`,
  `claim_4_3_5_a_instance` (§4.3.5): dealers buying at `c` price at `c`; RPM above `c` gives the
  cartel a profit and strictly lowers total surplus.

**Departures.** "Too few or too many services" is made precise as the direction in which
consumers' preferred zero-profit package moves away from `sᵐ` at the fictitious wholesale
price; the welfare ambiguity compares the integrated outcome with the linear-pricing equilibrium
in which the monopolist chooses `p_w` against every competitive outcome. Under a franchise fee
competition yields zero operating profit, so retailers accept only `A ≤ 0`. Under RPM the
retailers compete in services subject to not losing money; uniqueness of `sᵐ` needs that
`Φ(s) ≤ Φ(sᵐ)` only for `s ≤ sᵐ` and `S(pᵐ, ·)` lower to the left. The free-riding model has two
retailers, visitors and buyers shared equally at ties, `Φ` charged per visiting consumer, and
demand positive and continuous in the price. §4.3.2's Mathewson-Winter claim (`p_w < c`) is
cited only; §4.3.3, §4.3.4, §4.4 and §4.5 are verbal.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### §4.3.1 The Caillaud-Rey model (p. 182) -/

/-- Retail competition at the wholesale price `p_w` (Tirole, §4.3.1, p. 182): retailers offer
consumers their most preferred package subject to not losing money, i.e. `(p, s)` maximises the
net surplus `S(p, s)` subject to the zero-profit condition `p = p_w + Φ(s)`. -/
def IsCompetitiveRetail (S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p s : ℝ) : Prop :=
  p = pw + Φ s ∧ ∀ s', S (pw + Φ s') s' ≤ S p s

/-- The net consumer surplus `S(p, s) = ∫_p^∞ D(u, s) du` has `∂S/∂p = −D(p, s)` (Tirole, p. 182):
for continuous `D(·, s)` integrable on `(a, ∞)`, at every `p > a`. -/
theorem ccr_surplus_hasDerivAt_price {f : ℝ → ℝ} {a p : ℝ} (hap : a < p) (hf : Continuous f)
    (hint : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    HasDerivAt (fun q => ∫ u in Set.Ioi q, f u) (-f p) p := by
  have h1 : HasDerivAt (fun q => (∫ u in Set.Ioi a, f u) - ∫ u in a..q, f u) (0 - f p) p :=
    (hasDerivAt_const p _).sub (hf.integral_hasStrictDerivAt a p).hasDerivAt
  rw [zero_sub] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hap] with q hq
  have := intervalIntegral.integral_Ioi_sub_Ioi hint (le_of_lt hq)
  linarith

/-- **Equation (4.4)** (Tirole, §4.3.1, p. 182). The first-order condition for services of the
vertically integrated structure: at an integrated `(pᵐ, sᵐ)` with `D(pᵐ, ·)` and `Φ`
differentiable at `sᵐ`, `[pᵐ − c − Φ(sᵐ)] ∂D/∂s = Φ'(sᵐ) D`. -/
theorem eq_4_4 {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm Ds Φ' : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hD : HasDerivAt (D pm) Ds sm) (hΦ : HasDerivAt Φ Φ' sm) :
    (pm - c - Φ sm) * Ds = Φ' * D pm sm := by
  have hd : HasDerivAt (mhAggregateProfit c D Φ pm)
      ((0 - Φ') * D pm sm + (pm - c - Φ sm) * Ds) sm :=
    ((hasDerivAt_const sm (pm - c)).sub hΦ).mul hD
  have h0 := (show IsLocalMax (mhAggregateProfit c D Φ pm) sm from
    Filter.Eventually.of_forall fun s => hm.2 pm s hm.1).hasDerivAt_eq_zero hd
  linear_combination h0

/-- The derivative of the competitive objective `s ↦ S(p_w + Φ(s), s)` at `s` with
`p = p_w + Φ(s)`: `∂S/∂s + Φ'(s) ∂S/∂p = ∂S/∂s − Φ'(s) D`, for `S` differentiable at `(p, s)`
with partial derivatives `−D(p, s)` and `S_s`. -/
theorem ccr_competitive_hasDerivAt {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pw p s Ss Φ' : ℝ}
    (hp : p = pw + Φ s) (hS : DifferentiableAt ℝ (fun x : ℝ × ℝ => S x.1 x.2) (p, s))
    (hSp : HasDerivAt (fun q => S q s) (-D p s) p) (hSs : HasDerivAt (S p) Ss s)
    (hΦ : HasDerivAt Φ Φ' s) :
    HasDerivAt (fun t => S (pw + Φ t) t) (Ss - Φ' * D p s) s := by
  set L := fderiv ℝ (fun x : ℝ × ℝ => S x.1 x.2) (p, s)
  have hF := hS.hasFDerivAt
  have h1 : HasDerivAt (fun q => S q s) (L (1, 0)) p :=
    hF.comp_hasDerivAt (f := fun q : ℝ => (q, s)) p
      ((hasDerivAt_id' p).prodMk (hasDerivAt_const p s))
  have h2 : HasDerivAt (S p) (L (0, 1)) s :=
    hF.comp_hasDerivAt (f := fun t : ℝ => (p, t)) s
      ((hasDerivAt_const s p).prodMk (hasDerivAt_id' s))
  have e1 := h1.unique hSp
  have e2 := h2.unique hSs
  have hpath : HasDerivAt (fun t => (pw + Φ t, t)) (Φ', (1 : ℝ)) s :=
    ((hasDerivAt_const s pw).add hΦ |>.congr_deriv (zero_add Φ')).prodMk (hasDerivAt_id' s)
  have hF' : HasFDerivAt (fun x : ℝ × ℝ => S x.1 x.2) L (pw + Φ s, s) := by
    rw [← hp]; exact hF
  have h3 := hF'.comp_hasDerivAt (f := fun t => (pw + Φ t, t)) s hpath
  have hL : L (Φ', 1) = Φ' * L (1, 0) + L (0, 1) := by
    have : ((Φ', 1) : ℝ × ℝ) = Φ' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  rw [hL, e1, e2] at h3
  rw [show Ss - Φ' * D p s = Φ' * -D p s + Ss by ring]
  exact h3

/-- **Equation (4.5)** (Tirole, §4.3.1, p. 182). The first-order condition for services under
retail competition: at a competitive `(p, s)` (maximising `S(p_w + Φ(s), s)`), with `S`
differentiable, `∂S/∂p = −D` and `Φ` differentiable, `∂S/∂s = Φ'(s) D`. -/
theorem eq_4_5 {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pw p s Ss Φ' : ℝ}
    (hc : IsCompetitiveRetail S Φ pw p s)
    (hS : DifferentiableAt ℝ (fun x : ℝ × ℝ => S x.1 x.2) (p, s))
    (hSp : HasDerivAt (fun q => S q s) (-D p s) p) (hSs : HasDerivAt (S p) Ss s)
    (hΦ : HasDerivAt Φ Φ' s) : Ss = Φ' * D p s := by
  have hd := ccr_competitive_hasDerivAt hc.1 hS hSp hSs hΦ
  have hmax : IsLocalMax (fun t => S (pw + Φ t) t) s := by
    refine Filter.Eventually.of_forall fun t => ?_
    change S (pw + Φ t) t ≤ S (pw + Φ s) s
    rw [← hc.1]
    exact hc.2 t
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **Claim** (Tirole, §4.3.1, p. 182). The marginal surplus embodies the increase in demand for
all inframarginal units: `∂S/∂s = ∫_p^∞ ∂D/∂s(u, s) du`, for `S(p, s) = ∫_p^∞ D(u, s) du`.
Differentiation under the integral sign, with explicit hypotheses: `D(·, s)` measurable for `s`
near `s₀` and integrable on `(p, ∞)` at `s₀`, and `∂D/∂s` existing on a neighbourhood `U` of `s₀`
with an integrable dominating bound. -/
theorem claim_4_3_1_a {D Ds : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {p s₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 s₀)
    (hmeas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable (fun u => D u s)
      (MeasureTheory.volume.restrict (Set.Ioi p)))
    (hint : MeasureTheory.IntegrableOn (fun u => D u s₀) (Set.Ioi p))
    (hDsmeas : MeasureTheory.AEStronglyMeasurable (fun u => Ds u s₀)
      (MeasureTheory.volume.restrict (Set.Ioi p)))
    (hbound : ∀ u ∈ Set.Ioi p, ∀ s ∈ U, |Ds u s| ≤ bound u)
    (hbint : MeasureTheory.IntegrableOn bound (Set.Ioi p))
    (hdiff : ∀ u ∈ Set.Ioi p, ∀ s ∈ U, HasDerivAt (fun s => D u s) (Ds u s) s) :
    HasDerivAt (fun s => ∫ u in Set.Ioi p, D u s) (∫ u in Set.Ioi p, Ds u s₀) s₀ := by
  have hb : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi p)), ∀ s ∈ U, ‖Ds u s‖ ≤ bound u :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun u hu s hs => by
        rw [Real.norm_eq_abs]; exact hbound u hu s hs)
  have hd : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi p)), ∀ s ∈ U,
      HasDerivAt (fun s => D u s) (Ds u s) s :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hdiff)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s u => D u s)
    (F' := fun s u => Ds u s) hU hmeas hint hDsmeas hb hbint hd).2

/-- **Claim** (Tirole, §4.3.1, p. 182), the separable class `D(u, s) = g(s)h(u)`: then
`∂S/∂s = ∫_p^∞ g'(s)h(u) du` with no integrability hypothesis. -/
theorem claim_4_3_1_a_separable {g h : ℝ → ℝ} {p s g' : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => ∫ u in Set.Ioi p, g s * h u) (∫ u in Set.Ioi p, g' * h u) s := by
  simp only [MeasureTheory.integral_const_mul]
  exact hg.mul_const _

/-- **Claim** (Tirole, §4.3.1, p. 182), instance of the hypotheses of `claim_4_3_1_a`:
`D(u, s) = s e^{−u}`, `∂D/∂s = e^{−u}` with bound `e^{−u}`, so `∂S/∂s = e^{−p}`; also
`S(p, s) = s e^{−p}` and `∂S/∂p = −D(p, s)`. -/
theorem claim_4_3_1_a_instance (p s₀ : ℝ) :
    HasDerivAt (fun s => ∫ u in Set.Ioi p, s * Real.exp (-u))
      (∫ u in Set.Ioi p, Real.exp (-u)) s₀ ∧
    (∫ u in Set.Ioi p, Real.exp (-u)) = Real.exp (-p) ∧
    (∀ s q, ∫ u in Set.Ioi q, s * Real.exp (-u) = s * Real.exp (-q)) ∧
    HasDerivAt (fun q => ∫ u in Set.Ioi q, s₀ * Real.exp (-u)) (-(s₀ * Real.exp (-p))) p := by
  have hcont : Continuous fun u : ℝ => Real.exp (-u) := by fun_prop
  refine ⟨claim_4_3_1_a (D := fun u s => s * Real.exp (-u)) (Ds := fun u _ => Real.exp (-u))
    (U := Set.univ) (bound := fun u => Real.exp (-u)) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (continuous_const.mul hcont).aestronglyMeasurable)
    ((integrableOn_exp_neg_Ioi p).const_mul s₀) hcont.aestronglyMeasurable
    (fun u _ s _ => by rw [abs_of_pos (Real.exp_pos _)])
    (integrableOn_exp_neg_Ioi p) (fun u _ s _ => by
      simpa using (hasDerivAt_id s).mul_const (Real.exp (-u))), integral_exp_neg_Ioi p,
    fun s q => ?_, ?_⟩
  · rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi]
  · exact ccr_surplus_hasDerivAt_price (a := p - 1) (by linarith)
      (continuous_const.mul hcont) ((integrableOn_exp_neg_Ioi (p - 1)).const_mul s₀)

/-! ### Too few or too many services (p. 182) -/

/-- `t − A eᵗ ≤ −log A − 1` for `A > 0` (maximum at `t = −log A`). -/
theorem ccr_exp_tangent {A : ℝ} (hA : 0 < A) (t : ℝ) : t - A * Real.exp t ≤ -Real.log A - 1 := by
  have h1 := Real.add_one_le_exp (t + Real.log A)
  rw [Real.exp_add, Real.exp_log hA] at h1
  linarith [mul_comm A (Real.exp t)]

/-- The maximum in `ccr_exp_tangent` is attained only at `t = −log A`. -/
theorem ccr_exp_tangent_eq {A : ℝ} (hA : 0 < A) {t : ℝ}
    (h : -Real.log A - 1 ≤ t - A * Real.exp t) : t = -Real.log A := by
  by_contra hne
  have h1 := Real.add_one_lt_exp (show t + Real.log A ≠ 0 from fun h' => hne (by linarith))
  rw [Real.exp_add, Real.exp_log hA] at h1
  linarith [mul_comm A (Real.exp t)]

/-- A positive derivative at `x` gives a point to the right with a strictly higher value. -/
theorem ccr_exists_gt_of_deriv_pos {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x)
    (h : 0 < f') : ∃ y, x < y ∧ f x < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y :=
    h1.filter_mono (nhdsWithin_mono x fun y (hy : x < y) => ne_of_gt hy)
  obtain ⟨y, hy, hxy⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨y, hxy, ?_⟩
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hxy)] at hy
  linarith

/-- A negative derivative at `x` gives a point to the left with a strictly higher value. -/
theorem ccr_exists_lt_of_deriv_neg {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x)
    (h : f' < 0) : ∃ y, y < x ∧ f x < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 :=
    h1.filter_mono (nhdsWithin_mono x fun y (hy : y < x) => ne_of_lt hy)
  obtain ⟨y, hy, hxy⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨y, hxy, ?_⟩
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hxy)] at hy
  linarith

/-- **Claim** (Tirole, §4.3.1, p. 182). Comparing (4.4) and (4.5): at the integrated `(pᵐ, sᵐ)`
and the fictitious wholesale price `p_w = pᵐ − Φ(sᵐ)` (fn 23), the derivative of the competitive
objective `s ↦ S(p_w + Φ(s), s)` at `sᵐ` is the marginal surplus minus the marginal revenue,
`∂S/∂s − [pᵐ − c − Φ(sᵐ)]∂D/∂s`. If the marginal surplus is larger, consumers strictly prefer a
zero-profit package with MORE services than `sᵐ` (competition provides too many services); if
smaller, one with FEWER services (too few); in either case `(pᵐ, sᵐ)` is not a competitive
outcome. -/
theorem claim_4_3_1_b {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm Ds Ss Φ' : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hD : HasDerivAt (D pm) Ds sm) (hΦ : HasDerivAt Φ Φ' sm)
    (hS : DifferentiableAt ℝ (fun x : ℝ × ℝ => S x.1 x.2) (pm, sm))
    (hSp : HasDerivAt (fun q => S q sm) (-D pm sm) pm) (hSs : HasDerivAt (S pm) Ss sm) :
    HasDerivAt (fun s => S (pm - Φ sm + Φ s) s) (Ss - (pm - c - Φ sm) * Ds) sm ∧
    ((pm - c - Φ sm) * Ds < Ss → ∃ s, sm < s ∧ S pm sm < S (pm - Φ sm + Φ s) s) ∧
    (Ss < (pm - c - Φ sm) * Ds → ∃ s, s < sm ∧ S pm sm < S (pm - Φ sm + Φ s) s) ∧
    (Ss ≠ (pm - c - Φ sm) * Ds → ¬ IsCompetitiveRetail S Φ (pm - Φ sm) pm sm) := by
  have hp : pm = pm - Φ sm + Φ sm := by ring
  have hd := ccr_competitive_hasDerivAt hp hS hSp hSs hΦ
  rw [← eq_4_4 hm hD hΦ] at hd
  have hval : S (pm - Φ sm + Φ sm) sm = S pm sm := by rw [← hp]
  refine ⟨hd, fun h => ?_, fun h => ?_, fun hne hc => hne (?_)⟩
  · obtain ⟨y, hy, hlt⟩ := ccr_exists_gt_of_deriv_pos hd (by linarith)
    exact ⟨y, hy, by rwa [hval] at hlt⟩
  · obtain ⟨y, hy, hlt⟩ := ccr_exists_lt_of_deriv_neg hd (by linarith)
    exact ⟨y, hy, by rwa [hval] at hlt⟩
  · have := eq_4_5 hc hS hSp hSs hΦ
    rw [this, ← eq_4_4 hm hD hΦ]

/-! #### Instance A: services valued more by inframarginal consumers (too many services) -/

/-- Instance A demand `D(p, s) = exp(−p e^{−s})`: services raise the dispersion of valuations. -/
noncomputable def caDemand (p s : ℝ) : ℝ := Real.exp (-(p * Real.exp (-s)))

/-- Instance A net surplus `S(p, s) = eˢ D(p, s) = ∫_p^∞ D(u, s) du`. -/
noncomputable def caSurplus (p s : ℝ) : ℝ := Real.exp s * caDemand p s

/-- Instance A service cost per unit `Φ(s) = 2 s eˢ + 1`. -/
noncomputable def caCost (s : ℝ) : ℝ := 2 * s * Real.exp s + 1

theorem ca_exp_mul (s : ℝ) : Real.exp s * Real.exp (-s) = 1 := by
  rw [← Real.exp_add]; simp

theorem ca_surplus_eq (p s : ℝ) : caSurplus p s = Real.exp (s - p * Real.exp (-s)) := by
  rw [caSurplus, caDemand, ← Real.exp_add]; ring_nf

/-- Instance A, the competitive objective: `S(p_w + Φ(s), s) = exp(−s − (p_w + 1)e^{−s})`. -/
theorem ca_comp_surplus (pw s : ℝ) :
    caSurplus (pw + caCost s) s = Real.exp (-s - (pw + 1) * Real.exp (-s)) := by
  rw [ca_surplus_eq]
  congr 1
  simp only [caCost]
  linear_combination (-2 * s) * ca_exp_mul s

/-- Instance A, demand at a zero-profit package: `D(p_w + Φ(s), s) = exp(−(p_w + 1)e^{−s} − 2s)`. -/
theorem ca_comp_demand (pw s : ℝ) :
    caDemand (pw + caCost s) s = Real.exp (-(pw + 1) * Real.exp (-s) - 2 * s) := by
  simp only [caDemand, caCost]
  congr 1
  linear_combination (-2 * s) * ca_exp_mul s

/-- Instance A: `(pᵐ, sᵐ) = (2, 0)` is the integrated outcome for `c = 0`, with profit `e^{−2}`. -/
theorem ca_integrated : IsMHIntegrated 0 caDemand caCost 2 0 ∧
    mhAggregateProfit 0 caDemand caCost 2 0 = Real.exp (-2) := by
  have hval : mhAggregateProfit 0 caDemand caCost 2 0 = Real.exp (-2) := by
    simp only [mhAggregateProfit, caDemand, caCost]; norm_num
  refine ⟨⟨by norm_num, fun p s _ => ?_⟩, hval⟩
  rw [hval]
  have hb := mh_exp_bound (2 * s + Real.exp (-s)) (p * Real.exp (-s))
  have ht := ccr_exp_tangent one_pos (-s)
  rw [Real.log_one] at ht
  have hk : mhAggregateProfit 0 caDemand caCost p s = Real.exp s *
      ((p * Real.exp (-s) - (2 * s + Real.exp (-s))) * Real.exp (-(p * Real.exp (-s)))) := by
    simp only [mhAggregateProfit, caDemand, caCost]
    linear_combination (-(p - 1) * Real.exp (-(p * Real.exp (-s)))) * ca_exp_mul s
  rw [hk]
  calc Real.exp s * ((p * Real.exp (-s) - (2 * s + Real.exp (-s))) *
        Real.exp (-(p * Real.exp (-s))))
      ≤ Real.exp s * Real.exp (-(2 * s + Real.exp (-s) + 1)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos s).le
    _ = Real.exp (s - (2 * s + Real.exp (-s) + 1)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)

/-- Instance A: for `p_w > −1` the competitive outcome is unique, with services
`s = log(p_w + 1)`, and demand there is `e^{−1}/(p_w + 1)²`. -/
theorem ca_competitive {pw : ℝ} (hpw : 0 < pw + 1) :
    IsCompetitiveRetail caSurplus caCost pw (pw + caCost (Real.log (pw + 1)))
      (Real.log (pw + 1)) ∧
    (∀ p s, IsCompetitiveRetail caSurplus caCost pw p s → s = Real.log (pw + 1)) ∧
    caDemand (pw + caCost (Real.log (pw + 1))) (Real.log (pw + 1)) =
      Real.exp (-1) / (pw + 1) ^ 2 := by
  have hinv : (pw + 1) * Real.exp (-Real.log (pw + 1)) = 1 := by
    rw [Real.exp_neg, Real.exp_log hpw, mul_inv_cancel₀ hpw.ne']
  have hmax : ∀ s', caSurplus (pw + caCost s') s' ≤
      Real.exp (-Real.log (pw + 1) - 1) := fun s' => by
    rw [ca_comp_surplus]
    exact Real.exp_le_exp.2 (by linarith [ccr_exp_tangent hpw (-s')])
  have hat : caSurplus (pw + caCost (Real.log (pw + 1))) (Real.log (pw + 1)) =
      Real.exp (-Real.log (pw + 1) - 1) := by
    rw [ca_comp_surplus, hinv]
  refine ⟨⟨rfl, fun s' => hat ▸ hmax s'⟩, fun p s hc => ?_, ?_⟩
  · have h1 := hc.2 (Real.log (pw + 1))
    rw [hat, hc.1, ca_comp_surplus, Real.exp_le_exp] at h1
    have := ccr_exp_tangent_eq hpw (t := -s) (by linarith)
    linarith
  · rw [ca_comp_demand, show -(pw + 1) * Real.exp (-Real.log (pw + 1)) -
      2 * Real.log (pw + 1) = -1 - 2 * Real.log (pw + 1) by linarith [hinv], Real.exp_sub]
    congr 1
    rw [show 2 * Real.log (pw + 1) = Real.log (pw + 1) + Real.log (pw + 1) by ring,
      Real.exp_add, Real.exp_log hpw]
    ring

/-- Instance A: the manufacturer's profit `(p_w − c)D` with `c = 0` at ANY competitive outcome
is at most `e^{−1}/4`, attained at `p_w = 1`. -/
theorem ca_manufacturer_bound {pw p s : ℝ} (hc : IsCompetitiveRetail caSurplus caCost pw p s) :
    (pw - 0) * caDemand p s ≤ Real.exp (-1) / 4 := by
  rcases le_or_gt (pw + 1) 0 with h | hpw
  · have : (pw - 0) * caDemand p s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    linarith [Real.exp_pos (-1)]
  · obtain ⟨-, huniq, hdem⟩ := ca_competitive hpw
    rw [hc.1, huniq p s hc, hdem]
    have he := Real.exp_pos (-1)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 4 * pw ≤ (pw + 1) ^ 2 := by nlinarith [sq_nonneg (pw - 1)]
    nlinarith

/-- Instance A, the derivatives of the model at `(p, s)`. -/
theorem ca_derivs (p s : ℝ) :
    HasDerivAt (caDemand p) (caDemand p s * (p * Real.exp (-s))) s ∧
    HasDerivAt (fun q => caSurplus q s) (-caDemand p s) p ∧
    HasDerivAt (caSurplus p) (caDemand p s * (Real.exp s + p)) s ∧
    HasDerivAt caCost (2 * (Real.exp s + s * Real.exp s)) s ∧
    DifferentiableAt ℝ (fun x : ℝ × ℝ => caSurplus x.1 x.2) (p, s) := by
  have hD : HasDerivAt (caDemand p) (caDemand p s * (p * Real.exp (-s))) s :=
    (((hasDerivAt_neg s).exp.const_mul p).neg.exp).congr_deriv (by
      simp only [caDemand, Pi.neg_apply]; ring)
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · exact ((((hasDerivAt_id' p).mul_const (Real.exp (-s))).neg.exp).const_mul
      (Real.exp s)).congr_deriv (by
        simp only [caDemand]
        linear_combination (-Real.exp (-(p * Real.exp (-s)))) * ca_exp_mul s)
  · exact ((Real.hasDerivAt_exp s).mul hD).congr_deriv (by
      linear_combination (caDemand p s * p) * ca_exp_mul s)
  · exact ((((hasDerivAt_id' s).const_mul 2).mul (Real.hasDerivAt_exp s)).add_const
      1).congr_deriv (by ring)
  · unfold caSurplus caDemand
    fun_prop

/-- **Claim** (Tirole, §4.3.1, p. 182), instance A of `claim_4_3_1_b`: with `c = 0`,
`Φ(s) = 2seˢ + 1` and `D(p, s) = exp(−p e^{−s})` (services raise the dispersion of valuations,
so inframarginal consumers value them more), the integrated outcome is `(2, 0)`, its marginal
surplus `3e^{−2}` exceeds its marginal revenue `2e^{−2}`, and at the fictitious wholesale price
`p_w = 1` the unique competitive outcome has services `log 2 > 0 = sᵐ`: competitive retailers
provide too many services. -/
theorem claim_4_3_1_b_tooMany :
    IsMHIntegrated 0 caDemand caCost 2 0 ∧ 2 - caCost 0 = 1 ∧
    (2 - 0 - caCost 0) * (caDemand 2 0 * (2 * Real.exp (-0))) <
      caDemand 2 0 * (Real.exp 0 + 2) ∧
    (∃ s, 0 < s ∧ caSurplus 2 0 < caSurplus (2 - caCost 0 + caCost s) s) ∧
    IsCompetitiveRetail caSurplus caCost 1 (1 + caCost (Real.log 2)) (Real.log 2) ∧
    (∀ p s, IsCompetitiveRetail caSurplus caCost 1 p s → s = Real.log 2) ∧
    0 < Real.log 2 := by
  have hm := ca_integrated.1
  have hc0 : caCost 0 = 1 := by simp [caCost]
  obtain ⟨hD, hSp, hSs, hΦ, hS⟩ := ca_derivs 2 0
  have hlt : (2 - 0 - caCost 0) * (caDemand 2 0 * (2 * Real.exp (-0))) <
      caDemand 2 0 * (Real.exp 0 + 2) := by
    rw [hc0]; simp only [neg_zero, Real.exp_zero]
    nlinarith [Real.exp_pos (-(2 * Real.exp (-0))), show 0 < caDemand 2 0 from Real.exp_pos _]
  obtain ⟨-, hmore, -, -⟩ := claim_4_3_1_b hm hD hΦ hS hSp hSs
  obtain ⟨hcomp, huniq, -⟩ := ca_competitive (pw := 1) (by norm_num)
  norm_num at hcomp huniq
  exact ⟨hm, by rw [hc0]; norm_num, hlt, hmore hlt, hcomp, huniq,
    Real.log_pos (by norm_num)⟩

/-! #### Instance B: services valued more by marginal consumers (too few services) -/

/-- Instance B location of valuations `m(s) = eˢ − 1 + 2s e^{−s}`. -/
noncomputable def cbMean (s : ℝ) : ℝ := Real.exp s - 1 + 2 * s * Real.exp (-s)

/-- Instance B demand `D(p, s) = exp(−(p − m(s))eˢ)`: services shift valuations up and reduce
their dispersion. -/
noncomputable def cbDemand (p s : ℝ) : ℝ := Real.exp (-((p - cbMean s) * Real.exp s))

/-- Instance B net surplus `S(p, s) = e^{−s} D(p, s) = ∫_p^∞ D(u, s) du`. -/
noncomputable def cbSurplus (p s : ℝ) : ℝ := Real.exp (-s) * cbDemand p s

/-- Instance B service cost per unit `Φ(s) = eˢ − 1`. -/
noncomputable def cbCost (s : ℝ) : ℝ := Real.exp s - 1

/-- Instance B, the competitive objective: `S(p_w + Φ(s), s) = exp(s − p_w eˢ)`. -/
theorem cb_comp_surplus (pw s : ℝ) :
    cbSurplus (pw + cbCost s) s = Real.exp (s - pw * Real.exp s) := by
  rw [cbSurplus, cbDemand, ← Real.exp_add]
  congr 1
  simp only [cbCost, cbMean]
  linear_combination (2 * s) * ca_exp_mul s

/-- Instance B: `(pᵐ, sᵐ) = (2, log 2)` is the integrated outcome for `c = 1/2`. -/
theorem cb_integrated : IsMHIntegrated (1 / 2) cbDemand cbCost 2 (Real.log 2) := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hn2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2]; norm_num
  have hval : mhAggregateProfit (1 / 2) cbDemand cbCost 2 (Real.log 2) =
      Real.exp (Real.log 2 - 2) := by
    simp only [mhAggregateProfit, cbDemand, cbCost, cbMean, h2, hn2]
    rw [show -((2 - (2 - 1 + 2 * Real.log 2 * (1 / 2))) * 2) = (Real.log 2 - 2) + Real.log 2 by
      ring, Real.exp_add, h2]
    ring
  refine ⟨by norm_num, fun p s _ => ?_⟩
  rw [hval]
  have hb := mh_exp_bound (Real.exp s / 2 - 2 * s) ((p - cbMean s) * Real.exp s)
  have ht := ccr_exp_tangent (A := 1 / 2) (by norm_num) s
  rw [one_div, Real.log_inv] at ht
  have hk : mhAggregateProfit (1 / 2) cbDemand cbCost p s = Real.exp (-s) *
      (((p - cbMean s) * Real.exp s - (Real.exp s / 2 - 2 * s)) *
        Real.exp (-((p - cbMean s) * Real.exp s))) := by
    simp only [mhAggregateProfit, cbDemand, cbCost, cbMean]
    linear_combination (-(p - 1 / 2 - (Real.exp s - 1)) *
      Real.exp (-((p - (Real.exp s - 1 + 2 * s * Real.exp (-s))) * Real.exp s)) +
      2 * s * Real.exp (-s) * Real.exp (-((p - (Real.exp s - 1 + 2 * s * Real.exp (-s))) *
        Real.exp s))) * ca_exp_mul s
  rw [hk]
  calc Real.exp (-s) * (((p - cbMean s) * Real.exp s - (Real.exp s / 2 - 2 * s)) *
        Real.exp (-((p - cbMean s) * Real.exp s)))
      ≤ Real.exp (-s) * Real.exp (-(Real.exp s / 2 - 2 * s + 1)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (s - 1 / 2 * Real.exp s - 1) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log 2 - 2) := Real.exp_le_exp.2 (by linarith)

/-- **Claim** (Tirole, §4.3.1, p. 182), instance B: with `c = 1/2`, `Φ(s) = eˢ − 1` and
`D(p, s) = exp(−(p − m(s))eˢ)` (services reduce the dispersion of valuations, so marginal
consumers value them more), the integrated outcome is `(2, log 2)`, the fictitious wholesale
price is `p_w = 1`, and there the unique competitive outcome is `(1, 0)`, with services
`0 < log 2 = sᵐ`: competitive retailers provide too few services. -/
theorem claim_4_3_1_b_tooFew :
    IsMHIntegrated (1 / 2) cbDemand cbCost 2 (Real.log 2) ∧ 2 - cbCost (Real.log 2) = 1 ∧
    IsCompetitiveRetail cbSurplus cbCost 1 1 0 ∧
    (∀ p s, IsCompetitiveRetail cbSurplus cbCost 1 p s → p = 1 ∧ s = 0) ∧
    (0 : ℝ) < Real.log 2 := by
  have hc0 : cbCost 0 = 0 := by simp [cbCost]
  have hmax : ∀ s, cbSurplus (1 + cbCost s) s ≤ Real.exp (-1) := fun s => by
    rw [cb_comp_surplus]
    have := ccr_exp_tangent one_pos s
    rw [Real.log_one] at this
    exact Real.exp_le_exp.2 (by linarith)
  have hat : cbSurplus 1 0 = Real.exp (-1) := by
    have := cb_comp_surplus 1 0
    rw [hc0, add_zero] at this
    rw [this]; norm_num
  refine ⟨cb_integrated, ?_, ⟨by rw [hc0]; ring, fun s => hat ▸ hmax s⟩, fun p s hc => ?_,
    Real.log_pos (by norm_num)⟩
  · simp only [cbCost]; rw [Real.exp_log (by norm_num)]; ring
  · have h1 := hc.2 0
    rw [hc0, add_zero, hat, hc.1, cb_comp_surplus, Real.exp_le_exp] at h1
    have hs := ccr_exp_tangent_eq one_pos (t := s) (by rw [Real.log_one]; linarith)
    rw [Real.log_one, neg_zero] at hs
    refine ⟨?_, hs⟩
    rw [hc.1, hs, hc0]; ring

/-! ### Welfare (p. 182) -/

/-- Total welfare at the retail package `(p, s)`: net consumer surplus plus the vertical
structure's profit, `S(p, s) + [p − c − Φ(s)]D(p, s)`. -/
def ccrWelfare (c : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : ℝ :=
  S p s + mhAggregateProfit c D Φ p s

/-- Welfare when the input is bought at `p_w` rather than `c`: net surplus plus the retailers'
profit `[p − p_w − Φ(s)]D(p, s)`. -/
def ccrWelfareAt (pw : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : ℝ :=
  S p s + (p - pw - Φ s) * D p s

/-- **Claim** (Tirole, §4.3.1, p. 182). Retail competition maximises social welfare subject to
the input being bought at `p_w` rather than `c` (the provision of services is socially optimal
given the wholesale price): a competitive `(p, s)` maximises `S + [p − p_w − Φ(s)]D` over all
packages, whenever the surplus satisfies the dead-weight-loss inequality
`S(p, s) + (p − p')D(p, s) ≤ S(p', s)` (true for `S(·, s)` convex with derivative `−D`). -/
theorem claim_4_3_1_c {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pw p s : ℝ}
    (hS : ∀ s p p', S p s + (p - p') * D p s ≤ S p' s) (hc : IsCompetitiveRetail S Φ pw p s) :
    ∀ p' s', ccrWelfareAt pw D S Φ p' s' ≤ ccrWelfareAt pw D S Φ p s := by
  intro p' s'
  have h1 := hS s' p' (pw + Φ s')
  have h2 := hc.2 s'
  have h3 : ccrWelfareAt pw D S Φ p s = S p s := by
    simp only [ccrWelfareAt, hc.1]; ring
  rw [h3]
  simp only [ccrWelfareAt]
  linarith

/-- Instance A satisfies the dead-weight-loss inequality of `claim_4_3_1_c`. -/
theorem ca_deadweight (s p p' : ℝ) : caSurplus p s + (p - p') * caDemand p s ≤ caSurplus p' s := by
  have h := Real.add_one_le_exp (-((p' - p) * Real.exp (-s)))
  have hD := Real.exp_pos (-(p * Real.exp (-s)))
  have hs := Real.exp_pos s
  have e : caSurplus p' s = Real.exp s * caDemand p s *
      Real.exp (-((p' - p) * Real.exp (-s))) := by
    rw [ca_surplus_eq]
    simp only [caDemand]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  have key : caSurplus p s + (p - p') * caDemand p s =
      Real.exp s * caDemand p s * (-((p' - p) * Real.exp (-s)) + 1) := by
    simp only [caSurplus]
    linear_combination (-(p - p') * caDemand p s) * ca_exp_mul s
  rw [key]
  exact mul_le_mul_of_nonneg_left h (by unfold caDemand; positivity)

/-- The decentralised structure under linear pricing (Tirole, §4.3.1, p. 182): retail is
competitive at `p_w`, and the monopolist's `p_w` maximises `(p_w − c)D` over all wholesale prices
and competitive outcomes. -/
def IsCRLinearEqm (c : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p s : ℝ) : Prop :=
  IsCompetitiveRetail S Φ pw p s ∧ ∀ pw' p' s', IsCompetitiveRetail S Φ pw' p' s' →
    (pw' - c) * D p' s' ≤ (pw - c) * D p s

/-- **Claim** (Tirole, §4.3.1, p. 182), the welfare analysis of vertical integration is
ambiguous, first instance: in instance A the decentralised structure (`p_w = 1`, the
fictitious wholesale price, retail package `(1 + Φ(log 2), log 2)`) has welfare `3e^{−1}/4`,
STRICTLY above the integrated welfare `2e^{−2}` at `(2, 0)`: vertical integration lowers
welfare. -/
theorem claim_4_3_1_c_integrationWorse :
    IsMHIntegrated 0 caDemand caCost 2 0 ∧
    IsCRLinearEqm 0 caDemand caSurplus caCost 1 (1 + caCost (Real.log 2)) (Real.log 2) ∧
    ccrWelfare 0 caDemand caSurplus caCost 2 0 = 2 * Real.exp (-2) ∧
    ccrWelfare 0 caDemand caSurplus caCost (1 + caCost (Real.log 2)) (Real.log 2) =
      3 * Real.exp (-1) / 4 ∧
    ccrWelfare 0 caDemand caSurplus caCost 2 0 <
      ccrWelfare 0 caDemand caSurplus caCost (1 + caCost (Real.log 2)) (Real.log 2) := by
  obtain ⟨hcomp, -, hdem⟩ := ca_competitive (pw := 1) (by norm_num)
  norm_num at hcomp hdem
  have hc0 : caCost 0 = 1 := by simp [caCost]
  have hint : ccrWelfare 0 caDemand caSurplus caCost 2 0 = 2 * Real.exp (-2) := by
    simp only [ccrWelfare, mhAggregateProfit, caSurplus, caDemand, hc0]; norm_num; ring
  have hdec : ccrWelfare 0 caDemand caSurplus caCost (1 + caCost (Real.log 2)) (Real.log 2) =
      3 * Real.exp (-1) / 4 := by
    simp only [ccrWelfare, mhAggregateProfit, caSurplus, hdem,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    ring
  refine ⟨ca_integrated.1, ⟨hcomp, fun pw' p' s' hc => ?_⟩, hint, hdec, ?_⟩
  · have := ca_manufacturer_bound hc
    rw [hdem]
    linarith
  · rw [hint, hdec]
    have he := Real.exp_one_gt_d9
    have h2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    have hp := Real.exp_pos (-1)
    nlinarith

/-- A two-level instance (`s = 1` versus `s ≠ 1`, costless services, `c = 0`): demand
`e^{−1/8 − p/2}/2` with services and `e^{−p}` without. -/
noncomputable def cwDemand (p s : ℝ) : ℝ :=
  if s = 1 then Real.exp (-(1 / 8) - p / 2) / 2 else Real.exp (-p)

/-- The net surplus of the two-level instance: `e^{−1/8 − p/2}` with services, `e^{−p}`
without (so `∂S/∂p = −D`). -/
noncomputable def cwSurplus (p s : ℝ) : ℝ :=
  if s = 1 then Real.exp (-(1 / 8) - p / 2) else Real.exp (-p)

/-- The two-level instance has `∂S/∂p = −D` at every `(p, s)`. -/
theorem cw_hasDerivAt (p s : ℝ) : HasDerivAt (fun q => cwSurplus q s) (-cwDemand p s) p := by
  by_cases hs : s = 1
  · simp only [cwSurplus, cwDemand, hs, ite_true]
    exact (((hasDerivAt_id' p).div_const 2).const_sub (-(1 / 8))).exp.congr_deriv (by ring)
  · simp only [cwSurplus, cwDemand, hs, ite_false]
    exact (hasDerivAt_neg' p).exp.congr_deriv (by ring)

/-- `e^{−9/8} > 1/4`. -/
theorem cw_exp_bound : 1 / 4 < Real.exp (-(9 / 8)) := by
  have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (-(9 / 8)) = Real.exp (-(1 / 8)) / Real.exp 1 := by
    rw [← Real.exp_sub]; norm_num
  rw [h2, lt_div_iff₀ (Real.exp_pos 1)]
  linarith

/-- **Claim** (Tirole, §4.3.1, p. 182), the welfare analysis of vertical integration is
ambiguous, second instance: in the two-level instance the integrated outcome is `(1, s)` with
`s ≠ 1` (no services), welfare `2e^{−1}`; the decentralised structure has `p_w = 2` (above the
fictitious wholesale price `pᵐ − Φ(sᵐ) = 1`) and competition supplies services, welfare
`2e^{−9/8}`: vertical integration STRICTLY raises welfare. -/
theorem claim_4_3_1_c_integrationBetter :
    IsMHIntegrated 0 cwDemand (fun _ => 0) 1 0 ∧
    IsCRLinearEqm 0 cwDemand cwSurplus (fun _ => 0) 2 2 1 ∧
    ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 1 0 = 2 * Real.exp (-1) ∧
    ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 2 1 = 2 * Real.exp (-(9 / 8)) ∧
    ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 2 1 <
      ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 1 0 := by
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  have hsplit : ∀ p, Real.exp (-(1 / 8) - p / 2) = Real.exp (-(1 / 8)) * Real.exp (-(p / 2)) :=
    fun p => by rw [← Real.exp_add]; ring_nf
  have he8 : Real.exp (-(1 / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  -- the profit with services never exceeds `e^{−9/8}`
  have hserv : ∀ p, p * (Real.exp (-(1 / 8) - p / 2) / 2) ≤ Real.exp (-(9 / 8)) := fun p => by
    have hb := mh_exp_bound 0 (p / 2)
    rw [hsplit, show Real.exp (-(9 / 8 : ℝ)) = Real.exp (-(1 / 8)) * Real.exp (-(0 + 1)) by
      rw [← Real.exp_add]; norm_num]
    have := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(1 / 8))).le
    nlinarith
  refine ⟨⟨one_pos, fun p s _ => ?_⟩, ⟨⟨by ring, fun s => ?_⟩, fun pw' p' s' hc => ?_⟩, ?_, ?_, ?_⟩
  · simp only [mhAggregateProfit, cwDemand, h01, ite_false]
    have hb := mh_exp_bound 0 p
    by_cases hs : s = 1
    · simp only [hs, ite_true]
      have := hserv p
      have h98 : Real.exp (-(9 / 8 : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
      norm_num
      linarith
    · simp only [hs, ite_false]
      norm_num at hb ⊢
      linarith
  · simp only [cwSurplus, ite_true]
    by_cases hs : s = 1
    · simp only [hs, ite_true]; norm_num
    · simp only [hs, ite_false]
      exact Real.exp_le_exp.2 (by norm_num)
  · simp only [cwDemand, ite_true]
    have hp : p' = pw' := by rw [hc.1]; ring
    rw [hp]
    by_cases hs : s' = 1
    · simp only [hs, ite_true]
      have := hserv pw'
      have h2 : (2 - 0) * (Real.exp (-(1 / 8) - 2 / 2) / 2) = Real.exp (-(9 / 8)) := by
        rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]; ring
      rw [h2]; linarith
    · simp only [hs, ite_false]
      have h1 := hc.2 1
      simp only [cwSurplus, ite_true, hs, ite_false, add_zero, hp, Real.exp_le_exp] at h1
      have h2 : (2 - 0) * (Real.exp (-(1 / 8) - 2 / 2) / 2) = Real.exp (-(9 / 8)) := by
        rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]; ring
      rw [h2]
      have hb := cw_exp_bound
      rcases le_or_gt pw' 0 with h0 | h0
      · nlinarith [Real.exp_pos (-pw')]
      · have : Real.exp (-pw') ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith
  · simp only [ccrWelfare, mhAggregateProfit, cwSurplus, cwDemand, h01, ite_false]; ring
  · simp only [ccrWelfare, mhAggregateProfit, cwSurplus, cwDemand, ite_true]
    rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]; ring
  · simp only [ccrWelfare, mhAggregateProfit, cwSurplus, cwDemand, h01, ite_true, ite_false]
    rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]
    have : Real.exp (-(9 / 8 : ℝ)) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
    linarith

/-! ### Footnote 23 and Exercise 4.6 (p. 182; Answer, p. 200) -/

/-- **Footnote 23** (Tirole, §4.3.1, p. 182). (a) The fictitious wholesale price of the
integrated structure is `pᵐ − Φ(sᵐ)`: at it `(pᵐ, sᵐ)` satisfies the retailers' zero-profit
condition and `(pᵐ − Φ(sᵐ) − c)D(pᵐ, sᵐ) = Πᵐ`. (b) Granting `n ≥ 1` retailers exclusive
territories, each facing `D/n`, with the franchise fee `p_w = c`, `A = Πᵐ/n`: each retailer's
choices are exactly the integrated packages, each earns zero, and the manufacturer collects
`n · Πᵐ/n = Πᵐ`. -/
theorem footnote_4_23 {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ} {n : ℕ} (hn : 0 < n)
    (hm : IsMHIntegrated c D Φ pm sm) :
    pm = (pm - Φ sm) + Φ sm ∧
    (pm - Φ sm - c) * D pm sm = mhAggregateProfit c D Φ pm sm ∧
    (∀ p s, IsMHRetailerChoice (fun p s => D p s / n) Φ
      (Contract.franchise (mhAggregateProfit c D Φ pm sm / n) c) p s ↔
        IsMHIntegrated c D Φ p s) ∧
    mhRetailerProfit (fun p s => D p s / n) Φ
      (Contract.franchise (mhAggregateProfit c D Φ pm sm / n) c) pm sm = 0 ∧
    (n : ℝ) * mhManufacturerProfit c (fun p s => D p s / n)
      (Contract.franchise (mhAggregateProfit c D Φ pm sm / n) c) pm sm =
        mhAggregateProfit c D Φ pm sm := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hagg : ∀ p s, mhAggregateProfit c (fun p s => D p s / n) Φ p s =
      mhAggregateProfit c D Φ p s / n := fun p s => by
    simp only [mhAggregateProfit]; ring
  have hI : ∀ p s, IsMHIntegrated c (fun p s => D p s / n) Φ p s ↔ IsMHIntegrated c D Φ p s :=
    fun p s => by
      unfold IsMHIntegrated
      simp only [hagg, div_le_div_iff_of_pos_right hn']
  have hm' := (hI pm sm).2 hm
  obtain ⟨hC, hR, hM, -⟩ := claim_4_2_2_p hm'
  rw [hagg] at hR hM
  refine ⟨by ring, by simp only [mhAggregateProfit]; ring, fun p s => ?_, hR, ?_⟩
  · rw [hC]; exact hI p s
  · rw [hM]; field_simp

/-- **Footnote 23** (Tirole, p. 182), instance: in instance A eliminating retail competition
increases the manufacturer's profit: under linear pricing with competitive retailers he earns at
most `e^{−1}/4`, while an exclusive territory with a franchise fee yields `Πᵐ = e^{−2}`. -/
theorem footnote_4_23_instance :
    (∀ pw p s, IsCompetitiveRetail caSurplus caCost pw p s →
      (pw - 0) * caDemand p s ≤ Real.exp (-1) / 4) ∧
    Real.exp (-1) / 4 < mhAggregateProfit 0 caDemand caCost 2 0 := by
  refine ⟨fun pw p s hc => ca_manufacturer_bound hc, ?_⟩
  rw [ca_integrated.2]
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  have := Real.exp_pos (-2)
  nlinarith

/-- A franchise contract `(A, p_w)` is sufficient under retail competition: some competitive
package at `p_w` (with a positive price) is accepted by the retailers and gives the manufacturer
`A + (p_w − c)D ≥ Πᵐ` (Tirole, Exercise 4.6 (i)). -/
def IsCRFranchiseSufficient (c : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∃ A pw p s, IsCompetitiveRetail S Φ pw p s ∧ 0 < p ∧
    0 ≤ mhRetailerProfit D Φ (Contract.franchise A pw) p s ∧
    ∀ p' s', 0 < p' → mhAggregateProfit c D Φ p' s' ≤
      mhManufacturerProfit c D (Contract.franchise A pw) p s

/-- **Exercise 4.6 (i)** (Tirole, p. 182; Answer, p. 200), the fee: at a competitive package the
retailers' operating profit is zero, so under a franchise `(A, p_w)` they earn `−A`; they accept
only `A ≤ 0` (competition drives the fee to zero) and the manufacturer earns at most the linear
pricing profit `(p_w − c)D`. -/
theorem exercise_4_6_i_fee {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {A pw p s : ℝ}
    (hc : IsCompetitiveRetail S Φ pw p s) :
    mhRetailerProfit D Φ (Contract.franchise A pw) p s = -A ∧
    (0 ≤ mhRetailerProfit D Φ (Contract.franchise A pw) p s →
      mhManufacturerProfit c D (Contract.franchise A pw) p s ≤ (pw - c) * D p s) := by
  have hR : mhRetailerProfit D Φ (Contract.franchise A pw) p s = -A := by
    simp only [mhRetailerProfit, Contract.franchise, Contract.nonlinear, hc.1]; ring
  refine ⟨hR, fun h => ?_⟩
  rw [hR] at h
  simp only [mhManufacturerProfit, Contract.franchise, Contract.nonlinear]
  linarith

/-- **Exercise 4.6 (i)** (Tirole, p. 182; Answer, p. 200). Under retail competition a franchise
fee is sufficient iff linear pricing alone already induces an integrated package as a
competitive outcome; by `claim_4_3_1_b` this fails whenever marginal surplus and marginal revenue
differ at the integrated package. -/
theorem exercise_4_6_i {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} :
    IsCRFranchiseSufficient c D S Φ ↔
      ∃ pw p s, IsCompetitiveRetail S Φ pw p s ∧ IsMHIntegrated c D Φ p s := by
  constructor
  · rintro ⟨A, pw, p, s, hc, hp, hacc, hmax⟩
    have h := (exercise_4_6_i_fee (c := c) (D := D) hc).2 hacc
    have hagg : mhAggregateProfit c D Φ p s = (pw - c) * D p s := by
      simp only [mhAggregateProfit, hc.1]; ring
    exact ⟨pw, p, s, hc, hp, fun p' s' hp' => by rw [hagg]; linarith [hmax p' s' hp']⟩
  · rintro ⟨pw, p, s, hc, hint⟩
    refine ⟨0, pw, p, s, hc, hint.1, by
      rw [(exercise_4_6_i_fee (c := c) (A := 0) hc).1]; simp, fun p' s' hp' => ?_⟩
    have hM : mhManufacturerProfit c D (Contract.franchise 0 pw) p s =
        mhAggregateProfit c D Φ p s := by
      simp only [mhManufacturerProfit, mhAggregateProfit, Contract.franchise, Contract.nonlinear,
        hc.1]; ring
    rw [hM]; exact hint.2 p' s' hp'

/-- **Exercise 4.6 (i)** (Tirole, p. 182; Answer, p. 200), instance: in instance A a franchise
fee is NOT sufficient under retail competition. -/
theorem exercise_4_6_i_instance : ¬ IsCRFranchiseSufficient 0 caDemand caSurplus caCost := by
  rw [exercise_4_6_i]
  rintro ⟨pw, p, s, hc, hint⟩
  have h1 := ca_manufacturer_bound hc
  have h2 := hint.2 2 0 two_pos
  have h3 := footnote_4_23_instance.2
  have hagg : mhAggregateProfit 0 caDemand caCost p s = (pw - 0) * caDemand p s := by
    simp only [mhAggregateProfit, hc.1]; ring
  linarith

/-- Retail competition under resale-price maintenance `p = p₀` (Tirole, Answer 4.6, p. 200):
retailers compete in services, offering the service level consumers prefer among those that do
not lose money. -/
def IsRPMCompetitive (S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p0 s : ℝ) : Prop :=
  0 ≤ p0 - pw - Φ s ∧ ∀ s', 0 ≤ p0 - pw - Φ s' → S p0 s' ≤ S p0 s

/-- **Exercise 4.6 (ii)** (Tirole, p. 182; Answer, p. 200). RPM is sufficient: impose `p = pᵐ`
and charge `p_w = pᵐ − Φ(sᵐ)`. If `Φ(s) ≤ Φ(sᵐ)` only for `s ≤ sᵐ` and `S(pᵐ, ·)` is strictly
below `S(pᵐ, sᵐ)` to the left of `sᵐ`, then `sᵐ` is the UNIQUE competitive service level, the
retailers' margin is zero (`Φ(s) = p − p_w`), and the manufacturer earns `Πᵐ`. -/
theorem exercise_4_6_ii {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hΦ : ∀ s, Φ s ≤ Φ sm → s ≤ sm)
    (hS : ∀ s, s < sm → S pm s < S pm sm) :
    IsRPMCompetitive S Φ (pm - Φ sm) pm sm ∧
    (∀ s, IsRPMCompetitive S Φ (pm - Φ sm) pm s → s = sm ∧ Φ s = pm - (pm - Φ sm)) ∧
    (pm - Φ sm - c) * D pm sm = mhAggregateProfit c D Φ pm sm ∧
    ∀ p' s', 0 < p' → mhAggregateProfit c D Φ p' s' ≤ (pm - Φ sm - c) * D pm sm := by
  have hagg : (pm - Φ sm - c) * D pm sm = mhAggregateProfit c D Φ pm sm := by
    simp only [mhAggregateProfit]; ring
  have hfeas : ∀ s, 0 ≤ pm - (pm - Φ sm) - Φ s → s ≤ sm := fun s h => hΦ s (by linarith)
  have hcomp : IsRPMCompetitive S Φ (pm - Φ sm) pm sm := ⟨by ring_nf; rfl, fun s' h => by
    rcases (hfeas s' h).lt_or_eq with hl | he
    · exact (hS s' hl).le
    · rw [he]⟩
  refine ⟨hcomp, fun s hs => ?_, hagg, fun p' s' hp' => hagg ▸ hm.2 p' s' hp'⟩
  have hle := hfeas s hs.1
  have heq : s = sm := by
    rcases hle.lt_or_eq with hl | he
    · exact absurd (hs.2 sm hcomp.1) (not_le.2 (hS s hl))
    · exact he
  exact ⟨heq, by rw [heq]; ring⟩

/-- Retail competition under quantity fixing `q = q₀` (Tirole, Answer 4.6, p. 200): zero-profit
packages selling exactly `q₀`, the one consumers prefer being offered. -/
def IsQFCompetitive (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw q0 p s : ℝ) : Prop :=
  p = pw + Φ s ∧ D p s = q0 ∧ ∀ p' s', p' = pw + Φ s' → D p' s' = q0 → S p' s' ≤ S p s

/-- **Exercise 4.6** (Answer, p. 200): quantity fixing is also sufficient. With
`p_w = pᵐ − Φ(sᵐ)` and `q₀ = D(pᵐ, sᵐ)`, the integrated package is feasible for the retailers,
and at EVERY quantity-fixing competitive outcome the manufacturer earns `Πᵐ` and the package is
integrated (if its price is positive). -/
theorem exercise_4_6_ii_quantityFixing {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) :
    (pm = (pm - Φ sm) + Φ sm ∧ D pm sm = D pm sm) ∧
    ∀ p s, IsQFCompetitive D S Φ (pm - Φ sm) (D pm sm) p s →
      (pm - Φ sm - c) * D p s = mhAggregateProfit c D Φ pm sm ∧
      (0 < p → IsMHIntegrated c D Φ p s) := by
  refine ⟨⟨by ring, rfl⟩, fun p s hq => ?_⟩
  have h1 : (pm - Φ sm - c) * D p s = mhAggregateProfit c D Φ pm sm := by
    rw [hq.2.1]; simp only [mhAggregateProfit]; ring
  refine ⟨h1, fun hp => ⟨hp, fun p' s' hp' => ?_⟩⟩
  have h2 : mhAggregateProfit c D Φ p s = (pm - Φ sm - c) * D p s := by
    simp only [mhAggregateProfit, hq.1]; ring
  rw [h2, h1]; exact hm.2 p' s' hp'

/-- **Exercise 4.6 (ii)** (Tirole, p. 182; Answer, p. 200), instance A: the hypotheses of
`exercise_4_6_ii` hold at `(pᵐ, sᵐ) = (2, 0)`, so RPM at `p = 2` with `p_w = 1` is sufficient
although the franchise fee is not (`exercise_4_6_i_instance`); and under quantity fixing at
`q₀ = e^{−2}` with `p_w = 1` the integrated package `(2, 0)` is the unique feasible, hence
competitive, package. -/
theorem exercise_4_6_ii_instance :
    (∀ s, caCost s ≤ caCost 0 → s ≤ 0) ∧ (∀ s, s < 0 → caSurplus 2 s < caSurplus 2 0) ∧
    (∀ s, IsRPMCompetitive caSurplus caCost (2 - caCost 0) 2 s → s = 0) ∧
    IsQFCompetitive caDemand caSurplus caCost (2 - caCost 0) (caDemand 2 0) 2 0 ∧
    (∀ p s, p = 2 - caCost 0 + caCost s → caDemand p s = caDemand 2 0 → p = 2 ∧ s = 0) := by
  have hc0 : caCost 0 = 1 := by simp [caCost]
  have hΦ : ∀ s, caCost s ≤ caCost 0 → s ≤ 0 := fun s h => by
    rw [hc0] at h
    simp only [caCost] at h
    rcases le_or_gt s 0 with h' | hs
    · exact h'
    · nlinarith [mul_pos hs (Real.exp_pos s)]
  have hS : ∀ s, s < 0 → caSurplus 2 s < caSurplus 2 0 := fun s hs => by
    rw [ca_surplus_eq, ca_surplus_eq]
    refine Real.exp_lt_exp.2 ?_
    have : 1 < Real.exp (-s) := Real.one_lt_exp_iff.2 (by linarith)
    simp only [neg_zero, Real.exp_zero]; linarith
  have hfeas : ∀ p s, p = 2 - caCost 0 + caCost s → caDemand p s = caDemand 2 0 →
      p = 2 ∧ s = 0 := fun p s hp hq => by
    rw [hc0, show (2 : ℝ) - 1 = 1 by norm_num] at hp
    rw [hp, ca_comp_demand] at hq
    have hq0 : caDemand 2 0 = Real.exp (-2) := by simp [caDemand]
    rw [hq0, Real.exp_eq_exp] at hq
    have hs := ccr_exp_tangent_eq one_pos (t := -s) (by rw [Real.log_one]; linarith)
    rw [Real.log_one] at hs
    have hs0 : s = 0 := by linarith
    refine ⟨?_, hs0⟩
    rw [hp, hs0, hc0]; norm_num
  have hrpm := (exercise_4_6_ii ca_integrated.1 hΦ hS).2.1
  refine ⟨hΦ, hS, fun s h => (hrpm s h).1, ⟨by rw [hc0]; ring, rfl, fun p' s' hp' hq' => ?_⟩,
    hfeas⟩
  obtain ⟨rfl, rfl⟩ := hfeas p' s' hp' hq'
  exact le_rfl

/-! ### §4.3.2 The horizontal externality (pp. 182-183) -/

/-- The share of a retailer at `x` against a rival at `y` when the lower value wins: `1` if
`x < y`, `1/2` if tied, `0` otherwise. -/
noncomputable def hxShare (x y : ℝ) : ℝ := if x < y then 1 else if x = y then 1 / 2 else 0

/-- The polar case of the horizontal externality (Tirole, §4.3.2, p. 183), with two retailers
offering packages `(pᵢ, sᵢ)`, `sᵢ ≥ 0`: demand is `D(p, s̄)` with `p` the lowest price and `s̄`
the maximal service; consumers obtain the pre-sale information at the retailer(s) offering `s̄`
(shared equally) and buy from the cheapest (shared equally). A retailer earns `pᵢ − p_w` per
sale and incurs `Φ(sᵢ)` per visiting consumer. This is retailer `x`'s profit against `y`. -/
noncomputable def hxProfit (Φ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (pw : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ((x.1 - pw) * hxShare x.1 y.1 - Φ x.2 * hxShare y.2 x.2) * D (min x.1 y.1) (max x.2 y.2)

/-- Bertrand-Nash equilibrium of the two-retailer game of `hxProfit` (services `s ≥ 0`). -/
def IsHXNash (Φ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (pw : ℝ) (a b : ℝ × ℝ) : Prop :=
  0 ≤ a.2 ∧ 0 ≤ b.2 ∧ (∀ a' : ℝ × ℝ, 0 ≤ a'.2 → hxProfit Φ D pw a' b ≤ hxProfit Φ D pw a b) ∧
    ∀ b' : ℝ × ℝ, 0 ≤ b'.2 → hxProfit Φ D pw b' a ≤ hxProfit Φ D pw b a

theorem hxShare_nonneg (x y : ℝ) : 0 ≤ hxShare x y := by
  unfold hxShare; split_ifs <;> norm_num

theorem hxShare_of_lt {x y : ℝ} (h : x < y) : hxShare x y = 1 ∧ hxShare y x = 0 := by
  simp [hxShare, h, h.ne', not_lt.2 h.le]

theorem hxShare_self (x : ℝ) : hxShare x x = 1 / 2 := by simp [hxShare]

/-- The sales shares add up: the cheaper retailer's margin is the market margin. -/
theorem hxShare_margin (x y pw : ℝ) :
    (x - pw) * hxShare x y + (y - pw) * hxShare y x = min x y - pw := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, min_eq_left h.le]; ring
  · rw [hxShare_self, min_self]; ring
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, min_eq_right h.le]; ring

/-- The visit shares add up: the service cost borne is `Φ(s̄)` per consumer. -/
theorem hxShare_cost (Φ : ℝ → ℝ) (x y : ℝ) :
    Φ x * hxShare y x + Φ y * hxShare x y = Φ (max x y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, max_eq_right h.le]; ring
  · rw [hxShare_self, max_self]; ring
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, max_eq_left h.le]; ring

/-- Industry profit: the two retailers' profits add up to `[p − p_w − Φ(s̄)]D(p, s̄)`. -/
theorem hx_sum (Φ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (pw : ℝ) (a b : ℝ × ℝ) :
    hxProfit Φ D pw a b + hxProfit Φ D pw b a =
      (min a.1 b.1 - pw - Φ (max a.2 b.2)) * D (min a.1 b.1) (max a.2 b.2) := by
  simp only [hxProfit]
  rw [min_comm b.1, max_comm b.2, ← hxShare_cost Φ a.2 b.2, ← hxShare_margin a.1 b.1 pw]
  ring

/-- The undercutting deviation (Tirole, p. 183): if `b` is weakly cheaper than `a` and the lowest
price exceeds `p_w`, retailer `a` gains by slightly undercutting `b` while keeping its services
(demand positive and continuous in the price). -/
theorem hx_undercut {Φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {pw : ℝ} {a b : ℝ × ℝ}
    (hcont : Continuous fun p => D p (max a.2 b.2)) (hD : 0 < D b.1 (max a.2 b.2))
    (hba : b.1 ≤ a.1) (hpw : pw < b.1) :
    ∃ x, hxProfit Φ D pw a b < hxProfit Φ D pw (x, a.2) b := by
  set M := max a.2 b.2
  set v := hxShare b.2 a.2
  set f : ℝ → ℝ := fun x => ((x - pw) - Φ a.2 * v) * D x M with hf
  have hσ : (a.1 - pw) * hxShare a.1 b.1 ≤ (b.1 - pw) / 2 := by
    rcases hba.lt_or_eq with h | h
    · rw [(hxShare_of_lt h).2]; linarith
    · rw [← h, hxShare_self]; linarith
  have hab : hxProfit Φ D pw a b ≤ ((b.1 - pw) / 2 - Φ a.2 * v) * D b.1 M := by
    simp only [hxProfit, min_eq_right hba]
    exact mul_le_mul_of_nonneg_right (by linarith) hD.le
  have hgt : hxProfit Φ D pw a b < f b.1 := by
    have : ((b.1 - pw) / 2 - Φ a.2 * v) * D b.1 M < f b.1 := by
      simp only [hf]; nlinarith
    linarith
  have hfc : Continuous f := by
    simp only [hf]; exact ((continuous_id.sub continuous_const).sub continuous_const).mul hcont
  have hev : ∀ᶠ x in 𝓝[<] b.1, hxProfit Φ D pw a b < f x :=
    (hfc.continuousAt.tendsto.eventually (lt_mem_nhds hgt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hxb⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨x, ?_⟩
  have hxb' : x < b.1 := hxb
  have : hxProfit Φ D pw (x, a.2) b = f x := by
    simp only [hxProfit, hf, (hxShare_of_lt hxb').1, min_eq_left hxb'.le, M, v]; ring
  rw [this]; exact hx

/-- The free-riding equilibrium's margin: at the wholesale price no deviation earns more than
zero against a rival at `(p_w, 0)`. -/
theorem hx_margin_nonpos (x pw : ℝ) : (x - pw) * hxShare x pw ≤ 0 := by
  rcases lt_trichotomy x pw with h | rfl | h
  · rw [(hxShare_of_lt h).1]; linarith
  · simp
  · rw [(hxShare_of_lt h).2]; simp

/-- **Claim** (Tirole, §4.3.2, p. 183). In the polar case, with `Φ(0) = 0`, `Φ(s) > 0` for
`s > 0`, and demand positive and continuous in the price: Bertrand competition between the
retailers yields the competitive price `p = p_w` for the given `s̄` (undercutting), hence
`p − [p_w + Φ(s̄)] ≤ 0`, hence `s̄ = 0`: NO services are provided and retailers earn zero, in
EVERY equilibrium; and `((p_w, 0), (p_w, 0))` is an equilibrium. -/
theorem claim_4_3_2_a {Φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {pw : ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ : ∀ s, 0 < s → 0 < Φ s) (hD : ∀ p s, 0 < D p s) (hcont : ∀ s, Continuous fun p => D p s) :
    IsHXNash Φ D pw (pw, 0) (pw, 0) ∧
    ∀ a b, IsHXNash Φ D pw a b →
      min a.1 b.1 = pw ∧ min a.1 b.1 - (pw + Φ (max a.2 b.2)) ≤ 0 ∧ max a.2 b.2 = 0 ∧
      hxProfit Φ D pw a b = 0 ∧ hxProfit Φ D pw b a = 0 := by
  have hΦnn : ∀ s, 0 ≤ s → 0 ≤ Φ s := fun s hs => by
    rcases hs.lt_or_eq with h | h
    · exact (hΦ s h).le
    · rw [← h, hΦ0]
  have hdev : ∀ a' : ℝ × ℝ, 0 ≤ a'.2 → hxProfit Φ D pw a' (pw, 0) ≤ 0 := fun a' ha' => by
    simp only [hxProfit]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hD _ _).le
    have := hx_margin_nonpos a'.1 pw
    have := mul_nonneg (hΦnn _ ha') (hxShare_nonneg 0 a'.2)
    linarith
  have h0 : hxProfit Φ D pw (pw, 0) (pw, 0) = 0 := by simp [hxProfit, hΦ0, hxShare_self]
  refine ⟨⟨le_rfl, le_rfl, fun a' ha' => by rw [h0]; exact hdev a' ha',
    fun b' hb' => by rw [h0]; exact hdev b' hb'⟩,
    fun a b hn => ?_⟩
  obtain ⟨ha, hb, hna, hnb⟩ := hn
  -- each retailer can secure zero by pricing above its rival with no services
  have hza : 0 ≤ hxProfit Φ D pw a b := by
    have := hna (b.1 + 1, 0) le_rfl
    have hz : hxProfit Φ D pw (b.1 + 1, 0) b = 0 := by
      simp only [hxProfit, (hxShare_of_lt (lt_add_one b.1)).2, hΦ0]; ring
    linarith
  have hzb : 0 ≤ hxProfit Φ D pw b a := by
    have := hnb (a.1 + 1, 0) le_rfl
    have hz : hxProfit Φ D pw (a.1 + 1, 0) a = 0 := by
      simp only [hxProfit, (hxShare_of_lt (lt_add_one a.1)).2, hΦ0]; ring
    linarith
  have hsum := hx_sum Φ D pw a b
  have hmax : 0 ≤ max a.2 b.2 := le_max_of_le_left ha
  have hmargin : 0 ≤ min a.1 b.1 - pw - Φ (max a.2 b.2) :=
    (mul_nonneg_iff_of_pos_right (hD _ _)).1 (by linarith)
  have hge : pw ≤ min a.1 b.1 := by linarith [hΦnn _ hmax]
  have heq : min a.1 b.1 = pw := by
    by_contra hne
    have hlt : pw < min a.1 b.1 := lt_of_le_of_ne hge (Ne.symm hne)
    rcases le_total b.1 a.1 with hba | hab
    · rw [min_eq_right hba] at hlt
      obtain ⟨x, hx⟩ := hx_undercut (Φ := Φ) (hcont _) (hD _ _) hba hlt
      exact absurd (hna (x, a.2) ha) (not_le.2 hx)
    · rw [min_eq_left hab] at hlt
      obtain ⟨x, hx⟩ := hx_undercut (Φ := Φ) (a := b) (b := a) (hcont _) (hD _ _) hab hlt
      exact absurd (hnb (x, b.2) hb) (not_le.2 hx)
  have hΦm : Φ (max a.2 b.2) ≤ 0 := by linarith
  have hm0 : max a.2 b.2 = 0 := by
    rcases hmax.lt_or_eq with h | h
    · exact absurd (hΦ _ h) (not_lt.2 hΦm)
    · exact h.symm
  have hsum0 : hxProfit Φ D pw a b + hxProfit Φ D pw b a = 0 := by
    rw [hsum, heq, hm0, hΦ0]; ring
  exact ⟨heq, by rw [heq, hm0, hΦ0]; simp, hm0, by linarith, by linarith⟩

/-- **Claim** (Tirole, §4.3.2, p. 183), instance of the hypotheses of `claim_4_3_2_a`:
`Φ(s) = s` and `D(p, s̄) = e^{s̄ − p}`. -/
theorem claim_4_3_2_a_instance (pw : ℝ) :
    (id 0 : ℝ) = 0 ∧ (∀ s : ℝ, 0 < s → 0 < id s) ∧ (∀ p s : ℝ, 0 < Real.exp (s - p)) ∧
    (∀ s : ℝ, Continuous fun p => Real.exp (s - p)) ∧
    ∀ a b, IsHXNash id (fun p s => Real.exp (s - p)) pw a b → max a.2 b.2 = 0 := by
  have h := claim_4_3_2_a (Φ := id) (D := fun p s => Real.exp (s - p)) (pw := pw) rfl
    (fun s hs => hs) (fun p s => Real.exp_pos _) (fun s => by fun_prop)
  exact ⟨rfl, fun s hs => hs, fun p s => Real.exp_pos _, fun s => by fun_prop,
    fun a b hn => (h.2 a b hn).2.2.1⟩

/-! ### §4.3.5 Dealer cartels (pp. 184-185) -/

/-- A Bertrand demand (MWG's `IsBertrandDemand`) is integrable on every `(p, ∞)`. -/
theorem ccr_bertrand_integrableOn {x : ℝ → ℝ} {pbar : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (p : ℝ) :
    MeasureTheory.IntegrableOn x (Set.Ioi p) := by
  set M := max p pbar
  have h1 : MeasureTheory.IntegrableOn x (Set.Icc p M) := hx.cont.integrableOn_Icc
  have h2 : MeasureTheory.IntegrableOn x (Set.Ioi M) :=
    (MeasureTheory.integrableOn_zero (s := Set.Ioi M)).congr_fun (fun u hu =>
      (hx.zero u (le_trans (le_max_right p pbar) (le_of_lt hu))).symm) measurableSet_Ioi
  refine (h1.union h2).mono_set fun u hu => ?_
  rcases le_or_gt u M with h | h
  · exact Or.inl ⟨le_of_lt hu, h⟩
  · exact Or.inr h

/-- **Claim** (Tirole, §4.3.5, pp. 184-185), Bertrand: retailers buying at the competitive
price `p_w = c` and competing on the final price set `p = c` and make no profit. This is MWG's
Proposition 12.C.1 (`MWG.MarketPower.proposition_12_C_1`), imported: the unique Nash
equilibrium of the Bertrand duopoly is `p₁ = p₂ = c`, where each earns zero. -/
theorem claim_4_3_5_a_bertrand {x : ℝ → ℝ} {pbar c : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hc : 0 < c) (hxc : 0 < x c) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (MWG.MarketPower.bertrandGame (Fin 2) x c)
      (fun _ => c) ∧
    (∀ p : Fin 2 → ℝ, MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) x c) p → p = fun _ => c) ∧
    ∀ j : Fin 2, MWG.MarketPower.bertrandProfit x c (fun _ => c) j = 0 := by
  obtain ⟨h1, h2⟩ := MWG.MarketPower.proposition_12_C_1 hx hc hxc
  exact ⟨h1, h2, fun j => by simp [MWG.MarketPower.bertrandProfit]⟩

/-- **Claim** (Tirole, §4.3.5, p. 185). Retailer-imposed restraints lower welfare as monopoly
pricing does: total surplus `∫_p^∞ D + (p − c)D(p)` is STRICTLY decreasing in the retail price
above marginal cost (for a Bertrand demand, as long as demand is positive at the higher
price), while the cartel profit `(p₀ − c)D(p₀)` of RPM at `p₀ > c` is positive. -/
theorem claim_4_3_5_a {x : ℝ → ℝ} {pbar c p p' : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hcp : c ≤ p) (hpp : p < p')
    (hpos : 0 < x p') :
    welfareAt c x p' < welfareAt c x p ∧ 0 < (p' - c) * x p' := by
  have hint := ccr_bertrand_integrableOn hx p
  have hCS : consumerSurplusAt x p - consumerSurplusAt x p' = ∫ u in p..p', x u :=
    intervalIntegral.integral_Ioi_sub_Ioi hint hpp.le
  have hI : ∫ u in p..p', (x u - x p') = (∫ u in p..p', x u) - (p' - p) * x p' := by
    rw [intervalIntegral.integral_sub (hx.cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hJ : 0 < ∫ u in p..p', (x u - x p') :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hx.cont.sub continuous_const).intervalIntegrable _ _)
      (fun u hu => sub_pos.2 (hx.strictAnti u p' hu.2 hpos)) hpp
  have hxp : x p' < x p := hx.strictAnti p p' hpp hpos
  have hprod : 0 ≤ (p - c) * (x p - x p') := mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, mul_pos (by linarith) hpos⟩
  unfold welfareAt aggregateProfit
  nlinarith

/-- **Claim** (Tirole, §4.3.5, pp. 184-185), instance: with MWG's linear Bertrand demand
`max{0, 1 − p}` and `c = 1/4`, Bertrand pricing gives `p = c` with zero profits, while RPM at
`p₀ = 1/2` yields a positive cartel profit and strictly lower welfare. -/
theorem claim_4_3_5_a_instance :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) (MWG.MarketPower.bcLinDemand 1) (1 / 4))
      (fun _ => 1 / 4) ∧
    welfareAt (1 / 4) (MWG.MarketPower.bcLinDemand 1) (1 / 2) <
      welfareAt (1 / 4) (MWG.MarketPower.bcLinDemand 1) (1 / 4) ∧
    0 < (1 / 2 - 1 / 4) * MWG.MarketPower.bcLinDemand 1 (1 / 2) := by
  have hx := MWG.MarketPower.bcLinDemand_isBertrand 1
  have hpos : ∀ q : ℝ, q < 1 → 0 < MWG.MarketPower.bcLinDemand 1 q := fun q hq => by
    simp only [MWG.MarketPower.bcLinDemand]; exact lt_max_of_lt_right (by linarith)
  exact ⟨(claim_4_3_5_a_bertrand hx (by norm_num) (hpos _ (by norm_num))).1,
    claim_4_3_5_a hx le_rfl (by norm_num) (hpos _ (by norm_num))⟩

end TIO.VerticalControl
