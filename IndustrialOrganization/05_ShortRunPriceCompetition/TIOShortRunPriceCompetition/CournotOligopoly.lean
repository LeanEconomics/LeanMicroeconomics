/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.StrategicInteraction
import MWGMarketPower.CournotCosts
import TIOMonopoly.Pricing
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Traditional Cournot analysis

Tirole, *The Theory of Industrial Organization*, §5.4, pp. 218-221.

Two firms choose quantities `qᵢ ≥ 0` simultaneously. Firm `i` earns the exact Cournot form
`Πⁱ(qᵢ, qⱼ) = qᵢ P(qᵢ + qⱼ) − Cᵢ(qᵢ)` (`courProfit`); `IsCourBR` is a best response among
nonnegative quantities and `IsCourEqm` a Cournot (Nash) equilibrium. Bridges:
`courEqm_iff_genNE` identifies `IsCourEqm` with MWG's `IsCournotGenNE` for two firms,
`courEqm_iff_NE` with MWG's `IsCournotNE` under a common constant marginal cost, and
`courBR_iff_residualMonopoly` identifies a best response with MWG's `IsMonopolyOptimum` on the
residual demand `P(· + qⱼ)`.

* Marginal profit `Πⁱᵢ` (`courMarg`), first-order condition `eq_5_5`, second derivatives
  `eq_5_7`, `eq_5_8` (and jointly `cour_hasFDerivAt_marg`); reaction curve `eq_5_4`;
  `claim_5_4_a`: with strategic substitutes the reaction curve slopes downward.
* `claim_5_4_b`, `footnote_5_14`: the negative externality (industry-optimal first-order
  condition); `claim_5_4_c` (price below the monopoly price; symmetric constant cost via MWG's
  Proposition 12.C.2, and `claim_5_4_c_linear` for the asymmetric linear model);
  `claim_5_4_d`, `claim_5_4_d_symmetric`: aggregate profit below the monopoly profit.
* `claim_5_4_e`, `claim_5_4_f`: marginal costs are not equalised (except when `q₁ = q₂`) and
  industry cost is not minimised; `eq_5_6` the Lerner formula, `claim_5_4_g`: positive Lerner
  index and social inefficiency; `claim_5_4_h`: sufficient conditions for concavity and
  strategic substitutes.
* The linear model `P(Q) = 1 − Q`, `Cᵢ = cᵢqᵢ`: reaction functions `claim_5_4_i`, the unique
  Cournot equilibrium and profits `claim_5_4_j`, comparative statics `claim_5_4_k`.
* General comparative statics: `claim_5_4_l` (downward-sloping reaction curves plus the
  stability condition), `footnote_5_15`, `claim_5_4_m` (a higher marginal cost shifts the
  reaction curve down: a monopoly on residual demand, via `TIO.Monopoly.costDiff_strictMonoOn`),
  `figure_5_6`.
* `n` firms: `eq_5_9`, `claim_5_4_n` (Lerner), the symmetric linear model `eq_5_10`-`eq_5_13`
  (MWG's Exercise 12.C.7), `claim_5_4_o` (price, profit and aggregate profit fall with `n`; the
  price tends to `c`).

Departures (see `docs/corrections.md`): the elasticity in (5.6) is printed as `−(P'/P)Q`, which is
its inverse; `eq_5_6` uses `ε = −P/(P'Q)` (TIOMonopoly's `elasticity` of the demand `P⁻¹`) and
`eq_5_6_printed_false` refutes the printed form. The italic claims of p. 219 are proved in the
precise forms stated in the docstrings.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower Filter Topology

/-! ### The model (p. 218) -/

/-- **The exact Cournot form** (Tirole, §5.4, p. 218): `Πⁱ(qᵢ, qⱼ) = qᵢP(qᵢ + qⱼ) − Cᵢ(qᵢ)`. -/
def courProfit (P C : ℝ → ℝ) (qi qj : ℝ) : ℝ := qi * P (qi + qj) - C qi

/-- `qi ≥ 0` is a best response, among nonnegative quantities, to the rival quantity `qj`. -/
def IsCourBR (P C : ℝ → ℝ) (qj qi : ℝ) : Prop :=
  0 ≤ qi ∧ ∀ y, 0 ≤ y → courProfit P C y qj ≤ courProfit P C qi qj

/-- **Cournot equilibrium** (Tirole, §5.4, p. 218): each quantity is a best response to the
other. -/
def IsCourEqm (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) : Prop :=
  IsCourBR P C₁ q₂ q₁ ∧ IsCourBR P C₂ q₁ q₂

/-- The marginal profit `Πⁱᵢ = P(qᵢ + qⱼ) − Cᵢ'(qᵢ) + qᵢP'(qᵢ + qⱼ)` (Tirole, (5.5)). -/
def courMarg (P P' C' : ℝ → ℝ) (qi qj : ℝ) : ℝ := P (qi + qj) - C' qi + qi * P' (qi + qj)

/-- Industry (joint) profit `Π¹ + Π²`. -/
def courIndustry (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) : ℝ :=
  courProfit P C₁ q₁ q₂ + courProfit P C₂ q₂ q₁

/-- Total surplus: gross consumer utility `∫₀^Q P` (TIOMonopoly's `grossUtility`) minus the
production costs. -/
noncomputable def courWelfare (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) : ℝ :=
  TIO.Monopoly.grossUtility P (q₁ + q₂) - C₁ q₁ - C₂ q₂

/-- Bridge to MWG: firm `i`'s best response to `qⱼ` is a monopoly optimum (MWG's
`IsMonopolyOptimum`) on the residual inverse demand `P(· + qⱼ)` (Tirole, p. 220). -/
theorem courBR_iff_residualMonopoly (P C : ℝ → ℝ) (qj qi : ℝ) :
    IsCourBR P C qj qi ↔ IsMonopolyOptimum (fun q => P (q + qj)) C qi := by
  have h : ∀ y, courProfit P C y qj = monopolyProfit (fun q => P (q + qj)) C y := fun y => by
    simp only [courProfit, monopolyProfit]; ring
  simp only [IsCourBR, IsMonopolyOptimum, h]

/-- Bridge to MWG: a Cournot equilibrium of the two-firm exact form is a Nash equilibrium
`IsCournotGenNE` of MWG's Cournot game with cost functions `![C₁, C₂]`. -/
theorem courEqm_iff_genNE (P C₁ C₂ : ℝ → ℝ) (q₁ q₂ : ℝ) :
    IsCourEqm P C₁ C₂ q₁ q₂ ↔ IsCournotGenNE P ![C₁, C₂] ![q₁, q₂] := by
  have e0 : ∀ y, cournotGenProfit P ![C₁, C₂] (Function.update ![q₁, q₂] 0 y) 0 =
      courProfit P C₁ y q₂ := fun y => by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two]; ring
  have e1 : ∀ y, cournotGenProfit P ![C₁, C₂] (Function.update ![q₁, q₂] 1 y) 1 =
      courProfit P C₂ y q₁ := fun y => by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  have f0 : cournotGenProfit P ![C₁, C₂] ![q₁, q₂] 0 = courProfit P C₁ q₁ q₂ := by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two]; ring
  have f1 : cournotGenProfit P ![C₁, C₂] ![q₁, q₂] 1 = courProfit P C₂ q₂ q₁ := by
    simp [cournotGenProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  constructor
  · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    refine ⟨fun j => by fin_cases j <;> simp [h1, h2], fun j y hy => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta]; rw [e0, f0]; exact h1' y hy
    · simp only [Fin.mk_one]; rw [e1, f1]; exact h2' y hy
  · rintro ⟨hnn, hbr⟩
    refine ⟨⟨by simpa using hnn 0, fun y hy => ?_⟩, ⟨by simpa using hnn 1, fun y hy => ?_⟩⟩
    · rw [← e0, ← f0]; exact hbr 0 y hy
    · rw [← e1, ← f1]; exact hbr 1 y hy

/-- Bridge to MWG: with a common constant marginal cost `c`, a Cournot equilibrium is MWG's
`IsCournotNE` for two firms. -/
theorem courEqm_iff_NE (P : ℝ → ℝ) (c q₁ q₂ : ℝ) :
    IsCourEqm P (fun z => c * z) (fun z => c * z) q₁ q₂ ↔ IsCournotNE P c ![q₁, q₂] := by
  have e0 : ∀ y, cournotProfit P c (Function.update ![q₁, q₂] 0 y) 0 =
      courProfit P (fun z => c * z) y q₂ := fun y => by
    simp [cournotProfit, courProfit, Fin.sum_univ_two]; ring
  have e1 : ∀ y, cournotProfit P c (Function.update ![q₁, q₂] 1 y) 1 =
      courProfit P (fun z => c * z) y q₁ := fun y => by
    simp [cournotProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  have f0 : cournotProfit P c ![q₁, q₂] 0 = courProfit P (fun z => c * z) q₁ q₂ := by
    simp [cournotProfit, courProfit, Fin.sum_univ_two]; ring
  have f1 : cournotProfit P c ![q₁, q₂] 1 = courProfit P (fun z => c * z) q₂ q₁ := by
    simp [cournotProfit, courProfit, Fin.sum_univ_two, add_comm]; ring
  constructor
  · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    refine ⟨fun j => by fin_cases j <;> simp [h1, h2], fun j y hy => ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta]; rw [e0, f0]; exact h1' y hy
    · simp only [Fin.mk_one]; rw [e1, f1]; exact h2' y hy
  · rintro ⟨hnn, hbr⟩
    refine ⟨⟨by simpa using hnn 0, fun y hy => ?_⟩, ⟨by simpa using hnn 1, fun y hy => ?_⟩⟩
    · rw [← e0, ← f0]; exact hbr 0 y hy
    · rw [← e1, ← f1]; exact hbr 1 y hy

/-! ### Derivatives: (5.5), (5.7), (5.8) -/

/-- The derivative of the exact Cournot profit in the own quantity is `courMarg`. -/
theorem cour_hasDerivAt_profit {P P' C C' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ y, HasDerivAt C (C' y) y) (y b : ℝ) :
    HasDerivAt (fun x => courProfit P C x b) (courMarg P P' C' y b) y := by
  have h2 := (hP (y + b)).comp y ((hasDerivAt_id y).add_const b)
  exact (((hasDerivAt_id y).mul h2).sub (hC y)).congr_deriv (by simp [courMarg]; ring)

/-- **Equation (5.7)** (Tirole, §5.4, p. 219): `Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ''`. -/
theorem eq_5_7 {P P' P'' C' C'' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC' : ∀ y, HasDerivAt C' (C'' y) y) (y b : ℝ) :
    HasDerivAt (fun x => courMarg P P' C' x b) (2 * P' (y + b) + y * P'' (y + b) - C'' y) y := by
  have hs := (hasDerivAt_id y).add_const b
  have h1 := (hP (y + b)).comp y hs
  have h2 := (hP' (y + b)).comp y hs
  exact ((h1.sub (hC' y)).add ((hasDerivAt_id y).mul h2)).congr_deriv (by simp; ring)

/-- **Equation (5.8)** (Tirole, §5.4, p. 219): `Πⁱᵢⱼ = P' + qᵢP''`. -/
theorem eq_5_8 {P P' P'' C' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (q b : ℝ) :
    HasDerivAt (fun x => courMarg P P' C' q x) (P' (q + b) + q * P'' (q + b)) b := by
  have hs := (hasDerivAt_id b).const_add q
  have h1 := (hP (q + b)).comp b hs
  have h2 := ((hP' (q + b)).comp b hs).const_mul q
  exact ((h1.sub_const (C' q)).add h2).congr_deriv (by simp)

/-- The joint derivative of the marginal profit `Πⁱᵢ(qᵢ, qⱼ)`, with partials (5.7) and (5.8). -/
theorem cour_hasFDerivAt_marg {P P' P'' C' C'' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC' : ∀ y, HasDerivAt C' (C'' y) y) (q b : ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => courMarg P P' C' z.1 z.2)
      ((2 * P' (q + b) + q * P'' (q + b) - C'' q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (P' (q + b) + q * P'' (q + b)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, b) := by
  have hs : HasFDerivAt (fun z : ℝ × ℝ => z.1 + z.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (q, b) :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have h1 := (hP (q + b)).comp_hasFDerivAt (q, b) hs
  have h2 := (hC' q).comp_hasFDerivAt (q, b) (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, b)))
  have h3 := (hP' (q + b)).comp_hasFDerivAt (q, b) hs
  have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, b))).mul h3
  refine ((h1.sub h2).add h4).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z => ?_
  simp [smul_eq_mul]
  ring

/-! ### The reaction curve (5.4) and the first-order condition (5.5) (p. 218) -/

/-- **Equation (5.5)** (Tirole, §5.4, p. 218): the first-order condition for the exact Cournot
form. In a Cournot equilibrium a producing firm (`qᵢ > 0`) satisfies
`Πⁱᵢ = P(qᵢ + qⱼ) − Cᵢ'(qᵢ) + qᵢP'(qᵢ + qⱼ) = 0`. -/
theorem eq_5_5 {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) :
    (0 < q₁ → courMarg P P' C₁' q₁ q₂ = 0) ∧ (0 < q₂ → courMarg P P' C₂' q₂ q₁ = 0) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have hmax : IsLocalMax (fun x => courProfit P C₁ x q₂) q₁ := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact h.1.2 y (le_of_lt hy)
    exact hmax.hasDerivAt_eq_zero (cour_hasDerivAt_profit hP hC₁ q₁ q₂)
  · have hmax : IsLocalMax (fun x => courProfit P C₂ x q₁) q₂ := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact h.2.2 y (le_of_lt hy)
    exact hmax.hasDerivAt_eq_zero (cour_hasDerivAt_profit hP hC₂ q₂ q₁)

/-- **Equation (5.4)** (Tirole, §5.4, p. 218), via `introII_eq_4`. If `Πⁱ` is strictly concave in
`qᵢ` (`Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ'' < 0` everywhere) and `Rᵢ` solves `Πⁱᵢ(Rᵢ(qⱼ), qⱼ) = 0`, then
`Rᵢ(qⱼ)` is the unique maximiser of `Πⁱ(·, qⱼ)` over all quantities; when `Rᵢ(qⱼ) ≥ 0` it is the
unique best response among nonnegative quantities. -/
theorem eq_5_4 {P P' P'' C C' C'' R : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC : ∀ y, HasDerivAt C (C' y) y)
    (hC' : ∀ y, HasDerivAt C' (C'' y) y)
    (hconc : ∀ x b, 2 * P' (x + b) + x * P'' (x + b) - C'' x < 0)
    (hR : ∀ b, courMarg P P' C' (R b) b = 0) (b : ℝ) :
    (∀ y, courProfit P C y b ≤ courProfit P C (R b) b) ∧
      (∀ a, (∀ y, courProfit P C y b ≤ courProfit P C a b) → a = R b) ∧
      (0 ≤ R b → IsCourBR P C b (R b) ∧ ∀ a, IsCourBR P C b a → a = R b) := by
  obtain ⟨h1, h2⟩ := introII_eq_4 (P := fun y b => courProfit P C y b)
    (D := fun x b => courMarg P P' C' x b)
    (D₁₁ := fun x b => 2 * P' (x + b) + x * P'' (x + b) - C'' x)
    (fun x b => cour_hasDerivAt_profit hP hC x b) (fun x b => eq_5_7 hP hP' hC' x b) hconc hR b
  refine ⟨h1, h2, fun h0 => ⟨⟨h0, fun y _ => h1 y⟩, fun a ha => h2 a fun y => ?_⟩⟩
  rcases le_total 0 y with hy | hy
  · exact ha.2 y hy
  · exact (h1 y).trans (ha.2 (R b) h0)

/-- **Claim** (Tirole, §5.4, p. 218): if firm `i`'s marginal profit decreases with the rival's
quantity (strategic substitutes, `Πⁱᵢⱼ = P' + qᵢP'' < 0`), the reaction function is downward
sloping. Hypotheses: those of `eq_5_4` and a differentiable reaction function; the proof is
`footnote_introII_4` with the joint derivative `cour_hasFDerivAt_marg`. -/
theorem claim_5_4_a {P P' P'' C' C'' R R' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q) (hC' : ∀ y, HasDerivAt C' (C'' y) y)
    (hconc : ∀ x b, 2 * P' (x + b) + x * P'' (x + b) - C'' x < 0)
    (hR4 : ∀ b, courMarg P P' C' (R b) b = 0) (hR : ∀ b, HasDerivAt R (R' b) b)
    (hsub : StrategicSubstitutes fun x b => P' (x + b) + x * P'' (x + b)) : StrictAnti R :=
  (footnote_introII_4 (D := fun x b => courMarg P P' C' x b)
    (D₁₁ := fun x b => 2 * P' (x + b) + x * P'' (x + b) - C'' x)
    (D₁₂ := fun x b => P' (x + b) + x * P'' (x + b)) hR4
    (fun b => cour_hasFDerivAt_marg hP hP' hC' (R b) b) hR hconc).2 hsub

/-- The linear model `P(Q) = 1 − Q`, `C(q) = cq` satisfies every hypothesis of `eq_5_4` and
`claim_5_4_a`, with `R(b) = (1 − b − c)/2`. -/
theorem claim_5_4_a_instance (c : ℝ) :
    (∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q) ∧
    (∀ Q, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) ((fun _ => (0 : ℝ)) Q) Q) ∧
    (∀ y, HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) y) y) ∧
    (∀ y, HasDerivAt (fun _ : ℝ => c) ((fun _ => (0 : ℝ)) y) y) ∧
    (∀ x b : ℝ, 2 * (fun _ => (-1 : ℝ)) (x + b) + x * (fun _ => (0 : ℝ)) (x + b) -
      (fun _ => (0 : ℝ)) x < 0) ∧
    (∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0) ∧
    StrictAnti fun b : ℝ => (1 - b - c) / 2 := by
  have hP : ∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q := fun Q => by
    simpa using (hasDerivAt_id Q).const_sub 1
  have hP' : ∀ Q, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) ((fun _ => (0 : ℝ)) Q) Q :=
    fun Q => hasDerivAt_const Q _
  have hC : ∀ y, HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) y) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul c
  have hC' : ∀ y, HasDerivAt (fun _ : ℝ => c) ((fun _ => (0 : ℝ)) y) y :=
    fun y => hasDerivAt_const y _
  have hconc : ∀ x b : ℝ, 2 * (fun _ => (-1 : ℝ)) (x + b) + x * (fun _ => (0 : ℝ)) (x + b) -
      (fun _ => (0 : ℝ)) x < 0 := fun _ _ => by norm_num
  have hR4 : ∀ b, courMarg (fun Q => 1 - Q) (fun _ => -1) (fun _ => c) ((1 - b - c) / 2) b = 0 :=
    fun b => by simp only [courMarg]; ring
  refine ⟨hP, hP', hC, hC', hconc, hR4, ?_⟩
  have hR : ∀ b : ℝ, HasDerivAt (fun b : ℝ => (1 - b - c) / 2) ((fun _ => (-1 / 2 : ℝ)) b) b :=
    fun b => by
      have := (((hasDerivAt_id b).const_sub 1).sub_const c).div_const 2
      simpa using this
  exact claim_5_4_a hP hP' hC' hconc hR4 hR fun _ _ => by norm_num

/-! ### The negative externality and its consequences (p. 219) -/

/-- If `f'(x) = d < 0`, then within `δ` to the left of `x` there is a point with a strictly
larger value. -/
theorem cour_exists_left {f : ℝ → ℝ} {d x δ : ℝ} (hf : HasDerivAt f d x) (hd : d < 0)
    (hδ : 0 < δ) : ∃ y, x - δ < y ∧ y < x ∧ f x < f y := by
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds hd)
  have hsub : Set.Iio x ⊆ {x}ᶜ := fun y hy => ne_of_lt hy
  have hl : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 := nhdsWithin_mono x hsub hsl
  obtain ⟨y, hy, hyI⟩ := (hl.and (Ioo_mem_nhdsLT (show x - δ < x by linarith))).exists
  rw [slope_def_field] at hy
  have hneg : y - x < 0 := by linarith [hyI.2]
  have := (div_neg_iff.1 hy)
  refine ⟨y, hyI.1, hyI.2, ?_⟩
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- If `f'(x) = d > 0`, then within `δ` to the right of `x` there is a point with a strictly
larger value. -/
theorem cour_exists_right {f : ℝ → ℝ} {d x δ : ℝ} (hf : HasDerivAt f d x) (hd : 0 < d)
    (hδ : 0 < δ) : ∃ y, x < y ∧ y < x + δ ∧ f x < f y := by
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  have hsub : Set.Ioi x ⊆ {x}ᶜ := fun y hy => ne_of_gt hy
  have hl : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y := nhdsWithin_mono x hsub hsl
  obtain ⟨y, hy, hyI⟩ := (hl.and (Ioo_mem_nhdsGT (show x < x + δ by linarith))).exists
  rw [slope_def_field] at hy
  have hpos : 0 < y - x := by linarith [hyI.1]
  refine ⟨y, hyI.1, hyI.2, ?_⟩
  have := (div_pos_iff_of_pos_right hpos).1 hy
  linarith

/-- The derivative of industry profit in firm 1's quantity:
`P(Q) − C₁'(q₁) + (q₁ + q₂)P'(Q)`. -/
theorem cour_hasDerivAt_industry {P P' C₁ C₁' : ℝ → ℝ} (C₂ : ℝ → ℝ)
    (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (y q₂ : ℝ) :
    HasDerivAt (fun x => courIndustry P C₁ C₂ x q₂)
      (P (y + q₂) - C₁' y + (y + q₂) * P' (y + q₂)) y := by
  have h1 := cour_hasDerivAt_profit hP hC₁ y q₂
  have h2 := ((hP (q₂ + y)).comp y ((hasDerivAt_id y).const_add q₂)).const_mul q₂
  refine (h1.add (h2.sub_const (C₂ q₂))).congr_deriv ?_
  simp only [courMarg]
  rw [add_comm q₂ y]
  ring

/-- **Footnote 14** (Tirole, §5.4, p. 219). The industry-optimal first-order condition is (5.5)
with `qᵢP'` replaced by `(qᵢ + qⱼ)P'`: if `q₁ > 0` maximises industry profit `Π¹ + Π²` given `q₂`
(over `q₁ ≥ 0`), then `P(Q) − C₁'(q₁) + (q₁ + q₂)P'(Q) = 0`. -/
theorem footnote_5_14 {P P' C₁ C₁' : ℝ → ℝ} (C₂ : ℝ → ℝ) (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) {q₁ q₂ : ℝ} (hq : 0 < q₁)
    (hopt : ∀ y, 0 ≤ y → courIndustry P C₁ C₂ y q₂ ≤ courIndustry P C₁ C₂ q₁ q₂) :
    P (q₁ + q₂) - C₁' q₁ + (q₁ + q₂) * P' (q₁ + q₂) = 0 := by
  have hmax : IsLocalMax (fun x => courIndustry P C₁ C₂ x q₂) q₁ := by
    filter_upwards [Ioi_mem_nhds hq] with y hy
    exact hopt y (le_of_lt hy)
  exact hmax.hasDerivAt_eq_zero (cour_hasDerivAt_industry C₂ hP hC₁ q₁ q₂)

/-- **Claim** (Tirole, §5.4, p. 219): the negative externality. At a Cournot equilibrium with
`q₁, q₂ > 0` and `P'(Q) < 0`, the derivative of industry profit in `q₁` is `q₂P'(Q) < 0`: firm 1
ignores the effect of its output on its rival's revenue, so it produces more than is optimal
from the industry's point of view; a small reduction of `q₁` strictly raises industry
profit. -/
theorem claim_5_4_b {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP' : P' (q₁ + q₂) < 0) :
    HasDerivAt (fun x => courIndustry P C₁ C₂ x q₂) (q₂ * P' (q₁ + q₂)) q₁ ∧
      q₂ * P' (q₁ + q₂) < 0 ∧
      ∃ y, 0 < y ∧ y < q₁ ∧ courIndustry P C₁ C₂ q₁ q₂ < courIndustry P C₁ C₂ y q₂ := by
  have h5 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  have hd := cour_hasDerivAt_industry C₂ hP hC₁ q₁ q₂
  have heq : P (q₁ + q₂) - C₁' q₁ + (q₁ + q₂) * P' (q₁ + q₂) = q₂ * P' (q₁ + q₂) := by
    simp only [courMarg] at h5; linarith
  rw [heq] at hd
  have hneg : q₂ * P' (q₁ + q₂) < 0 := mul_neg_of_pos_of_neg hq₂ hP'
  obtain ⟨y, hy1, hy2, hy3⟩ := cour_exists_left hd hneg hq₁
  exact ⟨hd, hneg, y, by linarith, hy2, hy3⟩

/-- **Claim** (Tirole, §5.4, p. 219, italic): the aggregate profit is lower than the monopoly
profit. At a Cournot equilibrium with `q₁, q₂ > 0` and `P'(Q) < 0`, the Cournot industry profit
is strictly below the industry profit of any joint (multi-plant monopoly) optimum `(m₁, m₂)`. -/
theorem claim_5_4_d {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hP' : P' (q₁ + q₂) < 0)
    {m₁ m₂ : ℝ}
    (hm : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → courIndustry P C₁ C₂ y₁ y₂ ≤ courIndustry P C₁ C₂ m₁ m₂) :
    courIndustry P C₁ C₂ q₁ q₂ < courIndustry P C₁ C₂ m₁ m₂ := by
  obtain ⟨-, -, y, hy, -, hlt⟩ := claim_5_4_b hP hC₁ hC₂ h hq₁ hq₂ hP'
  exact hlt.trans_le (hm y q₂ hy.le hq₂.le)

/-- **Claim** (Tirole, §5.4, p. 219, italic), with a common constant marginal cost `c`: the
Cournot industry profit is strictly below the monopoly profit `P(qᵐ)qᵐ − cqᵐ` of any monopoly
optimum `qᵐ` in MWG's sense (`IsMonopolyOptimum`). -/
theorem claim_5_4_d_symmetric {P P' : ℝ → ℝ} {c : ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    {q₁ q₂ : ℝ} (h : IsCourEqm P (fun z => c * z) (fun z => c * z) q₁ q₂) (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hP' : P' (q₁ + q₂) < 0) {qm : ℝ}
    (hqm : IsMonopolyOptimum P (fun z => c * z) qm) :
    courIndustry P (fun z => c * z) (fun z => c * z) q₁ q₂ <
      monopolyProfit P (fun z => c * z) qm := by
  have hC : ∀ y, HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) y) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul c
  have hj : ∀ y₁ y₂, courIndustry P (fun z => c * z) (fun z => c * z) y₁ y₂ =
      monopolyProfit P (fun z => c * z) (y₁ + y₂) := fun y₁ y₂ => by
    simp only [courIndustry, courProfit, monopolyProfit]; rw [add_comm y₂ y₁]; ring
  obtain ⟨-, -, y, hy, -, hlt⟩ := claim_5_4_b hP hC hC h hq₁ hq₂ hP'
  simp only [hj] at hlt ⊢
  exact hlt.trans_le (hqm.2 _ (by linarith))

/-- **Claim** (Tirole, §5.4, p. 219, italic): the market price is lower than the monopoly
price. With a common constant marginal cost `c`, `P' < 0` on `[0, ∞)` and `P(0) > c`, the Cournot
price lies strictly between `c` and the monopoly price `P(qᵐ)`, for every monopoly optimum
`qᵐ`. This is MWG's Proposition 12.C.2 (`proposition_12_C_2`), through `courEqm_iff_NE`. -/
theorem claim_5_4_c {P P' : ℝ → ℝ} {c : ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hP' : ∀ z, 0 ≤ z → P' z < 0) (hP0 : c < P 0) {q₁ q₂ : ℝ}
    (h : IsCourEqm P (fun z => c * z) (fun z => c * z) q₁ q₂) {qm : ℝ}
    (hqm : IsMonopolyOptimum P (fun z => c * z) qm) :
    c < P (q₁ + q₂) ∧ P (q₁ + q₂) < P qm := by
  have := proposition_12_C_2 (fun z _ => (hP z).hasDerivWithinAt) hP' hP0
    ((courEqm_iff_NE P c q₁ q₂).1 h) hqm
  simpa using this

/-- **Claim** (Tirole, §5.4, p. 219): marginal costs are not equalised. At a Cournot
equilibrium with `q₁, q₂ > 0`, (5.5) gives `C₁'(q₁) − C₂'(q₂) = (q₁ − q₂)P'(Q)`; hence, if
`P'(Q) ≠ 0`, marginal costs are equal iff `q₁ = q₂` (the symmetric case). -/
theorem claim_5_4_e {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    C₁' q₁ - C₂' q₂ = (q₁ - q₂) * P' (q₁ + q₂) ∧
      (P' (q₁ + q₂) ≠ 0 → (C₁' q₁ = C₂' q₂ ↔ q₁ = q₂)) := by
  have h1 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  have h2 := (eq_5_5 hP hC₁ hC₂ h).2 hq₂
  simp only [courMarg] at h1 h2
  rw [add_comm q₂ q₁] at h2
  have key : C₁' q₁ - C₂' q₂ = (q₁ - q₂) * P' (q₁ + q₂) := by linarith
  refine ⟨key, fun hne => ⟨fun he => ?_, fun he => ?_⟩⟩
  · have : (q₁ - q₂) * P' (q₁ + q₂) = 0 := by rw [← key, he, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hne
  · have : (q₁ - q₂) * P' (q₁ + q₂) = 0 := by rw [he, sub_self, zero_mul]
    linarith

/-- **Claim** (Tirole, §5.4, p. 219, italic): the industry's cost of production is not
minimised. At a Cournot equilibrium with `q₁, q₂ > 0`, `q₁ ≠ q₂` and `P'(Q) ≠ 0`, some
reallocation `(q₁ + t, q₂ − t)` of the same total output (with both quantities nonnegative) has a
strictly lower total cost. -/
theorem claim_5_4_f {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hne : q₁ ≠ q₂)
    (hP' : P' (q₁ + q₂) ≠ 0) :
    ∃ t, 0 ≤ q₁ + t ∧ 0 ≤ q₂ - t ∧ C₁ (q₁ + t) + C₂ (q₂ - t) < C₁ q₁ + C₂ q₂ := by
  obtain ⟨key, hiff⟩ := claim_5_4_e hP hC₁ hC₂ h hq₁ hq₂
  have hd0 : C₁' q₁ - C₂' q₂ ≠ 0 := fun h0 => hne ((hiff hP').1 (by linarith))
  set g : ℝ → ℝ := fun t => -(C₁ (q₁ + t) + C₂ (q₂ - t)) with hg
  have hg' : HasDerivAt g (-(C₁' q₁ - C₂' q₂)) 0 := by
    have a1 := (hC₁ (q₁ + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add q₁)
    have a2 := (hC₂ (q₂ - 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub q₂)
    exact (a1.add a2).neg.congr_deriv (by simp; ring)
  have hδ : 0 < min q₁ q₂ := lt_min hq₁ hq₂
  rcases lt_or_gt_of_ne hd0 with hlt | hgt
  · obtain ⟨t, ht1, ht2, ht3⟩ := cour_exists_right hg' (by linarith) hδ
    have := min_le_left q₁ q₂
    have := min_le_right q₁ q₂
    refine ⟨t, by linarith, by linarith, ?_⟩
    simp only [hg, add_zero, sub_zero] at ht3
    linarith
  · obtain ⟨t, ht1, ht2, ht3⟩ := cour_exists_left hg' (by linarith) hδ
    have := min_le_left q₁ q₂
    have := min_le_right q₁ q₂
    refine ⟨t, by linarith, by linarith, ?_⟩
    simp only [hg, add_zero, sub_zero] at ht3
    linarith

/-! ### The Lerner index (5.6) and inefficiency (p. 219) -/

/-- **Equation (5.6)** (Tirole, §5.4, p. 219), with the elasticity corrected. At a Cournot
equilibrium with `q₁ > 0`, `P(Q) ≠ 0` and `P'(Q) ≠ 0`, the Lerner index
`L₁ = (P − C₁')/P` equals the market share `α₁ = q₁/Q` over the price elasticity of demand
`ε = −P/(P'Q)`, which is TIOMonopoly's `elasticity` of the demand function `P⁻¹` at the price
`P(Q)` (demand slope `1/P'`). -/
theorem eq_5_6 {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hPne : P (q₁ + q₂) ≠ 0)
    (hP' : P' (q₁ + q₂) ≠ 0) :
    (P (q₁ + q₂) - C₁' q₁) / P (q₁ + q₂) =
      (q₁ / (q₁ + q₂)) /
        TIO.Monopoly.elasticity (1 / P' (q₁ + q₂)) (q₁ + q₂) (P (q₁ + q₂)) := by
  have h5 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  simp only [courMarg] at h5
  have hQ : q₁ + q₂ ≠ 0 := by linarith [h.2.1]
  have hfoc : P (q₁ + q₂) - C₁' q₁ = -(q₁ * P' (q₁ + q₂)) := by linarith
  unfold TIO.Monopoly.elasticity
  rw [hfoc]
  field_simp

/-- **Claim** (Tirole, §5.4, p. 219): the Lerner index is positive, so the Cournot equilibrium is
not socially efficient. At a Cournot equilibrium with `q₁ > 0`, `P'(Q) < 0` and `P(Q) > 0`:
`L₁ = (P − C₁')/P > 0`, and a small increase in `q₁` strictly raises total surplus
`∫₀^Q P − C₁(q₁) − C₂(q₂)` (`courWelfare`). -/
theorem claim_5_4_g {P P' C₁ C₂ C₁' C₂' : ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC₁ : ∀ y, HasDerivAt C₁ (C₁' y) y) (hC₂ : ∀ y, HasDerivAt C₂ (C₂' y) y) {q₁ q₂ : ℝ}
    (h : IsCourEqm P C₁ C₂ q₁ q₂) (hq₁ : 0 < q₁) (hP' : P' (q₁ + q₂) < 0)
    (hPpos : 0 < P (q₁ + q₂)) :
    0 < (P (q₁ + q₂) - C₁' q₁) / P (q₁ + q₂) ∧
      ∃ y, q₁ < y ∧ courWelfare P C₁ C₂ q₁ q₂ < courWelfare P C₁ C₂ y q₂ := by
  have h5 := (eq_5_5 hP hC₁ hC₂ h).1 hq₁
  simp only [courMarg] at h5
  have hgap : 0 < P (q₁ + q₂) - C₁' q₁ := by nlinarith [mul_neg_of_pos_of_neg hq₁ hP']
  refine ⟨div_pos hgap hPpos, ?_⟩
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun x => (hP x).continuousAt
  have hG := (hPc.integral_hasStrictDerivAt 0 (q₁ + q₂)).hasDerivAt.comp q₁
    ((hasDerivAt_id q₁).add_const q₂)
  have hW : HasDerivAt (fun x => courWelfare P C₁ C₂ x q₂) (P (q₁ + q₂) - C₁' q₁) q₁ :=
    ((hG.sub (hC₁ q₁)).sub_const (C₂ q₂)).congr_deriv (by simp)
  obtain ⟨y, hy, -, hlt⟩ := cour_exists_right hW hgap one_pos
  exact ⟨y, hy, hlt⟩

/-- **Claim** (Tirole, §5.4, p. 219): sufficient conditions for concavity and strategic
substitutes. If `P' < 0`, `C'' ≥ 0`, `P'' ≤ 0` and `qᵢ ≥ 0`, then `Πⁱᵢᵢ = 2P' + qᵢP'' − Cᵢ'' < 0`;
`P'' ≤ 0` (with `P' < 0`, `qᵢ ≥ 0`) alone gives `Πⁱᵢⱼ = P' + qᵢP'' < 0`. Both hold for linear
demand (`P'' = 0`) and constant returns (`C'' = 0`). -/
theorem claim_5_4_h {P' P'' C'' q : ℝ} (hP' : P' < 0) (hP'' : P'' ≤ 0) (hq : 0 ≤ q) :
    (0 ≤ C'' → 2 * P' + q * P'' - C'' < 0) ∧ P' + q * P'' < 0 ∧
      (2 * (-1 : ℝ) + q * 0 - 0 < 0 ∧ (-1 : ℝ) + q * 0 < 0) := by
  have : q * P'' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hP''
  exact ⟨fun hC => by linarith, by linarith, by norm_num, by norm_num⟩

/-! ### The linear model (pp. 219-220) -/

/-- **Claim** (Tirole, §5.4, p. 219): reaction functions in the linear model `P(Q) = 1 − Q`,
`Cᵢ(qᵢ) = cᵢqᵢ`. For `qⱼ ≥ 0` the unique best response is `max{0, (1 − qⱼ − cᵢ)/2}`, which is
`Rᵢ(qⱼ) = (1 − qⱼ − cᵢ)/2` whenever this is nonnegative. From MWG's `example_12_C_1_br`. -/
theorem claim_5_4_i (c : ℝ) {qj : ℝ} (hqj : 0 ≤ qj) :
    IsCourBR (fun Q => 1 - Q) (fun z => c * z) qj (max 0 ((1 - qj - c) / 2)) ∧
      (∀ y, IsCourBR (fun Q => 1 - Q) (fun z => c * z) qj y → y = max 0 ((1 - qj - c) / 2)) ∧
      (0 ≤ 1 - qj - c → max 0 ((1 - qj - c) / 2) = (1 - qj - c) / 2) := by
  obtain ⟨h0, hu⟩ := example_12_C_1_br (a := 1) (b := 1) (c := c) one_pos hqj
  have e : (1 - c - 1 * qj) / (2 * 1) = (1 - qj - c) / 2 := by ring
  rw [e] at h0 hu
  have hprof : ∀ y, courProfit (fun Q => 1 - Q) (fun z => c * z) y qj =
      (1 - 1 * (y + qj)) * y - c * y := fun y => by simp only [courProfit]; ring
  refine ⟨⟨h0, fun y hy => ?_⟩, fun y hy => ?_, fun h => max_eq_right (by linarith)⟩
  · rw [hprof, hprof]
    by_cases hyeq : y = max 0 ((1 - qj - c) / 2)
    · rw [hyeq]
    · exact (hu y hy hyeq).le
  · by_contra hne
    have h1 := hu y hy.1 hne
    have h2 := hy.2 _ h0
    rw [hprof, hprof] at h2
    linarith

/-- **Claim** (Tirole, §5.4, pp. 219-220): the Cournot equilibrium of the linear model. If
`1 − 2c₁ + c₂ > 0` and `1 − 2c₂ + c₁ > 0` (both firms produce), the unique Cournot equilibrium
is `qᵢ = (1 − 2cᵢ + cⱼ)/3`, with profits `Πⁱ = (1 − 2cᵢ + cⱼ)²/9`. -/
theorem claim_5_4_j {c₁ c₂ : ℝ} (h1 : 0 < 1 - 2 * c₁ + c₂) (h2 : 0 < 1 - 2 * c₂ + c₁) :
    IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z)
        ((1 - 2 * c₁ + c₂) / 3) ((1 - 2 * c₂ + c₁) / 3) ∧
      (∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) q₁ q₂ →
        q₁ = (1 - 2 * c₁ + c₂) / 3 ∧ q₂ = (1 - 2 * c₂ + c₁) / 3) ∧
      courProfit (fun Q => 1 - Q) (fun z => c₁ * z) ((1 - 2 * c₁ + c₂) / 3)
        ((1 - 2 * c₂ + c₁) / 3) = (1 - 2 * c₁ + c₂) ^ 2 / 9 ∧
      courProfit (fun Q => 1 - Q) (fun z => c₂ * z) ((1 - 2 * c₂ + c₁) / 3)
        ((1 - 2 * c₁ + c₂) / 3) = (1 - 2 * c₂ + c₁) ^ 2 / 9 := by
  refine ⟨⟨?_, ?_⟩, fun q₁ q₂ h => ?_, by simp only [courProfit]; ring,
    by simp only [courProfit]; ring⟩
  · have hb := (claim_5_4_i c₁ (qj := (1 - 2 * c₂ + c₁) / 3) (by positivity)).1
    have e : (1 - (1 - 2 * c₂ + c₁) / 3 - c₁) / 2 = (1 - 2 * c₁ + c₂) / 3 := by ring
    rwa [e, max_eq_right (by positivity)] at hb
  · have hb := (claim_5_4_i c₂ (qj := (1 - 2 * c₁ + c₂) / 3) (by positivity)).1
    have e : (1 - (1 - 2 * c₁ + c₂) / 3 - c₂) / 2 = (1 - 2 * c₂ + c₁) / 3 := by ring
    rwa [e, max_eq_right (by positivity)] at hb
  · have e1 := (claim_5_4_i c₁ h.2.1).2.1 q₁ h.1
    have e2 := (claim_5_4_i c₂ h.1.1).2.1 q₂ h.2
    rcases le_total ((1 - q₂ - c₁) / 2) 0 with a | a <;>
      rcases le_total ((1 - q₁ - c₂) / 2) 0 with b | b
    · rw [max_eq_left a] at e1; rw [max_eq_left b] at e2
      constructor <;> linarith
    · rw [max_eq_left a] at e1; rw [max_eq_right b] at e2
      constructor <;> linarith
    · rw [max_eq_right a] at e1; rw [max_eq_left b] at e2
      constructor <;> linarith
    · rw [max_eq_right a] at e1; rw [max_eq_right b] at e2
      constructor <;> linarith

/-- **Claim** (Tirole, §5.4, p. 220): in the linear model a firm's equilibrium output decreases
with its own marginal cost (slope `−2/3`) and increases with its rival's (slope `1/3`); on the
region where both firms produce, firm 1's profit `(1 − 2c₁ + c₂)²/9` falls and firm 2's profit
`(1 − 2c₂ + c₁)²/9` rises with `c₁`. -/
theorem claim_5_4_k (c₂ : ℝ) :
    StrictAnti (fun c₁ : ℝ => (1 - 2 * c₁ + c₂) / 3) ∧
      StrictMono (fun c₁ : ℝ => (1 - 2 * c₂ + c₁) / 3) ∧
      (∀ c₁, HasDerivAt (fun c : ℝ => (1 - 2 * c + c₂) / 3) (-2 / 3) c₁ ∧
        HasDerivAt (fun c : ℝ => (1 - 2 * c₂ + c) / 3) (1 / 3) c₁) ∧
      StrictAntiOn (fun c₁ : ℝ => (1 - 2 * c₁ + c₂) ^ 2 / 9) {c₁ | 0 < 1 - 2 * c₁ + c₂} ∧
      StrictMonoOn (fun c₁ : ℝ => (1 - 2 * c₂ + c₁) ^ 2 / 9) {c₁ | 0 < 1 - 2 * c₂ + c₁} := by
  refine ⟨fun a b hab => by simp only; linarith, fun a b hab => by simp only; linarith,
    fun c₁ => ⟨?_, ?_⟩, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · have := ((((hasDerivAt_id c₁).const_mul 2).const_sub 1).add_const c₂).div_const 3
    exact this.congr_deriv (by norm_num)
  · have := ((hasDerivAt_id c₁).const_add (1 - 2 * c₂)).div_const 3
    exact this.congr_deriv (by norm_num)
  · have ha' : 0 < 1 - 2 * a + c₂ := ha
    have hb' : 0 < 1 - 2 * b + c₂ := hb
    have : (1 - 2 * b + c₂) ^ 2 < (1 - 2 * a + c₂) ^ 2 := by nlinarith
    simp only
    linarith
  · have ha' : 0 < 1 - 2 * c₂ + a := ha
    have : (1 - 2 * c₂ + a) ^ 2 < (1 - 2 * c₂ + b) ^ 2 := by nlinarith
    simp only
    linarith

/-- **Claim** (Tirole, §5.4, p. 219, italic), the price comparison in the asymmetric linear
model. Let `c₁ ≤ c₂` and both firms produce in the Cournot equilibrium. Every joint
(multi-plant monopoly) optimum `(m₁, m₂) ≥ 0` charges `1 − (m₁ + m₂) = (1 + c₁)/2`, strictly above
the Cournot price `(1 + c₁ + c₂)/3`. -/
theorem claim_5_4_c_linear {c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂) (h1 : 0 < 1 - 2 * c₁ + c₂)
    (h2 : 0 < 1 - 2 * c₂ + c₁) {m₁ m₂ : ℝ} (hm₂ : 0 ≤ m₂)
    (hm : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ →
      courIndustry (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) y₁ y₂ ≤
        courIndustry (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) m₁ m₂) :
    1 - (m₁ + m₂) = (1 + c₁) / 2 ∧
      1 - ((1 - 2 * c₁ + c₂) / 3 + (1 - 2 * c₂ + c₁) / 3) < (1 + c₁) / 2 := by
  have hval := hm ((1 - c₁) / 2) 0 (by linarith) le_rfl
  simp only [courIndustry, courProfit] at hval
  have hsq : (m₁ + m₂ - (1 - c₁) / 2) ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right h12 hm₂]
  have h0 : m₁ + m₂ - (1 - c₁) / 2 = 0 :=
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  refine ⟨by linarith, by linarith⟩

/-- **Equation (5.6), printed form refuted** (Tirole, §5.4, p. 219). With the printed
elasticity `ε = −(P'/P)Q`, (5.6) fails: in the linear duopoly `P = 1 − Q` with zero costs the
unique Cournot equilibrium is `(1/3, 1/3)`; there `L₁ = 1`, while `α₁/(−(P'/P)Q) = 1/4`. With
the elasticity `−P/(P'Q)` of `eq_5_6`, `α₁/ε = 1 = L₁`. -/
theorem eq_5_6_printed_false :
    IsCourEqm (fun Q => 1 - Q) (fun z => 0 * z) (fun z => 0 * z) (1 / 3) (1 / 3) ∧
      (1 - (1 / 3 + 1 / 3 : ℝ) - 0) / (1 - (1 / 3 + 1 / 3)) = 1 ∧
      ((1 / 3 : ℝ) / (1 / 3 + 1 / 3)) / (-((-1) / (1 - (1 / 3 + 1 / 3))) * (1 / 3 + 1 / 3)) =
        1 / 4 ∧
      ((1 / 3 : ℝ) / (1 / 3 + 1 / 3)) /
        TIO.Monopoly.elasticity (1 / (-1)) (1 / 3 + 1 / 3) (1 - (1 / 3 + 1 / 3)) = 1 := by
  have h := (claim_5_4_j (c₁ := 0) (c₂ := 0) (by norm_num) (by norm_num)).1
  refine ⟨by norm_num at h ⊢; exact h, by norm_num, by norm_num, ?_⟩
  unfold TIO.Monopoly.elasticity
  norm_num

/-! ### General comparative statics (p. 220) -/

/-- **Claim** (Tirole, §5.4, p. 220): comparative statics under (a) downward-sloping reaction
curves and (b) the stability condition. Let `R₁`, `R₂` be reaction functions on quantities `≥ 0`
with `|R₁(a) − R₁(b)| ≤ k₁|a − b|`, `|R₂(a) − R₂(b)| ≤ k₂|a − b|` and `k₁k₂ < 1` (in the
`(q₁, q₂)` plane `R₂` is flatter than `R₁`), and `R₂` nonincreasing. If `(x, y)` is the
equilibrium (`x = R₁(y)`, `y = R₂(x)`) and after a change firm 1's response lies weakly below
`R₁` at the new equilibrium (`x' ≤ R₁(y')`, `y' = R₂(x')`), then firm 1's output falls weakly
(`x' ≤ x`) and firm 2's rises weakly (`y ≤ y'`). -/
theorem claim_5_4_l {R₁ R₂ : ℝ → ℝ} {k₁ k₂ x y x' y' : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ * k₂ < 1)
    (hL₁ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₁ a - R₁ b| ≤ k₁ * |a - b|)
    (hL₂ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₂ a - R₂ b| ≤ k₂ * |a - b|)
    (hanti : AntitoneOn R₂ (Set.Ici 0)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (he₁ : x = R₁ y) (he₂ : y = R₂ x) (he₁' : x' ≤ R₁ y') (he₂' : y' = R₂ x') :
    x' ≤ x ∧ y ≤ y' := by
  have hxx : x' ≤ x := by
    by_contra hc
    have hc : x < x' := not_le.1 hc
    have a1 : x' - x ≤ |R₁ y' - R₁ y| := by
      rw [he₁]; exact le_trans (by linarith) (le_abs_self _)
    have a2 := hL₁ y' y hy' hy
    have a3 : |y' - y| ≤ k₂ * |x' - x| := by rw [he₂', he₂]; exact hL₂ x' x hx' hx
    rw [abs_of_pos (by linarith : (0 : ℝ) < x' - x)] at a3
    nlinarith [mul_le_mul_of_nonneg_left a3 hk₁, mul_pos (sub_pos.2 hk) (sub_pos.2 hc)]
  refine ⟨hxx, ?_⟩
  rw [he₂, he₂']
  exact hanti (Set.mem_Ici.2 hx') (Set.mem_Ici.2 hx) hxx

/-- **Footnote 15** (Tirole, §5.4, p. 220): a sufficient condition for stability. If `Rᵢ` is
differentiable with `|Rᵢ'| ≤ kᵢ` then `Rᵢ` is `kᵢ`-Lipschitz (mean value theorem), and
`k₁, k₂ ∈ [0, 1)` gives `k₁k₂ < 1`, the condition of `claim_5_4_l`. -/
theorem footnote_5_15 {R R' : ℝ → ℝ} {k : ℝ} (hR : ∀ x, HasDerivAt R (R' x) x)
    (hb : ∀ x, |R' x| ≤ k) :
    (∀ a b, |R a - R b| ≤ k * |a - b|) ∧
      ∀ k₁ k₂ : ℝ, 0 ≤ k₁ → k₁ < 1 → 0 ≤ k₂ → k₂ < 1 → k₁ * k₂ < 1 := by
  refine ⟨fun a b => ?_, fun k₁ k₂ h1 h1' h2 h2' => by nlinarith⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := R) (f' := R')
    (s := Set.univ) (fun x _ => (hR x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_eq_abs]; exact hb x) convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- **Footnote 15** (Tirole, §5.4, p. 220): with `|Rⱼ'| < 1` (here: `Rⱼ` is `k`-Lipschitz, `k < 1`),
a decrease in firm `i`'s output decreases aggregate output even after firm `j`'s optimal reaction:
`q' < q` implies `q' + Rⱼ(q') < q + Rⱼ(q)`. -/
theorem footnote_5_15_aggregate {R : ℝ → ℝ} {k q q' : ℝ} (hk : k < 1)
    (hL : |R q' - R q| ≤ k * |q' - q|) (hq : q' < q) : q' + R q' < q + R q := by
  rw [abs_of_neg (by linarith : q' - q < 0)] at hL
  have := le_abs_self (R q' - R q)
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hq)]

/-- **Footnote 15** (Tirole, §5.4, p. 220): for linear demand, `|Rᵢ'| = 1/2`: the reaction
function `Rᵢ(qⱼ) = (1 − qⱼ − cᵢ)/2` has derivative `−1/2`. -/
theorem footnote_5_15_linear (c b : ℝ) :
    HasDerivAt (fun b : ℝ => (1 - b - c) / 2) (-1 / 2) b ∧ |(-1 / 2 : ℝ)| = 1 / 2 := by
  refine ⟨?_, by norm_num [abs_of_neg]⟩
  have := (((hasDerivAt_id b).const_sub 1).sub_const c).div_const 2
  exact this.congr_deriv (by norm_num)

/-- **Claim** (Tirole, §5.4, p. 220): an increase in a firm's marginal cost shifts its reaction
curve down, with no further assumption on demand. Given `qⱼ`, firm `i` is a monopolist on the
residual demand `P(· + qⱼ)` (`courBR_iff_residualMonopoly`), and the revealed-preference argument
of Chapter 1 (`TIO.Monopoly.costDiff_strictMonoOn`, as in `claim_1_1_1_1_f`) applies: if
`C₁' < C₂'` on `(0, ∞)`, every best response under `C₂` is at most every best response under
`C₁`. -/
theorem claim_5_4_m {P C₁ C₂ C₁' C₂' : ℝ → ℝ} (hc₁ : ContinuousOn C₁ (Set.Ici 0))
    (hc₂ : ContinuousOn C₂ (Set.Ici 0)) (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q)
    (hd₂ : ∀ q, 0 < q → HasDerivAt C₂ (C₂' q) q) (hlt : ∀ q, 0 < q → C₁' q < C₂' q)
    {qj y₁ y₂ : ℝ} (h₁ : IsCourBR P C₁ qj y₁) (h₂ : IsCourBR P C₂ qj y₂) : y₂ ≤ y₁ := by
  by_contra hc
  have hm := TIO.Monopoly.costDiff_strictMonoOn hc₁ hc₂ hd₁ hd₂ hlt
  have := hm (Set.mem_Ici.2 h₁.1) (Set.mem_Ici.2 h₂.1) (not_le.1 hc)
  have a := h₁.2 y₂ h₂.1
  have b := h₂.2 y₁ h₁.1
  simp only [courProfit] at a b this
  linarith

/-- **Figure 5.6** (Tirole, §5.4, p. 220): the effect of an increase in firm 1's marginal cost.
Let firm 1's cost rise from `C₁` to `C₁h` (`C₁' < C₁h'` on `(0, ∞)`), let `R₁`, `R₂` be the
(unique) reaction functions under `C₁`, `C₂`, satisfying (a) and (b) of `claim_5_4_l`. Then
firm 1's equilibrium output falls weakly and firm 2's rises weakly. -/
theorem figure_5_6 {P C₁ C₁h C₂ C₁' C₁h' R₁ R₂ : ℝ → ℝ} {k₁ k₂ : ℝ}
    (hc₁ : ContinuousOn C₁ (Set.Ici 0)) (hc₁h : ContinuousOn C₁h (Set.Ici 0))
    (hd₁ : ∀ q, 0 < q → HasDerivAt C₁ (C₁' q) q) (hd₁h : ∀ q, 0 < q → HasDerivAt C₁h (C₁h' q) q)
    (hlt : ∀ q, 0 < q → C₁' q < C₁h' q) (hR₁ : ∀ y, 0 ≤ y → IsCourBR P C₁ y (R₁ y))
    (hR₁u : ∀ y a, 0 ≤ y → IsCourBR P C₁ y a → a = R₁ y)
    (hR₂u : ∀ x a, 0 ≤ x → IsCourBR P C₂ x a → a = R₂ x) (hk₁ : 0 ≤ k₁) (hk : k₁ * k₂ < 1)
    (hL₁ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₁ a - R₁ b| ≤ k₁ * |a - b|)
    (hL₂ : ∀ a b, 0 ≤ a → 0 ≤ b → |R₂ a - R₂ b| ≤ k₂ * |a - b|)
    (hanti : AntitoneOn R₂ (Set.Ici 0)) {x y x' y' : ℝ} (he : IsCourEqm P C₁ C₂ x y)
    (he' : IsCourEqm P C₁h C₂ x' y') : x' ≤ x ∧ y ≤ y' :=
  claim_5_4_l hk₁ hk hL₁ hL₂ hanti he.1.1 he.2.1 he'.1.1 he'.2.1 (hR₁u y x he.2.1 he.1)
    (hR₂u x y he.1.1 he.2) (claim_5_4_m hc₁ hc₁h hd₁ hd₁h hlt (hR₁ y' he'.2.1) he'.1)
    (hR₂u x' y' he'.1.1 he'.2)

/-- **Figure 5.6, instance**: the linear model `P = 1 − Q` with unit costs `c₁ < c₁h` and `c₂`
satisfies every hypothesis of `figure_5_6` (reaction functions `max{0, (1 − qⱼ − cᵢ)/2}`,
`k₁ = k₂ = 1/2`), so any equilibrium after the cost increase has weakly lower `q₁` and weakly
higher `q₂`. -/
theorem figure_5_6_instance {c₁ c₁h c₂ : ℝ} (hc : c₁ < c₁h) {x y x' y' : ℝ}
    (he : IsCourEqm (fun Q => 1 - Q) (fun z => c₁ * z) (fun z => c₂ * z) x y)
    (he' : IsCourEqm (fun Q => 1 - Q) (fun z => c₁h * z) (fun z => c₂ * z) x' y') :
    x' ≤ x ∧ y ≤ y' := by
  have hlip : ∀ c a b : ℝ, |max 0 ((1 - a - c) / 2) - max 0 ((1 - b - c) / 2)| ≤
      1 / 2 * |a - b| := fun c a b => by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [show (1 - a - c) / 2 - (1 - b - c) / 2 = -(1 / 2) * (a - b) by ring, abs_mul]
    norm_num
  have hcont : ∀ c : ℝ, ContinuousOn (fun z : ℝ => c * z) (Set.Ici 0) := fun c =>
    (continuous_const.mul continuous_id).continuousOn
  have hder : ∀ c : ℝ, ∀ q, 0 < q → HasDerivAt (fun z : ℝ => c * z) ((fun _ => c) q) q :=
    fun c q _ => by simpa using (hasDerivAt_id q).const_mul c
  refine figure_5_6 (R₁ := fun y => max 0 ((1 - y - c₁) / 2))
    (R₂ := fun x => max 0 ((1 - x - c₂) / 2)) (k₁ := 1 / 2) (k₂ := 1 / 2) (hcont c₁) (hcont c₁h)
    (hder c₁) (hder c₁h) (fun _ _ => hc) (fun y hy => (claim_5_4_i c₁ hy).1)
    (fun y a hy ha => (claim_5_4_i c₁ hy).2.1 a ha) (fun x a hx ha => (claim_5_4_i c₂ hx).2.1 a ha)
    (by norm_num) (by norm_num) (fun a b _ _ => hlip c₁ a b) (fun a b _ _ => hlip c₂ a b)
    (fun a _ b _ hab => ?_) he he'
  exact max_le_max le_rfl (by linarith)

/-! ### `n` firms (pp. 220-221) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equation (5.9)** (Tirole, §5.4, p. 220): with `n` firms and `Q = Σ qᵢ`, a producing firm
in a Cournot equilibrium (MWG's `IsCournotGenNE`) satisfies `P(Q) − Cᵢ'(qᵢ) + qᵢP'(Q) = 0`.
From MWG's `cc_foc`. -/
theorem eq_5_9 {P P' : ℝ → ℝ} {C C' : ι → ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ k y, HasDerivAt (C k) (C' k y) y) {q : ι → ℝ} (hq : IsCournotGenNE P C q) {k : ι}
    (hk : 0 < q k) : P (∑ j, q j) - C' k (q k) + q k * P' (∑ j, q j) = 0 := by
  have := cc_foc hP hC hq hk
  linarith

/-- **Claim** (Tirole, §5.4, p. 220): with `n` firms the Lerner index of a producing firm is its
market share over the elasticity: `(P − Cᵢ')/P = (qᵢ/Q)/ε`, `ε = −P/(P'Q)` (as in `eq_5_6`). -/
theorem claim_5_4_n {P P' : ℝ → ℝ} {C C' : ι → ℝ → ℝ} (hP : ∀ Q, HasDerivAt P (P' Q) Q)
    (hC : ∀ k y, HasDerivAt (C k) (C' k y) y) {q : ι → ℝ} (hq : IsCournotGenNE P C q) {k : ι}
    (hk : 0 < q k) (hPne : P (∑ j, q j) ≠ 0) (hP' : P' (∑ j, q j) ≠ 0) :
    (P (∑ j, q j) - C' k (q k)) / P (∑ j, q j) =
      (q k / ∑ j, q j) /
        TIO.Monopoly.elasticity (1 / P' (∑ j, q j)) (∑ j, q j) (P (∑ j, q j)) := by
  have h9 := eq_5_9 hP hC hq hk
  have hQ : q k ≤ ∑ j, q j :=
    Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ k)
  have hQ0 : (∑ j, q j) ≠ 0 := by linarith
  have hfoc : P (∑ j, q j) - C' k (q k) = -(q k * P' (∑ j, q j)) := by linarith
  unfold TIO.Monopoly.elasticity
  rw [hfoc]
  field_simp

/-- Bridge: the symmetric linear model `P(Q) = 1 − Q`, `Cᵢ(q) = cq` in MWG's general form is
MWG's `IsCournotNE` with inverse demand `1 − Q` and unit cost `c`. -/
theorem cour_genNE_linear_iff (c : ℝ) (q : ι → ℝ) :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z) q ↔ IsCournotNE (fun Q => 1 - Q) c q :=
  Iff.rfl

/-- **Equation (5.11)** (Tirole, §5.4, p. 220): in the symmetric linear model with `n ≥ 1` firms
and `c < 1`, the unique Cournot equilibrium is symmetric, `q = (1 − c)/(n + 1)` (MWG's Exercise
12.C.7, `exercise_12_C_7`). -/
theorem eq_5_11 [Nonempty ι] {c : ℝ} (hc : c < 1) :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z)
        (fun _ : ι => (1 - c) / ((Fintype.card ι : ℝ) + 1)) ∧
      ∀ q, IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z) q →
        q = fun _ : ι => (1 - c) / ((Fintype.card ι : ℝ) + 1) := by
  have h := exercise_12_C_7 (ι := ι) (a := 1) (b := 1) hc one_pos
  simp only [one_mul] at h
  exact ⟨h.1, h.2.1⟩

/-- **Equation (5.10)** (Tirole, §5.4, p. 220): in the symmetric linear model, (5.9) becomes
`1 − Q − c − qᵢ = 0` for every firm in every Cournot equilibrium (all firms produce, by MWG's
`footnote_12_12`). -/
theorem eq_5_10 {c : ℝ} (hc : c < 1) {q : ι → ℝ}
    (hq : IsCournotGenNE (fun Q => 1 - Q) (fun _ z => c * z) q) (i : ι) :
    1 - (∑ j, q j) - c - q i = 0 := by
  have hp : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun Q : ℝ => 1 - Q) ((fun _ => -1) z)
      (Set.Ici 0) z := fun z _ => by
    simpa using ((hasDerivAt_id z).const_sub 1).hasDerivWithinAt
  have hpos := footnote_12_12 (p' := fun _ => (-1 : ℝ)) hp (fun _ _ => by norm_num)
    (by norm_num [hc]) ((cour_genNE_linear_iff c q).1 hq) i
  have hP : ∀ Q, HasDerivAt (fun Q : ℝ => 1 - Q) ((fun _ => (-1 : ℝ)) Q) Q := fun Q => by
    simpa using (hasDerivAt_id Q).const_sub 1
  have hC : ∀ (k : ι) y, HasDerivAt ((fun _ z => c * z) k) ((fun _ _ => c) k y) y :=
    fun _ y => by simpa using (hasDerivAt_id y).const_mul c
  have := eq_5_9 hP hC hq hpos
  linarith

omit [DecidableEq ι] in
/-- **Equation (5.12)** (Tirole, §5.4, p. 220): the market price at the equilibrium (5.11) is
`p = 1 − nq = c + (1 − c)/(n + 1)`. -/
theorem eq_5_12 (c : ℝ) :
    1 - ∑ _j : ι, (1 - c) / ((Fintype.card ι : ℝ) + 1) =
        1 - (Fintype.card ι : ℝ) * ((1 - c) / ((Fintype.card ι : ℝ) + 1)) ∧
      1 - (Fintype.card ι : ℝ) * ((1 - c) / ((Fintype.card ι : ℝ) + 1)) =
        c + (1 - c) / ((Fintype.card ι : ℝ) + 1) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  refine ⟨by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul], ?_⟩
  field_simp
  ring

omit [DecidableEq ι] in
/-- **Equation (5.13)** (Tirole, §5.4, p. 220): each firm's equilibrium profit is
`Π = (1 − c)²/(n + 1)²`. -/
theorem eq_5_13 (c : ℝ) (i : ι) :
    cournotGenProfit (fun Q => 1 - Q) (fun _ z => c * z)
        (fun _ : ι => (1 - c) / ((Fintype.card ι : ℝ) + 1)) i =
      (1 - c) ^ 2 / ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  simp only [cournotGenProfit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **Claim** (Tirole, §5.4, pp. 220-221): in the symmetric linear model with `c < 1`, the
market price `c + (1 − c)/(n + 1)` and each firm's profit `(1 − c)²/(n + 1)²` strictly decrease
with the number of firms `n`, so does the aggregate profit `n(1 − c)²/(n + 1)²` for `n ≥ 1`, and
as `n → ∞` the price tends to the competitive price `c`. -/
theorem claim_5_4_o {c : ℝ} (hc : c < 1) :
    StrictAnti (fun n : ℕ => c + (1 - c) / ((n : ℝ) + 1)) ∧
      StrictAnti (fun n : ℕ => (1 - c) ^ 2 / ((n : ℝ) + 1) ^ 2) ∧
      StrictAntiOn (fun n : ℕ => (n : ℝ) * ((1 - c) ^ 2 / ((n : ℝ) + 1) ^ 2)) {n | 1 ≤ n} ∧
      Tendsto (fun n : ℕ => c + (1 - c) / ((n : ℝ) + 1)) atTop (𝓝 c) := by
  have h1c : 0 < 1 - c := by linarith
  have hA : 0 < (1 - c) ^ 2 := by positivity
  refine ⟨fun m n hmn => ?_, fun m n hmn => ?_, fun m hm n hn hmn => ?_, ?_⟩
  · have : (m : ℝ) < n := by exact_mod_cast hmn
    have := div_lt_div_of_pos_left h1c (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by linarith : (m : ℝ) + 1 < (n : ℝ) + 1)
    simp only
    linarith
  · have : (m : ℝ) < n := by exact_mod_cast hmn
    have hm0 : (0 : ℝ) ≤ m := by positivity
    exact div_lt_div_of_pos_left hA (by positivity) (by nlinarith)
  · have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : (n : ℝ) * ((m : ℝ) + 1) ^ 2 < m * ((n : ℝ) + 1) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hmn') (show (0 : ℝ) < m * n - 1 by nlinarith)]
    simp only
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left key hA]
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 - c)).const_add c
    rw [mul_zero, add_zero] at h
    exact Tendsto.congr (fun n => by ring) h

end TIO.ShortRunPriceCompetition
