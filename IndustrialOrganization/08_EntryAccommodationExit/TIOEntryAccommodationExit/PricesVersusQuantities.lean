/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.StrategicInteraction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Prices versus quantities

Tirole, §8.5 (Epilogue: prices versus quantities), pp. 336–337.

* Quantities: the cross-partial `Πⁱᵢⱼ = P' + qᵢP''` (`claim_8_5_a`) and strategic substitutes for
  linear or concave inverse demand (`claim_8_5_a_sign`, with Ch 5's `StrategicSubstitutes`).
* Footnote 70: for `P = Q^{−α}`, `Πⁱᵢⱼ ∝ α − qⱼ/qᵢ` (`footnote_8_70`); a big and a small firm see
  complements and substitutes respectively (`claim_8_5_b`).
* Prices: the cross-partial `∂Dᵢ/∂pⱼ + (pᵢ − Cᵢ')∂²Dᵢ/∂pᵢ∂pⱼ − Cᵢ''(∂Dᵢ/∂pᵢ)(∂Dᵢ/∂pⱼ)`
  (`claim_8_5_c`); linear demand gives `d` (`claim_8_5_d`); the sufficient condition near a price
  equilibrium (`claim_8_5_e`, `claim_8_5_e_nhds`).

Departures (see the corrections file): claim 8.5(e) also needs `Cᵢ'' ≥ 0` (constant marginal cost
suffices); without it the claim fails (`claim_8_5_e_counterexample`: a Nash equilibrium with demand
substitutes, `∂²Dᵢ/∂pᵢ∂pⱼ = 0` and `pᵢ − Cᵢ' > 0` where prices are strategic substitutes).
Footnote 70's statement about the big firm's reaction is proved at the level of the sign of
`Πⁱᵢⱼ`, which by Ch 5's `claim_introII_e` is the sign of the reaction-curve slope.
-/

namespace TIO.EntryAccommodationExit

/-! ## §8.5 Epilogue: prices versus quantities (pp. 336–337) -/

/-- **Claim** (Tirole, §8.5, p. 337), quantities. With `Πⁱ(qᵢ, qⱼ) = qᵢP(qᵢ + qⱼ) − Cᵢ(qᵢ)`:
`Πⁱᵢ = P + qᵢP' − Cᵢ'`, and its derivative in `qⱼ` is the cross-partial
`Πⁱᵢⱼ = P' + qᵢP''`. -/
theorem claim_8_5_a {P P' P'' C C' : ℝ → ℝ} {qi qj : ℝ}
    (hP : ∀ Q, HasDerivAt P (P' Q) Q) (hP' : ∀ Q, HasDerivAt P' (P'' Q) Q)
    (hC : ∀ q, HasDerivAt C (C' q) q) :
    HasDerivAt (fun x => x * P (x + qj) - C x) (P (qi + qj) + qi * P' (qi + qj) - C' qi) qi ∧
      HasDerivAt (fun y => P (qi + y) + qi * P' (qi + y) - C' qi)
        (P' (qi + qj) + qi * P'' (qi + qj)) qj := by
  have h1 : HasDerivAt (fun x => P (x + qj)) (P' (qi + qj)) qi := by
    exact ((hP (qi + qj)).comp qi ((hasDerivAt_id' qi).add_const qj)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun y => P (qi + y)) (P' (qi + qj)) qj := by
    exact ((hP (qi + qj)).comp qj ((hasDerivAt_id' qj).const_add qi)).congr_deriv (mul_one _)
  have h3 : HasDerivAt (fun y => P' (qi + y)) (P'' (qi + qj)) qj := by
    exact ((hP' (qi + qj)).comp qj ((hasDerivAt_id' qj).const_add qi)).congr_deriv (mul_one _)
  refine ⟨?_, ?_⟩
  · exact (((hasDerivAt_id' qi).mul h1).sub (hC qi)).congr_deriv (by ring)
  · exact (h2.add (h3.const_mul qi)).sub_const (C' qi)

/-- **Claim** (Tirole, §8.5, p. 337). With `P' < 0` and `P'' ≤ 0` (linear or concave inverse
demand), `Πⁱᵢⱼ = P' + qᵢP'' < 0` at every `qᵢ ≥ 0`: quantities are strategic substitutes. For linear
demand `P = α − βQ`, `β > 0`, the cross-partial is `−β` everywhere (Ch 5's
`StrategicSubstitutes`). -/
theorem claim_8_5_a_sign {P' P'' : ℝ → ℝ} (hP' : ∀ Q, P' Q < 0) (hP'' : ∀ Q, P'' Q ≤ 0) :
    (∀ qi qj, 0 ≤ qi → P' (qi + qj) + qi * P'' (qi + qj) < 0) ∧
      ∀ β : ℝ, 0 < β → ShortRunPriceCompetition.StrategicSubstitutes fun qi _ => -β + qi * 0 := by
  refine ⟨fun qi qj hq => ?_, fun β hβ qi _ => by linarith⟩
  have := mul_nonpos_of_nonneg_of_nonpos hq (hP'' (qi + qj))
  linarith [hP' (qi + qj)]

/-- **Footnote 70** (Tirole, §8.5, p. 337), Bulow, Geanakoplos and Klemperer's example
`P(Q) = Q^{−α}`. At `qᵢ, qⱼ > 0`: `P' = −αQ^{−α−1}`, `P'' = −α(−α − 1)Q^{−α−2}`, and
`Πⁱᵢⱼ = P' + qᵢP'' = αqᵢQ^{−α−2}(α − qⱼ/qᵢ)`, proportional (with a positive factor) to
`α − qⱼ/qᵢ`. -/
theorem footnote_8_70 {α qi qj : ℝ} (hα : 0 < α) (hi : 0 < qi) (hj : 0 < qj) :
    HasDerivAt (fun Q : ℝ => Q ^ (-α)) (-α * (qi + qj) ^ (-α - 1)) (qi + qj) ∧
    HasDerivAt (fun Q : ℝ => -α * Q ^ (-α - 1)) (-α * ((-α - 1) * (qi + qj) ^ (-α - 2)))
      (qi + qj) ∧
    -α * (qi + qj) ^ (-α - 1) + qi * (-α * ((-α - 1) * (qi + qj) ^ (-α - 2))) =
      α * qi * (qi + qj) ^ (-α - 2) * (α - qj / qi) ∧
    0 < α * qi * (qi + qj) ^ (-α - 2) := by
  have hQ : 0 < qi + qj := by linarith
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hQ.ne'), ?_, ?_,
    mul_pos (mul_pos hα hi) (Real.rpow_pos_of_pos hQ _)⟩
  · have h := (Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl hQ.ne')).const_mul (-α)
    have e : -α - 1 - 1 = -α - 2 := by ring
    rw [e] at h
    exact h
  · have e : (qi + qj) ^ (-α - 1) = (qi + qj) ^ (-α - 2) * (qi + qj) := by
      rw [← Real.rpow_add_one hQ.ne']; ring_nf
    rw [e]
    field_simp
    ring

/-- **Claim** (Tirole, §8.5, footnote 70, p. 337). For `P(Q) = Q^{−α}`, `0 < α < 1`, with a big
firm 1 and a small firm 2 (`q₂ < αq₁`), `Π¹₁₂ > 0` (complements for the big firm: by Ch 5's
`claim_introII_e` its reaction curve slopes up, so an increase in the small firm's output raises
the big firm's optimal reaction) and `Π²₂₁ < 0` (substitutes for the small firm). In particular
the strategic-substitutes property fails for this convex `P`. -/
theorem claim_8_5_b {α q₁ q₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (h₁ : 0 < q₁) (h₂ : 0 < q₂)
    (hbig : q₂ < α * q₁) :
    0 < α * q₁ * (q₁ + q₂) ^ (-α - 2) * (α - q₂ / q₁) ∧
      α * q₂ * (q₂ + q₁) ^ (-α - 2) * (α - q₁ / q₂) < 0 := by
  have hX : 0 < (q₁ + q₂) ^ (-α - 2) := Real.rpow_pos_of_pos (by linarith) _
  have hX' : 0 < (q₂ + q₁) ^ (-α - 2) := Real.rpow_pos_of_pos (by linarith) _
  have hlt : q₂ / q₁ < α := by rw [div_lt_iff₀ h₁]; exact hbig
  have hgt : α < q₁ / q₂ := by rw [lt_div_iff₀ h₂]; nlinarith
  exact ⟨mul_pos (mul_pos (mul_pos hα h₁) hX) (by linarith),
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hα h₂) hX') (by linarith)⟩

/-- **Claim** (Tirole, §8.5, p. 337), prices. With `qᵢ = Dᵢ(pᵢ, pⱼ)` and
`Πⁱ(pᵢ, pⱼ) = pᵢDᵢ(pᵢ, pⱼ) − Cᵢ(Dᵢ(pᵢ, pⱼ))`: `Πⁱᵢ = Dᵢ + (pᵢ − Cᵢ')∂Dᵢ/∂pᵢ`, and the
cross-partial is `Πⁱᵢⱼ = ∂Dᵢ/∂pⱼ + (pᵢ − Cᵢ')∂²Dᵢ/∂pᵢ∂pⱼ − Cᵢ''(∂Dᵢ/∂pᵢ)(∂Dᵢ/∂pⱼ)`. -/
theorem claim_8_5_c {D Di Dj Dij : ℝ → ℝ → ℝ} {C C' C'' : ℝ → ℝ} {pi pj : ℝ}
    (hDi : ∀ x y, HasDerivAt (fun u => D u y) (Di x y) x)
    (hDj : ∀ x y, HasDerivAt (fun u => D x u) (Dj x y) y)
    (hDij : ∀ x y, HasDerivAt (fun u => Di x u) (Dij x y) y)
    (hC : ∀ q, HasDerivAt C (C' q) q) (hC' : ∀ q, HasDerivAt C' (C'' q) q) :
    HasDerivAt (fun x => x * D x pj - C (D x pj)) (D pi pj + (pi - C' (D pi pj)) * Di pi pj)
      pi ∧
    HasDerivAt (fun y => D pi y + (pi - C' (D pi y)) * Di pi y)
      (Dj pi pj + (pi - C' (D pi pj)) * Dij pi pj - C'' (D pi pj) * Di pi pj * Dj pi pj) pj := by
  refine ⟨?_, ?_⟩
  · exact (((hasDerivAt_id' pi).mul (hDi pi pj)).sub
      ((hC (D pi pj)).comp pi (hDi pi pj))).congr_deriv (by ring)
  · exact ((hDj pi pj).add (((hasDerivAt_const pj pi).sub
      ((hC' (D pi pj)).comp pj (hDj pi pj))).mul (hDij pi pj))).congr_deriv
      (by simp only [Pi.sub_apply, Function.comp_apply]; ring)

/-- **Claim** (Tirole, §8.5, p. 337), linear demand. For `Dᵢ = a − bpᵢ + dpⱼ` and constant
marginal cost `c` (cost `cq + F`), the cross-partial obtained from `claim_8_5_c` is `Πⁱᵢⱼ = d`:
demand substitutes (`d > 0`) are strategic complements and demand complements (`d < 0`) are
strategic substitutes (Ch 5's definitions). -/
theorem claim_8_5_d (a b d c pi pj : ℝ) :
    HasDerivAt (fun y => (a - b * pi + d * y) + (pi - c) * -b) d pj ∧
      (0 < d → ShortRunPriceCompetition.StrategicComplements fun _ _ => d) ∧
      (d < 0 → ShortRunPriceCompetition.StrategicSubstitutes fun _ _ => d) := by
  refine ⟨?_, fun h _ _ => h, fun h _ _ => h⟩
  have h := (claim_8_5_c (D := fun x y => a - b * x + d * y) (Di := fun _ _ => -b)
    (Dj := fun _ _ => d) (Dij := fun _ _ => 0) (C := fun q => c * q) (C' := fun _ => c)
    (C'' := fun _ => 0) (pi := pi) (pj := pj)
    (fun x y => by simpa using ((hasDerivAt_id' x).const_mul b).const_sub a |>.add_const (d * y))
    (fun x y => by simpa using ((hasDerivAt_id' y).const_mul d).const_add (a - b * x))
    (fun _ y => hasDerivAt_const y (-b))
    (fun q => by simpa using (hasDerivAt_id' q).const_mul c)
    (fun q => hasDerivAt_const q c)).2
  simpa using h

/-- **Claim** (Tirole, §8.5, p. 337), corrected. At a point where the goods are demand substitutes
(`∂Dᵢ/∂pⱼ > 0`), demand is positive and decreasing in the own price, and firm `i`'s first-order
condition `Dᵢ + (pᵢ − Cᵢ')∂Dᵢ/∂pᵢ = 0` holds: `pᵢ − Cᵢ' > 0`, and if `∂²Dᵢ/∂pᵢ∂pⱼ ≥ 0` **and
`Cᵢ'' ≥ 0`** then `Πⁱᵢⱼ > 0`. The hypothesis `Cᵢ'' ≥ 0` (true for constant marginal cost) is
missing from the text and cannot be dropped (`claim_8_5_e_counterexample`). -/
theorem claim_8_5_e {D Di Dj Dij C' C'' p : ℝ} (hDi : Di < 0) (hDj : 0 < Dj) (hD : 0 < D)
    (hfoc : D + (p - C') * Di = 0) (hDij : 0 ≤ Dij) (hC : 0 ≤ C'') :
    0 < p - C' ∧ 0 < Dj + (p - C') * Dij - C'' * Di * Dj := by
  have hm : 0 < p - C' := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h hDi.le]
  refine ⟨hm, ?_⟩
  have h1 : 0 ≤ (p - C') * Dij := mul_nonneg hm.le hDij
  have h2 : 0 ≤ -(C'' * Di * Dj) := by
    have : C'' * Di ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC hDi.le
    nlinarith
  linarith

open Topology in
/-- **Claim** (Tirole, §8.5, p. 337), "in the neighbourhood of a price equilibrium": a
cross-partial `Πⁱᵢⱼ` that is continuous at the equilibrium and positive there is positive on a
neighbourhood of it. -/
theorem claim_8_5_e_nhds {X : ℝ × ℝ → ℝ} {e : ℝ × ℝ} (hX : ContinuousAt X e) (hpos : 0 < X e) :
    ∀ᶠ z in 𝓝 e, 0 < X z :=
  continuousAt_const.eventually_lt hX hpos

/-- The demand of the counterexample to claim 8.5(e): `Dᵢ = 13/2 − pᵢ + pⱼ/2`. -/
noncomputable def ceDemand (pi pj : ℝ) : ℝ := 13 / 2 - pi + pj / 2

/-- The concave cost of the counterexample: `C(q) = 10q − (3/4)q²`. -/
noncomputable def ceCost (q : ℝ) : ℝ := 10 * q - 3 / 4 * q ^ 2

/-- The profit `pᵢDᵢ(pᵢ, pⱼ) − C(Dᵢ(pᵢ, pⱼ))` of the counterexample. -/
noncomputable def ceProfit (pi pj : ℝ) : ℝ := pi * ceDemand pi pj - ceCost (ceDemand pi pj)

/-- **Claim 8.5(e) counterexample** (Tirole, §8.5, p. 337). Demand substitutes `Dᵢ = 13/2 − pᵢ +
pⱼ/2` (`∂²Dᵢ/∂pᵢ∂pⱼ = 0 ≥ 0`) with the concave cost `C(q) = 10q − (3/4)q²`: `(9, 9)` is a Nash
equilibrium (global best responses), where `Dᵢ = 2 > 0`, `C'(2) = 7` and `pᵢ − Cᵢ' = 2 > 0`, yet
the cross-partial is `Πⁱᵢⱼ = 1/2 − C''·(−1)·(1/2) = −1/4 < 0` everywhere: the prices are strategic
substitutes. -/
theorem claim_8_5_e_counterexample :
    ShortRunPriceCompetition.IsNashPair ceProfit ceProfit 9 9 ∧ ceDemand 9 9 = 2 ∧
      9 - (10 - 3 / 2 * ceDemand 9 9) = 2 ∧
      (∀ pi pj, HasDerivAt (fun y => ceDemand pi y + (pi - (10 - 3 / 2 * ceDemand pi y)) * -1)
        (-1 / 4) pj) ∧
      ShortRunPriceCompetition.StrategicSubstitutes fun _ _ => (-1 / 4 : ℝ) := by
  have hnash : ∀ b, ceProfit b 9 ≤ ceProfit 9 9 := fun b => by
    simp only [ceProfit, ceDemand, ceCost]; nlinarith [sq_nonneg (b - 9)]
  refine ⟨⟨hnash, hnash⟩, by norm_num [ceDemand], by norm_num [ceDemand], fun pi pj => ?_,
    fun _ _ => by norm_num⟩
  have h := (claim_8_5_c (D := ceDemand) (Di := fun _ _ => -1) (Dj := fun _ _ => 1 / 2)
    (Dij := fun _ _ => 0) (C := ceCost) (C' := fun q => 10 - 3 / 2 * q) (C'' := fun _ => -3 / 2)
    (pi := pi) (pj := pj)
    (fun x y => by
      have h := ((hasDerivAt_id' x).const_sub (13 / 2)).add_const (y / 2)
      simpa [ceDemand] using h)
    (fun x y => by
      have h := ((hasDerivAt_id' y).div_const 2).const_add (13 / 2 - x)
      exact h)
    (fun _ y => hasDerivAt_const y (-1))
    (fun q => by
      have h := ((hasDerivAt_id' q).const_mul 10).sub ((hasDerivAt_pow 2 q).const_mul (3 / 4))
      convert h using 1
      · funext u; simp only [ceCost, Pi.sub_apply]
      · simp; ring)
    (fun q => by
      have h := ((hasDerivAt_id' q).const_mul (3 / 2)).const_sub 10
      convert h using 1
      ring)).2
  convert h using 1
  ring

end TIO.EntryAccommodationExit
