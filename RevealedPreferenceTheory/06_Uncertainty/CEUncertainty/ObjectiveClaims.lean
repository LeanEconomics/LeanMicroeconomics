/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ObjectiveSAREU
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# Risk aversion, state prices and the first-order calculation

Chambers and Echenique, *Revealed Preference Theory*, the text of Section 8.1.3 (pp. 116-117):
concavity as risk aversion, the footnote on state prices computed from asset prices, the first-order
condition for a differentiable utility function, and the inequalities between risk-neutral prices
that motivate SAREU. The inequalities are also derived from SAREU, without differentiability.
-/

namespace CE.Uncertainty

open CE.Foundations CE.RationalDemand

variable {κ Ω : Type*}

/-- **Claim** (p. 116): concavity of `u` means that the agent is risk averse: `u` is concave on `ℝ₊`
iff for all probabilities on two states the expected quantity for sure is at least as good as the
random quantity. -/
theorem claim_8_1_risk_averse_iff (u : ℝ → ℝ) : ConcaveOn ℝ (Set.Ici 0) u ↔
    ∀ μ ∈ probSimplex (Fin 2), ∀ x : Fin 2 → ℝ, 0 ≤ x →
      expectedUtility μ u x ≤ u (∑ ω, μ ω * x ω) := by
  constructor
  · intro h μ hμ x hx
    simpa [expectedUtility] using
      h.le_map_sum (t := Finset.univ) (fun ω _ => hμ.1 ω) hμ.2 fun ω _ => hx ω
  · refine fun h => ⟨convex_Ici 0, fun a ha b hb s t hs ht hst => ?_⟩
    have h1 := h ![s, t] ⟨fun ω => by fin_cases ω; exacts [hs, ht], by simpa using hst⟩ ![a, b]
      fun ω => by fin_cases ω; exacts [ha, hb]
    simpa [expectedUtility, Fin.sum_univ_two] using h1

/-- **Claim** (p. 116): with a concave utility function the expected quantity for sure is at least
as good as the random quantity, for any finite set of states. -/
theorem claim_8_1_risk_averse [Fintype Ω] {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Ici 0) u)
    {μ : Ω → ℝ} (hμ : μ ∈ probSimplex Ω) {x : Ω → ℝ} (hx : 0 ≤ x) :
    expectedUtility μ u x ≤ u (∑ ω, μ ω * x ω) := by
  simpa [expectedUtility] using
    hu.le_map_sum (t := Finset.univ) (fun ω _ => hμ.1 ω) hμ.2 fun ω _ => hx ω

/-- **Footnote 1** (p. 117): if the markets are complete (every state-contingent payment is the
payment of a portfolio) and there is no arbitrage (a portfolio with nonnegative payments and
nonpositive cost has zero payments and zero cost), then the prices `q` of the assets with payments
`A j ω` determine the prices for state-contingent consumption, uniquely, and these are positive. -/
theorem claim_8_1_state_prices {J : Type*} [Fintype J] [Fintype Ω] (A : J → Ω → ℝ) (q : J → ℝ)
    (hcomplete : ∀ y : Ω → ℝ, ∃ θ : J → ℝ, ∀ ω, ∑ j, θ j * A j ω = y ω)
    (harb : ∀ θ : J → ℝ, (∀ ω, 0 ≤ ∑ j, θ j * A j ω) → ∑ j, θ j * q j ≤ 0 →
      (∀ ω, ∑ j, θ j * A j ω = 0) ∧ ∑ j, θ j * q j = 0) :
    ∃! p : Ω → ℝ, (∀ ω, 0 < p ω) ∧ ∀ j, q j = ∑ ω, A j ω * p ω := by
  classical
  choose θ hθ using fun ω : Ω => hcomplete (Pi.single ω 1)
  have hzero : ∀ φ : J → ℝ, (∀ ω, ∑ j, φ j * A j ω = 0) → ∑ j, φ j * q j = 0 := by
    intro φ h
    rcases le_total (∑ j, φ j * q j) 0 with h1 | h1
    · exact (harb φ (fun ω => (h ω).ge) h1).2
    · have h2 := (harb (fun j => -φ j) (fun ω => by simp [h ω]) (by simpa using h1)).2
      simpa using h2
  refine ⟨fun ω => ∑ j, θ ω j * q j, ⟨fun ω => ?_, fun i => ?_⟩, ?_⟩
  · by_contra hn
    have h1 := (harb (θ ω) (fun ω' => by
      rw [hθ, Pi.single_apply]
      split_ifs <;> norm_num) (not_lt.1 hn)).1 ω
    rw [hθ] at h1
    simp at h1
  · have h1 := hzero (fun j => (∑ ω, A i ω * θ ω j) - (Pi.single i 1 : J → ℝ) j) (fun ω => ?_)
    · simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul] at h1
      rw [Finset.sum_comm] at h1
      simp only [Finset.mul_sum, ← mul_assoc]
      linarith
    · simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hθ, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  · rintro p ⟨-, hp⟩
    funext ω
    simp only [hp, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hθ, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The hypotheses of the footnote hold for a riskless asset and an asset that pays in one state,
at prices `3` and `1`. The state prices are `(1, 2)`. -/
theorem claim_8_1_state_prices_instance :
    ∃! p : Fin 2 → ℝ, (∀ ω, 0 < p ω) ∧
      ∀ j, (![3, 1] : Fin 2 → ℝ) j = ∑ ω, (![![1, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) j ω * p ω := by
  refine claim_8_1_state_prices _ _ (fun y => ⟨![y 1, y 0 - y 1], fun ω => ?_⟩) fun θ h hc => ?_
  · fin_cases ω <;> simp [Fin.sum_univ_two]
  · have h0 := h 0
    have h1 := h 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, add_zero] at h0 h1 hc ⊢
    refine ⟨fun ω => ?_, by linarith⟩
    fin_cases ω <;> simp <;> linarith

variable {D : StateDataset κ Ω} {μ : Ω → ℝ}

/-- The property called downward-sloping demand (p. 117), from SAREU: within an observation the
risk-neutral price is not higher where consumption is higher. -/
theorem claim_8_1_downward_sloping (h : SAREU μ D) {k : κ} {ω ω' : Ω}
    (hx : D.x k ω' < D.x k ω) : riskNeutral μ D k ω / riskNeutral μ D k ω' ≤ 1 := by
  simpa using h.cycles 1 (fun _ => k) (fun _ => ω) (fun _ => ω') rfl fun _ _ => hx

/-- The inequality for two observations on p. 117, from SAREU. -/
theorem claim_8_1_two_pairs (h : SAREU μ D) {k k' : κ} {ω₁ ω₂ ω₃ ω₄ : Ω}
    (h1 : D.x k' ω₂ < D.x k ω₁) (h2 : D.x k ω₄ < D.x k' ω₃) :
    riskNeutral μ D k ω₁ / riskNeutral μ D k' ω₂ *
      (riskNeutral μ D k' ω₃ / riskNeutral μ D k ω₄) ≤ 1 := by
  have := h.cycles 2 (fun i => if i = 1 then k' else k) (fun i => if i = 1 then ω₃ else ω₁)
    (fun i => if i = 1 then ω₄ else ω₂) rfl (fun i hi => by
      interval_cases i
      · simpa using h1
      · simpa using h2)
  simpa [Finset.prod_range_succ, mul_div_mul_comm] using this

/-- Marginal utility of a strictly increasing concave function is positive. -/
theorem claim_deriv_pos {u : ℝ → ℝ} (hu : IsRiskAverseUtility u) {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ u t) : 0 < deriv u t := by
  have h1 := hu.concave.slope_le_deriv (Set.mem_Ici.2 ht.le)
    (Set.mem_Ici.2 (show (0 : ℝ) ≤ t + 1 by linarith)) (by linarith) hd
  have h2 := hu.strictMono (Set.mem_Ici.2 ht.le)
    (Set.mem_Ici.2 (show (0 : ℝ) ≤ t + 1 by linarith)) (by linarith)
  rw [slope_def_field, add_sub_cancel_left, div_one] at h1
  linarith

/-- Marginal utility of a concave function is antitone. -/
theorem claim_deriv_anti {u : ℝ → ℝ} (hu : IsRiskAverseUtility u) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (hds : DifferentiableAt ℝ u s) (hdt : DifferentiableAt ℝ u t) :
    deriv u t ≤ deriv u s :=
  (hu.concave.deriv_le_slope (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.trans hst).le) hst hdt).trans
    (hu.concave.slope_le_deriv (Set.mem_Ici.2 hs.le) (Set.mem_Ici.2 (hs.trans hst).le) hst hds)

/-- The step from (I) to (II) in the proof of Theorem 8.3 takes an element of `∂u(0)` when
consumption is zero (p. 120). For `u = √` the zero bundle is optimal at income zero, but the
superdifferential at zero is empty. -/
theorem claim_8_1_no_supergradient_at_zero :
    ∃ (D : StateDataset (Fin 1) (Fin 1)) (u : ℝ → ℝ), EURationalizes (fun _ => 1) u D ∧
      D.x 0 0 = 0 ∧ ¬ ∃ w, ∀ y, 0 ≤ y → u y ≤ u 0 + w * (y - 0) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ => 1, fun _ _ => le_rfl, fun _ _ => one_pos⟩, Real.sqrt,
    ⟨⟨fun a ha b _ hab => Real.sqrt_lt_sqrt ha hab, Real.strictConcaveOn_sqrt.concaveOn⟩,
      fun k y hy h => ?_⟩, rfl, ?_⟩
  · simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, one_mul] at h
    simp only [expectedUtility, Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact Real.sqrt_le_sqrt h
  · rintro ⟨w, hw⟩
    have hq : (0 : ℝ) < 1 / (|w| + 1) := by positivity
    have h1 := hw ((1 / (|w| + 1)) ^ 2) (by positivity)
    rw [Real.sqrt_sq hq.le, Real.sqrt_zero, zero_add, sub_zero] at h1
    have h2 : w * (1 / (|w| + 1)) ^ 2 ≤ |w| * (1 / (|w| + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self w) (by positivity)
    have h3 : |w| * (1 / (|w| + 1)) ^ 2 < 1 / (|w| + 1) := by
      have h4 : |w| * (1 / (|w| + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      nlinarith
    linarith

/-- **The first-order condition** (p. 117): for a differentiable utility function and interior
bundles there are multipliers `lam k > 0` with `μ_ω u'(x^k_ω) = lam k p^k_ω`, that is,
`u'(x^k_ω) = lam k ρ^k_ω`. -/
theorem claim_8_1_first_order [Fintype Ω] (hpos : ∀ ω, 0 < μ ω) {u : ℝ → ℝ}
    (hu : EURationalizes μ u D) (hx : ∀ k ω, 0 < D.x k ω)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ u t) :
    ∃ lam : κ → ℝ, (∀ k, 0 < lam k) ∧ (∀ k ω, μ ω * deriv u (D.x k ω) = lam k * D.p k ω) ∧
      ∀ k ω, deriv u (D.x k ω) = lam k * riskNeutral μ D k ω := by
  have key : ∀ k ω ω', μ ω * deriv u (D.x k ω) / D.p k ω =
      μ ω' * deriv u (D.x k ω') / D.p k ω' := by
    intro k ω ω'
    rcases eq_or_ne ω ω' with rfl | hne
    · rfl
    have hp := D.price_pos k
    let g : ℝ → ℝ := fun t =>
      μ ω * u (D.x k ω + t / D.p k ω) + μ ω' * u (D.x k ω' - t / D.p k ω')
    have ha : ContinuousAt (fun t : ℝ => D.x k ω + t / D.p k ω) 0 := by fun_prop
    have hb : ContinuousAt (fun t : ℝ => D.x k ω' - t / D.p k ω') 0 := by fun_prop
    have hmax : IsLocalMax g 0 := by
      filter_upwards [ha.eventually (lt_mem_nhds (a := 0) (by simpa using hx k ω)),
        hb.eventually (lt_mem_nhds (a := 0) (by simpa using hx k ω'))] with t h1 h2
      obtain ⟨y, hy1, hy2, hy⟩ := exists_two_change hne (D.x k) (D.x k ω + t / D.p k ω)
        (D.x k ω' - t / D.p k ω')
      have hy0 : (0 : Ω → ℝ) ≤ y := by
        intro i
        by_cases hi : i = ω
        · rw [hi, hy1]
          exact h1.le
        · by_cases hi' : i = ω'
          · rw [hi', hy2]
            exact h2.le
          · rw [hy i hi hi']
            exact D.mem k i
      have hcost := sum_two_change hne (fun i z => D.p k i * z) hy
      have hutil := sum_two_change hne (fun i z => μ i * u z) hy
      simp only [hy1, hy2] at hcost hutil
      have hc0 : D.p k ω * (D.x k ω + t / D.p k ω) - D.p k ω * D.x k ω +
          (D.p k ω' * (D.x k ω' - t / D.p k ω') - D.p k ω' * D.x k ω') = 0 := by
        have := (hp ω).ne'
        have := (hp ω').ne'
        field_simp
        ring
      rw [hc0] at hcost
      have hopt : expectedUtility μ u y ≤ expectedUtility μ u (D.x k) :=
        hu.2 k y hy0 (sub_nonpos.1 hcost.le)
      unfold expectedUtility at hopt
      simp only [g, zero_div, add_zero, sub_zero]
      linarith
    have hda : HasDerivAt (fun t : ℝ => D.x k ω + t / D.p k ω) (1 / D.p k ω) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const _).const_add _
    have hdb : HasDerivAt (fun t : ℝ => D.x k ω' - t / D.p k ω') (-(1 / D.p k ω')) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const _).const_sub _
    have h1 : HasDerivAt u (deriv u (D.x k ω)) (D.x k ω + 0 / D.p k ω) := by
      simpa using (hd _ (hx k ω)).hasDerivAt
    have h2 : HasDerivAt u (deriv u (D.x k ω')) (D.x k ω' - 0 / D.p k ω') := by
      simpa using (hd _ (hx k ω')).hasDerivAt
    have h3 := hmax.hasDerivAt_eq_zero
      (((h1.comp (0 : ℝ) hda).const_mul (μ ω)).add ((h2.comp (0 : ℝ) hdb).const_mul (μ ω')))
    rw [mul_div_assoc, mul_div_assoc]
    linear_combination h3
  have hex : ∀ k, ∃ l : ℝ, 0 < l ∧ ∀ ω, μ ω * deriv u (D.x k ω) = l * D.p k ω := by
    intro k
    rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
    · exact ⟨1, one_pos, fun ω => hΩ.elim ω⟩
    · refine ⟨μ ω₀ * deriv u (D.x k ω₀) / D.p k ω₀, div_pos (mul_pos (hpos ω₀)
        (claim_deriv_pos hu.1 (hx k ω₀) (hd _ (hx k ω₀)))) (D.price_pos k ω₀), fun ω => ?_⟩
      rw [← key k ω ω₀, div_mul_cancel₀ _ (D.price_pos k ω).ne']
  choose lam hl h using hex
  refine ⟨lam, hl, h, fun k ω => ?_⟩
  rw [riskNeutral, mul_div_assoc', ← h, mul_div_cancel_left₀ _ (hpos ω).ne']

/-- **The calculation on p. 117** for a differentiable utility function and interior bundles:
if `x^k_ω₁ > x^k'_ω₂` and `x^k'_ω₃ > x^k_ω₄`, then the product of the ratios of marginal utilities
is at most one, and the multipliers cancel, so that it equals the product of the ratios of
risk-neutral prices. -/
theorem claim_8_1_smooth_pairs [Fintype Ω] (hpos : ∀ ω, 0 < μ ω) {u : ℝ → ℝ}
    (hu : EURationalizes μ u D) (hx : ∀ k ω, 0 < D.x k ω)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ u t) {k k' : κ} {ω₁ ω₂ ω₃ ω₄ : Ω}
    (h1 : D.x k' ω₂ < D.x k ω₁) (h2 : D.x k ω₄ < D.x k' ω₃) :
    deriv u (D.x k ω₁) / deriv u (D.x k' ω₂) * (deriv u (D.x k' ω₃) / deriv u (D.x k ω₄)) ≤ 1 ∧
      deriv u (D.x k ω₁) / deriv u (D.x k' ω₂) * (deriv u (D.x k' ω₃) / deriv u (D.x k ω₄)) =
        riskNeutral μ D k ω₁ / riskNeutral μ D k' ω₂ *
          (riskNeutral μ D k' ω₃ / riskNeutral μ D k ω₄) := by
  have hdp : ∀ k ω, 0 < deriv u (D.x k ω) := fun k ω =>
    claim_deriv_pos hu.1 (hx k ω) (hd _ (hx k ω))
  obtain ⟨lam, hl, -, h⟩ := claim_8_1_first_order hpos hu hx hd
  constructor
  · refine (mul_le_of_le_one_left (div_pos (hdp _ _) (hdp _ _)).le ?_).trans ?_
    · exact (div_le_one (hdp _ _)).2
        (claim_deriv_anti hu.1 (hx _ _) h1 (hd _ (hx _ _)) (hd _ (hx _ _)))
    · exact (div_le_one (hdp _ _)).2
        (claim_deriv_anti hu.1 (hx _ _) h2 (hd _ (hx _ _)) (hd _ (hx _ _)))
  · have hr : ∀ k ω, riskNeutral μ D k ω ≠ 0 := fun k ω => (riskNeutral_pos hpos k ω).ne'
    have hk := (hl k).ne'
    have hk' := (hl k').ne'
    have e2 := hr k' ω₂
    have e4 := hr k ω₄
    rw [h, h, h, h]
    field_simp

end CE.Uncertainty
