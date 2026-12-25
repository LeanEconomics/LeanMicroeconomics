/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiResponseTimes.ChernoffPosterior
import StrzaleckiResponseTimes.StoppingOptimal

/-!
# The Chernoff model: the optimal stopping time

Strzalecki, *Stochastic Choice Theory*, Proposition 9.10 (p. 130; Fudenberg, Strack and Strzalecki,
2018), with a complete proof (`proposition_9_10`), and footnote 15 (`claim_9_6_regret`).

A policy is a stopping time `τ`, which may be infinite, and a choice `χ` that is known at time `τ`
(`IsPolicy`). Its value is `E[S χ] - c E[τ]` (`policyValue`), which is `-∞` if `E[τ] = ∞`. The
theorem: there is a decreasing function `k`, which depends only on `σ₀`, `σ` and `c`, such that
stopping at `inf {t ≥ 0 : |μ t| ≥ k t}` and choosing the option with the higher posterior mean is
optimal among all policies. With equal prior means the same time is `inf {t ≥ 0 : |M t| ≥ b t}` for
the net signal `M = M ℓ - M r`, with `b t = k t σ² / σ t²`.

Departures from the text. The proposition speaks of "the" optimal stopping time `τ*`; that two
optimal times agree almost surely is not proved here. The function `k` is shown to be nonnegative,
and the optimal time to be finite almost surely with a finite mean.
-/

namespace Strzalecki.ResponseTimes

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {μ₀ : Bool → ℝ} {σ₀ σ : ℝ≥0} {S : Bool → Ω → ℝ} {B : Bool → ℝ≥0 → Ω → ℝ} {c : ℝ}

/-! ## Policies -/

/-- **A policy** (Strzalecki, Section 9.6): the stopping time `τ`, with `∞` for never, and the
choice `χ`, which is known at time `τ`. -/
def IsPolicy (F : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0∞) (χ : Ω → Bool) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[F t] {ω | τ ω ≤ t} ∧
    MeasurableSet[F t] ({ω | χ ω = true} ∩ {ω | τ ω ≤ t})

/-- **The value of a policy**: the expected true utility of the chosen option less the expected
cost, `E[S χ] - c E[τ]`. It is `-∞` if the expected time is infinite. -/
noncomputable def policyValue (S : Bool → Ω → ℝ) (c : ℝ) (τ : Ω → ℝ≥0∞) (χ : Ω → Bool)
    (P : Measure Ω) : EReal :=
  ((∫ ω, S (χ ω) ω ∂P : ℝ) : EReal) - ((ENNReal.ofReal c * ∫⁻ ω, τ ω ∂P : ℝ≥0∞) : EReal)

/-- The first time at which the path `m` reaches the boundary `k`, above or below:
`inf {t ≥ 0 : |m t| ≥ k t}`, which is `∞` if the boundary is never reached. -/
noncomputable def crossingTime (k m : ℝ≥0 → ℝ) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : k t ≤ |m t|, (t : ℝ≥0∞)

/-- The crossing time is the hitting time if the boundary is reached. -/
theorem crossingTime_eq {k m : ℝ≥0 → ℝ} (h : Hits k m) : crossingTime k m = hitTime k m := by
  unfold crossingTime
  refine le_antisymm ?_ (le_iInf fun t => le_iInf fun ht => ENNReal.coe_le_coe.2 (hitTime_le ht))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt (s := {t | k t ≤ |m t|}) h
    (lt_add_of_pos_right (hitTime k m) hε)
  refine (iInf₂_le t ht).trans ?_
  exact_mod_cast h1.le

/-- The crossing time is infinite if the boundary is not reached. -/
theorem crossingTime_of_not_hits {k m : ℝ≥0 → ℝ} (h : ¬ Hits k m) : crossingTime k m = ∞ := by
  unfold crossingTime
  exact iInf_eq_top.2 fun t => iInf_eq_top.2 fun ht => absurd ⟨t, ht⟩ h

/-- The policy value when the expected time is finite. -/
theorem policyValue_of_ne_top (hc : 0 < c) {τ : Ω → ℝ≥0∞} (χ : Ω → Bool)
    (hτ : ∫⁻ ω, τ ω ∂P ≠ ∞) : policyValue S c τ χ P
      = ((∫ ω, S (χ ω) ω ∂P - c * (∫⁻ ω, τ ω ∂P).toReal : ℝ) : EReal) := by
  unfold policyValue
  rw [← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hτ),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← EReal.coe_sub]

/-- **A policy is worth the expected posterior mean of the option it chooses.** For a policy with
a finite expected time, `E[S χ]` is the average of the prior means plus `E|μ τ| / 2` at most, with
equality if the policy chooses the option with the higher posterior mean. -/
theorem IsChernoffModel.integral_choice (h : IsChernoffModel μ₀ σ₀ σ S B P) {τ : Ω → ℝ≥0∞}
    {χ : Ω → Bool} (hp : IsPolicy h.info τ χ) (hτ : ∀ᵐ ω ∂P, τ ω ≠ ∞) :
    ∫ ω, S (χ ω) ω ∂P ≤ (μ₀ true + μ₀ false) / 2
        + ∫ ω, |postDiff μ₀ σ₀ σ S B (τ ω).toNNReal ω| / 2 ∂P ∧
      ((∀ᵐ ω ∂P, χ ω = true ↔ 0 ≤ postDiff μ₀ σ₀ σ S B (τ ω).toNNReal ω) →
        ∫ ω, S (χ ω) ω ∂P = (μ₀ true + μ₀ false) / 2
          + ∫ ω, |postDiff μ₀ σ₀ σ S B (τ ω).toNNReal ω| / 2 ∂P) := by
  classical
  have hP := h.isProbabilityMeasure
  have hX := isLearningProcess_postDiff h
  set X := postDiff μ₀ σ₀ σ S B with hXdef
  set T : Ω → ℝ≥0 := fun ω => (τ ω).toNNReal with hT
  set E : Set Ω := {ω | τ ω ≠ ∞} with hE
  set A : Set Ω := {ω | χ ω = true} with hA
  have hET : ∀ t, E ∩ {ω | T ω ≤ t} = {ω | τ ω ≤ t} := fun t => by
    ext ω
    simp only [hE, hT, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← ENNReal.coe_toNNReal h1]
      exact ENNReal.coe_le_coe.2 h2
    · intro h1
      have h2 : τ ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
      rw [← ENNReal.coe_toNNReal h2] at h1
      exact ⟨h2, ENNReal.coe_le_coe.1 h1⟩
  have hF1 : ∀ t, MeasurableSet[h.info t] ((A ∩ E) ∩ {ω | T ω ≤ t}) := fun t => by
    rw [Set.inter_assoc, hET]
    exact (hp t).2
  have hF2 : ∀ t, MeasurableSet[h.info t] ((E \ A) ∩ {ω | T ω ≤ t}) := fun t => by
    have e : (E \ A) ∩ {ω | T ω ≤ t} = {ω | τ ω ≤ t} \ (A ∩ {ω | τ ω ≤ t}) := by
      rw [← hET t]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [e]
    exact (hp t).1.diff (hp t).2
  have hm1 : MeasurableSet (A ∩ E) := measurableSet_of_forall_inter_le hF1
  have hm2 : MeasurableSet (E \ A) := measurableSet_of_forall_inter_le hF2
  have hs : ∀ t, StronglyMeasurable[h.info t] (X t) := fun t => (hX.1 t).stronglyMeasurable
  obtain ⟨i1, o1⟩ := optional_sampling hX.2.2.2.1 hX.2.2.2.2 hs hX.2.1 hF1
  obtain ⟨i2, o2⟩ := optional_sampling hX.2.2.2.1 hX.2.2.2.2 hs hX.2.1 hF2
  have I1 : IntegrableOn (fun ω => X (T ω) ω) (A ∩ E) P := i1.integrable one_le_two
  have I2 : IntegrableOn (fun ω => X (T ω) ω) (E \ A) P := i2.integrable one_le_two
  have hSi := fun x => (h.memLp_utility x).integrable one_le_two
  have hζ : Integrable (fun ω => S true ω - S false ω) P := (hSi true).sub (hSi false)
  have hsum : Integrable (fun ω => (S true ω + S false ω) / 2) P :=
    ((hSi true).add (hSi false)).div_const 2
  have hdisj : Disjoint (A ∩ E) (E \ A) := Set.disjoint_left.2 fun ω h1 h2 => h2.2 h1.1
  have huniv : (A ∩ E ∪ E \ A : Set Ω) =ᵐ[P] Set.univ := by
    refine eventuallyEqSet_univ.2 ?_
    filter_upwards [hτ] with ω hω
    by_cases h1 : ω ∈ A
    · exact Or.inl ⟨h1, hω⟩
    · exact Or.inr ⟨hω, h1⟩
  -- splitting an integral into the two events
  have hsplit : ∀ f : Ω → ℝ, IntegrableOn f (A ∩ E) P → IntegrableOn f (E \ A) P →
      ∫ ω, f ω ∂P = ∫ ω in A ∩ E, f ω ∂P + ∫ ω in E \ A, f ω ∂P := fun f h1 h2 => by
    rw [← setIntegral_union hdisj hm2 h1 h2, setIntegral_congr_set huniv, setIntegral_univ]
  have e1 : ∫ ω in A ∩ E, S (χ ω) ω ∂P
      = ∫ ω in A ∩ E, ((S true ω + S false ω) / 2 + (S true ω - S false ω) / 2) ∂P := by
    refine setIntegral_congr_fun hm1 fun ω hω => ?_
    have : χ ω = true := hω.1
    simp only [this]
    ring
  have e2 : ∫ ω in E \ A, S (χ ω) ω ∂P
      = ∫ ω in E \ A, ((S true ω + S false ω) / 2 - (S true ω - S false ω) / 2) ∂P := by
    refine setIntegral_congr_fun hm2 fun ω hω => ?_
    have : χ ω = false := by simpa [hA] using hω.2
    simp only [this]
    ring
  have J1 : IntegrableOn (fun ω => S (χ ω) ω) (A ∩ E) P :=
    (hSi true).integrableOn.congr_fun (fun ω hω => by
      have : χ ω = true := hω.1
      simp only [this]) hm1
  have J2 : IntegrableOn (fun ω => S (χ ω) ω) (E \ A) P :=
    (hSi false).integrableOn.congr_fun (fun ω hω => by
      have : χ ω = false := by simpa [hA] using hω.2
      simp only [this]) hm2
  have hmean : ∫ ω, (S true ω + S false ω) / 2 ∂P = (μ₀ true + μ₀ false) / 2 := by
    rw [integral_div, integral_add (hSi _) (hSi _), (h.2.2.2.2.2.1 true).integral_eq,
      (h.2.2.2.2.2.1 false).integral_eq, integral_id_gaussianReal, integral_id_gaussianReal]
  have hval : ∫ ω, S (χ ω) ω ∂P = (μ₀ true + μ₀ false) / 2
      + (∫ ω in A ∩ E, X (T ω) ω / 2 ∂P + ∫ ω in E \ A, -(X (T ω) ω / 2) ∂P) := by
    rw [hsplit _ J1 J2, e1, e2,
      integral_add hsum.integrableOn (hζ.div_const 2).integrableOn,
      integral_sub hsum.integrableOn (hζ.div_const 2).integrableOn, ← hmean,
      hsplit _ hsum.integrableOn hsum.integrableOn, integral_neg]
    simp only [integral_div, o1, o2]
    ring
  have K1 : IntegrableOn (fun ω => |X (T ω) ω| / 2) (A ∩ E) P := I1.abs.div_const 2
  have K2 : IntegrableOn (fun ω => |X (T ω) ω| / 2) (E \ A) P := I2.abs.div_const 2
  rw [hval, hsplit _ K1 K2]
  constructor
  · have h1 : ∫ ω in A ∩ E, X (T ω) ω / 2 ∂P ≤ ∫ ω in A ∩ E, |X (T ω) ω| / 2 ∂P :=
      integral_mono (I1.div_const 2) K1 fun ω => by
        have := le_abs_self (X (T ω) ω)
        beta_reduce
        linarith
    have h2 : ∫ ω in E \ A, -(X (T ω) ω / 2) ∂P ≤ ∫ ω in E \ A, |X (T ω) ω| / 2 ∂P :=
      integral_mono (I2.div_const 2).neg K2 fun ω => by
        have := neg_le_abs (X (T ω) ω)
        beta_reduce
        linarith
    linarith
  · intro hχ
    have h1 : ∫ ω in A ∩ E, X (T ω) ω / 2 ∂P = ∫ ω in A ∩ E, |X (T ω) ω| / 2 ∂P := by
      refine setIntegral_congr_ae hm1 ?_
      filter_upwards [hχ] with ω hω hmem
      rw [abs_of_nonneg (hω.1 hmem.1)]
    have h2 : ∫ ω in E \ A, -(X (T ω) ω / 2) ∂P = ∫ ω in E \ A, |X (T ω) ω| / 2 ∂P := by
      refine setIntegral_congr_ae hm2 ?_
      filter_upwards [hχ] with ω hω hmem
      have : X (T ω) ω < 0 := not_le.1 fun h3 => hmem.2 (hω.2 h3)
      rw [abs_of_neg this]
      ring
    rw [h1, h2]

/-! ## The optimal policy -/

/-- The boundary `k` of Proposition 9.10. -/
noncomputable def chernoffBoundary (σ₀ σ : ℝ≥0) (c : ℝ) : ℝ≥0 → ℝ := stopLevel (diffVar σ₀ σ) c

/-- The choice at the time `τ`: the option with the higher posterior mean. -/
noncomputable def bestChoice (X : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) : Bool :=
  open Classical in decide (0 ≤ X (τ ω).toNNReal ω)

/-- **Optimality of the boundary policy.** Stopping when the posterior mean difference reaches
`chernoffBoundary`, and choosing the option with the higher posterior mean, is a policy; it stops
almost surely, with a finite expected time; and no policy has a higher value. -/
theorem chernoff_optimal (h : IsChernoffModel μ₀ σ₀ σ S B P) (hc : 0 < c) :
    let X := postDiff μ₀ σ₀ σ S B
    let τ := fun ω => crossingTime (chernoffBoundary σ₀ σ c) (X · ω)
    IsPolicy h.info τ (bestChoice X τ) ∧ (∀ᵐ ω ∂P, τ ω ≠ ∞) ∧ ∫⁻ ω, τ ω ∂P ≠ ∞ ∧
      ∀ τ' χ', IsPolicy h.info τ' χ' →
        policyValue S c τ' χ' P ≤ policyValue S c τ (bestChoice X τ) P := by
  classical
  intro X τ
  have hP := h.isProbabilityMeasure
  have hX : IsLearningProcess h.info X _ _ P := isLearningProcess_postDiff h
  have hv := isLearningCurve_diffVar (σ₀ := σ₀) h.2.1
  have hL : 0 < 2 * σ₀ ^ 4 / σ ^ 2 := by
    have h1 := h.1
    have h2 := h.2.1
    positivity
  obtain ⟨hhit, hint, hopt⟩ := stopLevel_optimal hX hv hL hc
  set k := stopLevel (diffVar σ₀ σ) c with hk
  have hτhit : ∀ ω, Hits k (X · ω) → τ ω = hitTime k (X · ω) := fun ω hω => crossingTime_eq hω
  have hτle : ∀ (t : ℝ≥0) ω, τ ω ≤ t ↔ Hits k (X · ω) ∧ hitTime k (X · ω) ≤ t := fun t ω => by
    by_cases hω : Hits k (X · ω)
    · rw [hτhit ω hω, ENNReal.coe_le_coe]
      simp [hω]
    · have : τ ω = ∞ := crossingTime_of_not_hits hω
      simp [this, hω]
  have hpol : IsPolicy h.info τ (bestChoice X τ) := fun t => by
    constructor
    · have e : {ω | τ ω ≤ t} = {ω | Hits k (X · ω)} ∩ {ω | hitTime k (X · ω) ≤ t} :=
        Set.ext fun ω => hτle t ω
      rw [e]
      exact hX.measurableSet_stop hv hL hc t
    · have hB : MeasurableSet {p : ℝ≥0 × ℝ | 0 ≤ p.2} :=
        measurableSet_le measurable_const measurable_snd
      have h1 := measurableSet_hit_event (c := k) hX.1 hX.2.1
        (fun ω => isClosed_stopLevel_hit hv hL hc (hX.2.1 ω))
        (measurableSet_exists_stopLevel_hit hv hL hc hX.1 hX.2.1) hB t
      convert! h1 using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hτle, bestChoice, decide_eq_true_eq]
      constructor
      · rintro ⟨h2, h3, h4⟩
        rw [hτhit ω h3, ENNReal.toNNReal_coe] at h2
        exact ⟨⟨h3, h2⟩, h4⟩
      · rintro ⟨⟨h3, h2⟩, h4⟩
        rw [hτhit ω h3, ENNReal.toNNReal_coe]
        exact ⟨h2, h3, h4⟩
  have hfin : ∀ᵐ ω ∂P, τ ω ≠ ∞ := by
    filter_upwards [hhit] with ω hω
    rw [hτhit ω hω]
    exact ENNReal.coe_ne_top
  have hlint : ∫⁻ ω, τ ω ∂P = ENNReal.ofReal (∫ ω, (hitTime k (X · ω) : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => NNReal.coe_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hhit] with ω hω
    rw [hτhit ω hω, ENNReal.ofReal_coe_nnreal]
  have hne : ∫⁻ ω, τ ω ∂P ≠ ∞ := by
    rw [hlint]
    exact ENNReal.ofReal_ne_top
  refine ⟨hpol, hfin, hne, fun τ' χ' hp' => ?_⟩
  by_cases ht : ∫⁻ ω, τ' ω ∂P = ∞
  · unfold policyValue
    rw [ht, ENNReal.mul_top (by simpa using hc)]
    simp
  · rw [policyValue_of_ne_top hc _ ht, policyValue_of_ne_top hc _ hne, EReal.coe_le_coe_iff]
    have hτ'm : Measurable τ' := by
      refine measurable_of_Iic fun a => ?_
      induction a with
      | top => simp
      | coe a => exact h.info.le a _ (hp' a).1
    have hfin' : ∀ᵐ ω ∂P, τ' ω ≠ ∞ := by
      filter_upwards [ae_lt_top hτ'm ht] with ω hω using hω.ne
    have h1 := (h.integral_choice hp' hfin').1
    have h2 := (h.integral_choice hpol hfin).2 (Eventually.of_forall fun ω => by
      simp only [bestChoice, decide_eq_true_eq]
      rfl)
    have hE : ∀ t : ℝ≥0, MeasurableSet[h.info t]
        ({ω | τ' ω ≠ ∞} ∩ {ω | (τ' ω).toNNReal ≤ t}) := fun t => by
      convert! (hp' t).1 using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h3, h4⟩
        rw [← ENNReal.coe_toNNReal h3]
        exact ENNReal.coe_le_coe.2 h4
      · intro h3
        have h4 : τ' ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h3
        rw [← ENNReal.coe_toNNReal h4] at h3
        exact ⟨h4, ENNReal.coe_le_coe.1 h3⟩
    have h3 := hopt _ (fun ω => (τ' ω).toNNReal) hE hfin'
      (integrable_toReal_of_lintegral_ne_top hτ'm.aemeasurable ht)
    have h4 : ∫ ω, ((τ' ω).toNNReal : ℝ) ∂P = (∫⁻ ω, τ' ω ∂P).toReal :=
      integral_toReal hτ'm.aemeasurable (ae_lt_top hτ'm ht)
    have h5 : (∫⁻ ω, τ ω ∂P).toReal = ∫ ω, (hitTime k (X · ω) : ℝ) ∂P := by
      rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun ω => NNReal.coe_nonneg _)]
    have h6 : ∫ ω, |X (τ ω).toNNReal ω| / 2 ∂P
        = ∫ ω, |X (hitTime k (X · ω)) ω| / 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hhit] with ω hω
      rw [hτhit ω hω, ENNReal.toNNReal_coe]
    rw [h4] at h3
    rw [h5]
    change _ = _ + ∫ ω, |X (τ ω).toNNReal ω| / 2 ∂P at h2
    rw [h6] at h2
    linarith

/-- The net signal `M t = M ℓ t - M r t` (Strzalecki, p. 130). -/
def netSignal (S : Bool → Ω → ℝ) (B : Bool → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  signal S B σ true t ω - signal S B σ false t ω

/-- **Proposition 9.10** (Strzalecki, p. 130; Fudenberg, Strack and Strzalecki, 2018). For all
`σ₀, σ, c > 0` there is a decreasing function `k ≥ 0` such that in every Chernoff model with these
parameters it is optimal to stop at `τ* = inf {t ≥ 0 : |μ t| ≥ k t}`, where `μ t` is the posterior
mean difference, and to choose the option with the higher posterior mean: no policy has a higher
value, and `τ*` is finite almost surely, with a finite mean. Moreover, there is a function `b` such
that `τ* = inf {t ≥ 0 : |M t| ≥ b t}` for the net signal `M` whenever the prior means are equal. -/
theorem proposition_9_10 {σ₀ σ : ℝ≥0} (h0 : 0 < σ₀) (hσ : 0 < σ) (hc : 0 < c) :
    ∃ k b : ℝ≥0 → ℝ, Antitone k ∧ (∀ t, 0 ≤ k t) ∧
      ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {μ₀ : Bool → ℝ} {S : Bool → Ω → ℝ}
        {B : Bool → ℝ≥0 → Ω → ℝ} (h : IsChernoffModel μ₀ σ₀ σ S B P),
        let X := postDiff μ₀ σ₀ σ S B
        let τ := fun ω => crossingTime k (X · ω)
        IsPolicy h.info τ (bestChoice X τ) ∧ (∀ᵐ ω ∂P, τ ω ≠ ∞) ∧ ∫⁻ ω, τ ω ∂P ≠ ∞ ∧
        (∀ τ' χ', IsPolicy h.info τ' χ' →
          policyValue S c τ' χ' P ≤ policyValue S c τ (bestChoice X τ) P) ∧
        (μ₀ true = μ₀ false → τ = fun ω => crossingTime b (netSignal S B σ · ω)) := by
  have hv := isLearningCurve_diffVar (σ₀ := σ₀) hσ
  have hL : 0 < 2 * σ₀ ^ 4 / σ ^ 2 := by positivity
  refine ⟨chernoffBoundary σ₀ σ c, fun t => chernoffBoundary σ₀ σ c t * (σ ^ 2 / postVar σ₀ σ t),
    antitone_stopLevel hv hL hc, stopLevel_nonneg _ _, ?_⟩
  intro Ω mΩ P μ₀ S B h X τ
  obtain ⟨h1, h2, h3, h4⟩ := chernoff_optimal h hc
  refine ⟨h1, h2, h3, h4, fun hμ => funext fun ω => ?_⟩
  have hp : ∀ t, (0 : ℝ) < postVar σ₀ σ t := fun t => by
    have : 0 < postVar σ₀ σ t := by unfold postVar; positivity
    exact this
  have hs : (0 : ℝ) < σ := hσ
  have e : ∀ t, X t ω = netSignal S B σ t ω * (postVar σ₀ σ t / σ ^ 2) := fun t => by
    simp only [X, postDiff, postMean, netSignal, hμ]
    ring
  have e2 : ∀ t, chernoffBoundary σ₀ σ c t ≤ |X t ω|
      ↔ chernoffBoundary σ₀ σ c t * (σ ^ 2 / postVar σ₀ σ t) ≤ |netSignal S B σ t ω| := fun t => by
    have h5 := hp t
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (postVar σ₀ σ t : ℝ) / σ ^ 2),
      ← div_le_iff₀ (by positivity), div_div_eq_mul_div, mul_div_assoc]
  simp only [τ, crossingTime, e2]

/-! ## Regret -/

/-- **The expected regret of a policy** (Strzalecki, footnote 15): the expected difference between
the higher true utility and the true utility of the choice, plus the expected cost. -/
noncomputable def policyRegret (S : Bool → Ω → ℝ) (c : ℝ) (τ : Ω → ℝ≥0∞) (χ : Ω → Bool)
    (P : Measure Ω) : EReal :=
  ((∫ ω, max (S true ω) (S false ω) ∂P - ∫ ω, S (χ ω) ω ∂P : ℝ) : EReal)
    + ((ENNReal.ofReal c * ∫⁻ ω, τ ω ∂P : ℝ≥0∞) : EReal)

/-- **Chernoff's formulation is equivalent** (Strzalecki, footnote 15): one policy has a higher
value than another if and only if it has a lower expected regret. -/
theorem claim_9_6_regret (S : Bool → Ω → ℝ) (c : ℝ) (τ τ' : Ω → ℝ≥0∞) (χ χ' : Ω → Bool)
    (P : Measure Ω) : policyValue S c τ' χ' P ≤ policyValue S c τ χ P
      ↔ policyRegret S c τ χ P ≤ policyRegret S c τ' χ' P := by
  unfold policyValue policyRegret
  generalize ENNReal.ofReal c * ∫⁻ ω, τ ω ∂P = C
  generalize ENNReal.ofReal c * ∫⁻ ω, τ' ω ∂P = C'
  generalize ∫ ω, max (S true ω) (S false ω) ∂P = M
  generalize ∫ ω, S (χ ω) ω ∂P = a
  generalize ∫ ω, S (χ' ω) ω ∂P = a'
  have t1 : ∀ r : ℝ, (r : EReal) + ((∞ : ℝ≥0∞) : EReal) = ⊤ := fun r => by
    rw [EReal.coe_ennreal_top, EReal.coe_add_top]
  have t2 : ∀ r : ℝ, (r : EReal) - ((∞ : ℝ≥0∞) : EReal) = ⊥ := fun r => by simp
  have t3 : ∀ C : ℝ≥0, ((C : ℝ≥0∞) : EReal) = ((C : ℝ) : EReal) := fun _ => rfl
  induction C with
  | top =>
    rw [t1, t2, le_bot_iff, top_le_iff]
    induction C' with
    | top => rw [t1, t2]; simp only
    | coe C' =>
      rw [t3, ← EReal.coe_sub, ← EReal.coe_add]
      exact ⟨fun h => absurd h (EReal.coe_ne_bot _), fun h => absurd h (EReal.coe_ne_top _)⟩
  | coe C =>
    induction C' with
    | top =>
      rw [t1, t2]
      exact ⟨fun _ => le_top, fun _ => bot_le⟩
    | coe C' =>
      rw [t3, t3, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

end Strzalecki.ResponseTimes
