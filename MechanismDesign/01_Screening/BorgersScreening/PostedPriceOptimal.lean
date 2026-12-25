/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersScreening.ExtremePoints
import BorgersScreening.RevelationPrinciple
import BorgersScreening.SellerRevenue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A posted price is an optimal selling mechanism

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 2.2 (pp. 16-18).

* `revenueFunctional`: expected revenue as a continuous linear function on `L¹`. The measure is the
  sum of the law of types and Lebesgue measure on `[lo, hi]`; for the book's `F` it has the
  same null sets as Lebesgue measure. (With Lebesgue measure alone the functional need not be
  continuous on the whole space; see the module `RevenueContinuity`.)
* `exists_nonstochastic_optimum`: the book's argument. By Lemma 2.6, Proposition 2.4 and Lemma 2.7
  some increasing allocation with values in `{0, 1}` maximises revenue.
* `proposition_2_5`: a price that maximises `p (1 - F(p))` is optimal among all incentive compatible
  and individually rational direct mechanisms. `proposition_2_5_general` is the version for an
  arbitrary law of types on `[lo, hi]`, with `1 - F(p)` replaced by the probability of a value of at
  least `p`. No regularity assumption is made, and the measurability of the competing mechanisms
  follows from incentive compatibility.
* `proposition_2_5_all_mechanisms`: the same among all selling procedures, by Proposition 2.1.
* `ruleRevenue_eq_mixture`, `ruleRevenue_le_elementary`: a second proof without extreme points.
  Every increasing allocation is a mixture of posted prices.
* `proposition_2_5_unique`: if the optimal price `p` is unique, every optimal mechanism coincides
  with the posted price at all types except possibly `p` itself.
  `claim_2_2_mixture_optimal`: with two optimal prices there are stochastic optimal mechanisms.
-/

namespace Borgers.Screening

open MeasureTheory Filter MWG.MechanismDesign

/-! ### Revenue as a continuous linear functional -/

variable {m : Measure ℝ} {lo hi : ℝ}

theorem integrable_weight_mul {n r : Measure ℝ} (hr : r ≤ n) {w : ℝ → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (f : Lp ℝ 1 n) : Integrable (fun x => w x * f x) r :=
  ((L1.integrable_coeFn f).mono_measure hr).bdd_mul hw.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- The functional `f ↦ ∫ w f dr` on `L¹(n)`, for a bounded weight `w` and a measure `r ≤ n`. -/
noncomputable def weightedIntegral {n r : Measure ℝ} (hr : r ≤ n) {w : ℝ → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) : Lp ℝ 1 n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, w x * f x ∂r
      map_add' := fun f g => by
        rw [← integral_add (integrable_weight_mul hr hw hC f) (integrable_weight_mul hr hw hC g)]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.absolutelyContinuous_of_le hr).ae_le (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(Measure.absolutelyContinuous_of_le hr).ae_le (Lp.coeFn_smul c f)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    C fun f => by
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have hi1 := (L1.integrable_coeFn f).norm
      change ‖∫ x, w x * f x ∂r‖ ≤ C * ‖f‖
      calc ‖∫ x, w x * f x ∂r‖ ≤ ∫ x, C * ‖f x‖ ∂r := by
            refine norm_integral_le_of_norm_le ((hi1.mono_measure hr).const_mul C)
              (Eventually.of_forall fun x => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
        _ = C * ∫ x, ‖f x‖ ∂r := integral_const_mul _ _
        _ ≤ C * ∫ x, ‖f x‖ ∂n := mul_le_mul_of_nonneg_left
            (integral_mono_measure hr (Eventually.of_forall fun x => norm_nonneg _) hi1) hC0
        _ = C * ‖f‖ := by rw [L1.norm_eq_integral_norm]

theorem weightedIntegral_apply {n r : Measure ℝ} (hr : r ≤ n) {w : ℝ → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (f : Lp ℝ 1 n) :
    weightedIntegral hr hw hC f = ∫ x, w x * f x ∂r := rfl

/-- The reference measure: the law of types plus Lebesgue measure on `[lo, hi]`. -/
noncomputable def referenceMeasure (m : Measure ℝ) (lo hi : ℝ) : Measure ℝ :=
  m + volume.restrict (Set.Icc lo hi)

theorem law_le_referenceMeasure : m ≤ referenceMeasure m lo hi := Measure.le_add_right le_rfl

theorem lebesgue_le_referenceMeasure :
    volume.restrict (Set.Icc lo hi) ≤ referenceMeasure m lo hi := Measure.le_add_left le_rfl

theorem referenceMeasure_compl (hm : m (Set.Icc lo hi)ᶜ = 0) :
    referenceMeasure m lo hi (Set.Icc lo hi)ᶜ = 0 := by
  rw [referenceMeasure, Measure.add_apply, hm, Measure.restrict_apply measurableSet_Icc.compl]
  simp

theorem measurable_tail (m : Measure ℝ) [IsFiniteMeasure m] :
    Measurable fun x => m.real (Set.Ici x) :=
  Antitone.measurable fun _ _ hxy => measureReal_mono (Set.Ici_subset_Ici.2 hxy)

theorem abs_projIcc_le (hle : lo ≤ hi) (h0 : 0 ≤ lo) (x : ℝ) :
    |(Set.projIcc lo hi hle x : ℝ)| ≤ hi := by
  have := (Set.projIcc lo hi hle x).2
  rw [abs_of_nonneg (h0.trans this.1)]
  exact this.2

theorem abs_tail_le (m : Measure ℝ) [IsFiniteMeasure m] (x : ℝ) :
    |m.real (Set.Ici x)| ≤ m.real Set.univ := by
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

/-- Börgers, p. 16: the seller's objective, the expected value of (2.15), as a continuous linear
function of the allocation: `f ↦ ∫ θ f(θ) dm - ∫_{lo}^{hi} f(x) m[x, ∞) dx`. -/
noncomputable def revenueFunctional (m : Measure ℝ) [IsFiniteMeasure m] (hle : lo ≤ hi)
    (h0 : 0 ≤ lo) : Lp ℝ 1 (referenceMeasure m lo hi) →L[ℝ] ℝ :=
  weightedIntegral (law_le_referenceMeasure (m := m) (lo := lo) (hi := hi))
      (continuous_subtype_val.comp continuous_projIcc).measurable (abs_projIcc_le hle h0) -
    weightedIntegral (lebesgue_le_referenceMeasure (m := m) (lo := lo) (hi := hi))
      (measurable_tail m) (abs_tail_le m)

/-- On `M` the functional is the seller's expected revenue (Börgers, p. 16). -/
theorem revenueFunctional_apply [IsProbabilityMeasure m] (hle : lo ≤ hi) (h0 : 0 ≤ lo)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {f : Lp ℝ 1 (referenceMeasure m lo hi)} {q : ℝ → ℝ}
    (hq : q ∈ IncreasingRules lo hi) (hf : f =ᵐ[referenceMeasure m lo hi] q) :
    revenueFunctional m hle h0 f = ruleRevenue m lo q := by
  have h1 : f =ᵐ[m] q :=
    (Measure.absolutelyContinuous_of_le law_le_referenceMeasure).ae_le hf
  have h2 : f =ᵐ[volume.restrict (Set.Icc lo hi)] q :=
    (Measure.absolutelyContinuous_of_le lebesgue_le_referenceMeasure).ae_le hf
  rw [ruleRevenue_eq h0 hle hm hq.1 hq.2, revenueFunctional, sub_apply,
    weightedIntegral_apply, weightedIntegral_apply, intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [h1, mem_ae_iff.2 hm] with x hx hx'
    rw [hx, Function.comp_apply, Set.projIcc_of_mem hle hx']
  · refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx, mul_comm]

/-- Börgers, p. 16: expected revenue is linear in `q`. -/
theorem claim_2_2_revenue_linear [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {p q : ℝ → ℝ} (hp : p ∈ IncreasingRules lo hi)
    (hq : q ∈ IncreasingRules lo hi) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ruleRevenue m lo (fun θ => a * p θ + b * q θ) =
      a * ruleRevenue m lo p + b * ruleRevenue m lo q := by
  have hr : (fun θ => a * p θ + b * q θ) ∈ IncreasingRules lo hi :=
    convex_increasingRules lo hi hp hq ha hb hab
  have : IsFiniteMeasure (referenceMeasure m lo hi) := by
    unfold referenceMeasure; infer_instance
  have hc := referenceMeasure_compl hm
  obtain ⟨f, -, hf⟩ := exists_class_of_mem hc hp
  obtain ⟨g, -, hg⟩ := exists_class_of_mem hc hq
  have hfg : (a • f + b • g : Lp ℝ 1 (referenceMeasure m lo hi))
      =ᵐ[referenceMeasure m lo hi] fun θ => a * p θ + b * q θ := by
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
      Lp.coeFn_smul b g] with x h1 h2 h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h1, h2, smul_eq_mul, smul_eq_mul]
  rw [← revenueFunctional_apply hle h0 hm hr hfg, ← revenueFunctional_apply hle h0 hm hp hf,
    ← revenueFunctional_apply hle h0 hm hq hg, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]

/-! ### The extreme point argument -/

/-- Börgers, p. 17: the seller can restrict attention to nonstochastic allocations. Some increasing
allocation with values in `{0, 1}` maximises expected revenue among all increasing allocations with
values in `[0, 1]`. The proof combines Lemma 2.6, Proposition 2.4 and Lemma 2.7. -/
theorem exists_nonstochastic_optimum [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) : ∃ q ∈ IncreasingRules lo hi, (∀ θ, q θ = 0 ∨ q θ = 1) ∧
      ∀ q' ∈ IncreasingRules lo hi, ruleRevenue m lo q' ≤ ruleRevenue m lo q := by
  have : IsFiniteMeasure (referenceMeasure m lo hi) := by
    unfold referenceMeasure; infer_instance
  have hc := referenceMeasure_compl hm
  obtain ⟨hcomp, hconv, hne⟩ := lemma_2_6_general hle hc
  obtain ⟨-, e, he, hmax⟩ := proposition_2_4 hcomp hconv hne (revenueFunctional m hle h0)
  have h01 := (lemma_2_7_general hle hc he.1).1 he
  obtain ⟨r, hr, her⟩ := he.1
  -- a representative with values in `{0, 1}` at every type
  let q : ℝ → ℝ := fun θ => if 1 / 2 ≤ r θ then 1 else 0
  have hq : q ∈ IncreasingRules lo hi := by
    refine ⟨fun x hx y hy hxy => ?_, fun x _ => ?_⟩
    · have := hr.1 hx hy hxy
      simp only [q]
      split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
    · simp only [q]
      split_ifs <;> norm_num
  have heq : e =ᵐ[referenceMeasure m lo hi] q := by
    filter_upwards [h01, her] with θ h1 h2
    rw [h2] at h1 ⊢
    rcases h1 with h | h <;> simp only [q, h] <;> norm_num
  refine ⟨q, hq, fun θ => ?_, fun q' hq' => ?_⟩
  · simp only [q]
    split_ifs <;> simp
  · obtain ⟨f, hf, hfq⟩ := exists_class_of_mem hc hq'
    rw [← revenueFunctional_apply hle h0 hm hq heq, ← revenueFunctional_apply hle h0 hm hq' hfq]
    exact hmax f hf

/-- The revenue from an increasing allocation is at most the revenue from the best posted price. -/
theorem ruleRevenue_le [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {B : ℝ} (hB : ∀ p ∈ Set.Icc lo hi, p * m.real (Set.Ici p) ≤ B)
    {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) : ruleRevenue m lo q ≤ B := by
  obtain ⟨e, he, h01, hmax⟩ := exists_nonstochastic_optimum h0 hle hm
  obtain ⟨p, hp, -, h⟩ := ruleRevenue_nonstochastic_le h0 hle hm he.1 fun θ _ => h01 θ
  exact (hmax q hq).trans (h.trans (hB p hp))

/-- **Proposition 2.5 for an arbitrary law of types** `m` on `[lo, hi]`, `0 ≤ lo` (Börgers,
pp. 17-18). If `p` maximises `p · m [p, ∞)` over `[lo, hi]`, then posting the price `p`, with
indifferent types buying, maximises expected revenue among all direct mechanisms that are incentive
compatible and individually rational on `[lo, hi]`. -/
theorem proposition_2_5_general [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {p : ℝ} (hmax : ∀ p' ∈ Set.Icc lo hi,
      p' * m.real (Set.Ici p') ≤ p * m.real (Set.Ici p)) :
    (postedPrice p 1).IsOptimal m (Set.Icc lo hi) := by
  refine ⟨postedPrice_isFeasible ⟨zero_le_one, le_rfl⟩ _, fun K hK => ?_⟩
  rw [postedPrice_one_revenue]
  exact (revenue_eq_ruleRevenue h0 hle hm hK).2.trans
    (ruleRevenue_le h0 hle hm hmax ⟨hK.2.1.monotoneOn_q, hK.1⟩)

/-- A mechanism that agrees on `T` with a feasible mechanism is feasible. -/
theorem DirectMechanism.IsFeasible.congr {K K' : DirectMechanism} {T : Set ℝ}
    (h : K.IsFeasible T) (hq : ∀ θ ∈ T, K'.q θ = K.q θ) (ht : ∀ θ ∈ T, K'.t θ = K.t θ) :
    K'.IsFeasible T := by
  refine ⟨fun θ hθ => by rw [hq θ hθ]; exact h.1 θ hθ, fun θ hθ r hr => ?_, fun θ hθ => ?_⟩
  · rw [payoff, hq θ hθ, ht θ hθ, hq r hr, ht r hr]
    exact h.2.1 θ hθ r hr
  · rw [payoff, hq θ hθ, ht θ hθ]
    exact h.2.2 θ hθ

/-- A mechanism of the form in Proposition 2.5 agrees on `T` with a posted price. The type `p`
itself pays `p q(p)`. -/
theorem agrees_postedPrice {K : DirectMechanism} {T : Set ℝ} {p : ℝ}
    (hhigh : ∀ θ ∈ T, p < θ → K.q θ = 1 ∧ K.t θ = p)
    (hlow : ∀ θ ∈ T, θ < p → K.q θ = 0 ∧ K.t θ = 0) (hp : K.t p = p * K.q p) :
    ∀ θ ∈ T, K.q θ = (postedPrice p (K.q p)).q θ ∧ K.t θ = (postedPrice p (K.q p)).t θ := by
  intro θ hθ
  rcases lt_trichotomy θ p with h | h | h
  · rw [(postedPrice_of_lt h).1, (postedPrice_of_lt h).2]
    exact hlow θ hθ h
  · rw [h, (postedPrice_self _ _).1, (postedPrice_self _ _).2]
    exact ⟨rfl, hp⟩
  · rw [(postedPrice_of_gt h).1, (postedPrice_of_gt h).2]
    exact hhigh θ hθ h

/-- **Proposition 2.5** (Börgers, pp. 17-18). The type has the distribution function `F` with a
positive density on `[lo, hi]`, `0 ≤ lo`, and `p` maximises `p (1 - F(p))` over `[lo, hi]`. A direct
mechanism with `q = 1`, `t = p` for types above `p` and `q = t = 0` for types below `p` maximises
the seller's expected revenue among all incentive compatible, individually rational direct
mechanisms. The printed statement says nothing about the type `p` itself: he may get the good with
any probability `q(p) ∈ [0, 1]`, for the payment `p q(p)`. By `proposition_2_5_boundary_type` no
other payment is possible. -/
theorem proposition_2_5 (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ} (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    {K : DirectMechanism} (hhigh : ∀ θ ∈ Set.Icc D.lo D.hi, p < θ → K.q θ = 1 ∧ K.t θ = p)
    (hlow : ∀ θ ∈ Set.Icc D.lo D.hi, θ < p → K.q θ = 0 ∧ K.t θ = 0)
    (hqp : K.q p ∈ Set.Icc (0 : ℝ) 1) (htp : K.t p = p * K.q p) :
    K.IsOptimal D.measure (Set.Icc D.lo D.hi) := by
  have := D.isProbabilityMeasure
  have hag := agrees_postedPrice hhigh hlow htp
  refine ⟨(postedPrice_isFeasible hqp _).congr (fun θ hθ => (hag θ hθ).1)
    fun θ hθ => (hag θ hθ).2, fun K' hK' => ?_⟩
  rw [DirectMechanism.revenue_congr D.measure_compl_Icc fun θ hθ => (hag θ hθ).2,
    postedPrice_revenue_of_noAtom _ (D.measure_singleton p), ← postedPrice_one_revenue]
  refine (proposition_2_5_general h0 D.lo_lt_hi.le D.measure_compl_Icc fun p' hp' => ?_).2 K' hK'
  rw [D.measureReal_Ici hp, D.measureReal_Ici hp']
  exact hmax p' hp'

/-- The type `p` in Proposition 2.5 (Börgers, p. 17). If a mechanism as printed is incentive
compatible and individually rational, with `lo < hi`, then type `p` has utility zero: his payment
is `p q(p)`. -/
theorem proposition_2_5_boundary_type {K : DirectMechanism} {p : ℝ} (hlt : lo < hi)
    (hp : p ∈ Set.Icc lo hi) (hK : K.IsFeasible (Set.Icc lo hi))
    (hhigh : ∀ θ ∈ Set.Icc lo hi, p < θ → K.q θ = 1 ∧ K.t θ = p)
    (hlow : ∀ θ ∈ Set.Icc lo hi, θ < p → K.q θ = 0 ∧ K.t θ = 0) : K.t p = p * K.q p := by
  obtain ⟨hq, hic, hir⟩ := hK
  have h1 := hir p hp
  have h2 : K.payoff p ≤ 0 := by
    rcases hp.2.lt_or_eq with h | h
    · -- types slightly above `p` have utility `θ - p`
      by_contra hc
      push Not at hc
      have hθ : min hi (p + K.payoff p / 2) ∈ Set.Icc lo hi :=
        ⟨le_min hlt.le (by linarith [hp.1]), min_le_left _ _⟩
      have hpθ : p < min hi (p + K.payoff p / 2) := lt_min h (by linarith)
      have h3 := hic.monotoneOn_payoff (fun θ hθ => (hq θ hθ).1) hp hθ hpθ.le
      have h4 : K.payoff (min hi (p + K.payoff p / 2)) = min hi (p + K.payoff p / 2) - p := by
        rw [DirectMechanism.payoff, (hhigh _ hθ hpθ).1, (hhigh _ hθ hpθ).2, mul_one]
      have h5 := min_le_right hi (p + K.payoff p / 2)
      linarith
    · -- types slightly below `p = hi` have utility zero
      by_contra hc
      push Not at hc
      have hlp : lo < p := h ▸ hlt
      have hθ : max lo (p - K.payoff p / 2) ∈ Set.Icc lo hi :=
        ⟨le_max_left _ _, max_le hlt.le (by linarith [hp.2])⟩
      have hpθ : max lo (p - K.payoff p / 2) < p := max_lt hlp (by linarith)
      have h3 := (hic.payoff_slope_bounds hθ hp).2
      have h4 : K.payoff (max lo (p - K.payoff p / 2)) = 0 := by
        rw [DirectMechanism.payoff, (hlow _ hθ hpθ).1, (hlow _ hθ hpθ).2]
        ring
      have h5 := le_max_right lo (p - K.payoff p / 2)
      have h6 := mul_le_of_le_one_right (sub_nonneg.2 hpθ.le) (hq p hp).2
      linarith
  unfold DirectMechanism.payoff at h1 h2
  linarith

/-- **Proposition 2.5 with existence** (Börgers, pp. 17-18): for every distribution with a positive
density there is a price `p ∈ [lo, hi]` such that posting `p` is an optimal mechanism, with
expected revenue `p (1 - F(p))`. -/
theorem proposition_2_5_exists (D : TypeDensity) (h0 : 0 ≤ D.lo) : ∃ p ∈ Set.Icc D.lo D.hi,
    (∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p)) ∧
      (postedPrice p 1).IsOptimal D.measure (Set.Icc D.lo D.hi) ∧
      (postedPrice p 1).revenue D.measure = p * (1 - D.cdf p) := by
  obtain ⟨p, hp, hmax⟩ := claim_2_2_optimal_price_exists D h0
  refine ⟨p, hp, hmax, ?_, (claim_2_2_posted_price_revenue D hp 1).2.2⟩
  exact proposition_2_5 D h0 hp hmax (fun θ _ h => postedPrice_of_gt h)
    (fun θ _ h => postedPrice_of_lt h) (postedPrice_mem ⟨zero_le_one, le_rfl⟩ p)
    (postedPrice_t p 1 p)

/-- **Proposition 2.5 among all mechanisms** (Börgers, pp. 8-9 and 17-18). Let the seller commit to
any selling procedure, let `σ θ` be an optimal strategy of type `θ`, and let every type be willing
to participate. Then expected revenue is at most that of the optimal posted price. By
`SellingProcedure.randomise` and `DynamicProcedure.toProcedure` this includes randomising buyers and
games with several stages. -/
theorem proposition_2_5_all_mechanisms (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' * (1 - D.cdf p') ≤ p * (1 - D.cdf p))
    {S : Type*} (P : SellingProcedure S) (σ : ℝ → S)
    (hσ : ∀ θ ∈ Set.Icc D.lo D.hi, P.IsBest θ (σ θ))
    (hir : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ P.payoff θ (σ θ)) :
    ∫ θ, P.pay (σ θ) ∂D.measure ≤ p * (1 - D.cdf p) := by
  obtain ⟨K, hK, hbest, heq⟩ := proposition_2_1 P (Set.Icc D.lo D.hi) σ hσ
  have h1 : K.IsFeasible (Set.Icc D.lo D.hi) := by
    refine ⟨hK, (DirectMechanism.isIC_iff_isBest hK).2 hbest, fun θ hθ => ?_⟩
    rw [DirectMechanism.payoff, (heq θ hθ).1, (heq θ hθ).2]
    exact hir θ hθ
  have h2 : ∫ θ, P.pay (σ θ) ∂D.measure = K.revenue D.measure :=
    DirectMechanism.revenue_congr (K := ⟨K.q, fun θ => P.pay (σ θ)⟩) D.measure_compl_Icc
      fun θ hθ => (heq θ hθ).2.symm
  rw [h2, ← (claim_2_2_posted_price_revenue D hp 1).2.2]
  exact (proposition_2_5 D h0 hp hmax (fun θ _ h => postedPrice_of_gt h)
    (fun θ _ h => postedPrice_of_lt h) (postedPrice_mem ⟨zero_le_one, le_rfl⟩ p)
    (postedPrice_t p 1 p)).2 K h1

/-! ### The second proof: mixtures of posted prices -/

/-- The posted price inside `q` at the level `s`: sell to the types with `q(θ) > s`. -/
noncomputable def levelRule (q : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun θ => if s < q θ then 1 else 0

theorem levelRule_mem {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) (s : ℝ) :
    levelRule q s ∈ IncreasingRules lo hi ∧ ∀ θ, levelRule q s θ = 0 ∨ levelRule q s θ = 1 := by
  refine ⟨⟨fun x hx y hy hxy => ?_, fun x _ => ?_⟩, fun θ => ?_⟩
  · have := hq.1 hx hy hxy
    simp only [levelRule]
    split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
  · simp only [levelRule]
    split_ifs <;> norm_num
  · simp only [levelRule]
    split_ifs <;> simp

/-- A number in `[0, 1]` is the length of the set of levels below it. -/
theorem integral_level {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in Set.Ioc (0 : ℝ) 1, (if s < c then (1 : ℝ) else 0) = c := by
  have e : (fun s : ℝ => if s < c then (1 : ℝ) else 0) = (Set.Iio c).indicator fun _ => 1 := by
    funext s
    simp [Set.indicator]
  have h2 : Set.Iio c ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo 0 c := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith [hc.2]⟩
  rw [e, integral_indicator_const _ measurableSet_Iio, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, h2]
  simp [hc.1]

/-- Integrals of `q` against a bounded weight are averages over the levels `s ∈ (0, 1)`. -/
theorem layerCake {r : Measure ℝ} [IsFiniteMeasure r] {w : ℝ → ℝ} (hw : Measurable w) {C : ℝ}
    (hC : ∀ x, |w x| ≤ C) {q : ℝ → ℝ} (hq : Measurable q) (hq1 : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun s => ∫ x, w x * levelRule q s x ∂r) (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ∫ x, w x * q x ∂r = ∫ s in Set.Ioc (0 : ℝ) 1, ∫ x, w x * levelRule q s x ∂r := by
  have hF : Integrable (Function.uncurry fun s x => w x * levelRule q s x)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod r) := by
    refine Integrable.of_bound (C := C) ?_ (Eventually.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (hw.comp measurable_snd).mul (Measurable.ite
        (measurableSet_lt measurable_fst (hq.comp measurable_snd)) measurable_const
        measurable_const)
    · simp only [Function.uncurry, levelRule, Real.norm_eq_abs]
      split_ifs
      · simpa using hC z.2
      · simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [levelRule]
  rw [integral_const_mul, integral_level (hq1 x)]

/-- **Every increasing allocation is a mixture of posted prices**: its revenue is the average over
`s ∈ (0, 1)` of the revenue from selling to the types with `q(θ) > s`. -/
theorem ruleRevenue_eq_mixture [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) :
    Integrable (fun s => ruleRevenue m lo (levelRule q s)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
      ruleRevenue m lo q = ∫ s in Set.Ioc (0 : ℝ) 1, ruleRevenue m lo (levelRule q s) := by
  -- replace `q` by its extension to the line, which is measurable
  let q' := DirectMechanism.extendIcc hle q
  have hq'e : ∀ θ ∈ Set.Icc lo hi, q θ = q' θ := fun θ hθ =>
    (DirectMechanism.extendIcc_of_mem hle q hθ).symm
  have hq'm : Measurable q' := (DirectMechanism.monotone_extendIcc hle hq.1).measurable
  have hq'1 : ∀ x, q' x ∈ Set.Icc (0 : ℝ) 1 := DirectMechanism.extendIcc_mem hle hq.2
  have hq' : q' ∈ IncreasingRules lo hi :=
    ⟨(DirectMechanism.monotone_extendIcc hle hq.1).monotoneOn _, fun x _ => hq'1 x⟩
  have hw : Measurable fun x : ℝ => (Set.projIcc lo hi hle x : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).measurable
  obtain ⟨i1, e1⟩ := layerCake (r := m) hw (abs_projIcc_le hle h0) hq'm hq'1
  obtain ⟨i2, e2⟩ := layerCake (r := volume.restrict (Set.Icc lo hi)) (measurable_tail m)
    (abs_tail_le m) hq'm hq'1
  have key : ∀ g ∈ IncreasingRules lo hi, ruleRevenue m lo g =
      ∫ x, (Set.projIcc lo hi hle x : ℝ) * g x ∂m -
        ∫ x in Set.Icc lo hi, m.real (Set.Ici x) * g x := by
    intro g hg
    rw [ruleRevenue_eq h0 hle hm hg.1 hg.2, intervalIntegral.integral_of_le hle,
      ← integral_Icc_eq_integral_Ioc]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.2 hm] with x hx
      rw [Set.projIcc_of_mem hle hx]
    · exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hlev : ∀ s, ruleRevenue m lo (levelRule q s) =
      ∫ x, (Set.projIcc lo hi hle x : ℝ) * levelRule q' s x ∂m -
        ∫ x in Set.Icc lo hi, m.real (Set.Ici x) * levelRule q' s x := fun s => by
    rw [← key _ (levelRule_mem hq' s).1]
    exact ruleRevenue_congr hm fun θ hθ => by simp only [levelRule, hq'e θ hθ]
  simp only [hlev]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, ← e1, ← e2, ← key _ hq', ruleRevenue_congr hm hq'e]

/-- **Proposition 2.5, second proof** (Börgers, pp. 17-18): the bound `ruleRevenue_le` without
compactness and extreme points. A mixture of posted prices earns at most what the best posted
price earns. -/
theorem ruleRevenue_le_elementary [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {B : ℝ} (hB : ∀ p ∈ Set.Icc lo hi, p * m.real (Set.Ici p) ≤ B)
    {q : ℝ → ℝ} (hq : q ∈ IncreasingRules lo hi) : ruleRevenue m lo q ≤ B := by
  obtain ⟨hi1, he⟩ := ruleRevenue_eq_mixture h0 hle hm hq
  rw [he]
  have h1 := integral_mono hi1 (integrable_const B) fun s => by
    obtain ⟨p, hp, -, h⟩ := ruleRevenue_nonstochastic_le h0 hle hm (levelRule_mem hq s).1.1
      fun θ _ => (levelRule_mem hq s).2 θ
    exact h.trans (hB p hp)
  simpa using h1

/-- **Uniqueness in Proposition 2.5** (Börgers, pp. 17-18), for an arbitrary law of types on
`[lo, hi]`. If `p` is the only maximiser of `p · m [p, ∞)` in `[lo, hi]`, then every optimal
mechanism agrees on `[lo, hi]` with the posted price `p`: types above `p` get the good and pay `p`,
types below `p` get nothing and pay nothing, and type `p` gets the good with some probability
`x` and pays `p x`. -/
theorem proposition_2_5_unique [IsProbabilityMeasure m] (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (hm : m (Set.Icc lo hi)ᶜ = 0) {p : ℝ} (hp : p ∈ Set.Icc lo hi)
    (hmax : ∀ p' ∈ Set.Icc lo hi, p' ≠ p → p' * m.real (Set.Ici p') < p * m.real (Set.Ici p))
    {K : DirectMechanism} (hK : K.IsOptimal m (Set.Icc lo hi)) : ∀ θ ∈ Set.Icc lo hi,
      K.q θ = (postedPrice p (K.q p)).q θ ∧ K.t θ = (postedPrice p (K.q p)).t θ := by
  have hq : K.q ∈ IncreasingRules lo hi := ⟨hK.1.2.1.monotoneOn_q, hK.1.1⟩
  set B := p * m.real (Set.Ici p) with hBdef
  have hB : ∀ p' ∈ Set.Icc lo hi, p' * m.real (Set.Ici p') ≤ B := fun p' hp' => by
    by_cases h : p' = p
    · rw [h]
    · exact (hmax p' hp' h).le
  obtain ⟨hi1, he⟩ := ruleRevenue_eq_mixture h0 hle hm hq
  -- the level rules, and the price that each of them posts
  have hlev : ∀ s, ∃ p' ∈ Set.Icc lo hi, (∀ θ ∈ Set.Icc lo hi,
      (θ < p' → levelRule K.q s θ = 0) ∧ (p' < θ → levelRule K.q s θ = 1)) ∧
      ruleRevenue m lo (levelRule K.q s) ≤ p' * m.real (Set.Ici p') := fun s =>
    ruleRevenue_nonstochastic_le h0 hle hm (levelRule_mem hq s).1.1
      fun θ _ => (levelRule_mem hq s).2 θ
  have hge : B ≤ ruleRevenue m lo K.q := by
    rw [hBdef, ← postedPrice_one_revenue]
    exact (hK.2 _ (postedPrice_isFeasible ⟨zero_le_one, le_rfl⟩ _)).trans
      (revenue_eq_ruleRevenue h0 hle hm hK.1).2
  -- almost every level rule is optimal
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ruleRevenue m lo (levelRule K.q s) = B := by
    have hnn : ∀ s, 0 ≤ B - ruleRevenue m lo (levelRule K.q s) := fun s => by
      obtain ⟨p', hp', -, h⟩ := hlev s
      linarith [hB p' hp']
    have hzero : ∫ s in Set.Ioc (0 : ℝ) 1, (B - ruleRevenue m lo (levelRule K.q s)) = 0 := by
      refine le_antisymm ?_ (integral_nonneg hnn)
      rw [integral_sub (integrable_const _) hi1, ← he]
      simpa using hge
    have := (integral_eq_zero_iff_of_nonneg hnn ((integrable_const _).sub hi1)).1 hzero
    filter_upwards [this] with s hs
    have : B - ruleRevenue m lo (levelRule K.q s) = 0 := hs
    linarith
  -- so in every interval of levels some rule posts the price `p`
  have hpick : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ s ∈ Set.Ioo a b, ∀ θ ∈ Set.Icc lo hi,
      (θ < p → levelRule K.q s θ = 0) ∧ (p < θ → levelRule K.q s θ = 1) := by
    intro a b ha hab hb
    have hsub : Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs =>
      ⟨lt_of_le_of_lt ha hs.1, hs.2.le.trans hb⟩
    have h1 : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), ruleRevenue m lo (levelRule K.q s) = B :=
      ae_restrict_of_ae_restrict_of_subset hsub hae
    have hne : (ae (volume.restrict (Set.Ioo a b))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simpa using hab
    obtain ⟨s, h2, hs⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
    obtain ⟨p', hp', h3, h4⟩ := hlev s
    have : p' = p := by
      by_contra hne'
      have := hmax p' hp' hne'
      linarith
    exact ⟨s, hs, this ▸ h3⟩
  have hhigh : ∀ θ ∈ Set.Icc lo hi, p < θ → K.q θ = 1 := by
    intro θ hθ h
    refine le_antisymm (hq.2 θ hθ).2 (not_lt.1 fun hc => ?_)
    obtain ⟨s, hs, h1⟩ := hpick _ _ (hq.2 θ hθ).1 hc le_rfl
    have h2 := (h1 θ hθ).2 h
    simp only [levelRule, not_lt.2 hs.1.le, ↓reduceIte] at h2
    exact zero_ne_one h2
  have hlow : ∀ θ ∈ Set.Icc lo hi, θ < p → K.q θ = 0 := by
    intro θ hθ h
    refine le_antisymm (not_lt.1 fun hc => ?_) (hq.2 θ hθ).1
    obtain ⟨s, hs, h1⟩ := hpick _ _ le_rfl hc (hq.2 θ hθ).2
    have h2 := (h1 θ hθ).1 h
    simp only [levelRule, hs.2, ↓reduceIte] at h2
    exact one_ne_zero h2
  have hqe : ∀ θ ∈ Set.Icc lo hi, K.q θ = (postedPrice p (K.q p)).q θ :=
    eq_postedPrice_of_threshold fun θ hθ => ⟨hlow θ hθ, hhigh θ hθ⟩
  have hx := hq.2 p hp
  have hlo : lo ∈ Set.Icc lo hi := ⟨le_rfl, hle⟩
  have ht0 : K.t lo = (postedPrice p (K.q p)).t lo := by
    rw [lemma_2_5 h0 hle hm hK, postedPrice_t, ← hqe lo hlo]
    rcases hp.1.eq_or_lt with h | h
    · rw [h]
    · rw [hlow lo hlo h]; ring
  exact fun θ hθ => ⟨hqe θ hθ, claim_2_2_same_payments hK.1.2.1
    (postedPrice_isFeasible hx _).2.1 hqe ht0 θ hθ⟩

/-- **Uniqueness in Proposition 2.5** for the book's distributions (Börgers, pp. 17-18): if
`p (1 - F(p))` has a single maximiser `p`, every optimal mechanism agrees with the posted price `p`
at all types other than `p`, hence with probability one. -/
theorem proposition_2_5_unique_density (D : TypeDensity) (h0 : 0 ≤ D.lo) {p : ℝ}
    (hp : p ∈ Set.Icc D.lo D.hi)
    (hmax : ∀ p' ∈ Set.Icc D.lo D.hi, p' ≠ p → p' * (1 - D.cdf p') < p * (1 - D.cdf p))
    {K : DirectMechanism} (hK : K.IsOptimal D.measure (Set.Icc D.lo D.hi)) :
    (∀ θ ∈ Set.Icc D.lo D.hi, p < θ → K.q θ = 1 ∧ K.t θ = p) ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, θ < p → K.q θ = 0 ∧ K.t θ = 0) ∧
      ∀ᵐ θ ∂D.measure, K.q θ = (postedPrice p 1).q θ ∧ K.t θ = (postedPrice p 1).t θ := by
  have := D.isProbabilityMeasure
  have h := proposition_2_5_unique h0 D.lo_lt_hi.le D.measure_compl_Icc hp (fun p' hp' hne => by
    rw [D.measureReal_Ici hp, D.measureReal_Ici hp']
    exact hmax p' hp' hne) hK
  have h1 : ∀ θ ∈ Set.Icc D.lo D.hi, p < θ → K.q θ = 1 ∧ K.t θ = p := fun θ hθ hlt => by
    rw [(h θ hθ).1, (h θ hθ).2]
    exact postedPrice_of_gt hlt
  have h2 : ∀ θ ∈ Set.Icc D.lo D.hi, θ < p → K.q θ = 0 ∧ K.t θ = 0 := fun θ hθ hlt => by
    rw [(h θ hθ).1, (h θ hθ).2]
    exact postedPrice_of_lt hlt
  refine ⟨h1, h2, ?_⟩
  have h3 : ∀ᵐ θ ∂D.measure, θ ≠ p := by
    rw [ae_iff]
    simpa using D.measure_singleton p
  filter_upwards [mem_ae_iff.2 D.measure_compl_Icc, h3] with θ hθ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [(postedPrice_of_lt hlt).1, (postedPrice_of_lt hlt).2]
    exact h2 θ hθ hlt
  · rw [(postedPrice_of_gt hlt).1, (postedPrice_of_gt hlt).2]
    exact h1 θ hθ hlt

/-- Without uniqueness of the optimal price the optimal mechanism is not unique: if two prices
`p₁ < p₂` are both optimal, then a coin toss between them is optimal too, and it is stochastic: the
types between `p₁` and `p₂` get the good with probability `1/2`. -/
theorem claim_2_2_mixture_optimal [IsProbabilityMeasure m] {T : Set ℝ} {p₁ p₂ : ℝ}
    (h₁ : (postedPrice p₁ 1).IsOptimal m T) (h₂ : (postedPrice p₂ 1).IsOptimal m T) :
    ∃ K : DirectMechanism, K.IsOptimal m T ∧
      ∀ θ, p₁ < θ → θ < p₂ → K.q θ = 1 / 2 ∧ K.t θ = p₁ / 2 := by
  let K : DirectMechanism :=
    ⟨fun θ => ((postedPrice p₁ 1).q θ + (postedPrice p₂ 1).q θ) / 2,
      fun θ => ((postedPrice p₁ 1).t θ + (postedPrice p₂ 1).t θ) / 2⟩
  have hint : ∀ p, Integrable (postedPrice p 1).t m := fun p => by
    refine Integrable.of_bound (C := |p|) (Measurable.aestronglyMeasurable ?_)
      (Eventually.of_forall fun θ => ?_)
    · exact measurable_const.mul (Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite (measurableSet_singleton p) measurable_const measurable_const))
    · have := postedPrice_mem (p := p) (x := 1) ⟨zero_le_one, le_rfl⟩ θ
      rw [postedPrice_t, Real.norm_eq_abs, abs_mul, abs_of_nonneg this.1]
      exact mul_le_of_le_one_right (abs_nonneg _) this.2
  have hrev : K.revenue m = ((postedPrice p₁ 1).revenue m + (postedPrice p₂ 1).revenue m) / 2 := by
    simp only [DirectMechanism.revenue, K]
    rw [integral_div, integral_add (hint p₁) (hint p₂)]
  have h12 := h₁.2 _ h₂.1
  have h21 := h₂.2 _ h₁.1
  refine ⟨K, ⟨⟨fun θ hθ => ?_, fun θ hθ r hr => ?_, fun θ hθ => ?_⟩, fun K' hK' => ?_⟩, ?_⟩
  · have e1 := h₁.1.1 θ hθ
    have e2 := h₂.1.1 θ hθ
    exact ⟨by simp only [K]; linarith [e1.1, e2.1], by simp only [K]; linarith [e1.2, e2.2]⟩
  · have e1 := h₁.1.2.1 θ hθ r hr
    have e2 := h₂.1.2.1 θ hθ r hr
    simp only [K, DirectMechanism.payoff] at e1 e2 ⊢
    linarith
  · have e1 := h₁.1.2.2 θ hθ
    have e2 := h₂.1.2.2 θ hθ
    simp only [K, DirectMechanism.payoff] at e1 e2 ⊢
    linarith
  · have := h₁.2 K' hK'
    rw [hrev]
    linarith
  · intro θ hl hr
    simp only [K, (postedPrice_of_gt (x := 1) hl).1, (postedPrice_of_gt (x := 1) hl).2,
      (postedPrice_of_lt (x := 1) hr).1, (postedPrice_of_lt (x := 1) hr).2]
    constructor <;> ring

/-- **Proposition 2.5, an instance** (Börgers, pp. 8 and 17): for types uniformly distributed on
`[0, 1]` the unique optimal price is `1/2`; posting it is an optimal mechanism and earns `1/4`. -/
theorem proposition_2_5_uniform :
    (postedPrice (1 / 2) 1).IsOptimal uniform01.measure (Set.Icc 0 1) ∧
      (postedPrice (1 / 2) 1).revenue uniform01.measure = 1 / 4 ∧
      ∀ K : DirectMechanism, K.IsOptimal uniform01.measure (Set.Icc 0 1) →
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 / 2 < θ → K.q θ = 1 ∧ K.t θ = 1 / 2) ∧
          (θ < 1 / 2 → K.q θ = 0 ∧ K.t θ = 0) := by
  have hF : ∀ x ∈ Set.Icc uniform01.lo uniform01.hi, uniform01.cdf x = x := fun x hx =>
    uniform01_cdf hx
  have hp : (1 / 2 : ℝ) ∈ Set.Icc uniform01.lo uniform01.hi := by
    change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num
  have h0 : (0 : ℝ) ≤ uniform01.lo := le_rfl
  have hmax : ∀ p' ∈ Set.Icc uniform01.lo uniform01.hi, p' ≠ 1 / 2 →
      p' * (1 - uniform01.cdf p') < 1 / 2 * (1 - uniform01.cdf (1 / 2)) := fun p' hp' hne => by
    rw [hF p' hp', hF _ hp]
    have := pow_pos (abs_pos.2 (sub_ne_zero.2 hne)) 2
    rw [sq_abs] at this
    nlinarith
  refine ⟨?_, ?_, fun K hK θ hθ => ?_⟩
  · refine proposition_2_5 uniform01 h0 hp (fun p' hp' => ?_) (fun θ _ h => postedPrice_of_gt h)
      (fun θ _ h => postedPrice_of_lt h) (postedPrice_mem ⟨zero_le_one, le_rfl⟩ _)
      (postedPrice_t _ 1 _)
    by_cases h : p' = 1 / 2
    · rw [h]
    · exact (hmax p' hp' h).le
  · rw [(claim_2_2_posted_price_revenue uniform01 hp 1).2.2, hF _ hp]
    norm_num
  · have h := proposition_2_5_unique_density uniform01 h0 hp hmax hK
    exact ⟨h.1 θ hθ, h.2.1 θ hθ⟩

end Borgers.Screening
