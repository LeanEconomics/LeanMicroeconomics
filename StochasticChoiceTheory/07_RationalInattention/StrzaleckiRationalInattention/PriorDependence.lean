/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Mul
import StrzaleckiRationalInattention.SeparableTheorems

/-!
# Prior dependence of UPS costs, and what Propositions 6.10 and 6.12 need

Strzalecki, *Stochastic Choice Theory*, Section 6.4 (p. 91) and Appendix A.6.1 (p. 171).

* `proposition_6_11`: a UPS cost that is not zero is prior-dependent. The proof follows the
  appendix: if the prior becomes certain of a state, then the cost of every experiment converges to
  zero. It is enough to look at the perfectly informative experiment. Boundedness, a hypothesis in
  the book, holds for every UPS cost (`IsUPS.bounded`).
* `proposition_6_12_printed_false`: the cost that is zero for no information and infinite for
  every other information is indifferent to randomization and to sequential learning, but not PS.
* `proposition_6_12_lsc_needed`: a finite cost that is indifferent to both, but not PS, because it
  is not lower semicontinuous.
-/

namespace Strzalecki.RationalInattention

open MeasureTheory Filter Topology BayesianChoice
open scoped ENNReal

variable {S : Type*} [Fintype S]

/-! ### Full information as an experiment -/

/-- The perfectly informative experiment, with messages in `Fin n`. -/
noncomputable def fullExperiment {n : ℕ} (e : S ≃ Fin n) (s : S) : Fin n → ℝ := certainty (e s)

omit [Fintype S] in
theorem isExperiment_full {n : ℕ} (e : S ≃ Fin n) : IsExperiment (fullExperiment e) :=
  fun s => certainty_mem (e s)

/-- The law of the perfectly informative experiment is full information. -/
theorem experimentLaw_full {n : ℕ} (e : S ≃ Fin n) (p : beliefSet S) :
    experimentLaw p (fullExperiment e) (isExperiment_full e) = fullLaw p := by
  classical
  refine law_ext fun φ hφ => ?_
  rw [expect_experimentLaw p _ hφ, expect_fullLaw p hφ, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : messageProb (p : S → ℝ) (fullExperiment e) (e s) = (p : S → ℝ) s := by
    simp [messageProb, fullExperiment, certainty]
  by_cases h : (p : S → ℝ) s = 0
  · rw [h1, h, zero_mul, zero_mul]
  · have h2 : posterior (p : S → ℝ) (fullExperiment e) (e s) = certainty s := by
      funext t
      rw [posterior_eq_div (h1.trans_ne h), h1]
      by_cases ht : t = s
      · simp [ht, fullExperiment, certainty, h]
      · simp [ht, fullExperiment, certainty, Ne.symm ht]
    rw [h1, h2]

/-- The mixture `(1 - t) q + t u` of a belief with the uniform belief. -/
noncomputable def towardsUniform (q : S → ℝ) (t : ℝ) (s : S) : ℝ :=
  (1 - t) * q s + t * (Fintype.card S : ℝ)⁻¹

theorem towardsUniform_mem [Nonempty S] {q : S → ℝ} (hq : q ∈ beliefSet S) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : towardsUniform q t ∈ beliefSet S :=
  convex_beliefSet S hq (uniform_mem S).1 (sub_nonneg.2 h1) h0 (by ring)

theorem towardsUniform_pos [Nonempty S] {q : S → ℝ} (hq : q ∈ beliefSet S) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) (s : S) : 0 < towardsUniform q t s :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (hq.1 s))
    (mul_pos h0 (uniform_mem S).2)

/-- **Beliefs with full support are dense**: a continuous function on `Δ(S)` that is constant on
them is constant. -/
theorem eq_of_fullSupport [Nonempty S] {G : (S → ℝ) → ℝ} (hG : ContinuousOn G (beliefSet S))
    {k : ℝ} (h : ∀ p : beliefSet S, FullSupport p → G p = k) {q : S → ℝ} (hq : q ∈ beliefSet S) :
    G q = k := by
  have h1 : Tendsto (fun n : ℕ => towardsUniform q (1 / ((n : ℝ) + 1))) atTop
      (𝓝[beliefSet S] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun s => ?_, Eventually.of_forall fun n =>
      towardsUniform_mem hq Nat.one_div_pos_of_nat.le
        ((Nat.one_div_le_one_div (Nat.zero_le n)).trans (by norm_num))⟩
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := ((h2.const_sub 1).mul_const (q s)).add (h2.mul_const (Fintype.card S : ℝ)⁻¹)
    simpa [towardsUniform] using h3
  refine tendsto_nhds_unique ((hG q hq).tendsto.comp h1) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  have hn : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (Nat.one_div_le_one_div (Nat.zero_le n)).trans (by norm_num)
  exact (h ⟨_, towardsUniform_mem hq Nat.one_div_pos_of_nat.le hn⟩ fun s =>
    towardsUniform_pos hq Nat.one_div_pos_of_nat hn s).symm

/-! ### Proposition 6.11 -/

/-- Every UPS cost is bounded: `L` is continuous on a compact set. -/
theorem IsUPS.bounded {c : CostFunction S} (h : IsUPS c) :
    ∃ C : ℝ, ∀ μ, c μ ≤ ENNReal.ofReal C := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_beliefSet S).exists_bound_of_continuousOn h2
  refine ⟨C + C, fun μ => ?_⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (h3 μ).1, (h3 μ).2, expect_sub_const μ h2]
  · have h4 := expect_mono μ h2 (continuousOn_const (c := C)) fun q hq =>
      (le_abs_self _).trans (hC q hq)
    rw [expect_const] at h4
    have h5 := neg_abs_le (L (barycenter μ))
    have h6 := hC _ (barycenter_mem μ)
    rw [Real.norm_eq_abs] at h6
    linarith
  · have h4 := (norm_nonneg _).trans (hC _ (barycenter_mem μ))
    linarith

/-- The convergence in Appendix A.6.1 (Strzalecki, p. 171): if the prior converges to the certainty
of a state, then the UPS cost of full information converges to zero. -/
theorem claim_A_6_cost_vanishes {L : (S → ℝ) → ℝ} (hL : ContinuousOn L (beliefSet S)) (s : S) :
    Tendsto (fun p : beliefSet S => expect (fullLaw p) L - L p)
      (𝓝 ⟨certainty s, certainty_mem s⟩) (𝓝 0) := by
  classical
  have h1 : Continuous fun p : beliefSet S => expect (fullLaw p) L - L p :=
    ((continuous_expect hL).comp continuous_fullLaw).sub (continuous_restrict hL)
  have h2 := h1.tendsto ⟨certainty s, certainty_mem s⟩
  have h3 : expect (fullLaw ⟨certainty s, certainty_mem s⟩) L - L (certainty s) = 0 := by
    rw [expect_fullLaw _ hL]
    simp [certainty]
  dsimp only at h2
  rwa [h3] at h2

/-- A prior-independent UPS cost is zero. -/
theorem IsUPS.eq_zero_of_priorIndependent {c : CostFunction S} (h : IsUPS c)
    (hpi : PriorIndependent c) (μ : Law S) : c μ = 0 := by
  classical
  obtain ⟨L, h1, h2, h3⟩ := h
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h4 := (barycenter_mem μ).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h4
    exact zero_ne_one h4
  let G : (S → ℝ) → ℝ := fun q => ∑ s, q s * L (certainty s) - L q
  have hG : ContinuousOn G (beliefSet S) := (continuousOn_finsetSum _ fun s _ =>
    (continuousOn_coord s).mul continuousOn_const).sub h2
  have hc : ∀ p : beliefSet S, (c (fullLaw p)).toReal = G p := fun p => by
    rw [(h3 _).2, expect_sub_const _ h2, barycenter_fullLaw, expect_fullLaw p h2]
  let u : beliefSet S := ⟨_, (uniform_mem S).1⟩
  have hu : FullSupport u := fun _ => (uniform_mem S).2
  have h4 : ∀ p : beliefSet S, FullSupport p → G p = G u := by
    intro p hp
    have h5 := hpi _ inferInstance (fullExperiment (Fintype.equivFin S))
      (isExperiment_full (Fintype.equivFin S)) p u hp hu
    rw [experimentLaw_full, experimentLaw_full] at h5
    rw [← hc, ← hc, h5]
  have h5 : ∀ q ∈ beliefSet S, G q = G u := fun q hq => eq_of_fullSupport hG h4 hq
  have h6 : G u = 0 := by
    obtain ⟨s⟩ := hS
    rw [← h5 _ (certainty_mem s)]
    simp [G, certainty]
  have h7 : ∀ q ∈ beliefSet S, L q = ∑ s, q s * L (certainty s) := fun q hq => by
    have h8 := (h5 q hq).trans h6
    exact (sub_eq_zero.1 h8).symm
  have h8 : (c μ).toReal = 0 := by
    rw [(h3 μ).2, expect_sub_const μ h2, expect_congr μ h7,
      expect_linear μ fun s => L (certainty s), h7 _ (barycenter_mem μ), sub_self]
  exact ((ENNReal.toReal_eq_zero_iff _).1 h8).resolve_right (h3 μ).1

/-- **Proposition 6.11** (Strzalecki, p. 91): if `c ≠ 0` is UPS, then it is prior-dependent. The
book assumes also that `c` is bounded, which is true by `IsUPS.bounded`. -/
theorem proposition_6_11 {c : CostFunction S} (h : IsUPS c) (h0 : ∃ μ, c μ ≠ 0) :
    ¬ PriorIndependent c := fun hpi => by
  obtain ⟨μ, hμ⟩ := h0
  exact hμ (h.eq_zero_of_priorIndependent hpi μ)

/-! ### Finiteness and lower semicontinuity are needed -/

/-- The sum of the squares of the probabilities. -/
def squareSum (q : S → ℝ) : ℝ := ∑ s, q s ^ 2

theorem continuous_squareSum : Continuous (squareSum (S := S)) :=
  continuous_finsetSum _ fun s _ => (continuous_apply s).pow 2

theorem convexOn_squareSum : ConvexOn ℝ (beliefSet S) squareSum := by
  refine ⟨convex_beliefSet S, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [squareSum, smul_eq_mul, Finset.mul_sum, Pi.add_apply, Pi.smul_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x s - y s))]

/-- The variance of the posterior is the UPS cost with the sum of squares. -/
theorem expect_sq_dist (μ : Law S) : expect μ (fun q => ∑ s, (q s - barycenter μ s) ^ 2) =
    expect μ squareSum - squareSum (barycenter μ) := by
  have h1 : ∀ q : S → ℝ, ∑ s, (q s - barycenter μ s) ^ 2 =
      squareSum q - (∑ s, q s * (2 * barycenter μ s) - squareSum (barycenter μ)) := fun q => by
    simp only [squareSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ContinuousOn (fun q : S → ℝ => ∑ s, q s * (2 * barycenter μ s)) (beliefSet S) :=
    continuousOn_finsetSum _ fun s _ => (continuousOn_coord s).mul continuousOn_const
  have h4 : ContinuousOn (fun q : S → ℝ => ∑ s, q s * (2 * barycenter μ s) -
      squareSum (barycenter μ)) (beliefSet S) := h2.sub continuousOn_const
  simp only [h1]
  rw [expect_sub μ continuous_squareSum.continuousOn h4,
    expect_sub μ h2 continuousOn_const, expect_const, expect_linear]
  have h3 : ∑ s, barycenter μ s * (2 * barycenter μ s) = 2 * squareSum (barycenter μ) := by
    rw [squareSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h3]
  ring

/-- A law with variance zero is the certainty of its mean. -/
theorem eq_pointLaw_of_upsCost {μ : Law S} {p : beliefSet S} (hp : barycenter μ = p)
    (h : upsCost squareSum μ = 0) : μ = pointLaw p := by
  have h1 : expect μ (fun q => ∑ s, (q s - barycenter μ s) ^ 2) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun q => Finset.sum_nonneg fun s _ => sq_nonneg _)
    rw [expect_sq_dist]
    exact ENNReal.ofReal_eq_zero.1 h
  have hc : ContinuousOn (fun q : S → ℝ => ∑ s, (q s - barycenter μ s) ^ 2) (beliefSet S) :=
    (continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).sub continuous_const).pow 2).continuousOn
  have h2 := (integral_eq_zero_iff_of_nonneg
    (fun q => Finset.sum_nonneg fun s _ => sq_nonneg _) (integrable_law μ hc)).1 h1
  refine law_ext fun φ hφ => ?_
  rw [expect_pointLaw p hφ]
  have h3 : ∀ᵐ q : beliefSet S ∂(μ : Measure (beliefSet S)), φ q = φ p := by
    filter_upwards [h2] with q hq
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 hq
    congr 1
    funext s
    rw [← hp]
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h4 s (Finset.mem_univ s)))
  rw [expect, integral_congr_ae h3]
  simp

/-- The cost that is zero for no information and infinite for all other information, as `∞` times a
UPS cost. -/
noncomputable def forbiddenCost : CostFunction S := fun μ => ⊤ * upsCost squareSum μ

theorem forbiddenCost_top {μ : Law S} (h : upsCost squareSum μ ≠ 0) : forbiddenCost μ = ⊤ :=
  ENNReal.top_mul h

theorem continuous_upsCost {L : (S → ℝ) → ℝ} (h : ContinuousOn L (beliefSet S)) :
    Continuous (upsCost L) := by
  have h1 : Continuous fun μ : Law S => L (barycenter μ) := by
    have h2 : Continuous fun μ : Law S => (⟨barycenter μ, barycenter_mem μ⟩ : beliefSet S) :=
      continuous_barycenter.subtype_mk _
    exact (continuous_restrict h).comp h2
  exact ENNReal.continuous_ofReal.comp ((continuous_expect h).sub h1)

/-- A law whose mean is certain of a state is the certainty of this belief. -/
theorem eq_pointLaw_of_certainty {μ : Law S} {s : S} (h : barycenter μ = certainty s) :
    μ = pointLaw ⟨certainty s, certainty_mem s⟩ := by
  classical
  refine eq_pointLaw_of_upsCost h (ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 ?_))
  have h1 := moreInformative_fullLaw μ (p := ⟨certainty s, certainty_mem s⟩) h _
    convexOn_squareSum (continuous_squareSum (S := S)).continuousOn
  refine h1.trans (le_of_eq ?_)
  rw [expect_fullLaw _ continuous_squareSum.continuousOn, h]
  simp [certainty]

/-- **The argument of Appendix A.6.1** (Strzalecki, p. 171): fix an experiment `β`, and let the
priors `p n` converge to the certainty of the state `s`. Then the laws `p n ⊕ β` converge to the
point mass at this certainty, and the UPS cost of `β` converges to zero. -/
theorem claim_A_6_laws_converge {M : Type*} [Fintype M] {β : S → M → ℝ} (hβ : IsExperiment β)
    {s : S} {p : ℕ → beliefSet S} (h : Tendsto p atTop (𝓝 ⟨certainty s, certainty_mem s⟩)) :
    Tendsto (fun n => experimentLaw (p n) β hβ) atTop
        (𝓝 (pointLaw ⟨certainty s, certainty_mem s⟩)) ∧
      ∀ L : (S → ℝ) → ℝ, ConvexOn ℝ (beliefSet S) L → ContinuousOn L (beliefSet S) →
        Tendsto (fun n => upsCost L (experimentLaw (p n) β hβ)) atTop (𝓝 0) := by
  have hcomp := compactSpace_law S
  have h1 : Tendsto (fun n => experimentLaw (p n) β hβ) atTop
      (𝓝 (pointLaw ⟨certainty s, certainty_mem s⟩)) := by
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => Set.mem_univ _) fun μ _ hμ => eq_pointLaw_of_certainty ?_
    have h2 := hμ.tendsto_comp (continuous_barycenter.tendsto μ)
    have h3 : Tendsto (barycenter ∘ fun n => experimentLaw (p n) β hβ) atTop
        (𝓝 (certainty s)) := by
      refine ((continuous_subtype_val.tendsto _).comp h).congr fun n => ?_
      exact (barycenter_experimentLaw (p n) hβ).symm
    exact eq_of_nhds_neBot (h2.neBot.mono (inf_le_inf_left _ h3))
  refine ⟨h1, fun L hL hL' => ?_⟩
  have h2 := ((continuous_upsCost hL').tendsto _).comp h1
  rwa [(isUPS_upsCost hL hL').isPS.properties.2.2.1] at h2

/-- The two equally likely states. -/
noncomputable def halfBelief : beliefSet (Fin 2) :=
  ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num⟩⟩

/-- **Propositions 6.10 and 6.12 need finite values** (Strzalecki, p. 91): there is a normalized,
Blackwell-monotone and lower semicontinuous cost function that is indifferent to randomization and
to sequential learning, but is not PS, and so not UPS: no information is free and all other
information has an infinite cost. -/
theorem proposition_6_12_printed_false : ∃ c : CostFunction (Fin 2), BlackwellMonotone c ∧
    Normalized c ∧ LowerSemicontinuous c ∧ IndifferentToRandomization c ∧
      IndifferentToSequentialLearning c ∧ ¬ IsPS c := by
  have hu := isUPS_upsCost (convexOn_squareSum (S := Fin 2)) continuous_squareSum.continuousOn
  obtain ⟨-, h2, h3, -⟩ := hu.isPS.properties
  refine ⟨forbiddenCost, fun μ ν h => mul_le_mul' le_rfl (h2 μ ν h), fun p => ?_, ?_,
    fun a h0 h1 μ ν h => ?_, fun I _ w hw q ν h => ?_, fun h => ?_⟩
  · rw [forbiddenCost, h3, mul_zero]
  · intro μ y hy
    have h4 : upsCost squareSum μ ≠ 0 := fun h4 => by
      rw [forbiddenCost, h4, mul_zero] at hy
      exact not_lt_zero hy
    have h5 : y < ⊤ := lt_of_lt_of_le hy le_top
    have h6 := (continuous_upsCost (S := Fin 2) continuous_squareSum.continuousOn).tendsto μ
    filter_upwards [h6.eventually_ne h4] with ν hν
    rwa [forbiddenCost_top hν]
  · simp only [forbiddenCost]
    rw [hu.isPS.indifferentToRandomization a h0 h1 μ ν h, mul_add, mul_left_comm,
      mul_left_comm ⊤ (ENNReal.ofReal (1 - a))]
  · simp only [forbiddenCost]
    rw [hu.indifferentToSequentialLearning I inferInstance w hw q ν h, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · refine h.properties.1 (fullLaw halfBelief) (forbiddenCost_top ?_)
    rw [upsCost, barycenter_fullLaw, expect_fullLaw _ continuous_squareSum.continuousOn]
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    simp [squareSum, certainty, halfBelief]
    norm_num

/-- The powers `|q₀ - q₁|^(n+1)`, which decrease to the indicator function of the two vertices. -/
noncomputable def gapPower (n : ℕ) (q : Fin 2 → ℝ) : ℝ := |q 0 - q 1| ^ (n + 1)

theorem continuous_gapPower (n : ℕ) : Continuous (gapPower n) :=
  ((continuous_apply 0).sub (continuous_apply 1)).abs.pow _

theorem convexOn_gapPower (n : ℕ) : ConvexOn ℝ (beliefSet (Fin 2)) (gapPower n) := by
  have h1 : ConvexOn ℝ (beliefSet (Fin 2)) fun q : Fin 2 → ℝ => |q 0 - q 1| := by
    refine ⟨convex_beliefSet _, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0 - (a * x 1 + b * y 1)| =
          |a * (x 0 - x 1) + b * (y 0 - y 1)| := by congr 1; ring
      _ ≤ |a * (x 0 - x 1)| + |b * (y 0 - y 1)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact h1.pow (fun q _ => abs_nonneg _) (n + 1)

open Classical in
/-- The indicator function of the two vertices of the simplex. -/
noncomputable def vertexIndicator (q : Fin 2 → ℝ) : ℝ := if |q 0 - q 1| = 1 then 1 else 0

theorem gap_le_one {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) : |q 0 - q 1| ≤ 1 := by
  have h1 := hq.2
  rw [Fin.sum_univ_two] at h1
  have h2 := hq.1 0
  have h3 := hq.1 1
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_gapPower {q : Fin 2 → ℝ} (hq : q ∈ beliefSet (Fin 2)) :
    Tendsto (fun n => gapPower n q) atTop (𝓝 (vertexIndicator q)) := by
  classical
  by_cases h : |q 0 - q 1| = 1
  · have h1 : ∀ n, gapPower n q = 1 := fun n => by rw [gapPower, h, one_pow]
    have h2 : vertexIndicator q = 1 := ite_eq_left h
    simp only [h1, h2]
    exact tendsto_const_nhds
  · have h2 : vertexIndicator q = 0 := ite_eq_right h
    rw [h2]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (lt_of_le_of_ne (gap_le_one hq) h)).comp (tendsto_add_atTop_nat 1)

/-- The probability of learning the state exactly, if it is not known from the start. -/
noncomputable def certaintyCost : CostFunction (Fin 2) :=
  fun μ => ENNReal.ofReal (expect μ vertexIndicator - vertexIndicator (barycenter μ))

theorem tendsto_certaintyCost (μ : Law (Fin 2)) :
    Tendsto (fun n => upsCost (gapPower n) μ) atTop (𝓝 (certaintyCost μ)) := by
  refine ENNReal.tendsto_ofReal (Tendsto.sub ?_ (tendsto_gapPower (barycenter_mem μ)))
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (integrable_law μ (continuous_gapPower n).continuousOn).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun q => ?_)
    (Eventually.of_forall fun q => tendsto_gapPower q.2)
  rw [Real.norm_eq_abs, gapPower, abs_pow, abs_abs]
  exact pow_le_one₀ (abs_nonneg _) (gap_le_one q.2)

/-- The two beliefs that give the probability `t` to one of the two states, with equal weights. -/
noncomputable def symmetricLaw (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law (Fin 2) :=
  finiteBeliefLaw (coinWeight (1 / 2)) (coinWeight_mem (by norm_num) (by norm_num)) fun b =>
    if b then binaryBelief t h0 h1 else binaryBelief (1 - t) (by linarith) (by linarith)

theorem barycenter_symmetricLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    barycenter (symmetricLaw t h0 h1) = halfBelief := by
  funext s
  rw [symmetricLaw, barycenter, expect_finiteBeliefLaw _ _ (continuousOn_coord s)]
  fin_cases s <;> simp [coinWeight, binaryBelief, halfBelief] <;> ring

theorem certaintyCost_symmetricLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    certaintyCost (symmetricLaw t h0 h1) = if t = 0 ∨ t = 1 then 1 else 0 := by
  classical
  refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
  have h2 : ∀ n, upsCost (gapPower n) (symmetricLaw t h0 h1) =
      ENNReal.ofReal (|1 - 2 * t| ^ (n + 1)) := by
    intro n
    have e1 : 1 - t - t = 1 - 2 * t := by ring
    have e2 : |1 - (1 - t) - (1 - t)| = |1 - 2 * t| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [upsCost, barycenter_symmetricLaw, symmetricLaw,
      expect_finiteBeliefLaw _ _ (continuous_gapPower n).continuousOn]
    congr 1
    simp only [Fintype.sum_bool, coinWeight, gapPower, binaryBelief, halfBelief, ↓reduceIte,
      Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, sub_self, abs_zero]
    rw [zero_pow (Nat.succ_ne_zero n)]
    ring
  simp only [h2]
  by_cases h : t = 0 ∨ t = 1
  · have h3 : |1 - 2 * t| = 1 := by
      rcases h with rfl | rfl <;> norm_num
    simp only [h3, one_pow, ENNReal.ofReal_one, ite_eq_left h]
    exact tendsto_const_nhds
  · rw [ite_eq_right h, ← ENNReal.ofReal_zero]
    rw [not_or] at h
    have h3 : 0 < t := lt_of_le_of_ne h0 (Ne.symm h.1)
    have h4 : t < 1 := lt_of_le_of_ne h1 h.2
    refine ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (abs_lt.2 ⟨?_, ?_⟩)).comp (tendsto_add_atTop_nat 1)) <;> linarith

/-- **Propositions 6.10 and 6.12 need lower semicontinuity**: there is a normalized,
Blackwell-monotone cost function with values in `[0, 1]` that is indifferent to randomization and
to sequential learning, but is not PS: the probability of learning the state exactly. -/
theorem proposition_6_12_lsc_needed : ∃ c : CostFunction (Fin 2), FiniteCost c ∧
    BlackwellMonotone c ∧ Normalized c ∧ IndifferentToRandomization c ∧
      IndifferentToSequentialLearning c ∧ ¬ IsPS c := by
  have hu : ∀ n, IsUPS (upsCost (gapPower n)) := fun n =>
    isUPS_upsCost (convexOn_gapPower n) (continuous_gapPower n).continuousOn
  refine ⟨certaintyCost, fun _ => ENNReal.ofReal_ne_top, fun μ ν h => ?_, fun p => ?_,
    fun a h0 h1 μ ν h => ?_, fun I _ w hw q ν h => ?_, fun h => ?_⟩
  · exact le_of_tendsto_of_tendsto' (tendsto_certaintyCost ν) (tendsto_certaintyCost μ) fun n =>
      (hu n).isPS.properties.2.1 μ ν h
  · refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
    simp only [(hu _).isPS.properties.2.2.1 p]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
    simp only [(hu _).isPS.indifferentToRandomization a h0 h1 μ ν h]
    exact (ENNReal.Tendsto.const_mul (tendsto_certaintyCost μ) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (tendsto_certaintyCost ν) (Or.inr ENNReal.ofReal_ne_top))
  · refine tendsto_nhds_unique (tendsto_certaintyCost _) ?_
    simp only [(hu _).indifferentToSequentialLearning I inferInstance w hw q ν h]
    exact (tendsto_certaintyCost _).add (tendsto_finsetSum _ fun i _ =>
      ENNReal.Tendsto.const_mul (tendsto_certaintyCost _) (Or.inr ENNReal.ofReal_ne_top))
  · have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n => by
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hb : ∀ (t : ℕ → ℝ) (h2 : ∀ n, 0 ≤ t n) (h3 : ∀ n, t n ≤ 1) (t₀ : ℝ) (h4 : 0 ≤ t₀)
        (h5 : t₀ ≤ 1), Tendsto t atTop (𝓝 t₀) →
          Tendsto (fun n => binaryBelief (t n) (h2 n) (h3 n)) atTop
            (𝓝 (binaryBelief t₀ h4 h5)) := by
      intro t h2 h3 t₀ h4 h5 ht
      refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun s => ?_)
      fin_cases s
      · simpa [binaryBelief] using ht.const_sub 1
      · simpa [binaryBelief] using ht
    have h1 : Tendsto (fun n : ℕ => symmetricLaw _ (hn n).1.le (hn n).2.le) atTop
        (𝓝 (symmetricLaw 0 le_rfl zero_le_one)) := by
      refine tendsto_finiteBeliefLaw (fun _ => tendsto_const_nhds) fun b => ?_
      cases b
      · exact hb _ (fun n => by have := (hn n).2; linarith) (fun n => by
          have := (hn n).1; linarith) _ (by norm_num) (by norm_num) (h0.const_sub 1)
      · exact hb _ (fun n => (hn n).1.le) (fun n => (hn n).2.le) _ le_rfl zero_le_one h0
    have h2 : Tendsto (fun n : ℕ => symmetricLaw _ (hn n).1.le (hn n).2.le) atTop
        (𝓝[{μ | barycenter μ = halfBelief}] (symmetricLaw 0 le_rfl zero_le_one)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n =>
        barycenter_symmetricLaw (hn n).1.le (hn n).2.le⟩
    have h3 : 0 < certaintyCost (symmetricLaw 0 le_rfl zero_le_one) := by
      rw [certaintyCost_symmetricLaw]
      simp
    obtain ⟨n, h4⟩ := (h2.eventually (h.properties.2.2.2 halfBelief _
      (barycenter_symmetricLaw le_rfl zero_le_one) 0 h3)).exists
    rw [certaintyCost_symmetricLaw, ite_eq_right (not_or.2 ⟨(hn n).1.ne', (hn n).2.ne⟩)] at h4
    exact lt_irrefl _ h4

end Strzalecki.RationalInattention
