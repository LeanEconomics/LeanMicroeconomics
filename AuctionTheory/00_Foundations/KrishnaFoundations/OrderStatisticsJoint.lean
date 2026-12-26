/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.OrderStatisticsDensities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.CDF

/-!
# The joint density of all order statistics

Krishna, *Auction Theory*, Appendix C, pp. 282-284.

* `map_orderStats_of_symmetric`: if the joint law `P` of `(X₁, …, X_n)` is symmetric and gives ties
  probability zero, the law of `(Y₁, …, Y_n)` is `n!` times `P` restricted to `y₁ ≥ ⋯ ≥ y_n`. No
  density is needed.
* `claim_C_h`: if `P` has a symmetric density `f`, then `(Y₁, …, Y_n)` has the density
  `n! f(y₁, …, y_n)` on `y₁ ≥ ⋯ ≥ y_n`, and `0` elsewhere (symmetric nonindependent variables).
* `claim_C_i`: for independent draws the density is `n! f(y₁) ⋯ f(y_n)` on the same set.

The two highest of symmetric nonindependent variables and their conditional laws belong to
Appendix D and Chapter 6; `lintegral_eq_sum_strictMax` and `map_orderStats_of_symmetric` are the
tools for them.
-/

namespace Krishna.Foundations

open MeasureTheory

attribute [local instance] ValueDist.isProbabilityMeasure_law

/-- The set of decreasing vectors is measurable. -/
theorem measurableSet_antitone_vec (n : ℕ) : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
  have : {y : Fin n → ℝ | Antitone y} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {y : Fin n → ℝ | y j ≤ y i} := by
    ext y; simp [Antitone]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

/-- The set of strictly decreasing vectors is measurable. -/
theorem measurableSet_strictAnti_vec (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictAnti y} := by
  have : {y : Fin n → ℝ | StrictAnti y} =
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {y : Fin n → ℝ | y j < y i} := by
    ext y; simp [StrictAnti]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

/-- **Order statistics of symmetric variables** (Krishna, pp. 283-284), without densities. If the
joint law `P` of `(X₁, …, X_n)` is unchanged by permutations of the variables and ties have
probability zero, the law of `(Y₁, …, Y_n)` is `n! P` restricted to `y₁ ≥ ⋯ ≥ y_n`: each of the
`n!` orderings of the variables is equally likely. -/
theorem map_orderStats_of_symmetric {n : ℕ} (P : Measure (Fin n → ℝ))
    (hsymm : ∀ σ : Equiv.Perm (Fin n), P.map (fun x i => x (σ i)) = P)
    (hties : ∀ i j, i ≠ j → ∀ᵐ x ∂P, x i ≠ x j) :
    P.map (orderStats n) =
      (n.factorial : ENNReal) • P.restrict {y : Fin n → ℝ | Antitone y} := by
  have hperm : ∀ σ : Equiv.Perm (Fin n), Measurable fun (x : Fin n → ℝ) i => x (σ i) := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  have hall : ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x h => absurd hij h
    · filter_upwards [hties i j hij] with x hx _ using hx
  have hstrict : ∀ x : Fin n → ℝ, (∀ i j, i ≠ j → x i ≠ x j) → ∀ σ : Equiv.Perm (Fin n),
      Antitone (fun i => x (σ i)) → StrictAnti fun i => x (σ i) := by
    intro x hx σ hσ
    exact hσ.strictAnti_of_injective fun i j hij => by
      by_contra hne
      exact hx (σ i) (σ j) (fun h => hne (σ.injective h)) hij
  refine Measure.ext fun s hs => ?_
  set A : Set (Fin n → ℝ) := {y | StrictAnti y} with hA
  have hAm : MeasurableSet A := measurableSet_strictAnti_vec n
  -- the event `Y ∈ s` is, up to ties, the disjoint union over permutations
  have hunion : (orderStats n : (Fin n → ℝ) → Fin n → ℝ) ⁻¹' s =ᵐ[P]
      ⋃ σ : Equiv.Perm (Fin n), (fun (x : Fin n → ℝ) i => x (σ i)) ⁻¹' (A ∩ s) := by
    filter_upwards [hall] with x hx
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨σ, hσ⟩ := exists_antitone_equiv (Fintype.card_fin n) x
      refine Set.mem_iUnion.2 ⟨σ, hstrict x hx σ hσ, ?_⟩
      have : orderStats n x = fun i => x (σ i) :=
        funext fun k => orderStat_eq_of_antitone σ hσ k
      have h' : orderStats n x ∈ s := h
      rwa [this] at h'
    · obtain ⟨σ, hσ, hσs⟩ := Set.mem_iUnion.1 h
      have : orderStats n x = fun i => x (σ i) :=
        funext fun k => orderStat_eq_of_antitone σ (StrictAnti.antitone hσ) k
      change orderStats n x ∈ s
      rw [this]
      exact hσs
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : Equiv.Perm (Fin n) =>
      (fun (x : Fin n → ℝ) i => x (σ i)) ⁻¹' (A ∩ s)) := by
    intro σ τ hστ
    refine Set.disjoint_left.2 fun x hσ hτ => hστ ?_
    have h1 : StrictAnti fun i => x (σ i) := hσ.1
    have h2 : StrictAnti fun i => x (τ i) := hτ.1
    have hinj : Function.Injective x := by
      intro i j hij
      have := h1.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using hij)
      exact σ.symm.injective this
    have heq : (fun i => x (σ i)) = fun i => x (τ i) := by
      rw [← orderStats_eq_self h1.antitone, ← orderStats_eq_self h2.antitone]
      funext k
      exact (orderStat_comp_equiv σ _ x).trans (orderStat_comp_equiv τ _ x).symm
    exact Equiv.ext fun i => hinj (congrFun heq i)
  have hanti : A =ᵐ[P] {y : Fin n → ℝ | Antitone y} := by
    filter_upwards [hall] with x hx
    exact propext ⟨fun h => StrictAnti.antitone h, fun h => hstrict x hx (Equiv.refl _) h⟩
  rw [Measure.map_apply (measurable_orderStats n) hs, measure_congr hunion,
    measure_iUnion hdisj fun σ => hperm σ (hAm.inter hs)]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      P ((fun (x : Fin n → ℝ) i => x (σ i)) ⁻¹' (A ∩ s)) = P (A ∩ s) := by
    intro σ
    rw [← Measure.map_apply (hperm σ) (hAm.inter hs), hsymm σ]
  simp only [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_comm s]
  congr 1
  exact measure_congr (hanti.inter (Filter.EventuallyEq.refl _ s))

/-- Lebesgue measure is unchanged by permuting coordinates. -/
theorem volume_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (volume : Measure (Fin n → ℝ)).map (fun x i => x (σ i)) = volume :=
  (orderStat_measurePreserving_equiv volume σ).map_eq

/-- **Order statistics for symmetric nonindependent variables** (Krishna, pp. 283-284). If
`(X₁, …, X_n)` has a joint density `f` that is a symmetric function of its arguments, then
`(Y₁, …, Y_n)` has the density `n! f(y₁, …, y_n)` if `y₁ ≥ ⋯ ≥ y_n`, and `0` otherwise. -/
theorem claim_C_h {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Measurable f)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) x, f (fun i => x (σ i)) = f x) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map (orderStats n) =
      volume.withDensity fun y => ENNReal.ofReal
        (Set.indicator {y : Fin n → ℝ | Antitone y} (fun y => n.factorial * f y) y) := by
  have hperm : ∀ σ : Equiv.Perm (Fin n), Measurable fun (x : Fin n → ℝ) i => x (σ i) := fun σ =>
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  rw [map_orderStats_of_symmetric]
  · rw [restrict_withDensity (measurableSet_antitone_vec n),
      ← withDensity_indicator (measurableSet_antitone_vec n),
      ← withDensity_smul _ (hf.ennreal_ofReal.indicator (measurableSet_antitone_vec n))]
    congr 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hy : y ∈ {y : Fin n → ℝ | Antitone y}
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp
  · intro σ
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (hperm σ) hs, withDensity_apply _ (hperm σ hs), withDensity_apply _ hs]
    conv_rhs => rw [← volume_map_perm σ]
    rw [setLIntegral_map hs hf.ennreal_ofReal (hperm σ)]
    simp only [hsymm]
  · intro i j hij
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact ae_ne_of_ne (fun _ => (volume : Measure ℝ)) hij

/-- The joint law of independent draws from `F` has density `f(x₁) ⋯ f(x_n)`. -/
theorem pi_law_eq_withDensity {ι : Type*} [Fintype ι] (D : ValueDist) :
    (Measure.pi fun _ : ι => D.law) =
      volume.withDensity fun x : ι → ℝ => ENNReal.ofReal (∏ i, D.f (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hind : ∀ x : ι → ℝ, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, D.f (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator D.f (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) D.f).symm
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi D.f),
        ENNReal.ofReal_zero]
  have hnn : ∀ i t, 0 ≤ (s i).indicator D.f t := fun i t =>
    Set.indicator_nonneg (fun t _ => D.f_nonneg t) t
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  simp only [hind]
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod fun i => D.f_int.indicator (hs i))
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hnn i _),
    integral_fintype_prod_eq_prod (fun i => (s i).indicator D.f),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hnn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ValueDist.law, withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal D.f_int.integrableOn
      (Filter.Eventually.of_forall D.f_nonneg)]

/-- **Joint density of the order statistics** (Krishna, p. 282): for `n` independent draws from `F`,
`(Y₁, …, Y_n)` has the density `n! f(y₁) f(y₂) ⋯ f(y_n)` if `y₁ ≥ ⋯ ≥ y_n`, and `0`
otherwise. -/
theorem claim_C_i (D : ValueDist) (n : ℕ) :
    (Measure.pi fun _ : Fin n => D.law).map (orderStats n) =
      volume.withDensity fun y => ENNReal.ofReal
        (Set.indicator {y : Fin n → ℝ | Antitone y} (fun y => n.factorial * ∏ i, D.f (y i)) y) := by
  rw [pi_law_eq_withDensity]
  refine claim_C_h (Finset.measurable_prod _ fun i _ =>
    (orderStat_measurable_f D).comp (measurable_pi_apply i)) fun σ x => ?_
  exact Equiv.prod_comp σ fun i => D.f (x i)

/-- The order statistics of independent draws from a law without atoms, without densities: `n!`
times the law of the draws, restricted to decreasing vectors. -/
theorem map_orderStats_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).map (orderStats n) = (n.factorial : ENNReal) •
      (Measure.pi fun _ : Fin n => μ).restrict {y : Fin n → ℝ | Antitone y} :=
  map_orderStats_of_symmetric _ (fun σ => (orderStat_measurePreserving_equiv μ σ).map_eq)
    fun _ _ hij => ae_ne_of_ne (fun _ => μ) hij

/-- The distribution function of a value distribution takes the value `1/2`. -/
theorem orderStat_exists_F_eq_half (D : ValueDist) : ∃ m, D.F m = 1 / 2 := by
  have hcont : Continuous D.F := by
    have h0 : Continuous fun x => (∫ t in (0 : ℝ)..x, D.f t) + ∫ t in Set.Iic (0 : ℝ), D.f t :=
      (intervalIntegral.continuous_primitive (fun a b => D.f_int.intervalIntegrable) 0).add
        continuous_const
    refine h0.congr fun y => ?_
    rw [← intervalIntegral.integral_Iic_sub_Iic D.f_int.integrableOn D.f_int.integrableOn,
      sub_add_cancel]
    rfl
  have hF : ∀ x, ProbabilityTheory.cdf D.law x = D.F x := fun x => by
    rw [ProbabilityTheory.cdf_eq_real, orderStat_law_real_Iic]
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot D.law).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop D.law).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  rw [hF] at ha hb
  exact mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- Krishna, p. 282: the order statistics of independent draws are not independent. For `n ≥ 2`
draws from `F`, the joint law of `(Y₁, Y₂)` is not the product of the laws of `Y₁` and `Y₂`. -/
theorem claim_C_j (D : ValueDist) {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi fun _ : Fin n => D.law).map (fun x => (orderStat 1 x, orderStat 2 x)) ≠
      (orderStatLaw D.law n 1).prod (orderStatLaw D.law n 2) := by
  have := isProbabilityMeasure_orderStatLaw D.law n 1
  have := isProbabilityMeasure_orderStatLaw D.law n 2
  intro h
  obtain ⟨m, hm⟩ := orderStat_exists_F_eq_half D
  have hpow : (n : ℝ) + 1 < 2 ^ n := by
    have : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ]; omega
    exact_mod_cast this n hn
  -- `Y₁ ≤ m < Y₂` is impossible, but would have positive probability under independence
  have h' := congrArg (fun P => P (Set.Iic m ×ˢ Set.Ioi m)) h
  simp only [Measure.prod_prod] at h'
  rw [Measure.map_apply ((measurable_orderStat 1).prodMk (measurable_orderStat 2))
    (measurableSet_Iic.prod measurableSet_Ioi)] at h'
  have hempty : (fun x : Fin n → ℝ => (orderStat 1 x, orderStat 2 x)) ⁻¹'
      (Set.Iic m ×ˢ Set.Ioi m) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : orderStat 1 x ≤ m := hx.1
    have h2 : m < orderStat 2 x := hx.2
    have := orderStat_anti (j := 1) (k := 2) le_rfl one_le_two (by simpa using hn) x
    linarith
  rw [hempty, measure_empty] at h'
  have h1 : (orderStatLaw D.law n 1).real (Set.Iic m) = D.F m ^ n :=
    equation_C_1 D (one_le_two.trans hn) m
  have h2 : (orderStatLaw D.law n 2).real (Set.Iic m) =
      n * D.F m ^ (n - 1) - (n - 1) * D.F m ^ n := (equation_C_2 D hn m).2
  rcases mul_eq_zero.1 h'.symm with h0 | h0
  · rw [measureReal_def, h0, hm] at h1
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    simp only [ENNReal.toReal_zero] at h1
    linarith
  · have hc : (orderStatLaw D.law n 2).real (Set.Ioi m) = 0 := by rw [measureReal_def, h0]; rfl
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h2, hm] at hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, one_div, inv_pow, inv_pow] at hc
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    rw [pow_succ] at hc hpow
    field_simp at hc
    push_cast at hc hpow
    nlinarith

end Krishna.Foundations
