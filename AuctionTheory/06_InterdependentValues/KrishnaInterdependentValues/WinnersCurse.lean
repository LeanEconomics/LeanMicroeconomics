/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaInterdependentValues.RevenueRanking
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The winner's curse

Krishna, *Auction Theory*, pp. 86-88.

* `belief_mean_mono`, `equation_6_2`: conditional expectations of nondecreasing functions of the
  others' signals rise with the own signal.
* `claim_6_winners_curse`: `E[V | X₁ = x, Y₁ < x] ≤ E[V | X₁ = x]`, and when it is strict.
* `claim_6_max_overestimates`: if each signal is an unbiased estimator of the value, the highest
  signal overestimates it. The inequality is strict unless the signals are equal almost surely; in
  particular it is strict for independent signals that are not constant.
* `claim_6_max_grows`: the expectation of the highest signal rises with the number of signals.
* `claim_6_curse_grows`: the more rivals a bidder has beaten, the lower is the expected value.
-/

namespace Krishna.InterdependentValues

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- Conditional expectations of nondecreasing functions `γ` of the others' signals are nondecreasing
in the own signal. -/
theorem belief_mean_mono {γ : (Fin (k + 1) → ℝ) → ℝ} (hγ : MonotoneOn γ (cube (k + 1) M.ω))
    (hγm : Measurable γ) {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (h : x ≤ x')
    (hi : Integrable γ (M.belief x)) (hi' : Integrable γ (M.belief x')) :
    ∫ w, γ w ∂(M.belief x) ≤ ∫ w, γ w ∂(M.belief x') := by
  rw [M.integral_belief hx, M.integral_belief hx']
  refine condMean_mono (f := fun p : ℝ × (Fin (k + 1) → ℝ) => M.f (Fin.cons p.1 p.2))
    (affiliatedLaw_volume_pi _) M.f_aff.fin_cons (M.f_meas.comp (measurable_fin_cons _))
    (fun _ => M.f_nonneg _) (isSublattice_cube _ _) (measurableSet_cube _ _) (fun t w hw => ?_)
    hγ hγm h ((M.integrable_belief_iff hx γ).1 hi) ((M.integrable_belief_iff hx' γ).1 hi') hx hx'
  exact M.f_zero _ fun hc => hw (cons_mem_cube.1 hc).2

/-- **Equation (6.2)** (Krishna, p. 88): for a nondecreasing function `γ` and types `x ≤ x'`,
`E[γ(Y₁) | X₁ = x'] ≥ E[γ(Y₁) | X₁ = x]`, if these expectations are finite. -/
theorem equation_6_2 {γ : ℝ → ℝ} (hγ : Monotone γ) {x x' : ℝ} (hx : x ∈ M.types)
    (hx' : x' ∈ M.types) (h : x ≤ x') (hi : Integrable γ (M.highestLaw x))
    (hi' : Integrable γ (M.highestLaw x')) :
    ∫ y, γ y ∂(M.highestLaw x) ≤ ∫ y, γ y ∂(M.highestLaw x') := by
  have hm := measurable_orderStat (ι := Fin (k + 1)) 1
  unfold highestLaw at hi hi' ⊢
  rw [integral_map hm.aemeasurable hγ.measurable.aestronglyMeasurable,
    integral_map hm.aemeasurable hγ.measurable.aestronglyMeasurable]
  refine belief_mean_mono (γ := fun w => γ (orderStat 1 w)) (fun w _ w' _ hw => hγ ?_)
    (hγ.measurable.comp hm) hx hx' h
    ((integrable_map_measure hγ.measurable.aestronglyMeasurable hm.aemeasurable).1 hi)
    ((integrable_map_measure hγ.measurable.aestronglyMeasurable hm.aemeasurable).1 hi')
  exact (orderStat_one_le_iff _ _).2 fun j => (hw j).trans (le_orderStat_one w' j)

/-- **Equation (6.1)** (Krishna, p. 88) for the reverse hazard rates themselves: for types `x ≤ x'`
and almost every `y`, `g(y | x) / G(y | x) ≤ g(y | x') / G(y | x')`, wherever `G(y | x') > 0`. -/
theorem equation_6_1 {x x' : ℝ} (hx : x ∈ M.types) (hx' : x' ∈ M.types) (h : x ≤ x') :
    ∀ᵐ y, 0 < M.highestCdf x' y → 0 < M.highestCdf x y ∧
      M.highestDensity x y / M.highestCdf x y ≤ M.highestDensity x' y / M.highestCdf x' y := by
  filter_upwards [ae_pairE_ne_top hx, ae_pairE_ne_top hx'] with y h1 h2 hG
  have hdom : M.highestCdf x' y ≤ M.highestCdf x y := by
    have key := belief_mean_mono (M := M)
      (γ := fun w => (Set.Iic y)ᶜ.indicator (fun _ => (1 : ℝ)) (orderStat 1 w))
      (fun w _ w' _ hw => ?_) ((measurable_const.indicator measurableSet_Iic.compl).comp
        (measurable_orderStat 1)) hx hx' h ?_ ?_
    · have e : ∀ t ∈ M.types, ∫ w, (Set.Iic y)ᶜ.indicator (fun _ => (1 : ℝ)) (orderStat 1 w)
          ∂(M.belief t) = 1 - M.highestCdf t y := fun t ht => by
        have := M.isProbabilityMeasure_highestLaw ht
        rw [← integral_map (f := (Set.Iic y)ᶜ.indicator fun _ => (1 : ℝ))
          (measurable_orderStat 1).aemeasurable
          (measurable_const.indicator measurableSet_Iic.compl).aestronglyMeasurable,
          integral_indicator_const _ measurableSet_Iic.compl]
        change (M.highestLaw t).real (Set.Iic y)ᶜ • (1 : ℝ) = _
        rw [probReal_compl_eq_one_sub measurableSet_Iic, smul_eq_mul, mul_one, highestCdf]
      rw [e x hx, e x' hx'] at key
      linarith
    · have hle : orderStat 1 w ≤ orderStat 1 w' :=
        (orderStat_one_le_iff _ _).2 fun j => (hw j).trans (le_orderStat_one w' j)
      simp only [Set.indicator, Set.mem_compl_iff, Set.mem_Iic, not_le]
      split_ifs with a1 a2
      exacts [le_rfl, absurd (a1.trans_le hle) a2, zero_le_one, le_rfl]
    all_goals
      first
      | (have := M.isProbabilityMeasure_belief hx
         exact Integrable.of_bound (C := 1) ((measurable_const.indicator
          measurableSet_Iic.compl).comp (measurable_orderStat 1)).aestronglyMeasurable
          (.of_forall fun w => by
            simp only [Set.indicator]; split_ifs <;> simp))
      | (have := M.isProbabilityMeasure_belief hx'
         exact Integrable.of_bound (C := 1) ((measurable_const.indicator
          measurableSet_Iic.compl).comp (measurable_orderStat 1)).aestronglyMeasurable
          (.of_forall fun w => by
            simp only [Set.indicator]; split_ifs <;> simp))
  have hGx := hG.trans_le hdom
  refine ⟨hGx, (div_le_div_iff₀ hGx hG).2 ?_⟩
  have h3 : M.pairE x y * M.cumE x' y ≤ M.pairE x' y * M.cumE x y := by
    unfold cumE
    rw [← lintegral_const_mul _ (M.measurable_pairE x'),
      ← lintegral_const_mul _ (M.measurable_pairE x)]
    refine setLIntegral_mono ((M.measurable_pairE x).const_mul _) fun s hs => ?_
    have := M.pairE_mul_le x y x' s
    rwa [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 hs, inf_eq_right.2 hs] at this
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top h2 (cumE_ne_top hx y)) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h4
  rw [highestCdf_eq hx, highestCdf_eq hx', highestDensity, highestDensity, pairMass_eq_toReal,
    pairMass_eq_toReal]
  have hm : 0 < M.marg x := hx
  have hm' : 0 < M.marg x' := hx'
  calc _ = (k + 1) ^ 2 / (M.marg x * M.marg x') *
        ((M.pairE x y).toReal * (M.cumE x' y).toReal) := by field_simp
    _ ≤ (k + 1) ^ 2 / (M.marg x * M.marg x') *
        ((M.pairE x' y).toReal * (M.cumE x y).toReal) := by gcongr
    _ = _ := by field_simp

end SymmetricModel

/-- The mean over an event on which `g ≤ c`, while `g ≥ c` outside, is at most the overall mean. -/
theorem mean_on_low_event_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {A : Set ℝ}
    (hA : MeasurableSet A) (hi : Integrable g μ) {c : ℝ} (h1 : ∀ᵐ y ∂μ, y ∈ A → g y ≤ c)
    (h2 : ∀ᵐ y ∂μ, y ∉ A → c ≤ g y) (hp : 0 < μ.real A) :
    (∫ y in A, g y ∂μ) / μ.real A ≤ ∫ y, g y ∂μ ∧
      ((∀ᵐ y ∂μ, y ∈ A → g y < c) → μ.real A < 1 →
        (∫ y in A, g y ∂μ) / μ.real A < ∫ y, g y ∂μ) := by
  have hc : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have hle : μ.real A ≤ 1 := measureReal_le_one
  have e1 := integral_add_compl hA hi
  have b1 : ∫ y in A, g y ∂μ ≤ c * μ.real A := by
    have := setIntegral_mono_on_ae hi.integrableOn (integrableOn_const (C := c)) hA h1
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have b2 : c * (1 - μ.real A) ≤ ∫ y in Aᶜ, g y ∂μ := by
    have := setIntegral_mono_on_ae (integrableOn_const (C := c)) hi.integrableOn hA.compl h2
    rwa [setIntegral_const, smul_eq_mul, hc, mul_comm] at this
  refine ⟨?_, fun h3 h4 => ?_⟩
  · rw [div_le_iff₀ hp, ← e1]
    nlinarith [mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hle),
      mul_le_mul_of_nonneg_left b2 hp.le]
  · have b3 : ∫ y in A, g y ∂μ < c * μ.real A := by
      have ic : Integrable (fun _ : ℝ => c) (μ.restrict A) := integrable_const c
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← sub_pos,
        ← integral_sub ic hi.integrableOn]
      have hr : ∀ᵐ y ∂(μ.restrict A), 0 < c - g y :=
        (ae_restrict_iff' hA).2 (h3.mono fun y hy hyA => sub_pos.2 (hy hyA))
      refine (integral_pos_iff_support_of_nonneg_ae (hr.mono fun y hy => le_of_lt hy)
        (ic.sub hi.integrableOn)).2 ?_
      rw [measure_congr (hr.mono fun y hy => propext ⟨fun _ => trivial, fun _ => hy.ne'⟩ :
        Function.support (fun y => c - g y) =ᵐ[μ.restrict A] Set.univ), Measure.restrict_apply_univ]
      exact (ENNReal.toReal_pos_iff.1 hp).1
    rw [div_lt_iff₀ hp, ← e1]
    nlinarith [mul_lt_mul_of_pos_left b3 (sub_pos.2 h4),
      mul_le_mul_of_nonneg_left b2 hp.le]

namespace SymmetricModel

variable {k : ℕ} {M : SymmetricModel k} {v : ℝ → ℝ → ℝ}

/-- **The winner's curse** (Krishna, p. 86): winning is bad news. For a bidder with signal `x` who
wins if and only if his signal is the highest, `E[V₁ | X₁ = x, Y₁ < x] ≤ E[V₁ | X₁ = x]`. The
inequality is strict, as printed, if there is a positive probability of losing and
`v(x, y) < v(x, x)` for `y < x`; without such a condition equality is possible, for instance with
private values. -/
theorem claim_6_winners_curse (hv : M.IsReducedValue v) {x : ℝ} (hx : x ∈ M.types)
    (hG : 0 < M.highestCdf x x) :
    M.valueOnWinning x ≤ ∫ w, M.u (Fin.cons x w) ∂(M.belief x) ∧
      (M.highestCdf x x < 1 → (∀ y, y < x → (x, y) ∈ M.pairs → v x y < v x x) →
        M.valueOnWinning x < ∫ w, M.u (Fin.cons x w) ∂(M.belief x)) := by
  have hP := M.isProbabilityMeasure_highestLaw hx
  have hxc := M.types_subset hx
  obtain ⟨i1, e1⟩ := integrable_v hv hx
  have e2 : (M.highestLaw x).real (Set.Iio x) = M.highestCdf x x :=
    measureReal_congr (Iio_ae_eq_Iic' (M.highestLaw_absolutelyContinuous x (measure_singleton x)))
  have e3 : M.valueOnWinning x =
      (∫ y in Set.Iio x, v x y ∂(M.highestLaw x)) / (M.highestLaw x).real (Set.Iio x) := by
    rw [(valueOnWinning_eq hv hx hG).2, (equation_6_9 hx hG).2.2.2, e2]
  have key := mean_on_low_event_le (μ := M.highestLaw x) (g := v x) (c := v x x) measurableSet_Iio
    i1 ((M.ae_highestLaw hx).mono fun y hy h => hv.mono x hxc x hxc y hy.1 x hxc le_rfl
      (le_of_lt h))
    ((M.ae_highestLaw hx).mono fun y hy h => hv.mono x hxc x hxc x hxc y hy.1 le_rfl (not_lt.1 h))
    (by rwa [e2])
  rw [e3, ← e1]
  refine ⟨key.1, fun h1 h2 => key.2 ((M.ae_highestLaw hx).mono fun y hy h => h2 y h hy.2) ?_⟩
  rwa [e2]

end SymmetricModel

/-- **The highest of several unbiased estimators overestimates the value** (Krishna, p. 87). Let `Q`
be the conditional law of the signals given `V = v`, and `E[X_i | V = v] = v` for all `i`. Then
`E[max X_i | V = v] ≥ v`, with strict inequality if and only if the signals are not equal almost
surely. -/
theorem claim_6_max_overestimates {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {v : ℝ} (hi : ∀ i, Integrable (X i) Q)
    (hv : ∀ i, ∫ a, X i a ∂Q = v) :
    v ≤ ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q ∧
      (v < ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q ↔
        ¬ ∀ i j, X i =ᵐ[Q] X j) := by
  have him : Integrable (fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => X i a)) Q := by
    have := Finset.sup'_induction (p := fun g : Ω → ℝ => Integrable g Q) Finset.univ_nonempty X
      (fun _ h₁ _ h₂ => h₁.sup h₂) fun i _ => hi i
    refine this.congr (.of_forall fun a => ?_)
    exact Finset.sup'_apply _ _ _
  have hle : ∀ i a, X i a ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) := fun i a =>
    Finset.le_sup' (fun i => X i a) (Finset.mem_univ i)
  have h1 : ∀ i, 0 ≤ ∫ a, (Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) - X i a) ∂Q :=
    fun i => integral_nonneg fun a => sub_nonneg.2 (hle i a)
  have h2 : ∀ i, ∫ a, (Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) - X i a) ∂Q =
      ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q - v := fun i => by
    rw [integral_sub him (hi i), hv i]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : v ≤ ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q := by
    have := h1 i₀; rw [h2] at this; linarith
  refine ⟨h0, fun h hall => ?_, fun h => lt_of_le_of_ne h0 fun he => h fun i j => ?_⟩
  · refine h.ne ?_
    rw [← hv i₀]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i => hall i i₀] with a ha
    refine le_antisymm (hle i₀ a) (Finset.sup'_le _ _ fun i _ => (ha i).le)
  · have h3 : ∀ i, X i =ᵐ[Q] fun a => Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) :=
      fun i => by
        have h4 := (integral_eq_zero_iff_of_nonneg (fun a => sub_nonneg.2 (hle i a))
          (him.sub (hi i))).1 (by rw [h2, ← he, sub_self])
        exact h4.mono fun a ha => (sub_eq_zero.1 ha).symm
    exact (h3 i).trans (h3 j).symm

/-- **Independent signals that are not constant** (Krishna, p. 87): if two of the signals are
independent, and with probability strictly between `0` and `1` they are at most some number `c`,
then `E[max X_i | V = v] > v`. -/
theorem claim_6_max_overestimates_strict {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {v : ℝ}
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) Q) (hv : ∀ i, ∫ a, X i a ∂Q = v)
    {i j : ι} (hind : ProbabilityTheory.IndepFun (X i) (X j) Q) {c : ℝ}
    (h0 : 0 < Q.real {a | X i a ≤ c}) (h1 : Q.real {a | X j a ≤ c} < 1) :
    v < ∫ a, Finset.univ.sup' Finset.univ_nonempty (fun i => X i a) ∂Q := by
  refine (claim_6_max_overestimates hi hv).2.2 fun h => ?_
  have e := hind.measure_inter_preimage_eq_mul (Set.Iic c) (Set.Ioi c) measurableSet_Iic
    measurableSet_Ioi
  have hz : Q (X i ⁻¹' Set.Iic c ∩ X j ⁻¹' Set.Ioi c) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((h i j).mono fun a ha hab => ?_)
    have h2 : X i a ≤ c := hab.1
    have h3 : c < X j a := hab.2
    rw [ha] at h2
    exact absurd h2 (not_le.2 h3)
  rw [hz] at e
  rcases mul_eq_zero.1 e.symm with h2 | h2
  · refine h0.ne' ?_
    rw [measureReal_def, show {a | X i a ≤ c} = X i ⁻¹' Set.Iic c from rfl, h2]; rfl
  · refine h1.ne ?_
    have h3 : Q.real {a | X j a ≤ c}ᶜ = 0 := by
      rw [measureReal_def, show {a | X j a ≤ c}ᶜ = X j ⁻¹' Set.Ioi c from by
        ext a; simp, h2]; rfl
    rw [probReal_compl_eq_one_sub (measurableSet_le (hm j) measurable_const)] at h3
    linarith

/-- **More signals, higher maximum** (Krishna, p. 87): `E[max_{i ∈ S} X_i] ≤ E[max_{i ∈ T} X_i]` for
nonempty sets `S ⊆ T` of signals. -/
theorem claim_6_max_grows {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : ι → Ω → ℝ}
    (hi : ∀ i, Integrable (X i) Q) {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T) :
    ∫ a, S.sup' hS (fun i => X i a) ∂Q ≤ ∫ a, T.sup' (hS.mono h) (fun i => X i a) ∂Q := by
  have him : ∀ (U : Finset ι) (hU : U.Nonempty), Integrable (fun a => U.sup' hU fun i => X i a) Q :=
    fun U hU => by
      have := Finset.sup'_induction (p := fun g : Ω → ℝ => Integrable g Q) hU X
        (fun _ h₁ _ h₂ => h₁.sup h₂) fun i _ => hi i
      refine this.congr (.of_forall fun a => ?_)
      exact Finset.sup'_apply _ _ _
  exact integral_mono (him S hS) (him T _) fun a => Finset.sup'_mono _ h hS

/-- The event that the first of `n + 1` signals lies in `A` and the `n` others are below `c`. -/
def beatsAll (n : ℕ) (A : Set ℝ) (c : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | x 0 ∈ A ∧ ∀ j : Fin n, x j.succ < c}

/-- `E[V | X₁ ∈ A, X_2 < c, ..., X_{n+1} < c]` when `V` has the law `P` and the signals have the
conditional law `κ v` given `V = v`. -/
noncomputable def valueGivenBeating {n : ℕ} (P : Measure ℝ)
    (κ : ProbabilityTheory.Kernel ℝ (Fin (n + 1) → ℝ)) (A : Set ℝ) (c : ℝ) : ℝ :=
  ∫ p, p.1 ∂(ProbabilityTheory.cond (P.compProd κ) (Set.univ ×ˢ beatsAll n A c))

theorem measurableSet_beatsAll (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
    MeasurableSet (beatsAll n A c) := by
  have : beatsAll n A c = {x | x 0 ∈ A} ∩ ⋂ j : Fin n, {x | x j.succ < c} := by
    ext x; simp [beatsAll]
  rw [this]
  exact (measurable_pi_apply 0 hA).inter (MeasurableSet.iInter fun j : Fin n =>
    measurableSet_lt (measurable_pi_apply j.succ) measurable_const)

/-- Bayes' rule for `valueGivenBeating`, with signals that are independent given `V = v` with the
common law `K v`. -/
theorem valueGivenBeating_eq {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {κ : ProbabilityTheory.Kernel ℝ (Fin (n + 1) → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {K : ℝ → Measure ℝ} [∀ v, IsProbabilityMeasure (K v)]
    (hκ : ∀ v, κ v = Measure.pi fun _ => K v) (hi : Integrable (fun v => v) P) {A : Set ℝ}
    (hA : MeasurableSet A) (c : ℝ) :
    valueGivenBeating P κ A c =
      (∫ v, v * ((K v).real A * (K v).real (Set.Iio c) ^ n) ∂P) /
        ∫ v, (K v).real A * (K v).real (Set.Iio c) ^ n ∂P := by
  have hE := measurableSet_beatsAll n hA c
  have hreal : ∀ v, (κ v).real (beatsAll n A c) = (K v).real A * (K v).real (Set.Iio c) ^ n := by
    intro v
    have : beatsAll n A c = Set.univ.pi (Fin.cons A fun _ => Set.Iio c : Fin (n + 1) → Set ℝ) := by
      ext x
      simp only [beatsAll, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h j => Fin.cases h.1 h.2 j, fun h => ⟨h 0, fun j => h j.succ⟩⟩
    rw [hκ, this, measureReal_def, Measure.pi_pi, Fin.prod_univ_succ]
    simp [ENNReal.toReal_mul, measureReal_def]
  have hfst : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.1) (P.compProd κ) := by
    have h1 : (P.compProd κ).map Prod.fst = P := Measure.fst_compProd P κ
    have := (integrable_map_measure (μ := P.compProd κ) (f := Prod.fst) (g := fun v : ℝ => v)
      measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).1 (by rwa [h1])
    exact this
  have h1 : ∫ p in Set.univ ×ˢ beatsAll n A c, p.1 ∂(P.compProd κ) =
      ∫ v, v * ((K v).real A * (K v).real (Set.Iio c) ^ n) ∂P := by
    rw [Measure.setIntegral_compProd MeasurableSet.univ hE hfst.integrableOn, Measure.restrict_univ]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [setIntegral_const, smul_eq_mul, hreal]
    ring
  have h2 : (P.compProd κ).real (Set.univ ×ˢ beatsAll n A c) =
      ∫ v, (K v).real A * (K v).real (Set.Iio c) ^ n ∂P := by
    have := Measure.setIntegral_compProd (μ := P) (κ := κ) MeasurableSet.univ hE
      (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
    simp only [setIntegral_const, smul_eq_mul, mul_one, hreal, Measure.restrict_univ] at this
    exact this
  rw [valueGivenBeating, ProbabilityTheory.cond, integral_smul_measure, h1, ← h2, smul_eq_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- **The magnitude of the winner's curse increases with the number of bidders** (Krishna, p. 87).
Let the signals be independent given `V = v` with the common law `K v`, and let higher values make
higher signals more likely, in the sense that `P(X_j < c | V = v)` is nonincreasing in `v`. Then the
news that one's signal is the highest of `n + 2` is worse than the news that it is the highest of
`n + 1`: `E[V | X₁ ∈ A, X_j < c for n + 1 rivals] ≤ E[V | X₁ ∈ A, X_j < c for n rivals]`, whenever
the first event has positive probability. -/
theorem claim_6_curse_grows {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {κ : ProbabilityTheory.Kernel ℝ (Fin (n + 1) → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {κ' : ProbabilityTheory.Kernel ℝ (Fin (n + 2) → ℝ)} [ProbabilityTheory.IsMarkovKernel κ']
    {K : ProbabilityTheory.Kernel ℝ ℝ} [ProbabilityTheory.IsMarkovKernel K]
    (hκ : ∀ v, κ v = Measure.pi fun _ => K v) (hκ' : ∀ v, κ' v = Measure.pi fun _ => K v)
    (hi : Integrable (fun v => v) P) {A : Set ℝ} (hA : MeasurableSet A) {c : ℝ}
    (hc : Antitone fun v => (K v).real (Set.Iio c))
    (hpos : 0 < (P.compProd κ') (Set.univ ×ˢ beatsAll (n + 1) A c)) :
    valueGivenBeating P κ' A c ≤ valueGivenBeating P κ A c := by
  rw [valueGivenBeating_eq hκ hi hA, valueGivenBeating_eq hκ' hi hA]
  set a : ℝ → ℝ := fun v => (K v).real A
  set F : ℝ → ℝ := fun v => (K v).real (Set.Iio c)
  have ha0 : ∀ v, 0 ≤ a v := fun v => measureReal_nonneg
  have ha1 : ∀ v, a v ≤ 1 := fun v => measureReal_le_one
  have hF0 : ∀ v, 0 ≤ F v := fun v => measureReal_nonneg
  have hF1 : ∀ v, F v ≤ 1 := fun v => measureReal_le_one
  have ham : Measurable a := (K.measurable_coe hA).ennreal_toReal
  have hFm : Measurable F := (K.measurable_coe measurableSet_Iio).ennreal_toReal
  have hw : ∀ m, Integrable (fun v => a v * F v ^ m) P := fun m =>
    Integrable.of_bound (C := 1) (ham.mul (hFm.pow_const m)).aestronglyMeasurable
      (.of_forall fun v => by
        rw [Real.norm_of_nonneg (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) m))]
        exact (mul_le_of_le_one_right (ha0 v) (pow_le_one₀ (hF0 v) (hF1 v))).trans (ha1 v))
  have hw' : ∀ m, Integrable (fun v => v * (a v * F v ^ m)) P := fun m =>
    hi.mono (measurable_id.mul (ham.mul (hFm.pow_const m))).aestronglyMeasurable
      (.of_forall fun v => by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) m))]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((mul_le_of_le_one_right (ha0 v) (pow_le_one₀ (hF0 v) (hF1 v))).trans (ha1 v)))
  have hD' : 0 < ∫ v, a v * F v ^ (n + 1) ∂P := by
    have hE := measurableSet_beatsAll (n + 1) hA c
    have h2 : (P.compProd κ').real (Set.univ ×ˢ beatsAll (n + 1) A c) =
        ∫ v, a v * F v ^ (n + 1) ∂P := by
      have := Measure.setIntegral_compProd (μ := P) (κ := κ') MeasurableSet.univ hE
        (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.restrict_univ] at this
      rw [this]
      refine integral_congr_ae (.of_forall fun v => ?_)
      have e : beatsAll (n + 1) A c =
          Set.univ.pi (Fin.cons A fun _ => Set.Iio c : Fin (n + 2) → Set ℝ) := by
        ext x
        simp only [beatsAll, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
        exact ⟨fun h j => Fin.cases h.1 h.2 j, fun h => ⟨h 0, fun j => h j.succ⟩⟩
      simp only [hκ', e, measureReal_def, Measure.pi_pi, Fin.prod_univ_succ (n := n + 1), a, F]
      simp [ENNReal.toReal_mul]
    rw [← h2]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hD : 0 < ∫ v, a v * F v ^ n ∂P := hD'.trans_le <| integral_mono (hw _) (hw _) fun v => by
    simp only
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) n)) (hF1 v)
  set m := (∫ v, v * (a v * F v ^ n) ∂P) / ∫ v, a v * F v ^ n ∂P with hm
  have hmD : m * ∫ v, a v * F v ^ n ∂P = ∫ v, v * (a v * F v ^ n) ∂P := div_mul_cancel₀ _ hD.ne'
  rw [div_le_iff₀ hD']
  -- `(v - m) (F v - F m) ≤ 0`
  have key : ∫ v, ((v * (a v * F v ^ (n + 1)) - m * (a v * F v ^ (n + 1))) -
      F m * (v * (a v * F v ^ n) - m * (a v * F v ^ n))) ∂P ≤ 0 := by
    refine integral_nonpos fun v => ?_
    have h1 : (v - m) * (F v - F m) ≤ 0 := by
      rcases le_total v m with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 (hc h))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 (hc h))
    have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha0 v) (pow_nonneg (hF0 v) n)) h1
    calc _ = a v * F v ^ n * ((v - m) * (F v - F m)) := by ring
      _ ≤ 0 := h2
  have i1 : ∀ l, Integrable (fun v => m * (a v * F v ^ l)) P := fun l => (hw l).const_mul m
  have i2 : ∀ l, Integrable (fun v => v * (a v * F v ^ l) - m * (a v * F v ^ l)) P := fun l =>
    (hw' l).sub (i1 l)
  rw [integral_sub (i2 _) ((i2 _).const_mul _), integral_const_mul,
    integral_sub (hw' _) (i1 _), integral_sub (hw' _) (i1 _),
    integral_const_mul, integral_const_mul, hmD, sub_self, mul_zero, sub_zero] at key
  linarith

end Krishna.InterdependentValues
