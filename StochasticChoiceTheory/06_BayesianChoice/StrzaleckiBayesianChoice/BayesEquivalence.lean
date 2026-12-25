/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.BayesModel
import StrzaleckiRandomUtility.AxiomsBlockMarschak

/-!
# Random utility and average Bayesian learning are equivalent

Strzalecki, *Stochastic Choice Theory*, Section 5.1.4 (pp. 66-68): Proposition 5.4.

* The proof goes from (ii) to (i) directly: the Block-Marschak polynomials are linear in the choice
  probabilities, so they stay nonnegative if one averages over the states. This allows a different
  tie-breaker in every state.
* The book goes from (ii) to (iv) with the average distribution over posteriors and an average of
  the tie-breakers. This works if the tie-breakers do not depend on the state
  (`claim_5_1_unconditional`), but not in general: `proposition_5_4_step_printed_false`.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-- Each `ρ^s` in a Bayes representation is a random utility model, for a finite set `X`. -/
theorem BayesRep.hasRU [Finite X] {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {p : Measure S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {ρ : S → SCF X}
    (h : BayesRep p β q v ρ) (s : S) : HasRU (ρ s) := by
  obtain ⟨_, _, _, _, h1⟩ := h.choice s
  exact h1.hasRU

/-- **Averages of random utility models are random utility models**, for a finite set `X` and an
arbitrary distribution of states. -/
theorem hasRU_average [Finite X] {S : Type*} [MeasurableSpace S] {μ : Measure S} {ρs : S → SCF X}
    {ρ : SCF X} (ha : IsAverage μ ρs ρ) (h : ∀ s, HasRU (ρs s)) : HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  have := ha.isProb
  refine (blockMarschakAxiom_iff_hasRU ρ).1 fun A x hx => ?_
  have hint : ∀ B : Finset X, Integrable (fun s => (ρs s).P B x) μ := fun B =>
    Integrable.of_bound (ha.measurable B x).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((ρs s).nonneg B x)]
        exact (ρs s).le_one B x)
  have h1 : bmPolynomial ρ.P x A = ∫ s, bmPolynomial (ρs s).P x A ∂μ := by
    simp only [bmPolynomial]
    rw [integral_finsetSum _ fun B _ => (hint B).const_mul _]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [integral_const_mul, ha.prob_eq B x ((Finset.mem_filter.1 hB).2 hx)]
  rw [h1]
  exact integral_nonneg fun s => theorem_2_9 (h s) A x hx

/-- **Proposition 5.4, (ii) implies (i)** (Strzalecki, p. 67), for spaces of states and messages in
any universe. -/
theorem proposition_5_4_ii_i [Finite X] {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {p : Measure S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {ρs : S → SCF X}
    (h : BayesRep p β q v ρs) {μ : Measure S} {ρ : SCF X} (ha : IsAverage μ ρs ρ) : HasRU ρ :=
  hasRU_average ha fun s => h.hasRU s

/-- **Proposition 5.4, (iv) implies (i)** (Strzalecki, p. 67). -/
theorem proposition_5_4_iv_i [Finite X] {S : Type*} [MeasurableSpace S]
    {μ : Measure (ProbabilityMeasure S)} {v : X → S → ℝ} {ρ : SCF X} (h : PosteriorRep μ v ρ) :
    HasRU ρ := by
  obtain ⟨_, _, _, _, h1⟩ := h.choice
  exact h1.hasRU

/-- A tie-breaker that is never used: a random utility representation is one with any proper
tie-breaker. -/
theorem ruRep_tieBreakerRep [Finite X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → X → ℝ} {ρ : SCF X} (h : RURep P U ρ) :
    ∃ (Ψ : Type u) (_ : MeasurableSpace Ψ) (Q : Measure Ψ) (W : Ψ → X → ℝ),
      TieBreakerRep P Q U W ρ := h.uniformTieRep.exists_tieBreaker

/-- **Proposition 5.4, (i) implies (iii)** (Strzalecki, p. 67): the state is the utility of the
agent, who learns it perfectly. -/
theorem proposition_5_4_i_iii [Finite X] {ρ : SCF X} (h : HasRU ρ) :
    HasRationalExpectationsRep ρ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨w, ⟨h0, h1⟩, hρ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
  let S := CE.StochasticChoice.StrictUtility X
  let _ : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  let v : X → S → ℝ := fun x o => ((o x : ℕ) : ℝ)
  have hp := isProbabilityMeasure_finiteLaw h0 h1
  have hinj : ∀ (o : S) x y, v x o = v y o → x = y := fun o x y he =>
    o.injective (Fin.ext (Nat.cast_injective he))
  -- the choice of the agent in state `o`
  have hprop : ∀ o : S, IsProper (Measure.dirac o) fun (o' : S) x => v x o' := fun o =>
    isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun o' he => hxy (hinj o' x y he)
  have hr := fun o : S => ruRep_scfOfProper (Measure.dirac o) (fun (o' : S) x => v x o')
    measurable_from_top (hprop o)
  refine ⟨S, S, ⊤, ⊤, finiteLaw w, Kernel.id, Kernel.id, v,
    fun o => scfOfProper (Measure.dirac o) _ measurable_from_top (hprop o),
    ⟨hp, inferInstance, inferInstance, ?_, fun _ => measurable_from_top,
      fun _ => Integrable.of_finite, fun o => ?_⟩, hp, fun _ _ => measurable_from_top,
    fun A x hx => ?_⟩
  · exact isPosterior_id
  · have h2 : (fun (m : S) x => ∫ s', v x s' ∂(Kernel.id : Kernel S S) m) = fun m x => v x m := by
      funext m x
      rw [Kernel.id_apply, integral_dirac]
    rw [h2, Kernel.id_apply]
    exact ruRep_tieBreakerRep (hr o)
  · rw [hρ A trivial x hx, integral_finiteLaw ⟨h0, h1⟩, Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [(hr o).prob_eq A x hx, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_argmaxEvent measurable_from_top A x)]
    have h3 : o ∈ argmaxEvent (fun (o' : S) x => v x o') A x ↔ ∀ y ∈ A, o y ≤ o x :=
      forall₂_congr fun y _ => Nat.cast_le (α := ℝ)
    by_cases h4 : ∀ y ∈ A, o y ≤ o x
    · rw [ite_eq_left h4, Set.indicator_of_mem (h3.2 h4)]
      simp
    · rw [ite_eq_right h4, Set.indicator_of_notMem fun h => h4 (h3.1 h)]
      simp

/-- **Proposition 5.4, (i) implies (iv)** (Strzalecki, p. 67): the posterior is certain of the
utility. -/
theorem proposition_5_4_i_iv [Finite X] {ρ : SCF X} (h : HasRU ρ) : HasPosteriorRep ρ := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  let d : Ω → ProbabilityMeasure Ω := fun ω => ⟨Measure.dirac ω, inferInstance⟩
  have hd : Measurable d := Measure.measurable_dirac.subtype_mk
  have hUx : ∀ x, Measurable fun ω => U ω x := measurable_pi_iff.1 h.measurable
  have hK := isMarkovKernel_beliefKernel Ω
  have hV : Measurable fun (q : ProbabilityMeasure Ω) x => ∫ ω, U ω x ∂(q : Measure Ω) :=
    measurable_pi_iff.2 fun x =>
      ((hUx x).stronglyMeasurable.integral_kernel (κ := beliefKernel Ω)).measurable
  have hdU : ∀ ω x, ∫ ω', U ω' x ∂(d ω : Measure Ω) = U ω x := fun ω x =>
    integral_dirac' _ _ (hUx x).stronglyMeasurable
  refine ⟨Ω, m, P.map d, fun x ω => U ω x, hUx, fun x => ?_, ruRep_tieBreakerRep
    ⟨inferInstance, hV, fun A x hx => ?_⟩⟩
  · have h1 : MeasurableSet {q : ProbabilityMeasure Ω |
        Integrable (fun ω => U ω x) (q : Measure Ω)} :=
      ProbabilityTheory.measurableSet_integrable (κ := beliefKernel Ω)
        (hUx x).stronglyMeasurable
    refine (ae_map_iff hd.aemeasurable h1).2 (Filter.Eventually.of_forall fun ω => ?_)
    exact (integrable_const (U ω x)).congr (by
      refine (ae_eq_dirac' (hUx x)).symm.trans ?_
      exact Filter.EventuallyEq.rfl)
  · rw [map_measureReal_apply hd (measurableSet_argmaxEvent hV A x), h.prob_eq A x hx]
    congr 1
    ext ω
    simp only [argmaxEvent, Set.mem_ofPred_eq, Set.mem_preimage, hdU]

/-- **Proposition 5.4** (Strzalecki, p. 67): for a finite set `X` the following are equivalent:
(i) `ρ` has a random utility representation; (ii) `ρ ∼` average Bayes; (iii) `ρ ∼` average Bayes
with rational expectations; (iv) `ρ ∼` distribution over posteriors. -/
theorem proposition_5_4 [Finite X] (ρ : SCF X) :
    List.TFAE [HasRU ρ, HasAverageBayesRep ρ, HasRationalExpectationsRep ρ,
      HasPosteriorRep ρ] := by
  tfae_have 1 → 3 := proposition_5_4_i_iii
  tfae_have 3 → 2 := HasRationalExpectationsRep.hasAverageBayesRep
  tfae_have 2 → 1 := fun ⟨_, _, _, _, _, _, _, _, _, _, h, _, ha⟩ => proposition_5_4_ii_i h ha
  tfae_have 1 → 4 := proposition_5_4_i_iv
  tfae_have 4 → 1 := fun ⟨_, _, _, _, h⟩ => proposition_5_4_iv_i h
  tfae_finish

/-! ### Tie-breakers that depend on the state -/

/-- The utilities of the example `proposition_5_4_step_printed_false`: in state `0` the alternatives
`0` and `1` are equally good and better than `2`, in state `1` they are equally good and worse. -/
def stateTieUtility (x : Fin 3) (s : Fin 2) : ℝ :=
  if s = 0 then (if x = 2 then 0 else 1) else (if x = 2 then 1 else 0)

/-- The strict tie-breaking orders of the example: `0` over `1` in state `0`, and `1` over `0` in
state `1`. -/
def stateTieBreaker (s : Fin 2) (x : Fin 3) : ℝ :=
  if s = 0 then (if x = 0 then 1 else if x = 1 then 0 else -1)
    else (if x = 0 then 0 else if x = 1 then 1 else -1)

/-- **The step from (ii) to (iv) in the proof of Proposition 5.4 is false if the tie-breakers
depend on the state** (Strzalecki, p. 67). There is a Bayes representation with rational
expectations such that the average choice probabilities are not obtained from the average
distribution over posteriors `μ`, whatever tie-breaker is used, in particular not with an average
of the tie-breakers of the states. The proposition itself is true. -/
theorem proposition_5_4_step_printed_false :
    ∃ (p : Measure (Fin 2)) (β q : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel q)
      (ρs : Fin 2 → SCF (Fin 3)) (ρ : SCF (Fin 3)), BayesRep p β q stateTieUtility ρs ∧
        IsAverage p ρs ρ ∧ ¬ PosteriorRep ((β ∘ₘ p).map (posteriorBelief q)) stateTieUtility ρ := by
  classical
  let w : Fin 2 → ℝ := fun _ => 1 / 2
  have hw : w ∈ beliefSet (Fin 2) := ⟨fun _ => by norm_num [w], by norm_num [w]⟩
  have hp := isProbabilityMeasure_finiteLaw hw.1 hw.2
  have hWinj : ∀ s x y, stateTieBreaker s x = stateTieBreaker s y → x = y := by
    intro s x y
    fin_cases s <;> fin_cases x <;> fin_cases y <;> norm_num [stateTieBreaker]
  have hprop : ∀ s, IsProper (Measure.dirac PUnit.unit) fun (_ : PUnit.{1}) => stateTieBreaker s :=
    fun s => isProper_iff.2 fun x y hxy =>
      Filter.Eventually.of_forall fun _ he => hxy (hWinj s x y he)
  have hUm : Measurable fun (m : Fin 2) x => stateTieUtility x m := measurable_of_finite _
  choose ρs hρs using fun s => claim_1_6_gp_well_defined (Measure.dirac s)
    (Measure.dirac PUnit.unit) hUm (measurable_const (a := stateTieBreaker s)) (hprop s)
  have hid : (fun (m : Fin 2) x => ∫ s', stateTieUtility x s' ∂(Kernel.id : Kernel _ _) m) =
      fun m x => stateTieUtility x m := by
    funext m x
    rw [Kernel.id_apply, integral_dirac]
  have hval : ∀ s A x, x ∈ A → (ρs s).P A x =
      if x ∈ maximizers (fun x => stateTieUtility x s) A ∧
        ∀ y ∈ maximizers (fun x => stateTieUtility x s) A, stateTieBreaker s y ≤ stateTieBreaker s x
      then 1 else 0 := by
    intro s A x hx
    rw [(hρs s).prob_eq A x hx, real_tieEvent hUm measurable_const, integral_dirac]
    split_ifs with h
    · have h1 : {ψ : PUnit.{1} | (s, ψ) ∈ tieEvent (fun (m : Fin 2) x => stateTieUtility x m)
          (fun _ => stateTieBreaker s) A x} = Set.univ := Set.eq_univ_of_forall fun _ => h
      rw [h1, probReal_univ]
    · have h1 : {ψ : PUnit.{1} | (s, ψ) ∈ tieEvent (fun (m : Fin 2) x => stateTieUtility x m)
          (fun _ => stateTieBreaker s) A x} = ∅ := Set.eq_empty_of_forall_notMem fun _ => h
      rw [h1, measureReal_empty]
  let ρ : SCF (Fin 3) := SCF.mk' (fun A x => ∫ s, (ρs s).P A x ∂finiteLaw w)
    (fun A x _ => integral_nonneg fun s => (ρs s).nonneg A x) fun A hA => by
      rw [← integral_finsetSum _ fun x _ => Integrable.of_finite]
      simp only [(ρs _).sum_eq_one A hA, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hρ : ∀ A x, x ∈ A → ρ.P A x = 1 / 2 * (ρs 0).P A x + 1 / 2 * (ρs 1).P A x := by
    intro A x hx
    rw [SCF.mk'_apply hx, integral_finiteLaw hw, Fin.sum_univ_two]
  refine ⟨finiteLaw w, Kernel.id, Kernel.id, inferInstance, ρs, ρ, ⟨hp, inferInstance,
    inferInstance, ?_, fun _ => measurable_of_finite _, fun _ => Integrable.of_finite, fun s => ?_⟩,
    ⟨hp, fun _ _ => measurable_of_finite _, fun A x hx => SCF.mk'_apply hx⟩, ?_⟩
  · exact isPosterior_id
  · rw [hid, Kernel.id_apply]
    exact ⟨_, _, _, _, hρs s⟩
  · rintro ⟨-, -, Ψ, mΨ, Q, W, h⟩
    have := h.isProb_tie
    have hm := measurable_posteriorBelief (q := (Kernel.id : Kernel (Fin 2) (Fin 2)))
    -- the choice probabilities are averages over the two messages
    have hc : ∀ A x, x ∈ A → ρ.P A x =
        1 / 2 * Q.real {ψ | x ∈ maximizers (fun x => stateTieUtility x 0) A ∧
          ∀ y ∈ maximizers (fun x => stateTieUtility x 0) A, W ψ y ≤ W ψ x} +
        1 / 2 * Q.real {ψ | x ∈ maximizers (fun x => stateTieUtility x 1) A ∧
          ∀ y ∈ maximizers (fun x => stateTieUtility x 1) A, W ψ y ≤ W ψ x} := by
      intro A x hx
      have hg : Measurable fun r : ProbabilityMeasure (Fin 2) => Q.real {ψ | (r, ψ) ∈ tieEvent
          (fun (q : ProbabilityMeasure (Fin 2)) x => ∫ s, stateTieUtility x s ∂(q : Measure _))
            W A x} := (measurable_measure_prodMk_left
        (measurableSet_tieEvent h.measurable h.measurable_tie A x)).ennreal_toReal
      rw [h.prob_eq A x hx, real_tieEvent h.measurable h.measurable_tie,
        integral_map hm.aemeasurable hg.aestronglyMeasurable, Measure.id_comp,
        integral_finiteLaw hw, Fin.sum_univ_two]
      have h1 : ∀ m : Fin 2, (fun x => ∫ s, stateTieUtility x s ∂(posteriorBelief
          (Kernel.id : Kernel (Fin 2) (Fin 2)) m : Measure (Fin 2))) =
            fun x => stateTieUtility x m := fun m => congrFun hid m
      simp only [tieEvent, Set.mem_ofPred_eq, h1, w]
    have m0 : maximizers (fun x => stateTieUtility x 0) {0, 1} = {0, 1} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have m1 : maximizers (fun x => stateTieUtility x 1) {0, 1} = {0, 1} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have m2 : maximizers (fun x => stateTieUtility x 0) {0, 1, 2} = {0, 1} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have m3 : maximizers (fun x => stateTieUtility x 1) {0, 1, 2} = {2} := by
      ext x
      rw [mem_maximizers]
      fin_cases x <;> simp [stateTieUtility]
    have h1 := hρ {0, 1} 0 (by simp)
    have h2 := hρ {0, 1, 2} 0 (by simp)
    rw [hc _ _ (by simp), hval 0 _ _ (by simp), hval 1 _ _ (by simp), m0, m1] at h1
    rw [hc _ _ (by simp), hval 0 _ _ (by simp), hval 1 _ _ (by simp), m2, m3] at h2
    norm_num [stateTieBreaker] at h1 h2
    linarith

end Strzalecki.BayesianChoice
