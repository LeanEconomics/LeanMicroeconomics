/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiCitedResults.LuTheorem

/-!
# State-dependent stochastic choice and Bayes consistency

Strzalecki, *Stochastic Choice Theory*, Section 5.3.3 (pp. 76-77): Axiom 5.19, Condition 5.20 and
Proposition 5.21. The analyst observes a stochastic choice function `ρ s` over acts for every state
`s`, and the frequency `π` of the states. In every state Theorem 5.18 gives a distribution `μ s`
over posteriors. If tastes do not depend on the state and the posteriors are consistent with Bayes'
rule, then `ρ` comes from one experiment and one utility.

As in the book, the distributions `μ s` have finite support, and the conclusion holds modulo ties:
the probability that `f` is chosen lies between the probabilities that `f` is the unique best act
and that it is a best act.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z M : Type*}

/-- A **state-dependent stochastic choice function** over acts: one stochastic choice function for
every state (Strzalecki, p. 76). -/
abbrev StateSCF (S Z : Type*) := S → SCF (Act S Z)

/-- **Axiom 5.19, State-Independence of Tastes** (Strzalecki, p. 77): on menus of constant acts the
stochastic choice functions of all states are the same. -/
def StateIndependentTastes (ρ : StateSCF S Z) : Prop :=
  ∀ s s' : S, ∀ A : Finset (Act S Z), (∀ f ∈ A, ∃ p, f = constAct S p) →
    ∀ f ∈ A, (ρ s).P A f = (ρ s').P A f

variable [Fintype S]

/-- **Condition 5.20, Bayes Consistency** (Strzalecki, p. 77): for every state `s` and every belief
`q` in the support of at least one of the distributions `μ t`, Bayes' rule with the prior `π`, for
the message `q`, gives the belief `q`. For distributions with finite support `q` is in the support
iff it has positive probability. -/
def BayesConsistent (π₀ : S → ℝ) (μ : S → Measure (beliefSet S)) : Prop :=
  ∀ s : S, ∀ q : beliefSet S, (∃ t, 0 < (μ t).real {q}) →
    π₀ s * (μ s).real {q} / ∑ s', π₀ s' * (μ s').real {q} = q.1 s

variable [Fintype M] in
open Classical in
/-- A **Bayes representation of state-dependent choice over acts, modulo ties**, the conclusion of
Proposition 5.21 (Strzalecki, p. 77; compare Definition 5.1): `β` is an experiment, and in state `s`
the probability that `f` is chosen from `A` is the probability `β_s` of the messages `m` for which
`f` maximizes the expected utility at the Bayesian posterior `q_m`, up to messages with ties. -/
structure BayesActRep (π₀ : S → ℝ) (β : S → M → ℝ) (v : Z → ℝ) (ρ : StateSCF S Z) : Prop where
  experiment : IsExperiment β
  nonconst : ∃ x y, v x < v y
  lower : ∀ s, ∀ A : Finset (Act S Z), ∀ f ∈ A,
    ∑ m with ∀ g ∈ A, g ≠ f → aaValue v (posterior π₀ β m) g < aaValue v (posterior π₀ β m) f,
      β s m ≤ (ρ s).P A f
  upper : ∀ s, ∀ A : Finset (Act S Z), ∀ f ∈ A, (ρ s).P A f ≤
    ∑ m with ∀ g ∈ A, aaValue v (posterior π₀ β m) g ≤ aaValue v (posterior π₀ β m) f, β s m

/-! ### Measures with finite support -/

theorem measureReal_eq_sum_of_support {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {μ : Measure E} [IsFiniteMeasure μ] {F : Finset E} (hF : μ (F : Set E)ᶜ = 0) (B : Set E)
    [DecidablePred (· ∈ B)] : μ.real B = ∑ q : F with q.1 ∈ B, μ.real {q.1} := by
  classical
  have h1 : μ.real B = μ.real ((F.filter (· ∈ B) : Finset E) : Set E) := by
    refine measureReal_congr ?_
    have h2 : ∀ᵐ q ∂μ, q ∈ (F : Set E) := ae_iff.2 hF
    filter_upwards [h2] with q hq
    refine propext ⟨fun h => ?_, fun h => (Finset.mem_filter.1 h).2⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hq, h⟩)
  rw [h1, ← sum_measureReal_singleton, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_coe_sort F fun q => if q ∈ B then μ.real {q} else 0]

/-- The law of the belief `q m` if the message `m` has probability `w m`. -/
noncomputable def messageLaw [Fintype M] (w : M → ℝ) (q : M → beliefSet S) :
    Measure (beliefSet S) := ∑ m, ENNReal.ofReal (w m) • Measure.dirac (q m)

theorem messageLaw_apply [Fintype M] {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (q : M → beliefSet S)
    {B : Set (beliefSet S)} [DecidablePred fun m => q m ∈ B] (hB : MeasurableSet B) :
    messageLaw w q B = ENNReal.ofReal (∑ m with q m ∈ B, w m) := by
  rw [Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg fun m _ => by
    split_ifs
    exacts [hw m, le_rfl]]
  simp only [messageLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Measure.dirac_apply' _ hB]
  by_cases h : q m ∈ B
  · rw [Set.indicator_of_mem h, ite_eq_left h, Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem h, ite_eq_right h, mul_zero, ENNReal.ofReal_zero]

theorem messageLaw_real [Fintype M] {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (q : M → beliefSet S)
    {B : Set (beliefSet S)} [DecidablePred fun m => q m ∈ B] (hB : MeasurableSet B) :
    (messageLaw w q).real B = ∑ m with q m ∈ B, w m := by
  rw [measureReal_def, messageLaw_apply hw q hB, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun m _ => hw m

theorem isProbabilityMeasure_messageLaw [Fintype M] {w : M → ℝ} (hw : w ∈ beliefSet M)
    (q : M → beliefSet S) : IsProbabilityMeasure (messageLaw w q) := ⟨by
  classical
  rw [messageLaw_apply hw.1 q MeasurableSet.univ]
  simp [hw.2]⟩

/-- The integral of a function with respect to the law of a belief. -/
theorem integral_messageLaw [Fintype M] {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (q : M → beliefSet S)
    (φ : beliefSet S → ℝ) : ∫ x, φ x ∂messageLaw w q = ∑ m, w m * φ (q m) := by
  rw [messageLaw, integral_finsetSum_measure fun m _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw m), smul_eq_mul]

/-! ### Proposition 5.21 -/

/-- If `p` is chosen for sure over `q`, its expected utility is not lower. -/
theorem AARep.le_of_one [Nonempty S] [DecidableEq (Act S Z)] {v : Z → ℝ}
    {μ : Measure (beliefSet S)} {ρ : SCF (Act S Z)} (h : AARep v μ ρ) {p q : Lottery Z}
    (hpq : ρ.P {constAct S p, constAct S q} (constAct S p) = 1) : EU v q ≤ EU v p := by
  by_contra hn
  push Not at hn
  have h2 := h.constant_one hn
  rw [Finset.pair_comm] at h2
  have hne : constAct S q ≠ constAct S p := constAct_injective.ne fun e => hn.ne (by rw [e])
  have h3 := prob_eq_zero_of_one ρ (by simp) (by simp) hne hpq
  rw [h2] at h3
  exact one_ne_zero h3

/-- By Axiom 5.19 one utility can be used in all states. -/
theorem StateIndependentTastes.common_utility {ρ : StateSCF S Z}
    (h : StateIndependentTastes ρ) {μ : S → Measure (beliefSet S)}
    (hμ : ∀ s, ∃ v, AARep v (μ s) (ρ s)) (s₀ : S) : ∃ v, ∀ s, AARep v (μ s) (ρ s) := by
  classical
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨v, hv⟩ := hμ s₀
  refine ⟨v, fun s => ?_⟩
  obtain ⟨u, hu⟩ := hμ s
  obtain ⟨a, ha, b, hab⟩ := exists_affine_of_not_opposite (v' := v) hu.nonconst fun p q hpq => by
    refine hv.le_of_one ?_
    rw [← hu.constant_one hpq]
    refine h s₀ s _ (fun f hf => ?_) _ (by simp)
    rcases Finset.mem_insert.1 hf with rfl | hf
    exacts [⟨p, rfl⟩, ⟨q, Finset.mem_singleton.1 hf⟩]
  refine hu.affine (lt_of_le_of_ne ha fun e => ?_) hab
  obtain ⟨x, y, hxy⟩ := hv.nonconst
  rw [hab, hab, ← e, zero_mul, zero_mul] at hxy
  exact lt_irrefl _ hxy

/-- **Proposition 5.21 for given distributions over posteriors** (Strzalecki, p. 77): if in every
state `s` the stochastic choice function `ρ s` has an Anscombe-Aumann representation modulo ties
with the distribution `μ s`, all `μ s` are concentrated on the finite set `F`, tastes do not depend
on the state and Bayes Consistency holds, then the experiment whose messages are the beliefs in `F`,
with `β(q|s) = μ_s(q)`, and one utility represent `ρ`. -/
theorem proposition_5_21_rep [Nonempty S] {π₀ : S → ℝ} {ρ : StateSCF S Z}
    {μ : S → Measure (beliefSet S)} (hμ : ∀ s, ∃ v, AARep v (μ s) (ρ s)) {F : Finset (beliefSet S)}
    (hF : ∀ s, μ s (F : Set (beliefSet S))ᶜ = 0) (h1 : StateIndependentTastes ρ)
    (h2 : BayesConsistent π₀ μ) :
    ∃ v : Z → ℝ, BayesActRep π₀ (fun s (q : F) => (μ s).real {q.1}) v ρ := by
  classical
  obtain ⟨v, hv⟩ := h1.common_utility hμ (Classical.arbitrary S)
  have hp := fun s => (hv s).prob
  -- the posterior after the message `q` is `q`
  have hpost : ∀ (q : F) (t : S), (μ t).real {q.1} ≠ 0 →
      posterior π₀ (fun s (q : F) => (μ s).real {q.1}) q = q.1.1 := by
    intro q t ht
    have h3 := fun s => h2 s q.1 ⟨t, lt_of_le_of_ne measureReal_nonneg (Ne.symm ht)⟩
    have h4 : messageProb π₀ (fun s (q : F) => (μ s).real {q.1}) q ≠ 0 := by
      intro h0
      have h5 : ∀ s, q.1.1 s = 0 := fun s => by
        rw [← h3 s]
        change _ / messageProb π₀ (fun s (q : F) => (μ s).real {q.1}) q = 0
        rw [h0, div_zero]
      have h6 := q.1.2.2
      simp only [h5, Finset.sum_const_zero] at h6
      exact zero_ne_one h6
    funext s
    rw [posterior, ite_eq_right h4]
    exact h3 s
  refine ⟨v, fun s => ⟨fun q => measureReal_nonneg, ?_⟩, (hv (Classical.arbitrary S)).nonconst,
    fun s A f hf => ?_, fun s A f hf => ?_⟩
  · have h3 := measureReal_eq_sum_of_support (hF s) Set.univ
    rw [probReal_univ] at h3
    simpa using h3.symm
  · refine le_trans (le_of_eq ?_) ((hv s).lower A f hf)
    rw [measureReal_eq_sum_of_support (hF s), Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : (μ s).real {q.1} = 0
    · simp only [h0, ite_self]
    · refine if_congr ?_ rfl rfl
      rw [hpost q s h0]
      exact Iff.rfl
  · refine ((hv s).upper A f hf).trans (le_of_eq ?_)
    rw [measureReal_eq_sum_of_support (hF s), Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : (μ s).real {q.1} = 0
    · simp only [h0, ite_self]
    · refine if_congr ?_ rfl rfl
      rw [hpost q s h0]
      exact Iff.rfl

/-- **Proposition 5.21** (Strzalecki, p. 77), for a finite set of prizes with at least two elements:
suppose that `ρ s` satisfies the axioms of Theorem 5.18 in every state (with Mixture Continuity), so
that there are unique distributions `μ s` over posteriors. If they have finite support and Axiom
5.19 and Condition 5.20 hold, then there are an experiment `β` with finitely many messages and a
utility `v` that represent `ρ` modulo ties, with the Bayesian posteriors for the prior `π₀`. -/
theorem proposition_5_21 [Nonempty S] [Fintype Z] [Nontrivial Z] {ρ : StateSCF S Z}
    (h : ∀ s, LuAxioms (ρ s)) : ∃ μ : S → Measure (beliefSet S),
      (∀ s, ∃ v, AARep v (μ s) (ρ s)) ∧
      (∀ μ' : S → Measure (beliefSet S), (∀ s, ∃ v, AARep v (μ' s) (ρ s)) → μ' = μ) ∧
      ∀ π₀ : S → ℝ, (∃ F : Finset (beliefSet S), ∀ s, μ s (F : Set (beliefSet S))ᶜ = 0) →
        StateIndependentTastes ρ → BayesConsistent π₀ μ →
          ∃ (F : Finset (beliefSet S)) (β : S → F → ℝ) (v : Z → ℝ), BayesActRep π₀ β v ρ := by
  choose v μ hμ using fun s => theorem_5_18_sufficiency (h s)
  refine ⟨μ, fun s => ⟨v s, hμ s⟩, fun μ' h' => funext fun s => ?_, fun π₀ ⟨F, hF⟩ h1 h2 => ?_⟩
  · obtain ⟨v', hv'⟩ := h' s
    exact (theorem_5_18_unique (hμ s) hv').1
  · exact ⟨F, _, proposition_5_21_rep (fun s => ⟨v s, hμ s⟩) hF h1 h2⟩

/-! ### The converse -/

/-- The distribution over posteriors in state `s` for the prior `π₀` and the experiment `β`. -/
noncomputable def posteriorLaw [Fintype M] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S) {β : S → M → ℝ}
    (hβ : IsExperiment β) (s : S) : Measure (beliefSet S) :=
  messageLaw (β s) fun m => ⟨posterior π₀ β m, posterior_mem hπ fun t => (hβ t).1 m⟩

/-- **Bayes Consistency is necessary**: the distributions over posteriors of an experiment satisfy
Condition 5.20 if the prior has full support. -/
theorem condition_5_20_necessary [Fintype M] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S)
    (h0 : ∀ s, 0 < π₀ s) {β : S → M → ℝ} (hβ : IsExperiment β) :
    BayesConsistent π₀ (posteriorLaw hπ hβ) := by
  classical
  intro s q ⟨t, ht⟩
  let Q : M → beliefSet S := fun m => ⟨posterior π₀ β m, posterior_mem hπ fun t => (hβ t).1 m⟩
  have h1 : ∀ s, (posteriorLaw hπ hβ s).real {q} = ∑ m with Q m ∈ ({q} : Set (beliefSet S)),
      β s m := fun s => messageLaw_real (hβ s).1 Q (measurableSet_singleton q)
  have h2 : ∑ s', π₀ s' * (posteriorLaw hπ hβ s').real {q} =
      ∑ m with Q m ∈ ({q} : Set (beliefSet S)), messageProb π₀ β m := by
    simp only [h1, Finset.mul_sum, messageProb]
    exact Finset.sum_comm
  have h3 : π₀ s * (posteriorLaw hπ hβ s).real {q} =
      (∑ m with Q m ∈ ({q} : Set (beliefSet S)), messageProb π₀ β m) * q.1 s := by
    rw [h1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h4 : Q m = q := (Finset.mem_filter.1 hm).2
    rw [← h4]
    exact (messageProb_mul_posterior hπ.1 (fun t => (hβ t).1 m) s).symm
  have h5 : 0 < ∑ s', π₀ s' * (posteriorLaw hπ hβ s').real {q} :=
    Finset.sum_pos' (fun s' _ => mul_nonneg (h0 s').le measureReal_nonneg)
      ⟨t, Finset.mem_univ t, mul_pos (h0 t) ht⟩
  rw [h3, ← h2, mul_div_assoc, mul_comm, div_mul_cancel₀ _ h5.ne']

/-- **The hypotheses of Proposition 5.21 are satisfied by every experiment**: for a prior with full
support, an experiment and a nonconstant utility there are stochastic choice functions that satisfy
the axioms in every state, Axiom 5.19 and Condition 5.20, with distributions over posteriors with
finite support. -/
theorem proposition_5_21_converse [Fintype M] [Fintype Z] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S)
    (h0 : ∀ s, 0 < π₀ s) {β : S → M → ℝ} (hβ : IsExperiment β) {v : Z → ℝ}
    (hv : ∃ x y, v x < v y) : ∃ ρ : StateSCF S Z, (∀ s, LuAxioms (ρ s)) ∧
      (∀ s, AARep v (posteriorLaw hπ hβ s) (ρ s)) ∧ StateIndependentTastes ρ ∧
      BayesConsistent π₀ (posteriorLaw hπ hβ) ∧
      ∃ F : Finset (beliefSet S), ∀ s, posteriorLaw hπ hβ s (F : Set (beliefSet S))ᶜ = 0 := by
  classical
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simpa using hπ.2
  obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
  have hp : ∀ s, IsProbabilityMeasure (posteriorLaw hπ hβ s) := fun s =>
    isProbabilityMeasure_messageLaw (hβ s) _
  choose ρ hρ using fun s => exists_aaTieRep_of_tie hv (posteriorLaw hπ hβ s) hτ
  refine ⟨ρ, fun s => theorem_5_18_necessity (hρ s), fun s => (hρ s).aaRep,
    fun s s' A hA f hf => ?_, condition_5_20_necessary hπ h0 hβ,
    Finset.univ.image fun m => ⟨posterior π₀ β m, posterior_mem hπ fun t => (hβ t).1 m⟩,
    fun s => ?_⟩
  · rw [(hρ s).constant_eq hA hf ⟨π₀, hπ⟩, (hρ s').constant_eq hA hf ⟨π₀, hπ⟩]
  · rw [posteriorLaw, messageLaw_apply (hβ s).1 _ (Finset.measurableSet _).compl]
    simp

/-- **Bayes representations exist**: for a prior with full support, every experiment and every
nonconstant utility there is a state-dependent stochastic choice function with the conclusion of
Proposition 5.21. -/
theorem exists_bayesActRep [Fintype M] [Finite Z] {π₀ : S → ℝ} (hπ : π₀ ∈ beliefSet S)
    (h0 : ∀ s, 0 < π₀ s) {β : S → M → ℝ} (hβ : IsExperiment β) {v : Z → ℝ}
    (hv : ∃ x y, v x < v y) : ∃ (ρ : StateSCF S Z) (F : Finset (beliefSet S)) (u : Z → ℝ),
      BayesActRep π₀ (fun s (q : F) => (posteriorLaw hπ hβ s).real {q.1}) u ρ := by
  have := Fintype.ofFinite Z
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simpa using hπ.2
  obtain ⟨ρ, -, h1, h2, h3, F, hF⟩ := proposition_5_21_converse hπ h0 hβ hv
  obtain ⟨u, hu⟩ := proposition_5_21_rep (fun s => ⟨v, h1 s⟩) hF h2 h3
  exact ⟨ρ, F, u, hu⟩

end Strzalecki.CitedResults
