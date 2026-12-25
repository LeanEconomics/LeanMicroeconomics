/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.BayesModel

/-!
# Action recommendations and Obedience

Strzalecki, *Stochastic Choice Theory*, Section 5.1.5 and Appendix A.5.1 (pp. 68-69, 170-171): the
revealed posterior, Condition 5.5 (Obedience) and Proposition 5.6, for one fixed menu `A`.

* `r s x` are the choice probabilities `ρ^s(x, A)`; as an experiment with messages `x` they have the
  posterior `posterior p r x`, the revealed posterior of the book.
* As the book says, ties have to be broken depending on the message. In `BayesMenuRep` the agent
  uses a behavioral strategy `σ` that puts weight only on optimal actions, with probability one in
  every state. The strategy cannot depend on the state, which the agent does not know: with
  tie-breakers that depend on the state Obedience can fail (`proposition_5_6_state_ties`).
* Proposition 5.6 needs a prior with full support (`proposition_5_6_printed_false`), or equality of
  the choice probabilities only in states of positive probability (`proposition_5_6_support`).
* The messages in a Bayes representation are arbitrary; the set of states is finite, as in the book.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-! ### Obedience -/

/-- **Condition 5.5, Obedience** (Strzalecki, p. 68), for the choice probabilities
`r s x = ρ^s(x, A)`: if `x` is chosen with positive probability, then it is optimal in `A` at the
revealed posterior. Also called no improving action switches. -/
def Obedience {S : Type*} [Fintype S] (p : S → ℝ) (v : X → S → ℝ) (A : Finset X)
    (r : S → X → ℝ) : Prop :=
  ∀ x ∈ A, 0 < messageProb p r x → ∀ y ∈ A,
    expectedUtility v (posterior p r x) y ≤ expectedUtility v (posterior p r x) x

/-- Condition 5.5 with a maximum, as printed: `E_{q̂} v(x) = max_{y ∈ A} E_{q̂} v(y)`. -/
theorem obedience_iff_max {S : Type*} [Fintype S] (p : S → ℝ) (v : X → S → ℝ) (A : Finset X)
    (r : S → X → ℝ) : Obedience p v A r ↔ ∀ x, ∀ hx : x ∈ A, 0 < messageProb p r x →
      expectedUtility v (posterior p r x) x = menuValue v A ⟨x, hx⟩ (posterior p r x) :=
  forall₂_congr fun _ hx => imp_congr_right fun _ =>
    (expectedUtility_eq_menuValue_iff v hx _).symm

/-- Obedience in terms of the joint distribution of states and actions, without division. -/
theorem obedience_iff_joint {S : Type*} [Fintype S] {p : S → ℝ} (hp : ∀ s, 0 ≤ p s)
    (v : X → S → ℝ) {A : Finset X} {r : S → X → ℝ} (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x) :
    Obedience p v A r ↔ ∀ x ∈ A, ∀ y ∈ A,
      ∑ s, p s * r s x * v y s ≤ ∑ s, p s * r s x * v x s := by
  refine forall₂_congr fun x hx => ?_
  have h0 : ∀ s, 0 ≤ r s x := fun s => hr s x hx
  have h : ∀ y, messageProb p r x * expectedUtility v (posterior p r x) y =
      ∑ s, p s * r s x * v y s := by
    intro y
    rw [expectedUtility, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, messageProb_mul_posterior hp h0]
  constructor
  · intro h1 y hy
    rw [← h, ← h]
    rcases (messageProb_nonneg hp h0).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h1 h2 y hy) h2.le
  · intro h1 h2 y hy
    have h3 := h1 y hy
    rw [← h, ← h] at h3
    exact le_of_mul_le_mul_left h3 h2

/-! ### Bayes representations on one menu -/

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] (p : Measure S)
    (β : Kernel S M) (q : Kernel M S) (v : X → S → ℝ) (A : Finset X) (σ : M → X → ℝ)
    (r : S → X → ℝ) in
/-- **A Bayes representation on the fixed menu `A`** with message-dependent tie-breaking
(Strzalecki, pp. 68-69): after the message `m` the agent chooses `x` with probability `σ m x`, and
in every state it has probability one that only optimal alternatives are chosen. The numbers
`r s x`, `x ∈ A`, are the choice probabilities in the state `s`. -/
structure BayesMenuRep : Prop where
  prior : IsProbabilityMeasure p
  experiment : IsMarkovKernel β
  markov : IsMarkovKernel q
  posterior : IsPosterior p β q
  measurable : ∀ x ∈ A, Measurable (v x)
  integrable : ∀ x ∈ A, Integrable (v x) p
  measurable_strategy : ∀ x ∈ A, Measurable fun m => σ m x
  nonneg : ∀ m, ∀ x ∈ A, 0 ≤ σ m x
  sum_eq_one : ∀ m, ∑ x ∈ A, σ m x = 1
  optimal : ∀ s, ∀ x ∈ A, ∀ y ∈ A, ∀ᵐ m ∂β s, 0 < σ m x →
    ∫ s', v y s' ∂q m ≤ ∫ s', v x s' ∂q m
  choice : ∀ s, ∀ x ∈ A, r s x = ∫ m, σ m x ∂β s

/-- The choice probabilities `r` on the menu `A` have a Bayes representation with the given prior
and the given utility (Proposition 5.6), for some space of messages. -/
def HasBayesMenuRep {S : Type*} [MeasurableSpace S] (p : Measure S) (v : X → S → ℝ) (A : Finset X)
    (r : S → X → ℝ) : Prop := ∃ (M : Type u) (_ : MeasurableSpace M) (β : Kernel S M)
  (q : Kernel M S) (σ : M → X → ℝ), BayesMenuRep p β q v A σ r

/-- **A tie-breaker that is the same in all states gives a representation on every menu**: a Bayes
representation in the sense of Definition 5.1 with a common tie-breaker is one in the sense of this
module. -/
theorem bayesMenuRep_of_common {S M : Type*} [MeasurableSpace S] [MeasurableSpace M]
    {p : Measure S} {β : Kernel S M} {q : Kernel M S} {v : X → S → ℝ} {ρ : S → SCF X}
    (h : BayesRep p β q v ρ) {Ψ : Type*} [MeasurableSpace Ψ] {Q : Measure Ψ} {W : Ψ → X → ℝ}
    (hc : ∀ s, TieBreakerRep (β s) Q (fun m x => ∫ s', v x s' ∂q m) W (ρ s)) {A : Finset X}
    (hA : A.Nonempty) : BayesMenuRep p β q v A
      (fun m x => Q.real {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', v x s' ∂q m) W A x})
      fun s x => (ρ s).P A x := by
  classical
  have := h.prior
  have := h.experiment
  have hne : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 : p Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.2 hn, measure_empty]
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have h0 := hc hne.some
  have := h0.isProb_tie
  refine ⟨h.prior, h.experiment, h.markov, h.posterior, fun x _ => h.measurable x,
    fun x _ => h.integrable x, fun x _ => ?_, fun _ _ _ => measureReal_nonneg, fun m => ?_,
    fun s x _ y hy => Filter.Eventually.of_forall fun m hm => ?_, fun s x hx => ?_⟩
  · exact (measurable_measure_prodMk_left
      (measurableSet_tieEvent h0.measurable h0.measurable_tie A x)).ennreal_toReal
  · set u : X → ℝ := fun x => ∫ s', v x s' ∂q m with hu
    have hsub : maximizers u A ⊆ A := fun x hx => (mem_maximizers.1 hx).1
    rw [← h0.proper.sum_real_argmaxEvent h0.measurable_tie (maximizers_nonempty u hA),
      ← Finset.sum_subset hsub fun x _ hx => ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      congr 1
      ext ψ
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    · have h2 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', v x s' ∂q m) W A x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ψ hψ => hx hψ.1
      rw [h2, measureReal_empty]
  · by_contra hn
    have h2 : {ψ | (m, ψ) ∈ tieEvent (fun m x => ∫ s', v x s' ∂q m) W A x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ψ hψ => hn ((mem_maximizers.1 hψ.1).2 y hy)
    rw [h2, measureReal_empty] at hm
    exact lt_irrefl _ hm
  · exact ((hc s).prob_eq A x hx).trans (real_tieEvent (hc s).measurable h0.measurable_tie A x)

variable {S M : Type*} [MeasurableSpace S] [MeasurableSpace M] {p : Measure S} {β : Kernel S M}
  {q : Kernel M S} {v : X → S → ℝ} {A : Finset X} {σ : M → X → ℝ} {r : S → X → ℝ}

/-- Mixed actions are probabilities. -/
theorem BayesMenuRep.strategy_le_one (h : BayesMenuRep p β q v A σ r) (m : M) {x : X}
    (hx : x ∈ A) : σ m x ≤ 1 := by
  rw [← h.sum_eq_one m]
  exact Finset.single_le_sum (fun y hy => h.nonneg m y hy) hx

/-- The expected payoff on the event that `x` is chosen: computed with the state-dependent choice
probabilities, or with the posteriors of the agent. -/
theorem BayesMenuRep.integral_choice (h : BayesMenuRep p β q v A σ r) {x : X} (hx : x ∈ A)
    {f : S → ℝ} (hf : Integrable f p) :
    ∫ s, r s x * f s ∂p = ∫ m, σ m x * ∫ s, f s ∂q m ∂(β ∘ₘ p) := by
  have := h.prior
  have := h.experiment
  have := h.markov
  have h1 : Integrable (Function.uncurry fun s m => σ m x * f s) (p ⊗ₘ β) :=
    (integrable_uncurry_fst (β := β) hf).bdd_mul
      ((h.measurable_strategy x hx).comp measurable_snd).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ x hx)]
        exact h.strategy_le_one _ hx)
  have h2 := h.posterior.integral_eq h1
  simp only [integral_const_mul, integral_mul_const] at h2
  rw [← h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
    dsimp only
    rw [h.choice s x hx])

/-- With probability one only optimal alternatives are chosen. -/
theorem BayesMenuRep.ae_optimal (h : BayesMenuRep p β q v A σ r) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) : ∀ᵐ m ∂(β ∘ₘ p), 0 < σ m x → ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m := by
  have hm : ∀ z ∈ A, Measurable fun m => ∫ s, v z s ∂q m := fun z hz =>
    ((h.measurable z hz).stronglyMeasurable.integral_kernel (κ := q)).measurable
  refine Measure.ae_comp_of_ae_ae ?_ (Filter.Eventually.of_forall fun s => h.optimal s x hx y hy)
  have h1 : {m | 0 < σ m x → ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m} =
      {m | 0 < σ m x}ᶜ ∪ {m | ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m} := by
    ext m
    exact imp_iff_not_or
  rw [h1]
  exact (measurableSet_lt measurable_const (h.measurable_strategy x hx)).compl.union
    (measurableSet_le (hm y hy) (hm x hx))

/-- **Bayes implies Obedience** (Appendix A.5.1, p. 170), for arbitrary states and messages: on the
event that `x` is chosen, no other alternative gives a higher expected payoff. -/
theorem BayesMenuRep.obedience_integral (h : BayesMenuRep p β q v A σ r) {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) : ∫ s, r s x * v y s ∂p ≤ ∫ s, r s x * v x s ∂p := by
  have := h.prior
  have := h.experiment
  have := h.markov
  have hint : ∀ z ∈ A, Integrable (fun m => σ m x * ∫ s, v z s ∂q m) (β ∘ₘ p) := by
    intro z hz
    refine (h.posterior.integrable_expectation (h.measurable z hz) (h.integrable z hz)).bdd_mul
      (h.measurable_strategy x hx).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ x hx)]
    exact h.strategy_le_one _ hx
  rw [h.integral_choice hx (h.integrable y hy), h.integral_choice hx (h.integrable x hx)]
  refine integral_mono_ae (hint y hy) (hint x hx) ?_
  filter_upwards [h.ae_optimal hx hy] with m hm
  rcases (h.nonneg m x hx).eq_or_lt with h1 | h1
  · rw [← h1, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hm h1) h1.le

/-! ### Proposition 5.6 -/

/-- Almost every point of a law on a finite set has positive weight. -/
theorem ae_finiteLaw {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {w : T → ℝ} (hw : w ∈ beliefSet T) {P : T → Prop} (h : ∀ t, 0 < w t → P t) :
    ∀ᵐ t ∂finiteLaw w, P t := by
  classical
  have := isProbabilityMeasure_finiteLaw hw.1 hw.2
  refine measure_mono_null (t := {t | w t = 0}) (fun t ht => ?_) ?_
  · by_contra hn
    exact ht (h t (lt_of_le_of_ne (hw.1 t) (Ne.symm hn)))
  · refine (measureReal_eq_zero_iff).1 ?_
    rw [finiteLaw_real hw.1]
    exact Finset.sum_eq_zero fun t ht => (Finset.mem_filter.1 ht).2

variable [Fintype S] [MeasurableSingletonClass S] {p₀ : S → ℝ}

/-- **Obedience implies Bayes** (Appendix A.5.1, p. 171): the messages are the actions of the menu,
the experiment is the stochastic choice function itself, and the agent follows the recommendation.
It is enough that every action that is chosen in some state is chosen with positive probability
ex ante. -/
theorem hasBayesMenuRep_of_obedience (hp : p₀ ∈ beliefSet S) (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x)
    (h1 : ∀ s, ∑ x ∈ A, r s x = 1) (hpos : ∀ s, ∀ x ∈ A, 0 < r s x → 0 < messageProb p₀ r x)
    (h : Obedience p₀ v A r) : HasBayesMenuRep (finiteLaw p₀) v A r := by
  classical
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let b : S → A → ℝ := fun s x => r s x
  have hb : IsExperiment b := fun s => ⟨fun x => hr s x x.2, by
    rw [← h1 s]
    exact Finset.sum_coe_sort A (r s)⟩
  have hq : ∀ x : A, posterior p₀ b x ∈ beliefSet S := fun x =>
    posterior_mem hp fun s => (hb s).1 x
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  have hE : ∀ (x : A) y, ∫ s, v y s ∂experimentKernel (posterior p₀ b) x =
      expectedUtility v (posterior p₀ r x) y := fun x y => integral_finiteLaw (hq x) _
  refine ⟨A, ⊤, experimentKernel b, experimentKernel (posterior p₀ b),
    fun m x => if x = m then 1 else 0, hpr, isMarkovKernel_experimentKernel hb,
    isMarkovKernel_experimentKernel hq, isPosterior_finite hp hb, fun _ _ => measurable_of_finite _,
    fun _ _ => Integrable.of_finite, fun _ _ => measurable_from_top, fun m x _ => ?_, fun m => ?_,
    fun s x _ y hy => ae_finiteLaw (hb s) fun m hm hx => ?_, fun s x hx => ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Finset.sum_ite_eq' A, ite_eq_left m.2]
  · have h2 : x = m := by
      by_contra hn
      rw [ite_eq_right hn] at hx
      exact lt_irrefl _ hx
    rw [hE, hE, h2]
    exact h m m.2 (hpos s m m.2 hm) y hy
  · rw [experimentKernel_apply, integral_finiteLaw (hb s)]
    simp only [b]
    rw [Finset.sum_coe_sort A fun m => r s m * if x = m then 1 else 0]
    simp [hx]

/-- **Bayes implies Obedience** (Appendix A.5.1, p. 170), for a finite set of states and every prior
and every space of messages. -/
theorem BayesMenuRep.obedience (hp : p₀ ∈ beliefSet S)
    (h : BayesMenuRep (finiteLaw p₀) β q v A σ r) : Obedience p₀ v A r := by
  have hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x := fun s x hx => by
    rw [h.choice s x hx]
    exact integral_nonneg fun m => h.nonneg m x hx
  refine (obedience_iff_joint hp.1 v hr).2 fun x hx y hy => ?_
  have h1 := h.obedience_integral hx hy
  rw [integral_finiteLaw hp, integral_finiteLaw hp] at h1
  simpa only [mul_assoc] using h1

/-- **Proposition 5.6** (Strzalecki, p. 69): let `S` be finite and let the prior `p`, with full
support, and the utility `v` be given. For a fixed menu `A` the choice probabilities `ρ^s(·, A)`
have a Bayes representation, with message-dependent tie-breaking, if and only if Obedience holds. -/
theorem proposition_5_6 (hp : p₀ ∈ beliefSet S) (hp0 : ∀ s, 0 < p₀ s)
    (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x) (h1 : ∀ s, ∑ x ∈ A, r s x = 1) :
    HasBayesMenuRep (finiteLaw p₀) v A r ↔ Obedience p₀ v A r := by
  refine ⟨fun ⟨_, _, _, _, _, h⟩ => h.obedience hp, hasBayesMenuRep_of_obedience hp hr h1 ?_⟩
  intro s x hx h
  exact Finset.sum_pos' (fun s _ => mul_nonneg (hp.1 s) (hr s x hx))
    ⟨s, Finset.mem_univ s, mul_pos (hp0 s) h⟩

/-- **Proposition 5.6 for an arbitrary prior**: Obedience holds if and only if some choice
probabilities with a Bayes representation agree with `r` in all states of positive probability. -/
theorem proposition_5_6_support (hp : p₀ ∈ beliefSet S) (hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x)
    (h1 : ∀ s, ∑ x ∈ A, r s x = 1) : Obedience p₀ v A r ↔
      ∃ r' : S → X → ℝ, (∀ s, 0 < p₀ s → ∀ x ∈ A, r' s x = r s x) ∧
        HasBayesMenuRep (finiteLaw p₀) v A r' := by
  classical
  have key : ∀ r' : S → X → ℝ, (∀ s, 0 < p₀ s → ∀ x ∈ A, r' s x = r s x) →
      ∀ x ∈ A, ∀ s, p₀ s * r' s x = p₀ s * r s x := by
    intro r' h x hx s
    rcases (hp.1 s).eq_or_lt with h2 | h2
    · rw [← h2, zero_mul, zero_mul]
    · rw [h s h2 x hx]
  constructor
  · intro h
    obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < p₀ s := by
      by_contra hn
      push Not at hn
      have h2 : ∑ s, p₀ s ≤ 0 := Finset.sum_nonpos fun s _ => hn s
      rw [hp.2] at h2
      exact absurd h2 (not_le.2 zero_lt_one)
    let r' : S → X → ℝ := fun s => if 0 < p₀ s then r s else r s₀
    have h2 : ∀ s, ∃ s', 0 < p₀ s' ∧ r' s = r s' := by
      intro s
      by_cases hs : 0 < p₀ s
      · exact ⟨s, hs, ite_eq_left hs⟩
      · exact ⟨s₀, hs₀, ite_eq_right hs⟩
    have h3 : ∀ s, 0 < p₀ s → ∀ x ∈ A, r' s x = r s x := fun s hs x _ =>
      congrFun (ite_eq_left hs) x
    have hr' : ∀ s, ∀ x ∈ A, 0 ≤ r' s x := by
      intro s x hx
      obtain ⟨s', -, h4⟩ := h2 s
      rw [h4]
      exact hr s' x hx
    refine ⟨r', h3, hasBayesMenuRep_of_obedience hp hr' (fun s => ?_) (fun s x hx hs => ?_) ?_⟩
    · obtain ⟨s', -, h4⟩ := h2 s
      rw [h4]
      exact h1 s'
    · obtain ⟨s', h5, h4⟩ := h2 s
      refine Finset.sum_pos' (fun s _ => mul_nonneg (hp.1 s) (hr' s x hx))
        ⟨s', Finset.mem_univ s', mul_pos h5 ?_⟩
      rw [h3 s' h5 x hx, ← h4]
      exact hs
    · refine (obedience_iff_joint hp.1 v hr').2 fun x hx y hy => ?_
      simp only [key r' h3 x hx]
      exact (obedience_iff_joint hp.1 v hr).1 h x hx y hy
  · rintro ⟨r', h3, _, _, _, _, _, h⟩
    have hr' : ∀ s, ∀ x ∈ A, 0 ≤ r' s x := fun s x hx => by
      rw [h.choice s x hx]
      exact integral_nonneg fun m => h.nonneg m x hx
    refine (obedience_iff_joint hp.1 v hr).2 fun x hx y hy => ?_
    simp only [← key r' h3 x hx]
    exact (obedience_iff_joint hp.1 v hr').1 (h.obedience hp) x hx y hy

/-! ### Gluing messages together -/

/-- **The posterior after a recommendation is the average of the posteriors of the messages that
lead to it** (Strzalecki, p. 68 and p. 171), with weights proportional to `σ(x|m) P(dm)`. -/
theorem claim_5_1_glued_posterior (hp : p₀ ∈ beliefSet S)
    (h : BayesMenuRep (finiteLaw p₀) β q v A σ r) {x : X} (hx : x ∈ A)
    (hpos : 0 < messageProb p₀ r x) (s : S) : posterior p₀ r x s =
      (∫ m, σ m x * (q m).real {s} ∂(β ∘ₘ finiteLaw p₀)) /
        ∫ m, σ m x ∂(β ∘ₘ finiteLaw p₀) := by
  classical
  have := h.prior
  have := h.markov
  have h1 : ∫ m, σ m x * (q m).real {s} ∂(β ∘ₘ finiteLaw p₀) = p₀ s * r s x := by
    have h2 := h.integral_choice hx (f := Set.indicator {s} 1) Integrable.of_finite
    simp only [integral_indicator_one (measurableSet_singleton s)] at h2
    rw [← h2, integral_finiteLaw hp, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs
      simp [hs]
    · exact fun hs => absurd (Finset.mem_univ s) hs
  have h2 : ∫ m, σ m x ∂(β ∘ₘ finiteLaw p₀) = messageProb p₀ r x := by
    have h3 := h.integral_choice hx (f := fun _ => 1) Integrable.of_finite
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    rw [← h3, integral_finiteLaw hp, messageProb]
  rw [h1, h2, posterior, ite_eq_right hpos.ne']

/-- **Gluing messages does not change the expected utility** (Strzalecki, p. 68): the agent gets
with the action recommendations the same expected utility as with the original experiment. That
the choice frequencies are the same is `hasBayesMenuRep_of_obedience`. -/
theorem claim_5_1_glued_utility (hp : p₀ ∈ beliefSet S)
    (h : BayesMenuRep (finiteLaw p₀) β q v A σ r) (hA : A.Nonempty) :
    ∫ m, A.sup' hA (fun x => ∫ s, v x s ∂q m) ∂(β ∘ₘ finiteLaw p₀) =
      experimentValue v A hA p₀ fun s (x : A) => r s x := by
  classical
  have := h.prior
  have := h.experiment
  have := h.markov
  have hr : ∀ s, ∀ x ∈ A, 0 ≤ r s x := fun s x hx => by
    rw [h.choice s x hx]
    exact integral_nonneg fun m => h.nonneg m x hx
  have h1 : ∀ᵐ m ∂(β ∘ₘ finiteLaw p₀), ∀ x ∈ A, ∀ y ∈ A, 0 < σ m x →
      ∫ s, v y s ∂q m ≤ ∫ s, v x s ∂q m :=
    (Filter.eventually_all_finset A).2 fun x hx =>
      (Filter.eventually_all_finset A).2 fun y hy => h.ae_optimal hx hy
  have h2 : ∀ᵐ m ∂(β ∘ₘ finiteLaw p₀), A.sup' hA (fun x => ∫ s, v x s ∂q m) =
      ∑ x ∈ A, σ m x * ∫ s, v x s ∂q m := by
    filter_upwards [h1] with m hm
    rw [← one_mul (A.sup' hA _), ← h.sum_eq_one m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases (h.nonneg m x hx).eq_or_lt with h3 | h3
    · rw [← h3, zero_mul, zero_mul]
    · congr 1
      exact le_antisymm (Finset.sup'_le _ _ fun y hy => hm x hx y hy h3)
        (Finset.le_sup' (fun x => ∫ s, v x s ∂q m) hx)
  have hint : ∀ x ∈ A, Integrable (fun m => σ m x * ∫ s, v x s ∂q m) (β ∘ₘ finiteLaw p₀) := by
    intro x hx
    refine (h.posterior.integrable_expectation (h.measurable x hx) (h.integrable x hx)).bdd_mul
      (h.measurable_strategy x hx).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _ x hx)]
    exact h.strategy_le_one _ hx
  rw [integral_congr_ae h2, integral_finsetSum _ hint, experimentValue]
  have h3 : ∀ x : A, messageProb p₀ (fun s (x : A) => r s x) x *
      menuValue v A hA (posterior p₀ (fun s (x : A) => r s x) x) = ∑ s, p₀ s * r s x * v x s := by
    intro x
    refine (messageProb_mul_menuValue (β := fun s (x : A) => r s x) hp.1 (fun s => hr s x x.2)
      v A hA).trans ?_
    exact le_antisymm (Finset.sup'_le _ _ fun y hy =>
      (obedience_iff_joint hp.1 v hr).1 (h.obedience hp) x x.2 y hy)
      (Finset.le_sup' (fun y => ∑ s, p₀ s * r s x * v y s) x.2)
  simp only [h3]
  rw [Finset.sum_coe_sort A fun x => ∑ s, p₀ s * r s x * v x s]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← h.integral_choice hx (h.integrable x hx), integral_finiteLaw hp]
  exact Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm

/-! ### What Proposition 5.6 needs -/

omit [MeasurableSpace S] [MeasurableSpace M] [Fintype S] [MeasurableSingletonClass S] in
/-- **Proposition 5.6 is false without full support** (Strzalecki, p. 69): in a state of prior
probability zero Obedience does not restrict the choices, but a Bayesian agent never takes a
strictly dominated action. Here `0` is always worth one and `1` nothing. -/
theorem proposition_5_6_printed_false : ∃ (p : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (r : Fin 2 → Fin 2 → ℝ), p ∈ beliefSet (Fin 2) ∧ IsExperiment r ∧
      Obedience p v Finset.univ r ∧ ¬ HasBayesMenuRep (finiteLaw p) v Finset.univ r := by
  refine ⟨fun s => if s = 0 then 1 else 0, fun x _ => if x = 0 then 1 else 0,
    fun s x => if x = s then 1 else 0, ⟨fun s => ?_, by simp⟩, fun s => ⟨fun x => ?_, by simp⟩,
    ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · dsimp only
    split_ifs <;> norm_num
  · refine (obedience_iff_joint (fun s => ?_) _ fun s x _ => ?_).2 fun x _ y _ => ?_
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · fin_cases x <;> fin_cases y <;> simp
  · rintro ⟨M, mM, β, q, σ, h⟩
    have := h.experiment
    have := h.markov
    have h1 := h.optimal 1 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
    have h2 : ∀ᵐ m ∂β 1, σ m 1 = 0 := by
      filter_upwards [h1] with m hm
      by_contra hn
      have h3 := hm (lt_of_le_of_ne (h.nonneg m 1 (Finset.mem_univ _)) (Ne.symm hn))
      simp at h3
      norm_num at h3
    have h3 := h.choice 1 1 (Finset.mem_univ _)
    rw [integral_congr_ae h2] at h3
    simp at h3

omit [MeasurableSpace S] [MeasurableSpace M] [Fintype S] [MeasurableSingletonClass S] in
/-- **The tie-breakers have to depend on the message** (Strzalecki, p. 68, "we need to allow the tie
breakers to be message-dependent"): if all alternatives are always tied, then every choice
probabilities satisfy Obedience, but with one tie-breaker for all messages and states the choice
probabilities are the same in all states. -/
theorem claim_5_1_message_ties : ∃ (p : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℝ)
    (r : Fin 2 → Fin 2 → ℝ), p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ IsExperiment r ∧
      Obedience p v Finset.univ r ∧
      ∀ (ρ : Fin 2 → SCF (Fin 2)), (∀ s x, (ρ s).P Finset.univ x = r s x) →
        ∀ (M Ψ : Type) (_ : MeasurableSpace M) (_ : MeasurableSpace Ψ) (β : Kernel (Fin 2) M)
          (q : Kernel M (Fin 2)) (Q : Measure Ψ) (W : Ψ → Fin 2 → ℝ),
            ¬ ∀ s, TieBreakerRep (β s) Q (fun m x => ∫ s', v x s' ∂q m) W (ρ s) := by
  refine ⟨fun _ => 1 / 2, fun _ _ => 0, fun s x => if x = s then 1 else 0,
    ⟨fun _ => by norm_num, by norm_num⟩, fun _ => by norm_num, fun s => ⟨fun x => ?_, by simp⟩,
    fun x _ _ y _ => by simp [expectedUtility], ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · intro ρ hρ M Ψ mM mΨ β q Q W h
    have h1 : ∀ s, (ρ s).P Finset.univ 0 = Q.real (argmaxEvent W Finset.univ 0) := by
      intro s
      have := (h s).isProb
      have := (h s).isProb_tie
      rw [(h s).prob_eq _ _ (Finset.mem_univ _),
        real_tieEvent (h s).measurable (h s).measurable_tie]
      have h2 : ∀ m : M, {ψ | (m, ψ) ∈ tieEvent (fun m (_ : Fin 2) => ∫ _, (0 : ℝ) ∂q m) W
          Finset.univ 0} = argmaxEvent W Finset.univ 0 := by
        intro m
        ext ψ
        simp [tieEvent, argmaxEvent, mem_maximizers]
      simp only [h2]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h2 := (h1 0).trans (h1 1).symm
    rw [hρ, hρ] at h2
    simp at h2

omit [MeasurableSpace S] [MeasurableSpace M] [Fintype S] [MeasurableSingletonClass S] in
/-- **The tie-breakers must not depend on the state**: there is a Bayes representation in the sense
of Definition 5.1, with a different tie-breaker in each of two equally likely states, whose choice
probabilities violate Obedience. The agent has no information, is indifferent, and always happens to
choose the alternative that is wrong in the true state. -/
theorem proposition_5_6_state_ties : ∃ (p : Fin 2 → ℝ) (β : Kernel (Fin 2) Unit)
    (q : Kernel Unit (Fin 2)) (v : Fin 2 → Fin 2 → ℝ) (ρ : Fin 2 → SCF (Fin 2)),
      p ∈ beliefSet (Fin 2) ∧ (∀ s, 0 < p s) ∧ BayesRep (finiteLaw p) β q v ρ ∧
        ¬ Obedience p v Finset.univ fun s x => (ρ s).P Finset.univ x := by
  classical
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  have hp : p ∈ beliefSet (Fin 2) := ⟨fun _ => by norm_num [p], by norm_num [p]⟩
  have hpr := isProbabilityMeasure_finiteLaw hp.1 hp.2
  let v : Fin 2 → Fin 2 → ℝ := fun x s => if x = s then 1 else 0
  let T : Fin 2 → Fin 2 → ℝ := fun s x => if x = s then 0 else 1
  have hT : ∀ s x y, T s x = T s y → x = y := by
    intro s x y
    fin_cases s <;> fin_cases x <;> fin_cases y <;> simp [T]
  have hprop : ∀ s, IsProper (Measure.dirac PUnit.unit) fun (_ : PUnit.{1}) => T s := fun s =>
    isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun _ he => hxy (hT s x y he)
  let β : Kernel (Fin 2) Unit := Kernel.const _ (Measure.dirac ())
  let q : Kernel Unit (Fin 2) := Kernel.const _ (finiteLaw p)
  have hU : ∀ (m : Unit) x, ∫ s', v x s' ∂q m = 1 / 2 := by
    intro m x
    rw [Kernel.const_apply, integral_finiteLaw hp, Fin.sum_univ_two]
    fin_cases x <;> norm_num [v, p]
  choose ρ hρ using fun s => claim_1_6_gp_well_defined (β s) (Measure.dirac PUnit.unit)
    (U := fun (m : Unit) x => ∫ s', v x s' ∂q m) measurable_from_top
      (measurable_const (a := T s)) (hprop s)
  have hval : ∀ s x, (ρ s).P Finset.univ x = if x = s then 0 else 1 := by
    intro s x
    rw [(hρ s).prob_eq _ _ (Finset.mem_univ x), real_tieEvent measurable_from_top measurable_const,
      Kernel.const_apply, integral_dirac]
    have h1 : ∀ ψ : PUnit.{1}, ((), ψ) ∈ tieEvent (fun (m : Unit) x => ∫ s', v x s' ∂q m)
        (fun _ => T s) Finset.univ x ↔ x ≠ s := by
      intro ψ
      simp only [tieEvent, Set.mem_ofPred_eq, mem_maximizers, hU, Finset.mem_univ, true_and,
        le_refl, implies_true, forall_const, T]
      fin_cases s <;> fin_cases x <;> simp
    by_cases hx : x = s
    · have h2 : {ψ : PUnit.{1} | ((), ψ) ∈ tieEvent (fun (m : Unit) x => ∫ s', v x s' ∂q m)
          (fun _ => T s) Finset.univ x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ψ hψ => (h1 ψ).1 hψ hx
      rw [h2, measureReal_empty, ite_eq_left hx]
    · have h2 : {ψ : PUnit.{1} | ((), ψ) ∈ tieEvent (fun (m : Unit) x => ∫ s', v x s' ∂q m)
          (fun _ => T s) Finset.univ x} = Set.univ :=
        Set.eq_univ_of_forall fun ψ => (h1 ψ).2 hx
      rw [h2, probReal_univ, ite_eq_right hx]
  refine ⟨p, β, q, v, ρ, hp, fun _ => by norm_num [p], ⟨hpr, inferInstance, inferInstance, ?_,
    fun _ => measurable_of_finite _, fun _ => Integrable.of_finite, fun s =>
      ⟨_, _, _, _, hρ s⟩⟩, fun h => ?_⟩
  · exact isPosterior_const _
  · have h1 := (obedience_iff_joint hp.1 v fun s x _ => (ρ s).nonneg _ x).1 h 0
      (Finset.mem_univ _) 1 (Finset.mem_univ _)
    simp only [hval, Fin.sum_univ_two] at h1
    norm_num [v, p] at h1

end Strzalecki.BayesianChoice
