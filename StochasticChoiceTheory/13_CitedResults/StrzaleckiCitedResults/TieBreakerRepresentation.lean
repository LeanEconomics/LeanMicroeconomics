/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiCitedResults.LexicographicTies

/-!
# Random posteriors with a tie-breaker: the axioms are necessary

Strzalecki, *Stochastic Choice Theory*, Theorem 5.18 (p. 76), necessity of the axioms.

* `AATieRep v μ τ ρ`: a posterior is drawn from `μ`, the expected utility with the utility `v` is
  maximized, and ties are broken by an independent draw from the tie-breaker `τ`. This is our way to
  make Definition 5.15 precise for all `v` and `μ`, in the spirit of the tie-breakers of Gul and
  Pesendorfer on p. 55; it is not the approach of Lu (2016).
* `theorem_5_18_necessity`: such a `ρ` satisfies all axioms, with Mixture Continuity.
* `exists_aaTieRep`: for all `v` and `μ` there is such a `ρ`.
* `AATieRep.aaRep`: it is an Anscombe-Aumann representation modulo ties.
-/

namespace Strzalecki.CitedResults

open StochasticRisk BayesianChoice RandomUtility MeasureTheory

variable {S Z : Type*} [Fintype S]

/-! ### Measurability of the set of best acts -/

theorem mem_maximizers_iff {v : Z → ℝ} {q : beliefSet S} {A : Finset (Act S Z)} {f : Act S Z} :
    f ∈ maximizers (aaValue v q) A ↔ f ∈ A ∧ q ∈ bestBeliefs v A f := mem_maximizers

/-- A function of the sets of best acts in two menus is a measurable function of the belief. -/
theorem measurable_maximizers₂ (v : Z → ℝ) (A B : Finset (Act S Z))
    (h : Finset (Act S Z) → Finset (Act S Z) → ℝ) : Measurable fun q : beliefSet S =>
      h (maximizers (aaValue v q) A) (maximizers (aaValue v q) B) := by
  classical
  let F : beliefSet S → (A → Prop) × (B → Prop) := fun q =>
    (fun f => q ∈ bestBeliefs v A f, fun f => q ∈ bestBeliefs v B f)
  have hF : Measurable F := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun f => ?_) (measurable_pi_iff.2 fun f => ?_)
    exacts [(isClosed_bestBeliefs v A f).measurableSet.mem,
      (isClosed_bestBeliefs v B f).measurableSet.mem]
  let G : (A → Prop) × (B → Prop) → ℝ := fun P =>
    h ((A.attach.filter fun f => P.1 f).map (Function.Embedding.subtype _))
      ((B.attach.filter fun f => P.2 f).map (Function.Embedding.subtype _))
  have e : ∀ (C : Finset (Act S Z)) (q : beliefSet S),
      maximizers (aaValue v q) C = (C.attach.filter fun f => q ∈ bestBeliefs v C f.1).map
        (Function.Embedding.subtype _) := by
    intro C q
    ext f
    simp [mem_maximizers_iff, and_comm]
  have hG : (fun q : beliefSet S => h (maximizers (aaValue v q) A) (maximizers (aaValue v q) B)) =
      G ∘ F := by
    funext q
    simp only [G, F, Function.comp_apply, ← e]
  rw [hG]
  exact (measurable_of_countable G).comp hF

theorem measurable_maximizers (v : Z → ℝ) (A : Finset (Act S Z)) (h : Finset (Act S Z) → ℝ) :
    Measurable fun q : beliefSet S => h (maximizers (aaValue v q) A) :=
  measurable_maximizers₂ v A A fun C _ => h C

/-- The choice probabilities of the tie-breaker among the best acts are integrable. -/
theorem integrable_tie (v : Z → ℝ) (μ : Measure (beliefSet S)) [IsFiniteMeasure μ]
    (τ : SCF (Act S Z)) (A : Finset (Act S Z)) (f : Act S Z) :
    Integrable (fun q : beliefSet S => τ.P (maximizers (aaValue v q) A) f) μ := by
  refine Integrable.of_bound (measurable_maximizers v A fun C => τ.P C f).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (τ.nonneg _ _)]
  by_cases h : f ∈ maximizers (aaValue v q) A
  · exact actProb_le_one τ h
  · rw [τ.eq_zero _ _ h]
    exact zero_le_one

/-! ### Maximizers and mixtures -/

/-- The best acts in a mixture of two menus are the mixtures of best acts. -/
theorem maximizers_mixActMenus (v : Z → ℝ) (q : S → ℝ) (a : unitInterval) {A B : Finset (Act S Z)}
    (hA : A.Nonempty) (hB : B.Nonempty) : maximizers (aaValue v q) (mixActMenus a A B) =
      mixActMenus a (maximizers (aaValue v q) A) (maximizers (aaValue v q) B) := by
  have ha : (0 : ℝ) ≤ a := a.2.1
  have hb : (0 : ℝ) ≤ 1 - a := sub_nonneg.2 a.2.2
  obtain ⟨f₀, hf₀⟩ := maximizers_nonempty (aaValue v q) hA
  obtain ⟨g₀, hg₀⟩ := maximizers_nonempty (aaValue v q) hB
  have hf₀' := mem_maximizers.1 hf₀
  have hg₀' := mem_maximizers.1 hg₀
  ext h
  constructor
  · intro hh
    obtain ⟨hh, hmax⟩ := mem_maximizers.1 hh
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hh
    have h1 := hmax _ (mixAct_mem a hf₀'.1 hg₀'.1)
    rw [claim_5_3_linear, claim_5_3_linear] at h1
    have h2 := mul_le_mul_of_nonneg_left (hf₀'.2 f hf) ha
    have h3 := mul_le_mul_of_nonneg_left (hg₀'.2 g hg) hb
    -- a component with weight zero may be replaced
    have hf' : ∃ f' ∈ maximizers (aaValue v q) A, ∀ g : Act S Z, mixAct a f' g = mixAct a f g := by
      rcases ha.eq_or_lt with h0 | h0
      · refine ⟨f₀, hf₀, fun g => ?_⟩
        rw [show a = 0 from Subtype.ext h0.symm, mixAct_zero, mixAct_zero]
      · refine ⟨f, mem_maximizers.2 ⟨hf, fun k hk => (hf₀'.2 k hk).trans ?_⟩, fun _ => rfl⟩
        exact le_of_mul_le_mul_left (by linarith) h0
    have hg' : ∃ g' ∈ maximizers (aaValue v q) B, ∀ f : Act S Z, mixAct a f g' = mixAct a f g := by
      rcases hb.eq_or_lt with h0 | h0
      · refine ⟨g₀, hg₀, fun g => ?_⟩
        rw [show a = 1 from Subtype.ext (by change (a : ℝ) = 1; linarith), mixAct_one, mixAct_one]
      · refine ⟨g, mem_maximizers.2 ⟨hg, fun k hk => (hg₀'.2 k hk).trans ?_⟩, fun _ => rfl⟩
        exact le_of_mul_le_mul_left (by linarith) h0
    obtain ⟨f', hf'A, hf'⟩ := hf'
    obtain ⟨g', hg'B, hg'⟩ := hg'
    rw [← hf', ← hg']
    exact mixAct_mem a hf'A hg'B
  · intro hh
    obtain ⟨f, hf, g, hg, rfl⟩ := mem_mixActMenus.1 hh
    obtain ⟨hf, h2⟩ := mem_maximizers.1 hf
    obtain ⟨hg, h3⟩ := mem_maximizers.1 hg
    refine mem_maximizers.2 ⟨mixAct_mem a hf hg, fun k hk => ?_⟩
    obtain ⟨f', hf', g', hg', rfl⟩ := mem_mixActMenus.1 hk
    rw [claim_5_3_linear, claim_5_3_linear]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 f' hf') ha)
      (mul_le_mul_of_nonneg_left (h3 g' hg') hb)

omit [Fintype S] in
theorem maximizers_singleton_act (w : Act S Z → ℝ) (h : Act S Z) : maximizers w {h} = {h} := by
  ext g
  rw [mem_maximizers]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => by
    rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 hk]⟩⟩

omit [Fintype S] in
/-- Regularity of the procedure for one belief. -/
theorem maximizers_act_regular {τ : SCF (Act S Z)} (hτ : Regularity τ) (w : Act S Z → ℝ)
    {A B : Finset (Act S Z)} (hAB : A ⊆ B) {f : Act S Z} (hf : f ∈ A) :
    τ.P (maximizers w B) f ≤ τ.P (maximizers w A) f := by
  by_cases h : f ∈ maximizers w B
  · have hfA : f ∈ maximizers w A :=
      mem_maximizers.2 ⟨hf, fun g hg => (mem_maximizers.1 h).2 g (hAB hg)⟩
    refine hτ _ _ (fun g hg => mem_maximizers.2 ⟨hAB (mem_maximizers.1 hg).1, fun k hk => ?_⟩) f hfA
    exact ((mem_maximizers.1 h).2 k hk).trans ((mem_maximizers.1 hg).2 f hf)
  · rw [τ.eq_zero _ _ h]
    exact τ.nonneg _ _

/-- The best acts in a menu of constant acts do not depend on the belief. -/
theorem maximizers_constant (v : Z → ℝ) {A : Finset (Act S Z)}
    (hA : ∀ f ∈ A, ∃ p, f = constAct S p) (q q' : beliefSet S) :
    maximizers (aaValue v q) A = maximizers (aaValue v q') A := by
  have h : ∀ f ∈ A, aaValue v q f = aaValue v q' f := fun f hf => by
    obtain ⟨p, rfl⟩ := hA f hf
    rw [aaValue_const v q.2.2, aaValue_const v q'.2.2]
  ext f
  rw [mem_maximizers, mem_maximizers]
  refine and_congr_right fun hf => forall₂_congr fun g hg => ?_
  rw [h f hf, h g hg]

/-! ### Representations with a tie-breaker -/

variable [Fintype Z]

/-- **Anscombe-Aumann representation with a tie-breaker**, our precise version of Definition 5.15
(Strzalecki, p. 76): the posterior `q` has the law `μ`, the agent maximizes `E_q v(f)`, and the
tie-breaker `τ` chooses among the best acts. The utility `v` is not constant. -/
structure AATieRep (v : Z → ℝ) (μ : Measure (beliefSet S)) (τ ρ : SCF (Act S Z)) : Prop where
  prob : IsProbabilityMeasure μ
  nonconst : ∃ x y, v x < v y
  tie : IsTieBreaker v τ
  eq : ∀ A : Finset (Act S Z), ∀ f ∈ A,
    ρ.P A f = ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ

/-- **Existence**: every nonconstant utility, distribution over posteriors and tie-breaker define a
stochastic choice function. -/
theorem exists_aaTieRep_of_tie {v : Z → ℝ} (hv : ∃ x y, v x < v y) (μ : Measure (beliefSet S))
    [hμ : IsProbabilityMeasure μ] {τ : SCF (Act S Z)} (hτ : IsTieBreaker v τ) :
    ∃ ρ : SCF (Act S Z), AATieRep v μ τ ρ := by
  refine ⟨⟨fun A f => ∫ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f ∂μ,
    fun A f => integral_nonneg fun q => τ.nonneg _ _, fun A f hf => ?_, fun A hA => ?_⟩,
    hμ, hv, hτ, fun _ _ _ => rfl⟩
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
    exact τ.eq_zero _ _ fun h => hf (mem_maximizers.1 h).1
  · rw [← integral_finsetSum _ fun f _ => integrable_tie v μ τ A f]
    have h1 : ∀ q : beliefSet S, ∑ f ∈ A, τ.P (maximizers (aaValue v q) A) f = 1 := fun q => by
      rw [← τ.sum_eq_one _ (maximizers_nonempty (aaValue v q) hA)]
      exact (Finset.sum_subset (fun f hf => (mem_maximizers.1 hf).1)
        fun f _ hf => τ.eq_zero _ _ hf).symm
    simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- For all `v` and `μ` there are a tie-breaker and a stochastic choice function with the
representation `(v, μ)`. -/
theorem exists_aaTieRep {v : Z → ℝ} (hv : ∃ x y, v x < v y) (μ : Measure (beliefSet S))
    [hμ : IsProbabilityMeasure μ] : ∃ τ ρ : SCF (Act S Z), AATieRep v μ τ ρ := by
  have hS : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    obtain ⟨q⟩ := μ.nonempty_of_neZero
    simpa using q.2.2
  obtain ⟨τ, hτ⟩ := exists_tieBreaker (S := S) v
  exact ⟨τ, exists_aaTieRep_of_tie hv μ hτ⟩

variable {v : Z → ℝ} {μ : Measure (beliefSet S)} {τ ρ : SCF (Act S Z)}

/-- **A representation with a tie-breaker is a representation modulo ties.** -/
theorem AATieRep.aaRep (h : AATieRep v μ τ ρ) : AARep v μ ρ := by
  have := h.prob
  refine ⟨h.prob, h.nonconst, fun A f hf => ?_, fun A f hf => ?_⟩
  · rw [h.eq A f hf, ← integral_indicator_one (isOpen_uniqueBestBeliefs v A f).measurableSet]
    refine integral_mono ((integrable_const 1).indicator
      (isOpen_uniqueBestBeliefs v A f).measurableSet) (integrable_tie v μ τ A f) fun q => ?_
    by_cases hq : q ∈ uniqueBestBeliefs v A f
    · have e : maximizers (aaValue v q) A = {f} := by
        ext g
        rw [mem_maximizers_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hg, h2⟩
          by_contra hne
          exact absurd (h2 f hf) (not_le.2 (hq g hg hne))
        · rintro rfl
          exact ⟨hf, uniqueBest_subset v A g hq⟩
      have h1 := τ.sum_eq_one {f} ⟨f, Finset.mem_singleton_self f⟩
      rw [Finset.sum_singleton] at h1
      simp only [Set.indicator_of_mem hq, e, h1, Pi.one_apply, le_refl]
    · simp only [Set.indicator_of_notMem hq]
      exact τ.nonneg _ _
  · rw [h.eq A f hf, ← integral_indicator_one (isClosed_bestBeliefs v A f).measurableSet]
    refine integral_mono (integrable_tie v μ τ A f) ((integrable_const 1).indicator
      (isClosed_bestBeliefs v A f).measurableSet) fun q => ?_
    by_cases hq : q ∈ bestBeliefs v A f
    · simp only [Set.indicator_of_mem hq, Pi.one_apply]
      exact actProb_le_one τ (mem_maximizers_iff.2 ⟨hf, hq⟩)
    · simp only [Set.indicator_of_notMem hq]
      exact (τ.eq_zero _ _ fun h => hq (mem_maximizers_iff.1 h).2).le

theorem AATieRep.regularity (h : AATieRep v μ τ ρ) : Regularity ρ := by
  have := h.prob
  intro A B hAB f hf
  rw [h.eq A f hf, h.eq B f (hAB hf)]
  exact integral_mono (integrable_tie v μ τ B f) (integrable_tie v μ τ A f) fun q =>
    maximizers_act_regular h.tie.axioms.regularity _ hAB hf

theorem AATieRep.linearity (h : AATieRep v μ τ ρ) : ActLinearity ρ := by
  intro a h0 h1 A f hf k
  have hk := Finset.mem_singleton_self k
  rw [h.eq A f hf, h.eq _ _ (mixAct_mem a hf hk)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [maximizers_mixActMenus v q a ⟨f, hf⟩ ⟨k, hk⟩, maximizers_singleton_act]
  by_cases hfM : f ∈ maximizers (aaValue v q) A
  · exact h.tie.axioms.linearity a h0 h1 _ f hfM k
  · rw [τ.eq_zero _ _ hfM, τ.eq_zero _ _ fun h' => hfM ?_]
    obtain ⟨g, hg, k', hk', e⟩ := mem_mixActMenus.1 h'
    rw [Finset.mem_singleton.1 hk'] at e
    rwa [← mixAct_left_injective h0 e]

theorem AATieRep.extremeness (h : AATieRep v μ τ ρ) : ActExtremeness ρ := by
  refine (actExtremeness_iff ρ).2 fun A f hf hne => ?_
  have key : ∀ q : S → ℝ, τ.P (maximizers (aaValue v q) A) f = 0 := fun q => by
    by_cases hfM : f ∈ maximizers (aaValue v q) A
    · exact (actExtremeness_iff τ).1 h.tie.axioms.extremeness _ f hfM
        (not_isExtremeAct_maximizers v q hfM hne)
    · exact τ.eq_zero _ _ hfM
  rw [h.eq A f hf]
  simp only [key, integral_zero]

/-- The expected value of a function of the chosen act is an integral over the beliefs. -/
theorem AATieRep.actExpect_eq (h : AATieRep v μ τ ρ) (A : Finset (Act S Z))
    (φ : (S → ProbVector Z) → ℝ) : actExpect ρ A φ =
      ∫ q : beliefSet S, actExpect τ (maximizers (aaValue v q) A) φ ∂μ := by
  have := h.prob
  have h1 : ∀ q : beliefSet S, actExpect τ (maximizers (aaValue v q) A) φ =
      ∑ f ∈ A, τ.P (maximizers (aaValue v q) A) f * φ (actPoint f) := fun q =>
    Finset.sum_subset (fun f hf => (mem_maximizers.1 hf).1)
      fun f _ hf => by rw [τ.eq_zero _ _ hf, zero_mul]
  simp only [h1]
  rw [integral_finsetSum _ fun f _ => (integrable_tie v μ τ A f).mul_const _]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [h.eq A f hf, integral_mul_const]

omit [Fintype S] in
theorem abs_actExpect_le (ρ : SCF (Act S Z)) {A : Finset (Act S Z)} (hA : A.Nonempty)
    {φ : (S → ProbVector Z) → ℝ} {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : |actExpect ρ A φ| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ f ∈ A, |ρ.P A f * φ (actPoint f)| ≤ ρ.P A f * C := fun f _ => by
    rw [abs_mul, abs_of_nonneg (ρ.nonneg A f)]
    exact mul_le_mul_of_nonneg_left (hC _) (ρ.nonneg A f)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ρ.sum_eq_one A hA, one_mul]

omit [Fintype S] in
/-- Continuous functions of an act are bounded. -/
theorem exists_abs_le {φ : (S → ProbVector Z) → ℝ} (hφ : Continuous φ) :
    ∃ C, ∀ x, |φ x| ≤ C := by
  have := compactSpace_probVector (Z := Z)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ x)⟩

theorem AATieRep.mixtureContinuity (h : AATieRep v μ τ ρ) : ActMixtureContinuity ρ := by
  have := h.prob
  intro A B hA hB φ hφ
  obtain ⟨C, hC⟩ := exists_abs_le hφ
  simp only [h.actExpect_eq, maximizers_mixActMenus v _ _ hA hB]
  refine continuous_of_dominated (bound := fun _ => C) (fun a => ?_)
    (fun a => Filter.Eventually.of_forall fun q => ?_) (integrable_const C)
    (Filter.Eventually.of_forall fun q => ?_)
  · exact (measurable_maximizers₂ v A B fun A' B' =>
      actExpect τ (mixActMenus a A' B') φ).aestronglyMeasurable
  · exact abs_actExpect_le τ (mixActMenus_nonempty a (maximizers_nonempty _ hA)
      (maximizers_nonempty _ hB)) hC
  · exact h.tie.axioms.mixtureContinuity _ _ (maximizers_nonempty _ hA)
      (maximizers_nonempty _ hB) φ hφ

/-- On menus of constant acts the choice is the one of the tie-breaker among the best acts, whatever
the belief. -/
theorem AATieRep.constant_eq (h : AATieRep v μ τ ρ) {A : Finset (Act S Z)}
    (hA : ∀ f ∈ A, ∃ p, f = constAct S p) {f : Act S Z} (hf : f ∈ A) (q : beliefSet S) :
    ρ.P A f = τ.P (maximizers (aaValue v q) A) f := by
  have := h.prob
  rw [h.eq A f hf]
  simp only [maximizers_constant v hA _ q, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem AATieRep.tastes (h : AATieRep v μ τ ρ) : DeterministicTastes ρ := by
  have := h.prob
  intro A hA hc
  obtain ⟨q⟩ := μ.nonempty_of_neZero
  obtain ⟨f, hf, h1⟩ := h.tie.axioms.tastes _ (maximizers_nonempty (aaValue v q) hA)
    fun f hf => hc f (mem_maximizers.1 hf).1
  have hfA := (mem_maximizers.1 hf).1
  exact ⟨f, hfA, by rw [h.constant_eq hc hfA q, h1]⟩

omit [Fintype S] [Fintype Z] in
theorem constMenu_const (A : Finset (Act S Z)) (s : S) : ∀ f ∈ constMenu A s,
    ∃ p, f = constAct S p := fun f hf => by
  obtain ⟨g, -, rfl⟩ := mem_constMenu.1 hf
  exact ⟨_, rfl⟩

theorem AATieRep.dominance (h : AATieRep v μ τ ρ) : StateDominance ρ := by
  classical
  have := h.prob
  intro A f hf hs
  have key : ∀ q : beliefSet S, τ.P (maximizers (aaValue v q) A) f = 1 := by
    intro q
    have h1 : ∀ s, τ.P (maximizers (aaValue v q) (constMenu A s)) (constAct S (f s)) = 1 :=
      fun s => by rw [← h.constant_eq (constMenu_const A s) (constMenu_mem hf s) q, hs s]
    have h2 : ∀ s, constAct S (f s) ∈ maximizers (aaValue v q) (constMenu A s) := fun s => by
      by_contra hn
      have h4 := h1 s
      rw [τ.eq_zero _ _ hn] at h4
      exact zero_ne_one h4
    have h3 : ∀ s, ∀ g ∈ A, EU v (g s) ≤ EU v (f s) := fun s g hg => by
      have := (mem_maximizers.1 (h2 s)).2 _ (constMenu_mem hg s)
      rwa [aaValue_const v q.2.2, aaValue_const v q.2.2] at this
    have hfM : f ∈ maximizers (aaValue v q) A :=
      mem_maximizers.2 ⟨hf, fun g hg => aaValue_mono v q.2.1 fun s => h3 s g hg⟩
    refine h.tie.axioms.dominance _ f hfM fun s => ?_
    refine prob_eq_one_of_zero τ (constMenu_mem hfM s) fun k hk hne => ?_
    obtain ⟨g, hg, rfl⟩ := mem_constMenu.1 hk
    have hgA := (mem_maximizers.1 hg).1
    rcases (h3 s g hgA).lt_or_eq with hlt | he
    · exact h.tie.respects _ _ hlt _ (constMenu_mem hfM s) (constMenu_mem hg s)
    · -- both are best among the constant acts, and the tie-breaker chooses `f(s)`
      have hgD : constAct S (g s) ∈ maximizers (aaValue v q) (constMenu A s) := by
        refine mem_maximizers.2 ⟨constMenu_mem hgA s, fun k' hk' => ?_⟩
        refine ((mem_maximizers.1 (h2 s)).2 k' hk').trans (le_of_eq ?_)
        rw [aaValue_const v q.2.2, aaValue_const v q.2.2, he]
      have hx : constAct S (f s) ∈ ({constAct S (f s), constAct S (g s)} : Finset (Act S Z)) := by
        simp
      have hy : constAct S (g s) ∈ ({constAct S (f s), constAct S (g s)} : Finset (Act S Z)) := by
        simp
      have h4 : τ.P {constAct S (f s), constAct S (g s)} (constAct S (f s)) = 1 := by
        refine le_antisymm (actProb_le_one τ hx) ?_
        rw [← h1 s]
        refine h.tie.axioms.regularity _ _ (fun k' hk' => ?_) _ hx
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        exacts [h2 s, Finset.mem_singleton.1 hk' ▸ hgD]
      refine le_antisymm ?_ (τ.nonneg _ _)
      rw [← prob_eq_zero_of_one τ hx hy hne h4]
      refine h.tie.axioms.regularity _ _ (fun k' hk' => ?_) _ hy
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      exacts [constMenu_mem hfM s, Finset.mem_singleton.1 hk' ▸ constMenu_mem hg s]
  rw [h.eq A f hf]
  simp only [key, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- **Theorem 5.18, necessity of the axioms** (Strzalecki, p. 76), with our convention on ties: a
stochastic choice function with an Anscombe-Aumann representation with a tie-breaker satisfies
Regularity, Linearity, Extremeness, Mixture Continuity, Axiom 5.16 and Axiom 5.17. -/
theorem theorem_5_18_necessity (h : AATieRep v μ τ ρ) : LuAxioms ρ :=
  ⟨h.regularity, h.linearity, h.extremeness, h.mixtureContinuity, h.dominance, h.tastes⟩

end Strzalecki.CitedResults
