/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Indicator
import StrzaleckiLogitMixtures.IndependentARU
import StrzaleckiRandomUtility.AxiomsBlockMarschak

/-!
# Mixed logit

Strzalecki, *Stochastic Choice Theory*, Section 3.3 (pp. 33-34) and Figure 3.2 (p. 36).

* Definition 3.14; every mixed logit is a random utility model, and an additive one
  (`claim_3_3_ru`), with the utility `v(x) + ε(x)`, where `v` is random.
* **Proposition 3.15**: the mixed logits are dense in random utility. The proof covers every set
  `X`, and every i.i.d. shock with a density in place of the TIEV shock
  (`proposition_3_15_general`), as the book claims after the proposition.
* On a finite set random utility is the closure of mixed logit (Figure 3.2, `claim_3_5_closure`).
* The random function `v` need not be a random utility representation of the mixed logit
  (`claim_3_3_not_ru`), but it can be one (`claim_3_3_not_ru_printed_false`).
* Finite mixture models: the mixtures of the deterministic choice functions with Sen's `α` are the
  random utility models on a finite set; random utility is closed under mixtures, logit and i.i.d.
  additive random utility are not.
* The bus example: mixed logits come as close to the desired probabilities as one likes, but cannot
  reach them, because every mixed logit is strictly regular.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u}

/-! ### The definition -/

theorem measurable_softmax (A : Finset X) (x : X) : Measurable fun v : X → ℝ => softmax v A x := by
  unfold softmax
  exact ((measurable_pi_apply x).exp).div (Finset.measurable_fun_sum _ fun y _ =>
    (measurable_pi_apply y).exp)

/-- **Definition 3.14** (Strzalecki, pp. 33-34): `ρ` is the **mixed logit** with the distribution
`α` over the functions `v`: `ρ(x, A) = ∫ e^{v(x)} / ∑_{y ∈ A} e^{v(y)} α(dv)`. -/
structure MixedLogitRep (α : Measure (X → ℝ)) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure α
  eq_integral : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ v, softmax v A x ∂α

/-- **Definition 3.14** (Strzalecki, p. 33): `ρ` has a mixed logit representation. -/
def HasMixedLogit (ρ : SCF X) : Prop := ∃ α : Measure (X → ℝ), MixedLogitRep α ρ

/-- The choice probabilities of the utility `v + ε` with i.i.d. shocks with distribution `μ`. -/
noncomputable def shockProb (μ : Measure ℝ) (v : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  (Measure.infinitePi fun _ : X => μ).real (argmaxEvent (fun e x => v x + e x) A x)

/-- The **mixed i.i.d. model** with shock distribution `μ`: an average of the i.i.d. additive random
utility models `v + ε`, with the distribution `α` over the functions `v`. -/
structure MixedShockRep (μ : Measure ℝ) (α : Measure (X → ℝ)) (ρ : SCF X) : Prop where
  isProb : IsProbabilityMeasure α
  eq_integral : ∀ A : Finset X, ∀ x ∈ A, ρ.P A x = ∫ v, shockProb μ v A x ∂α

theorem shockProb_gumbel (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    shockProb (CE.StochasticChoice.gumbelMeasure 1) v A x = softmax v A x := by
  have h := (isIIDGumbel_gumbelNoise X).real_argmaxEvent (fun x => measurable_pi_apply x) one_pos v
    hx
  simp only [one_mul, div_one] at h
  exact h

/-- Mixed logit is the mixed i.i.d. model with TIEV shocks. -/
theorem mixedLogitRep_iff (α : Measure (X → ℝ)) (ρ : SCF X) :
    MixedLogitRep α ρ ↔ MixedShockRep (CE.StochasticChoice.gumbelMeasure 1) α ρ := by
  constructor
  · refine fun h => ⟨h.isProb, fun A x hx => ?_⟩
    simp only [shockProb_gumbel _ hx, h.eq_integral A x hx]
  · refine fun h => ⟨h.isProb, fun A x hx => ?_⟩
    simp only [h.eq_integral A x hx, shockProb_gumbel _ hx]

/-! ### Mixed logit is random utility -/

theorem measurable_mixedUtility :
    Measurable fun (s : (X → ℝ) × (X → ℝ)) (x : X) => s.1 x + s.2 x :=
  measurable_pi_iff.2 fun x =>
    ((measurable_pi_apply x).comp measurable_fst).add ((measurable_pi_apply x).comp measurable_snd)

/-- The probability of an event under the random utility `v + ε` with random `v`. -/
theorem real_mixed_argmaxEvent (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : Measure (X → ℝ))
    [IsProbabilityMeasure α] (A : Finset X) (x : X) :
    (α.prod (Measure.infinitePi fun _ : X => μ)).real
      (argmaxEvent (fun (s : (X → ℝ) × (X → ℝ)) x => s.1 x + s.2 x) A x) =
        ∫ v, shockProb μ v A x ∂α := by
  have hm := measurableSet_argmaxEvent (measurable_mixedUtility (X := X)) A x
  rw [← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
  exact integral_congr_ae (Eventually.of_forall fun v =>
    integral_indicator_one (measurable_prodMk_left hm))

/-- The random utility `v + ε` with random `v` and independent i.i.d. smooth shocks is smooth. -/
theorem mixed_isSmooth {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (α : Measure (X → ℝ)) [IsProbabilityMeasure α] :
    IsSmooth (α.prod (Measure.infinitePi fun _ : X => μ)) fun s x => s.1 x + s.2 x := by
  obtain ⟨hind, hlaw⟩ := CE.StochasticChoice.canonical_shocks (X := X) μ
  have hG := isSmooth_of_independent hind (fun x => measurable_pi_apply x)
    fun x => by rwa [hlaw x]
  intro A
  have hm : Measurable fun (s : (X → ℝ) × (X → ℝ)) (x : A) => s.1 x + s.2 x :=
    measurable_pi_iff.2 fun x =>
      measurable_pi_iff.1 (measurable_mixedUtility (X := X)) (x : X)
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hm hN, Measure.measure_prod_null (hm hN)]
  refine Eventually.of_forall fun w => ?_
  let c : A → ℝ := fun x => w x
  have h3 : volume ((fun t : A → ℝ => c + t) ⁻¹' N) = 0 := by rwa [measure_preimage_add]
  have h4 := hG A h3
  rw [Measure.map_apply (by fun_prop) ((measurable_const_add c) hN)] at h4
  exact h4

/-- **A mixed i.i.d. model is represented by the additive random utility `v + ε`**, where `v` is
random with distribution `α` and `ε` is independent of `v`. -/
theorem MixedShockRep.aruRep {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {α : Measure (X → ℝ)} {ρ : SCF X} (h : MixedShockRep μ α ρ) :
    ARURep (α.prod (Measure.infinitePi fun _ : X => μ)) (fun _ => 0)
      (fun s x => s.1 x + s.2 x) ρ := by
  have := h.isProb
  refine ⟨⟨inferInstance, ?_, fun A x hx => ?_⟩, mixed_isSmooth hμ α⟩
  · simpa only [zero_add] using measurable_mixedUtility
  · simp only [zero_add]
    rw [real_mixed_argmaxEvent, h.eq_integral A x hx]

/-- **Every mixed logit has a random utility representation**, `U(x) = v(x) + ε(x)` with i.i.d. TIEV
shocks `ε` that are independent of the random function `v` (Strzalecki, p. 34). It is an additive
random utility model. -/
theorem claim_3_3_ru {α : Measure (X → ℝ)} {ρ : SCF X} (h : MixedLogitRep α ρ) :
    RURep (α.prod (gumbelNoise X)) (fun s x => s.1 x + s.2 x) ρ ∧ HasRU ρ ∧ HasARU ρ := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  have h1 := ((mixedLogitRep_iff α ρ).1 h).aruRep gumbel_absolutelyContinuous
  have h2 := h1.ru
  simp only [zero_add] at h2
  have h3 : HasARU ρ := ⟨_, _, _, _, _, h1⟩
  exact ⟨h2, h3.hasRU, h3⟩

/-- **Every distribution over the functions `v` defines a mixed i.i.d. model.** -/
theorem exists_mixedShockRep {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (α : Measure (X → ℝ)) [hα : IsProbabilityMeasure α] : ∃ ρ : SCF X, MixedShockRep μ α ρ := by
  have h1 := (mixed_isSmooth hμ α).isProper measurable_mixedUtility fun _ => 0
  simp only [zero_add] at h1
  refine ⟨scfOfProper _ _ measurable_mixedUtility h1, hα, fun A x hx => ?_⟩
  rw [(ruRep_scfOfProper _ _ measurable_mixedUtility h1).prob_eq A x hx, real_mixed_argmaxEvent]

/-- Every distribution over the functions `v` defines a mixed logit. -/
theorem claim_3_3_exists (α : Measure (X → ℝ)) [IsProbabilityMeasure α] :
    ∃ ρ : SCF X, MixedLogitRep α ρ := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨ρ, hρ⟩ := exists_mixedShockRep gumbel_absolutelyContinuous α
  exact ⟨ρ, (mixedLogitRep_iff α ρ).2 hρ⟩

/-- Logit is a mixed logit with a deterministic `v`. -/
theorem claim_3_3_logit {v : X → ℝ} {ρ : SCF X} (h : HasLogit 1 v ρ) :
    MixedLogitRep (Measure.dirac v) ρ :=
  ⟨inferInstance, fun A x hx => by
    rw [integral_dirac' _ _ (measurable_softmax A x).stronglyMeasurable, theorem_3_1 h hx, softmax]⟩

/-! ### Proposition 3.15 -/

/-- **Proposition 3.15 for any i.i.d. shocks** (Strzalecki, p. 34: "there is nothing special about
logit in the theorem above"): let `μ` be a distribution with a density. If `ρ` has a random utility
representation, then there are mixed i.i.d. models `ρ_n` with shock distribution `μ` such that
`ρ_n(x, A) → ρ(x, A)` for all `A` and `x ∈ A`. The set `X` is arbitrary. -/
theorem proposition_3_15_general {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    {ρ : SCF X} (h : HasRU ρ) : ∃ r : ℕ → SCF X, (∀ n, ∃ α, MixedShockRep μ α (r n)) ∧
      ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) := by
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  have hU := fun x => measurable_pi_iff.1 h.measurable x
  let S : ℕ → Ω → X → ℝ := fun n ω x => n * U ω x
  have hS : ∀ n, Measurable (S n) := fun n => measurable_pi_iff.2 fun x => (hU x).const_mul _
  have hα : ∀ n, IsProbabilityMeasure (P.map (S n)) := fun n => inferInstance
  choose r hr using fun n => exists_mixedShockRep hμ (P.map (S n))
  refine ⟨r, fun n => ⟨_, hr n⟩, fun A x hx => ?_⟩
  let Q : Measure (X → ℝ) := Measure.infinitePi fun _ : X => μ
  let T : ℕ → Ω × (X → ℝ) → X → ℝ := fun n s x => n * U s.1 x + s.2 x
  have hT : ∀ n, Measurable (T n) := fun n => measurable_pi_iff.2 fun x =>
    (((hU x).comp measurable_fst).const_mul _).add ((measurable_pi_apply x).comp measurable_snd)
  have hrn : ∀ n, (r n).P A x = (P.prod Q).real (argmaxEvent (T n) A x) := by
    intro n
    have hm := measurableSet_argmaxEvent (hT n) A x
    have hmeas : Measurable fun v : X → ℝ => shockProb μ v A x :=
      (measurable_measure_prodMk_left
        (measurableSet_argmaxEvent (measurable_mixedUtility (X := X)) A x)).ennreal_toReal
    rw [(hr n).eq_integral A x hx, integral_map (hS n).aemeasurable hmeas.aestronglyMeasurable,
      ← integral_indicator_one hm, integral_prod _ ((integrable_const 1).indicator hm)]
    exact integral_congr_ae (Eventually.of_forall fun ω =>
      (integral_indicator_one (measurable_prodMk_left hm)).symm)
  have hlim : ρ.P A x = (P.prod Q).real (argmaxEvent (fun s : Ω × (X → ℝ) => U s.1) A x) := by
    have h1 : argmaxEvent (fun s : Ω × (X → ℝ) => U s.1) A x = argmaxEvent U A x ×ˢ Set.univ := by
      ext s
      simp [argmaxEvent]
    rw [h1, measureReal_prod_prod, probReal_univ, mul_one, h.prob_eq A x hx]
  rw [hlim]
  simp only [hrn]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (measurableSet_argmaxEvent (h.measurable.comp measurable_fst) A x)
      (fun n => measurableSet_argmaxEvent (hT n) A x) ?_)
  have hprop : ∀ᵐ s ∂(P.prod Q), ∃! z, z ∈ A ∧ ∀ y ∈ A, U s.1 y ≤ U s.1 z :=
    Measure.quasiMeasurePreserving_fst.ae (h.isProper A ⟨x, hx⟩)
  filter_upwards [hprop] with s hs
  obtain ⟨z, ⟨hz, hmax⟩, huniq⟩ := hs
  have hlt : ∀ y ∈ A, y ≠ z → U s.1 y < U s.1 z := fun y hy hne =>
    lt_of_le_of_ne (hmax y hy) fun he => hne (huniq y ⟨hy, fun w hw => he ▸ hmax w hw⟩)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ A, y ≠ z → T n s y < T n s z := by
    refine (eventually_all_finset A).2 fun y hy => ?_
    by_cases hyz : y = z
    · exact Eventually.of_forall fun n hn => absurd hyz hn
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (U s.1 z - U s.1 y)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hlt y hy hyz))
    filter_upwards [h1.eventually_gt_atTop (s.2 y - s.2 z)] with n hn _
    simp only [T]
    linarith
  filter_upwards [hev] with n hn
  constructor
  · intro h1
    by_cases hxz : x = z
    · exact hxz ▸ hmax
    · exact absurd (h1 z hz) (not_le.2 (hn x hx hxz))
  · intro h1
    have hxz : x = z := huniq x ⟨hx, h1⟩
    intro y hy
    by_cases hyz : y = z
    · rw [hyz, hxz]
    · exact hxz ▸ (hn y hy hyz).le

/-- **Proposition 3.15, mixed logit is dense in random utility** (Strzalecki, p. 34): if `ρ` has a
random utility representation, then there is a sequence of mixed logits `ρ_n` with
`ρ_n(x, A) → ρ(x, A)` for all `A` and `x ∈ A`. The set `X` is arbitrary. -/
theorem proposition_3_15 {ρ : SCF X} (h : HasRU ρ) : ∃ r : ℕ → SCF X, (∀ n, HasMixedLogit (r n)) ∧
    ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) := by
  have := CE.StochasticChoice.isProbabilityMeasure_gumbel one_pos
  obtain ⟨r, h1, h2⟩ := proposition_3_15_general gumbel_absolutelyContinuous h
  exact ⟨r, fun n => (h1 n).imp fun α hα => (mixedLogitRep_iff α _).2 hα, h2⟩

/-- **Mixed i.i.d. probit is dense in random utility** (Strzalecki, p. 34). -/
theorem claim_3_3_mixed_probit {s : NNReal} (hs : s ≠ 0) {ρ : SCF X} (h : HasRU ρ) :
    ∃ r : ℕ → SCF X, (∀ n, ∃ α, MixedShockRep (gaussianReal 0 s) α (r n)) ∧
      ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) :=
  proposition_3_15_general (gaussianReal_absolutelyContinuous 0 hs) h

/-- **Random utility is closed under limits** on a finite set `X`: the Block-Marschak polynomials
are continuous. -/
theorem claim_3_5_ru_closed [Finite X] {r : ℕ → SCF X} {ρ : SCF X} (h : ∀ n, HasRU (r n))
    (hlim : ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x))) :
    HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  have h1 : ∀ (A : Finset X) (x : X), Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x)) := by
    intro A x
    by_cases hx : x ∈ A
    · exact hlim A x hx
    · simp only [(r _).eq_zero A x hx, ρ.eq_zero A x hx]
      exact tendsto_const_nhds
  refine (blockMarschakAxiom_iff_hasRU ρ).1 ((blockMarschakAxiom_iff ρ).2 fun A x hx => ?_)
  have h2 : Tendsto (fun n => CE.StochasticChoice.blockMarschak (r n).P x A) atTop
      (𝓝 (CE.StochasticChoice.blockMarschak ρ.P x A)) := by
    unfold CE.StochasticChoice.blockMarschak
    exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun C _ => h1 Cᶜ x).const_mul _
  exact ge_of_tendsto h2 (Eventually.of_forall fun n =>
    (blockMarschakAxiom_iff (r n)).1 ((blockMarschakAxiom_iff_hasRU (r n)).2 (h n)) A x hx)

/-- **Figure 3.2: random utility = additive random utility = closure of mixed logit** (Strzalecki,
p. 36), for a finite set `X`. -/
theorem claim_3_5_closure [Finite X] (ρ : SCF X) : (HasRU ρ ↔ HasARU ρ) ∧
    (HasRU ρ ↔ ∃ r : ℕ → SCF X, (∀ n, HasMixedLogit (r n)) ∧
      ∀ A : Finset X, ∀ x ∈ A, Tendsto (fun n => (r n).P A x) atTop (𝓝 (ρ.P A x))) := by
  have := Fintype.ofFinite X
  exact ⟨proposition_1_12 ρ, proposition_3_15, fun ⟨_, h1, h2⟩ =>
    claim_3_5_ru_closed (fun n => (claim_3_3_ru (h1 n).choose_spec).2.1) h2⟩

/-! ### Finite mixtures -/

/-- The mixture `∑ a_i ρ_i` of stochastic choice functions (Strzalecki, p. 34). -/
noncomputable def mixSCF {ι : Type*} [Fintype ι] (a : ι → ℝ) (τ : ι → SCF X) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∑ i, a i = 1) : SCF X where
  P A x := ∑ i, a i * (τ i).P A x
  nonneg A x := Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ((τ i).nonneg A x)
  eq_zero A x hx := Finset.sum_eq_zero fun i _ => by rw [(τ i).eq_zero A x hx, mul_zero]
  sum_eq_one A hA := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (τ _).sum_eq_one A hA, mul_one, h1]

/-- **Mixture models** (Strzalecki, p. 34): `ρ` is a finite mixture of elements of the class `C`. -/
def IsMixture (C : SCF X → Prop) (ρ : SCF X) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (τ : Fin n → SCF X), (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
    (∀ i, C (τ i)) ∧ ∀ (A : Finset X) (x : X), ρ.P A x = ∑ i, a i * (τ i).P A x

/-- Every element of a class is a mixture of elements of the class. -/
theorem isMixture_self {C : SCF X → Prop} {ρ : SCF X} (h : C ρ) : IsMixture C ρ :=
  ⟨1, fun _ => 1, fun _ => ρ, fun _ => zero_le_one, by simp, fun _ => h, by simp⟩

theorem isProbabilityMeasure_mixture {S : Type*} [MeasurableSpace S] {n : ℕ} {a : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) {m : Fin n → Measure S}
    (hm : ∀ i, IsProbabilityMeasure (m i)) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (a i) • m i) := by
  refine ⟨?_⟩
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one]

/-- **Random utility is closed under mixtures** (Strzalecki, p. 34), for every set `X`. -/
theorem claim_3_3_ru_closed {ρ : SCF X} (h : IsMixture HasRU ρ) : HasRU ρ := by
  obtain ⟨n, a, τ, h0, h1, hτ, hρ⟩ := h
  choose Ω m P U hU using hτ
  have hp : ∀ i, IsProbabilityMeasure ((P i).map (U i)) := fun i => by
    have := (hU i).isProb
    infer_instance
  refine ⟨X → ℝ, inferInstance, ∑ i, ENNReal.ofReal (a i) • (P i).map (U i), fun u => u,
    isProbabilityMeasure_mixture h0 h1 hp, measurable_id', fun A x hx => ?_⟩
  have hm := measurableSet_argmaxEvent (U := fun u : X → ℝ => u) measurable_id' A x
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum fun i _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), hρ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 i),
    Measure.map_apply (hU i).measurable hm, (hU i).prob_eq A x hx]
  rfl

/-- **Finite mixtures of logits are mixed logits** (Strzalecki, p. 34: "we get mixed logit if `C` is
the logit class"). -/
theorem claim_3_3_logit_mixture {ρ : SCF X} (h : IsMixture (fun τ => ∃ v, HasLogit 1 v τ) ρ) :
    HasMixedLogit ρ := by
  obtain ⟨n, a, τ, h0, h1, hτ, hρ⟩ := h
  choose v hv using hτ
  refine ⟨∑ i, ENNReal.ofReal (a i) • Measure.dirac (v i),
    isProbabilityMeasure_mixture h0 h1 fun _ => inferInstance, fun A x hx => ?_⟩
  have hs := (measurable_softmax A x).stronglyMeasurable
  rw [integral_finsetSum_measure, hρ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac' _ _ hs, ENNReal.toReal_ofReal (h0 i), smul_eq_mul,
      theorem_3_1 (hv i) hx, softmax]
  · intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.of_bound hs.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg u A x)]
    exact softmax_le_one u hx

/-- The deterministic stochastic choice functions that satisfy Sen's `α`. -/
def IsDeterministicSen (τ : SCF X) : Prop :=
  ∃ χ : ChoiceFunction X, SenAlpha χ ∧ τ = deterministicSCF χ

/-- On a finite set a deterministic choice function with Sen's `α` has a (constant) random utility
representation. -/
theorem IsDeterministicSen.hasRU [Finite X] {τ : SCF X} (h : IsDeterministicSen τ) : HasRU τ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨χ, hχ, rfl⟩ := h
  obtain ⟨R, hR, hrep⟩ := (proposition_1_2 χ).1.1 hχ
  let u : X → ℝ := fun x => ((Finset.univ.filter fun y => R x y).card : ℝ)
  have hu : ∀ A : Menu X, ∀ y ∈ A.1, y ≠ χ.choice A → u y < u (χ.choice A) := by
    intro A y hy hne
    have h1 := hrep A y hy
    refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
      ⟨χ.choice A, ?_, ?_⟩))
    · intro z hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ z, hR.trans _ _ _ h1 (Finset.mem_filter.1 hz).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrep A _ (χ.mem A)⟩
    · exact fun h2 => hR.antisymm _ _ hne (Finset.mem_filter.1 h2).2 h1
  refine ⟨PUnit, ⊤, Measure.dirac PUnit.unit, fun _ => u, inferInstance, measurable_const,
    fun A x hx => ?_⟩
  rw [deterministicSCF_apply χ ⟨A, ⟨x, hx⟩⟩ hx]
  by_cases h1 : x = χ.choice ⟨A, ⟨x, hx⟩⟩
  · have h2 : argmaxEvent (fun _ : PUnit => u) A x = Set.univ := by
      refine Set.eq_univ_of_forall fun _ y hy => ?_
      by_cases h3 : y = χ.choice ⟨A, ⟨x, hx⟩⟩
      · rw [h3, ← h1]
      · rw [h1]
        exact (hu ⟨A, ⟨x, hx⟩⟩ y hy h3).le
    rw [ite_eq_left h1, h2, probReal_univ]
  · have h2 : argmaxEvent (fun _ : PUnit => u) A x = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ h3 => ?_
      exact absurd (h3 _ (χ.mem ⟨A, ⟨x, hx⟩⟩)) (not_le.2 (hu ⟨A, ⟨x, hx⟩⟩ x hx h1))
    rw [ite_eq_right h1, h2, measureReal_empty]

/-- **The mixtures of the deterministic choice functions with Sen's `α` are the random utility
models** (Strzalecki, p. 34), for a finite set `X`. -/
theorem claim_3_3_sen [Finite X] (ρ : SCF X) : IsMixture IsDeterministicSen ρ ↔ HasRU ρ := by
  classical
  have := Fintype.ofFinite X
  constructor
  · rintro ⟨n, a, τ, h0, h1, hτ, hρ⟩
    exact claim_3_3_ru_closed ⟨n, a, τ, h0, h1, fun i => (hτ i).hasRU, hρ⟩
  · intro h
    obtain ⟨μ, hd, hμ⟩ := (hasPreferenceRep_iff_hasRU ρ).2 h
    have hmax : ∀ (o : CE.StochasticChoice.StrictUtility X) (A : Menu X),
        ∃ x ∈ A.1, ∀ y ∈ A.1, o y ≤ o x := fun o A => Finset.exists_max_image A.1 o A.2
    let χ : CE.StochasticChoice.StrictUtility X → ChoiceFunction X := fun o =>
      ⟨fun A => (hmax o A).choose, fun A => (hmax o A).choose_spec.1⟩
    have hχ : ∀ o (A : Menu X), ∀ x ∈ A.1, x = (χ o).choice A ↔ ∀ y ∈ A.1, o y ≤ o x := by
      intro o A x hx
      have h1 := (hmax o A).choose_spec
      constructor
      · intro h2
        rw [h2]
        exact h1.2
      · exact fun h2 => o.injective (le_antisymm (h1.2 x hx) (h2 _ h1.1))
    let e := Fintype.equivFin (CE.StochasticChoice.StrictUtility X)
    refine ⟨_, fun i => μ (e.symm i), fun i => deterministicSCF (χ (e.symm i)), fun i => hd.1 _,
      ?_, fun i => ⟨_, fun A B hAB x hx h1 => ?_, rfl⟩, fun A x => ?_⟩
    · rw [Equiv.sum_comp e.symm μ]
      exact hd.2
    · exact (hχ _ A x hx).2 fun y hy => (hχ _ B x (hAB hx)).1 h1 y (hAB hy)
    · rw [Equiv.sum_comp e.symm fun o => μ o * (deterministicSCF (χ o)).P A x]
      by_cases hx : x ∈ A
      · rw [hμ A trivial x hx, Finset.sum_filter]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [deterministicSCF_apply (χ o) ⟨A, ⟨x, hx⟩⟩ hx]
        simp only [hχ o ⟨A, ⟨x, hx⟩⟩ x hx, mul_ite, mul_one, mul_zero]
      · rw [ρ.eq_zero A x hx]
        exact (Finset.sum_eq_zero fun o _ => by
          rw [(deterministicSCF (χ o)).eq_zero A x hx, mul_zero]).symm

/-! ### Logit and i.i.d. additive random utility are not closed under mixtures -/

/-- **Logit and i.i.d. additive random utility are not closed under mixtures** (Strzalecki, p. 34).
The mixture with equal weights of the Luce models with weights `(1, 2, 1)` and `(2, 1, 4)` on three
alternatives chooses `0` and `1` equally often from `{0, 1}`, but `5/12 = ρ(0, 2) ≠ ρ(1, 2) =
13/30`, so that Interchangeability fails. -/
theorem claim_3_3_not_closed : ∃ ρ : SCF (Fin 3), IsMixture (fun τ => ∃ v, HasLogit 1 v τ) ρ ∧
    IsMixture HasIIDARU ρ ∧ ¬ HasIIDARU ρ ∧ ¬ ∃ v, HasLogit 1 v ρ := by
  let w : Fin 2 → Fin 3 → ℝ := ![![1, 2, 1], ![2, 1, 4]]
  have hw : ∀ i x, 0 < w i x := by
    intro i x
    fin_cases i <;> fin_cases x <;> simp [w]
  choose τ hτ using fun i => claim_3_1_logit_exists one_pos fun x => Real.log (w i x)
  have hval : ∀ i (A : Finset (Fin 3)) (x : Fin 3), x ∈ A →
      (τ i).P A x = w i x / ∑ y ∈ A, w i y := by
    intro i A x hx
    rw [theorem_3_1 (hτ i) hx, Real.exp_log (hw i x)]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => Real.exp_log (hw i y))
  let ρ := mixSCF (fun _ : Fin 2 => (1 / 2 : ℝ)) τ (fun _ => by norm_num) (by norm_num)
  have hρ : ∀ (x y : Fin 3), x ≠ y → ρ.binary x y =
      1 / 2 * (w 0 x / (w 0 x + w 0 y)) + 1 / 2 * (w 1 x / (w 1 x + w 1 y)) := by
    intro x y hxy
    have hx := Finset.mem_insert_self x {y}
    rw [SCF.binary_of_ne ρ hxy]
    change ∑ i : Fin 2, 1 / 2 * (τ i).P {x, y} x = _
    rw [Fin.sum_univ_two, hval 0 _ x hx, hval 1 _ x hx, Finset.sum_pair hxy, Finset.sum_pair hxy]
  have hn : ¬ HasIIDARU ρ := fun h => by
    have h1 := claim_3_2_interchangeability h 0 1 2 (by decide) (by decide)
    rw [hρ 0 1 (by decide), hρ 0 2 (by decide), hρ 1 2 (by decide)] at h1
    simp only [w, Matrix.cons_val] at h1
    norm_num at h1
  exact ⟨ρ, ⟨2, fun _ => 1 / 2, τ, fun _ => by norm_num, by norm_num, fun i => ⟨_, hτ i⟩,
      fun _ _ => rfl⟩,
    ⟨2, fun _ => 1 / 2, τ, fun _ => by norm_num, by norm_num, fun i => claim_3_2_logit (hτ i),
      fun _ _ => rfl⟩,
    hn, fun ⟨_, hv⟩ => hn (claim_3_2_logit hv)⟩

/-! ### The random function `v` is not a random utility representation -/

/-- **The random function `v` of a mixed logit is in general not a random utility representation**
(Strzalecki, p. 34): the deterministic function `v = (1, 0)` always selects the first alternative,
while logit with this `v` chooses both alternatives with positive probability. -/
theorem claim_3_3_not_ru : ∃ (α : Measure (Fin 2 → ℝ)) (ρ : SCF (Fin 2)), MixedLogitRep α ρ ∧
    ¬ RURep α (fun v => v) ρ := by
  obtain ⟨ρ, hρ⟩ := claim_3_1_logit_exists one_pos (![1, 0] : Fin 2 → ℝ)
  refine ⟨_, ρ, claim_3_3_logit hρ, fun h => ?_⟩
  have h1 := h.prob_eq {0, 1} 1 (by decide)
  have h2 : argmaxEvent (fun v : Fin 2 → ℝ => v) {0, 1} 1 ⊆ {![1, 0]}ᶜ := by
    intro v hv hv'
    have h3 := hv 0 (by decide)
    rw [Set.mem_singleton_iff.1 hv'] at h3
    norm_num at h3
  have h3 : (Measure.dirac (![1, 0] : Fin 2 → ℝ)).real
      (argmaxEvent (fun v : Fin 2 → ℝ => v) {0, 1} 1) = 0 := by
    rw [measureReal_def, measure_mono_null h2 (by simp), ENNReal.toReal_zero]
  have h4 := hρ
  rw [h3, theorem_3_1 hρ (by decide)] at h1
  have h5 : 0 < Real.exp ((![1, 0] : Fin 2 → ℝ) 1) /
      ∑ y ∈ ({0, 1} : Finset (Fin 2)), Real.exp ((![1, 0] : Fin 2 → ℝ) y) :=
    div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, by decide⟩)
  exact h5.ne' h1

/-- **"Is not a random utility representation" is not true of every mixed logit** (Strzalecki,
p. 34): if `v` is `(1, 0)` or `(0, 1)` with equal probabilities, then both the mixed logit and the
maximization of `v` choose each alternative with probability one half. -/
theorem claim_3_3_not_ru_printed_false : ∃ (α : Measure (Fin 2 → ℝ)) (ρ : SCF (Fin 2)),
    MixedLogitRep α ρ ∧ RURep α (fun v => v) ρ := by
  let v : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  have hp : IsProbabilityMeasure (∑ i, ENNReal.ofReal (1 / 2) • Measure.dirac (v i)) :=
    isProbabilityMeasure_mixture (a := fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
      (by norm_num) fun _ => inferInstance
  obtain ⟨ρ, hρ⟩ := claim_3_3_exists (∑ i, ENNReal.ofReal (1 / 2) • Measure.dirac (v i))
  have hint : ∀ f : (Fin 2 → ℝ) → ℝ, StronglyMeasurable f →
      ∫ u, f u ∂(∑ i, ENNReal.ofReal (1 / 2) • Measure.dirac (v i)) =
        1 / 2 * f (v 0) + 1 / 2 * f (v 1) := by
    intro f hf
    rw [integral_finsetSum_measure fun i _ => ((integrable_dirac' hf (by simp)).smul_measure
      ENNReal.ofReal_ne_top), Fin.sum_univ_two]
    simp only [integral_smul_measure, integral_dirac' _ _ hf, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨_, ρ, hρ, hp, measurable_id', fun A x hx => ?_⟩
  have hm := measurableSet_argmaxEvent (U := fun u : Fin 2 → ℝ => u) measurable_id' A x
  rw [hρ.eq_integral A x hx, ← integral_indicator_one hm,
    hint _ (measurable_softmax A x).stronglyMeasurable,
    hint _ (measurable_one.indicator hm).stronglyMeasurable]
  have hE : ∀ i, (argmaxEvent (fun u : Fin 2 → ℝ => u) A x).indicator (1 : (Fin 2 → ℝ) → ℝ) (v i) =
      if ∀ y ∈ A, v i y ≤ v i x then 1 else 0 := fun i => by
    by_cases h : ∀ y ∈ A, v i y ≤ v i x
    · rw [Set.indicator_of_mem (show v i ∈ argmaxEvent (fun u : Fin 2 → ℝ => u) A x from h),
        ite_eq_left h, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show v i ∉ argmaxEvent (fun u : Fin 2 → ℝ => u) A x from h),
        ite_eq_right h]
  have he := Real.exp_pos 1
  have h10 : ¬ (1 : ℝ) ≤ 0 := by norm_num
  rw [hE, hE, softmax, softmax]
  have hA : A = {0} ∨ A = {1} ∨ A = {0, 1} := by
    have : ∀ (A : Finset (Fin 2)) (x : Fin 2), x ∈ A → A = {0} ∨ A = {1} ∨ A = {0, 1} := by
      decide
    exact this A x hx
  rcases hA with rfl | rfl | rfl <;> fin_cases x <;> simp [v, h10] at hx ⊢ <;> field_simp <;>
    ring_nf

/-! ### The bus example with mixed logit -/

/-- **Mixed logit is strictly regular**: a new alternative takes a positive share from every old
one. -/
theorem claim_3_3_strictly_regular {ρ : SCF X} (h : HasMixedLogit ρ) {A B : Finset X} (hAB : A ⊂ B)
    {x : X} (hx : x ∈ A) : ρ.P B x < ρ.P A x := by
  classical
  obtain ⟨α, h⟩ := h
  have := h.isProb
  have hint : ∀ C : Finset X, x ∈ C → Integrable (fun v => softmax v C x) α := fun C hC =>
    Integrable.of_bound (measurable_softmax C x).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg u C x)]
        exact softmax_le_one u hC)
  have hxB := hAB.1 hx
  obtain ⟨z, hz, hzA⟩ := Finset.exists_of_ssubset hAB
  have hpos : ∀ v : X → ℝ, 0 < softmax v A x - softmax v B x := fun v => by
    refine sub_pos.2 (div_lt_div_of_pos_left (Real.exp_pos _) (softmax_den_pos v ⟨x, hx⟩) ?_)
    exact Finset.sum_lt_sum_of_subset hAB.1 hz hzA (Real.exp_pos _)
      fun _ _ _ => (Real.exp_pos _).le
  rw [h.eq_integral A x hx, h.eq_integral B x hxB, ← sub_pos,
    ← integral_sub (hint A hx) (hint B hxB),
    integral_pos_iff_support_of_nonneg (fun v => (hpos v).le) ((hint A hx).sub (hint B hxB))]
  have hs : Function.support (fun v : X → ℝ => softmax v A x - softmax v B x) = Set.univ :=
    Set.eq_univ_of_forall fun v => (hpos v).ne'
  rw [hs, measure_univ]
  exact one_pos

/-- **The bus example with mixed logit** (Strzalecki, p. 35: mixed logit as a solution of the
paradox): for every `δ > 0` there is a mixed logit with fifty-fifty choices from all pairs in which
the train has a share between `1/2 - δ` and `1/2` when all three alternatives are available. -/
theorem claim_3_3_buses {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : SCF (Fin 3), HasMixedLogit ρ ∧
    ρ.P {0, 1} 0 = 1 / 2 ∧ ρ.P {0, 2} 0 = 1 / 2 ∧ ρ.P {1, 2} 1 = 1 / 2 ∧
      1 / 2 - δ < ρ.P {0, 1, 2} 0 ∧ ρ.P {0, 1, 2} 0 < 1 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hN : (0 : ℝ) < n := (one_div_pos.2 hδ).trans hn
  let v : Fin 2 → Fin 3 → ℝ := ![![Real.log n, 0, 0], ![-Real.log n, 0, 0]]
  choose τ hτ using fun i => claim_3_1_logit_exists one_pos (v i)
  let ρ := mixSCF (fun _ : Fin 2 => (1 / 2 : ℝ)) τ (fun _ => by norm_num) (by norm_num)
  have hP : ∀ (A : Finset (Fin 3)) (x : Fin 3), x ∈ A →
      ρ.P A x = 1 / 2 * softmax (v 0) A x + 1 / 2 * softmax (v 1) A x := by
    intro A x hx
    change ∑ i : Fin 2, 1 / 2 * (τ i).P A x = _
    rw [Fin.sum_univ_two, theorem_3_1 (hτ 0) hx, theorem_3_1 (hτ 1) hx]
    rfl
  have hm : HasMixedLogit ρ := claim_3_3_logit_mixture
    ⟨2, fun _ => 1 / 2, τ, fun _ => by norm_num, by norm_num, fun i => ⟨_, hτ i⟩, fun _ _ => rfl⟩
  have e0 : Real.exp (Real.log n) = n := Real.exp_log hN
  have e1 : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := by rw [Real.exp_neg, e0]
  have h1 : ρ.P {0, 1} 0 = 1 / 2 := by
    rw [hP _ _ (by decide), softmax, softmax, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [v, Matrix.cons_val, e0, e1, Real.exp_zero]
    field_simp
    ring
  have h2 : ρ.P {0, 2} 0 = 1 / 2 := by
    rw [hP _ _ (by decide), softmax, softmax, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [v, Matrix.cons_val, e0, e1, Real.exp_zero]
    field_simp
    ring
  refine ⟨ρ, hm, h1, h2, ?_, ?_, ?_⟩
  · rw [hP _ _ (by decide), softmax, softmax, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    simp only [v, Matrix.cons_val, Real.exp_zero]
    norm_num
  · have h3 : (n : ℝ) / (n + 2) * (1 / 2) ≤ ρ.P {0, 1, 2} 0 := by
      have h4 := softmax_nonneg (v 1) {0, 1, 2} 0
      have h5 : softmax (v 0) {0, 1, 2} 0 = n / (n + 2) := by
        rw [softmax, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp only [v, Matrix.cons_val, e0, Real.exp_zero]
        norm_num
      rw [hP _ _ (by decide), h5]
      linarith
    refine lt_of_lt_of_le ?_ h3
    have h6 : (n : ℝ) / (n + 2) = 1 - 2 / (n + 2) := by
      field_simp
      ring
    have h7 : 2 / ((n : ℝ) + 2) < 2 * δ := by
      rw [div_lt_iff₀ (by linarith)]
      have h8 := (div_lt_iff₀ hδ).1 hn
      nlinarith
    rw [h6]
    linarith
  · rw [← h1]
    exact claim_3_3_strictly_regular hm (by decide) (by decide)

/-- **The desired probabilities of the bus example are not a mixed logit**: they can only be
approximated. -/
theorem claim_3_3_buses_limit {ρ : SCF (Fin 3)} (h : BusShares ρ) :
    ¬ HasMixedLogit ρ := fun hm => by
  have h1 := claim_3_3_strictly_regular hm (A := {0, 1}) (B := {0, 1, 2}) (by decide) (x := 0)
    (by decide)
  rw [h.1, h.2.2.2.1] at h1
  exact lt_irrefl _ h1

end Strzalecki.LogitMixtures
