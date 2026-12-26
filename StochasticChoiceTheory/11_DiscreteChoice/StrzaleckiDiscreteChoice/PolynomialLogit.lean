/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation
import StrzaleckiDiscreteChoice.RandomCoefficients

/-!
# Mixed polynomial logit

Strzalecki, *Stochastic Choice Theory*, Definition 10.8 and the approximation results after it
(p. 146). The space of attributes is a set `S ⊆ ℝⁿ`.

* Every random utility is a limit of mixed polynomial logits (McFadden and Train): pointwise on
  every finite set of profiles without further assumptions, and uniformly in the profile if `S` is
  compact and utility is continuous in the attributes. Without continuity uniform convergence can
  fail.
* The degrees of the polynomials cannot be bounded, even if `S` is finite (Chang, Narita and Saito):
  for every `d` there are a finite `S ⊆ ℝ` and a random utility for two goods that is bounded away
  from all mixed polynomial logits of degree at most `d`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory ProbabilityTheory Strzalecki.RandomUtility
  Strzalecki.LogitMixtures

universe u

variable {X : Type u} [Fintype X] {n : ℕ} {S : Set (Fin n → ℝ)}

/-! ### Definition 10.8 -/

/-- The mixed logit in which the utility of `x` is the polynomial `q ω x` of its attributes. -/
def PolynomialLogitRep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : Ω → X → MvPolynomial (Fin n) ℝ) (ρ : AttributeSCF X S) : Prop :=
  MixedAttributeLogit P (fun ω x (e : S) => MvPolynomial.eval (e : Fin n → ℝ) (q ω x)) ρ

/-- **Definition 10.8** (Strzalecki, p. 146): `ρ` has a **mixed polynomial logit representation**, a
mixed logit representation in which all utility functions are polynomials of the attributes. -/
def HasMixedPolynomialLogit (ρ : AttributeSCF X S) : Prop := ∃ (Ω : Type u) (_ : MeasurableSpace Ω)
  (P : Measure Ω) (q : Ω → X → MvPolynomial (Fin n) ℝ), PolynomialLogitRep P q ρ

/-- `ρ` has a mixed polynomial logit representation with polynomials of degree at most `d`. -/
def HasMixedPolynomialLogitOfDegree (d : ℕ) (ρ : AttributeSCF X S) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (q : Ω → X → MvPolynomial (Fin n) ℝ),
    PolynomialLogitRep P q ρ ∧ ∀ ω x, (q ω x).totalDegree ≤ d

/-- **Random coefficient models are mixed polynomial logits of degree one** (Strzalecki, p. 146). -/
theorem claim_10_6_linear_polynomials {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {β : Ω → Fin n → ℝ} (hβ : Measurable β) {ρ : AttributeSCF X (Fin n → ℝ)}
    (h : RandomCoefficients P β ρ) {τ : AttributeSCF X S}
    (hτ : ∀ ξ x, τ.P ξ x = ρ.P (fun y => (ξ y : Fin n → ℝ)) x) :
    HasMixedPolynomialLogitOfDegree 1 τ := by
  have h1 := (claim_10_6_random_coefficients hβ ρ).1 h
  have he : ∀ (ω : Ω) (e : Fin n → ℝ), MvPolynomial.eval e
      (∑ i, MvPolynomial.C (β ω i) * MvPolynomial.X i) = β ω ⬝ᵥ e := fun ω e => by
    simp [dotProduct]
  refine ⟨Ω, inferInstance, P, fun ω _ => ∑ i, MvPolynomial.C (β ω i) * MvPolynomial.X i,
    ⟨h1.isProb, fun x e => ?_, fun ξ x => ?_⟩, fun ω _ => ?_⟩
  · simp only [he]
    exact h1.measurable x e
  · simp only [he]
    rw [hτ, h1.prob_eq]
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-! ### Approximation on finite sets of profiles -/

/-- **Interpolation**: for a finite set `A` of points of `ℝⁿ` and a point `a` there is a polynomial
that is one at `a` and zero at the other points of `A`. -/
theorem exists_interpolation (A : Finset (Fin n → ℝ)) (a : Fin n → ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, MvPolynomial.eval a q = 1 ∧
      ∀ b ∈ A, b ≠ a → MvPolynomial.eval b q = 0 := by
  classical
  have h1 : ∀ b : Fin n → ℝ, ∃ q : MvPolynomial (Fin n) ℝ, MvPolynomial.eval a q = 1 ∧
      (b ≠ a → MvPolynomial.eval b q = 0) := fun b => by
    by_cases hb : b = a
    · exact ⟨1, by simp, fun h => absurd hb h⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      have hi' : a i - b i ≠ 0 := sub_ne_zero.2 (Ne.symm hi)
      refine ⟨MvPolynomial.C (a i - b i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (b i)), ?_, ?_⟩
      · simp [inv_mul_cancel₀ hi']
      · intro _
        simp
  choose q hq hq' using h1
  refine ⟨∏ b ∈ A, q b, ?_, fun b hb hne => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun b _ => hq b
  · rw [map_prod]
    exact Finset.prod_eq_zero hb (hq' b hne)

/-- **Every random utility is a pointwise limit of mixed polynomial logits** (Strzalecki, p. 146,
the result of McFadden and Train): for every finite set of profiles and every `δ > 0` some mixed
polynomial logit is within `δ` of `ρ` at these profiles. Compactness and continuity are not
needed. -/
theorem claim_10_6_mcfadden_train_pointwise {ρ : AttributeSCF X S} (h : HasAttributeRU ρ)
    (F : Finset (X → S)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : AttributeSCF X S, HasMixedPolynomialLogit τ ∧
      ∀ ξ ∈ F, ∀ x, |τ.P ξ x - ρ.P ξ x| < δ := by
  classical
  obtain ⟨Ω, m, P, U, h⟩ := h
  have := h.isProb
  rcases F.eq_empty_or_nonempty with rfl | ⟨ξ₀, -⟩
  · by_cases hX : Nonempty X
    · refine ⟨mixedAttributeLogit P (fun _ x (e : S) => MvPolynomial.eval (e : Fin n → ℝ)
        (0 : MvPolynomial (Fin n) ℝ)) fun _ _ => measurable_const,
        ⟨Ω, m, P, fun _ _ => 0, mixedAttributeLogit_rep P _ _⟩, by simp⟩
    · exact absurd (ρ.nonempty fun x => absurd ⟨x⟩ hX) hX
  have hX : Nonempty X := ρ.nonempty ξ₀
  let A : Finset S := F.biUnion fun ξ => Finset.univ.image ξ
  have hA : ∀ ξ ∈ F, ∀ x, ξ x ∈ A := fun ξ hξ x =>
    Finset.mem_biUnion.2 ⟨ξ, hξ, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  choose L hL hL' using fun a : S => exists_interpolation (A.image Subtype.val) (a : Fin n → ℝ)
  let q : ℕ → Ω → X → MvPolynomial (Fin n) ℝ := fun k ω x =>
    ∑ a ∈ A, MvPolynomial.C (k * U ω x a) * L a
  have hq : ∀ k ω x, ∀ e ∈ A, MvPolynomial.eval (e : Fin n → ℝ) (q k ω x) = k * U ω x e :=
    fun k ω x e he => by
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C]
      rw [Finset.sum_eq_single_of_mem e he fun a ha hae => ?_, hL, mul_one]
      rw [hL' a e (Finset.mem_image_of_mem _ he) fun h => hae (Subtype.ext h.symm), mul_zero]
  have hm : ∀ k x (e : S), Measurable fun ω => MvPolynomial.eval (e : Fin n → ℝ) (q k ω x) :=
    fun k x e => by
      simp only [q, map_sum, map_mul, MvPolynomial.eval_C]
      exact Finset.measurable_fun_sum _ fun a _ =>
        ((h.measurable x a).const_mul (k : ℝ)).mul_const _
  let τ : ℕ → AttributeSCF X S := fun k => mixedAttributeLogit P _ (hm k)
  have hlim : ∀ ξ ∈ F, ∀ x, Tendsto (fun k => (τ k).P ξ x) atTop (𝓝 (ρ.P ξ x)) := fun ξ hξ x => by
    rw [h.prob_eq]
    refine tendsto_mixed_logit
      (u := fun (k : ℕ) ω y => MvPolynomial.eval (ξ y : Fin n → ℝ) (q k ω y))
      (fun k y => hm k y (ξ y)) (h.measurableSet ξ x) ?_
    filter_upwards [h.exists_best ξ] with ω ⟨z, h1, h2⟩
    refine ⟨z, h2 x, fun y hy => ?_⟩
    simp only [hq _ ω _ _ (hA ξ hξ _), ← mul_sub]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (h1 y hy))
  have hev : ∀ᶠ k in atTop, ∀ ξ ∈ F, ∀ x, |(τ k).P ξ x - ρ.P ξ x| < δ := by
    refine (Finset.eventually_all F).2 fun ξ hξ => eventually_all.2 fun x => ?_
    simpa [Real.dist_eq] using (hlim ξ hξ x).eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨τ k, ⟨Ω, m, P, q k, mixedAttributeLogit_rep P _ (hm k)⟩, hk⟩

/-! ### Uniform approximation -/

/-- A polynomial as a continuous function on `S`. -/
noncomputable def polynomialMap (S : Set (Fin n → ℝ)) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(S, ℝ) :=
  MvPolynomial.aeval fun i =>
    ⟨fun s => (s : Fin n → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩

/-- The values of the continuous function. -/
theorem polynomialMap_apply (q : MvPolynomial (Fin n) ℝ) (s : S) :
    polynomialMap S q s = MvPolynomial.eval (s : Fin n → ℝ) q := by
  have h1 : (ContinuousMap.evalAlgHom ℝ ℝ s).comp (polynomialMap S) =
      MvPolynomial.aeval (s : Fin n → ℝ) := by
    ext i
    rw [AlgHom.comp_apply, polynomialMap, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h1 q

/-- **A countable family of polynomials is dense** in the continuous functions on a compact set, by
the theorem of Stone and Weierstrass. -/
theorem exists_dense_polynomials [CompactSpace S] : ∃ e : ℕ → MvPolynomial (Fin n) ℝ,
    ∀ f : S → ℝ, Continuous f → ∀ δ > 0, ∃ m, ∀ s : S,
      |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f s| < δ := by
  have h1 : (polynomialMap S).range.topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro s t hst
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h => hst (Subtype.ext h)
    refine ⟨_, ⟨polynomialMap S (MvPolynomial.X i), ⟨_, rfl⟩, rfl⟩, ?_⟩
    simpa [polynomialMap_apply] using hi
  have h2 : Dense (Set.range (polynomialMap S)) := fun f => by
    have h3 : f ∈ (polynomialMap S).range.topologicalClosure := by
      rw [h1]
      exact Algebra.mem_top
    exact h3
  obtain ⟨t, ht, htc, htd⟩ := h2.exists_countable_dense_subset
  obtain ⟨g, hg⟩ := htc.exists_eq_range htd.nonempty
  have h4 : ∀ m, ∃ q, polynomialMap S q = g m := fun m => ht (hg ▸ Set.mem_range_self m)
  choose e he using h4
  refine ⟨e, fun f hf δ hδ => ?_⟩
  obtain ⟨g', hg', hd⟩ := htd.exists_dist_lt ⟨f, hf⟩ hδ
  obtain ⟨m, rfl⟩ : g' ∈ Set.range g := hg ▸ hg'
  refine ⟨m, fun s => ?_⟩
  have h5 := (ContinuousMap.dist_apply_le_dist (f := g m) (g := ⟨f, hf⟩) s).trans_lt
    (by rwa [dist_comm])
  rwa [Real.dist_eq, ← he, polynomialMap_apply] at h5

/-- **A measurable choice of approximating polynomials**: a random continuous function on a compact
set is within one of a random polynomial, which depends measurably on `ω`. -/
theorem exists_random_polynomial [CompactSpace S] {Ω : Type*} [MeasurableSpace Ω] {f : Ω → S → ℝ}
    (hf : ∀ s, Measurable fun ω => f ω s) (hc : ∀ ω, Continuous (f ω)) :
    ∃ q : Ω → MvPolynomial (Fin n) ℝ,
      (∀ s : S, Measurable fun ω => MvPolynomial.eval (s : Fin n → ℝ) (q ω)) ∧
      ∀ ω (s : S), |MvPolynomial.eval (s : Fin n → ℝ) (q ω) - f ω s| ≤ 1 := by
  classical
  obtain ⟨e, he⟩ := exists_dense_polynomials (S := S)
  have h1 : ∀ ω, ∃ m, ∀ s : S, |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1 := fun ω => by
    obtain ⟨m, hm⟩ := he (f ω) (hc ω) 1 one_pos
    exact ⟨m, fun s => (hm s).le⟩
  have hcont : ∀ m ω, Continuous fun s : S =>
      |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| := fun m ω => by
    have h2 : Continuous fun s : S => MvPolynomial.eval (s : Fin n → ℝ) (e m) :=
      (polynomialMap S (e m)).continuous.congr fun s => polynomialMap_apply _ _
    exact (h2.sub (hc ω)).abs
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense S
  have h2 : ∀ m, MeasurableSet
      {ω | ∀ s : S, |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} := fun m => by
    have h3 : {ω | ∀ s : S, |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} =
        ⋂ s ∈ t, {ω | |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h s _ => h s, fun h s => ?_⟩
      have h4 : closure t ⊆ {s : S | |MvPolynomial.eval (s : Fin n → ℝ) (e m) - f ω s| ≤ 1} :=
        closure_minimal h (isClosed_le (hcont m ω) continuous_const)
      exact h4 (htd s)
    rw [h3]
    exact MeasurableSet.biInter htc fun s _ =>
      measurableSet_le (continuous_abs.measurable.comp ((hf s).const_sub _)) measurable_const
  refine ⟨fun ω => e (Nat.find (h1 ω)), fun s => ?_, fun ω => Nat.find_spec (h1 ω)⟩
  exact (measurable_from_nat (f := fun m => MvPolynomial.eval (s : Fin n → ℝ) (e m))).comp
    (measurable_find h1 h2)

/-- **The theorem of McFadden and Train** (Strzalecki, p. 146): if the set `S` of attributes is
compact and the random utility function is continuous in the attributes, `ρ` is the limit of mixed
polynomial logits, uniformly in the profile of attributes. -/
theorem claim_10_6_mcfadden_train_uniform [CompactSpace S] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → X → S → ℝ} {ρ : AttributeSCF X S} (h : PureCharacteristics P U ρ)
    (hc : ∀ ω x, Continuous (U ω x)) : ∃ τ : ℕ → AttributeSCF X S,
      (∀ k, HasMixedPolynomialLogit (τ k)) ∧
        ∀ x, TendstoUniformly (fun k ξ => (τ k).P ξ x) (fun ξ => ρ.P ξ x) atTop := by
  classical
  have := h.isProb
  by_cases hE : Nonempty (X → S)
  swap
  · by_cases hX : Nonempty X
    · refine ⟨fun _ => mixedAttributeLogit P (fun _ x (e : S) => MvPolynomial.eval (e : Fin n → ℝ)
        (0 : MvPolynomial (Fin n) ℝ)) fun _ _ => measurable_const,
        fun _ => ⟨Ω, _, P, fun _ _ => 0, mixedAttributeLogit_rep P _ _⟩, fun x V hV => ?_⟩
      exact Eventually.of_forall fun k ξ => absurd ⟨ξ⟩ hE
    · exact absurd ⟨fun x => absurd ⟨x⟩ hX⟩ hE
  have hX : Nonempty X := ρ.nonempty hE.some
  choose q hqm hq using fun (k : ℕ) (x : X) => exists_random_polynomial
    (f := fun ω s => (k : ℝ) * U ω x s) (fun s => (h.measurable x s).const_mul _)
    fun ω => continuous_const.mul (hc ω x)
  let τ : ℕ → AttributeSCF X S := fun k => mixedAttributeLogit P
    (fun ω x (e : S) => MvPolynomial.eval (e : Fin n → ℝ) (q k x ω)) fun x e => hqm k x e
  refine ⟨τ, fun k => ⟨Ω, _, P, fun ω x => q k x ω, mixedAttributeLogit_rep P _ _⟩, fun x => ?_⟩
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro ξ
  have hdiff : ∀ ω y z, Tendsto (fun ζ : X → S => U ω z (ζ z) - U ω y (ζ y)) (𝓝 ξ)
      (𝓝 (U ω z (ξ z) - U ω y (ξ y))) := fun ω y z =>
    (((hc ω z).comp (continuous_apply z)).sub ((hc ω y).comp (continuous_apply y))).tendsto ξ
  -- the mixed logits
  have h1 : Tendsto (fun a : ℕ × (X → S) => (τ a.1).P a.2 x) (atTop ×ˢ 𝓝 ξ) (𝓝 (ρ.P ξ x)) := by
    rw [h.prob_eq]
    refine tendsto_mixed_logit
      (u := fun (a : ℕ × (X → S)) ω y => MvPolynomial.eval (a.2 y : Fin n → ℝ) (q a.1 y ω))
      (fun a y => hqm a.1 y (a.2 y)) (h.measurableSet ξ x) ?_
    filter_upwards [h.exists_best ξ] with ω ⟨z, h2, h3⟩
    refine ⟨z, h3 x, fun y hy => ?_⟩
    have h4 : Tendsto (fun a : ℕ × (X → S) => (a.1 : ℝ) * (U ω z (a.2 z) - U ω y (a.2 y)))
        (atTop ×ˢ 𝓝 ξ) atTop :=
      (tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.2 (h2 y hy))
        ((hdiff ω y z).comp tendsto_snd)
    refine tendsto_atTop_mono (fun a => ?_) (tendsto_atTop_add_const_right _ (-2) h4)
    have h5 := abs_le.1 (hq a.1 z ω (a.2 z))
    have h6 := abs_le.1 (hq a.1 y ω (a.2 y))
    linarith [h5.1, h6.2]
  -- the random utility
  have h2 : Tendsto (fun a : ℕ × (X → S) => ρ.P a.2 x) (atTop ×ˢ 𝓝 ξ) (𝓝 (ρ.P ξ x)) := by
    refine Tendsto.comp (g := fun ζ : X → S => ρ.P ζ x) ?_ tendsto_snd
    simp only [h.prob_eq, ← integral_indicator_one (h.measurableSet _ x)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun ζ =>
        (measurable_const.indicator (h.measurableSet ζ x)).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => Eventually.of_forall fun ω => ?_) (integrable_const 1) ?_
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      simp
    · filter_upwards [h.exists_best ξ] with ω ⟨z, h3, h4⟩
      refine tendsto_const_nhds.congr' ?_
      have h5 : ∀ᶠ ζ in 𝓝 ξ, ∀ y, y ≠ z → U ω y (ζ y) < U ω z (ζ z) := by
        refine eventually_all.2 fun y => ?_
        by_cases hy : y = z
        · exact Eventually.of_forall fun ζ hne => absurd hy hne
        · filter_upwards [(hdiff ω y z).eventually (lt_mem_nhds (sub_pos.2 (h3 y hy)))]
            with ζ hζ _
          exact sub_pos.1 hζ
      filter_upwards [h5] with ζ hζ
      have h6 : ω ∈ argmaxEvent (fun ω y => U ω y (ζ y)) Finset.univ x ↔ x = z := by
        refine ⟨fun hx => ?_, ?_⟩
        · by_contra hne
          exact absurd (hx z (Finset.mem_univ z)) (not_le.2 (hζ x hne))
        · rintro rfl y _
          by_cases hy : y = x
          · rw [hy]
          · exact (hζ y hy).le
      by_cases hx : x = z
      · rw [Set.indicator_of_mem ((h4 x).2 hx), Set.indicator_of_mem (h6.2 hx)]
      · rw [Set.indicator_of_notMem fun hm => hx ((h4 x).1 hm),
          Set.indicator_of_notMem fun hm => hx (h6.1 hm)]
  exact (h2.prodMk_nhds h1).mono_right (nhds_le_uniformity _)

/-- Mixed polynomial logit probabilities are continuous in the attributes. -/
theorem HasMixedPolynomialLogit.continuous {ρ : AttributeSCF X S} (h : HasMixedPolynomialLogit ρ)
    (x : X) : Continuous fun ξ => ρ.P ξ x := by
  obtain ⟨Ω, m, P, q, h⟩ := h
  have := h.isProb
  simp only [h.prob_eq]
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun ξ => (integrable_softmax (fun y => h.measurable y (ξ y)) x).aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun ω => ?_) (integrable_const 1)
    (Eventually.of_forall fun ω => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg _ _ _)]
    exact softmax_le_one _ (Finset.mem_univ x)
  · have h1 : ∀ y, Continuous fun ξ : X → S => MvPolynomial.eval (ξ y : Fin n → ℝ) (q ω y) :=
      fun y => ((polynomialMap S (q ω y)).continuous.comp (continuous_apply y)).congr
        fun ξ => polynomialMap_apply _ _
    unfold softmax
    exact (h1 x).rexp.div (continuous_finsetSum _ fun y _ => (h1 y).rexp) fun ξ =>
      (softmax_den_pos (fun y => MvPolynomial.eval (ξ y : Fin n → ℝ) (q ω y))
        ⟨x, Finset.mem_univ x⟩).ne'

/-- **A uniform limit of mixed polynomial logits is continuous in the attributes.** So the
continuity assumption of the uniform theorem of McFadden and Train cannot be dropped, although the
text does not mention it (Strzalecki, p. 146). -/
theorem claim_10_6_uniform_limit_continuous {ρ : AttributeSCF X S} {τ : ℕ → AttributeSCF X S}
    (hτ : ∀ k, HasMixedPolynomialLogit (τ k)) {x : X}
    (h : TendstoUniformly (fun k ξ => (τ k).P ξ x) (fun ξ => ρ.P ξ x) atTop) :
    Continuous fun ξ => ρ.P ξ x :=
  h.continuous (Frequently.of_forall fun k => (hτ k).continuous x)

/-! ### Two examples of random utility -/

/-- Good `0` is chosen if its attributes are in `G`, and good `1` otherwise. -/
noncomputable def thresholdDemand (G : Set S) : AttributeSCF (Fin 2) S := by
  classical
  exact
    { P := fun ξ x => if x = 0 then (if ξ 0 ∈ G then 1 else 0) else (if ξ 0 ∈ G then 0 else 1)
      nonneg := fun ξ x => by split_ifs <;> norm_num
      sum_eq_one := fun ξ => by
        rw [Fin.sum_univ_two]
        by_cases h : ξ 0 ∈ G <;> simp [h] }

open Classical in
/-- The demand for good `0`. -/
theorem thresholdDemand_apply_zero (G : Set S) (ξ : Fin 2 → S) :
    (thresholdDemand G).P ξ 0 = if ξ 0 ∈ G then 1 else 0 := by
  simp [thresholdDemand]

/-- This demand comes from a deterministic utility: good `1` has utility one, and good `0` has
utility two if its attributes are in `G` and zero otherwise. -/
theorem thresholdDemand_hasAttributeRU (G : Set S) : HasAttributeRU (thresholdDemand G) := by
  classical
  let U : Unit → Fin 2 → S → ℝ := fun _ x e => if x = 0 then (if e ∈ G then 2 else 0) else 1
  refine ⟨Unit, inferInstance, Measure.dirac (), U, inferInstance,
    fun _ _ => measurable_of_countable _, fun ξ => ?_, fun ξ x => ?_⟩
  · refine Eventually.of_forall fun _ x y hxy => ?_
    by_cases h : ξ 0 ∈ G <;> fin_cases x <;> fin_cases y <;> simp [U, h] at hxy ⊢
  · have h1 : (Measure.dirac ()).real (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x) =
        if () ∈ argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
      by_cases h : () ∈ argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x <;> simp [h]
    rw [h1]
    by_cases h : ξ 0 ∈ G <;> fin_cases x <;>
      simp [thresholdDemand, U, h, argmaxEvent, Fin.forall_fin_two]

/-- **The uniform theorem needs continuity**: on the compact set `[0, 1]` there is a random utility
that is not a uniform limit of mixed polynomial logits. Good `0` is chosen if and only if its
attribute is positive. -/
theorem claim_10_6_uniform_needs_continuity : ∃ (S : Set (Fin 1 → ℝ)) (ρ : AttributeSCF (Fin 2) S),
    IsCompact S ∧ HasAttributeRU ρ ∧ ∀ τ : ℕ → AttributeSCF (Fin 2) S,
      (∀ k, HasMixedPolynomialLogit (τ k)) →
        ¬ TendstoUniformly (fun k ξ => (τ k).P ξ 0) (fun ξ => ρ.P ξ 0) atTop := by
  classical
  let e : (t : ℝ) → t ∈ Set.Icc (0 : ℝ) 1 → Set.Icc (0 : Fin 1 → ℝ) 1 := fun t ht =>
    ⟨fun _ => t, fun _ => ht.1, fun _ => ht.2⟩
  let G : Set (Set.Icc (0 : Fin 1 → ℝ) 1) := {a | 0 < (a : Fin 1 → ℝ) 0}
  refine ⟨Set.Icc 0 1, thresholdDemand G, isCompact_Icc, thresholdDemand_hasAttributeRU G,
    fun τ hτ h => ?_⟩
  have hc := claim_10_6_uniform_limit_continuous hτ h
  have hmem : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)])⟩
  have h1 : Tendsto (fun k : ℕ => fun _ : Fin 2 => e _ (hmem k)) atTop
      (𝓝 fun _ => e 0 ⟨le_rfl, zero_le_one⟩) :=
    tendsto_pi_nhds.2 fun _ => tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun _ =>
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (hc.tendsto _).comp h1
  have h3 : (fun ξ => (thresholdDemand G).P ξ 0) ∘
      (fun k : ℕ => fun _ : Fin 2 => e _ (hmem k)) = fun _ => 1 := by
    funext k
    have h4 : e _ (hmem k) ∈ G := by
      change (0 : ℝ) < 1 / ((k : ℝ) + 1)
      positivity
    exact (thresholdDemand_apply_zero G _).trans (ite_eq_left h4)
  have h5 : (thresholdDemand G).P (fun _ => e 0 ⟨le_rfl, zero_le_one⟩) 0 = 0 := by
    have h4 : e 0 ⟨le_rfl, zero_le_one⟩ ∉ G := fun h6 => lt_irrefl (0 : ℝ) h6
    exact (thresholdDemand_apply_zero G _).trans (ite_eq_right h4)
  rw [h3, h5] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- **An instance of the uniform theorem**: good `0` has a standard normal utility `ω`, and the
utility of good `1` is its attribute, a number between zero and one. All conditions of
`claim_10_6_mcfadden_train_uniform` hold. -/
theorem claim_10_6_mcfadden_train_instance :
    ∃ ρ : AttributeSCF (Fin 2) (Set.Icc (0 : Fin 1 → ℝ) 1),
      PureCharacteristics (gaussianReal 0 1)
        (fun ω (x : Fin 2) (e : Set.Icc (0 : Fin 1 → ℝ) 1) => if x = 0 then ω else e.1 0) ρ ∧
      CompactSpace (Set.Icc (0 : Fin 1 → ℝ) 1) ∧ ∀ (ω : ℝ) (x : Fin 2), Continuous
        fun e : Set.Icc (0 : Fin 1 → ℝ) 1 => if x = 0 then ω else (e : Fin 1 → ℝ) 0 := by
  have hna : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let U : ℝ → Fin 2 → Set.Icc (0 : Fin 1 → ℝ) 1 → ℝ :=
    fun ω x e => if x = 0 then ω else (e : Fin 1 → ℝ) 0
  have h0 : ∀ ξ : Fin 2 → Set.Icc (0 : Fin 1 → ℝ) 1,
      argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ 0 = Set.Ici ((ξ 1 : Fin 1 → ℝ) 0) :=
    fun ξ => by
      ext ω
      simp [U, argmaxEvent, Fin.forall_fin_two]
  have h1 : ∀ ξ : Fin 2 → Set.Icc (0 : Fin 1 → ℝ) 1,
      argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ 1 = Set.Iic ((ξ 1 : Fin 1 → ℝ) 0) :=
    fun ξ => by
      ext ω
      simp [U, argmaxEvent, Fin.forall_fin_two]
  refine ⟨⟨fun ξ x => (gaussianReal 0 1).real (argmaxEvent (fun ω y => U ω y (ξ y)) Finset.univ x),
    fun _ _ => measureReal_nonneg, fun ξ => ?_⟩, ⟨inferInstance, fun x e => ?_, fun ξ => ?_,
      fun _ _ => rfl⟩, isCompact_iff_compactSpace.1 isCompact_Icc, fun ω x => ?_⟩
  · rw [Fin.sum_univ_two, h0, h1, measureReal_congr Iio_ae_eq_Iic.symm, ← Set.compl_Ici,
      probReal_compl_eq_one_sub measurableSet_Ici]
    ring
  · by_cases hx : x = 0
    · simpa [hx] using measurable_id'
    · simp [hx]
  · have h2 : ∀ᵐ ω ∂(gaussianReal 0 1), ω ≠ (ξ 1 : Fin 1 → ℝ) 0 :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton ((ξ 1 : Fin 1 → ℝ) 0))
    filter_upwards [h2] with ω hω x y hxy
    fin_cases x <;> fin_cases y <;> simp [hω, hω.symm] at hxy ⊢
  · by_cases hx : x = 0
    · simpa [hx] using continuous_const
    · simp only [hx, ↓reduceIte]
      exact (continuous_apply (0 : Fin 1)).comp continuous_subtype_val

/-! ### Bounded degrees -/

/-- The attributes `0, 1, …, d + 1` on the real line. -/
def integerAttributes (d : ℕ) : Set (Fin 1 → ℝ) := {e | ∃ i : ℕ, i ≤ d + 1 ∧ e = fun _ => (i : ℝ)}

/-- The set of attributes is finite. -/
theorem integerAttributes_finite (d : ℕ) : (integerAttributes d).Finite := by
  refine ((Finset.range (d + 2)).finite_toSet.image
    fun i : ℕ => fun _ : Fin 1 => (i : ℝ)).subset ?_
  rintro e ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), rfl⟩

/-- The attribute `i`. -/
def integerAttribute (d : ℕ) (i : ℕ) (hi : i ≤ d + 1) : integerAttributes d :=
  ⟨fun _ => (i : ℝ), i, hi, rfl⟩

/-- **A polynomial of degree at most `d` cannot alternate in sign** at the `d + 2` points
`0, 1, …, d + 1`. -/
theorem not_alternating {d : ℕ} (g : Polynomial ℝ) (hg : g.natDegree ≤ d) :
    ¬ ∀ i ≤ d + 1, 0 < (-1 : ℝ) ^ (d + 1 - i) * g.eval (i : ℝ) := by
  intro h
  have h1 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hg)) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have h2 : 0 < ∑ k ∈ Finset.range (d.succ + 1),
      ((-1 : ℤ) ^ (d.succ - k) * (d.succ.choose k : ℤ)) • g.eval ((0 : ℝ) + k • (1 : ℝ)) := by
    refine Finset.sum_pos (fun k hk => ?_) ⟨0, by simp⟩
    have hk' : k ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 := mul_pos (h k hk') (Nat.cast_pos (α := ℝ).2 (Nat.choose_pos hk'))
    rw [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul]
    push_cast
    refine h3.trans_eq ?_
    rw [Nat.succ_eq_add_one]
    ring
  exact h2.ne' h1

/-- **The degree of the polynomials cannot be bounded** (Strzalecki, p. 146, the result of Chang,
Narita and Saito): for every `d` there are a finite set `S` of attributes and a random utility for
two goods, even a deterministic one, such that every mixed polynomial logit with polynomials of
degree at most `d` differs from it by at least `1 / (2 (d + 2))` at some profile. -/
theorem claim_10_6_bounded_degree (d : ℕ) : ∃ (S : Set (Fin 1 → ℝ)) (ρ : AttributeSCF (Fin 2) S),
    S.Finite ∧ HasAttributeRU ρ ∧ ∀ τ : AttributeSCF (Fin 2) S,
      HasMixedPolynomialLogitOfDegree d τ →
        ∃ ξ x, 1 / (2 * ((d : ℝ) + 2)) ≤ |τ.P ξ x - ρ.P ξ x| := by
  classical
  -- good `0` has utility `2` if `d + 1 - e` is even and `0` otherwise, good `1` has utility `1`
  let G : Set (integerAttributes d) := {e | ∃ i : ℕ, i ≤ d + 1 ∧ Even (d + 1 - i) ∧
    (e : Fin 1 → ℝ) = fun _ => (i : ℝ)}
  let ρ : AttributeSCF (Fin 2) (integerAttributes d) := thresholdDemand G
  refine ⟨integerAttributes d, ρ, integerAttributes_finite d,
    thresholdDemand_hasAttributeRU G, fun τ ⟨Ω, m, P, q, hτ, hdeg⟩ => ?_⟩
  have := hτ.isProb
  by_contra hcon
  push Not at hcon
  set δ : ℝ := 1 / (2 * ((d : ℝ) + 2)) with hδ
  have hδ0 : 0 < δ := by positivity
  let prof : (i : ℕ) → i ≤ d + 1 → Fin 2 → integerAttributes d := fun i hi x =>
    if x = 0 then integerAttribute d i hi else integerAttribute d 0 (Nat.zero_le _)
  -- the difference of the two utilities as a polynomial in the first attribute
  let g : Ω → Polynomial ℝ := fun ω => MvPolynomial.aeval (fun _ => Polynomial.X) (q ω 0) -
    Polynomial.C (MvPolynomial.eval (fun _ => (0 : ℝ)) (q ω 1))
  have hgd : ∀ ω, (g ω).natDegree ≤ d := fun ω => by
    refine (Polynomial.natDegree_sub_C (p := _) (a := _)).trans_le ?_
    have h1 := MvPolynomial.aeval_natDegree_le (q ω 0) (hdeg ω 0)
      (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ)) (n := 1) fun _ => Polynomial.natDegree_X_le
    simpa using h1
  have hge : ∀ ω (t : ℝ), (g ω).eval t = MvPolynomial.eval (fun _ => t) (q ω 0) -
      MvPolynomial.eval (fun _ => (0 : ℝ)) (q ω 1) := fun ω t => by
    have h1 : (Polynomial.evalRingHom t).comp
        (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ))).toRingHom =
          MvPolynomial.eval fun _ => t := by
      ext <;> simp
    have h2 := RingHom.congr_fun h1 (q ω 0)
    simp only [g, Polynomial.eval_sub, Polynomial.eval_C]
    exact congrArg (· - _) h2
  -- the bad events
  let bad : ℕ → Set Ω := fun i => {ω | (-1 : ℝ) ^ (d + 1 - i) * (g ω).eval (i : ℝ) ≤ 0}
  have hbad : ∀ i (hi : i ≤ d + 1), P.real (bad i) < 2 * δ := fun i hi => by
    -- the good that `ρ` does not choose at this profile
    have hG : integerAttribute d i hi ∈ G ↔ Even (d + 1 - i) := by
      constructor
      · rintro ⟨j, -, hj, he⟩
        have h1 : (i : ℝ) = j := congrFun he 0
        rwa [Nat.cast_injective h1]
      · exact fun h => ⟨i, hi, h, rfl⟩
    have hlog : ∀ ω, (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) 0 -
        (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) 1 = (g ω).eval (i : ℝ) :=
      fun ω => by
        rw [hge]
        simp [prof, integerAttribute]
    obtain ⟨x, hx0, hxb⟩ : ∃ x : Fin 2, ρ.P (prof i hi) x = 0 ∧ ∀ ω ∈ bad i, 1 / 2 ≤
        softmax (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) Finset.univ x := by
      have hhalf : ∀ (u : Fin 2 → ℝ) (x : Fin 2), (∀ y, u y ≤ u x) →
          1 / 2 ≤ softmax u Finset.univ x := fun u x hu => by
        rw [softmax, div_le_div_iff₀ two_pos (softmax_den_pos u ⟨x, Finset.mem_univ x⟩), one_mul]
        have h1 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => Real.exp_le_exp.2 (hu y)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        push_cast at h1
        linarith
      by_cases he : Even (d + 1 - i)
      · refine ⟨1, by simp [ρ, thresholdDemand, prof, hG, he], fun ω hω => hhalf _ _ fun y => ?_⟩
        have h1 : (-1 : ℝ) ^ (d + 1 - i) * (g ω).eval (i : ℝ) ≤ 0 := hω
        rw [he.neg_one_pow, one_mul, ← hlog ω] at h1
        fin_cases y
        · exact sub_nonpos.1 h1
        · exact le_rfl
      · refine ⟨0, by simp [ρ, thresholdDemand, prof, hG, he], fun ω hω => hhalf _ _ fun y => ?_⟩
        have h1 : (-1 : ℝ) ^ (d + 1 - i) * (g ω).eval (i : ℝ) ≤ 0 := hω
        rw [(Nat.not_even_iff_odd.1 he).neg_one_pow, neg_one_mul, neg_nonpos, ← hlog ω] at h1
        fin_cases y
        · exact le_rfl
        · exact sub_nonneg.1 h1
    have h1 := hcon (prof i hi) x
    rw [hx0, sub_zero, abs_of_nonneg (τ.nonneg _ _), hτ.prob_eq] at h1
    have hmeas : ∀ y, Measurable fun ω => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y) :=
      fun y => hτ.measurable y _
    have hbm : MeasurableSet (bad i) := by
      simp only [bad, ← hlog]
      exact measurableSet_le (((hmeas 0).sub (hmeas 1)).const_mul _) measurable_const
    have h2 : 1 / 2 * P.real (bad i) ≤ ∫ ω, softmax
        (fun y => MvPolynomial.eval (prof i hi y : Fin 1 → ℝ) (q ω y)) Finset.univ x ∂P := by
      have h3 : ∫ ω, (bad i).indicator (fun _ => (1 / 2 : ℝ)) ω ∂P = 1 / 2 * P.real (bad i) := by
        rw [integral_indicator_const _ hbm, smul_eq_mul, mul_comm]
      rw [← h3]
      refine integral_mono ((integrable_const _).indicator hbm) (integrable_softmax hmeas x)
        fun ω => ?_
      by_cases hω : ω ∈ bad i
      · rw [Set.indicator_of_mem hω]
        exact hxb ω hω
      · rw [Set.indicator_of_notMem hω]
        exact softmax_nonneg _ _ _
    linarith
  -- some `ω` avoids all bad events
  have hunion : P.real (⋃ i ∈ Finset.range (d + 2), bad i) < 1 := by
    refine (measureReal_biUnion_finset_le _ _).trans_lt ?_
    refine (Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun i hi =>
      hbad i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
    push_cast
    field_simp
    ring
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ⋃ i ∈ Finset.range (d + 2), bad i := by
    by_contra hall
    push Not at hall
    rw [Set.eq_univ_of_forall hall, probReal_univ] at hunion
    exact lt_irrefl _ hunion
  refine not_alternating (g ω) (hgd ω) fun i hi => ?_
  by_contra hle
  exact hω (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    (not_lt.1 hle))

end Strzalecki.DiscreteChoice
