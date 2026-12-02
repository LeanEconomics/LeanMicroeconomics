/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.InfiniteAction
import LeanEconomics.FixedPoint.FanGlicksberg
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Glicksberg's theorem

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.1 (p. 33): Glicksberg (1952)
shows that a game in which each action set is a convex compact subset of a Euclidean space and
each payoff function is continuous has a mixed strategy Nash equilibrium (claim 3.1 (g)).

Mixed strategies are Borel probability measures with the topology of weak convergence, as in
`InfiniteAction.lean` (`MeasMixedProfile`, `measPayoff`, `IsMeasMixedNE`).

* **Mixtures and the embedding.** `glMix t ρ σ = t ρ + (1 - t) σ`; integrals are affine in the
  mixture (`integral_glMix`). `glEmbed ρ = (f ↦ ∫ f dρ)` maps `Δ(X)` into the locally convex
  space `(X →ᵇ ℝ) → ℝ`, continuously (`continuous_glEmbed`), injectively on Borel measures of a
  pseudo-metrizable space (`glEmbed_injective`), and carries mixtures to convex combinations
  (`glEmbed_glMix`).
* **Payoffs.** For continuous payoffs on compact second countable pseudo-metrizable action sets
  `Uᵢ` is continuous in the whole profile (`continuous_measPayoff`, from Mathlib's continuity of
  the product measure in its factors) and affine in player `i`'s own strategy
  (`measPayoff_update_glMix`).
* **The theorem** (`glicksberg_compact`): for compact metrizable action sets and continuous
  payoffs a mixed strategy Nash equilibrium exists. The best-response correspondence, carried to
  the embedded profile space, has nonempty convex values and a closed graph (the image of the
  compact set of pairs `(α, β)` with `βᵢ` a best response to `α`), and LeanEconomics'
  Fan–Glicksberg theorem gives a fixed point. Convexity of the action sets is not needed.
* **Claim 3.1 (g)** in the book's setting (`claim_3_1_g`): nonempty convex compact subsets of
  Euclidean spaces and payoffs continuous on the product of the action sets.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames OR.StrategicGames Function MeasureTheory
open scoped BoundedContinuousFunction

/-! ### Mixtures of probability measures and the embedding -/

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the mixture `t ρ + (1 - t) σ` of two probability
measures, `0 ≤ t ≤ 1`. -/
noncomputable def glMix {X : Type*} [MeasurableSpace X] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ρ σ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t • (ρ : Measure X) + ENNReal.ofReal (1 - t) • (σ : Measure X), ⟨by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2),
      add_sub_cancel, ENNReal.ofReal_one]⟩⟩

/-- **Claim** (O&R, §3.1.1, p. 33), tool: integrals are affine in the mixture. -/
theorem integral_glMix {X : Type*} [MeasurableSpace X] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ρ σ : ProbabilityMeasure X) {g : X → ℝ} (hρ : Integrable g (ρ : Measure X))
    (hσ : Integrable g (σ : Measure X)) :
    ∫ x, g x ∂(glMix t ht ρ σ : Measure X) =
      t * ∫ x, g x ∂(ρ : Measure X) + (1 - t) * ∫ x, g x ∂(σ : Measure X) := by
  change ∫ x, g x ∂(ENNReal.ofReal t • (ρ : Measure X) +
    ENNReal.ofReal (1 - t) • (σ : Measure X)) = _
  rw [integral_add_measure (hρ.smul_measure ENNReal.ofReal_ne_top)
      (hσ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2), smul_eq_mul,
    smul_eq_mul]

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the embedding `ρ ↦ (f ↦ ∫ f dρ)` of the probability
measures on `X` into the locally convex space `(X →ᵇ ℝ) → ℝ`. -/
noncomputable def glEmbed {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ρ : ProbabilityMeasure X) : (X →ᵇ ℝ) → ℝ :=
  fun f => ∫ x, f x ∂(ρ : Measure X)

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the embedding is continuous for the topology of weak
convergence. -/
theorem continuous_glEmbed {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] : Continuous (glEmbed : ProbabilityMeasure X → _) :=
  continuous_pi fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- **Claim** (O&R, §3.1.1, p. 33), tool: the embedding is injective (Borel measures on a
pseudo-metrizable space are determined by the integrals of bounded continuous functions). -/
theorem glEmbed_injective {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] : Injective (glEmbed : ProbabilityMeasure X → _) :=
  fun _ _ h => ProbabilityMeasure.toMeasure_injective
    (ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun h f)

/-- **Claim** (O&R, §3.1.1, p. 33), tool: mixtures embed as convex combinations. -/
theorem glEmbed_glMix {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ρ σ : ProbabilityMeasure X) :
    glEmbed (glMix t ht ρ σ) = t • glEmbed ρ + (1 - t) • glEmbed σ := by
  funext f
  simp only [glEmbed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact integral_glMix t ht ρ σ (f.integrable _) (f.integrable _)

/-! ### Payoffs in the mixed extension -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- **Claim** (O&R, §3.1.1, p. 33): player `i`'s expected payoff is affine in his own
strategy: `Uᵢ(α₋ᵢ, t ρ + (1 - t) σ) = t Uᵢ(α₋ᵢ, ρ) + (1 - t) Uᵢ(α₋ᵢ, σ)`. -/
theorem measPayoff_update_glMix (u : ι → ((i : ι) → A i) → ℝ)
    (hu : IsBoundedMeasurablePayoff u) (α : MeasMixedProfile A) (i : ι) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ρ σ : ProbabilityMeasure (A i)) :
    measPayoff u (update α i (glMix t ht ρ σ)) i =
      t * measPayoff u (update α i ρ) i + (1 - t) * measPayoff u (update α i σ) i := by
  have hint : ∀ β : ProbabilityMeasure (A i), Integrable (measDev u α i) (β : Measure (A i)) := by
    intro β
    obtain ⟨C, hC⟩ := measDev_abs_le u hu α i
    exact Integrable.of_bound (measDev_measurable u hu α i).aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [measPayoff_update_eq_integral u hu, measPayoff_update_eq_integral u hu,
    measPayoff_update_eq_integral u hu]
  exact integral_glMix t ht ρ σ (hint ρ) (hint σ)

variable [∀ i, TopologicalSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, SecondCountableTopology (A i)]

omit [DecidableEq ι] in
/-- **Claim** (O&R, §3.1.1, p. 33): with continuous payoffs on compact second countable
metrizable action sets, `Uᵢ` is continuous in the profile of mixed strategies (the topology of
weak convergence on each `Δ(Aⱼ)` and the product topology). -/
theorem continuous_measPayoff (u : ι → ((i : ι) → A i) → ℝ) (hu : ∀ i, Continuous (u i))
    (i : ι) : Continuous fun α : MeasMixedProfile A => measPayoff u α i := by
  let ub : ((j : ι) → A j) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨u i, hu i⟩
  have h : (fun α : MeasMixedProfile A => measPayoff u α i) =
      (fun μ : ProbabilityMeasure ((j : ι) → A j) => ∫ a, ub a ∂(μ : Measure _)) ∘
        ProbabilityMeasure.pi := rfl
  rw [h]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ub).comp
    ProbabilityMeasure.continuous_pi

/-! ### The theorem -/

omit [DecidableEq ι] in
/-- **Claim** (O&R, §3.1.1, p. 33), Glicksberg (1952), for compact metrizable action sets: if
every action set is a nonempty compact metrizable space and every payoff function is continuous,
the game has a mixed strategy Nash equilibrium (mixed strategies the Borel probability
measures). Proof: Fan–Glicksberg applied to the best-response correspondence on the image of
the profile space under `glEmbed`. -/
theorem glicksberg_compact [∀ i, Nonempty (A i)] (u : ι → ((i : ι) → A i) → ℝ)
    (hu : ∀ i, Continuous (u i)) : ∃ α : MeasMixedProfile A, IsMeasMixedNE u α := by
  classical
  have hbm : IsBoundedMeasurablePayoff u := by
    intro i
    let ub : ((j : ι) → A j) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨u i, hu i⟩
    refine ⟨(hu i).measurable, ‖ub‖, fun a => ?_⟩
    have h := ub.norm_coe_le_norm a
    rwa [Real.norm_eq_abs] at h
  have hdev : ∀ i (γ : ProbabilityMeasure (A i)),
      Continuous fun p : MeasMixedProfile A × MeasMixedProfile A =>
        measPayoff u (update p.1 i γ) i := fun i γ =>
    (continuous_measPayoff u hu i).comp (continuous_fst.update i continuous_const)
  have hbr : ∀ i, Continuous fun p : MeasMixedProfile A × MeasMixedProfile A =>
      measPayoff u (update p.1 i (p.2 i)) i := fun i =>
    (continuous_measPayoff u hu i).comp
      (continuous_fst.update i ((continuous_apply i).comp continuous_snd))
  let emb : MeasMixedProfile A → (i : ι) → (A i →ᵇ ℝ) → ℝ := fun α i => glEmbed (α i)
  have hemb : Continuous emb := continuous_pi fun i => continuous_glEmbed.comp (continuous_apply i)
  have hinj : Injective emb := fun α β h => funext fun i => glEmbed_injective (congrFun h i)
  let BR : Set (MeasMixedProfile A × MeasMixedProfile A) :=
    {p | ∀ i (γ : ProbabilityMeasure (A i)),
      measPayoff u (update p.1 i γ) i ≤ measPayoff u (update p.1 i (p.2 i)) i}
  let F : ((i : ι) → (A i →ᵇ ℝ) → ℝ) → Set ((i : ι) → (A i →ᵇ ℝ) → ℝ) :=
    fun x => {y | ∃ p ∈ BR, emb p.1 = x ∧ emb p.2 = y}
  have hK : IsCompact (Set.range emb) := isCompact_range hemb
  have hconv : Convex ℝ (Set.range emb) := by
    rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ a b ha hb hab
    have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    obtain rfl : b = 1 - a := by linarith
    exact ⟨fun i => glMix a ht (α i) (β i), funext fun i => glEmbed_glMix a ht (α i) (β i)⟩
  have hne : (Set.range emb).Nonempty :=
    ⟨emb fun i => diracPM (Classical.arbitrary (A i)), _, rfl⟩
  have hFne : ∀ x ∈ Set.range emb, (F x).Nonempty := by
    rintro _ ⟨α, rfl⟩
    have hmax : ∀ i, ∃ β : ProbabilityMeasure (A i), ∀ γ : ProbabilityMeasure (A i),
        measPayoff u (update α i γ) i ≤ measPayoff u (update α i β) i := by
      intro i
      have hc : Continuous fun γ : ProbabilityMeasure (A i) => measPayoff u (update α i γ) i :=
        (continuous_measPayoff u hu i).comp (continuous_const.update i continuous_id)
      obtain ⟨β, -, hβ⟩ := isCompact_univ.exists_isMaxOn
        ⟨diracPM (Classical.arbitrary (A i)), Set.mem_univ _⟩ hc.continuousOn
      exact ⟨β, fun γ => hβ (Set.mem_univ γ)⟩
    choose β hβ using hmax
    exact ⟨emb β, (α, β), fun i γ => hβ i γ, rfl, rfl⟩
  have hFconv : ∀ x ∈ Set.range emb, Convex ℝ (F x) := by
    rintro x - _ ⟨p, hp, hp1, rfl⟩ _ ⟨q, hq, hq1, rfl⟩ a b ha hb hab
    have ht : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    obtain rfl : b = 1 - a := by linarith
    have hpq : q.1 = p.1 := hinj (hq1.trans hp1.symm)
    refine ⟨(p.1, fun i => glMix a ht (p.2 i) (q.2 i)), fun i γ => ?_, hp1,
      funext fun i => glEmbed_glMix a ht (p.2 i) (q.2 i)⟩
    have h1 := hp i γ
    have h2 := hq i γ
    rw [hpq] at h2
    change measPayoff u (update p.1 i γ) i ≤
      measPayoff u (update p.1 i (glMix a ht (p.2 i) (q.2 i))) i
    rw [measPayoff_update_glMix u hbm]
    nlinarith
  have hFK : ∀ x ∈ Set.range emb, F x ⊆ Set.range emb := by
    rintro x - _ ⟨p, -, -, rfl⟩
    exact ⟨p.2, rfl⟩
  have hBR : IsClosed BR := by
    have h : BR = ⋂ i, ⋂ γ : ProbabilityMeasure (A i),
        {p : MeasMixedProfile A × MeasMixedProfile A |
          measPayoff u (update p.1 i γ) i ≤ measPayoff u (update p.1 i (p.2 i)) i} := by
      ext p
      simp only [BR, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [h]
    exact isClosed_iInter fun i => isClosed_iInter fun γ => isClosed_le (hdev i γ) (hbr i)
  have hgraph : IsClosed (LeanEconomics.FixedPoint.graphOn (Set.range emb) F) := by
    have h : LeanEconomics.FixedPoint.graphOn (Set.range emb) F =
        (fun p : MeasMixedProfile A × MeasMixedProfile A => (emb p.1, emb p.2)) '' BR := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨-, p, hp, rfl, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        simp only [Prod.mk.injEq] at h
        exact ⟨⟨p.1, h.1⟩, p, hp, h.1, h.2⟩
    rw [h]
    exact (hBR.isCompact.image ((hemb.comp continuous_fst).prodMk
      (hemb.comp continuous_snd))).isClosed
  obtain ⟨x, -, p, hp, hp1, hp2⟩ :=
    LeanEconomics.FixedPoint.fanGlicksberg hK hconv hne hFne hFconv hFK hgraph
  have hpp : p.2 = p.1 := hinj (hp2.trans hp1.symm)
  refine ⟨p.1, (isMeasMixedNE_iff_update u p.1).mpr fun i β => ?_⟩
  have h := hp i β
  rwa [hpp, update_eq_self] at h

omit [DecidableEq ι] in
/-- **Claim** (O&R, §3.1.1, p. 33), Glicksberg (1952), in the book's setting: if each action
set `Tᵢ` is a nonempty convex compact subset of a Euclidean space and each payoff function is
continuous on `×ᵢ Tᵢ`, the game has a mixed strategy Nash equilibrium (mixed strategies the
Borel probability measures on `Tᵢ`). Convexity is not used (`glicksberg_compact`). -/
theorem claim_3_1_g {m : ι → ℕ} {T : (i : ι) → Set (EuclideanSpace ℝ (Fin (m i)))}
    (hne : ∀ i, (T i).Nonempty) (hcpt : ∀ i, IsCompact (T i)) (_hconv : ∀ i, Convex ℝ (T i))
    {u : ι → ((i : ι) → EuclideanSpace ℝ (Fin (m i))) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi T)) :
    ∃ α : MeasMixedProfile fun i => T i,
      IsMeasMixedNE (fun i (a : (j : ι) → T j) => u i fun j => (a j : EuclideanSpace ℝ (Fin (m j))))
        α := by
  have : ∀ i, CompactSpace (T i) := fun i => isCompact_iff_compactSpace.mp (hcpt i)
  have : ∀ i, Nonempty (T i) := fun i => (hne i).to_subtype
  refine glicksberg_compact _ fun i => ?_
  exact (hcont i).comp_continuous
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
    fun a => Set.mem_univ_pi.mpr fun j => (a j).2

end OR.MixedCorrelatedEvolutionary
