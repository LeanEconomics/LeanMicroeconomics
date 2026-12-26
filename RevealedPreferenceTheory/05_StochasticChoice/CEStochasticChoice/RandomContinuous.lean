/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.ExpectedCounterexamples
import CEStochasticChoice.LotteryMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent

/-!
# Random expected utility with a countably additive probability

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-112). Theorem 7.9 is
false for countably additive probabilities. It becomes true if mixture continuity is replaced by a
stronger property: the measure `P_A` is weakly continuous in the finite set `A`, for the Hausdorff
distance (`SetContinuous`). The main result is `theorem_7_9_countably_additive`.

*Necessity.* If the finite sets `B k` converge to `A`, then for every utility vector with a unique
maximizer in `A` and in each `B k` the maximizers converge; use dominated convergence.

*Sufficiency.* Continuity gives, for every set `S` of the algebra, a closed set `T` of the algebra
that is contained in `S` up to the constant utility vectors and has almost the same probability.
Utility vectors can be normalized to a compact set, so a decreasing sequence of sets of the algebra
with empty intersection has probabilities converging to zero, and the finitely additive probability
of Theorem 7.9 extends to a measure by Carathéodory's theorem.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The Borel measure `P_A` is weakly **continuous in the choice set** `A`: if the finite set `B` is
close to `A` in the Hausdorff distance, then the expected value of a continuous function under
`P_B` is close to the one under `P_A`. -/
def SetContinuous (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ A : Finset (Lottery Y), A.Nonempty → ∀ f : Lottery Y → ℝ, Continuous f → ∀ ε > 0, ∃ δ > 0,
    ∀ B : Finset (Lottery Y), B.Nonempty → (∀ a ∈ A, ∃ b ∈ B, dist a b < δ) →
      (∀ b ∈ B, ∃ a ∈ A, dist a b < δ) → |expect C B f - expect C A f| < ε

/-- Continuity in the choice set implies mixture continuity. -/
theorem SetContinuous.mixtureContinuous {C : ChoiceProbabilities (Lottery Y)}
    (h : SetContinuous C) : MixtureContinuous C := by
  intro A B hA hB f hf
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h _ (mixSet_nonempty t hA hB) f hf ε hε
  have h1 : ∀ᶠ s in nhds t, ∀ a ∈ A, ∀ b ∈ B, dist (mix s a b) (mix t a b) < δ :=
    (Filter.eventually_all_finset A).2 fun a _ => (Filter.eventually_all_finset B).2 fun b _ =>
      (Metric.tendsto_nhds.1 ((continuous_mix a b).tendsto t)) δ hδ
  refine h1.mono fun s hs => ?_
  rw [Real.dist_eq]
  refine hd _ (mixSet_nonempty s hA hB) (fun z hz => ?_) fun z hz => ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mixSet.1 hz
    exact ⟨_, mix_mem_mixSet s ha hb, by rw [dist_comm]; exact hs a ha b hb⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_mixSet.1 hz
    exact ⟨_, mix_mem_mixSet t ha hb, by rw [dist_comm]; exact hs a ha b hb⟩

/-! ### Necessity -/

theorem abs_dot_sub_le (u : Y → ℝ) (x y : Lottery Y) :
    |u ⬝ᵥ x.1 - u ⬝ᵥ y.1| ≤ (∑ i, |u i|) * dist x y := by
  rw [← dotProduct_sub, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : dist (x.1 i) (y.1 i) ≤ dist x.1 y.1 := dist_le_pi_dist x.1 y.1 i
  rwa [Real.dist_eq] at h1

/-- The maximizers of a utility vector converge if the choice sets converge. -/
theorem tendsto_maximizer {A : Finset (Lottery Y)} {B : ℕ → Finset (Lottery Y)} {δ : ℕ → ℝ}
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) (h1 : ∀ k, ∀ a ∈ A, ∃ b ∈ B k, dist a b < δ k)
    (h2 : ∀ k, ∀ b ∈ B k, ∃ a ∈ A, dist a b < δ k) {u : Y → ℝ} {x : Lottery Y} (hx : x ∈ A)
    (hu : u ∈ cell A x) {b : ℕ → Lottery Y} (hb : ∀ k, b k ∈ B k)
    (hmax : ∀ k, u ∈ optSet (B k) (b k)) : Filter.Tendsto b Filter.atTop (nhds x) := by
  set L : ℝ := ∑ i, |u i| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h3 : ∀ᶠ k in Filter.atTop, ∀ a ∈ A, a ≠ x → 2 * L * δ k < u ⬝ᵥ x.1 - u ⬝ᵥ a.1 := by
    refine (Filter.eventually_all_finset A).2 fun a ha => ?_
    by_cases hax : a = x
    · exact Filter.Eventually.of_forall fun k h => (h hax).elim
    · have h4 := hδ.const_mul (2 * L)
      rw [mul_zero] at h4
      exact (h4.eventually_lt_const (sub_pos.2 (hu a ha hax))).mono fun k h _ => h
  have h5 : ∀ᶠ k in Filter.atTop, dist (b k) x ≤ δ k := by
    refine h3.mono fun k hk => ?_
    obtain ⟨a, ha, hab⟩ := h2 k (b k) (hb k)
    obtain ⟨b', hb', hxb⟩ := h1 k x hx
    have e1 := (abs_le.1 (abs_dot_sub_le u x b')).2
    have e2 := (abs_le.1 (abs_dot_sub_le u a (b k))).1
    have e3 := hmax k b' hb'
    have e4 := mul_le_mul_of_nonneg_left hxb.le hL0
    have e5 := mul_le_mul_of_nonneg_left hab.le hL0
    have hax : a = x := by
      by_contra hne
      have := hk a ha hne
      linarith
    rw [← hax, dist_comm]
    exact hab.le
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun k => dist_nonneg) h5 hδ

/-- Expected values converge along converging choice sets, if the choice probabilities come from a
random utility vector `U` with almost surely unique maximizers. -/
theorem tendsto_expect_of_random {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {C : ChoiceProbabilities (Lottery Y)}
    {U : Ω → Y → ℝ} (hU : ∀ S ∈ optAlgebra Y, MeasurableSet (U ⁻¹' S))
    (heq : ∀ A : Finset (Lottery Y), ∀ x ∈ A, C.P A x = μ.real (U ⁻¹' cell A x))
    (hae : ∀ A : Finset (Lottery Y), A.Nonempty → ∀ᵐ ω ∂μ, U ω ∈ uniqueMax A)
    {A : Finset (Lottery Y)} (hA : A.Nonempty) {B : ℕ → Finset (Lottery Y)}
    (hB : ∀ k, (B k).Nonempty) {δ : ℕ → ℝ} (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (h1 : ∀ k, ∀ a ∈ A, ∃ b ∈ B k, dist a b < δ k)
    (h2 : ∀ k, ∀ b ∈ B k, ∃ a ∈ A, dist a b < δ k) {f : Lottery Y → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun k => expect C (B k) f) Filter.atTop (nhds (expect C A f)) := by
  classical
  have := compactSpace_lottery Y
  let F : Finset (Lottery Y) → Ω → ℝ := fun D ω =>
    ∑ x ∈ D, (U ⁻¹' cell D x).indicator (fun _ => f x) ω
  have hmeas : ∀ (D : Finset (Lottery Y)) (x : Lottery Y), MeasurableSet (U ⁻¹' cell D x) :=
    fun D x => hU _ (cell_mem D x)
  have hint : ∀ D : Finset (Lottery Y), ∫ ω, F D ω ∂μ = expect C D f := by
    intro D
    rw [MeasureTheory.integral_finsetSum _ fun x _ =>
      (MeasureTheory.integrable_const (f x)).indicator (hmeas D x), expect]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MeasureTheory.integral_indicator_const _ (hmeas D x), heq D x hx, smul_eq_mul]
  have hval : ∀ (D : Finset (Lottery Y)) (x : Lottery Y), x ∈ D → ∀ ω, U ω ∈ cell D x →
      F D ω = f x := by
    intro D x hx ω hω
    refine (Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_).trans
      (Set.indicator_of_mem (s := U ⁻¹' cell D x) hω _)
    exact Set.indicator_of_notMem (s := U ⁻¹' cell D y)
      (fun h => Set.disjoint_left.1 (cells_disjoint hy hx hne) h hω) _
  have huniq : ∀ (D : Finset (Lottery Y)) (u : Y → ℝ), u ∈ uniqueMax D →
      ∃ x ∈ D, u ∈ cell D x := by
    intro D u hu
    rw [uniqueMax_eq] at hu
    simpa using hu
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  simp only [← hint]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => K) (fun k => ?_)
    (MeasureTheory.integrable_const K) (fun k => ?_) ?_
  · exact (Finset.measurable_fun_sum _ fun x _ =>
      measurable_const.indicator (hmeas (B k) x)).aestronglyMeasurable
  · refine (hae _ (hB k)).mono fun ω hω => ?_
    obtain ⟨x, hx, hc⟩ := huniq _ _ hω
    rw [hval _ x hx ω hc]
    exact hK x (Set.mem_univ x)
  · filter_upwards [hae A hA, MeasureTheory.ae_all_iff.2 fun k => hae _ (hB k)] with ω h3 h4
    obtain ⟨x, hx, hc⟩ := huniq _ _ h3
    choose b hb hbc using fun k => huniq _ _ (h4 k)
    rw [hval _ x hx ω hc]
    have h5 := tendsto_maximizer hδ h1 h2 hx hc hb fun k => cell_subset_optSet _ _ (hbc k)
    exact ((hf.tendsto x).comp h5).congr fun k => (hval _ (b k) (hb k) ω (hbc k)).symm

/-- A system rationalized by a countably additive regular probability is continuous in the choice
set. -/
theorem CountablyRationalizes.setContinuous {C : ChoiceProbabilities (Lottery Y)}
    {μ : OptMeasure Y} (h : CountablyRationalizes C μ) : SetContinuous C := by
  intro A hA f hf ε hε
  by_contra hn
  push Not at hn
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose B hB h1 h2 h3 using fun k : ℕ => hn (1 / ((k : ℝ) + 1)) (hpos k)
  have hprob : @MeasureTheory.IsProbabilityMeasure _ (optSigma Y) μ :=
    @MeasureTheory.IsProbabilityMeasure.mk _ (optSigma Y) μ h.prob
  have h4 := @tendsto_expect_of_random Y _ (Y → ℝ) (optSigma Y) μ hprob C id
    (fun S hS => measurable_of_optAlgebra hS) (fun A x hx => (h.finAdd.cell_eq hx).symm)
    (fun A hA => (@MeasureTheory.prob_compl_eq_zero_iff _ (optSigma Y) μ _ hprob
      (measurable_of_optAlgebra (uniqueMax_mem A))).2 (h.regular A hA)) A hA B hB _
    tendsto_one_div_add_atTop_nhds_zero_nat h1 h2 f hf
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h4) ε hε).exists
  rw [Real.dist_eq] at hk
  exact absurd hk (not_lt.2 (h3 k))

/-! ### Sufficiency -/

theorem IsFinAddProb.biUnion_le {Ω : Type*} {𝒜 : Set (Set Ω)} {m : Set Ω → ℝ}
    (h : IsFinAddProb 𝒜 m) (h𝒜 : MeasureTheory.IsSetAlgebra 𝒜) {ι : Type*} (s : Finset ι)
    (f : ι → Set Ω) (hf : ∀ i ∈ s, f i ∈ 𝒜) : m (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.empty h𝒜]
  | insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self _ _)
    have hs' : ∀ i ∈ s, f i ∈ 𝒜 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hT := h𝒜.biUnion_mem s hs'
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← Set.union_sdiff_self,
      h.add _ ha' _ (h𝒜.sdiff_mem hT ha') Set.disjoint_sdiff_right]
    have := h.mono h𝒜 (h𝒜.sdiff_mem hT ha') hT Set.sdiff_subset
    linarith [ih hs']

open Classical in
/-- The lottery that gives prize `i` for sure. -/
noncomputable def sureLottery (i : Y) : Lottery Y :=
  ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

theorem sureLottery_dot (u : Y → ℝ) (i : Y) : u ⬝ᵥ (sureLottery i).1 = u i := by
  classical
  simp [sureLottery]

/-- The constant utility vectors: indifference between all lotteries. -/
def constVec (Y : Type*) : Set (Y → ℝ) := {u | ∀ i j, u i = u j}

/-- With two or more prizes, a set of constant utility vectors has probability zero. -/
theorem FinAddRationalizes.const_null [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y)
    (hc : S ⊆ constVec Y) : m S = 0 := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  obtain ⟨i, j, hij⟩ := exists_pair_ne Y
  have hne : sureLottery i ≠ sureLottery j := by
    intro e
    have h1 : (sureLottery i).1 i = (sureLottery j).1 i := by rw [e]
    simp only [sureLottery, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
    exact one_ne_zero h1
  let A : Finset (Lottery Y) := {sureLottery i, sureLottery j}
  have h1 : S ⊆ (uniqueMax A)ᶜ := by
    rintro u hu ⟨x, -, hx⟩
    have key : ∀ y ∈ A, y = x := by
      intro y hy
      refine hx y ⟨hy, fun z hz => ?_⟩
      have hd : ∀ w ∈ A, u ⬝ᵥ w.1 = u i := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact sureLottery_dot u i
        · rw [Finset.mem_singleton.1 hw, sureLottery_dot]
          exact hc hu j i
      rw [hd z hz, hd y hy]
    exact hne ((key _ (by simp [A])).trans (key _ (by simp [A])).symm)
  have h2 := h.prob.mono hal hS (hal.compl_mem (uniqueMax_mem A)) h1
  rw [h.prob.compl hal (uniqueMax_mem A), h.regular A ⟨sureLottery i, by simp [A]⟩, sub_self] at h2
  exact le_antisymm h2 (h.prob.nonneg S hS)

/-- If prize probabilities in `z` are positive, a nonconstant utility vector prefers some sure prize
to `z`. -/
theorem exists_sure_gt {z : Lottery Y} (hz : ∀ i, 0 < z.1 i) {u : Y → ℝ} (hu : u ∉ constVec Y) :
    ∃ i, u ⬝ᵥ z.1 < u i := by
  by_contra hn
  push Not at hn
  have h1 : ∑ i, z.1 i * (u ⬝ᵥ z.1 - u i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z.2.2, one_mul]
    rw [dotProduct_comm, dotProduct, sub_self]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hz i).le (sub_nonneg.2 (hn i))).1 h1
  have h3 : ∀ i, u i = u ⬝ᵥ z.1 := fun i => by
    have := (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_left (hz i).ne'
    linarith
  exact hu fun i j => by rw [h3 i, h3 j]

theorem isClosed_optSet (A : Finset (Lottery Y)) (x : Lottery Y) : IsClosed (optSet A x) := by
  have e : optSet A x = ⋂ y ∈ A, {u | u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1} := by
    ext u
    simp [optSet]
  rw [e]
  refine isClosed_biInter fun y _ => isClosed_le ?_ ?_ <;>
  · unfold dotProduct
    fun_prop

/-- The weights `1 / (k + 2)` in the unit interval. -/
noncomputable def smallWeight (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith⟩

theorem tendsto_smallWeight : Filter.Tendsto smallWeight Filter.atTop (nhds 0) := by
  rw [tendsto_subtype_rng]
  have h1 : Filter.Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h1.congr fun k => ?_
  change _ = 1 / ((k : ℝ) + 2)
  push_cast
  ring_nf

/-- **Inner approximation of a cell** by a closed set of the algebra. -/
theorem exists_closed_inner_cell [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (hs : SetContinuous C)
    {B : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ B) {η : ℝ} (hη : 0 < η) :
    ∃ T ∈ optAlgebra Y, IsClosed T ∧ T \ constVec Y ⊆ cell B x ∧ m (cell B x \ T) ≤ η := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  obtain ⟨z, t0, h0, h1, hz⟩ := exists_mix_eq_bary (Y := Y)
  let t : unitInterval := ⟨t0, h0.le, h1.le⟩
  have hzpos : ∀ i, 0 < z.1 i := by
    intro i
    obtain ⟨w, hw⟩ := hz t le_rfl (sureLottery i)
    rw [← hw, mix_apply]
    have e : (sureLottery i).1 i = 1 := by simp [sureLottery]
    have := mul_nonneg (sub_pos.2 h1).le (w.2.1 i)
    rw [e, mul_one]
    exact add_pos_of_pos_of_nonneg h0 this
  obtain ⟨w, hw⟩ := hz t le_rfl x
  set E : Finset (Lottery Y) := mixSet t B {w} with hE
  have hzE : z ∈ E := hw ▸ mix_mem_mixSet t hx (Finset.mem_singleton_self w)
  have hPE : C.P E z = C.P B x := by
    have := h.linear t h0 h1 B x hx w
    rwa [hw] at this
  obtain ⟨g, hg, hgz, hg0⟩ := exists_separating E z
  let f : Lottery Y → ℝ := fun y => |g y|
  have hf : Continuous f := hg.abs
  have hfz : f z = 1 := by simp [f, hgz]
  have hf0 : ∀ a ∈ E, a ≠ z → f a = 0 := fun a ha hne => by simp [f, hg0 a ha hne]
  -- the perturbed decision problems
  let D : unitInterval → Finset (Lottery Y) := fun r =>
    insert z (((E.erase z) ×ˢ (Finset.univ : Finset Y)).image fun p => mix r (sureLottery p.2) p.1)
  obtain ⟨δ, hδ, hclose⟩ := hs E ⟨z, hzE⟩ f hf (η / 2) (by positivity)
  have e1 : ∀ᶠ r in nhds (0 : unitInterval), ∀ e ∈ E, ∀ i ∈ (Finset.univ : Finset Y),
      dist (mix r (sureLottery i) e) e < δ := by
    refine (Filter.eventually_all_finset E).2 fun e _ => (Filter.eventually_all_finset _).2
      fun i _ => ?_
    have h2 := (continuous_mix (sureLottery i) e).tendsto 0
    rw [mix_zero] at h2
    exact Metric.tendsto_nhds.1 h2 δ hδ
  have e2 : ∀ᶠ r in nhds (0 : unitInterval), ∀ e ∈ E.erase z, ∀ i ∈ (Finset.univ : Finset Y),
      f (mix r (sureLottery i) e) < η / 2 := by
    refine (Filter.eventually_all_finset _).2 fun e he => (Filter.eventually_all_finset _).2
      fun i _ => ?_
    have h2 := (hf.comp (continuous_mix (sureLottery i) e)).tendsto 0
    simp only [Function.comp_apply, mix_zero] at h2
    rw [hf0 e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)] at h2
    exact h2.eventually_lt_const (by positivity)
  obtain ⟨k, hk1, hk2⟩ := (tendsto_smallWeight.eventually (e1.and e2)).exists
  set r := smallWeight k with hr
  have hr0 : 0 < (r : ℝ) := by
    change 0 < 1 / ((k : ℝ) + 2)
    positivity
  have hr1 : (r : ℝ) < 1 := by
    change 1 / ((k : ℝ) + 2) < 1
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hzD : z ∈ D r := Finset.mem_insert_self _ _
  have hDmem : ∀ e ∈ E.erase z, ∀ i, mix r (sureLottery i) e ∈ D r := fun e he i =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(e, i), by simpa using he, rfl⟩)
  have hDcases : ∀ y ∈ D r, y = z ∨ ∃ e ∈ E.erase z, ∃ i, mix r (sureLottery i) e = y := by
    intro y hy
    rcases Finset.mem_insert.1 hy with hy | hy
    · exact Or.inl hy
    · obtain ⟨⟨e, i⟩, hp, rfl⟩ := Finset.mem_image.1 hy
      exact Or.inr ⟨e, (Finset.mem_product.1 hp).1, i, rfl⟩
  obtain ⟨i0, -⟩ := exists_pair_ne Y
  have h3 := hclose (D r) ⟨z, hzD⟩ (fun e he => by
      by_cases hez : e = z
      · exact ⟨z, hzD, by rw [hez, dist_self]; exact hδ⟩
      · exact ⟨_, hDmem e (Finset.mem_erase.2 ⟨hez, he⟩) i0, by
          rw [dist_comm]; exact hk1 e he i0 (Finset.mem_univ _)⟩) fun y hy => by
      rcases hDcases y hy with rfl | ⟨e, he, i, rfl⟩
      · exact ⟨y, hzE, by rw [dist_self]; exact hδ⟩
      · exact ⟨e, Finset.mem_of_mem_erase he, by
          rw [dist_comm]; exact hk1 e (Finset.mem_of_mem_erase he) i (Finset.mem_univ _)⟩
  have h4 : expect C E f = C.P B x := by
    rw [expect, Finset.sum_eq_single_of_mem z hzE fun y hy hne => by rw [hf0 y hy hne, mul_zero],
      hfz, mul_one, hPE]
  have h5 : expect C (D r) f ≤ C.P (D r) z + η / 2 := by
    rw [expect, ← Finset.add_sum_erase _ _ hzD, hfz, mul_one]
    have h6 : ∑ y ∈ (D r).erase z, C.P (D r) y * f y ≤
        ∑ y ∈ (D r).erase z, C.P (D r) y * (η / 2) := by
      refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (C.nonneg _ _)
      rcases hDcases y (Finset.mem_of_mem_erase hy) with e | ⟨e, he, i, rfl⟩
      · exact (Finset.ne_of_mem_erase hy e).elim
      · exact (hk2 e he i (Finset.mem_univ _)).le
    have h7 := Finset.add_sum_erase (D r) (C.P (D r)) hzD
    rw [C.sum_eq_one _ ⟨z, hzD⟩] at h7
    rw [← Finset.sum_mul] at h6
    have h8 : ∑ y ∈ (D r).erase z, C.P (D r) y ≤ 1 := by linarith [C.nonneg (D r) z]
    have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ η / 2)
    linarith
  have h6 : C.P B x - η ≤ m (optSet (D r) z) := by
    rw [← h.eq _ _ hzD]
    have := (abs_lt.1 h3).1
    linarith
  have hT := optSet_mem hzD
  have hsub : optSet (D r) z \ constVec Y ⊆ cell B x := by
    rintro u ⟨hu, hnc⟩ b hb hne
    obtain ⟨i, hi⟩ := exists_sure_gt hzpos hnc
    have hbz : mix t b w ≠ z := fun e => hne (mix_right_cancel h0 (e.trans hw.symm))
    have h7 := hu _ (hDmem _ (Finset.mem_erase.2
      ⟨hbz, mix_mem_mixSet t hb (Finset.mem_singleton_self w)⟩) i)
    rw [mix_dot, sureLottery_dot] at h7
    have h8 := mul_lt_mul_of_pos_left hi hr0
    have h9 : (1 - (r : ℝ)) * (u ⬝ᵥ (mix t b w).1) < (1 - r) * (u ⬝ᵥ z.1) := by linarith
    have h10 := lt_of_mul_lt_mul_left h9 (sub_pos.2 hr1).le
    rw [← hw, mix_dot, mix_dot] at h10
    exact lt_of_mul_lt_mul_left (by linarith) h0.le
  refine ⟨optSet (D r) z, hT, isClosed_optSet _ _, hsub, ?_⟩
  have h7 := h.prob.inter_add_diff hal (cell_mem B x) hT
  have h8 := h.prob.inter_add_diff hal hT (cell_mem B x)
  have h9 : m (optSet (D r) z \ cell B x) = 0 :=
    h.const_null (hal.sdiff_mem hT (cell_mem B x)) fun u hu => by
      by_contra hnc
      exact hu.2 (hsub ⟨hu.1, hnc⟩)
  rw [Set.inter_comm] at h8
  rw [h.cell_eq hx] at h7
  linarith

/-- **Inner approximation** of the sets of the algebra by closed sets of the algebra. -/
theorem exists_closed_inner [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (hs : SetContinuous C) {S : Set (Y → ℝ)}
    (hS : S ∈ optAlgebra Y) {η : ℝ} (hη : 0 < η) :
    ∃ T ∈ optAlgebra Y, IsClosed T ∧ T \ constVec Y ⊆ S ∧ m (S \ T) ≤ η := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  obtain ⟨B, hB, hd⟩ := exists_decides hS
  have hcard : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  choose! T hT hcl hsub hm using fun (b : Lottery Y) (hb : b ∈ B) =>
    exists_closed_inner_cell h hs hb (div_pos hη hcard)
  let J := B.filter fun b => cell B b ⊆ S
  have hJ : ∀ b ∈ J, b ∈ B := fun b hb => (Finset.mem_filter.1 hb).1
  have hJT := hal.biUnion_mem J fun b hb => hT b (hJ b hb)
  refine ⟨⋃ b ∈ J, T b, hJT, ?_, ?_, ?_⟩
  · exact J.finite_toSet.isClosed_biUnion fun b hb => hcl b (hJ b hb)
  · rintro u ⟨hu, hnc⟩
    simp only [Set.mem_iUnion] at hu
    obtain ⟨b, hb, hu⟩ := hu
    exact (Finset.mem_filter.1 hb).2 (hsub b (hJ b hb) ⟨hu, hnc⟩)
  · have hU := uniqueMax_mem B
    have hD := hal.sdiff_mem hS hJT
    have hJ' : ∀ b ∈ J, cell B b \ T b ∈ optAlgebra Y := fun b hb =>
      hal.sdiff_mem (cell_mem B b) (hT b (hJ b hb))
    rw [← h.prob.inter_of_one hal hD hU (h.regular B hB)]
    have h1 : (S \ ⋃ b ∈ J, T b) ∩ uniqueMax B ⊆ ⋃ b ∈ J, (cell B b \ T b) := by
      rintro u ⟨⟨huS, huT⟩, huU⟩
      rw [uniqueMax_eq] at huU
      simp only [Set.mem_iUnion] at huU huT ⊢
      obtain ⟨b, hb, hu⟩ := huU
      have hbJ : b ∈ J := Finset.mem_filter.2
        ⟨hb, (hd b hb).resolve_right fun hdis => Set.disjoint_left.1 hdis hu huS⟩
      exact ⟨b, hbJ, hu, fun h' => huT ⟨b, hbJ, h'⟩⟩
    refine (h.prob.mono hal (hal.inter_mem hD hU) (hal.biUnion_mem J hJ') h1).trans ?_
    refine (h.prob.biUnion_le hal J _ hJ').trans ?_
    refine (Finset.sum_le_sum fun b hb => hm b (hJ b hb)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hcard, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    exact_mod_cast Finset.card_filter_le _ _

/-- The sets of the algebra are invariant under positive affine changes of the utility vector. -/
theorem optAlgebra_affine {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y) {k : ℝ} (hk : 0 < k) (c : ℝ)
    (u : Y → ℝ) : (fun i => k * u i + c) ∈ S ↔ u ∈ S := by
  induction hS using MeasureTheory.generateSetAlgebra_induction with
  | base S hS =>
    obtain ⟨A, x, -, rfl⟩ := hS
    exact claim_7_3_scale_translation A x u hk c
  | empty => exact Iff.rfl
  | compl S _ ih => exact not_congr ih
  | union S T _ _ ihS ihT => exact or_congr ihS ihT

/-- Normalized utility vectors: values in `[0, 1]`, with `0` and `1` attained. -/
def normalizedVec (Y : Type*) : Set (Y → ℝ) :=
  Set.Icc 0 1 ∩ ({v | ∃ i, v i = 0} ∩ {v | ∃ i, v i = 1})

theorem isCompact_normalizedVec (Y : Type*) [Finite Y] : IsCompact (normalizedVec Y) := by
  have key : ∀ c : ℝ, IsClosed {v : Y → ℝ | ∃ i, v i = c} := by
    intro c
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const
  exact isCompact_Icc.inter_right ((key 0).inter (key 1))

omit [Fintype Y] in
/-- Every nonconstant utility vector has a normalization. -/
theorem exists_normalized [Finite Y] {u : Y → ℝ} (hu : u ∉ constVec Y) :
    ∃ k > 0, ∃ c : ℝ, (fun i => k * u i + c) ∈ normalizedVec Y := by
  have hn : ¬ ∀ i j, u i = u j := hu
  simp only [not_forall] at hn
  obtain ⟨a, b, hab⟩ := hn
  have : Nonempty Y := ⟨a⟩
  obtain ⟨i, hi⟩ := Finite.exists_min u
  obtain ⟨j, hj⟩ := Finite.exists_max u
  have hij : 0 < u j - u i := by
    by_contra hle
    push Not at hle
    exact hab (by linarith [hi a, hi b, hj a, hj b])
  refine ⟨1 / (u j - u i), by positivity, -(1 / (u j - u i) * u i), ⟨fun l => ?_, fun l => ?_⟩,
    ⟨i, by ring⟩, ⟨j, ?_⟩⟩
  · change 0 ≤ 1 / (u j - u i) * u l + -(1 / (u j - u i) * u i)
    have := mul_nonneg (one_div_pos.2 hij).le (sub_nonneg.2 (hi l))
    linarith
  · change 1 / (u j - u i) * u l + -(1 / (u j - u i) * u i) ≤ 1
    have e : 1 / (u j - u i) * u l + -(1 / (u j - u i) * u i) = (u l - u i) / (u j - u i) := by ring
    rw [e, div_le_one hij]
    linarith [hj l]
  · change 1 / (u j - u i) * u j + -(1 / (u j - u i) * u i) = 1
    have e : 1 / (u j - u i) * u j + -(1 / (u j - u i) * u i) = (u j - u i) / (u j - u i) := by ring
    rw [e, div_self hij.ne']

theorem sum_geometric_bound (η : ℝ) (hη : 0 < η) (k : ℕ) :
    ∑ i ∈ Finset.range k, η / 2 ^ (i + 2) ≤ η / 2 := by
  have h : ∑ i ∈ Finset.range k, η / 2 ^ (i + 2) = η / 2 - η / 2 ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  rw [h]
  have : 0 < η / 2 ^ (k + 1) := by positivity
  linarith

/-- **Continuity at the empty set** of the finitely additive probability. -/
theorem exists_small_of_antitone [Nontrivial Y] {C : ChoiceProbabilities (Lottery Y)}
    {m : Set (Y → ℝ) → ℝ} (h : FinAddRationalizes C m) (hs : SetContinuous C)
    {s : ℕ → Set (Y → ℝ)} (hS : ∀ k, s k ∈ optAlgebra Y) (ha : Antitone s) (he : ⋂ k, s k = ∅)
    {η : ℝ} (hη : 0 < η) : ∃ k, m (s k) < η := by
  classical
  have hal := isSetAlgebra_optAlgebra Y
  by_contra hn
  push Not at hn
  choose T hT hcl hsub hm using fun k : ℕ =>
    exists_closed_inner h hs (hS k) (show 0 < η / 2 ^ (k + 2) by positivity)
  let R : ℕ → Set (Y → ℝ) := fun k => ⋂ i ∈ Finset.range (k + 1), T i
  have hR : ∀ k, R k ∈ optAlgebra Y := fun k => hal.biInter_mem _ fun i _ => hT i
  -- the finite intersections contain nonconstant vectors
  have h1 : ∀ k, ∃ u ∈ R k, u ∉ constVec Y := by
    intro k
    by_contra hno
    push Not at hno
    have h2 : m (s k ∩ R k) = 0 :=
      h.const_null (hal.inter_mem (hS k) (hR k)) fun u hu => hno u hu.2
    have h3 := h.prob.inter_add_diff hal (hS k) (hR k)
    have h4 : s k \ R k ⊆ ⋃ i ∈ Finset.range (k + 1), (s i \ T i) := by
      rintro u ⟨hu, hu'⟩
      simp only [R, Set.mem_iInter, not_forall] at hu'
      obtain ⟨i, hi, hui⟩ := hu'
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hu, hui⟩
    have hmem : ∀ i ∈ Finset.range (k + 1), s i \ T i ∈ optAlgebra Y := fun i _ =>
      hal.sdiff_mem (hS i) (hT i)
    have h5 := (h.prob.mono hal (hal.sdiff_mem (hS k) (hR k)) (hal.biUnion_mem _ hmem) h4).trans
      (h.prob.biUnion_le hal _ _ hmem)
    have h6 := (h5.trans (Finset.sum_le_sum fun i _ => hm i)).trans
      (sum_geometric_bound η hη (k + 1))
    linarith [hn k]
  have h2 : (⋂ k, normalizedVec Y ∩ R k).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun k => ?_)
      (fun k => ?_) ?_ fun k => ?_
    · refine Set.inter_subset_inter_right _ fun u hu => ?_
      simp only [R, Set.mem_iInter, Finset.mem_range] at hu ⊢
      exact fun i hi => hu i (by omega)
    · obtain ⟨u, hu, hnc⟩ := h1 k
      obtain ⟨c, hc, d, hv⟩ := exists_normalized hnc
      exact ⟨_, hv, (optAlgebra_affine (hR k) hc d u).2 hu⟩
    · exact (isCompact_normalizedVec Y).inter_right
        (isClosed_biInter fun i _ => hcl i)
    · exact (isCompact_normalizedVec Y).isClosed.inter (isClosed_biInter fun i _ => hcl i)
  obtain ⟨v, hv⟩ := h2
  simp only [Set.mem_iInter] at hv
  have hnc : v ∉ constVec Y := by
    obtain ⟨⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩, -⟩ := hv 0
    intro hc
    have := hc i j
    rw [hi, hj] at this
    exact zero_ne_one this
  have h3 : v ∈ ⋂ k, s k := by
    refine Set.mem_iInter.2 fun k => hsub k ⟨?_, hnc⟩
    have := (hv k).2
    simp only [R, Set.mem_iInter, Finset.mem_range] at this
    exact this k (by omega)
  rw [he] at h3
  exact h3

/-- The finitely additive probability of Theorem 7.9 as a content with values in `[0, ∞]`. -/
noncomputable def probContent {m : Set (Y → ℝ) → ℝ} (hm : IsFinAddProb (optAlgebra Y) m) :
    MeasureTheory.AddContent ENNReal (optAlgebra Y) where
  toFun S := ENNReal.ofReal (m S)
  empty' := by rw [hm.empty (isSetAlgebra_optAlgebra Y), ENNReal.ofReal_zero]
  sUnion' I hI hd _ := by
    have h1 := hm.sum_biUnion (isSetAlgebra_optAlgebra Y) I id (fun S hS => hI hS)
      fun S hS T hT hne => hd hS hT hne
    simp only [id] at h1
    rw [Set.sUnion_eq_biUnion]
    simp only [Finset.mem_coe]
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun S hS => hm.nonneg S (hI hS)]

/-- **Theorem 7.9 for countably additive probabilities, sufficiency**: a monotone, linear and
extreme system that is continuous in the choice set is rationalized, as on p. 109, by a regular
probability measure on the σ-algebra generated by the sets `N(A, x)`. -/
theorem countablyRationalizable_of_setContinuous {C : ChoiceProbabilities (Lottery Y)}
    (hm : C.Regular) (hl : LinearRule C) (he : ExtremeRule C) (hs : SetContinuous C) :
    CountablyRationalizable C := by
  classical
  rcases subsingleton_or_nontrivial Y with hY | hY
  · -- at most one prize: at most one lottery
    have hone : ∀ x y : Lottery Y, x = y := by
      intro x y
      apply Subtype.ext
      funext i
      have h1 := x.2.2
      have h2 := y.2.2
      rw [Fintype.sum_subsingleton _ i] at h1 h2
      rw [h1, h2]
    have hopt : ∀ A : Finset (Lottery Y), ∀ x, optSet A x = Set.univ := fun A x =>
      Set.eq_univ_of_forall fun u y _ => by rw [hone y x]
    refine countablyRationalizable_of_borel (MeasureTheory.Measure.dirac 0)
      MeasureTheory.measure_univ (fun A x hx => ?_) fun A hA => ?_
    · have e : A = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y _ => hone y x⟩
      have h1 := C.sum_eq_one A ⟨x, hx⟩
      rw [hopt, MeasureTheory.measure_univ, ENNReal.toReal_one, ← h1]
      exact (Finset.sum_eq_single_of_mem x hx fun y _ hne => (hne (hone y x)).elim).symm
    · obtain ⟨x, hx⟩ := hA
      have e : uniqueMax A = Set.univ := Set.eq_univ_of_forall fun u =>
        ⟨x, ⟨hx, by rw [hopt]; exact Set.mem_univ u⟩, fun y _ => hone y x⟩
      rw [e, MeasureTheory.measure_univ]
  · have h := theorem_7_9_sufficiency hm hl he hs.mixtureContinuous
    set m := rationalizingProb C with hmdef
    have hal := isSetAlgebra_optAlgebra Y
    have hgen : optSigma Y = MeasurableSpace.generateFrom (optAlgebra Y) :=
      (MeasureTheory.generateFrom_generateSetAlgebra_eq).symm
    have hsub : (probContent h.prob).IsSigmaSubadditive := by
      refine MeasureTheory.isSigmaSubadditive_of_addContent_iUnion_eq_tsum hal.isSetRing ?_
      refine MeasureTheory.addContent_iUnion_eq_sum_of_tendsto_zero hal.isSetRing _
        (fun S _ => ENNReal.ofReal_ne_top) fun s hS ha hemp => ?_
      have h1 : Filter.Tendsto (fun k => m (s k)) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨k, hk⟩ := exists_small_of_antitone h hs hS ha hemp hη
        refine ⟨k, fun l hl => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.prob.nonneg _ (hS l))]
        exact (h.prob.mono hal (hS l) (hS k) (ha hl)).trans_lt hk
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    let μ : OptMeasure Y := @MeasureTheory.AddContent.measure _ _ (optSigma Y)
      (probContent h.prob) hal.isSetRing.isSetSemiring hgen.le hsub
    have hμ : ∀ S ∈ optAlgebra Y, μ S = ENNReal.ofReal (m S) := fun S hS =>
      @MeasureTheory.AddContent.measure_eq _ _ _ (optSigma Y) (probContent h.prob)
        hal.isSetRing.isSetSemiring hgen hsub hS
    refine ⟨μ, ?_, fun A x hx => ?_, fun A hA => ?_⟩
    · rw [hμ _ hal.univ_mem, h.prob.univ, ENNReal.ofReal_one]
    · rw [hμ _ (optSet_mem hx), ENNReal.toReal_ofReal (h.prob.nonneg _ (optSet_mem hx)),
        h.eq A x hx]
    · rw [hμ _ (uniqueMax_mem A), h.regular A hA, ENNReal.ofReal_one]

/-- **Theorem 7.9 for countably additive probabilities** (Chambers-Echenique, p. 110, with the
continuity axiom strengthened). A system of choice probabilities on lotteries is expected-utility
rationalizable in the sense of p. 109, by a regular countably additive probability measure on the
σ-algebra generated by the sets `N(A, x)`, if and only if it is monotone, linear, extreme, and
continuous in the choice set. -/
theorem theorem_7_9_countably_additive (C : ChoiceProbabilities (Lottery Y)) :
    CountablyRationalizable C ↔
      C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧ SetContinuous C := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, -⟩ := theorem_7_9_countable_necessity h
    obtain ⟨μ, hμ⟩ := h
    exact ⟨h1, h2, h3, hμ.setContinuous⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact countablyRationalizable_of_setContinuous h1 h2 h3 h4

/-- The strengthening is real: lexicographic expected utility with three prizes is mixture
continuous but not continuous in the choice set. -/
theorem claim_7_3_lex_not_setContinuous :
    MixtureContinuous lexThree ∧ ¬ SetContinuous lexThree :=
  ⟨lexThree_axioms.2.2.2, fun h => lexThree_not_countably (countablyRationalizable_of_setContinuous
    lexThree_axioms.1 lexThree_axioms.2.1 lexThree_axioms.2.2.1 h)⟩

/-- A concrete system with all the properties of `theorem_7_9_countably_additive`: utility vectors
drawn uniformly from the unit cube. -/
theorem claim_7_3_setContinuous_instance (Y : Type*) [Fintype Y] :
    ∃ C : ChoiceProbabilities (Lottery Y), C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧
      SetContinuous C ∧ ∀ A : Finset (Lottery Y), ∀ x ∈ A,
        x.1 ∈ (hull A).extremePoints ℝ → 0 < C.P A x := by
  obtain ⟨C, hC, hpos⟩ := claim_7_3_uniform_instance Y
  obtain ⟨h1, h2, h3, h4⟩ := (theorem_7_9_countably_additive C).1 hC
  exact ⟨C, h1, h2, h3, h4, fun A x hx => (hpos A x hx).2⟩

end CE.StochasticChoice
