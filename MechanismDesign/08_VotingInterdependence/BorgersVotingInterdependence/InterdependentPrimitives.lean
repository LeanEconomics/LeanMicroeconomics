/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersVotingInterdependence.InterdependentImpossibility
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The impossibility result in terms of the primitives, and for generic weights

Section 9.3 of Börgers, *An Introduction to the Theory of Mechanism Design* (pp. 158-161). The
first condition of Proposition 9.1 is about endogenous objects, the interim probabilities. In this
module it is replaced by conditions on the weights and the distributions.

* `IsInterdependentPrior`: the assumption of p. 158 on the signals, independent with densities which
  are positive everywhere on the cube.
* `proposition_9_1_primitive`: if for some interior profile of signals `a` and `b` are both optimal
  and all other alternatives are worse, and ties between `a` and a third alternative have
  probability zero, then the condition on the relative weights excludes first best mechanisms.
* `proposition_9_1_positive`: if all weights in the welfare function are positive, then the
  condition on the relative weights alone excludes them, for any number of agents and alternatives.
* `claim_9_3_generic`: the text on p. 160. Almost all weights, with respect to Lebesgue measure and
  hence for every distribution of the weights with a density, satisfy the condition on the relative
  weights, for all agents and all pairs of alternatives, if there are at least two agents.
* `claim_9_3_single_agent`: with one agent the condition fails for all weights.
-/

namespace Borgers.VotingInterdependence

open Function MeasureTheory

/-- If every section of a measurable set in direction of the coordinate `j` is a null set, then the
set is a null set of the product measure. -/
theorem interdependent_pi_null {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {N : Set (∀ i, X i)} (hN : MeasurableSet N) (j : ι)
    (h : ∀ θ, μ j {y | update θ j y ∈ N} = 0) : Measure.pi μ N = 0 := by
  have hm : Measurable (N.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hN
  have h1 := lintegral_eq_of_lmarginal_eq (μ := μ) {j} hm measurable_zero (by
    rw [lmarginal_singleton, lmarginal_singleton]
    funext θ
    have e : (fun y => N.indicator (fun _ => (1 : ENNReal)) (update θ j y)) =
        {y | update θ j y ∈ N}.indicator (fun _ => 1) := by
      funext y
      by_cases hy : update θ j y ∈ N
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by exact hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by exact hy)]
    have hm' : MeasurableSet {y | update θ j y ∈ N} := measurable_update θ hN
    have e2 : ∫⁻ y, {y | update θ j y ∈ N}.indicator (fun _ => (1 : ENNReal)) y ∂μ j = 0 := by
      rw [lintegral_indicator_const hm', h θ, mul_zero]
    rw [e]
    refine e2.trans ?_
    simp)
  simpa [lintegral_indicator_const hN] using h1

variable {I A : Type*} [Fintype A]

/-- The assumption on the signals (Börgers, p. 158): the signals of agent `i` have a density with
respect to Lebesgue measure which is positive everywhere on the cube and zero outside. -/
structure IsInterdependentPrior (μ : I → Measure (A → ℝ)) : Prop where
  prob : ∀ i, IsProbabilityMeasure (μ i)
  density : ∀ i, ∃ f : (A → ℝ) → ENNReal, Measurable f ∧ (∀ x ∈ interdependentCube A, 0 < f x) ∧
    μ i = (volume.restrict (interdependentCube A)).withDensity f

omit [Fintype A] in
theorem interdependentCube_eq_pi :
    interdependentCube A = Set.univ.pi fun _ : A => Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [interdependentCube, Set.mem_ofPred_eq, Set.mem_univ_pi]

omit [Fintype A] in
theorem interdependentCube_measurableSet [Countable A] : MeasurableSet (interdependentCube A) := by
  rw [interdependentCube_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem IsInterdependentPrior.ae_mem {μ : I → Measure (A → ℝ)} (h : IsInterdependentPrior μ)
    (i : I) : ∀ᵐ x ∂μ i, x ∈ interdependentCube A := by
  obtain ⟨f, -, -, hf⟩ := h.density i
  rw [hf]
  exact (withDensity_absolutelyContinuous _ f).ae_le
    (ae_restrict_mem interdependentCube_measurableSet)

theorem IsInterdependentPrior.null {μ : I → Measure (A → ℝ)} (h : IsInterdependentPrior μ)
    (i : I) {N : Set (A → ℝ)} (hN : volume N = 0) : μ i N = 0 := by
  obtain ⟨f, -, -, hf⟩ := h.density i
  rw [hf]
  exact withDensity_absolutelyContinuous _ f
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self hN)

/-- Open sets which contain a point of the interior of the cube have positive probability. -/
theorem IsInterdependentPrior.pos {μ : I → Measure (A → ℝ)} (h : IsInterdependentPrior μ)
    (i : I) {U : Set (A → ℝ)} (hU : IsOpen U) {x : A → ℝ} (hxU : x ∈ U)
    (hx : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1) : 0 < μ i U := by
  obtain ⟨f, hfm, hfpos, hf⟩ := h.density i
  rw [pos_iff_ne_zero, hf]
  intro h0
  rw [withDensity_apply_eq_zero hfm] at h0
  let O : Set (A → ℝ) := Set.univ.pi fun _ : A => Set.Ioo (0 : ℝ) 1
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hOc : O ⊆ interdependentCube A := fun y hy k => Set.Ioo_subset_Icc_self (hy k trivial)
  have h1 : 0 < volume (U ∩ O) := (hU.inter hO).measure_pos _ ⟨x, hxU, fun k _ => hx k⟩
  have h2 : volume (U ∩ O) ≤
      volume.restrict (interdependentCube A) ({y | f y ≠ 0} ∩ U) := by
    rw [Measure.restrict_apply' interdependentCube_measurableSet]
    exact measure_mono fun y hy => ⟨⟨(hfpos y (hOc hy.2)).ne', hy.1⟩, hOc hy.2⟩
  exact absurd (h1.trans_le h2) (by rw [h0]; exact lt_irrefl _)

/-- A hyperplane which is not parallel to the axes `a` and `k` is a null set. -/
theorem interdependent_hyperplane_null {u v C : ℝ} {a k : A} (hak : a ≠ k)
    (huv : u ≠ 0 ∨ v ≠ 0) : volume {y : A → ℝ | u * y a - v * y k = C} = 0 := by
  classical
  have hm : MeasurableSet {y : A → ℝ | u * y a - v * y k = C} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [volume_pi]
  rcases huv with hu | hv
  · refine interdependent_pi_null _ hm a fun θ => Set.Subsingleton.measure_zero ?_ _
    intro r hr r' hr'
    simp only [Set.mem_ofPred_eq, update_self, update_of_ne hak.symm] at hr hr'
    exact mul_left_cancel₀ hu (by linarith)
  · refine interdependent_pi_null _ hm k fun θ => Set.Subsingleton.measure_zero ?_ _
    intro r hr r' hr'
    simp only [Set.mem_ofPred_eq, update_self, update_of_ne hak] at hr hr'
    exact mul_left_cancel₀ hv (by linarith)

variable [Fintype I] [DecidableEq I] {μ : I → Measure (A → ℝ)} {α : I → A → I → ℝ}

/-- Ties between two alternatives have probability zero for given signals of agent `i`, if the
signal of another agent about one of the two has a weight in the welfare function. -/
theorem interdependent_tie_null (hμ : IsInterdependentPrior μ) {i j : I}
    (hij : j ≠ i) {a k : A} (hak : a ≠ k)
    (hw : interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0) (x : A → ℝ) :
    ∀ᵐ θ ∂Measure.pi μ, interdependentWelfare α a (update θ i x) ≠
      interdependentWelfare α k (update θ i x) := by
  classical
  have := hμ.prob
  have hupd : Measurable fun θ : I → A → ℝ => update θ i x := measurable_pi_iff.2 fun l => by
    rcases eq_or_ne l i with rfl | h
    · simp only [update_self]
      exact measurable_const
    · simp only [update_of_ne h]
      exact measurable_pi_apply l
  have hm : MeasurableSet {θ : I → A → ℝ | interdependentWelfare α a (update θ i x) =
      interdependentWelfare α k (update θ i x)} :=
    measurableSet_eq_fun ((interdependentWelfare_measurable α a).comp hupd)
      ((interdependentWelfare_measurable α k).comp hupd)
  have key : Measure.pi μ {θ : I → A → ℝ | interdependentWelfare α a (update θ i x) =
      interdependentWelfare α k (update θ i x)} = 0 := by
    refine interdependent_pi_null μ hm j fun θ => hμ.null j ?_
    let R : A → ℝ := fun l =>
      ∑ m ∈ Finset.univ.erase j, interdependentWeight α m l * update θ i x m l
    have e : ∀ (l : A) (y : A → ℝ), interdependentWelfare α l (update (update θ j y) i x) =
        interdependentWeight α j l * y l + R l := by
      intro l y
      rw [interdependentWelfare_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        update_of_ne hij, update_self]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [update_comm hij, update_of_ne (Finset.ne_of_mem_erase hm)]
    refine measure_mono_null ?_ (interdependent_hyperplane_null (C := R k - R a) hak hw)
    intro y hy
    simp only [Set.mem_ofPred_eq, e] at hy ⊢
    linarith
  exact measure_eq_zero_iff_ae_notMem.1 key

/-- The core of `proposition_9_1_primitive`, for a signal about `b` which has a weight in the
welfare function. -/
theorem proposition_9_1_primitive_aux (hμ : IsInterdependentPrior μ)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A} (hab : a ≠ b)
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    (hb : interdependentWeight α i b ≠ 0) {ω : I → A → ℝ}
    (hω : ∀ j k, ω j k ∈ Set.Ioo (0 : ℝ) 1)
    (htie : interdependentWelfare α a ω = interdependentWelfare α b ω)
    (htop : ∀ k, k ≠ a → k ≠ b → interdependentWelfare α k ω < interdependentWelfare α a ω)
    (hgen : ∀ k, k ≠ a → k ≠ b → ∃ j, j ≠ i ∧
      (interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0))
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  classical
  intro hIC
  have := hμ.prob
  -- two signals of agent `i` about `b`, one makes `b` worse and the other one better than `a`
  obtain ⟨β, β', hβ, hβ', hsβ, hsβ'⟩ : ∃ β β' : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 ∧
      β' ∈ Set.Ioo (0 : ℝ) 1 ∧ interdependentWeight α i b * (β - ω i b) < 0 ∧
      0 < interdependentWeight α i b * (β' - ω i b) := by
    have h0 := hω i b
    rcases hb.lt_or_gt with h | h
    · refine ⟨(ω i b + 1) / 2, ω i b / 2, ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        ⟨by linarith [h0.1], by linarith [h0.2]⟩, mul_neg_of_neg_of_pos h (by linarith [h0.2]),
        mul_pos_of_neg_of_neg h (by linarith [h0.1])⟩
    · refine ⟨ω i b / 2, (ω i b + 1) / 2, ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        ⟨by linarith [h0.1], by linarith [h0.2]⟩, mul_neg_of_pos_of_neg h (by linarith [h0.1]),
        mul_pos h (by linarith [h0.2])⟩
  have hcont : ∀ k, Continuous (interdependentWelfare α k) := fun k =>
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply k).comp (continuous_apply j))
  let P : ℝ → ℝ × (I → A → ℝ) → I → A → ℝ := fun γ p =>
    update p.2 i (update (update (ω i) b γ) a p.1)
  have hP : ∀ γ, Continuous (P γ) := fun γ =>
    continuous_snd.update i (continuous_const.update a continuous_fst)
  have hPb : ∀ γ, P γ (ω i a, ω) = update ω i (update (ω i) b γ) := by
    intro γ
    change update ω i (update (update (ω i) b γ) a (ω i a)) = _
    congr 1
    rw [update_comm hab.symm, update_eq_self]
  have hWk : ∀ γ k, k ≠ b →
      interdependentWelfare α k (P γ (ω i a, ω)) = interdependentWelfare α k ω := by
    intro γ k hk
    rw [hPb, interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_of_ne hk]
    · rw [update_of_ne hj]
  have hWb : ∀ γ, interdependentWelfare α b (P γ (ω i a, ω)) =
      interdependentWelfare α b ω + interdependentWeight α i b * (γ - ω i b) := by
    intro γ
    rw [hPb, interdependentWelfare_eq, interdependentWelfare_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun j => interdependentWeight α j b * ω j b)
        (Finset.mem_univ i), update_self, update_self]
    have : ∑ j ∈ Finset.univ.erase i, interdependentWeight α j b *
        update ω i (update (ω i) b γ) j b =
        ∑ j ∈ Finset.univ.erase i, interdependentWeight α j b * ω j b :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]
    ring
  -- close to the tie the alternative `a` is the only optimal one for `β`, and `a` is not optimal
  -- for `β'`
  have h1 : ∀ᶠ p in nhds (ω i a, ω), ∀ k, k ≠ a →
      interdependentWelfare α k (P β p) < interdependentWelfare α a (P β p) := by
    rw [Filter.eventually_all]
    intro k
    rcases eq_or_ne k a with rfl | hk
    · exact Filter.Eventually.of_forall fun _ h => absurd rfl h
    have : interdependentWelfare α k (P β (ω i a, ω)) <
        interdependentWelfare α a (P β (ω i a, ω)) := by
      rw [hWk β a hab]
      rcases eq_or_ne k b with rfl | hkb
      · rw [hWb]
        linarith
      · rw [hWk β k hkb]
        exact htop k hk hkb
    exact ((((hcont k).comp (hP β)).tendsto _).eventually_lt
      (((hcont a).comp (hP β)).tendsto _) this).mono fun _ h _ => h
  have h2 : ∀ᶠ p in nhds (ω i a, ω),
      interdependentWelfare α a (P β' p) < interdependentWelfare α b (P β' p) := by
    refine (((hcont a).comp (hP β')).tendsto _).eventually_lt
      (((hcont b).comp (hP β')).tendsto _) ?_
    change interdependentWelfare α a (P β' (ω i a, ω)) <
      interdependentWelfare α b (P β' (ω i a, ω))
    rw [hWk β' a hab, hWb]
    linarith
  rw [nhds_prod_eq] at h1 h2
  obtain ⟨S, hS, V, hV, hSV⟩ := Filter.eventually_prod_iff.1 (h1.and h2)
  -- a signal about `a` outside the exceptional set
  have hωi : ω i ∈ interdependentCube A := fun k => Set.Ioo_subset_Icc_self (hω i k)
  obtain ⟨C, hC, hCE⟩ := proposition_9_1_rigidity hμ.ae_mem hq hf ht hIC hw hωi
    (Set.Ioo_subset_Icc_self hβ) (Set.Ioo_subset_Icc_self hβ')
  obtain ⟨σ, ⟨hσS, hσI⟩, hσC⟩ : ∃ σ, (S σ ∧ σ ∈ Set.Ioo (0 : ℝ) 1) ∧ σ ∉ C := by
    have hn : {σ | S σ ∧ σ ∈ Set.Ioo (0 : ℝ) 1} ∈ nhds (ω i a) :=
      Filter.inter_mem hS (Ioo_mem_nhds (hω i a).1 (hω i a).2)
    by_contra hcon
    have hsub : {σ | S σ ∧ σ ∈ Set.Ioo (0 : ℝ) 1} ⊆ C := fun σ hσ => by
      by_contra h'
      exact hcon ⟨σ, hσ, h'⟩
    obtain ⟨l, u, hlu, hlu'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
    exact not_le.2 (hlu.1.trans hlu.2)
      (Cardinal.Real.Ioo_countable_iff.1 (hC.mono (hlu'.trans hsub)))
  have hEq := hCE σ ⟨hσI, hσC⟩
  let y := update (update (ω i) b β) a σ
  let y' := update (update (ω i) b β') a σ
  have hy : y ∈ interdependentCube A := interdependentCube_update
    (interdependentCube_update hωi b (Set.Ioo_subset_Icc_self hβ)) a (Set.Ioo_subset_Icc_self hσI)
  have hy' : y' ∈ interdependentCube A := interdependentCube_update
    (interdependentCube_update hωi b (Set.Ioo_subset_Icc_self hβ')) a
      (Set.Ioo_subset_Icc_self hσI)
  -- the welfare of alternatives other than `b` is the same for both signals
  have hW1 : ∀ (θ : I → A → ℝ) k, k ≠ b →
      interdependentWelfare α k (update θ i y) = interdependentWelfare α k (update θ i y') := by
    intro θ k hk
    rw [interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self]
      rcases eq_or_ne k a with rfl | hka
      · simp only [y, y', update_self]
      · simp only [y, y', update_of_ne hka, update_of_ne hk]
    · rw [update_of_ne hj, update_of_ne hj]
  have hW2 : ∀ θ : I → A → ℝ,
      interdependentWelfare α b (update θ i y) < interdependentWelfare α b (update θ i y') := by
    intro θ
    rw [interdependentWelfare_eq, interdependentWelfare_eq]
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
        simp only [y, y', update_of_ne hab.symm, update_self]
        linarith
      · rw [update_of_ne hj, update_of_ne hj]
    · rw [update_self, update_self]
      simp only [y, y', update_of_ne hab.symm, update_self]
      linarith
  -- a uniquely optimal alternative is chosen with probability one
  have hone : ∀ θ, IsInterdependentProfile θ →
      (∀ k, k ≠ a → interdependentWelfare α k θ < interdependentWelfare α a θ) → q θ a = 1 := by
    intro θ hθ h
    rw [← hq.sum_one θ hθ]
    refine (Finset.sum_eq_single a (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ a) h).symm
    by_contra h0
    exact absurd (hf θ hθ k (lt_of_le_of_ne (hq.nonneg θ hθ k) (Ne.symm h0)) a) (not_le.2 (h k hk))
  have hint := interdependentProb_integrable hμ.ae_mem hq i hy a
  have hint' := interdependentProb_integrable hμ.ae_mem hq i hy' a
  have hnoties : ∀ᵐ θ ∂Measure.pi μ, ∀ k, k ≠ a → k ≠ b →
      interdependentWelfare α a (update θ i y) ≠ interdependentWelfare α k (update θ i y) := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k ≠ a ∧ k ≠ b
    · obtain ⟨j, hj, hjw⟩ := hgen k hk.1 hk.2
      filter_upwards [interdependent_tie_null hμ hj (Ne.symm hk.1) hjw y] with θ h _ _
      exact h
    · exact Filter.Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ hk
  have hnn : 0 ≤ᵐ[Measure.pi μ] fun θ => q (update θ i y) a - q (update θ i y') a := by
    filter_upwards [interdependentProfile_ae hμ.ae_mem, hnoties] with θ hθ hnt
    have hθy := interdependentProfile_update hθ i hy
    have hθy' := interdependentProfile_update hθ i hy'
    rw [Pi.zero_apply, sub_nonneg]
    rcases (hq.nonneg _ hθy' a).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hq.nonneg _ hθy a
    · rw [hone _ hθy fun k hk => ?_]
      · exact hq.le_one hθy' a
      · rcases eq_or_ne k b with rfl | hkb
        · rw [hW1 θ a hab]
          exact (hW2 θ).trans_le (hf _ hθy' a h0 k)
        · refine lt_of_le_of_ne ?_ (hnt k hk hkb).symm
          rw [hW1 θ a hab, hW1 θ k hkb]
          exact hf _ hθy' a h0 k
  have hzero : ∫ θ, (q (update θ i y) a - q (update θ i y') a) ∂Measure.pi μ = 0 := by
    rw [integral_sub hint hint', sub_eq_zero]
    exact hEq
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hint.sub hint')).1 hzero
  -- but on a neighbourhood of the tie the difference is one
  obtain ⟨V', hV'V, hV'o, hωV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨U, hU, hUV⟩ := isOpen_pi_iff'.1 hV'o ω hωV'
  have hpos : 0 < Measure.pi μ (Set.univ.pi U) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ =>
      (hμ.pos j (hU j).1 (hU j).2 (hω j)).ne')
  have hnull : Measure.pi μ (Set.univ.pi U ∩ {θ | IsInterdependentProfile θ}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun θ h h' => ?_)
    obtain ⟨hθU, hθ⟩ := h'
    have h3 := hSV hσS (hV'V (hUV hθU))
    have h4 : q (update θ i y) a = 1 := hone _ (interdependentProfile_update hθ i hy) h3.1
    have h5 : q (update θ i y') a = 0 := by
      by_contra h0
      have hθy' := interdependentProfile_update hθ i hy'
      exact absurd (hf _ hθy' a (lt_of_le_of_ne (hq.nonneg _ hθy' a) (Ne.symm h0)) b)
        (not_le.2 h3.2)
    simp only [h4, h5, Pi.zero_apply] at h
    norm_num at h
  rw [measure_inter_conull (interdependentProfile_ae hμ.ae_mem)] at hnull
  exact hpos.ne' hnull

/-- **Proposition 9.1 in terms of the primitives** (Börgers, pp. 158-161). The signals are
independent with positive densities. Suppose that at some profile `ω` of signals in the interior of
the cube the alternatives `a` and `b` are both optimal and all others are worse, and that for every
third alternative `k` the signal of an agent other than `i` about `a` or `k`, and about `b` or `k`,
matters for welfare. If the relative weights of agent `i` for `a` and `b` differ from those of the
welfare function, then no first best direct mechanism is Bayesian incentive-compatible. -/
theorem proposition_9_1_primitive (hμ : IsInterdependentPrior μ)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {i : I} {a b : A}
    (hw : α i a i * interdependentWeight α i b ≠ α i b i * interdependentWeight α i a)
    {ω : I → A → ℝ} (hω : ∀ j k, ω j k ∈ Set.Ioo (0 : ℝ) 1)
    (htie : interdependentWelfare α a ω = interdependentWelfare α b ω)
    (htop : ∀ k, k ≠ a → k ≠ b → interdependentWelfare α k ω < interdependentWelfare α a ω)
    (hgen : ∀ k, k ≠ a → k ≠ b →
      (∃ j, j ≠ i ∧ (interdependentWeight α j a ≠ 0 ∨ interdependentWeight α j k ≠ 0)) ∧
      ∃ j, j ≠ i ∧ (interdependentWeight α j b ≠ 0 ∨ interdependentWeight α j k ≠ 0))
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  have hab : a ≠ b := by
    rintro rfl
    exact hw rfl
  by_cases hb : interdependentWeight α i b = 0
  · have ha : interdependentWeight α i a ≠ 0 := by
      intro ha
      rw [ha, hb, mul_zero, mul_zero] at hw
      exact hw rfl
    exact proposition_9_1_primitive_aux hμ hq hf hab.symm hw.symm ha hω htie.symm
      (fun k h1 h2 => (htop k h2 h1).trans_eq htie) (fun k h1 h2 => (hgen k h2 h1).2) ht
  · exact proposition_9_1_primitive_aux hμ hq hf hab hw hb hω htie htop
      (fun k h1 h2 => (hgen k h1 h2).1) ht

/-- **Proposition 9.1 for positive welfare weights** (Börgers, pp. 158-161). If every signal has a
positive weight in the welfare function, the condition on the relative weights alone implies that no
first best direct mechanism is Bayesian incentive-compatible. There is no assumption on interim
probabilities. -/
theorem proposition_9_1_positive (hμ : IsInterdependentPrior μ)
    (hs : ∀ j k, 0 < ∑ l, α j k l) {i : I} {a b : A}
    (hw : α i a i * ∑ j, α i b j ≠ α i b i * ∑ j, α i a j)
    {q : (I → A → ℝ) → A → ℝ} (hq : IsInterdependentRule q) (hf : IsInterdependentFirstBest α q)
    {t : I → (I → A → ℝ) → ℝ} (ht : IsInterdependentTransfer μ t) :
    ¬ IsInterdependentBIC μ α q t := by
  classical
  have hs' : ∀ j k, 0 < interdependentWeight α j k := hs
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra h
    have h1 : ∀ j, j = i := fun j => not_not.1 fun h' => h ⟨j, h'⟩
    have h2 : ∀ k, ∑ j, α i k j = α i k i := fun k =>
      Finset.sum_eq_single i (fun j _ hj => absurd (h1 j) hj)
        fun h => absurd (Finset.mem_univ i) h
    rw [h2, h2, mul_comm] at hw
    exact hw rfl
  have hab : a ≠ b := by
    rintro rfl
    exact hw rfl
  let S : A → ℝ := fun k => ∑ j, interdependentWeight α j k
  have hS : ∀ k, 0 < S k := fun k => Finset.sum_pos (fun j _ => hs' j k) ⟨i, Finset.mem_univ i⟩
  -- the welfare level of `a` and `b` at the tie, and of the others
  have : Nonempty A := ⟨a⟩
  obtain ⟨m, hm⟩ := Finite.exists_min S
  let ω : I → A → ℝ := fun _ k => (if k = a ∨ k = b then S m / 2 else S m / 4) / S k
  have hW : ∀ k, interdependentWelfare α k ω = if k = a ∨ k = b then S m / 2 else S m / 4 := by
    intro k
    rw [interdependentWelfare_eq, ← Finset.sum_mul]
    exact mul_div_cancel₀ _ (hS k).ne'
  refine proposition_9_1_primitive hμ hq hf (i := i) (a := a) (b := b) (ω := ω) hw ?_ ?_ ?_ ?_ ht
  · intro _ k
    have h1 := hm k
    have h2 := hS m
    have h3 := hS k
    simp only [ω]
    constructor
    · split_ifs <;> positivity
    · rw [div_lt_one h3]
      split_ifs <;> linarith
  · rw [hW, hW]
    simp
  · intro k h1 h2
    rw [hW, hW]
    simp only [h1, h2, or_self, ↓reduceIte, true_or]
    linarith [hS m]
  · exact fun k _ _ => ⟨⟨j, hj, Or.inl (hs' j a).ne'⟩, ⟨j, hj, Or.inl (hs' j b).ne'⟩⟩

omit [Fintype A] [DecidableEq I] in
/-- With a single agent the condition of Proposition 9.1 on the relative weights fails for all
weights: his utility is social welfare. -/
theorem claim_9_3_single_agent [Subsingleton I] (α : I → A → I → ℝ) (i : I) (a b : A) :
    α i a i * interdependentWeight α i b = α i b i * interdependentWeight α i a := by
  have h2 : ∀ k, interdependentWeight α i k = α i k i := fun k =>
    Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim j i) hj)
      fun h => absurd (Finset.mem_univ i) h
  rw [h2, h2, mul_comm]

/-- A measurable set of weights is a null set if on every line in direction of the weight
`α i b j` it has at most one point. -/
theorem interdependent_weights_null [DecidableEq A] {N : Set (I → A → I → ℝ)}
    (hN : MeasurableSet N) (i : I) (b : A) (j : I) (h : ∀ α : I → A → I → ℝ, {r : ℝ |
      update α i (update (α i) b (update (α i b) j r)) ∈ N}.Subsingleton) : volume N = 0 := by
  rw [volume_pi]
  refine interdependent_pi_null _ hN i fun α => ?_
  rw [volume_pi]
  refine interdependent_pi_null _ (measurable_update α hN) b fun v => ?_
  rw [volume_pi]
  refine interdependent_pi_null _ (measurable_update v (measurable_update α hN)) j fun w => ?_
  refine Set.Subsingleton.measure_zero ?_ _
  have h1 := h (update α i (update v b w))
  simp only [update_self, update_idem] at h1
  exact h1

omit [DecidableEq I] in
/-- **The impossibility is generic** (Börgers, p. 160). With at least two agents almost all weights,
with respect to Lebesgue measure, are different from zero, have sums in the welfare function which
are different from zero, and satisfy the second condition of Proposition 9.1 for every agent and
every pair of alternatives. The same is therefore true with probability one if the weights are drawn
from a distribution with a density. -/
theorem claim_9_3_generic [Nontrivial I] :
    ∀ᵐ α : I → A → I → ℝ, (∀ j k i, α j k i ≠ 0) ∧ (∀ i k, ∑ j, α i k j ≠ 0) ∧
      ∀ i a b, a ≠ b → α i a i / α i b i ≠ (∑ j, α i a j) / ∑ j, α i b j := by
  classical
  have hmeas : ∀ (i : I) (k : A) (j : I), Measurable fun α : I → A → I → ℝ => α i k j :=
    fun i k j => (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
      (measurable_pi_apply i))
  have hsum : ∀ (i : I) (k : A), Measurable fun α : I → A → I → ℝ => ∑ j, α i k j :=
    fun i k => Finset.measurable_fun_sum _ fun j _ => hmeas i k j
  have e1 : ∀ (α : I → A → I → ℝ) (i : I) (k : A) (j : I) (r : ℝ),
      ∑ l, update α i (update (α i) k (update (α i k) j r)) i k l =
        r + ∑ l ∈ Finset.univ.erase j, α i k l := by
    intro α i k j r
    rw [update_self, update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self]
    congr 1
    exact Finset.sum_congr rfl fun l hl => update_of_ne (Finset.ne_of_mem_erase hl) _ _
  have h1 : ∀ᵐ α : I → A → I → ℝ, ∀ j k i, α j k i ≠ 0 := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun i => ?_
    refine measure_eq_zero_iff_ae_notMem.1 (interdependent_weights_null
      (N := {α | α j k i = 0}) (measurableSet_eq_fun (hmeas j k i) measurable_const) j k i ?_)
    intro α r hr r' hr'
    simp only [Set.mem_ofPred_eq, update_self] at hr hr'
    rw [hr, hr']
  have h2 : ∀ᵐ α : I → A → I → ℝ, ∀ i k, ∑ j, α i k j ≠ 0 := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
    refine measure_eq_zero_iff_ae_notMem.1 (interdependent_weights_null
      (N := {α | ∑ j, α i k j = 0}) (measurableSet_eq_fun (hsum i k) measurable_const) i k i ?_)
    intro α r hr r' hr'
    simp only [Set.mem_ofPred_eq, e1] at hr hr'
    linarith
  have h3 : ∀ᵐ α : I → A → I → ℝ, ∀ i a b, a ≠ b →
      ¬ (α i a i ≠ 0 ∧ α i a i * ∑ j, α i b j = α i b i * ∑ j, α i a j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    obtain ⟨j, hj⟩ := exists_ne i
    have hm : MeasurableSet {α : I → A → I → ℝ |
        α i a i ≠ 0 ∧ α i a i * ∑ j, α i b j = α i b i * ∑ j, α i a j} :=
      (measurableSet_eq_fun (hmeas i a i) measurable_const).compl.inter
        (measurableSet_eq_fun ((hmeas i a i).mul (hsum i b)) ((hmeas i b i).mul (hsum i a)))
    refine (measure_eq_zero_iff_ae_notMem.1
      (interdependent_weights_null hm i b j ?_)).mono fun α h _ => h
    intro α r hr r' hr'
    have hr1 := hr.1
    have hr2 := hr.2
    have hr3 := hr'.2
    rw [e1] at hr2 hr3
    simp only [update_self, update_of_ne hab, update_of_ne hj.symm] at hr1 hr2 hr3
    exact add_right_cancel (mul_left_cancel₀ hr1 (hr2.trans hr3.symm))
  filter_upwards [h1, h2, h3] with α ha hb hc
  refine ⟨ha, hb, fun i a b hab h => hc i a b hab ⟨ha i a i, ?_⟩⟩
  rw [div_eq_div_iff (ha i b i) (hb i b)] at h
  rw [h, mul_comm]

end Borgers.VotingInterdependence
