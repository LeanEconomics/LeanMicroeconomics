/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisDynamicStochastic.DecisionProcessInfinite
import TopkisDynamicStochastic.StochasticOrderExamples

/-!
# Advertising and pricing (Topkis, Examples 3.9.3 and 3.9.4, pp. 167-168)

Stationary processes on the real line with a fixed finite set `X` of decisions.

* `IsSalesFamily T D X F`: the assumptions of the two examples on the distributions `F_{x,t}`. They
  are probability measures concentrated on `D`, stochastically increasing in the state `t ∈ T` and
  stochastically supermodular in `(x, t)` on `X × T`.
* `IsReturnFunction T X r`: bounded returns, increasing in `t` and supermodular in `(x, t)`.
* `sales_model`: the two together give all hypotheses of Theorem 3.9.2 and of its infinite-horizon
  form, for each number of periods.
* `example_3_9_3`: advertising expenditure decreases with the last period's sales.
* `example_3_9_4`: the price increases with the last period's sales. The state is the level of
  sales `min u w`, not the demand `w`, so the distribution of the next state is the image of the
  distribution of demand; the book does not make this distinction.
* `example_3_9_3_instance`, `example_3_9_4_instance`: concrete data for both.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- Assumptions on the distributions `F x t` for decisions `x ∈ X` and states `t ∈ T`: probability
measures concentrated on `D`, stochastically increasing in `t` and stochastically supermodular in
`(x, t)`, with a finite nonempty set of decisions and a Borel set of states. -/
structure IsSalesFamily (T D X : Set ℝ) (F : ℝ → ℝ → Measure ℝ) : Prop where
  states_measurable : MeasurableSet T
  finite : X.Finite
  nonempty : X.Nonempty
  probability : ∀ x ∈ X, ∀ t ∈ T, IsProbabilityMeasure (F x t)
  support : ∀ x ∈ X, ∀ t ∈ T, F x t Dᶜ = 0
  measurable : ∀ x ∈ X, Measurable fun t : T => F x t
  increasing : ∀ x ∈ X, StochIncreasingOn (F x) T
  supermodular : StochSupermodularOn (fun p : ℝ × ℝ => F p.1 p.2) (X ×ˢ T)

/-- Assumptions on the returns `r x t` for decisions `x ∈ X` and states `t ∈ T`. -/
structure IsReturnFunction (T X : Set ℝ) (r : ℝ → ℝ → ℝ) : Prop where
  bounded : ∃ M, ∀ x ∈ X, ∀ t ∈ T, |r x t| ≤ M
  measurable : ∀ x ∈ X, Measurable fun t : T => r x t
  monotone : ∀ x ∈ X, MonotoneOn (r x) T
  supermodular : SupermodularOn (fun p : ℝ × ℝ => r p.1 p.2) (X ×ˢ T)

/-- Products of subsets of the real line are sublattices of the plane. -/
theorem sales_isSublattice (X T : Set ℝ) : IsSublattice (X ×ˢ T) := by
  have h : ∀ Z : Set ℝ, ∀ a ∈ Z, ∀ b ∈ Z, a ⊔ b ∈ Z ∧ a ⊓ b ∈ Z := fun Z a ha b hb => by
    rcases le_total a b with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h]
      exact ⟨hb, ha⟩
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
      exact ⟨ha, hb⟩
  exact ⟨fun p hp q hq => ⟨(h X _ hp.1 _ hq.1).1, (h T _ hp.2 _ hq.2).1⟩,
    fun p hp q hq => ⟨(h X _ hp.1 _ hq.1).2, (h T _ hp.2 _ hq.2).2⟩⟩

/-- The graph of the stationary process with a fixed set of decisions. -/
theorem sales_graph (T X : Set ℝ) (r : ℝ → ℝ → ℝ) (F : ℝ → ℝ → Measure ℝ) (γ : ℝ) (i : ℕ) :
    (stationaryModel T (fun _ => X) r F γ).graph i = X ×ˢ T :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The hypotheses of Theorem 3.9.2** for a stationary process on the real line with a fixed
finite set of decisions, for each number `k` of periods. -/
theorem sales_model {T X : Set ℝ} {r : ℝ → ℝ → ℝ} {F : ℝ → ℝ → Measure ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hF : IsSalesFamily T T X F) (hr : IsReturnFunction T X r) :
    (∀ k, IsRegular (stationaryModel T (fun _ => X) r F γ) k) ∧
      (∀ k, MeasurableData (stationaryModel T (fun _ => X) r F γ) k) ∧
      (∀ k, MeasurableValues (stationaryModel T (fun _ => X) r F γ) k) ∧
      ∀ k, SupermodularModel (stationaryModel T (fun _ => X) r F γ) k := by
  have hreg : ∀ k, IsRegular (stationaryModel T (fun _ => X) r F γ) k := fun k =>
    { γ_nonneg := hγ
      measurable_states := fun _ _ _ => hF.states_measurable
      finite := fun _ _ _ _ _ => hF.finite
      nonempty := fun _ _ _ _ _ => hF.nonempty
      bounded := fun _ _ _ => hr.bounded.imp fun M hM p hp => hM p.1 hp.2 p.2 hp.1
      probability := fun _ _ _ p hp => hF.probability p.1 hp.2 p.2 hp.1
      support := fun _ _ _ p hp => hF.support p.1 hp.2 p.2 hp.1 }
  have hat : ∀ x ∈ X, ∀ i, (stationaryModel T (fun _ => X) r F γ).statesAt i x = T :=
    fun x hx i => Set.ext fun t => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hat' : ∀ x ∉ X, ∀ i, (stationaryModel T (fun _ => X) r F γ).statesAt i x = ∅ :=
    fun x hx i => Set.eq_empty_of_forall_notMem fun t h => hx h.2
  have hdata : ∀ k, MeasurableData (stationaryModel T (fun _ => X) r F γ) k := by
    intro k
    refine ⟨fun i _ _ x => ?_, fun i _ _ x => ?_, fun i _ _ x => ?_⟩
    all_goals by_cases hx : x ∈ X
    · rw [hat x hx]
      exact hF.states_measurable
    · rw [hat' x hx]
      exact MeasurableSet.empty
    · rw [hat x hx]
      exact hr.measurable x hx
    · rw [hat' x hx]
      exact measurable_of_empty _
    · rw [hat x hx]
      exact hF.measurable x hx
    · rw [hat' x hx]
      exact measurable_of_empty _
  refine ⟨hreg, hdata, fun k => claim_3_9_measurable_values (hreg k) (hdata k) hF.finite.countable
    fun _ _ _ _ _ => subset_rfl, fun k => ⟨⟨fun _ _ _ _ _ _ _ _ => subset_rfl, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro i _ _ x s hs t ht hst
    exact hr.monotone x hs.2 hs.1 ht.1 hst
  · intro i _ _ x S hS hSm s hs t ht hst
    exact hF.increasing x hs.2 hS hSm hs.1 ht.1 hst
  · intro i _ _
    rw [sales_graph]
    exact sales_isSublattice X T
  · intro i _ _
    rw [sales_graph]
    exact hr.supermodular
  · intro i _ _
    rw [sales_graph]
    exact hF.supermodular

/-- The expectation of a measurable function is measurable in the state. -/
theorem sales_measurable_integral {T D X : Set ℝ} {F : ℝ → ℝ → Measure ℝ}
    (hF : IsSalesFamily T D X F) {v : ℝ → ℝ} (hv : Measurable v) {x : ℝ} (hx : x ∈ X) :
    Measurable fun t : T => ∫ w, v w ∂F x t := by
  let κ : ProbabilityTheory.Kernel T ℝ := ⟨fun t => F x t, hF.measurable x hx⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => hF.probability x hx t t.2⟩
  have h : StronglyMeasurable fun t => ∫ w, v w ∂κ t := hv.stronglyMeasurable.integral_kernel
  exact h.measurable

/-! ### Example 3.9.3 -/

/-- The return of Example 3.9.3 (Topkis, p. 167): the decision `x` is the negative of the
advertising budget and `v w` is the return from sales `w`, exclusive of advertising. -/
noncomputable def advertisingReturn (v : ℝ → ℝ) (F : ℝ → ℝ → Measure ℝ) (x t : ℝ) : ℝ :=
  x + ∫ w, v w ∂F x t

/-- **Example 3.9.3** (Topkis, p. 167): the expected net return is increasing in the last period's
sales `t` and supermodular in `(x, t)`. -/
theorem example_3_9_3_return {T X : Set ℝ} {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily T T X F)
    {v : ℝ → ℝ} (hv : Monotone v) (hint : ∀ x ∈ X, ∀ t ∈ T, Integrable v (F x t))
    (hb : ∃ M, ∀ x ∈ X, ∀ t ∈ T, |∫ w, v w ∂F x t| ≤ M) :
    IsReturnFunction T X (advertisingReturn v F) := by
  refine ⟨?_, fun x hx => (sales_measurable_integral hF hv.measurable hx).const_add x,
    fun x hx => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hb
    obtain ⟨N, hN⟩ := (hF.finite.image fun x => |x|).bddAbove
    exact ⟨N + M, fun x hx t ht =>
      (abs_add_le _ _).trans (add_le_add (hN ⟨x, hx, rfl⟩) (hM x hx t ht))⟩
  · intro s hs t ht hst
    exact add_le_add le_rfl ((corollary_3_9_1_a (hF.probability x hx)).1 (hF.increasing x hx) v hv
      hv.measurable (hint x hx) hs ht hst)
  · refine lemma_2_6_1_b (f := fun p : ℝ × ℝ => p.1) (fun p _ q _ => ?_)
      ((corollary_3_9_1_b (sales_isSublattice X T)
        fun p hp => hF.probability p.1 hp.1 p.2 hp.2).1 hF.supermodular v hv hv.measurable
        fun p hp => hint p.1 hp.1 p.2 hp.2)
    exact (max_add_min p.1 q.1).ge

/-- **Example 3.9.3** (Topkis, p. 167): in the advertising problem with `k` periods the sets of
optimal decisions `x` are increasing in the last period's sales, with increasing greatest and least
elements. The advertising budget is `-x`, so optimal advertising expenditure decreases with the last
period's sales. The same holds for the infinite horizon if `γ < 1`. -/
theorem example_3_9_3 {T X : Set ℝ} {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily T T X F)
    {v : ℝ → ℝ} (hv : Monotone v) (hint : ∀ x ∈ X, ∀ t ∈ T, Integrable v (F x t))
    (hb : ∃ M, ∀ x ∈ X, ∀ t ∈ T, |∫ w, v w ∂F x t| ≤ M) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ k i, 1 ≤ i → i ≤ k →
      IncreasingCorrOn (optimalDecisions
        (stationaryModel T (fun _ => X) (advertisingReturn v F) F γ) k i) T ∧
      IncreasingExtremes (optimalDecisions
        (stationaryModel T (fun _ => X) (advertisingReturn v F) F γ) k i) T) ∧
    (γ < 1 → IncreasingCorrOn (optimalSolutions
        (stationaryPost T (fun _ => X) (advertisingReturn v F) F γ) fun _ => X) T ∧
      IncreasingExtremes (optimalSolutions
        (stationaryPost T (fun _ => X) (advertisingReturn v F) F γ) fun _ => X) T) := by
  obtain ⟨h1, -, h2, h3⟩ := sales_model hγ hF (example_3_9_3_return hF hv hint hb)
  exact ⟨fun k i hi hk => ⟨theorem_3_9_2_c (h1 k) (h2 k) (h3 k) hi hk,
    theorem_3_9_2_d (h1 k) (h2 k) (h3 k) hi hk⟩,
    fun hγ1 => (claim_3_9_infinite_decisions h1 h2 hγ1 h3).2⟩

/-! ### Example 3.9.4 -/

/-- The return of Example 3.9.4 (Topkis, p. 168): the price is `x`, the unit cost `c`, the capacity
`u`, and the distribution of demand `F x t`. -/
noncomputable def pricingReturn (c u : ℝ) (F : ℝ → ℝ → Measure ℝ) (x t : ℝ) : ℝ :=
  (x - c) * ∫ w, min u w ∂F x t

/-- The distribution of sales `min u w` when demand `w` has the distribution `F x t`. -/
noncomputable def salesLaw (u : ℝ) (F : ℝ → ℝ → Measure ℝ) (x t : ℝ) : Measure ℝ :=
  (F x t).map fun w => min u w

/-- Sales form a family of distributions on `[0, u]` with the assumptions of the example, when
demand does and is nonnegative. -/
theorem salesLaw_family {u : ℝ} (hu : 0 ≤ u) {X : Set ℝ} {F : ℝ → ℝ → Measure ℝ}
    (hF : IsSalesFamily (Set.Icc 0 u) (Set.Ici 0) X F) :
    IsSalesFamily (Set.Icc 0 u) (Set.Icc 0 u) X (salesLaw u F) := by
  have hmono : Monotone fun w : ℝ => min u w := fun _ _ h => min_le_min le_rfl h
  have hm : Measurable fun w : ℝ => min u w := measurable_const.min measurable_id
  refine ⟨hF.states_measurable, hF.finite, hF.nonempty, fun x hx t ht => ?_, fun x hx t ht => ?_,
    fun x hx => (Measure.measurable_map _ hm).comp (hF.measurable x hx),
    fun x hx => (hF.increasing x hx).map hmono hm, hF.supermodular.map hmono hm⟩
  · have := hF.probability x hx t ht
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  · rw [salesLaw, Measure.map_apply hm measurableSet_Icc.compl]
    have hsub : (fun w : ℝ => min u w) ⁻¹' (Set.Icc 0 u)ᶜ ⊆ (Set.Ici 0)ᶜ := fun w hw hw0 =>
      hw ⟨le_min hu hw0, min_le_left _ _⟩
    exact measure_mono_null hsub (hF.support x hx t ht)

/-- **Example 3.9.4** (Topkis, p. 168): if no price is below the unit cost, the expected net return
is increasing in the last period's sales `t` and supermodular in `(x, t)`. -/
theorem example_3_9_4_return {c u : ℝ} (hu : 0 ≤ u) {X : Set ℝ} (hc : ∀ x ∈ X, c ≤ x)
    {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily (Set.Icc 0 u) (Set.Ici 0) X F) :
    IsReturnFunction (Set.Icc 0 u) X (pricingReturn c u F) := by
  have hmono : Monotone fun w : ℝ => min u w := fun _ _ h => min_le_min le_rfl h
  have hm : Measurable fun w : ℝ => min u w := measurable_const.min measurable_id
  have hbd : ∀ w ∈ Set.Ici (0 : ℝ), |min u w| ≤ u := fun w hw => by
    rw [abs_of_nonneg (le_min hu hw)]
    exact min_le_left _ _
  have hint : ∀ x ∈ X, ∀ t ∈ Set.Icc 0 u, Integrable (fun w => min u w) (F x t) :=
    fun x hx t ht => by
      have := hF.probability x hx t ht
      exact process_integrable measurableSet_Ici (hF.support x hx t ht)
        (hm.comp measurable_subtype_coe) hbd
  have hI : ∀ x ∈ X, MonotoneOn (fun t => ∫ w, min u w ∂F x t) (Set.Icc 0 u) := fun x hx =>
    (corollary_3_9_1_a (hF.probability x hx)).1 (hF.increasing x hx) _ hmono hm (hint x hx)
  have hS := (corollary_3_9_1_b (sales_isSublattice X (Set.Icc 0 u))
    fun p hp => hF.probability p.1 hp.1 p.2 hp.2).1 hF.supermodular _ hmono hm
    fun p hp => hint p.1 hp.1 p.2 hp.2
  refine ⟨?_, fun x hx => (sales_measurable_integral hF hm hx).const_mul _, fun x hx => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := (hF.finite.image fun x => |x - c|).bddAbove
    refine ⟨N * u, fun x hx t ht => ?_⟩
    have := hF.probability x hx t ht
    rw [pricingReturn, abs_mul]
    exact mul_le_mul (hN ⟨x, hx, rfl⟩) (process_abs_integral_le (hF.support x hx t ht) hbd)
      (abs_nonneg _) ((abs_nonneg _).trans (hN ⟨x, hx, rfl⟩))
  · intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left (hI x hx hs ht hst) (sub_nonneg.2 (hc x hx))
  · -- the two chains of inequalities on p. 168, for the prices `x ≤ y` and the sales `s ≤ t`
    have key : ∀ x ∈ X, ∀ y ∈ X, ∀ s ∈ Set.Icc 0 u, ∀ t ∈ Set.Icc 0 u, x ≤ y → s ≤ t →
        pricingReturn c u F x t + pricingReturn c u F y s ≤
          pricingReturn c u F y t + pricingReturn c u F x s := by
      intro x hx y hy s hs t ht hxy hst
      have h1 := hS (show (x, t) ∈ X ×ˢ Set.Icc 0 u from ⟨hx, ht⟩)
        (show (y, s) ∈ X ×ˢ Set.Icc 0 u from ⟨hy, hs⟩)
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy, inf_eq_left.2 hxy,
        sup_eq_left.2 hst, inf_eq_right.2 hst] at h1
      have h2 : ∫ w, min u w ∂F x s ≤ ∫ w, min u w ∂F x t := hI x hx hs ht hst
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hc y hy))
      have h4 := mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h2)
      simp only [pricingReturn]
      linarith
    refine supermodularOn_of_unordered ?_
    rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ h1 h2
    rcases le_total x y with hxy | hxy
    · have hts : t ≤ s := (le_total t s).resolve_right fun h => h1 ⟨hxy, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy, inf_eq_left.2 hxy,
        sup_eq_left.2 hts, inf_eq_right.2 hts]
      exact key x hx y hy t ht s hs hxy hts
    · have hst : s ≤ t := (le_total s t).resolve_right fun h => h2 ⟨hxy, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, inf_eq_right.2 hxy,
        sup_eq_right.2 hst, inf_eq_left.2 hst]
      rw [add_comm]
      exact key y hy x hx s hs t ht hxy hst

/-- **Example 3.9.4** (Topkis, p. 168): in the pricing problem with `k` periods the sets of optimal
prices are increasing in the last period's sales, with increasing greatest and least elements. The
same holds for the infinite horizon if `γ < 1`. -/
theorem example_3_9_4 {c u : ℝ} (hu : 0 ≤ u) {X : Set ℝ} (hc : ∀ x ∈ X, c ≤ x)
    {F : ℝ → ℝ → Measure ℝ} (hF : IsSalesFamily (Set.Icc 0 u) (Set.Ici 0) X F) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    (∀ k i, 1 ≤ i → i ≤ k →
      IncreasingCorrOn (optimalDecisions (stationaryModel (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) k i) (Set.Icc 0 u) ∧
      IncreasingExtremes (optimalDecisions (stationaryModel (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) k i) (Set.Icc 0 u)) ∧
    (γ < 1 → IncreasingCorrOn (optimalSolutions (stationaryPost (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) fun _ => X) (Set.Icc 0 u) ∧
      IncreasingExtremes (optimalSolutions (stationaryPost (Set.Icc 0 u) (fun _ => X)
        (pricingReturn c u F) (salesLaw u F) γ) fun _ => X) (Set.Icc 0 u)) := by
  obtain ⟨h1, -, h2, h3⟩ := sales_model hγ (salesLaw_family hu hF) (example_3_9_4_return hu hc hF)
  exact ⟨fun k i hi hk => ⟨theorem_3_9_2_c (h1 k) (h2 k) (h3 k) hi hk,
    theorem_3_9_2_d (h1 k) (h2 k) (h3 k) hi hk⟩,
    fun hγ1 => (claim_3_9_infinite_decisions h1 h2 hγ1 h3).2⟩

/-! ### Concrete data -/

/-- Two-point families: the value `1` has probability `p x t` and the value `0` the rest. If `p` is
increasing in `t` and supermodular in `(x, t)`, the assumptions of the examples hold. -/
theorem twoPoint_family {T D X : Set ℝ} (hT : MeasurableSet T) (hfin : X.Finite)
    (hne : X.Nonempty) (h0 : (0 : ℝ) ∈ D) (h1 : (1 : ℝ) ∈ D) {p : ℝ → ℝ → ℝ}
    (hp : ∀ x ∈ X, ∀ t ∈ T, p x t ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ x ∈ X, Measurable fun t : T => p x t)
    (hmono : ∀ x ∈ X, MonotoneOn (p x) T)
    (hsup : SupermodularOn (fun q : ℝ × ℝ => p q.1 q.2) (X ×ˢ T)) :
    IsSalesFamily T D X fun x t => bernoulliLaw (1 - p x t) := by
  have hp' : ∀ x ∈ X, ∀ t ∈ T, 1 - p x t ∈ Set.Icc (0 : ℝ) 1 := fun x hx t ht =>
    ⟨sub_nonneg.2 (hp x hx t ht).2, sub_le_self _ (hp x hx t ht).1⟩
  have hind : ∀ S : Set ℝ, IsUpperSet S → (S.indicator 1 0 : ℝ) ≤ S.indicator 1 1 := by
    intro S hS
    by_cases h : (0 : ℝ) ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hS zero_le_one h)]
      rfl
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hreal : ∀ S : Set ℝ, MeasurableSet S → ∀ x ∈ X, ∀ t ∈ T,
      (bernoulliLaw (1 - p x t)).real S =
        S.indicator 1 0 + (S.indicator 1 1 - S.indicator 1 0) * p x t := by
    intro S hS x hx t ht
    rw [bernoulliLaw_real (hp' x hx t ht) hS]
    ring
  refine ⟨hT, hfin, hne, fun x hx t ht => bernoulliLaw_isProbabilityMeasure (hp' x hx t ht),
    fun x hx t ht => ?_, fun x hx => ?_, fun x hx S hS hSm s hs t ht hst => ?_, ?_⟩
  · simp [bernoulliLaw, h0, h1]
  · refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have h2 : Measurable fun t : T => 1 - p x t := measurable_const.sub (hm x hx)
    exact (h2.ennreal_ofReal.mul_const _).add
      ((measurable_const.sub h2).ennreal_ofReal.mul_const _)
  · dsimp only
    rw [hreal S hSm x hx s hs, hreal S hSm x hx t ht]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmono x hx hs ht hst)
      (sub_nonneg.2 (hind S hS)))
  · intro S hS hSm a ha b hb
    have hj := (sales_isSublattice X T).supClosed ha hb
    have hi := (sales_isSublattice X T).infClosed ha hb
    dsimp only
    rw [hreal S hSm _ ha.1 _ ha.2, hreal S hSm _ hb.1 _ hb.2, hreal S hSm _ hj.1 _ hj.2,
      hreal S hSm _ hi.1 _ hi.2]
    have := mul_le_mul_of_nonneg_left (hsup ha hb) (sub_nonneg.2 (hind S hS))
    linarith

/-- An affine function of `x`, `t` and `x t` with a nonnegative coefficient of `x t` is supermodular
in the plane. -/
theorem sales_bilinear_supermodular {a b c d : ℝ} (hd : 0 ≤ d) (S : Set (ℝ × ℝ)) :
    SupermodularOn (fun q : ℝ × ℝ => a + b * q.1 + c * q.2 + d * (q.1 * q.2)) S := by
  refine supermodularOn_of_unordered ?_
  rintro ⟨x, s⟩ - ⟨y, t⟩ - h1 h2
  rcases le_total x y with hxy | hxy
  · have hts : t ≤ s := (le_total t s).resolve_right fun h => h1 ⟨hxy, h⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy, inf_eq_left.2 hxy,
      sup_eq_left.2 hts, inf_eq_right.2 hts]
    linarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hts))]
  · have hst : s ≤ t := (le_total s t).resolve_right fun h => h2 ⟨hxy, h⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy, inf_eq_right.2 hxy,
      sup_eq_right.2 hst, inf_eq_left.2 hst]
    linarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 hst))]

/-- The probability of high sales in the instance of Example 3.9.3. -/
noncomputable def advertisingProb (x t : ℝ) : ℝ :=
  1 / 4 + (-1 / 4) * x + 1 / 2 * t + 1 / 4 * (x * t)

/-- **An instance of Example 3.9.3**: sales are `0` or `1`, the advertising budget is `0` or `1`
(decisions `0` and `-1`), the probability of high sales is `1/4` after low sales without
advertising, `1/2` after low sales with advertising, and `3/4` after high sales; the return from
sales `w` is `3 w`. -/
theorem example_3_9_3_instance :
    IsSalesFamily {0, 1} {0, 1} {-1, 0} (fun x t => bernoulliLaw (1 - advertisingProb x t)) ∧
      Monotone (fun w : ℝ => 3 * w) ∧
      (∀ x ∈ ({-1, 0} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
        Integrable (fun w : ℝ => 3 * w) (bernoulliLaw (1 - advertisingProb x t))) ∧
      ∃ M, ∀ x ∈ ({-1, 0} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
        |∫ w, 3 * w ∂bernoulliLaw (1 - advertisingProb x t)| ≤ M := by
  have hF : IsSalesFamily {0, 1} {0, 1} {-1, 0}
      (fun x t => bernoulliLaw (1 - advertisingProb x t)) := by
    refine twoPoint_family (Set.toFinite _).measurableSet (Set.toFinite _) (by simp) (by simp)
      (by simp) ?_ (fun x _ => ?_) ?_ (sales_bilinear_supermodular (by norm_num) _)
    · rintro x (rfl | rfl) t (rfl | rfl) <;> norm_num [advertisingProb]
    · unfold advertisingProb
      fun_prop
    · rintro x (rfl | rfl) s _ t _ hst <;> simp only [advertisingProb] <;> linarith
  have hD : ∀ w ∈ ({0, 1} : Set ℝ), |3 * w| ≤ 3 := by
    rintro w (rfl | rfl) <;> norm_num
  have hm : Measurable fun w : ({0, 1} : Set ℝ) => 3 * (w : ℝ) := by fun_prop
  refine ⟨hF, fun a b hab => mul_le_mul_of_nonneg_left hab (by norm_num), fun x hx t ht => ?_, 3,
    fun x hx t ht => ?_⟩
  · have := hF.probability x hx t ht
    exact process_integrable (Set.toFinite _).measurableSet (hF.support x hx t ht) hm hD
  · have := hF.probability x hx t ht
    exact process_abs_integral_le (hF.support x hx t ht) hD

/-- **An instance of Theorem 3.9.2** (Topkis, p. 165): the advertising problem with the data of
`example_3_9_3_instance` and the discount factor `1/2` satisfies all hypotheses of the theorem and
of its infinite-horizon form, for each number `k` of periods. -/
theorem theorem_3_9_2_instance :
    let F := fun x t => bernoulliLaw (1 - advertisingProb x t)
    let P := stationaryModel {0, 1} (fun _ => {-1, 0}) (advertisingReturn (fun w => 3 * w) F) F
      (1 / 2)
    (∀ k, IsRegular P k) ∧ (∀ k, MeasurableData P k) ∧ (∀ k, MeasurableValues P k) ∧
      ∀ k, SupermodularModel P k := by
  obtain ⟨hF, hv, hint, hb⟩ := example_3_9_3_instance
  exact sales_model (by norm_num) hF (example_3_9_3_return hF hv hint hb)

/-- The probability of high demand in the instance of Example 3.9.4. -/
noncomputable def pricingProb (x t : ℝ) : ℝ :=
  1 / 2 + (-1 / 8) * x + 1 / 4 * t + 1 / 8 * (x * t)

/-- **An instance of Example 3.9.4**: the capacity is `1`, the unit cost is `1`, the prices are `1`
and `2`, and demand is `0` or `1` with a probability of high demand that falls with the price, less
so after higher sales. -/
theorem example_3_9_4_instance :
    (∀ x ∈ ({1, 2} : Set ℝ), (1 : ℝ) ≤ x) ∧
      IsSalesFamily (Set.Icc 0 1) (Set.Ici 0) {1, 2}
        fun x t => bernoulliLaw (1 - pricingProb x t) := by
  constructor
  · rintro x (rfl | rfl) <;> norm_num
  · refine twoPoint_family measurableSet_Icc (Set.toFinite _) (by simp) (by simp) (by simp) ?_
      (fun x _ => ?_) ?_ (sales_bilinear_supermodular (by norm_num) _)
    · rintro x (rfl | rfl) t ⟨h0, h1⟩ <;> simp only [pricingProb] <;>
        constructor <;> linarith
    · unfold pricingProb
      fun_prop
    · rintro x (rfl | rfl) s _ t _ hst <;> simp only [pricingProb] <;> linarith

end Topkis.DynamicStochastic
