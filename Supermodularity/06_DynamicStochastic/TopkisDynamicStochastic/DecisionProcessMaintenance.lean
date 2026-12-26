/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisLattices.InducedOrder
import TopkisComparativeStatics.IncreasingSolutions
import TopkisDynamicStochastic.DecisionProcessMonotone
import TopkisDynamicStochastic.StochasticOrderExamples

/-!
# Maintenance of an unreliable system (Topkis, Example 3.9.5, pp. 168-169)

The state `t` of a system is an `m`-vector, higher values being better. The decisions are
`1, …, h`: decision `h` does nothing, decision `1` replaces the system, and the others are
overhauls.

* `MaintenanceModel`: the assumptions of the example.
* `example_3_9_5`: the sets of optimal decisions, and the greatest and least optimal decisions, are
  increasing in the state. The hypotheses of Theorem 3.9.2 need not hold, and the proof uses Lemma
  3.9.4 and increasing differences instead.
* `example_3_9_5_supermodular`: if the states form a chain (`m = 1`), the distributions of the next
  state are stochastically supermodular.
* `example_3_9_5_not_supermodular`: for `m = 2` they need not be, nor need the returns be
  supermodular.
* `example_3_9_5_instance`: concrete data.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

variable {τ : Type*} [MeasurableSpace τ] (P : DecisionModel ℕ τ) (h k : ℕ)

/-- The assumptions of **Example 3.9.5** (Topkis, pp. 168-169), in each period: the decisions are
among `1, …, h` with `h ≥ 2`, the set of allowable decisions is increasing in the state and grows
with it, the distribution of the next state does not depend on the state for the decisions
`x ≤ h - 1` and is stochastically increasing in the state for the decision `h`, returns are
increasing in the state, and the gain in return from a better state is increasing in the
decision. -/
structure MaintenanceModel [Preorder τ] : Prop where
  two_le : 2 ≤ h
  decisions_range : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ t ∈ P.states i, P.decisions i t ⊆ Set.Icc 1 h
  decisions_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → IncreasingCorrOn (P.decisions i) (P.states i)
  decisions_subset : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ s ∈ P.states i, ∀ t ∈ P.states i, s ≤ t →
    P.decisions i s ⊆ P.decisions i t
  trans_overhaul : ∀ ⦃i⦄, 1 ≤ i → i < k → ∀ x, x < h → ∀ s ∈ P.statesAt i x,
    ∀ t ∈ P.statesAt i x, P.trans i x s = P.trans i x t
  trans_nothing : ∀ ⦃i⦄, 1 ≤ i → i < k → StochIncreasingOn (P.trans i h) (P.statesAt i h)
  ret_monotone : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ x, MonotoneOn (P.ret i x) (P.statesAt i x)
  ret_difference : ∀ ⦃i⦄, 1 ≤ i → i ≤ k → ∀ s ∈ P.states i, ∀ t ∈ P.states i, s ≤ t →
    MonotoneOn (fun x => P.ret i x t - P.ret i x s) (P.decisions i s)

/-- The distributions of the next state are stochastically increasing for each decision, and so the
hypotheses of Lemma 3.9.4 hold. -/
theorem MaintenanceModel.increasingModel {τ : Type*} [MeasurableSpace τ] [Preorder τ]
    {P : DecisionModel ℕ τ} {h k : ℕ} (hM : MaintenanceModel P h k) : IncreasingModel P k := by
  refine ⟨hM.decisions_subset, hM.ret_monotone, fun i h1 h2 x S hS hSm s hs t ht hst => ?_⟩
  have hx : x ≤ h := (hM.decisions_range h1 h2.le s hs.1 hs.2).2
  rcases hx.lt_or_eq with hx | rfl
  · exact (congrArg (fun μ : Measure τ => μ.real S) (hM.trans_overhaul h1 h2 x hx s hs t ht)).le
  · exact hM.trans_nothing h1 h2 hS hSm hs ht hst

/-- The gain in the present value `g_i(x, t)` from a better state is increasing in the decision. -/
theorem maintenance_difference {τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel ℕ τ}
    {h k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hM : MaintenanceModel P h k)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) {s t : τ} (hs : s ∈ P.states i) (ht : t ∈ P.states i)
    (hst : s ≤ t) : MonotoneOn (fun x => P.g k i x t - P.g k i x s) (P.decisions i s) := by
  intro x hx y hy hxy
  have hr := hM.ret_difference h1 h2 s hs t ht hst hx hy hxy
  rcases h2.eq_or_lt with rfl | h3
  · simp only [(equation_3_9_2 P i _ _).1]
    exact hr
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hyh : y ≤ h := (hM.decisions_range h1 h2 s hs hy).2
  have hxt := hM.decisions_subset h1 h2 s hs t ht hst hx
  have hyt := hM.decisions_subset h1 h2 s hs t ht hst hy
  -- the decision `x < h` makes the next state independent of the present state
  have he : P.trans i x s = P.trans i x t :=
    hM.trans_overhaul h1 h3 x (by omega) s ⟨hs, hx⟩ t ⟨ht, hxt⟩
  have hinc := process_monotone_step hP hM.increasingModel h1 h3
    (lemma_3_9_4 hP hm hM.increasingModel (by omega) (by omega))
    (measurableValues_iff.1 hm (i + 1) (by omega) (by omega))
    (fun p hp => value_integrable hP hm (n := k - (i + 1)) h1 (by omega) hp)
  have hE : ∫ w, P.f k (i + 1) w ∂P.trans i y s ≤ ∫ w, P.f k (i + 1) w ∂P.trans i y t :=
    corollary_3_9_1_a_support (μ := P.trans i y) (T := P.statesAt i y)
      (fun r hr => hP.probability h1 h3 (y, r) hr)
      (hP.measurable_states (i := i + 1) (by omega) (by omega))
      (fun r hr => hP.support h1 h3 (y, r) hr) (hM.increasingModel.trans_increasing h1 h3 y)
      (lemma_3_9_4 hP hm hM.increasingModel (by omega) (by omega))
      (measurableValues_iff.1 hm (i + 1) (by omega) (by omega))
      (fun r hr => value_integrable hP hm (n := k - (i + 1)) (p := (y, r)) h1 (by omega) hr)
      ⟨hs, hy⟩ ⟨ht, hyt⟩ hst
  simp only [(equation_3_9_2 P k _ _).2 i h3]
  dsimp only at hr
  rw [he]
  have := mul_le_mul_of_nonneg_left hE hP.γ_nonneg
  linarith

/-- **Example 3.9.5** (Topkis, pp. 168-169): optimal control decisions increase with the state of
the system. The sets of optimal decisions are increasing in the state in each period, there are a
greatest and a least optimal decision in each state, and both are increasing in the state. -/
theorem example_3_9_5 {τ : Type*} [MeasurableSpace τ] [TopologicalSpace τ]
    [PolishSpace τ] [BorelSpace τ] [Preorder τ] [OrderClosedTopology τ] {P : DecisionModel ℕ τ}
    {h k : ℕ} (hP : IsRegular P k) (hm : MeasurableValues P k) (hM : MaintenanceModel P h k)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    IncreasingCorrOn (optimalDecisions P k i) (P.states i) ∧
      IncreasingExtremes (optimalDecisions P k i) (P.states i) := by
  have hcorr := lemma_2_8_1 (f := P.g k i) (hM.decisions_increasing h1 h2)
    fun s hs t ht hst x hx y hy => by
      rcases le_total x y with hxy | hxy
      · rw [inf_eq_left.2 hxy, sup_eq_right.2 hxy]
      · rw [inf_eq_right.2 hxy, sup_eq_left.2 hxy]
        have hys := (hM.decisions_increasing h1 h2 hs ht hst hx hy).1
        rw [inf_eq_right.2 hxy] at hys
        have := maintenance_difference hP hm hM h1 h2 hs ht hst hys hx hxy
        dsimp only at this
        linarith
  exact ⟨problems_increasing_solvable_iff.1 hcorr,
    extremes_of_finite hcorr (hP.nonempty h1 h2) (hP.finite h1 h2)⟩

/-- **Example 3.9.5**, the case `m = 1` (Topkis, pp. 168-169): if the states form a chain, each
`S_i` is a sublattice and the distribution of the next state is stochastically supermodular in the
decision and the state. -/
theorem example_3_9_5_supermodular {τ : Type*} [MeasurableSpace τ] [LinearOrder τ]
    {P : DecisionModel ℕ τ} {h k : ℕ} (hM : MaintenanceModel P h k) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i < k) : IsSublattice (P.graph i) ∧
      StochSupermodularOn (fun p : ℕ × τ => P.trans i p.1 p.2) (P.graph i) := by
  have hpair : ∀ x y s t, (x, s) ∈ P.graph i → (y, t) ∈ P.graph i → y ≤ x → s ≤ t →
      (x, t) ∈ P.graph i ∧ (y, s) ∈ P.graph i := by
    intro x y s t hx hy hyx hst
    have h3 := hM.decisions_increasing h1 h2.le hx.1 hy.1 hst hx.2 hy.2
    rw [inf_eq_right.2 hyx, sup_eq_left.2 hyx] at h3
    exact ⟨⟨hy.1, h3.2⟩, ⟨hx.1, h3.1⟩⟩
  constructor
  · constructor
    · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
      rcases le_total x y with h3 | h3 <;> rcases le_total s t with h4 | h4 <;>
        simp only [Prod.mk_sup_mk, h3, h4, sup_of_le_left, sup_of_le_right]
      · exact hy
      · exact (hpair y x t s hy hx h3 h4).1
      · exact (hpair x y s t hx hy h3 h4).1
      · exact hx
    · rintro ⟨x, s⟩ hx ⟨y, t⟩ hy
      rcases le_total x y with h3 | h3 <;> rcases le_total s t with h4 | h4 <;>
        simp only [Prod.mk_inf_mk, h3, h4, inf_of_le_left, inf_of_le_right]
      · exact hx
      · exact (hpair y x t s hy hx h3 h4).2
      · exact (hpair x y s t hx hy h3 h4).2
      · exact hy
  · intro S hS hSm
    have key : ∀ x y s t, (x, s) ∈ P.graph i → (y, t) ∈ P.graph i → y < x → s ≤ t →
        (P.trans i x s).real S + (P.trans i y t).real S ≤
          (P.trans i x t).real S + (P.trans i y s).real S := by
      intro x y s t hx hy hyx hst
      obtain ⟨hxt, hys⟩ := hpair x y s t hx hy hyx.le hst
      have hxh : x ≤ h := (hM.decisions_range h1 h2.le s hx.1 hx.2).2
      rw [hM.trans_overhaul h1 h2 y (by omega) t hy s hys]
      exact add_le_add (hM.increasingModel.trans_increasing h1 h2 x hS hSm hx hxt hst) le_rfl
    refine supermodularOn_of_unordered ?_
    rintro ⟨x, s⟩ hx ⟨y, t⟩ hy h3 h4
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have hts : t ≤ s := (le_total t s).resolve_right fun h => h3 ⟨hxy.le, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hxy.le, inf_eq_left.2 hxy.le,
        sup_eq_left.2 hts, inf_eq_right.2 hts]
      have := key y x t s hy hx hxy hts
      linarith
    · exact ((le_total s t).elim (fun h => h3 ⟨le_rfl, h⟩) fun h => h4 ⟨le_rfl, h⟩).elim
    · have hst : s ≤ t := (le_total s t).resolve_right fun h => h4 ⟨hxy.le, h⟩
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hxy.le, inf_eq_right.2 hxy.le,
        sup_eq_right.2 hst, inf_eq_left.2 hst]
      exact key x y s t hx hy hxy hst

/-- The distributions of the counterexample for `m = 2`: decision `1` leads to the state `(0, 0)`,
and decision `2` leads from the state `t` to `(max t₁ t₂, max t₁ t₂)`. -/
noncomputable def maintenanceCounterexample (x : ℕ) (t : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  if x < 2 then Measure.dirac 0 else Measure.dirac (max t.1 t.2, max t.1 t.2)

/-- The mass that a point mass gives to a measurable set. -/
theorem maintenance_dirac_real {E : Type*} [MeasurableSpace E] {S : Set E} (hS : MeasurableSet S)
    (a : E) : (Measure.dirac a).real S = S.indicator (fun _ => (1 : ℝ)) a := by
  rw [measureReal_def, Measure.dirac_apply' _ hS]
  by_cases h : a ∈ S <;> simp [h]

/-- The distributions of the counterexample are not stochastically supermodular. -/
theorem maintenanceCounterexample_not_supermodular :
    ¬ StochSupermodularOn (fun p : ℕ × (ℝ × ℝ) => maintenanceCounterexample p.1 p.2)
      (Set.Icc 1 2 ×ˢ Set.univ) := by
  intro H
  have hU : IsUpperSet {w : ℝ × ℝ | 1 ≤ w.1} := fun a b hab ha => le_trans ha hab.1
  have hUm : MeasurableSet {w : ℝ × ℝ | 1 ≤ w.1} :=
    measurableSet_le measurable_const measurable_fst
  have hval : ∀ t : ℝ × ℝ, (maintenanceCounterexample 2 t).real {w : ℝ × ℝ | 1 ≤ w.1} =
      {w : ℝ × ℝ | 1 ≤ w.1}.indicator (fun _ => (1 : ℝ)) (max t.1 t.2, max t.1 t.2) := fun t => by
    rw [maintenanceCounterexample, ite_eq_right (lt_irrefl 2), maintenance_dirac_real hUm]
  have h0 : ({w : ℝ × ℝ | 1 ≤ w.1}.indicator (fun _ => (1 : ℝ)) (0, 0)) = 0 :=
    Set.indicator_of_notMem (by norm_num) _
  have h1 : ({w : ℝ × ℝ | 1 ≤ w.1}.indicator (fun _ => (1 : ℝ)) (1, 1)) = 1 :=
    Set.indicator_of_mem (by norm_num) _
  have hS := H hU hUm (x := (2, (1, 0))) ⟨by simp, trivial⟩ (y := (2, (0, 1))) ⟨by simp, trivial⟩
  have e1 : ((2, (1, 0)) : ℕ × (ℝ × ℝ)) ⊔ (2, (0, 1)) = (2, (1, 1)) := by simp
  have e2 : ((2, (1, 0)) : ℕ × (ℝ × ℝ)) ⊓ (2, (0, 1)) = (2, (0, 0)) := by simp
  rw [e1, e2] at hS
  dsimp only at hS
  rw [hval, hval, hval, hval] at hS
  simp only [max_self, max_eq_left (zero_le_one' ℝ), max_eq_right (zero_le_one' ℝ)] at hS
  rw [h0, h1] at hS
  norm_num at hS

/-- **Example 3.9.5**, the case `m > 1` (Topkis, p. 169): with two-dimensional states, `h = 2` and
the distributions `maintenanceCounterexample`, the distribution of the next state does not depend on
the state for decision `1` and is stochastically increasing in the state for decision `2`, but it is
not stochastically supermodular in the decision and the state. Also the return `max t₁ t₂` satisfies
the assumptions on returns, but it is not supermodular. -/
theorem example_3_9_5_not_supermodular :
    (∀ s t, maintenanceCounterexample 1 s = maintenanceCounterexample 1 t) ∧
      StochIncreasingOn (maintenanceCounterexample 2) Set.univ ∧
      ¬ StochSupermodularOn (fun p : ℕ × (ℝ × ℝ) => maintenanceCounterexample p.1 p.2)
        (Set.Icc 1 2 ×ˢ Set.univ) ∧
      Monotone (fun t : ℝ × ℝ => max t.1 t.2) ∧
      ¬ SupermodularOn (fun p : ℕ × (ℝ × ℝ) => max p.2.1 p.2.2) (Set.Icc 1 2 ×ˢ Set.univ) := by
  have hmax : Monotone fun t : ℝ × ℝ => max t.1 t.2 := fun a b hab => max_le_max hab.1 hab.2
  refine ⟨fun s t => ?_, fun S hS hSm s _ t _ hst => ?_,
    maintenanceCounterexample_not_supermodular, hmax, fun H => ?_⟩
  · rw [maintenanceCounterexample, maintenanceCounterexample, ite_eq_left one_lt_two,
      ite_eq_left one_lt_two]
  · have hval : ∀ r : ℝ × ℝ, (maintenanceCounterexample 2 r).real S =
        S.indicator (fun _ => (1 : ℝ)) (max r.1 r.2, max r.1 r.2) := fun r => by
      rw [maintenanceCounterexample, ite_eq_right (lt_irrefl 2), maintenance_dirac_real hSm]
    dsimp only
    rw [hval, hval]
    by_cases hs : (max s.1 s.2, max s.1 s.2) ∈ S
    · have ht : (max t.1 t.2, max t.1 t.2) ∈ S := hS ⟨hmax hst, hmax hst⟩ hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem hs]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have h1 := H (x := (2, (1, 0))) (by simp) (y := (2, (0, 1))) (by simp)
    norm_num at h1

/-- A two-state maintenance problem: the states are `0` (failed) and `1` (working). In state `0` the
system must be replaced (decision `1`), which gives a working system. In state `1` the firm may also
do nothing (decision `2`), and the system then works in the next period with probability `1/2`. The
return is `x t / 2`. -/
noncomputable def maintenanceExample : DecisionModel ℕ ℝ where
  states _ := {0, 1}
  decisions _ t := if t = 0 then {1} else {1, 2}
  ret _ x t := x * t / 2
  trans _ x t := if x < 2 then Measure.dirac 1 else
    if t = 0 then Measure.dirac 0 else bernoulliLaw (1 / 2)
  γ := 1 / 2

/-- **An instance of Example 3.9.5**: the data `maintenanceExample` satisfy all assumptions, for
each number of periods. -/
theorem example_3_9_5_instance (k : ℕ) : IsRegular maintenanceExample k ∧
    MeasurableValues maintenanceExample k ∧ MaintenanceModel maintenanceExample 2 k := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hb := bernoulliLaw_isProbabilityMeasure hhalf
  refine ⟨⟨?_, fun i _ _ => ?_, ?_, ?_, fun i _ _ => ⟨1, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · norm_num [maintenanceExample]
  · exact (Set.toFinite ({0, 1} : Set ℝ)).measurableSet
  · rintro i _ _ t (rfl | rfl) <;> simp [maintenanceExample]
  · rintro i _ _ t (rfl | rfl) <;> simp [maintenanceExample]
  · rintro ⟨x, t⟩ ⟨ht | ht, hx⟩ <;> obtain rfl : t = _ := ht
    · norm_num [maintenanceExample]
    · simp only [maintenanceExample, one_ne_zero, ↓reduceIte] at hx
      rcases hx with rfl | hx
      · norm_num [maintenanceExample, abs_of_pos]
      · obtain rfl : x = 2 := hx
        norm_num [maintenanceExample]
  · rintro i _ _ ⟨x, t⟩ -
    simp only [maintenanceExample]
    split_ifs <;> infer_instance
  · rintro i _ _ ⟨x, t⟩ -
    simp only [maintenanceExample]
    split_ifs
    · simp
    · simp
    · simp [bernoulliLaw]
  · intro n i _ _
    have : Finite (maintenanceExample.states i) := (Set.toFinite ({0, 1} : Set ℝ)).to_subtype
    exact measurable_of_finite _
  · refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro i _ _ t (rfl | rfl) x hx <;>
        simp only [maintenanceExample, one_ne_zero, ↓reduceIte] at hx
      · obtain rfl : x = 1 := hx
        simp
      · rcases hx with rfl | hx
        · simp
        · obtain rfl : x = 2 := hx
          simp
    · rintro i _ _ s (rfl | rfl) t (rfl | rfl) hst x hx y hy <;>
        simp only [maintenanceExample, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hx hy ⊢
      · subst hx hy
        simp
      · rcases hy with rfl | rfl <;> subst hx <;> simp
      · norm_num at hst
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · rintro i _ _ s (rfl | rfl) t (rfl | rfl) hst x hx <;>
        simp only [maintenanceExample, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hx ⊢
      · exact hx
      · exact .inl hx
      · norm_num at hst
      · exact hx
    · intro i _ _ x hx s _ t _
      simp only [maintenanceExample, hx, ↓reduceIte]
    · rintro i _ _ S - - s ⟨hs | hs, hsx⟩ t ⟨ht | ht, htx⟩ hst <;> obtain rfl : s = _ := hs <;>
        obtain rfl : t = _ := ht
      · exact le_rfl
      · simp [maintenanceExample] at hsx
      · norm_num at hst
      · exact le_rfl
    · intro i _ _ x s _ t _ hst
      simp only [maintenanceExample]
      have := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg (α := ℝ) x)
      linarith
    · intro i _ _ s _ t _ hst x _ y _ hxy
      simp only [maintenanceExample]
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hxy) (sub_nonneg.2 hst)
      linarith

end Topkis.DynamicStochastic
