/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TopkisDynamicStochastic.InventoryLinearCost

/-!
# Critical levels (Topkis, p. 173)

With a single product and a linear production cost, let `x'` minimize the cost
`c_{t,i} z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)` over all real `z`. Then it is optimal to
produce up to `x'`: the level `x ∨ x'` after production is optimal for each level `x`.

* `claim_3_10_critical_level`: the statement for one period.
* `claim_3_10_order_up_to_optimal`: the plan that raises the level to `x ∨ x'` in each period has
  the minimal expected cost among all plans.
* `claim_3_10_critical_levels_increasing`: the critical levels can be selected increasing in `t`.
* `claim_3_10_critical_level_iff`: critical levels are exactly the minimizers over all real `z`, so
  such a minimizer has to exist. This is more than the minima over `z ≥ x` in (3.10.1):
  `claim_3_10_critical_level_may_not_exist` has data with attained minima and no critical level.
* `claim_3_10_upper_bound_critical_level`: with an upper bound `u` on production, the level closest
  to `x'` that can be reached is optimal.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- A convex function on the line that has a minimum at `a` is increasing above `a`. -/
theorem critical_mono_right {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) {y z : ℝ} (h1 : a ≤ y) (h2 : y ≤ z) : φ y ≤ φ z := by
  have h := hφ.le_max_of_mem_Icc (Set.mem_univ a) (Set.mem_univ z) ⟨h1, h2⟩
  rwa [max_eq_right (ha.2 z trivial)] at h

/-- A convex function on the line that has a minimum at `a` is decreasing below `a`. -/
theorem critical_mono_left {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) {y z : ℝ} (h1 : y ≤ z) (h2 : z ≤ a) : φ z ≤ φ y := by
  have h := hφ.le_max_of_mem_Icc (Set.mem_univ y) (Set.mem_univ a) ⟨h1, h2⟩
  rwa [max_eq_left (ha.2 y trivial)] at h

/-- For a convex function on the line with a minimum at `a`, the point `x ∨ a` is a minimizer over
the points above `x`. -/
theorem critical_argmin_Ici {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) (x : ℝ) : x ⊔ a ∈ argminOn φ {z | x ≤ z} := by
  refine ⟨show x ≤ x ⊔ a from le_sup_left, fun z hz => ?_⟩
  rcases le_total x a with h | h
  · rw [sup_eq_right.2 h]
    exact ha.2 z trivial
  · rw [sup_eq_left.2 h]
    exact critical_mono_right hφ ha h hz

/-- For a convex function on the line with a minimum at `a`, the point `(x ∨ a) ∧ y` is a minimizer
over the interval from `x` to `y`. -/
theorem critical_argmin_Icc {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {a : ℝ}
    (ha : a ∈ argminOn φ Set.univ) {x y : ℝ} (hxy : x ≤ y) :
    (x ⊔ a) ⊓ y ∈ argminOn φ (Set.Icc x y) := by
  refine ⟨⟨le_inf le_sup_left hxy, inf_le_right⟩, fun z hz => ?_⟩
  rcases le_total (x ⊔ a) y with h | h
  · rw [inf_eq_left.2 h]
    exact (critical_argmin_Ici hφ ha x).2 z hz.1
  · rw [inf_eq_right.2 h]
    rcases le_total x a with h3 | h3
    · rw [sup_eq_right.2 h3] at h
      exact critical_mono_left hφ ha hz.2 h
    · rw [sup_eq_left.2 h3] at h
      rw [show z = y from le_antisymm hz.2 (h.trans hz.1)]

/-- The cost of the level after production is convex in the level, under the conditions of Theorem
3.10.3. -/
theorem critical_postCost_convex {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M Y T m)
    (hC : SingleProductConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) :
    ConvexOn ℝ Set.univ fun z => M.postCost Y (fun z => c i t * z) m i z t := by
  have h3 := inventory_future_convex
    (SingleProductConditions.convex hW hC ht (i + 1) (by omega) (by omega))
    (hW.integrable h1 h2 t ht)
  exact (((unitCost (c i t)).convexOn convex_univ).add (hC.hold_convex h1 h2 t ht)).add
    (h3.smul hW.γ_nonneg)

/-- The **critical levels** of period `i` in problem `t` (Topkis, p. 173): the minimizers of the
cost of the level after production over all real levels. -/
noncomputable def criticalLevels {τ : Type*} (M : InventoryModel ℝ τ) (Y : ℕ → Set ℝ)
    (c : ℕ → τ → ℝ) (m i : ℕ) (t : τ) : Set ℝ :=
  argminOn (fun z => c i t * z + M.hold i z t +
    M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t) Set.univ

/-- **Critical levels** (Topkis, p. 173): if `x'` is any minimizer over all real `z` of
`c_{t,i} z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)`, then for each level `x` before
production the level `x ∨ x'` after production is optimal. -/
theorem claim_3_10_critical_level {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    {t : τ} (ht : t ∈ T) {x' : ℝ} (hx' : x' ∈ criticalLevels M freeProduction c m i t) (x : ℝ) :
    x ⊔ x' ∈ argminOn (fun z => M.cost i (z - x) t + M.hold i z t +
      M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z} := by
  have h := critical_argmin_Ici (critical_postCost_convex hW hC h1 h2 ht) hx' x
  have he : ∀ z, x ≤ z → M.levelCost freeProduction m i z x t =
      M.postCost freeProduction (fun z => c i t * z) m i z t + -(c i t * x) := fun z hz =>
    inventory_level_eq (M := M) (m := m) (k := unitCost (c i t))
      (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := x) (z := z) (sub_nonneg.2 hz)
  refine ⟨h.1, fun z hz => ?_⟩
  have h3 := h.2 z hz
  have h4 := he _ h.1
  have h5 := he z hz
  simp only [InventoryModel.levelCost] at h4 h5
  simp only
  rw [h4, h5]
  linarith

/-- Critical levels are exactly the minimizers over all real levels: if `x ∨ x'` is optimal for each
level `x` before production, then `x'` is such a minimizer. -/
theorem claim_3_10_critical_level_iff {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    {t : τ} (ht : t ∈ T) (x' : ℝ) : x' ∈ criticalLevels M freeProduction c m i t ↔
      ∀ x, x ⊔ x' ∈ argminOn (fun z => M.cost i (z - x) t + M.hold i z t +
        M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z} := by
  refine ⟨fun h x => claim_3_10_critical_level hW hC h1 h2 ht h x, fun h => ⟨trivial, ?_⟩⟩
  intro z _
  have h3 := (h (z ⊓ x')).2 z (show z ⊓ x' ≤ z from inf_le_left)
  rw [sup_eq_right.2 inf_le_right] at h3
  have h4 := inventory_level_eq (M := M) (Y := freeProduction) (m := m) (k := unitCost (c i t))
    (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := z ⊓ x') (z := z)
    (Set.mem_Ici.2 (sub_nonneg.2 inf_le_left))
  have h5 := inventory_level_eq (M := M) (Y := freeProduction) (m := m) (k := unitCost (c i t))
    (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := z ⊓ x') (z := x')
    (Set.mem_Ici.2 (sub_nonneg.2 inf_le_right))
  simp only [InventoryModel.levelCost, InventoryModel.postCost, unitCost_apply] at h3 h4 h5 ⊢
  linarith

/-- **The policy with critical levels is optimal** (Topkis, p. 173): if `x' i` is a critical level
of each period `i`, then the plan that raises the level `x` to `x ∨ x' i`, so that it produces
`x ∨ x' i - x`, is admissible and its expected cost is the minimum `f_i(x, t)` over all plans. -/
theorem claim_3_10_order_up_to_optimal {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {t : τ} (ht : t ∈ T) {x' : ℕ → ℝ}
    (hx' : ∀ i, 1 ≤ i → i ≤ m → x' i ∈ criticalLevels M freeProduction c m i t) :
    IsPlan M freeProduction m t (fun i _ x => x ⊔ x' i) ∧ ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ h x,
      M.planCost (fun i _ x => x ⊔ x' i) m i h x t = M.f m i x t ∧
      ∀ δ, IsPlan M freeProduction m t δ →
        M.planCost (fun i _ x => x ⊔ x' i) m i h x t ≤ M.planCost δ m i h x t := by
  obtain ⟨hp, he⟩ := InventoryModel.planCost_of_argmin hW ht (δ := fun i _ x => x ⊔ x' i)
    fun i h1 h2 _ x => by
      rw [freeProduction_levels]
      exact claim_3_10_critical_level hW hC h1 h2 ht (hx' i h1 h2) x
  refine ⟨hp, fun i h1 h2 h x => ⟨he i h1 h2 h x, fun δ hδ => ?_⟩⟩
  rw [he i h1 h2 h x]
  exact InventoryModel.optCost_le_planCost hW ht hδ i h1 h2 h x

/-- Nonempty closed intervals that increase with the parameter have an increasing selection: the
points closest to zero. -/
theorem critical_selection {τ : Type*} [Preorder τ] {A : τ → Set ℝ} {T : Set τ}
    (hA : IncreasingCorrOn A T) (hne : ∀ t ∈ T, (A t).Nonempty) (hcl : ∀ t ∈ T, IsClosed (A t))
    (hcv : ∀ t ∈ T, Convex ℝ (A t)) : ∃ x : τ → ℝ, MonotoneOn x T ∧ ∀ t ∈ T, x t ∈ A t := by
  have hex : ∀ t, ∃ a, t ∈ T → a ∈ A t ∧ ∀ b ∈ A t, |a| ≤ |b| := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, he⟩ := (hcl t ht).exists_infDist_eq_dist (hne t ht) 0
      refine ⟨a, fun _ => ⟨ha, fun b hb => ?_⟩⟩
      have := Metric.infDist_le_dist_of_mem (x := (0 : ℝ)) hb
      rw [he] at this
      simpa [Real.dist_eq] using this
    · exact ⟨0, fun h => absurd h ht⟩
  choose x hx using hex
  refine ⟨x, fun s hs t ht hst => ?_, fun t ht => (hx t ht).1⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨h1, h2⟩ := hA hs ht hst (hx s hs).1 (hx t ht).1
  rw [inf_eq_right.2 hlt.le] at h1
  rw [sup_eq_left.2 hlt.le] at h2
  have h3 := (hx s hs).2 _ h1
  have h4 := (hx t ht).2 _ h2
  have h5 : x t = -x s := by
    rcases abs_eq_abs.1 (le_antisymm h3 h4) with h | h
    · exact absurd h hlt.ne'
    · linarith
  have h6 := (hcv s hs) (hx s hs).1 h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h7 := (hx s hs).2 _ h6
  simp only [h5, smul_eq_mul] at h7
  rw [show 1 / 2 * x s + 1 / 2 * -x s = 0 by ring, abs_zero] at h7
  have h8 := abs_eq_zero.1 (le_antisymm h7 (abs_nonneg _))
  rw [h5, h8] at hlt
  norm_num at hlt

/-- The sets of critical levels are increasing in the parameter, for any intervals of production
levels. -/
theorem critical_levels_corr {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M Y T m)
    (hC : SingleProductConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (criticalLevels M Y c m i) T := by
  have hs := ((inventory_single_product hW hC).2.2 i h1 h2).1
  intro s hs' t ht hst a ha b hb
  have e1 := hs (x := (a, s)) ⟨trivial, hs'⟩ (y := (b, t)) ⟨trivial, ht⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 hst, inf_eq_left.2 hst,
    InventoryModel.postCost] at e1
  have e2 := ha.2 (a ⊓ b) trivial
  have e3 := hb.2 (a ⊔ b) trivial
  simp only at e2 e3
  refine ⟨⟨trivial, fun z hz => ?_⟩, ⟨trivial, fun z hz => ?_⟩⟩
  · have := ha.2 z hz
    simp only at this ⊢
    linarith
  · have := hb.2 z hz
    simp only at this ⊢
    linarith

/-- **Critical levels can be selected increasing in the parameter** (Topkis, p. 173), under the
conditions of Theorem 3.10.3. The minimum over all real levels has to be attained for each `t`. -/
theorem claim_3_10_critical_levels_increasing {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c)
    (hne : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T, (criticalLevels M freeProduction c m i t).Nonempty) :
    ∃ x' : ℕ → τ → ℝ, ∀ i, 1 ≤ i → i ≤ m → MonotoneOn (x' i) T ∧
      ∀ t ∈ T, x' i t ∈ criticalLevels M freeProduction c m i t := by
  have hex : ∀ i, ∃ x : τ → ℝ, 1 ≤ i → i ≤ m → MonotoneOn x T ∧
      ∀ t ∈ T, x t ∈ criticalLevels M freeProduction c m i t := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ m
    · have hcv := fun t ht => critical_postCost_convex hW hC hi.1 hi.2 (t := t) ht
      have hset : ∀ t ∈ T, ∃ v, criticalLevels M freeProduction c m i t = {z | z ∈ Set.univ ∧
          M.postCost freeProduction (fun z => c i t * z) m i z t ≤ v} := by
        intro t ht
        obtain ⟨a, ha⟩ := hne i hi.1 hi.2 t ht
        refine ⟨M.postCost freeProduction (fun z => c i t * z) m i a t, ?_⟩
        ext z
        exact ⟨fun hz => ⟨trivial, hz.2 a trivial⟩,
          fun hz => ⟨trivial, fun y hy => hz.2.trans (ha.2 y hy)⟩⟩
      obtain ⟨x, hx⟩ := critical_selection (critical_levels_corr hW hC hi.1 hi.2)
        (hne i hi.1 hi.2) (fun t ht => by
          obtain ⟨v, hv⟩ := hset t ht
          have hcont := (hcv t ht).continuousOn isOpen_univ
          rw [continuousOn_univ] at hcont
          rw [hv]
          simpa using isClosed_le hcont continuous_const) (fun t ht => by
          obtain ⟨v, hv⟩ := hset t ht
          rw [hv]
          exact (hcv t ht).convex_le v)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ hi⟩
  choose x hx using hex
  exact ⟨x, hx⟩

/-- **Critical levels with an upper bound on production** (Topkis, pp. 170 and 173): if at most
`u i` can be produced in period `i` and `x'` minimizes the cost of the level after production over
all real levels, then the optimal level after production is `(x ∨ x') ∧ (x + u i)`. -/
theorem claim_3_10_upper_bound_critical_level {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} {u : ℕ → ℝ}
    (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : SingleProductConditions M (fun i => Set.Icc 0 (u i)) T m c) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ m) {t : τ} (ht : t ∈ T) {x' : ℝ}
    (hx' : x' ∈ criticalLevels M (fun i => Set.Icc 0 (u i)) c m i t) (x : ℝ) :
    (x ⊔ x') ⊓ (x + u i) ∈ argminOn
      (fun z => M.postCost (fun i => Set.Icc 0 (u i)) (fun z => c i t * z) m i z t)
        (Set.Icc x (x + u i)) := by
  obtain ⟨y, hy⟩ := hC.nonempty h1 h2
  exact critical_argmin_Icc (critical_postCost_convex hW hC h1 h2 ht) hx'
    (by linarith [hy.1.trans hy.2])

/-- One period without holding and penalty costs, with unit production cost one. -/
noncomputable def noCriticalModel : InventoryModel ℝ ℝ where
  cost := fun _ y _ => y
  hold := fun _ _ _ => 0
  demand := fun _ _ => Measure.dirac 0
  γ := 1

/-- **A critical level need not exist** (Topkis, p. 173): the conditions of Theorem 3.10.3 hold and
all minima in (3.10.1) are attained, but no level `x'` makes `x ∨ x'` optimal for each `x`. The
minimum over all real levels is not attained. -/
theorem claim_3_10_critical_level_may_not_exist :
    WellPosed noCriticalModel freeProduction Set.univ 1 ∧
    MinimaAttained noCriticalModel freeProduction Set.univ 1 ∧
    SingleProductConditions noCriticalModel freeProduction Set.univ 1
      (fun i _ => if i = 1 then 1 else 0) ∧
    ¬ ∃ x' : ℝ, ∀ x, x ⊔ x' ∈ argminOn (fun z => noCriticalModel.cost 1 (z - x) 0 +
      noCriticalModel.hold 1 z 0 + noCriticalModel.γ *
        ∫ w, noCriticalModel.f 1 2 (z - w) 0 ∂noCriticalModel.demand 1 0) {z | x ≤ z} := by
  have h0 : ∀ x t, noCriticalModel.f 1 2 x t = 0 := noCriticalModel.optCost_last _ 1
  have hlev : ∀ z x t, noCriticalModel.levelCost freeProduction 1 1 z x t = z - x := by
    intro z x t
    simp only [InventoryModel.levelCost]
    have : ∀ w, noCriticalModel.optCost freeProduction 1 (1 + 1) (z - w) t = 0 := fun w => h0 _ t
    simp only [this, integral_zero, mul_zero, add_zero]
    simp [noCriticalModel]
  have hatt : MinimaAttained noCriticalModel freeProduction Set.univ 1 := by
    intro i h1 h2 t _ x
    obtain rfl : i = 1 := by omega
    refine ⟨x, by simp, fun z hz => ?_⟩
    simp only [hlev, sub_self]
    exact hz
  have hint : ∀ ⦃i : ℕ⦄, 1 ≤ i → i ≤ 1 → ∀ t ∈ (Set.univ : Set ℝ), ∀ z, Integrable
      (fun w => noCriticalModel.optCost freeProduction 1 (i + 1) (z - w) t)
        (noCriticalModel.demand i t) := by
    intro i h1 h2 t _ z
    obtain rfl : i = 1 := by omega
    have : (fun w => noCriticalModel.optCost freeProduction 1 (1 + 1) (z - w) t) = fun _ => 0 :=
      funext fun w => h0 _ t
    rw [this]
    exact integrable_zero _ _ _
  have hprob : ∀ ⦃i : ℕ⦄, 1 ≤ i → i ≤ 1 → ∀ t ∈ (Set.univ : Set ℝ),
      IsProbabilityMeasure (noCriticalModel.demand i t) := fun _ _ _ _ _ =>
    Measure.dirac.isProbabilityMeasure
  refine ⟨wellPosed_of_attained zero_le_one hprob hint hatt, hatt, ?_, ?_⟩
  · refine ⟨fun _ _ _ => convex_Ici 0, fun _ _ _ => ⟨0, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h1 h2 t _ y _
      obtain rfl : i = 1 := by omega
      simp [noCriticalModel]
    · intro t _
      simp
    · intro i _ _ s _ t _ _
      exact le_rfl
    · intro i h1 h2
      omega
    · intro i _ _ t _
      exact convexOn_const 0 convex_univ
    · intro i _ _ p _ q _
      simp [noCriticalModel]
    · intro i _ _ S _ _ s _ t _ _
      exact le_rfl
  · rintro ⟨x', h⟩
    have h1 := (h (x' - 1)).2 (x' - 1) (Set.mem_ofPred_eq.symm ▸ le_rfl)
    have h2 : ∀ z x, noCriticalModel.cost 1 (z - x) 0 + noCriticalModel.hold 1 z 0 +
        noCriticalModel.γ * ∫ w, noCriticalModel.f 1 2 (z - w) 0 ∂noCriticalModel.demand 1 0 =
          z - x := fun z x => hlev z x 0
    simp only [h2] at h1
    rw [sup_eq_right.2 (by linarith)] at h1
    linarith

end Topkis.DynamicStochastic
