/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisDynamicStochastic.InventoryMonotone

/-!
# Inventory problems with a linear production cost (Topkis, pp. 172-174)

The production cost is `c_{t,i} · y`, and `g_i(x, t) = f_i(x, t) + c_{t,i} · x`, with
`c_{t,m+1} = 0`.

* `InventoryModel.postCost`: the cost `c_{t,i} · z + L_i(z, t) + γ ∫ f_{i+1}(z - w, t) dF_{t,i}(w)`
  of the level `z` after production, which does not contain the level `x` before production.
* `equation_3_10_2`, `equation_3_10_2_single`: the recursion for `g_i`.
* `theorem_3_10_3_a`, `theorem_3_10_3_b`, `theorem_3_10_3_c`: a single product ("so `m = 1`" in the
  book means `n = 1`).
* `theorem_3_10_4_a`, `theorem_3_10_4_b`: several products, with a distribution of demand that does
  not depend on the parameter, and without convexity.
* `claim_3_10_upper_bound_single`, `claim_3_10_upper_bound_several`: upper bounds on production.
* `claim_3_10_initial_inventory` and its companions: the optimal levels after production are
  increasing in the level before production, for a fixed problem.

The recursion (3.10.2) uses the mean demand of the periods before the last one, so finite means are
a hypothesis.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- The expected discounted cost of the level `z` after production, if production costs are linear
with the unit cost given by `k`, apart from the value `k x` of the level before production. -/
noncomputable def InventoryModel.postCost {E τ : Type*} [MeasurableSpace E] [AddCommGroup E]
    (M : InventoryModel E τ) (Y : ℕ → Set E) (k : E → ℝ) (m i : ℕ) (z : E) (t : τ) : ℝ :=
  k z + M.hold i z t + M.γ * ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t

/-- An infimum of a function plus a constant. -/
theorem inventory_sInf_add {α : Type*} {S : Set α} {φ : α → ℝ} (hne : S.Nonempty)
    (hb : BddBelow (φ '' S)) (c : ℝ) :
    sInf ((fun z => φ z + c) '' S) = sInf (φ '' S) + c := by
  refine IsGLB.csInf_eq ⟨?_, fun b h => ?_⟩ (hne.image _)
  · rintro _ ⟨z, hz, rfl⟩
    exact add_le_add (csInf_le hb ⟨z, hz, rfl⟩) le_rfl
  · rw [← sub_le_iff_le_add]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact sub_le_iff_le_add.2 (h ⟨z, hz, rfl⟩)

/-- With a linear production cost, the cost that is minimized in (3.10.1) is the cost of the level
after production minus the value of the level before production. -/
theorem inventory_level_eq {E τ : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ} {t : τ} {k : E →ₗ[ℝ] ℝ}
    (hk : ∀ y ∈ Y i, M.cost i y t = k y) {x z : E} (hz : z - x ∈ Y i) :
    M.levelCost Y m i z x t = M.postCost Y k m i z t + -k x := by
  rw [InventoryModel.levelCost, InventoryModel.postCost, hk _ hz, map_sub]
  ring

/-- The cost of the level after production in terms of `g_{i+1}`, as in (3.10.2). -/
theorem inventory_post_eq {E τ : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ} {t : τ} (k k' : E →ₗ[ℝ] ℝ)
    [IsProbabilityMeasure (M.demand i t)] {z : E}
    (hi : Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t))
    (hk' : Integrable (fun w => k' w) (M.demand i t)) :
    M.postCost Y k m i z t = (k z - M.γ * k' z) + M.hold i z t +
      M.γ * ∫ w, (M.optCost Y m (i + 1) (z - w) t + k' (z - w)) ∂M.demand i t +
      M.γ * ∫ w, k' w ∂M.demand i t := by
  have h1 : ∫ w, (M.optCost Y m (i + 1) (z - w) t + k' (z - w)) ∂M.demand i t =
      ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t +
        (k' z - ∫ w, k' w ∂M.demand i t) := by
    simp only [map_sub]
    refine (integral_add hi ((integrable_const (k' z)).sub hk')).trans ?_
    congr 1
    refine (integral_sub (integrable_const (k' z)) hk').trans ?_
    simp
  rw [h1, InventoryModel.postCost]
  ring

/-- A linear term whose coefficient is decreasing in `t` is submodular in `(z, t)` (Topkis, pp.
173-174, by Corollary 2.6.1). -/
theorem inventory_linear_submodular {E τ : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [LinearOrder τ] {T : Set τ} {d : τ → E → ℝ}
    (hadd : ∀ t x y, d t (x - y) = d t x - d t y)
    (hd : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ∀ y, 0 ≤ y → d t y ≤ d s y) :
    SubmodularOn (fun p : E × τ => d p.2 p.1) (Set.univ ×ˢ T) := by
  have key : ∀ x y : E, ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      d t (x ⊔ y) + d s (x ⊓ y) ≤ d s x + d t y := by
    intro x y s hs t ht hst
    have h1 := hd s hs t ht hst (x ⊔ y - y) (sub_nonneg.2 le_sup_right)
    have h2 : x ⊔ y - y = x - x ⊓ y := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, inf_add_sup]
    have h3 := hadd s x (x ⊓ y)
    rw [← h2] at h3
    rw [hadd t] at h1
    linarith
  rintro ⟨x, s⟩ ⟨-, hs⟩ ⟨y, t⟩ ⟨-, ht⟩
  simp only at hs ht
  rcases le_total s t with h | h
  · have := key x y s hs t ht h
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h, inf_eq_left.2 h]
    linarith
  · have := key y x t ht s hs h
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h, inf_eq_right.2 h]
    rw [sup_comm x y, inf_comm x y]
    linarith

/-- The induction step of Theorems 3.10.3 and 3.10.4 (Topkis, pp. 173-174): if the expectation of
`g_{i+1}(z - w, t)` is submodular in `(z, t)`, then so is the cost of the level after production. -/
theorem inventory_post_submodular {E τ : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [MeasurableSpace E] [LinearOrder τ] {M : InventoryModel E τ}
    {Y : ℕ → Set E} {T : Set τ} {m i : ℕ} (hW : WellPosed M Y T m) (h1 : 1 ≤ i) (h2 : i ≤ m)
    {k k' : τ → E →ₗ[ℝ] ℝ} (hk' : ∀ t ∈ T, Integrable (fun w => k' t w) (M.demand i t))
    (hd : ∀ s ∈ T, ∀ t ∈ T, s ≤ t → ∀ y, 0 ≤ y →
      k t y - M.γ * k' t y ≤ k s y - M.γ * k' s y)
    (hL : SubmodularOn (fun p : E × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T))
    (hg : SubmodularOn (fun p : E × τ => ∫ w, (M.optCost Y m (i + 1) (p.1 - w) p.2 +
      k' p.2 (p.1 - w)) ∂M.demand i p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : E × τ => M.postCost Y (k p.2) m i p.1 p.2) (Set.univ ×ˢ T) := by
  have hlin := inventory_linear_submodular (T := T) (d := fun t y => k t y - M.γ * k' t y)
    (fun t x y => by simp only [map_sub]; ring) hd
  have he : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)), M.postCost Y (k q.2) m i q.1 q.2 = _ :=
    fun q hq => by
      have := hW.probability h1 h2 q.2 hq.2
      exact inventory_post_eq (k q.2) (k' q.2) (hW.integrable h1 h2 q.2 hq.2 q.1) (hk' q.2 hq.2)
  intro p hp q hq
  have hj : p ⊔ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
  have hm : p ⊓ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
  have e1 := hlin hp hq
  have e2 := hL hp hq
  have e3 := mul_le_mul_of_nonneg_left (hg hp hq) hW.γ_nonneg
  have e4 : ∀ ψ : τ → ℝ, ψ (p ⊔ q).2 + ψ (p ⊓ q).2 = ψ p.2 + ψ q.2 := by
    intro ψ
    rw [Prod.snd_sup, Prod.snd_inf]
    rcases le_total p.2 q.2 with h | h
    · rw [sup_eq_right.2 h, inf_eq_left.2 h, add_comm]
    · rw [sup_eq_left.2 h, inf_eq_right.2 h]
  have e5 := e4 fun t => M.γ * ∫ w, k' t w ∂M.demand i t
  simp only [he p hp, he q hq, he _ hj, he _ hm] at e1 e2 e3 e5 ⊢
  linarith

/-- The conclusion of the induction step: `g_i` is submodular and the sets of optimal levels are
increasing, if the cost of the level after production is submodular. -/
theorem inventory_linear_conclusion {E τ : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    [MeasurableSpace E] [LinearOrder τ] {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ}
    {m i : ℕ} (hW : WellPosed M Y T m) (h1 : 1 ≤ i) (h2 : i ≤ m)
    (hY : IsSublattice {p : E × E | p.1 - p.2 ∈ Y i}) (hne : (Y i).Nonempty)
    {k : τ → E →ₗ[ℝ] ℝ} (hk : ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y t = k t y)
    (hs : SubmodularOn (fun p : E × τ => M.postCost Y (k p.2) m i p.1 p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : E × τ => M.optCost Y m i p.1 p.2 + k p.2 p.1) (Set.univ ×ˢ T) ∧
      IncreasingCorrOn (fun p : E × τ => argminOn (fun z => M.postCost Y (k p.2) m i z p.2)
        {z | z - p.1 ∈ Y i}) (Set.univ ×ˢ T) := by
  have hstep := inventory_step hY hne (F := fun z q => M.postCost Y (k q.2) m i z q.2)
    (inventory_lift (Y := Y i) (G := fun z t => M.postCost Y (k t) m i z t) hs)
  refine ⟨?_, hstep.2⟩
  have hne' : ∀ x : E, ({z | z - x ∈ Y i} : Set E).Nonempty := fun x => by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y + x, by simpa using hy⟩
  have himg : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)),
      (fun z => M.postCost Y (k q.2) m i z q.2) '' {z | z - q.1 ∈ Y i} =
        (fun z => M.levelCost Y m i z q.1 q.2 + k q.2 q.1) '' {z | z - q.1 ∈ Y i} := by
    intro q hq
    refine Set.image_congr fun z hz => ?_
    rw [inventory_level_eq (hk q.2 hq.2) hz]
    ring
  have hval : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)), M.optCost Y m i q.1 q.2 + k q.2 q.1 =
      sInf ((fun z => M.postCost Y (k q.2) m i z q.2) '' {z | z - q.1 ∈ Y i}) := by
    intro q hq
    rw [himg q hq, inventory_sInf_add (hne' q.1) (hW.bddBelow h1 h2 q.2 hq.2 q.1),
      M.optCost_eq Y h2]
  have hb : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)),
      BddBelow ((fun z => M.postCost Y (k q.2) m i z q.2) '' {z | z - q.1 ∈ Y i}) := by
    intro q hq
    rw [himg q hq]
    obtain ⟨b, hb⟩ := hW.bddBelow h1 h2 q.2 hq.2 q.1
    refine ⟨b + k q.2 q.1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact add_le_add (hb ⟨z, hz, rfl⟩) le_rfl
  intro p hp q hq
  have h := hstep.1 hb hp hq
  have hj : p ⊔ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
  have hm : p ⊓ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
  simp only [hval p hp, hval q hq, hval _ hj, hval _ hm]
  exact h

/-! ### A single product -/

/-- Multiplication by the unit cost, as a linear map. -/
noncomputable def unitCost (c : ℝ) : ℝ →ₗ[ℝ] ℝ := c • LinearMap.id

/-- The value of `unitCost`. -/
@[simp] theorem unitCost_apply (c y : ℝ) : unitCost c y = c * y := rfl

variable {τ : Type*} [LinearOrder τ] (M : InventoryModel ℝ τ) (Y : ℕ → Set ℝ) in
/-- The **conditions of Theorem 3.10.3** (Topkis, p. 172) for a single product, with production
levels in the interval `Y i`: the production cost is `c_{t,i} y`, the difference
`c_{t,i} - γ c_{t,i+1}` is decreasing in `t` with `c_{t,m+1} = 0`, the holding and penalty cost is
convex in the level and submodular, and demand is stochastically increasing with a finite mean. -/
structure SingleProductConditions (T : Set τ) (m : ℕ) (c : ℕ → τ → ℝ) : Prop where
  convex_levels : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → Convex ℝ (Y i)
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty
  cost_eq : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y t = c i t * y
  cost_last : ∀ t ∈ T, c (m + 1) t = 0
  cost_decreasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → AntitoneOn (fun t => c i t - M.γ * c (i + 1) t) T
  mean : ∀ ⦃i⦄, 1 ≤ i → i < m → ∀ t ∈ T, Integrable (fun w => w) (M.demand i t)
  hold_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => M.hold i z t
  hold_submodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    SubmodularOn (fun p : ℝ × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T)
  demand_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → StochIncreasingOn (M.demand i) T

/-- The next unit cost times demand is integrable. -/
theorem SingleProductConditions.integrable_next {τ : Type*} [LinearOrder τ]
    {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ}
    (hC : SingleProductConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) : Integrable (fun w => unitCost (c (i + 1) t) w) (M.demand i t) := by
  simp only [unitCost_apply]
  rcases h2.eq_or_lt with rfl | h3
  · simp only [hC.cost_last t ht, zero_mul]
    exact integrable_zero _ _ _
  · exact (hC.mean h1 h3 t ht).const_mul _

/-- Convexity of `f_i` with a linear production cost. -/
theorem SingleProductConditions.convex {τ : Type*} [LinearOrder τ]
    {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ}
    (hW : WellPosed M Y T m) (hC : SingleProductConditions M Y T m c) {t : τ} (ht : t ∈ T) :
    ∀ i, 1 ≤ i → i ≤ m + 1 → ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t := by
  refine inventory_convex hW hC.nonempty ht (fun i h1 h2 => ?_)
    fun i h1 h2 => hC.hold_convex h1 h2 t ht
  refine ((unitCost (c i t)).convexOn (hC.convex_levels h1 h2)).congr fun y hy => ?_
  exact (hC.cost_eq h1 h2 t ht y hy).symm

/-- Theorem 3.10.3 for any intervals of production levels. -/
theorem inventory_single_product {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {Y : ℕ → Set ℝ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M Y T m)
    (hC : SingleProductConditions M Y T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T,
      ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t + c i t * x) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2 + c i p.2 * p.1) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m →
      SubmodularOn (fun p : ℝ × τ => M.postCost Y (fun z => c i p.2 * z) m i p.1 p.2)
        (Set.univ ×ˢ T) ∧
      IncreasingCorrOn (fun p : ℝ × τ => argminOn
        (fun z => M.postCost Y (fun z => c i p.2 * z) m i z p.2) {z | z - p.1 ∈ Y i})
        (Set.univ ×ˢ T) := by
  have ha : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T,
      ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t + c i t * x := fun i h1 h2 t ht =>
    (SingleProductConditions.convex hW hC ht i h1 h2).add
      ((unitCost (c i t)).convexOn convex_univ)
  have hpost : ∀ i, 1 ≤ i → i ≤ m →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m (i + 1) p.1 p.2 + c (i + 1) p.2 * p.1)
        (Set.univ ×ˢ T) →
      SubmodularOn (fun p : ℝ × τ => M.postCost Y (unitCost (c i p.2)) m i p.1 p.2)
        (Set.univ ×ˢ T) := by
    intro i h1 h2 hs
    refine inventory_post_submodular hW h1 h2 (k := fun t => unitCost (c i t))
      (k' := fun t => unitCost (c (i + 1) t)) (fun t ht => hC.integrable_next h1 h2 ht) ?_
      (hC.hold_submodular h1 h2) ?_
    · intro s hs' t ht hst y hy
      have := mul_le_mul_of_nonneg_right (hC.cost_decreasing h1 h2 hs' ht hst) hy
      simp only [unitCost_apply]
      linarith
    · refine corollary_3_10_1_submodular
        (f := fun z t => M.optCost Y m (i + 1) z t + c (i + 1) t * z) (hW.probability h1 h2)
        (hC.demand_increasing h1 h2) hs (ha (i + 1) (by omega) (by omega)) fun x t ht => ?_
      have := hW.probability h1 h2 t ht
      have h3 := (integrable_const (c (i + 1) t * x)).sub (hC.integrable_next h1 h2 ht)
      refine ((hW.integrable h1 h2 t ht x).add h3).congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, unitCost_apply]
      ring
  have hconc : ∀ i, 1 ≤ i → i ≤ m → _ := fun i h1 h2 hs =>
    inventory_linear_conclusion hW h1 h2
      (inventory_interval_sublattice (hC.convex_levels h1 h2).ordConnected) (hC.nonempty h1 h2)
      (k := fun t => unitCost (c i t)) (fun t ht y hy => hC.cost_eq h1 h2 t ht y hy)
      (hpost i h1 h2 hs)
  have hb : ∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2 + c i p.2 * p.1)
        (Set.univ ×ˢ T) := by
    refine inventory_backward ?_ fun i h1 h2 ih => (hconc i h1 h2 ih).1
    intro p hp q hq
    have hj : (p ⊔ q).2 ∈ T := LinearOrder.supClosed T hp.2 hq.2
    have hm : (p ⊓ q).2 ∈ T := LinearOrder.infClosed T hp.2 hq.2
    simp only [M.optCost_last, hC.cost_last _ hp.2, hC.cost_last _ hq.2, hC.cost_last _ hj,
      hC.cost_last _ hm]
    norm_num
  exact ⟨ha, hb, fun i h1 h2 => ⟨hpost i h1 h2 (hb (i + 1) (by omega) (by omega)),
    (hconc i h1 h2 (hb (i + 1) (by omega) (by omega))).2⟩⟩

/-- **Theorem 3.10.3(a)** (Topkis, p. 172): `g_i(x, t) = f_i(x, t) + c_{t,i} x` is convex in `x`. -/
theorem theorem_3_10_3_a {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1)
    {t : τ} (ht : t ∈ T) : ConvexOn ℝ Set.univ fun x => M.f m i x t + c i t * x :=
  (inventory_single_product hW hC).1 i h1 h2 t ht

/-- **Theorem 3.10.3(b)** (Topkis, p. 172): `g_i(x, t)` is submodular in `(x, t)`. -/
theorem theorem_3_10_3_b {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1) :
    SubmodularOn (fun p : ℝ × τ => M.f m i p.1 p.2 + c i p.2 * p.1) (Set.univ ×ˢ T) :=
  (inventory_single_product hW hC).2.1 i h1 h2

/-- **Theorem 3.10.3(c)** (Topkis, p. 173): the set of optimal levels after production is increasing
in the level `x` before production and the parameter `t`. -/
theorem theorem_3_10_3_c {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (fun p : ℝ × τ => argminOn (fun z => c i p.2 * z + M.hold i z p.2 +
      M.γ * ∫ w, M.f m (i + 1) (z - w) p.2 ∂M.demand i p.2) {z | p.1 ≤ z}) (Set.univ ×ˢ T) := by
  have := ((inventory_single_product hW hC).2.2 i h1 h2).2
  simp only [freeProduction_levels] at this
  exact this

/-- **Equation (3.10.2)** (Topkis, p. 172) for a single product. -/
theorem equation_3_10_2_single {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ}
    {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (ha : MinimaAttained M freeProduction T m) (hC : SingleProductConditions M freeProduction T m c)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) (x : ℝ) :
    IsLeast ((fun z => (c i t - M.γ * c (i + 1) t) * z + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + c (i + 1) t * (z - w)) ∂M.demand i t +
      M.γ * (c (i + 1) t * ∫ w, w ∂M.demand i t)) '' {z | x ≤ z}) (M.f m i x t + c i t * x) := by
  have := hW.probability h1 h2 t ht
  have key : ∀ z, x ≤ z → (c i t - M.γ * c (i + 1) t) * z + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + c (i + 1) t * (z - w)) ∂M.demand i t +
      M.γ * (c (i + 1) t * ∫ w, w ∂M.demand i t) =
      M.levelCost freeProduction m i z x t + c i t * x := by
    intro z hz
    have e1 := inventory_level_eq (M := M) (m := m) (k := unitCost (c i t))
      (fun y hy => hC.cost_eq h1 h2 t ht y hy) (x := x) (z := z) (sub_nonneg.2 hz)
    have e2 := inventory_post_eq (unitCost (c i t)) (unitCost (c (i + 1) t))
      (hW.integrable h1 h2 t ht z) (hC.integrable_next h1 h2 ht)
    have e3 : ∫ w, c (i + 1) t * w ∂M.demand i t = c (i + 1) t * ∫ w, w ∂M.demand i t :=
      integral_const_mul _ _
    simp only [unitCost_apply, e3] at e1 e2
    rw [e1, e2]
    ring
  obtain ⟨⟨z, hz, he⟩, hl⟩ := InventoryModel.optCost_isLeast ha h1 h2 ht x
  rw [freeProduction_levels] at hz hl
  constructor
  · refine ⟨z, hz, ?_⟩
    simp only at he ⊢
    rw [key z hz, he]
  · rintro _ ⟨y, hy, rfl⟩
    have := hl ⟨y, hy, rfl⟩
    simp only at this ⊢
    rw [key y hy]
    linarith

/-- **An upper bound on production** in Theorem 3.10.3 (Topkis, p. 170): if at most `u i ≥ 0` can be
produced in period `i`, where `u i` does not depend on the parameter, then the three conclusions
still hold. -/
theorem claim_3_10_upper_bound_single {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} {u : ℕ → ℝ}
    (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : SingleProductConditions M (fun i => Set.Icc 0 (u i)) T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T, ConvexOn ℝ Set.univ fun x =>
      M.optCost (fun i => Set.Icc 0 (u i)) m i x t + c i t * x) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn (fun p : ℝ × τ =>
      M.optCost (fun i => Set.Icc 0 (u i)) m i p.1 p.2 + c i p.2 * p.1) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : ℝ × τ => argminOn (fun z =>
      M.postCost (fun i => Set.Icc 0 (u i)) (fun z => c i p.2 * z) m i z p.2)
        (Set.Icc p.1 (p.1 + u i))) (Set.univ ×ˢ T) := by
  obtain ⟨h1, h2, h3⟩ := inventory_single_product hW hC
  have he : ∀ (i : ℕ) (x : ℝ), {z | z - x ∈ Set.Icc 0 (u i)} = Set.Icc x (x + u i) := by
    intro i x
    ext z
    simp [add_comm x]
  refine ⟨h1, h2, fun i a b => ?_⟩
  have := (h3 i a b).2
  simp only [he] at this
  exact this

/-! ### Several products -/

/-- The product with a vector of unit costs, as a linear map. -/
noncomputable def unitCosts {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, c j • LinearMap.proj j

/-- The value of `unitCosts`. -/
@[simp] theorem unitCosts_apply {ι : Type*} [Fintype ι] (c y : ι → ℝ) :
    unitCosts c y = ∑ j, c j * y j := by
  simp [unitCosts]

variable {ι τ : Type*} [Fintype ι] [LinearOrder τ] (M : InventoryModel (ι → ℝ) τ)
  (Y : ℕ → Set (ι → ℝ)) in
/-- The **conditions of Theorem 3.10.4** (Topkis, p. 174) for several products: the production cost
is `c_{t,i} · y`, each component of `c_{t,i} - γ c_{t,i+1}` is decreasing in `t` with
`c_{t,m+1} = 0`, the holding and penalty cost is submodular, and the distribution of demand does not
depend on `t` and has a finite mean. -/
structure SeveralProductsConditions (T : Set τ) (m : ℕ) (c : ℕ → τ → ι → ℝ) : Prop where
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty
  cost_eq : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y t = ∑ j, c i t j * y j
  cost_last : ∀ t ∈ T, c (m + 1) t = 0
  cost_decreasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    AntitoneOn (fun t => c i t - M.γ • c (i + 1) t) T
  mean : ∀ ⦃i⦄, 1 ≤ i → i < m → ∀ t ∈ T, ∀ j, Integrable (fun w => w j) (M.demand i t)
  hold_submodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    SubmodularOn (fun p : (ι → ℝ) × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T)
  demand_indep : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ s ∈ T, ∀ t ∈ T, M.demand i s = M.demand i t

/-- The next unit costs times demand are integrable. -/
theorem SeveralProductsConditions.integrable_next {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {Y : ℕ → Set (ι → ℝ)} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ}
    (hC : SeveralProductsConditions M Y T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) : Integrable (fun w => unitCosts (c (i + 1) t) w) (M.demand i t) := by
  simp only [unitCosts_apply]
  rcases h2.eq_or_lt with rfl | h3
  · simp only [hC.cost_last t ht, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact integrable_zero _ _ _
  · exact integrable_finsetSum _ fun j _ => (hC.mean h1 h3 t ht j).const_mul _

/-- Theorem 3.10.4 for any sets of production levels for which the pairs `(z, x)` with
`z - x ∈ Y i` form a sublattice. -/
theorem inventory_several_products {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {Y : ℕ → Set (ι → ℝ)} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ}
    (hW : WellPosed M Y T m)
    (hY : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → IsSublattice {p : (ι → ℝ) × (ι → ℝ) | p.1 - p.2 ∈ Y i})
    (hC : SeveralProductsConditions M Y T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn
      (fun p : (ι → ℝ) × τ => M.optCost Y m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j)
        (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : (ι → ℝ) × τ => argminOn
      (fun z => M.postCost Y (fun z => ∑ j, c i p.2 j * z j) m i z p.2) {z | z - p.1 ∈ Y i})
        (Set.univ ×ˢ T) := by
  have hpost : ∀ i, 1 ≤ i → i ≤ m →
      SubmodularOn (fun p : (ι → ℝ) × τ => M.optCost Y m (i + 1) p.1 p.2 +
        ∑ j, c (i + 1) p.2 j * p.1 j) (Set.univ ×ˢ T) →
      SubmodularOn (fun p : (ι → ℝ) × τ => M.postCost Y (unitCosts (c i p.2)) m i p.1 p.2)
        (Set.univ ×ˢ T) := by
    intro i h1 h2 hs
    refine inventory_post_submodular hW h1 h2 (k := fun t => unitCosts (c i t))
      (k' := fun t => unitCosts (c (i + 1) t)) (fun t ht => hC.integrable_next h1 h2 ht) ?_
      (hC.hold_submodular h1 h2) ?_
    · intro s hs' t ht hst y hy
      simp only [unitCosts_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (hC.cost_decreasing h1 h2 hs' ht hst j) (hy j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · intro p hp q hq
      have hj : p ⊔ q ∈ (Set.univ ×ˢ T : Set ((ι → ℝ) × τ)) :=
        ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
      have hm : p ⊓ q ∈ (Set.univ ×ˢ T : Set ((ι → ℝ) × τ)) :=
        ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
      have hsub := corollary_2_6_2_submodular (M.demand i p.2) (S := Set.univ ×ˢ T)
        (g := fun (r : (ι → ℝ) × τ) w => M.optCost Y m (i + 1) (r.1 - w) r.2 +
          unitCosts (c (i + 1) r.2) (r.1 - w))
        ⟨fun _ a _ b => ⟨trivial, LinearOrder.supClosed T a.2 b.2⟩,
          fun _ a _ b => ⟨trivial, LinearOrder.infClosed T a.2 b.2⟩⟩ (by
          intro r hr
          have := hW.probability h1 h2 r.2 hr.2
          rw [hC.demand_indep h1 h2 p.2 hp.2 r.2 hr.2]
          simp only [map_sub]
          exact (hW.integrable h1 h2 r.2 hr.2 r.1).add
            ((integrable_const _).sub (hC.integrable_next h1 h2 hr.2))) (by
          rintro w ⟨a, s⟩ ⟨-, hs'⟩ ⟨b, t⟩ ⟨-, ht⟩
          have := hs (x := (a - w, s)) ⟨trivial, hs'⟩ (y := (b - w, t)) ⟨trivial, ht⟩
          simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, unitCosts_apply] at this ⊢
          rwa [sup_sub, inf_sub]) hp hq
      simp only at hsub ⊢
      rw [hC.demand_indep h1 h2 q.2 hq.2 p.2 hp.2, hC.demand_indep h1 h2 _ hj.2 p.2 hp.2,
        hC.demand_indep h1 h2 _ hm.2 p.2 hp.2]
      exact hsub
  have hconc : ∀ i, 1 ≤ i → i ≤ m → _ := fun i h1 h2 hs =>
    inventory_linear_conclusion hW h1 h2 (hY h1 h2) (hC.nonempty h1 h2)
      (k := fun t => unitCosts (c i t))
      (fun t ht y hy => (hC.cost_eq h1 h2 t ht y hy).trans (unitCosts_apply _ _).symm)
      (hpost i h1 h2 hs)
  simp only [unitCosts_apply] at hconc
  have hb : ∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn (fun p : (ι → ℝ) × τ =>
      M.optCost Y m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j) (Set.univ ×ˢ T) := by
    refine inventory_backward ?_ fun i h1 h2 ih => (hconc i h1 h2 ih).1
    intro p hp q hq
    have hj : (p ⊔ q).2 ∈ T := LinearOrder.supClosed T hp.2 hq.2
    have hm : (p ⊓ q).2 ∈ T := LinearOrder.infClosed T hp.2 hq.2
    simp only [M.optCost_last, hC.cost_last _ hp.2, hC.cost_last _ hq.2, hC.cost_last _ hj,
      hC.cost_last _ hm]
    norm_num
  refine ⟨hb, fun i h1 h2 => ?_⟩
  have h := (hconc i h1 h2 (hb (i + 1) (by omega) (by omega))).2
  have he : ∀ a : ι → ℝ, (unitCosts a : (ι → ℝ) → ℝ) = fun z => ∑ j, a j * z j :=
    fun a => funext fun z => unitCosts_apply a z
  simpa only [he] using h

/-- **Theorem 3.10.4(a)** (Topkis, p. 174): with several products, `g_i(x, t) = f_i(x, t) +
c_{t,i} · x` is submodular in `(x, t)`. -/
theorem theorem_3_10_4_a {ι τ : Type*} [Fintype ι] [LinearOrder τ] {M : InventoryModel (ι → ℝ) τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SeveralProductsConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ m + 1) : SubmodularOn
      (fun p : (ι → ℝ) × τ => M.f m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j) (Set.univ ×ˢ T) :=
  (inventory_several_products hW (fun _ _ _ => inventory_free_sublattice) hC).1 i h1 h2

/-- **Theorem 3.10.4(b)** (Topkis, p. 174): with several products, the set of optimal vectors of
levels after production is increasing in the vector `x` of levels before production and the
parameter `t`. -/
theorem theorem_3_10_4_b {ι τ : Type*} [Fintype ι] [LinearOrder τ] {M : InventoryModel (ι → ℝ) τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SeveralProductsConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (fun p : (ι → ℝ) × τ => argminOn
      (fun z => ∑ j, c i p.2 j * z j + M.hold i z p.2 +
        M.γ * ∫ w, M.f m (i + 1) (z - w) p.2 ∂M.demand i p.2) {z | p.1 ≤ z}) (Set.univ ×ˢ T) := by
  have := (inventory_several_products hW (fun _ _ _ => inventory_free_sublattice) hC).2 i h1 h2
  simp only [freeProduction_levels] at this
  exact this

/-- **Equation (3.10.2)** (Topkis, p. 172) for several products. -/
theorem equation_3_10_2 {ι τ : Type*} [Fintype ι] [LinearOrder τ] {M : InventoryModel (ι → ℝ) τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} (hW : WellPosed M freeProduction T m)
    (ha : MinimaAttained M freeProduction T m)
    (hc : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T, ∀ y, 0 ≤ y → M.cost i y t = ∑ j, c i t j * y j)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T)
    (hw : ∀ j, Integrable (fun w => w j) (M.demand i t)) (x : ι → ℝ) :
    IsLeast ((fun z => ∑ j, (c i t j - M.γ * c (i + 1) t j) * z j + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + ∑ j, c (i + 1) t j * (z j - w j)) ∂M.demand i t +
      M.γ * ∑ j, c (i + 1) t j * ∫ w, w j ∂M.demand i t) '' {z | x ≤ z})
      (M.f m i x t + ∑ j, c i t j * x j) := by
  have := hW.probability h1 h2 t ht
  have key : ∀ z, x ≤ z → ∑ j, (c i t j - M.γ * c (i + 1) t j) * z j + M.hold i z t +
      M.γ * ∫ w, (M.f m (i + 1) (z - w) t + ∑ j, c (i + 1) t j * (z j - w j)) ∂M.demand i t +
      M.γ * ∑ j, c (i + 1) t j * ∫ w, w j ∂M.demand i t =
      M.levelCost freeProduction m i z x t + ∑ j, c i t j * x j := by
    intro z hz
    have hint : ∀ j ∈ Finset.univ, Integrable (fun w => c (i + 1) t j * w j) (M.demand i t) :=
      fun j _ => (hw j).const_mul _
    have e1 := inventory_level_eq (M := M) (Y := freeProduction) (m := m)
      (k := unitCosts (c i t)) (fun y hy => (hc i h1 h2 t ht y hy).trans (unitCosts_apply _ _).symm)
      (x := x) (z := z) (sub_nonneg.2 hz)
    have e2 := inventory_post_eq (unitCosts (c i t)) (unitCosts (c (i + 1) t))
      (hW.integrable h1 h2 t ht z) (by
        simp only [unitCosts_apply]
        exact integrable_finsetSum _ hint)
    simp only [unitCosts_apply, Pi.sub_apply, integral_finsetSum _ hint, integral_const_mul]
      at e1 e2
    have e3 : ∑ j, (c i t j - M.γ * c (i + 1) t j) * z j =
        ∑ j, c i t j * z j - M.γ * ∑ j, c (i + 1) t j * z j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, e3]
    ring
  obtain ⟨⟨z, hz, he⟩, hl⟩ := InventoryModel.optCost_isLeast ha h1 h2 ht x
  rw [freeProduction_levels] at hz hl
  constructor
  · refine ⟨z, hz, ?_⟩
    simp only at he ⊢
    rw [key z hz, he]
  · rintro _ ⟨y, hy, rfl⟩
    have := hl ⟨y, hy, rfl⟩
    simp only at this ⊢
    rw [key y hy]
    linarith

/-- **Upper bounds on production** in Theorem 3.10.4 (Topkis, p. 170): if at most the vector
`u i ≥ 0` can be produced in period `i`, where `u i` does not depend on the parameter, then the two
conclusions still hold. -/
theorem claim_3_10_upper_bound_several {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ} {u : ℕ → ι → ℝ}
    (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : SeveralProductsConditions M (fun i => Set.Icc 0 (u i)) T m c) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn (fun p : (ι → ℝ) × τ =>
      M.optCost (fun i => Set.Icc 0 (u i)) m i p.1 p.2 + ∑ j, c i p.2 j * p.1 j)
        (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : (ι → ℝ) × τ => argminOn (fun z =>
      M.postCost (fun i => Set.Icc 0 (u i)) (fun z => ∑ j, c i p.2 j * z j) m i z p.2)
        (Set.Icc p.1 (p.1 + u i))) (Set.univ ×ˢ T) := by
  obtain ⟨h1, h2⟩ := inventory_several_products hW
    (fun i _ _ => inventory_bounded_sublattice (u i)) hC
  have he : ∀ (i : ℕ) (x : ι → ℝ), {z | z - x ∈ Set.Icc 0 (u i)} = Set.Icc x (x + u i) := by
    intro i x
    ext z
    simp [add_comm x]
  refine ⟨h1, fun i a b => ?_⟩
  have := h2 i a b
  simp only [he] at this
  exact this

/-! ### Dependence on the initial inventory -/

/-- **Optimal levels increase with the initial inventory** (Topkis, p. 171), under the conditions of
Theorem 3.10.2, for each problem `t`. -/
theorem claim_3_10_initial_inventory {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} (hW : WellPosed M freeProduction T m)
    (hC : ConvexCostConditions M freeProduction T m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ}
    (ht : t ∈ T) : IncreasingCorrOn (fun x : ℝ => argminOn (fun z => M.cost i (z - x) t +
      M.hold i z t + M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z}) Set.univ :=
  fun x _ y _ hxy => theorem_3_10_2_c hW hC h1 h2 (s := (x, t)) ⟨trivial, ht⟩ (t := (y, t))
    ⟨trivial, ht⟩ ⟨hxy, le_rfl⟩

/-- Optimal levels increase with the initial inventory (Topkis, p. 171), under the conditions of
Theorem 3.10.3. -/
theorem claim_3_10_initial_inventory_single {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {c : ℕ → τ → ℝ} (hW : WellPosed M freeProduction T m)
    (hC : SingleProductConditions M freeProduction T m c) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m)
    {t : τ} (ht : t ∈ T) : IncreasingCorrOn (fun x : ℝ => argminOn (fun z => c i t * z +
      M.hold i z t + M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z}) Set.univ :=
  fun x _ y _ hxy => theorem_3_10_3_c hW hC h1 h2 (s := (x, t)) ⟨trivial, ht⟩ (t := (y, t))
    ⟨trivial, ht⟩ ⟨hxy, le_rfl⟩

/-- Optimal levels increase with the initial inventory (Topkis, p. 171), under the conditions of
Theorem 3.10.4: the levels of all products increase with the initial levels of all products. -/
theorem claim_3_10_initial_inventory_several {ι τ : Type*} [Fintype ι] [LinearOrder τ]
    {M : InventoryModel (ι → ℝ) τ} {T : Set τ} {m : ℕ} {c : ℕ → τ → ι → ℝ}
    (hW : WellPosed M freeProduction T m) (hC : SeveralProductsConditions M freeProduction T m c)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m) {t : τ} (ht : t ∈ T) :
    IncreasingCorrOn (fun x : ι → ℝ => argminOn (fun z => ∑ j, c i t j * z j +
      M.hold i z t + M.γ * ∫ w, M.f m (i + 1) (z - w) t ∂M.demand i t) {z | x ≤ z}) Set.univ :=
  fun x _ y _ hxy => theorem_3_10_4_b hW hC h1 h2 (s := (x, t)) ⟨trivial, ht⟩ (t := (y, t))
    ⟨trivial, ht⟩ ⟨hxy, le_rfl⟩

end Topkis.DynamicStochastic
