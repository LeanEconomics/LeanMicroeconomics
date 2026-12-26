/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSolutions
import TopkisDynamicStochastic.InventoryModel
import TopkisDynamicStochastic.PreservingTransformations
import TopkisSupermodularFunctions.Preservation

/-!
# Inventory problems with a convex production cost (Topkis, Theorem 3.10.2, p. 172)

* `inventory_convex_sInf`: partial minimization of a convex function gives a convex function
  (Dantzig 1955, cited on p. 172).
* `inventory_step`: one step of the backward induction. If the cost is submodular in the level `z`
  after production, the level `x` before production and the parameter `t`, then its minimum is
  submodular in `(x, t)` and the sets of minimizers are increasing in `(x, t)`.
* `theorem_3_10_2_a`, `theorem_3_10_2_b`, `theorem_3_10_2_c`: the three parts of the theorem. The
  condition "so `m = 1`" in the book means `n = 1`: `m` is the number of periods.
* `claim_3_10_upper_bound_convex`: the same with an upper bound on production in each period, the
  modification mentioned on p. 170.

The production cost only has to be convex on the possible production levels. Sets of minimizers are
compared in the induced set order.
-/

namespace Topkis.DynamicStochastic

open MeasureTheory Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- **Convexity under minimization** (Topkis, p. 172, citing Dantzig 1955): if `F(z, x)` is convex
on a convex set of pairs, and bounded below on each section, and no section is empty, then the
infimum over `z` is convex in `x`. -/
theorem inventory_convex_sInf {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {S : Set (E × F)} {φ : E → F → ℝ} (hφ : ConvexOn ℝ S fun p : E × F => φ p.1 p.2)
    (hne : ∀ x, ∃ z, (z, x) ∈ S) (hb : ∀ x, BddBelow ((fun z => φ z x) '' {z | (z, x) ∈ S})) :
    ConvexOn ℝ Set.univ fun x => sInf ((fun z => φ z x) '' {z | (z, x) ∈ S}) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb' hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hN : ∀ x, ((fun z => φ z x) '' {z | (z, x) ∈ S}).Nonempty := fun x =>
    Set.Nonempty.image _ (hne x)
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := Real.lt_sInf_add_pos (hN x) hε
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := Real.lt_sInf_add_pos (hN y) hε
  have h1 := hφ.1 hu hv ha hb' hab
  have h2 := hφ.2 hu hv ha hb' hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 hu' hv'
  refine (csInf_le (hb _) ⟨a • u + b • v, h1, rfl⟩).trans (h2.trans ?_)
  have h3 := mul_le_mul_of_nonneg_left hu'.le ha
  have h4 := mul_le_mul_of_nonneg_left hv'.le hb'
  have h5 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  linarith

/-- The pairs of levels `(z, x)` with `z ≥ x` form a sublattice. -/
theorem inventory_free_sublattice {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] :
    IsSublattice {p : E × E | p.1 - p.2 ∈ Set.Ici (0 : E)} := by
  constructor
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, sub_nonneg] at h h'
    simpa only [Set.mem_ofPred_eq, Prod.mk_sup_mk, Set.mem_Ici, sub_nonneg] using sup_le_sup h h'
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, sub_nonneg] at h h'
    simpa only [Set.mem_ofPred_eq, Prod.mk_inf_mk, Set.mem_Ici, sub_nonneg] using inf_le_inf h h'

/-- The pairs of levels `(z, x)` with `x ≤ z ≤ x + u` form a sublattice. -/
theorem inventory_bounded_sublattice {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (u : E) : IsSublattice {p : E × E | p.1 - p.2 ∈ Set.Icc 0 u} := by
  constructor
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add'] at h h'
    simp only [Set.mem_ofPred_eq, Prod.mk_sup_mk, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add']
    refine ⟨sup_le_sup h.1 h'.1, ?_⟩
    rw [sup_add]
    exact sup_le_sup h.2 h'.2
  · rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add'] at h h'
    simp only [Set.mem_ofPred_eq, Prod.mk_inf_mk, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add']
    refine ⟨inf_le_inf h.1 h'.1, ?_⟩
    rw [inf_add]
    exact inf_le_inf h.2 h'.2

/-- For a single product and an interval `Y` of production levels, the pairs `(z, x)` with
`z - x ∈ Y` form a sublattice. -/
theorem inventory_interval_sublattice {Y : Set ℝ} (hY : Y.OrdConnected) :
    IsSublattice {p : ℝ × ℝ | p.1 - p.2 ∈ Y} := by
  have key : ∀ z x z' x' : ℝ, z - x ∈ Y → z' - x' ∈ Y →
      z ⊔ z' - x ⊔ x' ∈ Y ∧ z ⊓ z' - x ⊓ x' ∈ Y := by
    intro z x z' x' h h'
    rcases le_total z z' with h1 | h1 <;> rcases le_total x x' with h2 | h2 <;>
      simp only [sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right, h1, h2, h, h',
        and_self]
    · exact ⟨hY.out h h' ⟨by linarith, by linarith⟩, hY.out h h' ⟨by linarith, by linarith⟩⟩
    · exact ⟨hY.out h' h ⟨by linarith, by linarith⟩, hY.out h' h ⟨by linarith, by linarith⟩⟩
  exact ⟨fun p hp q hq => (key _ _ _ _ hp hq).1, fun p hp q hq => (key _ _ _ _ hp hq).2⟩

/-- **One step of the backward induction** (Topkis, pp. 172-174, by Theorems 2.7.6 and 2.8.2). If
the pairs `(z, x)` with `z - x ∈ Y` form a sublattice and `F(z, (x, t))` is submodular, then the
minimum over `z` is submodular in `(x, t)` and the sets of minimizers are increasing in `(x, t)`. -/
theorem inventory_step {E τ : Type*} [AddCommGroup E] [Lattice E] [LinearOrder τ] {Y : Set E}
    (hY : IsSublattice {p : E × E | p.1 - p.2 ∈ Y}) (hne : Y.Nonempty) {T : Set τ}
    {F : E → E × τ → ℝ}
    (hF : SubmodularOn (fun p : E × (E × τ) => F p.1 p.2) {p | p.1 - p.2.1 ∈ Y ∧ p.2.2 ∈ T}) :
    ((∀ q ∈ Set.univ ×ˢ T, BddBelow ((fun z => F z q) '' {z | z - q.1 ∈ Y})) →
      SubmodularOn (fun q => sInf ((fun z => F z q) '' {z | z - q.1 ∈ Y})) (Set.univ ×ˢ T)) ∧
      IncreasingCorrOn (fun q : E × τ => argminOn (fun z => F z q) {z | z - q.1 ∈ Y})
        (Set.univ ×ˢ T) := by
  set S : Set (E × (E × τ)) := {p | p.1 - p.2.1 ∈ Y ∧ p.2.2 ∈ T} with hS
  have hSl : IsSublattice S := by
    constructor
    · rintro ⟨z, x, s⟩ ⟨h, hs⟩ ⟨z', x', s'⟩ ⟨h', hs'⟩
      exact ⟨hY.supClosed (a := (z, x)) h (b := (z', x')) h', LinearOrder.supClosed T hs hs'⟩
    · rintro ⟨z, x, s⟩ ⟨h, hs⟩ ⟨z', x', s'⟩ ⟨h', hs'⟩
      exact ⟨hY.infClosed (a := (z, x)) h (b := (z', x')) h', LinearOrder.infClosed T hs hs'⟩
  have hsec : ∀ q ∈ (Set.univ ×ˢ T : Set (E × τ)), sectionAt S q = {z | z - q.1 ∈ Y} := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  have hproj : Prod.snd '' S = Set.univ ×ˢ T := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨p, hp, he⟩
      rw [← he]
      exact ⟨trivial, hp.2⟩
    · rintro ⟨-, ht⟩
      obtain ⟨y, hy⟩ := hne
      exact ⟨(y + x, x, t), ⟨by simpa using hy, ht⟩, rfl⟩
  constructor
  · intro hb
    have h := theorem_2_7_6_min hSl hF (by
      rw [hproj]
      intro q hq
      rw [hsec q hq]
      exact hb q hq)
    rw [hproj] at h
    intro p hp q hq
    have hp' : p ⊔ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.supClosed T hp.2 hq.2⟩
    have hq' : p ⊓ q ∈ (Set.univ ×ˢ T : Set (E × τ)) := ⟨trivial, LinearOrder.infClosed T hp.2 hq.2⟩
    have := h hp hq
    simpa only [partialInf, hsec p hp, hsec q hq, hsec _ hp', hsec _ hq'] using this
  · intro p hp q hq hpq a ha b hb
    have h := theorem_2_8_2_min (f := F) hSl hF
    have h1 : minimalSolutions F (sectionAt S) p =
        argminOn (fun z => F z p) {z | z - p.1 ∈ Y} := by
      rw [minimalSolutions, hsec p hp]
    have h2 : minimalSolutions F (sectionAt S) q =
        argminOn (fun z => F z q) {z | z - q.1 ∈ Y} := by
      rw [minimalSolutions, hsec q hq]
    have h3 := h (s := p) (by rw [Set.mem_ofPred_eq, h1]; exact ⟨a, ha⟩) (t := q)
      (by rw [Set.mem_ofPred_eq, h2]; exact ⟨b, hb⟩) hpq
    rw [h1, h2] at h3
    exact h3 ha hb

/-- A function of the first and the third variable that is submodular on `E × T` is submodular in
all three variables. -/
theorem inventory_lift {E τ : Type*} [Lattice E] [Sub E] [LinearOrder τ] {Y : Set E} {T : Set τ}
    {G : E → τ → ℝ} (hG : SubmodularOn (fun p : E × τ => G p.1 p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : E × (E × τ) => G p.1 p.2.2) {p | p.1 - p.2.1 ∈ Y ∧ p.2.2 ∈ T} := by
  rintro ⟨z, x, s⟩ ⟨-, hs⟩ ⟨z', x', s'⟩ ⟨-, hs'⟩
  exact hG (x := (z, s)) ⟨trivial, hs⟩ (y := (z', s')) ⟨trivial, hs'⟩

/-- A convex production cost `c(z - x)` is submodular in `(z, x)` (Topkis, p. 172, by part (b) of
Lemma 2.6.2). -/
theorem inventory_cost_submodular {Y : Set ℝ} {c : ℝ → ℝ} (hc : ConvexOn ℝ Y c) :
    SubmodularOn (fun p : ℝ × ℝ => c (p.1 - p.2)) {p | p.1 - p.2 ∈ Y} := by
  have key : ∀ z x z' x' : ℝ, z - x ∈ Y → z' - x' ∈ Y → z ≤ z' → x' ≤ x →
      c (z' - x) + c (z - x') ≤ c (z - x) + c (z' - x') := by
    intro z x z' x' h h' h1 h2
    have := convexOn_increment hc (p := z - x) (q := z' - x) (d := x - x') h
      (by rwa [show z' - x + (x - x') = z' - x' by ring]) (by linarith) (by linarith)
    rw [show z - x + (x - x') = z - x' by ring, show z' - x + (x - x') = z' - x' by ring] at this
    linarith
  rintro ⟨z, x⟩ h ⟨z', x'⟩ h'
  simp only [Set.mem_ofPred_eq] at h h'
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total z z' with h1 | h1 <;> rcases le_total x x' with h2 | h2 <;>
    simp only [sup_of_le_left, sup_of_le_right, inf_of_le_left, inf_of_le_right, h1, h2]
  · linarith
  · have := key z x z' x' h h' h1 h2
    linarith
  · have := key z' x' z x h' h h1 h2
    linarith
  · linarith

/-- The expected cost of the later periods is convex in the level after production. -/
theorem inventory_future_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {μ : Measure E} {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V)
    (hi : ∀ z, Integrable (fun w => V (z - w)) μ) :
    ConvexOn ℝ Set.univ fun z => ∫ w, V (z - w) ∂μ := by
  have h := claim_2_6_concave_expected_value (μ := μ) (g := fun z w => -V (z - w)) convex_univ
    (fun z _ => (hi z).neg) (fun w => by
      refine ConvexOn.neg ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have h1 := hV.2 (Set.mem_univ (x - w)) (Set.mem_univ (y - w)) ha hb hab
      have h2 : a • (x - w) + b • (y - w) = a • x + b • y - w := by
        have h3 : w = a • w + b • w := by rw [← add_smul, hab, one_smul]
        conv_rhs => rw [h3]
        module
      rwa [h2] at h1)
  convert h.neg using 1
  ext z
  simp [integral_neg]

/-- One step of the induction for convexity: if `f_{i+1}(x, t)` is convex in `x`, then so is
`f_i(x, t)`. -/
theorem inventory_convex_one {E τ : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {m i : ℕ} (h2 : i ≤ m) {t : τ} (hγ : 0 ≤ M.γ)
    (hi : ∀ z, Integrable (fun w => M.optCost Y m (i + 1) (z - w) t) (M.demand i t))
    (hb : ∀ x, BddBelow ((fun z => M.levelCost Y m i z x t) '' {z | z - x ∈ Y i}))
    (hne : (Y i).Nonempty) (hc : ConvexOn ℝ (Y i) fun y => M.cost i y t)
    (hL : ConvexOn ℝ Set.univ fun z => M.hold i z t)
    (ih : ConvexOn ℝ Set.univ fun x => M.optCost Y m (i + 1) x t) :
    ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t := by
  have hsub : ∀ (a b : ℝ) (p q : E × E), (a • p + b • q).1 - (a • p + b • q).2 =
      a • (p.1 - p.2) + b • (q.1 - q.2) := by
    intro a b p q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    module
  have hS : Convex ℝ {p : E × E | p.1 - p.2 ∈ Y i} := by
    intro p hp q hq a b ha hb hab
    rw [Set.mem_ofPred_eq, hsub]
    exact hc.1 hp hq ha hb hab
  have hG := hL.add ((inventory_future_convex ih hi).smul hγ)
  have hφ : ConvexOn ℝ {p : E × E | p.1 - p.2 ∈ Y i}
      fun p : E × E => M.levelCost Y m i p.1 p.2 t := by
    refine ⟨hS, fun p hp q hq a b ha hb hab => ?_⟩
    have h3 := hc.2 hp hq ha hb hab
    have h4 := hG.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    rw [← hsub] at h3
    simp only [Pi.add_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at h3 h4
    simp only [InventoryModel.levelCost, smul_eq_mul, Prod.fst_add, Prod.smul_fst]
    linarith
  have := inventory_convex_sInf (φ := fun z x => M.levelCost Y m i z x t) hφ (fun x => by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y + x, by simpa using hy⟩) hb
  simp only [M.optCost_eq Y h2]
  exact this

/-- **Convexity of the minimal cost** for several products and any convex sets of production levels
(the argument for part (a) of Theorem 3.10.2, Topkis, p. 172): if production costs and holding and
penalty costs are convex, then each `f_i(x, t)` is convex in `x`. -/
theorem inventory_convex {E τ : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {M : InventoryModel E τ} {Y : ℕ → Set E} {T : Set τ} {m : ℕ} (hW : WellPosed M Y T m)
    (hne : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty) {t : τ} (ht : t ∈ T)
    (hc : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ConvexOn ℝ (Y i) fun y => M.cost i y t)
    (hL : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ConvexOn ℝ Set.univ fun z => M.hold i z t) :
    ∀ i, 1 ≤ i → i ≤ m + 1 → ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t := by
  refine inventory_backward ?_ ?_
  · simp only [M.optCost_last]
    exact convexOn_const 0 convex_univ
  · intro i h1 h2 ih
    exact inventory_convex_one h2 hW.γ_nonneg (hW.integrable h1 h2 t ht) (hW.bddBelow h1 h2 t ht)
      (hne h1 h2) (hc h1 h2) (hL h1 h2) ih

variable {τ : Type*} [LinearOrder τ] (M : InventoryModel ℝ τ) (Y : ℕ → Set ℝ) in
/-- The **conditions of Theorem 3.10.2** (Topkis, p. 172) for a single product, with production
levels in `Y i`: the production cost is convex and does not depend on `t`, the holding and penalty
cost is convex in the level and submodular, and demand is stochastically increasing in `t`. -/
structure ConvexCostConditions (T : Set τ) (m : ℕ) : Prop where
  nonempty : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → (Y i).Nonempty
  cost_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ (Y i) fun y => M.cost i y t
  cost_indep : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ s ∈ T, ∀ t ∈ T, ∀ y ∈ Y i, M.cost i y s = M.cost i y t
  hold_convex : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → ∀ t ∈ T, ConvexOn ℝ Set.univ fun z => M.hold i z t
  hold_submodular : ∀ ⦃i⦄, 1 ≤ i → i ≤ m →
    SubmodularOn (fun p : ℝ × τ => M.hold i p.1 p.2) (Set.univ ×ˢ T)
  demand_increasing : ∀ ⦃i⦄, 1 ≤ i → i ≤ m → StochIncreasingOn (M.demand i) T

/-- The induction step of Theorem 3.10.2: the cost that is minimized is submodular in the level
after production, the level before production and the parameter. -/
theorem inventory_convex_step {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ}
    {T : Set τ} {m : ℕ} (hW : WellPosed M Y T m) (hC : ConvexCostConditions M Y T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m)
    (hs : SubmodularOn (fun p : ℝ × τ => M.optCost Y m (i + 1) p.1 p.2) (Set.univ ×ˢ T)) :
    SubmodularOn (fun p : ℝ × (ℝ × τ) => M.levelCost Y m i p.1 p.2.1 p.2.2)
      {p | p.1 - p.2.1 ∈ Y i ∧ p.2.2 ∈ T} := by
  have hfut := corollary_3_10_1_submodular (hW.probability h1 h2) (hC.demand_increasing h1 h2) hs
    (fun t ht => inventory_convex hW hC.nonempty ht (fun j a b => hC.cost_convex a b t ht)
      (fun j a b => hC.hold_convex a b t ht) (i + 1) (by omega) (by omega))
    fun z t ht => hW.integrable h1 h2 t ht z
  have hlift := inventory_lift (Y := Y i) (hC.hold_submodular h1 h2)
  have hlift' := inventory_lift (Y := Y i)
    (G := fun z t => ∫ w, M.optCost Y m (i + 1) (z - w) t ∂M.demand i t) hfut
  rintro ⟨z, x, s⟩ ⟨h, hs⟩ ⟨z', x', s'⟩ ⟨h', hs'⟩
  simp only at h h' hs hs'
  have hj : s ⊔ s' ∈ T := LinearOrder.supClosed T hs hs'
  have hk : s ⊓ s' ∈ T := LinearOrder.infClosed T hs hs'
  have hY := inventory_interval_sublattice (hC.cost_convex h1 h2 s hs).1.ordConnected
  have e1 := hlift (x := (z, x, s)) ⟨h, hs⟩ (y := (z', x', s')) ⟨h', hs'⟩
  have e2 := mul_le_mul_of_nonneg_left
    (hlift' (x := (z, x, s)) ⟨h, hs⟩ (y := (z', x', s')) ⟨h', hs'⟩) hW.γ_nonneg
  have e3 := inventory_cost_submodular (hC.cost_convex h1 h2 s hs) (x := (z, x)) h
    (y := (z', x')) h'
  have c1 := hC.cost_indep h1 h2 s' hs' s hs _ h'
  have c2 := hC.cost_indep h1 h2 _ hj s hs _ (hY.supClosed (a := (z, x)) h (b := (z', x')) h')
  have c3 := hC.cost_indep h1 h2 _ hk s hs _ (hY.infClosed (a := (z, x)) h (b := (z', x')) h')
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, InventoryModel.levelCost] at e1 e2 e3 c1 c2 c3 ⊢
  rw [c1, c2, c3]
  linarith

/-- Theorem 3.10.2 for any intervals of production levels. -/
theorem inventory_convex_cost {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {Y : ℕ → Set ℝ}
    {T : Set τ} {m : ℕ} (hW : WellPosed M Y T m) (hC : ConvexCostConditions M Y T m) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T, ConvexOn ℝ Set.univ fun x => M.optCost Y m i x t) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : ℝ × τ =>
      argminOn (fun z => M.levelCost Y m i z p.1 p.2) {z | z - p.1 ∈ Y i}) (Set.univ ×ˢ T) := by
  have hY : ∀ i, 1 ≤ i → i ≤ m → ∀ t ∈ T, IsSublattice {p : ℝ × ℝ | p.1 - p.2 ∈ Y i} :=
    fun i h1 h2 t ht => inventory_interval_sublattice (hC.cost_convex h1 h2 t ht).1.ordConnected
  have hb : ∀ i, 1 ≤ i → i ≤ m + 1 →
      SubmodularOn (fun p : ℝ × τ => M.optCost Y m i p.1 p.2) (Set.univ ×ˢ T) := by
    refine inventory_backward ?_ ?_
    · intro p _ q _
      simp only [M.optCost_last]
      norm_num
    · intro i h1 h2 ih p hp q hq
      have h := (inventory_step (hY i h1 h2 p.2 hp.2) (hC.nonempty h1 h2)
        (F := fun z q => M.levelCost Y m i z q.1 q.2) (inventory_convex_step hW hC h1 h2 ih)).1
        fun q hq => hW.bddBelow h1 h2 q.2 hq.2 q.1
      simp only [M.optCost_eq Y h2]
      exact h hp hq
  refine ⟨fun i h1 h2 t ht => inventory_convex hW hC.nonempty ht
    (fun j a b => hC.cost_convex a b t ht) (fun j a b => hC.hold_convex a b t ht) i h1 h2, hb, ?_⟩
  intro i h1 h2 p hp q hq hpq
  exact (inventory_step (hY i h1 h2 p.2 hp.2) (hC.nonempty h1 h2)
    (F := fun z q => M.levelCost Y m i z q.1 q.2)
    (inventory_convex_step hW hC h1 h2 (hb (i + 1) (by omega) (by omega)))).2 hp hq hpq

/-- **Theorem 3.10.2(a)** (Topkis, p. 172): `f_i(x, t)` is convex in `x` for each `t`. -/
theorem theorem_3_10_2_a {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    (hW : WellPosed M freeProduction T m) (hC : ConvexCostConditions M freeProduction T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m + 1) {t : τ} (ht : t ∈ T) :
    ConvexOn ℝ Set.univ fun x => M.f m i x t := (inventory_convex_cost hW hC).1 i h1 h2 t ht

/-- **Theorem 3.10.2(b)** (Topkis, p. 172): `f_i(x, t)` is submodular in `(x, t)`. -/
theorem theorem_3_10_2_b {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    (hW : WellPosed M freeProduction T m) (hC : ConvexCostConditions M freeProduction T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m + 1) :
    SubmodularOn (fun p : ℝ × τ => M.f m i p.1 p.2) (Set.univ ×ˢ T) :=
  (inventory_convex_cost hW hC).2.1 i h1 h2

/-- **Theorem 3.10.2(c)** (Topkis, p. 172): the set of optimal levels after production is increasing
in the level `x` before production and the parameter `t`. -/
theorem theorem_3_10_2_c {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ} {T : Set τ} {m : ℕ}
    (hW : WellPosed M freeProduction T m) (hC : ConvexCostConditions M freeProduction T m) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ m) :
    IncreasingCorrOn (fun p : ℝ × τ => argminOn (fun z => M.cost i (z - p.1) p.2 + M.hold i z p.2 +
      M.γ * ∫ w, M.f m (i + 1) (z - w) p.2 ∂M.demand i p.2) {z | p.1 ≤ z}) (Set.univ ×ˢ T) := by
  have := (inventory_convex_cost hW hC).2.2 i h1 h2
  simp only [freeProduction_levels] at this
  exact this

/-- **An upper bound on production** in Theorem 3.10.2 (Topkis, p. 170): if at most `u i ≥ 0` can be
produced in period `i`, where `u i` does not depend on the parameter, then the three conclusions
still hold. -/
theorem claim_3_10_upper_bound_convex {τ : Type*} [LinearOrder τ] {M : InventoryModel ℝ τ}
    {T : Set τ} {m : ℕ} {u : ℕ → ℝ} (hW : WellPosed M (fun i => Set.Icc 0 (u i)) T m)
    (hC : ConvexCostConditions M (fun i => Set.Icc 0 (u i)) T m) :
    (∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ∈ T,
      ConvexOn ℝ Set.univ fun x => M.optCost (fun i => Set.Icc 0 (u i)) m i x t) ∧
    (∀ i, 1 ≤ i → i ≤ m + 1 → SubmodularOn
      (fun p : ℝ × τ => M.optCost (fun i => Set.Icc 0 (u i)) m i p.1 p.2) (Set.univ ×ˢ T)) ∧
    ∀ i, 1 ≤ i → i ≤ m → IncreasingCorrOn (fun p : ℝ × τ =>
      argminOn (fun z => M.levelCost (fun i => Set.Icc 0 (u i)) m i z p.1 p.2)
        (Set.Icc p.1 (p.1 + u i))) (Set.univ ×ˢ T) := by
  have := inventory_convex_cost hW hC
  have he : ∀ (i : ℕ) (x : ℝ), {z | z - x ∈ Set.Icc 0 (u i)} = Set.Icc x (x + u i) := by
    intro i x
    ext z
    simp [add_comm x]
  simpa only [he] using this

end Topkis.DynamicStochastic
