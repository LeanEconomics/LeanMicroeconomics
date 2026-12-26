/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisSupermodularFunctions.GeneralizedComposition
import TopkisSupermodularGames.GameTools

/-!
# The production game with complementary products

Topkis, *Supermodularity and Complementarity*, Section 4.4.2 (pp. 198-199).

The strategy of firm `i` is `xᵢ = (ηᵢ, qᵢ, θᵢ, αᵢ, σᵢ)` in a set `S i ⊆ ℝ⁵`: the number of products,
quality, technology, advertising and market size, the components `0, …, 4`. In period `τ` demand is
`μᵢ(x, τ)` and the payoff is
`pᵢ μᵢ(x, τ) - cᵢ(μᵢ(x, τ), xᵢ, τ) - κᵢ(xᵢ, τ) - αᵢ - ψᵢ(σᵢ, τ)`.

* `ProductionModel` has the data, `IsComplementary` the hypotheses for one period,
  `IsRegular` compactness and semicontinuity, `IsTimeMonotone` the hypotheses on the dependence on
  the period.
* Added: demand is nonnegative, and the conditions on `cᵢ(z, xᵢ, τ)` are for quantities `z ≥ 0`.
* The book lets `cᵢ` and `κᵢ` depend on the first three components of `xᵢ` only; this is not needed.
-/

namespace Topkis.SupermodularGames

open Topkis.Lattices Topkis.SupermodularFunctions

/-- The data of the production game (Topkis, p. 198), with firms `ι` and periods `T`. The strategy
of a firm is a vector in `ℝ⁵`. -/
structure ProductionModel (ι T : Type*) where
  /-- the price `pᵢ` -/
  price : ι → ℝ
  /-- the demand `μᵢ(x, τ)` -/
  demand : ι → (ι → Fin 5 → ℝ) → T → ℝ
  /-- the cost `cᵢ(z, xᵢ, τ)` of the production of `z` units -/
  cost : ι → ℝ → (Fin 5 → ℝ) → T → ℝ
  /-- the technology-related cost `κᵢ(xᵢ, τ)` -/
  techCost : ι → (Fin 5 → ℝ) → T → ℝ
  /-- the marketing cost `ψᵢ(σᵢ, τ)` -/
  marketCost : ι → ℝ → T → ℝ

variable {ι T : Type*}

/-- The payoff function of firm `i` in period `τ` (Topkis, p. 198). -/
def ProductionModel.payoff (m : ProductionModel ι T) (τ : T) (i : ι) (x : ι → Fin 5 → ℝ) : ℝ :=
  m.price i * m.demand i x τ - m.cost i (m.demand i x τ) (x i) τ - m.techCost i (x i) τ - x i 3 -
    m.marketCost i (x i 4) τ

/-- **Production game with complementary products** in period `τ` (Topkis, p. 198). -/
abbrev ProductionModel.game (m : ProductionModel ι T) (S : ι → Set (Fin 5 → ℝ)) (τ : T) :
    Game ι fun _ => Fin 5 → ℝ := Game.box S (m.payoff τ)

variable [DecidableEq ι] (m : ProductionModel ι T) (S : ι → Set (Fin 5 → ℝ)) (τ : T)

/-- The hypotheses for period `τ` (Topkis, p. 198, second paragraph of the section). -/
structure ProductionModel.IsComplementary : Prop where
  sublattice : ∀ i, IsSublattice (S i)
  demand_nonneg : ∀ i, ∀ x ∈ Set.univ.pi S, 0 ≤ m.demand i x τ
  demand_mono : ∀ i, MonotoneOn (fun x => m.demand i x τ) (Set.univ.pi S)
  demand_supermodular : ∀ i, ∀ x ∈ Set.univ.pi S,
    SupermodularOn (fun y => m.demand i (Function.update x i y) τ) (S i)
  demand_diff : ∀ i, IncreasingDiffOthers S (fun x => m.demand i x τ) i
  cost_concave : ∀ i, ∀ y ∈ S i, ConcaveOn ℝ (Set.Ici 0) fun z => m.cost i z y τ
  cost_submodular : ∀ i, SubmodularOn (fun q : ℝ × (Fin 5 → ℝ) => m.cost i q.1 q.2 τ)
    (Set.Ici 0 ×ˢ S i)
  profit_mono : ∀ i, ∀ y ∈ S i,
    MonotoneOn (fun z => m.price i * z - m.cost i z y τ) (Set.Ici 0)
  techCost_submodular : ∀ i, SubmodularOn (fun y => m.techCost i y τ) (S i)

omit [DecidableEq ι] in
/-- The sets of strategies are nonempty and compact, demand is upper semicontinuous and the costs
are lower semicontinuous, in period `τ` (Topkis, pp. 198-199). -/
structure ProductionModel.IsRegular : Prop where
  nonempty : ∀ i, (S i).Nonempty
  compact : ∀ i, IsCompact (S i)
  demand_usc : ∀ i, UpperSemicontinuousOn (fun x => m.demand i x τ) (Set.univ.pi S)
  cost_lsc : ∀ i, LowerSemicontinuousOn (fun q : ℝ × (Fin 5 → ℝ) => m.cost i q.1 q.2 τ)
    (Set.Ici 0 ×ˢ S i)
  techCost_lsc : ∀ i, LowerSemicontinuousOn (fun y => m.techCost i y τ) (S i)
  marketCost_lsc : ∀ i, LowerSemicontinuousOn (fun s => m.marketCost i s τ)
    ((fun y : Fin 5 → ℝ => y 4) '' S i)

variable [Preorder T] in
/-- The hypotheses on the dependence on the period (Topkis, pp. 198-199): demand increases with `τ`
and has increasing differences in `(xᵢ, τ)`; the costs `cᵢ(z, xᵢ, τ)`, `κᵢ(xᵢ, τ)` and `ψᵢ(σᵢ, τ)`
have decreasing differences in `((z, xᵢ), τ)`, in `(xᵢ, τ)` and in `(σᵢ, τ)`. -/
structure ProductionModel.IsTimeMonotone : Prop where
  demand_time : ∀ i, ∀ x ∈ Set.univ.pi S, Monotone (m.demand i x)
  demand_time_diff : ∀ i, ∀ x ∈ Set.univ.pi S,
    IncreasingDiffOn (fun y τ => m.demand i (Function.update x i y) τ) (S i ×ˢ Set.univ)
  cost_time : ∀ i, DecreasingDiffOn (fun (q : ℝ × (Fin 5 → ℝ)) τ => m.cost i q.1 q.2 τ)
    ((Set.Ici 0 ×ˢ S i) ×ˢ Set.univ)
  techCost_time : ∀ i, DecreasingDiffOn (m.techCost i) (S i ×ˢ Set.univ)
  marketCost_time : ∀ i, DecreasingDiffOn (m.marketCost i)
    (((fun y : Fin 5 → ℝ => y 4) '' S i) ×ˢ Set.univ)

/-- The payoff after a change of the own strategy. -/
theorem productionPayoff_update (m : ProductionModel ι T) (τ : T) (i : ι) (x : ι → Fin 5 → ℝ)
    (y : Fin 5 → ℝ) : m.payoff τ i (Function.update x i y) =
      (m.price i * m.demand i (Function.update x i y) τ -
        m.cost i (m.demand i (Function.update x i y) τ) y τ) +
      -m.techCost i y τ + -y 3 + -m.marketCost i (y 4) τ := by
  simp only [ProductionModel.payoff, Function.update_self]
  ring

variable {m S τ}

/-- The profit `pᵢ z - cᵢ(z, y, τ)` is supermodular in `(z, y)` and convex in `z`. -/
theorem ProductionModel.IsComplementary.profit (h : m.IsComplementary S τ) (i : ι) :
    SupermodularOn (fun q : ℝ × (Fin 5 → ℝ) => m.price i * q.1 - m.cost i q.1 q.2 τ)
      (Set.Ici 0 ×ˢ S i) ∧
    ∀ y ∈ S i, ConvexOn ℝ (Set.Ici 0) fun z => m.price i * z - m.cost i z y τ := by
  refine ⟨fun p hp q hq => ?_, fun y hy => ?_⟩
  · have h1 := h.cost_submodular i hp hq
    have h2 : (p ⊔ q).1 + (p ⊓ q).1 = p.1 + q.1 := max_add_min p.1 q.1
    have h3 : m.price i * (p ⊔ q).1 + m.price i * (p ⊓ q).1 =
        m.price i * p.1 + m.price i * q.1 := by rw [← mul_add, h2, mul_add]
    simp only at h1 ⊢
    linarith
  · have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) fun z => m.price i * z :=
      ⟨convex_Ici 0, fun u _ v _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩
    exact h1.sub (h.cost_concave i y hy)

/-- The increment of the profit from a larger strategy `b ≥ a` and a demand `v ≥ u` is larger if the
demands are larger and have a larger difference. -/
theorem ProductionModel.IsComplementary.profit_increment (h : m.IsComplementary S τ) (i : ι)
    {a b : Fin 5 → ℝ} (ha : a ∈ S i) (hb : b ∈ S i) (hab : a ≤ b) {u v u' v' : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (huu : u ≤ u') (hvv : v ≤ v') (hd : v - u ≤ v' - u') :
    (m.price i * v - m.cost i v b τ) - (m.price i * u - m.cost i u a τ) ≤
      (m.price i * v' - m.cost i v' b τ) - (m.price i * u' - m.cost i u' a τ) := by
  have h1 := convex_four_point ((h.profit i).2 b hb) (h.profit_mono i b hb) (a := v') (b := u)
    (p := u') (q := v) (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 hu)
    (Set.mem_Ici.2 (by linarith)) huv hvv (by linarith)
  have h2 := (h.profit i).1 (x := (u', a)) ⟨Set.mem_Ici.2 (hu.trans huu), ha⟩ (y := (u, b))
    ⟨Set.mem_Ici.2 hu, hb⟩
  rw [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 huu, inf_eq_right.2 huu, sup_eq_right.2 hab,
    inf_eq_left.2 hab] at h2
  simp only at h1 h2
  linarith

omit [DecidableEq ι] in
/-- A function of one component is supermodular. -/
theorem supermodular_component (φ : ℝ → ℝ) (k : Fin 5) (A : Set (Fin 5 → ℝ)) :
    SupermodularOn (fun y => φ (y k)) A := by
  intro p _ q _
  simp only [Pi.sup_apply, Pi.inf_apply]
  rcases le_total (p k) (q k) with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h]; linarith
  · rw [sup_eq_left.2 h, inf_eq_right.2 h]

/-- **Production game** (Topkis, p. 198): under the hypotheses of `IsComplementary` the game is
supermodular. -/
theorem claim_4_4_2_supermodular (h : m.IsComplementary S τ) : (m.game S τ).IsSupermodular := by
  refine box_supermodular h.sublattice (fun i x hx => ?_) fun i a ha b hb hab x hx z hz hxz => ?_
  · simp only [productionPayoff_update]
    have h1 := lemma_2_6_4_one (h.sublattice i) (Z := Set.Ici 0)
      (f := fun y => m.demand i (Function.update x i y) τ)
      (g := fun z y => m.price i * z - m.cost i z y τ)
      (fun a ha b hb hab => h.demand_mono i (box_update hx ha) (box_update hx hb)
        (update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩))
      (h.demand_supermodular i x hx) (convex_Ici 0)
      (fun y hy => h.demand_nonneg i _ (box_update hx hy)) (h.profit i).1 (h.profit_mono i)
      (h.profit i).2
    exact lemma_2_6_1_b (lemma_2_6_1_b (lemma_2_6_1_b h1 (h.techCost_submodular i))
      (supermodular_component (fun r => -r) 3 _))
      (supermodular_component (fun r => -m.marketCost i r τ) 4 _)
  · simp only [productionPayoff_update]
    have hle : ∀ y, Function.update x i y ≤ Function.update z i y := fun y =>
      update_le_update_iff.2 ⟨le_rfl, hxz⟩
    have h1 := h.profit_increment i ha hb hab (h.demand_nonneg i _ (box_update hx ha))
      (h.demand_mono i (box_update hx ha) (box_update hx hb)
        (update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩))
      (h.demand_mono i (box_update hx ha) (box_update hz ha) (hle a))
      (h.demand_mono i (box_update hx hb) (box_update hz hb) (hle b))
      (h.demand_diff i a ha b hb hab x hx z hz hxz)
    linarith

omit [DecidableEq ι] in
/-- If `μ` is upper semicontinuous with nonnegative values, and `G(z, y)` is upper semicontinuous in
`(z, y)` and increasing in `z`, for `z ≥ 0`, then `G(μ(y), y)` is upper semicontinuous. -/
theorem usc_comp_mono {α : Type*} [TopologicalSpace α] {A : Set α} {μ : α → ℝ} {G : ℝ → α → ℝ}
    (hμ : UpperSemicontinuousOn μ A) (h0 : ∀ y ∈ A, 0 ≤ μ y)
    (hG : UpperSemicontinuousOn (fun q : ℝ × α => G q.1 q.2) (Set.Ici 0 ×ˢ A))
    (hm : ∀ y ∈ A, MonotoneOn (fun z => G z y) (Set.Ici 0)) :
    UpperSemicontinuousOn (fun y => G (μ y) y) A := by
  intro y hy r hr
  have h1 := hG (μ y, y) ⟨h0 y hy, hy⟩ r hr
  rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff] at h1
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := h1
  have h2 : nhdsWithin (μ y) (Set.Ioi (μ y)) ≤ nhdsWithin (μ y) (Set.Ici 0) :=
    nhdsWithin_mono _ fun z hz => (h0 y hy).trans (le_of_lt hz)
  obtain ⟨z, hz, hyz⟩ := ((hpa.filter_mono h2).and self_mem_nhdsWithin).exists
  filter_upwards [hpb, hμ y hy z hyz, self_mem_nhdsWithin] with w hw hwz hwA
  exact (hm w hwA (h0 w hwA) (Set.mem_Ici.2 ((h0 w hwA).trans hwz.le)) hwz.le).trans_lt (hp hz hw)

/-- The payoffs are upper semicontinuous in the own strategy. -/
theorem productionPayoff_usc (h : m.IsComplementary S τ) (hr : m.IsRegular S τ) (i : ι)
    {x : ι → Fin 5 → ℝ} (hx : x ∈ Set.univ.pi S) :
    UpperSemicontinuousOn (fun y => m.payoff τ i (Function.update x i y)) (S i) := by
  simp only [productionPayoff_update]
  have hupd : Continuous fun y => Function.update x i y := continuous_const.update i continuous_id
  have h1 : UpperSemicontinuousOn (fun y => m.demand i (Function.update x i y) τ) (S i) :=
    (hr.demand_usc i).comp (g := fun y => Function.update x i y) hupd.continuousOn
      fun y hy => box_update hx hy
  have h2 : UpperSemicontinuousOn (fun q : ℝ × (Fin 5 → ℝ) =>
      m.price i * q.1 - m.cost i q.1 q.2 τ) (Set.Ici 0 ×ˢ S i) := by
    simp only [sub_eq_add_neg]
    exact ((continuous_const.mul continuous_fst).continuousOn.upperSemicontinuousOn).add
      (usc_neg (hr.cost_lsc i))
  have h3 := usc_comp_mono (G := fun z y => m.price i * z - m.cost i z y τ) h1
    (fun y hy => h.demand_nonneg i _ (box_update hx hy)) h2 (h.profit_mono i)
  have h4 : UpperSemicontinuousOn (fun y : Fin 5 → ℝ => -y 3) (S i) :=
    (continuous_apply 3).neg.continuousOn.upperSemicontinuousOn
  have h5 : UpperSemicontinuousOn (fun y : Fin 5 → ℝ => -m.marketCost i (y 4) τ) (S i) :=
    (usc_neg (hr.marketCost_lsc i)).comp (g := fun y : Fin 5 → ℝ => y 4)
      (continuous_apply 4).continuousOn fun y hy => ⟨y, hy, rfl⟩
  exact ((h3.add (usc_neg (hr.techCost_lsc i))).add h4).add h5

/-- Conditions for the greatest (least) equilibrium point to increase as firms enter the market
(Topkis, p. 198): a firm that has not entered has its least strategy. The equilibrium points
exist. -/
theorem claim_4_4_2_entry [Finite ι] (h : m.IsComplementary S τ) (hr : m.IsRegular S τ) :
    (m.game S τ).EntryMonotone :=
  box_entry (claim_4_4_2_supermodular h) hr.nonempty hr.compact
    fun i _ hx => productionPayoff_usc h hr i hx

/-- The payoff has increasing differences in `(xᵢ, τ)` (Topkis, p. 199). -/
theorem claim_4_4_2_time_differences [Preorder T] (h : ∀ τ, m.IsComplementary S τ)
    (ht : m.IsTimeMonotone S) (i : ι) {x : ι → Fin 5 → ℝ} (hx : x ∈ Set.univ.pi S) :
    IncreasingDiffOn (fun y τ => m.payoff τ i (Function.update x i y)) (S i ×ˢ Set.univ) := by
  intro a b s t hab hst ha hb _ _
  have ha' := box_update hx ha.1
  have hb' := box_update hx hb.1
  have hle : Function.update x i a ≤ Function.update x i b :=
    update_le_update_iff.2 ⟨hab, fun _ _ => le_rfl⟩
  have k1 := (h s).profit_increment i ha.1 hb.1 hab ((h s).demand_nonneg i _ ha')
    ((h s).demand_mono i ha' hb' hle) (ht.demand_time i _ ha' hst) (ht.demand_time i _ hb' hst)
    (by have := ht.demand_time_diff i x hx hab hst ha hb ⟨ha.1, trivial⟩ ⟨hb.1, trivial⟩
        simp only at this; linarith)
  have k2 := ht.cost_time i (x := (m.demand i (Function.update x i a) t, a))
    (y := (m.demand i (Function.update x i b) t, b)) ⟨(h t).demand_mono i ha' hb' hle, hab⟩ hst
    ⟨⟨(h t).demand_nonneg i _ ha', ha.1⟩, trivial⟩ ⟨⟨(h t).demand_nonneg i _ hb', hb.1⟩, trivial⟩
    ⟨⟨(h t).demand_nonneg i _ ha', ha.1⟩, trivial⟩ ⟨⟨(h t).demand_nonneg i _ hb', hb.1⟩, trivial⟩
  have k3 := ht.techCost_time i hab hst ha hb ⟨ha.1, trivial⟩ ⟨hb.1, trivial⟩
  have k4 := ht.marketCost_time i (hab 4) hst ⟨⟨a, ha.1, rfl⟩, trivial⟩ ⟨⟨b, hb.1, rfl⟩, trivial⟩
    ⟨⟨a, ha.1, rfl⟩, trivial⟩ ⟨⟨b, hb.1, rfl⟩, trivial⟩
  simp only [productionPayoff_update] at k2 k3 k4 ⊢
  linarith

/-- **Production game with the period as a parameter** (Topkis, pp. 198-199): the greatest (least)
equilibrium point for each period exists and increases with the period. -/
theorem claim_4_4_2_parametric [Finite ι] [PartialOrder T] [Nonempty T]
    (h : ∀ τ, m.IsComplementary S τ) (hr : ∀ τ, m.IsRegular S τ) (ht : m.IsTimeMonotone S) :
    EquilibriaMonotone fun τ => m.game S τ :=
  have τ₀ := Classical.arbitrary T
  box_parametric (fun τ => claim_4_4_2_supermodular (h τ)) (hr τ₀).nonempty (hr τ₀).compact
    (fun τ i _ hx => productionPayoff_usc (h τ) (hr τ) i hx) fun i _ hx =>
      claim_4_4_2_time_differences h ht i hx

/-! ### An instance -/

/-- An instance of the production game: price `3`, demand `(1 + τ) ∑ₖ ∑ₗ xₖₗ` in period
`τ = 0, 1, …`, production cost `z (2 - θ)`, technology cost `θ²` and marketing cost `σ`. -/
def productionSample (ι : Type*) [Fintype ι] : ProductionModel ι ℕ where
  price _ := 3
  demand _ x τ := (1 + τ) * ∑ k, ∑ l, x k l
  cost _ z y _ := z * (2 - y 2)
  techCost _ y _ := y 2 ^ 2
  marketCost _ s _ := s

/-- The hypotheses of the production game hold for `productionSample` with `Sᵢ = [0, 1]⁵`. -/
theorem claim_4_4_2_instance [Fintype ι] :
    (∀ τ, (productionSample ι).IsComplementary (fun _ => Set.Icc 0 1) τ) ∧
    (∀ τ, (productionSample ι).IsRegular (fun _ => Set.Icc 0 1) τ) ∧
    (productionSample ι).IsTimeMonotone fun _ => Set.Icc 0 1 := by
  have hτ : ∀ τ : ℕ, (0 : ℝ) ≤ 1 + τ := fun τ => by positivity
  have hmono : ∀ x z : ι → Fin 5 → ℝ, x ≤ z → ∑ k, ∑ l, x k l ≤ ∑ k, ∑ l, z k l := fun x z h =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h k l
  have hupd : ∀ (i : ι) (x : ι → Fin 5 → ℝ) (y : Fin 5 → ℝ),
      ∑ k, ∑ l, Function.update x i y k l =
        ∑ l, y l + ∑ k ∈ Finset.univ.erase i, ∑ l, x k l := fun i x y => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hnn : ∀ x ∈ Set.univ.pi fun _ : ι => Set.Icc (0 : Fin 5 → ℝ) 1, 0 ≤ ∑ k, ∑ l, x k l :=
    fun x hx => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => (hx k trivial).1 l
  refine ⟨fun τ => ⟨fun _ => box_Icc_sublattice _ _, fun i x hx => mul_nonneg (hτ τ) (hnn x hx),
    fun i x _ z _ hxz => mul_le_mul_of_nonneg_left (hmono x z hxz) (hτ τ), fun i x _ p _ q _ => ?_,
    fun i a _ b _ _ x _ z _ _ => ?_, fun i y _ => ?_, fun i p hp q hq => ?_, fun i y hy => ?_,
    fun i => supermodular_component (fun r => -r ^ 2) 2 _⟩, fun τ => ⟨fun _ => ⟨0, by simp⟩,
    fun _ => isCompact_Icc, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨fun i x hx s t hst => ?_, fun i x _ a b s t hab hst _ _ _ _ => ?_,
    fun i a b s t _ _ _ _ _ _ => ?_, fun i a b s t _ _ _ _ _ _ => ?_,
    fun i a b s t _ _ _ _ _ _ => ?_⟩⟩
  · have h1 : ∑ l, (p ⊔ q) l + ∑ l, (p ⊓ q) l = ∑ l, p l + ∑ l, q l := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => max_add_min (p l) (q l)
    simp only [productionSample, hupd]
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hτ τ)
  · simp only [productionSample, hupd]
    linarith
  · exact ⟨convex_Ici 0, fun u _ v _ a b _ _ _ => by
      simp only [productionSample, smul_eq_mul]; linarith⟩
  · simp only [productionSample, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf,
      Pi.sup_apply, Pi.inf_apply]
    rcases le_total p.1 q.1 with h1 | h1 <;> rcases le_total (p.2 2) (q.2 2) with h2 | h2 <;>
      simp only [sup_eq_left.2 h1, sup_eq_left.2 h2, sup_eq_right.2 h1, sup_eq_right.2 h2,
        inf_eq_left.2 h1, inf_eq_left.2 h2, inf_eq_right.2 h1, inf_eq_right.2 h2] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · intro u _ v _ huv
    have h1 : 0 ≤ y 2 := hy.1 2
    simp only [productionSample]
    nlinarith [mul_nonneg h1 (sub_nonneg.2 huv)]
  · exact (by simp only [productionSample]; fun_prop : Continuous fun x : ι → Fin 5 → ℝ =>
      (productionSample ι).demand i x τ).continuousOn.upperSemicontinuousOn
  · exact (by simp only [productionSample]; fun_prop : Continuous fun q : ℝ × (Fin 5 → ℝ) =>
      (productionSample ι).cost i q.1 q.2 τ).continuousOn.lowerSemicontinuousOn
  · exact (by simp only [productionSample]; fun_prop : Continuous fun y : Fin 5 → ℝ =>
      (productionSample ι).techCost i y τ).continuousOn.lowerSemicontinuousOn
  · exact (by simp only [productionSample]; fun_prop : Continuous fun s : ℝ =>
      (productionSample ι).marketCost i s τ).continuousOn.lowerSemicontinuousOn
  · have h1 : (s : ℝ) ≤ t := Nat.cast_le.2 hst
    exact mul_le_mul_of_nonneg_right (by linarith) (hnn x hx)
  · have h1 : (s : ℝ) ≤ t := Nat.cast_le.2 hst
    have h2 : ∑ l, a l ≤ ∑ l, b l := Finset.sum_le_sum fun l _ => hab l
    simp only [productionSample, hupd]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · simp [productionSample]
  · simp [productionSample]
  · simp [productionSample]

end Topkis.SupermodularGames
