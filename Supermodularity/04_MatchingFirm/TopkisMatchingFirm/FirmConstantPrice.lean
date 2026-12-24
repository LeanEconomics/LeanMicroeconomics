/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.CostLinear

/-!
# The firm with a constant price

Topkis, *Supermodularity and Complementarity*, Example 3.3.1 and Theorem 3.3.1, pp. 106-107. The
price is a constant parameter; demand and the nonlinear production cost depend on the decision and
on the variable parameter.

`ConstantPriceConditions` collects the hypotheses of Theorem 3.3.1. They are stated for levels of
production in a convex set `Z` that contains all demands; with `Z = ℝ` the functions are defined for
every real number. `constantPrice_instance` is an example in which they hold.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-- **The core of Theorem 3.3.1(a)** on one lattice of variables `w`: if demand `μ` is increasing
and supermodular, `p z - c(z, w)` is increasing in `z`, and `c` is concave in `z` and submodular in
`(z, w)`, then the operating profit is supermodular. By Lemma 2.6.4. -/
theorem profit_operating_supermodular {L : Type*} [Lattice L] {W : Set L} (hW : IsSublattice W)
    {p : ℝ} {μ : L → ℝ} {c : ℝ → L → ℝ} {Z : Set ℝ} (hZ : Convex ℝ Z) (hμZ : ∀ w ∈ W, μ w ∈ Z)
    (hμm : MonotoneOn μ W) (hμs : SupermodularOn μ W)
    (hm : ∀ w ∈ W, MonotoneOn (fun z => p * z - c z w) Z)
    (hcc : ∀ w ∈ W, ConcaveOn ℝ Z fun z => c z w)
    (hcs : SubmodularOn (fun q : ℝ × L => c q.1 q.2) (Z ×ˢ W)) :
    SupermodularOn (fun w => p * μ w - c (μ w) w) W := by
  refine lemma_2_6_4_one (g := fun z w => p * z - c z w) hW hμm hμs hZ hμZ ?_ hm fun w hw => ?_
  · refine SupermodularOn.sub (f := fun q : ℝ × L => p * q.1) (fun x _ y _ => ?_) hcs
    exact (example_2_6_2_a (fun z : ℝ => p * z) Set.univ).1 (Set.mem_univ x.1) (Set.mem_univ y.1)
  · exact (cost_linear_concave_convex p hZ).2.sub (hcc w hw)

variable {α τ : Type*} [Lattice α] [Lattice τ] (p : ℝ) (μ : α → τ → ℝ) (c : ℝ → α → τ → ℝ)
  (k : α → τ → ℝ) (Z : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.1** (Topkis, p. 106), other than that `X` and `T` are
sublattices. The set `Z` of levels of production is convex and contains the demands. -/
structure ConstantPriceConditions : Prop where
  convex_levels : Convex ℝ Z
  demand_mem : ∀ x ∈ X, ∀ t ∈ T, μ x t ∈ Z
  demand_mono : MonotoneOn (fun q : α × τ => μ q.1 q.2) (X ×ˢ T)
  demand_super : SupermodularOn (fun q : α × τ => μ q.1 q.2) (X ×ˢ T)
  margin_mono : ∀ x ∈ X, ∀ t ∈ T, MonotoneOn (fun z => p * z - c z x t) Z
  cost_concave : ∀ x ∈ X, ∀ t ∈ T, ConcaveOn ℝ Z fun z => c z x t
  cost_sub : SubmodularOn (fun q : ℝ × α × τ => c q.1 q.2.1 q.2.2) (Z ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : α × τ => k q.1 q.2) (X ×ˢ T)

/-- The hypotheses of Theorem 3.3.1 pass to subsets of decisions and parameters. -/
theorem ConstantPriceConditions.mono {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X X' : Set α} {T T' : Set τ}
    (h : ConstantPriceConditions p μ c k Z X T) (hX : X' ⊆ X) (hT : T' ⊆ T) :
    ConstantPriceConditions p μ c k Z X' T' where
  convex_levels := h.convex_levels
  demand_mem x hx t ht := h.demand_mem x (hX hx) t (hT ht)
  demand_mono := h.demand_mono.mono (Set.prod_mono hX hT)
  demand_super := h.demand_super.mono (Set.prod_mono hX hT)
  margin_mono x hx t ht := h.margin_mono x (hX hx) t (hT ht)
  cost_concave x hx t ht := h.cost_concave x (hX hx) t (hT ht)
  cost_sub := h.cost_sub.mono (Set.prod_mono_right (Set.prod_mono hX hT))
  other_sub := h.other_sub.mono (Set.prod_mono hX hT)

/-- **Theorem 3.3.1(a)** (Topkis, p. 106): with a constant price, profit is supermodular in the
decision and the parameter. -/
theorem theorem_3_3_1_a {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (hT : IsSublattice T) (h : ConstantPriceConditions p μ c k Z X T) :
    SupermodularOn (fun q : α × τ => profitConstantPrice p μ c k q.1 q.2) (X ×ˢ T) :=
  (profit_operating_supermodular (c := fun z (q : α × τ) => c z q.1 q.2) (hX.prod hT)
    h.convex_levels (fun _ hq => h.demand_mem _ hq.1 _ hq.2) h.demand_mono h.demand_super
    (fun _ hq => h.margin_mono _ hq.1 _ hq.2) (fun _ hq => h.cost_concave _ hq.1 _ hq.2)
    h.cost_sub).sub h.other_sub

/-- **Theorem 3.3.1(b)** (Topkis, p. 106): the maximal profit is supermodular in the parameter. The
maximum is assumed to be attained, as on p. 106. -/
theorem theorem_3_3_1_b {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (hT : IsSublattice T) (h : ConstantPriceConditions p μ c k Z X T) {V : τ → ℝ}
    (hV : ∀ t ∈ T, IsGreatest ((fun x => profitConstantPrice p μ c k x t) '' X) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (theorem_3_3_1_a hX hT h) hX hT hV

/-- **Theorem 3.3.1(c)** (Topkis, p. 106): the set of optimal decisions is increasing in `(t, X)`.
The hypotheses are only needed for each chain of parameters; the feasible sets `X₁` and `X₂` are
ordered by the induced set order. -/
theorem theorem_3_3_1_c {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ} {μ : α → τ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (ConstantPriceConditions p μ c k Z X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => profitConstantPrice p μ c k x t₁) X₁)
      (argmaxOn (fun x => profitConstantPrice p μ c k x t₂) X₂) :=
  firm_statics_argmax (theorem_3_3_1_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)) h₁ h₂ h12
    (.inl rfl) (.inr rfl) ht

/-- **The linear case of Theorem 3.3.1** (Topkis, p. 107): for a production cost `c(x,t) z` with
`z ≥ 0`, the three hypotheses on the production cost hold if and only if the price is at least the
unit cost and the unit cost is decreasing and submodular in `(x, t)`. -/
theorem claim_3_3_linear_cost_constant_price {α τ : Type*} [Lattice α] [Lattice τ] {p : ℝ}
    {c : α → τ → ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T) :
    ((∀ x ∈ X, ∀ t ∈ T, MonotoneOn (fun z => p * z - c x t * z) (Set.Ici 0)) ∧
      (∀ x ∈ X, ∀ t ∈ T, ConcaveOn ℝ (Set.Ici 0) fun z => c x t * z) ∧
      SubmodularOn (fun q : ℝ × α × τ => c q.2.1 q.2.2 * q.1) (Set.Ici 0 ×ˢ X ×ˢ T)) ↔
    (∀ x ∈ X, ∀ t ∈ T, c x t ≤ p) ∧ AntitoneOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) ∧
      SubmodularOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) := by
  have h1 := cost_linear_submodular_iff (hX.prod hT) (c := fun q : α × τ => c q.1 q.2)
  constructor
  · rintro ⟨h2, -, h3⟩
    exact ⟨fun x hx t ht => cost_linear_margin_iff.1 (h2 x hx t ht), h1.1 h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨fun x hx t ht => cost_linear_margin_iff.2 (h2 x hx t ht),
      fun x _ t _ => (cost_linear_concave_convex _ (convex_Ici 0)).1, h1.2 h3⟩

/-- **An instance of Theorem 3.3.1**: price `4`, demand `1 + x + t + x t` on `[0,1]²`, the strictly
concave production cost `(3 - x) z - z² / 10` for `z` in `[0, 5]`, other costs `x² - x t`. -/
theorem constantPrice_instance :
    ConstantPriceConditions 4 (fun x t : ℝ => 1 + x + t + x * t)
      (fun z x _ => (3 - x) * z - z ^ 2 / 10) (fun x t => x ^ 2 - x * t) (Set.Icc 0 5)
      (Set.Icc 0 1) (Set.Icc 0 1) where
  convex_levels := convex_Icc 0 5
  demand_mem x hx t ht := by
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := ht
    constructor <;> nlinarith [mul_nonneg h1 h3, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4)]
  demand_mono := by
    rintro ⟨x, s⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨y, t⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ ⟨h9, h10⟩
    simp only at *
    nlinarith [mul_nonneg h1 (sub_nonneg.2 h10), mul_nonneg h7 (sub_nonneg.2 h9)]
  demand_super := by
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  margin_mono x hx t _ y hy z hz hyz := by
    simp only
    nlinarith [mul_nonneg hx.1 (sub_nonneg.2 hyz), mul_nonneg (add_nonneg hy.1 hz.1)
      (sub_nonneg.2 hyz)]
  cost_concave x _ t _ := by
    refine ⟨convex_Icc 0 5, fun y _ z _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y - z))]
  cost_sub := by
    rw [submodularOn_iff]
    rintro ⟨y, x, s⟩ - ⟨z, x', t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total y z with h | h <;> rcases le_total x x' with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

end Topkis.MatchingFirm
