/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.CostLinear

/-!
# The firm with a variable price: three models

Topkis, *Supermodularity and Complementarity*, pp. 115-120. The price is a decision variable or a
variable parameter, and the optimal price increases with the parameter.

* Example 3.3.5 and Theorem 3.3.3: general demand, linear production cost with a constant
  coefficient; `VariablePriceConditions`.
* Example 3.3.7 and Theorem 3.3.4: demand depends on the price only, general production cost;
  `PriceDemandConditions`.
* Example 3.3.9 and Theorem 3.3.5: demand and production cost depend on one more variable `y` in a
  chain; `ExtraVariableConditions`.

Each theorem has part (a), profit is supermodular in all variables; part (b), the maximal profit is
supermodular in the parameters; and part (c), the optimal decisions increase in the parameters and
the feasible sets. Parts (b) and (c) have one statement for each choice of the decision variables.
As on p. 106, in part (c) the hypotheses are required for each chain in the set `T` only.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### Theorem 3.3.3 -/

variable {α τ : Type*} [Lattice α] [Lattice τ] (c : ℝ) (μ : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
  (P : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.3** (Topkis, p. 115), other than that `X` and `T` are
sublattices. The first is part of Example 3.3.5: all prices are at least the unit cost `c`. -/
structure VariablePriceConditions : Prop where
  price_ge : ∀ p ∈ P, c ≤ p
  demand_mono : ∀ p ∈ P, MonotoneOn (fun q : α × τ => μ p q.1 q.2) (X ×ˢ T)
  demand_super : SupermodularOn (fun q : ℝ × α × τ => μ q.1 q.2.1 q.2.2) (P ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : α × τ => k q.1 q.2) (X ×ˢ T)

/-- The hypotheses of Theorem 3.3.3 pass to subsets of the parameters. So they hold for each chain
of parameters if they hold for all parameters together. -/
theorem VariablePriceConditions.forChains {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ}
    {μ : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ}
    (h : VariablePriceConditions c μ k P X T) :
    ForChains T (VariablePriceConditions c μ k P X) := fun _ hT _ =>
  { price_ge := h.price_ge
    demand_mono := fun p hp => (h.demand_mono p hp).mono (Set.prod_mono_right hT)
    demand_super := h.demand_super.mono (Set.prod_mono_right (Set.prod_mono_right hT))
    other_sub := h.other_sub.mono (Set.prod_mono_right hT) }

/-- The function `(p - c) μ(p, w)` is supermodular for `p ≥ c` if `μ` is supermodular, and
increasing in `w`: the computation in the proof of Theorem 3.3.3 (Topkis, p. 115). Demand need not
be positive, and need not be monotone in the price. -/
theorem profit_margin_supermodular {L : Type*} [Lattice L] {c : ℝ} {ν : ℝ → L → ℝ} {P : Set ℝ}
    {W : Set L} (hW : IsSublattice W) (hc : ∀ p ∈ P, c ≤ p) (hm : ∀ p ∈ P, MonotoneOn (ν p) W)
    (hν : SupermodularOn (fun q : ℝ × L => ν q.1 q.2) (P ×ˢ W)) :
    SupermodularOn (fun q : ℝ × L => (q.1 - c) * ν q.1 q.2) (P ×ˢ W) := by
  rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨r, w⟩ ⟨hr, hw⟩
  simp only at hp hv hr hw
  have h1 := hν (x := (p, v)) ⟨hp, hv⟩ (y := (r, w)) ⟨hr, hw⟩
  have h2 := hc p hp
  have h3 := hc r hr
  have h4 := hW.supClosed hv hw
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1 ⊢
  rcases le_total p r with h | h
  · rw [sup_eq_right.2 h, inf_eq_left.2 h] at *
    have h5 := hm r hr hw h4 le_sup_right
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5)]
  · rw [sup_eq_left.2 h, inf_eq_right.2 h] at *
    have h5 := hm p hp hv h4 le_sup_left
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h5)]

/-- **Theorem 3.3.3(a)** (Topkis, p. 115): profit is supermodular in `(p, x, t)`. -/
theorem theorem_3_3_3_a {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : VariablePriceConditions c μ k P X T) :
    SupermodularOn (fun q : ℝ × α × τ => profitVariablePrice c μ k q.1 q.2.1 q.2.2)
      (P ×ˢ X ×ˢ T) := by
  have h1 := profit_margin_supermodular (ν := fun p (w : α × τ) => μ p w.1 w.2) (hX.prod hT)
    h.price_ge h.demand_mono h.demand_super
  have h2 : SubmodularOn (fun q : ℝ × α × τ => k q.2.1 q.2.2) (P ×ˢ X ×ˢ T) := fun q hq r hr =>
    h.other_sub hq.2 hr.2
  intro q hq r hr
  have h3 := h1.sub h2 hq hr
  simp only [profitVariablePrice]
  linarith

/-- **Theorem 3.3.3(b), first statement** (Topkis, p. 115): the maximal profit over `x` is
supermodular in `(p, t)`. -/
theorem theorem_3_3_3_b {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : VariablePriceConditions c μ k P X T) {V : ℝ × τ → ℝ}
    (hV : ∀ s ∈ P ×ˢ T, IsGreatest ((fun x => profitVariablePrice c μ k s.1 x s.2) '' X) (V s)) :
    SupermodularOn V (P ×ˢ T) :=
  firm_statics_max (F := fun x (s : ℝ × τ) => profitVariablePrice c μ k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_3_a hX hT h (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩
      (y := (r.2.1, r.1, r.2.2)) ⟨hr.2.1, hr.1, hr.2.2⟩)
    hX ((LinearOrder.isSublattice P).prod hT) hV

/-- **Theorem 3.3.3(b), second statement** (Topkis, p. 115): the maximal profit over `(p, x)` is
supermodular in `t`. -/
theorem theorem_3_3_3_b_price {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : VariablePriceConditions c μ k P X T) {V : τ → ℝ}
    (hV : ∀ t ∈ T,
      IsGreatest ((fun y : ℝ × α => profitVariablePrice c μ k y.1 y.2 t) '' (P ×ˢ X)) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (F := fun (y : ℝ × α) t => profitVariablePrice c μ k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_3_a hX hT h (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
      (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩)
    ((LinearOrder.isSublattice P).prod hX) hT hV

/-- **Theorem 3.3.3(c), first statement** (Topkis, p. 115): with the price as a parameter, the set
of optimal `x` is increasing in `(p, t, X)`. -/
theorem theorem_3_3_3_c {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (VariablePriceConditions c μ k P X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {p₁ p₂ : ℝ} {t₁ t₂ : τ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hp : p₁ ≤ p₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => profitVariablePrice c μ k p₁ x t₁) X₁)
      (argmaxOn (fun x => profitVariablePrice c μ k p₂ x t₂) X₂) :=
  firm_statics_argmax (X := X) (T := P ×ˢ {t₁, t₂})
    (F := fun x (s : ℝ × τ) => profitVariablePrice c μ k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_3_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
      (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩ (y := (r.2.1, r.1, r.2.2))
      ⟨hr.2.1, hr.1, hr.2.2⟩)
    h₁ h₂ h12 (t₁ := (p₁, t₁)) (t₂ := (p₂, t₂)) ⟨hp₁, .inl rfl⟩ ⟨hp₂, .inr rfl⟩ ⟨hp, ht⟩

/-- **Theorem 3.3.3(c), second statement** (Topkis, p. 115): with the price as a decision variable,
the set of optimal `(p, x)` is increasing in `(t, P, X)`. -/
theorem theorem_3_3_3_c_price {α τ : Type*} [Lattice α] [Lattice τ] {c : ℝ} {μ : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (VariablePriceConditions c μ k P X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun y : ℝ × α => profitVariablePrice c μ k y.1 y.2 t₁) (P₁ ×ˢ X₁))
      (argmaxOn (fun y : ℝ × α => profitVariablePrice c μ k y.1 y.2 t₂) (P₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ X) (T := {t₁, t₂})
    (F := fun (y : ℝ × α) t => profitVariablePrice c μ k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_3_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
      (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩ (y := (r.1.1, r.1.2, r.2))
      ⟨hr.1.1, hr.1.2, hr.2⟩)
    (Set.prod_mono hP₁ h₁) (Set.prod_mono hP₂ h₂) (firm_inducedLE_prod hP h12) (.inl rfl)
    (.inr rfl) ht

/-- **An instance of Theorem 3.3.3**: unit cost `1`, prices in `[1, 3]`, `x` and `t` in `[0, 1]`,
demand `5 - p + p x + t`, other costs `x² - x t`. Demand decreases in the price for `x < 1`. -/
theorem variablePrice_instance :
    VariablePriceConditions 1 (fun p x t : ℝ => 5 - p + p * x + t) (fun x t => x ^ 2 - x * t)
      (Set.Icc 1 3) (Set.Icc 0 1) (Set.Icc 0 1) where
  price_ge p hp := hp.1
  demand_mono p hp := by
    rintro ⟨x, s⟩ - ⟨y, t⟩ - ⟨h9, h10⟩
    simp only at *
    nlinarith [mul_nonneg (zero_le_one.trans hp.1) (sub_nonneg.2 h9)]
  demand_super := by
    rintro ⟨p, x, s⟩ - ⟨r, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h0 := max_add_min s t
    rcases le_total p r with h | h <;> rcases le_total x y with h' | h' <;>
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

/-! ### Theorem 3.3.4 -/

variable {α τ : Type*} [Lattice α] [Lattice τ] (μ : ℝ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
  (Z P : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.4** (Topkis, p. 117), other than that `X` and `T` are
sublattices. The levels of production are in `Z`, which contains the demands; the production cost
is submodular in `(-z, x, t)`, so its first variable below is `u = -z`. -/
structure PriceDemandConditions : Prop where
  demand_mem : ∀ p ∈ P, μ p ∈ Z
  demand_anti : AntitoneOn μ P
  cost_sub : SubmodularOn (fun q : ℝ × α × τ => c (-q.1) q.2.1 q.2.2)
    ((Neg.neg ⁻¹' Z) ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : α × τ => k q.1 q.2) (X ×ˢ T)

/-- The hypotheses of Theorem 3.3.4 for all parameters together give those for each chain. -/
theorem PriceDemandConditions.forChains {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : PriceDemandConditions μ c k Z P X T) :
    ForChains T (PriceDemandConditions μ c k Z P X) := fun _ hT _ =>
  { demand_mem := h.demand_mem
    demand_anti := h.demand_anti
    cost_sub := h.cost_sub.mono (Set.prod_mono_right (Set.prod_mono_right hT))
    other_sub := h.other_sub.mono (Set.prod_mono_right hT) }

/-- **Theorem 3.3.4(a)** (Topkis, p. 117): profit is supermodular in `(p, x, t)`. The set `P` may be
any set of prices. -/
theorem theorem_3_3_4_a {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ} {c : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : PriceDemandConditions μ c k Z P X T) :
    SupermodularOn (fun q : ℝ × α × τ => profitPriceDemand μ c k q.1 q.2.1 q.2.2)
      (P ×ˢ X ×ˢ T) := by
  rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨r, w⟩ ⟨hr, hw⟩
  simp only at hp hv hr hw
  have h1 := submodularOn_iff.1 h.other_sub hv hw
  have h2 := submodularOn_iff.1 h.cost_sub (x := (-μ p, v))
    ⟨by simpa using h.demand_mem p hp, hv⟩ (y := (-μ r, w)) ⟨by simpa using h.demand_mem r hr, hw⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, neg_neg] at h2
  simp only [profitPriceDemand, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total p r with h3 | h3
  · have h4 := neg_le_neg (h.demand_anti hp hr h3)
    rw [sup_eq_right.2 h4, inf_eq_left.2 h4, neg_neg, neg_neg] at h2
    rw [sup_eq_right.2 h3, inf_eq_left.2 h3]
    linarith
  · have h4 := neg_le_neg (h.demand_anti hr hp h3)
    rw [sup_eq_left.2 h4, inf_eq_right.2 h4, neg_neg, neg_neg] at h2
    rw [sup_eq_left.2 h3, inf_eq_right.2 h3]
    linarith

/-- **Theorem 3.3.4(b), first statement** (Topkis, p. 117): the maximal profit over `x` is
supermodular in `(p, t)`. -/
theorem theorem_3_3_4_b {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ} {c : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (hT : IsSublattice T) (h : PriceDemandConditions μ c k Z P X T) {V : ℝ × τ → ℝ}
    (hV : ∀ s ∈ P ×ˢ T, IsGreatest ((fun x => profitPriceDemand μ c k s.1 x s.2) '' X) (V s)) :
    SupermodularOn V (P ×ˢ T) :=
  firm_statics_max (F := fun x (s : ℝ × τ) => profitPriceDemand μ c k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_4_a h (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩
      (y := (r.2.1, r.1, r.2.2)) ⟨hr.2.1, hr.1, hr.2.2⟩)
    hX ((LinearOrder.isSublattice P).prod hT) hV

/-- **Theorem 3.3.4(b), second statement** (Topkis, p. 117): the maximal profit over `(p, x)` is
supermodular in `t`. -/
theorem theorem_3_3_4_b_price {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : PriceDemandConditions μ c k Z P X T)
    {V : τ → ℝ} (hV : ∀ t ∈ T,
      IsGreatest ((fun y : ℝ × α => profitPriceDemand μ c k y.1 y.2 t) '' (P ×ˢ X)) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (F := fun (y : ℝ × α) t => profitPriceDemand μ c k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_4_a h (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
      (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩)
    ((LinearOrder.isSublattice P).prod hX) hT hV

/-- **Theorem 3.3.4(c), first statement** (Topkis, p. 117): with the price as a parameter, the set
of optimal `x` is increasing in `(p, t, X)`. -/
theorem theorem_3_3_4_c {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ} {c : ℝ → α → τ → ℝ}
    {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : ForChains T (PriceDemandConditions μ c k Z P X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {p₁ p₂ : ℝ} {t₁ t₂ : τ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hp : p₁ ≤ p₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => profitPriceDemand μ c k p₁ x t₁) X₁)
      (argmaxOn (fun x => profitPriceDemand μ c k p₂ x t₂) X₂) :=
  firm_statics_argmax (X := X) (T := P ×ˢ {t₁, t₂})
    (F := fun x (s : ℝ × τ) => profitPriceDemand μ c k s.1 x s.2)
    (fun q hq r hr => theorem_3_3_4_a (h.pair ht₁ ht₂ ht)
      (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩ (y := (r.2.1, r.1, r.2.2))
      ⟨hr.2.1, hr.1, hr.2.2⟩)
    h₁ h₂ h12 (t₁ := (p₁, t₁)) (t₂ := (p₂, t₂)) ⟨hp₁, .inl rfl⟩ ⟨hp₂, .inr rfl⟩ ⟨hp, ht⟩

/-- **Theorem 3.3.4(c), second statement** (Topkis, p. 117): with the price as a decision variable,
the set of optimal `(p, x)` is increasing in `(t, P, X)`. -/
theorem theorem_3_3_4_c_price {α τ : Type*} [Lattice α] [Lattice τ] {μ : ℝ → ℝ}
    {c : ℝ → α → τ → ℝ} {k : α → τ → ℝ} {Z P : Set ℝ} {X : Set α} {T : Set τ}
    (h : ForChains T (PriceDemandConditions μ c k Z P X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun y : ℝ × α => profitPriceDemand μ c k y.1 y.2 t₁) (P₁ ×ˢ X₁))
      (argmaxOn (fun y : ℝ × α => profitPriceDemand μ c k y.1 y.2 t₂) (P₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ X) (T := {t₁, t₂})
    (F := fun (y : ℝ × α) t => profitPriceDemand μ c k y.1 y.2 t)
    (fun q hq r hr => theorem_3_3_4_a (h.pair ht₁ ht₂ ht)
      (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩ (y := (r.1.1, r.1.2, r.2))
      ⟨hr.1.1, hr.1.2, hr.2⟩)
    (Set.prod_mono hP₁ h₁) (Set.prod_mono hP₂ h₂) (firm_inducedLE_prod hP h12) (.inl rfl)
    (.inr rfl) ht

/-- **The linear case of Theorem 3.3.4** (Topkis, p. 117): for a production cost `c(x,t) z` with
`z ≥ 0`, the hypothesis on the production cost holds if and only if the unit cost is increasing and
submodular in `(x, t)`. -/
theorem claim_3_3_linear_cost_price_demand {α τ : Type*} [Lattice α] [Lattice τ] {c : α → τ → ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T) :
    SubmodularOn (fun q : ℝ × α × τ => c q.2.1 q.2.2 * -q.1)
        ((Neg.neg ⁻¹' Set.Ici 0) ×ˢ X ×ˢ T) ↔
      MonotoneOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) ∧
        SubmodularOn (fun q : α × τ => c q.1 q.2) (X ×ˢ T) := by
  have h : (Neg.neg ⁻¹' Set.Ici 0 : Set ℝ) = Set.Iic 0 := by
    ext z
    simp
  rw [h]
  exact cost_linear_submodular_neg_iff (hX.prod hT) (c := fun q : α × τ => c q.1 q.2)

/-- **An instance of Theorem 3.3.4**: demand `5 - p` for prices in `[0, 4]`, the strictly convex
production cost `z² + (x + t) z - x t` for `z ≥ 0`, other costs `x² - x t`, `x` and `t` in
`[0, 1]`. -/
theorem priceDemand_instance :
    PriceDemandConditions (fun p => 5 - p) (fun z x t : ℝ => z ^ 2 + (x + t) * z - x * t)
      (fun x t => x ^ 2 - x * t) (Set.Ici 0) (Set.Icc 0 4) (Set.Icc 0 1) (Set.Icc 0 1) where
  demand_mem p hp := by
    simp only [Set.mem_Ici]
    linarith [hp.2]
  demand_anti p _ r _ h := by
    simp only
    linarith
  cost_sub := by
    rw [submodularOn_iff]
    rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
      rcases le_total s t with h'' | h'' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
        sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'),
        mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h''),
        mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨x, s⟩ - ⟨y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-! ### Theorem 3.3.5 -/

variable {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ] (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ)
  (k : β → α → τ → ℝ) (Z P : Set ℝ) (Y : Set β) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.5** (Topkis, p. 119), other than that `X` and `T` are
sublattices. The set `Y` is a chain, in `ℝʳ` in the book. The levels of production are in the convex
set `Z`, which contains the demands. -/
structure ExtraVariableConditions : Prop where
  chain : IsChain (· ≤ ·) Y
  convex_levels : Convex ℝ Z
  demand_mem : ∀ p ∈ P, ∀ y ∈ Y, μ p y ∈ Z
  demand_anti : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P
  demand_mono : ∀ p ∈ P, MonotoneOn (μ p) Y
  demand_super : SupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y)
  margin_mono : ∀ p ∈ P, ∀ y ∈ Y, MonotoneOn (fun z => p * z - c z y) Z
  cost_convex : ∀ y ∈ Y, ConvexOn ℝ Z fun z => c z y
  cost_super : SupermodularOn (fun q : ℝ × β => c q.1 q.2) (Z ×ˢ Y)
  other_sub : SubmodularOn (fun q : β × α × τ => k q.1 q.2.1 q.2.2) (Y ×ˢ X ×ˢ T)

/-- The hypotheses of Theorem 3.3.5 for all parameters together give those for each chain. -/
theorem ExtraVariableConditions.forChains {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ExtraVariableConditions μ c k Z P Y X T) :
    ForChains T (ExtraVariableConditions μ c k Z P Y X) := fun _ hT _ =>
  { h with
    other_sub := h.other_sub.mono (Set.prod_mono_right (Set.prod_mono_right hT)) }

/-- For a convex function the increment over `[a, b]` is at most that over an interval of the same
length further to the right. -/
theorem profit_convex_increment {Z : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ Z f) {a b d : ℝ}
    (ha : a ∈ Z) (hd : d ∈ Z) (h1 : a ≤ b) (h2 : b ≤ d) :
    f b + f (a + d - b) ≤ f a + f d := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have hda : 0 < d - a := by linarith
  have hx : 0 ≤ (d - b) / (d - a) := div_nonneg (by linarith) hda.le
  have hy : 0 ≤ (b - a) / (d - a) := div_nonneg (by linarith) hda.le
  have h3 := hf.2 ha hd hx hy (by field_simp; ring)
  have h4 := hf.2 ha hd hy hx (by field_simp; ring)
  simp only [smul_eq_mul] at h3 h4
  have h5 : (d - b) / (d - a) * a + (b - a) / (d - a) * d = b := by field_simp; ring
  have h6 : (b - a) / (d - a) * a + (d - b) / (d - a) * d = a + d - b := by field_simp; ring
  rw [h5] at h3
  rw [h6] at h4
  have h7 : (d - b) / (d - a) + (b - a) / (d - a) = 1 := by field_simp; ring
  have h8 : ((d - b) / (d - a) + (b - a) / (d - a)) * (f a + f d) = f a + f d := by
    rw [h7, one_mul]
  linarith

/-- The inequality in the proof of **Theorem 3.3.5(a)** (Topkis, pp. 119-120): for `r ≤ p` and
`v ≤ w`, the operating profits satisfy the supermodular inequality. -/
theorem profit_extra_inequality {β : Type*} [Lattice β] {μ : ℝ → β → ℝ} {c : ℝ → β → ℝ}
    {Z P : Set ℝ} {Y : Set β} (hZ : Convex ℝ Z) (hμZ : ∀ p ∈ P, ∀ y ∈ Y, μ p y ∈ Z)
    (ha : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P) (hm : ∀ p ∈ P, MonotoneOn (μ p) Y)
    (hs : SupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y))
    (hpz : ∀ p ∈ P, ∀ y ∈ Y, MonotoneOn (fun z => p * z - c z y) Z)
    (hc : ∀ y ∈ Y, ConvexOn ℝ Z fun z => c z y)
    (hcs : SupermodularOn (fun q : ℝ × β => c q.1 q.2) (Z ×ˢ Y)) {p r : ℝ} {v w : β} (hp : p ∈ P)
    (hr : r ∈ P) (hv : v ∈ Y) (hw : w ∈ Y) (hrp : r ≤ p) (hvw : v ≤ w) :
    (p * μ p v - c (μ p v) v) + (r * μ r w - c (μ r w) w) ≤
      (p * μ p w - c (μ p w) w) + (r * μ r v - c (μ r v) v) := by
  have h1 := hs (x := (p, v)) ⟨hp, hv⟩ (y := (r, w)) ⟨hr, hw⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 hrp, sup_eq_right.2 hvw,
    inf_eq_right.2 hrp, inf_eq_left.2 hvw] at h1
  have h2 := ha v hv hr hp hrp
  have h3 := hm r hr hv hw hvw
  simp only at h2
  have hpv := hμZ p hp v hv
  have hpw := hμZ p hp w hw
  have hrv := hμZ r hr v hv
  have hrw := hμZ r hr w hw
  have hz : μ p v + μ r w - μ r v ∈ Z :=
    hZ.ordConnected.out hpv hrw ⟨by linarith, by linarith⟩
  have h4 := hpz p hp w hw hz hpw (by linarith)
  have h5 := profit_convex_increment (hc w hw) hpv hrw h2 h3
  have h6 := hcs (x := (μ p v, w)) ⟨hpv, hw⟩ (y := (μ r v, v)) ⟨hrv, hv⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h2, inf_eq_left.2 h2,
    sup_eq_left.2 hvw, inf_eq_right.2 hvw] at h6
  simp only at h4 h5
  nlinarith [mul_nonneg (sub_nonneg.2 hrp) (sub_nonneg.2 h3)]

/-- **Theorem 3.3.5(a)** (Topkis, p. 119): profit is supermodular in `(p, y, x, t)`. -/
theorem theorem_3_3_5_a {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ] {μ c : ℝ → β → ℝ}
    {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ExtraVariableConditions μ c k Z P Y X T) :
    SupermodularOn (fun q : ℝ × β × α × τ => profitExtraVariable μ c k q.1 q.2.1 q.2.2.1 q.2.2.2)
      (P ×ˢ Y ×ˢ X ×ˢ T) := by
  rintro ⟨p, v, a⟩ ⟨hp, hv, ha⟩ ⟨r, w, b⟩ ⟨hr, hw, hb⟩
  simp only at hp hv ha hr hw hb
  have h1 := submodularOn_iff.1 h.other_sub (x := (v, a)) ⟨hv, ha⟩ (y := (w, b)) ⟨hw, hb⟩
  have key := @profit_extra_inequality β _ μ c Z P Y h.convex_levels h.demand_mem h.demand_anti
    h.demand_mono h.demand_super h.margin_mono h.cost_convex h.cost_super
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk] at h1
  simp only [profitExtraVariable, Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total p r with h2 | h2 <;> rcases h.chain.total hv hw with h3 | h3
  · rw [sup_eq_right.2 h2, inf_eq_left.2 h2]
    rw [sup_eq_right.2 h3, inf_eq_left.2 h3] at h1 ⊢
    linarith
  · have h4 := key hr hp hw hv h2 h3
    rw [sup_eq_right.2 h2, inf_eq_left.2 h2]
    rw [sup_eq_left.2 h3, inf_eq_right.2 h3] at h1 ⊢
    linarith
  · have h4 := key hp hr hv hw h2 h3
    rw [sup_eq_left.2 h2, inf_eq_right.2 h2]
    rw [sup_eq_right.2 h3, inf_eq_left.2 h3] at h1 ⊢
    linarith
  · rw [sup_eq_left.2 h2, inf_eq_right.2 h2]
    rw [sup_eq_left.2 h3, inf_eq_right.2 h3] at h1 ⊢
    linarith

/-- A chain is a sublattice. -/
theorem firm_chain_isSublattice {β : Type*} [Lattice β] {Y : Set β} (h : IsChain (· ≤ ·) Y) :
    IsSublattice Y := by
  constructor
  · intro s hs t ht
    rcases h.total hs ht with h | h
    · rwa [sup_eq_right.2 h]
    · rwa [sup_eq_left.2 h]
  · intro s hs t ht
    rcases h.total hs ht with h | h
    · rwa [inf_eq_left.2 h]
    · rwa [inf_eq_right.2 h]

/-- **Theorem 3.3.5(b), first statement** (Topkis, p. 119): the maximal profit over `(y, x)` is
supermodular in `(p, t)`. -/
theorem theorem_3_3_5_b_parameter_price {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : ExtraVariableConditions μ c k Z P Y X T)
    {V : ℝ × τ → ℝ} (hV : ∀ s ∈ P ×ˢ T, IsGreatest
      ((fun d : β × α => profitExtraVariable μ c k s.1 d.1 d.2 s.2) '' (Y ×ˢ X)) (V s)) :
    SupermodularOn V (P ×ˢ T) :=
  firm_statics_max (F := fun (d : β × α) (s : ℝ × τ) =>
      profitExtraVariable μ c k s.1 d.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a h (x := (q.2.1, q.1.1, q.1.2, q.2.2))
      ⟨hq.2.1, hq.1.1, hq.1.2, hq.2.2⟩ (y := (r.2.1, r.1.1, r.1.2, r.2.2))
      ⟨hr.2.1, hr.1.1, hr.1.2, hr.2.2⟩)
    ((firm_chain_isSublattice h.chain).prod hX) ((LinearOrder.isSublattice P).prod hT) hV

/-- **Theorem 3.3.5(b), second statement** (Topkis, p. 119): the maximal profit over `(p, x)` is
supermodular in `(y, t)`. -/
theorem theorem_3_3_5_b_parameter_extra {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : ExtraVariableConditions μ c k Z P Y X T)
    {V : β × τ → ℝ} (hV : ∀ s ∈ Y ×ˢ T, IsGreatest
      ((fun d : ℝ × α => profitExtraVariable μ c k d.1 s.1 d.2 s.2) '' (P ×ˢ X)) (V s)) :
    SupermodularOn V (Y ×ˢ T) :=
  firm_statics_max (F := fun (d : ℝ × α) (s : β × τ) =>
      profitExtraVariable μ c k d.1 s.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a h (x := (q.1.1, q.2.1, q.1.2, q.2.2))
      ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩ (y := (r.1.1, r.2.1, r.1.2, r.2.2))
      ⟨hr.1.1, hr.2.1, hr.1.2, hr.2.2⟩)
    ((LinearOrder.isSublattice P).prod hX) ((firm_chain_isSublattice h.chain).prod hT) hV

/-- **Theorem 3.3.5(b), third statement** (Topkis, p. 119): the maximal profit over `(p, y, x)` is
supermodular in `t`. -/
theorem theorem_3_3_5_b {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (hX : IsSublattice X) (hT : IsSublattice T) (h : ExtraVariableConditions μ c k Z P Y X T)
    {V : τ → ℝ} (hV : ∀ t ∈ T, IsGreatest ((fun d : ℝ × β × α =>
      profitExtraVariable μ c k d.1 d.2.1 d.2.2 t) '' (P ×ˢ Y ×ˢ X)) (V t)) :
    SupermodularOn V T :=
  firm_statics_max (F := fun (d : ℝ × β × α) t => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t)
    (fun q hq r hr => theorem_3_3_5_a h (x := (q.1.1, q.1.2.1, q.1.2.2, q.2))
      ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩ (y := (r.1.1, r.1.2.1, r.1.2.2, r.2))
      ⟨hr.1.1, hr.1.2.1, hr.1.2.2, hr.2⟩)
    ((LinearOrder.isSublattice P).prod ((firm_chain_isSublattice h.chain).prod hX)) hT hV

/-- **Theorem 3.3.5(c), first statement** (Topkis, p. 119): the set of optimal `(y, x)` is
increasing in `(p, t, Y, X)`. -/
theorem theorem_3_3_5_c_parameter_price {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ForChains T (ExtraVariableConditions μ c k Z P Y X)) {Y₁ Y₂ : Set β} (hY₁ : Y₁ ⊆ Y)
    (hY₂ : Y₂ ⊆ Y) (hY : InducedLE Y₁ Y₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {p₁ p₂ : ℝ} {t₁ t₂ : τ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (hp : p₁ ≤ p₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : β × α => profitExtraVariable μ c k p₁ d.1 d.2 t₁) (Y₁ ×ˢ X₁))
      (argmaxOn (fun d : β × α => profitExtraVariable μ c k p₂ d.1 d.2 t₂) (Y₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := Y ×ˢ X) (T := P ×ˢ {t₁, t₂})
    (F := fun (d : β × α) (s : ℝ × τ) => profitExtraVariable μ c k s.1 d.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a (h.pair ht₁ ht₂ ht) (x := (q.2.1, q.1.1, q.1.2, q.2.2))
      ⟨hq.2.1, hq.1.1, hq.1.2, hq.2.2⟩ (y := (r.2.1, r.1.1, r.1.2, r.2.2))
      ⟨hr.2.1, hr.1.1, hr.1.2, hr.2.2⟩)
    (Set.prod_mono hY₁ h₁) (Set.prod_mono hY₂ h₂) (firm_inducedLE_prod hY h12)
    (t₁ := (p₁, t₁)) (t₂ := (p₂, t₂)) ⟨hp₁, .inl rfl⟩ ⟨hp₂, .inr rfl⟩ ⟨hp, ht⟩

/-- **Theorem 3.3.5(c), second statement** (Topkis, p. 119): the set of optimal `(p, x)` is
increasing in `(y, t, P, X)`. -/
theorem theorem_3_3_5_c_parameter_extra {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ForChains T (ExtraVariableConditions μ c k Z P Y X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {y₁ y₂ : β} {t₁ t₂ : τ} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (hy : y₁ ≤ y₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : ℝ × α => profitExtraVariable μ c k d.1 y₁ d.2 t₁) (P₁ ×ˢ X₁))
      (argmaxOn (fun d : ℝ × α => profitExtraVariable μ c k d.1 y₂ d.2 t₂) (P₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ X) (T := Y ×ˢ {t₁, t₂})
    (F := fun (d : ℝ × α) (s : β × τ) => profitExtraVariable μ c k d.1 s.1 d.2 s.2)
    (fun q hq r hr => theorem_3_3_5_a (h.pair ht₁ ht₂ ht) (x := (q.1.1, q.2.1, q.1.2, q.2.2))
      ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩ (y := (r.1.1, r.2.1, r.1.2, r.2.2))
      ⟨hr.1.1, hr.2.1, hr.1.2, hr.2.2⟩)
    (Set.prod_mono hP₁ h₁) (Set.prod_mono hP₂ h₂) (firm_inducedLE_prod hP h12)
    (t₁ := (y₁, t₁)) (t₂ := (y₂, t₂)) ⟨hy₁, .inl rfl⟩ ⟨hy₂, .inr rfl⟩ ⟨hy, ht⟩

/-- **Theorem 3.3.5(c), third statement** (Topkis, p. 119): the set of optimal `(p, y, x)` is
increasing in `(t, P, Y, X)`. -/
theorem theorem_3_3_5_c {β α τ : Type*} [Lattice β] [Lattice α] [Lattice τ]
    {μ c : ℝ → β → ℝ} {k : β → α → τ → ℝ} {Z P : Set ℝ} {Y : Set β} {X : Set α} {T : Set τ}
    (h : ForChains T (ExtraVariableConditions μ c k Z P Y X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {Y₁ Y₂ : Set β} (hY₁ : Y₁ ⊆ Y) (hY₂ : Y₂ ⊆ Y)
    (hY : InducedLE Y₁ Y₂) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂)
    {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : ℝ × β × α => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t₁)
        (P₁ ×ˢ Y₁ ×ˢ X₁))
      (argmaxOn (fun d : ℝ × β × α => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t₂)
        (P₂ ×ˢ Y₂ ×ˢ X₂)) :=
  firm_statics_argmax (X := P ×ˢ Y ×ˢ X) (T := {t₁, t₂})
    (F := fun (d : ℝ × β × α) t => profitExtraVariable μ c k d.1 d.2.1 d.2.2 t)
    (fun q hq r hr => theorem_3_3_5_a (h.pair ht₁ ht₂ ht) (x := (q.1.1, q.1.2.1, q.1.2.2, q.2))
      ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩ (y := (r.1.1, r.1.2.1, r.1.2.2, r.2))
      ⟨hr.1.1, hr.1.2.1, hr.1.2.2, hr.2⟩)
    (Set.prod_mono hP₁ (Set.prod_mono hY₁ h₁)) (Set.prod_mono hP₂ (Set.prod_mono hY₂ h₂))
    (firm_inducedLE_prod hP (firm_inducedLE_prod hY h12)) (.inl rfl) (.inr rfl) ht

/-- **The linear case of Theorem 3.3.5** (Topkis, p. 120): for a production cost `c(y) z` with
`z ≥ 0` and `y` in a chain, the hypotheses on the production cost hold if and only if each price is
at least each unit cost and the unit cost is increasing in `y`. -/
theorem claim_3_3_linear_cost_extra {β : Type*} [Lattice β] {c : β → ℝ} {P : Set ℝ} {Y : Set β}
    (hY : IsChain (· ≤ ·) Y) :
    ((∀ p ∈ P, ∀ y ∈ Y, MonotoneOn (fun z => p * z - c y * z) (Set.Ici 0)) ∧
      (∀ y ∈ Y, ConvexOn ℝ (Set.Ici 0) fun z => c y * z) ∧
      SupermodularOn (fun q : ℝ × β => c q.2 * q.1) (Set.Ici 0 ×ˢ Y)) ↔
    (∀ p ∈ P, ∀ y ∈ Y, c y ≤ p) ∧ MonotoneOn c Y := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨fun p hp y hy => cost_linear_margin_iff.1 (h1 p hp y hy),
      (cost_linear_supermodular_iff hY).1 h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp y hy => cost_linear_margin_iff.2 (h1 p hp y hy),
      fun y _ => (cost_linear_concave_convex _ (convex_Ici 0)).2,
      (cost_linear_supermodular_iff hY).2 h2⟩

/-- **An instance of Theorem 3.3.5**: prices in `[3, 4]`, `y`, `x` and `t` in `[0, 1]`, demand
`5 - p + y` in `[1, 3]`, the strictly convex production cost `z² / 4 + y z` with marginal cost at
most `5/2`, other costs `y² + x² - y t - x t`. -/
theorem extraVariable_instance :
    ExtraVariableConditions (fun p y : ℝ => 5 - p + y) (fun z y => z ^ 2 / 4 + y * z)
      (fun y x t : ℝ => y ^ 2 + x ^ 2 - y * t - x * t) (Set.Icc 1 3) (Set.Icc 3 4) (Set.Icc 0 1)
      (Set.Icc 0 1) (Set.Icc 0 1) where
  chain := fun _ _ _ _ _ => le_total _ _
  convex_levels := convex_Icc 1 3
  demand_mem p hp y hy := by
    constructor <;> linarith [hp.1, hp.2, hy.1, hy.2]
  demand_anti y _ p _ r _ h := by
    simp only
    linarith
  demand_mono p _ v _ w _ h := by
    simp only
    linarith
  demand_super := by
    rintro ⟨p, v⟩ - ⟨r, w⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    linarith [max_add_min p r, max_add_min v w]
  margin_mono p hp y hy v hv w hw h := by
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hp.1),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hy.2),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hv.2),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hw.2)]
  cost_convex y _ := by
    refine ⟨convex_Icc 1 3, fun v _ w _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v - w))]
  cost_super := by
    rintro ⟨u, v⟩ - ⟨z, w⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total u z with h | h <;> rcases le_total v w with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨v, x, s⟩ - ⟨w, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total v w with h | h <;> rcases le_total x y with h' | h' <;>
      rcases le_total s t with h'' | h'' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
        sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h''),
        mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]

end Topkis.MatchingFirm
