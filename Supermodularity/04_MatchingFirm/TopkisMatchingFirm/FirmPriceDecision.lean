/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmConstantPrice
import TopkisMatchingFirm.ProfitPriceChoice

/-!
# The firm that chooses its price, with a variable unit cost

Topkis, *Supermodularity and Complementarity*, Example 3.3.3 and Theorem 3.3.2, pp. 109-112. The
price `p` is a decision variable, the production cost is `c z`, and the unit cost `c` is a decision
variable or a variable parameter.

The statements use the variables `-p` and `-c`, as the book does: sets `-P` and `-C` are Mathlib's
pointwise negatives, and a function of `-p` is written as a function of `u` evaluated at `-u`.

* `PriceDecisionConditions`: the hypotheses, with the assumption of Example 3.3.3 that for each
  unit cost some price is above it.
* `theorem_3_3_2_a` to `theorem_3_3_2_e`. Part (e) is obtained from
  `theorem_3_3_2_e_increasing_sets`, which is stronger than the book's statement: the sets of joint
  optima `(-p, x)` themselves are increasing, so no compactness is needed for the monotonicity.
* `priceDecision_instance`: an example in which the hypotheses hold.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

variable {α τ : Type*} [Lattice α] [Lattice τ] (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ)
  (P C : Set ℝ) (X : Set α) (T : Set τ) in
/-- The hypotheses of **Theorem 3.3.2** (Topkis, p. 109), other than that `X` and `T` are
sublattices: for each unit cost some price is above it (Example 3.3.3), demand is increasing in
`(x, t)`, positive and log-supermodular in `(-p, x, t)`, and the other costs are submodular in
`(-c, x, t)`. -/
structure PriceDecisionConditions : Prop where
  exists_price : ∀ c ∈ C, ∃ p ∈ P, c < p
  demand_mono : ∀ p ∈ P, MonotoneOn (fun q : α × τ => μ p q.1 q.2) (X ×ˢ T)
  demand_log : LogSupermodularOn (fun q : ℝ × α × τ => μ (-q.1) q.2.1 q.2.2) ((-P) ×ˢ X ×ˢ T)
  other_sub : SubmodularOn (fun q : ℝ × α × τ => k (-q.1) q.2.1 q.2.2) ((-C) ×ˢ X ×ˢ T)

/-- The hypotheses of Theorem 3.3.2 pass to subsets of the decisions other than the price, and of
the parameters. -/
theorem PriceDecisionConditions.mono {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C C' : Set ℝ} {X X' : Set α} {T T' : Set τ} (h : PriceDecisionConditions μ k P C X T)
    (hC : C' ⊆ C) (hX : X' ⊆ X) (hT : T' ⊆ T) : PriceDecisionConditions μ k P C' X' T' where
  exists_price c hc := h.exists_price c (hC hc)
  demand_mono p hp := (h.demand_mono p hp).mono (Set.prod_mono hX hT)
  demand_log := ⟨fun q hq => h.demand_log.1 q ⟨hq.1, hX hq.2.1, hT hq.2.2⟩,
    h.demand_log.2.mono (Set.prod_mono_right (Set.prod_mono hX hT))⟩
  other_sub := h.other_sub.mono (Set.prod_mono (Set.neg_subset_neg.2 hC) (Set.prod_mono hX hT))

/-- Profit (3.3.4) in the variables `u = -p` and `d = -c`. -/
theorem priceDecision_profit_eq {α τ : Type*} (μ k : ℝ → α → τ → ℝ) (u d : ℝ) (x : α) (t : τ) :
    profitVariableCost μ k (-u) (-d) x t =
      priceMargin (fun u (w : α × τ) => μ (-u) w.1 w.2) u d (x, t) - k (-d) x t := by
  simp only [profitVariableCost, priceMargin]
  ring

/-- The maximal profit over the price, in the variables of `priceMargin`. -/
theorem priceDecision_isGreatest {α τ : Type*} {μ k : ℝ → α → τ → ℝ} {P : Set ℝ} {d m : ℝ} {x : α}
    {t : τ} (h : IsGreatest ((fun p => profitVariableCost μ k p (-d) x t) '' P) m) :
    IsGreatest ((fun u => priceMargin (fun u (w : α × τ) => μ (-u) w.1 w.2) u d (x, t)) '' (-P))
      (m + k (-d) x t) := by
  obtain ⟨⟨p, hp, he⟩, h2⟩ := h
  refine ⟨⟨-p, by simpa using hp, ?_⟩, ?_⟩
  · have := priceDecision_profit_eq μ k (-p) d x t
    rw [neg_neg] at this
    simp only at he ⊢
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    have h3 := h2 ⟨-u, hu, rfl⟩
    simp only at h3 ⊢
    rw [priceDecision_profit_eq] at h3
    linarith

/-- **Theorem 3.3.2(a)** (Topkis, p. 109): the maximal profit over the price is supermodular in
`(-c, x, t)`. -/
theorem theorem_3_3_2_a {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T) {V : ℝ → α → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      IsGreatest ((fun p => profitVariableCost μ k p c x t) '' P) (V c x t)) :
    SupermodularOn (fun q : ℝ × α × τ => V (-q.1) q.2.1 q.2.2) ((-C) ×ˢ X ×ˢ T) := by
  have h1 := (priceMargin_max_supermodular (U := -P) (D := -C) (hX.prod hT) h.demand_log
    (fun u hu => h.demand_mono (-u) hu)
    (fun d hd => by
      obtain ⟨p, hp, hc⟩ := h.exists_price (-d) hd
      exact ⟨-p, by simpa using hp, by linarith⟩)
    (W := fun d w => V (-d) w.1 w.2 + k (-d) w.1 w.2)
    fun d hd w hw => priceDecision_isGreatest (hV (-d) hd _ hw.1 _ hw.2)).2.2
  intro q hq r hr
  have h2 := h1.sub h.other_sub hq hr
  simpa using h2

/-- **Theorem 3.3.2(b)** (Topkis, p. 109): the set of optimal values of `-p` is increasing in
`(-c, x, t, -P)`. For the two sets of prices the assumption of Example 3.3.3 is needed, that some
price is above the unit cost; `claim_3_3_price_above_cost_needed` shows this. -/
theorem theorem_3_3_2_b {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE (-P₁) (-P₂)) {c₁ c₂ : ℝ} {x₁ x₂ : α} {t₁ t₂ : τ}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hc : -c₁ ≤ -c₂) (hx : x₁ ≤ x₂)
    (ht : t₁ ≤ t₂) (hm₁ : ∃ p ∈ P₁, c₁ < p) (hm₂ : ∃ p ∈ P₂, c₂ < p) :
    InducedLE (argmaxOn (fun u => profitVariableCost μ k (-u) c₁ x₁ t₁) (-P₁))
      (argmaxOn (fun u => profitVariableCost μ k (-u) c₂ x₂ t₂) (-P₂)) := by
  have h1 := h.pair ht₁ ht₂ ht
  have h2 := priceMargin_argmax_inducedLE (ν := fun u (w : α × τ) => μ (-u) w.1 w.2)
    (hX.prod (firm_pair_isSublattice ht)) h1.demand_log
    (Set.neg_subset_neg.2 hP₁) (Set.neg_subset_neg.2 hP₂) hP (w₁ := (x₁, t₁)) (w₂ := (x₂, t₂))
    ⟨hx₁, .inl rfl⟩ ⟨hx₂, .inr rfl⟩ hc ⟨hx, ht⟩
    (by obtain ⟨p, hp, hcp⟩ := hm₁; exact ⟨-p, by simpa using hp, by linarith⟩)
    (by obtain ⟨p, hp, hcp⟩ := hm₂; exact ⟨-p, by simpa using hp, by linarith⟩)
  have h3 : ∀ (S : Set ℝ) (c : ℝ) (x : α) (t : τ),
      argmaxOn (fun u => profitVariableCost μ k (-u) c x t) S =
        argmaxOn (fun u => priceMargin (fun u (w : α × τ) => μ (-u) w.1 w.2) u (-c) (x, t)) S := by
    intro S c x t
    ext u
    have h4 := fun v => priceDecision_profit_eq μ k v (-c) x t
    simp only [neg_neg] at h4
    simp only [mem_argmaxOn, h4, sub_le_sub_iff_right]
  rw [h3, h3]
  exact h2

/-- **Theorem 3.3.2(c), first statement** (Topkis, p. 109): the maximal profit over `(p, x)` is
supermodular in `(-c, t)`. -/
theorem theorem_3_3_2_c {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T)
    (hatt : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      (argmaxOn (fun p => profitVariableCost μ k p c x t) P).Nonempty) {V : ℝ → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ t ∈ T,
      IsGreatest ((fun q : ℝ × α => profitVariableCost μ k q.1 c q.2 t) '' (P ×ˢ X)) (V c t)) :
    SupermodularOn (fun q : ℝ × τ => V (-q.1) q.2) ((-C) ×ˢ T) := by
  classical
  choose! p hp hopt using hatt
  have h1 := theorem_3_3_2_a hX hT h (V := fun c x t => profitVariableCost μ k (p c x t) c x t)
    fun c hc x hx t ht => ⟨⟨_, hp c hc x hx t ht, rfl⟩, by
      rintro _ ⟨r, hr, rfl⟩; exact hopt c hc x hx t ht r hr⟩
  refine firm_statics_max (X := X) (F := fun x (s : ℝ × τ) =>
    profitVariableCost μ k (p (-s.1) x s.2) (-s.1) x s.2) (fun q hq r hr => ?_) hX
    ((LinearOrder.isSublattice _).prod hT) fun s hs => ?_
  · exact h1 (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩ (y := (r.2.1, r.1, r.2.2))
      ⟨hr.2.1, hr.1, hr.2.2⟩
  · obtain ⟨⟨⟨r, x⟩, ⟨hr, hx⟩, he⟩, h3⟩ := hV (-s.1) hs.1 s.2 hs.2
    simp only at hr hx he
    refine ⟨⟨x, hx, le_antisymm (h3 ⟨(_, x), ⟨hp _ hs.1 x hx _ hs.2, hx⟩, rfl⟩) ?_⟩, ?_⟩
    · rw [← he]
      exact hopt _ hs.1 x hx _ hs.2 r hr
    · rintro _ ⟨y, hy, rfl⟩
      exact h3 ⟨(_, y), ⟨hp _ hs.1 y hy _ hs.2, hy⟩, rfl⟩

/-- **Theorem 3.3.2(c), second statement** (Topkis, p. 109): the maximal profit over `(p, c, x)` is
supermodular in `t`. -/
theorem theorem_3_3_2_c_cost {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T)
    (hatt : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      (argmaxOn (fun p => profitVariableCost μ k p c x t) P).Nonempty) {V : τ → ℝ}
    (hV : ∀ t ∈ T, IsGreatest ((fun q : ℝ × ℝ × α => profitVariableCost μ k q.1 q.2.1 q.2.2 t) ''
      (P ×ˢ C ×ˢ X)) (V t)) : SupermodularOn V T := by
  classical
  choose! p hp hopt using hatt
  have h1 := theorem_3_3_2_a hX hT h (V := fun c x t => profitVariableCost μ k (p c x t) c x t)
    fun c hc x hx t ht => ⟨⟨_, hp c hc x hx t ht, rfl⟩, by
      rintro _ ⟨r, hr, rfl⟩; exact hopt c hc x hx t ht r hr⟩
  refine firm_statics_max (X := (-C) ×ˢ X) (F := fun (y : ℝ × α) t =>
    profitVariableCost μ k (p (-y.1) y.2 t) (-y.1) y.2 t) (fun q hq r hr => ?_)
    ((LinearOrder.isSublattice _).prod hX) hT fun t ht => ?_
  · exact h1 (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩ (y := (r.1.1, r.1.2, r.2))
      ⟨hr.1.1, hr.1.2, hr.2⟩
  · obtain ⟨⟨⟨r, c, x⟩, ⟨hr, hc, hx⟩, he⟩, h3⟩ := hV t ht
    simp only at hr hc hx he
    refine ⟨⟨(-c, x), ⟨by simpa using hc, hx⟩, le_antisymm ?_ ?_⟩, ?_⟩
    · simp only [neg_neg]
      exact h3 ⟨(_, c, x), ⟨hp _ hc x hx _ ht, hc, hx⟩, rfl⟩
    · simp only [neg_neg]
      rw [← he]
      exact hopt _ hc x hx _ ht r hr
    · rintro _ ⟨⟨d, y⟩, ⟨hd, hy⟩, rfl⟩
      exact h3 ⟨(_, -d, y), ⟨hp _ hd y hy _ ht, hd, hy⟩, rfl⟩

/-- **Theorem 3.3.2(d), first statement** (Topkis, p. 110): the set of maximizers over `x` of the
profit that is already optimized over the price is increasing in `(-c, t, X)`. -/
theorem theorem_3_3_2_d {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ}
    {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {V : ℝ → α → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      IsGreatest ((fun p => profitVariableCost μ k p c x t) '' P) (V c x t))
    {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {c₁ c₂ : ℝ} {t₁ t₂ : τ}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hc : -c₁ ≤ -c₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => V c₁ x t₁) X₁) (argmaxOn (fun x => V c₂ x t₂) X₂) := by
  have h1 := theorem_3_3_2_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
    fun c hc x hx t ht => hV c hc x hx t (by rcases ht with rfl | rfl <;> assumption)
  have h2 := firm_statics_argmax (X := X) (T := (-C) ×ˢ {t₁, t₂})
    (F := fun x (s : ℝ × τ) => V (-s.1) x s.2)
    (fun q hq r hr => h1 (x := (q.2.1, q.1, q.2.2)) ⟨hq.2.1, hq.1, hq.2.2⟩
      (y := (r.2.1, r.1, r.2.2)) ⟨hr.2.1, hr.1, hr.2.2⟩) h₁ h₂ h12
    (t₁ := (-c₁, t₁)) (t₂ := (-c₂, t₂)) ⟨by simpa using hc₁, .inl rfl⟩
    ⟨by simpa using hc₂, .inr rfl⟩ ⟨hc, ht⟩
  simpa using h2

/-- **Theorem 3.3.2(d), second statement** (Topkis, p. 110): the set of maximizers over `(-c, x)` of
the profit that is already optimized over the price is increasing in `(t, -C, X)`. -/
theorem theorem_3_3_2_d_cost {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {V : ℝ → α → τ → ℝ}
    (hV : ∀ c ∈ C, ∀ x ∈ X, ∀ t ∈ T,
      IsGreatest ((fun p => profitVariableCost μ k p c x t) '' P) (V c x t))
    {C₁ C₂ : Set ℝ} (hC₁ : C₁ ⊆ C) (hC₂ : C₂ ⊆ C) (hC : InducedLE (-C₁) (-C₂)) {X₁ X₂ : Set α}
    (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun y : ℝ × α => V (-y.1) y.2 t₁) ((-C₁) ×ˢ X₁))
      (argmaxOn (fun y : ℝ × α => V (-y.1) y.2 t₂) ((-C₂) ×ˢ X₂)) := by
  have h1 := theorem_3_3_2_a hX (firm_pair_isSublattice ht) (h.pair ht₁ ht₂ ht)
    fun c hc x hx t ht => hV c hc x hx t (by rcases ht with rfl | rfl <;> assumption)
  refine firm_statics_argmax (X := (-C) ×ˢ X) (T := {t₁, t₂})
    (F := fun (y : ℝ × α) t => V (-y.1) y.2 t)
    (fun q hq r hr => h1 (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
      (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩)
    (Set.prod_mono (Set.neg_subset_neg.2 hC₁) h₁) (Set.prod_mono (Set.neg_subset_neg.2 hC₂) h₂)
    ?_ (.inl rfl) (.inr rfl) ht
  exact fun a ha b hb => ⟨⟨(hC ha.1 hb.1).1, (h12 ha.2 hb.2).1⟩, ⟨(hC ha.1 hb.1).2,
    (h12 ha.2 hb.2).2⟩⟩

/-- The common part of the two statements of Theorem 3.3.2(e): the meet and the join of two joint
optima `(-p, -c, x)`, for the parameters `t₁ ≤ t₂`. The sets `S₁` and `S₂` contain the feasible
pairs `(-c, x)`. -/
theorem priceDecision_joint {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {S₁ S₂ : Set (ℝ × α)}
    (hS₁ : S₁ ⊆ (-C) ×ˢ X) (hS₂ : S₂ ⊆ (-C) ×ˢ X) (hS : InducedLE S₁ S₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T)
    (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₁)
        ((-P) ×ˢ S₁))
      (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₂)
        ((-P) ×ˢ S₂)) := by
  have h1 := h.pair ht₁ ht₂ ht
  rintro ⟨u₁, d₁, x₁⟩ ⟨⟨hu₁, hs₁⟩, ho₁⟩ ⟨u₂, d₂, x₂⟩ ⟨⟨hu₂, hs₂⟩, ho₂⟩
  simp only [priceDecision_profit_eq] at hu₁ hs₁ ho₁ hu₂ hs₂ ho₂
  obtain ⟨hm, hj⟩ := hS hs₁ hs₂
  have hU : IsSublattice (-P) := LinearOrder.isSublattice (-P)
  have h2 := priceMargin_joint (U := -P) (D := -C) (hX.prod (firm_pair_isSublattice ht))
    h1.demand_log (fun u hu => h1.demand_mono (-u) hu)
    (fun d hd => by
      obtain ⟨p, hp, hc⟩ := h1.exists_price (-d) hd
      exact ⟨-p, by simpa using hp, by linarith⟩)
    (K := fun d w => k (-d) w.1 w.2) h1.other_sub (w₁ := (x₁, t₁)) (w₂ := (x₂, t₂)) hu₁ hu₂
    (hS₁ hs₁).1 (hS₂ hs₂).1 ⟨(hS₁ hs₁).2, .inl rfl⟩ ⟨(hS₂ hs₂).2, .inr rfl⟩
    (fun u hu => by
      have := ho₁ (u, d₁, x₁) ⟨hu, hs₁⟩
      simp only at this
      linarith)
    (fun u hu => by
      have := ho₂ (u, d₂, x₂) ⟨hu, hs₂⟩
      simp only at this
      linarith)
    (fun u hu => by
      have := ho₁ (u, d₁ ⊓ d₂, x₁ ⊓ x₂) ⟨hu, hm⟩
      simpa only [Prod.mk_inf_mk, inf_eq_left.2 ht] using this)
    (fun u hu => by
      have := ho₂ (u, d₁ ⊔ d₂, x₁ ⊔ x₂) ⟨hu, hj⟩
      simpa only [Prod.mk_sup_mk, sup_eq_right.2 ht] using this)
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 ht, sup_eq_right.2 ht] at h2
  refine ⟨⟨⟨hU.infClosed hu₁ hu₂, hm⟩, fun q hq => ?_⟩,
    ⟨⟨hU.supClosed hu₁ hu₂, hj⟩, fun q hq => ?_⟩⟩
  · simp only [priceDecision_profit_eq, Prod.mk_inf_mk]
    rw [h2.1]
    exact ho₁ q hq
  · simp only [priceDecision_profit_eq, Prod.mk_sup_mk]
    rw [h2.2]
    exact ho₂ q hq

/-- **A stronger form of Theorem 3.3.2(e), first statement.** The set of joint optima `(-p, x)` is
increasing in `(-c, t, X)` in the induced set order. The book (p. 112) only states that the greatest
and least elements increase. -/
theorem theorem_3_3_2_e_increasing_sets {α τ : Type*} [Lattice α] [Lattice τ]
    {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {c₁ c₂ : ℝ} {t₁ t₂ : τ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hc : -c₁ ≤ -c₂) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun q : ℝ × α => profitVariableCost μ k (-q.1) c₁ q.2 t₁) ((-P) ×ˢ X₁))
      (argmaxOn (fun q : ℝ × α => profitVariableCost μ k (-q.1) c₂ q.2 t₂) ((-P) ×ˢ X₂)) := by
  have h3 := priceDecision_joint hX h (S₁ := {-c₁} ×ˢ X₁) (S₂ := {-c₂} ×ˢ X₂)
    (Set.prod_mono (by simpa using hc₁) h₁) (Set.prod_mono (by simpa using hc₂) h₂) (by
      rintro ⟨a, x⟩ ⟨rfl, hx⟩ ⟨b, y⟩ ⟨rfl, hy⟩
      exact ⟨⟨inf_eq_left.2 hc, (h12 hx hy).1⟩, ⟨sup_eq_right.2 hc, (h12 hx hy).2⟩⟩) ht₁ ht₂ ht
  have key : ∀ (c : ℝ) (t : τ) (S : Set α) (u : ℝ) (x : α),
      (u, x) ∈ argmaxOn (fun q : ℝ × α => profitVariableCost μ k (-q.1) c q.2 t) ((-P) ×ˢ S) ↔
        (u, -c, x) ∈ argmaxOn (fun q : ℝ × ℝ × α =>
          profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t) ((-P) ×ˢ {-c} ×ˢ S) := by
    intro c t S u x
    constructor
    · rintro ⟨⟨hu, hx⟩, ho⟩
      refine ⟨⟨hu, rfl, hx⟩, ?_⟩
      rintro ⟨v, d, y⟩ ⟨hv, rfl, hy⟩
      simpa using ho (v, y) ⟨hv, hy⟩
    · rintro ⟨⟨hu, -, hx⟩, ho⟩
      refine ⟨⟨hu, hx⟩, ?_⟩
      rintro ⟨v, y⟩ ⟨hv, hy⟩
      simpa using ho (v, -c, y) ⟨hv, rfl, hy⟩
  rintro ⟨u, x⟩ hu ⟨v, y⟩ hv
  have h4 := h3 ((key _ _ _ _ _).1 hu) ((key _ _ _ _ _).1 hv)
  simp only [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.2 hc, sup_eq_right.2 hc] at h4
  exact ⟨(key _ _ _ _ _).2 h4.1, (key _ _ _ _ _).2 h4.2⟩

/-- **A stronger form of Theorem 3.3.2(e), second statement.** The set of joint optima `(-p, -c, x)`
is increasing in `(t, -C, X)` in the induced set order. -/
theorem theorem_3_3_2_e_cost_increasing_sets {α τ : Type*} [Lattice α] [Lattice τ]
    {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {C₁ C₂ : Set ℝ} (hC₁ : C₁ ⊆ C)
    (hC₂ : C₂ ⊆ C) (hC : InducedLE (-C₁) (-C₂)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₁)
        ((-P) ×ˢ (-C₁) ×ˢ X₁))
      (argmaxOn (fun q : ℝ × ℝ × α => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₂)
        ((-P) ×ˢ (-C₂) ×ˢ X₂)) :=
  priceDecision_joint hX h (Set.prod_mono (Set.neg_subset_neg.2 hC₁) h₁)
    (Set.prod_mono (Set.neg_subset_neg.2 hC₂) h₂)
    (fun _ ha _ hb => ⟨⟨(hC ha.1 hb.1).1, (h12 ha.2 hb.2).1⟩, ⟨(hC ha.1 hb.1).2,
      (h12 ha.2 hb.2).2⟩⟩) ht₁ ht₂ ht

/-- **Theorem 3.3.2(e), first statement** (Topkis, p. 110): if the sets of joint optima `(-p, x)`
are nonempty and compact, as assumed on p. 106, they have greatest and least elements, and these are
increasing in `(-c, t, X)`. -/
theorem theorem_3_3_2_e {α τ : Type*} [Lattice α] [TopologicalSpace α] [OrderClosedTopology α]
    [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X)
    (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) (hX₁ : IsSublattice X₁) (hX₂ : IsSublattice X₂)
    {c₁ c₂ : ℝ} {t₁ t₂ : τ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hc : -c₁ ≤ -c₂) (ht : t₁ ≤ t₂) {A₁ A₂ : Set (ℝ × α)}
    (hA₁ : A₁ = argmaxOn (fun q => profitVariableCost μ k (-q.1) c₁ q.2 t₁) ((-P) ×ˢ X₁))
    (hA₂ : A₂ = argmaxOn (fun q => profitVariableCost μ k (-q.1) c₂ q.2 t₂) ((-P) ×ˢ X₂))
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hK₁ : IsCompact A₁) (hK₂ : IsCompact A₂) :
    (∃ a b, IsGreatest A₁ a ∧ IsGreatest A₂ b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A₁ a ∧ IsLeast A₂ b ∧ a ≤ b := by
  subst hA₁ hA₂
  exact firm_extremes_pair
    (inducedLE_self_iff.1 (theorem_3_3_2_e_increasing_sets hX h h₁ h₁ (inducedLE_self_iff.2 hX₁)
      hc₁ hc₁ ht₁ ht₁ le_rfl le_rfl))
    (inducedLE_self_iff.1 (theorem_3_3_2_e_increasing_sets hX h h₂ h₂ (inducedLE_self_iff.2 hX₂)
      hc₂ hc₂ ht₂ ht₂ le_rfl le_rfl))
    (theorem_3_3_2_e_increasing_sets hX h h₁ h₂ h12 hc₁ hc₂ ht₁ ht₂ hc ht) hne₁ hne₂ hK₁ hK₂

/-- **Theorem 3.3.2(e), second statement** (Topkis, p. 110): if the sets of joint optima
`(-p, -c, x)` are nonempty and compact, they have greatest and least elements, and these are
increasing in `(t, -C, X)`. -/
theorem theorem_3_3_2_e_cost {α τ : Type*} [Lattice α] [TopologicalSpace α] [OrderClosedTopology α]
    [Lattice τ] {μ k : ℝ → α → τ → ℝ} {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X)
    (h : ForChains T (PriceDecisionConditions μ k P C X)) {C₁ C₂ : Set ℝ} (hC₁ : C₁ ⊆ C)
    (hC₂ : C₂ ⊆ C) (hC : InducedLE (-C₁) (-C₂)) {X₁ X₂ : Set α} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X)
    (h12 : InducedLE X₁ X₂) (hX₁ : IsSublattice X₁) (hX₂ : IsSublattice X₂) {t₁ t₂ : τ}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) {A₁ A₂ : Set (ℝ × ℝ × α)}
    (hA₁ : A₁ = argmaxOn (fun q => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₁)
      ((-P) ×ˢ (-C₁) ×ˢ X₁))
    (hA₂ : A₂ = argmaxOn (fun q => profitVariableCost μ k (-q.1) (-q.2.1) q.2.2 t₂)
      ((-P) ×ˢ (-C₂) ×ˢ X₂))
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hK₁ : IsCompact A₁) (hK₂ : IsCompact A₂) :
    (∃ a b, IsGreatest A₁ a ∧ IsGreatest A₂ b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A₁ a ∧ IsLeast A₂ b ∧ a ≤ b := by
  subst hA₁ hA₂
  exact firm_extremes_pair
    (inducedLE_self_iff.1 (theorem_3_3_2_e_cost_increasing_sets hX h hC₁ hC₁
      (inducedLE_self_iff.2 (LinearOrder.isSublattice _)) h₁ h₁ (inducedLE_self_iff.2 hX₁) ht₁ ht₁
      le_rfl))
    (inducedLE_self_iff.1 (theorem_3_3_2_e_cost_increasing_sets hX h hC₂ hC₂
      (inducedLE_self_iff.2 (LinearOrder.isSublattice _)) h₂ h₂ (inducedLE_self_iff.2 hX₂) ht₂ ht₂
      le_rfl))
    (theorem_3_3_2_e_cost_increasing_sets hX h hC₁ hC₂ hC h₁ h₂ h12 ht₁ ht₂ ht) hne₁ hne₂ hK₁ hK₂

/-- **The hypotheses of Theorem 3.3.2 are stronger than those of Theorem 3.3.1** (Topkis, p. 110),
apart from the price and the unit cost being variables: at a constant price `p` above all unit
costs, the model with the decision `(-c, x)` satisfies the hypotheses of Theorem 3.3.1. In
particular demand is supermodular in `(x, t)`. -/
theorem claim_3_3_stronger_conditions {α τ : Type*} [Lattice α] [Lattice τ] {μ k : ℝ → α → τ → ℝ}
    {P C : Set ℝ} {X : Set α} {T : Set τ} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PriceDecisionConditions μ k P C X T) {p : ℝ} (hp : p ∈ P) (hpC : ∀ c ∈ C, c ≤ p) :
    ConstantPriceConditions p (fun (y : ℝ × α) t => μ p y.2 t) (fun z y _ => -y.1 * z)
      (fun y t => k (-y.1) y.2 t) (Set.Ici 0) ((-C) ×ˢ X) T := by
  have hpos : ∀ q ∈ X ×ˢ T, 0 < μ p q.1 q.2 := fun q hq => by
    have := h.demand_log.1 (-p, q) ⟨by simpa using hp, hq⟩
    simpa using this
  have hlog : LogSupermodularOn (fun q : α × τ => μ p q.1 q.2) (X ×ˢ T) := by
    refine ⟨hpos, fun q hq r hr => ?_⟩
    have := h.demand_log.2 (x := (-p, q)) ⟨by simpa using hp, hq⟩ (y := (-p, r))
      ⟨by simpa using hp, hr⟩
    simpa using this
  have hsup := lemma_2_6_6_a (hX.prod hT) (.inl (h.demand_mono p hp)) hlog
  have hCs : IsSublattice (-C) := LinearOrder.isSublattice _
  obtain ⟨h1, h2, h3⟩ := (claim_3_3_linear_cost_constant_price (p := p)
    (c := fun (y : ℝ × α) (_ : τ) => -y.1) (hCs.prod hX) hT).2 ⟨fun y hy _ _ => hpC _ hy.1,
      fun q _ r _ hqr => neg_le_neg hqr.1.1, submodularOn_iff.2 fun q _ r _ => by
        simp only [Prod.fst_sup, Prod.fst_inf]
        linarith [max_add_min q.1.1 r.1.1]⟩
  exact
    { convex_levels := convex_Ici 0
      demand_mem := fun y hy t ht => (hpos (y.2, t) ⟨hy.2, ht⟩).le
      demand_mono := fun q hq r hr hqr => h.demand_mono p hp (a := (q.1.2, q.2)) ⟨hq.1.2, hq.2⟩
        (b := (r.1.2, r.2)) ⟨hr.1.2, hr.2⟩ ⟨hqr.1.2, hqr.2⟩
      demand_super := fun q hq r hr => hsup (x := (q.1.2, q.2)) ⟨hq.1.2, hq.2⟩
        (y := (r.1.2, r.2)) ⟨hr.1.2, hr.2⟩
      margin_mono := h1
      cost_concave := h2
      cost_sub := h3
      other_sub := fun q hq r hr => h.other_sub (x := (q.1.1, q.1.2, q.2)) ⟨hq.1.1, hq.1.2, hq.2⟩
        (y := (r.1.1, r.1.2, r.2)) ⟨hr.1.1, hr.1.2, hr.2⟩ }

/-- **An instance of Theorem 3.3.2**: prices in `[2, 4]`, unit costs in `[0, 1]`, demand
`(5 - p) x t` for `x` and `t` in `[1, 2]`, and other costs `x² + (1 - c) - x t`. All variables
matter for profit, and all sets are compact. -/
theorem priceDecision_instance :
    PriceDecisionConditions (fun p (x t : ℝ) => (5 - p) * (x * t))
      (fun c x t => x ^ 2 + (1 - c) - x * t) (Set.Icc 2 4) (Set.Icc 0 1) (Set.Icc 1 2)
      (Set.Icc 1 2) where
  exists_price c hc := ⟨2, by norm_num, by linarith [hc.2]⟩
  demand_mono p hp := by
    rintro ⟨x, s⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ⟨y, t⟩ ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ ⟨h9, h10⟩
    simp only at *
    exact mul_le_mul_of_nonneg_left (mul_le_mul h9 h10 (by linarith) (by linarith))
      (by linarith [hp.2])
  demand_log := by
    have hs : IsSublattice ((-Set.Icc (2 : ℝ) 4) ×ˢ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2) :=
      (LinearOrder.isSublattice _).prod
        ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _))
    refine (claim_2_6_logSupermodular_iff hs).2 ⟨?_, ?_⟩
    · rintro ⟨u, x, t⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
      simp only at *
      exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    · rintro ⟨u, x, s⟩ - ⟨v, y, t⟩ -
      simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
      apply le_of_eq
      rcases le_total u v with h | h <;> rcases le_total x y with h' | h' <;>
        rcases le_total s t with h'' | h'' <;>
        simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
          sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h',
          sup_eq_right.2 h'', inf_eq_left.2 h'', sup_eq_left.2 h'', inf_eq_right.2 h''] <;>
        ring
  other_sub := by
    rw [submodularOn_iff]
    rintro ⟨d, x, s⟩ - ⟨e, y, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h0 := max_add_min d e
    rcases le_total x y with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

end Topkis.MatchingFirm
