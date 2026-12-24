/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisComparativeStatics.IncreasingSelections
import TopkisSupermodularFunctions.GeneralizedComposition
import TopkisSupermodularFunctions.IncreasingDifferences

/-!
# The general model of the firm and the conventions of Section 3.3

Topkis, *Supermodularity and Complementarity*, Sections 3.3.1 and 3.3.2, pp. 103-106.

* `firmProfit`: the profit function (3.3.1), for a decision `x` and a parameter `t` in arbitrary
  types. The book has `x` in `ℝⁿ` and `t` in `ℝᵐ`; the theorems hold for all lattices.
* The profit functions (3.3.2), (3.3.4), (3.3.6), (3.3.7) and (3.3.8) of the five models, and the
  proofs that they are special cases of (3.3.1).
* `ForChains T H`: the convention of p. 106 that hypotheses `H` on the set of parameters are only
  required on each chain in `T`. `claim_3_3_chain_convention` says what this means.
* `firm_statics_max` and `firm_statics_argmax`: how parts (b) and (c) of the theorems follow from
  part (a). A set of optimal solutions that is "increasing in `(t, X)`" is increasing jointly in the
  parameter and in the feasible set, which is ordered by the induced set order.
* The conventions on existence and compactness of p. 106 are explicit hypotheses in the theorems;
  `claim_3_3_compact_convention` and `claim_3_3_regularity` say what they give.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics

/-! ### The profit functions -/

/-- **The profit function (3.3.1)** (Topkis, p. 104): revenue `p μ(p,x,t)` minus the production cost
`c(μ(p,x,t),x,t)` minus the other costs `k(x,t)`. -/
def firmProfit {α τ : Type*} (μ : ℝ → α → τ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
    (p : ℝ) (x : α) (t : τ) : ℝ :=
  p * μ p x t - c (μ p x t) x t - k x t

/-- The profit function (3.3.2) of Example 3.3.1 (Topkis, p. 106); the price `p` is constant. -/
def profitConstantPrice {α τ : Type*} (p : ℝ) (μ : α → τ → ℝ) (c : ℝ → α → τ → ℝ)
    (k : α → τ → ℝ) (x : α) (t : τ) : ℝ :=
  p * μ x t - c (μ x t) x t - k x t

/-- The profit function (3.3.4) of Example 3.3.3 (Topkis, p. 109); the unit production cost `c` is a
variable. -/
def profitVariableCost {α τ : Type*} (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ) (p c : ℝ) (x : α)
    (t : τ) : ℝ :=
  p * μ p x t - c * μ p x t - k c x t

/-- The profit function (3.3.6) of Example 3.3.5 (Topkis, p. 115); the unit production cost `c` is
constant. -/
def profitVariablePrice {α τ : Type*} (c : ℝ) (μ : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) : ℝ :=
  p * μ p x t - c * μ p x t - k x t

/-- The profit function (3.3.7) of Example 3.3.7 (Topkis, p. 117); demand depends on the price
only. -/
def profitPriceDemand {α τ : Type*} (μ : ℝ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) : ℝ :=
  p * μ p - c (μ p) x t - k x t

/-- The profit function (3.3.8) of Example 3.3.9 (Topkis, p. 119); demand and production cost depend
on one more variable `y`. -/
def profitExtraVariable {β α τ : Type*} (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ) (k : β → α → τ → ℝ)
    (p : ℝ) (y : β) (x : α) (t : τ) : ℝ :=
  p * μ p y - c (μ p y) y - k y x t

/-- **Example 3.3.1** (Topkis, p. 106) is the general model with a demand that is considered at one
price only. -/
theorem example_3_3_1 {α τ : Type*} (p : ℝ) (μ : α → τ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ)
    (x : α) (t : τ) :
    profitConstantPrice p μ c k x t = firmProfit (fun _ => μ) c k p x t := rfl

/-- **Example 3.3.3** (Topkis, p. 109) is the general model with the linear production cost `c z`,
where the coefficient `c` is a decision variable. -/
theorem example_3_3_3 {α τ : Type*} (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ) (p c : ℝ) (x : α)
    (t : τ) :
    profitVariableCost μ k p c x t = firmProfit (fun p (y : ℝ × α) t => μ p y.2 t)
      (fun z y _ => y.1 * z) (fun y t => k y.1 y.2 t) p (c, x) t := rfl

/-- **Example 3.3.3** (Topkis, p. 109), with the coefficient `c` as a variable parameter. -/
theorem example_3_3_3_parameter {α τ : Type*} (μ : ℝ → α → τ → ℝ) (k : ℝ → α → τ → ℝ) (p c : ℝ)
    (x : α) (t : τ) :
    profitVariableCost μ k p c x t = firmProfit (fun p x (s : ℝ × τ) => μ p x s.2)
      (fun z _ s => s.1 * z) (fun x s => k s.1 x s.2) p x (c, t) := rfl

/-- **Example 3.3.5** (Topkis, p. 115) is the general model with the linear production cost `c z`,
where `c` is a constant. -/
theorem example_3_3_5 {α τ : Type*} (c : ℝ) (μ : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) :
    profitVariablePrice c μ k p x t = firmProfit μ (fun z _ _ => c * z) k p x t := rfl

/-- **Example 3.3.7** (Topkis, p. 117) is the general model with a demand that depends on the price
only. -/
theorem example_3_3_7 {α τ : Type*} (μ : ℝ → ℝ) (c : ℝ → α → τ → ℝ) (k : α → τ → ℝ) (p : ℝ) (x : α)
    (t : τ) :
    profitPriceDemand μ c k p x t = firmProfit (fun p _ _ => μ p) c k p x t := rfl

/-- **Example 3.3.9** (Topkis, p. 119) is the general model with a demand and a production cost that
depend on the component `y` of the decision `(y, x)` only. -/
theorem example_3_3_9 {β α τ : Type*} (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ) (k : β → α → τ → ℝ) (p : ℝ)
    (y : β) (x : α) (t : τ) :
    profitExtraVariable μ c k p y x t = firmProfit (fun p (w : β × α) _ => μ p w.1)
      (fun z w _ => c z w.1) (fun w t => k w.1 w.2 t) p (y, x) t := rfl

/-- **Example 3.3.9** (Topkis, p. 119), with `y` as a variable parameter. -/
theorem example_3_3_9_parameter {β α τ : Type*} (μ : ℝ → β → ℝ) (c : ℝ → β → ℝ)
    (k : β → α → τ → ℝ) (p : ℝ) (y : β) (x : α) (t : τ) :
    profitExtraVariable μ c k p y x t = firmProfit (fun p _ (s : β × τ) => μ p s.1)
      (fun z _ s => c z s.1) (fun x s => k s.1 x s.2) p x (y, t) := rfl

/-! ### The convention on chains of parameters -/

/-- The hypotheses `H` hold for each chain in the set `T` of variable parameters. This is the
convention of Topkis, p. 106, for the statements that sets of optimal solutions are increasing. -/
def ForChains {τ : Type*} [LE τ] (T : Set τ) (H : Set τ → Prop) : Prop :=
  ∀ T' ⊆ T, IsChain (· ≤ ·) T' → H T'

/-- Two comparable parameters form a chain. -/
theorem firm_isChain_pair {τ : Type*} [Preorder τ] {t₁ t₂ : τ} (h : t₁ ≤ t₂) :
    IsChain (· ≤ ·) ({t₁, t₂} : Set τ) := by
  rintro a (rfl | rfl) b (rfl | rfl) hab
  exacts [absurd rfl hab, .inl h, .inr h, absurd rfl hab]

/-- Two comparable elements form a sublattice. -/
theorem firm_pair_isSublattice {α : Type*} [Lattice α] {x y : α} (h : x ≤ y) :
    IsSublattice ({x, y} : Set α) := by
  constructor
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]
  · rintro a (rfl | rfl) b (rfl | rfl) <;> simp [h]

/-- Products of ordered sets are ordered. -/
theorem firm_inducedLE_prod {α β : Type*} [Lattice α] [Lattice β] {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (hA : InducedLE A₁ A₂) (hB : InducedLE B₁ B₂) : InducedLE (A₁ ×ˢ B₁) (A₂ ×ˢ B₂) :=
  fun _ ha _ hb => ⟨⟨(hA ha.1 hb.1).1, (hB ha.2 hb.2).1⟩, ⟨(hA ha.1 hb.1).2, (hB ha.2 hb.2).2⟩⟩

/-- Hypotheses on chains hold for a pair of comparable parameters. -/
theorem ForChains.pair {τ : Type*} [Preorder τ] {T : Set τ} {H : Set τ → Prop} (h : ForChains T H)
    {t₁ t₂ : τ} (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T) (h12 : t₁ ≤ t₂) : H {t₁, t₂} :=
  h _ (by rintro t (rfl | rfl); exacts [h₁, h₂]) (firm_isChain_pair h12)

/-- **What the chain convention requires** (Topkis, p. 106): a function is supermodular in `(x, t)`
for each chain of parameters if and only if it is supermodular in `x` and has increasing differences
in `(x, t)`. These are the hypotheses of Theorem 2.8.1. -/
theorem claim_3_3_chain_convention {α τ : Type*} [Lattice α] [Lattice τ] {F : α → τ → ℝ}
    {X : Set α} (hX : IsSublattice X) {T : Set τ} :
    ForChains T (fun T' => SupermodularOn (fun q : α × τ => F q.1 q.2) (X ×ˢ T')) ↔
      (∀ t ∈ T, SupermodularOn (fun x => F x t) X) ∧ IncreasingDiffOn F (X ×ˢ T) := by
  constructor
  · intro h
    refine ⟨fun t ht x hx y hy => ?_, fun x y s t hxy hst h1 h2 h3 h4 => ?_⟩
    · have h1 := h.pair ht ht le_rfl (x := (x, t)) ⟨hx, .inl rfl⟩ (y := (y, t)) ⟨hy, .inl rfl⟩
      simpa using h1
    · exact theorem_2_6_1_prod (h.pair h1.2 h3.2 hst) hxy hst ⟨h1.1, .inl rfl⟩ ⟨h2.1, .inl rfl⟩
        ⟨h3.1, .inr rfl⟩ ⟨h4.1, .inr rfl⟩
  · rintro ⟨h1, h2⟩ T' hT hc
    have hj : ∀ s ∈ T', ∀ t ∈ T', s ≤ t ∨ t ≤ s := fun s hs t ht => hc.total hs ht
    refine theorem_2_6_2_prod hX ⟨fun s hs t ht => ?_, fun s hs t ht => ?_⟩
      (h2.mono (Set.prod_mono_right hT)) (fun t ht => h1 t (hT ht))
      fun x _ s hs t ht => (add_eq_of_comparable _ (hj s hs t ht)).le
    · rcases hj s hs t ht with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · rcases hj s hs t ht with h | h
      · rwa [inf_eq_left.2 h]
      · rwa [inf_eq_right.2 h]

/-! ### Parts (b) and (c) of the theorems -/

/-- **Theorem 2.7.6 in the form used for the firm** (Topkis, p. 106): if profit is supermodular in
`(x, t)` on `X × T`, the maximal profit over `X` is supermodular in `t`. -/
theorem firm_statics_max {α τ : Type*} [Lattice α] [Lattice τ] {F : α → τ → ℝ} {X : Set α}
    {T : Set τ} (hF : SupermodularOn (fun q : α × τ => F q.1 q.2) (X ×ˢ T)) (hX : IsSublattice X)
    (hT : IsSublattice T) {V : τ → ℝ}
    (hV : ∀ t ∈ T, IsGreatest ((fun x => F x t) '' X) (V t)) : SupermodularOn V T := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · intro s hs
    obtain ⟨x, hx, -⟩ := (hV s hs).1
    exact hx.elim
  have h2 : Prod.snd '' (X ×ˢ T) = T := Set.snd_image_prod hne T
  have h1 := theorem_2_7_6_max (S := X ×ˢ T) (hX.prod hT) hF (g := V) (by
    intro t ht
    rw [h2] at ht
    have h3 : sectionAt (X ×ˢ T) t = X := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
    rw [h3]
    exact hV t ht)
  rwa [h2] at h1

/-- **Theorem 2.8.2 in the form used for the firm** (Topkis, p. 106): if profit is supermodular in
`(x, t)` on `X × T`, the set of optimal decisions is increasing in the parameter and in the feasible
set together. -/
theorem firm_statics_argmax {α τ : Type*} [Lattice α] [Lattice τ] {F : α → τ → ℝ} {X : Set α}
    {T : Set τ} (hF : SupermodularOn (fun q : α × τ => F q.1 q.2) (X ×ˢ T)) {S₁ S₂ : Set α}
    (h₁ : S₁ ⊆ X) (h₂ : S₂ ⊆ X) (hS : InducedLE S₁ S₂) {t₁ t₂ : τ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => F x t₁) S₁) (argmaxOn (fun x => F x t₂) S₂) := by
  refine problems_inducedLE hS fun x hx y hy => ?_
  have h := claim_2_8_inequality_of_supermodular hF ht x ⟨h₁ hx, ht₁⟩ y ⟨h₂ hy, ht₂⟩
  exact ⟨fun h1 => by linarith, fun h1 => by linarith⟩

/-! ### The conventions on compactness -/

/-- **The compactness convention** (Topkis, p. 106): if an increasing collection of sets has
nonempty compact members, then each has a greatest and a least element, and these are increasing.
The lattice may have any topology with closed rays, for example that of `ℝⁿ`. -/
theorem claim_3_3_compact_convention {α τ : Type*} [Lattice α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α] [Preorder τ] {M : τ → Set α} {D : Set τ}
    (h : IncreasingCorrOn M D) (hne : ∀ t ∈ D, (M t).Nonempty) (hc : ∀ t ∈ D, IsCompact (M t)) :
    IncreasingExtremes M D :=
  extremes_of_subcomplete h hne fun t ht =>
    topology_isSubcomplete_of_isCompact (h.isSublattice ht) (hc t ht)

/-- The compactness convention for two sets. -/
theorem firm_extremes_pair {α : Type*} [Lattice α] [TopologicalSpace α] [ClosedIciTopology α]
    [ClosedIicTopology α] {A B : Set α} (hA : IsSublattice A) (hB : IsSublattice B)
    (h : InducedLE A B) (hA' : A.Nonempty) (hB' : B.Nonempty) (hAc : IsCompact A)
    (hBc : IsCompact B) :
    (∃ a b, IsGreatest A a ∧ IsGreatest B b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A a ∧ IsLeast B b ∧ a ≤ b := by
  have key : ∀ {S : Set α}, IsSublattice S → S.Nonempty → IsCompact S →
      (∃ a, IsGreatest S a) ∧ ∃ a, IsLeast S a := by
    intro S hS hne hc
    have h1 := topology_isSubcomplete_of_isCompact hS hc
    obtain ⟨a, ha, ha'⟩ := h1.exists_isLUB S subset_rfl hne
    obtain ⟨b, hb, hb'⟩ := h1.exists_isGLB S subset_rfl hne
    exact ⟨⟨a, ha, ha'.1⟩, ⟨b, hb, hb'.1⟩⟩
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := key hA hA' hAc
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := key hB hB' hBc
  exact ⟨⟨a, b, ha, hb, extremes_greatest_le h ha hb⟩,
    ⟨a', b', ha', hb', extremes_least_le h ha' hb'⟩⟩

/-- **When the conventions hold** (Topkis, p. 106): if the set of feasible decisions is nonempty and
compact and profit is upper semicontinuous in the decision, then an optimal decision exists and the
set of optimal decisions is compact. -/
theorem claim_3_3_regularity {α : Type*} [TopologicalSpace α] {F : α → ℝ} {X : Set α}
    (hne : X.Nonempty) (hc : IsCompact X) (hF : UpperSemicontinuousOn F X) :
    (argmaxOn F X).Nonempty ∧ IsCompact (argmaxOn F X) :=
  extremes_argmax_compact hc hne hF

/-- An optimal decision gives the maximal profit. -/
theorem firm_isGreatest_iff {α : Type*} {F : α → ℝ} {X : Set α} :
    (argmaxOn F X).Nonempty ↔ ∃ m, IsGreatest (F '' X) m := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨F x, ⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, fun y hy => h ⟨y, hy, rfl⟩⟩

end Topkis.MatchingFirm
