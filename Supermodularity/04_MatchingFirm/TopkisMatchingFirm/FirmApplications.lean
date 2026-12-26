/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmVariablePrice
import TopkisSupermodularFunctions.LogSupermodular

/-!
# Applications: substitute products, production over time, price and quality

Topkis, *Supermodularity and Complementarity*, pp. 116-121.

* Example 3.3.6: price and quality when other firms sell substitute products.
* Example 3.3.8: price and technology over time, and the momentum property.
* The remark of p. 120 on Milgrom and Shannon (1994): with a production cost that depends only on
  the level of production, a log-supermodular demand is enough for the optimal price to increase,
  and the operating profit need not increase with the level of production.
* Example 3.3.10: price and quality of a single product.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### Example 3.3.6: substitute products -/

variable {τ : Type*} [Lattice τ] (c : ℝ) (μ : ℝ → ℝ → τ → ℝ) (P Q : Set ℝ) (R : Set τ) in
/-- The hypotheses of **Example 3.3.6** (Topkis, p. 116) on the demand `μ(p, q, ρ)` at the price
`p`, the quality `q` and the prices `ρ` of the substitute products: increasing in `q` and in `ρ`,
supermodular in `(p, q)`, and with increasing differences in `((p, q), ρ)`. The prices `p` are at
least the unit cost `c`. -/
structure SubstituteProducts : Prop where
  price_ge : ∀ p ∈ P, c ≤ p
  mono_quality : ∀ p ∈ P, ∀ ρ ∈ R, MonotoneOn (fun q => μ p q ρ) Q
  mono_others : ∀ p ∈ P, ∀ q ∈ Q, MonotoneOn (fun ρ => μ p q ρ) R
  super : ∀ ρ ∈ R, SupermodularOn (fun y : ℝ × ℝ => μ y.1 y.2 ρ) (P ×ˢ Q)
  increasing_diff : IncreasingDiffOn (fun (y : ℝ × ℝ) ρ => μ y.1 y.2 ρ) ((P ×ˢ Q) ×ˢ R)

/-- **Example 3.3.6** (Topkis, p. 116): the optimal price and quality `(p, q)` increase with the
prices `ρ` of the substitute products, and with the sets of feasible prices and qualities. The cost
`k(q)` of quality is arbitrary. -/
theorem example_3_3_6 {τ : Type*} [Lattice τ] {c : ℝ} {μ : ℝ → ℝ → τ → ℝ} {k : ℝ → ℝ} {P Q : Set ℝ}
    {R : Set τ} (h : SubstituteProducts c μ P Q R) {P₁ P₂ Q₁ Q₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) (hQ₁ : Q₁ ⊆ Q) (hQ₂ : Q₂ ⊆ Q) (hQ : InducedLE Q₁ Q₂)
    {ρ₁ ρ₂ : τ} (h₁ : ρ₁ ∈ R) (h₂ : ρ₂ ∈ R) (h12 : ρ₁ ≤ ρ₂) :
    InducedLE
      (argmaxOn (fun y : ℝ × ℝ => profitVariablePrice c μ (fun q _ => k q) y.1 y.2 ρ₁) (P₁ ×ˢ Q₁))
      (argmaxOn (fun y : ℝ × ℝ => profitVariablePrice c μ (fun q _ => k q) y.1 y.2 ρ₂)
        (P₂ ×ˢ Q₂)) := by
  have hs : ∀ S : Set ℝ, IsSublattice S := fun S => LinearOrder.isSublattice S
  refine theorem_3_3_3_c_price (hs Q) (fun R' hR' hc => ?_) hP₁ hP₂ hP hQ₁ hQ₂ hQ h₁ h₂ h12
  have h1 := (claim_3_3_chain_convention ((hs P).prod (hs Q))).2 ⟨h.super, h.increasing_diff⟩ R'
    hR' hc
  exact
    { price_ge := h.price_ge
      demand_mono := fun p hp y hy z hz hyz =>
        (h.mono_quality p hp _ (hR' hy.2) hy.1 hz.1 hyz.1).trans
          (h.mono_others p hp _ hz.1 (hR' hy.2) (hR' hz.2) hyz.2)
      demand_super := fun y hy z hz => h1 (x := ((y.1, y.2.1), y.2.2)) ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
        (y := ((z.1, z.2.1), z.2.2)) ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
      other_sub := submodularOn_iff.2 fun y _ z _ =>
        ((example_2_6_2_a k Set.univ).2 (Set.mem_univ y.1) (Set.mem_univ z.1) |>
          fun h => by simp only [Prod.fst_sup, Prod.fst_inf]; linarith) }

/-- **An instance of Example 3.3.6**, with one substitute product: demand
`10 - 2 p + p q + ρ (p + q) / 4` for prices in `[1, 2]`, and `q` and `ρ` in `[0, 1]`. -/
theorem example_3_3_6_instance :
    SubstituteProducts 1 (fun p q ρ : ℝ => 10 - 2 * p + p * q + ρ * (p + q) / 4) (Set.Icc 1 2)
      (Set.Icc 0 1) (Set.Icc 0 1) where
  price_ge p hp := hp.1
  mono_quality p hp ρ hρ q _ r _ h := by
    simp only
    nlinarith [mul_nonneg (zero_le_one.trans hp.1) (sub_nonneg.2 h),
      mul_nonneg hρ.1 (sub_nonneg.2 h)]
  mono_others p hp q hq ρ _ σ _ h := by
    simp only
    nlinarith [mul_nonneg (add_nonneg (zero_le_one.trans hp.1) hq.1) (sub_nonneg.2 h)]
  super ρ _ := by
    rintro ⟨p, q⟩ - ⟨r, s⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    rcases le_total p r with h | h <;> rcases le_total q s with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  increasing_diff := by
    rintro ⟨p, q⟩ ⟨r, s⟩ ρ σ ⟨h1, h2⟩ h3 - - - -
    simp only at *
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]

/-! ### Example 3.3.8: technology and knowledge over time -/

/-- The profit of **Example 3.3.8** (Topkis, p. 118) in one period: the price `p`, the technology
`θ`, the knowledge `η` and the previous technology `ϑ`. -/
def technologyProfit (μ : ℝ → ℝ) (c k : ℝ → ℝ → ℝ → ℝ) (p θ : ℝ) (s : ℝ × ℝ) : ℝ :=
  p * μ p - c (μ p) θ s.1 - k θ s.1 s.2

/-- The profit of Example 3.3.8 is the profit (3.3.7) of Example 3.3.7. -/
theorem example_3_3_8_profit (μ : ℝ → ℝ) (c k : ℝ → ℝ → ℝ → ℝ) (p θ : ℝ) (s : ℝ × ℝ) :
    technologyProfit μ c k p θ s =
      profitPriceDemand μ (fun z θ s => c z θ s.1) (fun θ s => k θ s.1 s.2) p θ s := rfl

variable (μ : ℝ → ℝ) (c k : ℝ → ℝ → ℝ → ℝ) (Z P Θ : Set ℝ) (S : Set (ℝ × ℝ)) in
/-- The hypotheses of **Example 3.3.8** (Topkis, p. 118): demand is decreasing in the price, the
production cost `c(z, θ, η)` is submodular, and the cost `k(θ, η, ϑ)` of technology has decreasing
differences in `(θ, (η, ϑ))`. The set `S` contains the parameters `(η, ϑ)`. -/
structure TechnologyConditions : Prop where
  demand_mem : ∀ p ∈ P, μ p ∈ Z
  demand_anti : AntitoneOn μ P
  cost_sub : SubmodularOn (fun q : ℝ × ℝ × ℝ => c q.1 q.2.1 q.2.2) (Z ×ˢ Θ ×ˢ (Prod.fst '' S))
  other_diff : DecreasingDiffOn (fun θ (s : ℝ × ℝ) => k θ s.1 s.2) (Θ ×ˢ S)

/-- **Example 3.3.8, one period** (Topkis, p. 118): the optimal price decreases and the optimal
technology increases with the knowledge `η`, with the previous technology `ϑ`, and with the set of
feasible technologies. That is, the set of optimal `(-p, θ)` is increasing; it also increases with
the set of the feasible `-p`. -/
theorem example_3_3_8 {μ : ℝ → ℝ} {c k : ℝ → ℝ → ℝ → ℝ} {Z P Θ : Set ℝ} {S : Set (ℝ × ℝ)}
    (h : TechnologyConditions μ c k Z P Θ S) {P₁ P₂ Θ₁ Θ₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P)
    (hP : InducedLE (-P₁) (-P₂)) (hΘ₁ : Θ₁ ⊆ Θ) (hΘ₂ : Θ₂ ⊆ Θ) (hΘ : InducedLE Θ₁ Θ₂)
    {s₁ s₂ : ℝ × ℝ} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h12 : s₁ ≤ s₂) :
    InducedLE (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2 s₁) ((-P₁) ×ˢ Θ₁))
      (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2 s₂) ((-P₂) ×ˢ Θ₂)) := by
  refine problems_inducedLE (firm_inducedLE_prod hP hΘ) ?_
  rintro ⟨u, a⟩ ⟨hu, ha⟩ ⟨v, b⟩ ⟨hv, hb⟩
  simp only at hu ha hv hb
  have hu' : -u ∈ P := hP₁ hu
  have hv' : -v ∈ P := hP₂ hv
  have h3 := submodularOn_iff.1 h.cost_sub (x := (μ (-u), a, s₁.1))
    ⟨h.demand_mem _ hu', hΘ₁ ha, ⟨s₁, h₁, rfl⟩⟩ (y := (μ (-v), b, s₂.1))
    ⟨h.demand_mem _ hv', hΘ₂ hb, ⟨s₂, h₂, rfl⟩⟩
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_right.2 h12.1, inf_eq_left.2 h12.1] at h3
  have h4 : k (a ⊓ b) s₁.1 s₁.2 + k (a ⊔ b) s₂.1 s₂.2 ≤ k a s₁.1 s₁.2 + k b s₂.1 s₂.2 := by
    rcases le_total a b with h5 | h5
    · rw [sup_eq_right.2 h5, inf_eq_left.2 h5]
    · rw [sup_eq_left.2 h5, inf_eq_right.2 h5]
      have := decreasingDiffOn_iff.1 h.other_diff h5 h12 ⟨hΘ₂ hb, h₁⟩ ⟨hΘ₁ ha, h₁⟩ ⟨hΘ₂ hb, h₂⟩
        ⟨hΘ₁ ha, h₂⟩
      linarith
  have key : technologyProfit μ c k (-u) a s₁ + technologyProfit μ c k (-v) b s₂ ≤
      technologyProfit μ c k (-(u ⊓ v)) (a ⊓ b) s₁ +
        technologyProfit μ c k (-(u ⊔ v)) (a ⊔ b) s₂ := by
    simp only [technologyProfit]
    rcases le_total u v with h5 | h5
    · have h6 := h.demand_anti hv' hu' (neg_le_neg h5)
      rw [sup_eq_right.2 h6, inf_eq_left.2 h6] at h3
      rw [sup_eq_right.2 h5, inf_eq_left.2 h5]
      linarith
    · have h6 := h.demand_anti hu' hv' (neg_le_neg h5)
      rw [sup_eq_left.2 h6, inf_eq_right.2 h6] at h3
      rw [sup_eq_left.2 h5, inf_eq_right.2 h5]
      linarith
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  exact ⟨fun h5 => by linarith, fun h5 => by linarith⟩

/-- **The momentum property** (Topkis, p. 118), from the monotonicity of the chosen decisions. In
period `n` the parameters are `(η n, ϑ n)`, the decisions are `(p n, θ n)`; the previous technology
is `ϑ (n + 1) = θ n` and knowledge is `η (n + 1) = g(η n, θ n, p n)`, with `g` increasing in
`(η, θ, -p)`. -/
theorem momentum_of_monotone {p θ η ϑ : ℕ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ ⦃a a' b b' r r'⦄, a ≤ a' → b ≤ b' → r' ≤ r → g a b r ≤ g a' b' r')
    (hη : ∀ n, η (n + 1) = g (η n) (θ n) (p n)) (hϑ : ∀ n, ϑ (n + 1) = θ n)
    (hmono : ∀ n, η n ≤ η (n + 1) → ϑ n ≤ ϑ (n + 1) → p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1)) {n₀ : ℕ}
    (h1 : η n₀ ≤ η (n₀ + 1)) (h2 : ϑ n₀ ≤ ϑ (n₀ + 1)) :
    ∀ n, n₀ ≤ n → p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1) ∧ η n ≤ η (n + 1) ∧ ϑ n ≤ ϑ (n + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h3, h4⟩ := hmono n₀ h1 h2
    exact ⟨h3, h4, h1, h2⟩
  | succ n _ ih =>
    obtain ⟨h3, h4, h5, h6⟩ := ih
    have h7 : η (n + 1) ≤ η (n + 1 + 1) := by
      rw [hη (n + 1), hη n, ← hη n]
      calc η (n + 1) = g (η n) (θ n) (p n) := hη n
        _ ≤ _ := hg h5 h4 h3
    have h8 : ϑ (n + 1) ≤ ϑ (n + 1 + 1) := by
      rw [hϑ (n + 1), hϑ n]
      exact h4
    obtain ⟨h9, h10⟩ := hmono (n + 1) h7 h8
    exact ⟨h9, h10, h7, h8⟩

/-- **Example 3.3.8, the momentum property** (Topkis, p. 118). Each period has a unique optimal
solution. If from one period to the next knowledge and the previous technology have increased once,
then from then on the price decreases, and technology, knowledge, the previous technology, and sales
increase, from each period to the next. -/
theorem example_3_3_8_momentum {μ : ℝ → ℝ} {c k : ℝ → ℝ → ℝ → ℝ} {Z P Θ : Set ℝ} {S : Set (ℝ × ℝ)}
    (h : TechnologyConditions μ c k Z P Θ S) {p θ η ϑ : ℕ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ ⦃a a' b b' r r'⦄, a ≤ a' → b ≤ b' → r' ≤ r → g a b r ≤ g a' b' r')
    (hS : ∀ n, (η n, ϑ n) ∈ S) (hη : ∀ n, η (n + 1) = g (η n) (θ n) (p n))
    (hϑ : ∀ n, ϑ (n + 1) = θ n)
    (hopt : ∀ n, argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2 (η n, ϑ n))
      ((-P) ×ˢ Θ) = {(-p n, θ n)}) {n₀ : ℕ}
    (h1 : η n₀ ≤ η (n₀ + 1)) (h2 : ϑ n₀ ≤ ϑ (n₀ + 1)) :
    ∀ n, n₀ ≤ n → (p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1) ∧ η n ≤ η (n + 1) ∧ ϑ n ≤ ϑ (n + 1)) ∧
      μ (p n) ≤ μ (p (n + 1)) := by
  have hself : ∀ A : Set ℝ, InducedLE A A := fun A =>
    inducedLE_self_iff.2 (LinearOrder.isSublattice A)
  have h3 := momentum_of_monotone hg hη hϑ (fun n h3 h4 => by
    have h5 := example_3_3_8 h subset_rfl subset_rfl (hself _) subset_rfl subset_rfl (hself _)
      (hS n) (hS (n + 1)) ⟨h3, h4⟩
    rw [hopt, hopt, claim_2_4_singleton] at h5
    exact ⟨neg_le_neg_iff.1 h5.1, h5.2⟩) h1 h2
  have hp : ∀ n, p n ∈ P := fun n => by
    have h4 : (-p n, θ n) ∈ argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2
        (η n, ϑ n)) ((-P) ×ˢ Θ) := by
      rw [hopt n]
      exact Set.mem_singleton _
    have h5 : - -p n ∈ P := h4.1.1
    rwa [neg_neg] at h5
  exact fun n hn => ⟨h3 n hn, h.demand_anti (hp _) (hp _) (h3 n hn).1⟩

/-- **The momentum property without uniqueness** (Topkis, p. 118, the remark in parentheses): it is
enough that in each period the firm selects the greatest optimal `(-p, θ)`, or in each period the
least one. -/
theorem example_3_3_8_momentum_selection {μ : ℝ → ℝ} {c k : ℝ → ℝ → ℝ → ℝ} {Z P Θ : Set ℝ}
    {S : Set (ℝ × ℝ)} (h : TechnologyConditions μ c k Z P Θ S) {p θ η ϑ : ℕ → ℝ}
    {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ ⦃a a' b b' r r'⦄, a ≤ a' → b ≤ b' → r' ≤ r → g a b r ≤ g a' b' r')
    (hS : ∀ n, (η n, ϑ n) ∈ S) (hη : ∀ n, η (n + 1) = g (η n) (θ n) (p n))
    (hϑ : ∀ n, ϑ (n + 1) = θ n)
    (hopt : (∀ n, IsGreatest (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2
        (η n, ϑ n)) ((-P) ×ˢ Θ)) (-p n, θ n)) ∨
      ∀ n, IsLeast (argmaxOn (fun y : ℝ × ℝ => technologyProfit μ c k (-y.1) y.2
        (η n, ϑ n)) ((-P) ×ˢ Θ)) (-p n, θ n)) {n₀ : ℕ}
    (h1 : η n₀ ≤ η (n₀ + 1)) (h2 : ϑ n₀ ≤ ϑ (n₀ + 1)) :
    ∀ n, n₀ ≤ n → p (n + 1) ≤ p n ∧ θ n ≤ θ (n + 1) ∧ η n ≤ η (n + 1) ∧ ϑ n ≤ ϑ (n + 1) := by
  have hself : ∀ A : Set ℝ, InducedLE A A := fun A =>
    inducedLE_self_iff.2 (LinearOrder.isSublattice A)
  refine momentum_of_monotone hg hη hϑ (fun n h3 h4 => ?_) h1 h2
  have h5 := example_3_3_8 h subset_rfl subset_rfl (hself _) subset_rfl subset_rfl (hself _)
    (hS n) (hS (n + 1)) ⟨h3, h4⟩
  have h6 : (-p n, θ n) ≤ (-p (n + 1), θ (n + 1)) := by
    rcases hopt with h6 | h6
    · exact extremes_greatest_le h5 (h6 n) (h6 (n + 1))
    · exact extremes_least_le h5 (h6 n) (h6 (n + 1))
  exact ⟨neg_le_neg_iff.1 h6.1, h6.2⟩

/-- **An instance of Example 3.3.8**: demand `4 - p` for prices in `[0, 4]`, production cost
`z - θ η`, cost of technology `θ² - θ ϑ` for `θ ≥ 0`. -/
theorem example_3_3_8_instance :
    TechnologyConditions (fun p => 4 - p) (fun z θ η => z - θ * η) (fun θ _ ϑ => θ ^ 2 - θ * ϑ)
      (Set.Ici 0) (Set.Icc 0 4) (Set.Ici 0) (Set.Ici 0 ×ˢ Set.Ici 0) where
  demand_mem p hp := by
    simp only [Set.mem_Ici]
    linarith [hp.2]
  demand_anti p _ r _ h := by
    simp only
    linarith
  cost_sub := by
    rw [submodularOn_iff]
    rintro ⟨z, a, s⟩ - ⟨w, b, t⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    have h0 := max_add_min z w
    rcases le_total a b with h | h <;> rcases le_total s t with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  other_diff := by
    rw [decreasingDiffOn_iff]
    rintro a b ⟨s, s'⟩ ⟨t, t'⟩ h ⟨-, h'⟩ - - - -
    simp only at *
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- The knowledge and the previous technology in the path of
`example_3_3_8_momentum_instance`. -/
noncomputable def momentumPath (n : ℕ) : ℝ × ℝ :=
  Nat.rec (1, 0) (fun _ s => (s.1 + (s.1 + s.2) / 2, (s.1 + s.2) / 2)) n

/-- **A path that satisfies the hypotheses of the momentum property**, for the data of
`example_3_3_8_instance` and knowledge `g(η, θ, p) = η + θ`: the unique optimum is `p = 5/2` and
`θ = (η + ϑ) / 2`, and the path starts at `η = 1` and `ϑ = 0`. -/
theorem example_3_3_8_momentum_instance :
    (∀ n, momentumPath n ∈ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ∧
      (∀ n, argmaxOn (fun y : ℝ × ℝ => technologyProfit (fun p => 4 - p) (fun z θ η => z - θ * η)
        (fun θ _ ϑ => θ ^ 2 - θ * ϑ) (-y.1) y.2 (momentumPath n)) ((-Set.Icc 0 4) ×ˢ Set.Ici 0) =
          {(-(5 / 2), ((momentumPath n).1 + (momentumPath n).2) / 2)}) ∧
      (∀ n, (momentumPath (n + 1)).1 =
        (momentumPath n).1 + ((momentumPath n).1 + (momentumPath n).2) / 2) ∧
      (∀ n, (momentumPath (n + 1)).2 = ((momentumPath n).1 + (momentumPath n).2) / 2) ∧
      (momentumPath 0).1 < (momentumPath 1).1 ∧ (momentumPath 0).2 < (momentumPath 1).2 := by
  have h0 : ∀ n, 0 ≤ (momentumPath n).1 ∧ 0 ≤ (momentumPath n).2 := by
    intro n
    induction n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      exact ⟨by change 0 ≤ (momentumPath n).1 + ((momentumPath n).1 + (momentumPath n).2) / 2
                linarith,
        by change 0 ≤ ((momentumPath n).1 + (momentumPath n).2) / 2
           linarith⟩
  refine ⟨h0, fun n => ?_, fun n => rfl, fun n => rfl, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h0 n
    generalize (momentumPath n) = s at h1 h2 ⊢
    have hid : ∀ y : ℝ × ℝ, technologyProfit (fun p => 4 - p) (fun z θ η => z - θ * η)
        (fun θ _ ϑ => θ ^ 2 - θ * ϑ) (-y.1) y.2 s =
          9 / 4 + ((s.1 + s.2) / 2) ^ 2 - (y.1 + 5 / 2) ^ 2 - (y.2 - (s.1 + s.2) / 2) ^ 2 := by
      intro y
      simp only [technologyProfit]
      ring
    have hm : ((-(5 / 2), (s.1 + s.2) / 2) : ℝ × ℝ) ∈ (-Set.Icc (0 : ℝ) 4) ×ˢ Set.Ici (0 : ℝ) := by
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_neg, neg_neg]
        constructor <;> norm_num
      · simp only [Set.mem_Ici]
        linarith
    ext y
    simp only [mem_argmaxOn, hid, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h3⟩
      have h4 := h3 _ hm
      simp only [neg_add_cancel, sub_self] at h4
      have h5 : (y.1 + 5 / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y.1 + 5 / 2), sq_nonneg (y.2 - (s.1 + s.2) / 2)]
      have h6 : (y.2 - (s.1 + s.2) / 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y.1 + 5 / 2), sq_nonneg (y.2 - (s.1 + s.2) / 2)]
      have h7 := pow_eq_zero_iff (two_ne_zero) |>.1 h5
      have h8 := pow_eq_zero_iff (two_ne_zero) |>.1 h6
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    · rintro rfl
      refine ⟨hm, fun z _ => ?_⟩
      simp only [neg_add_cancel, sub_self]
      nlinarith [sq_nonneg (z.1 + 5 / 2), sq_nonneg (z.2 - (s.1 + s.2) / 2)]
  · change (1 : ℝ) < 1 + (1 + 0) / 2
    norm_num
  · change (0 : ℝ) < (1 + 0) / 2
    norm_num

/-! ### The remark on Milgrom and Shannon -/

/-- For a convex cost, the comparison of two prices passes from the demands `b ≤ a` (at the high
price `H` and at the low price `L`) to demands `b' ≤ a'` that are larger, with a larger ratio
`b' / a'`. -/
theorem demand_single_crossing {Z : Set ℝ} {c : ℝ → ℝ} (hc : ConvexOn ℝ Z c) {H L a b a' b' : ℝ}
    (hHL : L < H) (hb : b ∈ Z) (ha : a ∈ Z) (hb' : b' ∈ Z) (ha' : a' ∈ Z) (h0 : 0 < a)
    (hba : b ≤ a) (hba' : b' ≤ a') (haa : a ≤ a') (hbb : b ≤ b') (hlog : b * a' ≤ b' * a) :
    (L * a - c a ≤ H * b - c b → L * a' - c a' ≤ H * b' - c b') ∧
      (L * a - c a < H * b - c b → L * a' - c a' < H * b' - c b') := by
  have h0' : 0 < a' := h0.trans_le haa
  rcases hba'.eq_or_lt with h1 | h1
  · rw [h1]
    have := mul_lt_mul_of_pos_right hHL h0'
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have h2 : b < a := by
    rcases hba.eq_or_lt with h2 | h2
    · rw [h2] at hlog
      nlinarith
    · exact h2
  have h3 := hc.secant_mono hb ha ha' h2.ne' (h2.trans_le haa).ne' haa
  have h4 := hc.secant_mono ha' hb hb' (h2.trans_le haa).ne h1.ne hbb
  set m := (c a - c b) / (a - b) with hm
  have h5 : c a - c b = m * (a - b) := by
    rw [hm, div_mul_cancel₀ _ (sub_pos.2 h2).ne']
  have h6 : (c b - c a') / (b - a') = (c a' - c b) / (a' - b) := by
    rw [← neg_sub (c a'), ← neg_sub a', neg_div_neg_eq]
  have h7 : (c b' - c a') / (b' - a') = (c a' - c b') / (a' - b') := by
    rw [← neg_sub (c a'), ← neg_sub a', neg_div_neg_eq]
  rw [h6, h7] at h4
  have h8 := (le_div_iff₀ (sub_pos.2 h1)).1 (h3.trans h4)
  have key : a' * (H * b - c b - (L * a - c a)) ≤ a * (H * b' - c b' - (L * a' - c a')) ∨
      0 < a * (H * b' - c b' - (L * a' - c a')) := by
    have h9 : a * ((H - m) * b' + (m - L) * a') ≤ a * (H * b' - c b' - (L * a' - c a')) :=
      mul_le_mul_of_nonneg_left (by linarith) h0.le
    rcases le_total m H with h10 | h10
    · left
      have h11 := mul_le_mul_of_nonneg_left hlog (sub_nonneg.2 h10)
      have h12 : a' * (H * b - c b - (L * a - c a)) =
          (H - m) * (b * a') + (m - L) * (a * a') := by
        linear_combination a' * h5
      rw [h12]
      nlinarith
    · right
      have h11 := mul_nonneg (sub_nonneg.2 h10) (sub_nonneg.2 hba')
      have h12 : 0 < a * ((H - L) * a') := mul_pos h0 (mul_pos (sub_pos.2 hHL) h0')
      have h13 : a * ((H - L) * a') ≤ a * ((H - m) * b' + (m - L) * a') :=
        mul_le_mul_of_nonneg_left (by linarith) h0.le
      linarith
  constructor
  · intro h9
    have h10 : 0 ≤ a * (H * b' - c b' - (L * a' - c a')) := by
      rcases key with h11 | h11
      · exact (mul_nonneg h0'.le (sub_nonneg.2 h9)).trans h11
      · exact h11.le
    linarith [nonneg_of_mul_nonneg_right h10 h0]
  · intro h9
    have h10 : 0 < a * (H * b' - c b' - (L * a' - c a')) := by
      rcases key with h11 | h11
      · exact (mul_pos h0' (sub_pos.2 h9)).trans_le h11
      · exact h11
    linarith [pos_of_mul_pos_right h10 h0.le]

/-- **The result of Milgrom and Shannon (1994) quoted on p. 120 of Topkis**: let demand `μ(p, y)` be
positive, decreasing in the price, increasing in `y` and log-supermodular in `(p, y)`, with `y` in a
chain, and let the production cost `c(z)` be a convex function of the level of production alone.
Then the set of optimal prices is increasing in `y` and in the set of prices. Unlike in
Theorem 3.3.5, `p z - c(z)` need not be increasing in `z`. -/
theorem claim_3_3_milgrom_shannon {β : Type*} [Lattice β] {μ : ℝ → β → ℝ} {c : ℝ → ℝ}
    {Z P : Set ℝ} {Y : Set β} (hμZ : ∀ p ∈ P, ∀ y ∈ Y, μ p y ∈ Z) (hc : ConvexOn ℝ Z c)
    (ha : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P) (hm : ∀ p ∈ P, MonotoneOn (μ p) Y)
    (hlog : LogSupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y)) (hY : IsSublattice Y)
    {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {y₁ y₂ : β}
    (h₁ : y₁ ∈ Y) (h₂ : y₂ ∈ Y) (h12 : y₁ ≤ y₂) :
    InducedLE (argmaxOn (fun p => p * μ p y₁ - c (μ p y₁)) P₁)
      (argmaxOn (fun p => p * μ p y₂ - c (μ p y₂)) P₂) := by
  refine problems_inducedLE hP fun p hp r hr => ?_
  rcases le_total p r with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · rw [inf_eq_right.2 h, sup_eq_left.2 h]
    rcases h.eq_or_lt with rfl | h
    · exact ⟨fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
    have hp := hP₁ hp
    have hr := hP₂ hr
    obtain ⟨hpos, h3⟩ :=
      (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice P).prod hY)).1 hlog
    have h4 := h3 (x := (p, y₁)) ⟨hp, h₁⟩ (y := (r, y₂)) ⟨hr, h₂⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h.le, inf_eq_right.2 h.le,
      sup_eq_right.2 h12, inf_eq_left.2 h12] at h4
    exact demand_single_crossing hc h (hμZ p hp y₁ h₁) (hμZ r hr y₁ h₁) (hμZ p hp y₂ h₂)
      (hμZ r hr y₂ h₂) (hpos (r, y₁) ⟨hr, h₁⟩) (ha y₁ h₁ hr hp h.le) (ha y₂ h₂ hr hp h.le)
      (hm r hr h₁ h₂ h12) (hm p hp h₁ h₂ h12) h4

/-- **Log-supermodularity is the weaker assumption** (Topkis, p. 120): a positive demand that is
decreasing in the price, increasing in `y` and supermodular in `(p, y)`, with `y` in a chain, is
log-supermodular in `(p, y)`. -/
theorem claim_3_3_log_weaker {β : Type*} [Lattice β] {μ : ℝ → β → ℝ} {P : Set ℝ} {Y : Set β}
    (hY : IsChain (· ≤ ·) Y) (hpos : ∀ p ∈ P, ∀ y ∈ Y, 0 < μ p y)
    (ha : ∀ y ∈ Y, AntitoneOn (fun p => μ p y) P) (hm : ∀ p ∈ P, MonotoneOn (μ p) Y)
    (hs : SupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y)) :
    LogSupermodularOn (fun q : ℝ × β => μ q.1 q.2) (P ×ˢ Y) := by
  refine (claim_2_6_logSupermodular_iff
    ((LinearOrder.isSublattice P).prod (firm_chain_isSublattice hY))).2
    ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
  have key : ∀ p ∈ P, ∀ r ∈ P, ∀ v ∈ Y, ∀ w ∈ Y, r ≤ p → v ≤ w →
      μ p v * μ r w ≤ μ p w * μ r v := by
    intro p hp r hr v hv w hw h h'
    have h1 := hs (x := (p, v)) ⟨hp, hv⟩ (y := (r, w)) ⟨hr, hw⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h'] at h1
    have h2 := hm p hp hv hw h'
    have h3 := ha w hw hr hp h
    simp only at h3
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (hpos p hp w hw).le (sub_nonneg.2 h1)]
  rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨r, w⟩ ⟨hr, hw⟩
  simp only at hp hv hr hw
  simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
  rcases le_total p r with h | h <;> rcases hY.total hv hw with h' | h' <;>
    simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
      sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h']
  · exact (mul_comm _ _).le
  · rw [mul_comm]
    exact key r hr p hp w hw v hv h h'
  · exact key p hp r hr v hv w hw h h'
  · exact le_rfl

/-- The converse of `claim_3_3_log_weaker` fails: on `{0, 1}²` the demand `(1 + y) / (1 + p)` is
positive, decreasing in `p`, increasing in `y` and log-supermodular, but not supermodular. -/
theorem claim_3_3_log_strictly_weaker :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + y) / (1 + p)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, AntitoneOn (fun p : ℝ => (1 + y) / (1 + p)) (Set.Icc 0 1)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun y : ℝ => (1 + y) / (1 + p)) (Set.Icc 0 1)) ∧
      LogSupermodularOn (fun q : ℝ × ℝ => (1 + q.2) / (1 + q.1)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ¬ SupermodularOn (fun q : ℝ × ℝ => (1 + q.2) / (1 + q.1)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hpos : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + y) / (1 + p) :=
    fun p hp y hy => div_pos (by linarith [hy.1]) (by linarith [hp.1])
  refine ⟨hpos, fun y hy p hp r _ h => ?_, fun p hp y _ z _ h => ?_, ?_, fun h => ?_⟩
  · exact div_le_div_of_nonneg_left (by linarith [hy.1]) (by linarith [hp.1]) (by linarith)
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith [hp.1])
  · refine (claim_2_6_logSupermodular_iff
      ((LinearOrder.isSublattice _).prod (LinearOrder.isSublattice _))).2
      ⟨fun q hq => hpos _ hq.1 _ hq.2, ?_⟩
    rintro ⟨p, v⟩ - ⟨r, w⟩ -
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk]
    apply le_of_eq
    rcases le_total p r with h | h <;> rcases le_total v w with h' | h' <;>
      simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
        sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
      ring
  · have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := h (x := (1, 0)) ⟨m1, m0⟩ (y := (0, 1)) ⟨m0, m1⟩
    simp only [Prod.mk_sup_mk, Prod.mk_inf_mk, sup_eq_left.2 (zero_le_one' ℝ),
      sup_eq_right.2 (zero_le_one' ℝ), inf_eq_left.2 (zero_le_one' ℝ),
      inf_eq_right.2 (zero_le_one' ℝ)] at h1
    norm_num at h1

/-! ### Example 3.3.10: price and quality -/

variable (μ c : ℝ → ℝ → ℝ) (Z P Q : Set ℝ) in
/-- The hypotheses of **Example 3.3.10** (Topkis, pp. 120-121) on the demand `μ(p, q)` at the price
`p` and the quality `q`, and on the production cost `c(z, q)`. -/
structure QualityConditions : Prop where
  convex_levels : Convex ℝ Z
  demand_mem : ∀ p ∈ P, ∀ q ∈ Q, μ p q ∈ Z
  demand_anti : ∀ q ∈ Q, AntitoneOn (fun p => μ p q) P
  demand_mono : ∀ p ∈ P, MonotoneOn (μ p) Q
  demand_super : SupermodularOn (fun y : ℝ × ℝ => μ y.1 y.2) (P ×ˢ Q)
  margin_mono : ∀ p ∈ P, ∀ q ∈ Q, MonotoneOn (fun z => p * z - c z q) Z
  cost_convex : ∀ q ∈ Q, ConvexOn ℝ Z fun z => c z q
  cost_super : SupermodularOn (fun y : ℝ × ℝ => c y.1 y.2) (Z ×ˢ Q)

/-- The model of Example 3.3.10 with a capital cost `k(q, t)` is a case of Example 3.3.9; there is
no decision `x`. -/
theorem QualityConditions.extraVariable {μ c : ℝ → ℝ → ℝ} {Z P Q T : Set ℝ} {k : ℝ → ℝ → ℝ}
    (h : QualityConditions μ c Z P Q)
    (hk : SubmodularOn (fun y : ℝ × ℝ => k y.1 y.2) (Q ×ˢ T)) :
    ExtraVariableConditions μ c (fun q (_ : Unit) t => k q t) Z P Q Set.univ T where
  chain := fun _ _ _ _ _ => le_total _ _
  convex_levels := h.convex_levels
  demand_mem := h.demand_mem
  demand_anti := h.demand_anti
  demand_mono := h.demand_mono
  demand_super := h.demand_super
  margin_mono := h.margin_mono
  cost_convex := h.cost_convex
  cost_super := h.cost_super
  other_sub := fun y hy z hz => hk (x := (y.1, y.2.2)) ⟨hy.1, hy.2.2⟩ (y := (z.1, z.2.2))
    ⟨hz.1, hz.2.2⟩

/-- **Example 3.3.10, third version** (Topkis, p. 121): if price and quality are decision variables,
and the capital cost `k(q, t)` of quality `q` at time `t` is submodular, then the set of optimal
`(p, q)` is increasing in time, and in the sets of prices and qualities. -/
theorem example_3_3_10_time {μ c : ℝ → ℝ → ℝ} {Z P Q T : Set ℝ} {k : ℝ → ℝ → ℝ}
    (h : QualityConditions μ c Z P Q) (hk : SubmodularOn (fun y : ℝ × ℝ => k y.1 y.2) (Q ×ˢ T))
    {P₁ P₂ Q₁ Q₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) (hQ₁ : Q₁ ⊆ Q)
    (hQ₂ : Q₂ ⊆ Q) (hQ : InducedLE Q₁ Q₂) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun d : ℝ × ℝ => d.1 * μ d.1 d.2 - c (μ d.1 d.2) d.2 - k d.2 t₁)
        (P₁ ×ˢ Q₁))
      (argmaxOn (fun d : ℝ × ℝ => d.1 * μ d.1 d.2 - c (μ d.1 d.2) d.2 - k d.2 t₂)
        (P₂ ×ˢ Q₂)) :=
  firm_statics_argmax (X := P ×ˢ Q) (T := T)
    (F := fun (d : ℝ × ℝ) t => d.1 * μ d.1 d.2 - c (μ d.1 d.2) d.2 - k d.2 t)
    (fun y hy z hz => theorem_3_3_5_a (h.extraVariable hk) (x := (y.1.1, y.1.2, (), y.2))
      ⟨hy.1.1, hy.1.2, trivial, hy.2⟩ (y := (z.1.1, z.1.2, (), z.2))
      ⟨hz.1.1, hz.1.2, trivial, hz.2⟩)
    (Set.prod_mono hP₁ hQ₁) (Set.prod_mono hP₂ hQ₂) (firm_inducedLE_prod hP hQ) ht₁ ht₂ ht

/-- **Example 3.3.10, first version** (Topkis, p. 121): if quality is a parameter, the set of
optimal prices is increasing in the quality, and in the set of prices. -/
theorem example_3_3_10_price {μ c : ℝ → ℝ → ℝ} {Z P Q : Set ℝ} (h : QualityConditions μ c Z P Q)
    {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P) (hP₂ : P₂ ⊆ P) (hP : InducedLE P₁ P₂) {q₁ q₂ : ℝ}
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq : q₁ ≤ q₂) :
    InducedLE (argmaxOn (fun p => p * μ p q₁ - c (μ p q₁) q₁) P₁)
      (argmaxOn (fun p => p * μ p q₂ - c (μ p q₂) q₂) P₂) := by
  have h1 := theorem_3_3_5_a (h.extraVariable (k := fun _ _ => 0) (T := {0}) fun _ _ _ _ => le_rfl)
  refine firm_statics_argmax (X := P) (T := Q) (F := fun p q => p * μ p q - c (μ p q) q)
    (fun y hy z hz => ?_) hP₁ hP₂ hP hq₁ hq₂ hq
  have h2 := h1 (x := (y.1, y.2, (), 0)) ⟨hy.1, hy.2, trivial, rfl⟩ (y := (z.1, z.2, (), 0))
    ⟨hz.1, hz.2, trivial, rfl⟩
  simpa [profitExtraVariable] using h2

/-- **Example 3.3.10, second version** (Topkis, p. 121): if the price is a parameter, the set of
optimal qualities is increasing in the price, and in the set of qualities. -/
theorem example_3_3_10_quality {μ c : ℝ → ℝ → ℝ} {Z P Q : Set ℝ} (h : QualityConditions μ c Z P Q)
    {Q₁ Q₂ : Set ℝ} (hQ₁ : Q₁ ⊆ Q) (hQ₂ : Q₂ ⊆ Q) (hQ : InducedLE Q₁ Q₂) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp : p₁ ≤ p₂) :
    InducedLE (argmaxOn (fun q => p₁ * μ p₁ q - c (μ p₁ q) q) Q₁)
      (argmaxOn (fun q => p₂ * μ p₂ q - c (μ p₂ q) q) Q₂) := by
  have h1 := theorem_3_3_5_a (h.extraVariable (k := fun _ _ => 0) (T := {0}) fun _ _ _ _ => le_rfl)
  refine firm_statics_argmax (X := Q) (T := P) (F := fun q p => p * μ p q - c (μ p q) q)
    (fun y hy z hz => ?_) hQ₁ hQ₂ hQ hp₁ hp₂ hp
  have h2 := h1 (x := (y.2, y.1, (), 0)) ⟨hy.2, hy.1, trivial, rfl⟩ (y := (z.2, z.1, (), 0))
    ⟨hz.2, hz.1, trivial, rfl⟩
  simpa [profitExtraVariable] using h2

/-- **An instance of Example 3.3.10**: the data of `extraVariable_instance`. -/
theorem example_3_3_10_instance :
    QualityConditions (fun p q => 5 - p + q) (fun z q => z ^ 2 / 4 + q * z) (Set.Icc 1 3)
      (Set.Icc 3 4) (Set.Icc 0 1) :=
  let h := extraVariable_instance
  ⟨h.convex_levels, h.demand_mem, h.demand_anti, h.demand_mono, h.demand_super, h.margin_mono,
    h.cost_convex, h.cost_super⟩

end Topkis.MatchingFirm
