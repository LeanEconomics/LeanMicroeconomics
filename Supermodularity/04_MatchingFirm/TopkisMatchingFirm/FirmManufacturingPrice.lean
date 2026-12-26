/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TopkisMatchingFirm.FirmManufacturing
import TopkisMatchingFirm.ProfitPriceChoice

/-!
# The manufacturing firm with price as a decision: Example 3.3.4 and Corollary 3.3.2

Topkis, *Supermodularity and Complementarity*, pp. 112-115; a version of the model of Milgrom and
Roberts (1990b), with the unit production cost `c` in place of the technology `θ`.

The variables other than the price `p`, after the changes of sign on p. 113, are the coordinates of
a vector `v : Fin 14 → ℝ`, in the order of the book:

`v = (η, q, α, σ, -c, γ, -r, -a, -b, -s, -w, -d, -e, τ)`.

The variable `u = -p` is separate. Any subset `I` of the coordinates of `v` can be decision
variables. So the two cases of the book, where `-c` is a parameter or a decision variable, are the
cases `4 ∉ I` and `4 ∈ I` of the same statements.

* `PrintedPricingConditions`: the hypotheses that the book states.
* `PricingConditions`: these, and the existence of an optimal price above the full unit cost
  `c + ρ r + h / γ`, for each value of this cost in a convex set. The book requires only a price
  above `c`; `corollary_3_3_2_a_printed_false` shows that this is not enough.
* `corollary_3_3_2_a` to `corollary_3_3_2_e`, and `pricing_instance`.
-/

namespace Topkis.MatchingFirm

open Topkis.Lattices Topkis.SupermodularFunctions Topkis.ComparativeStatics
open scoped Pointwise

/-! ### The model -/

/-- The data of **Example 3.3.4** (Topkis, pp. 112-113): the base demand `ν(p, η, q, α, σ, τ)`, the
shrinkage function `δ(z, τ)`, the time `ω(η, c, γ, r)` to manufacture an order, the capital cost
`κ(η, c, r, a, b, s, w, d, e, τ)`, the cost `ψ(σ, τ)` of servicing the market, the repair cost `ρ`
and the holding cost `h`. -/
structure PricingModel where
  ν : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  δ : ℝ → ℝ → ℝ
  ω : ℝ → ℝ → ℝ → ℝ → ℝ
  κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  ψ : ℝ → ℝ → ℝ
  ρ : ℝ
  h : ℝ

/-- **The profit function of Example 3.3.4** (Topkis, p. 113), in the original variables. -/
noncomputable def pricingProfit (M : PricingModel) (p η q α σ c γ r a b s w d e τ : ℝ) : ℝ :=
  p * (M.ν p η q α σ τ * M.δ (a + M.ω η c γ r + b) τ) -
    (c + M.ρ * r + M.h / γ) * (M.ν p η q α σ τ * M.δ (a + M.ω η c γ r + b) τ) -
    γ * (s + w) - q * (d + e) - M.κ η c r a b s w d e τ - α - M.ψ σ τ

/-- The profit as a function of `u = -p` and of the vector
`v = (η, q, α, σ, -c, γ, -r, -a, -b, -s, -w, -d, -e, τ)`. -/
noncomputable def pricingValue (M : PricingModel) (u : ℝ) (v : Fin 14 → ℝ) : ℝ :=
  pricingProfit M (-u) (v 0) (v 1) (v 2) (v 3) (-v 4) (v 5) (-v 6) (-v 7) (-v 8) (-v 9) (-v 10)
    (-v 11) (-v 12) (v 13)

/-- The base demand as a function of `u = -p` and `v`. -/
def pricingDemand (M : PricingModel) (u : ℝ) (v : Fin 14 → ℝ) : ℝ :=
  M.ν (-u) (v 0) (v 1) (v 2) (v 3) (v 13)

/-- The negative of the full unit cost, `-(c + ρ r + h / γ)`, as a function of `v`. -/
noncomputable def pricingCost (M : PricingModel) (v : Fin 14 → ℝ) : ℝ :=
  -(-v 4 + M.ρ * -v 6 + M.h / v 5)

/-- The shrinkage factor as a function of `v`. -/
def pricingShrinkage (M : PricingModel) (v : Fin 14 → ℝ) : ℝ :=
  M.δ (-v 7 + M.ω (v 0) (-v 4) (v 5) (-v 6) + -v 8) (v 13)

/-- The costs that do not depend on the level of production, as a function of `v`. -/
def pricingFixed (M : PricingModel) (v : Fin 14 → ℝ) : ℝ :=
  v 5 * (-v 9 + -v 10) + v 1 * (-v 11 + -v 12) +
    M.κ (v 0) (-v 4) (-v 6) (-v 7) (-v 8) (-v 9) (-v 10) (-v 11) (-v 12) (v 13) + v 2 +
    M.ψ (v 3) (v 13)

/-- The profit is the margin on the base demand times the shrinkage factor, minus the fixed
costs. -/
theorem pricingValue_eq (M : PricingModel) (u : ℝ) (v : Fin 14 → ℝ) :
    pricingValue M u v =
      priceMargin (pricingDemand M) u (pricingCost M v) v * pricingShrinkage M v -
        pricingFixed M v := by
  simp only [pricingValue, pricingProfit, priceMargin, pricingDemand, pricingCost,
    pricingShrinkage, pricingFixed]
  ring

/-! ### The hypotheses -/

variable (M : PricingModel) (P D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses that the book states for **Corollary 3.3.2** (Topkis, p. 114), on the set `V` of
vectors, with a price above the unit production cost `c` as in Example 3.3.3, and with the signs of
`ρ`, `h` and `γ`. The convex set `D` contains the delays. -/
structure PrintedPricingConditions : Prop where
  shrink : ShrinkageConditions M.δ (fun v => M.ω (v 0) (-v 4) (v 5) (-v 6)) D V
  delta_pos : ∀ z ∈ D, ∀ v ∈ V, 0 < M.δ z (v 13)
  demand_mono : ∀ u ∈ -P, MonotoneOn (pricingDemand M u) V
  demand_log : LogSupermodularOn (fun q : ℝ × (Fin 14 → ℝ) => pricingDemand M q.1 q.2) ((-P) ×ˢ V)
  price_above : ∀ v ∈ V, ∃ p ∈ P, -v 4 < p
  kappa_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.κ (v 0) (-v 4) (-v 6) (-v 7) (-v 8) (-v 9)
    (-v 10) (-v 11) (-v 12) (v 13)) V
  psi_sub : SubmodularOn (fun v : Fin 14 → ℝ => M.ψ (v 3) (v 13)) V
  repair_nonneg : 0 ≤ M.ρ
  holding_nonneg : 0 ≤ M.h
  setups_pos : ∀ v ∈ V, 0 < v 5

variable (M : PricingModel) (P K D : Set ℝ) (V : Set (Fin 14 → ℝ)) in
/-- The hypotheses for **Corollary 3.3.2** (Topkis, p. 114) as proved here. The convex set `K`
contains the negatives of the full unit costs `c + ρ r + h / γ`; for each cost in it there is a
price above the cost, and an optimal price exists (the convention of p. 106). -/
structure PricingConditions : Prop where
  printed : PrintedPricingConditions M P D V
  convex_costs : Convex ℝ K
  cost_mem : ∀ v ∈ V, pricingCost M v ∈ K
  exists_price : ∀ d ∈ K, ∃ u ∈ -P, u < d
  attained : ∀ d ∈ K, ∀ v ∈ V, ∃ u ∈ -P, ∀ r ∈ -P,
    priceMargin (pricingDemand M) r d v ≤ priceMargin (pricingDemand M) u d v

/-- The printed hypotheses pass to subsets. -/
theorem PrintedPricingConditions.mono {M : PricingModel} {P D : Set ℝ} {V V' : Set (Fin 14 → ℝ)}
    (h : PrintedPricingConditions M P D V) (hV : V' ⊆ V) : PrintedPricingConditions M P D V' where
  shrink := h.shrink.mono hV
  delta_pos z hz v hv := h.delta_pos z hz v (hV hv)
  demand_mono u hu := (h.demand_mono u hu).mono hV
  demand_log := ⟨fun q hq => h.demand_log.1 q ⟨hq.1, hV hq.2⟩,
    h.demand_log.2.mono (Set.prod_mono_right hV)⟩
  price_above v hv := h.price_above v (hV hv)
  kappa_sub := h.kappa_sub.mono hV
  psi_sub := h.psi_sub.mono hV
  repair_nonneg := h.repair_nonneg
  holding_nonneg := h.holding_nonneg
  setups_pos v hv := h.setups_pos v (hV hv)

/-- The hypotheses of Corollary 3.3.2 pass to subsets. -/
theorem PricingConditions.mono {M : PricingModel} {P K D : Set ℝ} {V V' : Set (Fin 14 → ℝ)}
    (h : PricingConditions M P K D V) (hV : V' ⊆ V) : PricingConditions M P K D V' where
  printed := h.printed.mono hV
  convex_costs := h.convex_costs
  cost_mem v hv := h.cost_mem v (hV hv)
  exists_price := h.exists_price
  attained d hd v hv := h.attained d hd v (hV hv)

/-- For each vector there is an optimal price. -/
theorem PricingConditions.exists_optimal {M : PricingModel} {P K D : Set ℝ}
    {V : Set (Fin 14 → ℝ)} (h : PricingConditions M P K D V) {v : Fin 14 → ℝ} (hv : v ∈ V) :
    ∃ u ∈ -P, ∀ r ∈ -P, pricingValue M r v ≤ pricingValue M u v := by
  obtain ⟨u, hu, ho⟩ := h.attained _ (h.cost_mem v hv) v hv
  refine ⟨u, hu, fun r hr => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (ho r hr)
    (h.printed.delta_pos _ (h.printed.shrink.delay_mem v hv) v hv).le
  rw [pricingValue_eq, pricingValue_eq]
  exact sub_le_sub_right h1 _

/-! ### Corollary 3.3.2 -/

/-- **Corollary 3.3.2(a)** (Topkis, p. 114): the maximal profit over the price is supermodular in
the vector `(η, q, α, σ, -c, γ, -r, -a, -b, -s, -w, -d, -e, τ)` of all other variables. -/
theorem corollary_3_3_2_a {M : PricingModel} {P K D : Set ℝ} {V : Set (Fin 14 → ℝ)}
    (hV : IsSublattice V) (h : PricingConditions M P K D V) {W : (Fin 14 → ℝ) → ℝ}
    (hW : ∀ v ∈ V, IsGreatest ((fun u => pricingValue M u v) '' (-P)) (W v)) :
    SupermodularOn W V := by
  classical
  obtain ⟨h1, h2, h3⟩ := shrinkage_supermodular hV h.printed.shrink
  obtain ⟨h4, h5⟩ := unitCost_antitone h.printed.repair_nonneg h.printed.holding_nonneg
    h.printed.setups_pos
  have hatt := h.attained
  choose! o ho hopt using hatt
  have hG : ∀ d ∈ K, ∀ v ∈ V, IsGreatest ((fun u => priceMargin (pricingDemand M) u d v) '' (-P))
      (priceMargin (pricingDemand M) (o d v) d v) := fun d hd v hv =>
    ⟨⟨_, ho d hd v hv, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact hopt d hd v hv r hr⟩
  obtain ⟨m1, -, m3⟩ := priceMargin_max_supermodular (U := -P) (D := K) hV h.printed.demand_log
    h.printed.demand_mono h.exists_price
    (W := fun d v => priceMargin (pricingDemand M) (o d v) d v) hG
  have hcm : MonotoneOn (pricingCost M) V := fun v hv w hw hvw => by
    have h6 := h4 hv hw hvw
    simp only at h6
    simp only [pricingCost]
    linarith [hvw 4]
  have hcs : SupermodularOn (pricingCost M) V := fun v _ w _ => by
    have h6 := h5 v w
    have h7 := firm_coord_fun id 4 v w
    simp only [id] at h7
    simp only [pricingCost]
    linarith
  have h6 := lemma_2_6_4_one (g := fun d v => priceMargin (pricingDemand M) (o d v) d v) hV hcm hcs
    h.convex_costs h.cost_mem m3
    (fun v hv d hd e he hde => m1 (a := (d, v)) ⟨hd, hv⟩ (b := (e, v)) ⟨he, hv⟩ ⟨hde, le_rfl⟩)
    fun v hv => priceMargin_max_convex h.convex_costs fun d hd => hG d hd v hv
  have hpos : ∀ v ∈ V, 0 ≤ priceMargin (pricingDemand M) (o (pricingCost M v) v)
      (pricingCost M v) v := fun v hv =>
    (priceMargin_max_pos (fun u hu => h.printed.demand_log.1 (u, v) ⟨hu, hv⟩)
      (h.exists_price _ (h.cost_mem v hv)) (hG _ (h.cost_mem v hv) v hv)).le
  have h7 := SupermodularOn.mul hV hpos h1 (.inl ⟨fun v hv w hw hvw =>
    m1 (a := (_, v)) ⟨h.cost_mem v hv, hv⟩ (b := (_, w)) ⟨h.cost_mem w hw, hw⟩
      ⟨hcm hv hw hvw, hvw⟩, h2⟩) h6 h3
  refine (h7.sub (fixedCost_submodular h.printed.kappa_sub h.printed.psi_sub)).congr hV
    fun v hv => ?_
  have h8 : IsGreatest ((fun u => pricingValue M u v) '' (-P))
      (pricingValue M (o (pricingCost M v) v) v) := by
    refine ⟨⟨_, ho _ (h.cost_mem v hv) v hv, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h9 := mul_le_mul_of_nonneg_right (hopt _ (h.cost_mem v hv) v hv r hr) (h1 v hv)
    simp only [pricingValue_eq]
    exact sub_le_sub_right h9 _
  rw [(hW v hv).unique h8, pricingValue_eq]
  rfl

/-- **Corollary 3.3.2(b)** (Topkis, p. 114): the set of optimal values of `-p` is increasing in the
vector of all other variables and in `-P`. As in Theorem 3.3.2(b), each of the two sets of prices
has to contain a price above the full unit cost. -/
theorem corollary_3_3_2_b {M : PricingModel} {P D : Set ℝ} {V : Set (Fin 14 → ℝ)}
    (hV : IsSublattice V) (h : PrintedPricingConditions M P D V) {P₁ P₂ : Set ℝ} (hP₁ : P₁ ⊆ P)
    (hP₂ : P₂ ⊆ P) (hP : InducedLE (-P₁) (-P₂)) {v₁ v₂ : Fin 14 → ℝ} (h₁ : v₁ ∈ V) (h₂ : v₂ ∈ V)
    (h12 : v₁ ≤ v₂) (hm₁ : ∃ u ∈ -P₁, u < pricingCost M v₁)
    (hm₂ : ∃ u ∈ -P₂, u < pricingCost M v₂) :
    InducedLE (argmaxOn (fun u => pricingValue M u v₁) (-P₁))
      (argmaxOn (fun u => pricingValue M u v₂) (-P₂)) := by
  have hc : pricingCost M v₁ ≤ pricingCost M v₂ := by
    have h6 := (unitCost_antitone h.repair_nonneg h.holding_nonneg h.setups_pos).1 h₁ h₂ h12
    simp only at h6
    simp only [pricingCost]
    linarith [h12 4]
  have h3 := priceMargin_argmax_inducedLE hV h.demand_log (Set.neg_subset_neg.2 hP₁)
    (Set.neg_subset_neg.2 hP₂) hP h₁ h₂ hc h12 hm₁ hm₂
  have h4 : ∀ (S : Set ℝ), ∀ v ∈ V, argmaxOn (fun u => pricingValue M u v) S =
      argmaxOn (fun u => priceMargin (pricingDemand M) u (pricingCost M v) v) S := by
    intro S v hv
    ext u
    have h5 : 0 < pricingShrinkage M v := h.delta_pos _ (h.shrink.delay_mem v hv) v hv
    simp only [mem_argmaxOn, pricingValue_eq, sub_le_sub_iff_right, mul_le_mul_iff_left₀ h5]
  rw [h4 _ v₁ h₁, h4 _ v₂ h₂]
  exact h3

/-- Maximization in two stages gives the maximum over all variables. -/
theorem pricing_twoStage {υ α : Type*} {G : υ → α → ℝ} {U : Set υ} {X : Set α} {W : α → ℝ} {m : ℝ}
    (hW : ∀ x ∈ X, IsGreatest ((fun u => G u x) '' U) (W x))
    (hm : IsGreatest ((fun q : υ × α => G q.1 q.2) '' (U ×ˢ X)) m) : IsGreatest (W '' X) m := by
  obtain ⟨⟨⟨u, x⟩, ⟨hu, hx⟩, he⟩, h1⟩ := hm
  simp only at hu hx he
  have h2 : ∀ y ∈ X, W y ≤ m := fun y hy => by
    obtain ⟨r, hr, h3⟩ := (hW y hy).1
    exact h1 ⟨(r, y), ⟨hr, hy⟩, h3⟩
  refine ⟨⟨x, hx, le_antisymm (h2 x hx) ?_⟩, ?_⟩
  · rw [← he]
    exact (hW x hx).2 ⟨u, hu, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h2 y hy

/-- **Corollary 3.3.2(c)** (Topkis, p. 114): the maximal profit over the price and the decision `x`
is supermodular in the parameter `t`. For `4 ∉ I` the unit cost `-c` is part of `t`, for `4 ∈ I` it
is part of `x`. -/
theorem corollary_3_3_2_c {M : PricingModel} {P K D : Set ℝ} {I : Set (Fin 14)} {X : Set (I → ℝ)}
    {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X) (hT : IsSublattice T)
    (h : PricingConditions M P K D (firmVectors I X T)) {W : (↥Iᶜ → ℝ) → ℝ}
    (hW : ∀ t ∈ T, IsGreatest ((fun q : ℝ × (I → ℝ) => pricingValue M q.1 (joinCoords I q.2 t)) ''
      ((-P) ×ˢ X)) (W t)) :
    SupermodularOn W T := by
  classical
  have hex : ∀ v ∈ firmVectors I X T, ∃ m, IsGreatest ((fun u => pricingValue M u v) '' (-P)) m :=
    fun v hv => by
      obtain ⟨u, hu, ho⟩ := h.exists_optimal hv
      exact ⟨_, ⟨u, hu, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact ho r hr⟩
  choose! m hm using hex
  have h1 := corollary_3_3_2_a (firmVectors_isSublattice hX hT) h hm
  exact firm_statics_max (F := fun x t => m (joinCoords I x t)) (firmVectors_supermodular h1) hX hT
    fun t ht => pricing_twoStage (G := fun u x => pricingValue M u (joinCoords I x t))
      (fun x hx => hm _ (firmVectors_join hx ht)) (hW t ht)

/-- **Corollary 3.3.2(d)** (Topkis, p. 114): the set of maximizers over `x` of the profit that is
already optimized over the price is increasing in the parameter and in the set of decisions. The two
statements of the book are the cases `4 ∉ I` and `4 ∈ I`. -/
theorem corollary_3_3_2_d {M : PricingModel} {P K D : Set ℝ} {I : Set (Fin 14)} {X : Set (I → ℝ)}
    {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X)
    (h : ForChains T fun T' => PricingConditions M P K D (firmVectors I X T'))
    {W : (Fin 14 → ℝ) → ℝ}
    (hW : ∀ v ∈ firmVectors I X T, IsGreatest ((fun u => pricingValue M u v) '' (-P)) (W v))
    {X₁ X₂ : Set (I → ℝ)} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂) {t₁ t₂ : ↥Iᶜ → ℝ}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (ht : t₁ ≤ t₂) :
    InducedLE (argmaxOn (fun x => W (joinCoords I x t₁)) X₁)
      (argmaxOn (fun x => W (joinCoords I x t₂)) X₂) := by
  have hs : ({t₁, t₂} : Set (↥Iᶜ → ℝ)) ⊆ T := by
    rintro t (rfl | rfl) <;> assumption
  have h3 := corollary_3_3_2_a (firmVectors_isSublattice hX (firm_pair_isSublattice ht))
    (h.pair ht₁ ht₂ ht) fun v hv => hW v (firmVectors_mono hs hv)
  exact firm_statics_argmax (F := fun x t => W (joinCoords I x t)) (firmVectors_supermodular h3)
    h₁ h₂ h12 (.inl rfl) (.inr rfl) ht

/-- **Corollary 3.3.2(e)** (Topkis, p. 114): if the sets of joint optima `(-p, x)` are nonempty and
compact, as assumed on p. 106, they have greatest and least elements, and these are increasing in
the parameter and in the set of decisions. The two statements of the book are the cases `4 ∉ I` and
`4 ∈ I`. -/
theorem corollary_3_3_2_e {M : PricingModel} {P K D : Set ℝ} {I : Set (Fin 14)} {X : Set (I → ℝ)}
    {T : Set (↥Iᶜ → ℝ)} (hX : IsSublattice X)
    (h : ForChains T fun T' => PricingConditions M P K D (firmVectors I X T'))
    {X₁ X₂ : Set (I → ℝ)} (h₁ : X₁ ⊆ X) (h₂ : X₂ ⊆ X) (h12 : InducedLE X₁ X₂)
    (hX₁ : IsSublattice X₁) (hX₂ : IsSublattice X₂) {t₁ t₂ : ↥Iᶜ → ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht : t₁ ≤ t₂) {A₁ A₂ : Set (ℝ × (I → ℝ))}
    (hA₁ : A₁ = argmaxOn (fun q => pricingValue M q.1 (joinCoords I q.2 t₁)) ((-P) ×ˢ X₁))
    (hA₂ : A₂ = argmaxOn (fun q => pricingValue M q.1 (joinCoords I q.2 t₂)) ((-P) ×ˢ X₂))
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hK₁ : IsCompact A₁) (hK₂ : IsCompact A₂) :
    (∃ a b, IsGreatest A₁ a ∧ IsGreatest A₂ b ∧ a ≤ b) ∧
      ∃ a b, IsLeast A₁ a ∧ IsLeast A₂ b ∧ a ≤ b := by
  classical
  subst hA₁ hA₂
  have h3 := h.pair ht₁ ht₂ ht
  have hV := firmVectors_isSublattice hX (firm_pair_isSublattice ht)
  have hex : ∀ v ∈ firmVectors I X T, ∃ m, IsGreatest ((fun u => pricingValue M u v) '' (-P)) m :=
    fun v hv => by
      have h4 := h.pair hv.2 hv.2 le_rfl
      obtain ⟨u, hu, ho⟩ := h4.exists_optimal ⟨hv.1, .inl rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact ho r hr⟩
  choose! m hm using hex
  have hself : ∀ {S : Set (I → ℝ)}, IsSublattice S → InducedLE S S := inducedLE_self_iff.2
  have key : ∀ {x y : I → ℝ} {s t : ↥Iᶜ → ℝ}, x ∈ X → y ∈ X → s ∈ ({t₁, t₂} : Set (↥Iᶜ → ℝ)) →
      t ∈ ({t₁, t₂} : Set (↥Iᶜ → ℝ)) → x ≤ y → s ≤ t →
      InducedLE (argmaxOn (fun u => pricingValue M u (joinCoords I x s)) (-P))
        (argmaxOn (fun u => pricingValue M u (joinCoords I y t)) (-P)) := by
    intro x y s t hx hy hs ht hxy hst
    have k1 := firmVectors_join hx hs
    have k2 := firmVectors_join hy ht
    exact corollary_3_3_2_b hV h3.printed subset_rfl subset_rfl
      (inducedLE_self_iff.2 (LinearOrder.isSublattice _)) k1 k2 (firmVectors_join_mono hxy hst)
      (h3.exists_price _ (h3.cost_mem _ k1)) (h3.exists_price _ (h3.cost_mem _ k2))
  exact twoStage_extremes (G₁ := fun u x => pricingValue M u (joinCoords I x t₁))
    (G₂ := fun u x => pricingValue M u (joinCoords I x t₂))
    (fun x hx => hm _ (firmVectors_join (h₁ hx) ht₁))
    (fun x hx => hm _ (firmVectors_join (h₂ hx) ht₂))
    (corollary_3_3_2_d hX h hm h₁ h₁ (hself hX₁) ht₁ ht₁ le_rfl)
    (corollary_3_3_2_d hX h hm h₁ h₂ h12 ht₁ ht₂ ht)
    (corollary_3_3_2_d hX h hm h₂ h₂ (hself hX₂) ht₂ ht₂ le_rfl)
    (fun x hx y hy hxy => key (h₁ hx) (h₁ hy) (.inl rfl) (.inl rfl) hxy le_rfl)
    (fun x hx y hy hxy => key (h₁ hx) (h₂ hy) (.inl rfl) (.inr rfl) hxy ht)
    (fun x hx y hy hxy => key (h₂ hx) (h₂ hy) (.inr rfl) (.inr rfl) hxy le_rfl) hne₁ hne₂ hK₁ hK₂

/-! ### The printed hypotheses are not enough -/

/-- The data of `corollary_3_3_2_a_printed_false`: demand `q α`, no shrinkage, repair cost `1`. -/
def pricingCounterexample : PricingModel where
  ν _ _ q α _ _ := q * α
  δ _ _ := 1
  ω _ _ _ _ := 0
  κ _ _ _ _ _ _ _ _ _ _ := 0
  ψ _ _ := 0
  ρ := 1
  h := 0

/-- The least vector in `corollary_3_3_2_a_printed_false`: `c = 1`, `r = 5`. -/
def pricingCounterLower : Fin 14 → ℝ := ![1, 1, 1, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1]

/-- The greatest vector in `corollary_3_3_2_a_printed_false`: `c = 1`, `r = 5`. -/
def pricingCounterUpper : Fin 14 → ℝ := ![1, 2, 2, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1]

/-- **Corollary 3.3.2(a) as printed is false.** All hypotheses of the book hold, but the maximal
profit is not supermodular. The only price is `2`, the unit production cost is `c = 1`, and the cost
of repair is `ρ r = 5`, so the full unit cost is above the price; demand is `q α` for `q` and `α` in
`[1, 2]`, and profit is `-4 q α - α`. -/
theorem corollary_3_3_2_a_printed_false :
    ∃ (M : PricingModel) (P D : Set ℝ) (V : Set (Fin 14 → ℝ)) (W : (Fin 14 → ℝ) → ℝ),
      IsSublattice V ∧ PrintedPricingConditions M P D V ∧
        (∀ v ∈ V, IsGreatest ((fun u => pricingValue M u v) '' (-P)) (W v)) ∧
        ¬ SupermodularOn W V := by
  have hb : ∀ v ∈ Set.Icc pricingCounterLower pricingCounterUpper,
      1 ≤ v 1 ∧ 1 ≤ v 2 ∧ v 4 = -1 ∧ v 5 = 1 ∧ v 6 = -5 ∧ v 9 = 0 ∧ v 10 = 0 ∧ v 11 = 0 ∧
        v 12 = 0 := fun v hv =>
    ⟨hv.1 1, hv.1 2, le_antisymm (hv.2 4) (hv.1 4), le_antisymm (hv.2 5) (hv.1 5),
      le_antisymm (hv.2 6) (hv.1 6), le_antisymm (hv.2 9) (hv.1 9), le_antisymm (hv.2 10) (hv.1 10),
      le_antisymm (hv.2 11) (hv.1 11), le_antisymm (hv.2 12) (hv.1 12)⟩
  have hV : IsSublattice (Set.Icc pricingCounterLower pricingCounterUpper) :=
    ⟨fun _ hv _ hw => ⟨hv.1.trans le_sup_left, sup_le hv.2 hw.2⟩,
      fun _ hv _ hw => ⟨le_inf hv.1 hw.1, inf_le_left.trans hv.2⟩⟩
  have hU : (-{2} : Set ℝ) = {-2} := by
    ext u
    simp
  have hval : ∀ v ∈ Set.Icc pricingCounterLower pricingCounterUpper,
      pricingValue pricingCounterexample (-2) v = -4 * (v 1 * v 2) - v 2 := by
    intro v hv
    obtain ⟨-, -, h4, h5, h6, h9, h10, h11, h12⟩ := hb v hv
    simp only [pricingValue, pricingProfit, pricingCounterexample, h4, h5, h6, h9, h10, h11, h12]
    ring
  refine ⟨pricingCounterexample, {2}, Set.univ, Set.Icc pricingCounterLower pricingCounterUpper,
    pricingValue pricingCounterexample (-2), hV, ?_, fun v _ => ?_, fun h => ?_⟩
  · exact
      { shrink :=
          { convex_delays := convex_univ
            delay_mem := fun _ _ => trivial
            delta_nonneg := fun _ _ _ _ => zero_le_one
            delta_anti := fun _ _ _ _ _ _ _ => le_rfl
            delta_convex := fun _ _ => convexOn_const 1 convex_univ
            delta_mono := fun _ _ _ _ _ _ _ => le_rfl
            delta_sub := fun _ _ _ _ => le_rfl
            omega_anti := fun _ _ _ _ _ => le_rfl
            omega_sub := fun _ _ _ _ => le_rfl }
        delta_pos := fun _ _ _ _ => zero_lt_one
        demand_mono := fun u _ v hv w hw hvw => mul_le_mul (hvw 1) (hvw 2)
          (zero_le_one.trans (hb v hv).2.1) (zero_le_one.trans (hb w hw).1)
        demand_log := by
          refine (claim_2_6_logSupermodular_iff ((LinearOrder.isSublattice _).prod hV)).2
            ⟨fun q hq => ?_, ?_⟩
          · obtain ⟨h1, h2, -⟩ := hb q.2 hq.2
            exact mul_pos (zero_lt_one.trans_le h1) (zero_lt_one.trans_le h2)
          · rintro ⟨u, v⟩ - ⟨r, w⟩ -
            simp only [pricingDemand, pricingCounterexample, Prod.mk_sup_mk, Prod.mk_inf_mk,
              Pi.sup_apply, Pi.inf_apply]
            apply le_of_eq
            rcases le_total (v 1) (w 1) with h | h <;> rcases le_total (v 2) (w 2) with h' | h' <;>
              simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
                sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
              ring
        price_above := fun v hv => ⟨2, rfl, by rw [(hb v hv).2.2.1]; norm_num⟩
        kappa_sub := fun _ _ _ _ => le_rfl
        psi_sub := fun _ _ _ _ => le_rfl
        repair_nonneg := zero_le_one
        holding_nonneg := le_rfl
        setups_pos := fun v hv => by rw [(hb v hv).2.2.2.1]; norm_num }
  · rw [hU, Set.image_singleton]
    exact isGreatest_singleton
  · have m1 : (![1, 2, 1, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1] : Fin 14 → ℝ) ∈
        Set.Icc pricingCounterLower pricingCounterUpper := by
      constructor <;> intro i <;> fin_cases i <;>
        simp [pricingCounterLower, pricingCounterUpper]
    have m2 : (![1, 1, 2, 1, -1, 1, -5, 0, 0, 0, 0, 0, 0, 1] : Fin 14 → ℝ) ∈
        Set.Icc pricingCounterLower pricingCounterUpper := by
      constructor <;> intro i <;> fin_cases i <;>
        simp [pricingCounterLower, pricingCounterUpper]
    have h1 := h m1 m2
    rw [hval _ m1, hval _ m2, hval _ (hV.supClosed m1 m2), hval _ (hV.infClosed m1 m2)] at h1
    simp only [Pi.sup_apply, Pi.inf_apply] at h1
    norm_num at h1

/-! ### An instance -/

/-- The least vector of the box in `pricing_instance`. -/
def pricingLower : Fin 14 → ℝ := ![1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1]

/-- The greatest vector of the box in `pricing_instance`. -/
def pricingUpper : Fin 14 → ℝ := ![2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The bounds on the coordinates that are used in `pricing_instance`. -/
theorem pricing_bounds {v : Fin 14 → ℝ} (hv : v ∈ Set.Icc pricingLower pricingUpper) :
    (1 ≤ v 0 ∧ v 0 ≤ 2) ∧ (1 ≤ v 1 ∧ v 1 ≤ 2) ∧ (1 ≤ v 2 ∧ v 2 ≤ 2) ∧ (-1 ≤ v 4 ∧ v 4 ≤ 0) ∧
      (1 ≤ v 5 ∧ v 5 ≤ 2) ∧ (-1 ≤ v 6 ∧ v 6 ≤ 0) ∧ (-1 ≤ v 7 ∧ v 7 ≤ 0) ∧ (-1 ≤ v 8 ∧ v 8 ≤ 0) ∧
      (1 ≤ v 13 ∧ v 13 ≤ 2) :=
  ⟨⟨hv.1 0, hv.2 0⟩, ⟨hv.1 1, hv.2 1⟩, ⟨hv.1 2, hv.2 2⟩, ⟨hv.1 4, hv.2 4⟩, ⟨hv.1 5, hv.2 5⟩,
    ⟨hv.1 6, hv.2 6⟩, ⟨hv.1 7, hv.2 7⟩, ⟨hv.1 8, hv.2 8⟩, ⟨hv.1 13, hv.2 13⟩⟩

/-- The data of `pricing_instance`: `ν = exp (q α + η + σ + τ - p)`, `δ = (10 - z) τ`,
`ω = 6 + r - γ - η (2 - c)`, `κ = c² + c τ`, `ψ = σ² - σ τ`, `ρ = h = 1`. -/
noncomputable def pricingExample : PricingModel where
  ν p η q α σ τ := Real.exp (q * α + η + σ + τ - p)
  δ z τ := (10 - z) * τ
  ω η c γ r := 6 + r - γ - η * (2 - c)
  κ _ c _ _ _ _ _ _ _ τ := c ^ 2 + c * τ
  ψ σ τ := σ ^ 2 - σ * τ
  ρ := 1
  h := 1

/-- **An instance of Corollary 3.3.2** in which all functions vary: prices in `[4, 5]`, the
variables `η`, `q`, `α`, `σ`, `γ`, `τ` in `[1, 2]` and `c`, `r`, `a`, `b`, `s`, `w`, `d`, `e` in
`[0, 1]`. The full unit costs are in `[0, 3]`. By `firmVectors_Icc` it is an instance for each
choice `I` of the decision variables. -/
theorem pricing_instance :
    PricingConditions pricingExample (Set.Icc 4 5) (Set.Icc (-3) 0) (Set.Icc 0 9)
      (Set.Icc pricingLower pricingUpper) where
  printed :=
    { shrink :=
        { convex_delays := convex_Icc 0 9
          delay_mem := fun v hv => by
            obtain ⟨h0, -, -, h4, h5, h6, h7, h8, -⟩ := pricing_bounds hv
            simp only [pricingExample]
            constructor <;>
              nlinarith [mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.1),
                mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.2),
                mul_nonneg (sub_nonneg.2 h0.1) (sub_nonneg.2 h4.2),
                mul_nonneg (sub_nonneg.2 h0.2) (sub_nonneg.2 h4.1)]
          delta_nonneg := fun z hz v hv => mul_nonneg (by linarith [hz.2])
            (by linarith [(pricing_bounds hv).2.2.2.2.2.2.2.2.1])
          delta_anti := fun v hv y _ z _ hyz => mul_le_mul_of_nonneg_right (by linarith)
            (by linarith [(pricing_bounds hv).2.2.2.2.2.2.2.2.1])
          delta_convex := fun v _ => ⟨convex_Icc 0 9, fun y _ z _ a b _ _ hab => by
            obtain rfl : b = 1 - a := by linarith
            simp only [pricingExample, smul_eq_mul]
            linarith⟩
          delta_mono := fun z hz v _ w _ hvw => mul_le_mul_of_nonneg_left (hvw 13)
            (by linarith [hz.2])
          delta_sub := by
            rw [submodularOn_iff]
            rintro ⟨y, v⟩ - ⟨z, w⟩ -
            simp only [pricingExample, Prod.mk_sup_mk, Prod.mk_inf_mk, Pi.sup_apply, Pi.inf_apply]
            rcases le_total y z with h | h <;> rcases le_total (v 13) (w 13) with h' | h' <;>
              simp only [sup_eq_right.2 h, inf_eq_left.2 h, sup_eq_left.2 h, inf_eq_right.2 h,
                sup_eq_right.2 h', inf_eq_left.2 h', sup_eq_left.2 h', inf_eq_right.2 h'] <;>
              nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
          omega_anti := fun v hv w hw hvw => by
            have h1 := pricing_bounds hv
            have h2 := pricing_bounds hw
            have h3 := mul_le_mul (hvw 0) (add_le_add_right (hvw 4) 2)
              (by linarith [h1.2.2.2.1.1]) (by linarith [h2.1.1])
            simp only [pricingExample]
            linarith [hvw 5, hvw 6]
          omega_sub := submodularOn_iff.2 fun v _ w _ => by
            have h0 := firm_coord_fun id 0 v w
            have h1 := firm_coord_mul 0 4 v w
            have h2 := firm_coord_fun id 5 v w
            have h3 := firm_coord_fun id 6 v w
            simp only [id] at h0 h2 h3
            simp only [pricingExample]
            linarith }
      delta_pos z hz v hv := mul_pos (by linarith [hz.2])
        (by linarith [(pricing_bounds hv).2.2.2.2.2.2.2.2.1])
      demand_mono u _ v hv w hw hvw := by
        obtain ⟨-, h1, h2, -⟩ := pricing_bounds hv
        obtain ⟨-, k1, k2, -⟩ := pricing_bounds hw
        have h3 := mul_le_mul (hvw 1) (hvw 2) (by linarith) (by linarith)
        exact Real.exp_le_exp.2 (by linarith [hvw 0, hvw 3, hvw 13])
      demand_log := by
        refine ⟨fun q _ => Real.exp_pos _, ?_⟩
        rintro ⟨u, v⟩ - ⟨r, w⟩ -
        have h1 := firm_coord_mul 1 2 v w
        have h2 := firm_coord_fun id 0 v w
        have h3 := firm_coord_fun id 3 v w
        have h4 := firm_coord_fun id 13 v w
        have h5 := max_add_min u r
        simp only [id] at h2 h3 h4
        simp only [pricingDemand, pricingExample, Real.log_exp, Prod.mk_sup_mk,
          Prod.mk_inf_mk]
        linarith
      price_above v hv := ⟨4, by norm_num, by linarith [(pricing_bounds hv).2.2.2.1.1]⟩
      kappa_sub := submodularOn_iff.2 fun v _ w _ => by
        have h1 := firm_coord_fun (fun y => (-y) ^ 2) 4 v w
        simp only [pricingExample]
        linarith [firm_coord_mul 4 13 v w]
      psi_sub := submodularOn_iff.2 fun v _ w _ => by
        have h1 := firm_coord_fun (fun y => y ^ 2) 3 v w
        simp only [pricingExample]
        linarith [firm_coord_mul 3 13 v w]
      repair_nonneg := zero_le_one
      holding_nonneg := zero_le_one
      setups_pos v hv := by linarith [(pricing_bounds hv).2.2.2.2.1.1] }
  convex_costs := convex_Icc (-3) 0
  cost_mem v hv := by
    obtain ⟨-, -, -, h4, h5, h6, -⟩ := pricing_bounds hv
    have h1 : 1 / v 5 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h5.1
    have h2 : 0 ≤ 1 / v 5 := div_nonneg zero_le_one (by linarith)
    simp only [pricingCost, pricingExample]
    constructor <;> linarith
  exists_price d hd := ⟨-4, by simp only [Set.mem_neg, neg_neg]; norm_num, by linarith [hd.1]⟩
  attained d _ v _ := by
    have hc : ContinuousOn (fun u => priceMargin (pricingDemand pricingExample) u d v)
        (-Set.Icc 4 5) := by
      apply Continuous.continuousOn
      simp only [priceMargin, pricingDemand, pricingExample]
      fun_prop
    obtain ⟨u, hu, ho⟩ := (isCompact_Icc.neg).exists_isMaxOn
      ⟨-4, by simp only [Set.mem_neg, neg_neg]; norm_num⟩ hc
    exact ⟨u, hu, fun r hr => ho hr⟩

/-- The instance satisfies the hypotheses of Corollary 3.3.2 for each choice `I` of the decision
variables, for all parameters together and so also for each chain of parameters. -/
theorem pricing_instance_all (I : Set (Fin 14)) :
    PricingConditions pricingExample (Set.Icc 4 5) (Set.Icc (-3) 0) (Set.Icc 0 9)
        (firmVectors I (Set.Icc (coordProj I pricingLower) (coordProj I pricingUpper))
          (Set.Icc (coordProj Iᶜ pricingLower) (coordProj Iᶜ pricingUpper))) ∧
      ForChains (Set.Icc (coordProj Iᶜ pricingLower) (coordProj Iᶜ pricingUpper))
        fun T' => PricingConditions pricingExample (Set.Icc 4 5) (Set.Icc (-3) 0) (Set.Icc 0 9)
          (firmVectors I (Set.Icc (coordProj I pricingLower) (coordProj I pricingUpper)) T') := by
  have h := pricing_instance
  rw [← firmVectors_Icc I] at h
  exact ⟨h, fun T' hT' _ => h.mono (firmVectors_mono hT')⟩

end Topkis.MatchingFirm
