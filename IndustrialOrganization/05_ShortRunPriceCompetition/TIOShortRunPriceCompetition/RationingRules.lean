/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.BertrandParadox
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Decreasing returns, rationing rules and price competition

Tirole, *The Theory of Industrial Organization*, §5.3.1-§5.3.2, pp. 212-215 (up to the
capacity-constrained example, which is in `CapacityExample`).

* Competitive supply (p. 212): `IsCompSupply C S` says `S(p) ≥ 0` maximises the price-taking
  profit `pq − C(q)`; `claim_5_3_a`: with `C` convex, `p = C'(s)` makes `s` a maximiser;
  `figure_5_1`: under a capacity constraint the competitive supply is the capacity above cost.
* Rationing rules (pp. 213-214): `effResid` (efficient rationing, `max{D(p₂) − q̄₁, 0}`),
  `propResid` (proportional rationing, `D(p₂)(D(p₁) − q̄₁)/D(p₁)`). With finitely many unit-demand
  consumers (`unitDemand`, `consSurplus`): `claim_5_3_b`: an allocation of firm 1's units to the
  highest-valuation buyers (`IsEffAlloc`, which is exactly the absence of gains from resale
  between a served and an unserved consumer) maximises consumer surplus;
  `claim_5_3_b_resid`: the residual demand it leaves to firm 2 is `effResid`. `claim_5_3_c`:
  identical downward-sloping individual demands rationed fairly give `effResid` (parallel
  rationing). `claim_5_3_d`: proportional rationing sends strictly more of firm 1's units to
  consumers with valuation below `p₂`. `claim_5_3_e`: firm 2's residual demand (and revenue) is
  higher under proportional rationing. `footnote_5_4`: buying firm 1's whole capacity pays.
* Price competition with decreasing returns (pp. 214-215): the game `drSales`/`drProfit` (firms
  supply at most their competitive supply; efficient rationing), the competitive price
  `IsCompPrice`. `footnote_5_5`: the deviation profit `p[D(p) − q*] − C[D(p) − q*]` has derivative
  `q* > 0` at `p*`; `claim_5_3_f`: `(p*, p*)` is not a Nash equilibrium; `footnote_5_5_b`: the same
  for any residual demand right-differentiable at `p*` (instance: proportional rationing);
  `footnote_5_7`: a firm charging the lowest price below `p*` gains by raising it;
  `claim_5_3_g`: in a pure-strategy equilibrium (with positive supplies) both prices are at least
  `p*` and not both equal to `p*`. Mixed strategies: below `p*` a firm sells its competitive
  supply whatever the rival does (`rr_sales_below`), so such prices are strictly dominated
  (`rr_below_dominated`) and a best-responding mixed strategy puts no mass on them
  (`claim_5_3_g_mixed`). `rr_quad_*`: a concrete instance of every hypothesis bundle.

Departures: the identical-consumer claim takes each consumer's purchase `max{d(p₂) − q̄₁/n, 0}` at
`p₂` as given (no income effects); the "both prices exceed `p*`" property is proved for pure
strategies, and for mixed strategies as "no mass below `p*`" (existence of the mixed equilibrium
is cited); the game's supply rule (each firm serves at most its competitive supply, ties as in
MWG) is our choice, the book leaves it open.
-/

namespace TIO.ShortRunPriceCompetition

/-! ### §5.3.1 Competitive supply (p. 212) -/

/-- **Competitive supply** (Tirole, §5.3.1, p. 212). `S(p)` is a competitive supply for the cost
function `C` if, at every price `p`, `S(p) ≥ 0` maximises the price-taking profit `pq − C(q)` over
outputs `q ≥ 0`: a firm "is not willing to supply more than its competitive supply". -/
def IsCompSupply (C S : ℝ → ℝ) : Prop :=
  ∀ p, 0 ≤ S p ∧ ∀ q, 0 ≤ q → p * q - C q ≤ p * S p - C (S p)

/-- **Claim** (Tirole, §5.3.1, p. 212). The competitive supply is defined by `p ≡ C'(S(p))`. If the
cost `C` is convex on `[0, ∞)` (`C'' ≥ 0`) and `C'(s) = p` at `s ≥ 0`, then `s` maximises the
price-taking profit `pq − C(q)` over `q ≥ 0`. -/
theorem claim_5_3_a {C : ℝ → ℝ} (hC : ConvexOn ℝ (Set.Ici 0) C) {p s : ℝ} (hs : 0 ≤ s)
    (hd : HasDerivAt C p s) : ∀ q, 0 ≤ q → p * q - C q ≤ p * s - C s := by
  intro q hq
  rcases lt_trichotomy q s with h | h | h
  · have := hC.slope_le_of_hasDerivAt (Set.mem_Ici.2 hq) (Set.mem_Ici.2 hs) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith
  · rw [h]
  · have := hC.le_slope_of_hasDerivAt (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hq) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith

/-- **Figure 5.1** (Tirole, p. 212), the capacity constraint. With marginal cost `c` up to the
capacity `q̄` (and infinite beyond), the competitive supply at a price `p > c` is the capacity:
`q̄` maximises `(p − c)q` over `0 ≤ q ≤ q̄`; at a price `p < c` it is `0`. -/
theorem figure_5_1 {c k p : ℝ} :
    (c < p → ∀ q, q ≤ k → (p - c) * q ≤ (p - c) * k) ∧
      (p < c → ∀ q, 0 ≤ q → (p - c) * q ≤ (p - c) * 0) := by
  refine ⟨fun h q hq => mul_le_mul_of_nonneg_left hq (by linarith), fun h q hq => ?_⟩
  rw [mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hq

/-- The quadratic cost `C(q) = q²/2` (marginal cost `C'(q) = q`). -/
noncomputable def rrQuadCost (q : ℝ) : ℝ := q ^ 2 / 2

/-- Its competitive supply `S(p) = max{p, 0}`. -/
noncomputable def rrQuadSupply (p : ℝ) : ℝ := max p 0

/-- `IsCompSupply` has an instance: `S(p) = max{p, 0}` for `C(q) = q²/2`; `S` is monotone. -/
theorem rr_quad_compSupply : IsCompSupply rrQuadCost rrQuadSupply ∧ Monotone rrQuadSupply := by
  refine ⟨fun p => ⟨le_max_right _ _, fun q hq => ?_⟩, fun a b h => max_le_max h le_rfl⟩
  unfold rrQuadCost rrQuadSupply
  rcases le_total 0 p with hp | hp
  · rw [max_eq_left hp]; nlinarith [sq_nonneg (p - q)]
  · rw [max_eq_right hp]; nlinarith [sq_nonneg q]

/-- `claim_5_3_a` applies to `C(q) = q²/2`: it is convex, and `C'(p) = p`. -/
theorem rr_quad_convex : ConvexOn ℝ (Set.Ici 0) rrQuadCost ∧
    ∀ p, HasDerivAt rrQuadCost p p := by
  refine ⟨⟨convex_Ici 0, fun a _ b _ u v hu hv huv => ?_⟩, fun p => ?_⟩
  · simp only [rrQuadCost, smul_eq_mul]
    have hv' : v = 1 - u := by linarith
    subst hv'
    nlinarith [sq_nonneg (a - b), mul_nonneg hu hv]
  · unfold rrQuadCost
    convert (hasDerivAt_pow 2 p).div_const 2 using 1
    ring

/-! ### §5.3.1.1-§5.3.1.2 Rationing rules (pp. 213-214) -/

/-- **Efficient (parallel) rationing** (Tirole, §5.3.1.1, p. 213): firm 2's residual demand when
firm 1 charges less and supplies `q̄₁`: `D̃₂(p₂) = max{D(p₂) − q̄₁, 0}`. -/
noncomputable def effResid (D : ℝ → ℝ) (qbar p : ℝ) : ℝ := max (D p - qbar) 0

/-- The printed piecewise form: `D̃₂(p₂) = D(p₂) − q̄₁` if `D(p₂) > q̄₁`, `0` otherwise. -/
theorem effResid_eq_ite (D : ℝ → ℝ) (qbar p : ℝ) :
    effResid D qbar p = if qbar < D p then D p - qbar else 0 := by
  unfold effResid
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith [not_lt.1 h])

/-- **Proportional (randomized) rationing** (Tirole, §5.3.1.2, pp. 213-214): every consumer is
rationed at firm 1 with probability `(D(p₁) − q̄₁)/D(p₁)`, so firm 2's residual demand is
`D̃₂(p₂) = D(p₂)(D(p₁) − q̄₁)/D(p₁)`. -/
noncomputable def propResid (D : ℝ → ℝ) (p₁ qbar p : ℝ) : ℝ := D p * ((D p₁ - qbar) / D p₁)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The demand of a finite population of unit-demand consumers with valuations `v`: the number of
consumers with valuation at least `p`. -/
noncomputable def unitDemand (v : ι → ℝ) (p : ℝ) : ℝ :=
  ((Finset.univ.filter fun k => p ≤ v k).card : ℝ)

/-- Consumer surplus when the consumers in `A` buy firm 1's units at `p₁` and every other consumer
buys from firm 2 at `p₂` iff its valuation is at least `p₂`. -/
noncomputable def consSurplus (v : ι → ℝ) (p₁ p₂ : ℝ) (A : Finset ι) : ℝ :=
  ∑ k ∈ A, (v k - p₁) + ∑ l ∈ Aᶜ, max (v l - p₂) 0

/-- The allocation `A` of firm 1's units is efficient: no unserved consumer values the good more
than a served one. Equivalently, no pair (served, unserved) has gains from resale. -/
def IsEffAlloc (v : ι → ℝ) (A : Finset ι) : Prop := ∀ k ∈ A, ∀ l, l ∉ A → v l ≤ v k

omit [Fintype ι] [DecidableEq ι] in
/-- Exchange lemma: if every element of `E` scores (under `g ≥ 0`) at least as much as every
element of `A` outside `E`, and `#A ≤ #E`, then `∑_A g ≤ ∑_E g`. -/
theorem rr_sum_le_of_top (g : ι → ℝ) {A E : Finset ι} (hcard : A.card ≤ E.card)
    (hA : ∀ a ∈ A, 0 ≤ g a) (hE : ∀ k ∈ E, 0 ≤ g k)
    (htop : ∀ k ∈ E, ∀ a ∈ A, a ∉ E → g a ≤ g k) : ∑ a ∈ A, g a ≤ ∑ k ∈ E, g k := by
  classical
  rw [← Finset.sum_inter_add_sum_sdiff A E g, ← Finset.sum_inter_add_sum_sdiff E A g,
    Finset.inter_comm E A]
  have hc : (A \ E).card ≤ (E \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A E
    have h2 := Finset.card_sdiff_add_card_inter E A
    rw [Finset.inter_comm E A] at h2
    omega
  have key : ∑ a ∈ A \ E, g a ≤ ∑ k ∈ E \ A, g k := by
    rcases (A \ E).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      exact Finset.sum_nonneg fun k hk => hE k (Finset.mem_sdiff.1 hk).1
    · set t := (A \ E).sup' h g with ht
      have ht0 : 0 ≤ t := by
        obtain ⟨a, ha⟩ := h
        exact (hA a (Finset.mem_sdiff.1 ha).1).trans (Finset.le_sup' g ha)
      have h1 : ∑ a ∈ A \ E, g a ≤ (A \ E).card • t :=
        Finset.sum_le_card_nsmul _ _ _ fun a ha => Finset.le_sup' g ha
      have h2 : (E \ A).card • t ≤ ∑ k ∈ E \ A, g k := by
        apply Finset.card_nsmul_le_sum
        intro k hk
        obtain ⟨a, ha, hat⟩ := Finset.exists_mem_eq_sup' h g
        rw [ht, hat]
        have ha' := Finset.mem_sdiff.1 ha
        exact htop k (Finset.mem_sdiff.1 hk).1 a ha'.1 ha'.2
      have h3 : (A \ E).card • t ≤ (E \ A).card • t := nsmul_le_nsmul_left ht0 hc
      linarith
  linarith

/-- Consumer surplus as a sum over the served consumers plus a constant. -/
theorem consSurplus_eq (v : ι → ℝ) (p₁ p₂ : ℝ) (A : Finset ι) :
    consSurplus v p₁ p₂ A =
      ∑ k ∈ A, (v k - p₁ - max (v k - p₂) 0) + ∑ l, max (v l - p₂) 0 := by
  unfold consSurplus
  have h := Finset.sum_add_sum_compl A fun l => max (v l - p₂) 0
  rw [Finset.sum_sub_distrib (s := A) (f := fun k => v k - p₁)
    (g := fun k => max (v k - p₂) 0)]
  linarith [h]

/-- **Claim** (Tirole, §5.3.1.1, p. 213): efficient rationing maximises consumer surplus. With
finitely many unit-demand consumers, `p₁ ≤ p₂`, let firm 1's units go to the consumers in `E`, all
willing to buy at `p₁`, with no unserved consumer valuing the good more than a served one
(`IsEffAlloc`: the most eager consumers buy from firm 1, as costless resale would ensure). Then
`E` gives at least the consumer surplus of any other allocation `A` of at most as many units to
consumers willing to buy at `p₁`. -/
theorem claim_5_3_b (v : ι → ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) {A E : Finset ι}
    (hE : IsEffAlloc v E) (hE1 : ∀ k ∈ E, p₁ ≤ v k) (hA1 : ∀ k ∈ A, p₁ ≤ v k)
    (hcard : A.card ≤ E.card) : consSurplus v p₁ p₂ A ≤ consSurplus v p₁ p₂ E := by
  rw [consSurplus_eq, consSurplus_eq]
  have hg0 : ∀ k, p₁ ≤ v k → 0 ≤ v k - p₁ - max (v k - p₂) 0 := fun k hk => by
    have : max (v k - p₂) 0 ≤ v k - p₁ := max_le (by linarith) (by linarith)
    linarith
  have hmono : ∀ a k, v a ≤ v k →
      v a - p₁ - max (v a - p₂) 0 ≤ v k - p₁ - max (v k - p₂) 0 := fun a k h => by
    have : max (v k - p₂) 0 ≤ max (v a - p₂) 0 + (v k - v a) :=
      max_le (by linarith [le_max_left (v a - p₂) 0]) (by linarith [le_max_right (v a - p₂) 0])
    linarith
  have := rr_sum_le_of_top (fun k => v k - p₁ - max (v k - p₂) 0) hcard
    (fun a ha => hg0 a (hA1 a ha)) (fun k hk => hg0 k (hE1 k hk))
    (fun k hk a _ haE => hmono a k (hE k hk a haE))
  linarith

theorem rr_natCast_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (by simpa using h)]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by simpa using h), Nat.cast_zero]

/-- **Claim** (Tirole, §5.3.1.1, p. 213): the residual demand under efficient rationing. If firm
1's units go to the most eager consumers (`IsEffAlloc`, the outcome of costless resale), the
number of unserved consumers willing to buy at `p₂` is `max{D(p₂) − q̄₁, 0}` with `q̄₁ = #E`:
firm 2 faces the translated demand curve `effResid`. -/
theorem claim_5_3_b_resid (v : ι → ℝ) {E : Finset ι} (hE : IsEffAlloc v E) (p₂ : ℝ) :
    (((Finset.univ.filter fun k => p₂ ≤ v k) \ E).card : ℝ) =
      effResid (unitDemand v) E.card p₂ := by
  set F := Finset.univ.filter fun k => p₂ ≤ v k with hF
  have hcard : (F \ E).card = F.card - E.card := by
    by_cases hsub : E ⊆ F
    · have h := Finset.card_sdiff_add_card_inter F E
      rw [Finset.inter_eq_right.2 hsub] at h
      omega
    · obtain ⟨k, hk, hkF⟩ := Finset.not_subset.1 hsub
      have hk' : v k < p₂ := by
        rw [hF, Finset.mem_filter] at hkF
        push Not at hkF
        exact hkF (Finset.mem_univ k)
      have hFE : F ⊆ E := by
        intro l hl
        by_contra hlE
        have h1 := hE k hk l hlE
        rw [hF, Finset.mem_filter] at hl
        linarith [hl.2]
      rw [Finset.sdiff_eq_empty_iff_subset.2 hFE, Finset.card_empty]
      have := Finset.card_le_card hFE
      omega
  rw [hcard, rr_natCast_sub]
  rfl

/-- **Claim** (Tirole, §5.3.1.1, p. 213): parallel rationing with identical consumers. If each of
`n` consumers has the individual demand `d(p) = D(p)/n`, all are rationed fairly (each gets `q̄₁/n`
at `p₁`) and each then buys `max{d(p₂) − q̄₁/n, 0}` from firm 2, total residual demand is
`max{D(p₂) − q̄₁, 0}`: the efficient-rationing rule. -/
theorem claim_5_3_c {n : ℕ} (hn : 0 < n) (D : ℝ → ℝ) (qbar p₂ : ℝ) :
    ∑ _k : Fin n, max (D p₂ / n - qbar / n) 0 = effResid D qbar p₂ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_max_of_nonneg _ _ hn'.le, mul_zero]
  unfold effResid
  congr 1
  field_simp

/-- **Claim** (Tirole, §5.3.1.2, p. 214): proportional rationing is not efficient for consumers.
With unit demands, `D(p₁)` consumers want to buy at `p₁` and `D(p₂)` of them value the good at
least `p₂`. Under proportional rationing each is served with probability `q̄₁/D(p₁)`, so firm 1's
units going to consumers with valuation below `p₂` number `q̄₁(D(p₁) − D(p₂))/D(p₁)`; under
efficient rationing they number `max{q̄₁ − D(p₂), 0}`. If `0 < q̄₁ < D(p₁)` and `0 < D(p₂) < D(p₁)`,
the former is strictly larger. -/
theorem claim_5_3_d {D₁ D₂ qbar : ℝ} (h0 : 0 < D₂) (h12 : D₂ < D₁) (hq : 0 < qbar)
    (hq1 : qbar < D₁) : max (qbar - D₂) 0 < qbar * ((D₁ - D₂) / D₁) := by
  have hD1 : 0 < D₁ := by linarith
  have e : qbar * ((D₁ - D₂) / D₁) = qbar - qbar * D₂ / D₁ := by field_simp
  rw [e]
  have h1 : qbar * D₂ / D₁ < D₂ := by
    rw [div_lt_iff₀ hD1]; nlinarith
  have h2 : qbar * D₂ / D₁ < qbar := by
    rw [div_lt_iff₀ hD1]; nlinarith
  exact max_lt (by linarith) (by linarith)

/-- **Claim** (Tirole, §5.3.1.2, p. 214): firm 2 prefers proportional to efficient rationing,
because its residual demand is higher at each price `p₂ ≥ p₁`:
`max{D(p₂) − q̄₁, 0} ≤ D(p₂)(D(p₁) − q̄₁)/D(p₁)` for nonincreasing `D ≥ 0`, `0 ≤ q̄₁ ≤ D(p₁)`; so is
its revenue at any `p₂ ≥ 0`. -/
theorem claim_5_3_e {D : ℝ → ℝ} (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {p₁ p₂ qbar : ℝ}
    (hp : p₁ ≤ p₂) (hD : 0 < D p₁) (hq : 0 ≤ qbar) (hq1 : qbar ≤ D p₁) :
    effResid D qbar p₂ ≤ propResid D p₁ qbar p₂ ∧
      (0 ≤ p₂ → p₂ * effResid D qbar p₂ ≤ p₂ * propResid D p₁ qbar p₂) := by
  have h : effResid D qbar p₂ ≤ propResid D p₁ qbar p₂ := by
    unfold effResid propResid
    have e : D p₂ * ((D p₁ - qbar) / D p₁) = D p₂ - D p₂ * qbar / D p₁ := by field_simp
    have h21 : D p₂ ≤ D p₁ := hanti hp
    have h1 : D p₂ * qbar / D p₁ ≤ qbar := by
      rw [div_le_iff₀ hD]; nlinarith [hnn p₂]
    have h2 : 0 ≤ D p₂ * ((D p₁ - qbar) / D p₁) :=
      mul_nonneg (hnn p₂) (div_nonneg (by linarith) hD.le)
    rw [e] at h2 ⊢
    exact max_le (by linarith) h2
  exact ⟨h, fun h0 => mul_le_mul_of_nonneg_left h h0⟩

/-- **Footnote 4** (Tirole, p. 214). Under efficient rationing firm 2 would like to buy all of
firm 1's capacity `q̄₁ > 0` at `p₁ < p₂`: it then faces the whole demand and earns
`p₂D(p₂) − p₁q̄₁ − c[D(p₂) − q̄₁]`, strictly more than `(p₂ − c)[D(p₂) − q̄₁]` (linear costs). -/
theorem footnote_5_4 (D : ℝ → ℝ) {c p₁ p₂ qbar : ℝ} (hp : p₁ < p₂) (hq : 0 < qbar) :
    (p₂ - c) * (D p₂ - qbar) < p₂ * D p₂ - p₁ * qbar - c * (D p₂ - qbar) := by
  nlinarith

/-! ### §5.3.2 Price competition with decreasing returns (pp. 214-215) -/

/-- Sales of firm `i` in the price game with decreasing returns and efficient rationing
(Tirole, §5.3.2). Each firm supplies at most its competitive supply `Sᵢ(pᵢ)`. The low-price firm
sells `min{D(pᵢ), Sᵢ(pᵢ)}`; the high-price firm sells `min{D̃ᵢ(pᵢ), Sᵢ(pᵢ)}` where `D̃ᵢ` is the
efficient residual demand left by its rival's sales; at a tie firm `i` sells
`min{Sᵢ(p), max{D(p)/2, D(p) − min{D(p), Sⱼ(p)}}}` (as MWG's `capSales`). -/
noncomputable def drSales (D Si Sj : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a < b then min (D a) (Si a)
  else if b < a then min (effResid D (min (D b) (Sj b)) a) (Si a)
  else min (Si a) (max (D a / 2) (D a - min (D a) (Sj a)))

/-- Firm `i`'s profit `pᵢqᵢ − Cᵢ(qᵢ)` in the price game with decreasing returns. -/
noncomputable def drProfit (D C Si Sj : ℝ → ℝ) (a b : ℝ) : ℝ :=
  a * drSales D Si Sj a b - C (drSales D Si Sj a b)

/-- **The competitive price** (Tirole, §5.3.2, p. 214): `S₁(p*) + S₂(p*) = D(p*)`, i.e.
`p* = C₁'(q₁) = C₂'(q₂)` with the market clearing. -/
def IsCompPrice (D S₁ S₂ : ℝ → ℝ) (p : ℝ) : Prop := S₁ p + S₂ p = D p

theorem drSales_lt {D Si Sj : ℝ → ℝ} {a b : ℝ} (h : a < b) :
    drSales D Si Sj a b = min (D a) (Si a) := by
  unfold drSales; simp only [h, ↓reduceIte]

theorem drSales_gt {D Si Sj : ℝ → ℝ} {a b : ℝ} (h : b < a) :
    drSales D Si Sj a b = min (effResid D (min (D b) (Sj b)) a) (Si a) := by
  unfold drSales; simp only [not_lt.2 h.le, h, ↓reduceIte]

theorem drSales_eq {D Si Sj : ℝ → ℝ} {a : ℝ} :
    drSales D Si Sj a a = min (Si a) (max (D a / 2) (D a - min (D a) (Sj a))) := by
  unfold drSales; simp only [lt_irrefl, ↓reduceIte]

/-- **Footnote 5** (Tirole, p. 214). When the rival charges the competitive price `p*` and sells
`q* = S(p*)`, with `D(p*) = 2q*` and `C'(q*) = p*`, the profit `p[D(p) − q*] − C[D(p) − q*]` from
a price `p ≥ p*` has derivative `D(p*) − q* + {p* − C'[D(p*) − q*]}D'(p*) = q*` at `p = p*`. -/
theorem footnote_5_5 {D C : ℝ → ℝ} {D' ps qs : ℝ} (hD : HasDerivAt D D' ps)
    (h2 : D ps = 2 * qs) (hC : HasDerivAt C ps qs) :
    HasDerivAt (fun p => p * (D p - qs) - C (D p - qs)) qs ps := by
  have hR : HasDerivAt (fun p => D p - qs) D' ps := hD.sub_const qs
  have hC' : HasDerivAt C ps (D ps - qs) := by rw [h2]; convert hC using 2; ring
  have hCR : HasDerivAt (fun p => C (D p - qs)) (ps * D') ps := hC'.comp ps hR
  convert ((hasDerivAt_id' ps).mul hR).sub hCR using 1
  rw [h2]
  ring

open Filter Topology in
/-- A function with a positive right derivative at `x` is eventually larger to the right. -/
theorem rr_eventually_gt {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivWithinAt f d (Set.Ici x) x)
    (hd : 0 < d) : ∀ᶠ p in 𝓝[>] x, f x < f p := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
    (hf.mono Set.Ioi_subset_Ici_self)
  filter_upwards [h.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with p hp hpx
  have hpx : x < p := hpx
  rw [slope_def_field] at hp
  have := (div_pos_iff_of_pos_right (sub_pos.2 hpx)).1 hp
  linarith

open Filter Topology in
/-- **Claim** (Tirole, §5.3.2, p. 214). Symmetric firms with increasing marginal cost and efficient
rationing: at the competitive price `p*` (`2S(p*) = D(p*)`, `q* = S(p*) > 0`, `C'(q*) = p*`,
demand nonincreasing and differentiable at `p*`, supply nondecreasing), `p₁ = p₂ = p*` is not a
Nash equilibrium: some `p > p*` earns more against `p*` (footnote 5). -/
theorem claim_5_3_f {D C S : ℝ → ℝ} {D' ps : ℝ} (hanti : Antitone D) (hD : HasDerivAt D D' ps)
    (hS : Monotone S) (hcp : IsCompPrice D S S ps) (hq : 0 < S ps) (hC : HasDerivAt C ps (S ps)) :
    ¬ IsNashPair (drProfit D C S S) (drProfit D C S S) ps ps := by
  intro hne
  set qs := S ps with hqs
  have h2 : D ps = 2 * qs := by rw [← hcp]; ring
  have hf := rr_eventually_gt (footnote_5_5 hD h2 hC).hasDerivWithinAt hq
  have hev : ∀ᶠ p in 𝓝[>] ps, qs < D p :=
    nhdsWithin_le_nhds (hD.continuousAt.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨p, ⟨hfp, hDp⟩, hpp⟩ := ((hf.and hev).and self_mem_nhdsWithin).exists
  have hpp : ps < p := hpp
  have hmin : min (D ps) (S ps) = qs := by rw [h2]; exact min_eq_right (by linarith)
  have hsp : drSales D S S p ps = D p - qs := by
    rw [drSales_gt hpp, hmin]
    unfold effResid
    rw [max_eq_left (by linarith)]
    exact min_eq_left (by linarith [hanti hpp.le, hS hpp.le])
  have hss : drSales D S S ps ps = qs := by
    rw [drSales_eq, h2, ← hqs, min_eq_right (by linarith : qs ≤ 2 * qs)]
    rw [max_eq_left (by linarith)]
    exact min_eq_left (by linarith)
  have hdev := hne.1 p
  unfold drProfit at hdev
  rw [hsp, hss] at hdev
  have hfp' : ps * (D ps - qs) - C (D ps - qs) < p * (D p - qs) - C (D p - qs) := hfp
  rw [h2, show 2 * qs - qs = qs by ring] at hfp'
  linarith

/-- **Footnote 5, general rationing** (Tirole, p. 214). For any rationing rule giving a residual
demand `D̃(p, p*)` with `D̃(p*, p*) = q*` that is right-differentiable at `p = p*`, and
`C'(q*) = p*`,
the profit `pD̃(p, p*) − C(D̃(p, p*))` has right derivative `q* > 0` at `p*`, so it is locally
increasing in one's own price: some `p > p*` earns strictly more. -/
theorem footnote_5_5_b {R C : ℝ → ℝ} {R' ps qs : ℝ}
    (hR : HasDerivWithinAt R R' (Set.Ici ps) ps) (hR0 : R ps = qs) (hC : HasDerivAt C ps qs)
    (hq : 0 < qs) :
    HasDerivWithinAt (fun p => p * R p - C (R p)) qs (Set.Ici ps) ps ∧
      ∃ p, ps < p ∧ ps * R ps - C (R ps) < p * R p - C (R p) := by
  have hC' : HasDerivAt C ps (R ps) := by rw [hR0]; exact hC
  have hCR : HasDerivWithinAt (fun p => C (R p)) (ps * R') (Set.Ici ps) ps :=
    hC'.comp_hasDerivWithinAt ps hR
  have hf : HasDerivWithinAt (fun p => p * R p - C (R p)) qs (Set.Ici ps) ps := by
    convert (((hasDerivAt_id' ps).hasDerivWithinAt).mul hR).sub hCR using 1
    rw [hR0]
    ring
  refine ⟨hf, ?_⟩
  obtain ⟨p, hp, hpp⟩ := ((rr_eventually_gt hf hq).and self_mem_nhdsWithin).exists
  exact ⟨p, hpp, hp⟩

/-- A firm whose sales are its competitive supply at both prices gains from a higher price. -/
theorem rr_supply_gain {C S : ℝ → ℝ} (hcs : IsCompSupply C S) {a a' : ℝ} (ha : a < a')
    (hpos : 0 < S a) : a * S a - C (S a) < a' * S a' - C (S a') := by
  have h := (hcs a').2 (S a) (hcs a).1
  nlinarith

/-- **Footnote 7** (Tirole, p. 215), the pure-strategy intuition. Symmetric firms, efficient
rationing, competitive price `p*` (`2S(p*) = D(p*)`), nonincreasing demand, nondecreasing
competitive supply. If firm `i` charges the lowest price `pᵢ ≤ pⱼ` and `pᵢ < p*`, with
`S(pᵢ) > 0`, it sells its competitive supply (it is a local monopolist on that range) and gains by
raising its price slightly; for `pᵢ = pⱼ < p*` this is the reasoning of footnote 5. -/
theorem footnote_5_7 {D C S : ℝ → ℝ} {ps : ℝ} (hanti : Antitone D) (hcs : IsCompSupply C S)
    (hS : Monotone S) (hcp : IsCompPrice D S S ps) {a b : ℝ} (hab : a ≤ b) (has : a < ps)
    (hpos : 0 < S a) : ∃ a', drProfit D C S S a b < drProfit D C S S a' b := by
  have hq0 : 0 ≤ S ps := (hcs ps).1
  have h2 : D ps = 2 * S ps := by rw [← hcp]; ring
  have hSa : S a ≤ S ps := hS has.le
  have hDa : D ps ≤ D a := hanti has.le
  rcases lt_or_eq_of_le hab with hlt | heq
  · -- firm `i` strictly undercuts: raise the price within `(a, min b p*)`
    set a' := (a + min b ps) / 2 with ha'
    have hm : a < min b ps := lt_min hlt has
    have h1 : a < a' := by rw [ha']; linarith
    have h2' : a' < b := by rw [ha']; linarith [min_le_left b ps]
    have h3 : a' < ps := by rw [ha']; linarith [min_le_right b ps]
    refine ⟨a', ?_⟩
    have hs : drSales D S S a b = S a := by
      rw [drSales_lt hlt]; exact min_eq_right (by linarith)
    have hs' : drSales D S S a' b = S a' := by
      rw [drSales_lt h2']; exact min_eq_right (by linarith [hS h3.le, hanti h3.le])
    unfold drProfit
    rw [hs, hs']
    exact rr_supply_gain hcs h1 hpos
  · -- a tie below `p*`
    subst heq
    set a' := (a + ps) / 2 with ha'
    have h1 : a < a' := by rw [ha']; linarith
    have h3 : a' < ps := by rw [ha']; linarith
    refine ⟨a', ?_⟩
    have hmin : min (D a) (S a) = S a := min_eq_right (by linarith)
    have hs : drSales D S S a a = S a := by
      rw [drSales_eq, hmin, max_eq_right (by linarith)]
      exact min_eq_left (by linarith)
    have hs' : drSales D S S a' a = S a' := by
      rw [drSales_gt h1, hmin]
      unfold effResid
      have : S a' ≤ D a' - S a := by linarith [hS h3.le, hanti h3.le]
      rw [max_eq_left (by linarith [(hcs a').1])]
      exact min_eq_right this
    unfold drProfit
    rw [hs, hs']
    exact rr_supply_gain hcs h1 hpos

/-- **Claim** (Tirole, §5.3.2, p. 215), pure-strategy version: "both firms' prices exceed the
competitive price". Under the hypotheses of `claim_5_3_f` and footnote 7, in any pure-strategy
Nash equilibrium `(p₁, p₂)` in which both firms' competitive supplies at their prices are positive,
`p₁ ≥ p*` and `p₂ ≥ p*`, and the prices are not both equal to `p*`. -/
theorem claim_5_3_g {D C S : ℝ → ℝ} {D' ps : ℝ} (hanti : Antitone D) (hD : HasDerivAt D D' ps)
    (hcs : IsCompSupply C S) (hS : Monotone S) (hcp : IsCompPrice D S S ps) (hq : 0 < S ps)
    (hC : HasDerivAt C ps (S ps)) {p₁ p₂ : ℝ}
    (hne : IsNashPair (drProfit D C S S) (drProfit D C S S) p₁ p₂) (h1 : 0 < S p₁)
    (h2 : 0 < S p₂) : ps ≤ p₁ ∧ ps ≤ p₂ ∧ ¬ (p₁ = ps ∧ p₂ = ps) := by
  have low : ∀ a b, IsNashPair (drProfit D C S S) (drProfit D C S S) a b → 0 < S a →
      a ≤ b → ps ≤ a := by
    intro a b h ha hab
    by_contra hlt
    push Not at hlt
    obtain ⟨a', ha'⟩ := footnote_5_7 hanti hcs hS hcp hab hlt ha
    linarith [h.1 a']
  have hswap : IsNashPair (drProfit D C S S) (drProfit D C S S) p₂ p₁ := ⟨hne.2, hne.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total p₁ p₂ with h | h
    · exact low p₁ p₂ hne h1 h
    · linarith [low p₂ p₁ hswap h2 h]
  · rcases le_total p₁ p₂ with h | h
    · linarith [low p₁ p₂ hne h1 h]
    · exact low p₂ p₁ hswap h2 h
  · rintro ⟨rfl, rfl⟩
    exact claim_5_3_f hanti hD hS hcp hq hC hne

/-! ### Mixed strategies: no mass below the competitive price (p. 215) -/

/-- Below the competitive price a firm sells exactly its competitive supply, whatever its
rival's price (symmetric firms, efficient rationing). -/
theorem rr_sales_below {D S : ℝ → ℝ} {ps a b : ℝ} (hanti : Antitone D) (hS : Monotone S)
    (hS0 : ∀ p, 0 ≤ S p) (hcp : IsCompPrice D S S ps) (has : a < ps) :
    drSales D S S a b = S a := by
  have hSa : S a ≤ S ps := hS has.le
  have hDa : D ps ≤ D a := hanti has.le
  have h2 : D ps = 2 * S ps := by rw [← hcp]; ring
  have hps := hS0 ps
  rcases lt_trichotomy a b with h | rfl | h
  · rw [drSales_lt h]; exact min_eq_right (by linarith)
  · rw [drSales_eq, min_eq_right (by linarith : S a ≤ D a), max_eq_right (by linarith)]
    exact min_eq_left (by linarith)
  · rw [drSales_gt h]
    have hSb : S b ≤ S a := hS h.le
    have hm : min (D b) (S b) ≤ S b := min_le_right _ _
    unfold effResid
    refine min_eq_right ((le_max_left _ _).trans' ?_)
    linarith

open MeasureTheory in
/-- Against any mixed strategy `μ` of the rival, a price `a < p*` with `S(a) > 0` earns the
competitive profit `aS(a) − C(S(a))`, and the price `(a + p*)/2` earns strictly more: prices below
the competitive price are strictly dominated. -/
theorem rr_below_dominated {D C S : ℝ → ℝ} {ps a : ℝ} (hanti : Antitone D)
    (hcs : IsCompSupply C S) (hS : Monotone S) (hcp : IsCompPrice D S S ps) (has : a < ps)
    (hpos : 0 < S a) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ b, drProfit D C S S a b ∂μ < ∫ b, drProfit D C S S ((a + ps) / 2) b ∂μ := by
  have hS0 : ∀ p, 0 ≤ S p := fun p => (hcs p).1
  have e : ∀ x, x < ps → ∫ b, drProfit D C S S x b ∂μ = x * S x - C (S x) := fun x hx => by
    have : (fun b => drProfit D C S S x b) = fun _ => x * S x - C (S x) := by
      funext b; unfold drProfit; rw [rr_sales_below hanti hS hS0 hcp hx]
    rw [this, integral_const, probReal_univ, one_smul]
  rw [e a has, e _ (by linarith)]
  exact rr_supply_gain hcs (by linarith) hpos

open MeasureTheory in
/-- **Claim** (Tirole, §5.3.2, p. 215), mixed-strategy version of "both firms' prices exceed the
competitive price" (the existence of the mixed equilibrium is cited, not formalised). Symmetric
firms with competitive supply `S` (nondecreasing), nonincreasing demand, efficient rationing,
competitive price `p*`. If firm 1's mixed strategy `μ₁` is a best response to any mixed
strategy `μ₂` of firm 2 (no price earns more than `V₁`, almost every price drawn earns `V₁`),
then `μ₁` puts no mass on prices below `p*` at which its competitive supply is positive. -/
theorem claim_5_3_g_mixed {D C S : ℝ → ℝ} {ps : ℝ} (hanti : Antitone D)
    (hcs : IsCompSupply C S) (hS : Monotone S) (hcp : IsCompPrice D S S ps)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₂] {V₁ : ℝ}
    (hle : ∀ a, ∫ b, drProfit D C S S a b ∂μ₂ ≤ V₁)
    (hae : ∀ᵐ a ∂μ₁, ∫ b, drProfit D C S S a b ∂μ₂ = V₁) :
    μ₁ {a | a < ps ∧ 0 < S a} = 0 := by
  refine measure_mono_null (fun a ha => ?_) (ae_iff.1 hae)
  have h := rr_below_dominated hanti hcs hS hcp ha.1 ha.2 μ₂
  intro heq
  have := hle ((a + ps) / 2)
  linarith

/-! ### A concrete instance -/

/-- The hypotheses of `claim_5_3_f`, footnote 7 and `claim_5_3_g` hold for `D(p) = 3 − p`,
`C(q) = q²/2` (so `S(p) = max{p, 0}`): the competitive price is `p* = 1`, `q* = 1`, and `(1, 1)`
is not a Nash equilibrium. -/
theorem rr_quad_instance :
    Antitone (fun p : ℝ => 3 - p) ∧ HasDerivAt (fun p : ℝ => 3 - p) (-1) 1 ∧
      IsCompPrice (fun p => 3 - p) rrQuadSupply rrQuadSupply 1 ∧ 0 < rrQuadSupply 1 ∧
      HasDerivAt rrQuadCost 1 (rrQuadSupply 1) ∧
      ¬ IsNashPair (drProfit (fun p => 3 - p) rrQuadCost rrQuadSupply rrQuadSupply)
        (drProfit (fun p => 3 - p) rrQuadCost rrQuadSupply rrQuadSupply) 1 1 := by
  have hanti : Antitone (fun p : ℝ => 3 - p) := fun a b h => by simp only; linarith
  have hD : HasDerivAt (fun p : ℝ => 3 - p) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_sub 3
  have h1 : rrQuadSupply 1 = 1 := by unfold rrQuadSupply; norm_num
  have hcp : IsCompPrice (fun p => 3 - p) rrQuadSupply rrQuadSupply 1 := by
    unfold IsCompPrice; rw [h1]; norm_num
  have hC : HasDerivAt rrQuadCost 1 (rrQuadSupply 1) := by
    rw [h1]; exact rr_quad_convex.2 1
  exact ⟨hanti, hD, hcp, by rw [h1]; norm_num, hC,
    claim_5_3_f hanti hD rr_quad_compSupply.2 hcp (by rw [h1]; norm_num) hC⟩

/-- **Footnote 5, general rationing, instance** (Tirole, p. 214): proportional rationing. With
`D(p) = 3 − p`, `p* = 1`, `q* = 1` and `C(q) = q²/2`, the proportional residual demand
`D(p)(D(p*) − q*)/D(p*) = (3 − p)/2` equals `q*` at `p*` and is differentiable, so a price above
`p*` earns strictly more. -/
theorem footnote_5_5_b_instance :
    propResid (fun p => 3 - p) 1 1 1 = 1 ∧
      ∃ p, 1 < p ∧ 1 * propResid (fun p => 3 - p) 1 1 1 -
        rrQuadCost (propResid (fun p => 3 - p) 1 1 1) <
        p * propResid (fun p => 3 - p) 1 1 p - rrQuadCost (propResid (fun p => 3 - p) 1 1 p) := by
  have hR0 : propResid (fun p => 3 - p) 1 1 1 = 1 := by unfold propResid; norm_num
  have hR : HasDerivWithinAt (propResid (fun p => 3 - p) 1 1) (-1 / 2) (Set.Ici 1) 1 := by
    have h := (((hasDerivAt_id (1 : ℝ)).const_sub 3).mul_const ((3 - 1 - 1) / (3 - 1) : ℝ))
    unfold propResid
    convert h.hasDerivWithinAt using 1
    all_goals norm_num
  have hC : HasDerivAt rrQuadCost 1 1 := rr_quad_convex.2 1
  exact ⟨hR0, (footnote_5_5_b hR hR0 hC one_pos).2⟩

end TIO.ShortRunPriceCompetition
