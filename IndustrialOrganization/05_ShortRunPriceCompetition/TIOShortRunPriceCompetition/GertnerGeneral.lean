/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.RationingTiming

/-!
# Exercise 5.9 (i) for joint mixed strategies over `(q, p)`

Tirole, *The Theory of Industrial Organization*, §5.7.2.4, Exercise 5.9 (i), p. 233, and its
Answer, p. 236. In Gertner's simultaneous quantity–price game a mixed strategy is a probability
measure `σᵢ` on pairs `(q, p)`: output and price may be randomised jointly. `IsGertnerJointEqm`
is a mixed equilibrium in this strategy space (expected sales `gjSales`, payoff `gjProfit`);
the strategies of `IsGertnerMixedEqm` (price drawn from `μᵢ`, output `D(p)`) are the special case
`gjLift D μᵢ` (`isGertnerJointEqm_lift_iff`), and `exercise_5_9_i_mixed_of_joint` recovers
`exercise_5_9_i` from the general theorem.

* `gertnerJoint_values_eq`: in every joint equilibrium both firms earn the same payoff `V ≥ 0`
  (the Answer's "lowest prices" step), when the residual demand at the higher price is at most
  the demand at that price (`res pₗ s pₕ ≤ D(pₕ)`).
* `exercise_5_9_i_joint`: both firms make zero profit in every joint equilibrium in which neither
  firm produces less than the demand at its price with positive probability (`D(p) ≤ q` almost
  surely; output may be random and may exceed demand). The proof is the Answer's: lowest prices
  (`gj_bottom`), highest prices without a common atom (`gj_top_noatom`), and a common atom at the
  top (`gj_atom_point`: each firm then produces exactly `D(u)` and would have to win every tie).
* `exercise_5_9_i_joint_noCommonAtom`: zero profit in every joint equilibrium whose two price
  distributions have no common atom (output may then fall short of demand), when
  `res pₗ s pₕ ≤ D(pₕ)`. At the lowest price at which some firm under-produces, an
  under-producing pair earns only from residual demand left by rival under-production at still
  lower prices (`gj_under_point`), of which there is almost none (`gj_no_underproduction`).
* `exercise_5_9_i_joint_general`: zero profit in every joint equilibrium, under-production and
  common atoms allowed, for rules whose tie sales never exceed half the demand
  (`tie ≤ D(p)/2`; implied when tie sales do not depend on the rival's output,
  `gj_tie_half_of_indep`) and whose residual demand is at most the demand at the higher price
  and does not fall as that price falls. `gj_under_point_tie`: at any price, an under-producing
  pair earns only from rival under-production at lower prices. Efficient and proportional
  rationing with equal sharing at ties qualify (`exercise_5_9_i_joint_eff`,
  `exercise_5_9_i_joint_prop`).
* `exercise_5_9_i_joint_all_rules`: zero profit in every joint equilibrium for every rule in
  `GertnerRule` with `res pₗ s pₕ ≤ D(pₕ)`, with no restriction on ties or on how the residual
  varies with the price. Any under-producing pair earns at most
  `(p·Pr{pⱼ ≥ p} − c)q + p·(unserved rival demand below p)` (`gj_under_point_all`), while
  undercutting earns `(p·Pr{pⱼ ≥ p} − c)D(p)`. So under-production is bounded by a multiple of
  the rival's unserved demand below (`gj_under_bound_all`), and a descent on unserved demand
  (`gjUnserved`, `gj_no_underproduction_all`) shows that nobody under-produces.
* `gertnerJoint_pos_needs_underproduction`: a positive-profit joint equilibrium must have
  under-production (`q < D(p)`) with positive probability.

Departures: a joint strategy must give every pure deviation well-defined (integrable) expected
sales (`IsGertnerBR.integrable`; automatic for the lifted strategies), and the payoff-equality
and no-common-atom results assume `res pₗ s pₕ ≤ D(pₕ)` (consumers do not buy above their
valuation), which `GertnerRule` does not impose but efficient and proportional rationing satisfy.
-/

namespace TIO.ShortRunPriceCompetition

open MeasureTheory Filter Topology

variable {D : ℝ → ℝ} {res tie : ℝ → ℝ → ℝ → ℝ}

/-! ### Joint strategies -/

/-- Expected sales of the pure choice `(q, p)` when the rival plays the joint mixed strategy `σ`
over pairs `(qⱼ, pⱼ)`. -/
noncomputable def gjSales (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (σ : Measure (ℝ × ℝ))
    (q p : ℝ) : ℝ :=
  ∫ y, gSales D res tie q p y.1 y.2 ∂σ

/-- Expected profit of `(q, p)` against the joint mixed strategy `σ`: cost `cq` is paid whether
or not the output is sold. -/
noncomputable def gjProfit (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (σ : Measure (ℝ × ℝ))
    (q p : ℝ) : ℝ :=
  p * gjSales D res tie σ q p - c * q

variable (D res tie) in
/-- Firm `i`'s side of a joint mixed equilibrium: `σ` is a probability measure on pairs
`(q, p)` with `q ≥ 0` almost surely; against the rival's `σ'` every pure deviation `(q, p)` with
`q ≥ 0` has well-defined expected sales and earns at most `V`, and almost every pair drawn from
`σ` earns exactly `V`. -/
structure IsGertnerBR (c : ℝ) (σ σ' : Measure (ℝ × ℝ)) (V : ℝ) : Prop where
  /-- The strategy is a probability measure. -/
  prob : IsProbabilityMeasure σ
  /-- Outputs are nonnegative almost surely. -/
  nonneg : ∀ᵐ x ∂σ, 0 ≤ x.1
  /-- Expected sales against the rival are well defined. -/
  integrable : ∀ q p, 0 ≤ q → Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ'
  /-- No pure deviation earns more than `V`. -/
  le : ∀ q p, 0 ≤ q → gjProfit D res tie c σ' q p ≤ V
  /-- Almost every pair played earns `V`. -/
  ae_eq : ∀ᵐ x ∂σ, gjProfit D res tie c σ' x.1 x.2 = V

/-- A mixed-strategy equilibrium of Gertner's quantity–price game with joint strategies
`σ₁, σ₂` over `(q, p)` and equilibrium payoffs `V₁, V₂`. -/
def IsGertnerJointEqm (D : ℝ → ℝ) (res tie : ℝ → ℝ → ℝ → ℝ) (c : ℝ) (σ1 σ2 : Measure (ℝ × ℝ))
    (V1 V2 : ℝ) : Prop :=
  IsGertnerBR D res tie c σ1 σ2 V1 ∧ IsGertnerBR D res tie c σ2 σ1 V2

/-! ### Pointwise sales bounds -/

/-- Against a rival `(qⱼ, b)` that produces at least the demand `D(b)` at its price, a firm
choosing `(q, p)` sells at most `D(p)`, and nothing when undercut (no residual demand is left). -/
theorem gj_sales_full (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {q p qj b : ℝ}
    (hq : 0 ≤ q) (hf : D b ≤ qj) :
    gSales D res tie q p qj b ≤ D p ∧ (b < p → gSales D res tie q p qj b = 0) := by
  have hqj : 0 ≤ qj := (hnn b).trans hf
  have hlow : b < p → gSales D res tie q p qj b = 0 := by
    intro h
    have h1 := R.resid_le b (min qj (D b)) p h (le_min hqj (hnn b)) (min_le_right _ _)
    have h2 := R.resid_ge b (min qj (D b)) p h (le_min hqj (hnn b)) (min_le_right _ _)
    rw [min_eq_right hf] at h1 h2
    rw [sub_self, max_self] at h1
    have h0 : res b (D b) p = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
    rw [gSales_gt h, min_eq_right hf, h0, min_eq_right hq]
  refine ⟨?_, hlow⟩
  rcases lt_trichotomy p b with h | rfl | h
  · rw [gSales_lt h]; exact min_le_right _ _
  · rw [gSales_eq]
    have := R.tie_sum p q qj hq hqj
    have := R.tie_nonneg p qj q hqj hq
    linarith
  · rw [hlow h]; exact hnn p

/-- If the residual demand at the higher price never exceeds the demand at that price, sales
at price `p` never exceed `D(p)`. -/
theorem gj_sales_resD (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph) {q p qj b : ℝ}
    (hq : 0 ≤ q) (hqj : 0 ≤ qj) : gSales D res tie q p qj b ≤ D p := by
  rcases lt_trichotomy p b with h | rfl | h
  · rw [gSales_lt h]; exact min_le_right _ _
  · rw [gSales_eq]
    have := R.tie_sum p q qj hq hqj
    have := R.tie_nonneg p qj q hqj hq
    linarith
  · rw [gSales_gt h]
    exact (min_le_right _ _).trans (hresD b _ p h (le_min hqj (hnn b)) (min_le_right _ _))

/-- Efficient rationing never leaves more residual demand than the demand at the higher
price. -/
theorem gEffRes_le_D (hnn : ∀ p, 0 ≤ D p) (pl s ph : ℝ) (_ : pl < ph) (hs : 0 ≤ s)
    (_ : s ≤ D pl) : gEffRes D pl s ph ≤ D ph :=
  max_le (by linarith) (hnn ph)

/-- Proportional rationing never leaves more residual demand than the demand at the higher
price. -/
theorem propResid_le_D (hnn : ∀ p, 0 ≤ D p) (pl s ph : ℝ) (_ : pl < ph) (hs : 0 ≤ s)
    (_ : s ≤ D pl) : propResid D pl s ph ≤ D ph := by
  unfold propResid
  rcases (hnn pl).lt_or_eq with hD | hD
  · exact mul_le_of_le_one_right (hnn ph) (div_le_one_of_le₀ (by linarith) hD.le)
  · rw [← hD, div_zero, mul_zero]
    exact hnn ph

/-- Against a rival producing at least the demand at its price, sales at price `p` are at most
`q` when the rival's price is `≥ p` and zero otherwise. -/
theorem gj_sales_full_ind (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {q p qj b : ℝ}
    (hq : 0 ≤ q) (hf : D b ≤ qj) :
    gSales D res tie q p qj b ≤ (Set.Ici p).indicator (fun _ => q) b := by
  by_cases hb : p ≤ b
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hb)]
    exact (gSales_bounds R hnn hq ((hnn b).trans hf)).2
  · rw [Set.indicator_of_notMem (by simpa using hb), (gj_sales_full R hnn hq hf).2 (not_le.1 hb)]

/-- Undercutting pays in full: producing `D(x)` at price `x` sells `D(x)` whenever the rival's
price is above `x`. -/
theorem gj_sales_undercut (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {x qj b : ℝ}
    (hqj : 0 ≤ qj) : (Set.Ioi x).indicator (fun _ => D x) b ≤ gSales D res tie (D x) x qj b := by
  by_cases hb : x < b
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hb), gSales_lt hb, min_self]
  · rw [Set.indicator_of_notMem (by simpa using hb)]
    exact (gSales_bounds R hnn (hnn x) hqj).1

/-! ### Expected sales -/

/-- The price marginal `σ ∘ snd⁻¹` of a joint strategy gives the probability of a price set. -/
theorem gj_marg_real (σ : Measure (ℝ × ℝ)) {s : Set ℝ} (hs : MeasurableSet s) :
    (σ.map Prod.snd).real s = σ.real (Prod.snd ⁻¹' s) :=
  map_measureReal_apply measurable_snd hs

/-- Expected sales are between `0` and the output. -/
theorem gjSales_bounds (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {σ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure σ] (hσ : ∀ᵐ y ∂σ, 0 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ) :
    0 ≤ gjSales D res tie σ q p ∧ gjSales D res tie σ q p ≤ q := by
  have hb : ∀ᵐ y ∂σ, 0 ≤ gSales D res tie q p y.1 y.2 ∧ gSales D res tie q p y.1 y.2 ≤ q := by
    filter_upwards [hσ] with y hy using gSales_bounds R hnn hq hy
  refine ⟨integral_nonneg_of_ae (hb.mono fun y hy => hy.1), ?_⟩
  have := integral_mono_ae hi (integrable_const q) (hb.mono fun y hy => hy.2)
  simpa [gjSales] using this

/-- Expected sales are at most `D(p)` when sales are almost surely at most `D(p)`. -/
theorem gjSales_le_D {σ : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ] {q p : ℝ}
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ)
    (h : ∀ᵐ y ∂σ, gSales D res tie q p y.1 y.2 ≤ D p) : gjSales D res tie σ q p ≤ D p := by
  have := integral_mono_ae hi (integrable_const (D p)) h
  simpa [gjSales] using this

/-- Against a rival producing at least demand, expected sales at price `p` are at most
`q·Pr{pⱼ ≥ p}`. -/
theorem gjSales_le_Ici (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {σ : Measure (ℝ × ℝ)}
    (hf : ∀ᵐ y ∂σ, D y.2 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q)
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ) [IsFiniteMeasure σ] :
    gjSales D res tie σ q p ≤ q * (σ.map Prod.snd).real (Set.Ici p) := by
  have hm : MeasurableSet (Prod.snd ⁻¹' Set.Ici p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ici
  have hle : ∀ᵐ y ∂σ, gSales D res tie q p y.1 y.2 ≤
      (Prod.snd ⁻¹' Set.Ici p).indicator (fun _ => q) y := by
    filter_upwards [hf] with y hy
    have := gj_sales_full_ind R hnn (p := p) hq hy
    simpa [Set.indicator, Set.mem_preimage] using this
  have := integral_mono_ae hi ((integrable_const q).indicator hm) hle
  rw [integral_indicator_const _ hm, smul_eq_mul] at this
  rw [gj_marg_real σ measurableSet_Ici, mul_comm]
  exact this

/-- Expected sales of the undercutting choice `(D(x), x)` are at least `D(x)·Pr{pⱼ > x}`. -/
theorem gjSales_ge_Ioi (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {σ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure σ] (hσ : ∀ᵐ y ∂σ, 0 ≤ y.1) {x : ℝ}
    (hi : Integrable (fun y : ℝ × ℝ => gSales D res tie (D x) x y.1 y.2) σ) :
    D x * (σ.map Prod.snd).real (Set.Ioi x) ≤ gjSales D res tie σ (D x) x := by
  have hm : MeasurableSet (Prod.snd ⁻¹' Set.Ioi x : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioi
  have hle : ∀ᵐ y ∂σ, (Prod.snd ⁻¹' Set.Ioi x).indicator (fun _ => D x) y ≤
      gSales D res tie (D x) x y.1 y.2 := by
    filter_upwards [hσ] with y hy
    have := gj_sales_undercut R hnn (x := x) (b := y.2) hy
    simpa [Set.indicator, Set.mem_preimage] using this
  have := integral_mono_ae ((integrable_const (D x)).indicator hm) hi hle
  rw [integral_indicator_const _ hm, smul_eq_mul] at this
  rw [gj_marg_real σ measurableSet_Ioi, mul_comm]
  exact this

/-! ### Payoff facts -/

/-- Producing nothing earns zero, so equilibrium payoffs are nonnegative. -/
theorem gj_value_nonneg (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p)
    {c V : ℝ} {σ σ' : Measure (ℝ × ℝ)} (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) : 0 ≤ V := by
  have h0 : gjSales D res tie σ' 0 0 = 0 := by
    unfold gjSales
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h'] with y hy
    have := gSales_bounds (a := 0) (b := y.2) R hnn le_rfl hy
    exact le_antisymm this.2 this.1
  have := E.le 0 0 le_rfl
  unfold gjProfit at this
  rw [h0] at this
  linarith

/-- Arithmetic of a positive payoff `ps − cq = V > 0` with sales `0 ≤ s ≤ q`, `s ≤ d`: the
price exceeds `c`, demand `d` is positive and `V ≤ (p − c)d`. -/
theorem gj_arith {c p q s d V : ℝ} (hc : 0 < c) (h0 : 0 ≤ s) (hq : s ≤ q) (hd : s ≤ d)
    (hV : 0 < V) (he : p * s - c * q = V) : c < p ∧ 0 < d ∧ V ≤ (p - c) * d := by
  have hp : 0 < p := by
    by_contra hp
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hp)) h0]
  have h1 : V ≤ (p - c) * s := by nlinarith
  have hcp : c < p := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) h0]
  refine ⟨hcp, ?_, h1.trans (mul_le_mul_of_nonneg_left hd (by linarith))⟩
  by_contra h
  have : s ≤ 0 := hd.trans (not_lt.1 h)
  nlinarith

/-- At almost every pair played with a positive payoff `V`, if sales never exceed demand,
the price exceeds `c`, demand is positive and `V ≤ (p − c)D(p)`. -/
theorem gj_point_pos (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ} (hc : 0 < c)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1)
    (hS : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤ D p) (hV : 0 < V) :
    ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2 := by
  filter_upwards [E.ae_eq, E.nonneg] with x hx hx0
  obtain ⟨b0, b1⟩ := gjSales_bounds R hnn h' hx0 (E.integrable x.1 x.2 hx0)
  exact gj_arith hc b0 b1 (gjSales_le_D (E.integrable x.1 x.2 hx0) (hS x.1 x.2 hx0)) hV hx

/-- Against a rival producing at least demand, almost every pair `(q, p)` played with a
positive payoff has `p·Pr{pⱼ ≥ p} > c`. -/
theorem gj_point_top (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ} (hc : 0 < c)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (hf' : ∀ᵐ y ∂σ', D y.2 ≤ y.1) (hV : 0 < V) :
    ∀ᵐ x ∂σ, c < x.2 * (σ'.map Prod.snd).real (Set.Ici x.2) := by
  have h' : ∀ᵐ y ∂σ', 0 ≤ y.1 := hf'.mono fun y hy => (hnn y.2).trans hy
  have hS : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    hf'.mono fun y hy => (gj_sales_full R hnn hq hy).1
  filter_upwards [E.ae_eq, E.nonneg, gj_point_pos R hnn hc E h' hS hV] with x hx hx0 hpos
  have hi := E.integrable x.1 x.2 hx0
  have hle := gjSales_le_Ici R hnn hf' hx0 hi
  obtain ⟨b0, b1⟩ := gjSales_bounds R hnn h' hx0 hi
  unfold gjProfit at hx
  have hp : 0 < x.2 := hc.trans hpos.1
  have hH : 0 ≤ (σ'.map Prod.snd).real (Set.Ici x.2) := measureReal_nonneg
  by_contra hcon
  nlinarith [mul_le_mul_of_nonneg_left hle hp.le, mul_nonneg hx0 (sub_nonneg.2 (not_lt.1 hcon))]

/-- The undercutting bound: for every `x ≥ 0`, `(x·Pr{pⱼ > x} − c)D(x) ≤ V`. -/
theorem gj_undercut (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ}
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) {x : ℝ} (hx : 0 ≤ x) :
    (x * (σ'.map Prod.snd).real (Set.Ioi x) - c) * D x ≤ V := by
  have hge := gjSales_ge_Ioi R hnn h' (E.integrable (D x) x (hnn x))
  have := E.le (D x) x (hnn x)
  unfold gjProfit at this
  nlinarith [mul_le_mul_of_nonneg_left hge hx]

/-! ### Lowest prices: equal payoffs -/

/-- If a property holds almost everywhere and `μ(s) ≠ 0`, it holds at some point of `s`. -/
theorem gj_exists_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂μ, P x) {s : Set α} (hs : μ s ≠ 0) : ∃ x ∈ s, P x := by
  by_contra hne
  push Not at hne
  exact hs (measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h))

/-- An almost-sure property of the price transfers to the price marginal. -/
theorem gj_ae_marg {σ : Measure (ℝ × ℝ)} {P : ℝ → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ x ∂σ, P x.2) : ∀ᵐ p ∂σ.map Prod.snd, P p :=
  (ae_map_iff measurable_snd.aemeasurable hP).2 h

/-- The lowest-price argument on a price distribution `ν`. Let `ℓ` be the bottom of the
support of `ν` (`ν(−∞, c] = 0` for some `c`). If `V ≤ g(p)` for `ν`-almost every `p` and
`g(p) ≤ W` at every price `p` below the support (`ν(−∞, p] = 0`), with `g` continuous, then
`V ≤ g(ℓ) ≤ W`. -/
theorem gj_bottom {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : Continuous g)
    {V W c : ℝ} (hc : ν (Set.Iic c) = 0) (hae : ∀ᵐ p ∂ν, V ≤ g p)
    (hW : ∀ p, ν (Set.Iic p) = 0 → g p ≤ W) : V ≤ W := by
  set S := {p | ν (Set.Iic p) = 0} with hS
  have hcS : c ∈ S := hc
  have hbdd : BddAbove S := by
    by_contra h
    have hall : ∀ p, ν (Set.Iic p) = 0 := fun p => by
      obtain ⟨s, hs, hps⟩ := not_bddAbove_iff.1 h p
      exact measure_mono_null (Set.Iic_subset_Iic.2 hps.le) hs
    have hT := tendsto_measure_Iic_atTop ν
    simp only [hall, measure_univ] at hT
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hT)
  have hbelow : ∀ p, p < sSup S → ν (Set.Iic p) = 0 := fun p hp => by
    obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact measure_mono_null (Set.Iic_subset_Iic.2 hps.le) hs
  have h1 : V ≤ g (sSup S) := by
    by_contra h1
    push Not at h1
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.1 ((hg.tendsto (sSup S)).eventually (gt_mem_nhds h1))
    have hne : ν (Set.Iic (sSup S + ε / 2)) ≠ 0 := fun h0 => by
      have := le_csSup hbdd (show sSup S + ε / 2 ∈ S from h0)
      linarith
    have hlow : ∀ᵐ p ∂ν, sSup S - ε / 2 < p :=
      ae_iff.2 (measure_mono_null (fun p hp => not_lt.1 hp) (hbelow _ (by linarith)))
    obtain ⟨p, hp, hpv, hpl⟩ := gj_exists_of_ae (hae.and hlow) hne
    have hp : p ≤ sSup S + ε / 2 := hp
    have : g p < V := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith
  have h2 : g (sSup S) ≤ W := by
    by_contra h2
    push Not at h2
    have hev : ∀ᶠ x in 𝓝[<] (sSup S), W < g x :=
      nhdsWithin_le_nhds ((hg.tendsto (sSup S)).eventually (lt_mem_nhds h2))
    obtain ⟨x, hx1, hx2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (hW x (hbelow x hx2)) (not_le.2 hx1)
  linarith

/-- Exercise 5.9 (i), the lowest prices, for joint strategies: if firm 2 earns `V₂ > 0` and
its sales never exceed demand, then `V₂ ≤ V₁`: firm 1 can undercut firm 2's lowest prices,
where firm 2 earns at most `(p − c)D(p)`. -/
theorem gj_le_of_pos (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c V1 V2 : ℝ} (hc : 0 < c) {σ1 σ2 : Measure (ℝ × ℝ)}
    (E1 : IsGertnerBR D res tie c σ1 σ2 V1) (E2 : IsGertnerBR D res tie c σ2 σ1 V2)
    (hS : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p) (hV2 : 0 < V2) :
    V2 ≤ V1 := by
  have := E1.prob
  have := E2.prob
  have hpt := gj_point_pos R hnn hc E2 E1.nonneg hS hV2
  have hg : Continuous fun p => (p - c) * D p := (continuous_id.sub continuous_const).mul hcont
  refine gj_bottom (ν := σ2.map Prod.snd) hg (c := c) ?_ ?_ ?_
  · have := gj_ae_marg (σ := σ2) (P := fun p => c < p) measurableSet_Ioi
      (hpt.mono fun x hx => hx.1)
    exact measure_mono_null (fun p hp => not_lt.2 hp) (ae_iff.1 this)
  · exact gj_ae_marg (P := fun p => V2 ≤ (p - c) * D p)
      (measurableSet_le measurable_const hg.measurable) (hpt.mono fun x hx => hx.2.2)
  · intro p hp
    rw [Measure.map_apply measurable_snd measurableSet_Iic] at hp
    have hae : ∀ᵐ y ∂σ2, p < y.2 := ae_iff.2 (measure_mono_null (fun y hy => not_lt.1 hy) hp)
    have hES : gjSales D res tie σ2 (D p) p = D p := by
      unfold gjSales
      rw [integral_congr_ae (g := fun _ => D p)
        (hae.mono fun y hy => by simp only [gSales_lt hy, min_self])]
      simp
    have := E1.le (D p) p (hnn p)
    unfold gjProfit at this
    rw [hES] at this
    linarith

/-- **Exercise 5.9 (i), equal payoffs** (Tirole, pp. 233, 236), for joint mixed strategies over
`(q, p)`. If the residual demand at the higher price never exceeds the demand at that price
(`res pₗ s pₕ ≤ D(pₕ)`, true for efficient and proportional rationing), then in every joint
mixed equilibrium both firms earn the same payoff, and it is nonnegative. -/
theorem gertnerJoint_values_eq (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c : ℝ} (hc : 0 < c)
    {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ} (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) :
    V1 = V2 ∧ 0 ≤ V1 := by
  obtain ⟨E1, E2⟩ := E
  have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have h01 := gj_value_nonneg R hnn E1 E2.nonneg
  have h02 := gj_value_nonneg R hnn E2 E1.nonneg
  have a : 0 < V1 → V1 ≤ V2 := gj_le_of_pos R hcont hnn hc E2 E1 hS2
  have b : 0 < V2 → V2 ≤ V1 := gj_le_of_pos R hcont hnn hc E1 E2 hS1
  rcases h01.lt_or_eq with h | h
  · exact ⟨le_antisymm (a h) (b (h.trans_le (a h))), h01⟩
  · rcases h02.lt_or_eq with h' | h'
    · exact absurd (b h') (by linarith)
    · exact ⟨h.symm.trans h', h01⟩

/-! ### Highest prices -/

/-- The top of the support of a price distribution `ν` all of whose prices satisfy `c < p` and
`D(p) > 0`, with `D(p̄) = 0`: there is `u ≥ c` with `Pr{p ≥ x} > 0` for `x < u` and
`Pr{p > u} = 0`. -/
theorem gj_top_facts (hanti : Antitone D) {c pb : ℝ} (hpb : D pb = 0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hgood : ∀ᵐ p ∂ν, c < p ∧ 0 < D p) :
    ∃ u, c ≤ u ∧ (∀ p, p < u → 0 < ν.real (Set.Ici p)) ∧ ν (Set.Ioi u) = 0 := by
  set S := {p | 0 < ν.real (Set.Ici p)} with hS
  have hcS : c ∈ S := by
    have h0 : ν (Set.Iic c) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hgood)
      exact fun h => absurd h.1 (not_lt.2 hp)
    have hs := ks_real_sum ν c
    have h1 : ν.real {c} = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) h0)
    have h2 : ν.real (Set.Iio c) = 0 := (measureReal_eq_zero_iff).2
      (measure_mono_null Set.Iio_subset_Iic_self h0)
    change 0 < ν.real (Set.Ici c)
    rw [ks_real_Ici]
    linarith
  have hbdd : BddAbove S := by
    refine ⟨pb, fun p hp => ?_⟩
    by_contra hlt
    have h0 : ν (Set.Ici p) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hgood)
      intro h
      have : D x ≤ D pb := hanti ((not_le.1 hlt).le.trans hx)
      linarith [h.2]
    have : ν.real (Set.Ici p) = 0 := (measureReal_eq_zero_iff).2 h0
    change 0 < ν.real (Set.Ici p) at hp
    linarith
  refine ⟨sSup S, le_csSup hbdd hcS, fun p hp => ?_, ?_⟩
  · obtain ⟨a, ha, hpa⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact lt_of_lt_of_le ha (measureReal_mono (Set.Ici_subset_Ici.2 hpa.le))
  · rw [ks_Ioi_iUnion]
    refine measure_iUnion_null fun n => ?_
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n : ℝ) + 1) ∉ S := fun h => by
      have := le_csSup hbdd h
      linarith
    have h0 : ν.real (Set.Ici (sSup S + 1 / ((n : ℝ) + 1))) = 0 :=
      le_antisymm (not_lt.1 hnot) measureReal_nonneg
    exact measure_mono_null Set.Ioi_subset_Ici_self ((measureReal_eq_zero_iff).1 h0)

/-- Exercise 5.9 (i), the highest prices without a rival atom: if firm 1's support reaches `u`,
the rival never charges `u` or more, and almost every price `p` firm 1 charges has
`p·Pr{pⱼ ≥ p} > c`, there is a contradiction (firm 1's prices near `u` almost never sell). -/
theorem gj_top_noatom {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) {ν1 ν2 : Measure ℝ}
    [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2]
    (hu1 : ∀ p, p < u → 0 < ν1.real (Set.Ici p)) (hIci : ν2 (Set.Ici u) = 0)
    (hpt : ∀ᵐ p ∂ν1, c < p * ν2.real (Set.Ici p)) : False := by
  have hu : 0 < u := by linarith
  have hT := tendsto_measure_iInter_atTop (μ := ν2)
    (s := fun n : ℕ => Set.Ici (u - 1 / ((n : ℝ) + 1)))
    (fun n => measurableSet_Ici.nullMeasurableSet)
    (fun n k hnk => Set.Ici_subset_Ici.2 (by
      have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
      linarith)) ⟨0, measure_ne_top _ _⟩
  rw [g9_Ici_iInter, hIci] at hT
  have hcu' : 0 < c / u := div_pos hc hu
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hcu'))).exists
  set p0 := u - 1 / ((n : ℝ) + 1) with hp0
  have hn' : ν2.real (Set.Ici p0) < c / u := ENNReal.toReal_lt_of_lt_ofReal hn
  have hp0u : p0 < u := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hnull : ν1 (Set.Ici p0) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hpt)
    intro hxv
    have hx : p0 ≤ x := hx
    have h1 : ν2.real (Set.Ici x) ≤ ν2.real (Set.Ici p0) :=
      measureReal_mono (Set.Ici_subset_Ici.2 hx)
    rcases le_or_gt x u with hxu | hxu
    · have h2 : u * ν2.real (Set.Ici p0) < c := by
        rwa [lt_div_iff₀ hu, mul_comm] at hn'
      nlinarith [mul_le_mul hxu h1 measureReal_nonneg hu.le]
    · have h0 : ν2.real (Set.Ici x) = 0 := (measureReal_eq_zero_iff).2
        (measure_mono_null (Set.Ici_subset_Ici.2 hxu.le) hIci)
      rw [h0, mul_zero] at hxv
      linarith
  have := hu1 p0 hp0u
  rw [(measureReal_eq_zero_iff).2 hnull] at this
  exact lt_irrefl _ this

/-- The undercutting bound in the limit: if `(x·Pr{pⱼ > x} − c)D(x) ≤ V` for all `x ≥ 0`, then
`(u·Pr{pⱼ = u} − c)D(u) ≤ V` for `u > 0` (undercut an atom at `u` slightly). -/
theorem gj_undercut_limit (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c V u : ℝ} (hu : 0 < u)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ x, 0 ≤ x → (x * ν.real (Set.Ioi x) - c) * D x ≤ V) :
    (u * ν.real {u} - c) * D u ≤ V := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun x => (x * ν.real {u} - c) * D x) (𝓝[<] u)
      (𝓝 ((u * ν.real {u} - c) * D u)) :=
    ((((continuous_id.mul continuous_const).sub continuous_const).mul hcont).tendsto u).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[<] u, V < (x * ν.real {u} - c) * D x ∧ 0 < x :=
    (hlim.eventually (lt_mem_nhds hlt)).and (nhdsWithin_le_nhds (lt_mem_nhds hu))
  obtain ⟨x, ⟨hx1, hx0⟩, hxu⟩ := (hev.and self_mem_nhdsWithin).exists
  have hxu : x < u := hxu
  have hmx : ν.real {u} ≤ ν.real (Set.Ioi x) :=
    measureReal_mono (Set.singleton_subset_iff.2 (Set.mem_Ioi.2 hxu))
  have := h x hx0.le
  nlinarith [mul_le_mul_of_nonneg_left hmx (mul_nonneg hx0.le (hnn x))]

/-- A common atom at the top price `u`, against a rival producing at least demand. A pair
`(q, u)` earning `V > 0` when the rival never charges more than `u` must produce exactly
`q = D(u) > 0` and win every tie: almost every rival pair at price `u` leaves it the whole demand
`D(u)`. -/
theorem gj_atom_point (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V u q : ℝ}
    (hc : 0 < c) (hcu : c ≤ u) {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ']
    (E : IsGertnerBR D res tie c σ σ' V) (hf' : ∀ᵐ y ∂σ', D y.2 ≤ y.1) (hV : 0 < V)
    (hu' : σ'.map Prod.snd (Set.Ioi u) = 0)
    (hund : (u * (σ'.map Prod.snd).real {u} - c) * D u ≤ V) (hq : 0 ≤ q)
    (hqv : gjProfit D res tie c σ' q u = V) :
    q = D u ∧ 0 < D u ∧ ∀ᵐ y ∂σ', y.2 = u → gSales D res tie (D u) u y.1 y.2 = D u := by
  have hu : 0 < u := by linarith
  set A : Set (ℝ × ℝ) := Prod.snd ⁻¹' {u} with hA
  have hAm : MeasurableSet A := measurable_snd (measurableSet_singleton u)
  have hm : (σ'.map Prod.snd).real {u} = σ'.real A :=
    gj_marg_real σ' (measurableSet_singleton u)
  have hle_u : ∀ᵐ y ∂σ', y.2 ≤ u := by
    rw [Measure.map_apply measurable_snd measurableSet_Ioi] at hu'
    exact ae_iff.2 (measure_mono_null (fun y hy => not_le.1 hy) hu')
  have hbd : ∀ q', 0 ≤ q' → ∀ᵐ y ∂σ', gSales D res tie q' u y.1 y.2 ≤
      A.indicator (fun _ => min q' (D u)) y := by
    intro q' hq'
    filter_upwards [hf', hle_u] with y hy hyu
    rcases hyu.lt_or_eq with h | h
    · rw [(gj_sales_full R hnn hq' hy).2 h, Set.indicator_of_notMem (by simp [A, h.ne])]
    · rw [Set.indicator_of_mem (by simp [A, h])]
      exact le_min (gSales_bounds R hnn hq' ((hnn _).trans hy)).2 (gj_sales_full R hnn hq' hy).1
  have hES : ∀ q', 0 ≤ q' → gjSales D res tie σ' q' u ≤ σ'.real A * min q' (D u) := by
    intro q' hq'
    have := integral_mono_ae (E.integrable q' u hq') ((integrable_const _).indicator hAm)
      (hbd q' hq')
    rwa [integral_indicator_const _ hAm, smul_eq_mul] at this
  rw [hm] at hund
  have hm0 : 0 ≤ σ'.real A := measureReal_nonneg
  have hE := hES q hq
  unfold gjProfit at hqv
  have hDu0 := hnn u
  have hqD : q = D u := by
    rcases le_total q (D u) with h | h
    · rw [min_eq_left h] at hE
      have hk1 : V ≤ (u * σ'.real A - c) * q := by
        nlinarith [mul_le_mul_of_nonneg_left hE hu.le]
      have hk : 0 < u * σ'.real A - c := by
        by_contra hk
        nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hk)) hq]
      exact le_antisymm h (le_of_mul_le_mul_left (hund.trans hk1) hk)
    · rw [min_eq_right h] at hE
      have : c * q ≤ c * D u := by nlinarith [mul_le_mul_of_nonneg_left hE hu.le]
      exact le_antisymm (le_of_mul_le_mul_left this hc) h
  subst hqD
  rw [min_self] at hE
  have hge : σ'.real A * D u ≤ gjSales D res tie σ' (D u) u := by
    have : u * (σ'.real A * D u) ≤ u * gjSales D res tie σ' (D u) u := by nlinarith
    exact le_of_mul_le_mul_left this hu
  refine ⟨rfl, ?_, ?_⟩
  · by_contra h0
    have h0 : D u = 0 := le_antisymm (not_lt.1 h0) hDu0
    have e1 : σ'.real A * D u = 0 := by rw [h0, mul_zero]
    have e2 : c * D u = 0 := by rw [h0, mul_zero]
    nlinarith
  have hint := E.integrable (D u) u hDu0
  have hint1 : Integrable (A.indicator fun _ => D u) σ' := (integrable_const _).indicator hAm
  have hf0 : ∀ᵐ y ∂σ', (0 : ℝ × ℝ → ℝ) y ≤
      (fun y : ℝ × ℝ => A.indicator (fun _ => D u) y - gSales D res tie (D u) u y.1 y.2) y := by
    filter_upwards [hbd (D u) hDu0] with y hy
    rw [min_self] at hy
    simp only [Pi.zero_apply]
    linarith
  have hzero : ∫ y, (A.indicator (fun _ => D u) y - gSales D res tie (D u) u y.1 y.2) ∂σ' = 0 := by
    rw [integral_sub hint1 hint, integral_indicator_const _ hAm, smul_eq_mul]
    change σ'.real A * D u - gjSales D res tie σ' (D u) u = 0
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae hf0 (hint1.sub hint)).1 hzero
  filter_upwards [hae] with y hy hyu
  have hyA : y ∈ A := by simp [A, hyu]
  simp only [Pi.zero_apply, Set.indicator_of_mem hyA] at hy
  linarith

/-- Exercise 5.9 (i), the highest prices, for joint strategies in which neither firm produces
less than demand: if both firms earn positive profits and firm 1's support reaches at least as
high (`u`) as firm 2's, there is a contradiction. Either firm 2 has no atom at `u` (firm 1's
prices near `u` almost never sell), or both have atoms at `u`; then each firm produces `D(u)`
there and would have to win every tie, which `tie(u, D(u), D(u)) ≤ D(u)/2` rules out. -/
theorem gj_top_contra (R : GertnerRule D res tie) (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p)
    {c u V1 V2 : ℝ} (hc : 0 < c) {σ1 σ2 : Measure (ℝ × ℝ)}
    (E1 : IsGertnerBR D res tie c σ1 σ2 V1) (E2 : IsGertnerBR D res tie c σ2 σ1 V2)
    (hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1) (hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1) (hV1 : 0 < V1) (hV2 : 0 < V2)
    (hcu : c ≤ u) (hu1 : ∀ p, p < u → 0 < (σ1.map Prod.snd).real (Set.Ici p))
    (hu1' : σ1.map Prod.snd (Set.Ioi u) = 0) (hu2 : σ2.map Prod.snd (Set.Ioi u) = 0) :
    False := by
  have := E1.prob
  have := E2.prob
  have hu : 0 < u := by linarith
  have hmeas : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      MeasurableSet {p : ℝ | c < p * ν.real (Set.Ici p)} := fun ν _ => by
    have hanti : Antitone fun p : ℝ => ν.real (Set.Ici p) := fun a b hab =>
      measureReal_mono (Set.Ici_subset_Ici.2 hab)
    exact measurableSet_lt measurable_const (measurable_id.mul hanti.measurable)
  have hpt1 : ∀ᵐ p ∂σ1.map Prod.snd, c < p * (σ2.map Prod.snd).real (Set.Ici p) :=
    gj_ae_marg (hmeas _ inferInstance) (gj_point_top R hnn hc E1 hf2 hV1)
  have hpt2 : ∀ᵐ p ∂σ2.map Prod.snd, c < p * (σ1.map Prod.snd).real (Set.Ici p) :=
    gj_ae_marg (hmeas _ inferInstance) (gj_point_top R hnn hc E2 hf1 hV2)
  rcases (measureReal_nonneg : 0 ≤ (σ2.map Prod.snd).real {u}).lt_or_eq with hm | hm
  · -- both firms have an atom at `u`
    have hm2 : σ2.map Prod.snd {u} ≠ 0 := fun h => by
      rw [measureReal_def, h, ENNReal.toReal_zero] at hm
      exact lt_irrefl _ hm
    obtain ⟨p, hp, hpv⟩ := gj_exists_of_ae hpt2 hm2
    rw [Set.mem_singleton_iff.1 hp] at hpv
    have hm1 : 0 < (σ1.map Prod.snd).real {u} := by
      have := ks_real_Ici (σ1.map Prod.snd) u
      rw [(measureReal_eq_zero_iff).2 hu1', add_zero] at this
      rw [← this]
      by_contra h0
      nlinarith [measureReal_nonneg (μ := σ1.map Prod.snd) (s := Set.Ici u)]
    have hund1 := gj_undercut_limit hcont hnn hu (fun x hx => gj_undercut R hnn E1 E2.nonneg hx)
    have hund2 := gj_undercut_limit hcont hnn hu (fun x hx => gj_undercut R hnn E2 E1.nonneg hx)
    have hA1 : σ1 (Prod.snd ⁻¹' {u}) ≠ 0 := by
      rw [← Measure.map_apply measurable_snd (measurableSet_singleton u)]
      exact fun h => by
        rw [measureReal_def, h, ENNReal.toReal_zero] at hm1
        exact lt_irrefl _ hm1
    have hA2 : σ2 (Prod.snd ⁻¹' {u}) ≠ 0 := by
      rwa [← Measure.map_apply measurable_snd (measurableSet_singleton u)]
    obtain ⟨x, hx, hxv, hx0⟩ := gj_exists_of_ae (E1.ae_eq.and E1.nonneg) hA1
    have hx : x.2 = u := hx
    rw [hx] at hxv
    obtain ⟨-, hDu, hA⟩ := gj_atom_point R hnn hc hcu E1 hf2 hV1 hu2 hund1 hx0 hxv
    have hq2 : ∀ᵐ y ∂σ2, y.2 = u → y.1 = D u := by
      filter_upwards [E2.ae_eq, E2.nonneg] with y hy hy0 hyu
      rw [hyu] at hy
      exact (gj_atom_point R hnn hc hcu E2 hf1 hV2 hu1' hund2 hy0 hy).1
    obtain ⟨y, hy, hyA, hyq⟩ := gj_exists_of_ae (hA.and hq2) hA2
    have hy : y.2 = u := hy
    have h1 := hyA hy
    rw [hyq hy, hy, gSales_eq] at h1
    have := R.tie_sum u (D u) (D u) (hnn u) (hnn u)
    linarith
  · -- firm 2 has no atom at `u`
    have hIci : σ2.map Prod.snd (Set.Ici u) = 0 := by
      rw [← Set.Ioi_insert, Set.insert_eq]
      exact measure_union_null ((measureReal_eq_zero_iff).1 hm.symm) hu2
    exact gj_top_noatom hc hcu hu1 hIci hpt1

/-! ### Zero profit -/

/-- **Exercise 5.9 (i)** (Tirole, pp. 233, 236), for joint mixed strategies over `(q, p)`. In
the simultaneous quantity–price game with constant marginal cost `c > 0`, continuous
nonincreasing demand `D ≥ 0` with a choke price `D(p̄) = 0`, and any rationing rule in
`GertnerRule`: in every joint mixed equilibrium in which each firm almost surely produces at
least the demand at the price it charges (`D(p) ≤ q`; output may be random and may exceed
demand), both firms make zero profit. -/
theorem exercise_5_9_i_joint (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0)
    {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ} (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2)
    (hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1) (hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨E1, E2⟩ := E
  have := E1.prob
  have := E2.prob
  have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    hf1.mono fun y hy => (gj_sales_full R hnn hq hy).1
  have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    hf2.mono fun y hy => (gj_sales_full R hnn hq hy).1
  have h01 := gj_value_nonneg R hnn E1 E2.nonneg
  have h02 := gj_value_nonneg R hnn E2 E1.nonneg
  have a : 0 < V1 → V1 ≤ V2 := gj_le_of_pos R hcont hnn hc E2 E1 hS2
  have b : 0 < V2 → V2 ≤ V1 := gj_le_of_pos R hcont hnn hc E1 E2 hS1
  have hgm : MeasurableSet {p : ℝ | c < p ∧ 0 < D p} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const hcont.measurable)
  have both : 0 < V1 → 0 < V2 → False := by
    intro hV1 hV2
    have hg1 : ∀ᵐ p ∂σ1.map Prod.snd, c < p ∧ 0 < D p := gj_ae_marg hgm
      ((gj_point_pos R hnn hc E1 E2.nonneg hS2 hV1).mono fun x hx => ⟨hx.1, hx.2.1⟩)
    have hg2 : ∀ᵐ p ∂σ2.map Prod.snd, c < p ∧ 0 < D p := gj_ae_marg hgm
      ((gj_point_pos R hnn hc E2 E1.nonneg hS1 hV2).mono fun x hx => ⟨hx.1, hx.2.1⟩)
    obtain ⟨u1, hc1, hu1, hu1'⟩ := gj_top_facts hanti hpb hg1
    obtain ⟨u2, hc2, hu2, hu2'⟩ := gj_top_facts hanti hpb hg2
    rcases le_total u2 u1 with h | h
    · exact gj_top_contra R hcont hnn hc E1 E2 hf1 hf2 hV1 hV2 hc1 hu1 hu1'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu2')
    · exact gj_top_contra R hcont hnn hc E2 E1 hf2 hf1 hV2 hV1 hc2 hu2 hu2'
        (measure_mono_null (Set.Ioi_subset_Ioi h) hu1')
  rcases h01.lt_or_eq with hV1 | hV1
  · exact (both hV1 (hV1.trans_le (a hV1))).elim
  · rcases h02.lt_or_eq with hV2 | hV2
    · exact (both (hV2.trans_le (b hV2)) hV2).elim
    · exact ⟨hV1.symm, hV2.symm⟩

/-- A joint mixed equilibrium with a positive payoff must have under-production: some firm
produces less than the demand at its price (`q < D(p)`) with positive probability. -/
theorem gertnerJoint_pos_needs_underproduction (R : GertnerRule D res tie)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) (hV : V1 ≠ 0 ∨ V2 ≠ 0) :
    0 < σ1 {x | x.1 < D x.2} ∨ 0 < σ2 {x | x.1 < D x.2} := by
  by_contra h
  simp only [not_or, not_lt, nonpos_iff_eq_zero] at h
  have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h.1)
  have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h.2)
  obtain ⟨h1, h2⟩ := exercise_5_9_i_joint R hcont hanti hnn hc hpb E hf1 hf2
  rcases hV with hV | hV <;> contradiction

/-! ### Under-production without common atoms -/

/-- Under-production at a price where the rival has no atom. If `(q, p)` with `0 ≤ q < D(p)`
and `p > 0` earns `V`, and the rival charges `p` with probability zero, then raising output to
`D(p)` at the same price shows `p·Pr{pⱼ > p} ≤ c`, so the pair earns only from residual demand
left by rival under-production at lower prices:
`V ≤ p·q·Pr{qⱼ < D(pⱼ), pⱼ < p}`. -/
theorem gj_under_point (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (hD : Measurable D)
    {c V : ℝ} {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ']
    (E : IsGertnerBR D res tie c σ σ' V) (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q)
    (hqD : q < D p) (hp : 0 < p) (hat : σ'.map Prod.snd {p} = 0)
    (hqv : gjProfit D res tie c σ' q p = V) :
    V ≤ p * q * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) := by
  set U : Set (ℝ × ℝ) := {y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p with hU
  have hUm : MeasurableSet U :=
    (measurableSet_lt measurable_fst (hD.comp measurable_snd)).inter
      (measurable_snd measurableSet_Iio)
  set B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Set.Ioi p with hB
  have hBm : MeasurableSet B := measurable_snd measurableSet_Ioi
  have hne : ∀ᵐ y ∂σ', y.2 ≠ p := by
    rw [Measure.map_apply measurable_snd (measurableSet_singleton p)] at hat
    exact ae_iff.2 (measure_mono_null (fun y hy => not_not.1 hy) hat)
  have hD0 : 0 ≤ D p := hnn p
  have hup : ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤
      B.indicator (fun _ => q) y + U.indicator (fun _ => q) y := by
    filter_upwards [h', hne] with y hy hyp
    rcases lt_or_gt_of_ne hyp with h | h
    · have hBy : y ∉ B := fun hm => absurd (hm : p < y.2) (not_lt.2 h.le)
      rw [Set.indicator_of_notMem hBy, zero_add]
      by_cases hUy : y.1 < D y.2
      · rw [Set.indicator_of_mem (show y ∈ U from ⟨hUy, h⟩)]
        exact (gSales_bounds R hnn hq hy).2
      · rw [Set.indicator_of_notMem (fun hm => hUy hm.1),
          (gj_sales_full R hnn hq (not_lt.1 hUy)).2 h]
    · rw [Set.indicator_of_mem (show y ∈ B from h), gSales_lt h]
      have : 0 ≤ U.indicator (fun _ => q) y := Set.indicator_nonneg (fun _ _ => hq) y
      linarith [min_le_left q (D p)]
  have hgain : ∀ᵐ y ∂σ', B.indicator (fun _ => D p - q) y ≤
      gSales D res tie (D p) p y.1 y.2 - gSales D res tie q p y.1 y.2 := by
    filter_upwards [hne] with y hyp
    rcases lt_or_gt_of_ne hyp with h | h
    · have hBy : y ∉ B := fun hm => absurd (hm : p < y.2) (not_lt.2 h.le)
      rw [Set.indicator_of_notMem hBy, gSales_gt h, gSales_gt h, sub_nonneg]
      exact min_le_min_right _ hqD.le
    · rw [Set.indicator_of_mem (show y ∈ B from h), gSales_lt h, gSales_lt h, min_self,
        min_eq_left hqD.le]
  have hiq := E.integrable q p hq
  have hiD := E.integrable (D p) p hD0
  have hI1 : gjSales D res tie σ' q p ≤ σ'.real B * q + σ'.real U * q := by
    have := integral_mono_ae hiq
      (((integrable_const q).indicator hBm).add ((integrable_const q).indicator hUm)) hup
    rwa [integral_add' ((integrable_const q).indicator hBm) ((integrable_const q).indicator hUm),
      integral_indicator_const _ hBm, integral_indicator_const _ hUm, smul_eq_mul,
      smul_eq_mul] at this
  have hI2 : σ'.real B * (D p - q) ≤
      gjSales D res tie σ' (D p) p - gjSales D res tie σ' q p := by
    have := integral_mono_ae ((integrable_const (D p - q)).indicator hBm) (hiD.sub hiq) hgain
    rwa [integral_indicator_const _ hBm, smul_eq_mul, integral_sub' hiD hiq] at this
  have hdev := E.le (D p) p hD0
  unfold gjProfit at hdev hqv
  have hk : p * σ'.real B ≤ c := by
    have h1 : p * σ'.real B * (D p - q) ≤ c * (D p - q) := by
      nlinarith [mul_le_mul_of_nonneg_left hI2 hp.le]
    exact le_of_mul_le_mul_right h1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hI1 hp.le, mul_le_mul_of_nonneg_left hk hq]

/-- If the two price distributions have no common atom, almost every price firm `i` charges is
charged by the rival with probability zero (the rival's atoms are countable). -/
theorem gj_ae_not_atom {σ σ' : Measure (ℝ × ℝ)} [IsFiniteMeasure σ']
    (hna : ∀ p, σ.map Prod.snd {p} = 0 ∨ σ'.map Prod.snd {p} = 0) :
    ∀ᵐ x ∂σ, σ'.map Prod.snd {x.2} = 0 := by
  have hA : {p : ℝ | 0 < σ'.map Prod.snd {p}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun p => measurableSet_singleton p)
      (fun a b hab => Set.disjoint_singleton.2 hab)
  have h0 : σ.map Prod.snd {p : ℝ | 0 < σ'.map Prod.snd {p}} = 0 := by
    rw [← Set.biUnion_of_singleton {p : ℝ | 0 < σ'.map Prod.snd {p}}, measure_biUnion_null_iff hA]
    intro p hp
    exact (hna p).resolve_right (ne_of_gt hp)
  rw [Measure.map_apply measurable_snd hA.measurableSet] at h0
  exact ae_iff.2 (measure_mono_null (fun x hx => pos_iff_ne_zero.2 hx) h0)

/-- Almost every under-producing pair of firm `i` earns at most `p̄·D(c)` times the
probability that the rival under-produces at a lower price (when the rival has no atom at the
pair's price). -/
theorem gj_under_bound (R : GertnerRule D res tie) (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ} (hc : 0 < c) (hpb : D pb = 0)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) (hpos : ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)
    (hat : ∀ᵐ x ∂σ, σ'.map Prod.snd {x.2} = 0) :
    ∀ᵐ x ∂σ, x.1 < D x.2 →
      V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2) := by
  filter_upwards [E.ae_eq, E.nonneg, hpos, hat] with x hx hx0 hxp hxa hxU
  have hp : 0 < x.2 := hc.trans hxp.1
  have h1 := gj_under_point R hnn hcont.measurable E h' hx0 hxU hp hxa hx
  have hxpb : x.2 ≤ pb := by
    by_contra h
    have : D x.2 ≤ D pb := hanti (not_le.1 h).le
    linarith [hxp.2.1]
  have hxDc : x.1 ≤ D c := hxU.le.trans (hanti hxp.1.le)
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hxpb hxDc hx0 (by linarith))
    measureReal_nonneg)

/-- `(−∞, m) = ⋃ₙ (−∞, m − 1/(n + 1))`. -/
theorem gj_Iio_iUnion (m : ℝ) : Set.Iio m = ⋃ n : ℕ, Set.Iio (m - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [Set.mem_Iio, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `⋂ₙ (−∞, m + 1/(n + 1)) = (−∞, m]`. -/
theorem gj_Iio_iInter (m : ℝ) : ⋂ n : ℕ, Set.Iio (m + 1 / ((n : ℝ) + 1)) = Set.Iic m := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hx))
    linarith [h n]
  · intro h n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **The descent: no under-production.** Suppose the residual demand at the higher price is
at most the demand there, both firms earn `V > 0`, and almost every under-producing pair of each
firm earns at most `p̄·D(c)` times the probability that the rival under-produces at a lower
price (`gj_under_bound` without common atoms, `gj_under_bound_tie` under the tie and residual
restrictions). Then neither firm under-produces with positive probability: just above the lowest
price `m` at which some firm under-produces, there is almost no rival under-production below. -/
theorem gj_no_underproduction (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} (E1 : IsGertnerBR D res tie c σ1 σ2 V)
    (E2 : IsGertnerBR D res tie c σ2 σ1 V) (hV : 0 < V)
    (hk1 : ∀ᵐ x ∂σ1, x.1 < D x.2 →
      V ≤ pb * D c * σ2.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2))
    (hk2 : ∀ᵐ x ∂σ2, x.1 < D x.2 →
      V ≤ pb * D c * σ1.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2)) :
    σ1 {x | x.1 < D x.2} = 0 ∧ σ2 {x | x.1 < D x.2} = 0 := by
  have := E1.prob
  have := E2.prob
  set U : Set (ℝ × ℝ) := {x | x.1 < D x.2} with hU
  have hUm : MeasurableSet U :=
    measurableSet_lt measurable_fst (hcont.measurable.comp measurable_snd)
  have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
    E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
  have hp1 := gj_point_pos R hnn hc E1 E2.nonneg hS2 hV
  have hp2 := gj_point_pos R hnn hc E2 E1.nonneg hS1 hV
  -- the constant `K = p̄·D(c)` is positive
  obtain ⟨x0, -, hx0⟩ := gj_exists_of_ae hp1 (s := Set.univ) (by simp)
  have hK : 0 < pb * D c := by
    have hDc : 0 < D c := hx0.2.1.trans_le (hanti hx0.1.le)
    have hpbc : c < pb := by
      by_contra h
      have : D x0.2 ≤ D pb := hanti ((not_lt.1 h).trans hx0.1.le)
      linarith [hx0.2.1]
    exact mul_pos (hc.trans hpbc) hDc
  -- prices are almost surely in `(c, p̄)`
  have hlo : ∀ {σ : Measure (ℝ × ℝ)}, (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) →
      σ (U ∩ Prod.snd ⁻¹' Set.Iio c) = 0 := fun h =>
    measure_mono_null (t := {x | ¬(c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)})
      (fun x hx h' => absurd h'.1 (not_lt.2 (hx.2 : x.2 < c).le)) (ae_iff.1 h)
  have hhi : ∀ {σ : Measure (ℝ × ℝ)}, (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) →
      σ U ≤ σ (U ∩ Prod.snd ⁻¹' Set.Iio pb) := fun {σ} h => by
    have h0 : σ (U \ Prod.snd ⁻¹' Set.Iio pb) = 0 :=
      measure_mono_null (t := {x | ¬(c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)})
        (fun x hx h' => hx.2 (show x.2 < pb by
          by_contra hp
          have : D x.2 ≤ D pb := hanti (not_lt.1 hp)
          linarith [h'.2.1])) (ae_iff.1 h)
    calc σ U ≤ σ (U ∩ Prod.snd ⁻¹' Set.Iio pb) + σ (U \ Prod.snd ⁻¹' Set.Iio pb) :=
          measure_le_inter_add_sdiff _ _ _
      _ = σ (U ∩ Prod.snd ⁻¹' Set.Iio pb) := by rw [h0, add_zero]
  by_contra hcon
  set W : ℝ → ENNReal := fun p => σ1 (U ∩ Prod.snd ⁻¹' Set.Iio p) +
    σ2 (U ∩ Prod.snd ⁻¹' Set.Iio p) with hW
  have hWmono : Monotone W := fun a b hab => add_le_add
    (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iio_subset_Iio hab))))
    (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iio_subset_Iio hab))))
  set S := {p | W p = 0} with hS
  have hcS : c ∈ S := by
    change W c = 0
    rw [hW]
    simp only [hlo hp1, hlo hp2, add_zero]
  have hpbS : W pb ≠ 0 := by
    intro h
    rw [hW, add_eq_zero] at h
    exact hcon ⟨le_antisymm ((hhi hp1).trans h.1.le) zero_le,
      le_antisymm ((hhi hp2).trans h.2.le) zero_le⟩
  have hbdd : BddAbove S := ⟨pb, fun s hs => by
    by_contra h
    exact hpbS (le_antisymm ((hWmono (not_le.1 h).le).trans_eq hs) zero_le)⟩
  set m := sSup S with hm
  have hbelow : ∀ p, p < m → W p = 0 := fun p hp => by
    obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact le_antisymm ((hWmono hps.le).trans_eq hs) zero_le
  have hWm : W m = 0 := by
    have hset : U ∩ Prod.snd ⁻¹' Set.Iio m =
        ⋃ n : ℕ, U ∩ Prod.snd ⁻¹' Set.Iio (m - 1 / ((n : ℝ) + 1)) := by
      rw [gj_Iio_iUnion m, Set.preimage_iUnion, Set.inter_iUnion]
    have hn : ∀ n : ℕ, W (m - 1 / ((n : ℝ) + 1)) = 0 := fun n =>
      hbelow _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := (by positivity); linarith)
    rw [hW]
    simp only
    rw [hset, measure_iUnion_null fun n => (add_eq_zero.1 (hn n)).1,
      measure_iUnion_null fun n => (add_eq_zero.1 (hn n)).2, add_zero]
  have hWm1 : σ1 (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 := (add_eq_zero.1 hWm).1
  have hWm2 : σ2 (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 := (add_eq_zero.1 hWm).2
  -- no under-production atom at `m`
  have hatom : ∀ {σ σ' : Measure (ℝ × ℝ)}, σ' (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 →
      (∀ᵐ x ∂σ, x.1 < D x.2 →
        V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2)) →
      σ (U ∩ Prod.snd ⁻¹' {m}) = 0 := fun h0 hk => by
    by_contra hne
    obtain ⟨x, hx, hxv⟩ := gj_exists_of_ae hk hne
    have hxm : x.2 = m := hx.2
    have := hxv hx.1
    rw [hxm, measureReal_def, h0, ENNReal.toReal_zero, mul_zero] at this
    linarith
  have hIic : ∀ {σ : Measure (ℝ × ℝ)}, σ (U ∩ Prod.snd ⁻¹' Set.Iio m) = 0 →
      σ (U ∩ Prod.snd ⁻¹' {m}) = 0 → σ (U ∩ Prod.snd ⁻¹' Set.Iic m) = 0 := fun h1 h2 => by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
    rcases (show x.2 ≤ m from hx.2).lt_or_eq with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have hI1 := hIic hWm1 (hatom hWm2 hk1)
  have hI2 := hIic hWm2 (hatom hWm1 hk2)
  -- continuity from above
  have hT : ∀ σ : Measure (ℝ × ℝ), IsFiniteMeasure σ → σ (U ∩ Prod.snd ⁻¹' Set.Iic m) = 0 →
      Tendsto (fun n : ℕ => σ (U ∩ Prod.snd ⁻¹' Set.Iio (m + 1 / ((n : ℝ) + 1)))) atTop
        (𝓝 0) := fun σ _ h0 => by
    have := tendsto_measure_iInter_atTop (μ := σ)
      (s := fun n : ℕ => U ∩ Prod.snd ⁻¹' Set.Iio (m + 1 / ((n : ℝ) + 1)))
      (fun n => (hUm.inter (measurable_snd measurableSet_Iio)).nullMeasurableSet)
      (fun n k hnk => Set.inter_subset_inter_right _ (Set.preimage_mono (Set.Iio_subset_Iio (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        linarith)))) ⟨0, measure_ne_top _ _⟩
    rwa [← Set.inter_iInter, ← Set.preimage_iInter, gj_Iio_iInter, h0] at this
  have hε : (0 : ENNReal) < ENNReal.ofReal (V / (pb * D c)) := ENNReal.ofReal_pos.2 (div_pos hV hK)
  obtain ⟨n, hn1, hn2⟩ := (((hT σ1 inferInstance hI1).eventually (gt_mem_nhds hε)).and
    ((hT σ2 inferInstance hI2).eventually (gt_mem_nhds hε))).exists
  set p1 := m + 1 / ((n : ℝ) + 1) with hp1def
  have hmp1 : m < p1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hp1S : W p1 ≠ 0 := fun h => by
    have := le_csSup hbdd (show p1 ∈ S from h)
    linarith
  have hlt : ∀ σ' : Measure (ℝ × ℝ), IsFiniteMeasure σ' →
      σ' (U ∩ Prod.snd ⁻¹' Set.Iio p1) < ENNReal.ofReal (V / (pb * D c)) →
      ∀ σ : Measure (ℝ × ℝ), σ (U ∩ Prod.snd ⁻¹' Set.Iio p1) ≠ 0 →
      (∀ᵐ x ∂σ, x.1 < D x.2 →
        V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2)) → False :=
    fun σ' _ hsmall σ hne hk => by
    obtain ⟨x, hx, hxv⟩ := gj_exists_of_ae hk hne
    have h1 := hxv hx.1
    have h2 : σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2) ≤
        σ'.real (U ∩ Prod.snd ⁻¹' Set.Iio p1) :=
      measureReal_mono (Set.inter_subset_inter_right _
        (Set.preimage_mono (Set.Iio_subset_Iio (show x.2 < p1 from hx.2).le)))
    have h3 : σ'.real (U ∩ Prod.snd ⁻¹' Set.Iio p1) < V / (pb * D c) :=
      ENNReal.toReal_lt_of_lt_ofReal hsmall
    rw [lt_div_iff₀ hK] at h3
    nlinarith [mul_le_mul_of_nonneg_left h2 hK.le]
  have hor : σ1 (U ∩ Prod.snd ⁻¹' Set.Iio p1) ≠ 0 ∨ σ2 (U ∩ Prod.snd ⁻¹' Set.Iio p1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hp1S
    change σ1 (U ∩ Prod.snd ⁻¹' Set.Iio p1) + σ2 (U ∩ Prod.snd ⁻¹' Set.Iio p1) = 0
    rw [h.1, h.2, add_zero]
  rcases hor with h | h
  · exact hlt σ2 inferInstance hn2 σ1 h hk1
  · exact hlt σ1 inferInstance hn1 σ2 h hk2

/-- **Exercise 5.9 (i) without common atoms** (Tirole, pp. 233, 236), for joint mixed
strategies over `(q, p)`. With `c > 0`, continuous nonincreasing demand `D ≥ 0`, a choke price
`D(p̄) = 0`, any rationing rule in `GertnerRule` whose residual demand at the higher price is at
most the demand there: in every joint mixed equilibrium whose two price distributions have no
common atom, both firms make zero profit. Output may be random and may fall short of demand. -/
theorem exercise_5_9_i_joint_noCommonAtom (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2)
    (hna : ∀ p, σ1.map Prod.snd {p} = 0 ∨ σ2.map Prod.snd {p} = 0) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨heq, h0⟩ := gertnerJoint_values_eq R hresD hcont hnn hc E
  rcases h0.lt_or_eq with hV | hV
  · exfalso
    obtain ⟨E1, E2⟩ := E
    rw [← heq] at E2
    have := E1.prob
    have := E2.prob
    have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hk1 := gj_under_bound R hcont hanti hnn hc hpb E1 E2.nonneg
      (gj_point_pos R hnn hc E1 E2.nonneg hS2 hV) (gj_ae_not_atom hna)
    have hk2 := gj_under_bound R hcont hanti hnn hc hpb E2 E1.nonneg
      (gj_point_pos R hnn hc E2 E1.nonneg hS1 hV) (gj_ae_not_atom fun p => (hna p).symm)
    obtain ⟨h1, h2⟩ := gj_no_underproduction R hresD hcont hanti hnn hc hpb E1 E2 hV hk1 hk2
    have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h1)
    have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h2)
    have := (exercise_5_9_i_joint R hcont hanti hnn hc hpb ⟨E1, E2⟩ hf1 hf2).1
    linarith
  · exact ⟨hV.symm, heq ▸ hV.symm⟩

/-! ### Full generality under the tie and residual restrictions -/

/-- The arithmetic of an under-producing pair `0 ≤ q < d` at a price `p > 0` that the rival
charges with probability `a` and exceeds with probability `b`, when tie sales are at most
`min(q, d/2)`: if `(p(a + b) − c)d + pZ ≤ V` (undercutting) and
`V ≤ p(bq + a·min(q, d/2) + Z) − cq` (the pair's payoff), then `V ≤ pZ`. -/
theorem gj_tie_arith {p a b c q d Z V : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hq : 0 ≤ q) (hqd : q < d)
    (hlow : (p * (a + b) - c) * d + p * Z ≤ V)
    (hup : V ≤ p * (b * q + a * min q (d / 2) + Z) - c * q) : V ≤ p * Z := by
  rcases le_total q (d / 2) with h | h
  · rw [min_eq_left h] at hup
    by_cases hk : p * (a + b) - c ≤ 0
    · nlinarith [mul_nonneg (neg_nonneg.2 hk) hq]
    · push Not at hk
      nlinarith [mul_lt_mul_of_pos_left hqd hk]
  · rw [min_eq_right h] at hup
    rcases le_or_gt 0 (p * b - c) with hk | hk
    · have h1 : 0 ≤ (p * b - c) * (d - q) := mul_nonneg hk (by linarith)
      have h2 : 0 ≤ p * a * d := mul_nonneg (mul_nonneg hp.le ha) (by linarith)
      have hpad : p * a * d = 0 := by nlinarith
      have hpb : (p * b - c) * (d - q) = 0 := by nlinarith
      have hpb' : p * b - c = 0 := by
        rcases mul_eq_zero.1 hpb with h3 | h3
        · exact h3
        · exact absurd h3 (by linarith)
      have e : p * (b * q + a * (d / 2) + Z) - c * q = (p * b - c) * q + p * a * d / 2 + p * Z := by
        ring
      rw [e, hpb', hpad] at hup
      linarith
    · have h3 : (p * b - c) * (q - d / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk.le (by linarith)
      nlinarith

/-- Sales bound at an under-producing price `p` (`q ≤ D(p)`): at most `q` when the rival is
above, at most `min(q, D(p)/2)` at a tie (under the half-share cap on ties), and the actual
sales when the rival is below. -/
theorem gj_sales_tie_up (R : GertnerRule D res tie)
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2) {q p qj b : ℝ} (hq : 0 ≤ q)
    (hqj : 0 ≤ qj) :
    gSales D res tie q p qj b ≤ (Set.Ioi p).indicator (fun _ => q) b +
      ({p} : Set ℝ).indicator (fun _ => min q (D p / 2)) b +
      (Set.Iio p).indicator (fun b' => gSales D res tie q p qj b') b := by
  rcases lt_trichotomy b p with h | rfl | h
  · rw [Set.indicator_of_notMem (by simp [h.le]), Set.indicator_of_notMem (by simp [h.ne]),
      Set.indicator_of_mem (Set.mem_Iio.2 h)]
    simp
  · rw [Set.indicator_of_notMem (by simp), Set.indicator_of_mem (Set.mem_singleton b),
      Set.indicator_of_notMem (by simp), gSales_eq]
    simp only [zero_add, add_zero]
    exact le_min (R.tie_le b q qj hq hqj) (htie b q qj hq hqj)
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), Set.indicator_of_notMem (by simp [h.ne']),
      Set.indicator_of_notMem (by simp [h.le]), gSales_lt h]
    simp only [add_zero]
    exact min_le_left _ _

/-- Undercutting an under-producing pair: if `0 ≤ q ≤ D(p)`, `p' < p` and the residual demand
does not fall as the higher price falls, producing `D(p')` at `p'` sells `D(p')` when the rival
is above `p'`, and at least what `(q, p)` sells when the rival is below `p'`; the rival's prices
in `[p', p)` cost at most `q`. -/
theorem gj_sales_tie_low (R : GertnerRule D res tie) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    {q p p' qj b : ℝ} (hq : 0 ≤ q) (hqD : q ≤ D p) (hp' : p' < p) (hqj : 0 ≤ qj) :
    (Set.Ioi p').indicator (fun _ => D p') b +
        (Set.Iio p).indicator (fun b' => gSales D res tie q p qj b') b -
        (Set.Ico p' p).indicator (fun _ => q) b ≤ gSales D res tie (D p') p' qj b := by
  have hb := gSales_bounds (a := p) (b := b) R hnn hq hqj
  have hb' := gSales_bounds (a := p') (b := b) R hnn (hnn p') hqj
  rcases lt_trichotomy b p' with h | rfl | h
  · rw [Set.indicator_of_notMem (by simp [h.le]),
      Set.indicator_of_mem (Set.mem_Iio.2 (h.trans hp')),
      Set.indicator_of_notMem (by simp [h]), gSales_gt h, gSales_gt (h.trans hp')]
    simp only [zero_add, sub_zero]
    exact min_le_min (hqD.trans (hanti hp'.le))
      (hresmono b _ p' p h hp'.le (le_min hqj (hnn b)) (min_le_right _ _))
  · rw [Set.indicator_of_notMem (by simp), Set.indicator_of_mem (Set.mem_Iio.2 hp'),
      Set.indicator_of_mem (Set.mem_Ico.2 ⟨le_rfl, hp'⟩)]
    linarith [hb.2, hb'.1]
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), gSales_lt h, min_self]
    by_cases hbp : b < p
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hbp),
        Set.indicator_of_mem (Set.mem_Ico.2 ⟨h.le, hbp⟩)]
      linarith [hb.2]
    · rw [Set.indicator_of_notMem (by simpa using hbp), Set.indicator_of_notMem (by simp [hbp])]
      simp

/-- **Under-production at any price, under the tie and residual restrictions.** Suppose tie
sales never exceed half the demand (`tie(p, qᵢ, qⱼ) ≤ D(p)/2`) and the residual demand does not
fall as the higher price falls. If `(q, p)` with `0 ≤ q < D(p)` and `p > 0` earns `V`, then
`V ≤ p·q·Pr{qⱼ < D(pⱼ), pⱼ < p}`, whether or not the rival has an atom at `p`: undercutting `p`
slightly earns `(p·Pr{pⱼ ≥ p} − c)D(p)` plus at least the pair's residual sales, while at a tie
the pair sells at most `min(q, D(p)/2)`. -/
theorem gj_under_point_tie (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2) {c V : ℝ}
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) {q p : ℝ} (hq : 0 ≤ q) (hqD : q < D p) (hp : 0 < p)
    (hqv : gjProfit D res tie c σ' q p = V) :
    V ≤ p * q * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) := by
  have hLm : MeasurableSet (Prod.snd ⁻¹' Set.Iio p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Iio
  have hUm : MeasurableSet ({y : ℝ × ℝ | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) :=
    (measurableSet_lt measurable_fst (hcont.measurable.comp measurable_snd)).inter hLm
  have hAm : MeasurableSet (Prod.snd ⁻¹' {p} : Set (ℝ × ℝ)) :=
    measurable_snd (measurableSet_singleton p)
  have hBm : MeasurableSet (Prod.snd ⁻¹' Set.Ioi p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioi
  have hiq := E.integrable q p hq
  have hiL : Integrable ((Prod.snd ⁻¹' Set.Iio p).indicator
      fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) σ' := hiq.indicator hLm
  set Z := ∫ y, (Prod.snd ⁻¹' Set.Iio p).indicator
    (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y ∂σ' with hZ
  set a := (σ'.map Prod.snd).real {p} with ha
  set b := (σ'.map Prod.snd).real (Set.Ioi p) with hb
  have ha0 : 0 ≤ a := measureReal_nonneg
  -- the pair's payoff
  have hup : ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤
      (Prod.snd ⁻¹' Set.Ioi p).indicator (fun _ => q) y +
      (Prod.snd ⁻¹' {p}).indicator (fun _ => min q (D p / 2)) y +
      (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y := by
    filter_upwards [h'] with y hy
    have := gj_sales_tie_up R htie (p := p) (b := y.2) hq hy
    simpa [Set.indicator, Set.mem_preimage] using this
  have hI1 : gjSales D res tie σ' q p ≤ b * q + a * min q (D p / 2) + Z := by
    have hi1 := (integrable_const (μ := σ') q).indicator hBm
    have hi2 := (integrable_const (μ := σ') (min q (D p / 2))).indicator hAm
    have := integral_mono_ae hiq ((hi1.add hi2).add hiL) hup
    rw [integral_add' (hi1.add hi2) hiL, integral_add' hi1 hi2, integral_indicator_const _ hBm,
      integral_indicator_const _ hAm, smul_eq_mul, smul_eq_mul, ← gj_marg_real σ' measurableSet_Ioi,
      ← gj_marg_real σ' (measurableSet_singleton p), ← ha, ← hb, ← hZ] at this
    unfold gjSales
    linarith
  -- only rival under-production leaves residual demand
  have hZw : Z ≤ q * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p) := by
    have hpt : ∀ᵐ y ∂σ', (Prod.snd ⁻¹' Set.Iio p).indicator
        (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y ≤
        ({y : ℝ × ℝ | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p).indicator (fun _ => q) y := by
      filter_upwards [h'] with y hy
      by_cases hL : y.2 < p
      · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hL)]
        by_cases hU : y.1 < D y.2
        · rw [Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio p
            from ⟨hU, hL⟩)]
          exact (gSales_bounds R hnn hq hy).2
        · rw [Set.indicator_of_notMem (fun hm => hU hm.1),
            (gj_sales_full R hnn hq (not_lt.1 hU)).2 hL]
      · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hL),
          Set.indicator_of_notMem (fun hm => hL hm.2)]
    have := integral_mono_ae hiL ((integrable_const q).indicator hUm) hpt
    rwa [integral_indicator_const _ hUm, smul_eq_mul, mul_comm] at this
  -- undercutting `p` slightly
  have hlow : ∀ p', 0 < p' → p' < p →
      (p' * (a + b) - c) * D p' + p' * (Z - q * σ'.real (Prod.snd ⁻¹' Set.Ico p' p)) ≤ V := by
    intro p' hp' hp'p
    have hGm : MeasurableSet (Prod.snd ⁻¹' Set.Ioi p' : Set (ℝ × ℝ)) :=
      measurable_snd measurableSet_Ioi
    have hCm : MeasurableSet (Prod.snd ⁻¹' Set.Ico p' p : Set (ℝ × ℝ)) :=
      measurable_snd measurableSet_Ico
    have hpt : ∀ᵐ y ∂σ', (Prod.snd ⁻¹' Set.Ioi p').indicator (fun _ => D p') y +
        (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) y -
        (Prod.snd ⁻¹' Set.Ico p' p).indicator (fun _ => q) y ≤
        gSales D res tie (D p') p' y.1 y.2 := by
      filter_upwards [h'] with y hy
      have := gj_sales_tie_low R hanti hnn hresmono (b := y.2) hq hqD.le hp'p hy
      simpa [Set.indicator, Set.mem_preimage] using this
    have hiG := (integrable_const (μ := σ') (D p')).indicator hGm
    have hiC := (integrable_const (μ := σ') q).indicator hCm
    have := integral_mono_ae ((hiG.add hiL).sub hiC) (E.integrable (D p') p' (hnn p')) hpt
    rw [integral_sub' (hiG.add hiL) hiC, integral_add' hiG hiL, integral_indicator_const _ hGm,
      integral_indicator_const _ hCm, smul_eq_mul, smul_eq_mul,
      ← gj_marg_real σ' measurableSet_Ioi, ← hZ] at this
    have hdev := E.le (D p') p' (hnn p')
    unfold gjProfit at hdev
    have hab : a + b ≤ (σ'.map Prod.snd).real (Set.Ioi p') := by
      rw [ha, hb, ← ks_real_Ici]
      exact measureReal_mono (Set.Ici_subset_Ioi.2 hp'p)
    unfold gjSales at hdev
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (hnn p')) hp'.le
    have h3 := mul_le_mul_of_nonneg_left this hp'.le
    nlinarith
  -- pass to the limit `p' ↑ p`
  set pn : ℕ → ℝ := fun n => p - 1 / ((n : ℝ) + 1) with hpn_def
  have hpn : Tendsto pn atTop (𝓝 p) := by
    have := (tendsto_const_nhds (x := p)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at this
    exact this
  have hI : ⋂ n : ℕ, (Prod.snd ⁻¹' Set.Ico (pn n) p : Set (ℝ × ℝ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    rw [Set.mem_iInter] at hy
    have h1 : y.2 ∈ ⋂ n : ℕ, Set.Ici (p - 1 / ((n : ℝ) + 1)) :=
      Set.mem_iInter.2 fun n => (hy n).1
    rw [g9_Ici_iInter] at h1
    exact absurd (hy 0).2 (not_lt.2 h1)
  have hT := tendsto_measure_iInter_atTop (μ := σ')
    (s := fun n : ℕ => (Prod.snd ⁻¹' Set.Ico (pn n) p : Set (ℝ × ℝ)))
    (fun n => (measurable_snd measurableSet_Ico).nullMeasurableSet)
    (fun n k hnk => Set.preimage_mono (Set.Ico_subset_Ico_left (by
      have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
      simp only [hpn_def]
      linarith))) ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at hT
  have hδ : Tendsto (fun n => σ'.real (Prod.snd ⁻¹' Set.Ico (pn n) p)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
    rw [ENNReal.toReal_zero] at this
    exact this.congr fun n => rfl
  have hlim : Tendsto (fun n => (pn n * (a + b) - c) * D (pn n) +
      pn n * (Z - q * σ'.real (Prod.snd ⁻¹' Set.Ico (pn n) p))) atTop
      (𝓝 ((p * (a + b) - c) * D p + p * (Z - q * 0))) :=
    (((hpn.mul_const _).sub_const c).mul ((hcont.tendsto p).comp hpn)).add
      (hpn.mul (tendsto_const_nhds.sub (hδ.const_mul q)))
  have hK : (p * (a + b) - c) * D p + p * (Z - q * 0) ≤ V := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hpn.eventually (lt_mem_nhds hp)] with n hn
    refine hlow (pn n) hn ?_
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hpn_def]
    linarith
  rw [mul_zero, sub_zero] at hK
  unfold gjProfit at hqv
  have hV : V ≤ p * (b * q + a * min q (D p / 2) + Z) - c * q := by
    nlinarith [mul_le_mul_of_nonneg_left hI1 hp.le]
  have := gj_tie_arith hp ha0 hq hqD hK hV
  nlinarith [mul_le_mul_of_nonneg_left hZw hp.le]

/-- Under the tie and residual restrictions, almost every under-producing pair of firm `i`
earns at most `p̄·D(c)` times the probability that the rival under-produces at a lower price. -/
theorem gj_under_bound_tie (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2) {c pb V : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ']
    (E : IsGertnerBR D res tie c σ σ' V) (h' : ∀ᵐ y ∂σ', 0 ≤ y.1)
    (hpos : ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) :
    ∀ᵐ x ∂σ, x.1 < D x.2 →
      V ≤ pb * D c * σ'.real ({y | y.1 < D y.2} ∩ Prod.snd ⁻¹' Set.Iio x.2) := by
  filter_upwards [E.ae_eq, E.nonneg, hpos] with x hx hx0 hxp hxU
  have hp : 0 < x.2 := hc.trans hxp.1
  have h1 := gj_under_point_tie R hcont hanti hnn hresmono htie E h' hx0 hxU hp hx
  have hxpb : x.2 ≤ pb := by
    by_contra h
    have : D x.2 ≤ D pb := hanti (not_le.1 h).le
    linarith [hxp.2.1]
  have hxDc : x.1 ≤ D c := hxU.le.trans (hanti hxp.1.le)
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hxpb hxDc hx0 (by linarith))
    measureReal_nonneg)

/-- **Exercise 5.9 (i) in full generality** (Tirole, pp. 233, 236), for joint mixed strategies
over `(q, p)`, with under-production and common atoms allowed. With `c > 0`, continuous
nonincreasing demand `D ≥ 0` and a choke price `D(p̄) = 0`, for every rule in `GertnerRule`
whose residual demand at the higher price is at most the demand there and does not fall as the
higher price falls, and whose tie sales never exceed half the demand: in every joint mixed
equilibrium both firms make zero profit. Efficient and proportional rationing with equal
sharing at ties satisfy these restrictions (`exercise_5_9_i_joint_eff`,
`exercise_5_9_i_joint_prop`). -/
theorem exercise_5_9_i_joint_general (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hresmono : ∀ pl s p' ph, pl < p' → p' ≤ ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ res pl s p')
    (htie : ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨heq, h0⟩ := gertnerJoint_values_eq R hresD hcont hnn hc E
  rcases h0.lt_or_eq with hV | hV
  · exfalso
    obtain ⟨E1, E2⟩ := E
    rw [← heq] at E2
    have := E1.prob
    have := E2.prob
    have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hk1 := gj_under_bound_tie R hcont hanti hnn hresmono htie hc hpb E1 E2.nonneg
      (gj_point_pos R hnn hc E1 E2.nonneg hS2 hV)
    have hk2 := gj_under_bound_tie R hcont hanti hnn hresmono htie hc hpb E2 E1.nonneg
      (gj_point_pos R hnn hc E2 E1.nonneg hS1 hV)
    obtain ⟨h1, h2⟩ := gj_no_underproduction R hresD hcont hanti hnn hc hpb E1 E2 hV hk1 hk2
    have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h1)
    have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h2)
    have := (exercise_5_9_i_joint R hcont hanti hnn hc hpb ⟨E1, E2⟩ hf1 hf2).1
    linarith
  · exact ⟨hV.symm, heq ▸ hV.symm⟩

/-- A tie rule under which a firm's tie sales do not depend on the rival's output gives each
firm at most half the demand. -/
theorem gj_tie_half_of_indep (R : GertnerRule D res tie)
    (hind : ∀ p qi qj qj', tie p qi qj = tie p qi qj') :
    ∀ p qi qj, 0 ≤ qi → 0 ≤ qj → tie p qi qj ≤ D p / 2 := fun p qi qj hqi _ => by
  have := R.tie_sum p qi qi hqi hqi
  rw [hind p qi qj qi]
  linarith

/-- Equal sharing at ties (`gHalfTie`) gives each firm at most half the demand. -/
theorem gHalfTie_le_half (p qi qj : ℝ) : gHalfTie D p qi qj ≤ D p / 2 := min_le_right _ _

/-- Efficient rationing: the residual demand does not fall as the higher price falls. -/
theorem gEffRes_mono (hanti : Antitone D) (pl s p' ph : ℝ) (_ : pl < p') (h : p' ≤ ph)
    (_ : 0 ≤ s) (_ : s ≤ D pl) : gEffRes D pl s ph ≤ gEffRes D pl s p' :=
  max_le_max (by linarith [hanti h]) le_rfl

/-- Proportional rationing: the residual demand does not fall as the higher price falls. -/
theorem propResid_mono (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) (pl s p' ph : ℝ) (_ : pl < p')
    (h : p' ≤ ph) (_ : 0 ≤ s) (hs : s ≤ D pl) : propResid D pl s ph ≤ propResid D pl s p' :=
  mul_le_mul_of_nonneg_right (hanti h) (div_nonneg (by linarith) (hnn pl))

/-- **Exercise 5.9 (i), efficient rationing**: with efficient rationing and equal sharing at
ties, both firms make zero profit in every joint mixed equilibrium over `(q, p)`. -/
theorem exercise_5_9_i_joint_eff (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)}
    {V1 V2 : ℝ} (E : IsGertnerJointEqm D (gEffRes D) (gHalfTie D) c σ1 σ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 :=
  exercise_5_9_i_joint_general (gertnerRule_eff hanti hnn) (gEffRes_le_D hnn)
    (gEffRes_mono hanti) (fun p qi qj _ _ => gHalfTie_le_half p qi qj) hcont hanti hnn hc hpb E

/-- **Exercise 5.9 (i), proportional rationing**: with proportional rationing and equal sharing
at ties, both firms make zero profit in every joint mixed equilibrium over `(q, p)`. -/
theorem exercise_5_9_i_joint_prop (hcont : Continuous D) (hanti : Antitone D)
    (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)}
    {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D (fun pl s ph => propResid D pl s ph) (gHalfTie D) c σ1 σ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 :=
  exercise_5_9_i_joint_general (gertnerRule_prop hanti hnn) (propResid_le_D hnn)
    (propResid_mono hanti hnn) (fun p qi qj _ _ => gHalfTie_le_half p qi qj) hcont hanti hnn hc
    hpb E

/-! ### Every rule in `GertnerRule`: descent on unserved demand -/

/-- The expected demand left unserved by a firm playing `σ` at prices below `p`:
`E[max(D(pⱼ) − qⱼ, 0); pⱼ < p]`. It bounds the residual demand a firm charging `p` can face. -/
noncomputable def gjUnserved (D : ℝ → ℝ) (σ : Measure (ℝ × ℝ)) (p : ℝ) : ℝ :=
  ∫ y, (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) y ∂σ

/-- The unserved demand `max(D(pⱼ) − qⱼ, 0)` is integrable when prices exceed `c` and outputs
are nonnegative almost surely (it is then at most `D(c)`). -/
theorem gj_unserved_integrable (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p)
    {c : ℝ} {σ : Measure (ℝ × ℝ)} [IsFiniteMeasure σ] (hlo : ∀ᵐ x ∂σ, c < x.2)
    (hn : ∀ᵐ x ∂σ, 0 ≤ x.1) : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ := by
  refine (integrable_const (D c)).mono'
    ((((hcont.measurable.comp measurable_snd).sub measurable_fst).max
      measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hlo, hn] with y hy hy0
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [hanti hy.le]) (hnn c)

/-- The undercutting bound at an atom, in the form `(u·Pr{pⱼ ≥ u} − c)D(u) ≤ V`. -/
theorem gj_undercut_limit_Ici (hcont : Continuous D) (hnn : ∀ p, 0 ≤ D p) {c V u : ℝ}
    (hu : 0 < u) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ x, 0 ≤ x → (x * ν.real (Set.Ioi x) - c) * D x ≤ V) :
    (u * ν.real (Set.Ici u) - c) * D u ≤ V := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun x => (x * ν.real (Set.Ici u) - c) * D x) (𝓝[<] u)
      (𝓝 ((u * ν.real (Set.Ici u) - c) * D u)) :=
    ((((continuous_id.mul continuous_const).sub continuous_const).mul hcont).tendsto u).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[<] u, V < (x * ν.real (Set.Ici u) - c) * D x ∧ 0 < x :=
    (hlim.eventually (lt_mem_nhds hlt)).and (nhdsWithin_le_nhds (lt_mem_nhds hu))
  obtain ⟨x, ⟨hx1, hx0⟩, hxu⟩ := (hev.and self_mem_nhdsWithin).exists
  have hxu : x < u := hxu
  have hmx : ν.real (Set.Ici u) ≤ ν.real (Set.Ioi x) :=
    measureReal_mono (Set.Ici_subset_Ioi.2 hxu)
  have := h x hx0.le
  nlinarith [mul_le_mul_of_nonneg_left hmx (mul_nonneg hx0.le (hnn x))]

/-- For every rule in `GertnerRule`, a firm undercut by a rival `(qⱼ, b)` sells at most the
demand the rival leaves unserved, `max(D(b) − qⱼ, 0)`. -/
theorem gj_sales_le_unserved (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {q p qj b : ℝ}
    (hqj : 0 ≤ qj) (h : b < p) : gSales D res tie q p qj b ≤ max (D b - qj) 0 := by
  rw [gSales_gt h]
  refine (min_le_right _ _).trans ((R.resid_le b _ p h (le_min hqj (hnn b))
    (min_le_right _ _)).trans ?_)
  rcases le_total qj (D b) with h' | h'
  · rw [min_eq_left h']
  · rw [min_eq_right h', sub_self, max_self]
    exact le_max_right _ _

/-- For every rule in `GertnerRule`, a pair `(q, p)` earning `V` earns at most
`(p·Pr{pⱼ ≥ p} − c)q` plus `p` times the demand the rival leaves unserved below `p` (tie sales are
at most `q`, and an undercut firm sells at most the unserved demand). -/
theorem gj_under_point_all (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) {c V : ℝ}
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) (hLi : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ')
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hqv : gjProfit D res tie c σ' q p = V) :
    V ≤ (p * (σ'.map Prod.snd).real (Set.Ici p) - c) * q + p * gjUnserved D σ' p := by
  have hIm : MeasurableSet (Prod.snd ⁻¹' Set.Ici p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ici
  have hLm : MeasurableSet (Prod.snd ⁻¹' Set.Iio p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Iio
  have hpt : ∀ᵐ y ∂σ', gSales D res tie q p y.1 y.2 ≤
      (Prod.snd ⁻¹' Set.Ici p).indicator (fun _ => q) y +
      (Prod.snd ⁻¹' Set.Iio p).indicator (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) y := by
    filter_upwards [h'] with y hy
    by_cases hyp : y.2 < p
    · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Ici p from not_le.2 hyp),
        Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyp), zero_add]
      exact gj_sales_le_unserved R hnn (q := q) hy hyp
    · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Ici p from not_lt.1 hyp),
        Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyp), add_zero]
      exact (gSales_bounds R hnn hq hy).2
  have hi1 := (integrable_const (μ := σ') q).indicator hIm
  have hi2 := hLi.indicator hLm
  have := integral_mono_ae (E.integrable q p hq) (hi1.add hi2) hpt
  rw [integral_add' hi1 hi2, integral_indicator_const _ hIm, smul_eq_mul,
    ← gj_marg_real σ' measurableSet_Ici] at this
  unfold gjProfit gjSales at hqv
  unfold gjUnserved
  nlinarith [mul_le_mul_of_nonneg_left this hp.le]

/-- The arithmetic of the descent: if `kd ≤ V ≤ kq + pΛ` with `0 ≤ q < d ≤ d_c`,
`0 < p ≤ p̄` and `2p̄Λ ≤ V`, then the under-production `d − q` is at most `2p̄d_cΛ/V`. -/
theorem gj_all_arith {p pb k q d dc Λ V : ℝ} (hp : 0 < p) (hppb : p ≤ pb) (hq : 0 ≤ q)
    (hqd : q < d) (hd : d ≤ dc) (hΛ : 0 ≤ Λ) (hV : 0 < V) (hprem : 2 * pb * Λ ≤ V)
    (hlow : k * d ≤ V) (hup : V ≤ k * q + p * Λ) : V * (d - q) ≤ 2 * pb * dc * Λ := by
  have h1 : p * Λ ≤ pb * Λ := mul_le_mul_of_nonneg_right hppb hΛ
  have hk : 0 < k := by
    by_contra hk
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hk)) hq]
  have h2 : k * (d - q) ≤ p * Λ := by linarith
  have h3 : V ≤ 2 * k * d := by nlinarith [mul_le_mul_of_nonneg_left hqd.le hk.le]
  have h4 : V * (d - q) ≤ 2 * k * d * (d - q) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : 2 * d * (k * (d - q)) ≤ 2 * d * (p * Λ) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h6 : d * (p * Λ) ≤ dc * (pb * Λ) :=
    mul_le_mul hd h1 (mul_nonneg hp.le hΛ) (by linarith)
  nlinarith

/-- For every rule in `GertnerRule`: almost every pair `(q, p)` of a firm earning `V > 0`
under-produces by at most `2p̄D(c)/V` times the demand the rival leaves unserved below `p`,
whenever that unserved demand is at most `V/(2p̄)`. -/
theorem gj_under_bound_all (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ} (hpb : D pb = 0)
    {σ σ' : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ'] (E : IsGertnerBR D res tie c σ σ' V)
    (h' : ∀ᵐ y ∂σ', 0 ≤ y.1) (hLi : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ')
    (hpos : ∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) (hV : 0 < V) (hc : 0 < c) :
    ∀ᵐ x ∂σ, 2 * pb * gjUnserved D σ' x.2 ≤ V →
      V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ' x.2 := by
  filter_upwards [E.ae_eq, E.nonneg, hpos] with x hx hx0 hxp hprem
  have hΛ0 : 0 ≤ gjUnserved D σ' x.2 :=
    integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hp : 0 < x.2 := hc.trans hxp.1
  have hxpb : x.2 < pb := by
    by_contra h
    have : D x.2 ≤ D pb := hanti (not_lt.1 h)
    linarith [hxp.2.1]
  have hDc : D x.2 ≤ D c := hanti hxp.1.le
  by_cases hU : x.1 < D x.2
  · rw [max_eq_left (by linarith)]
    have hup := gj_under_point_all R hnn E h' hLi hx0 hp hx
    have hund := gj_undercut_limit_Ici hcont hnn hp (fun y hy => gj_undercut R hnn E h' hy)
    exact gj_all_arith hp hxpb.le hx0 hU hDc hΛ0 hV hprem hund hup
  · rw [max_eq_right (by linarith), mul_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (hnn c)) hΛ0

/-- **The descent on unserved demand, for every rule in `GertnerRule`.** Both firms earn
`V > 0`, prices lie in `(c, p̄)` almost surely, and each firm's under-production is bounded by
`2p̄D(c)/V` times the rival's unserved demand below its price whenever that is at most
`V/(2p̄)` (`gj_under_bound_all`). Then neither firm under-produces with positive probability.
Let `m` be the highest price below which nobody under-produces. Just above `m`, each firm's
unserved demand is at most a factor `2p̄D(c)/V · Pr{m < pᵢ < p} < 1` times the rival's, so
both vanish, contradicting the choice of `m`. -/
theorem gj_no_underproduction_all (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb V : ℝ}
    (hc : 0 < c) (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} [IsProbabilityMeasure σ1]
    [IsProbabilityMeasure σ2] (hV : 0 < V)
    (hpos1 : ∀ᵐ x ∂σ1, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)
    (hpos2 : ∀ᵐ x ∂σ2, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2)
    (hq1 : ∀ᵐ x ∂σ1, 0 ≤ x.1) (hq2 : ∀ᵐ x ∂σ2, 0 ≤ x.1)
    (hL1 : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ1)
    (hL2 : Integrable (fun y : ℝ × ℝ => max (D y.2 - y.1) 0) σ2)
    (hk1 : ∀ᵐ x ∂σ1, 2 * pb * gjUnserved D σ2 x.2 ≤ V →
      V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ2 x.2)
    (hk2 : ∀ᵐ x ∂σ2, 2 * pb * gjUnserved D σ1 x.2 ≤ V →
      V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ1 x.2) :
    σ1 {x | x.1 < D x.2} = 0 ∧ σ2 {x | x.1 < D x.2} = 0 := by
  set L : ℝ × ℝ → ℝ := fun y => max (D y.2 - y.1) 0 with hLdef
  have hL0 : ∀ y, 0 ≤ L y := fun y => le_max_right _ _
  obtain ⟨x0, -, hx0⟩ := gj_exists_of_ae hpos1 (s := Set.univ) (by simp)
  have hDc : 0 < D c := hx0.2.1.trans_le (hanti hx0.1.le)
  have hpbc : c < pb := by
    by_contra h
    have : D x0.2 ≤ D pb := hanti ((not_lt.1 h).trans hx0.1.le)
    linarith [hx0.2.1]
  have hpb0 : 0 < pb := hc.trans hpbc
  set K := 2 * pb * D c with hKdef
  have hK : 0 < K := by positivity
  have hΛnn : ∀ (σ : Measure (ℝ × ℝ)) p, 0 ≤ gjUnserved D σ p := fun σ p =>
    integral_nonneg fun y => Set.indicator_nonneg (fun y _ => hL0 y) y
  have hΛmono : ∀ σ : Measure (ℝ × ℝ), Integrable L σ → Monotone (gjUnserved D σ) :=
    fun σ hL a b hab => integral_mono (hL.indicator (measurable_snd measurableSet_Iio))
      (hL.indicator (measurable_snd measurableSet_Iio)) fun y =>
        Set.indicator_le_indicator_of_subset
          (Set.preimage_mono (Set.Iio_subset_Iio hab)) (fun y => hL0 y) y
  have hzero : ∀ σ : Measure (ℝ × ℝ), Integrable L σ → ∀ p, gjUnserved D σ p = 0 →
      ∀ᵐ y ∂σ, y.2 < p → L y = 0 := fun σ hL p h => by
    have := (integral_eq_zero_iff_of_nonneg
      (fun y => Set.indicator_nonneg (fun y _ => hL0 y) y)
      (hL.indicator (measurable_snd measurableSet_Iio))).1 h
    filter_upwards [this] with y hy hyp
    rw [Pi.zero_apply, Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyp)] at hy
    exact hy
  have hzero' : ∀ (σ : Measure (ℝ × ℝ)) p, (∀ᵐ y ∂σ, y.2 < p → L y = 0) →
      gjUnserved D σ p = 0 := fun σ p h => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with y hy
    rw [Pi.zero_apply]
    by_cases hyp : y.2 < p
    · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyp)]
      exact hy hyp
    · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyp)]
  have hfull : ∀ σ : Measure (ℝ × ℝ), (∀ᵐ y ∂σ, y.2 < pb → L y = 0) →
      (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) → σ {x | x.1 < D x.2} = 0 :=
    fun σ h hp => by
    have : ∀ᵐ y ∂σ, ¬ y.1 < D y.2 := by
      filter_upwards [h, hp] with y h1 h2 hU
      have hy : y.2 < pb := by
        by_contra hy
        have : D y.2 ≤ D pb := hanti (not_lt.1 hy)
        linarith [h2.2.1]
      have h3 := h1 hy
      simp only [hLdef] at h3
      have := max_eq_right_iff.1 h3
      linarith
    exact measure_mono_null (fun y hy => not_not.2 hy) (ae_iff.1 this)
  by_contra hcon
  set T : ℝ → Prop := fun p =>
    (∀ᵐ y ∂σ1, y.2 < p → L y = 0) ∧ (∀ᵐ y ∂σ2, y.2 < p → L y = 0) with hTdef
  have hTmono : ∀ p p', p ≤ p' → T p' → T p := fun p p' h hT =>
    ⟨hT.1.mono fun y hy hyp => hy (hyp.trans_le h), hT.2.mono fun y hy hyp => hy (hyp.trans_le h)⟩
  set S := {p | T p} with hS
  have hcS : c ∈ S := ⟨hpos1.mono fun y hy h => absurd hy.1 (not_lt.2 h.le),
    hpos2.mono fun y hy h => absurd hy.1 (not_lt.2 h.le)⟩
  have hpbS : ¬ T pb := fun hT => hcon ⟨hfull σ1 hT.1 hpos1, hfull σ2 hT.2 hpos2⟩
  have hbdd : BddAbove S := ⟨pb, fun s hs => by
    by_contra h
    exact hpbS (hTmono pb s (not_le.1 h).le hs)⟩
  set m := sSup S with hm
  have hbelow : ∀ p, p < m → T p := fun p hp => by
    obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨c, hcS⟩ hp
    exact hTmono p s hps.le hs
  have hTm : T m := by
    have key : ∀ σ : Measure (ℝ × ℝ), (∀ n : ℕ, ∀ᵐ y ∂σ, y.2 < m - 1 / ((n : ℝ) + 1) → L y = 0) →
        ∀ᵐ y ∂σ, y.2 < m → L y = 0 := fun σ h => by
      filter_upwards [ae_all_iff.2 h] with y hy hym
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hym)
      exact hy n (by linarith)
    have hb : ∀ n : ℕ, T (m - 1 / ((n : ℝ) + 1)) := fun n =>
      hbelow _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := (by positivity); linarith)
    exact ⟨key σ1 fun n => (hb n).1, key σ2 fun n => (hb n).2⟩
  have hΛm1 : gjUnserved D σ1 m = 0 := hzero' σ1 m hTm.1
  have hΛm2 : gjUnserved D σ2 m = 0 := hzero' σ2 m hTm.2
  have hat : ∀ σ σ' : Measure (ℝ × ℝ), (∀ᵐ y ∂σ, y.2 < m → L y = 0) →
      gjUnserved D σ' m = 0 →
      (∀ᵐ x ∂σ, 2 * pb * gjUnserved D σ' x.2 ≤ V →
        V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ' x.2) →
      ∀ᵐ y ∂σ, y.2 ≤ m → L y = 0 := fun σ σ' h1 h0 hk => by
    filter_upwards [h1, hk] with y hy hky hym
    rcases hym.lt_or_eq with h | h
    · exact hy h
    · have e : gjUnserved D σ' y.2 = 0 := by rw [h]; exact h0
      rw [e, mul_zero, mul_zero] at hky
      have h3 := hky hV.le
      have h4 := hL0 y
      simp only [hLdef] at h4 ⊢
      nlinarith
  have hTm1 := hat σ1 σ2 hTm.1 hΛm2 hk1
  have hTm2 := hat σ2 σ1 hTm.2 hΛm1 hk2
  -- the probability of prices in `(m, m + 1/(n+1))` tends to zero
  set pn : ℕ → ℝ := fun n => m + 1 / ((n : ℝ) + 1) with hpn
  have hs : ∀ σ : Measure (ℝ × ℝ), IsFiniteMeasure σ →
      Tendsto (fun n => σ.real (Prod.snd ⁻¹' Set.Ioo m (pn n))) atTop (𝓝 0) := fun σ _ => by
    have hI : ⋂ n : ℕ, (Prod.snd ⁻¹' Set.Ioo m (pn n) : Set (ℝ × ℝ)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
      rw [Set.mem_iInter] at hy
      have h1 : y.2 ∈ ⋂ n : ℕ, Set.Iio (m + 1 / ((n : ℝ) + 1)) :=
        Set.mem_iInter.2 fun n => (hy n).2
      rw [gj_Iio_iInter] at h1
      exact absurd (hy 0).1 (not_lt.2 h1)
    have hT := tendsto_measure_iInter_atTop (μ := σ)
      (s := fun n : ℕ => (Prod.snd ⁻¹' Set.Ioo m (pn n) : Set (ℝ × ℝ)))
      (fun n => (measurable_snd measurableSet_Ioo).nullMeasurableSet)
      (fun n k hnk => Set.preimage_mono (Set.Ioo_subset_Ioo_right (by
        have : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 1)
        simp only [hpn]
        linarith))) ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at hT
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
    rw [ENNReal.toReal_zero] at this
    exact this.congr fun n => rfl
  have hε : 0 < V / K := div_pos hV hK
  obtain ⟨n, hn1, hn2⟩ := (((hs σ1 inferInstance).eventually (gt_mem_nhds hε)).and
    ((hs σ2 inferInstance).eventually (gt_mem_nhds hε))).exists
  set p := pn n with hpdef
  have hmp : m < p := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hpdef, hpn]
    linarith
  set s1 := σ1.real (Prod.snd ⁻¹' Set.Ioo m p) with hs1
  set s2 := σ2.real (Prod.snd ⁻¹' Set.Ioo m p) with hs2
  have hs10 : 0 ≤ s1 := measureReal_nonneg
  have hs20 : 0 ≤ s2 := measureReal_nonneg
  have hIoo : MeasurableSet (Prod.snd ⁻¹' Set.Ioo m p : Set (ℝ × ℝ)) :=
    measurable_snd measurableSet_Ioo
  -- unserved demand below `p` is at most `D(c)` times the probability of `(m, p)`
  have hsmall : ∀ σ : Measure (ℝ × ℝ), IsFiniteMeasure σ → Integrable L σ →
      (∀ᵐ y ∂σ, y.2 ≤ m → L y = 0) →
      (∀ᵐ x ∂σ, c < x.2 ∧ 0 < D x.2 ∧ V ≤ (x.2 - c) * D x.2) → (∀ᵐ x ∂σ, 0 ≤ x.1) →
      gjUnserved D σ p ≤ D c * σ.real (Prod.snd ⁻¹' Set.Ioo m p) := fun σ _ hL h0 hp hn => by
    have hpt : ∀ᵐ y ∂σ, (Prod.snd ⁻¹' Set.Iio p).indicator L y ≤
        (Prod.snd ⁻¹' Set.Ioo m p).indicator (fun _ => D c) y := by
      filter_upwards [h0, hp, hn] with y hy hyp hy0
      by_cases hyl : y.2 < p
      · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyl)]
        by_cases hym : y.2 ≤ m
        · rw [hy hym]
          exact Set.indicator_nonneg (fun _ _ => (hnn c)) y
        · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Ioo m p from ⟨not_le.1 hym, hyl⟩)]
          exact max_le (by linarith [hanti hyp.1.le]) (hnn c)
      · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyl)]
        exact Set.indicator_nonneg (fun _ _ => (hnn c)) y
    have := integral_mono_ae (hL.indicator (measurable_snd measurableSet_Iio))
      ((integrable_const (D c)).indicator hIoo) hpt
    rw [integral_indicator_const _ hIoo, smul_eq_mul, mul_comm] at this
    exact this
  have hΛ1 := hsmall σ1 inferInstance hL1 hTm1 hpos1 hq1
  have hΛ2 := hsmall σ2 inferInstance hL2 hTm2 hpos2 hq2
  -- each firm's unserved demand is a small multiple of the rival's
  have hstep : ∀ σ σ' : Measure (ℝ × ℝ), IsFiniteMeasure σ → Integrable L σ →
      (∀ᵐ y ∂σ, y.2 ≤ m → L y = 0) →
      (∀ᵐ x ∂σ, 2 * pb * gjUnserved D σ' x.2 ≤ V →
        V * max (D x.2 - x.1) 0 ≤ 2 * pb * D c * gjUnserved D σ' x.2) →
      Integrable L σ' → 2 * pb * gjUnserved D σ' p ≤ V →
      gjUnserved D σ p ≤ σ.real (Prod.snd ⁻¹' Set.Ioo m p) * (K * gjUnserved D σ' p / V) :=
    fun σ σ' _ hL h0 hk hL' hprem => by
    have hpt : ∀ᵐ y ∂σ, (Prod.snd ⁻¹' Set.Iio p).indicator L y ≤
        (Prod.snd ⁻¹' Set.Ioo m p).indicator (fun _ => K * gjUnserved D σ' p / V) y := by
      filter_upwards [h0, hk] with y hy hky
      have hc0 : 0 ≤ K * gjUnserved D σ' p / V := div_nonneg (mul_nonneg hK.le (hΛnn σ' p)) hV.le
      by_cases hyl : y.2 < p
      · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Iio p from hyl)]
        by_cases hym : y.2 ≤ m
        · rw [hy hym]
          exact Set.indicator_nonneg (fun _ _ => hc0) y
        · rw [Set.indicator_of_mem (show y ∈ Prod.snd ⁻¹' Set.Ioo m p from ⟨not_le.1 hym, hyl⟩)]
          have hmo : gjUnserved D σ' y.2 ≤ gjUnserved D σ' p := hΛmono σ' hL' hyl.le
          have h1 := hky (by nlinarith)
          rw [le_div_iff₀ hV]
          simp only [hLdef]
          nlinarith [mul_le_mul_of_nonneg_left hmo hK.le]
      · rw [Set.indicator_of_notMem (show y ∉ Prod.snd ⁻¹' Set.Iio p from hyl)]
        exact Set.indicator_nonneg (fun _ _ => hc0) y
    have := integral_mono_ae (hL.indicator (measurable_snd measurableSet_Iio))
      ((integrable_const _).indicator hIoo) hpt
    rw [integral_indicator_const _ hIoo, smul_eq_mul] at this
    exact this
  have hp1 : 2 * pb * gjUnserved D σ1 p ≤ V := by
    have : s1 * K < V := by rwa [lt_div_iff₀ hK] at hn1
    nlinarith [mul_le_mul_of_nonneg_left hΛ1 (by positivity : (0 : ℝ) ≤ 2 * pb)]
  have hp2 : 2 * pb * gjUnserved D σ2 p ≤ V := by
    have : s2 * K < V := by rwa [lt_div_iff₀ hK] at hn2
    nlinarith [mul_le_mul_of_nonneg_left hΛ2 (by positivity : (0 : ℝ) ≤ 2 * pb)]
  have hA := hstep σ1 σ2 inferInstance hL1 hTm1 hk1 hL2 hp2
  have hB := hstep σ2 σ1 inferInstance hL2 hTm2 hk2 hL1 hp1
  set A := gjUnserved D σ1 p with hAdef
  set B := gjUnserved D σ2 p with hBdef
  have hA0 : 0 ≤ A := hΛnn σ1 p
  have hB0 : 0 ≤ B := hΛnn σ2 p
  set t1 := s1 * K / V with ht1
  set t2 := s2 * K / V with ht2
  have et1 : s1 * (K * B / V) = t1 * B := by rw [ht1]; ring
  have et2 : s2 * (K * A / V) = t2 * A := by rw [ht2]; ring
  rw [et1] at hA
  rw [et2] at hB
  have ht10 : 0 ≤ t1 := div_nonneg (mul_nonneg hs10 hK.le) hV.le
  have ht20 : 0 ≤ t2 := div_nonneg (mul_nonneg hs20 hK.le) hV.le
  have ht11 : t1 < 1 := by rw [ht1, div_lt_one hV]; rwa [lt_div_iff₀ hK] at hn1
  have ht21 : t2 < 1 := by rw [ht2, div_lt_one hV]; rwa [lt_div_iff₀ hK] at hn2
  have hAA : A ≤ t1 * (t2 * A) := hA.trans (mul_le_mul_of_nonneg_left hB ht10)
  have htt : t1 * t2 < 1 := (mul_le_of_le_one_left ht20 ht11.le).trans_lt ht21
  have hA00 : A = 0 := by
    by_contra hne
    have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
    have := mul_lt_of_lt_one_left hApos htt
    rw [mul_assoc] at this
    linarith
  have hB00 : B = 0 := by
    rw [hA00, mul_zero] at hB
    exact le_antisymm hB hB0
  have hTp : T p := ⟨hzero σ1 hL1 p hA00, hzero σ2 hL2 p hB00⟩
  have := le_csSup hbdd (show p ∈ S from hTp)
  linarith

/-- **Exercise 5.9 (i) for every rationing rule** (Tirole, pp. 233, 236), for joint mixed
strategies over `(q, p)`, with under-production and common atoms allowed. With `c > 0`,
continuous nonincreasing demand `D ≥ 0` and a choke price `D(p̄) = 0`, for every rule in
`GertnerRule` whose residual demand at the higher price is at most the demand there
(`res pₗ s pₕ ≤ D(pₕ)`; no restriction on ties or on how the residual varies with the price):
in every joint mixed equilibrium both firms make zero profit. -/
theorem exercise_5_9_i_joint_all_rules (R : GertnerRule D res tie)
    (hresD : ∀ pl s ph, pl < ph → 0 ≤ s → s ≤ D pl → res pl s ph ≤ D ph)
    (hcont : Continuous D) (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c)
    (hpb : D pb = 0) {σ1 σ2 : Measure (ℝ × ℝ)} {V1 V2 : ℝ}
    (E : IsGertnerJointEqm D res tie c σ1 σ2 V1 V2) : V1 = 0 ∧ V2 = 0 := by
  obtain ⟨heq, h0⟩ := gertnerJoint_values_eq R hresD hcont hnn hc E
  rcases h0.lt_or_eq with hV | hV
  · exfalso
    obtain ⟨E1, E2⟩ := E
    rw [← heq] at E2
    have := E1.prob
    have := E2.prob
    have hS1 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ1, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E1.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hS2 : ∀ q p, 0 ≤ q → ∀ᵐ y ∂σ2, gSales D res tie q p y.1 y.2 ≤ D p := fun q p hq =>
      E2.nonneg.mono fun y hy => gj_sales_resD R hnn hresD hq hy
    have hp1 := gj_point_pos R hnn hc E1 E2.nonneg hS2 hV
    have hp2 := gj_point_pos R hnn hc E2 E1.nonneg hS1 hV
    have hL1 := gj_unserved_integrable hcont hanti hnn (hp1.mono fun x hx => hx.1) E1.nonneg
    have hL2 := gj_unserved_integrable hcont hanti hnn (hp2.mono fun x hx => hx.1) E2.nonneg
    have hk1 := gj_under_bound_all R hcont hanti hnn hpb E1 E2.nonneg hL2 hp1 hV hc
    have hk2 := gj_under_bound_all R hcont hanti hnn hpb E2 E1.nonneg hL1 hp2 hV hc
    obtain ⟨h1, h2⟩ := gj_no_underproduction_all hanti hnn hc hpb hV hp1 hp2 E1.nonneg E2.nonneg
      hL1 hL2 hk1 hk2
    have hf1 : ∀ᵐ x ∂σ1, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h1)
    have hf2 : ∀ᵐ x ∂σ2, D x.2 ≤ x.1 := ae_iff.2 (by simpa only [not_le] using h2)
    have := (exercise_5_9_i_joint R hcont hanti hnn hc hpb ⟨E1, E2⟩ hf1 hf2).1
    linarith
  · exact ⟨hV.symm, heq ▸ hV.symm⟩

/-! ### The strategies of `IsGertnerMixedEqm` as a special case -/

/-- The joint strategy of a firm that draws its price `p` from `μ` and produces `D(p)`: the
image of `μ` under `p ↦ (D(p), p)`. -/
noncomputable def gjLift (D : ℝ → ℝ) (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  μ.map fun p => (D p, p)

/-- A property of `(D(p), p)` holding for `μ`-almost every `p` holds `gjLift D μ`-almost
surely (no measurability of the property is needed: the lift lives on the graph of `D`). -/
theorem gj_ae_lift (hD : Measurable D) {μ : Measure ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p ∂μ, P (D p, p)) : ∀ᵐ x ∂gjLift D μ, P x := by
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : Measurable fun p : ℝ => (D p, p) := hD.prodMk measurable_id
  have hset : MeasurableSet {x : ℝ × ℝ | x.2 ∉ M ∧ x.1 = D x.2} :=
    (measurable_snd hMm).compl.inter (measurableSet_eq_fun measurable_fst (hD.comp measurable_snd))
  have hgood : ∀ᵐ x ∂gjLift D μ, x.2 ∉ M ∧ x.1 = D x.2 := by
    unfold gjLift
    rw [ae_map_iff hf.aemeasurable hset]
    have : ∀ᵐ p ∂μ, p ∉ M := ae_iff.2 (by simpa using hM0)
    filter_upwards [this] with p hp using ⟨hp, rfl⟩
  filter_upwards [hgood] with x hx
  have hx' : x = (D x.2, x.2) := Prod.ext hx.2 rfl
  rw [hx']
  by_contra hn
  exact hx.1 (hM hn)

/-- Against a lifted strategy, expected sales are well defined and equal the expected sales
`∫ gSales(q, p, D(p'), p') dμ(p')` of `gExpProfit`. -/
theorem gj_lift_sales (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (hD : Measurable D)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {q p : ℝ} (hq : 0 ≤ q) :
    Integrable (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) (gjLift D μ) ∧
      gjSales D res tie (gjLift D μ) q p = ∫ p', gSales D res tie q p (D p') p' ∂μ := by
  set G : ℝ → ℝ := fun p' => gSales D res tie q p (D p') p' with hGdef
  have hG : G = fun p' => (Set.Ioi p).indicator (fun _ => min q (D p)) p' +
      ({p} : Set ℝ).indicator (fun _ => tie p q (D p)) p' := by
    funext p'
    rw [hGdef]
    beta_reduce
    rcases lt_trichotomy p p' with h | rfl | h
    · rw [gSales_lt h, Set.indicator_of_mem (Set.mem_Ioi.2 h),
        Set.indicator_of_notMem (by simp [h.ne']), add_zero]
    · rw [gSales_eq, Set.indicator_of_notMem (by simp),
        Set.indicator_of_mem (Set.mem_singleton p), zero_add]
    · have h1 := R.resid_le p' (D p') p h (hnn p') le_rfl
      have h2 := R.resid_ge p' (D p') p h (hnn p') le_rfl
      rw [sub_self, max_self] at h1
      have h0 : res p' (D p') p = 0 := le_antisymm h1 ((le_max_right _ _).trans h2)
      rw [gSales_gt h, min_self, h0, min_eq_right hq,
        Set.indicator_of_notMem (by simp [h.le]), Set.indicator_of_notMem (by simp [h.ne]),
        add_zero]
  have hGm : Measurable G := by
    rw [hG]
    exact (measurable_const.indicator measurableSet_Ioi).add
      (measurable_const.indicator (measurableSet_singleton p))
  have hf : Measurable fun p : ℝ => (D p, p) := hD.prodMk measurable_id
  have hae : (fun y : ℝ × ℝ => gSales D res tie q p y.1 y.2) =ᵐ[gjLift D μ] fun y => G y.2 :=
    gj_ae_lift hD (P := fun y => gSales D res tie q p y.1 y.2 = G y.2) (ae_of_all _ fun _ => rfl)
  have hbound : ∀ p', ‖G p'‖ ≤ q := fun p' => by
    have := gSales_bounds (a := p) (b := p') R hnn hq (hnn p')
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  have : IsFiniteMeasure (gjLift D μ) := by unfold gjLift; infer_instance
  have hint : Integrable (fun y : ℝ × ℝ => G y.2) (gjLift D μ) :=
    (integrable_const q).mono' (hGm.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun y => hbound y.2)
  refine ⟨hint.congr hae.symm, ?_⟩
  unfold gjSales
  rw [integral_congr_ae hae]
  unfold gjLift
  exact integral_map (f := fun y : ℝ × ℝ => G y.2) hf.aemeasurable
    (hGm.comp measurable_snd).aestronglyMeasurable

/-- Against a lifted strategy, `gjProfit` is `gExpProfit` with output `D(p')` at price `p'`. -/
theorem gj_lift_profit (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p) (hD : Measurable D)
    {c : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {q p : ℝ} (hq : 0 ≤ q) :
    gjProfit D res tie c (gjLift D μ) q p = gExpProfit D res tie c μ D q p := by
  unfold gjProfit gExpProfit
  rw [(gj_lift_sales R hnn hD hq).2]

/-- A lifted strategy produces exactly the demand at its price. -/
theorem gj_lift_full (hD : Measurable D) {μ : Measure ℝ} : ∀ᵐ x ∂gjLift D μ, D x.2 ≤ x.1 :=
  gj_ae_lift hD (P := fun x => D x.2 ≤ x.1) (ae_of_all _ fun _ => le_rfl)

/-- **The strategy space of `IsGertnerMixedEqm` is a special case.** Price distributions
`μ₁, μ₂` with output `D(p)` at price `p` form an equilibrium of `IsGertnerMixedEqm` exactly
when their lifts `gjLift D μᵢ` (joint strategies on the graph of `D`) form a joint mixed
equilibrium, with the same payoffs. -/
theorem isGertnerJointEqm_lift_iff (R : GertnerRule D res tie) (hnn : ∀ p, 0 ≤ D p)
    (hD : Measurable D) {c : ℝ} {μ1 μ2 : Measure ℝ} [IsProbabilityMeasure μ1]
    [IsProbabilityMeasure μ2] {V1 V2 : ℝ} :
    IsGertnerJointEqm D res tie c (gjLift D μ1) (gjLift D μ2) V1 V2 ↔
      IsGertnerMixedEqm D res tie c μ1 μ2 V1 V2 := by
  have hf : Measurable fun p : ℝ => (D p, p) := hD.prodMk measurable_id
  constructor
  · rintro ⟨E1, E2⟩
    refine ⟨inferInstance, inferInstance, fun q p hq => ?_, ?_, fun q p hq => ?_, ?_⟩
    · rw [← gj_lift_profit R hnn hD hq]; exact E1.le q p hq
    · filter_upwards [ae_of_ae_map hf.aemeasurable E1.ae_eq] with p hp
      rwa [← gj_lift_profit R hnn hD (hnn p)]
    · rw [← gj_lift_profit R hnn hD hq]; exact E2.le q p hq
    · filter_upwards [ae_of_ae_map hf.aemeasurable E2.ae_eq] with p hp
      rwa [← gj_lift_profit R hnn hD (hnn p)]
  · rintro ⟨-, -, hle1, hae1, hle2, hae2⟩
    refine ⟨⟨by unfold gjLift; infer_instance, ?_, fun q p hq => (gj_lift_sales R hnn hD hq).1,
      fun q p hq => ?_, ?_⟩, ⟨by unfold gjLift; infer_instance, ?_,
      fun q p hq => (gj_lift_sales R hnn hD hq).1, fun q p hq => ?_, ?_⟩⟩
    · exact gj_ae_lift hD (P := fun x => 0 ≤ x.1) (ae_of_all _ hnn)
    · rw [gj_lift_profit R hnn hD hq]; exact hle1 q p hq
    · refine gj_ae_lift hD (P := fun x => gjProfit D res tie c (gjLift D μ2) x.1 x.2 = V1) ?_
      filter_upwards [hae1] with p hp
      rwa [gj_lift_profit R hnn hD (hnn p)]
    · exact gj_ae_lift hD (P := fun x => 0 ≤ x.1) (ae_of_all _ hnn)
    · rw [gj_lift_profit R hnn hD hq]; exact hle2 q p hq
    · refine gj_ae_lift hD (P := fun x => gjProfit D res tie c (gjLift D μ1) x.1 x.2 = V2) ?_
      filter_upwards [hae2] with p hp
      rwa [gj_lift_profit R hnn hD (hnn p)]

/-- `exercise_5_9_i` recovered from the joint theorem: equilibria of `IsGertnerMixedEqm` are
joint equilibria without under-production, so both firms make zero profit (here without the
hypothesis `D(c) > 0`). -/
theorem exercise_5_9_i_mixed_of_joint (R : GertnerRule D res tie) (hcont : Continuous D)
    (hanti : Antitone D) (hnn : ∀ p, 0 ≤ D p) {c pb : ℝ} (hc : 0 < c) (hpb : D pb = 0)
    {μ1 μ2 : Measure ℝ} {V1 V2 : ℝ} (E : IsGertnerMixedEqm D res tie c μ1 μ2 V1 V2) :
    V1 = 0 ∧ V2 = 0 := by
  have := E.1
  have := E.2.1
  exact exercise_5_9_i_joint R hcont hanti hnn hc hpb
    ((isGertnerJointEqm_lift_iff R hnn hcont.measurable).2 E) (gj_lift_full hcont.measurable)
    (gj_lift_full hcont.measurable)

end TIO.ShortRunPriceCompetition
