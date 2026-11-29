/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.SufficientRestraints

/-!
# Downstream moral hazard: promotional services

Tirole, §4.2.2 Example 2, pp. 177-179, Exercises 4.3 and 4.4, with the Answers, pp. 199-200.

**Model.** Demand `q = D(p, s)` depends on the retail price and on the retailer's services
`s ∈ ℝ`, which cost him `Φ(s)` per unit of output and are not contractible. The retailer
picks `(p, s)` (`IsMHRetailerChoice`); the integrated structure maximises
`[p − c − Φ(s)]D(p, s)` (`IsMHIntegrated`). Contracts are those of the price-only framework
(`Contract`); `mh_bridge` shows that with `D(p, s) = D(p)` and `Φ = 0` every notion reduces to
the price-only one of `DoubleMarginalization`.

**Results.**
* `mh_linear_profits`, `claim_4_2_2_o_externality`: under a linear price the profits are
  `(p_w − c)D` and `[p − p_w − Φ(s)]D`, and the retailer ignores `(p_w − c)∂D/∂s`.
* `claim_4_2_2_o`, `claim_4_2_2_o_strict`, `claim_4_2_2_o_instance`: for any retail price the
  retailer supplies too few services and demand is too small.
* `claim_4_2_2_o_extreme`: the extreme case `D(p − s)`, `Φ(s) = s`.
* `claim_4_2_2_p`: the franchise fee `p_w = c`, `A = Πᵐ` is sufficient.
* `claim_4_2_2_q`, `claim_4_2_2_q_instance`: RPM alone is not sufficient.
* `exercise_4_3`, `exercise_4_3_unconstrained`, `exercise_4_3_instance`: quantity forcing
  `q ≥ qᵐ` with the linear price `p_w = pᵐ − Φ(sᵐ)` yields the integrated profit.
* `exercise_4_4_i`, `exercise_4_4_ii`, `exercise_4_4_ii_deviation`, `exercise_4_4_instance`:
  the three-way contract with a marginal source.
* Welfare (p. 177, "the same conclusion holds for example 2"), with `S(p, s) = ∫_p^∞ D(u, s) du`
  (`mhSurplus`, `mhWelfare`): `claim_4_2_2_n_example2_profit` (profit and demand higher when
  integrated, any `D`), `claim_4_2_2_n_example2` (surplus and welfare, vertical-shift demand
  `d(p − g(s))`), `claim_4_2_2_n_example2_mono` (`D` increasing in `s`, integrated price lower
  and services higher), `claim_4_2_2_n_example2_instance`.

**Departures.** "Too few services" is proved by revealed preference and needs only that `D` is
strictly increasing in `s` (no supermodularity); strictness uses differentiability. In
Exercise 4.3 the integrated margin `pᵐ − c − Φ(sᵐ)` is assumed non-negative. In Exercise 4.4
the decentralised game is simultaneous (Nash) between the retailer `(p, s)` and the
manufacturer `S`; coalition-proofness failure is proved precisely (`exercise_4_4_ii`,
`exercise_4_4_ii_deviation`). The welfare comparison is proved for vertical-shift demands (and
under an outcome condition for general demands); for service-rotating demands it is not
established.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### The model with services (§4.2.2 Example 2, p. 177) -/

/-- The retailer's profit at `(p, s)` under the contract `K`: `[p − Φ(s)]D(p, s) − T(D(p, s))`
(Tirole, §4.2.2, pp. 177-178). -/
def mhRetailerProfit (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (K : Contract) (p s : ℝ) : ℝ :=
  (p - Φ s) * D p s - K.T (D p s)

/-- The manufacturer's profit at `(p, s)` under `K`: `T(D(p, s)) − cD(p, s)`. -/
def mhManufacturerProfit (c : ℝ) (D : ℝ → ℝ → ℝ) (K : Contract) (p s : ℝ) : ℝ :=
  K.T (D p s) - c * D p s

/-- The vertical structure's profit `[p − c − Φ(s)]D(p, s)` (Tirole, p. 177). -/
def mhAggregateProfit (c : ℝ) (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : ℝ := (p - c - Φ s) * D p s

/-- `(p, s)` is the retailer's choice under `K`: an allowed price with allowed quantity, maximising
his profit over all such `(p', s')`; services are not contractible (Tirole, p. 178). -/
def IsMHRetailerChoice (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (K : Contract) (p s : ℝ) : Prop :=
  p ∈ K.prices ∧ D p s ∈ K.quantities ∧ ∀ p' s', p' ∈ K.prices → D p' s' ∈ K.quantities →
    mhRetailerProfit D Φ K p' s' ≤ mhRetailerProfit D Φ K p s

/-- `(pᵐ, sᵐ)` is the vertically integrated price and service level: it maximises
`[p − c − Φ(s)]D(p, s)` over `p > 0`, `s ∈ ℝ` (Tirole, p. 177). -/
def IsMHIntegrated (c : ℝ) (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : Prop :=
  0 < p ∧ ∀ p' s', 0 < p' → mhAggregateProfit c D Φ p' s' ≤ mhAggregateProfit c D Φ p s

/-- A class of contracts is sufficient with services: under one of them the retailer chooses
`(p, s)`, accepts, and the manufacturer obtains the integrated profit. -/
def IsMHSufficient (c : ℝ) (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (𝒦 : Set Contract) : Prop :=
  ∃ K ∈ 𝒦, ∃ p s, IsMHRetailerChoice D Φ K p s ∧ 0 ≤ mhRetailerProfit D Φ K p s ∧
    ∀ p' s', 0 < p' → mhAggregateProfit c D Φ p' s' ≤ mhManufacturerProfit c D K p s

/-- The retailer's and manufacturer's profits add up to the aggregate profit. -/
theorem mh_retailer_add_manufacturer (c : ℝ) (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (K : Contract)
    (p s : ℝ) :
    mhRetailerProfit D Φ K p s + mhManufacturerProfit c D K p s = mhAggregateProfit c D Φ p s := by
  unfold mhRetailerProfit mhManufacturerProfit mhAggregateProfit
  ring

/-- Bridge to the price-only framework: when demand does not depend on services and services
are free, the profits, the retailer's choice, the integrated price and sufficiency are those of
`DoubleMarginalization` (`retailerProfit`, `IsRetailerChoice`, `IsIntegratedPrice`,
`IsSufficient`). -/
theorem mh_bridge (c : ℝ) (D : ℝ → ℝ) (K : Contract) (𝒦 : Set Contract) (p s : ℝ) :
    mhRetailerProfit (fun p _ => D p) (fun _ => 0) K p s = retailerProfit D K p ∧
    mhManufacturerProfit c (fun p _ => D p) K p s = manufacturerProfit c D K p ∧
    mhAggregateProfit c (fun p _ => D p) (fun _ => 0) p s = aggregateProfit c D p ∧
    (IsMHRetailerChoice (fun p _ => D p) (fun _ => 0) K p s ↔ IsRetailerChoice D K p) ∧
    (IsMHIntegrated c (fun p _ => D p) (fun _ => 0) p s ↔ IsIntegratedPrice c D p) ∧
    (IsMHSufficient c (fun p _ => D p) (fun _ => 0) 𝒦 ↔ IsSufficient c D 𝒦) := by
  have hR : ∀ p s, mhRetailerProfit (fun p _ => D p) (fun _ => 0) K p s = retailerProfit D K p :=
    fun p s => by simp only [mhRetailerProfit, retailerProfit, sub_zero]
  have hA : ∀ p s, mhAggregateProfit c (fun p _ => D p) (fun _ => 0) p s =
      aggregateProfit c D p := fun p s => by
    simp only [mhAggregateProfit, aggregateProfit, sub_zero]
  have hM : ∀ K' p s, mhManufacturerProfit c (fun p _ => D p) K' p s =
      manufacturerProfit c D K' p := fun _ _ _ => rfl
  have hI : ∀ p s, IsMHIntegrated c (fun p _ => D p) (fun _ => 0) p s ↔
      IsIntegratedPrice c D p := fun p s => by
    unfold IsMHIntegrated IsIntegratedPrice Monopoly.IsMonopolyPrice
    simp only [hA, ← aggregateProfit_eq_priceProfit]
    exact ⟨fun ⟨h0, h⟩ => ⟨h0, fun x hx => h x s hx⟩, fun ⟨h0, h⟩ => ⟨h0, fun x _ hx => h x hx⟩⟩
  have hC : ∀ K' p s, IsMHRetailerChoice (fun p _ => D p) (fun _ => 0) K' p s ↔
      IsRetailerChoice D K' p := fun K' p s => by
    have hR' : ∀ p s, mhRetailerProfit (fun p _ => D p) (fun _ => 0) K' p s =
        retailerProfit D K' p := fun p s => by
      simp only [mhRetailerProfit, retailerProfit, sub_zero]
    unfold IsMHRetailerChoice IsRetailerChoice
    simp only [hR']
    exact ⟨fun ⟨h1, h2, h⟩ => ⟨h1, h2, fun x hx hq => h x s hx hq⟩,
      fun ⟨h1, h2, h⟩ => ⟨h1, h2, fun x _ hx hq => h x hx hq⟩⟩
  refine ⟨hR p s, hM K p s, hA p s, hC K p s, hI p s, ?_⟩
  unfold IsMHSufficient IsSufficient Accepts
  constructor
  · rintro ⟨K', hK', p', s', hch, hacc, hmax⟩
    refine ⟨K', hK', p', (hC K' p' s').1 hch, ?_, fun x hx => ?_⟩
    · have : mhRetailerProfit (fun p _ => D p) (fun _ => 0) K' p' s' = retailerProfit D K' p' := by
        simp only [mhRetailerProfit, retailerProfit, sub_zero]
      rw [← this]
      exact hacc
    · rw [← hA x 0, ← hM]
      exact hmax x 0 hx
  · rintro ⟨K', hK', p', hch, hacc, hmax⟩
    refine ⟨K', hK', p', 0, (hC K' p' 0).2 hch, ?_, fun x y hx => ?_⟩
    · have : mhRetailerProfit (fun p _ => D p) (fun _ => 0) K' p' 0 = retailerProfit D K' p' := by
        simp only [mhRetailerProfit, retailerProfit, sub_zero]
      rw [this]
      exact hacc
    · rw [hA x y, hM]
      exact hmax x hx

/-! ### Decentralised linear pricing: too few services (p. 178) -/

/-- Under the linear price `p_w` the manufacturer earns `(p_w − c)D(p, s)` and the retailer
`[p − p_w − Φ(s)]D(p, s)` (Tirole, §4.2.2, p. 178). -/
theorem mh_linear_profits (c : ℝ) (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p s : ℝ) :
    mhManufacturerProfit c D (Contract.linear pw) p s = (pw - c) * D p s ∧
    mhRetailerProfit D Φ (Contract.linear pw) p s = (p - pw - Φ s) * D p s := by
  simp only [mhManufacturerProfit, mhRetailerProfit, Contract.linear, Contract.nonlinear]
  constructor <;> ring

/-- **Claim** (Tirole, §4.2.2, p. 178). The service externality: the marginal aggregate profit
from services is the retailer's marginal profit plus `(p_w − c)∂D/∂s`, which the retailer does
not take into account. -/
theorem claim_4_2_2_o_externality {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {c pw p s Ds Φ' : ℝ}
    (hD : HasDerivAt (D p) Ds s) (hΦ : HasDerivAt Φ Φ' s) :
    HasDerivAt (fun s => (p - pw - Φ s) * D p s) (-Φ' * D p s + (p - pw - Φ s) * Ds) s ∧
    HasDerivAt (mhAggregateProfit c D Φ p)
      ((-Φ' * D p s + (p - pw - Φ s) * Ds) + (pw - c) * Ds) s := by
  have h1 : HasDerivAt (fun s => (p - pw - Φ s) * D p s)
      ((0 - Φ') * D p s + (p - pw - Φ s) * Ds) s :=
    ((hasDerivAt_const s (p - pw)).sub hΦ).mul hD
  have h2 : HasDerivAt (mhAggregateProfit c D Φ p) ((0 - Φ') * D p s + (p - c - Φ s) * Ds) s :=
    ((hasDerivAt_const s (p - c)).sub hΦ).mul hD
  refine ⟨by convert h1 using 1; ring, by convert h2 using 1; ring⟩

/-- Revealed preference: if `x₁` maximises `G − w₁q` and `x₂` maximises `G − w₂q` on a set with
`w₁ < w₂`, then `q(x₂) ≤ q(x₁)`. -/
theorem mh_revealed {X : Type*} (S : Set X) (G q : X → ℝ) {w₁ w₂ : ℝ} (hw : w₁ < w₂)
    {x₁ x₂ : X} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (hm₁ : ∀ x ∈ S, G x - w₁ * q x ≤ G x₁ - w₁ * q x₁)
    (hm₂ : ∀ x ∈ S, G x - w₂ * q x ≤ G x₂ - w₂ * q x₂) : q x₂ ≤ q x₁ := by
  have a := hm₁ x₂ h₂
  have b := hm₂ x₁ h₁
  nlinarith

/-- **Claim** (Tirole, §4.2.2, p. 178). For any retail price `p`, under a linear price
`p_w > c` the retailer provides too few services and so causes demand to be too small: if `s_r`
maximises his profit `[p − p_w − Φ(s)]D(p, s)` and `s_i` maximises the vertical structure's
`[p − c − Φ(s)]D(p, s)`, then `s_r ≤ s_i` and `D(p, s_r) ≤ D(p, s_i)`, whenever `D(p, ·)` is
strictly increasing (no single-crossing condition is needed). -/
theorem claim_4_2_2_o {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {c pw p sr si : ℝ} (hcw : c < pw)
    (hmono : StrictMono (D p)) (hr : ∀ s, (p - pw - Φ s) * D p s ≤ (p - pw - Φ sr) * D p sr)
    (hi : ∀ s, mhAggregateProfit c D Φ p s ≤ mhAggregateProfit c D Φ p si) :
    sr ≤ si ∧ D p sr ≤ D p si := by
  have hq : D p sr ≤ D p si := by
    refine mh_revealed Set.univ (fun s => (p - Φ s) * D p s) (D p) hcw (Set.mem_univ si)
      (Set.mem_univ sr) (fun x _ => ?_) (fun x _ => ?_)
    · have := hi x
      unfold mhAggregateProfit at this
      linarith
    · have := hr x
      linarith
  exact ⟨hmono.le_iff_le.1 hq, hq⟩

/-- **Claim** (Tirole, §4.2.2, p. 178), strict form: if moreover `D(p, ·)` and `Φ` are
differentiable at `s_r` with `∂D/∂s > 0`, then `s_r < s_i` and `D(p, s_r) < D(p, s_i)`. -/
theorem claim_4_2_2_o_strict {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {c pw p sr si Ds Φ' : ℝ}
    (hcw : c < pw) (hmono : StrictMono (D p))
    (hr : ∀ s, (p - pw - Φ s) * D p s ≤ (p - pw - Φ sr) * D p sr)
    (hi : ∀ s, mhAggregateProfit c D Φ p s ≤ mhAggregateProfit c D Φ p si)
    (hD : HasDerivAt (D p) Ds sr) (hΦ : HasDerivAt Φ Φ' sr) (hDs : 0 < Ds) :
    sr < si ∧ D p sr < D p si := by
  obtain ⟨hle, -⟩ := claim_4_2_2_o hcw hmono hr hi
  have hlt : sr < si := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      obtain ⟨d1, d2⟩ := claim_4_2_2_o_externality (c := c) (pw := pw) hD hΦ
      have e1 := (show IsLocalMax (fun s => (p - pw - Φ s) * D p s) sr from
        Filter.Eventually.of_forall hr).hasDerivAt_eq_zero d1
      have e2 := (show IsLocalMax (mhAggregateProfit c D Φ p) sr from
        Filter.Eventually.of_forall hi).hasDerivAt_eq_zero d2
      rw [e1, zero_add] at e2
      have := mul_pos (sub_pos.2 hcw) hDs
      linarith
  exact ⟨hlt, hmono hlt⟩

/-- `(u − a)e^{−u} ≤ e^{−(a+1)}` for all `u`, with equality at `u = a + 1`. -/
theorem mh_exp_bound (a u : ℝ) : (u - a) * Real.exp (-u) ≤ Real.exp (-(a + 1)) := by
  have h1 := Real.add_one_le_exp (u - a - 1)
  have h2 : Real.exp (u - a - 1) * Real.exp (-u) = Real.exp (-(a + 1)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : (u - a) * Real.exp (-u) ≤ Real.exp (u - a - 1) * Real.exp (-u) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [h2] at h4
  exact h4

/-- The demand `D(p, s) = e^{−(p − s)}` of the extreme case with exponential `D`. -/
noncomputable def mhExpDemand : ℝ → ℝ → ℝ := fun p s => expDemand (p - s)

/-- **Claim** (Tirole, §4.2.2, p. 178), instance: with `D(p, s) = e^{−(p−s)}`, `Φ(s) = s` and
`p_w > c`, at every retail price `p` the retailer's service level `p − p_w − 1` and the vertical
structure's `p − c − 1` satisfy the hypotheses of `claim_4_2_2_o_strict`, and the retailer
supplies strictly fewer services. -/
theorem claim_4_2_2_o_instance {c pw p : ℝ} (hcw : c < pw) :
    StrictMono (mhExpDemand p) ∧
    (∀ s, (p - pw - s) * mhExpDemand p s ≤ (p - pw - (p - pw - 1)) * mhExpDemand p (p - pw - 1)) ∧
    (∀ s, mhAggregateProfit c mhExpDemand id p s ≤
      mhAggregateProfit c mhExpDemand id p (p - c - 1)) ∧
    HasDerivAt (mhExpDemand p) (mhExpDemand p (p - pw - 1)) (p - pw - 1) ∧
    0 < mhExpDemand p (p - pw - 1) ∧ p - pw - 1 < p - c - 1 := by
  have hval : ∀ a, (p - a - (p - a - 1)) * mhExpDemand p (p - a - 1) = Real.exp (-(a + 1)) :=
    fun a => by
      simp only [mhExpDemand, expDemand]
      rw [show p - a - (p - a - 1) = (1 : ℝ) by ring, one_mul]
      congr 1; ring
  have hb : ∀ a s, (p - a - s) * mhExpDemand p s ≤ Real.exp (-(a + 1)) := fun a s => by
    simp only [mhExpDemand, expDemand]
    have := mh_exp_bound a (p - s)
    rwa [show p - s - a = p - a - s by ring] at this
  have hd : ∀ s, HasDerivAt (mhExpDemand p) (mhExpDemand p s) s := fun s => by
    have hin : HasDerivAt (fun x => -(p - x)) (-(-1)) s := ((hasDerivAt_id' s).const_sub p).neg
    have h := (Real.hasDerivAt_exp (-(p - s))).comp s hin
    rw [neg_neg, mul_one] at h
    exact h
  refine ⟨fun x y hxy => Real.exp_lt_exp.2 (by linarith), fun s => ?_, fun s => ?_, hd _,
    Real.exp_pos _, by linarith⟩
  · rw [hval]; exact hb pw s
  · simp only [mhAggregateProfit, id]
    have := hb c s
    have h2 := hval c
    rw [show p - c - (p - c - 1) = (1 : ℝ) by ring] at h2 ⊢
    linarith

/-- **Claim** (Tirole, §4.2.2, p. 178), the extreme case: services are perfect substitutes for
price discounts, `q = D(p − s)` and `Φ(s) = s`. A price increase of `δ` has the same effect on
demand as a service cut of `δ` (high prices correspond to low services); all profits depend on
`(p, s)` only through the effective price `p − s`, the retailer's profit being his price-only
profit at `p − s`; and `(p, s)` is integrated iff `p − s` maximises `(u − c)D(u)` over all
`u ∈ ℝ`. -/
theorem claim_4_2_2_o_extreme (c : ℝ) (D : ℝ → ℝ) (K : Contract) (p s δ : ℝ) :
    (fun p s => D (p - s)) (p + δ) s = (fun p s => D (p - s)) p (s - δ) ∧
    mhAggregateProfit c (fun p s => D (p - s)) id p s = aggregateProfit c D (p - s) ∧
    mhRetailerProfit (fun p s => D (p - s)) id K p s = retailerProfit D K (p - s) ∧
    (IsMHIntegrated c (fun p s => D (p - s)) id p s ↔
      0 < p ∧ ∀ u, aggregateProfit c D u ≤ aggregateProfit c D (p - s)) := by
  have hA : ∀ p s, mhAggregateProfit c (fun p s => D (p - s)) id p s =
      aggregateProfit c D (p - s) := fun p s => by
    simp only [mhAggregateProfit, aggregateProfit, id]
    ring
  refine ⟨by simp only; ring_nf, hA p s, by simp only [mhRetailerProfit, retailerProfit, id],
    ?_⟩
  unfold IsMHIntegrated
  simp only [hA]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun u => ?_⟩
    have := h (|u| + 1) (|u| + 1 - u) (by positivity)
    rwa [show |u| + 1 - (|u| + 1 - u) = u by ring] at this
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun p' s' _ => h _⟩

/-! ### Sufficient instruments with services (p. 178) -/

/-- **Claim** (Tirole, §4.2.2, p. 178). The franchise fee `p_w = c`, `A = Πᵐ` makes the retailer
the residual claimant: his choices under `(A, c)` are exactly the integrated `(p, s)`, he earns
zero with `A = Πᵐ`, the manufacturer earns `Πᵐ`, and franchise contracts are sufficient. -/
theorem claim_4_2_2_p {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) :
    (∀ A p s, IsMHRetailerChoice D Φ (Contract.franchise A c) p s ↔ IsMHIntegrated c D Φ p s) ∧
    mhRetailerProfit D Φ (Contract.franchise (mhAggregateProfit c D Φ pm sm) c) pm sm = 0 ∧
    mhManufacturerProfit c D (Contract.franchise (mhAggregateProfit c D Φ pm sm) c) pm sm =
      mhAggregateProfit c D Φ pm sm ∧
    IsMHSufficient c D Φ franchiseClass := by
  have hR : ∀ A p s, mhRetailerProfit D Φ (Contract.franchise A c) p s =
      mhAggregateProfit c D Φ p s - A := fun A p s => by
    simp only [mhRetailerProfit, mhAggregateProfit, Contract.franchise, Contract.nonlinear]
    ring
  have hM : ∀ A p s, mhManufacturerProfit c D (Contract.franchise A c) p s = A := fun A p s => by
    simp only [mhManufacturerProfit, Contract.franchise, Contract.nonlinear]
    ring
  have hC : ∀ A p s, IsMHRetailerChoice D Φ (Contract.franchise A c) p s ↔
      IsMHIntegrated c D Φ p s := fun A p s => by
    unfold IsMHRetailerChoice IsMHIntegrated
    simp only [hR, sub_le_sub_iff_right]
    exact ⟨fun ⟨h1, _, h⟩ => ⟨h1, fun x y hx => h x y hx (Set.mem_univ _)⟩,
      fun ⟨h1, h⟩ => ⟨h1, Set.mem_univ _, fun x y hx _ => h x y hx⟩⟩
  refine ⟨hC, by rw [hR, sub_self], hM _ _ _, ⟨_, ⟨mhAggregateProfit c D Φ pm sm, c, rfl⟩, pm,
    sm, (hC _ _ _).2 hm, by rw [hR, sub_self], fun p' s' hp' => ?_⟩⟩
  rw [hM]
  exact hm.2 p' s' hp'

/-- **Claim** (Tirole, §4.2.2, p. 178). RPM alone is no longer sufficient: the service externality
remains. Precise version: if every integrated `(p, s)` has positive profit and admits a cheaper
service level `s'` (`Φ(s') < Φ(s)`) with positive demand at `p`, then no linear price combined
with RPM gives the manufacturer the integrated profit with the retailer accepting. -/
theorem claim_4_2_2_q {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ}
    (hpos : ∀ p s, IsMHIntegrated c D Φ p s → 0 < mhAggregateProfit c D Φ p s)
    (hcut : ∀ p s, IsMHIntegrated c D Φ p s → ∃ s', Φ s' < Φ s ∧ 0 < D p s') :
    ¬ IsMHSufficient c D Φ rpmClass := by
  rintro ⟨K, ⟨pw, p0, rfl⟩, p, s, hch, hacc, hmax⟩
  have hR : ∀ s', mhRetailerProfit D Φ ((Contract.linear pw).rpm p0) p s' =
      (p - pw - Φ s') * D p s' := fun s' => by
    simp only [mhRetailerProfit, Contract.rpm, Contract.linear, Contract.nonlinear]
    ring
  have hsum := mh_retailer_add_manufacturer c D Φ ((Contract.linear pw).rpm p0) p s
  have hp0 : 0 < p := hch.1.1
  have hint : IsMHIntegrated c D Φ p s :=
    ⟨hp0, fun p' s' hp' => le_trans (hmax p' s' hp') (by linarith)⟩
  have hzero : mhRetailerProfit D Φ ((Contract.linear pw).rpm p0) p s = 0 := by
    have := hmax p s hp0
    linarith
  have hD : D p s ≠ 0 := by
    intro h
    have := hpos p s hint
    rw [mhAggregateProfit, h, mul_zero] at this
    exact lt_irrefl 0 this
  rw [hR] at hzero
  have hpw : p - pw - Φ s = 0 := (mul_eq_zero.1 hzero).resolve_right hD
  obtain ⟨s', hs', hDs'⟩ := hcut p s hint
  have h2 := hch.2.2 p s' hch.1 (Set.mem_univ _)
  rw [hR, hR, hpw, zero_mul] at h2
  nlinarith [mul_pos (show 0 < p - pw - Φ s' by linarith) hDs']

/-- With `D(p, s) = e^{−(p−s)}`, `Φ(s) = s`: every `(p, s)` with `p > 0`, `p − s = c + 1` is
integrated, with profit `e^{−(c+1)}`. -/
theorem mhExp_integrated {c p s : ℝ} (hp : 0 < p) (h : p - s = c + 1) :
    IsMHIntegrated c mhExpDemand id p s ∧
      mhAggregateProfit c mhExpDemand id p s = Real.exp (-(c + 1)) := by
  have hval : mhAggregateProfit c mhExpDemand id p s = Real.exp (-(c + 1)) := by
    simp only [mhAggregateProfit, mhExpDemand, expDemand, id]
    rw [h, show p - c - s = (1 : ℝ) by linarith, one_mul]
  refine ⟨⟨hp, fun p' s' _ => ?_⟩, hval⟩
  rw [hval]
  simp only [mhAggregateProfit, mhExpDemand, expDemand, id]
  have := mh_exp_bound c (p' - s')
  rwa [show p' - s' - c = p' - c - s' by ring] at this

/-- **Claim** (Tirole, §4.2.2, p. 178), instance: with `D(p, s) = e^{−(p−s)}` and `Φ(s) = s` the
hypotheses of `claim_4_2_2_q` hold for every `c`, so RPM alone is not sufficient, while the
franchise fee is (`claim_4_2_2_p`). -/
theorem claim_4_2_2_q_instance (c : ℝ) :
    (∀ p s, IsMHIntegrated c mhExpDemand id p s → 0 < mhAggregateProfit c mhExpDemand id p s) ∧
    (∀ p s, IsMHIntegrated c mhExpDemand id p s → ∃ s', id s' < id s ∧ 0 < mhExpDemand p s') ∧
    ¬ IsMHSufficient c mhExpDemand id rpmClass ∧
      IsMHSufficient c mhExpDemand id franchiseClass := by
  have hpos : ∀ p s, IsMHIntegrated c mhExpDemand id p s →
      0 < mhAggregateProfit c mhExpDemand id p s := fun p s hint => by
    have h := (mhExp_integrated (c := c) (p := |c| + 2) (s := |c| + 2 - (c + 1)) (by positivity)
      (by ring)).2
    have := hint.2 (|c| + 2) (|c| + 2 - (c + 1)) (by positivity)
    rw [h] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hcut : ∀ p s, IsMHIntegrated c mhExpDemand id p s →
      ∃ s', id s' < id s ∧ 0 < mhExpDemand p s' := fun p s _ =>
    ⟨s - 1, by simp only [id]; linarith, Real.exp_pos _⟩
  refine ⟨hpos, hcut, claim_4_2_2_q hpos hcut, (claim_4_2_2_p (mhExp_integrated
    (c := c) (p := |c| + 2) (s := |c| + 2 - (c + 1)) (by positivity) (by ring)).1).2.2.2⟩

/-! ### Exercise 4.3: quantity forcing (p. 178; Answer, p. 199) -/

/-- **Exercise 4.3** (Tirole, p. 178; Answer, p. 199). Quantity forcing is a sufficient
instrument: with the linear price `p_w = pᵐ − Φ(sᵐ)` and the minimum quantity `qᵐ = D(pᵐ, sᵐ)`,
`(pᵐ, sᵐ)` is a retailer's choice, the retailer earns zero, and at EVERY retailer choice
`(p, s)` the retailer earns zero, the manufacturer earns `Πᵐ` and `(p, s)` is integrated. The
integrated margin `pᵐ − c − Φ(sᵐ)` is assumed non-negative (it is when `Πᵐ ≥ 0` and
`D(pᵐ, sᵐ) > 0`). -/
theorem exercise_4_3 {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hmargin : c ≤ pm - Φ sm) :
    IsMHRetailerChoice D Φ ((Contract.linear (pm - Φ sm)).quantityForcing (D pm sm)) pm sm ∧
    mhRetailerProfit D Φ ((Contract.linear (pm - Φ sm)).quantityForcing (D pm sm)) pm sm = 0 ∧
    (∀ p s, IsMHRetailerChoice D Φ ((Contract.linear (pm - Φ sm)).quantityForcing (D pm sm)) p s →
      mhRetailerProfit D Φ ((Contract.linear (pm - Φ sm)).quantityForcing (D pm sm)) p s = 0 ∧
      mhManufacturerProfit c D ((Contract.linear (pm - Φ sm)).quantityForcing (D pm sm)) p s =
        mhAggregateProfit c D Φ pm sm ∧ IsMHIntegrated c D Φ p s) ∧
    IsMHSufficient c D Φ forcingClass := by
  set pw := pm - Φ sm with hpwdef
  set qm := D pm sm with hqmdef
  set K := (Contract.linear pw).quantityForcing qm with hKdef
  have hR : ∀ p s, mhRetailerProfit D Φ K p s = mhAggregateProfit c D Φ p s - (pw - c) * D p s :=
    fun p s => by
      simp only [hKdef, mhRetailerProfit, mhAggregateProfit, Contract.quantityForcing,
        Contract.linear, Contract.nonlinear]
      ring
  have hM : ∀ p s, mhManufacturerProfit c D K p s = (pw - c) * D p s := fun p s => by
    simp only [hKdef, mhManufacturerProfit, Contract.quantityForcing, Contract.linear,
      Contract.nonlinear]
    ring
  have hPm : mhAggregateProfit c D Φ pm sm = (pw - c) * qm := by
    simp only [mhAggregateProfit, hpwdef, hqmdef]
    ring
  have hfeas : ∀ p s, p ∈ K.prices → D p s ∈ K.quantities → 0 < p ∧ qm ≤ D p s :=
    fun p s hp hq => ⟨hp, hq.2⟩
  -- the retailer can never earn more than zero
  have hle : ∀ p s, 0 < p → qm ≤ D p s → mhRetailerProfit D Φ K p s ≤ 0 := fun p s hp hq => by
    rw [hR]
    have h1 := hm.2 p s hp
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ pw - c by linarith)
    linarith
  have hR0 : mhRetailerProfit D Φ K pm sm = 0 := by rw [hR, hPm]; ring
  have hch : IsMHRetailerChoice D Φ K pm sm :=
    ⟨hm.1, ⟨Set.mem_univ _, le_refl qm⟩, fun p s hp hq => by
      rw [hR0]
      obtain ⟨h1, h2⟩ := hfeas p s hp hq
      exact hle p s h1 h2⟩
  refine ⟨hch, hR0, fun p s hps => ?_, ⟨K, ⟨pw, qm, rfl⟩, pm, sm, hch, hR0.ge, fun p' s' hp' => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hfeas p s hps.1 hps.2.1
    have hz : mhRetailerProfit D Φ K p s = 0 :=
      le_antisymm (hle p s h1 h2) (by rw [← hR0]; exact hps.2.2 pm sm hch.1 hch.2.1)
    have hagg := hm.2 p s h1
    have hq := mul_le_mul_of_nonneg_left h2 (show 0 ≤ pw - c by linarith)
    rw [hR] at hz
    refine ⟨by rw [hR]; exact hz, ?_, ⟨h1, fun p' s' hp' => ?_⟩⟩
    · rw [hM]; linarith
    · have := hm.2 p' s' hp'
      linarith
  · rw [hM, ← hPm]
    exact hm.2 p' s' hp'

/-- **Exercise 4.3** (Answer, p. 199). Without the constraint the retailer would choose too low a
demand: if `(p_r, s_r)` maximises `[p − p_w − Φ(s)]D(p, s)` over `p > 0` with `p_w > c`, then
`D(p_r, s_r) ≤ qᵐ` (the analogue of the monotonicity of the monopoly price in marginal cost). -/
theorem exercise_4_3_unconstrained {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm pw pr sr : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hcw : c < pw) (hpr : 0 < pr)
    (hr : ∀ p s, 0 < p → (p - pw - Φ s) * D p s ≤ (pr - pw - Φ sr) * D pr sr) :
    D pr sr ≤ D pm sm := by
  refine mh_revealed {x : ℝ × ℝ | 0 < x.1} (fun x => (x.1 - Φ x.2) * D x.1 x.2)
    (fun x => D x.1 x.2) hcw (x₁ := (pm, sm)) (x₂ := (pr, sr)) hm.1 hpr
    (fun x hx => ?_) (fun x hx => ?_)
  · have := hm.2 x.1 x.2 hx
    simp only [mhAggregateProfit] at this
    linarith
  · have := hr x.1 x.2 hx
    linarith

/-- **Exercise 4.3**, instance: with `D(p, s) = e^{−(p−s)}`, `Φ(s) = s`, `c = 0`, the point
`(pᵐ, sᵐ) = (1, 0)` is integrated with margin `1 ≥ 0`, so quantity forcing with `p_w = 1`,
`q ≥ e^{−1}` is sufficient. -/
theorem exercise_4_3_instance :
    IsMHIntegrated 0 mhExpDemand id 1 0 ∧ (0 : ℝ) ≤ 1 - id 0 ∧
    IsMHSufficient 0 mhExpDemand id forcingClass := by
  have h := (mhExp_integrated (c := 0) (p := 1) (s := 0) one_pos (by ring)).1
  exact ⟨h, by simp only [id]; norm_num, (exercise_4_3 h (by simp only [id]; norm_num)).2.2.2⟩

/-! ### Exercise 4.4: bilateral moral hazard and a marginal source (pp. 178-179; p. 199-200) -/

/-- The vertically integrated profit with manufacturer services `S`:
`[p − c − Φ(s)]D(p, s, S) − φ(S)` (Tirole, Exercise 4.4, p. 178). -/
def e44Integrated (c : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (Φ φ : ℝ → ℝ) (p s S : ℝ) : ℝ :=
  (p - c - Φ s) * D p s S - φ S

/-- `(pᵐ, sᵐ, Sᵐ)` maximises the integrated profit over `p > 0`, `s, S ∈ ℝ`. -/
def IsE44Integrated (c : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (Φ φ : ℝ → ℝ) (p s S : ℝ) : Prop :=
  0 < p ∧ ∀ p' s' S', 0 < p' → e44Integrated c D Φ φ p' s' S' ≤ e44Integrated c D Φ φ p s S

/-- The retailer's profit when he pays the third party `T₂(q) = A + cq` (Tirole, Exercise 4.4 (i),
p. 179). -/
def e44Retailer (c A : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s S : ℝ) : ℝ :=
  (p - Φ s) * D p s S - (A + c * D p s S)

/-- The manufacturer's profit when the third party pays him `T₁(q) = p_w q`. -/
def e44Manufacturer (pw c : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (p s S : ℝ) : ℝ :=
  pw * D p s S - c * D p s S - φ S

/-- The third party's (marginal source's) profit `T₂(q) − T₁(q)`. -/
def e44Source (A c pw : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (p s S : ℝ) : ℝ :=
  (A + c * D p s S) - pw * D p s S

/-- The decentralised structure: the retailer chooses `(p, s)` and the manufacturer `S`
simultaneously (Nash), under the three-way contract `(T₁, T₂)` (Tirole, p. 179). -/
def IsE44Eqm (c A pw : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (Φ φ : ℝ → ℝ) (p s S : ℝ) : Prop :=
  0 < p ∧ (∀ p' s', 0 < p' → e44Retailer c A D Φ p' s' S ≤ e44Retailer c A D Φ p s S) ∧
    ∀ S', e44Manufacturer pw c D φ p s S' ≤ e44Manufacturer pw c D φ p s S

/-- **Exercise 4.4 (i)** (Tirole, p. 179; Answer, pp. 199-200). With `T₁(q) = p_w q`,
`p_w = pᵐ − Φ(sᵐ)`, and `T₂(q) = A + cq`, both the retailer (buying at marginal cost) and the
manufacturer (marginal revenue `pᵐ − Φ(sᵐ)`) are residual claimants: `(pᵐ, sᵐ, Sᵐ)` is an
equilibrium for every `A`, the three profits always add up to the integrated profit, and with
`A = [pᵐ − c − Φ(sᵐ)]D(pᵐ, sᵐ, Sᵐ)` the third party and the retailer make zero profit and the
manufacturer earns the integrated profit; this `A` is the only fee giving the third party zero
profit. -/
theorem exercise_4_4_i {c : ℝ} {D : ℝ → ℝ → ℝ → ℝ} {Φ φ : ℝ → ℝ} {pm sm Sm : ℝ}
    (hm : IsE44Integrated c D Φ φ pm sm Sm) :
    (∀ A, IsE44Eqm c A (pm - Φ sm) D Φ φ pm sm Sm) ∧
    (∀ A pw p s S, e44Retailer c A D Φ p s S + e44Manufacturer pw c D φ p s S +
      e44Source A c pw D p s S = e44Integrated c D Φ φ p s S) ∧
    e44Source ((pm - c - Φ sm) * D pm sm Sm) c (pm - Φ sm) D pm sm Sm = 0 ∧
    e44Retailer c ((pm - c - Φ sm) * D pm sm Sm) D Φ pm sm Sm = 0 ∧
    e44Manufacturer (pm - Φ sm) c D φ pm sm Sm = e44Integrated c D Φ φ pm sm Sm ∧
    (∀ A, e44Source A c (pm - Φ sm) D pm sm Sm = 0 ↔ A = (pm - c - Φ sm) * D pm sm Sm) := by
  refine ⟨fun A => ⟨hm.1, fun p' s' hp' => ?_, fun S' => ?_⟩, fun A pw p s S => ?_, ?_, ?_, ?_,
    fun A => ?_⟩
  · have := hm.2 p' s' Sm hp'
    simp only [e44Integrated] at this
    simp only [e44Retailer]
    linarith
  · have := hm.2 pm sm S' hm.1
    simp only [e44Integrated] at this
    simp only [e44Manufacturer]
    linarith
  · simp only [e44Retailer, e44Manufacturer, e44Source, e44Integrated]; ring
  · simp only [e44Source]; ring
  · simp only [e44Retailer]; ring
  · simp only [e44Manufacturer, e44Integrated]; ring
  · simp only [e44Source]
    constructor <;> intro h <;> linarith

/-- The joint profit of a manufacturer-retailer coalition under the three-way contract. -/
def e44Coalition (c A pw : ℝ) (D : ℝ → ℝ → ℝ → ℝ) (Φ φ : ℝ → ℝ) (p s S : ℝ) : ℝ :=
  e44Retailer c A D Φ p s S + e44Manufacturer pw c D φ p s S

/-- **Exercise 4.4 (ii)** (Tirole, p. 179; Answer, p. 200). The third party is a *marginal
source*: a unit increase in output gives him `c + Φ(sᵐ) − pᵐ`, negative when the integrated
margin is positive. A colluding manufacturer and retailer have the joint margin
`[p − c − Φ(s)] + [pᵐ − c − Φ(sᵐ)]`, which exceeds `p − c − Φ(s)`; consequently any joint
deviation `(p, s, S)` that strictly raises their joint profit above that at `(pᵐ, sᵐ, Sᵐ)` has
output strictly above `qᵐ` and gives the source a strictly negative profit (with the fee `A` of
part (i)). -/
theorem exercise_4_4_ii {c : ℝ} {D : ℝ → ℝ → ℝ → ℝ} {Φ φ : ℝ → ℝ} {pm sm Sm : ℝ}
    (hm : IsE44Integrated c D Φ φ pm sm Sm) (hmargin : 0 < pm - c - Φ sm) :
    (∀ A q, (A + c * (q + 1) - (pm - Φ sm) * (q + 1)) - (A + c * q - (pm - Φ sm) * q) =
      c + Φ sm - pm) ∧ c + Φ sm - pm < 0 ∧
    (∀ A p s S, e44Coalition c A (pm - Φ sm) D Φ φ p s S =
      ((p - c - Φ s) + (pm - c - Φ sm)) * D p s S - φ S - A) ∧
    ∀ p s S, 0 < p →
      e44Coalition c ((pm - c - Φ sm) * D pm sm Sm) (pm - Φ sm) D Φ φ pm sm Sm <
        e44Coalition c ((pm - c - Φ sm) * D pm sm Sm) (pm - Φ sm) D Φ φ p s S →
      D pm sm Sm < D p s S ∧
        e44Source ((pm - c - Φ sm) * D pm sm Sm) c (pm - Φ sm) D p s S < 0 := by
  have hJ : ∀ A p s S, e44Coalition c A (pm - Φ sm) D Φ φ p s S =
      ((p - c - Φ s) + (pm - c - Φ sm)) * D p s S - φ S - A := fun A p s S => by
    simp only [e44Coalition, e44Retailer, e44Manufacturer]
    ring
  refine ⟨fun A q => by ring, by linarith, hJ, fun p s S hp hlt => ?_⟩
  rw [hJ, hJ] at hlt
  have hint := hm.2 p s S hp
  simp only [e44Integrated] at hint
  have hD : D pm sm Sm < D p s S := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon hmargin.le]
  refine ⟨hD, ?_⟩
  simp only [e44Source]
  nlinarith [mul_lt_mul_of_pos_left hD hmargin]

/-- **Exercise 4.4 (ii)** (Tirole, p. 179: "Is the three-way contract immune to a
manufacturer-retailer coalition?"). No: if `D(·, sᵐ, Sᵐ)` is differentiable at `pᵐ` with
`∂D/∂p ≠ 0` and the integrated margin is positive, the coalition has a price `p > 0` that
strictly raises its joint profit, and there output exceeds `qᵐ` and the source loses money. -/
theorem exercise_4_4_ii_deviation {c : ℝ} {D : ℝ → ℝ → ℝ → ℝ} {Φ φ : ℝ → ℝ} {pm sm Sm Dp : ℝ}
    (hm : IsE44Integrated c D Φ φ pm sm Sm) (hmargin : 0 < pm - c - Φ sm)
    (hd : HasDerivAt (fun p => D p sm Sm) Dp pm) (hDp : Dp ≠ 0) :
    ∃ p, 0 < p ∧
      e44Coalition c ((pm - c - Φ sm) * D pm sm Sm) (pm - Φ sm) D Φ φ pm sm Sm <
        e44Coalition c ((pm - c - Φ sm) * D pm sm Sm) (pm - Φ sm) D Φ φ p sm Sm ∧
      D pm sm Sm < D p sm Sm ∧
      e44Source ((pm - c - Φ sm) * D pm sm Sm) c (pm - Φ sm) D p sm Sm < 0 := by
  set A := (pm - c - Φ sm) * D pm sm Sm with hAdef
  -- the integrated profit in `p` has zero derivative at `pᵐ`
  have hlin : HasDerivAt (fun p => p - c - Φ sm) 1 pm :=
    ((hasDerivAt_id' pm).sub_const c).sub_const (Φ sm)
  have hI : HasDerivAt (fun p => e44Integrated c D Φ φ p sm Sm)
      (1 * D pm sm Sm + (pm - c - Φ sm) * Dp) pm := (hlin.mul hd).sub_const (φ Sm)
  have hI0 := (show IsLocalMax (fun p => e44Integrated c D Φ φ p sm Sm) pm by
    filter_upwards [Ioi_mem_nhds hm.1] with x hx using hm.2 x sm Sm hx).hasDerivAt_eq_zero hI
  have hJd : HasDerivAt (fun p => e44Coalition c A (pm - Φ sm) D Φ φ p sm Sm)
      ((1 * D pm sm Sm + (pm - c - Φ sm) * Dp) + (pm - c - Φ sm) * Dp) pm := by
    have h := hI.add (hd.const_mul (pm - c - Φ sm))
    have e : (fun p => e44Coalition c A (pm - Φ sm) D Φ φ p sm Sm) =
        fun p => e44Integrated c D Φ φ p sm Sm + (pm - c - Φ sm) * D p sm Sm - A := by
      funext p
      simp only [e44Coalition, e44Retailer, e44Manufacturer, e44Integrated]
      ring
    rw [e]
    exact h.sub_const A
  have hne : ¬ ∀ p, 0 < p → e44Coalition c A (pm - Φ sm) D Φ φ p sm Sm ≤
      e44Coalition c A (pm - Φ sm) D Φ φ pm sm Sm := by
    intro hall
    have h0 := (show IsLocalMax (fun p => e44Coalition c A (pm - Φ sm) D Φ φ p sm Sm) pm by
      filter_upwards [Ioi_mem_nhds hm.1] with x hx using hall x hx).hasDerivAt_eq_zero hJd
    rw [hI0, zero_add] at h0
    exact hDp ((mul_eq_zero.1 h0).resolve_left hmargin.ne')
  push Not at hne
  obtain ⟨p, hp, hlt⟩ := hne
  obtain ⟨hD, hsrc⟩ := (exercise_4_4_ii hm hmargin).2.2.2 p sm Sm hp hlt
  exact ⟨p, hp, hlt, hD, hsrc⟩

/-- **Exercise 4.4**, instance: `D(p, s, S) = e^{s + S − p}` (decreasing in `p`, increasing in `s`
and `S`), `Φ(s) = s`, `φ(S) = e^{2S}/2` (increasing), `c = 0`. Then `(pᵐ, sᵐ, Sᵐ) = (1, 0, −1)`
is integrated with positive margin `1` and `∂D/∂p = −e^{−2} ≠ 0`, so the hypotheses of
`exercise_4_4_i`, `exercise_4_4_ii` and `exercise_4_4_ii_deviation` hold. -/
theorem exercise_4_4_instance :
    StrictMono (fun S : ℝ => Real.exp S ^ 2 / 2) ∧
    (∀ p s, StrictMono (fun S => Real.exp (s + S - p))) ∧
    IsE44Integrated 0 (fun p s S => Real.exp (s + S - p)) id (fun S => Real.exp S ^ 2 / 2)
      1 0 (-1) ∧
    (0 : ℝ) < 1 - 0 - id 0 ∧
    HasDerivAt (fun p => Real.exp (0 + -1 - p)) (-Real.exp (0 + -1 - 1)) 1 ∧
    -Real.exp (0 + -1 - 1) ≠ 0 := by
  have hφ : StrictMono (fun S : ℝ => Real.exp S ^ 2 / 2) := fun x y hxy => by
    have h1 := Real.exp_pos x
    have h2 := Real.exp_lt_exp.2 hxy
    dsimp only
    nlinarith
  have hint : IsE44Integrated 0 (fun p s S => Real.exp (s + S - p)) id
      (fun S => Real.exp S ^ 2 / 2) 1 0 (-1) := by
    refine ⟨one_pos, fun p s S _ => ?_⟩
    simp only [e44Integrated, id]
    have hy0 : 0 < Real.exp S := Real.exp_pos S
    have hb := mh_exp_bound 0 (p - s)
    have hsplit : Real.exp (s + S - p) = Real.exp (-(p - s)) * Real.exp S := by
      rw [← Real.exp_add]; ring_nf
    have hM : Real.exp (-(0 + 1)) = Real.exp (-1) := by norm_num
    have hval : (1 - 0 - 0) * Real.exp (0 + -1 - 1) - Real.exp (-1) ^ 2 / 2 =
        Real.exp (-1) ^ 2 / 2 := by
      rw [show (0 : ℝ) + -1 - 1 = -1 + -1 by ring, Real.exp_add]
      ring
    rw [hval, hsplit]
    rw [hM, sub_zero] at hb
    have h1 : (p - 0 - s) * (Real.exp (-(p - s)) * Real.exp S) ≤ Real.exp (-1) * Real.exp S := by
      rw [show (p - 0 - s) * (Real.exp (-(p - s)) * Real.exp S) =
        (p - s) * Real.exp (-(p - s)) * Real.exp S by ring]
      exact mul_le_mul_of_nonneg_right hb hy0.le
    nlinarith [sq_nonneg (Real.exp S - Real.exp (-1))]
  have hd : HasDerivAt (fun p => Real.exp (0 + -1 - p)) (-Real.exp (0 + -1 - 1)) 1 := by
    have hin : HasDerivAt (fun p : ℝ => 0 + -1 - p) (-1) 1 :=
      (hasDerivAt_id' (1 : ℝ)).const_sub _
    have h := (Real.hasDerivAt_exp (0 + -1 - 1)).comp 1 hin
    rw [mul_neg_one] at h
    exact h
  exact ⟨hφ, fun p s x y hxy => Real.exp_lt_exp.2 (by linarith), hint,
    by simp only [id]; norm_num, hd, neg_ne_zero.2 (Real.exp_pos _).ne'⟩

/-! ### Welfare in Example 2 (p. 177) -/

/-- Consumer surplus with services, `S(p, s) = ∫_p^∞ D(u, s) du` (Tirole, §4.2.2, p. 177, the
measure of §4.3, p. 182). -/
noncomputable def mhSurplus (D : ℝ → ℝ → ℝ) (p s : ℝ) : ℝ := ∫ u in Set.Ioi p, D u s

/-- Welfare with services: consumer surplus plus the vertical structure's profit,
`S(p, s) + [p − c − Φ(s)]D(p, s)`. -/
noncomputable def mhWelfare (c : ℝ) (D : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : ℝ :=
  mhSurplus D p s + mhAggregateProfit c D Φ p s

/-- **Claim** (Tirole, §4.2.2, p. 177: "The same conclusion holds for ... examples 2"), the part
valid for every demand: if `p_w > c`, the vertical structure makes (weakly) more money at the
integrated `(pᵐ, sᵐ)` than at the retailer's choice `(p, s)` under the linear price `p_w`, and
(revealed preference) demand is (weakly) higher at `(pᵐ, sᵐ)`. -/
theorem claim_4_2_2_n_example2_profit {c pw : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm p s : ℝ}
    (hcw : c < pw) (hm : IsMHIntegrated c D Φ pm sm)
    (hr : IsMHRetailerChoice D Φ (Contract.linear pw) p s) :
    mhAggregateProfit c D Φ p s ≤ mhAggregateProfit c D Φ pm sm ∧ D p s ≤ D pm sm := by
  have hp : 0 < p := hr.1
  have h1 := hm.2 p s hp
  have h2 := hr.2.2 pm sm hm.1 (Set.mem_univ _)
  rw [(mh_linear_profits c D Φ pw pm sm).2, (mh_linear_profits c D Φ pw p s).2] at h2
  refine ⟨h1, ?_⟩
  simp only [mhAggregateProfit] at h1
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (sub_pos.2 hcw) (sub_pos.2 hlt)]

/-- Consumer surplus for the vertical-shift demand `D(p, s) = d(p − g(s))` (services shift the
willingness to pay of every consumer by `g(s)`): `S(p, s) = ∫_{p − g(s)}^∞ d`. -/
theorem mh_surplus_shift (d g : ℝ → ℝ) (p s : ℝ) :
    mhSurplus (fun p s => d (p - g s)) p s = consumerSurplusAt d (p - g s) := by
  change ∫ u in Set.Ioi p, d (u - g s) = ∫ u in Set.Ioi (p - g s), d u
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have e : (Set.Ioi p).indicator (fun u => d (u - g s)) =
      fun u => (Set.Ioi (p - g s)).indicator d (u - g s) := by
    funext u
    simp only [Set.indicator, Set.mem_Ioi, sub_lt_sub_iff_right]
  rw [e, MeasureTheory.integral_sub_right_eq_self (fun u => (Set.Ioi (p - g s)).indicator d u)]

/-- **Claim** (Tirole, §4.2.2, p. 177: "The same conclusion holds for ... examples 2"), for the
vertical-shift demand `D(p, s) = d(p − g(s))` with `d` non-negative, strictly decreasing and
integrable on every `(a, ∞)`, consumer surplus `S = ∫_p^∞ D(u, s) du`. If `p_w > c`, then
compared with the retailer's choice `(p, s)` under the linear price `p_w`, the integrated
`(pᵐ, sᵐ)` has a (weakly) higher profit, a (weakly) lower effective price `p − g(s)`, and
(weakly) higher consumer surplus and welfare. -/
theorem claim_4_2_2_n_example2 {c pw : ℝ} {d g Φ : ℝ → ℝ} {pm sm p s : ℝ} (hcw : c < pw)
    (hd : StrictAnti d) (hd0 : ∀ x, 0 ≤ d x)
    (hint : ∀ a, MeasureTheory.IntegrableOn d (Set.Ioi a))
    (hm : IsMHIntegrated c (fun p s => d (p - g s)) Φ pm sm)
    (hr : IsMHRetailerChoice (fun p s => d (p - g s)) Φ (Contract.linear pw) p s) :
    mhAggregateProfit c (fun p s => d (p - g s)) Φ p s ≤
      mhAggregateProfit c (fun p s => d (p - g s)) Φ pm sm ∧
    pm - g sm ≤ p - g s ∧
    mhSurplus (fun p s => d (p - g s)) p s ≤ mhSurplus (fun p s => d (p - g s)) pm sm ∧
    mhWelfare c (fun p s => d (p - g s)) Φ p s ≤ mhWelfare c (fun p s => d (p - g s)) Φ pm sm := by
  obtain ⟨h1, h2⟩ := claim_4_2_2_n_example2_profit hcw hm hr
  have hx : pm - g sm ≤ p - g s := (StrictAnti.le_iff_ge hd).1 h2
  have hCS : mhSurplus (fun p s => d (p - g s)) p s ≤ mhSurplus (fun p s => d (p - g s)) pm sm := by
    rw [mh_surplus_shift, mh_surplus_shift]
    unfold consumerSurplusAt
    refine MeasureTheory.setIntegral_mono_set (hint _) ?_ (Set.Ioi_subset_Ioi hx).eventuallyLE
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x _ => hd0 x)
  refine ⟨h1, hx, hCS, ?_⟩
  unfold mhWelfare
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 177), Example 2 for a general demand (services may rotate
demand): if `D(u, ·)` is nondecreasing, `D ≥ 0` and integrable in `u` on every `(a, ∞)`, and
the integrated outcome has a (weakly) lower price and (weakly) more services than the
retailer's choice `(p, s)` under a linear price `p_w > c`, then consumer surplus and welfare are
(weakly) higher at the integrated outcome. -/
theorem claim_4_2_2_n_example2_mono {c pw : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm p s : ℝ}
    (hcw : c < pw) (hDs : ∀ u, Monotone (D u)) (hD0 : ∀ u v, 0 ≤ D u v)
    (hint : ∀ a v, MeasureTheory.IntegrableOn (fun u => D u v) (Set.Ioi a))
    (hm : IsMHIntegrated c D Φ pm sm) (hr : IsMHRetailerChoice D Φ (Contract.linear pw) p s)
    (hp : pm ≤ p) (hs : s ≤ sm) :
    mhSurplus D p s ≤ mhSurplus D pm sm ∧ mhWelfare c D Φ p s ≤ mhWelfare c D Φ pm sm := by
  have h1 := (claim_4_2_2_n_example2_profit hcw hm hr).1
  have hA : mhSurplus D p s ≤ ∫ u in Set.Ioi p, D u sm :=
    MeasureTheory.setIntegral_mono_on (hint p s) (hint p sm) measurableSet_Ioi
      fun u _ => hDs u hs
  have hB : ∫ u in Set.Ioi p, D u sm ≤ mhSurplus D pm sm := by
    refine MeasureTheory.setIntegral_mono_set (hint pm sm) ?_
      (Set.Ioi_subset_Ioi hp).eventuallyLE
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x _ => hD0 x sm)
  refine ⟨hA.trans hB, ?_⟩
  unfold mhWelfare
  linarith

/-- `(p − a − s²/2)e^{−(p−s)} ≤ e^{−(a + 1/2)}`, with equality at `s = 1`, `p = a + 3/2`. -/
theorem mh_exp_sq_bound (a p s : ℝ) :
    (p - a - s ^ 2 / 2) * mhExpDemand p s ≤ Real.exp (-(a + 1 / 2)) := by
  simp only [mhExpDemand, expDemand]
  have h1 := mh_exp_bound (a - 1 / 2) (p - s)
  rw [show -(a - 1 / 2 + 1) = -(a + 1 / 2) by ring] at h1
  have h2 : (p - a - s ^ 2 / 2) * Real.exp (-(p - s)) ≤
      (p - s - (a - 1 / 2)) * Real.exp (-(p - s)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s - 1)]) (Real.exp_pos _).le
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 177), Example 2 instance: `D(p, s) = e^{−(p−s)}` (vertical
shift, `d = e^{−x}`, `g(s) = s`), `Φ(s) = s²/2`, `c = 0`, `p_w = 1`. The integrated outcome is
`(3/2, 1)`, the retailer's choice under `p_w = 1` is `(5/2, 1)`; consumer surplus is
`e^{−3/2}` versus `e^{−1/2}` and welfare `3e^{−3/2} < 2e^{−1/2}`. The hypotheses of
`claim_4_2_2_n_example2` and `claim_4_2_2_n_example2_mono` hold. -/
theorem claim_4_2_2_n_example2_instance :
    StrictAnti expDemand ∧ (∀ u, Monotone (mhExpDemand u)) ∧
    IsMHIntegrated 0 mhExpDemand (fun s => s ^ 2 / 2) (3 / 2) 1 ∧
    IsMHRetailerChoice mhExpDemand (fun s => s ^ 2 / 2) (Contract.linear 1) (5 / 2) 1 ∧
    mhSurplus mhExpDemand (5 / 2) 1 = Real.exp (-(3 / 2)) ∧
    mhSurplus mhExpDemand (3 / 2) 1 = Real.exp (-(1 / 2)) ∧
    mhWelfare 0 mhExpDemand (fun s => s ^ 2 / 2) (5 / 2) 1 <
      mhWelfare 0 mhExpDemand (fun s => s ^ 2 / 2) (3 / 2) 1 := by
  have hS : ∀ p s, mhSurplus mhExpDemand p s = Real.exp (-(p - s)) := fun p s => by
    rw [show mhExpDemand = fun p s => expDemand (p - (fun s => s) s) from rfl, mh_surplus_shift]
    exact integral_exp_neg_Ioi _
  have hA : ∀ p s, mhAggregateProfit 0 mhExpDemand (fun s => s ^ 2 / 2) p s =
      (p - 0 - s ^ 2 / 2) * mhExpDemand p s := fun _ _ => rfl
  have hv1 : (3 / 2 - 0 - (1 : ℝ) ^ 2 / 2) * mhExpDemand (3 / 2) 1 =
      Real.exp (-(0 + 1 / 2)) := by
    simp only [mhExpDemand, expDemand]
    norm_num
  have hv2 : (5 / 2 - 1 - (1 : ℝ) ^ 2 / 2) * mhExpDemand (5 / 2) 1 =
      Real.exp (-(1 + 1 / 2)) := by
    simp only [mhExpDemand, expDemand]
    norm_num
  refine ⟨fun x y hxy => Real.exp_lt_exp.2 (by linarith),
    fun u x y hxy => Real.exp_le_exp.2 (by linarith), ⟨by norm_num, fun p' s' _ => ?_⟩,
    ⟨by norm_num [Contract.linear, Contract.nonlinear], Set.mem_univ _, fun p' s' _ _ => ?_⟩,
    by rw [hS]; norm_num, by rw [hS]; norm_num, ?_⟩
  · rw [hA, hA, hv1]
    exact mh_exp_sq_bound 0 p' s'
  · rw [(mh_linear_profits 0 mhExpDemand _ 1 p' s').2,
      (mh_linear_profits 0 mhExpDemand _ 1 (5 / 2) 1).2, hv2]
    exact mh_exp_sq_bound 1 p' s'
  · simp only [mhWelfare]
    rw [hS, hS, hA, hA]
    have e1 : (5 / 2 - 0 - (1 : ℝ) ^ 2 / 2) * mhExpDemand (5 / 2) 1 =
        2 * Real.exp (-(3 / 2)) := by
      simp only [mhExpDemand, expDemand]
      norm_num
    have e2 : (3 / 2 - 0 - (1 : ℝ) ^ 2 / 2) * mhExpDemand (3 / 2) 1 = Real.exp (-(1 / 2)) := by
      simp only [mhExpDemand, expDemand]
      norm_num
    have e3 : Real.exp (-(3 / 2)) * Real.exp 1 = Real.exp (-(1 / 2)) := by
      rw [← Real.exp_add]
      norm_num
    have he : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hx := Real.exp_pos (-(3 / 2))
    rw [e1, e2, show (5 : ℝ) / 2 - 1 = 3 / 2 by norm_num, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left he hx.le]

end TIO.VerticalControl
