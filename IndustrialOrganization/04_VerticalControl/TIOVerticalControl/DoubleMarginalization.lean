/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The basic vertical framework and double marginalization

Tirole, Chapter 4 introduction and §4.1-§4.2.2 Example 1, pp. 169-175, and the Answer to
Exercise 4.1, p. 198.

**Framework (§4.1.1, §4.2.1).** A manufacturer produces at constant unit cost `c` and sells to a
single retailer, who transforms one unit of the intermediate good into one unit of the final good
at no cost and faces the demand `q = D(p)`. A `Contract` is a payment `T(q)` together with the
retail prices and the quantities it allows; `Contract.linear`, `Contract.franchise`,
`Contract.priceCeiling`, `Contract.priceFloor`, `Contract.rpm`, `Contract.quantityForcing`,
`Contract.rationing` and `Contract.quantityFixing` are Tirole's contract forms. The retailer
buys exactly `D(p)` (he cannot throw the good away) and picks a price (`IsRetailerChoice`); the
aggregate profit is `(p − c)D(p)` (`aggregateProfit`), and the vertically integrated price is
Tirole Ch 1's monopoly price at marginal cost `c` (`IsIntegratedPrice`, via
`TIO.Monopoly.IsMonopolyPrice`).

**Results.**
* `claim_4_1_1_a`, `claim_4_1_1_b`: RPM is a price ceiling plus a price floor; quantity forcing,
  rationing and fixing are equivalent to a price ceiling, a price floor and RPM.
* `claim_4_1_1_c`: in a deterministic environment with a concave retailer objective, a
  two-part tariff loses nothing relative to any differentiable nonlinear tariff.
* `footnote_4_7`: a royalty `r` is a wholesale price `p_w + r`.
* `footnote_4_10`, `footnote_4_10_independent`: with fees, the manufacturer's optimal contract
  is a constrained efficient one, independently of the division of surplus.
* `claim_4_2_2_a`: double marginalization `pᵐ(p_w) > pᵐ(c)` for `p_w > c`; the externality
  `(p_w − c)D'(p)` (`claim_4_2_2_a_externality`).
* `claim_4_2_2_b` - `claim_4_2_2_f`: the linear example `D(p) = 1 − p`.
* `claim_4_2_2_g`: in general, `Πⁱ > Πⁿⁱ` and `pⁱ < pⁿⁱ` (`claim_4_2_2_g_le`: `Πⁱ ≥ Πⁿⁱ`).
* `claim_4_2_2_h`, `claim_4_2_2_h_upstream`: Figure 4.5.
* `exercise_4_1` and its corollaries: `(p − p_w)/(p_w − c) = dp*/dp_w = 1/(2 − DD''/D'²)`,
  equal to, above or below `1/2` as `D''(p) = 0`, `> 0`, `< 0` (correction: "convex" must be
  read as `D''(p) > 0`; `exercise_4_1_convex_counterexample`).

**Departures.** Prices are positive, as in Tirole Ch 1's `IsMonopolyPrice`; the linear example
needs `c > −1` (so that all its prices are positive). Strict comparisons use differentiability
of `D` at the retail price and positive demand there.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### The basic framework (§4.1.1) -/

/-- A contract between the manufacturer and the retailer (Tirole, §4.1.1, p. 171): the payment
`T(q)` from the retailer to the manufacturer for the quantity `q` bought, the set of retail prices
the retailer may charge and the set of quantities he may buy. Vertical restraints shrink these
sets. -/
structure Contract where
  /-- The payment `T(q)` for the quantity `q`. -/
  T : ℝ → ℝ
  /-- The retail prices the contract allows. -/
  prices : Set ℝ
  /-- The quantities the contract allows. -/
  quantities : Set ℝ

namespace Contract

/-- A general (nonlinear) payment `T(q)` with no restraint on prices (positive, as in Tirole
Ch 1) or quantities (Tirole, §4.1.1, p. 171). -/
def nonlinear (T : ℝ → ℝ) : Contract := ⟨T, Set.Ioi 0, Set.univ⟩

/-- The linear price `T(q) = p_w q` (Tirole, §4.1.1, p. 171). -/
def linear (pw : ℝ) : Contract := nonlinear fun q => pw * q

/-- The franchise fee `A` plus wholesale price `p_w`: `T(q) = A + p_w q`, a two-part tariff
(Tirole, §4.1.1, p. 171). -/
def franchise (A pw : ℝ) : Contract := nonlinear fun q => A + pw * q

/-- A wholesale price `p_w` and a royalty `r` per unit sold downstream; with the one-to-one
technology units sold equal units bought (Tirole, §4.1.3, fn 7, p. 172). -/
def royalty (pw r : ℝ) : Contract := nonlinear fun q => pw * q + r * q

/-- The contract `K` with a lump-sum fee `A` added to the payment. -/
def addFee (K : Contract) (A : ℝ) : Contract := ⟨fun q => A + K.T q, K.prices, K.quantities⟩

/-- A price ceiling `p ≤ p̄` added to `K` (Tirole, §4.1.1, p. 171). -/
def priceCeiling (K : Contract) (pbar : ℝ) : Contract :=
  ⟨K.T, K.prices ∩ Set.Iic pbar, K.quantities⟩

/-- A price floor `p ≥ p̲` added to `K` (Tirole, §4.1.1, p. 171). -/
def priceFloor (K : Contract) (plow : ℝ) : Contract :=
  ⟨K.T, K.prices ∩ Set.Ici plow, K.quantities⟩

/-- Resale-price maintenance `p = p₀` added to `K` (Tirole, §4.1.1, p. 171). -/
def rpm (K : Contract) (p0 : ℝ) : Contract := ⟨K.T, K.prices ∩ {p0}, K.quantities⟩

/-- Quantity forcing `q ≥ q̲` added to `K` (Tirole, §4.1.1, p. 171). -/
def quantityForcing (K : Contract) (qlow : ℝ) : Contract :=
  ⟨K.T, K.prices, K.quantities ∩ Set.Ici qlow⟩

/-- Quantity rationing `q ≤ q̄` added to `K` (Tirole, §4.1.1, p. 171). -/
def rationing (K : Contract) (qbar : ℝ) : Contract :=
  ⟨K.T, K.prices, K.quantities ∩ Set.Iic qbar⟩

/-- Quantity fixing `q = q₀` added to `K` (Tirole, §4.1.1, p. 171). -/
def quantityFixing (K : Contract) (q0 : ℝ) : Contract := ⟨K.T, K.prices, K.quantities ∩ {q0}⟩

end Contract

/-- The retailer's profit at retail price `p` under contract `K`: he sells `D(p)` and pays
`T(D(p))` (Tirole, §4.1.1, p. 171; no retailing cost). -/
def retailerProfit (D : ℝ → ℝ) (K : Contract) (p : ℝ) : ℝ := p * D p - K.T (D p)

/-- The manufacturer's profit at retail price `p` under contract `K`: `T(D(p)) − cD(p)`
(Tirole, §4.1.1, p. 170). -/
def manufacturerProfit (c : ℝ) (D : ℝ → ℝ) (K : Contract) (p : ℝ) : ℝ := K.T (D p) - c * D p

/-- The aggregate profit (manufacturer's plus retailer's) at retail price `p`: `(p − c)D(p)`
(Tirole, §4.2.1, p. 173). -/
def aggregateProfit (c : ℝ) (D : ℝ → ℝ) (p : ℝ) : ℝ := (p - c) * D p

/-- `p` is the retailer's choice under `K`: an allowed price, with allowed quantity `D(p)`, that
maximises his profit among such prices (Tirole, §4.1.1, p. 171). -/
def IsRetailerChoice (D : ℝ → ℝ) (K : Contract) (p : ℝ) : Prop :=
  p ∈ K.prices ∧ D p ∈ K.quantities ∧
    ∀ p', p' ∈ K.prices → D p' ∈ K.quantities → retailerProfit D K p' ≤ retailerProfit D K p

/-- The retailer accepts the contract when it gives him a non-negative profit, his outside
opportunity being normalised to zero (Tirole, §4.2.1, p. 173). -/
def Accepts (D : ℝ → ℝ) (K : Contract) (p : ℝ) : Prop := 0 ≤ retailerProfit D K p

/-- The vertically integrated price: Tirole Ch 1's monopoly price `pᵐ` at constant marginal cost
`c`, maximising `(p − c)D(p)` (Tirole, Introduction p. 170 and §4.2.2, p. 174). -/
def IsIntegratedPrice (c : ℝ) (D : ℝ → ℝ) (p : ℝ) : Prop :=
  Monopoly.IsMonopolyPrice D (fun q => c * q) p

/-- Retailer's plus manufacturer's profit is the aggregate profit, whatever the payment
(Tirole, §4.2.1, p. 173: transfers are not targets). -/
theorem retailer_add_manufacturer (c : ℝ) (D : ℝ → ℝ) (K : Contract) (p : ℝ) :
    retailerProfit D K p + manufacturerProfit c D K p = aggregateProfit c D p := by
  unfold retailerProfit manufacturerProfit aggregateProfit
  ring

/-- The aggregate profit is Tirole Ch 1's monopoly profit with cost `C(q) = cq`. -/
theorem aggregateProfit_eq_priceProfit (c : ℝ) (D : ℝ → ℝ) (p : ℝ) :
    aggregateProfit c D p = Monopoly.priceProfit D (fun q => c * q) p := by
  unfold aggregateProfit Monopoly.priceProfit
  ring

/-- Under the linear price `p_w`, the retailer's profit is `(p − p_w)D(p)`. -/
theorem retailerProfit_linear (D : ℝ → ℝ) (pw p : ℝ) :
    retailerProfit D (Contract.linear pw) p = (p - pw) * D p := by
  simp only [retailerProfit, Contract.linear, Contract.nonlinear]
  ring

/-- Under the linear price `p_w`, the manufacturer's profit is `(p_w − c)D(p)`. -/
theorem manufacturerProfit_linear (c : ℝ) (D : ℝ → ℝ) (pw p : ℝ) :
    manufacturerProfit c D (Contract.linear pw) p = (pw - c) * D p := by
  simp only [manufacturerProfit, Contract.linear, Contract.nonlinear]
  ring

/-- Under the linear price `p_w` the retailer is a monopolist with marginal cost `p_w`: his
choice is Tirole Ch 1's monopoly price at cost `C(q) = p_w q` (Tirole, §4.2.2, p. 174). -/
theorem isRetailerChoice_linear_iff {D : ℝ → ℝ} {pw p : ℝ} :
    IsRetailerChoice D (Contract.linear pw) p ↔
      Monopoly.IsMonopolyPrice D (fun q => pw * q) p := by
  have h : ∀ x, retailerProfit D (Contract.linear pw) x =
      Monopoly.priceProfit D (fun q => pw * q) x := fun x => rfl
  constructor
  · rintro ⟨hp, -, hmax⟩
    exact ⟨hp, fun x hx => by rw [← h, ← h]; exact hmax x hx (Set.mem_univ _)⟩
  · rintro ⟨hp, hmax⟩
    exact ⟨hp, Set.mem_univ _, fun x hx _ => by rw [h, h]; exact hmax x hx⟩

/-- The integrated price is the retailer's choice under the linear price `p_w = c`. -/
theorem isIntegratedPrice_iff {c : ℝ} {D : ℝ → ℝ} {p : ℝ} :
    IsIntegratedPrice c D p ↔ IsRetailerChoice D (Contract.linear c) p :=
  isRetailerChoice_linear_iff.symm

/-- Two contracts with the same payment and the same feasible prices (allowed price with allowed
quantity) induce the same retailer choices. -/
theorem isRetailerChoice_congr {D : ℝ → ℝ} {K K' : Contract} (hT : K.T = K'.T)
    (hS : ∀ p, (p ∈ K.prices ∧ D p ∈ K.quantities) ↔ (p ∈ K'.prices ∧ D p ∈ K'.quantities))
    (p : ℝ) : IsRetailerChoice D K p ↔ IsRetailerChoice D K' p := by
  have hR : ∀ x, retailerProfit D K x = retailerProfit D K' x := fun x => by
    simp only [retailerProfit, hT]
  constructor
  · rintro ⟨hp, hq, hmax⟩
    obtain ⟨hp', hq'⟩ := (hS p).1 ⟨hp, hq⟩
    refine ⟨hp', hq', fun x hx hxq => ?_⟩
    obtain ⟨h1, h2⟩ := (hS x).2 ⟨hx, hxq⟩
    rw [← hR, ← hR]
    exact hmax x h1 h2
  · rintro ⟨hp, hq, hmax⟩
    obtain ⟨hp', hq'⟩ := (hS p).2 ⟨hp, hq⟩
    refine ⟨hp', hq', fun x hx hxq => ?_⟩
    obtain ⟨h1, h2⟩ := (hS x).1 ⟨hx, hxq⟩
    rw [hR, hR]
    exact hmax x h1 h2

/-- **Claim** (Tirole, §4.1.1, p. 171). RPM is a price ceiling plus a price floor with
`p̲ = p̄`. -/
theorem claim_4_1_1_a (K : Contract) (p0 : ℝ) :
    (K.priceCeiling p0).priceFloor p0 = K.rpm p0 := by
  simp only [Contract.priceFloor, Contract.priceCeiling, Contract.rpm, Contract.mk.injEq,
    and_true, true_and]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_antisymm h2 h3⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, le_rfl⟩, le_rfl⟩

/-- **Claim** (Tirole, §4.1.1, p. 171). If demand is known and depends on the final price only,
strictly decreasing, and the retailer cannot throw the good away (he sells exactly `D(p)`),
quantity forcing `q ≥ D(p̄)` is equivalent to the price ceiling `p ≤ p̄`, quantity rationing
`q ≤ D(p̲)` to the price floor `p ≥ p̲`, and quantity fixing `q = D(p₀)` to RPM `p = p₀`: they
induce the same retailer choices (prices are positive, as in every contract here). -/
theorem claim_4_1_1_b {D : ℝ → ℝ} (hdec : StrictAntiOn D (Set.Ioi 0)) {K : Contract}
    (hK : K.prices ⊆ Set.Ioi 0) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    (IsRetailerChoice D (K.quantityForcing (D r)) p ↔ IsRetailerChoice D (K.priceCeiling r) p) ∧
    (IsRetailerChoice D (K.rationing (D r)) p ↔ IsRetailerChoice D (K.priceFloor r) p) ∧
    (IsRetailerChoice D (K.quantityFixing (D r)) p ↔ IsRetailerChoice D (K.rpm r) p) := by
  refine ⟨isRetailerChoice_congr (K := K.quantityForcing (D r)) (K' := K.priceCeiling r) rfl
    (fun x => ?_) p, isRetailerChoice_congr (K := K.rationing (D r)) (K' := K.priceFloor r) rfl
    (fun x => ?_) p, isRetailerChoice_congr (K := K.quantityFixing (D r)) (K' := K.rpm r) rfl
    (fun x => ?_) p⟩
  · simp only [Contract.quantityForcing, Contract.priceCeiling, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_Iic]
    constructor
    · rintro ⟨hx, hq, h⟩
      exact ⟨⟨hx, (hdec.le_iff_ge hr (hK hx)).1 h⟩, hq⟩
    · rintro ⟨⟨hx, h⟩, hq⟩
      exact ⟨hx, hq, (hdec.le_iff_ge hr (hK hx)).2 h⟩
  · simp only [Contract.rationing, Contract.priceFloor, Set.mem_inter_iff,
      Set.mem_Ici, Set.mem_Iic]
    constructor
    · rintro ⟨hx, hq, h⟩
      exact ⟨⟨hx, (hdec.le_iff_ge (hK hx) hr).1 h⟩, hq⟩
    · rintro ⟨⟨hx, h⟩, hq⟩
      exact ⟨hx, hq, (hdec.le_iff_ge (hK hx) hr).2 h⟩
  · simp only [Contract.quantityFixing, Contract.rpm, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hq, h⟩
      exact ⟨⟨hx, hdec.injOn (hK hx) hr h⟩, hq⟩
    · rintro ⟨⟨hx, rfl⟩, hq⟩
      exact ⟨hx, hq, rfl⟩

/-- A concave function with zero derivative at `x` is maximised at `x` on its domain. -/
theorem vc_le_of_concaveOn_hasDerivAt_zero {f : ℝ → ℝ} {S : Set ℝ} {x y : ℝ}
    (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f 0 x) : f y ≤ f x := by
  rcases lt_trichotomy y x with h | h | h
  · have hs := hf.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    linarith
  · rw [h]
  · have hs := hf.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at hs
    linarith

/-- The retailer's choice under any contract without restraints on prices or quantities is an
interior local maximum of his profit. -/
theorem vc_isLocalMax_of_choice {D T : ℝ → ℝ} {p : ℝ}
    (hp : IsRetailerChoice D (Contract.nonlinear T) p) :
    IsLocalMax (retailerProfit D (Contract.nonlinear T)) p := by
  obtain ⟨hp0, -, hmax⟩ := hp
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < p from hp0)] with x hx
  exact hmax x hx (Set.mem_univ _)

/-- **Claim** (Tirole, §4.1.1, p. 171). In a deterministic environment there is no loss in
adopting a two-part tariff, at least when the retailer's objective is concave: if `p` is the
retailer's choice under any payment `T` (differentiable at `q = D(p)`), the franchise fee
`A = T(q) − T'(q)q` with marginal price `p_w = T'(q)` (concave retailer objective) induces the
same choice `p` and the same payment, hence the same profits for both parties. -/
theorem claim_4_1_1_c {D T : ℝ → ℝ} {p D' T' : ℝ}
    (hp : IsRetailerChoice D (Contract.nonlinear T) p) (hD : HasDerivAt D D' p)
    (hT : HasDerivAt T T' (D p))
    (hconc : ConcaveOn ℝ (Set.Ioi 0)
      (retailerProfit D (Contract.franchise (T (D p) - T' * D p) T'))) :
    IsRetailerChoice D (Contract.franchise (T (D p) - T' * D p) T') p ∧
    (∀ c, manufacturerProfit c D (Contract.franchise (T (D p) - T' * D p) T') p =
      manufacturerProfit c D (Contract.nonlinear T) p) ∧
    retailerProfit D (Contract.franchise (T (D p) - T' * D p) T') p =
      retailerProfit D (Contract.nonlinear T) p := by
  have hpay : (Contract.franchise (T (D p) - T' * D p) T').T (D p) = T (D p) := by
    simp only [Contract.franchise, Contract.nonlinear]
    ring
  have hp0 : p ∈ Set.Ioi (0 : ℝ) := hp.1
  -- first-order condition under `T`
  have hfT : HasDerivAt (retailerProfit D (Contract.nonlinear T)) (D p + p * D' - T' * D') p := by
    have h := ((hasDerivAt_id p).mul hD).sub (hT.comp p hD)
    simp only [id, one_mul] at h
    exact h
  have hfoc := (vc_isLocalMax_of_choice hp).hasDerivAt_eq_zero hfT
  -- the same derivative under the two-part tariff
  have hfF : HasDerivAt (retailerProfit D (Contract.franchise (T (D p) - T' * D p) T')) 0 p := by
    have h := ((hasDerivAt_id p).mul hD).sub
      ((hD.const_mul T').const_add (T (D p) - T' * D p))
    simp only [id, one_mul] at h
    rw [show (0 : ℝ) = D p + p * D' - T' * D' from hfoc.symm]
    exact h
  refine ⟨⟨hp0, Set.mem_univ _, fun x hx _ => vc_le_of_concaveOn_hasDerivAt_zero hconc hp0 hx
    hfF⟩, fun c => ?_, ?_⟩
  · simp only [manufacturerProfit, hpay]
    rfl
  · simp only [retailerProfit, hpay]
    rfl

/-- **Footnote 7** (Tirole, p. 172). With one unit of input per unit of output, a wholesale
price `p_w` with royalty rate `r` is the linear price `p_w + r`: the retailer's effective marginal
cost is `p_w + r`, so anything done with a royalty can be done with a higher wholesale price. -/
theorem footnote_4_7 (pw r : ℝ) : Contract.royalty pw r = Contract.linear (pw + r) := by
  simp only [Contract.royalty, Contract.linear, Contract.nonlinear, Contract.mk.injEq, and_true]
  funext q
  ring

/-! ### Methodology (§4.2.1) and footnote 10 -/

/-- A class of contracts is closed under lump-sum fees (Tirole, §4.2.1, fn 10, p. 173: "the
contract can specify a franchise fee"). -/
def FeeClosed (𝒦 : Set Contract) : Prop := ∀ K ∈ 𝒦, ∀ A, K.addFee A ∈ 𝒦

/-- The contracts available are *sufficient* (Mathewson-Winter) when the manufacturer, using one
of them, obtains the vertically integrated profit `max_{p>0} (p − c)D(p)` while the retailer
accepts (Tirole, §4.2.1, p. 173). -/
def IsSufficient (c : ℝ) (D : ℝ → ℝ) (𝒦 : Set Contract) : Prop :=
  ∃ K ∈ 𝒦, ∃ p, IsRetailerChoice D K p ∧ Accepts D K p ∧
    ∀ p', 0 < p' → aggregateProfit c D p' ≤ manufacturerProfit c D K p

/-- `(K, p)` is a constrained efficient contract in `𝒦`: it maximises the aggregate profit
subject to the retailer's choice (Tirole, §4.2.1, fn 10, p. 173). -/
def IsConstrainedEfficient (c : ℝ) (D : ℝ → ℝ) (𝒦 : Set Contract) (K : Contract) (p : ℝ) :
    Prop :=
  K ∈ 𝒦 ∧ IsRetailerChoice D K p ∧
    ∀ K' ∈ 𝒦, ∀ p', IsRetailerChoice D K' p' → aggregateProfit c D p' ≤ aggregateProfit c D p

/-- `(K, p)` is the manufacturer's optimal contract in `𝒦` when the retailer must get at least
`u` (Tirole, §4.2.1, p. 173: `u = 0`; a general `u` stands for the retailer's bargaining
power in fn 10). -/
def IsOptimalContract (c : ℝ) (D : ℝ → ℝ) (𝒦 : Set Contract) (u : ℝ) (K : Contract) (p : ℝ) :
    Prop :=
  K ∈ 𝒦 ∧ IsRetailerChoice D K p ∧ u ≤ retailerProfit D K p ∧
    ∀ K' ∈ 𝒦, ∀ p', IsRetailerChoice D K' p' → u ≤ retailerProfit D K' p' →
      manufacturerProfit c D K' p' ≤ manufacturerProfit c D K p

/-- A lump-sum fee lowers the retailer's profit by the fee. -/
theorem retailerProfit_addFee (D : ℝ → ℝ) (K : Contract) (A p : ℝ) :
    retailerProfit D (K.addFee A) p = retailerProfit D K p - A := by
  simp only [retailerProfit, Contract.addFee]
  ring

/-- A lump-sum fee raises the manufacturer's profit by the fee. -/
theorem manufacturerProfit_addFee (c : ℝ) (D : ℝ → ℝ) (K : Contract) (A p : ℝ) :
    manufacturerProfit c D (K.addFee A) p = manufacturerProfit c D K p + A := by
  simp only [manufacturerProfit, Contract.addFee]
  ring

/-- A lump-sum fee does not change the retailer's choice. -/
theorem isRetailerChoice_addFee {D : ℝ → ℝ} {K : Contract} {A p : ℝ} :
    IsRetailerChoice D (K.addFee A) p ↔ IsRetailerChoice D K p := by
  simp only [IsRetailerChoice, retailerProfit_addFee, sub_le_sub_iff_right]
  rfl

/-- **Footnote 10** (Tirole, p. 173). With a franchise fee and no uncertainty the bargaining
decomposes: for any class of contracts closed under fees and any reservation profit `u` of the
retailer, `(K, p)` is the manufacturer's optimal contract iff it is constrained efficient
(maximises the aggregate profit, the "pie") and leaves the retailer exactly `u`. -/
theorem footnote_4_10 {c : ℝ} {D : ℝ → ℝ} {𝒦 : Set Contract} (h𝒦 : FeeClosed 𝒦) (u : ℝ)
    (K : Contract) (p : ℝ) :
    IsOptimalContract c D 𝒦 u K p ↔
      IsConstrainedEfficient c D 𝒦 K p ∧ retailerProfit D K p = u := by
  constructor
  · rintro ⟨hK, hp, hu, hopt⟩
    have hR : retailerProfit D K p = u := by
      by_contra hne
      have hlt : u < retailerProfit D K p := lt_of_le_of_ne hu (Ne.symm hne)
      have h1 := hopt (K.addFee (retailerProfit D K p - u)) (h𝒦 K hK _) p
        (isRetailerChoice_addFee.2 hp) (by rw [retailerProfit_addFee]; linarith)
      rw [manufacturerProfit_addFee] at h1
      linarith
    refine ⟨⟨hK, hp, fun K' hK' p' hp' => ?_⟩, hR⟩
    have h1 := hopt (K'.addFee (retailerProfit D K' p' - u)) (h𝒦 K' hK' _) p'
      (isRetailerChoice_addFee.2 hp') (by rw [retailerProfit_addFee]; linarith)
    rw [manufacturerProfit_addFee] at h1
    have e1 := retailer_add_manufacturer c D K p
    have e2 := retailer_add_manufacturer c D K' p'
    linarith
  · rintro ⟨⟨hK, hp, heff⟩, hR⟩
    refine ⟨hK, hp, hR.ge, fun K' hK' p' hp' hu' => ?_⟩
    have h1 := heff K' hK' p' hp'
    have e1 := retailer_add_manufacturer c D K p
    have e2 := retailer_add_manufacturer c D K' p'
    linarith

/-- **Footnote 10** (Tirole, p. 173). The optimal contract does not depend on the division of
surplus, up to the franchise fee: if `(K, p)` is optimal when the retailer must get `u₁`, then
`K` with the extra fee `u₁ − u₂` is optimal when he must get `u₂`. -/
theorem footnote_4_10_independent {c : ℝ} {D : ℝ → ℝ} {𝒦 : Set Contract} (h𝒦 : FeeClosed 𝒦)
    {u₁ u₂ : ℝ} {K : Contract} {p : ℝ} (h : IsOptimalContract c D 𝒦 u₁ K p) :
    IsOptimalContract c D 𝒦 u₂ (K.addFee (u₁ - u₂)) p := by
  obtain ⟨⟨hK, hp, heff⟩, hR⟩ := (footnote_4_10 h𝒦 u₁ K p).1 h
  refine (footnote_4_10 h𝒦 u₂ _ p).2 ⟨⟨h𝒦 K hK _, isRetailerChoice_addFee.2 hp,
    fun K' hK' p' hp' => heff K' hK' p' hp'⟩, ?_⟩
  rw [retailerProfit_addFee, hR]
  ring

/-- The class of franchise contracts (two-part tariffs) `T(q) = A + p_w q`. -/
def franchiseClass : Set Contract := {K | ∃ A pw, K = Contract.franchise A pw}

/-- Franchise contracts are closed under fees. -/
theorem franchiseClass_feeClosed : FeeClosed franchiseClass := by
  rintro K ⟨A, pw, rfl⟩ B
  refine ⟨B + A, pw, ?_⟩
  simp only [Contract.addFee, Contract.franchise, Contract.nonlinear, Contract.mk.injEq,
    and_true]
  funext q
  ring

/-- A fee-closed class containing the linear price at cost, `p_w = c`, is sufficient whenever the
integrated price exists: the manufacturer sells at cost and collects the integrated profit as a
fee (the franchise-fee solution of Tirole, §4.3, p. 176, used here for the framework). -/
theorem isSufficient_of_feeClosed {c : ℝ} {D : ℝ → ℝ} {𝒦 : Set Contract} (h𝒦 : FeeClosed 𝒦)
    (hc : Contract.linear c ∈ 𝒦) {pm : ℝ} (hpm : IsIntegratedPrice c D pm) :
    IsSufficient c D 𝒦 := by
  refine ⟨(Contract.linear c).addFee (aggregateProfit c D pm), h𝒦 _ hc _, pm,
    isRetailerChoice_addFee.2 (isIntegratedPrice_iff.1 hpm), ?_, fun p' hp' => ?_⟩
  · simp only [Accepts, retailerProfit_addFee, retailerProfit_linear, aggregateProfit, sub_self,
      le_refl]
  · rw [manufacturerProfit_addFee, manufacturerProfit_linear, sub_self, zero_mul, zero_add,
      aggregateProfit_eq_priceProfit, aggregateProfit_eq_priceProfit]
    exact hpm.2 p' hp'

/-- Franchise contracts are sufficient whenever the integrated price exists. -/
theorem franchiseClass_isSufficient {c : ℝ} {D : ℝ → ℝ} {pm : ℝ}
    (hpm : IsIntegratedPrice c D pm) : IsSufficient c D franchiseClass := by
  refine isSufficient_of_feeClosed franchiseClass_feeClosed ⟨0, c, ?_⟩ hpm
  simp only [Contract.linear, Contract.franchise, zero_add]

/-! ### The basic vertical externality and double marginalization (§4.2.2) -/

/-- The retailer's first-order condition under a linear price: `D(p) + (p − p_w)D'(p) = 0`
(Tirole, Answer to Exercise 4.1, eq. (1), p. 198). -/
theorem vc_retailer_foc {D : ℝ → ℝ} {w p D' : ℝ} (hp : IsRetailerChoice D (Contract.linear w) p)
    (hd : HasDerivAt D D' p) : D p + (p - w) * D' = 0 := by
  have hmax := vc_isLocalMax_of_choice hp
  have hf : HasDerivAt (retailerProfit D (Contract.linear w)) (1 * D p + (p - w) * D') p := by
    have h := ((hasDerivAt_id p).sub_const w).mul hd
    have he : (fun x => (id x - w) * D x) = retailerProfit D (Contract.linear w) := by
      funext x
      rw [retailerProfit_linear]
      rfl
    rw [← he]
    exact h
  have := hmax.hasDerivAt_eq_zero hf
  linarith

/-- The retailer's (monopoly) price is nondecreasing in his marginal cost `p_w`: the
revealed-preference argument of Tirole Ch 1 (`TIO.Monopoly.claim_1_1_1_1_g`), which with a
linear cost needs no sign condition on demand. -/
theorem vc_choice_mono {D : ℝ → ℝ} (hdec : StrictAntiOn D (Set.Ioi 0)) {w₁ w₂ p₁ p₂ : ℝ}
    (hw : w₁ < w₂) (h₁ : IsRetailerChoice D (Contract.linear w₁) p₁)
    (h₂ : IsRetailerChoice D (Contract.linear w₂) p₂) : p₁ ≤ p₂ := by
  have a := h₁.2.2 p₂ h₂.1 (Set.mem_univ _)
  have b := h₂.2.2 p₁ h₁.1 (Set.mem_univ _)
  rw [retailerProfit_linear, retailerProfit_linear] at a b
  by_contra hcon
  push Not at hcon
  have hD := hdec h₂.1 h₁.1 hcon
  nlinarith [mul_pos (sub_pos.2 hw) (sub_pos.2 hD)]

/-- **Claim** (Tirole, §4.2.2, p. 174). Under a linear wholesale price, each extra unit of the
retailer's demand brings the manufacturer the incremental profit `p_w − c`. -/
theorem claim_4_2_2_a_increment (c pw q : ℝ) :
    ((Contract.linear pw).T (q + 1) - c * (q + 1)) - ((Contract.linear pw).T q - c * q) =
      pw - c := by
  simp only [Contract.linear, Contract.nonlinear]
  ring

/-- **Claim** (Tirole, §4.2.2, p. 174). The vertical externality: the marginal aggregate profit
is the retailer's marginal profit plus `(p_w − c)D'(p)`, which the retailer ignores; at his
interior choice the marginal aggregate profit is `(p_w − c)D'(p)`, negative when `p_w > c` and
`D'(p) < 0`, so a lower retail price (more consumption) would raise the aggregate profit. -/
theorem claim_4_2_2_a_externality {D : ℝ → ℝ} {c pw p D' : ℝ} (hd : HasDerivAt D D' p) :
    HasDerivAt (aggregateProfit c D) ((D p + (p - pw) * D') + (pw - c) * D') p ∧
    (IsRetailerChoice D (Contract.linear pw) p →
      HasDerivAt (aggregateProfit c D) ((pw - c) * D') p) := by
  have h : HasDerivAt (aggregateProfit c D) (1 * D p + (p - c) * D') p :=
    ((hasDerivAt_id p).sub_const c).mul hd
  have h1 : HasDerivAt (aggregateProfit c D) ((D p + (p - pw) * D') + (pw - c) * D') p := by
    convert h using 1
    ring
  refine ⟨h1, fun hp => ?_⟩
  convert h1 using 1
  rw [vc_retailer_foc hp hd, zero_add]

/-- **Claim** (Tirole, §4.2.2, p. 174; Figure 4.4). Double marginalization: if the manufacturer
charges above marginal cost, `p_w > c`, the retail price exceeds the integrated price,
`pᵐ(p_w) > pᵐ(c)`. Demand is strictly decreasing, differentiable at the retail price, with
positive sales there (precise version; see corrections). -/
theorem claim_4_2_2_a {D : ℝ → ℝ} {c pw pc pr D' : ℝ} (hcw : c < pw)
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hc : IsIntegratedPrice c D pc)
    (hr : IsRetailerChoice D (Contract.linear pw) pr) (hd : HasDerivAt D D' pr)
    (hpos : 0 < D pr) : pc < pr := by
  have hc' := isIntegratedPrice_iff.1 hc
  rcases (vc_choice_mono hdec hcw hc' hr).lt_or_eq with h | h
  · exact h
  · subst h
    have e1 := vc_retailer_foc hc' hd
    have e2 := vc_retailer_foc hr hd
    have hD' : D' = 0 := by
      have : (pw - c) * D' = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    rw [hD', mul_zero, add_zero] at e1
    linarith

/-- The subgame-perfect outcome under linear pricing (Tirole, §4.2.2, p. 174): `br w` is the
retailer's choice at every wholesale price `w > 0`, and the manufacturer, moving first, picks
`p_w > 0` to maximise `(w − c)D(br w)`. The retail price is `br p_w`, and the nonintegrated
profit `Πⁿⁱ` is `aggregateProfit c D (br p_w)`. -/
def IsLinearPricingEqm (c : ℝ) (D : ℝ → ℝ) (br : ℝ → ℝ) (pw : ℝ) : Prop :=
  (∀ w, 0 < w → IsRetailerChoice D (Contract.linear w) (br w)) ∧ 0 < pw ∧
    ∀ w, 0 < w → manufacturerProfit c D (Contract.linear w) (br w) ≤
      manufacturerProfit c D (Contract.linear pw) (br pw)

/-- **Claim** (Tirole, §4.2.2, p. 175), weak form: the integrated industry makes at least the
nonintegrated profit, `Πⁱ ≥ Πⁿⁱ`, for any demand and any linear-pricing outcome. -/
theorem claim_4_2_2_g_le {c : ℝ} {D br : ℝ → ℝ} {pw pi : ℝ} (heq : IsLinearPricingEqm c D br pw)
    (hpi : IsIntegratedPrice c D pi) : aggregateProfit c D (br pw) ≤ aggregateProfit c D pi := by
  rw [aggregateProfit_eq_priceProfit, aggregateProfit_eq_priceProfit]
  exact hpi.2 _ (heq.1 pw heq.2.1).1

/-- **Claim** (Tirole, §4.2.2, p. 175: "These two properties are very general"). For any
strictly decreasing, non-negative, differentiable demand with a price above cost at which demand
is positive, in the linear-pricing equilibrium the manufacturer charges above cost (`c < p_w`),
the integrated price is strictly lower (`pⁱ < pⁿⁱ`) and the integrated profit strictly higher
(`Πⁱ > Πⁿⁱ`). -/
theorem claim_4_2_2_g {c : ℝ} {D br : ℝ → ℝ} {pw pi : ℝ} (hD0 : ∀ p, 0 < p → 0 ≤ D p)
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hdiff : ∀ p, 0 < p → DifferentiableAt ℝ D p)
    (hmkt : ∃ p, 0 < p ∧ c < p ∧ 0 < D p) (heq : IsLinearPricingEqm c D br pw)
    (hpi : IsIntegratedPrice c D pi) :
    c < pw ∧ pi < br pw ∧ aggregateProfit c D (br pw) < aggregateProfit c D pi := by
  obtain ⟨hbr, hpw0, hopt⟩ := heq
  obtain ⟨p, hp0, hcp, hDp⟩ := hmkt
  -- a wholesale price strictly between `max c 0` and `p` is profitable
  set w := (p + max c 0) / 2 with hw
  have hw0 : 0 < w := by have := le_max_right c 0; rw [hw]; linarith
  have hcw : c < w := by have := le_max_left c 0; rw [hw]; linarith
  have hwp : w < p := by
    have : max c 0 < p := max_lt hcp hp0
    rw [hw]; linarith
  have hrw := (hbr w hw0).2.2 p hp0 (Set.mem_univ _)
  rw [retailerProfit_linear, retailerProfit_linear] at hrw
  have hrpos : 0 < (br w - w) * D (br w) := lt_of_lt_of_le (mul_pos (by linarith) hDp) hrw
  have hDw : 0 < D (br w) := by
    rcases (hD0 _ (hbr w hw0).1).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hrpos
      exact absurd hrpos (lt_irrefl 0)
  have hm := hopt w hw0
  rw [manufacturerProfit_linear, manufacturerProfit_linear] at hm
  have hmpos : 0 < (pw - c) * D (br pw) := lt_of_lt_of_le (mul_pos (by linarith) hDw) hm
  have hDnn := hD0 _ (hbr pw hpw0).1
  have hcpw : c < pw := by
    by_contra h
    push Not at h
    nlinarith
  have hDpos : 0 < D (br pw) := by
    rcases hDnn.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hmpos
      exact absurd hmpos (lt_irrefl 0)
  have hd' : HasDerivAt D (deriv D (br pw)) (br pw) := (hdiff _ (hbr pw hpw0).1).hasDerivAt
  refine ⟨hcpw, claim_4_2_2_a hcpw hdec hpi (hbr pw hpw0) hd' hDpos, ?_⟩
  -- strict profit comparison: otherwise `br pw` would also be an integrated price
  have hle := claim_4_2_2_g_le ⟨hbr, hpw0, hopt⟩ hpi
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hint : IsIntegratedPrice c D (br pw) := by
      refine ⟨(hbr pw hpw0).1, fun x hx => ?_⟩
      rw [← aggregateProfit_eq_priceProfit, ← aggregateProfit_eq_priceProfit, h,
        aggregateProfit_eq_priceProfit, aggregateProfit_eq_priceProfit]
      exact hpi.2 x hx
    have e1 := vc_retailer_foc (isIntegratedPrice_iff.1 hint) hd'
    have e2 := vc_retailer_foc (hbr pw hpw0) hd'
    have hz : deriv D (br pw) = 0 := by
      have : (pw - c) * deriv D (br pw) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    rw [hz, mul_zero, add_zero] at e1
    linarith


/-! ### Figure 4.5: a competitive sector -/

/-- **Claim** (Tirole, §4.2.2, p. 175; Figure 4.5, left). If the downstream sector is competitive
(it resells at marginal cost, `p = p_w`), the manufacturer's linear-pricing profit
`(p_w − c)D(p_w)` is the aggregate profit, so charging the integrated price `pᵐ` he earns the
vertically integrated profit and vertical integration cannot raise it. -/
theorem claim_4_2_2_h {c : ℝ} {D : ℝ → ℝ} {pm : ℝ} (hpm : IsIntegratedPrice c D pm) :
    (∀ w, 0 < w → manufacturerProfit c D (Contract.linear w) w ≤
      manufacturerProfit c D (Contract.linear pm) pm) ∧
    manufacturerProfit c D (Contract.linear pm) pm = aggregateProfit c D pm ∧
    ∀ p, 0 < p → aggregateProfit c D p ≤ aggregateProfit c D pm := by
  have hagg : ∀ p, 0 < p → aggregateProfit c D p ≤ aggregateProfit c D pm := fun p hp => by
    rw [aggregateProfit_eq_priceProfit, aggregateProfit_eq_priceProfit]
    exact hpm.2 p hp
  refine ⟨fun w hw => ?_, by rw [manufacturerProfit_linear]; rfl, hagg⟩
  rw [manufacturerProfit_linear, manufacturerProfit_linear]
  exact hagg w hw

/-- **Claim** (Tirole, §4.2.2, p. 175; Figure 4.5, right). If the upstream sector is competitive
(it sells at marginal cost, `p_w = c`), the downstream monopolist's profit is the aggregate profit
at every price, so its choice is exactly the integrated price and it earns the vertically
integrated profit. -/
theorem claim_4_2_2_h_upstream (c : ℝ) (D : ℝ → ℝ) :
    (∀ p, retailerProfit D (Contract.linear c) p = aggregateProfit c D p) ∧
    ∀ p, IsRetailerChoice D (Contract.linear c) p ↔ IsIntegratedPrice c D p :=
  ⟨fun p => by rw [retailerProfit_linear]; rfl, fun _ => isIntegratedPrice_iff.symm⟩

/-! ### The linear example `D(p) = 1 − p` (§4.2.2, pp. 174-175) -/

/-- The linear demand `D(p) = 1 − p` (Tirole, §4.2.2, p. 174). -/
def linearDemand : ℝ → ℝ := fun p => 1 - p

/-- The linear demand is strictly decreasing. -/
theorem linearDemand_strictAntiOn : StrictAntiOn linearDemand (Set.Ioi 0) :=
  fun x _ y _ h => by simp only [linearDemand]; linarith

/-- The derivative of the linear demand is `−1`. -/
theorem linearDemand_hasDerivAt (x : ℝ) : HasDerivAt linearDemand (-1) x := by
  have h := (hasDerivAt_id x).const_sub 1
  simp only [id] at h
  exact h

/-- **Claim** (Tirole, §4.2.2, p. 174). With `D(p) = 1 − p`, the retailer facing the wholesale
price `p_w > −1` charges `p = (1 + p_w)/2` (his unique choice), sells `q = (1 − p_w)/2` and earns
`Π_r = ((1 − p_w)/2)²`. -/
theorem claim_4_2_2_b {pw : ℝ} (hpw : -1 < pw) :
    IsRetailerChoice linearDemand (Contract.linear pw) ((1 + pw) / 2) ∧
    (∀ p, IsRetailerChoice linearDemand (Contract.linear pw) p → p = (1 + pw) / 2) ∧
    linearDemand ((1 + pw) / 2) = (1 - pw) / 2 ∧
    retailerProfit linearDemand (Contract.linear pw) ((1 + pw) / 2) = ((1 - pw) / 2) ^ 2 := by
  have hmax : ∀ p, retailerProfit linearDemand (Contract.linear pw) p ≤
      retailerProfit linearDemand (Contract.linear pw) ((1 + pw) / 2) := fun p => by
    rw [retailerProfit_linear, retailerProfit_linear]
    simp only [linearDemand]
    nlinarith [sq_nonneg (p - (1 + pw) / 2)]
  refine ⟨⟨show (0 : ℝ) < (1 + pw) / 2 by linarith, Set.mem_univ _,
    fun p _ _ => hmax p⟩, fun p hp => ?_, by simp only [linearDemand]; ring, ?_⟩
  · have h := hp.2.2 ((1 + pw) / 2) (show (0 : ℝ) < (1 + pw) / 2 by linarith) (Set.mem_univ _)
    rw [retailerProfit_linear, retailerProfit_linear] at h
    simp only [linearDemand] at h
    nlinarith [sq_nonneg (p - (1 + pw) / 2)]
  · rw [retailerProfit_linear]
    simp only [linearDemand]
    ring

/-- **Claim** (Tirole, §4.2.2, p. 175). With `D(p) = 1 − p`, the manufacturer's problem
`max_{p_w} (p_w − c)(1 − p_w)/2` has the unique solution `p_w = (1 + c)/2`; for `c > −1` this,
with the retailer's response `(1 + w)/2`, is the linear-pricing equilibrium. -/
theorem claim_4_2_2_c (c : ℝ) :
    (∀ w, (w - c) * ((1 - w) / 2) ≤ ((1 + c) / 2 - c) * ((1 - (1 + c) / 2) / 2)) ∧
    (∀ pw, (∀ w, (w - c) * ((1 - w) / 2) ≤ (pw - c) * ((1 - pw) / 2)) → pw = (1 + c) / 2) := by
  refine ⟨fun w => by nlinarith [sq_nonneg (w - (1 + c) / 2)], fun pw h => ?_⟩
  have := h ((1 + c) / 2)
  nlinarith [sq_nonneg (pw - (1 + c) / 2)]

/-- **Claim** (Tirole, §4.2.2, pp. 174-175). For `c > −1`, `p_w = (1 + c)/2` with the retailer's
response `(1 + w)/2` is the linear-pricing equilibrium of the linear example. -/
theorem claim_4_2_2_c_eqm {c : ℝ} (hc : -1 < c) :
    IsLinearPricingEqm c linearDemand (fun w => (1 + w) / 2) ((1 + c) / 2) := by
  refine ⟨fun w hw => (claim_4_2_2_b (by linarith)).1, by linarith, fun w _ => ?_⟩
  rw [manufacturerProfit_linear, manufacturerProfit_linear]
  simp only [linearDemand]
  nlinarith [sq_nonneg (w - (1 + c) / 2)]

/-- **Claim** (Tirole, §4.2.2, p. 175). In the linear example's equilibrium, the retail price is
`p = (3 + c)/4`, `Π_m = (1 − c)²/8`, `Π_r = (1 − c)²/16` and `Πⁿⁱ = Π_m + Π_r = (3/16)(1 − c)²`. -/
theorem claim_4_2_2_d (c : ℝ) :
    (1 + (1 + c) / 2) / 2 = (3 + c) / 4 ∧
    manufacturerProfit c linearDemand (Contract.linear ((1 + c) / 2)) ((3 + c) / 4) =
      (1 - c) ^ 2 / 8 ∧
    retailerProfit linearDemand (Contract.linear ((1 + c) / 2)) ((3 + c) / 4) =
      (1 - c) ^ 2 / 16 ∧
    aggregateProfit c linearDemand ((3 + c) / 4) = 3 / 16 * (1 - c) ^ 2 := by
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [manufacturerProfit_linear]; simp only [linearDemand]; ring
  · rw [retailerProfit_linear]; simp only [linearDemand]; ring
  · simp only [aggregateProfit, linearDemand]; ring

/-- **Claim** (Tirole, §4.2.2, p. 175). The integrated industry, paying `c` per unit, charges
`p = (1 + c)/2` (its unique choice, `c > −1`) and earns `Πⁱ = (1 − c)²/4 > Πⁿⁱ = (3/16)(1 − c)²`
for `c < 1`. -/
theorem claim_4_2_2_e {c : ℝ} (hc : -1 < c) (hc1 : c < 1) :
    IsIntegratedPrice c linearDemand ((1 + c) / 2) ∧
    (∀ p, IsIntegratedPrice c linearDemand p → p = (1 + c) / 2) ∧
    aggregateProfit c linearDemand ((1 + c) / 2) = (1 - c) ^ 2 / 4 ∧
    aggregateProfit c linearDemand ((3 + c) / 4) <
      aggregateProfit c linearDemand ((1 + c) / 2) := by
  obtain ⟨h1, h2, -, -⟩ := claim_4_2_2_b hc
  refine ⟨isIntegratedPrice_iff.2 h1, fun p hp => h2 p (isIntegratedPrice_iff.1 hp), ?_, ?_⟩
  · simp only [aggregateProfit, linearDemand]; ring
  · simp only [aggregateProfit, linearDemand]
    nlinarith [sq_pos_of_pos (show (0 : ℝ) < 1 - c by linarith)]

/-- **Claim** (Tirole, Introduction p. 170 and §4.2.2, p. 175). Contrary to the Chicago argument,
with a downstream monopolist the manufacturer cannot exhaust the monopoly power by raising his
linear price: his best linear-pricing profit `(1 − c)²/8` is below `Πⁱ = (1 − c)²/4` (`c < 1`). -/
theorem claim_4_2_2_e_manufacturer {c : ℝ} (hc1 : c < 1) :
    (∀ w, manufacturerProfit c linearDemand (Contract.linear w) ((1 + w) / 2) ≤ (1 - c) ^ 2 / 8) ∧
    (1 - c) ^ 2 / 8 < (1 - c) ^ 2 / 4 := by
  refine ⟨fun w => ?_, by nlinarith [sq_pos_of_pos (show (0 : ℝ) < 1 - c by linarith)]⟩
  rw [manufacturerProfit_linear]
  simp only [linearDemand]
  nlinarith [sq_nonneg (w - (1 + c) / 2)]

/-- **Claim** (Tirole, §4.2.2, p. 175). In the linear example the consumer price is lower under
integration: `(1 + c)/2 < (3 + c)/4` for `c < 1`. -/
theorem claim_4_2_2_f {c : ℝ} (hc1 : c < 1) : (1 + c) / 2 < (3 + c) / 4 := by linarith

/-! ### Instances for the general hypotheses: the exponential demand `D(p) = e^{−p}` -/

/-- The exponential demand `D(p) = e^{−p}`, strictly decreasing, positive and strictly convex. -/
noncomputable def expDemand : ℝ → ℝ := fun p => Real.exp (-p)

/-- The derivative of `e^{−p}` is `−e^{−p}`. -/
theorem expDemand_hasDerivAt (x : ℝ) : HasDerivAt expDemand (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  simp only [mul_neg, mul_one] at h
  exact h

/-- The derivative of `−e^{−p}` is `e^{−p}`. -/
theorem expDemand_hasDerivAt_deriv (x : ℝ) :
    HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x := by
  have h := (expDemand_hasDerivAt x).neg
  simp only [neg_neg] at h
  exact h

/-- `e^{−p}` is strictly decreasing. -/
theorem expDemand_strictAntiOn : StrictAntiOn expDemand (Set.Ioi 0) :=
  fun x _ y _ h => Real.exp_lt_exp.2 (by linarith)

/-- With `D(p) = e^{−p}` the retailer facing `p_w > −1` charges `p = 1 + p_w`. -/
theorem expDemand_choice {w : ℝ} (hw : -1 < w) :
    IsRetailerChoice expDemand (Contract.linear w) (1 + w) := by
  refine ⟨show (0 : ℝ) < 1 + w by linarith, Set.mem_univ _, fun p _ _ => ?_⟩
  rw [retailerProfit_linear, retailerProfit_linear]
  simp only [expDemand]
  have h1 := Real.add_one_le_exp (p - w - 1)
  have h2 : Real.exp (p - w - 1) * Real.exp (-p) = Real.exp (-(1 + w)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := Real.exp_pos (-p)
  have h4 : (p - w) * Real.exp (-p) ≤ Real.exp (p - w - 1) * Real.exp (-p) :=
    mul_le_mul_of_nonneg_right (by linarith) h3.le
  rw [h2] at h4
  rw [show 1 + w - w = (1 : ℝ) by ring, one_mul]
  exact h4

/-- With `D(p) = e^{−p}` and `c > −1`, `p_w = 1 + c` maximises `(w − c)e^{−(1+w)}`. -/
theorem expDemand_manufacturer (c w : ℝ) :
    manufacturerProfit c expDemand (Contract.linear w) (1 + w) ≤
      manufacturerProfit c expDemand (Contract.linear (1 + c)) (1 + (1 + c)) := by
  rw [manufacturerProfit_linear, manufacturerProfit_linear]
  simp only [expDemand]
  have h1 := Real.add_one_le_exp (w - c - 1)
  have h2 : Real.exp (w - c - 1) * Real.exp (-(1 + w)) = Real.exp (-(1 + (1 + c))) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : (w - c) * Real.exp (-(1 + w)) ≤ Real.exp (w - c - 1) * Real.exp (-(1 + w)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [h2] at h4
  rw [show 1 + c - c = (1 : ℝ) by ring, one_mul]
  exact h4

/-- The hypotheses of `claim_4_2_2_g` hold for `D(p) = e^{−p}` with `−1 < c`: the equilibrium is
`p_w = 1 + c`, retail price `2 + c`, integrated price `1 + c`. -/
theorem claim_4_2_2_g_instance {c : ℝ} (hc : -1 < c) :
    (∀ p, 0 < p → 0 ≤ expDemand p) ∧ StrictAntiOn expDemand (Set.Ioi 0) ∧
    (∀ p, 0 < p → DifferentiableAt ℝ expDemand p) ∧ (∃ p, 0 < p ∧ c < p ∧ 0 < expDemand p) ∧
    IsLinearPricingEqm c expDemand (fun w => 1 + w) (1 + c) ∧
    IsIntegratedPrice c expDemand (1 + c) := by
  refine ⟨fun p _ => (Real.exp_pos _).le, expDemand_strictAntiOn,
    fun p _ => (expDemand_hasDerivAt p).differentiableAt,
    ⟨1 + c, by linarith, by linarith, Real.exp_pos _⟩,
    ⟨fun w hw => expDemand_choice (by linarith), by linarith,
      fun w _ => expDemand_manufacturer c w⟩, isIntegratedPrice_iff.2 (expDemand_choice hc)⟩

/-- The hypothesis of `footnote_4_10` holds for franchise contracts, and in the linear example
(`−1 < c`) the franchise contract `T(q) = (1 − c)²/4 + cq` with retail price `(1 + c)/2` is the
manufacturer's optimal contract when the retailer must get `0`. -/
theorem footnote_4_10_instance {c : ℝ} (hc : -1 < c) :
    FeeClosed franchiseClass ∧
    IsOptimalContract c linearDemand franchiseClass 0
      (Contract.franchise ((1 - c) ^ 2 / 4) c) ((1 + c) / 2) := by
  refine ⟨franchiseClass_feeClosed, (footnote_4_10 franchiseClass_feeClosed 0 _ _).2 ?_⟩
  have hK : Contract.franchise ((1 - c) ^ 2 / 4) c = (Contract.linear c).addFee ((1 - c) ^ 2 / 4) :=
    rfl
  refine ⟨⟨⟨_, c, rfl⟩, ?_, fun K' _ p' _ => ?_⟩, ?_⟩
  · rw [hK]
    exact isRetailerChoice_addFee.2 (claim_4_2_2_b hc).1
  · simp only [aggregateProfit, linearDemand]
    nlinarith [sq_nonneg (p' - (1 + c) / 2)]
  · rw [hK, retailerProfit_addFee, retailerProfit_linear]
    simp only [linearDemand]
    ring

/-- The hypotheses of `claim_4_1_1_c` hold for the nonlinear tariff `T(q) = q²` with `D(p) = 1 − p`:
the retailer charges `3/4`, and the two-part tariff `A = −1/16`, `p_w = 1/2` replicates it. -/
theorem claim_4_1_1_c_instance :
    IsRetailerChoice linearDemand (Contract.nonlinear fun q => q ^ 2) (3 / 4) ∧
    HasDerivAt linearDemand (-1) (3 / 4) ∧
    HasDerivAt (fun q : ℝ => q ^ 2) (2 * linearDemand (3 / 4)) (linearDemand (3 / 4)) ∧
    ConcaveOn ℝ (Set.Ioi 0) (retailerProfit linearDemand (Contract.franchise
      (linearDemand (3 / 4) ^ 2 - 2 * linearDemand (3 / 4) * linearDemand (3 / 4))
      (2 * linearDemand (3 / 4)))) := by
  refine ⟨⟨show (3 / 4 : ℝ) ∈ Set.Ioi 0 by norm_num, Set.mem_univ _, fun p _ _ => ?_⟩,
    linearDemand_hasDerivAt _, ?_, ?_⟩
  · simp only [retailerProfit, Contract.nonlinear, linearDemand]
    nlinarith [sq_nonneg (p - 3 / 4)]
  · have h := hasDerivAt_pow 2 (linearDemand (3 / 4))
    convert h using 1
    norm_num
  · refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [retailerProfit, Contract.franchise, Contract.nonlinear, linearDemand,
      smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg ha hb, sq_nonneg (x - y),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]


/-! ### Exercise 4.1 (p. 175; Answer p. 198) -/

/-- **Exercise 4.1** (Tirole, p. 175; Answer, p. 198). In the double-marginalization set-up, let
`p*(w)` be the retailer's choice at every wholesale price `w` near `p_w`, differentiable at `p_w`
with derivative `s = dp*/dp_w` (Tirole's "assuming the objective function is concave"), let
`p_w` be a local maximum of the manufacturer's profit `(w − c)D(p*(w))`, and let demand be
strictly decreasing, differentiable (derivative `D'`), with `D'` differentiable at `p = p*(p_w)`
(second derivative `D''(p)`) and `D(p) > 0`. Then, with eqs. (1)-(3) of the Answer,
`s = 1/(2 − D D''/D'²)` (eq. (2)), the ratio of margins `(p − p_w)/(p_w − c)` equals `s`, and
`s > 0`; also `s(2D'² − DD'') = D'²` and `D'(p) ≠ 0`. -/
theorem exercise_4_1 {D D' D'' pstar : ℝ → ℝ} {c pw s : ℝ}
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : HasDerivAt D' (D'' (pstar pw)) (pstar pw))
    (hbr : ∀ᶠ w in 𝓝 pw, IsRetailerChoice D (Contract.linear w) (pstar w))
    (hs : HasDerivAt pstar s pw)
    (hm : IsLocalMax (fun w => manufacturerProfit c D (Contract.linear w) (pstar w)) pw)
    (hpos : 0 < D (pstar pw)) :
    s = 1 / (2 - D (pstar pw) * D'' (pstar pw) / D' (pstar pw) ^ 2) ∧
    (pstar pw - pw) / (pw - c) = s ∧ 0 < s ∧
    s * (2 * D' (pstar pw) ^ 2 - D (pstar pw) * D'' (pstar pw)) = D' (pstar pw) ^ 2 ∧
    D' (pstar pw) ≠ 0 := by
  have hbr0 := hbr.self_of_nhds
  -- eq. (1): the retailer's first-order condition
  have E1 : D (pstar pw) + (pstar pw - pw) * D' (pstar pw) = 0 := vc_retailer_foc hbr0 (hD _)
  -- differentiating (1), which holds identically near `p_w`
  have hg0 : (fun w => D (pstar w) + (pstar w - w) * D' (pstar w)) =ᶠ[𝓝 pw] fun _ => 0 := by
    filter_upwards [hbr] with w hw
    exact vc_retailer_foc hw (hD _)
  have hg : HasDerivAt (fun w => D (pstar w) + (pstar w - w) * D' (pstar w))
      (D' (pstar pw) * s + ((s - 1) * D' (pstar pw) + (pstar pw - pw) * (D'' (pstar pw) * s)))
      pw := by
    have h1 : HasDerivAt (fun w => D (pstar w)) (D' (pstar pw) * s) pw := (hD _).comp pw hs
    have h2 : HasDerivAt (fun w => pstar w - w) (s - 1) pw := hs.sub (hasDerivAt_id' pw)
    have h3 : HasDerivAt (fun w => D' (pstar w)) (D'' (pstar pw) * s) pw := hD'.comp pw hs
    exact h1.add (h2.mul h3)
  have E2 := hg.unique ((hasDerivAt_const pw (0 : ℝ)).congr_of_eventuallyEq hg0)
  -- eq. (3): the manufacturer's first-order condition
  have hmd : HasDerivAt (fun w => manufacturerProfit c D (Contract.linear w) (pstar w))
      (1 * D (pstar pw) + (pw - c) * (D' (pstar pw) * s)) pw := by
    have he : (fun w => manufacturerProfit c D (Contract.linear w) (pstar w)) =
        fun w => (w - c) * D (pstar w) := by
      funext w
      rw [manufacturerProfit_linear]
    rw [he]
    exact ((hasDerivAt_id' pw).sub_const c).mul ((hD _).comp pw hs)
  have E3 := hm.hasDerivAt_eq_zero hmd
  -- `s ≥ 0`: the retailer's price is nondecreasing in `w`
  have hs0 : 0 ≤ s := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hs).mono_left
      (nhdsWithin_mono pw (show Set.Ioi pw ⊆ {pw}ᶜ from
        fun x hx => Set.mem_compl_singleton_iff.2 (ne_of_gt hx)))
    apply ge_of_tendsto ht
    filter_upwards [nhdsWithin_le_nhds hbr, self_mem_nhdsWithin] with w hw (hw' : pw < w)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (vc_choice_mono hdec hw' hbr0 hw)) (sub_nonneg.2 hw'.le)
  have hD'ne : D' (pstar pw) ≠ 0 := fun h => by
    rw [h, mul_zero, add_zero] at E1
    linarith
  have hsne : s ≠ 0 := fun h => hD'ne (by rw [h] at E2; linear_combination -E2)
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsne)
  have h2 : s * (2 * D' (pstar pw) ^ 2 - D (pstar pw) * D'' (pstar pw)) = D' (pstar pw) ^ 2 := by
    linear_combination (D' (pstar pw)) * E2 - (D'' (pstar pw) * s) * E1
  have hpwc : pw - c ≠ 0 := fun h => by
    have : D (pstar pw) = 0 := by linear_combination E3 - (D' (pstar pw) * s) * h
    linarith
  have hr : (pstar pw - pw) = s * (pw - c) := mul_right_cancel₀ hD'ne
    (by linear_combination E1 - E3)
  have hden : 2 * D' (pstar pw) ^ 2 - D (pstar pw) * D'' (pstar pw) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact hD'ne (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2.symm)
  refine ⟨?_, by rw [hr, mul_div_assoc, div_self hpwc, mul_one], hspos, h2, hD'ne⟩
  have hk : 2 - D (pstar pw) * D'' (pstar pw) / D' (pstar pw) ^ 2 =
      (2 * D' (pstar pw) ^ 2 - D (pstar pw) * D'' (pstar pw)) / D' (pstar pw) ^ 2 := by
    field_simp
  rw [hk, one_div_div, eq_div_iff hden]
  linear_combination h2

/-- **Exercise 4.1** (Tirole, p. 175), linear demand: if `D''(p) = 0` (e.g. `D` linear), the
ratio of the retailer's margin to the manufacturer's margin is `1/2`. -/
theorem exercise_4_1_linear {D D' D'' pstar : ℝ → ℝ} {c pw s : ℝ}
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : HasDerivAt D' (D'' (pstar pw)) (pstar pw))
    (hbr : ∀ᶠ w in 𝓝 pw, IsRetailerChoice D (Contract.linear w) (pstar w))
    (hs : HasDerivAt pstar s pw)
    (hm : IsLocalMax (fun w => manufacturerProfit c D (Contract.linear w) (pstar w)) pw)
    (hpos : 0 < D (pstar pw)) (hD'' : D'' (pstar pw) = 0) :
    (pstar pw - pw) / (pw - c) = 1 / 2 := by
  obtain ⟨-, hr, -, h2, hD'ne⟩ := exercise_4_1 hdec hD hD' hbr hs hm hpos
  rw [hr]
  have hq : D' (pstar pw) ^ 2 ≠ 0 := pow_ne_zero 2 hD'ne
  rw [hD'', mul_zero, sub_zero] at h2
  have : (2 * s - 1) * D' (pstar pw) ^ 2 = 0 := by linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hq

/-- **Exercise 4.1** (Tirole, p. 175), convex demand: if `D''(p) > 0` the ratio exceeds `1/2`
(see `exercise_4_1_convex_counterexample` for why "convex" must be read strictly). -/
theorem exercise_4_1_convex {D D' D'' pstar : ℝ → ℝ} {c pw s : ℝ}
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : HasDerivAt D' (D'' (pstar pw)) (pstar pw))
    (hbr : ∀ᶠ w in 𝓝 pw, IsRetailerChoice D (Contract.linear w) (pstar w))
    (hs : HasDerivAt pstar s pw)
    (hm : IsLocalMax (fun w => manufacturerProfit c D (Contract.linear w) (pstar w)) pw)
    (hpos : 0 < D (pstar pw)) (hD'' : 0 < D'' (pstar pw)) :
    1 / 2 < (pstar pw - pw) / (pw - c) := by
  obtain ⟨-, hr, hspos, h2, hD'ne⟩ := exercise_4_1 hdec hD hD' hbr hs hm hpos
  rw [hr]
  have hq : 0 < D' (pstar pw) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD'ne))
  have hk := mul_pos (mul_pos hspos hpos) hD''
  nlinarith

/-- **Exercise 4.1** (Tirole, p. 175), concave demand: if `D''(p) < 0` the ratio is below
`1/2`. -/
theorem exercise_4_1_concave {D D' D'' pstar : ℝ → ℝ} {c pw s : ℝ}
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hD : ∀ x, HasDerivAt D (D' x) x)
    (hD' : HasDerivAt D' (D'' (pstar pw)) (pstar pw))
    (hbr : ∀ᶠ w in 𝓝 pw, IsRetailerChoice D (Contract.linear w) (pstar w))
    (hs : HasDerivAt pstar s pw)
    (hm : IsLocalMax (fun w => manufacturerProfit c D (Contract.linear w) (pstar w)) pw)
    (hpos : 0 < D (pstar pw)) (hD'' : D'' (pstar pw) < 0) :
    (pstar pw - pw) / (pw - c) < 1 / 2 := by
  obtain ⟨-, hr, hspos, h2, hD'ne⟩ := exercise_4_1 hdec hD hD' hbr hs hm hpos
  rw [hr]
  have hq : 0 < D' (pstar pw) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD'ne))
  have hk := mul_neg_of_pos_of_neg (mul_pos hspos hpos) hD''
  nlinarith

/-- The hypotheses of `exercise_4_1` and `exercise_4_1_linear` hold for `D(p) = 1 − p` with
`−1 < c < 1`: `p*(w) = (1 + w)/2`, `p_w = (1 + c)/2`, `s = 1/2`. -/
theorem exercise_4_1_linear_instance {c : ℝ} (hc : -1 < c) (hc1 : c < 1) :
    StrictAntiOn linearDemand (Set.Ioi 0) ∧
    (∀ x, HasDerivAt linearDemand ((fun _ => (-1 : ℝ)) x) x) ∧
    HasDerivAt (fun _ : ℝ => (-1 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) ((1 + (1 + c) / 2) / 2))
      ((1 + (1 + c) / 2) / 2) ∧
    (∀ᶠ w in 𝓝 ((1 + c) / 2),
      IsRetailerChoice linearDemand (Contract.linear w) ((fun w => (1 + w) / 2) w)) ∧
    HasDerivAt (fun w : ℝ => (1 + w) / 2) (1 / 2) ((1 + c) / 2) ∧
    IsLocalMax (fun w => manufacturerProfit c linearDemand (Contract.linear w)
      ((fun w => (1 + w) / 2) w)) ((1 + c) / 2) ∧
    0 < linearDemand ((1 + (1 + c) / 2) / 2) := by
  refine ⟨linearDemand_strictAntiOn, linearDemand_hasDerivAt, hasDerivAt_const _ _, ?_, ?_,
    Filter.Eventually.of_forall fun w => ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < (1 + c) / 2 by linarith)] with w hw
    exact (claim_4_2_2_b hw).1
  · have h := ((hasDerivAt_id' ((1 + c) / 2)).const_add 1).div_const 2
    exact h
  · simp only [manufacturerProfit_linear, linearDemand]
    nlinarith [sq_nonneg (w - (1 + c) / 2)]
  · simp only [linearDemand]
    linarith

/-- The hypotheses of `exercise_4_1` and `exercise_4_1_convex` hold for the strictly convex
demand `D(p) = e^{−p}` with `c > −1`: `p*(w) = 1 + w`, `p_w = 1 + c`, `s = 1`, ratio `1`. -/
theorem exercise_4_1_convex_instance {c : ℝ} (hc : -1 < c) :
    StrictAntiOn expDemand (Set.Ioi 0) ∧
    (∀ x, HasDerivAt expDemand ((fun y => -Real.exp (-y)) x) x) ∧
    HasDerivAt (fun y => -Real.exp (-y)) ((fun y => Real.exp (-y)) (1 + (1 + c)))
      (1 + (1 + c)) ∧
    (∀ᶠ w in 𝓝 (1 + c),
      IsRetailerChoice expDemand (Contract.linear w) ((fun w => 1 + w) w)) ∧
    HasDerivAt (fun w : ℝ => 1 + w) 1 (1 + c) ∧
    IsLocalMax (fun w => manufacturerProfit c expDemand (Contract.linear w)
      ((fun w => 1 + w) w)) (1 + c) ∧
    0 < expDemand (1 + (1 + c)) ∧ 0 < (fun y => Real.exp (-y)) (1 + (1 + c)) := by
  refine ⟨expDemand_strictAntiOn, expDemand_hasDerivAt, expDemand_hasDerivAt_deriv _, ?_,
    (hasDerivAt_id' (1 + c)).const_add 1, Filter.Eventually.of_forall fun w =>
      expDemand_manufacturer c w, Real.exp_pos _, Real.exp_pos _⟩
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 1 + c by linarith)] with w hw
  exact expDemand_choice hw

/-- **Correction to Exercise 4.1** (Tirole, p. 175). "Greater than `1/2` if the demand function
is convex" fails for demand that is convex but not strictly so at the equilibrium: the linear
demand `1 − p` is both convex and concave, yet its ratio is exactly `1/2`, neither above nor
below. -/
theorem exercise_4_1_convex_counterexample {c : ℝ} (hc1 : c < 1) :
    ConvexOn ℝ Set.univ linearDemand ∧ ConcaveOn ℝ Set.univ linearDemand ∧
    ((3 + c) / 4 - (1 + c) / 2) / ((1 + c) / 2 - c) = 1 / 2 ∧
    ¬ (1 / 2 < ((3 + c) / 4 - (1 + c) / 2) / ((1 + c) / 2 - c)) ∧
    ¬ (((3 + c) / 4 - (1 + c) / 2) / ((1 + c) / 2 - c) < 1 / 2) := by
  have hr : ((3 + c) / 4 - (1 + c) / 2) / ((1 + c) / 2 - c) = 1 / 2 := by
    rw [div_eq_iff (by linarith)]
    ring
  refine ⟨⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩,
    ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩, hr, by rw [hr]; exact lt_irrefl _,
    by rw [hr]; exact lt_irrefl _⟩
  · simp only [linearDemand, smul_eq_mul]
    apply le_of_eq
    linear_combination -hab
  · simp only [linearDemand, smul_eq_mul]
    apply le_of_eq
    linear_combination hab

end TIO.VerticalControl
