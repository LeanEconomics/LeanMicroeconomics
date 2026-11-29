import TIOMonopoly.Pricing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TIOMonopoly.PricingExercises
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MWGMarketPower.BertrandCosts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.IntermediateValue
import TIOPriceDiscrimination.ThirdDegree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complementary monopolies and sufficient vertical restraints

Tirole, §4.2.2, Exercise 4.2 and "Sufficient Vertical Restraints", pp. 176-177, with the Answer
to Exercise 4.2, pp. 198-199.

**Exercise 4.2 (complementary monopolies).** Firm `i` sets `pᵢ` at unit cost `cᵢ`, demand is
`D(p₁ + p₂)` (`cmProfit`, `IsCMBestResponse`, `IsCMNash`, `IsCMStackelberg`).
* (i) `exercise_4_2_i_profits`, `exercise_4_2_i_bestResponse`, `exercise_4_2_i`: with
  `p₁ = p_w`, `p₂ = p − p_w`, `c₂ = 0`, firm 2's best response is the retailer's choice under the
  linear price and the Stackelberg outcome with firm 1 leading is the linear-pricing equilibrium
  of §4.2.2.
* Constant elasticity `D(p) = kp^{-ε}` (`ceDemand`, `ceDemand_elasticity`), `ε > 1`, `c > 0`:
  (ii) `exercise_4_2_ii`: the integrated price is exactly `c/(1 − 1/ε)`;
  (iii) `exercise_4_2_iii_follower`, `exercise_4_2_iii`, `exercise_4_2_iii_price`,
  `exercise_4_2_iii_magnified`: the Stackelberg outcome is unique with total price
  `c/(1 − 1/ε)²`;
  (iv) `exercise_4_2_iv`, `exercise_4_2_iv_price`, `exercise_4_2_iv_none`: a Nash equilibrium
  exists iff `ε > 2`, it is unique, with total price `c/(1 − 2/ε)`;
  `exercise_4_2_iv_comparison` (prices and Lerner indices strictly increase from integration
  to Stackelberg to Nash), `exercise_4_2_iv_interpret` (the hint: at the Nash price of firm 1,
  a small cut raises the leader's profit).

**Sufficient restraints.** `claim_4_2_2_i` (franchise fee `p_w = c`, `A = Πᵐ`),
`footnote_4_12_demand`, `footnote_4_12_cost` (risk reduction from a higher wholesale price),
`claim_4_2_2_k` (RPM), `claim_4_2_2_l` (price ceiling, quantity forcing), `claim_4_2_2_m` and
`claim_4_2_2_m_instance` (a price floor is not sufficient), `claim_4_2_2_n` and
`claim_4_2_2_n_instance` (welfare rises).

**Departures.** Prices are positive, as in Tirole Ch 1. In Exercise 4.2 a firm's best response
ranges over own prices giving a positive composite price, and the Stackelberg leader over prices
`p₁ > −c₂` (where firm 2 has a best response: `exercise_4_2_iii_follower`). "RPM", "price
ceiling", "price floor" are combined with a linear price and no fee, as in the text. Footnote 12
is proved as a statement about the spread of the retailer's profit (or retail cost) between any
two states.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### Exercise 4.2: complementary monopolies -/

/-- Firm `i`'s profit when it charges `pᵢ` at unit cost `cᵢ` and the other firm charges `pⱼ`
for the perfect complement: `(pᵢ − cᵢ)D(pᵢ + pⱼ)` (Tirole, Exercise 4.2, p. 176). -/
def cmProfit (D : ℝ → ℝ) (ci pi pj : ℝ) : ℝ := (pi - ci) * D (pi + pj)

/-- `pi` is firm `i`'s best response to `pj`: the composite price is positive and `pi`
maximises firm `i`'s profit over own prices with positive composite price (Tirole,
Exercise 4.2 (iii)-(iv), p. 176). -/
def IsCMBestResponse (D : ℝ → ℝ) (ci pj pi : ℝ) : Prop :=
  0 < pi + pj ∧ ∀ x, 0 < x + pj → cmProfit D ci x pj ≤ cmProfit D ci pi pj

/-- Simultaneous (Nash) price choice (Tirole, Exercise 4.2 (iv), p. 176). -/
def IsCMNash (D : ℝ → ℝ) (c1 c2 p1 p2 : ℝ) : Prop :=
  IsCMBestResponse D c1 p2 p1 ∧ IsCMBestResponse D c2 p1 p2

/-- Firm 1 moves first anticipating firm 2's response `br` (Tirole, Exercise 4.2 (iii),
p. 176): `br p₁` is a best response of firm 2 whenever `p₁ + c₂ > 0`, and `p₁` maximises
firm 1's profit over such prices. -/
def IsCMStackelberg (D : ℝ → ℝ) (c1 c2 : ℝ) (br : ℝ → ℝ) (p1 : ℝ) : Prop :=
  (∀ x, 0 < x + c2 → IsCMBestResponse D c2 x (br x)) ∧ 0 < p1 + c2 ∧
    ∀ x, 0 < x + c2 → cmProfit D c1 x (br x) ≤ cmProfit D c1 p1 (br p1)

/-- **Exercise 4.2 (i)** (Tirole, p. 176; Answer, p. 198). With firm 1 the manufacturer
(`p₁ = p_w`, `c₁ = c`) and firm 2 the retailer (`p₂ = p − p_w`, no retail cost `c₂ = 0`), the
firms' profits are the manufacturer's and retailer's profits under the linear price `p_w`. -/
theorem exercise_4_2_i_profits (D : ℝ → ℝ) (c pw p : ℝ) :
    cmProfit D c pw (p - pw) = manufacturerProfit c D (Contract.linear pw) p ∧
    cmProfit D 0 (p - pw) pw = retailerProfit D (Contract.linear pw) p := by
  rw [manufacturerProfit_linear, retailerProfit_linear]
  constructor
  · simp only [cmProfit, add_sub_cancel]
  · simp only [cmProfit, sub_add_cancel, sub_zero]

/-- **Exercise 4.2 (i)** (Tirole, p. 176). Firm 2's (the retailer's) best response `p₂` to
`p₁ = p_w` is exactly the retailer's choice of the retail price `p₂ + p_w` under the linear
price `p_w`. -/
theorem exercise_4_2_i_bestResponse {D : ℝ → ℝ} {pw p2 : ℝ} :
    IsCMBestResponse D 0 pw p2 ↔ IsRetailerChoice D (Contract.linear pw) (p2 + pw) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, Set.mem_univ _, fun x hx _ => ?_⟩
    have hx' : (0 : ℝ) < x := hx
    have := h (x - pw) (by rw [sub_add_cancel]; exact hx')
    simp only [cmProfit, sub_zero, sub_add_cancel] at this
    rw [retailerProfit_linear, retailerProfit_linear, add_sub_cancel_right]
    exact this
  · rintro ⟨h0, -, h⟩
    refine ⟨h0, fun x hx => ?_⟩
    have := h (x + pw) hx (Set.mem_univ _)
    rw [retailerProfit_linear, retailerProfit_linear, add_sub_cancel_right,
      add_sub_cancel_right] at this
    simp only [cmProfit, sub_zero]
    exact this

/-- **Exercise 4.2 (i)** (Tirole, p. 176; Answer, p. 198). The manufacturer-retailer model of
§4.2.2 is the complementary-monopoly model with `p₁ = p_w`, `p₂ = p − p_w`, `c₁ = c`, `c₂ = 0`:
firm 1 leading as a Stackelberg leader against firm 2's response `p₂ = br(p_w) − p_w` is
exactly the linear-pricing equilibrium (`IsLinearPricingEqm`) with retail price `br(p_w)`. -/
theorem exercise_4_2_i {c : ℝ} {D br : ℝ → ℝ} {pw : ℝ} :
    IsCMStackelberg D c 0 (fun x => br x - x) pw ↔ IsLinearPricingEqm c D br pw := by
  have hb : ∀ x, IsCMBestResponse D 0 x (br x - x) ↔
      IsRetailerChoice D (Contract.linear x) (br x) := fun x => by
    rw [exercise_4_2_i_bestResponse, sub_add_cancel]
  have hm : ∀ x, cmProfit D c x (br x - x) = manufacturerProfit c D (Contract.linear x) (br x) :=
    fun x => (exercise_4_2_i_profits D c x (br x)).1
  simp only [IsCMStackelberg, IsLinearPricingEqm, add_zero, hb, hm]

/-! #### Constant elasticity -/

/-- The constant-elasticity demand `D(p) = k p^{-ε}` (Tirole, Exercise 4.2, p. 176). -/
noncomputable def ceDemand (k ε : ℝ) : ℝ → ℝ := fun p => k * p ^ (-ε)

/-- The demand `kp^{-ε}` has elasticity `ε = −D'p/D` at every positive price (Tirole Ch 1's
`elasticity`). -/
theorem ceDemand_elasticity {k ε p : ℝ} (hk : 0 < k) (hp : 0 < p) :
    HasDerivAt (ceDemand k ε) (k * (-ε * p ^ (-ε - 1))) p ∧
      Monopoly.elasticity (k * (-ε * p ^ (-ε - 1))) (ceDemand k ε p) p = ε :=
  ⟨Monopoly.hasDerivAt_constElast hp, Monopoly.elasticity_constElast hk hp⟩

/-- `a/(1 − 1/ε) = aε/(ε − 1)`. -/
theorem ce_markup {a ε : ℝ} (hε : 1 < ε) : a / (1 - 1 / ε) = a * ε / (ε - 1) := by
  have h0 : ε ≠ 0 := by linarith
  rw [one_sub_div h0, div_div_eq_mul_div]

/-- First-order condition: a maximiser `p > 0` of `(x − a)kx^{-ε}` satisfies
`p(ε − 1) = εa`. -/
theorem ce_foc {k ε a p : ℝ} (hk : 0 < k) (hp : 0 < p)
    (hmax : ∀ x, 0 < x → (x - a) * ceDemand k ε x ≤ (p - a) * ceDemand k ε p) :
    p * (ε - 1) = ε * a := by
  have hloc : IsLocalMax (fun x => (x - a) * ceDemand k ε x) p := by
    filter_upwards [Ioi_mem_nhds hp] with x hx using hmax x hx
  have hd : HasDerivAt (fun x => (x - a) * ceDemand k ε x)
      (1 * ceDemand k ε p + (p - a) * (k * (-ε * p ^ (-ε - 1)))) p :=
    ((hasDerivAt_id' p).sub_const a).mul (Monopoly.hasDerivAt_constElast hp)
  have h0 := hloc.hasDerivAt_eq_zero hd
  have hX : 0 < p ^ (-ε) := Real.rpow_pos_of_pos hp _
  simp only [ceDemand] at h0
  rw [Real.rpow_sub_one hp.ne'] at h0
  have e : k * p ^ (-ε) * (p - ε * (p - a)) =
      p * (1 * (k * p ^ (-ε)) + (p - a) * (k * (-ε * (p ^ (-ε) / p)))) := by
    field_simp
    ring
  rw [h0, mul_zero] at e
  have hkX : k * p ^ (-ε) ≠ 0 := (mul_pos hk hX).ne'
  have := (mul_eq_zero.1 e).resolve_left hkX
  linarith

/-- The profit `(x − a)kx^{-ε}` (`k > 0`, `ε > 1`) has a maximiser over `x > 0` iff `a > 0`, and
it is then exactly `a/(1 − 1/ε)` (Tirole Ch 1; existence from `Monopoly.cePm_isMonopolyPrice`,
uniqueness from the first-order condition). -/
theorem ce_isMax_iff {k ε a p : ℝ} (hk : 0 < k) (hε : 1 < ε) :
    (0 < p ∧ ∀ x, 0 < x → (x - a) * ceDemand k ε x ≤ (p - a) * ceDemand k ε p) ↔
      0 < a ∧ p = a / (1 - 1 / ε) := by
  rw [ce_markup hε]
  constructor
  · rintro ⟨hp, hmax⟩
    have h := ce_foc hk hp hmax
    have ha : 0 < a := by
      have : 0 < ε * a := by rw [← h]; exact mul_pos hp (by linarith)
      exact pos_of_mul_pos_right this (by linarith)
    refine ⟨ha, ?_⟩
    rw [eq_div_iff (by linarith)]
    linarith
  · rintro ⟨ha, rfl⟩
    obtain ⟨h0, h⟩ := Monopoly.cePm_isMonopolyPrice hε ha
    refine ⟨h0, fun x hx => ?_⟩
    have := mul_le_mul_of_nonneg_left (h x hx) hk.le
    calc (x - a) * ceDemand k ε x = k * ((x - a) * x ^ (-ε)) := by simp only [ceDemand]; ring
      _ ≤ k * ((Monopoly.cePm ε a - a) * Monopoly.cePm ε a ^ (-ε)) := this
      _ = (a * ε / (ε - 1) - a) * ceDemand k ε (a * ε / (ε - 1)) := by
          simp only [ceDemand, Monopoly.cePm]; ring

/-- **Exercise 4.2 (ii)** (Tirole, p. 176; Answer, p. 198). With constant elasticity `ε > 1` and
`c = c₁ + c₂ > 0`, the horizontally integrated price is exactly `p = c/(1 − 1/ε)`. -/
theorem exercise_4_2_ii {k ε c p : ℝ} (hk : 0 < k) (hε : 1 < ε) (hc : 0 < c) :
    IsIntegratedPrice c (ceDemand k ε) p ↔ p = c / (1 - 1 / ε) := by
  have e : ∀ x, Monopoly.priceProfit (ceDemand k ε) (fun q => c * q) x =
      (x - c) * ceDemand k ε x := fun x => (aggregateProfit_eq_priceProfit c _ x).symm
  unfold IsIntegratedPrice Monopoly.IsMonopolyPrice
  simp only [e]
  rw [ce_isMax_iff hk hε]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-- Firm 2's reaction `p₂ = (p₁ + c₂)/(1 − 1/ε) − p₁` (Tirole, Answer 4.2 (iii), p. 199). -/
noncomputable def ceFollower (ε c2 x : ℝ) : ℝ := (x + c2) / (1 - 1 / ε) - x

/-- Firm `i`'s best response, in terms of the composite price `y`: it maximises
`(y − (pⱼ + cᵢ))D(y)`, as if it had marginal cost `pⱼ + cᵢ` (Tirole, Answer 4.2 (iii),
p. 198). -/
theorem cm_bestResponse_iff {D : ℝ → ℝ} {ci pj pi : ℝ} :
    IsCMBestResponse D ci pj pi ↔
      0 < pi + pj ∧ ∀ y, 0 < y → (y - (pj + ci)) * D y ≤ (pi + pj - (pj + ci)) * D (pi + pj) := by
  have e : ∀ x, cmProfit D ci x pj = (x + pj - (pj + ci)) * D (x + pj) := fun x => by
    simp only [cmProfit]
    ring
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun y hy => ?_⟩
    have := h (y - pj) (by rwa [sub_add_cancel])
    rw [e, e, sub_add_cancel] at this
    exact this
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun x hx => by rw [e, e]; exact h _ hx⟩

/-- With constant elasticity, firm `i`'s best response to `pⱼ` exists iff `pⱼ + cᵢ > 0`, and is
then the unique price with composite price `(pⱼ + cᵢ)/(1 − 1/ε)`. -/
theorem ce_bestResponse_iff {k ε ci pj pi : ℝ} (hk : 0 < k) (hε : 1 < ε) :
    IsCMBestResponse (ceDemand k ε) ci pj pi ↔
      0 < pj + ci ∧ pi + pj = (pj + ci) / (1 - 1 / ε) := by
  rw [cm_bestResponse_iff, ce_isMax_iff hk hε]

/-- **Exercise 4.2 (iii)** (Tirole, p. 176; Answer, pp. 198-199), the follower: firm 2's best
response to `p₁` exists iff `p₁ + c₂ > 0` and is then exactly `ceFollower ε c₂ p₁`, i.e. the
composite price is `(p₁ + c₂)/(1 − 1/ε)`. -/
theorem exercise_4_2_iii_follower {k ε c2 x y : ℝ} (hk : 0 < k) (hε : 1 < ε) :
    IsCMBestResponse (ceDemand k ε) c2 x y ↔ 0 < x + c2 ∧ y = ceFollower ε c2 x := by
  rw [ce_bestResponse_iff hk hε, ceFollower]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, by rw [h]; ring⟩

/-- **Exercise 4.2 (iii)** (Answer, p. 199): `p' ≡ dp/dp₁ = 1/(1 − 1/ε) > 1`; an increase in the
first price is magnified by the second distortion. -/
theorem exercise_4_2_iii_magnified {ε c2 : ℝ} (hε : 1 < ε) (x : ℝ) :
    HasDerivAt (fun x => x + ceFollower ε c2 x) (1 / (1 - 1 / ε)) x ∧ 1 < 1 / (1 - 1 / ε) := by
  have hr0 : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := (div_lt_one (by linarith)).2 hε
    linarith
  have hfun : (fun x => x + ceFollower ε c2 x) = fun x => (x + c2) / (1 - 1 / ε) := by
    funext x
    simp only [ceFollower]
    ring
  refine ⟨?_, (one_lt_div hr0).2 (by have : 0 < 1 / ε := (by positivity); linarith)⟩
  rw [hfun]
  exact ((hasDerivAt_id' x).add_const c2).div_const (1 - 1 / ε)

/-- The leader's profit against the follower's reaction is a constant-elasticity profit in the
variable `y = p₁ + c₂`, with marginal cost `c = c₁ + c₂` and scale `k(1 − 1/ε)^{ε}`. -/
theorem ce_leader_payoff {k ε c1 c2 x : ℝ} (hε : 1 < ε) (hx : 0 < x + c2) :
    cmProfit (ceDemand k ε) c1 x (ceFollower ε c2 x) =
      (x + c2 - (c1 + c2)) * ceDemand (k * (1 - 1 / ε)⁻¹ ^ (-ε)) ε (x + c2) := by
  have hr : 0 < (1 - 1 / ε)⁻¹ := by
    have : 1 / ε < 1 := (div_lt_one (by linarith)).2 hε
    exact inv_pos.2 (by linarith)
  have e1 : x + ceFollower ε c2 x = (x + c2) * (1 - 1 / ε)⁻¹ := by
    simp only [ceFollower]
    rw [div_eq_mul_inv]
    ring
  simp only [cmProfit, ceDemand]
  rw [e1, Real.mul_rpow hx.le hr.le]
  ring

/-- **Exercise 4.2 (iii)** (Tirole, p. 176; Answer, p. 199). With constant elasticity `ε > 1`
and `c = c₁ + c₂ > 0`, `(br, p₁)` is a Stackelberg outcome with firm 1 leading iff firm 2 plays
its reaction `ceFollower` and `p₁ = c/(1 − 1/ε) − c₂`; the outcome exists and is unique. -/
theorem exercise_4_2_iii {k ε c1 c2 : ℝ} (hk : 0 < k) (hε : 1 < ε) (hc : 0 < c1 + c2)
    {br : ℝ → ℝ} {p1 : ℝ} :
    IsCMStackelberg (ceDemand k ε) c1 c2 br p1 ↔
      (∀ x, 0 < x + c2 → br x = ceFollower ε c2 x) ∧ p1 = (c1 + c2) / (1 - 1 / ε) - c2 := by
  have hr : 0 < (1 - 1 / ε)⁻¹ := by
    have : 1 / ε < 1 := (div_lt_one (by linarith)).2 hε
    exact inv_pos.2 (by linarith)
  have hk' : 0 < k * (1 - 1 / ε)⁻¹ ^ (-ε) := mul_pos hk (Real.rpow_pos_of_pos hr _)
  have hF : ∀ x, 0 < x + c2 → IsCMBestResponse (ceDemand k ε) c2 x (ceFollower ε c2 x) :=
    fun x hx => (exercise_4_2_iii_follower hk hε).2 ⟨hx, rfl⟩
  -- the leader's problem in the variable `y = p₁ + c₂`
  have hL : ∀ q, (0 < q + c2 ∧ ∀ x, 0 < x + c2 →
      cmProfit (ceDemand k ε) c1 x (ceFollower ε c2 x) ≤
        cmProfit (ceDemand k ε) c1 q (ceFollower ε c2 q)) ↔
      q = (c1 + c2) / (1 - 1 / ε) - c2 := fun q => by
    have key : (0 < q + c2 ∧ ∀ y, 0 < y → (y - (c1 + c2)) *
        ceDemand (k * (1 - 1 / ε)⁻¹ ^ (-ε)) ε y ≤
          (q + c2 - (c1 + c2)) * ceDemand (k * (1 - 1 / ε)⁻¹ ^ (-ε)) ε (q + c2)) ↔
        q = (c1 + c2) / (1 - 1 / ε) - c2 := by
      rw [ce_isMax_iff hk' hε]
      constructor
      · rintro ⟨-, h⟩
        linarith
      · intro h
        exact ⟨hc, by linarith⟩
    rw [← key]
    constructor
    · rintro ⟨hq, h⟩
      refine ⟨hq, fun y hy => ?_⟩
      have h1 := h (y - c2) (by rwa [sub_add_cancel])
      rw [ce_leader_payoff hε (by rwa [sub_add_cancel]), ce_leader_payoff hε hq,
        sub_add_cancel] at h1
      exact h1
    · rintro ⟨hq, h⟩
      refine ⟨hq, fun x hx => ?_⟩
      rw [ce_leader_payoff hε hx, ce_leader_payoff hε hq]
      exact h _ hx
  constructor
  · rintro ⟨hbr, hp1, hopt⟩
    have hbrF : ∀ x, 0 < x + c2 → br x = ceFollower ε c2 x := fun x hx =>
      ((exercise_4_2_iii_follower hk hε).1 (hbr x hx)).2
    refine ⟨hbrF, (hL p1).1 ⟨hp1, fun x hx => ?_⟩⟩
    have := hopt x hx
    rwa [hbrF x hx, hbrF p1 hp1] at this
  · rintro ⟨hbrF, hp1⟩
    obtain ⟨hq, hopt⟩ := (hL p1).2 hp1
    refine ⟨fun x hx => by rw [hbrF x hx]; exact hF x hx, hq, fun x hx => ?_⟩
    rw [hbrF x hx, hbrF p1 hq]
    exact hopt x hx

/-- **Exercise 4.2 (iii)** (Tirole, p. 176). In the Stackelberg outcome the composite price is
`p = c/(1 − 1/ε)²`. -/
theorem exercise_4_2_iii_price {k ε c1 c2 : ℝ} (hk : 0 < k) (hε : 1 < ε) (hc : 0 < c1 + c2)
    {br : ℝ → ℝ} {p1 : ℝ} (h : IsCMStackelberg (ceDemand k ε) c1 c2 br p1) :
    p1 + br p1 = (c1 + c2) / (1 - 1 / ε) ^ 2 := by
  obtain ⟨hbr, hp1⟩ := (exercise_4_2_iii hk hε hc).1 h
  have hq : 0 < p1 + c2 := h.2.1
  rw [hbr p1 hq, ceFollower, hp1, sub_add_cancel, add_sub_cancel, div_div, ← sq]

/-- **Exercise 4.2 (iv)** (Tirole, p. 176; Answer, p. 199). With constant elasticity `ε > 1`
and `c = c₁ + c₂ > 0`, `(p₁, p₂)` is a Nash equilibrium iff `ε > 2` and
`pᵢ = c(1 − 1/ε)/(1 − 2/ε) − cⱼ`. -/
theorem exercise_4_2_iv {k ε c1 c2 p1 p2 : ℝ} (hk : 0 < k) (hε : 1 < ε) (hc : 0 < c1 + c2) :
    IsCMNash (ceDemand k ε) c1 c2 p1 p2 ↔
      2 < ε ∧ p1 = (c1 + c2) / (1 - 2 / ε) * (1 - 1 / ε) - c2 ∧
        p2 = (c1 + c2) / (1 - 2 / ε) * (1 - 1 / ε) - c1 := by
  have hr0 : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := (div_lt_one (by linarith)).2 hε
    linarith
  have hε0 : (0 : ℝ) < ε := by linarith
  unfold IsCMNash
  rw [ce_bestResponse_iff hk hε, ce_bestResponse_iff hk hε]
  constructor
  · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
    rw [eq_div_iff hr0.ne'] at e1 e2
    have hP : 0 < p1 + p2 := by
      have : 0 < (p1 + p2) * (1 - 1 / ε) := by rw [e1]; exact h1
      exact pos_of_mul_pos_left this hr0.le
    have hsum : (p1 + p2) * (1 - 2 / ε) = c1 + c2 := by linear_combination e1 + e2
    have h2ε : 2 < ε := by
      by_contra hcon
      push Not at hcon
      have : 1 - 2 / ε ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hε0]
        linarith
      nlinarith
    have hq : 0 < 1 - 2 / ε := by
      rw [sub_pos, div_lt_one hε0]
      exact h2ε
    have hPeq : p1 + p2 = (c1 + c2) / (1 - 2 / ε) := by
      rw [eq_div_iff hq.ne']
      exact hsum
    refine ⟨h2ε, ?_, ?_⟩
    · linear_combination (-1 : ℝ) * e2 + (1 - 1 / ε) * hPeq
    · linear_combination (-1 : ℝ) * e1 + (1 - 1 / ε) * hPeq
  · rintro ⟨h2ε, rfl, rfl⟩
    have hq : 0 < 1 - 2 / ε := by
      rw [sub_pos, div_lt_one hε0]
      exact h2ε
    set Q := (c1 + c2) / (1 - 2 / ε) with hQdef
    have hQ : Q * (1 - 2 / ε) = c1 + c2 := div_mul_cancel₀ _ hq.ne'
    have hQpos : 0 < Q := div_pos hc hq
    have hsum : Q * (1 - 1 / ε) - c2 + (Q * (1 - 1 / ε) - c1) = Q := by linear_combination hQ
    refine ⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩
    · rw [show Q * (1 - 1 / ε) - c1 + c1 = Q * (1 - 1 / ε) by ring,
        mul_div_cancel_right₀ _ hr0.ne', hsum]
    · rw [show Q * (1 - 1 / ε) - c2 + c2 = Q * (1 - 1 / ε) by ring,
        mul_div_cancel_right₀ _ hr0.ne', add_comm, hsum]

/-- **Exercise 4.2 (iv)** (Tirole, p. 176; Answer, p. 199). In the Nash equilibrium the
composite price is `p = c/(1 − 2/ε)`. -/
theorem exercise_4_2_iv_price {k ε c1 c2 p1 p2 : ℝ} (hk : 0 < k) (hε : 1 < ε)
    (hc : 0 < c1 + c2) (h : IsCMNash (ceDemand k ε) c1 c2 p1 p2) :
    p1 + p2 = (c1 + c2) / (1 - 2 / ε) := by
  obtain ⟨h2ε, rfl, rfl⟩ := (exercise_4_2_iv hk hε hc).1 h
  have hq : 0 < 1 - 2 / ε := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact h2ε
  have hQ : (c1 + c2) / (1 - 2 / ε) * (1 - 2 / ε) = c1 + c2 := div_mul_cancel₀ _ hq.ne'
  linear_combination hQ

/-- **Exercise 4.2 (iv)** (Tirole, p. 176: "needs `ε > 2`"). For `1 < ε ≤ 2` there is no Nash
equilibrium. -/
theorem exercise_4_2_iv_none {k ε c1 c2 : ℝ} (hk : 0 < k) (hε : 1 < ε) (hε2 : ε ≤ 2)
    (hc : 0 < c1 + c2) (p1 p2 : ℝ) : ¬ IsCMNash (ceDemand k ε) c1 c2 p1 p2 := fun h =>
  absurd ((exercise_4_2_iv hk hε hc).1 h).1 (not_lt.2 hε2)

/-- **Exercise 4.2 (iii)-(iv)** (Tirole, p. 176; Answer, p. 199: "Note that
`p > c/(1 − 1/ε)²`"). For `ε > 2`, `c > 0`, the integrated, Stackelberg and Nash prices are
strictly increasing, and so are their Lerner indices `1/ε < 1 − (1 − 1/ε)² < 2/ε`. -/
theorem exercise_4_2_iv_comparison {ε c : ℝ} (hε : 2 < ε) (hc : 0 < c) :
    c / (1 - 1 / ε) < c / (1 - 1 / ε) ^ 2 ∧ c / (1 - 1 / ε) ^ 2 < c / (1 - 2 / ε) ∧
    (c / (1 - 1 / ε) - c) / (c / (1 - 1 / ε)) = 1 / ε ∧
    (c / (1 - 1 / ε) ^ 2 - c) / (c / (1 - 1 / ε) ^ 2) = 1 - (1 - 1 / ε) ^ 2 ∧
    (c / (1 - 2 / ε) - c) / (c / (1 - 2 / ε)) = 2 / ε ∧
    1 / ε < 1 - (1 - 1 / ε) ^ 2 ∧ 1 - (1 - 1 / ε) ^ 2 < 2 / ε := by
  have hε0 : (0 : ℝ) < ε := by linarith
  have hr0 : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := (div_lt_one hε0).2 (by linarith)
    linarith
  have h1ε : 0 < 1 / ε := by positivity
  have hr1 : 1 - 1 / ε < 1 := by linarith
  have hne0 : ε ≠ 0 := hε0.ne'
  have hne1 : ε - 1 ≠ 0 := (by linarith : (0 : ℝ) < ε - 1).ne'
  have hne2 : ε - 2 ≠ 0 := (by linarith : (0 : ℝ) < ε - 2).ne'
  have hcne : c ≠ 0 := hc.ne'
  have hq : 0 < 1 - 2 / ε := by rw [sub_pos, div_lt_one hε0]; exact hε
  have hq' : 1 - 2 / ε = 2 * (1 - 1 / ε) - 1 := by ring
  have hr2 : 0 < (1 - 1 / ε) ^ 2 := by positivity
  have hrr : (1 - 1 / ε) ^ 2 < 1 - 1 / ε := by nlinarith
  have hsq : 1 - 2 / ε < (1 - 1 / ε) ^ 2 := by
    rw [hq']; nlinarith [sq_pos_of_pos (show 0 < 1 - (1 - 1 / ε) by linarith)]
  refine ⟨div_lt_div_of_pos_left hc hr2 hrr, div_lt_div_of_pos_left hc hq hsq, ?_, ?_, ?_,
    ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · field_simp
    ring
  · have : 1 / ε = 1 - (1 - 1 / ε) := by ring
    rw [this]
    linarith
  · have : 2 / ε = 1 - (2 * (1 - 1 / ε) - 1) := by ring
    rw [this, ← hq']
    linarith

/-- **Exercise 4.2 (iv), interpretation** (Tirole, p. 176, hint; Answer, p. 199). Start from the
simultaneous-choice equilibrium price `p₁ᴺ` of firm 1 and let firm 1 lead. Its profit against
firm 2's reaction has a strictly negative derivative at `p₁ᴺ` (a small price decrease is
profitable: it lowers firm 2's price and raises demand, while the direct effect is of second
order), and `p₁ᴺ` earns strictly less than the Stackelberg price. -/
theorem exercise_4_2_iv_interpret {k ε c1 c2 p1 p2 : ℝ} (hk : 0 < k) (hε : 1 < ε)
    (hc : 0 < c1 + c2) (hN : IsCMNash (ceDemand k ε) c1 c2 p1 p2) :
    (∃ d, d < 0 ∧
      HasDerivAt (fun x => cmProfit (ceDemand k ε) c1 x (ceFollower ε c2 x)) d p1) ∧
    cmProfit (ceDemand k ε) c1 p1 (ceFollower ε c2 p1) <
      cmProfit (ceDemand k ε) c1 ((c1 + c2) / (1 - 1 / ε) - c2)
        (ceFollower ε c2 ((c1 + c2) / (1 - 1 / ε) - c2)) := by
  obtain ⟨h2ε, hp1, -⟩ := (exercise_4_2_iv hk hε hc).1 hN
  have hε0 : (0 : ℝ) < ε := by linarith
  have hq : 0 < 1 - 2 / ε := by rw [sub_pos, div_lt_one hε0]; exact h2ε
  have hr0 : 0 < 1 - 1 / ε := by
    have : 1 / ε < 1 := (div_lt_one hε0).2 hε
    linarith
  set c := c1 + c2 with hcdef
  set y := p1 + c2 with hydef
  have hne0 : ε ≠ 0 := hε0.ne'
  have hne2 : ε - 2 ≠ 0 := (by linarith : (0 : ℝ) < ε - 2).ne'
  have hne1 : ε - 1 ≠ 0 := (by linarith : (0 : ℝ) < ε - 1).ne'
  have hy : y * (ε - 2) = c * (ε - 1) := by
    rw [hydef, hp1, sub_add_cancel, one_sub_div hne0, one_sub_div hne0]
    field_simp
  have hypos : 0 < y := by
    have : 0 < y * (ε - 2) := by rw [hy]; exact mul_pos hc (by linarith)
    exact pos_of_mul_pos_left this (by linarith)
  have hsign : ε * c - (ε - 1) * y < 0 := by
    have e : (ε * c - (ε - 1) * y) * (ε - 2) = -c := by linear_combination (-(ε - 1)) * hy
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hcon (show (0 : ℝ) ≤ ε - 2 by linarith)]
  set k' := k * (1 - 1 / ε)⁻¹ ^ (-ε) with hk'def
  have hk' : 0 < k' := mul_pos hk (Real.rpow_pos_of_pos (inv_pos.2 hr0) _)
  -- the leader's profit near `p₁` is `g(x) = (x + c₂ − c)k'(x + c₂)^{-ε}`
  have hg : HasDerivAt (fun x => (x + c2 - c) * ceDemand k' ε (x + c2))
      (1 * ceDemand k' ε y + (y - c) * (k' * (-ε * y ^ (-ε - 1)) * 1)) p1 := by
    have h1 : HasDerivAt (ceDemand k' ε) (k' * (-ε * y ^ (-ε - 1))) y :=
      Monopoly.hasDerivAt_constElast hypos
    have hadd : HasDerivAt (fun x => x + c2) 1 p1 := (hasDerivAt_id' p1).add_const c2
    have hcomp := h1.comp p1 hadd
    exact (hadd.sub_const c).mul hcomp
  have hev : (fun x => cmProfit (ceDemand k ε) c1 x (ceFollower ε c2 x)) =ᶠ[𝓝 p1]
      fun x => (x + c2 - c) * ceDemand k' ε (x + c2) := by
    have : ∀ᶠ x in 𝓝 p1, 0 < x + c2 :=
      (continuous_id.add continuous_const).continuousAt.eventually (Ioi_mem_nhds hypos)
    filter_upwards [this] with x hx using ce_leader_payoff hε hx
  refine ⟨⟨_, ?_, hg.congr_of_eventuallyEq hev⟩, ?_⟩
  · have hY : 0 < y ^ (-ε) := Real.rpow_pos_of_pos hypos _
    have hpow : y ^ (-ε - 1) = y ^ (-ε) / y := Real.rpow_sub_one hypos.ne' _
    have e : (1 * ceDemand k' ε y + (y - c) * (k' * (-ε * y ^ (-ε - 1)) * 1)) * y =
        k' * y ^ (-ε) * (ε * c - (ε - 1) * y) := by
      simp only [ceDemand]
      rw [hpow]
      field_simp
      ring
    have hneg : (1 * ceDemand k' ε y + (y - c) * (k' * (-ε * y ^ (-ε - 1)) * 1)) * y < 0 := by
      rw [e]
      exact mul_neg_of_pos_of_neg (mul_pos hk' hY) hsign
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hcon hypos.le]
  · -- the Stackelberg price is the unique maximiser, and `p₁ ≠` it
    have hS := (exercise_4_2_iii (br := ceFollower ε c2) hk hε hc).2 ⟨fun _ _ => rfl, rfl⟩
    have hle := hS.2.2 p1 hypos
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hS' : IsCMStackelberg (ceDemand k ε) c1 c2 (ceFollower ε c2) p1 :=
        ⟨hS.1, hypos, fun x hx => by rw [h]; exact hS.2.2 x hx⟩
      have hp := ((exercise_4_2_iii hk hε hc).1 hS').2
      -- then `y = c/(1 − 1/ε)`, so `εc − (ε − 1)y = 0`
      have : y * (ε - 1) = ε * c := by
        rw [hydef, hp, sub_add_cancel, ce_markup hε]
        field_simp
        exact hcdef.symm
      linarith

/-! ### Sufficient vertical restraints (§4.2.2, pp. 176-177) -/

/-- **Claim** (Tirole, §4.2.2, p. 176). Franchise fee: with the two-part tariff
`T(q) = A + p_w q` and `p_w = c`, the retailer maximises `(p − c)D(p) − A` and so chooses
exactly the integrated price `pᵐ`, earning `Πᵐ − A`; with `A = Πᵐ` the manufacturer
appropriates the vertical structure's whole profit and franchise contracts are sufficient. -/
theorem claim_4_2_2_i {c : ℝ} {D : ℝ → ℝ} {pm : ℝ} (hpm : IsIntegratedPrice c D pm) :
    (∀ A p, retailerProfit D (Contract.franchise A c) p = aggregateProfit c D p - A) ∧
    (∀ A p, IsRetailerChoice D (Contract.franchise A c) p ↔ IsIntegratedPrice c D p) ∧
    retailerProfit D (Contract.franchise (aggregateProfit c D pm) c) pm = 0 ∧
    manufacturerProfit c D (Contract.franchise (aggregateProfit c D pm) c) pm =
      aggregateProfit c D pm ∧
    IsSufficient c D franchiseClass := by
  have hK : ∀ A, Contract.franchise A c = (Contract.linear c).addFee A := fun _ => rfl
  have hR : ∀ A p, retailerProfit D (Contract.franchise A c) p = aggregateProfit c D p - A :=
    fun A p => by
      rw [hK, retailerProfit_addFee, retailerProfit_linear]
      rfl
  refine ⟨hR, fun A p => ?_, by rw [hR, sub_self], ?_, franchiseClass_isSufficient hpm⟩
  · rw [hK, isRetailerChoice_addFee, ← isIntegratedPrice_iff]
  · rw [hK, manufacturerProfit_addFee, manufacturerProfit_linear, sub_self, zero_mul, zero_add]

/-- **Footnote 12** (Tirole, p. 176), demand uncertainty. Let demand `D_θ` depend on a state
`θ`. At a given retail price `p`, the difference of the retailer's profit under the franchise
contract `(A, p_w)` between any two states is `(p − p_w)(D_θ(p) − D_θ'(p))`; its size decreases
as `p_w` rises towards `p` (his margin per unit sold decreases with `p_w`), so a higher
wholesale price leaves the retailer less risk. -/
theorem footnote_4_12_demand {Θ : Type*} (D : Θ → ℝ → ℝ) (A p : ℝ) (θ θ' : Θ) {w₁ w₂ : ℝ}
    (hw : w₁ ≤ w₂) (hwp : w₂ ≤ p) :
    retailerProfit (D θ) (Contract.franchise A w₂) p -
        retailerProfit (D θ') (Contract.franchise A w₂) p = (p - w₂) * (D θ p - D θ' p) ∧
    |retailerProfit (D θ) (Contract.franchise A w₂) p -
        retailerProfit (D θ') (Contract.franchise A w₂) p| ≤
      |retailerProfit (D θ) (Contract.franchise A w₁) p -
        retailerProfit (D θ') (Contract.franchise A w₁) p| := by
  have e : ∀ w, retailerProfit (D θ) (Contract.franchise A w) p -
      retailerProfit (D θ') (Contract.franchise A w) p = (p - w) * (D θ p - D θ' p) := fun w => by
    simp only [retailerProfit, Contract.franchise, Contract.nonlinear]
    ring
  refine ⟨e w₂, ?_⟩
  rw [e, e, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p - w₂),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ p - w₁)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- **Footnote 12** (Tirole, p. 176), retail-cost uncertainty. A higher wholesale price
`p_w₁ < p_w₂` (weakly) raises the retail price and so contracts demand; the total retail cost
`γD(p)` at unit retail cost `γ` (realised after the price is set) then varies less between any
two unit costs `γ, γ'`: `|γ − γ'|D(p₂) ≤ |γ − γ'|D(p₁)`. -/
theorem footnote_4_12_cost {D : ℝ → ℝ} (hD0 : ∀ p, 0 < p → 0 ≤ D p)
    (hdec : StrictAntiOn D (Set.Ioi 0)) {w₁ w₂ p₁ p₂ : ℝ} (hw : w₁ < w₂)
    (h₁ : IsRetailerChoice D (Contract.linear w₁) p₁)
    (h₂ : IsRetailerChoice D (Contract.linear w₂) p₂) (γ γ' : ℝ) :
    p₁ ≤ p₂ ∧ D p₂ ≤ D p₁ ∧ |γ * D p₂ - γ' * D p₂| ≤ |γ * D p₁ - γ' * D p₁| := by
  have hle := vc_choice_mono hdec hw h₁ h₂
  have hD : D p₂ ≤ D p₁ := hdec.antitoneOn h₁.1 h₂.1 hle
  have h0 : 0 ≤ D p₂ := hD0 _ h₂.1
  refine ⟨hle, hD, ?_⟩
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans hD)]
  exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)

/-- Linear prices combined with resale-price maintenance (no fee). -/
def rpmClass : Set Contract := {K | ∃ pw p0, K = (Contract.linear pw).rpm p0}

/-- Linear prices combined with a price ceiling (no fee). -/
def ceilingClass : Set Contract := {K | ∃ pw pbar, K = (Contract.linear pw).priceCeiling pbar}

/-- Linear prices combined with quantity forcing (no fee). -/
def forcingClass : Set Contract := {K | ∃ pw q, K = (Contract.linear pw).quantityForcing q}

/-- Linear prices combined with a price floor (no fee). -/
def floorClass : Set Contract := {K | ∃ pw plow, K = (Contract.linear pw).priceFloor plow}

/-- **Claim** (Tirole, §4.2.2, p. 177). Resale-price maintenance: selling at `p_w = pᵐ` and
imposing `p = pᵐ`, the retailer's only choice is `pᵐ`, he makes zero profit and the
manufacturer earns `Πᵐ`; RPM is a sufficient instrument. -/
theorem claim_4_2_2_k {c : ℝ} {D : ℝ → ℝ} {pm : ℝ} (hpm : IsIntegratedPrice c D pm) :
    (∀ p, IsRetailerChoice D ((Contract.linear pm).rpm pm) p ↔ p = pm) ∧
    retailerProfit D ((Contract.linear pm).rpm pm) pm = 0 ∧
    manufacturerProfit c D ((Contract.linear pm).rpm pm) pm = aggregateProfit c D pm ∧
    IsSufficient c D rpmClass := by
  have hR : retailerProfit D ((Contract.linear pm).rpm pm) pm = 0 := by
    simp only [retailerProfit, Contract.rpm, Contract.linear, Contract.nonlinear]
    ring
  have hM : manufacturerProfit c D ((Contract.linear pm).rpm pm) pm = aggregateProfit c D pm := by
    simp only [manufacturerProfit, Contract.rpm, Contract.linear, Contract.nonlinear,
      aggregateProfit]
    ring
  have hch : ∀ p, IsRetailerChoice D ((Contract.linear pm).rpm pm) p ↔ p = pm := fun p => by
    constructor
    · rintro ⟨hp, -, -⟩
      exact hp.2
    · rintro rfl
      refine ⟨⟨hpm.1, rfl⟩, Set.mem_univ _, fun p' hp' _ => ?_⟩
      rw [show p' = p from hp'.2]
  refine ⟨hch, hR, hM, ⟨_, ⟨pm, pm, rfl⟩, pm, (hch pm).2 rfl, hR.ge, fun p' hp' => ?_⟩⟩
  rw [hM, aggregateProfit_eq_priceProfit, aggregateProfit_eq_priceProfit]
  exact hpm.2 p' hp'

/-- **Claim** (Tirole, §4.2.2, p. 177). A price ceiling `p ≤ pᵐ` (with `p_w = pᵐ`), or
equivalently quantity forcing `q ≥ qᵐ = D(pᵐ)`, also lets the manufacturer realise the
integrated profit: for a non-negative strictly decreasing demand the retailer's only choice is
`pᵐ`; both classes are sufficient. -/
theorem claim_4_2_2_l {c : ℝ} {D : ℝ → ℝ} {pm : ℝ} (hpm : IsIntegratedPrice c D pm)
    (hD0 : ∀ p, 0 < p → 0 ≤ D p) (hdec : StrictAntiOn D (Set.Ioi 0)) :
    (∀ p, IsRetailerChoice D ((Contract.linear pm).priceCeiling pm) p ↔ p = pm) ∧
    (∀ p, IsRetailerChoice D ((Contract.linear pm).quantityForcing (D pm)) p ↔ p = pm) ∧
    manufacturerProfit c D ((Contract.linear pm).priceCeiling pm) pm = aggregateProfit c D pm ∧
    IsSufficient c D ceilingClass ∧ IsSufficient c D forcingClass := by
  have hR : ∀ p, retailerProfit D ((Contract.linear pm).priceCeiling pm) p = (p - pm) * D p :=
    fun p => by
      simp only [retailerProfit, Contract.priceCeiling, Contract.linear, Contract.nonlinear]
      ring
  have hM : ∀ p, manufacturerProfit c D ((Contract.linear pm).priceCeiling pm) p =
      (pm - c) * D p := fun p => by
    simp only [manufacturerProfit, Contract.priceCeiling, Contract.linear, Contract.nonlinear]
    ring
  have hch : ∀ p, IsRetailerChoice D ((Contract.linear pm).priceCeiling pm) p ↔ p = pm :=
    fun p => by
      constructor
      · rintro ⟨⟨hp0, hp⟩, -, hmax⟩
        have hp0' : (0 : ℝ) < p := hp0
        have hp' : p ≤ pm := hp
        have h := hmax pm ⟨hpm.1, le_refl pm⟩ (Set.mem_univ _)
        rw [hR, hR, sub_self, zero_mul] at h
        rcases hp'.lt_or_eq with hlt | heq
        · have hDp : D pm < D p := hdec hp0' hpm.1 hlt
          have : 0 < D p := lt_of_le_of_lt (hD0 _ hpm.1) hDp
          nlinarith
        · exact heq
      · rintro rfl
        refine ⟨⟨hpm.1, le_refl p⟩, Set.mem_univ _, fun p' hp' _ => ?_⟩
        rw [hR, hR, sub_self, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (by have : p' ≤ p := hp'.2; linarith)
          (hD0 _ hp'.1)
  have hforce : ∀ p, IsRetailerChoice D ((Contract.linear pm).quantityForcing (D pm)) p ↔
      p = pm := fun p => by
    rw [((claim_4_1_1_b hdec (K := Contract.linear pm) (fun _ hx => hx) hpm.1 p).1), hch]
  have hopt : ∀ p', 0 < p' → aggregateProfit c D p' ≤ (pm - c) * D pm := fun p' hp' => by
    have := hpm.2 p' hp'
    rw [← aggregateProfit_eq_priceProfit, ← aggregateProfit_eq_priceProfit] at this
    exact this
  have hR0 : (0 : ℝ) ≤ (pm - pm) * D pm := by rw [sub_self, zero_mul]
  refine ⟨hch, hforce, by rw [hM]; rfl, ⟨_, ⟨pm, pm, rfl⟩, pm, (hch pm).2 rfl, ?_, ?_⟩,
    ⟨_, ⟨pm, D pm, rfl⟩, pm, (hforce pm).2 rfl, ?_, ?_⟩⟩
  · change 0 ≤ retailerProfit D _ pm
    rw [hR]; exact hR0
  · intro p' hp'; rw [hM]; exact hopt p' hp'
  · change 0 ≤ retailerProfit D _ pm
    simp only [retailerProfit, Contract.quantityForcing, Contract.linear, Contract.nonlinear]
    linarith
  · intro p' hp'
    simp only [manufacturerProfit, Contract.quantityForcing, Contract.linear, Contract.nonlinear]
    linarith [hopt p' hp']

/-- **Claim** (Tirole, §4.2.2, p. 177). The more common price floor does not allow the
manufacturer to realise the integrated profit. Precise version: if the integrated price `pᵐ` is
the unique maximiser of `(p − c)D(p)` with `Πᵐ > 0`, and demand is positive at some price
above `pᵐ`, then no linear price combined with a price floor is sufficient. -/
theorem claim_4_2_2_m {c : ℝ} {D : ℝ → ℝ} {pm : ℝ} (hpm : IsIntegratedPrice c D pm)
    (huniq : ∀ p, 0 < p → p ≠ pm → aggregateProfit c D p < aggregateProfit c D pm)
    (hpos : 0 < aggregateProfit c D pm) (habove : ∃ p, pm < p ∧ 0 < D p) :
    ¬ IsSufficient c D floorClass := by
  rintro ⟨K, ⟨pw, plow, rfl⟩, p, hp, hacc, hmax⟩
  have hR : ∀ x, retailerProfit D ((Contract.linear pw).priceFloor plow) x = (x - pw) * D x :=
    fun x => by
      simp only [retailerProfit, Contract.priceFloor, Contract.linear, Contract.nonlinear]
      ring
  have hM : manufacturerProfit c D ((Contract.linear pw).priceFloor plow) p = (pw - c) * D p := by
    simp only [manufacturerProfit, Contract.priceFloor, Contract.linear, Contract.nonlinear]
    ring
  obtain ⟨⟨hp0, hpl⟩, -, hch⟩ := hp
  have hp0' : (0 : ℝ) < p := hp0
  have hpl' : plow ≤ p := hpl
  have h1 := hmax pm hpm.1
  rw [hM] at h1
  unfold Accepts at hacc
  rw [hR] at hacc
  have hagg : aggregateProfit c D pm ≤ aggregateProfit c D p := by
    unfold aggregateProfit at h1 ⊢
    nlinarith
  have hpeq : p = pm := by
    by_contra hne
    exact absurd (huniq p hp0' hne) (not_lt.2 hagg)
  subst hpeq
  have hD : D p ≠ 0 := by
    intro h
    unfold aggregateProfit at hpos
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hzero : (p - pw) * D p = 0 := by
    unfold aggregateProfit at h1
    nlinarith
  have hpw : pw = p := by
    rcases mul_eq_zero.1 hzero with h | h
    · linarith
    · exact absurd h hD
  subst hpw
  obtain ⟨p', hp', hDp'⟩ := habove
  have h2 := hch p' ⟨lt_trans hp0' hp', by change plow ≤ p'; linarith⟩ (Set.mem_univ _)
  rw [hR, hR, sub_self, zero_mul] at h2
  nlinarith [mul_pos (sub_pos.2 hp') hDp']

/-- **Claim** (Tirole, §4.2.2, p. 177), instance: with `D(p) = 1 − p` and `−1 < c < 1` the
hypotheses of `claim_4_2_2_m` hold (`pᵐ = (1 + c)/2`), so a price floor is not sufficient. -/
theorem claim_4_2_2_m_instance {c : ℝ} (hc : -1 < c) (hc1 : c < 1) :
    IsIntegratedPrice c linearDemand ((1 + c) / 2) ∧
    (∀ p, 0 < p → p ≠ (1 + c) / 2 →
      aggregateProfit c linearDemand p < aggregateProfit c linearDemand ((1 + c) / 2)) ∧
    0 < aggregateProfit c linearDemand ((1 + c) / 2) ∧
    (∃ p, (1 + c) / 2 < p ∧ 0 < linearDemand p) ∧
    ¬ IsSufficient c linearDemand floorClass := by
  have hpm : IsIntegratedPrice c linearDemand ((1 + c) / 2) :=
    isIntegratedPrice_iff.2 (claim_4_2_2_b hc).1
  have huniq : ∀ p, 0 < p → p ≠ (1 + c) / 2 →
      aggregateProfit c linearDemand p < aggregateProfit c linearDemand ((1 + c) / 2) :=
    fun p _ hne => by
      simp only [aggregateProfit, linearDemand]
      have : 0 < (p - (1 + c) / 2) ^ 2 := by
        have : p - (1 + c) / 2 ≠ 0 := sub_ne_zero.2 hne
        positivity
      nlinarith
  have hpos : 0 < aggregateProfit c linearDemand ((1 + c) / 2) := by
    simp only [aggregateProfit, linearDemand]
    nlinarith
  have habove : ∃ p, (1 + c) / 2 < p ∧ 0 < linearDemand p :=
    ⟨(1 + c) / 2 + (1 - c) / 4, by linarith, by simp only [linearDemand]; linarith⟩
  exact ⟨hpm, huniq, hpos, habove, claim_4_2_2_m hpm huniq hpos habove⟩

/-- Consumer surplus at price `p`: `∫_p^∞ D(x) dx`. -/
noncomputable def consumerSurplusAt (D : ℝ → ℝ) (p : ℝ) : ℝ := ∫ x in Set.Ioi p, D x

/-- Welfare at price `p`: consumer surplus plus the vertical structure's profit. -/
noncomputable def welfareAt (c : ℝ) (D : ℝ → ℝ) (p : ℝ) : ℝ :=
  consumerSurplusAt D p + aggregateProfit c D p

/-- **Claim** (Tirole, §4.2.2, p. 177). Welfare under vertical integration, or equivalently under
a sufficient restraint (the retail price is `pᵐ` and the manufacturer earns `Πᵐ`), versus the
linear-pricing equilibrium: the manufacturer makes strictly more (`Πᵐ` exceeds his
linear-pricing profit), consumers face a strictly lower price and are no worse off, and
welfare strictly rises. Hypotheses as in `claim_4_2_2_g`, with `D` integrable on `(p, ∞)`. -/
theorem claim_4_2_2_n {c : ℝ} {D br : ℝ → ℝ} {pw pi : ℝ} (hD0 : ∀ p, 0 < p → 0 ≤ D p)
    (hdec : StrictAntiOn D (Set.Ioi 0)) (hdiff : ∀ p, 0 < p → DifferentiableAt ℝ D p)
    (hmkt : ∃ p, 0 < p ∧ c < p ∧ 0 < D p) (heq : IsLinearPricingEqm c D br pw)
    (hpi : IsIntegratedPrice c D pi)
    (hint : ∀ p, 0 < p → MeasureTheory.IntegrableOn D (Set.Ioi p)) :
    manufacturerProfit c D (Contract.linear pw) (br pw) < aggregateProfit c D pi ∧
    pi < br pw ∧ consumerSurplusAt D (br pw) ≤ consumerSurplusAt D pi ∧
    welfareAt c D (br pw) < welfareAt c D pi := by
  obtain ⟨-, hlt, hprof⟩ := claim_4_2_2_g hD0 hdec hdiff hmkt heq hpi
  have hbr := heq.1 pw heq.2.1
  have hret : 0 ≤ retailerProfit D (Contract.linear pw) (br pw) := by
    have := hbr.2.2 pw heq.2.1 (Set.mem_univ _)
    rw [retailerProfit_linear, sub_self, zero_mul] at this
    exact this
  have hsum := retailer_add_manufacturer c D (Contract.linear pw) (br pw)
  have hCS : consumerSurplusAt D (br pw) ≤ consumerSurplusAt D pi := by
    unfold consumerSurplusAt
    refine MeasureTheory.setIntegral_mono_set (hint pi hpi.1) ?_
      (Set.Ioi_subset_Ioi hlt.le).eventuallyLE
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x hx => hD0 x (lt_trans hpi.1 hx))
  refine ⟨by linarith, hlt, hCS, ?_⟩
  unfold welfareAt
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 177), instance: with `D(p) = e^{−p}` and `c > −1`, consumer
surplus is `e^{−p}`, the linear-pricing retail price is `2 + c` and the integrated price
`1 + c`; consumer surplus and welfare are strictly higher at the integrated price. -/
theorem claim_4_2_2_n_instance {c : ℝ} (hc : -1 < c) :
    (∀ p, consumerSurplusAt expDemand p = Real.exp (-p)) ∧
    consumerSurplusAt expDemand (1 + (1 + c)) < consumerSurplusAt expDemand (1 + c) ∧
    welfareAt c expDemand (1 + (1 + c)) < welfareAt c expDemand (1 + c) ∧
    manufacturerProfit c expDemand (Contract.linear (1 + c)) (1 + (1 + c)) <
      aggregateProfit c expDemand (1 + c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := claim_4_2_2_g_instance hc
  have hCS : ∀ p, consumerSurplusAt expDemand p = Real.exp (-p) := fun p =>
    integral_exp_neg_Ioi p
  have hn := claim_4_2_2_n h1 h2 h3 h4 h5 h6 (fun p _ => integrableOn_exp_neg_Ioi p)
  refine ⟨hCS, ?_, hn.2.2.2, hn.1⟩
  rw [hCS, hCS]
  exact Real.exp_lt_exp.2 (by linarith)

end TIO.VerticalControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Input substitution

Tirole, §4.2.2 Example 3, pp. 179-181, Exercise 4.5 and its Answer, p. 200.

**Model.** The downstream unit produces `q = f(x, x')` from the manufacturer's good `x` (unit
cost `c`) and a second input `x'` produced competitively at cost `c'`; `f` is homogeneous of
degree 1 on the non-negative orthant (`IsHomOne`); `P = D⁻¹` is the inverse demand. The
integrated profit is `P(f(x, x'))f(x, x') − cx − c'x'` (`isProfit`, `IsISIntegrated`). An
`ISContract` specifies a fee `A`, input prices `p_w`, `p'_w` (with `p'_w = c'` unless the second
input is tied), a royalty per unit of final output and the allowed final prices (RPM). A
downstream monopolist chooses inputs (`IsISDownstreamChoice`); a competitive downstream
industry minimises cost and prices at unit cost (`IsISCompetitive`). `is_bridge` relates the
profit to `aggregateProfit` of `DoubleMarginalization` when only the first input matters.

**Results.**
* `is_downstreamChoice_costMin`, `is_integrated_costMin`, `is_costMin_revealed`,
  `is_costMin_scale`: every choice is cost-minimising; revealed preference; CRS scaling.
* `claim_4_2_2_r` (weak, general), `claim_4_2_2_r_strict` (differentiable `f`),
  `claim_4_2_2_r_cobbDouglas`: linear pricing `p_w > c`, `p'_w = c'` distorts the input ratio
  toward `x'`; `claim_4_2_2_r_fixedProportions`: no distortion with fixed proportions.
* `claim_4_2_2_s`, `claim_4_2_2_s_price`: the franchise fee `p_w = c`, `A = Πᵐ` is sufficient,
  the input mix is efficient and output is higher (price lower) than under linear pricing.
* `eq_4_1`, `eq_4_2`, `eq_4_3`, `claim_4_2_2_t`, `footnote_4_17`: tie-in with RPM.
* `footnote_4_16`, `footnote_4_16_rays`, `footnote_4_16_cobbDouglas`: degree-0 partials, rays,
  the Cobb-Douglas ratio; `footnote_4_18`: unit cost independent of scale.
* `claim_4_2_2_u`, `claim_4_2_2_v`, `claim_4_2_2_w`, `footnote_4_19`: competitive downstream.
* `exercise_4_5_i_presentValue`, `exercise_4_5_i`, `exercise_4_5_ii`,
  `exercise_4_5_ii_remedy`, `exercise_4_5_iii`, `exercise_4_5_iii_shape`: durable goods and
  maintenance.
* `is_instance`: the Cobb-Douglas `f = 2√(xx')`, `P(q) = 1 − q`, `c = c' = 1/4`, `p_w = 1`.
* `claim_4_2_2_n_example3`, `claim_4_2_2_n_example3_instance`: welfare (p. 177, "the same
  conclusion holds for example 3"): consumer surplus `∫_{P(q)}^∞ D` plus profit (`isWelfare`)
  is weakly higher at the integrated outcome than under linear pricing.

**Departures.** "Substitutes toward the second input" is proved as a weak inequality of input
ratios by revealed preference under CRS and monotonicity; strictly with a differentiable
`f(·, 1)`; and exactly for Cobb-Douglas. "Solutions to (4.2) are rays" needs strict concavity of
`f(·, 1)` (strict quasiconcavity). Welfare under the franchise fee is proved as higher output,
lower price and (weakly) higher consumer surplus and welfare. Exercise 4.5 uses minimisation
over `x' > 0` for the first-order conditions.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### The model (§4.2.2 Example 3, p. 179) -/

/-- The vertically integrated profit `P(f(x, x'))f(x, x') − cx − c'x'` (Tirole, §4.2.2,
p. 179). -/
def isProfit (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' x x' : ℝ) : ℝ :=
  P (f x x') * f x x' - c * x - c' * x'

/-- `(xᵐ, x'ᵐ)` are the integrated (optimal) inputs: they maximise `isProfit` over the
non-negative orthant (Tirole, p. 179, `Πᵐ`). -/
def IsISIntegrated (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' x x' : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ x' ∧ ∀ y y', 0 ≤ y → 0 ≤ y' → isProfit P f c c' y y' ≤ isProfit P f c c' x x'

/-- `f` is homogeneous of degree 1 (constant returns to scale) on the non-negative orthant
(Tirole, p. 179). -/
def IsHomOne (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x x', 0 < t → 0 ≤ x → 0 ≤ x' → f (t * x) (t * x') = t * f x x'

/-- `(x, x')` minimises the cost `wx + w'x'` of producing `q` (Tirole, p. 180). -/
def IsCostMin (f : ℝ → ℝ → ℝ) (w w' q x x' : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ x' ∧ f x x' = q ∧
    ∀ y y', 0 ≤ y → 0 ≤ y' → f y y' = q → w * x + w' * x' ≤ w * y + w' * y'

/-- A contract in the input-substitution model (Tirole, pp. 179-181): a fee `A`, the price `p_w`
of the manufacturer's input, the price `p'_w` of the second input (`c'` unless it is tied), a
royalty per unit of final output and the allowed final prices. -/
structure ISContract where
  /-- The franchise fee. -/
  A : ℝ
  /-- The price of the manufacturer's input. -/
  pw : ℝ
  /-- The price of the second input. -/
  pw' : ℝ
  /-- The royalty per unit of final output. -/
  royalty : ℝ
  /-- The allowed final prices. -/
  prices : Set ℝ

/-- The downstream profit `P(f)f − p_w x − p'_w x' − ρf − A`. -/
def isDownstreamProfit (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : ℝ :=
  P (f x x') * f x x' - K.pw * x - K.pw' * x' - K.royalty * f x x' - K.A

/-- The manufacturer's profit `A + ρf + (p_w − c)x + (p'_w − c')x'` (the last term is zero
unless the second input is tied). -/
def isUpstreamProfit (c c' : ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : ℝ :=
  K.A + K.royalty * f x x' + (K.pw - c) * x + (K.pw' - c') * x'

/-- `(x, x')` is the downstream monopolist's choice under `K` (Tirole, p. 179). -/
def IsISDownstreamChoice (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ x' ∧ P (f x x') ∈ K.prices ∧ ∀ y y', 0 ≤ y → 0 ≤ y' → P (f y y') ∈ K.prices →
    isDownstreamProfit P f K y y' ≤ isDownstreamProfit P f K x x'

/-- A class of contracts is sufficient with a downstream monopolist: under one of them the
downstream unit chooses `(x, x')`, accepts, and the manufacturer gets `Πᵐ`. -/
def IsISSufficient (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' : ℝ) (𝒦 : Set ISContract) : Prop :=
  ∃ K ∈ 𝒦, ∃ x x', IsISDownstreamChoice P f K x x' ∧ 0 ≤ isDownstreamProfit P f K x x' ∧
    ∀ y y', 0 ≤ y → 0 ≤ y' → isProfit P f c c' y y' ≤ isUpstreamProfit c c' f K x x'

/-- A competitive downstream outcome under `K` (Tirole, p. 181): inputs minimise cost at the
prices `p_w`, `p'_w` and the final price equals unit cost plus royalty (zero operating profit). -/
def IsISCompetitive (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (K : ISContract) (x x' : ℝ) : Prop :=
  P (f x x') ∈ K.prices ∧ IsCostMin f K.pw K.pw' (f x x') x x' ∧
    isDownstreamProfit P f K x x' + K.A = 0

/-- A class of contracts is sufficient with a competitive downstream industry. -/
def IsISCompSufficient (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' : ℝ) (𝒦 : Set ISContract) : Prop :=
  ∃ K ∈ 𝒦, ∃ x x', IsISCompetitive P f K x x' ∧ 0 ≤ isDownstreamProfit P f K x x' ∧
    ∀ y y', 0 ≤ y → 0 ≤ y' → isProfit P f c c' y y' ≤ isUpstreamProfit c c' f K x x'

/-- Linear pricing: `p_w` for the manufacturer's good, the second input at cost `c'`. -/
def isLinear (c' pw : ℝ) : ISContract := ⟨0, pw, c', 0, Set.univ⟩

/-- The franchise fee `A` with wholesale price `p_w` (second input at cost). -/
def isFranchise (c' A pw : ℝ) : ISContract := ⟨A, pw, c', 0, Set.univ⟩

/-- Franchise contracts (Tirole, p. 180). -/
def isFranchiseClass (c' : ℝ) : Set ISContract := {K | ∃ A pw, K = isFranchise c' A pw}

/-- Tie-in at prices `p_w`, `p'_w` with RPM at `p₀` (Tirole, p. 180, Figure 4.8). -/
def isTieRPM (pw pw' p0 : ℝ) : ISContract := ⟨0, pw, pw', 0, {p0}⟩

/-- Tie-ins with RPM. -/
def isTieRPMClass : Set ISContract := {K | ∃ pw pw' p0, K = isTieRPM pw pw' p0}

/-- Tie-in at prices `p_w`, `p'_w` without RPM (Tirole, p. 181). -/
def isTie (pw pw' : ℝ) : ISContract := ⟨0, pw, pw', 0, Set.univ⟩

/-- Tie-ins without RPM. -/
def isTieClass : Set ISContract := {K | ∃ pw pw', K = isTie pw pw'}

/-- Wholesale price `p_w` plus a royalty `ρ` per unit of final output (Tirole, p. 181). -/
def isRoyalty (c' pw ρ : ℝ) : ISContract := ⟨0, pw, c', ρ, Set.univ⟩

/-- Royalty contracts. -/
def isRoyaltyClass (c' : ℝ) : Set ISContract := {K | ∃ pw ρ, K = isRoyalty c' pw ρ}

/-- The Cobb-Douglas technology `k x^α (x')^{1−α}` (Tirole, fn 16, p. 180). -/
noncomputable def cobbDouglas (k α : ℝ) : ℝ → ℝ → ℝ := fun x x' => k * x ^ α * x' ^ (1 - α)

/-! ### Basic facts -/

/-- Downstream plus upstream profit is the integrated profit: the downstream unit ignores the
manufacturer's margin `(p_w − c)x` (Tirole, p. 179). -/
theorem is_downstream_add_upstream (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' : ℝ) (K : ISContract)
    (x x' : ℝ) :
    isDownstreamProfit P f K x x' + isUpstreamProfit c c' f K x x' = isProfit P f c c' x x' := by
  unfold isDownstreamProfit isUpstreamProfit isProfit
  ring

/-- Bridge to `DoubleMarginalization`: when output is the first input, `f(x, x') = x`, and
`D(P(x)) = x`, the integrated profit is `aggregateProfit c D (P x)` less the cost of `x'`. -/
theorem is_bridge (P D : ℝ → ℝ) (c c' x x' : ℝ) (hDP : D (P x) = x) :
    isProfit P (fun y _ => y) c c' x x' = aggregateProfit c D (P x) - c' * x' := by
  unfold isProfit aggregateProfit
  rw [hDP]
  ring

/-- A homogeneous technology has `f(0, 0) = 0`. -/
theorem isHomOne_zero {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) : f 0 0 = 0 := by
  have h := hf 2 0 0 two_pos le_rfl le_rfl
  rw [mul_zero] at h
  linarith

/-- The downstream unit's choice minimises the cost of its output at the prices `p_w`, `p'_w`
(Tirole, p. 180: "the downstream unit minimizes cost over the two inputs"). -/
theorem is_downstreamChoice_costMin {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K : ISContract} {x x' : ℝ}
    (h : IsISDownstreamChoice P f K x x') : IsCostMin f K.pw K.pw' (f x x') x x' := by
  obtain ⟨hx, hx', hp, hmax⟩ := h
  refine ⟨hx, hx', rfl, fun y y' hy hy' hq => ?_⟩
  have h1 := hmax y y' hy hy' (by rw [hq]; exact hp)
  rw [isDownstreamProfit, isDownstreamProfit, hq] at h1
  linarith

/-- The integrated inputs minimise the cost of `qᵐ` at the true costs `c`, `c'`. -/
theorem is_integrated_costMin {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' x x' : ℝ}
    (h : IsISIntegrated P f c c' x x') : IsCostMin f c c' (f x x') x x' := by
  obtain ⟨hx, hx', hmax⟩ := h
  refine ⟨hx, hx', rfl, fun y y' hy hy' hq => ?_⟩
  have h1 := hmax y y' hy hy'
  rw [isProfit, isProfit, hq] at h1
  linarith

/-- Revealed preference for cost minimisation at the same output. -/
theorem is_costMin_revealed {f : ℝ → ℝ → ℝ} {w w' c c' q x x' y y' : ℝ}
    (h1 : IsCostMin f w w' q x x') (h2 : IsCostMin f c c' q y y') :
    (w - c) * (x - y) + (w' - c') * (x' - y') ≤ 0 := by
  have a := h1.2.2.2 y y' h2.1 h2.2.1 h2.2.2.1
  have b := h2.2.2.2 x x' h1.1 h1.2.1 h1.2.2.1
  nlinarith

/-- With constant returns to scale a cost-minimising bundle scaled by `t > 0` minimises the cost
of `t` times the output. -/
theorem is_costMin_scale {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' q x x' t : ℝ} (ht : 0 < t)
    (h : IsCostMin f w w' q x x') : IsCostMin f w w' (t * q) (t * x) (t * x') := by
  obtain ⟨hx, hx', hq, hmin⟩ := h
  refine ⟨by positivity, by positivity, by rw [hf t x x' ht hx hx', hq],
    fun y y' hy hy' hyq => ?_⟩
  have hs : f (t⁻¹ * y) (t⁻¹ * y') = q := by
    rw [hf _ _ _ (inv_pos.2 ht) hy hy', hyq, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have h1 := hmin _ _ (by positivity) (by positivity) hs
  have e : w * (t⁻¹ * y) + w' * (t⁻¹ * y') = t⁻¹ * (w * y + w' * y') := by ring
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
  calc w * (t * x) + w' * (t * x') = t * (w * x + w' * x') := by ring
    _ ≤ _ := h2

/-- **Footnote 18** (Tirole, p. 181). With constant returns to scale the minimal cost per unit of
output does not depend on the scale: marginal cost is independent of the scale of operations. -/
theorem footnote_4_18 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' q₁ q₂ x₁ x₁' x₂ x₂' : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (h₁ : IsCostMin f w w' q₁ x₁ x₁')
    (h₂ : IsCostMin f w w' q₂ x₂ x₂') :
    (w * x₁ + w' * x₁') / q₁ = (w * x₂ + w' * x₂') / q₂ := by
  have hs := is_costMin_scale hf (div_pos hq₂ hq₁) h₁
  rw [div_mul_cancel₀ _ hq₁.ne'] at hs
  have key : w * (q₂ / q₁ * x₁) + w' * (q₂ / q₁ * x₁') = w * x₂ + w' * x₂' :=
    le_antisymm (hs.2.2.2 x₂ x₂' h₂.1 h₂.2.1 h₂.2.2.1) (h₂.2.2.2 _ _ hs.1 hs.2.1 hs.2.2.1)
  rw [← key]
  field_simp

/-! ### Linear pricing distorts the input mix (p. 179) -/

/-- **Claim** (Tirole, §4.2.2, p. 179). Under linear pricing `p_w > c`, `p'_w = c'`, the
downstream unit "substitutes toward the second input": with constant returns, `f`
non-decreasing in `x` and strictly increasing in `x'`, its input ratio `x/x'` is at most the
efficient ratio `xᵐ/x'ᵐ` (cross-multiplied). -/
theorem claim_4_2_2_r {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' : ℝ}
    (hf : IsHomOne f) (hmono : ∀ y z y', 0 ≤ y → y ≤ z → 0 ≤ y' → f y y' ≤ f z y')
    (hsmono : ∀ y y' z', 0 < y → 0 ≤ y' → y' < z' → f y y' < f y z') (hcw : c < pw)
    (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁') (hm : IsISIntegrated P f c c' xm xm')
    (hq₁ : 0 < f x₁ x₁') (hqm : 0 < f xm xm') :
    x₁ * xm' ≤ xm * x₁' := by
  rcases hd.1.eq_or_lt with h0 | hx₁
  · rw [← h0, zero_mul]
    exact mul_nonneg hm.1 hd.2.1
  set t := f xm xm' / f x₁ x₁' with ht_def
  have ht : 0 < t := div_pos hqm hq₁
  have hc1 : IsCostMin f pw c' (f x₁ x₁') x₁ x₁' := is_downstreamChoice_costMin hd
  have hs := is_costMin_scale hf ht hc1
  rw [ht_def, div_mul_cancel₀ _ hq₁.ne', ← ht_def] at hs
  have hcm := is_integrated_costMin hm
  have rp := is_costMin_revealed hs hcm
  have h1 : t * x₁ ≤ xm := by nlinarith
  have h2 : xm' ≤ t * x₁' := by
    by_contra hlt
    push Not at hlt
    have a := hsmono (t * x₁) (t * x₁') xm' (mul_pos ht hx₁) hs.2.1 hlt
    have b := hmono (t * x₁) xm xm' hs.1 h1 hm.2.1
    rw [hs.2.2.1] at a
    linarith
  have h3 : t * (x₁ * xm') ≤ t * (xm * x₁') := by
    have := hm.1
    have := hm.2.1
    have := hs.2.1
    nlinarith
  exact le_of_mul_le_mul_left h3 ht

/-- The cost-minimising ratio `k = x/x'` minimises the unit cost `(wk + w')/f(k, 1)` among
ratios with positive `f(k, 1)` (constant returns). -/
theorem is_ratio_min {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' x x' : ℝ} (hx : 0 ≤ x)
    (hx' : 0 < x') (hq : 0 < f x x') (hmin : IsCostMin f w w' (f x x') x x') {k : ℝ}
    (hk : 0 < k) (hgk : 0 < f k 1) :
    (w * (x / x') + w') / f (x / x') 1 ≤ (w * k + w') / f k 1 := by
  have hg0 : f (x / x') 1 = f x x' / x' := by
    have h := hf x' (x / x') 1 hx' (div_nonneg hx hx'.le) zero_le_one
    rw [mul_div_cancel₀ _ hx'.ne', mul_one] at h
    rw [h]
    field_simp
  set s := f x x' / f k 1 with hs_def
  have hs : 0 < s := div_pos hq hgk
  have hprod : f (s * k) (s * 1) = f x x' := by
    rw [hf s k 1 hs hk.le zero_le_one, hs_def, div_mul_cancel₀ _ hgk.ne']
  have hc := hmin.2.2.2 (s * k) (s * 1) (by positivity) (by positivity) hprod
  rw [hg0, div_le_div_iff₀ (div_pos hq hx') hgk]
  have e1 : (w * (x / x') + w') * f k 1 = (w * x + w' * x') * f k 1 / x' := by
    field_simp
  have e2 : (w * k + w') * (f x x' / x') = s * (w * k + w') * f k 1 / x' := by
    rw [hs_def]
    field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hx'.le
  have : s * (w * k + w') = w * (s * k) + w' * (s * 1) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hc hgk.le

/-- **Equation (4.2)** (Tirole, p. 180). At an interior cost-minimising bundle the marginal rate
of substitution equals the price ratio. With constant returns, `∂f/∂x = g'(k)` and
`∂f/∂x' = g(k) − kg'(k)` where `g = f(·, 1)` and `k = x/x'` (`footnote_4_16`); the condition is
stated cross-multiplied: `w·∂f/∂x' = w'·∂f/∂x`. -/
theorem eq_4_2 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {w w' x x' g' : ℝ} (hx : 0 < x)
    (hx' : 0 < x') (hq : 0 < f x x') (hmin : IsCostMin f w w' (f x x') x x')
    (hg : HasDerivAt (fun k => f k 1) g' (x / x')) :
    w * (f (x / x') 1 - x / x' * g') = w' * g' := by
  have hk0 : 0 < x / x' := div_pos hx hx'
  have hg0 : 0 < f (x / x') 1 := by
    have h := hf x' (x / x') 1 hx' hk0.le zero_le_one
    rw [mul_div_cancel₀ _ hx'.ne', mul_one] at h
    have : f (x / x') 1 = f x x' / x' := by rw [h]; field_simp
    rw [this]
    exact div_pos hq hx'
  have hev1 : ∀ᶠ k in 𝓝 (x / x'), 0 < f k 1 := hg.continuousAt.eventually (lt_mem_nhds hg0)
  have hev2 : ∀ᶠ k in 𝓝 (x / x'), 0 < k := lt_mem_nhds hk0
  have hloc : IsLocalMin (fun k => (w * k + w') / f k 1) (x / x') := by
    filter_upwards [hev1, hev2] with k h1 h2
    exact is_ratio_min hf hx.le hx' hq hmin h2 h1
  have hd := (((hasDerivAt_id' (x / x')).const_mul w).add_const w').div hg hg0.ne'
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linear_combination h0
  · exact absurd h0 (pow_ne_zero 2 hg0.ne')

/-- The partial derivatives of a degree-1 homogeneous `f` at `(x, x')`, `x, x' > 0`:
`∂f/∂x = g'(x/x')` and `∂f/∂x' = g(x/x') − (x/x')g'(x/x')`, where `g = f(·, 1)`. -/
theorem is_partials {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {x x' g' : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (hg : HasDerivAt (fun k => f k 1) g' (x / x')) :
    HasDerivAt (fun y => f y x') g' x ∧
      HasDerivAt (fun y' => f x y') (f (x / x') 1 - x / x' * g') x' := by
  constructor
  · have hin : HasDerivAt (fun y => y / x') (1 / x') x := (hasDerivAt_id' x).div_const x'
    have hc := (hg.comp x hin).const_mul x'
    have heq : (fun y => f y x') =ᶠ[𝓝 x] fun y => x' * (fun k => f k 1) ((fun y => y / x') y) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      have h := hf x' (y / x') 1 hx' (div_nonneg hy.le hx'.le) zero_le_one
      rw [mul_div_cancel₀ _ hx'.ne', mul_one] at h
      simp only [h]
    refine (hc.congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp
  · have hin : HasDerivAt (fun y' => x / y') ((0 * x' - x * 1) / x' ^ 2) x' :=
      (hasDerivAt_const x' x).div (hasDerivAt_id' x') hx'.ne'
    have hc := (hasDerivAt_id' x').mul (hg.comp x' hin)
    have heq : (fun y' => f x y') =ᶠ[𝓝 x']
        fun y' => y' * (fun k => f k 1) ((fun y' => x / y') y') := by
      filter_upwards [lt_mem_nhds hx'] with y hy
      have h := hf y (x / y) 1 hy (div_nonneg hx.le hy.le) zero_le_one
      rw [mul_div_cancel₀ _ hy.ne', mul_one] at h
      simp only [h]
    refine (hc.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring

/-- **Footnote 16** (Tirole, p. 180). The partial derivatives of a function homogeneous of
degree 1 are homogeneous of degree 0: at `(λx, λx')` they equal those at `(x, x')`. -/
theorem footnote_4_16 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {x x' t g' : ℝ} (hx : 0 < x)
    (hx' : 0 < x') (ht : 0 < t) (hg : HasDerivAt (fun k => f k 1) g' (x / x')) :
    HasDerivAt (fun y => f y x') g' x ∧ HasDerivAt (fun y => f y (t * x')) g' (t * x) ∧
      HasDerivAt (fun y' => f x y') (f (x / x') 1 - x / x' * g') x' ∧
      HasDerivAt (fun y' => f (t * x) y') (f (x / x') 1 - x / x' * g') (t * x') := by
  have hr : t * x / (t * x') = x / x' := mul_div_mul_left x x' ht.ne'
  obtain ⟨a, b⟩ := is_partials hf hx hx' hg
  obtain ⟨c, d⟩ := is_partials hf (mul_pos ht hx) (mul_pos ht hx') (by rw [hr]; exact hg)
  rw [hr] at d
  exact ⟨a, c, b, d⟩

/-- **Footnote 16** (Tirole, p. 180): "the solutions to (4.2) have the form `{λxᵐ, λx'ᵐ}`".
Precise version: if `g = f(·, 1)` is strictly concave on `(0, ∞)` (strict quasiconcavity) and
input prices are positive, any two interior cost-minimising bundles of positive output lie on
the same ray. (Conversely every point of the ray minimises cost: `is_costMin_scale`.) -/
theorem footnote_4_16_rays {f : ℝ → ℝ → ℝ} (hf : IsHomOne f)
    (hg : StrictConcaveOn ℝ (Set.Ioi 0) (fun k => f k 1)) {w w' q₁ q₂ x₁ x₁' x₂ x₂' : ℝ}
    (hw : 0 < w) (hw' : 0 < w') (hx₁ : 0 < x₁) (hx₁' : 0 < x₁') (hx₂ : 0 < x₂) (hx₂' : 0 < x₂')
    (h₁ : IsCostMin f w w' q₁ x₁ x₁') (h₂ : IsCostMin f w w' q₂ x₂ x₂') (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) :
    ∃ lam, 0 < lam ∧ x₁ = lam * x₂ ∧ x₁' = lam * x₂' := by
  have e₁ := h₁.2.2.1
  have e₂ := h₂.2.2.1
  subst e₁ e₂
  have gpos : ∀ y y', 0 < y → 0 < y' → 0 < f y y' → 0 < f (y / y') 1 := by
    intro y y' hy hy' hq
    have h := hf y' (y / y') 1 hy' (div_nonneg hy.le hy'.le) zero_le_one
    rw [mul_div_cancel₀ _ hy'.ne', mul_one] at h
    have : f (y / y') 1 = f y y' / y' := by rw [h]; field_simp
    rw [this]
    exact div_pos hq hy'
  set k₁ := x₁ / x₁'
  set k₂ := x₂ / x₂'
  have hk₁ : 0 < k₁ := div_pos hx₁ hx₁'
  have hk₂ : 0 < k₂ := div_pos hx₂ hx₂'
  have hg₁ := gpos _ _ hx₁ hx₁' hq₁
  have hg₂ := gpos _ _ hx₂ hx₂' hq₂
  have m₁ := fun k hk hgk => is_ratio_min hf hx₁.le hx₁' hq₁ h₁ (k := k) hk hgk
  have m₂ := fun k hk hgk => is_ratio_min hf hx₂.le hx₂' hq₂ h₂ (k := k) hk hgk
  have heq : k₁ = k₂ := by
    by_contra hne
    set μ := (w * k₁ + w') / f k₁ 1 with hμ
    have hμ' : (w * k₂ + w') / f k₂ 1 = μ := le_antisymm (m₂ k₁ hk₁ hg₁) (m₁ k₂ hk₂ hg₂)
    have hμpos : 0 < μ := div_pos (by positivity) hg₁
    have a₁ : w * k₁ + w' = μ * f k₁ 1 := by rw [hμ, div_mul_cancel₀ _ hg₁.ne']
    have a₂ : w * k₂ + w' = μ * f k₂ 1 := by rw [← hμ', div_mul_cancel₀ _ hg₂.ne']
    have hs := hg.2 (Set.mem_Ioi.2 hk₁) (Set.mem_Ioi.2 hk₂) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hs
    set m := 1 / 2 * k₁ + 1 / 2 * k₂
    have hm : 0 < m := by positivity
    have hgm : 0 < f m 1 := by linarith
    have hmin := m₁ m hm hgm
    rw [le_div_iff₀ hgm] at hmin
    have h3 := mul_lt_mul_of_pos_left hs hμpos
    have hmdef : w * m = 1 / 2 * (w * k₁) + 1 / 2 * (w * k₂) := by simp only [m]; ring
    rw [mul_add] at h3
    linarith
  refine ⟨x₁' / x₂', div_pos hx₁' hx₂', ?_, by field_simp⟩
  have : x₁ = k₁ * x₁' := by simp only [k₁]; field_simp
  rw [this, heq]
  simp only [k₂]
  field_simp

/-- Constant returns to scale of the Cobb-Douglas technology. -/
theorem cobbDouglas_isHomOne (k α : ℝ) : IsHomOne (cobbDouglas k α) := by
  intro t x x' ht hx hx'
  simp only [cobbDouglas]
  rw [Real.mul_rpow ht.le hx, Real.mul_rpow ht.le hx']
  have h : t ^ α * t ^ (1 - α) = t := by
    rw [← Real.rpow_add ht]
    simp
  linear_combination (k * x ^ α * x' ^ (1 - α)) * h

/-- The derivative of the Cobb-Douglas `g(k) = f(k, 1) = k·k^α`. -/
theorem cobbDouglas_hasDerivAt (K α : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun y => cobbDouglas K α y 1) (K * (α * k ^ (α - 1))) k := by
  have h := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hk.ne')).const_mul K).mul_const
    ((1 : ℝ) ^ (1 - α))
  simp only [Real.one_rpow, mul_one] at h
  simpa only [cobbDouglas, Real.one_rpow, mul_one] using h

/-- **Footnote 16** (Tirole, p. 180). For the Cobb-Douglas `f(x, x') = kx^α(x')^{1−α}`,
`0 < α < 1`, an interior cost-minimising bundle at prices `w, w' > 0` has
`x/x' = [α/(1 − α)](w'/w)`; at `(c, c')` this is `xᵐ/x'ᵐ`. -/
theorem footnote_4_16_cobbDouglas {K α w w' x x' : ℝ} (hK : 0 < K) (hα1 : α < 1)
    (hw : 0 < w) (hx : 0 < x) (hx' : 0 < x')
    (hmin : IsCostMin (cobbDouglas K α) w w' (cobbDouglas K α x x') x x') :
    x / x' = α / (1 - α) * (w' / w) := by
  have hq : 0 < cobbDouglas K α x x' := by
    simp only [cobbDouglas]
    have := Real.rpow_pos_of_pos hx α
    have := Real.rpow_pos_of_pos hx' (1 - α)
    positivity
  have hk : 0 < x / x' := div_pos hx hx'
  have h := eq_4_2 (cobbDouglas_isHomOne K α) hx hx' hq hmin (cobbDouglas_hasDerivAt K α hk)
  simp only [cobbDouglas, Real.one_rpow, mul_one] at h
  rw [Real.rpow_sub_one hk.ne'] at h
  set k := x / x'
  have hA : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have h3 : w * k * (1 - α) - w' * α = 0 := by
    field_simp at h
    linear_combination h
  have h1α : (1 - α) ≠ 0 := by linarith
  field_simp
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 179), strict version. If moreover the inputs are interior,
`c' > 0` and `g = f(·, 1)` is differentiable at the efficient ratio, the downstream ratio is
strictly below the efficient one: `x/x' < xᵐ/x'ᵐ`. -/
theorem claim_4_2_2_r_strict {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' g' : ℝ}
    (hf : IsHomOne f) (hmono : ∀ y z y', 0 ≤ y → y ≤ z → 0 ≤ y' → f y y' ≤ f z y')
    (hsmono : ∀ y y' z', 0 < y → 0 ≤ y' → y' < z' → f y y' < f y z') (hcw : c < pw)
    (hc' : 0 < c') (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P f c c' xm xm') (hx₁ : 0 < x₁) (hx₁' : 0 < x₁') (hxm : 0 < xm)
    (hxm' : 0 < xm') (hq₁ : 0 < f x₁ x₁') (hqm : 0 < f xm xm')
    (hg : HasDerivAt (fun k => f k 1) g' (xm / xm')) :
    x₁ / x₁' < xm / xm' := by
  have hweak := claim_4_2_2_r hf hmono hsmono hcw hd hm hq₁ hqm
  rw [div_lt_div_iff₀ hx₁' hxm']
  refine lt_of_le_of_ne hweak fun heq => ?_
  have hr : x₁ / x₁' = xm / xm' := by rw [div_eq_div_iff hx₁'.ne' hxm'.ne']; exact heq
  have hc1 : IsCostMin f pw c' (f x₁ x₁') x₁ x₁' := is_downstreamChoice_costMin hd
  have e1 := eq_4_2 hf hx₁ hx₁' hq₁ hc1 (by rw [hr]; exact hg)
  have e2 := eq_4_2 hf hxm hxm' hqm (is_integrated_costMin hm) hg
  rw [hr] at e1
  have hgpos : 0 < f (xm / xm') 1 := by
    have h := hf xm' (xm / xm') 1 hxm' (div_pos hxm hxm').le zero_le_one
    rw [mul_div_cancel₀ _ hxm'.ne', mul_one] at h
    have : f (xm / xm') 1 = f xm xm' / xm' := by rw [h]; field_simp
    rw [this]
    exact div_pos hqm hxm'
  have h3 : (pw - c) * (f (xm / xm') 1 - xm / xm' * g') = 0 := by linear_combination e1 - e2
  have h4 : f (xm / xm') 1 - xm / xm' * g' = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact h
  have h5 : g' = 0 := by
    rw [h4, mul_zero] at e2
    rcases mul_eq_zero.1 e2.symm with h | h
    · linarith
    · exact h
  rw [h5, mul_zero, sub_zero] at h4
  linarith

/-- **Claim** (Tirole, p. 179, Bowman): with fixed proportions `f(x, x') = min(x, x')` there is
no input substitution: at any positive prices a cost-minimising bundle has `x = x' = q`. -/
theorem claim_4_2_2_r_fixedProportions {w w' q x x' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : IsCostMin (fun y y' => min y y') w w' q x x') : x = q ∧ x' = q := by
  obtain ⟨hx, hx', hq, hmin⟩ := h
  simp only at hq hmin
  rcases lt_trichotomy x x' with hlt | heq | hgt
  · rw [min_eq_left hlt.le] at hq
    have := hmin x x hx hx (by rw [min_self, hq])
    nlinarith
  · subst heq
    rw [min_self] at hq
    exact ⟨hq, hq⟩
  · rw [min_eq_right hgt.le] at hq
    have := hmin x' x' hx' hx' (by rw [min_self, hq])
    nlinarith

/-- **Claim** (Tirole, p. 179), Cobb-Douglas: under linear pricing `p_w > c`, `p'_w = c'`, the
downstream ratio is `[α/(1 − α)](c'/p_w)`, strictly below the efficient `[α/(1 − α)](c'/c)`. -/
theorem claim_4_2_2_r_cobbDouglas {P : ℝ → ℝ} {K α c c' pw x₁ x₁' xm xm' : ℝ} (hK : 0 < K)
    (hα : 0 < α) (hα1 : α < 1) (hc : 0 < c) (hc' : 0 < c') (hcw : c < pw)
    (hd : IsISDownstreamChoice P (cobbDouglas K α) (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P (cobbDouglas K α) c c' xm xm') (hx₁ : 0 < x₁) (hx₁' : 0 < x₁')
    (hxm : 0 < xm) (hxm' : 0 < xm') :
    x₁ / x₁' = α / (1 - α) * (c' / pw) ∧ xm / xm' = α / (1 - α) * (c' / c) ∧
      x₁ / x₁' < xm / xm' := by
  have h1 := footnote_4_16_cobbDouglas hK hα1 (hc.trans hcw) hx₁ hx₁'
    (is_downstreamChoice_costMin hd)
  have h2 := footnote_4_16_cobbDouglas hK hα1 hc hxm hxm' (is_integrated_costMin hm)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have : 0 < α / (1 - α) := div_pos hα (by linarith)
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hc' hc hcw) this

/-! ### Franchise fee (p. 180) -/

/-- Under the franchise fee `A` with `p_w = c` the downstream profit is `isProfit − A`. -/
theorem isDownstreamProfit_franchise (P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' A x x' : ℝ) :
    isDownstreamProfit P f (isFranchise c' A c) x x' = isProfit P f c c' x x' - A := by
  simp only [isDownstreamProfit, isFranchise, isProfit]
  ring

/-- **Claim** (Tirole, §4.2.2, p. 180). The franchise fee `p_w = c`,
`A = P(f(xᵐ, x'ᵐ))f(xᵐ, x'ᵐ) − cxᵐ − c'x'ᵐ` makes the downstream unit the residual claimant:
it chooses `(xᵐ, x'ᵐ)`, earns zero, the manufacturer gets `Πᵐ`, franchise contracts are
sufficient, and under `p_w = c` every downstream choice is integrated (the input mix is
efficient). -/
theorem claim_4_2_2_s {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hm : IsISIntegrated P f c c' xm xm') :
    IsISDownstreamChoice P f (isFranchise c' (isProfit P f c c' xm xm') c) xm xm' ∧
    isDownstreamProfit P f (isFranchise c' (isProfit P f c c' xm xm') c) xm xm' = 0 ∧
    isUpstreamProfit c c' f (isFranchise c' (isProfit P f c c' xm xm') c) xm xm' =
      isProfit P f c c' xm xm' ∧
    IsISSufficient P f c c' (isFranchiseClass c') ∧
    ∀ A x x', IsISDownstreamChoice P f (isFranchise c' A c) x x' →
      IsISIntegrated P f c c' x x' := by
  set K := isFranchise c' (isProfit P f c c' xm xm') c
  have hch : IsISDownstreamChoice P f K xm xm' :=
    ⟨hm.1, hm.2.1, Set.mem_univ _, fun y y' hy hy' _ => by
      simp only [K, isDownstreamProfit_franchise]
      linarith [hm.2.2 y y' hy hy']⟩
  have hz : isDownstreamProfit P f K xm xm' = 0 := by
    simp only [K, isDownstreamProfit_franchise, sub_self]
  have hu : isUpstreamProfit c c' f K xm xm' = isProfit P f c c' xm xm' := by
    simp only [K, isUpstreamProfit, isFranchise]
    ring
  refine ⟨hch, hz, hu, ⟨K, ⟨_, c, rfl⟩, xm, xm', hch, hz.ge, fun y y' hy hy' => ?_⟩, ?_⟩
  · rw [hu]
    exact hm.2.2 y y' hy hy'
  · rintro A x x' ⟨hx, hx', -, hmax⟩
    refine ⟨hx, hx', fun y y' hy hy' => ?_⟩
    have := hmax y y' hy hy' (Set.mem_univ _)
    rw [isDownstreamProfit_franchise, isDownstreamProfit_franchise] at this
    linarith

/-- **Claim** (Tirole, p. 180: "the downstream monopolist pays a lower marginal price for the
first input and therefore charges a lower price"). With constant returns, if `x > 0` under
linear pricing `p_w > c`, output under the franchise fee (`qᵐ`) is at least the linear-pricing
output, and with a decreasing inverse demand the final price is weakly lower. -/
theorem claim_4_2_2_s_price {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' : ℝ}
    (hf : IsHomOne f) (hcw : c < pw) (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P f c c' xm xm') (hx₁ : 0 < x₁) (hq₁ : 0 < f x₁ x₁')
    (hqm : 0 < f xm xm') (hP : AntitoneOn P (Set.Ioi 0)) :
    f x₁ x₁' ≤ f xm xm' ∧ P (f xm xm') ≤ P (f x₁ x₁') := by
  set q₁ := f x₁ x₁'
  set q₂ := f xm xm'
  set t := q₂ / q₁ with ht_def
  set u := q₁ / q₂ with hu_def
  have ht : 0 < t := div_pos hqm hq₁
  have hu : 0 < u := div_pos hq₁ hqm
  have htu : t * u = 1 := by rw [ht_def, hu_def]; field_simp
  have htq : t * q₁ = q₂ := by rw [ht_def]; field_simp
  have huq : u * q₂ = q₁ := by rw [hu_def]; field_simp
  have hft : f (t * x₁) (t * x₁') = q₂ := by rw [hf t x₁ x₁' ht hd.1 hd.2.1, htq]
  have hfu : f (u * xm) (u * xm') = q₁ := by rw [hf u xm xm' hu hm.1 hm.2.1, huq]
  have hA := hd.2.2.2 (t * x₁) (t * x₁') (by positivity) (mul_nonneg ht.le hd.2.1)
    (Set.mem_univ _)
  have hB := hm.2.2 (u * xm) (u * xm') (mul_nonneg hu.le hm.1) (mul_nonneg hu.le hm.2.1)
  have hC := (is_integrated_costMin hm).2.2.2 (t * x₁) (t * x₁') (by positivity)
    (mul_nonneg ht.le hd.2.1) hft
  simp only [isDownstreamProfit, isLinear, isProfit, hft, hfu] at hA hB
  have hlt : c * (t * x₁) < pw * (t * x₁) := mul_lt_mul_of_pos_right hcw (by positivity)
  have hle : q₁ ≤ q₂ := by
    by_contra hgt
    push Not at hgt
    have ht1 : t < 1 := by
      have : t * q₁ < 1 * q₁ := by rw [htq, one_mul]; exact hgt
      exact lt_of_mul_lt_mul_right this hq₁.le
    have hu1 : 1 < u := by nlinarith
    set Cm := c * xm + c' * xm'
    set C1 := pw * x₁ + c' * x₁'
    have hCm : Cm < t * C1 := by simp only [Cm, C1]; nlinarith
    have hk : (u - 1) * Cm < (u - 1) * (t * C1) := mul_lt_mul_of_pos_left hCm (by linarith)
    have e1 : (u - 1) * (t * C1) = (1 - t) * C1 := by linear_combination C1 * htu
    nlinarith
  exact ⟨hle, hP hq₁ (Set.mem_Ioi.2 hqm) hle⟩

/-! ### Tie-in together with RPM (p. 180) -/

/-- **Equation (4.1)** (Tirole, p. 180). If the tie-in prices are proportional to marginal costs,
`p_w/p'_w = c/c'`, the downstream unit's cost-minimising bundles are exactly the efficient ones
(at any output). -/
theorem eq_4_1 {f : ℝ → ℝ → ℝ} {c c' pw pw' q x x' : ℝ} (hc' : 0 < c') (hpw' : 0 < pw')
    (h41 : pw / pw' = c / c') :
    IsCostMin f pw pw' q x x' ↔ IsCostMin f c c' q x x' := by
  set μ := pw' / c' with hμ
  have hμpos : 0 < μ := div_pos hpw' hc'
  have hpw : pw = μ * c := by
    rw [div_eq_div_iff hpw'.ne' hc'.ne'] at h41
    rw [hμ]
    field_simp
    linarith
  have hpw'' : pw' = μ * c' := by rw [hμ]; field_simp
  rw [hpw, hpw'']
  constructor
  · rintro ⟨hx, hx', hq, hmin⟩
    refine ⟨hx, hx', hq, fun y y' hy hy' hyq => ?_⟩
    have := hmin y y' hy hy' hyq
    have e : μ * c * x + μ * c' * x' = μ * (c * x + c' * x') := by ring
    have e' : μ * c * y + μ * c' * y' = μ * (c * y + c' * y') := by ring
    rw [e, e'] at this
    exact le_of_mul_le_mul_left this hμpos
  · rintro ⟨hx, hx', hq, hmin⟩
    refine ⟨hx, hx', hq, fun y y' hy hy' hyq => ?_⟩
    have := mul_le_mul_of_nonneg_left (hmin y y' hy hy' hyq) hμpos.le
    linarith

/-- **Equation (4.3)** (Tirole, p. 180). The tie-in prices `p_w = μc`, `p'_w = μc'` with
`μ = pᵐqᵐ/(cxᵐ + c'x'ᵐ)` satisfy (4.1) and `p_w xᵐ + p'_w x'ᵐ = pᵐ f(xᵐ, x'ᵐ)`. -/
theorem eq_4_3 {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hCm : 0 < c * xm + c' * xm') (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') :
    let μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm')
    (μ * c) / (μ * c') = c / c' ∧ μ * c * xm + μ * c' * xm' = P (f xm xm') * f xm xm' := by
  intro μ
  have hμ : 0 < μ := div_pos (mul_pos hpm hqm) hCm
  refine ⟨mul_div_mul_left c c' hμ.ne', ?_⟩
  simp only [μ]
  field_simp

/-- **Footnote 17** (Tirole, p. 180). If `(4.3)` holds and `f` is homogeneous of degree 1, every
bundle `λ(xᵐ, x'ᵐ)`, `λ ≥ 0`, on the efficient ray costs exactly its revenue at `pᵐ`: the
downstream unit makes zero profit along the ray. -/
theorem footnote_4_17 {f : ℝ → ℝ → ℝ} (hf : IsHomOne f) {pw pw' pm xm xm' lam : ℝ}
    (hxm : 0 ≤ xm) (hxm' : 0 ≤ xm') (hlam : 0 ≤ lam) (h43 : pw * xm + pw' * xm' = pm * f xm xm') :
    pw * (lam * xm) + pw' * (lam * xm') = pm * f (lam * xm) (lam * xm') := by
  rcases hlam.eq_or_lt with h0 | hpos
  · subst h0
    simp only [zero_mul, mul_zero, add_zero, isHomOne_zero hf]
  · rw [hf lam xm xm' hpos hxm hxm']
    linear_combination lam * h43

/-- With the tie-in prices of `eq_4_3` and constant returns, revenue at `pᵐ` never exceeds the
cost of the inputs: `pᵐ f(y, y') ≤ μ(cy + c'y')`. -/
theorem is_tie_bound {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ} (hf : IsHomOne f)
    (hm : IsISIntegrated P f c c' xm xm') (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hCm : 0 < c * xm + c' * xm') (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    P (f xm xm') * f y y' ≤
      P (f xm xm') * f xm xm' / (c * xm + c' * xm') * (c * y + c' * y') := by
  set μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm') with hμ
  have hμpos : 0 < μ := div_pos (mul_pos hpm hqm) hCm
  have hμC : μ * (c * xm + c' * xm') = P (f xm xm') * f xm xm' := by
    rw [hμ]; field_simp
  rcases le_or_gt (f y y') 0 with hle | hgt
  · have : P (f xm xm') * f y y' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpm.le hle
    have : 0 ≤ μ * (c * y + c' * y') := by positivity
    linarith
  · set s := f y y' / f xm xm' with hs
    have hspos : 0 < s := div_pos hgt hqm
    have hsc := is_costMin_scale hf hspos (is_integrated_costMin hm)
    have hsq : s * f xm xm' = f y y' := by rw [hs]; field_simp
    rw [hsq] at hsc
    have h1 := hsc.2.2.2 y y' hy hy' rfl
    have h2 : s * (c * xm + c' * xm') ≤ c * y + c' * y' := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hμpos.le
    calc P (f xm xm') * f y y' = P (f xm xm') * (s * f xm xm') := by rw [hsq]
      _ = s * (μ * (c * xm + c' * xm')) := by rw [hμC]; ring
      _ = μ * (s * (c * xm + c' * xm')) := by ring
      _ ≤ _ := h3

/-- **Claim** (Tirole, §4.2.2, p. 180). Tie-in with RPM: with the prices of (4.1) and (4.3) and
RPM at `pᵐ = P(qᵐ)`, the downstream unit cannot improve on the monopoly allocation (its profit
is at most zero at every feasible bundle), it chooses `(xᵐ, x'ᵐ)` with zero profit, every choice
gives it zero profit, the manufacturer gets `Πᵐ`, and tie-ins with RPM are sufficient. -/
theorem claim_4_2_2_t {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ} (hf : IsHomOne f)
    (hm : IsISIntegrated P f c c' xm xm') (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hCm : 0 < c * xm + c' * xm') (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') :
    let μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm')
    let K := isTieRPM (μ * c) (μ * c') (P (f xm xm'))
    (∀ y y', 0 ≤ y → 0 ≤ y' → P (f y y') ∈ K.prices → isDownstreamProfit P f K y y' ≤ 0) ∧
    IsISDownstreamChoice P f K xm xm' ∧ isDownstreamProfit P f K xm xm' = 0 ∧
    (∀ x x', IsISDownstreamChoice P f K x x' → isDownstreamProfit P f K x x' = 0) ∧
    isUpstreamProfit c c' f K xm xm' = isProfit P f c c' xm xm' ∧
    IsISSufficient P f c c' isTieRPMClass := by
  intro μ K
  have hμC : μ * (c * xm + c' * xm') = P (f xm xm') * f xm xm' := by
    simp only [μ]; field_simp
  have hbound : ∀ y y', 0 ≤ y → 0 ≤ y' → P (f y y') ∈ K.prices →
      isDownstreamProfit P f K y y' ≤ 0 := by
    intro y y' hy hy' hp
    have hp' : P (f y y') = P (f xm xm') := hp
    have := is_tie_bound hf hm hc hc' hCm hpm hqm hy hy'
    simp only [isDownstreamProfit, K, isTieRPM, hp']
    simp only [μ] at this ⊢
    linarith
  have hz : isDownstreamProfit P f K xm xm' = 0 := by
    simp only [isDownstreamProfit, K, isTieRPM]
    linear_combination -hμC
  have hch : IsISDownstreamChoice P f K xm xm' :=
    ⟨hm.1, hm.2.1, rfl, fun y y' hy hy' hp => by rw [hz]; exact hbound y y' hy hy' hp⟩
  have hu : isUpstreamProfit c c' f K xm xm' = isProfit P f c c' xm xm' := by
    simp only [isUpstreamProfit, K, isTieRPM, isProfit]
    linear_combination hμC
  refine ⟨hbound, hch, hz, fun x x' hx => ?_, hu,
    ⟨K, ⟨_, _, _, rfl⟩, xm, xm', hch, hz.ge, fun y y' hy hy' => ?_⟩⟩
  · have a := hbound x x' hx.1 hx.2.1 hx.2.2.1
    have b := hx.2.2.2 xm xm' hm.1 hm.2.1 rfl
    linarith
  · rw [hu]
    exact hm.2.2 y y' hy hy'

/-! ### Competitive downstream industry (p. 181) -/

/-- **Claim** (Tirole, §4.2.2, p. 181). With a competitive downstream industry a franchise fee
with `p_w = c` is no longer sufficient: at any competitive outcome the final price equals the
structure's unit cost (no aggregate profit), no positive fee can be imposed (`A ≤ 0`), and the
manufacturer earns `A < Πᵐ` whenever `Πᵐ > 0`. -/
theorem claim_4_2_2_u {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hpos : 0 < isProfit P f c c' xm xm') (A x x' : ℝ)
    (hcomp : IsISCompetitive P f (isFranchise c' A c) x x')
    (hacc : 0 ≤ isDownstreamProfit P f (isFranchise c' A c) x x') :
    isProfit P f c c' x x' = 0 ∧ A ≤ 0 ∧
      isUpstreamProfit c c' f (isFranchise c' A c) x x' < isProfit P f c c' xm xm' := by
  have h0 := hcomp.2.2
  rw [isDownstreamProfit_franchise] at h0 hacc
  simp only [isFranchise] at h0
  have hA : A ≤ 0 := by linarith
  refine ⟨by linarith, hA, ?_⟩
  simp only [isUpstreamProfit, isFranchise]
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 181). With a competitive downstream industry a tie-in with the
prices of (4.1) and (4.3) is sufficient without RPM: `(xᵐ, x'ᵐ)` is a competitive outcome (cost
minimising at the tie-in prices, price `pᵐ` equal to unit cost) and the manufacturer gets
`Πᵐ`. -/
theorem claim_4_2_2_v {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hm : IsISIntegrated P f c c' xm xm') (hc' : 0 < c') (hCm : 0 < c * xm + c' * xm')
    (hpm : 0 < P (f xm xm')) (hqm : 0 < f xm xm') :
    let μ := P (f xm xm') * f xm xm' / (c * xm + c' * xm')
    IsISCompetitive P f (isTie (μ * c) (μ * c')) xm xm' ∧
    isUpstreamProfit c c' f (isTie (μ * c) (μ * c')) xm xm' = isProfit P f c c' xm xm' ∧
    IsISCompSufficient P f c c' isTieClass := by
  intro μ
  obtain ⟨h41, h43⟩ := eq_4_3 hCm hpm hqm
  have hμ : 0 < μ := div_pos (mul_pos hpm hqm) hCm
  have hcm : IsCostMin f (μ * c) (μ * c') (f xm xm') xm xm' :=
    (eq_4_1 hc' (mul_pos hμ hc') h41).2 (is_integrated_costMin hm)
  have hz : isDownstreamProfit P f (isTie (μ * c) (μ * c')) xm xm' = 0 := by
    simp only [isDownstreamProfit, isTie]
    linear_combination -h43
  have hcomp : IsISCompetitive P f (isTie (μ * c) (μ * c')) xm xm' :=
    ⟨Set.mem_univ _, hcm, by rw [hz, zero_add]; rfl⟩
  have hu : isUpstreamProfit c c' f (isTie (μ * c) (μ * c')) xm xm' =
      isProfit P f c c' xm xm' := by
    simp only [isUpstreamProfit, isTie, isProfit]
    linear_combination h43
  refine ⟨hcomp, hu, ⟨_, ⟨_, _, rfl⟩, xm, xm', hcomp, hz.ge, fun y y' hy hy' => ?_⟩⟩
  rw [hu]
  exact hm.2.2 y y' hy hy'

/-- **Footnote 19** (Tirole, p. 181). The adequate royalty per unit of output
`ρ = (pᵐqᵐ − cxᵐ − c'x'ᵐ)/qᵐ` collects exactly `Πᵐ` on the output `qᵐ`. -/
theorem footnote_4_19 {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ} (hqm : 0 < f xm xm') :
    (P (f xm xm') * f xm xm' - c * xm - c' * xm') / f xm xm' * f xm xm' =
      isProfit P f c c' xm xm' := by
  rw [div_mul_cancel₀ _ hqm.ne']
  rfl

/-- **Claim** (Tirole, §4.2.2, p. 181). With a competitive downstream industry a royalty on final
output is sufficient: with `p_w = c` (no input distortion) and the royalty of footnote 19,
`(xᵐ, x'ᵐ)` is a competitive outcome at the price `pᵐ` and the manufacturer gets `Πᵐ`. -/
theorem claim_4_2_2_w {P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' xm xm' : ℝ}
    (hm : IsISIntegrated P f c c' xm xm') (hqm : 0 < f xm xm') :
    let ρ := (P (f xm xm') * f xm xm' - c * xm - c' * xm') / f xm xm'
    IsISCompetitive P f (isRoyalty c' c ρ) xm xm' ∧
    isUpstreamProfit c c' f (isRoyalty c' c ρ) xm xm' = isProfit P f c c' xm xm' ∧
    IsISCompSufficient P f c c' (isRoyaltyClass c') := by
  intro ρ
  have h19 : ρ * f xm xm' = isProfit P f c c' xm xm' := footnote_4_19 hqm
  have hz : isDownstreamProfit P f (isRoyalty c' c ρ) xm xm' = 0 := by
    simp only [isDownstreamProfit, isRoyalty]
    simp only [isProfit] at h19
    linear_combination -h19
  have hcomp : IsISCompetitive P f (isRoyalty c' c ρ) xm xm' :=
    ⟨Set.mem_univ _, is_integrated_costMin hm, by rw [hz, zero_add]; rfl⟩
  have hu : isUpstreamProfit c c' f (isRoyalty c' c ρ) xm xm' = isProfit P f c c' xm xm' := by
    simp only [isUpstreamProfit, isRoyalty]
    rw [← h19]
    ring
  refine ⟨hcomp, hu, ⟨_, ⟨_, _, rfl⟩, xm, xm', hcomp, hz.ge, fun y y' hy hy' => ?_⟩⟩
  rw [hu]
  exact hm.2.2 y y' hy hy'

/-! ### Exercise 4.5: durable goods and maintenance (p. 181; Answer p. 200) -/

/-- **Exercise 4.5 (i)** (Tirole, p. 181; Answer p. 200). The expected total cost `C` of owning
one unit of the durable good permanently, `C = p_w + ∫₀^∞ αe^{−αt}e^{−rt}C dt` (breakdown hazard
`α ≥ 0`, interest rate `r > 0`), satisfies `rC = p_w(r + α)`. -/
theorem exercise_4_5_i_presentValue {pw r a C : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hC : C = pw + ∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * Real.exp (-r * t) * C) :
    r * C = pw * (r + a) := by
  have hfun : (fun t : ℝ => a * Real.exp (-a * t) * Real.exp (-r * t) * C) =
      fun t => (a * C) * Real.exp ((-(a + r)) * t) := by
    funext t
    rw [show -(a + r) * t = -a * t + -r * t by ring, Real.exp_add]
    ring
  have har : 0 < a + r := by linarith
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0] at hC
  simp only [mul_zero, Real.exp_zero] at hC
  field_simp at hC
  linear_combination hC

/-- **Exercise 4.5 (i)**: the present-value equation has the solution `C = p_w(r + α)/r`. -/
theorem exercise_4_5_i_presentValue_solution {pw r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    pw * (r + a) / r = pw + ∫ t in Set.Ioi (0 : ℝ),
      a * Real.exp (-a * t) * Real.exp (-r * t) * (pw * (r + a) / r) := by
  have hfun : (fun t : ℝ => a * Real.exp (-a * t) * Real.exp (-r * t) * (pw * (r + a) / r)) =
      fun t => (a * (pw * (r + a) / r)) * Real.exp ((-(a + r)) * t) := by
    funext t
    rw [show -(a + r) * t = -a * t + -r * t by ring, Real.exp_add]
    ring
  have har : 0 < a + r := by linarith
  rw [hfun, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **Exercise 4.5 (i)** (Tirole, p. 181). A competitive downstream industry prices the final
good at the minimal cost per unit of output and time, `r C(x') + c'x'`, where `C(y)` is the
present-value cost with maintenance `y`. Hence `p = c'x' + p_w[r + α(x')]` with `x'` minimising
the right-hand side. -/
theorem exercise_4_5_i {pw c' r p x' : ℝ} {α C : ℝ → ℝ} (hr : 0 < r)
    (hα : ∀ y, 0 ≤ y → 0 ≤ α y)
    (hC : ∀ y, 0 ≤ y → C y = pw + ∫ t in Set.Ioi (0 : ℝ),
      α y * Real.exp (-α y * t) * Real.exp (-r * t) * C y)
    (hx' : 0 ≤ x') (hmin : ∀ y, 0 ≤ y → r * C x' + c' * x' ≤ r * C y + c' * y)
    (hp : p = r * C x' + c' * x') :
    p = c' * x' + pw * (r + α x') ∧ ∀ y, 0 ≤ y → p ≤ c' * y + pw * (r + α y) := by
  have key : ∀ y, 0 ≤ y → r * C y = pw * (r + α y) := fun y hy =>
    exercise_4_5_i_presentValue hr (hα y hy) (hC y hy)
  refine ⟨by rw [hp, key x' hx']; ring, fun y hy => ?_⟩
  have := hmin y hy
  rw [key x' hx', key y hy] at this
  rw [hp, key x' hx']
  linarith

/-- **Exercise 4.5 (ii)** (Tirole, p. 181; Answer p. 200). With `α'' > 0` and `p_w > c > 0`,
`c' > 0`, the downstream industry's interior cost-minimising maintenance `x'(p_w)` (first-order
condition `c' + p_wα'(x') = 0`) strictly exceeds the vertically integrated one `x'(c)`
(`c' + cα'(x') = 0`): it consumes too much maintenance. -/
theorem exercise_4_5_ii {c pw c' r xi xd : ℝ} {α α' α'' : ℝ → ℝ} (hc : 0 < c) (hcw : c < pw)
    (hc' : 0 < c') (hα : ∀ y, 0 < y → HasDerivAt α (α' y) y)
    (hα' : ∀ y, 0 < y → HasDerivAt α' (α'' y) y) (hα'' : ∀ y, 0 < y → 0 < α'' y)
    (hxi : 0 < xi) (hxd : 0 < xd)
    (hmi : ∀ y, 0 < y → c' * xi + c * (r + α xi) ≤ c' * y + c * (r + α y))
    (hmd : ∀ y, 0 < y → c' * xd + pw * (r + α xd) ≤ c' * y + pw * (r + α y)) :
    xi < xd := by
  have foc : ∀ w z, 0 < z → (∀ y, 0 < y → c' * z + w * (r + α z) ≤ c' * y + w * (r + α y)) →
      c' + w * α' z = 0 := by
    intro w z hz hmin
    have hloc : IsLocalMin (fun y => c' * y + w * (r + α y)) z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun y hy => hmin y hy
    have hd := ((hasDerivAt_id' z).const_mul c').add (((hα z hz).const_add r).const_mul w)
    have := hloc.hasDerivAt_eq_zero hd
    linear_combination this
  have h1 := foc c xi hxi hmi
  have h2 := foc pw xd hxd hmd
  have hmono : StrictMonoOn α' (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun y hy => (hα' y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [(hα' y hy).deriv]
    exact hα'' y hy
  have hlt : α' xi < α' xd := by
    by_contra hle
    rw [not_lt] at hle
    have ha : α' xi < 0 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hle (hc.trans hcw).le
    have h4 := mul_lt_mul_of_neg_right hcw ha
    linarith
  exact (hmono.lt_iff_lt (Set.mem_Ioi.2 hxi) (Set.mem_Ioi.2 hxd)).1 hlt

/-- **Exercise 4.5 (ii)**, the remedy (Tirole, p. 181; Answer p. 200: "sufficient restraints
include a tie-in and a royalty"). Tying maintenance at the price `c'p_w/c` (proportional to
marginal costs, as in (4.1)), or selling the durable good at `p_w = c` with a royalty `ρ` per unit
of output, makes the downstream industry choose exactly the vertically integrated
maintenance levels. -/
theorem exercise_4_5_ii_remedy {c pw c' r ρ : ℝ} {α : ℝ → ℝ} (hc : 0 < c) (hpw : 0 < pw)
    (y : ℝ) :
    ((∀ z, 0 ≤ z → c' * pw / c * y + pw * (r + α y) ≤ c' * pw / c * z + pw * (r + α z)) ↔
      ∀ z, 0 ≤ z → c' * y + c * (r + α y) ≤ c' * z + c * (r + α z)) ∧
    ((∀ z, 0 ≤ z → c' * y + c * (r + α y) + ρ ≤ c' * z + c * (r + α z) + ρ) ↔
      ∀ z, 0 ≤ z → c' * y + c * (r + α y) ≤ c' * z + c * (r + α z)) := by
  have e : ∀ z, c' * pw / c * z + pw * (r + α z) = pw / c * (c' * z + c * (r + α z)) := by
    intro z
    field_simp
  refine ⟨?_, forall₂_congr fun z _ => add_le_add_iff_right ρ⟩
  simp only [e]
  exact forall₂_congr fun z _ => mul_le_mul_iff_of_pos_left (div_pos hpw hc)

/-- **Exercise 4.5 (iii)** (Tirole, p. 181; Answer p. 200). The analogy with input substitution:
with the fictitious input `x ≡ r + α(x')`, choosing maintenance `x'` to minimise
`c'x' + p_w[r + α(x')]` is the cost-minimisation problem `min c'x' + p_w x` over the input
requirement set `{(x, x') : x' ≥ 0, x ≥ r + α(x')}`. -/
theorem exercise_4_5_iii {pw c' r y : ℝ} {α : ℝ → ℝ} (hpw : 0 < pw) :
    (∀ z, 0 ≤ z → c' * y + pw * (r + α y) ≤ c' * z + pw * (r + α z)) ↔
      ∀ x z, 0 ≤ z → r + α z ≤ x → c' * y + pw * (r + α y) ≤ c' * z + pw * x := by
  constructor
  · intro h x z hz hx
    have := h z hz
    nlinarith
  · intro h z hz
    exact h _ z hz le_rfl

/-- **Exercise 4.5 (iii)**, shape of the isoquant (Answer p. 200: `dx/dx' < 0`, `d²x/dx'² > 0`).
If `α' < 0` the fictitious input `x(x') = r + α(x')` is strictly decreasing (the inputs are
substitutes), and if `α` is convex the input requirement set is convex. -/
theorem exercise_4_5_iii_shape {r : ℝ} {α α' : ℝ → ℝ}
    (hα : ∀ y, 0 < y → HasDerivAt α (α' y) y) (hneg : ∀ y, 0 < y → α' y < 0)
    (hconv : ConvexOn ℝ (Set.Ici 0) α) :
    StrictAntiOn (fun y => r + α y) (Set.Ioi 0) ∧
      Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ r + α p.2 ≤ p.1} := by
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y hy => ((hα y hy).continuousAt.const_add r).continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    rw [((hα y hy).const_add r).deriv]
    exact hneg y hy
  · rintro ⟨p1, p2⟩ ⟨hp2, hp⟩ ⟨q1, q2⟩ ⟨hq2, hq⟩ a b ha hb hab
    change 0 ≤ (a • (p1, p2) + b • (q1, q2)).2 ∧
      r + α (a • (p1, p2) + b • (q1, q2)).2 ≤ (a • (p1, p2) + b • (q1, q2)).1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp2 hq2 ⊢
    refine ⟨by positivity, ?_⟩
    have := hconv.2 (Set.mem_Ici.2 hp2) (Set.mem_Ici.2 hq2) ha hb hab
    simp only [smul_eq_mul] at this
    have h1 := mul_le_mul_of_nonneg_left hp ha
    have h2 := mul_le_mul_of_nonneg_left hq hb
    have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    linarith

/-! ### A Cobb-Douglas example -/

/-- The Cobb-Douglas `2x^{1/2}(x')^{1/2}` is `2√(xx')` on the non-negative orthant. -/
theorem cobbDouglas_half {x x' : ℝ} (hx : 0 ≤ x) :
    cobbDouglas 2 (1 / 2) x x' = 2 * Real.sqrt (x * x') := by
  simp only [cobbDouglas]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hx]
  ring

/-- A worked example of the model: `f(x, x') = 2√(xx')`, inverse demand `P(q) = 1 − q`, costs
`c = c' = 1/4`. The integrated inputs are `xᵐ = x'ᵐ = 3/16` (output `3/8`, `Πᵐ = 9/64`). Under
linear pricing `p_w = 1` the downstream monopolist chooses `(1/16, 1/4)` (output `1/4`), with
the strictly distorted ratio `1/4 < 1`; `f(·, 1)` is strictly concave on `(0, ∞)`. This
instantiates the hypotheses of `claim_4_2_2_r`, `claim_4_2_2_r_strict`,
`claim_4_2_2_r_cobbDouglas`, `claim_4_2_2_s_price`, `claim_4_2_2_t`, `claim_4_2_2_v`,
`footnote_4_16_rays` and `footnote_4_16_cobbDouglas`. -/
theorem is_instance :
    IsISIntegrated (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (1 / 4) (1 / 4) (3 / 16) (3 / 16) ∧
    IsISDownstreamChoice (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (isLinear (1 / 4) 1)
      (1 / 16) (1 / 4) ∧
    cobbDouglas 2 (1 / 2) (3 / 16) (3 / 16) = 3 / 8 ∧
    cobbDouglas 2 (1 / 2) (1 / 16) (1 / 4) = 1 / 4 ∧
    (1 / 16 : ℝ) / (1 / 4) < (3 / 16) / (3 / 16) ∧
    StrictConcaveOn ℝ (Set.Ioi 0) (fun k => cobbDouglas 2 (1 / 2) k 1) ∧
    (∀ y z y', 0 ≤ y → y ≤ z → 0 ≤ y' →
      cobbDouglas 2 (1 / 2) y y' ≤ cobbDouglas 2 (1 / 2) z y') ∧
    (∀ y y' z', 0 < y → 0 ≤ y' → y' < z' →
      cobbDouglas 2 (1 / 2) y y' < cobbDouglas 2 (1 / 2) y z') := by
  have hm : cobbDouglas 2 (1 / 2) (3 / 16) (3 / 16) = 3 / 8 := by
    rw [cobbDouglas_half (by norm_num), Real.sqrt_mul_self (by norm_num)]
    norm_num
  have hd : cobbDouglas 2 (1 / 2) (1 / 16) (1 / 4) = 1 / 4 := by
    rw [cobbDouglas_half (by norm_num), show (1 / 16 : ℝ) * (1 / 4) = 1 / 8 * (1 / 8) by norm_num,
      Real.sqrt_mul_self (by norm_num)]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, fun y y' hy hy' => ?_⟩,
    ⟨by norm_num, by norm_num, Set.mem_univ _, fun y y' hy hy' _ => ?_⟩, hm, hd,
    by norm_num, ?_, ?_, ?_⟩
  · simp only [isProfit, hm, cobbDouglas_half hy]
    have hs := Real.sq_sqrt (mul_nonneg hy hy')
    have hs0 := Real.sqrt_nonneg (y * y')
    have hle : Real.sqrt (y * y') ≤ (y + y') / 2 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg (y - y')])
    nlinarith [sq_nonneg (Real.sqrt (y * y') - 3 / 16)]
  · simp only [isDownstreamProfit, isLinear, hd, cobbDouglas_half hy]
    have hs0 := Real.sqrt_nonneg (y * y')
    have hle : Real.sqrt (y * y') ≤ y + y' / 4 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg (y - y' / 4)])
    nlinarith [sq_nonneg (Real.sqrt (y * y') - 1 / 8)]
  · refine ⟨convex_Ioi 0, fun x hx z hz hxz a b ha hb hab => ?_⟩
    have h := (Real.strictConcaveOn_rpow (p := 1 / 2) (by norm_num) (by norm_num)).2
      (Set.mem_Ici.2 (Set.mem_Ioi.1 hx).le) (Set.mem_Ici.2 (Set.mem_Ioi.1 hz).le) hxz ha hb hab
    simp only [smul_eq_mul, cobbDouglas, Real.one_rpow, mul_one] at h ⊢
    linarith
  · intro y z y' hy hyz hy'
    rw [cobbDouglas_half hy, cobbDouglas_half (hy.trans hyz)]
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hyz hy')
    linarith
  · intro y y' z' hy hy' hlt
    rw [cobbDouglas_half hy.le, cobbDouglas_half hy.le]
    have := Real.sqrt_lt_sqrt (mul_nonneg hy.le hy') (mul_lt_mul_of_pos_left hlt hy)
    linarith

/-! ### Welfare in Example 3 (p. 177) -/

/-- Welfare in Example 3 at the inputs `(x, x')`: consumer surplus `∫_{P(q)}^∞ D` at the final
price `P(q)`, `q = f(x, x')` (`consumerSurplusAt`, as for Example 1), plus the vertical
structure's profit `isProfit` (Tirole, §4.2.2, p. 177). Here `D` is the demand whose inverse is
`P`. -/
noncomputable def isWelfare (D P : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (c c' x x' : ℝ) : ℝ :=
  consumerSurplusAt D (P (f x x')) + isProfit P f c c' x x'

/-- **Claim** (Tirole, §4.2.2, p. 177: "The same conclusion holds for ... examples 2 and 3"),
Example 3. With constant returns, a decreasing inverse demand `P`, linear pricing `p_w > c` with
`x > 0` and positive outputs, compared with the integrated (franchise-fee, `claim_4_2_2_s`)
outcome: the vertical structure makes (weakly) more money, so does the manufacturer, consumers
face a (weakly) lower price, and consumer surplus `∫_p^∞ D` and welfare are (weakly) higher, for
any demand `D` that is non-negative and integrable above the integrated price. -/
theorem claim_4_2_2_n_example3 {D P : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c c' pw x₁ x₁' xm xm' : ℝ}
    (hf : IsHomOne f) (hcw : c < pw) (hd : IsISDownstreamChoice P f (isLinear c' pw) x₁ x₁')
    (hm : IsISIntegrated P f c c' xm xm') (hx₁ : 0 < x₁) (hq₁ : 0 < f x₁ x₁')
    (hqm : 0 < f xm xm') (hP : AntitoneOn P (Set.Ioi 0))
    (hD0 : ∀ p, P (f xm xm') < p → 0 ≤ D p)
    (hint : MeasureTheory.IntegrableOn D (Set.Ioi (P (f xm xm')))) :
    isProfit P f c c' x₁ x₁' ≤ isProfit P f c c' xm xm' ∧
    isUpstreamProfit c c' f (isLinear c' pw) x₁ x₁' ≤ isProfit P f c c' xm xm' ∧
    P (f xm xm') ≤ P (f x₁ x₁') ∧
    consumerSurplusAt D (P (f x₁ x₁')) ≤ consumerSurplusAt D (P (f xm xm')) ∧
    isWelfare D P f c c' x₁ x₁' ≤ isWelfare D P f c c' xm xm' := by
  have hprof := hm.2.2 x₁ x₁' hd.1 hd.2.1
  have hlow := (claim_4_2_2_s_price hf hcw hd hm hx₁ hq₁ hqm hP).2
  have h0 := hd.2.2.2 0 0 le_rfl le_rfl (Set.mem_univ _)
  have hdown : 0 ≤ isDownstreamProfit P f (isLinear c' pw) x₁ x₁' := by
    simp only [isDownstreamProfit, isLinear, isHomOne_zero hf] at h0 ⊢
    linarith
  have hsum := is_downstream_add_upstream P f c c' (isLinear c' pw) x₁ x₁'
  have hCS : consumerSurplusAt D (P (f x₁ x₁')) ≤ consumerSurplusAt D (P (f xm xm')) := by
    unfold consumerSurplusAt
    refine MeasureTheory.setIntegral_mono_set hint ?_ (Set.Ioi_subset_Ioi hlow).eventuallyLE
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun x hx => hD0 x hx)
  refine ⟨hprof, by linarith, hlow, hCS, ?_⟩
  unfold isWelfare
  linarith

/-- **Claim** (Tirole, §4.2.2, p. 177), Example 3 instance (the data of `is_instance`): with
`P(q) = 1 − q`, its demand `D(p) = max(1 − p, 0)`, `f = 2√(xx')`, `c = c' = 1/4` and
`p_w = 1`, the final price falls from `3/4` to `5/8` and consumer surplus and welfare rise. -/
theorem claim_4_2_2_n_example3_instance :
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 → max (1 - (1 - q)) 0 = q) ∧
    consumerSurplusAt (fun p => max (1 - p) 0) (3 / 4) ≤
      consumerSurplusAt (fun p => max (1 - p) 0) (5 / 8) ∧
    isWelfare (fun p => max (1 - p) 0) (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (1 / 4) (1 / 4)
        (1 / 16) (1 / 4) ≤
      isWelfare (fun p => max (1 - p) 0) (fun q => 1 - q) (cobbDouglas 2 (1 / 2)) (1 / 4) (1 / 4)
        (3 / 16) (3 / 16) := by
  obtain ⟨hm, hd, hqm, hq₁, -⟩ := is_instance
  have hI : ∀ a : ℝ, MeasureTheory.IntegrableOn (fun p : ℝ => max (1 - p) 0) (Set.Ioi a) := by
    intro a
    have h1 : MeasureTheory.IntegrableOn (fun p : ℝ => max (1 - p) 0) (Set.Icc a 1) :=
      ((continuous_const.sub continuous_id).max continuous_const).integrableOn_Icc
    have h2 : MeasureTheory.IntegrableOn (fun p : ℝ => max (1 - p) 0) (Set.Ioi 1) :=
      MeasureTheory.integrableOn_zero.congr_fun (fun x hx => by
        simp only [Set.mem_Ioi] at hx
        exact (max_eq_right (by linarith)).symm) measurableSet_Ioi
    refine (h1.union h2).mono_set fun x hx => ?_
    by_cases h : x ≤ 1
    · exact Or.inl ⟨(Set.mem_Ioi.1 hx).le, h⟩
    · exact Or.inr (Set.mem_Ioi.2 (not_le.1 h))
  have hP : AntitoneOn (fun q : ℝ => 1 - q) (Set.Ioi 0) := fun x _ y _ hxy => by
    simp only
    linarith
  have h := claim_4_2_2_n_example3 (D := fun p => max (1 - p) 0) (cobbDouglas_isHomOne 2 (1 / 2))
    (by norm_num : (1 / 4 : ℝ) < 1) hd hm (by norm_num) (by rw [hq₁]; norm_num)
    (by rw [hqm]; norm_num) hP (fun p _ => le_max_right _ _) (hI _)
  obtain ⟨-, -, -, hCS, hW⟩ := h
  simp only [hqm, hq₁] at hCS
  norm_num at hCS
  refine ⟨fun q hq hq1 => ?_, hCS, hW⟩
  rw [sub_sub_cancel]
  exact max_eq_left hq

end TIO.VerticalControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Intrabrand competition

Tirole, §4.3, pp. 181-185, Exercise 4.6 with its Answer (p. 200), and the verbal §4.4-§4.5
(pp. 185-186).

**Model (§4.3.1, Caillaud-Rey).** The services model of `DownstreamMoralHazard` (`D(p, s)`,
per-unit service cost `Φ(s)`, integrated `(pᵐ, sᵐ)` = `IsMHIntegrated`), with identical consumers
whose net surplus `S(p, s)` has `∂S/∂p = −D` (`ccr_surplus_hasDerivAt_price` for
`S = ∫_p^∞ D`). Retail competition at the wholesale price `p_w` (`IsCompetitiveRetail`) picks
the package maximising `S` subject to zero profit `p = p_w + Φ(s)`.

**Results.**
* `eq_4_4`, `eq_4_5`: the integrated and the competitive first-order conditions for services.
* `claim_4_3_1_a` (differentiation under the integral, dominated hypotheses),
  `claim_4_3_1_a_separable`, `claim_4_3_1_a_instance`: `∂S/∂s = ∫_p^∞ ∂D/∂s`.
* `claim_4_3_1_b`: at the fictitious wholesale price `pᵐ − Φ(sᵐ)` the competitive objective has
  slope "marginal surplus − marginal revenue" at `sᵐ`, so competition moves services up or down;
  `claim_4_3_1_b_tooMany`, `claim_4_3_1_b_tooFew`: explicit instances of each direction.
* `claim_4_3_1_c`: competition maximises welfare given `p_w`;
  `claim_4_3_1_c_integrationWorse`, `claim_4_3_1_c_integrationBetter`: the welfare effect of
  vertical integration is ambiguous (two instances, with the monopolist choosing `p_w`).
* `footnote_4_23`, `footnote_4_23_instance`: the fictitious wholesale price; exclusive
  territories with a franchise fee give `Πᵐ`; eliminating retail competition can raise profit.
* `exercise_4_6_i_fee`, `exercise_4_6_i`, `exercise_4_6_i_instance`: under competition the fee is
  driven to zero, and a franchise fee is sufficient only if linear pricing already is.
* `exercise_4_6_ii`, `exercise_4_6_ii_instance`: RPM at `pᵐ` with `p_w = pᵐ − Φ(sᵐ)` is
  sufficient; `exercise_4_6_ii_quantityFixing`: so is quantity fixing.
* `claim_4_3_2_a`, `claim_4_3_2_a_instance` (§4.3.2): in the polar free-riding model (two
  retailers, `hxProfit`) every Bertrand equilibrium has `p = p_w` and no services.
* `claim_4_3_5_a_bertrand` (MWG Proposition 12.C.1, imported), `claim_4_3_5_a`,
  `claim_4_3_5_a_instance` (§4.3.5): dealers buying at `c` price at `c`; RPM above `c` gives the
  cartel a profit and strictly lowers total surplus.

**Departures.** "Too few or too many services" is made precise as the direction in which
consumers' preferred zero-profit package moves away from `sᵐ` at the fictitious wholesale
price; the welfare ambiguity compares the integrated outcome with the linear-pricing equilibrium
in which the monopolist chooses `p_w` against every competitive outcome. Under a franchise fee
competition yields zero operating profit, so retailers accept only `A ≤ 0`. Under RPM the
retailers compete in services subject to not losing money; uniqueness of `sᵐ` needs that
`Φ(s) ≤ Φ(sᵐ)` only for `s ≤ sᵐ` and `S(pᵐ, ·)` lower to the left. The free-riding model has two
retailers, visitors and buyers shared equally at ties, `Φ` charged per visiting consumer, and
demand positive and continuous in the price. §4.3.2's Mathewson-Winter claim (`p_w < c`) is
cited only; §4.3.3, §4.3.4, §4.4 and §4.5 are verbal.
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### §4.3.1 The Caillaud-Rey model (p. 182) -/

/-- Retail competition at the wholesale price `p_w` (Tirole, §4.3.1, p. 182): retailers offer
consumers their most preferred package subject to not losing money, i.e. `(p, s)` maximises the
net surplus `S(p, s)` subject to the zero-profit condition `p = p_w + Φ(s)`. -/
def IsCompetitiveRetail (S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p s : ℝ) : Prop :=
  p = pw + Φ s ∧ ∀ s', S (pw + Φ s') s' ≤ S p s

/-- The net consumer surplus `S(p, s) = ∫_p^∞ D(u, s) du` has `∂S/∂p = −D(p, s)` (Tirole, p. 182):
for continuous `D(·, s)` integrable on `(a, ∞)`, at every `p > a`. -/
theorem ccr_surplus_hasDerivAt_price {f : ℝ → ℝ} {a p : ℝ} (hap : a < p) (hf : Continuous f)
    (hint : MeasureTheory.IntegrableOn f (Set.Ioi a)) :
    HasDerivAt (fun q => ∫ u in Set.Ioi q, f u) (-f p) p := by
  have h1 : HasDerivAt (fun q => (∫ u in Set.Ioi a, f u) - ∫ u in a..q, f u) (0 - f p) p :=
    (hasDerivAt_const p _).sub (hf.integral_hasStrictDerivAt a p).hasDerivAt
  rw [zero_sub] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hap] with q hq
  have := intervalIntegral.integral_Ioi_sub_Ioi hint (le_of_lt hq)
  linarith

/-- **Equation (4.4)** (Tirole, §4.3.1, p. 182). The first-order condition for services of the
vertically integrated structure: at an integrated `(pᵐ, sᵐ)` with `D(pᵐ, ·)` and `Φ`
differentiable at `sᵐ`, `[pᵐ − c − Φ(sᵐ)] ∂D/∂s = Φ'(sᵐ) D`. -/
theorem eq_4_4 {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm Ds Φ' : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hD : HasDerivAt (D pm) Ds sm) (hΦ : HasDerivAt Φ Φ' sm) :
    (pm - c - Φ sm) * Ds = Φ' * D pm sm := by
  have hd : HasDerivAt (mhAggregateProfit c D Φ pm)
      ((0 - Φ') * D pm sm + (pm - c - Φ sm) * Ds) sm :=
    ((hasDerivAt_const sm (pm - c)).sub hΦ).mul hD
  have h0 := (show IsLocalMax (mhAggregateProfit c D Φ pm) sm from
    Filter.Eventually.of_forall fun s => hm.2 pm s hm.1).hasDerivAt_eq_zero hd
  linear_combination h0

/-- The derivative of the competitive objective `s ↦ S(p_w + Φ(s), s)` at `s` with
`p = p_w + Φ(s)`: `∂S/∂s + Φ'(s) ∂S/∂p = ∂S/∂s − Φ'(s) D`, for `S` differentiable at `(p, s)`
with partial derivatives `−D(p, s)` and `S_s`. -/
theorem ccr_competitive_hasDerivAt {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pw p s Ss Φ' : ℝ}
    (hp : p = pw + Φ s) (hS : DifferentiableAt ℝ (fun x : ℝ × ℝ => S x.1 x.2) (p, s))
    (hSp : HasDerivAt (fun q => S q s) (-D p s) p) (hSs : HasDerivAt (S p) Ss s)
    (hΦ : HasDerivAt Φ Φ' s) :
    HasDerivAt (fun t => S (pw + Φ t) t) (Ss - Φ' * D p s) s := by
  set L := fderiv ℝ (fun x : ℝ × ℝ => S x.1 x.2) (p, s)
  have hF := hS.hasFDerivAt
  have h1 : HasDerivAt (fun q => S q s) (L (1, 0)) p :=
    hF.comp_hasDerivAt (f := fun q : ℝ => (q, s)) p
      ((hasDerivAt_id' p).prodMk (hasDerivAt_const p s))
  have h2 : HasDerivAt (S p) (L (0, 1)) s :=
    hF.comp_hasDerivAt (f := fun t : ℝ => (p, t)) s
      ((hasDerivAt_const s p).prodMk (hasDerivAt_id' s))
  have e1 := h1.unique hSp
  have e2 := h2.unique hSs
  have hpath : HasDerivAt (fun t => (pw + Φ t, t)) (Φ', (1 : ℝ)) s :=
    ((hasDerivAt_const s pw).add hΦ |>.congr_deriv (zero_add Φ')).prodMk (hasDerivAt_id' s)
  have hF' : HasFDerivAt (fun x : ℝ × ℝ => S x.1 x.2) L (pw + Φ s, s) := by
    rw [← hp]; exact hF
  have h3 := hF'.comp_hasDerivAt (f := fun t => (pw + Φ t, t)) s hpath
  have hL : L (Φ', 1) = Φ' * L (1, 0) + L (0, 1) := by
    have : ((Φ', 1) : ℝ × ℝ) = Φ' • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  rw [hL, e1, e2] at h3
  rw [show Ss - Φ' * D p s = Φ' * -D p s + Ss by ring]
  exact h3

/-- **Equation (4.5)** (Tirole, §4.3.1, p. 182). The first-order condition for services under
retail competition: at a competitive `(p, s)` (maximising `S(p_w + Φ(s), s)`), with `S`
differentiable, `∂S/∂p = −D` and `Φ` differentiable, `∂S/∂s = Φ'(s) D`. -/
theorem eq_4_5 {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pw p s Ss Φ' : ℝ}
    (hc : IsCompetitiveRetail S Φ pw p s)
    (hS : DifferentiableAt ℝ (fun x : ℝ × ℝ => S x.1 x.2) (p, s))
    (hSp : HasDerivAt (fun q => S q s) (-D p s) p) (hSs : HasDerivAt (S p) Ss s)
    (hΦ : HasDerivAt Φ Φ' s) : Ss = Φ' * D p s := by
  have hd := ccr_competitive_hasDerivAt hc.1 hS hSp hSs hΦ
  have hmax : IsLocalMax (fun t => S (pw + Φ t) t) s := by
    refine Filter.Eventually.of_forall fun t => ?_
    change S (pw + Φ t) t ≤ S (pw + Φ s) s
    rw [← hc.1]
    exact hc.2 t
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **Claim** (Tirole, §4.3.1, p. 182). The marginal surplus embodies the increase in demand for
all inframarginal units: `∂S/∂s = ∫_p^∞ ∂D/∂s(u, s) du`, for `S(p, s) = ∫_p^∞ D(u, s) du`.
Differentiation under the integral sign, with explicit hypotheses: `D(·, s)` measurable for `s`
near `s₀` and integrable on `(p, ∞)` at `s₀`, and `∂D/∂s` existing on a neighbourhood `U` of `s₀`
with an integrable dominating bound. -/
theorem claim_4_3_1_a {D Ds : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {p s₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 s₀)
    (hmeas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable (fun u => D u s)
      (MeasureTheory.volume.restrict (Set.Ioi p)))
    (hint : MeasureTheory.IntegrableOn (fun u => D u s₀) (Set.Ioi p))
    (hDsmeas : MeasureTheory.AEStronglyMeasurable (fun u => Ds u s₀)
      (MeasureTheory.volume.restrict (Set.Ioi p)))
    (hbound : ∀ u ∈ Set.Ioi p, ∀ s ∈ U, |Ds u s| ≤ bound u)
    (hbint : MeasureTheory.IntegrableOn bound (Set.Ioi p))
    (hdiff : ∀ u ∈ Set.Ioi p, ∀ s ∈ U, HasDerivAt (fun s => D u s) (Ds u s) s) :
    HasDerivAt (fun s => ∫ u in Set.Ioi p, D u s) (∫ u in Set.Ioi p, Ds u s₀) s₀ := by
  have hb : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi p)), ∀ s ∈ U, ‖Ds u s‖ ≤ bound u :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun u hu s hs => by
        rw [Real.norm_eq_abs]; exact hbound u hu s hs)
  have hd : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi p)), ∀ s ∈ U,
      HasDerivAt (fun s => D u s) (Ds u s) s :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hdiff)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s u => D u s)
    (F' := fun s u => Ds u s) hU hmeas hint hDsmeas hb hbint hd).2

/-- **Claim** (Tirole, §4.3.1, p. 182), the separable class `D(u, s) = g(s)h(u)`: then
`∂S/∂s = ∫_p^∞ g'(s)h(u) du` with no integrability hypothesis. -/
theorem claim_4_3_1_a_separable {g h : ℝ → ℝ} {p s g' : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => ∫ u in Set.Ioi p, g s * h u) (∫ u in Set.Ioi p, g' * h u) s := by
  simp only [MeasureTheory.integral_const_mul]
  exact hg.mul_const _

/-- **Claim** (Tirole, §4.3.1, p. 182), instance of the hypotheses of `claim_4_3_1_a`:
`D(u, s) = s e^{−u}`, `∂D/∂s = e^{−u}` with bound `e^{−u}`, so `∂S/∂s = e^{−p}`; also
`S(p, s) = s e^{−p}` and `∂S/∂p = −D(p, s)`. -/
theorem claim_4_3_1_a_instance (p s₀ : ℝ) :
    HasDerivAt (fun s => ∫ u in Set.Ioi p, s * Real.exp (-u))
      (∫ u in Set.Ioi p, Real.exp (-u)) s₀ ∧
    (∫ u in Set.Ioi p, Real.exp (-u)) = Real.exp (-p) ∧
    (∀ s q, ∫ u in Set.Ioi q, s * Real.exp (-u) = s * Real.exp (-q)) ∧
    HasDerivAt (fun q => ∫ u in Set.Ioi q, s₀ * Real.exp (-u)) (-(s₀ * Real.exp (-p))) p := by
  have hcont : Continuous fun u : ℝ => Real.exp (-u) := by fun_prop
  refine ⟨claim_4_3_1_a (D := fun u s => s * Real.exp (-u)) (Ds := fun u _ => Real.exp (-u))
    (U := Set.univ) (bound := fun u => Real.exp (-u)) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (continuous_const.mul hcont).aestronglyMeasurable)
    ((integrableOn_exp_neg_Ioi p).const_mul s₀) hcont.aestronglyMeasurable
    (fun u _ s _ => by rw [abs_of_pos (Real.exp_pos _)])
    (integrableOn_exp_neg_Ioi p) (fun u _ s _ => by
      simpa using (hasDerivAt_id s).mul_const (Real.exp (-u))), integral_exp_neg_Ioi p,
    fun s q => ?_, ?_⟩
  · rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi]
  · exact ccr_surplus_hasDerivAt_price (a := p - 1) (by linarith)
      (continuous_const.mul hcont) ((integrableOn_exp_neg_Ioi (p - 1)).const_mul s₀)

/-! ### Too few or too many services (p. 182) -/

/-- `t − A eᵗ ≤ −log A − 1` for `A > 0` (maximum at `t = −log A`). -/
theorem ccr_exp_tangent {A : ℝ} (hA : 0 < A) (t : ℝ) : t - A * Real.exp t ≤ -Real.log A - 1 := by
  have h1 := Real.add_one_le_exp (t + Real.log A)
  rw [Real.exp_add, Real.exp_log hA] at h1
  linarith [mul_comm A (Real.exp t)]

/-- The maximum in `ccr_exp_tangent` is attained only at `t = −log A`. -/
theorem ccr_exp_tangent_eq {A : ℝ} (hA : 0 < A) {t : ℝ}
    (h : -Real.log A - 1 ≤ t - A * Real.exp t) : t = -Real.log A := by
  by_contra hne
  have h1 := Real.add_one_lt_exp (show t + Real.log A ≠ 0 from fun h' => hne (by linarith))
  rw [Real.exp_add, Real.exp_log hA] at h1
  linarith [mul_comm A (Real.exp t)]

/-- A positive derivative at `x` gives a point to the right with a strictly higher value. -/
theorem ccr_exists_gt_of_deriv_pos {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x)
    (h : 0 < f') : ∃ y, x < y ∧ f x < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y :=
    h1.filter_mono (nhdsWithin_mono x fun y (hy : x < y) => ne_of_gt hy)
  obtain ⟨y, hy, hxy⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨y, hxy, ?_⟩
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hxy)] at hy
  linarith

/-- A negative derivative at `x` gives a point to the left with a strictly higher value. -/
theorem ccr_exists_lt_of_deriv_neg {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x)
    (h : f' < 0) : ∃ y, y < x ∧ f x < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (gt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 :=
    h1.filter_mono (nhdsWithin_mono x fun y (hy : y < x) => ne_of_lt hy)
  obtain ⟨y, hy, hxy⟩ := (h2.and self_mem_nhdsWithin).exists
  refine ⟨y, hxy, ?_⟩
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hxy)] at hy
  linarith

/-- **Claim** (Tirole, §4.3.1, p. 182). Comparing (4.4) and (4.5): at the integrated `(pᵐ, sᵐ)`
and the fictitious wholesale price `p_w = pᵐ − Φ(sᵐ)` (fn 23), the derivative of the competitive
objective `s ↦ S(p_w + Φ(s), s)` at `sᵐ` is the marginal surplus minus the marginal revenue,
`∂S/∂s − [pᵐ − c − Φ(sᵐ)]∂D/∂s`. If the marginal surplus is larger, consumers strictly prefer a
zero-profit package with MORE services than `sᵐ` (competition provides too many services); if
smaller, one with FEWER services (too few); in either case `(pᵐ, sᵐ)` is not a competitive
outcome. -/
theorem claim_4_3_1_b {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm Ds Ss Φ' : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hD : HasDerivAt (D pm) Ds sm) (hΦ : HasDerivAt Φ Φ' sm)
    (hS : DifferentiableAt ℝ (fun x : ℝ × ℝ => S x.1 x.2) (pm, sm))
    (hSp : HasDerivAt (fun q => S q sm) (-D pm sm) pm) (hSs : HasDerivAt (S pm) Ss sm) :
    HasDerivAt (fun s => S (pm - Φ sm + Φ s) s) (Ss - (pm - c - Φ sm) * Ds) sm ∧
    ((pm - c - Φ sm) * Ds < Ss → ∃ s, sm < s ∧ S pm sm < S (pm - Φ sm + Φ s) s) ∧
    (Ss < (pm - c - Φ sm) * Ds → ∃ s, s < sm ∧ S pm sm < S (pm - Φ sm + Φ s) s) ∧
    (Ss ≠ (pm - c - Φ sm) * Ds → ¬ IsCompetitiveRetail S Φ (pm - Φ sm) pm sm) := by
  have hp : pm = pm - Φ sm + Φ sm := by ring
  have hd := ccr_competitive_hasDerivAt hp hS hSp hSs hΦ
  rw [← eq_4_4 hm hD hΦ] at hd
  have hval : S (pm - Φ sm + Φ sm) sm = S pm sm := by rw [← hp]
  refine ⟨hd, fun h => ?_, fun h => ?_, fun hne hc => hne (?_)⟩
  · obtain ⟨y, hy, hlt⟩ := ccr_exists_gt_of_deriv_pos hd (by linarith)
    exact ⟨y, hy, by rwa [hval] at hlt⟩
  · obtain ⟨y, hy, hlt⟩ := ccr_exists_lt_of_deriv_neg hd (by linarith)
    exact ⟨y, hy, by rwa [hval] at hlt⟩
  · have := eq_4_5 hc hS hSp hSs hΦ
    rw [this, ← eq_4_4 hm hD hΦ]

/-! #### Instance A: services valued more by inframarginal consumers (too many services) -/

/-- Instance A demand `D(p, s) = exp(−p e^{−s})`: services raise the dispersion of valuations. -/
noncomputable def caDemand (p s : ℝ) : ℝ := Real.exp (-(p * Real.exp (-s)))

/-- Instance A net surplus `S(p, s) = eˢ D(p, s) = ∫_p^∞ D(u, s) du`. -/
noncomputable def caSurplus (p s : ℝ) : ℝ := Real.exp s * caDemand p s

/-- Instance A service cost per unit `Φ(s) = 2 s eˢ + 1`. -/
noncomputable def caCost (s : ℝ) : ℝ := 2 * s * Real.exp s + 1

theorem ca_exp_mul (s : ℝ) : Real.exp s * Real.exp (-s) = 1 := by
  rw [← Real.exp_add]; simp

theorem ca_surplus_eq (p s : ℝ) : caSurplus p s = Real.exp (s - p * Real.exp (-s)) := by
  rw [caSurplus, caDemand, ← Real.exp_add]; ring_nf

/-- Instance A, the competitive objective: `S(p_w + Φ(s), s) = exp(−s − (p_w + 1)e^{−s})`. -/
theorem ca_comp_surplus (pw s : ℝ) :
    caSurplus (pw + caCost s) s = Real.exp (-s - (pw + 1) * Real.exp (-s)) := by
  rw [ca_surplus_eq]
  congr 1
  simp only [caCost]
  linear_combination (-2 * s) * ca_exp_mul s

/-- Instance A, demand at a zero-profit package: `D(p_w + Φ(s), s) = exp(−(p_w + 1)e^{−s} − 2s)`. -/
theorem ca_comp_demand (pw s : ℝ) :
    caDemand (pw + caCost s) s = Real.exp (-(pw + 1) * Real.exp (-s) - 2 * s) := by
  simp only [caDemand, caCost]
  congr 1
  linear_combination (-2 * s) * ca_exp_mul s

/-- Instance A: `(pᵐ, sᵐ) = (2, 0)` is the integrated outcome for `c = 0`, with profit `e^{−2}`. -/
theorem ca_integrated : IsMHIntegrated 0 caDemand caCost 2 0 ∧
    mhAggregateProfit 0 caDemand caCost 2 0 = Real.exp (-2) := by
  have hval : mhAggregateProfit 0 caDemand caCost 2 0 = Real.exp (-2) := by
    simp only [mhAggregateProfit, caDemand, caCost]; norm_num
  refine ⟨⟨by norm_num, fun p s _ => ?_⟩, hval⟩
  rw [hval]
  have hb := mh_exp_bound (2 * s + Real.exp (-s)) (p * Real.exp (-s))
  have ht := ccr_exp_tangent one_pos (-s)
  rw [Real.log_one] at ht
  have hk : mhAggregateProfit 0 caDemand caCost p s = Real.exp s *
      ((p * Real.exp (-s) - (2 * s + Real.exp (-s))) * Real.exp (-(p * Real.exp (-s)))) := by
    simp only [mhAggregateProfit, caDemand, caCost]
    linear_combination (-(p - 1) * Real.exp (-(p * Real.exp (-s)))) * ca_exp_mul s
  rw [hk]
  calc Real.exp s * ((p * Real.exp (-s) - (2 * s + Real.exp (-s))) *
        Real.exp (-(p * Real.exp (-s))))
      ≤ Real.exp s * Real.exp (-(2 * s + Real.exp (-s) + 1)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos s).le
    _ = Real.exp (s - (2 * s + Real.exp (-s) + 1)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)

/-- Instance A: for `p_w > −1` the competitive outcome is unique, with services
`s = log(p_w + 1)`, and demand there is `e^{−1}/(p_w + 1)²`. -/
theorem ca_competitive {pw : ℝ} (hpw : 0 < pw + 1) :
    IsCompetitiveRetail caSurplus caCost pw (pw + caCost (Real.log (pw + 1)))
      (Real.log (pw + 1)) ∧
    (∀ p s, IsCompetitiveRetail caSurplus caCost pw p s → s = Real.log (pw + 1)) ∧
    caDemand (pw + caCost (Real.log (pw + 1))) (Real.log (pw + 1)) =
      Real.exp (-1) / (pw + 1) ^ 2 := by
  have hinv : (pw + 1) * Real.exp (-Real.log (pw + 1)) = 1 := by
    rw [Real.exp_neg, Real.exp_log hpw, mul_inv_cancel₀ hpw.ne']
  have hmax : ∀ s', caSurplus (pw + caCost s') s' ≤
      Real.exp (-Real.log (pw + 1) - 1) := fun s' => by
    rw [ca_comp_surplus]
    exact Real.exp_le_exp.2 (by linarith [ccr_exp_tangent hpw (-s')])
  have hat : caSurplus (pw + caCost (Real.log (pw + 1))) (Real.log (pw + 1)) =
      Real.exp (-Real.log (pw + 1) - 1) := by
    rw [ca_comp_surplus, hinv]
  refine ⟨⟨rfl, fun s' => hat ▸ hmax s'⟩, fun p s hc => ?_, ?_⟩
  · have h1 := hc.2 (Real.log (pw + 1))
    rw [hat, hc.1, ca_comp_surplus, Real.exp_le_exp] at h1
    have := ccr_exp_tangent_eq hpw (t := -s) (by linarith)
    linarith
  · rw [ca_comp_demand, show -(pw + 1) * Real.exp (-Real.log (pw + 1)) -
      2 * Real.log (pw + 1) = -1 - 2 * Real.log (pw + 1) by linarith [hinv], Real.exp_sub]
    congr 1
    rw [show 2 * Real.log (pw + 1) = Real.log (pw + 1) + Real.log (pw + 1) by ring,
      Real.exp_add, Real.exp_log hpw]
    ring

/-- Instance A: the manufacturer's profit `(p_w − c)D` with `c = 0` at ANY competitive outcome
is at most `e^{−1}/4`, attained at `p_w = 1`. -/
theorem ca_manufacturer_bound {pw p s : ℝ} (hc : IsCompetitiveRetail caSurplus caCost pw p s) :
    (pw - 0) * caDemand p s ≤ Real.exp (-1) / 4 := by
  rcases le_or_gt (pw + 1) 0 with h | hpw
  · have : (pw - 0) * caDemand p s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    linarith [Real.exp_pos (-1)]
  · obtain ⟨-, huniq, hdem⟩ := ca_competitive hpw
    rw [hc.1, huniq p s hc, hdem]
    have he := Real.exp_pos (-1)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 4 * pw ≤ (pw + 1) ^ 2 := by nlinarith [sq_nonneg (pw - 1)]
    nlinarith

/-- Instance A, the derivatives of the model at `(p, s)`. -/
theorem ca_derivs (p s : ℝ) :
    HasDerivAt (caDemand p) (caDemand p s * (p * Real.exp (-s))) s ∧
    HasDerivAt (fun q => caSurplus q s) (-caDemand p s) p ∧
    HasDerivAt (caSurplus p) (caDemand p s * (Real.exp s + p)) s ∧
    HasDerivAt caCost (2 * (Real.exp s + s * Real.exp s)) s ∧
    DifferentiableAt ℝ (fun x : ℝ × ℝ => caSurplus x.1 x.2) (p, s) := by
  have hD : HasDerivAt (caDemand p) (caDemand p s * (p * Real.exp (-s))) s :=
    (((hasDerivAt_neg s).exp.const_mul p).neg.exp).congr_deriv (by
      simp only [caDemand, Pi.neg_apply]; ring)
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · exact ((((hasDerivAt_id' p).mul_const (Real.exp (-s))).neg.exp).const_mul
      (Real.exp s)).congr_deriv (by
        simp only [caDemand]
        linear_combination (-Real.exp (-(p * Real.exp (-s)))) * ca_exp_mul s)
  · exact ((Real.hasDerivAt_exp s).mul hD).congr_deriv (by
      linear_combination (caDemand p s * p) * ca_exp_mul s)
  · exact ((((hasDerivAt_id' s).const_mul 2).mul (Real.hasDerivAt_exp s)).add_const
      1).congr_deriv (by ring)
  · unfold caSurplus caDemand
    fun_prop

/-- **Claim** (Tirole, §4.3.1, p. 182), instance A of `claim_4_3_1_b`: with `c = 0`,
`Φ(s) = 2seˢ + 1` and `D(p, s) = exp(−p e^{−s})` (services raise the dispersion of valuations,
so inframarginal consumers value them more), the integrated outcome is `(2, 0)`, its marginal
surplus `3e^{−2}` exceeds its marginal revenue `2e^{−2}`, and at the fictitious wholesale price
`p_w = 1` the unique competitive outcome has services `log 2 > 0 = sᵐ`: competitive retailers
provide too many services. -/
theorem claim_4_3_1_b_tooMany :
    IsMHIntegrated 0 caDemand caCost 2 0 ∧ 2 - caCost 0 = 1 ∧
    (2 - 0 - caCost 0) * (caDemand 2 0 * (2 * Real.exp (-0))) <
      caDemand 2 0 * (Real.exp 0 + 2) ∧
    (∃ s, 0 < s ∧ caSurplus 2 0 < caSurplus (2 - caCost 0 + caCost s) s) ∧
    IsCompetitiveRetail caSurplus caCost 1 (1 + caCost (Real.log 2)) (Real.log 2) ∧
    (∀ p s, IsCompetitiveRetail caSurplus caCost 1 p s → s = Real.log 2) ∧
    0 < Real.log 2 := by
  have hm := ca_integrated.1
  have hc0 : caCost 0 = 1 := by simp [caCost]
  obtain ⟨hD, hSp, hSs, hΦ, hS⟩ := ca_derivs 2 0
  have hlt : (2 - 0 - caCost 0) * (caDemand 2 0 * (2 * Real.exp (-0))) <
      caDemand 2 0 * (Real.exp 0 + 2) := by
    rw [hc0]; simp only [neg_zero, Real.exp_zero]
    nlinarith [Real.exp_pos (-(2 * Real.exp (-0))), show 0 < caDemand 2 0 from Real.exp_pos _]
  obtain ⟨-, hmore, -, -⟩ := claim_4_3_1_b hm hD hΦ hS hSp hSs
  obtain ⟨hcomp, huniq, -⟩ := ca_competitive (pw := 1) (by norm_num)
  norm_num at hcomp huniq
  exact ⟨hm, by rw [hc0]; norm_num, hlt, hmore hlt, hcomp, huniq,
    Real.log_pos (by norm_num)⟩

/-! #### Instance B: services valued more by marginal consumers (too few services) -/

/-- Instance B location of valuations `m(s) = eˢ − 1 + 2s e^{−s}`. -/
noncomputable def cbMean (s : ℝ) : ℝ := Real.exp s - 1 + 2 * s * Real.exp (-s)

/-- Instance B demand `D(p, s) = exp(−(p − m(s))eˢ)`: services shift valuations up and reduce
their dispersion. -/
noncomputable def cbDemand (p s : ℝ) : ℝ := Real.exp (-((p - cbMean s) * Real.exp s))

/-- Instance B net surplus `S(p, s) = e^{−s} D(p, s) = ∫_p^∞ D(u, s) du`. -/
noncomputable def cbSurplus (p s : ℝ) : ℝ := Real.exp (-s) * cbDemand p s

/-- Instance B service cost per unit `Φ(s) = eˢ − 1`. -/
noncomputable def cbCost (s : ℝ) : ℝ := Real.exp s - 1

/-- Instance B, the competitive objective: `S(p_w + Φ(s), s) = exp(s − p_w eˢ)`. -/
theorem cb_comp_surplus (pw s : ℝ) :
    cbSurplus (pw + cbCost s) s = Real.exp (s - pw * Real.exp s) := by
  rw [cbSurplus, cbDemand, ← Real.exp_add]
  congr 1
  simp only [cbCost, cbMean]
  linear_combination (2 * s) * ca_exp_mul s

/-- Instance B: `(pᵐ, sᵐ) = (2, log 2)` is the integrated outcome for `c = 1/2`. -/
theorem cb_integrated : IsMHIntegrated (1 / 2) cbDemand cbCost 2 (Real.log 2) := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hn2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2]; norm_num
  have hval : mhAggregateProfit (1 / 2) cbDemand cbCost 2 (Real.log 2) =
      Real.exp (Real.log 2 - 2) := by
    simp only [mhAggregateProfit, cbDemand, cbCost, cbMean, h2, hn2]
    rw [show -((2 - (2 - 1 + 2 * Real.log 2 * (1 / 2))) * 2) = (Real.log 2 - 2) + Real.log 2 by
      ring, Real.exp_add, h2]
    ring
  refine ⟨by norm_num, fun p s _ => ?_⟩
  rw [hval]
  have hb := mh_exp_bound (Real.exp s / 2 - 2 * s) ((p - cbMean s) * Real.exp s)
  have ht := ccr_exp_tangent (A := 1 / 2) (by norm_num) s
  rw [one_div, Real.log_inv] at ht
  have hk : mhAggregateProfit (1 / 2) cbDemand cbCost p s = Real.exp (-s) *
      (((p - cbMean s) * Real.exp s - (Real.exp s / 2 - 2 * s)) *
        Real.exp (-((p - cbMean s) * Real.exp s))) := by
    simp only [mhAggregateProfit, cbDemand, cbCost, cbMean]
    linear_combination (-(p - 1 / 2 - (Real.exp s - 1)) *
      Real.exp (-((p - (Real.exp s - 1 + 2 * s * Real.exp (-s))) * Real.exp s)) +
      2 * s * Real.exp (-s) * Real.exp (-((p - (Real.exp s - 1 + 2 * s * Real.exp (-s))) *
        Real.exp s))) * ca_exp_mul s
  rw [hk]
  calc Real.exp (-s) * (((p - cbMean s) * Real.exp s - (Real.exp s / 2 - 2 * s)) *
        Real.exp (-((p - cbMean s) * Real.exp s)))
      ≤ Real.exp (-s) * Real.exp (-(Real.exp s / 2 - 2 * s + 1)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = Real.exp (s - 1 / 2 * Real.exp s - 1) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log 2 - 2) := Real.exp_le_exp.2 (by linarith)

/-- **Claim** (Tirole, §4.3.1, p. 182), instance B: with `c = 1/2`, `Φ(s) = eˢ − 1` and
`D(p, s) = exp(−(p − m(s))eˢ)` (services reduce the dispersion of valuations, so marginal
consumers value them more), the integrated outcome is `(2, log 2)`, the fictitious wholesale
price is `p_w = 1`, and there the unique competitive outcome is `(1, 0)`, with services
`0 < log 2 = sᵐ`: competitive retailers provide too few services. -/
theorem claim_4_3_1_b_tooFew :
    IsMHIntegrated (1 / 2) cbDemand cbCost 2 (Real.log 2) ∧ 2 - cbCost (Real.log 2) = 1 ∧
    IsCompetitiveRetail cbSurplus cbCost 1 1 0 ∧
    (∀ p s, IsCompetitiveRetail cbSurplus cbCost 1 p s → p = 1 ∧ s = 0) ∧
    (0 : ℝ) < Real.log 2 := by
  have hc0 : cbCost 0 = 0 := by simp [cbCost]
  have hmax : ∀ s, cbSurplus (1 + cbCost s) s ≤ Real.exp (-1) := fun s => by
    rw [cb_comp_surplus]
    have := ccr_exp_tangent one_pos s
    rw [Real.log_one] at this
    exact Real.exp_le_exp.2 (by linarith)
  have hat : cbSurplus 1 0 = Real.exp (-1) := by
    have := cb_comp_surplus 1 0
    rw [hc0, add_zero] at this
    rw [this]; norm_num
  refine ⟨cb_integrated, ?_, ⟨by rw [hc0]; ring, fun s => hat ▸ hmax s⟩, fun p s hc => ?_,
    Real.log_pos (by norm_num)⟩
  · simp only [cbCost]; rw [Real.exp_log (by norm_num)]; ring
  · have h1 := hc.2 0
    rw [hc0, add_zero, hat, hc.1, cb_comp_surplus, Real.exp_le_exp] at h1
    have hs := ccr_exp_tangent_eq one_pos (t := s) (by rw [Real.log_one]; linarith)
    rw [Real.log_one, neg_zero] at hs
    refine ⟨?_, hs⟩
    rw [hc.1, hs, hc0]; ring

/-! ### Welfare (p. 182) -/

/-- Total welfare at the retail package `(p, s)`: net consumer surplus plus the vertical
structure's profit, `S(p, s) + [p − c − Φ(s)]D(p, s)`. -/
def ccrWelfare (c : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : ℝ :=
  S p s + mhAggregateProfit c D Φ p s

/-- Welfare when the input is bought at `p_w` rather than `c`: net surplus plus the retailers'
profit `[p − p_w − Φ(s)]D(p, s)`. -/
def ccrWelfareAt (pw : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (p s : ℝ) : ℝ :=
  S p s + (p - pw - Φ s) * D p s

/-- **Claim** (Tirole, §4.3.1, p. 182). Retail competition maximises social welfare subject to
the input being bought at `p_w` rather than `c` (the provision of services is socially optimal
given the wholesale price): a competitive `(p, s)` maximises `S + [p − p_w − Φ(s)]D` over all
packages, whenever the surplus satisfies the dead-weight-loss inequality
`S(p, s) + (p − p')D(p, s) ≤ S(p', s)` (true for `S(·, s)` convex with derivative `−D`). -/
theorem claim_4_3_1_c {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pw p s : ℝ}
    (hS : ∀ s p p', S p s + (p - p') * D p s ≤ S p' s) (hc : IsCompetitiveRetail S Φ pw p s) :
    ∀ p' s', ccrWelfareAt pw D S Φ p' s' ≤ ccrWelfareAt pw D S Φ p s := by
  intro p' s'
  have h1 := hS s' p' (pw + Φ s')
  have h2 := hc.2 s'
  have h3 : ccrWelfareAt pw D S Φ p s = S p s := by
    simp only [ccrWelfareAt, hc.1]; ring
  rw [h3]
  simp only [ccrWelfareAt]
  linarith

/-- Instance A satisfies the dead-weight-loss inequality of `claim_4_3_1_c`. -/
theorem ca_deadweight (s p p' : ℝ) : caSurplus p s + (p - p') * caDemand p s ≤ caSurplus p' s := by
  have h := Real.add_one_le_exp (-((p' - p) * Real.exp (-s)))
  have hD := Real.exp_pos (-(p * Real.exp (-s)))
  have hs := Real.exp_pos s
  have e : caSurplus p' s = Real.exp s * caDemand p s *
      Real.exp (-((p' - p) * Real.exp (-s))) := by
    rw [ca_surplus_eq]
    simp only [caDemand]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  have key : caSurplus p s + (p - p') * caDemand p s =
      Real.exp s * caDemand p s * (-((p' - p) * Real.exp (-s)) + 1) := by
    simp only [caSurplus]
    linear_combination (-(p - p') * caDemand p s) * ca_exp_mul s
  rw [key]
  exact mul_le_mul_of_nonneg_left h (by unfold caDemand; positivity)

/-- The decentralised structure under linear pricing (Tirole, §4.3.1, p. 182): retail is
competitive at `p_w`, and the monopolist's `p_w` maximises `(p_w − c)D` over all wholesale prices
and competitive outcomes. -/
def IsCRLinearEqm (c : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p s : ℝ) : Prop :=
  IsCompetitiveRetail S Φ pw p s ∧ ∀ pw' p' s', IsCompetitiveRetail S Φ pw' p' s' →
    (pw' - c) * D p' s' ≤ (pw - c) * D p s

/-- **Claim** (Tirole, §4.3.1, p. 182), the welfare analysis of vertical integration is
ambiguous, first instance: in instance A the decentralised structure (`p_w = 1`, the
fictitious wholesale price, retail package `(1 + Φ(log 2), log 2)`) has welfare `3e^{−1}/4`,
STRICTLY above the integrated welfare `2e^{−2}` at `(2, 0)`: vertical integration lowers
welfare. -/
theorem claim_4_3_1_c_integrationWorse :
    IsMHIntegrated 0 caDemand caCost 2 0 ∧
    IsCRLinearEqm 0 caDemand caSurplus caCost 1 (1 + caCost (Real.log 2)) (Real.log 2) ∧
    ccrWelfare 0 caDemand caSurplus caCost 2 0 = 2 * Real.exp (-2) ∧
    ccrWelfare 0 caDemand caSurplus caCost (1 + caCost (Real.log 2)) (Real.log 2) =
      3 * Real.exp (-1) / 4 ∧
    ccrWelfare 0 caDemand caSurplus caCost 2 0 <
      ccrWelfare 0 caDemand caSurplus caCost (1 + caCost (Real.log 2)) (Real.log 2) := by
  obtain ⟨hcomp, -, hdem⟩ := ca_competitive (pw := 1) (by norm_num)
  norm_num at hcomp hdem
  have hc0 : caCost 0 = 1 := by simp [caCost]
  have hint : ccrWelfare 0 caDemand caSurplus caCost 2 0 = 2 * Real.exp (-2) := by
    simp only [ccrWelfare, mhAggregateProfit, caSurplus, caDemand, hc0]; norm_num; ring
  have hdec : ccrWelfare 0 caDemand caSurplus caCost (1 + caCost (Real.log 2)) (Real.log 2) =
      3 * Real.exp (-1) / 4 := by
    simp only [ccrWelfare, mhAggregateProfit, caSurplus, hdem,
      Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    ring
  refine ⟨ca_integrated.1, ⟨hcomp, fun pw' p' s' hc => ?_⟩, hint, hdec, ?_⟩
  · have := ca_manufacturer_bound hc
    rw [hdem]
    linarith
  · rw [hint, hdec]
    have he := Real.exp_one_gt_d9
    have h2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    have hp := Real.exp_pos (-1)
    nlinarith

/-- A two-level instance (`s = 1` versus `s ≠ 1`, costless services, `c = 0`): demand
`e^{−1/8 − p/2}/2` with services and `e^{−p}` without. -/
noncomputable def cwDemand (p s : ℝ) : ℝ :=
  if s = 1 then Real.exp (-(1 / 8) - p / 2) / 2 else Real.exp (-p)

/-- The net surplus of the two-level instance: `e^{−1/8 − p/2}` with services, `e^{−p}`
without (so `∂S/∂p = −D`). -/
noncomputable def cwSurplus (p s : ℝ) : ℝ :=
  if s = 1 then Real.exp (-(1 / 8) - p / 2) else Real.exp (-p)

/-- The two-level instance has `∂S/∂p = −D` at every `(p, s)`. -/
theorem cw_hasDerivAt (p s : ℝ) : HasDerivAt (fun q => cwSurplus q s) (-cwDemand p s) p := by
  by_cases hs : s = 1
  · simp only [cwSurplus, cwDemand, hs, ite_true]
    exact (((hasDerivAt_id' p).div_const 2).const_sub (-(1 / 8))).exp.congr_deriv (by ring)
  · simp only [cwSurplus, cwDemand, hs, ite_false]
    exact (hasDerivAt_neg' p).exp.congr_deriv (by ring)

/-- `e^{−9/8} > 1/4`. -/
theorem cw_exp_bound : 1 / 4 < Real.exp (-(9 / 8)) := by
  have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (-(9 / 8)) = Real.exp (-(1 / 8)) / Real.exp 1 := by
    rw [← Real.exp_sub]; norm_num
  rw [h2, lt_div_iff₀ (Real.exp_pos 1)]
  linarith

/-- **Claim** (Tirole, §4.3.1, p. 182), the welfare analysis of vertical integration is
ambiguous, second instance: in the two-level instance the integrated outcome is `(1, s)` with
`s ≠ 1` (no services), welfare `2e^{−1}`; the decentralised structure has `p_w = 2` (above the
fictitious wholesale price `pᵐ − Φ(sᵐ) = 1`) and competition supplies services, welfare
`2e^{−9/8}`: vertical integration STRICTLY raises welfare. -/
theorem claim_4_3_1_c_integrationBetter :
    IsMHIntegrated 0 cwDemand (fun _ => 0) 1 0 ∧
    IsCRLinearEqm 0 cwDemand cwSurplus (fun _ => 0) 2 2 1 ∧
    ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 1 0 = 2 * Real.exp (-1) ∧
    ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 2 1 = 2 * Real.exp (-(9 / 8)) ∧
    ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 2 1 <
      ccrWelfare 0 cwDemand cwSurplus (fun _ => 0) 1 0 := by
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  have hsplit : ∀ p, Real.exp (-(1 / 8) - p / 2) = Real.exp (-(1 / 8)) * Real.exp (-(p / 2)) :=
    fun p => by rw [← Real.exp_add]; ring_nf
  have he8 : Real.exp (-(1 / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  -- the profit with services never exceeds `e^{−9/8}`
  have hserv : ∀ p, p * (Real.exp (-(1 / 8) - p / 2) / 2) ≤ Real.exp (-(9 / 8)) := fun p => by
    have hb := mh_exp_bound 0 (p / 2)
    rw [hsplit, show Real.exp (-(9 / 8 : ℝ)) = Real.exp (-(1 / 8)) * Real.exp (-(0 + 1)) by
      rw [← Real.exp_add]; norm_num]
    have := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(1 / 8))).le
    nlinarith
  refine ⟨⟨one_pos, fun p s _ => ?_⟩, ⟨⟨by ring, fun s => ?_⟩, fun pw' p' s' hc => ?_⟩, ?_, ?_, ?_⟩
  · simp only [mhAggregateProfit, cwDemand, h01, ite_false]
    have hb := mh_exp_bound 0 p
    by_cases hs : s = 1
    · simp only [hs, ite_true]
      have := hserv p
      have h98 : Real.exp (-(9 / 8 : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
      norm_num
      linarith
    · simp only [hs, ite_false]
      norm_num at hb ⊢
      linarith
  · simp only [cwSurplus, ite_true]
    by_cases hs : s = 1
    · simp only [hs, ite_true]; norm_num
    · simp only [hs, ite_false]
      exact Real.exp_le_exp.2 (by norm_num)
  · simp only [cwDemand, ite_true]
    have hp : p' = pw' := by rw [hc.1]; ring
    rw [hp]
    by_cases hs : s' = 1
    · simp only [hs, ite_true]
      have := hserv pw'
      have h2 : (2 - 0) * (Real.exp (-(1 / 8) - 2 / 2) / 2) = Real.exp (-(9 / 8)) := by
        rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]; ring
      rw [h2]; linarith
    · simp only [hs, ite_false]
      have h1 := hc.2 1
      simp only [cwSurplus, ite_true, hs, ite_false, add_zero, hp, Real.exp_le_exp] at h1
      have h2 : (2 - 0) * (Real.exp (-(1 / 8) - 2 / 2) / 2) = Real.exp (-(9 / 8)) := by
        rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]; ring
      rw [h2]
      have hb := cw_exp_bound
      rcases le_or_gt pw' 0 with h0 | h0
      · nlinarith [Real.exp_pos (-pw')]
      · have : Real.exp (-pw') ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith
  · simp only [ccrWelfare, mhAggregateProfit, cwSurplus, cwDemand, h01, ite_false]; ring
  · simp only [ccrWelfare, mhAggregateProfit, cwSurplus, cwDemand, ite_true]
    rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]; ring
  · simp only [ccrWelfare, mhAggregateProfit, cwSurplus, cwDemand, h01, ite_true, ite_false]
    rw [show -(1 / 8 : ℝ) - 2 / 2 = -(9 / 8) by norm_num]
    have : Real.exp (-(9 / 8 : ℝ)) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
    linarith

/-! ### Footnote 23 and Exercise 4.6 (p. 182; Answer, p. 200) -/

/-- **Footnote 23** (Tirole, §4.3.1, p. 182). (a) The fictitious wholesale price of the
integrated structure is `pᵐ − Φ(sᵐ)`: at it `(pᵐ, sᵐ)` satisfies the retailers' zero-profit
condition and `(pᵐ − Φ(sᵐ) − c)D(pᵐ, sᵐ) = Πᵐ`. (b) Granting `n ≥ 1` retailers exclusive
territories, each facing `D/n`, with the franchise fee `p_w = c`, `A = Πᵐ/n`: each retailer's
choices are exactly the integrated packages, each earns zero, and the manufacturer collects
`n · Πᵐ/n = Πᵐ`. -/
theorem footnote_4_23 {c : ℝ} {D : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ} {n : ℕ} (hn : 0 < n)
    (hm : IsMHIntegrated c D Φ pm sm) :
    pm = (pm - Φ sm) + Φ sm ∧
    (pm - Φ sm - c) * D pm sm = mhAggregateProfit c D Φ pm sm ∧
    (∀ p s, IsMHRetailerChoice (fun p s => D p s / n) Φ
      (Contract.franchise (mhAggregateProfit c D Φ pm sm / n) c) p s ↔
        IsMHIntegrated c D Φ p s) ∧
    mhRetailerProfit (fun p s => D p s / n) Φ
      (Contract.franchise (mhAggregateProfit c D Φ pm sm / n) c) pm sm = 0 ∧
    (n : ℝ) * mhManufacturerProfit c (fun p s => D p s / n)
      (Contract.franchise (mhAggregateProfit c D Φ pm sm / n) c) pm sm =
        mhAggregateProfit c D Φ pm sm := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hagg : ∀ p s, mhAggregateProfit c (fun p s => D p s / n) Φ p s =
      mhAggregateProfit c D Φ p s / n := fun p s => by
    simp only [mhAggregateProfit]; ring
  have hI : ∀ p s, IsMHIntegrated c (fun p s => D p s / n) Φ p s ↔ IsMHIntegrated c D Φ p s :=
    fun p s => by
      unfold IsMHIntegrated
      simp only [hagg, div_le_div_iff_of_pos_right hn']
  have hm' := (hI pm sm).2 hm
  obtain ⟨hC, hR, hM, -⟩ := claim_4_2_2_p hm'
  rw [hagg] at hR hM
  refine ⟨by ring, by simp only [mhAggregateProfit]; ring, fun p s => ?_, hR, ?_⟩
  · rw [hC]; exact hI p s
  · rw [hM]; field_simp

/-- **Footnote 23** (Tirole, p. 182), instance: in instance A eliminating retail competition
increases the manufacturer's profit: under linear pricing with competitive retailers he earns at
most `e^{−1}/4`, while an exclusive territory with a franchise fee yields `Πᵐ = e^{−2}`. -/
theorem footnote_4_23_instance :
    (∀ pw p s, IsCompetitiveRetail caSurplus caCost pw p s →
      (pw - 0) * caDemand p s ≤ Real.exp (-1) / 4) ∧
    Real.exp (-1) / 4 < mhAggregateProfit 0 caDemand caCost 2 0 := by
  refine ⟨fun pw p s hc => ca_manufacturer_bound hc, ?_⟩
  rw [ca_integrated.2]
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  have := Real.exp_pos (-2)
  nlinarith

/-- A franchise contract `(A, p_w)` is sufficient under retail competition: some competitive
package at `p_w` (with a positive price) is accepted by the retailers and gives the manufacturer
`A + (p_w − c)D ≥ Πᵐ` (Tirole, Exercise 4.6 (i)). -/
def IsCRFranchiseSufficient (c : ℝ) (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∃ A pw p s, IsCompetitiveRetail S Φ pw p s ∧ 0 < p ∧
    0 ≤ mhRetailerProfit D Φ (Contract.franchise A pw) p s ∧
    ∀ p' s', 0 < p' → mhAggregateProfit c D Φ p' s' ≤
      mhManufacturerProfit c D (Contract.franchise A pw) p s

/-- **Exercise 4.6 (i)** (Tirole, p. 182; Answer, p. 200), the fee: at a competitive package the
retailers' operating profit is zero, so under a franchise `(A, p_w)` they earn `−A`; they accept
only `A ≤ 0` (competition drives the fee to zero) and the manufacturer earns at most the linear
pricing profit `(p_w − c)D`. -/
theorem exercise_4_6_i_fee {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {A pw p s : ℝ}
    (hc : IsCompetitiveRetail S Φ pw p s) :
    mhRetailerProfit D Φ (Contract.franchise A pw) p s = -A ∧
    (0 ≤ mhRetailerProfit D Φ (Contract.franchise A pw) p s →
      mhManufacturerProfit c D (Contract.franchise A pw) p s ≤ (pw - c) * D p s) := by
  have hR : mhRetailerProfit D Φ (Contract.franchise A pw) p s = -A := by
    simp only [mhRetailerProfit, Contract.franchise, Contract.nonlinear, hc.1]; ring
  refine ⟨hR, fun h => ?_⟩
  rw [hR] at h
  simp only [mhManufacturerProfit, Contract.franchise, Contract.nonlinear]
  linarith

/-- **Exercise 4.6 (i)** (Tirole, p. 182; Answer, p. 200). Under retail competition a franchise
fee is sufficient iff linear pricing alone already induces an integrated package as a
competitive outcome; by `claim_4_3_1_b` this fails whenever marginal surplus and marginal revenue
differ at the integrated package. -/
theorem exercise_4_6_i {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} :
    IsCRFranchiseSufficient c D S Φ ↔
      ∃ pw p s, IsCompetitiveRetail S Φ pw p s ∧ IsMHIntegrated c D Φ p s := by
  constructor
  · rintro ⟨A, pw, p, s, hc, hp, hacc, hmax⟩
    have h := (exercise_4_6_i_fee (c := c) (D := D) hc).2 hacc
    have hagg : mhAggregateProfit c D Φ p s = (pw - c) * D p s := by
      simp only [mhAggregateProfit, hc.1]; ring
    exact ⟨pw, p, s, hc, hp, fun p' s' hp' => by rw [hagg]; linarith [hmax p' s' hp']⟩
  · rintro ⟨pw, p, s, hc, hint⟩
    refine ⟨0, pw, p, s, hc, hint.1, by
      rw [(exercise_4_6_i_fee (c := c) (A := 0) hc).1]; simp, fun p' s' hp' => ?_⟩
    have hM : mhManufacturerProfit c D (Contract.franchise 0 pw) p s =
        mhAggregateProfit c D Φ p s := by
      simp only [mhManufacturerProfit, mhAggregateProfit, Contract.franchise, Contract.nonlinear,
        hc.1]; ring
    rw [hM]; exact hint.2 p' s' hp'

/-- **Exercise 4.6 (i)** (Tirole, p. 182; Answer, p. 200), instance: in instance A a franchise
fee is NOT sufficient under retail competition. -/
theorem exercise_4_6_i_instance : ¬ IsCRFranchiseSufficient 0 caDemand caSurplus caCost := by
  rw [exercise_4_6_i]
  rintro ⟨pw, p, s, hc, hint⟩
  have h1 := ca_manufacturer_bound hc
  have h2 := hint.2 2 0 two_pos
  have h3 := footnote_4_23_instance.2
  have hagg : mhAggregateProfit 0 caDemand caCost p s = (pw - 0) * caDemand p s := by
    simp only [mhAggregateProfit, hc.1]; ring
  linarith

/-- Retail competition under resale-price maintenance `p = p₀` (Tirole, Answer 4.6, p. 200):
retailers compete in services, offering the service level consumers prefer among those that do
not lose money. -/
def IsRPMCompetitive (S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw p0 s : ℝ) : Prop :=
  0 ≤ p0 - pw - Φ s ∧ ∀ s', 0 ≤ p0 - pw - Φ s' → S p0 s' ≤ S p0 s

/-- **Exercise 4.6 (ii)** (Tirole, p. 182; Answer, p. 200). RPM is sufficient: impose `p = pᵐ`
and charge `p_w = pᵐ − Φ(sᵐ)`. If `Φ(s) ≤ Φ(sᵐ)` only for `s ≤ sᵐ` and `S(pᵐ, ·)` is strictly
below `S(pᵐ, sᵐ)` to the left of `sᵐ`, then `sᵐ` is the UNIQUE competitive service level, the
retailers' margin is zero (`Φ(s) = p − p_w`), and the manufacturer earns `Πᵐ`. -/
theorem exercise_4_6_ii {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) (hΦ : ∀ s, Φ s ≤ Φ sm → s ≤ sm)
    (hS : ∀ s, s < sm → S pm s < S pm sm) :
    IsRPMCompetitive S Φ (pm - Φ sm) pm sm ∧
    (∀ s, IsRPMCompetitive S Φ (pm - Φ sm) pm s → s = sm ∧ Φ s = pm - (pm - Φ sm)) ∧
    (pm - Φ sm - c) * D pm sm = mhAggregateProfit c D Φ pm sm ∧
    ∀ p' s', 0 < p' → mhAggregateProfit c D Φ p' s' ≤ (pm - Φ sm - c) * D pm sm := by
  have hagg : (pm - Φ sm - c) * D pm sm = mhAggregateProfit c D Φ pm sm := by
    simp only [mhAggregateProfit]; ring
  have hfeas : ∀ s, 0 ≤ pm - (pm - Φ sm) - Φ s → s ≤ sm := fun s h => hΦ s (by linarith)
  have hcomp : IsRPMCompetitive S Φ (pm - Φ sm) pm sm := ⟨by ring_nf; rfl, fun s' h => by
    rcases (hfeas s' h).lt_or_eq with hl | he
    · exact (hS s' hl).le
    · rw [he]⟩
  refine ⟨hcomp, fun s hs => ?_, hagg, fun p' s' hp' => hagg ▸ hm.2 p' s' hp'⟩
  have hle := hfeas s hs.1
  have heq : s = sm := by
    rcases hle.lt_or_eq with hl | he
    · exact absurd (hs.2 sm hcomp.1) (not_le.2 (hS s hl))
    · exact he
  exact ⟨heq, by rw [heq]; ring⟩

/-- Retail competition under quantity fixing `q = q₀` (Tirole, Answer 4.6, p. 200): zero-profit
packages selling exactly `q₀`, the one consumers prefer being offered. -/
def IsQFCompetitive (D S : ℝ → ℝ → ℝ) (Φ : ℝ → ℝ) (pw q0 p s : ℝ) : Prop :=
  p = pw + Φ s ∧ D p s = q0 ∧ ∀ p' s', p' = pw + Φ s' → D p' s' = q0 → S p' s' ≤ S p s

/-- **Exercise 4.6** (Answer, p. 200): quantity fixing is also sufficient. With
`p_w = pᵐ − Φ(sᵐ)` and `q₀ = D(pᵐ, sᵐ)`, the integrated package is feasible for the retailers,
and at EVERY quantity-fixing competitive outcome the manufacturer earns `Πᵐ` and the package is
integrated (if its price is positive). -/
theorem exercise_4_6_ii_quantityFixing {c : ℝ} {D S : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {pm sm : ℝ}
    (hm : IsMHIntegrated c D Φ pm sm) :
    (pm = (pm - Φ sm) + Φ sm ∧ D pm sm = D pm sm) ∧
    ∀ p s, IsQFCompetitive D S Φ (pm - Φ sm) (D pm sm) p s →
      (pm - Φ sm - c) * D p s = mhAggregateProfit c D Φ pm sm ∧
      (0 < p → IsMHIntegrated c D Φ p s) := by
  refine ⟨⟨by ring, rfl⟩, fun p s hq => ?_⟩
  have h1 : (pm - Φ sm - c) * D p s = mhAggregateProfit c D Φ pm sm := by
    rw [hq.2.1]; simp only [mhAggregateProfit]; ring
  refine ⟨h1, fun hp => ⟨hp, fun p' s' hp' => ?_⟩⟩
  have h2 : mhAggregateProfit c D Φ p s = (pm - Φ sm - c) * D p s := by
    simp only [mhAggregateProfit, hq.1]; ring
  rw [h2, h1]; exact hm.2 p' s' hp'

/-- **Exercise 4.6 (ii)** (Tirole, p. 182; Answer, p. 200), instance A: the hypotheses of
`exercise_4_6_ii` hold at `(pᵐ, sᵐ) = (2, 0)`, so RPM at `p = 2` with `p_w = 1` is sufficient
although the franchise fee is not (`exercise_4_6_i_instance`); and under quantity fixing at
`q₀ = e^{−2}` with `p_w = 1` the integrated package `(2, 0)` is the unique feasible, hence
competitive, package. -/
theorem exercise_4_6_ii_instance :
    (∀ s, caCost s ≤ caCost 0 → s ≤ 0) ∧ (∀ s, s < 0 → caSurplus 2 s < caSurplus 2 0) ∧
    (∀ s, IsRPMCompetitive caSurplus caCost (2 - caCost 0) 2 s → s = 0) ∧
    IsQFCompetitive caDemand caSurplus caCost (2 - caCost 0) (caDemand 2 0) 2 0 ∧
    (∀ p s, p = 2 - caCost 0 + caCost s → caDemand p s = caDemand 2 0 → p = 2 ∧ s = 0) := by
  have hc0 : caCost 0 = 1 := by simp [caCost]
  have hΦ : ∀ s, caCost s ≤ caCost 0 → s ≤ 0 := fun s h => by
    rw [hc0] at h
    simp only [caCost] at h
    rcases le_or_gt s 0 with h' | hs
    · exact h'
    · nlinarith [mul_pos hs (Real.exp_pos s)]
  have hS : ∀ s, s < 0 → caSurplus 2 s < caSurplus 2 0 := fun s hs => by
    rw [ca_surplus_eq, ca_surplus_eq]
    refine Real.exp_lt_exp.2 ?_
    have : 1 < Real.exp (-s) := Real.one_lt_exp_iff.2 (by linarith)
    simp only [neg_zero, Real.exp_zero]; linarith
  have hfeas : ∀ p s, p = 2 - caCost 0 + caCost s → caDemand p s = caDemand 2 0 →
      p = 2 ∧ s = 0 := fun p s hp hq => by
    rw [hc0, show (2 : ℝ) - 1 = 1 by norm_num] at hp
    rw [hp, ca_comp_demand] at hq
    have hq0 : caDemand 2 0 = Real.exp (-2) := by simp [caDemand]
    rw [hq0, Real.exp_eq_exp] at hq
    have hs := ccr_exp_tangent_eq one_pos (t := -s) (by rw [Real.log_one]; linarith)
    rw [Real.log_one] at hs
    have hs0 : s = 0 := by linarith
    refine ⟨?_, hs0⟩
    rw [hp, hs0, hc0]; norm_num
  have hrpm := (exercise_4_6_ii ca_integrated.1 hΦ hS).2.1
  refine ⟨hΦ, hS, fun s h => (hrpm s h).1, ⟨by rw [hc0]; ring, rfl, fun p' s' hp' hq' => ?_⟩,
    hfeas⟩
  obtain ⟨rfl, rfl⟩ := hfeas p' s' hp' hq'
  exact le_rfl

/-! ### §4.3.2 The horizontal externality (pp. 182-183) -/

/-- The share of a retailer at `x` against a rival at `y` when the lower value wins: `1` if
`x < y`, `1/2` if tied, `0` otherwise. -/
noncomputable def hxShare (x y : ℝ) : ℝ := if x < y then 1 else if x = y then 1 / 2 else 0

/-- The polar case of the horizontal externality (Tirole, §4.3.2, p. 183), with two retailers
offering packages `(pᵢ, sᵢ)`, `sᵢ ≥ 0`: demand is `D(p, s̄)` with `p` the lowest price and `s̄`
the maximal service; consumers obtain the pre-sale information at the retailer(s) offering `s̄`
(shared equally) and buy from the cheapest (shared equally). A retailer earns `pᵢ − p_w` per
sale and incurs `Φ(sᵢ)` per visiting consumer. This is retailer `x`'s profit against `y`. -/
noncomputable def hxProfit (Φ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (pw : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ((x.1 - pw) * hxShare x.1 y.1 - Φ x.2 * hxShare y.2 x.2) * D (min x.1 y.1) (max x.2 y.2)

/-- Bertrand-Nash equilibrium of the two-retailer game of `hxProfit` (services `s ≥ 0`). -/
def IsHXNash (Φ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (pw : ℝ) (a b : ℝ × ℝ) : Prop :=
  0 ≤ a.2 ∧ 0 ≤ b.2 ∧ (∀ a' : ℝ × ℝ, 0 ≤ a'.2 → hxProfit Φ D pw a' b ≤ hxProfit Φ D pw a b) ∧
    ∀ b' : ℝ × ℝ, 0 ≤ b'.2 → hxProfit Φ D pw b' a ≤ hxProfit Φ D pw b a

theorem hxShare_nonneg (x y : ℝ) : 0 ≤ hxShare x y := by
  unfold hxShare; split_ifs <;> norm_num

theorem hxShare_of_lt {x y : ℝ} (h : x < y) : hxShare x y = 1 ∧ hxShare y x = 0 := by
  simp [hxShare, h, h.ne', not_lt.2 h.le]

theorem hxShare_self (x : ℝ) : hxShare x x = 1 / 2 := by simp [hxShare]

/-- The sales shares add up: the cheaper retailer's margin is the market margin. -/
theorem hxShare_margin (x y pw : ℝ) :
    (x - pw) * hxShare x y + (y - pw) * hxShare y x = min x y - pw := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, min_eq_left h.le]; ring
  · rw [hxShare_self, min_self]; ring
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, min_eq_right h.le]; ring

/-- The visit shares add up: the service cost borne is `Φ(s̄)` per consumer. -/
theorem hxShare_cost (Φ : ℝ → ℝ) (x y : ℝ) :
    Φ x * hxShare y x + Φ y * hxShare x y = Φ (max x y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, max_eq_right h.le]; ring
  · rw [hxShare_self, max_self]; ring
  · rw [(hxShare_of_lt h).1, (hxShare_of_lt h).2, max_eq_left h.le]; ring

/-- Industry profit: the two retailers' profits add up to `[p − p_w − Φ(s̄)]D(p, s̄)`. -/
theorem hx_sum (Φ : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (pw : ℝ) (a b : ℝ × ℝ) :
    hxProfit Φ D pw a b + hxProfit Φ D pw b a =
      (min a.1 b.1 - pw - Φ (max a.2 b.2)) * D (min a.1 b.1) (max a.2 b.2) := by
  simp only [hxProfit]
  rw [min_comm b.1, max_comm b.2, ← hxShare_cost Φ a.2 b.2, ← hxShare_margin a.1 b.1 pw]
  ring

/-- The undercutting deviation (Tirole, p. 183): if `b` is weakly cheaper than `a` and the lowest
price exceeds `p_w`, retailer `a` gains by slightly undercutting `b` while keeping its services
(demand positive and continuous in the price). -/
theorem hx_undercut {Φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {pw : ℝ} {a b : ℝ × ℝ}
    (hcont : Continuous fun p => D p (max a.2 b.2)) (hD : 0 < D b.1 (max a.2 b.2))
    (hba : b.1 ≤ a.1) (hpw : pw < b.1) :
    ∃ x, hxProfit Φ D pw a b < hxProfit Φ D pw (x, a.2) b := by
  set M := max a.2 b.2
  set v := hxShare b.2 a.2
  set f : ℝ → ℝ := fun x => ((x - pw) - Φ a.2 * v) * D x M with hf
  have hσ : (a.1 - pw) * hxShare a.1 b.1 ≤ (b.1 - pw) / 2 := by
    rcases hba.lt_or_eq with h | h
    · rw [(hxShare_of_lt h).2]; linarith
    · rw [← h, hxShare_self]; linarith
  have hab : hxProfit Φ D pw a b ≤ ((b.1 - pw) / 2 - Φ a.2 * v) * D b.1 M := by
    simp only [hxProfit, min_eq_right hba]
    exact mul_le_mul_of_nonneg_right (by linarith) hD.le
  have hgt : hxProfit Φ D pw a b < f b.1 := by
    have : ((b.1 - pw) / 2 - Φ a.2 * v) * D b.1 M < f b.1 := by
      simp only [hf]; nlinarith
    linarith
  have hfc : Continuous f := by
    simp only [hf]; exact ((continuous_id.sub continuous_const).sub continuous_const).mul hcont
  have hev : ∀ᶠ x in 𝓝[<] b.1, hxProfit Φ D pw a b < f x :=
    (hfc.continuousAt.tendsto.eventually (lt_mem_nhds hgt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hxb⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨x, ?_⟩
  have hxb' : x < b.1 := hxb
  have : hxProfit Φ D pw (x, a.2) b = f x := by
    simp only [hxProfit, hf, (hxShare_of_lt hxb').1, min_eq_left hxb'.le, M, v]; ring
  rw [this]; exact hx

/-- The free-riding equilibrium's margin: at the wholesale price no deviation earns more than
zero against a rival at `(p_w, 0)`. -/
theorem hx_margin_nonpos (x pw : ℝ) : (x - pw) * hxShare x pw ≤ 0 := by
  rcases lt_trichotomy x pw with h | rfl | h
  · rw [(hxShare_of_lt h).1]; linarith
  · simp
  · rw [(hxShare_of_lt h).2]; simp

/-- **Claim** (Tirole, §4.3.2, p. 183). In the polar case, with `Φ(0) = 0`, `Φ(s) > 0` for
`s > 0`, and demand positive and continuous in the price: Bertrand competition between the
retailers yields the competitive price `p = p_w` for the given `s̄` (undercutting), hence
`p − [p_w + Φ(s̄)] ≤ 0`, hence `s̄ = 0`: NO services are provided and retailers earn zero, in
EVERY equilibrium; and `((p_w, 0), (p_w, 0))` is an equilibrium. -/
theorem claim_4_3_2_a {Φ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {pw : ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ : ∀ s, 0 < s → 0 < Φ s) (hD : ∀ p s, 0 < D p s) (hcont : ∀ s, Continuous fun p => D p s) :
    IsHXNash Φ D pw (pw, 0) (pw, 0) ∧
    ∀ a b, IsHXNash Φ D pw a b →
      min a.1 b.1 = pw ∧ min a.1 b.1 - (pw + Φ (max a.2 b.2)) ≤ 0 ∧ max a.2 b.2 = 0 ∧
      hxProfit Φ D pw a b = 0 ∧ hxProfit Φ D pw b a = 0 := by
  have hΦnn : ∀ s, 0 ≤ s → 0 ≤ Φ s := fun s hs => by
    rcases hs.lt_or_eq with h | h
    · exact (hΦ s h).le
    · rw [← h, hΦ0]
  have hdev : ∀ a' : ℝ × ℝ, 0 ≤ a'.2 → hxProfit Φ D pw a' (pw, 0) ≤ 0 := fun a' ha' => by
    simp only [hxProfit]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hD _ _).le
    have := hx_margin_nonpos a'.1 pw
    have := mul_nonneg (hΦnn _ ha') (hxShare_nonneg 0 a'.2)
    linarith
  have h0 : hxProfit Φ D pw (pw, 0) (pw, 0) = 0 := by simp [hxProfit, hΦ0, hxShare_self]
  refine ⟨⟨le_rfl, le_rfl, fun a' ha' => by rw [h0]; exact hdev a' ha',
    fun b' hb' => by rw [h0]; exact hdev b' hb'⟩,
    fun a b hn => ?_⟩
  obtain ⟨ha, hb, hna, hnb⟩ := hn
  -- each retailer can secure zero by pricing above its rival with no services
  have hza : 0 ≤ hxProfit Φ D pw a b := by
    have := hna (b.1 + 1, 0) le_rfl
    have hz : hxProfit Φ D pw (b.1 + 1, 0) b = 0 := by
      simp only [hxProfit, (hxShare_of_lt (lt_add_one b.1)).2, hΦ0]; ring
    linarith
  have hzb : 0 ≤ hxProfit Φ D pw b a := by
    have := hnb (a.1 + 1, 0) le_rfl
    have hz : hxProfit Φ D pw (a.1 + 1, 0) a = 0 := by
      simp only [hxProfit, (hxShare_of_lt (lt_add_one a.1)).2, hΦ0]; ring
    linarith
  have hsum := hx_sum Φ D pw a b
  have hmax : 0 ≤ max a.2 b.2 := le_max_of_le_left ha
  have hmargin : 0 ≤ min a.1 b.1 - pw - Φ (max a.2 b.2) :=
    (mul_nonneg_iff_of_pos_right (hD _ _)).1 (by linarith)
  have hge : pw ≤ min a.1 b.1 := by linarith [hΦnn _ hmax]
  have heq : min a.1 b.1 = pw := by
    by_contra hne
    have hlt : pw < min a.1 b.1 := lt_of_le_of_ne hge (Ne.symm hne)
    rcases le_total b.1 a.1 with hba | hab
    · rw [min_eq_right hba] at hlt
      obtain ⟨x, hx⟩ := hx_undercut (Φ := Φ) (hcont _) (hD _ _) hba hlt
      exact absurd (hna (x, a.2) ha) (not_le.2 hx)
    · rw [min_eq_left hab] at hlt
      obtain ⟨x, hx⟩ := hx_undercut (Φ := Φ) (a := b) (b := a) (hcont _) (hD _ _) hab hlt
      exact absurd (hnb (x, b.2) hb) (not_le.2 hx)
  have hΦm : Φ (max a.2 b.2) ≤ 0 := by linarith
  have hm0 : max a.2 b.2 = 0 := by
    rcases hmax.lt_or_eq with h | h
    · exact absurd (hΦ _ h) (not_lt.2 hΦm)
    · exact h.symm
  have hsum0 : hxProfit Φ D pw a b + hxProfit Φ D pw b a = 0 := by
    rw [hsum, heq, hm0, hΦ0]; ring
  exact ⟨heq, by rw [heq, hm0, hΦ0]; simp, hm0, by linarith, by linarith⟩

/-- **Claim** (Tirole, §4.3.2, p. 183), instance of the hypotheses of `claim_4_3_2_a`:
`Φ(s) = s` and `D(p, s̄) = e^{s̄ − p}`. -/
theorem claim_4_3_2_a_instance (pw : ℝ) :
    (id 0 : ℝ) = 0 ∧ (∀ s : ℝ, 0 < s → 0 < id s) ∧ (∀ p s : ℝ, 0 < Real.exp (s - p)) ∧
    (∀ s : ℝ, Continuous fun p => Real.exp (s - p)) ∧
    ∀ a b, IsHXNash id (fun p s => Real.exp (s - p)) pw a b → max a.2 b.2 = 0 := by
  have h := claim_4_3_2_a (Φ := id) (D := fun p s => Real.exp (s - p)) (pw := pw) rfl
    (fun s hs => hs) (fun p s => Real.exp_pos _) (fun s => by fun_prop)
  exact ⟨rfl, fun s hs => hs, fun p s => Real.exp_pos _, fun s => by fun_prop,
    fun a b hn => (h.2 a b hn).2.2.1⟩

/-! ### §4.3.5 Dealer cartels (pp. 184-185) -/

/-- A Bertrand demand (MWG's `IsBertrandDemand`) is integrable on every `(p, ∞)`. -/
theorem ccr_bertrand_integrableOn {x : ℝ → ℝ} {pbar : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (p : ℝ) :
    MeasureTheory.IntegrableOn x (Set.Ioi p) := by
  set M := max p pbar
  have h1 : MeasureTheory.IntegrableOn x (Set.Icc p M) := hx.cont.integrableOn_Icc
  have h2 : MeasureTheory.IntegrableOn x (Set.Ioi M) :=
    (MeasureTheory.integrableOn_zero (s := Set.Ioi M)).congr_fun (fun u hu =>
      (hx.zero u (le_trans (le_max_right p pbar) (le_of_lt hu))).symm) measurableSet_Ioi
  refine (h1.union h2).mono_set fun u hu => ?_
  rcases le_or_gt u M with h | h
  · exact Or.inl ⟨le_of_lt hu, h⟩
  · exact Or.inr h

/-- **Claim** (Tirole, §4.3.5, pp. 184-185), Bertrand: retailers buying at the competitive
price `p_w = c` and competing on the final price set `p = c` and make no profit. This is MWG's
Proposition 12.C.1 (`MWG.MarketPower.proposition_12_C_1`), imported: the unique Nash
equilibrium of the Bertrand duopoly is `p₁ = p₂ = c`, where each earns zero. -/
theorem claim_4_3_5_a_bertrand {x : ℝ → ℝ} {pbar c : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hc : 0 < c) (hxc : 0 < x c) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (MWG.MarketPower.bertrandGame (Fin 2) x c)
      (fun _ => c) ∧
    (∀ p : Fin 2 → ℝ, MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) x c) p → p = fun _ => c) ∧
    ∀ j : Fin 2, MWG.MarketPower.bertrandProfit x c (fun _ => c) j = 0 := by
  obtain ⟨h1, h2⟩ := MWG.MarketPower.proposition_12_C_1 hx hc hxc
  exact ⟨h1, h2, fun j => by simp [MWG.MarketPower.bertrandProfit]⟩

/-- **Claim** (Tirole, §4.3.5, p. 185). Retailer-imposed restraints lower welfare as monopoly
pricing does: total surplus `∫_p^∞ D + (p − c)D(p)` is STRICTLY decreasing in the retail price
above marginal cost (for a Bertrand demand, as long as demand is positive at the higher
price), while the cartel profit `(p₀ − c)D(p₀)` of RPM at `p₀ > c` is positive. -/
theorem claim_4_3_5_a {x : ℝ → ℝ} {pbar c p p' : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand x pbar) (hcp : c ≤ p) (hpp : p < p')
    (hpos : 0 < x p') :
    welfareAt c x p' < welfareAt c x p ∧ 0 < (p' - c) * x p' := by
  have hint := ccr_bertrand_integrableOn hx p
  have hCS : consumerSurplusAt x p - consumerSurplusAt x p' = ∫ u in p..p', x u :=
    intervalIntegral.integral_Ioi_sub_Ioi hint hpp.le
  have hI : ∫ u in p..p', (x u - x p') = (∫ u in p..p', x u) - (p' - p) * x p' := by
    rw [intervalIntegral.integral_sub (hx.cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hJ : 0 < ∫ u in p..p', (x u - x p') :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hx.cont.sub continuous_const).intervalIntegrable _ _)
      (fun u hu => sub_pos.2 (hx.strictAnti u p' hu.2 hpos)) hpp
  have hxp : x p' < x p := hx.strictAnti p p' hpp hpos
  have hprod : 0 ≤ (p - c) * (x p - x p') := mul_nonneg (by linarith) (by linarith)
  refine ⟨?_, mul_pos (by linarith) hpos⟩
  unfold welfareAt aggregateProfit
  nlinarith

/-- **Claim** (Tirole, §4.3.5, pp. 184-185), instance: with MWG's linear Bertrand demand
`max{0, 1 − p}` and `c = 1/4`, Bertrand pricing gives `p = c` with zero profits, while RPM at
`p₀ = 1/2` yields a positive cartel profit and strictly lower welfare. -/
theorem claim_4_3_5_a_instance :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) (MWG.MarketPower.bcLinDemand 1) (1 / 4))
      (fun _ => 1 / 4) ∧
    welfareAt (1 / 4) (MWG.MarketPower.bcLinDemand 1) (1 / 2) <
      welfareAt (1 / 4) (MWG.MarketPower.bcLinDemand 1) (1 / 4) ∧
    0 < (1 / 2 - 1 / 4) * MWG.MarketPower.bcLinDemand 1 (1 / 2) := by
  have hx := MWG.MarketPower.bcLinDemand_isBertrand 1
  have hpos : ∀ q : ℝ, q < 1 → 0 < MWG.MarketPower.bcLinDemand 1 q := fun q hq => by
    simp only [MWG.MarketPower.bcLinDemand]; exact lt_max_of_lt_right (by linarith)
  exact ⟨(claim_4_3_5_a_bertrand hx (by norm_num) (hpos _ (by norm_num))).1,
    claim_4_3_5_a hx le_rfl (by norm_num) (hpos _ (by norm_num))⟩

end TIO.VerticalControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Retail competition, delegation and insurance

Tirole, §4.6 (introduction), §4.6.1, §4.6.1.1 and §4.6.1.2 up to Exercise 4.7, pp. 187-191, and
the Answer to Exercise 4.7, p. 201.

**Model.** Uncertainty is a finite state space `Ω` with probabilities (`RCDist`, expectation
`RCDist.expect`); in state `ω` demand is `D(p, d ω)` and the common retail cost per unit is
`γ ω`. The manufacturer offers the `n` retailers a two-part tariff `T(q) = A + p_w q`
(Assumptions 1-3) together with either retail competition or exclusive territories
(Assumption 4). A retailer's profit is `(p − p_w − γ)q − A` (`rcRetailerProfit`), the
manufacturer's `n(A + p_w q) − c(nq)` (`rcManufacturerProfit`). Under competition the retail
price is `p_w + γ` and each retailer sells `D/n`; under exclusive territories each retailer
chooses his price ex post against `D/n` (`IsRCTerritoryChoice`). Retailers accept when
(4.6) `E U(profit) ≥ U(0)` holds (`IsRCParticipating`); infinite risk aversion is the
worst-case criterion (`IsRCParticipatingMin`). The sets of manufacturer profits the two
arrangements can achieve are `rcCompProfits` and `rcTerritoryProfits`.

**Results.**
* `claim_4_6_1_noUncertainty_et`, `claim_4_6_1_noUncertainty_rpm`: without uncertainty
  exclusive territories (with `p_w = c` and a fee) give the integrated profit, an upper bound for
  every arrangement, and RPM at the prevailing price duplicates any outcome.
* `claim_4_6_1_a`: `D = d − p` gives `pᵐ(d, γ) = (d + c + γ)/2`.
* `claim_4_6_1_b` (MWG Proposition 12.C.1 via `claim_4_3_5_a_bertrand`),
  `claim_4_6_1_b_linear`: competition prices at `p_w + γ`, unresponsive to `d`, full
  pass-through of `γ` (one half for the linear integrated price).
* `claim_4_6_1_c`, `rc_territoryChoice_iff`: under exclusive territories with `p_w = c` each
  retailer chooses `pᵐ(d, γ)`.
* `claim_4_6_1_d`: competing retailers are perfectly insured; `claim_4_6_1_e`: exclusive
  territories with `p_w = c` leave the manufacturer a deterministic profit `nA`.
* `eq_4_6`, `claim_4_6_1_f`: the participation constraint binds at the optimal fee.
* `footnote_4_42` (Jensen), `footnote_4_42_pratt` (`−U₁''/U₁' ≥ −U₂''/U₂'` gives
  `U₁ = h ∘ U₂` with `h` concave), `footnote_4_42_exp`, `footnote_4_42_exp_index`: the
  Arrow-Pratt theorem and the exponential family `U = −e^{−ξx}`.
* Proposition 1 (`claim_4_6_1_prop1`, alias `rc_proposition_1`): `claim_4_6_1_g`
  (competition profits do not depend on risk aversion; fee zero, `claim_4_6_1_g_fee`),
  `claim_4_6_1_h` (exclusive-territory profits fall with risk aversion), `claim_4_6_1_i`,
  `claim_4_6_1_i_strict` (risk neutrality: exclusive territories reach the expected integrated
  profit and beat competition), `claim_4_6_1_prop1_linear` (the sufficient conditions hold for
  `D = d − p`) and `exercise_4_7` with `exercise_4_7_fee`, `exercise_4_7_demand_bound`,
  `exercise_4_7_instance` (infinite risk aversion: competition with no fee and
  `p_w' = pᵐ(p_w + γ̄, d̲) − γ̄` beats exclusive territories).
* Instances of every hypothesis bundle: `claim_4_6_1_b_instance`, `claim_4_6_1_f_instance`,
  `claim_4_6_1_prop1_instance`, `exercise_4_7_instance`; `rc_sufficient_of_deriv` turns the
  derivative conditions of Proposition 1 into the monotone ones used.

**Departures.** Expectations are over a finite state space. Prices are positive, as in Ch 1's
monopoly price. Competition is Bertrand among identical retailers sharing demand equally; the
competitive arrangements compared are those with positive retail prices. "Proposition 1" is
made precise with achievable-profit sets: the competitive set is the same for all strictly
increasing `U`, the exclusive-territory set shrinks as `U` becomes more risk-averse (in the
`U₁ = h ∘ U₂` sense), and the difference of maxima grows. Exercise 4.7 assumes that a worst state
(lowest `d`, highest `γ`) has positive probability, demand is positive there at the
exclusive-territory price, and `p_w ≥ c` (as the Answer's chain uses).
-/

namespace TIO.VerticalControl

open Filter Topology

/-! ### Finite uncertainty -/

/-- A finite probability distribution over the states of nature `Ω` (Tirole, §4.6.1.1, p. 187:
the realizations of demand and retail cost; our departure: finitely many states). -/
structure RCDist (Ω : Type*) [Fintype Ω] where
  /-- The probability of each state. -/
  prob : Ω → ℝ
  /-- Probabilities are non-negative. -/
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to one. -/
  prob_sum : ∑ ω, prob ω = 1

variable {Ω : Type*} [Fintype Ω]

/-- The expectation `E f = Σ_ω P(ω) f(ω)` (Tirole, fn 38, p. 188: `E` over `d` and `γ`). -/
def RCDist.expect (P : RCDist Ω) (f : Ω → ℝ) : ℝ := ∑ ω, P.prob ω * f ω

/-- The expectation of a constant is the constant. -/
theorem rc_expect_const (P : RCDist Ω) (a : ℝ) : P.expect (fun _ => a) = a := by
  simp only [RCDist.expect, ← Finset.sum_mul, P.prob_sum, one_mul]

/-- The expectation is monotone. -/
theorem rc_expect_le (P : RCDist Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.prob_nonneg ω)

/-- The expectation is additive. -/
theorem rc_expect_add (P : RCDist Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp only [RCDist.expect, mul_add, Finset.sum_add_distrib]

/-- The expectation of a difference. -/
theorem rc_expect_sub (P : RCDist Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  simp only [RCDist.expect, mul_sub, Finset.sum_sub_distrib]

/-- The expectation commutes with multiplication by a constant. -/
theorem rc_expect_const_mul (P : RCDist Ω) (a : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => a * f ω) = a * P.expect f := by
  rw [RCDist.expect, RCDist.expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Some state has positive probability. -/
theorem rc_exists_pos (P : RCDist Ω) : ∃ ω, 0 < P.prob ω := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ ω, P.prob ω = 0 :=
    Finset.sum_eq_zero fun ω _ => le_antisymm (hcon ω) (P.prob_nonneg ω)
  rw [P.prob_sum] at h0
  exact one_ne_zero h0

/-- A certainty equivalent `z` with `U(z) = E U(x)` exists for a continuous nondecreasing `U`
(Tirole, fn 42, p. 190). -/
theorem rc_exists_certaintyEquiv (P : RCDist Ω) {U : ℝ → ℝ} (hc : Continuous U) (hm : Monotone U)
    (x : Ω → ℝ) : ∃ z, U z = P.expect (fun ω => U (x ω)) := by
  obtain ⟨ω₀, -⟩ := rc_exists_pos P
  have hne : (Finset.univ : Finset Ω).Nonempty := ⟨ω₀, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ x hne
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ x hne
  have h1 : U (x a) ≤ P.expect (fun ω => U (x ω)) := by
    calc U (x a) = P.expect (fun _ => U (x a)) := (rc_expect_const P _).symm
      _ ≤ _ := rc_expect_le P fun ω => hm (ha ω (Finset.mem_univ _))
  have h2 : P.expect (fun ω => U (x ω)) ≤ U (x b) := by
    calc _ ≤ P.expect (fun _ => U (x b)) :=
          rc_expect_le P fun ω => hm (hb ω (Finset.mem_univ _))
      _ = U (x b) := rc_expect_const P _
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (ha b (Finset.mem_univ _)) hc.continuousOn ⟨h1, h2⟩
  exact ⟨z, hz⟩

/-- Jensen's inequality for `U₁ = h ∘ U₂` with `h` concave: `E U₁(x) ≤ h(E U₂(x))`. -/
theorem rc_jensen (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (x : Ω → ℝ) :
    P.expect (fun ω => U₁ (x ω)) ≤ h (P.expect (fun ω => U₂ (x ω))) := by
  have hJ := hh.le_map_sum (t := Finset.univ) (w := P.prob) (p := fun ω => U₂ (x ω))
    (fun ω _ => P.prob_nonneg ω) P.prob_sum (fun ω _ => hs _)
  simp only [smul_eq_mul] at hJ
  simpa only [RCDist.expect, hcomp] using hJ

/-! ### Footnote 42: the Arrow-Pratt theorem -/

/-- **Footnote 42** (Tirole, p. 190; Arrow 1970, Pratt 1964). If `U₁` is more risk-averse than
`U₂`, in the form `U₁ = h ∘ U₂` with `h` concave, then for every (finitely supported) random
income `x` the certainty equivalent `x̄₁`, `U₁(x̄₁) = E U₁(x)`, is at most the certainty
equivalent `x̄₂`, `U₂(x̄₂) = E U₂(x)`. -/
theorem footnote_4_42 (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁) (x : Ω → ℝ)
    {z₁ z₂ : ℝ} (hz₁ : U₁ z₁ = P.expect (fun ω => U₁ (x ω)))
    (hz₂ : U₂ z₂ = P.expect (fun ω => U₂ (x ω))) : z₁ ≤ z₂ := by
  have h1 : U₁ z₁ ≤ U₁ z₂ := by
    rw [hz₁, hcomp z₂, hz₂]
    exact rc_jensen P hh hs hcomp x
  exact hU₁.le_iff_le.mp h1

/-- **Footnote 42, the Arrow-Pratt index** (Tirole, p. 190). If `U₁, U₂` are twice
differentiable with `U₁', U₂' > 0` and `−U₁''/U₁' ≥ −U₂''/U₂'` everywhere (`U₁` more
risk-averse), then `U₁ = h ∘ U₂` for some `h` concave on the range of `U₂`. -/
theorem footnote_4_42_pratt {U₁ U₂ U₁' U₂' U₁'' U₂'' : ℝ → ℝ}
    (h₁ : ∀ x, HasDerivAt U₁ (U₁' x) x) (h₂ : ∀ x, HasDerivAt U₂ (U₂' x) x)
    (h₁' : ∀ x, HasDerivAt U₁' (U₁'' x) x) (h₂' : ∀ x, HasDerivAt U₂' (U₂'' x) x)
    (hp₁ : ∀ x, 0 < U₁' x) (hp₂ : ∀ x, 0 < U₂' x)
    (hra : ∀ x, -U₂'' x / U₂' x ≤ -U₁'' x / U₁' x) :
    ∃ h : ℝ → ℝ, ConcaveOn ℝ (Set.range U₂) h ∧ ∀ y, U₁ y = h (U₂ y) := by
  -- the ratio `g = U₁'/U₂'` is antitone
  have hgd : ∀ x, HasDerivAt (fun t => U₁' t / U₂' t)
      ((U₁'' x * U₂' x - U₁' x * U₂'' x) / U₂' x ^ 2) x :=
    fun x => (h₁' x).div (h₂' x) (hp₂ x).ne'
  have hg : Antitone (fun t => U₁' t / U₂' t) := by
    refine antitone_of_hasDerivAt_nonpos hgd fun x => ?_
    have h := hra x
    rw [div_le_div_iff₀ (hp₂ x) (hp₁ x)] at h
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hmono : StrictMono U₂ := strictMono_of_hasDerivAt_pos h₂ hp₂
  have hc₁ : Continuous U₁ := continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  have hc₂ : Continuous U₂ := continuous_iff_continuousAt.2 fun x => (h₂ x).continuousAt
  have hord : (Set.range U₂).OrdConnected := (isPreconnected_range hc₂).ordConnected
  have hk : ∀ t, U₁ (Function.invFun U₂ (U₂ t)) = U₁ t := fun t => by
    rw [Function.leftInverse_invFun hmono.injective t]
  -- the slope of `U₁` against `U₂` on `[a, b]` is a value of `g` inside `(a, b)`
  have hslope : ∀ a b, a < b → ∃ t ∈ Set.Ioo a b,
      (U₁ b - U₁ a) / (U₂ b - U₂ a) = U₁' t / U₂' t := by
    intro a b hab
    obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope U₁ U₁' hab hc₁.continuousOn
      (fun t _ => h₁ t) U₂ U₂' hc₂.continuousOn (fun t _ => h₂ t)
    refine ⟨t, ht, ?_⟩
    have hD : 0 < U₂ b - U₂ a := sub_pos.2 (hmono hab)
    rw [div_eq_div_iff hD.ne' (hp₂ t).ne']
    linarith
  refine ⟨fun y => U₁ (Function.invFun U₂ y), ?_, fun y => (hk y).symm⟩
  refine concaveOn_of_slope_anti_adjacent hord.convex ?_
  intro x y z hx hz hxy hyz
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hord.out ⟨a, rfl⟩ ⟨c, rfl⟩ ⟨hxy.le, hyz.le⟩
  simp only [hk]
  have hab : a < b := hmono.lt_iff_lt.mp hxy
  have hbc : b < c := hmono.lt_iff_lt.mp hyz
  obtain ⟨t, ht, het⟩ := hslope a b hab
  obtain ⟨u, hu, heu⟩ := hslope b c hbc
  rw [het, heu]
  exact hg (ht.2.trans hu.1).le

/-- The exponential utility `U(x) = −e^{−ξx}` (Tirole, fn 42, p. 190). -/
noncomputable def rcExpUtility (ξ x : ℝ) : ℝ := -Real.exp (-(ξ * x))

/-- **Footnote 42, the exponential family** (Tirole, p. 190). `U(x) = −e^{−ξx}` has
`U' = ξe^{−ξx}`, `U'' = −ξ²e^{−ξx}`, so its index of absolute risk aversion `−U''/U'` is `ξ`. -/
theorem footnote_4_42_exp_index (ξ x : ℝ) :
    HasDerivAt (rcExpUtility ξ) (ξ * Real.exp (-(ξ * x))) x ∧
      HasDerivAt (fun y => ξ * Real.exp (-(ξ * y))) (-(ξ ^ 2 * Real.exp (-(ξ * x)))) x ∧
      (ξ ≠ 0 → -(-(ξ ^ 2 * Real.exp (-(ξ * x)))) / (ξ * Real.exp (-(ξ * x))) = ξ) := by
  have h0 : HasDerivAt (fun y => -(ξ * y)) (-ξ) x := by
    have h := (hasDerivAt_id x).const_mul (-ξ)
    convert h using 1
    · ext y
      simp only [id]
      ring
    · ring
  refine ⟨?_, ?_, fun hξ => ?_⟩
  · have h := h0.exp.const_mul (-1)
    have hf : rcExpUtility ξ = fun y => -1 * Real.exp (-(ξ * y)) := by
      ext y
      simp only [rcExpUtility]
      ring
    rw [hf]
    convert h using 1
    ring
  · have h := h0.exp.const_mul ξ
    convert h using 1
    ring
  · have he := Real.exp_pos (-(ξ * x))
    field_simp

/-- **Footnote 42, exponential family ordered by `ξ`** (Tirole, p. 190). For `0 < ξ₂ ≤ ξ₁`, the
certainty equivalent of any finitely supported income under `−e^{−ξ₁x}` is at most that under
`−e^{−ξ₂x}`. -/
theorem footnote_4_42_exp (P : RCDist Ω) {ξ₁ ξ₂ : ℝ} (hξ₂ : 0 < ξ₂) (hξ : ξ₂ ≤ ξ₁) (x : Ω → ℝ)
    {z₁ z₂ : ℝ} (hz₁ : rcExpUtility ξ₁ z₁ = P.expect (fun ω => rcExpUtility ξ₁ (x ω)))
    (hz₂ : rcExpUtility ξ₂ z₂ = P.expect (fun ω => rcExpUtility ξ₂ (x ω))) : z₁ ≤ z₂ := by
  have hξ₁ : 0 < ξ₁ := hξ₂.trans_le hξ
  have e₁ := fun t => footnote_4_42_exp_index ξ₁ t
  have e₂ := fun t => footnote_4_42_exp_index ξ₂ t
  have hp : ∀ ξ : ℝ, 0 < ξ → ∀ t, 0 < ξ * Real.exp (-(ξ * t)) :=
    fun ξ hξ t => mul_pos hξ (Real.exp_pos _)
  obtain ⟨h, hh, hcomp⟩ := footnote_4_42_pratt (fun t => (e₁ t).1) (fun t => (e₂ t).1)
    (fun t => (e₁ t).2.1) (fun t => (e₂ t).2.1) (hp ξ₁ hξ₁) (hp ξ₂ hξ₂)
    (fun t => by rw [(e₁ t).2.2 hξ₁.ne', (e₂ t).2.2 hξ₂.ne']; exact hξ)
  exact footnote_4_42 P hh (fun y => ⟨y, rfl⟩) hcomp
    (strictMono_of_hasDerivAt_pos (fun t => (e₁ t).1) (hp ξ₁ hξ₁)) x hz₁ hz₂

/-! ### The retail model (§4.6.1.1-§4.6.1.2) -/

/-- A retailer's profit `(p − p_w − γ)q − A` when he sells `q` at retail price `p`, wholesale
price `p_w`, retail cost `γ` per unit and franchise fee `A` (Tirole, §4.6.1.2, p. 190; fn 38,
p. 188). -/
def rcRetailerProfit (pw γ A p q : ℝ) : ℝ := (p - pw - γ) * q - A

/-- The manufacturer's profit `n(A + p_w q) − c(nq)` from `n` retailers each buying `q` under
the two-part tariff `T(q) = A + p_w q` at unit cost `c` (Tirole, §4.6.1.2, p. 190). -/
def rcManufacturerProfit (n : ℕ) (c pw A q : ℝ) : ℝ := n * (A + pw * q) - c * (n * q)

/-- The participation constraint (4.6) `E U((p − p_w − γ)q − A) ≥ U(0)` for the random profit
`y` (Tirole, §4.6.1.2, p. 190). -/
def IsRCParticipating (P : RCDist Ω) (U : ℝ → ℝ) (y : Ω → ℝ) : Prop :=
  U 0 ≤ P.expect (fun ω => U (y ω))

/-- Participation under infinite risk aversion, `E U(x) = min x` (Tirole, p. 190): the profit is
non-negative in every state of positive probability. -/
def IsRCParticipatingMin (P : RCDist Ω) (y : Ω → ℝ) : Prop := ∀ ω, 0 < P.prob ω → 0 ≤ y ω

/-- Under exclusive territories a retailer, knowing `(d, γ)`, chooses a positive price `p`
maximising `(p − p_w − γ)D(p, d)/n − A` (Tirole, §4.6.1.1, p. 188). -/
def IsRCTerritoryChoice (D : ℝ → ℝ → ℝ) (n : ℕ) (pw γ d A p : ℝ) : Prop :=
  0 < p ∧ ∀ p', 0 < p' → rcRetailerProfit pw γ A p' (D p' d / n) ≤
    rcRetailerProfit pw γ A p (D p d / n)

/-- The manufacturer's profits achievable under retail competition (Tirole, §4.6.1.2, p. 190):
a two-part tariff `(A, w)`, Bertrand retail price `w + γ` (positive) in every state, each retailer
selling `D/n`, retailers accepting by (4.6). -/
def rcCompProfits (P : RCDist Ω) (U : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ) (c : ℝ) :
    Set ℝ :=
  {x | ∃ w A, (∀ ω, 0 < w + γ ω) ∧
    IsRCParticipating P U (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (D (w + γ ω) (d ω) / n))
    ∧ x = P.expect (fun ω => rcManufacturerProfit n c w A (D (w + γ ω) (d ω) / n))}

/-- The manufacturer's profits achievable under exclusive territories (Tirole, §4.6.1.2,
p. 190): a two-part tariff `(A, p_w)`, retail prices chosen ex post by the territorial
monopolists, retailers accepting by (4.6). -/
def rcTerritoryProfits (P : RCDist Ω) (U : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ)
    (c : ℝ) : Set ℝ :=
  {x | ∃ pw A, ∃ p : Ω → ℝ, (∀ ω, IsRCTerritoryChoice D n pw (γ ω) (d ω) A (p ω)) ∧
    IsRCParticipating P U (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (D (p ω) (d ω) / n)) ∧
    x = P.expect (fun ω => rcManufacturerProfit n c pw A (D (p ω) (d ω) / n))}

/-- With `n` retailers each selling `Q/n`, the manufacturer's profit is `nA + (p_w − c)Q`. -/
theorem rc_manufacturerProfit_eq {n : ℕ} (hn : 0 < n) (c pw A Q : ℝ) :
    rcManufacturerProfit n c pw A (Q / n) = n * A + (pw - c) * Q := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [rcManufacturerProfit]
  field_simp
  ring

/-- The manufacturer's plus the retailers' profits: `(p − c − γ)Q`. -/
theorem rc_profit_split {n : ℕ} (hn : 0 < n) (c pw γ A p Q : ℝ) :
    rcManufacturerProfit n c pw A (Q / n) =
      (p - c - γ) * Q - n * rcRetailerProfit pw γ A p (Q / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rc_manufacturerProfit_eq hn]
  simp only [rcRetailerProfit]
  field_simp
  ring

/-- A competing retailer's profit is `−A`: his margin is zero. -/
theorem rc_comp_retailerProfit (w γ A q : ℝ) : rcRetailerProfit w γ A (w + γ) q = -A := by
  simp only [rcRetailerProfit]
  ring

/-- The exclusive-territory choice at wholesale price `p_w` is Tirole Ch 1's monopoly price at
marginal cost `p_w + γ` (Tirole, §4.6.1.1, p. 188). -/
theorem rc_territoryChoice_iff {D : ℝ → ℝ → ℝ} {n : ℕ} (hn : 0 < n) {pw γ d A p : ℝ} :
    IsRCTerritoryChoice D n pw γ d A p ↔ IsIntegratedPrice (pw + γ) (fun x => D x d) p := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have k : ∀ x, rcRetailerProfit pw γ A x (D x d / n) =
      Monopoly.priceProfit (fun x => D x d) (fun q => (pw + γ) * q) x / n - A := by
    intro x
    simp only [rcRetailerProfit, Monopoly.priceProfit]
    ring
  have e : ∀ x y, rcRetailerProfit pw γ A x (D x d / n) ≤ rcRetailerProfit pw γ A y (D y d / n) ↔
      Monopoly.priceProfit (fun x => D x d) (fun q => (pw + γ) * q) x ≤
        Monopoly.priceProfit (fun x => D x d) (fun q => (pw + γ) * q) y := by
    intro x y
    rw [k, k, sub_le_sub_iff_right, div_le_div_iff_of_pos_right hn']
  unfold IsRCTerritoryChoice IsIntegratedPrice Monopoly.IsMonopolyPrice
  exact ⟨fun ⟨hp, h⟩ => ⟨hp, fun x hx => (e x p).1 (h x hx)⟩,
    fun ⟨hp, h⟩ => ⟨hp, fun x hx => (e x p).2 (h x hx)⟩⟩

/-! ### §4.6.1: no uncertainty -/

/-- **Claim** (Tirole, §4.6.1, p. 187). Without uncertainty exclusive territories cannot hurt
the manufacturer: with `p_w = c` each territorial retailer chooses the integrated price `pᵐ`, the
fee `A = Πᵐ/n` leaves him zero, and the manufacturer earns the integrated profit
`Πᵐ = (pᵐ − c − γ)D(pᵐ)`, which bounds his profit under any arrangement in which the `n`
retailers sell `D(p)/n` each at some price `p > 0` and accept. -/
theorem claim_4_6_1_noUncertainty_et {D : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {c γ pm : ℝ}
    (hpm : IsIntegratedPrice (c + γ) D pm) :
    IsRCTerritoryChoice (fun p _ => D p) n c γ 0 ((pm - c - γ) * D pm / n) pm ∧
      rcRetailerProfit c γ ((pm - c - γ) * D pm / n) pm (D pm / n) = 0 ∧
      rcManufacturerProfit n c c ((pm - c - γ) * D pm / n) (D pm / n) = (pm - c - γ) * D pm ∧
      ∀ pw A p, 0 < p → 0 ≤ rcRetailerProfit pw γ A p (D p / n) →
        rcManufacturerProfit n c pw A (D p / n) ≤ (pm - c - γ) * D pm := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨(rc_territoryChoice_iff hn).2 hpm, ?_, ?_, fun pw A p hp hacc => ?_⟩
  · simp only [rcRetailerProfit]
    field_simp
    ring
  · rw [rc_manufacturerProfit_eq hn]
    field_simp
    ring
  · rw [rc_profit_split hn c pw γ A p]
    have h1 := hpm.2 p hp
    simp only [Monopoly.priceProfit] at h1
    have h2 : 0 ≤ (n : ℝ) * rcRetailerProfit pw γ A p (D p / n) :=
      mul_nonneg (Nat.cast_nonneg n) hacc
    nlinarith

/-- **Claim** (Tirole, §4.6.1, p. 187). Without uncertainty RPM cannot hurt the manufacturer
either: imposing the retail price `p` that prevails under a contract `K` leaves `p` the
retailer's (unique) choice, so the outcome is duplicated. -/
theorem claim_4_6_1_noUncertainty_rpm {D : ℝ → ℝ} {K : Contract} {p : ℝ}
    (hp : IsRetailerChoice D K p) :
    IsRetailerChoice D (K.rpm p) p ∧ ∀ p', IsRetailerChoice D (K.rpm p) p' → p' = p := by
  refine ⟨⟨⟨hp.1, rfl⟩, hp.2.1, fun p' hp' _ => ?_⟩, fun p' hp' => hp'.1.2⟩
  have h : p' = p := hp'.2
  rw [h]

/-! ### §4.6.1.1 Delegation -/

/-- **Claim** (Tirole, §4.6.1.1, p. 188). For linear demand `D(p, d) = d − p` the ex post
integrated price is `pᵐ(d, γ) = (d + c + γ)/2` (when positive); it grows with `d` and `γ`. -/
theorem claim_4_6_1_a {c γ d : ℝ} (hpos : 0 < d + c + γ) :
    IsIntegratedPrice (c + γ) (fun p => d - p) ((d + c + γ) / 2) := by
  refine ⟨by linarith, fun p _ => ?_⟩
  simp only [Monopoly.priceProfit]
  nlinarith [sq_nonneg (p - (d + c + γ) / 2)]

/-- **Claim** (Tirole, §4.6.1.1, p. 188). Under retail competition the price is driven to the
retailers' marginal cost `p = p_w + γ`: with Bertrand competition (MWG Proposition 12.C.1, via
`claim_4_3_5_a_bertrand`), `p_w + γ` is the unique Nash equilibrium price in every demand
state `d`, and the margin `p − p_w − γ` is zero. -/
theorem claim_4_6_1_b {D : ℝ → ℝ → ℝ} {pbar w γ d : ℝ}
    (hx : MWG.MarketPower.IsBertrandDemand (fun p => D p d) pbar) (hc : 0 < w + γ)
    (hxc : 0 < D (w + γ) d) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame (Fin 2) (fun p => D p d) (w + γ)) (fun _ => w + γ) ∧
      (∀ p : Fin 2 → ℝ, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame (Fin 2) (fun p => D p d) (w + γ)) p →
          p = fun _ => w + γ) ∧
      (w + γ) - w - γ = 0 := by
  obtain ⟨h1, h2, -⟩ := claim_4_3_5_a_bertrand hx hc hxc
  exact ⟨h1, h2, by ring⟩

/-- **Claim** (Tirole, §4.6.1.1, p. 188). The competitive price `p_w + γ` does not respond to the
demand parameter and passes the retail cost through fully, whereas the linear-demand integrated
price `(d + c + γ)/2` responds to `d` and passes through only half (50 percent) of the cost. -/
theorem claim_4_6_1_b_linear (c w d d' γ γ' : ℝ) :
    ((w + γ') - (w + γ) = γ' - γ) ∧
      ((d' + c + γ) / 2 - (d + c + γ) / 2 = (d' - d) / 2) ∧
      ((d + c + γ') / 2 - (d + c + γ) / 2 = (γ' - γ) / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The demand `max(d − p, 0)` is an MWG Bertrand demand with choke price `d`. -/
theorem rc_maxLinear_bertrand (d : ℝ) :
    MWG.MarketPower.IsBertrandDemand (fun p => max (d - p) 0) d where
  cont := (continuous_const.sub continuous_id).max continuous_const
  nonneg _ := le_max_right _ _
  strictAnti p p' hpp' hpos := by
    have h1 : 0 < d - p' := by
      rcases lt_max_iff.mp hpos with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    rw [max_eq_left h1.le, max_eq_left (by linarith)]
    linarith
  zero p hp := max_eq_right (by linarith)

/-- Instance of `claim_4_6_1_b`: demand `max(3 − p, 0)`, `p_w = 1`, `γ = 1`. -/
theorem claim_4_6_1_b_instance :
    ∀ p : Fin 2 → ℝ, MWG.SimultaneousMoveGames.IsNashEquilibrium
      (MWG.MarketPower.bertrandGame (Fin 2) (fun p => max (3 - p) 0) (1 + 1)) p ↔
        p = fun _ => 1 + 1 := by
  have h := claim_4_6_1_b (D := fun p d => max (d - p) 0) (rc_maxLinear_bertrand 3)
    (by norm_num : (0 : ℝ) < 1 + 1) (by norm_num)
  intro p
  exact ⟨h.2.1 p, fun hp => hp ▸ h.1⟩

/-- **Claim** (Tirole, §4.6.1.1, p. 188). Under exclusive territories with `p_w = c`, each
retailer maximising `(p − c − γ)D(p, d)/n − A` chooses the right retail price `pᵐ(d, γ)`. -/
theorem claim_4_6_1_c {D : ℝ → ℝ → ℝ} {n : ℕ} (hn : 0 < n) {c γ d A p : ℝ} :
    IsRCTerritoryChoice D n c γ d A p ↔ IsIntegratedPrice (c + γ) (fun x => D x d) p :=
  rc_territoryChoice_iff hn

/-! ### §4.6.1.1 Insurance -/

/-- **Claim** (Tirole, §4.6.1.1, pp. 188-189). Competing retailers are perfectly insured: their
margin `p − p_w − γ` is zero in every state, so their profit is the deterministic `−A` and their
expected utility is `U(−A)`, whatever their quantities and their utility function. -/
theorem claim_4_6_1_d (P : RCDist Ω) (U : ℝ → ℝ) (γ q : Ω → ℝ) (w A : ℝ) :
    (∀ ω, (w + γ ω) - w - γ ω = 0) ∧
      (∀ ω, rcRetailerProfit w (γ ω) A (w + γ ω) (q ω) = -A) ∧
      P.expect (fun ω => U (rcRetailerProfit w (γ ω) A (w + γ ω) (q ω))) = U (-A) := by
  refine ⟨fun ω => by ring, fun ω => rc_comp_retailerProfit _ _ _ _, ?_⟩
  simp only [rc_comp_retailerProfit]
  exact rc_expect_const P _

omit [Fintype Ω] in
/-- **Claim** (Tirole, §4.6.1.1, p. 189). Under exclusive territories with `p_w = c` the
manufacturer bears no risk, his profit being `nA` in every state, while the retailers bear all
fluctuations: the difference of a retailer's profits between two states is `1/n` of the
difference of the vertical structure's profits `(p − c − γ)D(p, d)`. -/
theorem claim_4_6_1_e {D : ℝ → ℝ → ℝ} {n : ℕ} (hn : 0 < n) (c A : ℝ) (d γ p : Ω → ℝ) :
    (∀ ω, rcManufacturerProfit n c c A (D (p ω) (d ω) / n) = n * A) ∧
      ∀ ω ω', rcRetailerProfit c (γ ω) A (p ω) (D (p ω) (d ω) / n) -
          rcRetailerProfit c (γ ω') A (p ω') (D (p ω') (d ω') / n) =
        ((p ω - c - γ ω) * D (p ω) (d ω) - (p ω' - c - γ ω') * D (p ω') (d ω')) / n := by
  refine ⟨fun ω => by rw [rc_manufacturerProfit_eq hn]; ring, fun ω ω' => ?_⟩
  simp only [rcRetailerProfit]
  ring

/-! ### §4.6.1.2 The participation constraint (4.6) -/

/-- **Equation (4.6)** (Tirole, §4.6.1.2, p. 190). The retailer accepts the contract when
`E U((p − p_w − γ)q − A) ≥ U(0)`, the expectation being over `d` and `γ`. -/
theorem eq_4_6 (P : RCDist Ω) (U : ℝ → ℝ) (pw A : ℝ) (γ p q : Ω → ℝ) :
    IsRCParticipating P U (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (q ω)) ↔
      U 0 ≤ ∑ ω, P.prob ω * U ((p ω - pw - γ ω) * q ω - A) :=
  Iff.rfl

/-- **Claim** (Tirole, §4.6.1.2, p. 190). In equilibrium (4.6) holds with equality: if the fee
`A` maximises the manufacturer's profit `nA + R` (`R` not depending on `A`, `n > 0`) among fees
satisfying (4.6), and `U` is continuous (Tirole: `U' > 0`), then
`E U(y − A) = U(0)`. -/
theorem claim_4_6_1_f (P : RCDist Ω) {U : ℝ → ℝ} (hUc : Continuous U) (y : Ω → ℝ) {n : ℕ}
    (hn : 0 < n) (R : ℝ) {A : ℝ}
    (hA : IsRCParticipating P U (fun ω => y ω - A))
    (hmax : ∀ A', IsRCParticipating P U (fun ω => y ω - A') → (n : ℝ) * A' + R ≤ n * A + R) :
    P.expect (fun ω => U (y ω - A)) = U 0 := by
  refine le_antisymm ?_ hA
  by_contra hlt
  push Not at hlt
  have hF : Continuous fun a => P.expect (fun ω => U (y ω - a)) := by
    unfold RCDist.expect
    fun_prop
  have hev : ∀ᶠ a in 𝓝 A, U 0 < P.expect (fun ω => U (y ω - a)) :=
    hF.continuousAt.eventually (lt_mem_nhds hlt)
  obtain ⟨a, ha1, ha2⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi A))).and self_mem_nhdsWithin).exists
  have h := hmax a ha1.le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : (n : ℝ) * A < n * a := mul_lt_mul_of_pos_left ha2 hn'
  linarith

/-- Instance of `claim_4_6_1_f`: risk-neutral retailers (`U = id`), one retailer, the fee
`A = E y` is optimal. -/
theorem claim_4_6_1_f_instance (P : RCDist Ω) (y : Ω → ℝ) :
    IsRCParticipating P id (fun ω => y ω - P.expect y) ∧
      ∀ A', IsRCParticipating P id (fun ω => y ω - A') →
        ((1 : ℕ) : ℝ) * A' + 0 ≤ ((1 : ℕ) : ℝ) * P.expect y + 0 := by
  have key : ∀ a, P.expect (fun ω => id (y ω - a)) = P.expect y - a := fun a => by
    simp only [id, rc_expect_sub, rc_expect_const]
  refine ⟨?_, fun A' hA' => ?_⟩
  · unfold IsRCParticipating
    rw [key]
    simp
  · unfold IsRCParticipating at hA'
    rw [key] at hA'
    simp only [id] at hA'
    simp only [Nat.cast_one, one_mul, add_zero]
    linarith

/-! ### Proposition 1 -/

/-- Competing retailers accept the tariff `(A, w)` iff `A ≤ 0`, for any strictly increasing `U`
(Tirole, §4.6.1.2, p. 191). -/
theorem rc_comp_participating_iff (P : RCDist Ω) {U : ℝ → ℝ} (hU : StrictMono U)
    (γ q : Ω → ℝ) (w A : ℝ) :
    IsRCParticipating P U (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (q ω)) ↔ A ≤ 0 := by
  unfold IsRCParticipating
  rw [(claim_4_6_1_d P U γ q w A).2.2, hU.le_iff_le]
  constructor <;> intro h <;> linarith

/-- **Proposition 1 (a)** (Tirole, p. 191). Under competition the manufacturer's achievable
profits do not depend on the retailers' risk aversion: they are the same for any two strictly
increasing utility functions. -/
theorem claim_4_6_1_g (P : RCDist Ω) {U₁ U₂ : ℝ → ℝ} (h₁ : StrictMono U₁) (h₂ : StrictMono U₂)
    (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ) (c : ℝ) :
    rcCompProfits P U₁ D d γ n c = rcCompProfits P U₂ D d γ n c := by
  ext x
  simp only [rcCompProfits, Set.mem_ofPred_eq, rc_comp_participating_iff P h₁,
    rc_comp_participating_iff P h₂]

/-- **Proposition 1 (a), the fee** (Tirole, p. 191: "the franchise fee is zero"). For a given
wholesale price `w`, the manufacturer's best competitive profit is obtained with `A = 0` and
equals `E[(w − c)D(w + γ, d)]`, for every strictly increasing `U`. -/
theorem claim_4_6_1_g_fee (P : RCDist Ω) {U : ℝ → ℝ} (hU : StrictMono U) (D : ℝ → ℝ → ℝ)
    (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w : ℝ) :
    IsGreatest {x | ∃ A, IsRCParticipating P U
        (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (D (w + γ ω) (d ω) / n)) ∧
        x = P.expect (fun ω => rcManufacturerProfit n c w A (D (w + γ ω) (d ω) / n))}
      (P.expect (fun ω => (w - c) * D (w + γ ω) (d ω))) := by
  have hval : ∀ A, P.expect (fun ω => rcManufacturerProfit n c w A (D (w + γ ω) (d ω) / n)) =
      n * A + P.expect (fun ω => (w - c) * D (w + γ ω) (d ω)) := fun A => by
    simp only [rc_manufacturerProfit_eq hn, rc_expect_add, rc_expect_const]
  refine ⟨⟨0, (rc_comp_participating_iff P hU γ _ w 0).2 le_rfl, by rw [hval]; ring⟩, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  rw [hval]
  have := (rc_comp_participating_iff P hU γ _ w A).1 hA
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- A more risk-averse retailer (`U₁ = h ∘ U₂`, `h` concave) accepts only random profits that a
less risk-averse one accepts (Tirole, p. 191, via the Arrow-Pratt theorem of fn 42). -/
theorem rc_participating_of_moreRiskAverse (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ}
    (hh : ConcaveOn ℝ s h) (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y))
    (hU₁ : StrictMono U₁) (hc₂ : Continuous U₂) (hm₂ : Monotone U₂) {y : Ω → ℝ}
    (hy : IsRCParticipating P U₁ y) : IsRCParticipating P U₂ y := by
  obtain ⟨z, hz⟩ := rc_exists_certaintyEquiv P hc₂ hm₂ y
  have hJ := rc_jensen P hh hs hcomp y
  rw [← hz, ← hcomp] at hJ
  have h0 : 0 ≤ z := hU₁.le_iff_le.mp (le_trans hy hJ)
  unfold IsRCParticipating
  rw [← hz]
  exact hm₂ h0

/-- **Proposition 1 (b)** (Tirole, p. 191). Under exclusive territories the manufacturer's
profit decreases with risk aversion: every profit achievable when retailers have utility `U₁`
is achievable when they have the less risk-averse `U₂` (`U₁ = h ∘ U₂`, `h` concave). -/
theorem claim_4_6_1_h (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁)
    (hc₂ : Continuous U₂) (hm₂ : Monotone U₂) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ) (c : ℝ) :
    rcTerritoryProfits P U₁ D d γ n c ⊆ rcTerritoryProfits P U₂ D d γ n c := by
  rintro x ⟨pw, A, p, hch, hpart, rfl⟩
  exact ⟨pw, A, p, hch,
    rc_participating_of_moreRiskAverse P hh hs hcomp hU₁ hc₂ hm₂ hpart, rfl⟩

/-- **Proposition 1** (Tirole, p. 190). The difference between the manufacturer's profits under
competition and under exclusive territories grows with the retailers' risk aversion: for
`U₁ = h ∘ U₂` (`h` concave, both strictly increasing, `U₂` continuous), the competitive profit
sets coincide, the exclusive-territory set shrinks, and the difference of the best profits is
larger for `U₁`. -/
theorem claim_4_6_1_prop1 (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁)
    (hU₂ : StrictMono U₂) (hc₂ : Continuous U₂) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ)
    (c : ℝ) :
    rcCompProfits P U₁ D d γ n c = rcCompProfits P U₂ D d γ n c ∧
      rcTerritoryProfits P U₁ D d γ n c ⊆ rcTerritoryProfits P U₂ D d γ n c ∧
      ∀ k₁ k₂ e₁ e₂, IsGreatest (rcCompProfits P U₁ D d γ n c) k₁ →
        IsGreatest (rcCompProfits P U₂ D d γ n c) k₂ →
        IsGreatest (rcTerritoryProfits P U₁ D d γ n c) e₁ →
        IsGreatest (rcTerritoryProfits P U₂ D d γ n c) e₂ → k₂ - e₂ ≤ k₁ - e₁ := by
  have hg := claim_4_6_1_g P hU₁ hU₂ D d γ n c
  have hsub := claim_4_6_1_h P hh hs hcomp hU₁ hc₂ hU₂.monotone D d γ n c
  refine ⟨hg, hsub, fun k₁ k₂ e₁ e₂ hk₁ hk₂ he₁ he₂ => ?_⟩
  rw [hg] at hk₁
  have hk : k₁ = k₂ := hk₁.unique hk₂
  have he : e₁ ≤ e₂ := he₂.2 (hsub he₁.1)
  linarith

/-- **Proposition 1** (Tirole, p. 190), descriptive alias of `claim_4_6_1_prop1`. -/
theorem rc_proposition_1 (P : RCDist Ω) {U₁ U₂ h : ℝ → ℝ} {s : Set ℝ} (hh : ConcaveOn ℝ s h)
    (hs : ∀ y, U₂ y ∈ s) (hcomp : ∀ y, U₁ y = h (U₂ y)) (hU₁ : StrictMono U₁)
    (hU₂ : StrictMono U₂) (hc₂ : Continuous U₂) (D : ℝ → ℝ → ℝ) (d γ : Ω → ℝ) (n : ℕ)
    (c : ℝ) :
    rcCompProfits P U₁ D d γ n c = rcCompProfits P U₂ D d γ n c ∧
      rcTerritoryProfits P U₁ D d γ n c ⊆ rcTerritoryProfits P U₂ D d γ n c ∧
      ∀ k₁ k₂ e₁ e₂, IsGreatest (rcCompProfits P U₁ D d γ n c) k₁ →
        IsGreatest (rcCompProfits P U₂ D d γ n c) k₂ →
        IsGreatest (rcTerritoryProfits P U₁ D d γ n c) e₁ →
        IsGreatest (rcTerritoryProfits P U₂ D d γ n c) e₂ → k₂ - e₂ ≤ k₁ - e₁ :=
  claim_4_6_1_prop1 P hh hs hcomp hU₁ hU₂ hc₂ D d γ n c

/-- Instance of the risk-aversion ordering used in Proposition 1: `U₁ = −e^{−2x}` is more
risk-averse than `U₂ = −e^{−x}`, and the risk-averse `U₁` is more risk-averse than risk
neutrality `U₂ = id` (both via `footnote_4_42_pratt`). -/
theorem claim_4_6_1_prop1_instance :
    (∃ h : ℝ → ℝ, ConcaveOn ℝ (Set.range (rcExpUtility 1)) h ∧
      ∀ y, rcExpUtility 2 y = h (rcExpUtility 1 y)) ∧
    (∃ h : ℝ → ℝ, ConcaveOn ℝ (Set.range id) h ∧ ∀ y, rcExpUtility 1 y = h (id y)) ∧
    StrictMono (rcExpUtility 2) ∧ StrictMono (rcExpUtility 1) ∧ Continuous (rcExpUtility 1) := by
  have e := fun ξ t => footnote_4_42_exp_index ξ t
  have hp : ∀ ξ : ℝ, 0 < ξ → ∀ t, 0 < ξ * Real.exp (-(ξ * t)) :=
    fun ξ hξ t => mul_pos hξ (Real.exp_pos _)
  refine ⟨footnote_4_42_pratt (fun t => (e 2 t).1) (fun t => (e 1 t).1) (fun t => (e 2 t).2.1)
      (fun t => (e 1 t).2.1) (hp 2 two_pos) (hp 1 one_pos)
      (fun t => by rw [(e 2 t).2.2 two_ne_zero, (e 1 t).2.2 one_ne_zero]; norm_num), ?_,
    strictMono_of_hasDerivAt_pos (fun t => (e 2 t).1) (hp 2 two_pos),
    strictMono_of_hasDerivAt_pos (fun t => (e 1 t).1) (hp 1 one_pos),
    continuous_iff_continuousAt.2 fun t => (e 1 t).1.continuousAt⟩
  refine footnote_4_42_pratt (fun t => (e 1 t).1) (U₂' := fun _ => 1) (U₂'' := fun _ => 0)
    (fun t => hasDerivAt_id t) (fun t => (e 1 t).2.1) (fun t => hasDerivAt_const t 1)
    (hp 1 one_pos) (fun _ => one_pos) (fun t => ?_)
  rw [(e 1 t).2.2 one_ne_zero]
  norm_num

/-- **Proposition 1 (c)** (Tirole, p. 191). Under risk neutrality (`U = id`) exclusive
territories with `p_w = c` and the fee `A = E Πᵐ/n` give the manufacturer the expected
vertically integrated profit `E Πᵐ = E[(pᵐ − c − γ)D(pᵐ, d)]`, the best achievable under exclusive
territories, and at least any profit achievable under competition. -/
theorem claim_4_6_1_i (P : RCDist Ω) {D : ℝ → ℝ → ℝ} {d γ pm : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hpm : ∀ ω, IsIntegratedPrice (c + γ ω) (fun p => D p (d ω)) (pm ω)) :
    IsGreatest (rcTerritoryProfits P id D d γ n c)
        (P.expect (fun ω => (pm ω - c - γ ω) * D (pm ω) (d ω))) ∧
      ∀ x ∈ rcCompProfits P id D d γ n c,
        x ≤ P.expect (fun ω => (pm ω - c - γ ω) * D (pm ω) (d ω)) := by
  set EP := P.expect (fun ω => (pm ω - c - γ ω) * D (pm ω) (d ω)) with hEP
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  -- the vertical structure's profit at any positive price is at most `Πᵐ`
  have hbound : ∀ ω p, 0 < p → (p - c - γ ω) * D p (d ω) ≤ (pm ω - c - γ ω) * D (pm ω) (d ω) := by
    intro ω p hp
    have h := (hpm ω).2 p hp
    simp only [Monopoly.priceProfit] at h
    linarith
  have hsplit : ∀ pw A (p : Ω → ℝ),
      P.expect (fun ω => rcManufacturerProfit n c pw A (D (p ω) (d ω) / n)) =
        P.expect (fun ω => (p ω - c - γ ω) * D (p ω) (d ω)) -
          n * P.expect (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (D (p ω) (d ω) / n)) := by
    intro pw A p
    rw [← rc_expect_const_mul, ← rc_expect_sub]
    unfold RCDist.expect
    exact Finset.sum_congr rfl fun ω _ => by
      dsimp only
      rw [rc_profit_split hn c pw (γ ω) A (p ω)]
  refine ⟨⟨⟨c, EP / n, pm, fun ω => (rc_territoryChoice_iff hn).2 (hpm ω), ?_, ?_⟩, ?_⟩, ?_⟩
  · unfold IsRCParticipating
    simp only [id, rcRetailerProfit, rc_expect_sub, rc_expect_const]
    have : P.expect (fun ω => (pm ω - c - γ ω) * (D (pm ω) (d ω) / n)) = EP / n := by
      rw [hEP]
      unfold RCDist.expect
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this, sub_self]
  · simp only [rc_manufacturerProfit_eq hn, sub_self, zero_mul, add_zero, rc_expect_const]
    field_simp
  · rintro x ⟨pw, A, p, hch, hpart, rfl⟩
    rw [hsplit]
    unfold IsRCParticipating at hpart
    simp only [id] at hpart
    have h1 : P.expect (fun ω => (p ω - c - γ ω) * D (p ω) (d ω)) ≤ EP :=
      rc_expect_le P fun ω => hbound ω (p ω) ((rc_territoryChoice_iff hn).1 (hch ω)).1
    have h2 : 0 ≤ (n : ℝ) * P.expect
        (fun ω => rcRetailerProfit pw (γ ω) A (p ω) (D (p ω) (d ω) / n)) :=
      mul_nonneg (Nat.cast_nonneg n) hpart
    linarith
  · rintro x ⟨w, A, hw, hpart, rfl⟩
    rw [hsplit]
    unfold IsRCParticipating at hpart
    simp only [id] at hpart
    have h1 : P.expect (fun ω => (w + γ ω - c - γ ω) * D (w + γ ω) (d ω)) ≤ EP :=
      rc_expect_le P fun ω => hbound ω (w + γ ω) (hw ω)
    have h2 : 0 ≤ (n : ℝ) * P.expect
        (fun ω => rcRetailerProfit w (γ ω) A (w + γ ω) (D (w + γ ω) (d ω) / n)) :=
      mul_nonneg (Nat.cast_nonneg n) hpart
    linarith

/-- The two-state distribution with probability `1/2` each. -/
noncomputable def rcCoin : RCDist (Fin 2) where
  prob _ := 1 / 2
  prob_nonneg _ := by norm_num
  prob_sum := by simp only [Fin.sum_univ_two]; norm_num

/-- **Proposition 1 (c), strict instance** (Tirole, p. 191: "more profits"). Linear demand
`D = d − p`, `d ∈ {1, 3}` equally likely, `c = γ = 0`, one retailer: exclusive territories give
`E Πᵐ = 5/4`, while every competitive profit is at most `1`. -/
theorem claim_4_6_1_i_strict :
    IsGreatest (rcTerritoryProfits rcCoin id (fun p d => d - p) ![1, 3] (fun _ => 0) 1 0)
        (5 / 4) ∧
      ∀ x ∈ rcCompProfits rcCoin id (fun p d => d - p) ![1, 3] (fun _ => 0) 1 0, x ≤ 1 := by
  have hpm : ∀ ω : Fin 2, IsIntegratedPrice (0 + 0) (fun p => (![1, 3] : Fin 2 → ℝ) ω - p)
      (((![1, 3] : Fin 2 → ℝ) ω) / 2) := by
    intro ω
    have h := claim_4_6_1_a (c := 0) (γ := 0) (d := (![1, 3] : Fin 2 → ℝ) ω)
      (by fin_cases ω <;> simp)
    simpa using h
  obtain ⟨hET, -⟩ := claim_4_6_1_i rcCoin (D := fun p d => d - p) (d := ![1, 3])
    (γ := fun _ => 0) (pm := fun ω => (![1, 3] : Fin 2 → ℝ) ω / 2) (n := 1) one_pos (c := 0) hpm
  have hval : rcCoin.expect (fun ω => ((![1, 3] : Fin 2 → ℝ) ω / 2 - 0 - 0) *
      ((![1, 3] : Fin 2 → ℝ) ω - (![1, 3] : Fin 2 → ℝ) ω / 2)) = 5 / 4 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hval] using hET
  · rintro x ⟨w, A, hw, hpart, rfl⟩
    rw [(rc_comp_participating_iff rcCoin strictMono_id _ _ w A)] at hpart
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two, rc_manufacturerProfit_eq one_pos]
    norm_num
    nlinarith [sq_nonneg (w - 1)]

/-! ### The sufficient conditions and Exercise 4.7 -/

/-- **Claim** (Tirole, §4.6.1.2, p. 190). The sufficient conditions of Proposition 1 hold for
linear demand `D(p, d) = d − p` with `pᵐ(c, d) = (d + c)/2`: `D` is nondecreasing in `d`
(`∂D/∂d = 1`), `pᵐ` is nondecreasing in `d` and responds by `1/2 ≤ 1` to the marginal cost. -/
theorem claim_4_6_1_prop1_linear :
    (∀ p, Monotone fun d : ℝ => d - p) ∧ (∀ k, Monotone fun d : ℝ => (d + k) / 2) ∧
      (∀ d k k' : ℝ, k ≤ k' → (d + k') / 2 - (d + k) / 2 ≤ k' - k) ∧
      (∀ d k : ℝ, HasDerivAt (fun d' => (d' + k) / 2) (1 / 2) d ∧
        HasDerivAt (fun k' => (d + k') / 2) (1 / 2) k) := by
  refine ⟨fun p a b hab => by simp only; linarith, fun k a b hab => by simp only; linarith,
    fun d k k' hk => by linarith, fun d k => ⟨?_, ?_⟩⟩
  · simpa using ((hasDerivAt_id d).add_const k).div_const 2
  · simpa using ((hasDerivAt_id k).const_add d).div_const 2

/-- The derivative form of the sufficient conditions gives the monotone form used in
Exercise 4.7 (Tirole, p. 190): `∂pᵐ/∂c ≤ 1` gives `pᵐ(c') − pᵐ(c) ≤ c' − c` for `c ≤ c'`, and
`∂f/∂d ≥ 0` gives `f` nondecreasing. -/
theorem rc_sufficient_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) :
    ((∀ x, f' x ≤ 1) → ∀ k k', k ≤ k' → f k' - f k ≤ k' - k) ∧
      ((∀ x, 0 ≤ f' x) → Monotone f) := by
  refine ⟨fun h1 k k' hk => ?_, fun h0 => monotone_of_hasDerivAt_nonneg hf h0⟩
  have hanti : Antitone fun x => f x - x :=
    antitone_of_hasDerivAt_nonpos (fun x => (hf x).sub (hasDerivAt_id x))
      fun x => by simp only [Pi.zero_apply]; linarith [h1 x]
  have := hanti hk
  simp only at this
  linarith

/-- **Answer to Exercise 4.7, the demand bound** (Tirole, p. 201). With `D` nonincreasing in `p`
and nondecreasing in `d`, `pᵐ` nondecreasing in `d` and responding less than fully to cost,
`D(pᵐ(p_w + γ, d), d) ≤ D(pᵐ(p_w + γ̄, d̲) − γ̄ + γ, d)` for `d̲ ≤ d`, `γ ≤ γ̄`. -/
theorem exercise_4_7_demand_bound {D : ℝ → ℝ → ℝ} {pm : ℝ → ℝ → ℝ}
    (hDp : ∀ d, Antitone fun p => D p d) (hpmd : ∀ k, Monotone (pm k))
    (hpmc : ∀ d k k', k ≤ k' → pm k' d - pm k d ≤ k' - k) {pw γ γbar d dlow : ℝ}
    (hd : dlow ≤ d) (hγ : γ ≤ γbar) :
    D (pm (pw + γ) d) d ≤ D (pm (pw + γbar) dlow - γbar + γ) d := by
  apply hDp d
  have h1 := hpmc dlow (pw + γ) (pw + γbar) (by linarith)
  have h2 := hpmd (pw + γ) hd
  linarith

/-- **Answer to Exercise 4.7, the fee** (Tirole, p. 201). Under infinite risk aversion the
retailers accept the exclusive-territory tariff `(A, p_w)` iff the fee is at most the profit in
the worst state `(d̲, γ̄)`, `(pᵐ(p_w + γ̄, d̲) − p_w − γ̄)D(pᵐ(p_w + γ̄, d̲), d̲)/n`. -/
theorem exercise_4_7_fee (P : RCDist Ω) {D : ℝ → ℝ → ℝ} {pm : ℝ → ℝ → ℝ} {d γ : Ω → ℝ}
    {n : ℕ} (hn : 0 < n) {pw A : ℝ} {ω₀ : Ω} (hDd : ∀ p, Monotone (D p))
    (hD0 : ∀ p d, 0 ≤ D p d)
    (hpm : ∀ ω, IsIntegratedPrice (pw + γ ω) (fun p => D p (d ω)) (pm (pw + γ ω) (d ω)))
    (hω₀ : 0 < P.prob ω₀) (hworst : ∀ ω, d ω₀ ≤ d ω ∧ γ ω ≤ γ ω₀)
    (hpos : 0 < D (pm (pw + γ ω₀) (d ω₀)) (d ω₀)) :
    IsRCParticipatingMin P (fun ω => rcRetailerProfit pw (γ ω) A (pm (pw + γ ω) (d ω))
        (D (pm (pw + γ ω) (d ω)) (d ω) / n)) ↔
      A ≤ (pm (pw + γ ω₀) (d ω₀) - pw - γ ω₀) * D (pm (pw + γ ω₀) (d ω₀)) (d ω₀) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set P0 := pm (pw + γ ω₀) (d ω₀)
  -- the worst-state price covers the marginal cost
  have hk : pw + γ ω₀ ≤ P0 := by
    have h := (hpm ω₀).2 (max (pw + γ ω₀) 0 + 1) (by positivity)
    simp only [Monopoly.priceProfit] at h
    have h3 := hD0 (max (pw + γ ω₀) 0 + 1) (d ω₀)
    have h4 : 0 ≤ (max (pw + γ ω₀) 0 + 1 - (pw + γ ω₀)) := by
      have := le_max_left (pw + γ ω₀) 0
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg h4 h3]
  -- the gross profit in every state is at least the worst-state one
  have hge : ∀ ω, (P0 - pw - γ ω₀) * D P0 (d ω₀) ≤
      (pm (pw + γ ω) (d ω) - pw - γ ω) * D (pm (pw + γ ω) (d ω)) (d ω) := by
    intro ω
    have h := (hpm ω).2 P0 (hpm ω₀).1
    simp only [Monopoly.priceProfit] at h
    have h1 : P0 - pw - γ ω₀ ≤ P0 - pw - γ ω := by linarith [(hworst ω).2]
    have h2 : D P0 (d ω₀) ≤ D P0 (d ω) := hDd P0 (hworst ω).1
    have h3 : (P0 - pw - γ ω₀) * D P0 (d ω₀) ≤ (P0 - pw - γ ω) * D P0 (d ω) :=
      mul_le_mul h1 h2 (hD0 _ _) (by linarith [(hworst ω).2])
    linarith
  unfold IsRCParticipatingMin rcRetailerProfit
  constructor
  · intro h
    have := h ω₀ hω₀
    rw [mul_div_assoc]
    linarith
  · intro h ω _
    dsimp only
    have h5 := div_le_div_of_nonneg_right (hge ω) hn'.le
    simp only [mul_div_assoc] at h5 h
    linarith

/-- **Exercise 4.7** (Tirole, p. 191; Answer p. 201). Under the sufficient conditions of
Proposition 1 (`D` nonincreasing in `p`, nondecreasing in `d`; `pᵐ` nondecreasing in `d`,
responding less than fully to cost) and infinite risk aversion, every exclusive-territory
arrangement `(A, p_w)` with `p_w ≥ c` yields the manufacturer at most the profit of the
competitive arrangement with no franchise fee and wholesale price
`pᵐ(p_w + γ̄, d̲) − γ̄` (the exclusive-territory retail price in the worst state minus the
highest retail cost), which the retailers accept. -/
theorem exercise_4_7 (P : RCDist Ω) {D : ℝ → ℝ → ℝ} {pm : ℝ → ℝ → ℝ} {d γ : Ω → ℝ}
    {n : ℕ} (hn : 0 < n) {c pw A : ℝ} {ω₀ : Ω} (hDp : ∀ d, Antitone fun p => D p d)
    (hDd : ∀ p, Monotone (D p)) (hD0 : ∀ p d, 0 ≤ D p d) (hpmd : ∀ k, Monotone (pm k))
    (hpmc : ∀ d k k', k ≤ k' → pm k' d - pm k d ≤ k' - k)
    (hpm : ∀ ω, IsIntegratedPrice (pw + γ ω) (fun p => D p (d ω)) (pm (pw + γ ω) (d ω)))
    (hcw : c ≤ pw) (hω₀ : 0 < P.prob ω₀) (hworst : ∀ ω, d ω₀ ≤ d ω ∧ γ ω ≤ γ ω₀)
    (hpos : 0 < D (pm (pw + γ ω₀) (d ω₀)) (d ω₀))
    (hA : IsRCParticipatingMin P (fun ω => rcRetailerProfit pw (γ ω) A (pm (pw + γ ω) (d ω))
        (D (pm (pw + γ ω) (d ω)) (d ω) / n))) :
    IsRCParticipatingMin P (fun ω => rcRetailerProfit (pm (pw + γ ω₀) (d ω₀) - γ ω₀) (γ ω) 0
        (pm (pw + γ ω₀) (d ω₀) - γ ω₀ + γ ω)
        (D (pm (pw + γ ω₀) (d ω₀) - γ ω₀ + γ ω) (d ω) / n)) ∧
      P.expect (fun ω => rcManufacturerProfit n c pw A (D (pm (pw + γ ω) (d ω)) (d ω) / n)) ≤
        P.expect (fun ω => rcManufacturerProfit n c (pm (pw + γ ω₀) (d ω₀) - γ ω₀) 0
          (D (pm (pw + γ ω₀) (d ω₀) - γ ω₀ + γ ω) (d ω) / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set P0 := pm (pw + γ ω₀) (d ω₀) with hP0
  have hfee := (exercise_4_7_fee P hn hDd hD0 hpm hω₀ hworst hpos).1 hA
  have hk : pw + γ ω₀ ≤ P0 := by
    have h := (hpm ω₀).2 (max (pw + γ ω₀) 0 + 1) (by positivity)
    simp only [Monopoly.priceProfit] at h
    have h3 := hD0 (max (pw + γ ω₀) 0 + 1) (d ω₀)
    have h4 : 0 ≤ (max (pw + γ ω₀) 0 + 1 - (pw + γ ω₀)) := by
      have := le_max_left (pw + γ ω₀) 0
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg h4 h3]
  refine ⟨fun ω _ => ?_, ?_⟩
  · dsimp only
    rw [rc_comp_retailerProfit]
    simp
  apply rc_expect_le P
  intro ω
  rw [rc_manufacturerProfit_eq hn, rc_manufacturerProfit_eq hn]
  have hb := exercise_4_7_demand_bound (pw := pw) hDp hpmd hpmc (hworst ω).1 (hworst ω).2
  -- the worst-state demand is below every competitive demand
  have hlow : D P0 (d ω₀) ≤ D (P0 - γ ω₀ + γ ω) (d ω) :=
    (hDd P0 (hworst ω).1).trans (hDp (d ω) (by linarith [(hworst ω).2]))
  have hnA : (n : ℝ) * A ≤ (P0 - pw - γ ω₀) * D P0 (d ω₀) := by
    rw [le_div_iff₀ hn'] at hfee
    linarith
  have h1 : (P0 - pw - γ ω₀) * D P0 (d ω₀) ≤ (P0 - pw - γ ω₀) * D (P0 - γ ω₀ + γ ω) (d ω) :=
    mul_le_mul_of_nonneg_left hlow (by linarith)
  have h2 : (pw - c) * D (pm (pw + γ ω) (d ω)) (d ω) ≤ (pw - c) * D (P0 - γ ω₀ + γ ω) (d ω) :=
    mul_le_mul_of_nonneg_left hb (by linarith)
  nlinarith

/-- The demand `max(d − p, 0)` has integrated price `(d + k)/2` at marginal cost `k` when
`k < d` and `d + k > 0`. -/
theorem rc_maxLinear_integrated {k d : ℝ} (hkd : k < d) (hpos : 0 < d + k) :
    IsIntegratedPrice k (fun p => max (d - p) 0) ((d + k) / 2) := by
  refine ⟨by linarith, fun p _ => ?_⟩
  simp only [Monopoly.priceProfit]
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ d - (d + k) / 2)]
  rcases le_total 0 (d - p) with h | h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (p - (d + k) / 2)]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (d - k)]

/-- **Exercise 4.7, instance of its hypotheses** (Tirole, p. 191). Demand `max(d − p, 0)`,
`pᵐ(k, d) = (d + k)/2`, two equally likely states `(d, γ) = (2, 1/2)` (the worst, state `0`) and
`(4, 0)`, `c = p_w = 0`, two retailers and fee `A = 0`: every hypothesis of `exercise_4_7`
holds. -/
theorem exercise_4_7_instance :
    (∀ d, Antitone fun p : ℝ => max (d - p) 0) ∧ (∀ p : ℝ, Monotone fun d : ℝ => max (d - p) 0) ∧
      (∀ p d : ℝ, 0 ≤ max (d - p) 0) ∧ (∀ k : ℝ, Monotone fun d : ℝ => (d + k) / 2) ∧
      (∀ d k k' : ℝ, k ≤ k' → (d + k') / 2 - (d + k) / 2 ≤ k' - k) ∧
      (∀ ω : Fin 2, IsIntegratedPrice (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)
        (fun p => max ((![2, 4] : Fin 2 → ℝ) ω - p) 0)
        (((![2, 4] : Fin 2 → ℝ) ω + (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)) / 2)) ∧
      (0 : ℝ) ≤ 0 ∧ 0 < rcCoin.prob 0 ∧
      (∀ ω : Fin 2, (![2, 4] : Fin 2 → ℝ) 0 ≤ (![2, 4] : Fin 2 → ℝ) ω ∧
        (![1 / 2, 0] : Fin 2 → ℝ) ω ≤ (![1 / 2, 0] : Fin 2 → ℝ) 0) ∧
      0 < max ((![2, 4] : Fin 2 → ℝ) 0 -
        ((![2, 4] : Fin 2 → ℝ) 0 + (0 + (![1 / 2, 0] : Fin 2 → ℝ) 0)) / 2) 0 ∧
      IsRCParticipatingMin rcCoin (fun ω => rcRetailerProfit 0 ((![1 / 2, 0] : Fin 2 → ℝ) ω) 0
        (((![2, 4] : Fin 2 → ℝ) ω + (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)) / 2)
        (max ((![2, 4] : Fin 2 → ℝ) ω -
          ((![2, 4] : Fin 2 → ℝ) ω + (0 + (![1 / 2, 0] : Fin 2 → ℝ) ω)) / 2) 0 / (2 : ℕ))) := by
  refine ⟨fun d a b hab => max_le_max (by linarith) le_rfl,
    fun p a b hab => max_le_max (by linarith) le_rfl, fun p d => le_max_right _ _,
    fun k a b hab => by simp only; linarith, fun d k k' hk => by linarith, fun ω => ?_, le_rfl,
    by norm_num [rcCoin], fun ω => by fin_cases ω <;> norm_num, by norm_num, fun ω _ => ?_⟩
  · fin_cases ω
    · exact rc_maxLinear_integrated (by norm_num) (by norm_num)
    · exact rc_maxLinear_integrated (by norm_num) (by norm_num)
  · simp only [rcRetailerProfit]
    fin_cases ω <;> norm_num

end TIO.VerticalControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Welfare analysis of retail competition and exclusive territories

Tirole, §4.6.1.3 "Welfare Analysis", pp. 191-193 (to the start of §4.6.2), with footnotes 43-48.

**Model.** The finite-state model of `RetailCompetition` (`RCDist`, `rcRetailerProfit`,
`rcManufacturerProfit`, the participation constraint (4.6) `IsRCParticipating` and its infinite
risk aversion form `IsRCParticipatingMin`) with linear demand `D(p, d) = d − p`. Consumer net
surplus is `S(p, d) = (d − p)²/2` (`rwSurplus`), aggregate welfare is expected surplus plus the
manufacturer's expected profit (`rwAggWelfare`). Under competition the retail price is
`p_w + γ` (`rwCompPrices`); under exclusive territories each retailer charges
`(d + p_w + γ)/2` (`rwTerrPrices`, fn 47). The manufacturer chooses the two-part tariff
optimally subject to an acceptance criterion `acc` on the retailers' random profit:
`IsRWCompOptimal`, `IsRWTerrOptimal` (exclusive territories with positive sales in every state),
`IsRWRPMOptimal` (resale price maintenance, fn 48).

**Results.**
* `claim_4_6_1_surplus`: `∫_p^d (d − u) du = (d − p)²/2`, Ch 3's `consSurplus`;
  `claim_4_6_1_surplus_misprint`: the printed `∫_p^∞ (d − u) du` is not integrable (Lean's
  `consumerSurplusAt` gives `0`); `claim_4_6_1_surplus_truncated`: with demand `max(d − u, 0)`
  the printed integral is `(d − p)²/2`.
* `claim_4_6_1_j`: `E S = [(dᵉ − pᵉ)² + var(d − p)]/2`; `claim_4_6_1_j_mono`.
* `claim_4_6_1_variance`: consumption variance `var(d − γ)` under competition, a quarter of it
  under exclusive territories.
* `claim_4_6_1_welfare`: aggregate welfare is expected total surplus less the retailers'
  expected profit (zero for risk-neutral retailers at their reservation utility).
* `footnote_4_46`: under competition the fee is zero and `p_w`, `p_w + γᵉ` depend only on the
  means; `footnote_4_47`, `footnote_4_47_choice`: the exclusive-territory price and its slopes.
* `claim_4_6_1_k_wholesale`: under exclusive territories the optimal `p_w ≥ c` for every concave
  `U` (and under infinite risk aversion); `claim_4_6_1_k`: the average exclusive-territory price
  exceeds the competitive one by `(p_w − c)/2 ≥ 0`; `claim_4_6_1_k_riskNeutral` (`p_w = c`),
  `claim_4_6_1_k_strict_min` (infinite risk aversion and uncertainty: `p_w > c`).
* Proposition 2 (`claim_4_6_1_prop2`, alias `rw_proposition_2`; `claim_4_6_1_prop2_min`): for
  every concave strictly increasing `U` (and for infinite risk aversion), expected consumer
  surplus and aggregate welfare are weakly higher under competition, strictly when
  `var(d − γ) > 0`; `rw_prop2_core` is the version for an abstract acceptance criterion.
  `claim_4_6_1_prop2_planner`: an instance where the manufacturer prefers exclusive territories
  but welfare is higher under competition. Instances of the hypothesis bundles:
  `claim_4_6_1_prop2_instance`, `claim_4_6_1_k_strict_min_instance`,
  `rw_terr_optimal_riskNeutral`, `rw_comp_optimal_of`, `rw_rpm_optimal_riskNeutral`.
* Footnote 48 (RPM), risk-neutral retailers: `footnote_4_48_welfare` (welfare higher under
  competition by `var γ/2`), `footnote_4_48_surplus` (surplus higher iff
  `var(d − γ) ≥ var d`), `footnote_4_48_counterexample` (correlated `d`, `γ`: surplus higher
  under RPM).
* `claim_4_6_1_l`: Whinston's analogy: with risk-neutral retailers and demand shocks only,
  exclusive territories are Ch 3's third-degree discrimination and competition its uniform
  price, so Proposition 2 is `claim_3_2_2_1_d` (Robinson-Schmalensee).

**Departures.** Finite state space; demand `d − p` without truncation (the formulas are the true
demand where quantities are nonnegative); exclusive territories require positive sales
`p_w < d − γ` in every state and integrated sales `c < d − γ`. Proposition 2 is proved for the
optimal arrangements (Tirole cites the proof). Strict `p_w > c` is proved for smooth `U`
(differentiable, `U'` strictly decreasing and positive) with `var(d − γ) > 0`
(`claim_4_6_1_k_strict_improve`, `claim_4_6_1_k_strict`, CARA instance
`claim_4_6_1_k_strict_instance`). Footnote 48's consumer-surplus claim is false in general; its
welfare claim is proved for risk-neutral retailers, for risk-averse retailers whenever the RPM
price is not in `(p* − (E(d − γ) − c), p*)` (`footnote_4_48_welfare_gap`,
`footnote_4_48_welfare_concave`) and with demand uncertainty only
(`footnote_4_48_welfare_demandOnly`); the general risk-averse case is OPEN.
-/

namespace TIO.VerticalControl

variable {Ω : Type*} [Fintype Ω]

/-! ### Linear demand and consumer surplus -/

/-- Net consumer surplus `S(p, d) = (d − p)²/2` for linear demand `q = D(p, d) = d − p`
(Tirole, §4.6.1.3, p. 191). -/
noncomputable def rwSurplus (p d : ℝ) : ℝ := (d - p) ^ 2 / 2

/-- **Claim** (Tirole, §4.6.1.3, p. 191). For `D(p, d) = d − p` the net surplus
`∫_p^d (d − u) du` is `(d − p)²/2`; this is Ch 3's `consSurplus` with choke price `d`. -/
theorem claim_4_6_1_surplus (p d : ℝ) :
    ∫ u in p..d, (d - u) = rwSurplus p d ∧
      PriceDiscrimination.consSurplus (fun u => d - u) d p = rwSurplus p d := by
  have h := PriceDiscrimination.consSurplus_linear_sub d 1 d p d
  have h0 : PriceDiscrimination.consSurplus (fun x => d - 1 * x) d d = 0 :=
    intervalIntegral.integral_same
  simp only [one_mul] at h h0
  have e : PriceDiscrimination.consSurplus (fun u => d - u) d p = rwSurplus p d := by
    rw [rwSurplus]
    linarith [h, h0]
  exact ⟨e, e⟩

/-- **Misprint** (Tirole, §4.6.1.3, p. 191). The printed `∫_p^∞ (d − u) du` diverges: the
integrand is not integrable on `(p, ∞)`, and Lean's `consumerSurplusAt` (`∫_{(p,∞)}`) of the
untruncated demand is `0`, not `(d − p)²/2`. -/
theorem claim_4_6_1_surplus_misprint (p d : ℝ) :
    ¬ MeasureTheory.IntegrableOn (fun u => d - u) (Set.Ioi p) ∧
      consumerSurplusAt (fun u => d - u) p = 0 := by
  have hn : ¬ MeasureTheory.IntegrableOn (fun u => d - u) (Set.Ioi p) := by
    intro h
    set q := max p d + 1
    have hq : Set.Ioi q ⊆ Set.Ioi p := Set.Ioi_subset_Ioi (by
      have := le_max_left p d
      linarith)
    have h1 : MeasureTheory.IntegrableOn (fun u => d - u) (Set.Ioi q) := h.mono_set hq
    have h2 : MeasureTheory.IntegrableOn (fun _ => (1 : ℝ)) (Set.Ioi q) := by
      refine MeasureTheory.Integrable.mono' h1.norm
        MeasureTheory.aestronglyMeasurable_const ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have hu' : q < u := hu
      have := le_max_right p d
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_sub_comm,
        abs_of_pos (by linarith)]
      linarith
    rw [MeasureTheory.integrableOn_const_iff] at h2
    rcases h2 with h2 | h2
    · simp at h2
    · rw [Real.volume_Ioi] at h2
      exact lt_irrefl _ h2
  exact ⟨hn, MeasureTheory.integral_undef hn⟩

/-- **Misprint, corrected reading** (Tirole, §4.6.1.3, p. 191). With the demand truncated at
zero, `max(d − u, 0)`, the printed `∫_p^∞` is `(d − p)²/2` for `p ≤ d`. -/
theorem claim_4_6_1_surplus_truncated {p d : ℝ} (hpd : p ≤ d) :
    consumerSurplusAt (fun u => max (d - u) 0) p = rwSurplus p d := by
  have hcont : Continuous (fun u : ℝ => max (d - u) 0) := by fun_prop
  have hsplit : Set.Ioi p = Set.Ioc p d ∪ Set.Ioi d := (Set.Ioc_union_Ioi_eq_Ioi hpd).symm
  have hdis : Disjoint (Set.Ioc p d) (Set.Ioi d) := Set.Ioc_disjoint_Ioi le_rfl
  have hint1 : MeasureTheory.IntegrableOn (fun u : ℝ => max (d - u) 0) (Set.Ioc p d) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn (fun u : ℝ => max (d - u) 0) (Set.Ioi d) := by
    have h0 : Set.EqOn (fun u : ℝ => max (d - u) 0) (fun _ => (0 : ℝ)) (Set.Ioi d) :=
      fun u hu => max_eq_right (by have : d < u := hu; linarith)
    exact (MeasureTheory.integrableOn_congr_fun h0 measurableSet_Ioi).2
      (MeasureTheory.integrableOn_zero)
  have hz : ∫ u in Set.Ioi d, max (d - u) 0 = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun u hu =>
      max_eq_right (by have : d < u := hu; linarith))
  have hc : ∫ u in Set.Ioc p d, max (d - u) 0 = ∫ u in Set.Ioc p d, (d - u) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      (fun u hu => max_eq_left (by linarith [hu.2]))
  unfold consumerSurplusAt
  rw [hsplit, MeasureTheory.setIntegral_union hdis measurableSet_Ioi hint1 hint2, hz, add_zero,
    hc, ← intervalIntegral.integral_of_le hpd]
  exact (claim_4_6_1_surplus p d).1

/-! ### Expected surplus: Tirole's formula for `E S` -/

/-- The variance `var f = E (f − E f)²` (Tirole, §4.6.1.3, p. 192). -/
def rwVar (P : RCDist Ω) (f : Ω → ℝ) : ℝ := P.expect (fun ω => (f ω - P.expect f) ^ 2)

/-- The variance is nonnegative. -/
theorem rw_var_nonneg (P : RCDist Ω) (f : Ω → ℝ) : 0 ≤ rwVar P f := by
  have h := rc_expect_le P (f := fun _ => (0 : ℝ)) (g := fun ω => (f ω - P.expect f) ^ 2)
    (fun ω => sq_nonneg _)
  rwa [rc_expect_const] at h

/-- `E[α(f − k)²] = α[(E f − k)² + var f]`. -/
theorem rw_expect_mul_sq_sub (P : RCDist Ω) (f : Ω → ℝ) (k α : ℝ) :
    P.expect (fun ω => α * (f ω - k) ^ 2) = α * ((P.expect f - k) ^ 2 + rwVar P f) := by
  simp only [rwVar, RCDist.expect]
  set m := ∑ ω, P.prob ω * f ω with hm
  have e : ∀ ω, P.prob ω * (α * (f ω - k) ^ 2) = α * (P.prob ω * (f ω - m) ^ 2) +
      (2 * α * (m - k)) * (P.prob ω * f ω) + (α * (m - k) ^ 2 - 2 * α * (m - k) * m) *
        P.prob ω := fun ω => by ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, P.prob_sum, ← hm]
  ring

/-- `E[a + b(f − k)] = a + b(E f − k)`. -/
theorem rw_expect_affine (P : RCDist Ω) (f : Ω → ℝ) (a b k : ℝ) :
    P.expect (fun ω => a + b * (f ω - k)) = a + b * (P.expect f - k) := by
  simp only [RCDist.expect]
  have e : ∀ ω, P.prob ω * (a + b * (f ω - k)) = (a - b * k) * P.prob ω +
      b * (P.prob ω * f ω) := fun ω => by ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, P.prob_sum]
  ring

/-- **Claim** (Tirole, §4.6.1.3, p. 192). For linear demand the expected net consumer surplus
over `d` and `γ` is `E S = E[(d − p)²/2] = [(dᵉ − pᵉ)² + var(d − p)]/2`. -/
theorem claim_4_6_1_j (P : RCDist Ω) (d p : Ω → ℝ) :
    P.expect (fun ω => rwSurplus (p ω) (d ω)) =
      ((P.expect d - P.expect p) ^ 2 + rwVar P (fun ω => d ω - p ω)) / 2 := by
  have h := rw_expect_mul_sq_sub P (fun ω => d ω - p ω) 0 (1 / 2)
  have e : (fun ω => rwSurplus (p ω) (d ω)) = fun ω => 1 / 2 * (d ω - p ω - 0) ^ 2 := by
    funext ω
    simp only [rwSurplus]
    ring
  rw [e, h, rc_expect_sub]
  ring

/-- **Claim** (Tirole, §4.6.1.3, p. 192). The expected net surplus decreases with the average
retail price (when it is below the average `dᵉ`) and increases with the variance of
consumption. -/
theorem claim_4_6_1_j_mono (P : RCDist Ω) (d p₁ p₂ : Ω → ℝ)
    (hp : P.expect p₁ ≤ P.expect p₂) (hpd : P.expect p₂ ≤ P.expect d)
    (hv : rwVar P (fun ω => d ω - p₂ ω) ≤ rwVar P (fun ω => d ω - p₁ ω)) :
    P.expect (fun ω => rwSurplus (p₂ ω) (d ω)) ≤ P.expect (fun ω => rwSurplus (p₁ ω) (d ω)) := by
  rw [claim_4_6_1_j, claim_4_6_1_j]
  have : (P.expect d - P.expect p₂) ^ 2 ≤ (P.expect d - P.expect p₁) ^ 2 := by nlinarith
  linarith

/-! ### Aggregate welfare -/

/-- Expected net consumer surplus at the retail prices `p` (Tirole, §4.6.1.3, p. 192). -/
noncomputable def rwExpSurplus (P : RCDist Ω) (d p : Ω → ℝ) : ℝ :=
  P.expect (fun ω => rwSurplus (p ω) (d ω))

/-- Aggregate welfare: expected net consumer surplus plus the manufacturer's (expected) profit
`profitM`; the retailers are at their reservation utility (Tirole, §4.6.1.3, p. 192). -/
noncomputable def rwAggWelfare (P : RCDist Ω) (d p : Ω → ℝ) (profitM : ℝ) : ℝ :=
  rwExpSurplus P d p + profitM

/-- The manufacturer's expected profit `E[n(A + p_w q) − c nq]` when each of the `n` retailers
sells `q = (d − p)/n` at the retail price `p` (Tirole, §4.6.1.2-§4.6.1.3, pp. 190-192). -/
noncomputable def rwManufProfit (P : RCDist Ω) (d p : Ω → ℝ) (n : ℕ) (c w A : ℝ) : ℝ :=
  P.expect (fun ω => rcManufacturerProfit n c w A ((d ω - p ω) / n))

omit [Fintype Ω] in
/-- A retailer's random profit `(p − p_w − γ)(d − p)/n − A` (Tirole, fn 47, p. 192). -/
noncomputable def rwRetailProfit (d γ p : Ω → ℝ) (n : ℕ) (w A : ℝ) : Ω → ℝ :=
  fun ω => rcRetailerProfit w (γ ω) A (p ω) ((d ω - p ω) / n)

/-- **Claim** (Tirole, §4.6.1.3, p. 192). Aggregate welfare equals expected total surplus
`E[S + (p − c − γ)(d − p)]` minus the retailers' total expected profit; when the retailers are
held to their reservation level in expectation (risk neutrality) the two coincide. -/
theorem claim_4_6_1_welfare (P : RCDist Ω) (d γ p : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwAggWelfare P d p (rwManufProfit P d p n c w A) =
      P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ ω) * (d ω - p ω)) -
        n * P.expect (rwRetailProfit d γ p n w A) ∧
    (P.expect (rwRetailProfit d γ p n w A) = 0 →
      rwAggWelfare P d p (rwManufProfit P d p n c w A) =
        P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ ω) * (d ω - p ω))) := by
  have h : rwAggWelfare P d p (rwManufProfit P d p n c w A) =
      P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ ω) * (d ω - p ω)) -
        n * P.expect (rwRetailProfit d γ p n w A) := by
    have e : (fun ω => rcManufacturerProfit n c w A ((d ω - p ω) / n)) = fun ω =>
        (p ω - c - γ ω) * (d ω - p ω) - n * rwRetailProfit d γ p n w A ω := by
      funext ω
      exact rc_profit_split hn c w (γ ω) A (p ω) (d ω - p ω)
    rw [rwAggWelfare, rwExpSurplus, rwManufProfit, e, rc_expect_sub, rc_expect_const_mul,
      rc_expect_add]
    ring
  exact ⟨h, fun h0 => by rw [h, h0, mul_zero, sub_zero]⟩

/-! ### The two arrangements with linear demand -/

omit [Fintype Ω] in
/-- The competitive retail prices `p = p_w + γ` (Tirole, §4.6.1.3, p. 192). -/
def rwCompPrices (γ : Ω → ℝ) (w : ℝ) : Ω → ℝ := fun ω => w + γ ω

/-- The exclusive-territory retail price `p = (d + p_w + γ)/2` (Tirole, fn 47, p. 192). -/
noncomputable def rwTerrPrice (w d γ : ℝ) : ℝ := (d + w + γ) / 2

omit [Fintype Ω] in
/-- The exclusive-territory retail prices, state by state (Tirole, fn 47, p. 192). -/
noncomputable def rwTerrPrices (d γ : Ω → ℝ) (w : ℝ) : Ω → ℝ :=
  fun ω => rwTerrPrice w (d ω) (γ ω)

/-- The manufacturer's optimal competitive tariff `(p_w, A)` for the acceptance criterion `acc`
on the retailers' random profit (Tirole, §4.6.1.3, p. 192 and fn 46): accepted, and at least as
profitable as every accepted competitive tariff. -/
def IsRWCompOptimal (acc : (Ω → ℝ) → Prop) (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ) (c w A : ℝ) :
    Prop :=
  acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ∧
    ∀ w' A', acc (rwRetailProfit d γ (rwCompPrices γ w') n w' A') →
      rwManufProfit P d (rwCompPrices γ w') n c w' A' ≤ rwManufProfit P d (rwCompPrices γ w) n c w A

/-- The manufacturer's optimal exclusive-territory tariff `(p_w, A)` (Tirole, §4.6.1.3,
p. 192): positive sales `p_w < d − γ` in every state, accepted, and at least as profitable as
every such accepted tariff. -/
def IsRWTerrOptimal (acc : (Ω → ℝ) → Prop) (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ) (c w A : ℝ) :
    Prop :=
  (∀ ω, w < d ω - γ ω) ∧ acc (rwRetailProfit d γ (rwTerrPrices d γ w) n w A) ∧
    ∀ w' A', (∀ ω, w' < d ω - γ ω) → acc (rwRetailProfit d γ (rwTerrPrices d γ w') n w' A') →
      rwManufProfit P d (rwTerrPrices d γ w') n c w' A' ≤
        rwManufProfit P d (rwTerrPrices d γ w) n c w A

omit [Fintype Ω] in
/-- A competing retailer's profit is the constant `−A`. -/
theorem rw_retail_comp (d γ : Ω → ℝ) (n : ℕ) (w A : ℝ) :
    rwRetailProfit d γ (rwCompPrices γ w) n w A = fun _ => -A := by
  funext ω
  exact rc_comp_retailerProfit w (γ ω) A _

omit [Fintype Ω] in
/-- An exclusive-territory retailer's profit is `(d − γ − p_w)²/(4n) − A`. -/
theorem rw_retail_terr (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (w A : ℝ) :
    rwRetailProfit d γ (rwTerrPrices d γ w) n w A =
      fun ω => 1 / (4 * n) * (d ω - γ ω - w) ^ 2 - A := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  funext ω
  simp only [rwRetailProfit, rwTerrPrices, rwTerrPrice, rcRetailerProfit]
  field_simp
  ring

/-- The competitive manufacturer's profit: `nA + (p_w − c)(E(d − γ) − p_w)`. -/
theorem rw_manuf_comp (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwManufProfit P d (rwCompPrices γ w) n c w A =
      n * A + (w - c) * (P.expect (fun ω => d ω - γ ω) - w) := by
  have e : (fun ω => rcManufacturerProfit n c w A ((d ω - rwCompPrices γ w ω) / n)) =
      fun ω => n * A + (w - c) * ((d ω - γ ω) - w) := by
    funext ω
    rw [rc_manufacturerProfit_eq hn]
    simp only [rwCompPrices]
    ring
  rw [rwManufProfit, e, rw_expect_affine]

/-- The exclusive-territory manufacturer's profit: `nA + (p_w − c)(E(d − γ) − p_w)/2`. -/
theorem rw_manuf_terr (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwManufProfit P d (rwTerrPrices d γ w) n c w A =
      n * A + (w - c) / 2 * (P.expect (fun ω => d ω - γ ω) - w) := by
  have e : (fun ω => rcManufacturerProfit n c w A ((d ω - rwTerrPrices d γ w ω) / n)) =
      fun ω => n * A + (w - c) / 2 * ((d ω - γ ω) - w) := by
    funext ω
    rw [rc_manufacturerProfit_eq hn]
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  rw [rwManufProfit, e, rw_expect_affine]

/-- Expected surplus under competition: `[(E(d − γ) − p_w)² + var(d − γ)]/2`. -/
theorem rw_surplus_comp (P : RCDist Ω) (d γ : Ω → ℝ) (w : ℝ) :
    rwExpSurplus P d (rwCompPrices γ w) =
      1 / 2 * ((P.expect (fun ω => d ω - γ ω) - w) ^ 2 + rwVar P (fun ω => d ω - γ ω)) := by
  have e : (fun ω => rwSurplus (rwCompPrices γ w ω) (d ω)) =
      fun ω => 1 / 2 * ((d ω - γ ω) - w) ^ 2 := by
    funext ω
    simp only [rwSurplus, rwCompPrices]
    ring
  rw [rwExpSurplus, e, rw_expect_mul_sq_sub]

/-- Expected surplus under exclusive territories: `[(E(d − γ) − p_w)² + var(d − γ)]/8`. -/
theorem rw_surplus_terr (P : RCDist Ω) (d γ : Ω → ℝ) (w : ℝ) :
    rwExpSurplus P d (rwTerrPrices d γ w) =
      1 / 8 * ((P.expect (fun ω => d ω - γ ω) - w) ^ 2 + rwVar P (fun ω => d ω - γ ω)) := by
  have e : (fun ω => rwSurplus (rwTerrPrices d γ w ω) (d ω)) =
      fun ω => 1 / 8 * ((d ω - γ ω) - w) ^ 2 := by
    funext ω
    simp only [rwSurplus, rwTerrPrices, rwTerrPrice]
    ring
  rw [rwExpSurplus, e, rw_expect_mul_sq_sub]

/-- An exclusive-territory retailer's expected profit: `[(E(d − γ) − p_w)² + var(d − γ)]/(4n) −
A`. -/
theorem rw_retail_terr_expect (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (w A : ℝ) :
    P.expect (rwRetailProfit d γ (rwTerrPrices d γ w) n w A) =
      1 / (4 * n) * ((P.expect (fun ω => d ω - γ ω) - w) ^ 2 +
        rwVar P (fun ω => d ω - γ ω)) - A := by
  rw [rw_retail_terr d γ hn, rc_expect_sub P (fun ω => 1 / (4 * n) * (d ω - γ ω - w) ^ 2)
    (fun _ => A), rc_expect_const, rw_expect_mul_sq_sub P (fun ω => d ω - γ ω) w]

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "consumption has a higher variance under
competition"). Consumption `d − p` has variance `var(d − γ)` under competition and
`var(d − γ)/4` under exclusive territories, whatever the wholesale prices. -/
theorem claim_4_6_1_variance (P : RCDist Ω) (d γ : Ω → ℝ) (w w' : ℝ) :
    rwVar P (fun ω => d ω - rwCompPrices γ w ω) = rwVar P (fun ω => d ω - γ ω) ∧
    rwVar P (fun ω => d ω - rwTerrPrices d γ w' ω) = rwVar P (fun ω => d ω - γ ω) / 4 ∧
    rwVar P (fun ω => d ω - rwTerrPrices d γ w' ω) ≤
      rwVar P (fun ω => d ω - rwCompPrices γ w ω) := by
  set m := P.expect (fun ω => d ω - γ ω) with hm
  have eC : P.expect (fun ω => d ω - rwCompPrices γ w ω) = m - w := by
    have := rw_expect_affine P (fun ω => d ω - γ ω) 0 1 w
    simp only [zero_add, one_mul] at this
    rw [← this]
    congr 1
    funext ω
    simp only [rwCompPrices]
    ring
  have eE : P.expect (fun ω => d ω - rwTerrPrices d γ w' ω) = 1 / 2 * (m - w') := by
    have := rw_expect_affine P (fun ω => d ω - γ ω) 0 (1 / 2) w'
    simp only [zero_add] at this
    rw [← this]
    congr 1
    funext ω
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  have hC : rwVar P (fun ω => d ω - rwCompPrices γ w ω) = rwVar P (fun ω => d ω - γ ω) := by
    simp only [rwVar]
    rw [eC, ← hm]
    congr 1
    funext ω
    simp only [rwCompPrices]
    ring
  have hE : rwVar P (fun ω => d ω - rwTerrPrices d γ w' ω) =
      rwVar P (fun ω => d ω - γ ω) / 4 := by
    simp only [rwVar]
    have h4 := rc_expect_const_mul P (1 / 4) (fun ω => (d ω - γ ω - m) ^ 2)
    rw [eE, ← hm, show (P.expect fun ω => (d ω - γ ω - m) ^ 2) / 4 =
      1 / 4 * P.expect (fun ω => (d ω - γ ω - m) ^ 2) by ring, ← h4]
    congr 1
    funext ω
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  have hv := rw_var_nonneg P (fun ω => d ω - γ ω)
  exact ⟨hC, hE, by rw [hC, hE]; linarith⟩

/-! ### Acceptance criteria: concave utility and infinite risk aversion -/

/-- Concave `U`, chord comparison: for `y' + t' < y' ≤ y < y + t` the chord slope of `U` on
`[y, y + t]` is at most that on `[y' + t', y']`. -/
theorem rw_concave_chord {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U) {y y' t t' : ℝ}
    (ht' : t' < 0) (ht : 0 < t) (hy : y' ≤ y) :
    (U (y + t) - U y) / t ≤ (U (y' + t') - U y') / t' := by
  have e1 : (U (y + t) - U y) / t = (U (y + t) - U y) / (y + t - y) := by ring_nf
  have e2 : (U (y' + t') - U y') / t' = (U y' - U (y' + t')) / (y' - (y' + t')) := by
    rw [show y' - (y' + t') = -t' by ring, div_neg, ← neg_div, neg_sub]
  rw [e1, e2]
  rcases hy.lt_or_eq with hlt | heq
  · have h1 := hU.slope_anti_adjacent (Set.mem_univ y') (Set.mem_univ (y + t)) hlt
      (by linarith : y < y + t)
    have h2 := hU.slope_anti_adjacent (Set.mem_univ (y' + t')) (Set.mem_univ y)
      (by linarith : y' + t' < y') hlt
    linarith
  · subst heq
    exact hU.slope_anti_adjacent (Set.mem_univ (y' + t')) (Set.mem_univ (y' + t))
      (by linarith) (by linarith)

/-- **Comonotone spreads lower expected utility.** For concave `U`, a zero-mean `t` that moves
with `y` (`t ω' < t ω` implies `y ω' ≤ y ω`) lowers expected utility:
`E U(y + t) ≤ E U(y)` (Tirole, §4.6.1.3, p. 192: the risk-sharing step behind `p_w > c`). -/
theorem rw_concave_spread (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (y t : Ω → ℝ) (ht : P.expect t = 0) (hco : ∀ ω ω', t ω' < t ω → y ω' ≤ y ω) :
    P.expect (fun ω => U (y ω + t ω)) ≤ P.expect (fun ω => U (y ω)) := by
  classical
  set s : Ω → ℝ := fun ω => (U (y ω + t ω) - U (y ω)) / t ω with hsdef
  have hs : ∀ ω, U (y ω + t ω) - U (y ω) = s ω * t ω := by
    intro ω
    by_cases h : t ω = 0
    · simp [h]
    · simp only [hsdef]
      field_simp
  have hchord : ∀ ω ω', t ω' < 0 → 0 < t ω → s ω ≤ s ω' := fun ω ω' h' h =>
    rw_concave_chord hU h' h (hco ω ω' (by linarith))
  rw [← sub_nonpos, ← rc_expect_sub]
  simp only [RCDist.expect] at ht ⊢
  by_cases hpos : ∃ ω, 0 < t ω
  · obtain ⟨ω₀, hω₀⟩ := hpos
    obtain ⟨ω₁, hω₁, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ω => 0 < t ω) s
      ⟨ω₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hω₀⟩⟩
    have hω₁' : 0 < t ω₁ := (Finset.mem_filter.1 hω₁).2
    have key : ∀ ω, P.prob ω * (U (y ω + t ω) - U (y ω)) ≤ s ω₁ * (P.prob ω * t ω) := by
      intro ω
      rw [hs]
      have hP := P.prob_nonneg ω
      rcases lt_trichotomy (t ω) 0 with h | h | h
      · have h1 := hchord ω₁ ω h hω₁'
        have : 0 ≤ P.prob ω * ((-t ω) * (s ω - s ω₁)) :=
          mul_nonneg hP (mul_nonneg (by linarith) (by linarith))
        nlinarith
      · simp [h]
      · have h1 := hmax ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have : 0 ≤ P.prob ω * (t ω * (s ω₁ - s ω)) :=
          mul_nonneg hP (mul_nonneg h.le (by linarith))
        nlinarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => key ω
    rw [← Finset.mul_sum, ht, mul_zero] at hsum
    exact hsum
  · push Not at hpos
    have hz : ∀ ω ∈ Finset.univ, P.prob ω * t ω = 0 := by
      have hnp : ∀ ω ∈ Finset.univ, P.prob ω * t ω ≤ 0 := fun ω _ =>
        mul_nonpos_of_nonneg_of_nonpos (P.prob_nonneg ω) (hpos ω)
      exact (Finset.sum_eq_zero_iff_of_nonpos hnp).1 ht
    refine le_of_eq (Finset.sum_eq_zero fun ω hω => ?_)
    rw [hs, show P.prob ω * (s ω * t ω) = s ω * (P.prob ω * t ω) by ring, hz ω hω, mul_zero]

/-- Concave, strictly increasing `U`: an accepted random profit has nonnegative mean
(Jensen: `U(E r) ≥ E U(r) ≥ U(0)`). -/
theorem rw_concave_mean (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) (r : Ω → ℝ) (h : IsRCParticipating P U r) : 0 ≤ P.expect r := by
  have hJ := rc_jensen P (U₂ := fun y => y) hU (fun _ => Set.mem_univ _) (fun _ => rfl) r
  exact hmono.le_iff_le.mp (h.trans hJ)

/-- Concave `U`: acceptance survives removing a comonotone zero-mean spread. -/
theorem rw_concave_accept (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (y t : Ω → ℝ) (ht : P.expect t = 0) (hco : ∀ ω ω', t ω' < t ω → y ω' ≤ y ω)
    (h : IsRCParticipating P U (fun ω => y ω + t ω)) : IsRCParticipating P U y :=
  h.trans (rw_concave_spread P hU y t ht hco)

/-- Infinite risk aversion: an accepted random profit has nonnegative mean. -/
theorem rw_min_mean (P : RCDist Ω) (r : Ω → ℝ) (h : IsRCParticipatingMin P r) :
    0 ≤ P.expect r := by
  refine Finset.sum_nonneg fun ω _ => ?_
  rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
  · exact mul_nonneg hp.le (h ω hp)
  · rw [← hp, zero_mul]

/-- Infinite risk aversion: acceptance survives removing a comonotone zero-mean spread. -/
theorem rw_min_accept (P : RCDist Ω) (y t : Ω → ℝ) (ht : P.expect t = 0)
    (hco : ∀ ω ω', t ω' < t ω → y ω' ≤ y ω)
    (h : IsRCParticipatingMin P (fun ω => y ω + t ω)) : IsRCParticipatingMin P y := by
  intro ω hω
  by_cases htω : t ω ≤ 0
  · have := h ω hω
    linarith
  · push Not at htω
    obtain ⟨ω', hω', ht'⟩ : ∃ ω', 0 < P.prob ω' ∧ t ω' ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have hlt : 0 < ∑ ω, P.prob ω * t ω := by
        refine Finset.sum_pos' (fun ω _ => ?_) ⟨ω, Finset.mem_univ _, mul_pos hω (by
          rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
          · exact hcon ω hp
          · exact absurd hp.symm hω.ne')⟩
        rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
        · exact (mul_pos hp (hcon ω hp)).le
        · rw [← hp, zero_mul]
      have : P.expect t = ∑ ω, P.prob ω * t ω := rfl
      linarith
    have h1 := hco ω ω' (by linarith)
    have h2 := h ω' hω'
    linarith

/-- Infinite risk aversion: competing retailers accept iff `A ≤ 0`. -/
theorem rw_min_comp_iff (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ) (w A : ℝ) :
    IsRCParticipatingMin P (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0 := by
  rw [rw_retail_comp]
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := rc_exists_pos P
    have := h ω hω
    linarith
  · intro h ω _
    linarith

/-- Concave `U`: competing retailers accept iff `A ≤ 0` (`rc_comp_participating_iff`). -/
theorem rw_concave_comp_iff (P : RCDist Ω) {U : ℝ → ℝ} (hmono : StrictMono U)
    (d γ : Ω → ℝ) (n : ℕ) (w A : ℝ) :
    IsRCParticipating P U (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0 :=
  rc_comp_participating_iff P hmono γ (fun ω => (d ω - (w + γ ω)) / n) w A

/-! ### The optimal competitive tariff (footnote 46) -/

/-- The optimal competitive tariff (Tirole, fn 46, p. 192): if competing retailers accept exactly
the tariffs with `A ≤ 0`, the optimal tariff has `A = 0` and `p_w = (E(d − γ) + c)/2`. -/
theorem rw_comp_optimal_eq {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c : ℝ}
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0) {w A : ℝ}
    (hC : IsRWCompOptimal acc P d γ n c w A) :
    w = (P.expect (fun ω => d ω - γ ω) + c) / 2 ∧ A = 0 := by
  set m := P.expect (fun ω => d ω - γ ω)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA : A ≤ 0 := (hcomp w A).1 hC.1
  have h := hC.2 ((m + c) / 2) 0 ((hcomp _ _).2 le_rfl)
  rw [rw_manuf_comp P d γ hn, rw_manuf_comp P d γ hn] at h
  have hnA : n * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn'.le hA
  have hsq : (w - (m + c) / 2) ^ 2 ≤ 0 := by nlinarith
  have hw : w - (m + c) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (le_antisymm hsq (sq_nonneg _))
  refine ⟨by linarith, ?_⟩
  have : n * A = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hn'.ne'
  · exact h0

/-- The tariff `((E(d − γ) + c)/2, 0)` is the optimal competitive tariff when competing retailers
accept exactly the tariffs with `A ≤ 0` (an instance of `IsRWCompOptimal`). -/
theorem rw_comp_optimal_of {acc : (Ω → ℝ) → Prop} (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ}
    (hn : 0 < n) (c : ℝ)
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0) :
    IsRWCompOptimal acc P d γ n c ((P.expect (fun ω => d ω - γ ω) + c) / 2) 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨(hcomp _ _).2 le_rfl, fun w' A' h' => ?_⟩
  have hA := (hcomp w' A').1 h'
  rw [rw_manuf_comp P d γ hn, rw_manuf_comp P d γ hn]
  nlinarith [sq_nonneg (w' - (P.expect (fun ω => d ω - γ ω) + c) / 2),
    mul_nonpos_of_nonneg_of_nonpos hn'.le hA]

/-- **Footnote 46** (Tirole, p. 192). Under competition the retail price is `p_w + γ` and the
franchise fee is zero; the manufacturer maximises
`E(p_w − c)[d − (p_w + γ)] = (p_w − c)(dᵉ − p_w − γᵉ)`, so the optimal `p_w = (dᵉ − γᵉ + c)/2`
and the average retail price `p_w + γᵉ = (dᵉ + γᵉ + c)/2` depend only on the means: two
economies with the same `dᵉ`, `γᵉ` (e.g. with and without uncertainty around the means) have the
same optimal `p_w` and average retail price. Stated for every strictly increasing `U`. -/
theorem footnote_4_46 {P P' : RCDist Ω} {U : ℝ → ℝ} (hU : StrictMono U) {d γ d' γ' : Ω → ℝ}
    {n : ℕ} (hn : 0 < n) {c w A w' A' : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c w A)
    (hC' : IsRWCompOptimal (IsRCParticipating P' U) P' d' γ' n c w' A')
    (hd : P'.expect d' = P.expect d) (hγ : P'.expect γ' = P.expect γ) :
    (∀ w₀, rwManufProfit P d (rwCompPrices γ w₀) n c w₀ 0 =
      (w₀ - c) * (P.expect d - w₀ - P.expect γ)) ∧
    A = 0 ∧ w = (P.expect d - P.expect γ + c) / 2 ∧
    P.expect (rwCompPrices γ w) = (P.expect d + P.expect γ + c) / 2 ∧
    w' = w ∧ P'.expect (rwCompPrices γ' w') = P.expect (rwCompPrices γ w) := by
  obtain ⟨hw, hA⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P hU d γ n) hC
  obtain ⟨hw', -⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P' hU d' γ' n) hC'
  rw [rc_expect_sub] at hw hw'
  have e : ∀ (Q : RCDist Ω) (g : Ω → ℝ) (v : ℝ), Q.expect (rwCompPrices g v) =
      v + Q.expect g := fun Q g v => by
    have := rc_expect_add Q (fun _ => v) g
    rw [rc_expect_const] at this
    exact this
  refine ⟨fun w₀ => ?_, hA, hw, ?_, ?_, ?_⟩
  · rw [rw_manuf_comp P d γ hn, rc_expect_sub]
    ring
  · rw [e, hw]
    ring
  · rw [hw, hw', hd, hγ]
  · rw [e, e, hw, hw', hd, hγ]

/-! ### Footnote 47: the exclusive-territory retail price -/

/-- **Footnote 47** (Tirole, p. 192). Under exclusive territories the retailer ex post maximises
`(p − p_w − γ)(d − p)/n − A`; when `(d + p_w + γ)/2 > 0` his choice (`IsRCTerritoryChoice`) is
exactly `p = (d + p_w + γ)/2`. -/
theorem footnote_4_47_choice {n : ℕ} (hn : 0 < n) {w γ d A : ℝ} (hpos : 0 < d + w + γ)
    (p : ℝ) : IsRCTerritoryChoice (fun p d => d - p) n w γ d A p ↔ p = rwTerrPrice w d γ := by
  rw [rc_territoryChoice_iff hn]
  constructor
  · intro h
    have h1 := h.2 _ (by linarith : 0 < (d + w + γ) / 2)
    simp only [Monopoly.priceProfit] at h1
    have : (p - (d + w + γ) / 2) ^ 2 ≤ 0 := by nlinarith
    have h0 : p - (d + w + γ) / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (le_antisymm this (sq_nonneg _))
    simp only [rwTerrPrice]
    linarith
  · rintro rfl
    exact claim_4_6_1_a (c := w) (γ := γ) (d := d) hpos

/-- **Footnote 47** (Tirole, p. 192). The exclusive-territory price `p = (d + p_w + γ)/2` has
`∂p/∂d = ∂p/∂γ = 1/2`, and consumption `d − p` has `|∂(d − p)/∂d| = |∂(d − p)/∂γ| = 1/2`,
whereas competitive consumption `d − p_w − γ` responds fully (slopes `1`, `−1`). -/
theorem footnote_4_47 (w d γ : ℝ) :
    HasDerivAt (fun x => rwTerrPrice w x γ) (1 / 2) d ∧
    HasDerivAt (fun x => rwTerrPrice w d x) (1 / 2) γ ∧
    HasDerivAt (fun x => x - rwTerrPrice w x γ) (1 / 2) d ∧
    HasDerivAt (fun x => d - rwTerrPrice w d x) (-(1 / 2)) γ ∧
    |(1 : ℝ) / 2| = 1 / 2 ∧ |-((1 : ℝ) / 2)| = 1 / 2 ∧
    HasDerivAt (fun x => x - (w + γ)) 1 d ∧ HasDerivAt (fun x => d - (w + x)) (-1) γ := by
  have hd : HasDerivAt (fun x => rwTerrPrice w x γ) (1 / 2) d := by
    have h := (((hasDerivAt_id d).add_const w).add_const γ).div_const 2
    simpa [rwTerrPrice] using h
  have hγ : HasDerivAt (fun x => rwTerrPrice w d x) (1 / 2) γ := by
    have h := ((hasDerivAt_id γ).const_add (d + w)).div_const 2
    simpa [rwTerrPrice] using h
  refine ⟨hd, hγ, ?_, ?_, by norm_num [abs_of_pos], by norm_num [abs_of_pos], ?_, ?_⟩
  · have h := (hasDerivAt_id d).sub hd
    convert h using 1
    · rfl
    · norm_num
  · have h := hγ.const_sub d
    convert h using 1
  · simpa using (hasDerivAt_id d).sub_const (w + γ)
  · have h := ((hasDerivAt_id γ).const_add w).const_sub d
    simpa using h

/-! ### Exclusive territories: the optimal wholesale price is at least `c` -/

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`", weak form). Let the acceptance criterion `acc` survive removal of comonotone
zero-mean spreads (true for every concave `U`, `rw_concave_accept`, and for infinite risk
aversion, `rw_min_accept`), and let integrated sales be positive (`c < d − γ`) in every state.
Then every optimal exclusive-territory tariff has `p_w ≥ c`: a tariff with `p_w < c` is beaten by
`(c, A − E g)`, where `g` is the (comonotone) extra profit the low wholesale price gives the
retailers, by `(c − p_w)²/4`. -/
theorem claim_4_6_1_k_wholesale {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hspread : ∀ y t : Ω → ℝ, P.expect t = 0 → (∀ ω ω', t ω' < t ω → y ω' ≤ y ω) →
      acc (fun ω => y ω + t ω) → acc y)
    {w A : ℝ} (hE : IsRWTerrOptimal acc P d γ n c w A) : c ≤ w := by
  by_contra hlt
  push Not at hlt
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set g : Ω → ℝ := fun ω => (c - w) / (2 * n) * ((d ω - γ ω) - (w + c) / 2) with hg
  set G := P.expect g with hG
  have hGv : G = (c - w) / (2 * n) * (m - (w + c) / 2) := by
    have := rw_expect_affine P (fun ω => d ω - γ ω) 0 ((c - w) / (2 * n)) ((w + c) / 2)
    simp only [zero_add] at this
    rw [hG, hg, this]
  set y := rwRetailProfit d γ (rwTerrPrices d γ c) n c (A - G) with hy
  set t : Ω → ℝ := fun ω => g ω - G with ht
  have hyt : (fun ω => y ω + t ω) = rwRetailProfit d γ (rwTerrPrices d γ w) n w A := by
    rw [hy, rw_retail_terr d γ hn, rw_retail_terr d γ hn]
    funext ω
    simp only [ht, hg]
    field_simp
    ring
  have hacc : acc y := by
    refine hspread y t ?_ ?_ (hyt ▸ hE.2.1)
    · rw [ht, rc_expect_sub, rc_expect_const, ← hG, sub_self]
    · intro ω ω' hlt'
      have hxx : d ω' - γ ω' < d ω - γ ω := by
        simp only [ht, hg] at hlt'
        have hc : 0 < (c - w) / (2 * n) := div_pos (by linarith) (by positivity)
        nlinarith
      rw [hy, rw_retail_terr d γ hn]
      have h1 := hx ω'
      have hsq : (d ω' - γ ω' - c) ^ 2 ≤ (d ω - γ ω - c) ^ 2 := by nlinarith
      have hk : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq hk]
  have hopt := hE.2.2 c (A - G) hx hacc
  rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm, hGv] at hopt
  have hnG : (n : ℝ) * ((c - w) / (2 * n) * (m - (w + c) / 2)) =
      (c - w) * (2 * m - w - c) / 4 := by
    field_simp
    ring
  have : (n : ℝ) * (A - (c - w) / (2 * n) * (m - (w + c) / 2)) =
      n * A - (c - w) * (2 * m - w - c) / 4 := by rw [mul_sub, hnG]
  rw [this] at hopt
  nlinarith [mul_pos (by linarith : (0 : ℝ) < c - w) (by linarith : (0 : ℝ) < c - w)]

/-! ### Proposition 2 -/

/-- **Proposition 2, general form** (Tirole, §4.6.1.3, p. 192). Linear demand `D = d − p`,
integrated sales positive in every state (`c < d − γ`). Let the acceptance criterion `acc` (i)
accept competitive tariffs exactly when `A ≤ 0`, (ii) accept only random profits with
nonnegative mean, (iii) survive removal of comonotone zero-mean spreads. Then for the optimal
competitive tariff `(p_wᶜ, Aᶜ)` and any optimal exclusive-territory tariff `(p_wᵉ, Aᵉ)`, the
expected net consumer surplus and aggregate welfare are (weakly) higher under competition, and
strictly higher when `var(d − γ) > 0`. -/
theorem rw_prop2_core {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0)
    (hmean : ∀ r, acc r → 0 ≤ P.expect r)
    (hspread : ∀ y t : Ω → ℝ, P.expect t = 0 → (∀ ω ω', t ω' < t ω → y ω' ≤ y ω) →
      acc (fun ω => y ω + t ω) → acc y)
    {wC AC wE AE : ℝ} (hC : IsRWCompOptimal acc P d γ n c wC AC)
    (hE : IsRWTerrOptimal acc P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P (fun ω => d ω - γ ω) →
      rwExpSurplus P d (rwTerrPrices d γ wE) < rwExpSurplus P d (rwCompPrices γ wC) ∧
      rwAggWelfare P d (rwTerrPrices d γ wE)
          (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn hcomp hC
  have hwE := claim_4_6_1_k_wholesale hn hx hspread hE
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set v := rwVar P (fun ω => d ω - γ ω) with hv
  have hv0 : 0 ≤ v := rw_var_nonneg P _
  have hmw : wE ≤ m := by
    have h := rc_expect_le P (f := fun _ => wE) (g := fun ω => d ω - γ ω)
      (fun ω => (hE.1 ω).le)
    rwa [rc_expect_const] at h
  have hA := hmean _ hE.2.1
  rw [rw_retail_terr_expect P d γ hn, ← hm, ← hv] at hA
  have hnA : n * AE ≤ ((m - wE) ^ 2 + v) / 4 := by
    have : AE ≤ 1 / (4 * n) * ((m - wE) ^ 2 + v) := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hn'.le
    have e : (n : ℝ) * (1 / (4 * n) * ((m - wE) ^ 2 + v)) = ((m - wE) ^ 2 + v) / 4 := by
      field_simp
    linarith
  simp only [rwAggWelfare]
  rw [rw_surplus_terr, rw_surplus_comp, rw_manuf_terr P d γ hn, rw_manuf_comp P d γ hn, ← hm,
    ← hv, hwC, hAC]
  have k1 : 0 ≤ (wE - c) * (2 * m - c - wE) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (wE - c) * (2 * m - 3 * c + wE) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by nlinarith, by nlinarith, fun hvpos => ⟨by nlinarith, by nlinarith⟩⟩

/-- **Proposition 2** (Tirole, §4.6.1.3, p. 192; proof cited to Rey-Tirole 1986b, fn 44). With
linear demand `D(p, d) = d − p`, for any concave (strictly increasing) utility `U` of the
retailers, both the expected net consumer surplus and aggregate welfare are higher under
competition than under exclusive territories (each with its optimal two-part tariff); weakly in
general, strictly when `var(d − γ) > 0`. -/
theorem claim_4_6_1_prop2 {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P (fun ω => d ω - γ ω) →
      rwExpSurplus P d (rwTerrPrices d γ wE) < rwExpSurplus P d (rwCompPrices γ wC) ∧
      rwAggWelfare P d (rwTerrPrices d γ wE)
          (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) :=
  rw_prop2_core hn hx (rw_concave_comp_iff P hmono d γ n) (rw_concave_mean P hU hmono)
    (rw_concave_accept P hU) hC hE

/-- **Proposition 2** (Tirole, p. 192), descriptive alias of `claim_4_6_1_prop2`. -/
theorem rw_proposition_2 {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) :=
  ⟨(claim_4_6_1_prop2 hU hmono hn hx hC hE).1, (claim_4_6_1_prop2 hU hmono hn hx hC hE).2.1⟩

/-- **Proposition 2, infinite risk aversion** (Tirole, p. 192, the polar case of "any concave
`U`"): with the worst-case acceptance criterion, expected consumer surplus and aggregate welfare
are weakly higher under competition, strictly when `var(d − γ) > 0`. -/
theorem claim_4_6_1_prop2_min {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipatingMin P) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipatingMin P) P d γ n c wE AE) :
    rwExpSurplus P d (rwTerrPrices d γ wE) ≤ rwExpSurplus P d (rwCompPrices γ wC) ∧
    rwAggWelfare P d (rwTerrPrices d γ wE) (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P (fun ω => d ω - γ ω) →
      rwExpSurplus P d (rwTerrPrices d γ wE) < rwExpSurplus P d (rwCompPrices γ wC) ∧
      rwAggWelfare P d (rwTerrPrices d γ wE)
          (rwManufProfit P d (rwTerrPrices d γ wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) :=
  rw_prop2_core hn hx (rw_min_comp_iff P d γ n) (rw_min_mean P) (rw_min_accept P) hC hE

/-! ### Risk neutrality: the optimal exclusive-territory tariff -/

/-- Risk-neutral retailers (`U = id`): the tariff `(c, [(E(d − γ) − c)² + var(d − γ)]/(4n))` is
an optimal exclusive-territory tariff (an instance of `IsRWTerrOptimal`; it yields the expected
integrated profit, cf. `claim_4_6_1_i`). -/
theorem rw_terr_optimal_riskNeutral (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) :
    IsRWTerrOptimal (IsRCParticipating P id) P d γ n c c
      (1 / (4 * n) * ((P.expect (fun ω => d ω - γ ω) - c) ^ 2 +
        rwVar P (fun ω => d ω - γ ω))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : ∀ r : Ω → ℝ, IsRCParticipating P id r ↔ 0 ≤ P.expect r := fun r => Iff.rfl
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set v := rwVar P (fun ω => d ω - γ ω) with hv
  refine ⟨hx, ?_, fun w' A' _ h' => ?_⟩
  · rw [hid, rw_retail_terr_expect P d γ hn, ← hm, ← hv, sub_self]
  · rw [hid, rw_retail_terr_expect P d γ hn, ← hm, ← hv] at h'
    rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm]
    have e : (n : ℝ) * (1 / (4 * n) * ((m - w') ^ 2 + v)) = ((m - w') ^ 2 + v) / 4 := by
      field_simp
    have e2 : (n : ℝ) * (1 / (4 * n) * ((m - c) ^ 2 + v)) = ((m - c) ^ 2 + v) / 4 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left (by linarith : A' ≤ 1 / (4 * n) * ((m - w') ^ 2 + v))
      hn'.le
    rw [e] at h2
    rw [e2]
    nlinarith [sq_nonneg (w' - c)]

/-- **Claim** (Tirole, §4.6.1.3, p. 192, with p. 193: "the monopoly retailers face a wholesale
price equal to the marginal cost `c`"). Under risk neutrality every optimal exclusive-territory
tariff has `p_w = c`. -/
theorem claim_4_6_1_k_riskNeutral {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {w A : ℝ}
    (hE : IsRWTerrOptimal (IsRCParticipating P id) P d γ n c w A) : w = c := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR := rw_terr_optimal_riskNeutral P d γ hn hx
  have h1 := hE.2.2 c _ hx hR.2.1
  have hA : 0 ≤ P.expect (rwRetailProfit d γ (rwTerrPrices d γ w) n w A) := hE.2.1
  rw [rw_retail_terr_expect P d γ hn] at hA
  rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn] at h1
  set m := P.expect (fun ω => d ω - γ ω)
  set v := rwVar P (fun ω => d ω - γ ω)
  have e : (n : ℝ) * (1 / (4 * n) * ((m - w) ^ 2 + v)) = ((m - w) ^ 2 + v) / 4 := by
    field_simp
  have e2 : (n : ℝ) * (1 / (4 * n) * ((m - c) ^ 2 + v)) = ((m - c) ^ 2 + v) / 4 := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (by linarith : A ≤ 1 / (4 * n) * ((m - w) ^ 2 + v))
    hn'.le
  rw [e] at h2
  rw [e2] at h1
  have hsq : (w - c) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  linarith

/-- **Claim** (Tirole, §4.6.1.3, p. 192). The rise of the wholesale price is partly passed into
the retail price: the average exclusive-territory price exceeds the average competitive price by
exactly `(p_wᵉ − c)/2 ≥ 0`, for every concave strictly increasing `U` (weak: the difference is
`0` under risk neutrality, `claim_4_6_1_k_riskNeutral`). -/
theorem claim_4_6_1_k {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c wE AE) :
    P.expect (rwTerrPrices d γ wE) - P.expect (rwCompPrices γ wC) = (wE - c) / 2 ∧
      P.expect (rwCompPrices γ wC) ≤ P.expect (rwTerrPrices d γ wE) := by
  obtain ⟨hwC, -⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P hmono d γ n) hC
  have hwE := claim_4_6_1_k_wholesale hn hx (rw_concave_accept P hU) hE
  have e1 : P.expect (rwTerrPrices d γ wE) = wE / 2 + 1 / 2 * (P.expect d + P.expect γ - 0) := by
    rw [← rc_expect_add, ← rw_expect_affine]
    congr 1
    funext ω
    simp only [rwTerrPrices, rwTerrPrice]
    ring
  have e2 : P.expect (rwCompPrices γ wC) = wC + P.expect γ := by
    have := rc_expect_add P (fun _ => wC) γ
    rw [rc_expect_const] at this
    exact this
  rw [rc_expect_sub] at hwC
  rw [e1, e2, hwC]
  constructor <;> [ring; linarith]

/-! ### Infinite risk aversion: `p_w > c` -/

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`"), strict form for infinitely risk-averse retailers: if `var(d − γ) > 0`,
every optimal exclusive-territory tariff has `p_w > c`, so the average exclusive-territory price
is strictly above the competitive one. -/
theorem claim_4_6_1_k_strict_min {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hx : ∀ ω, c < d ω - γ ω) (hv : 0 < rwVar P (fun ω => d ω - γ ω)) {w A : ℝ}
    (hE : IsRWTerrOptimal (IsRCParticipatingMin P) P d γ n c w A) : c < w := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcw := claim_4_6_1_k_wholesale hn hx (rw_min_accept P) hE
  rcases hcw.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  set x : Ω → ℝ := fun ω => d ω - γ ω with hxdef
  set m := P.expect x with hm
  obtain ⟨ω₀, hω₀P⟩ := rc_exists_pos P
  obtain ⟨ωs, hωs, hmins⟩ := Finset.exists_min_image (Finset.univ.filter fun ω => 0 < P.prob ω)
    x ⟨ω₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hω₀P⟩⟩
  have hωsP : 0 < P.prob ωs := (Finset.mem_filter.1 hωs).2
  obtain ⟨ωa, -, hmina⟩ := Finset.exists_min_image Finset.univ x ⟨ω₀, Finset.mem_univ _⟩
  have hsupp : ∀ ω, 0 < P.prob ω → x ωs ≤ x ω := fun ω hω =>
    hmins ω (Finset.mem_filter.2 ⟨Finset.mem_univ _, hω⟩)
  have hall : ∀ ω, x ωa ≤ x ω := fun ω => hmina ω (Finset.mem_univ _)
  have hxa : c < x ωa := hx ωa
  have has : x ωa ≤ x ωs := hall ωs
  -- the mean exceeds the support minimum
  have hterm : ∀ ω, 0 ≤ P.prob ω * (x ω - x ωs) := fun ω => by
    rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
    · exact mul_nonneg hp.le (by linarith [hsupp ω hp])
    · rw [← hp, zero_mul]
  have hmxs : x ωs < m := by
    by_contra hcon
    push Not at hcon
    have hsum : ∑ ω, P.prob ω * (x ω - x ωs) = m - x ωs := by
      have := rw_expect_affine P x 0 1 (x ωs)
      simp only [zero_add, one_mul] at this
      exact this
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hterm ω).1
      (le_antisymm (by linarith) (Finset.sum_nonneg fun ω _ => hterm ω))
    have hmeq : m = x ωs := by
      have := Finset.sum_nonneg fun ω (_ : ω ∈ Finset.univ) => hterm ω
      linarith
    have hv0 : rwVar P x = 0 := by
      simp only [rwVar, RCDist.expect]
      rw [show (∑ ω, P.prob ω * x ω) = m from rfl, hmeq]
      refine Finset.sum_eq_zero fun ω hω => ?_
      rw [sq, ← mul_assoc, hz ω hω, zero_mul]
    rw [hxdef] at hv0
    linarith
  -- the improving tariff
  set δ := min (x ωa - c) (m - x ωs) / 2 with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ1 : δ < x ωa - c := by
    have := min_le_left (x ωa - c) (m - x ωs)
    rw [hδ]
    linarith
  have hδ2 : δ < 2 * (m - x ωs) := by
    have := min_le_right (x ωa - c) (m - x ωs)
    rw [hδ]
    linarith
  have hfeas : ∀ ω, c + δ < d ω - γ ω := fun ω => by
    have := hall ω
    simp only [hxdef] at this
    linarith
  have hacc : IsRCParticipatingMin P (rwRetailProfit d γ (rwTerrPrices d γ (c + δ)) n (c + δ)
      (1 / (4 * n) * (x ωs - (c + δ)) ^ 2)) := by
    intro ω hω
    rw [rw_retail_terr d γ hn]
    have h1 := hsupp ω hω
    have h2 : (x ωs - (c + δ)) ^ 2 ≤ (d ω - γ ω - (c + δ)) ^ 2 := by
      simp only [hxdef] at h1 ⊢
      nlinarith
    have hk : 0 ≤ 1 / (4 * (n : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hk]
  have hopt := hE.2.2 _ _ hfeas hacc
  rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm] at hopt
  have hAc := hE.2.1 ωs hωsP
  rw [rw_retail_terr d γ hn] at hAc
  have e : (n : ℝ) * (1 / (4 * n) * (x ωs - (c + δ)) ^ 2) = (x ωs - (c + δ)) ^ 2 / 4 := by
    field_simp
  have hnA : (n : ℝ) * A ≤ (x ωs - c) ^ 2 / 4 := by
    have h3 := mul_le_mul_of_nonneg_left (by linarith :
      A ≤ 1 / (4 * n) * (d ωs - γ ωs - c) ^ 2) hn'.le
    have e3 : (n : ℝ) * (1 / (4 * n) * (d ωs - γ ωs - c) ^ 2) = (x ωs - c) ^ 2 / 4 := by
      simp only [hxdef]
      field_simp
    linarith
  rw [e] at hopt
  nlinarith [mul_pos hδpos (by linarith : (0 : ℝ) < 2 * (m - x ωs) - δ)]

/-! ### Instances of the hypothesis bundles -/

/-- Instance of `claim_4_6_1_prop2` (Tirole, p. 192): two equally likely states `d ∈ {1, 3}`,
`γ = c = 0`, one risk-neutral retailer; the optimal competitive tariff is `(1, 0)`, the optimal
exclusive-territory tariff `(0, 5/4)`, and integrated sales are positive. -/
theorem claim_4_6_1_prop2_instance :
    IsRWCompOptimal (IsRCParticipating rcCoin id) rcCoin ![1, 3] (fun _ => 0) 1 0 1 0 ∧
    IsRWTerrOptimal (IsRCParticipating rcCoin id) rcCoin ![1, 3] (fun _ => 0) 1 0 0 (5 / 4) ∧
    (∀ ω, (0 : ℝ) < (![1, 3] : Fin 2 → ℝ) ω - 0) ∧
    rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) = 1 := by
  have hm : rcCoin.expect (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) = 2 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hv : rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) = 1 := by
    simp only [rwVar, hm]
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hx : ∀ ω, (0 : ℝ) < (![1, 3] : Fin 2 → ℝ) ω - 0 := by
    intro ω
    fin_cases ω <;> norm_num
  have hC := rw_comp_optimal_of (acc := IsRCParticipating rcCoin id) rcCoin ![1, 3]
    (fun _ => 0) one_pos 0 (rw_concave_comp_iff rcCoin strictMono_id _ _ 1)
  have hE := rw_terr_optimal_riskNeutral rcCoin ![1, 3] (fun _ => 0) one_pos hx
  rw [hm] at hC
  rw [hm, hv] at hE
  norm_num at hC hE
  exact ⟨hC, hE, hx, hv⟩

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "even when the manufacturer prefers exclusive
territories, a social planner will want to prohibit this restraint"). In the instance of
`claim_4_6_1_prop2_instance` the manufacturer earns `5/4` under exclusive territories and `1`
under competition, while aggregate welfare is `15/8` under exclusive territories and `2` under
competition. -/
theorem claim_4_6_1_prop2_planner :
    rwManufProfit rcCoin ![1, 3] (rwCompPrices (fun _ => 0) 1) 1 0 1 0 = 1 ∧
    rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0 (5 / 4) = 5 / 4 ∧
    rwAggWelfare rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0)
      (rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0 (5 / 4)) =
        15 / 8 ∧
    rwAggWelfare rcCoin ![1, 3] (rwCompPrices (fun _ => 0) 1)
      (rwManufProfit rcCoin ![1, 3] (rwCompPrices (fun _ => 0) 1) 1 0 1 0) = 2 := by
  simp only [rwAggWelfare, rwExpSurplus, rwManufProfit, rwSurplus, rwCompPrices, rwTerrPrices,
    rwTerrPrice, rcManufacturerProfit, RCDist.expect, rcCoin, Fin.sum_univ_two]
  norm_num

/-- Instance for infinitely risk-averse retailers (Tirole, p. 192): `d ∈ {2, 4}` equally likely,
`γ = c = 0`, one retailer. The optimal exclusive-territory tariff is `(1, 1/4)` (so `p_w = 1 > c`,
as `claim_4_6_1_k_strict_min` requires), the optimal competitive tariff `(3/2, 0)`, and
`var(d − γ) = 1 > 0`: the hypotheses of `claim_4_6_1_prop2_min` and
`claim_4_6_1_k_strict_min` hold. -/
theorem claim_4_6_1_k_strict_min_instance :
    IsRWTerrOptimal (IsRCParticipatingMin rcCoin) rcCoin ![2, 4] (fun _ => 0) 1 0 1 (1 / 4) ∧
    IsRWCompOptimal (IsRCParticipatingMin rcCoin) rcCoin ![2, 4] (fun _ => 0) 1 0 (3 / 2) 0 ∧
    (∀ ω, (0 : ℝ) < (![2, 4] : Fin 2 → ℝ) ω - 0) ∧
    0 < rwVar rcCoin (fun ω => (![2, 4] : Fin 2 → ℝ) ω - 0) := by
  have hm : rcCoin.expect (fun ω => (![2, 4] : Fin 2 → ℝ) ω - 0) = 3 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hv : rwVar rcCoin (fun ω => (![2, 4] : Fin 2 → ℝ) ω - 0) = 1 := by
    simp only [rwVar, hm]
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hx : ∀ ω, (0 : ℝ) < (![2, 4] : Fin 2 → ℝ) ω - 0 := by
    intro ω
    fin_cases ω <;> norm_num
  have hC := rw_comp_optimal_of (acc := IsRCParticipatingMin rcCoin) rcCoin ![2, 4]
    (fun _ => 0) one_pos 0 (rw_min_comp_iff rcCoin _ _ 1)
  rw [hm] at hC
  norm_num at hC
  refine ⟨⟨fun ω => by fin_cases ω <;> norm_num, fun ω _ => ?_, fun w' A' _ h' => ?_⟩,
    hC, hx, by rw [hv]; norm_num⟩
  · rw [rw_retail_terr _ _ one_pos]
    fin_cases ω <;> norm_num
  · have h0 : 0 ≤ 1 / (4 * ((1 : ℕ) : ℝ)) * ((![2, 4] : Fin 2 → ℝ) 0 - 0 - w') ^ 2 - A' := by
      have := h' 0 (by simp only [rcCoin]; norm_num)
      rwa [rw_retail_terr _ _ one_pos] at this
    rw [rw_manuf_terr _ _ _ one_pos, rw_manuf_terr _ _ _ one_pos, hm]
    norm_num at h0 ⊢
    nlinarith [sq_nonneg (w' - 1)]

/-! ### Footnote 48: resale price maintenance -/

/-- The manufacturer's optimal RPM contract `(p_w, A, p₀)` (Tirole, fn 48, p. 192): the retail
price is fixed at `p₀` in every state, the contract is accepted, and it is at least as profitable
as every accepted RPM contract. -/
def IsRWRPMOptimal (acc : (Ω → ℝ) → Prop) (P : RCDist Ω) (d γ : Ω → ℝ) (n : ℕ)
    (c w A p₀ : ℝ) : Prop :=
  acc (rwRetailProfit d γ (fun _ => p₀) n w A) ∧
    ∀ w' A' p₀', acc (rwRetailProfit d γ (fun _ => p₀') n w' A') →
      rwManufProfit P d (fun _ => p₀') n c w' A' ≤ rwManufProfit P d (fun _ => p₀) n c w A

/-- Expected total (vertical-structure) profit at the retail prices `p`:
`E[(p − c − γ)(d − p)]`. -/
def rwTotalProfit (P : RCDist Ω) (d γ p : Ω → ℝ) (c : ℝ) : ℝ :=
  P.expect (fun ω => (p ω - c - γ ω) * (d ω - p ω))

/-- The manufacturer's profit is the total profit less the retailers' expected profits. -/
theorem rw_manuf_split (P : RCDist Ω) (d γ p : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c w A : ℝ) :
    rwManufProfit P d p n c w A =
      rwTotalProfit P d γ p c - n * P.expect (rwRetailProfit d γ p n w A) := by
  have e : (fun ω => rcManufacturerProfit n c w A ((d ω - p ω) / n)) = fun ω =>
      (p ω - c - γ ω) * (d ω - p ω) - n * rwRetailProfit d γ p n w A ω := by
    funext ω
    exact rc_profit_split hn c w (γ ω) A (p ω) (d ω - p ω)
  rw [rwManufProfit, e, rc_expect_sub, rc_expect_const_mul, rwTotalProfit]

/-- The RPM total profit is a concave quadratic in `p₀` with vertex `p* = (dᵉ + c + γᵉ)/2`:
`T(p₀) = T(p*) − (p₀ − p*)²`. -/
theorem rw_rpm_total (P : RCDist Ω) (d γ : Ω → ℝ) (c p₀ : ℝ) :
    rwTotalProfit P d γ (fun _ => p₀) c = rwTotalProfit P d γ
      (fun _ => (P.expect d + c + P.expect γ) / 2) c -
        (p₀ - (P.expect d + c + P.expect γ) / 2) ^ 2 := by
  have h := rc_expect_sub P (fun ω => (p₀ - c - γ ω) * (d ω - p₀))
    (fun ω => ((P.expect d + c + P.expect γ) / 2 - c - γ ω) *
      (d ω - (P.expect d + c + P.expect γ) / 2))
  have e : (fun ω => (p₀ - c - γ ω) * (d ω - p₀) - ((P.expect d + c + P.expect γ) / 2 - c -
      γ ω) * (d ω - (P.expect d + c + P.expect γ) / 2)) =
      fun ω => 0 + (p₀ - (P.expect d + c + P.expect γ) / 2) * ((d ω + γ ω) -
        (p₀ + (P.expect d + c + P.expect γ) / 2 - c)) := by
    funext ω
    ring
  rw [e, rw_expect_affine, rc_expect_add] at h
  simp only [rwTotalProfit]
  linear_combination -h

/-- The RPM total profit at the vertex in terms of variances:
`T(p*) = (E(d − γ) − c)²/4 + [var(d − γ) − var d − var γ]/2`. -/
theorem rw_rpm_total_vertex (P : RCDist Ω) (d γ : Ω → ℝ) (c : ℝ) :
    rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c =
      (P.expect (fun ω => d ω - γ ω) - c) ^ 2 / 4 +
        (rwVar P (fun ω => d ω - γ ω) - rwVar P d - rwVar P γ) / 2 := by
  set ps := (P.expect d + c + P.expect γ) / 2 with hps
  have e : (fun ω => (ps - c - γ ω) * (d ω - ps)) = fun ω =>
      (1 / 2 * ((d ω - γ ω) - c) ^ 2 + (-(1 / 2)) * (γ ω - (ps - c)) ^ 2) +
        (-(1 / 2)) * (d ω - ps) ^ 2 := by
    funext ω
    ring
  rw [rwTotalProfit, e, rc_expect_add, rc_expect_add, rw_expect_mul_sq_sub,
    rw_expect_mul_sq_sub, rw_expect_mul_sq_sub, rc_expect_sub, hps]
  ring

/-- Risk-neutral retailers: the RPM contract `(c, T(p*)/n, p*)`, `p* = (dᵉ + c + γᵉ)/2`, is
optimal (an instance of `IsRWRPMOptimal`). -/
theorem rw_rpm_optimal_riskNeutral (P : RCDist Ω) (d γ : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    IsRWRPMOptimal (IsRCParticipating P id) P d γ n c c
      (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n)
      ((P.expect d + c + P.expect γ) / 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ps := (P.expect d + c + P.expect γ) / 2 with hps
  have hid : ∀ r : Ω → ℝ, IsRCParticipating P id r ↔ 0 ≤ P.expect r := fun r => Iff.rfl
  have hr : P.expect (rwRetailProfit d γ (fun _ => ps) n c
      (rwTotalProfit P d γ (fun _ => ps) c / n)) = 0 := by
    have e : rwRetailProfit d γ (fun _ => ps) n c (rwTotalProfit P d γ (fun _ => ps) c / n) =
        fun ω => 1 / n * ((ps - c - γ ω) * (d ω - ps)) -
          rwTotalProfit P d γ (fun _ => ps) c / n := by
      funext ω
      simp only [rwRetailProfit, rcRetailerProfit]
      ring
    rw [e, rc_expect_sub P (fun ω => 1 / n * ((ps - c - γ ω) * (d ω - ps))), rc_expect_const,
      rc_expect_const_mul]
    simp only [rwTotalProfit]
    ring
  refine ⟨(hid _).2 hr.ge, fun w' A' p₀' h' => ?_⟩
  rw [hid] at h'
  rw [rw_manuf_split P d γ _ hn, rw_manuf_split P d γ _ hn, hr, mul_zero, sub_zero,
    rw_rpm_total P d γ c p₀', ← hps]
  nlinarith [mul_nonneg hn'.le h', sq_nonneg (p₀' - ps)]

/-- Risk-neutral retailers: every optimal RPM contract fixes `p₀ = p* = (dᵉ + c + γᵉ)/2` and gives
the manufacturer the total profit `T(p*)`. -/
theorem rw_rpm_optimal_eq {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c w A p₀ : ℝ}
    (hR : IsRWRPMOptimal (IsRCParticipating P id) P d γ n c w A p₀) :
    p₀ = (P.expect d + c + P.expect γ) / 2 ∧ rwManufProfit P d (fun _ => p₀) n c w A =
      rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 := rw_rpm_optimal_riskNeutral P d γ hn c
  have h1 := hR.2 _ _ _ h0.1
  have hr : 0 ≤ P.expect (rwRetailProfit d γ (fun _ => p₀) n w A) := hR.1
  rw [rw_manuf_split P d γ _ hn, rw_manuf_split P d γ _ hn] at h1
  have hr0 : P.expect (rwRetailProfit d γ (fun _ => (P.expect d + c + P.expect γ) / 2) n c
      (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n)) = 0 := by
    have := h0.1
    have hmax := h0.2 w A p₀ hR.1
    rw [rw_manuf_split P d γ _ hn, rw_manuf_split P d γ _ hn] at hmax
    have h0' : 0 ≤ P.expect (rwRetailProfit d γ (fun _ => (P.expect d + c + P.expect γ) / 2) n
        c (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n)) := this
    have e : rwRetailProfit d γ (fun _ => (P.expect d + c + P.expect γ) / 2) n c
        (rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n) =
        fun ω => 1 / n * (((P.expect d + c + P.expect γ) / 2 - c - γ ω) *
          (d ω - (P.expect d + c + P.expect γ) / 2)) -
          rwTotalProfit P d γ (fun _ => (P.expect d + c + P.expect γ) / 2) c / n := by
      funext ω
      simp only [rwRetailProfit, rcRetailerProfit]
      ring
    rw [e, rc_expect_sub, rc_expect_const, rc_expect_const_mul]
    simp only [rwTotalProfit]
    ring
  rw [hr0, mul_zero, sub_zero, rw_rpm_total P d γ c p₀] at h1
  have hnr := mul_nonneg hn'.le hr
  have hsq : (p₀ - (P.expect d + c + P.expect γ) / 2) ^ 2 ≤ 0 := by nlinarith
  have hp := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  refine ⟨by linarith, ?_⟩
  rw [rw_manuf_split P d γ _ hn, rw_rpm_total P d γ c p₀, hp]
  nlinarith

/-- Expected surplus under RPM at `p₀`: `[(dᵉ − p₀)² + var d]/2`. -/
theorem rw_surplus_rpm (P : RCDist Ω) (d : Ω → ℝ) (p₀ : ℝ) :
    rwExpSurplus P d (fun _ => p₀) = 1 / 2 * ((P.expect d - p₀) ^ 2 + rwVar P d) := by
  have e : (fun ω => rwSurplus ((fun _ => p₀) ω) (d ω)) = fun ω => 1 / 2 * (d ω - p₀) ^ 2 := by
    funext ω
    simp only [rwSurplus]
    ring
  rw [rwExpSurplus, e, rw_expect_mul_sq_sub]

/-- **Footnote 48, welfare** (Tirole, p. 192: "for linear demand ... aggregate welfare [is]
higher under competition than under RPM"), risk-neutral retailers: at the optimal contracts,
welfare under RPM falls short of welfare under competition by exactly `var γ/2 ≥ 0` (strict iff
the retail cost is uncertain). -/
theorem footnote_4_48_welfare {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c wC AC w A p₀ : ℝ} (hC : IsRWCompOptimal (IsRCParticipating P id) P d γ n c wC AC)
    (hR : IsRWRPMOptimal (IsRCParticipating P id) P d γ n c w A p₀) :
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) -
        rwVar P γ / 2 ∧
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) := by
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P strictMono_id d γ n) hC
  obtain ⟨hp, hprof⟩ := rw_rpm_optimal_eq hn hR
  have hvγ := rw_var_nonneg P γ
  have e : rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) -
        rwVar P γ / 2 := by
    simp only [rwAggWelfare]
    rw [hprof, rw_rpm_total_vertex, rw_surplus_rpm, rw_surplus_comp, rw_manuf_comp P d γ hn, hwC,
      hAC, hp, rc_expect_sub]
    ring
  exact ⟨e, by linarith⟩

/-- **Footnote 48, consumer surplus, precise version** (Tirole, p. 192), risk-neutral retailers:
at the optimal contracts the average consumption is the same under RPM and competition, and
expected consumer surplus is higher under competition by `[var(d − γ) − var d]/2`; so it is
(weakly) higher under competition iff `var(d − γ) ≥ var d`, e.g. when `d` and `γ` are
uncorrelated. -/
theorem footnote_4_48_surplus {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c wC AC w A p₀ : ℝ} (hC : IsRWCompOptimal (IsRCParticipating P id) P d γ n c wC AC)
    (hR : IsRWRPMOptimal (IsRCParticipating P id) P d γ n c w A p₀) :
    rwExpSurplus P d (rwCompPrices γ wC) - rwExpSurplus P d (fun _ => p₀) =
      (rwVar P (fun ω => d ω - γ ω) - rwVar P d) / 2 ∧
    (rwExpSurplus P d (fun _ => p₀) ≤ rwExpSurplus P d (rwCompPrices γ wC) ↔
      rwVar P d ≤ rwVar P (fun ω => d ω - γ ω)) := by
  obtain ⟨hwC, -⟩ := rw_comp_optimal_eq hn (rw_concave_comp_iff P strictMono_id d γ n) hC
  obtain ⟨hp, -⟩ := rw_rpm_optimal_eq hn hR
  have e : rwExpSurplus P d (rwCompPrices γ wC) - rwExpSurplus P d (fun _ => p₀) =
      (rwVar P (fun ω => d ω - γ ω) - rwVar P d) / 2 := by
    rw [rw_surplus_rpm, rw_surplus_comp, hwC, hp, rc_expect_sub]
    ring
  refine ⟨e, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Footnote 48, counterexample** (Tirole, p. 192: "the expected net consumer surplus ... [is]
higher under competition than under RPM" is false in general). Risk-neutral retailer,
`(d, γ) ∈ {(9, 5), (11, 7)}` equally likely (perfectly correlated), `c = 0`: the optimal RPM
contract fixes `p₀ = 8` (fee `3`) and gives expected consumer surplus `5/2`, while the optimal
competitive contract (`p_w = 2`, no fee) gives `2`. Welfare is still higher under competition
(`footnote_4_48_welfare`). -/
theorem footnote_4_48_counterexample :
    IsRWRPMOptimal (IsRCParticipating rcCoin id) rcCoin ![9, 11] ![5, 7] 1 0 0 3 8 ∧
    IsRWCompOptimal (IsRCParticipating rcCoin id) rcCoin ![9, 11] ![5, 7] 1 0 2 0 ∧
    rwExpSurplus rcCoin ![9, 11] (fun _ => 8) = 5 / 2 ∧
    rwExpSurplus rcCoin ![9, 11] (rwCompPrices ![5, 7] 2) = 2 := by
  have hd : rcCoin.expect ![9, 11] = 10 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hγ : rcCoin.expect ![5, 7] = 6 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hx : rcCoin.expect (fun ω => (![9, 11] : Fin 2 → ℝ) ω - (![5, 7] : Fin 2 → ℝ) ω) = 4 := by
    simp only [RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hT : rwTotalProfit rcCoin ![9, 11] ![5, 7] (fun _ => 8) 0 = 3 := by
    simp only [rwTotalProfit, RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  have hR := rw_rpm_optimal_riskNeutral rcCoin ![9, 11] ![5, 7] one_pos 0
  have hC := rw_comp_optimal_of (acc := IsRCParticipating rcCoin id) rcCoin ![9, 11] ![5, 7]
    one_pos 0 (rw_concave_comp_iff rcCoin strictMono_id _ _ 1)
  rw [hd, hγ] at hR
  rw [hx] at hC
  norm_num at hR hC
  rw [hT] at hR
  refine ⟨by simpa using hR, hC, ?_, ?_⟩
  · simp only [rwExpSurplus, rwSurplus, RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num
  · simp only [rwExpSurplus, rwSurplus, rwCompPrices, RCDist.expect, rcCoin, Fin.sum_univ_two]
    norm_num

/-! ### Whinston's analogy: Robinson's theorem (p. 193) -/

/-- Ch 3's welfare `∑ Sᵢ(pᵢ) + ∑ (pᵢ − c')Dᵢ(pᵢ)` for the markets `Dω(x) = P(ω)d(ω) − P(ω)x`
(a group of consumers of size `P(ω)` per demand state), with marginal cost `c' = c + γ₀`, is the
expected total surplus `E[S(p, d) + (p − c − γ₀)(d − p)]`. -/
theorem rw_welfareCRS_eq (P : RCDist Ω) (d p : Ω → ℝ) (c γ₀ : ℝ) :
    PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀) p =
      P.expect (fun ω => rwSurplus (p ω) (d ω) + (p ω - c - γ₀) * (d ω - p ω)) := by
  have hcs : ∀ ω, PriceDiscrimination.consSurplus (fun x => P.prob ω * d ω - P.prob ω * x)
      (d ω) (p ω) = P.prob ω * ((d ω - p ω) ^ 2 / 2) := fun ω => by
    have h := PriceDiscrimination.consSurplus_linear_sub (P.prob ω * d ω) (P.prob ω) (d ω)
      (p ω) (d ω)
    have h0 : PriceDiscrimination.consSurplus (fun x => P.prob ω * d ω - P.prob ω * x) (d ω)
        (d ω) = 0 := intervalIntegral.integral_same
    rw [h0, sub_zero] at h
    rw [h]
    ring
  simp only [PriceDiscrimination.welfareCRS, RCDist.expect, rwSurplus, hcs,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Claim** (Whinston's analogy; Tirole, §4.6.1.3, p. 193). Risk-neutral retailers, demand
shocks only (`γ ≡ γ₀`), every state of positive probability. Think of demand state `ω` as a
market of consumers of size `P(ω)`, demand `aω − bω p` with `aω = P(ω)d(ω)`, `bω = P(ω)`, and
marginal cost `c' = c + γ₀`. Then:
* exclusive territories (optimal, so `p_w = c`) yield Ch 3's third-degree discriminatory prices
  `(aω + c'bω)/2bω` (the monopoly price for each `d`);
* competition (optimal) yields Ch 3's uniform price `(∑a + c'∑b)/2∑b`, independent of `d`;
* aggregate welfare under each arrangement is Ch 3's `welfareCRS` at those prices;
* so Proposition 2 here is Robinson's theorem `claim_3_2_2_1_d` (uniform pricing dominates
  third-degree discrimination for linear demands), strictly when `d` is not constant. -/
theorem claim_4_6_1_l {P : RCDist Ω} (hP : ∀ ω, 0 < P.prob ω) {d : Ω → ℝ} {γ₀ c : ℝ} {n : ℕ}
    (hn : 0 < n) (hx : ∀ ω, c < d ω - γ₀) {wC AC wE AE : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P id) P d (fun _ => γ₀) n c wC AC)
    (hE : IsRWTerrOptimal (IsRCParticipating P id) P d (fun _ => γ₀) n c wE AE) :
    (∀ ω, rwTerrPrices d (fun _ => γ₀) wE ω =
      (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω)) ∧
    (∀ ω : Ω, rwCompPrices (fun _ : Ω => γ₀) wC ω =
      (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω)) ∧
    rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
        (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun ω => (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω)) ∧
    rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
        (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun _ => (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω)) ∧
    rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
        (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) ≤
      rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
        (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) ∧
    ((∃ ω, d ω ≠ P.expect d) →
      rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
          (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) <
        rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
          (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : Nonempty Ω := ⟨(rc_exists_pos P).choose⟩
  have hwE : wE = c := claim_4_6_1_k_riskNeutral hn hx hE
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn
    (rw_concave_comp_iff P strictMono_id d (fun _ => γ₀) n) hC
  have hsum1 : ∑ ω, P.prob ω = 1 := P.prob_sum
  have hsumd : ∑ ω, P.prob ω * d ω = P.expect d := rfl
  have hmx : P.expect (fun ω => d ω - γ₀) = P.expect d - γ₀ := by
    rw [rc_expect_sub P d (fun _ => γ₀), rc_expect_const]
  -- prices
  have hdisc : ∀ ω, (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω) =
      (d ω + c + γ₀) / 2 := fun ω => by
    have := (hP ω).ne'
    field_simp
    ring
  have hunif : (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω) =
      (P.expect d + c + γ₀) / 2 := by
    rw [hsum1, hsumd]
    ring
  have hpE : ∀ ω, rwTerrPrices d (fun _ => γ₀) wE ω =
      (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω) := fun ω => by
    rw [hdisc, hwE]
    simp only [rwTerrPrices, rwTerrPrice]
  have hpC : ∀ ω : Ω, rwCompPrices (fun _ : Ω => γ₀) wC ω =
      (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω) := fun ω => by
    rw [hunif, hwC, hmx]
    simp only [rwCompPrices]
    ring
  -- the retailers' expected profits are zero at the optima
  have hrE : P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE
      AE) = 0 := by
    have h0 : 0 ≤ P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n
        wE AE) := hE.2.1
    set r := P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE AE)
      with hr
    have hacc : IsRCParticipating P id
        (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE (AE + r)) := by
      change 0 ≤ P.expect (rwRetailProfit d (fun _ => γ₀) (rwTerrPrices d (fun _ => γ₀) wE) n wE
        (AE + r))
      rw [rw_retail_terr_expect P d _ hn] at hr ⊢
      linarith
    have h1 := hE.2.2 wE (AE + r) hE.1 hacc
    rw [rw_manuf_terr P d _ hn, rw_manuf_terr P d _ hn] at h1
    nlinarith
  have hrC : P.expect (rwRetailProfit d (fun _ => γ₀) (rwCompPrices (fun _ => γ₀) wC) n wC
      AC) = 0 := by
    rw [rw_retail_comp, rc_expect_const, hAC, neg_zero]
  have hWE : rwAggWelfare P d (rwTerrPrices d (fun _ => γ₀) wE)
      (rwManufProfit P d (rwTerrPrices d (fun _ => γ₀) wE) n c wE AE) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun ω => (P.prob ω * d ω + (c + γ₀) * P.prob ω) / (2 * P.prob ω)) := by
    rw [(claim_4_6_1_welfare P d (fun _ => γ₀) _ hn c wE AE).2 hrE, rw_welfareCRS_eq]
    simp only [hpE]
  have hWC : rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
      (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) =
      PriceDiscrimination.welfareCRS (fun ω x => P.prob ω * d ω - P.prob ω * x) d (c + γ₀)
        (fun _ => (∑ ω, P.prob ω * d ω + (c + γ₀) * ∑ ω, P.prob ω) / (2 * ∑ ω, P.prob ω)) := by
    rw [(claim_4_6_1_welfare P d (fun _ => γ₀) _ hn c wC AC).2 hrC, rw_welfareCRS_eq]
    simp only [hpC]
  obtain ⟨-, hle, hlt⟩ := PriceDiscrimination.claim_3_2_2_1_d (a := fun ω => P.prob ω * d ω)
    (b := fun ω => P.prob ω) (c := c + γ₀) hP d
  refine ⟨hpE, hpC, hWE, hWC, ?_, fun ⟨ω, hω⟩ => ?_⟩
  · rw [hWE, hWC]
    exact hle
  · rw [hWE, hWC]
    refine hlt ⟨ω, ?_⟩
    rw [hdisc, hunif]
    intro h
    exact hω (by linarith)

/-! ### Smooth strictly concave `U`: strict `p_w > c` (p. 192) -/

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`"), the first-order perturbation. Let `U` be differentiable with a strictly
decreasing, positive derivative `U'` (smooth, strictly concave, strictly increasing), integrated
sales positive (`c < d − γ`) in every state and `var(d − γ) > 0`. Then every accepted
exclusive-territory tariff `(c, A)` is strictly beaten by an accepted tariff `(c + δ, A − kδ)`
with a small `δ > 0`: retailers' marginal utility is low exactly when their sales are high, so
the covariance `E[U'(r)(d − γ)] < E U'(r) E(d − γ)` makes a higher wholesale price a cheaper way
to pay them. -/
theorem claim_4_6_1_k_strict_improve {P : RCDist Ω} {U U' : ℝ → ℝ}
    (hU : ∀ y, HasDerivAt U (U' y) y) (hanti : StrictAnti U') (hpos : ∀ y, 0 < U' y)
    {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hv : 0 < rwVar P (fun ω => d ω - γ ω)) {A : ℝ}
    (hacc : IsRCParticipating P U (rwRetailProfit d γ (rwTerrPrices d γ c) n c A)) :
    ∃ w' A', c < w' ∧ (∀ ω, w' < d ω - γ ω) ∧
      IsRCParticipating P U (rwRetailProfit d γ (rwTerrPrices d γ w') n w' A') ∧
      rwManufProfit P d (rwTerrPrices d γ c) n c c A <
        rwManufProfit P d (rwTerrPrices d γ w') n c w' A' := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hUmono : StrictMono U := strictMono_of_deriv_pos fun y => by
    rw [(hU y).deriv]
    exact hpos y
  set m := P.expect (fun ω => d ω - γ ω) with hm
  set r0 : Ω → ℝ := fun ω => 1 / (4 * n) * (d ω - γ ω - c) ^ 2 - A with hr0
  have hr0eq : rwRetailProfit d γ (rwTerrPrices d γ c) n c A = r0 := rw_retail_terr d γ hn c A
  rw [hr0eq] at hacc
  obtain ⟨ω₀, hω₀⟩ := rc_exists_pos P
  -- the mean exceeds `c`
  have hmc : c < m := by
    have h1 : 0 < P.expect (fun ω => (d ω - γ ω) - c) :=
      Finset.sum_pos' (fun ω _ => mul_nonneg (P.prob_nonneg ω) (by linarith [hx ω]))
        ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (by linarith [hx ω₀])⟩
    rw [rc_expect_sub, rc_expect_const] at h1
    linarith
  -- expected marginal utility and its covariance with sales
  set EUp := P.expect (fun ω => U' (r0 ω)) with hEUp
  set EUx := P.expect (fun ω => U' (r0 ω) * (d ω - γ ω - c)) with hEUx
  have hEUp0 : 0 < EUp :=
    Finset.sum_pos' (fun ω _ => mul_nonneg (P.prob_nonneg ω) (hpos _).le)
      ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (hpos _)⟩
  set b := U' (1 / (4 * n) * (m - c) ^ 2 - A) with hb
  have hdev : ∃ ω, 0 < P.prob ω ∧ d ω - γ ω ≠ m := by
    by_contra hcon
    push Not at hcon
    have h0 : rwVar P (fun ω => d ω - γ ω) = 0 := by
      simp only [rwVar, RCDist.expect]
      refine Finset.sum_eq_zero fun ω _ => ?_
      rcases (P.prob_nonneg ω).lt_or_eq with hp | hp
      · rw [show (∑ ω, P.prob ω * (d ω - γ ω)) = m from rfl, hcon ω hp, sub_self]
        ring
      · rw [← hp, zero_mul]
    linarith
  have hterm : ∀ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) ≤ 0 ∧
      (0 < P.prob ω → d ω - γ ω ≠ m →
        P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) < 0) := by
    intro ω
    have hk : (0 : ℝ) < 1 / (4 * n) := by positivity
    have hxc := hx ω
    have key : (U' (r0 ω) - b) * ((d ω - γ ω) - m) ≤ 0 ∧
        (d ω - γ ω ≠ m → (U' (r0 ω) - b) * ((d ω - γ ω) - m) < 0) := by
      rcases lt_trichotomy (d ω - γ ω) m with hlt | heq | hgt
      · have hsq : (d ω - γ ω - c) ^ 2 < (m - c) ^ 2 := by nlinarith
        have hr : r0 ω < 1 / (4 * n) * (m - c) ^ 2 - A := by
          simp only [hr0]
          linarith [mul_lt_mul_of_pos_left hsq hk]
        have := hanti hr
        exact ⟨by nlinarith, fun _ => by nlinarith⟩
      · rw [heq, sub_self, mul_zero]
        exact ⟨le_rfl, fun h => absurd rfl h⟩
      · have hsq : (m - c) ^ 2 < (d ω - γ ω - c) ^ 2 := by nlinarith
        have hr : 1 / (4 * n) * (m - c) ^ 2 - A < r0 ω := by
          simp only [hr0]
          linarith [mul_lt_mul_of_pos_left hsq hk]
        have := hanti hr
        exact ⟨by nlinarith, fun _ => by nlinarith⟩
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (P.prob_nonneg ω) key.1, fun hp hne => ?_⟩
    exact mul_neg_of_pos_of_neg hp (key.2 hne)
  have hcovsum : ∑ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) < 0 := by
    obtain ⟨ω₁, hp₁, hne₁⟩ := hdev
    have := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun ω => P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m))) (g := fun _ => 0)
      (fun ω _ => (hterm ω).1) ⟨ω₁, Finset.mem_univ _, (hterm ω₁).2 hp₁ hne₁⟩
    simpa using this
  have hcovid : ∑ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) =
      EUx - (m - c) * EUp := by
    have e : ∀ ω, P.prob ω * ((U' (r0 ω) - b) * ((d ω - γ ω) - m)) =
        P.prob ω * (U' (r0 ω) * (d ω - γ ω - c)) - (m - c) * (P.prob ω * U' (r0 ω)) -
          b * (P.prob ω * (d ω - γ ω)) + (b * m) * P.prob ω := fun ω => by ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, P.prob_sum]
    simp only [hEUx, hEUp, hm, RCDist.expect]
    ring
  set q := EUx / EUp with hq
  have hqEU : q * EUp = EUx := div_mul_cancel₀ EUx hEUp0.ne'
  have hqlt : q < m - c := by
    rw [hq, div_lt_iff₀ hEUp0]
    linarith
  -- the perturbation
  set k := ((m - c) + q) / (4 * n) with hk
  set t : Ω → ℝ := fun ω => k - (d ω - γ ω - c) / (2 * n) with ht
  set φ : ℝ → ℝ := fun δ => ∑ ω, P.prob ω * U (r0 ω + δ * t ω) with hφ
  have hder : HasDerivAt φ (∑ ω, P.prob ω * (U' (r0 ω) * t ω)) 0 := by
    refine HasDerivAt.fun_sum fun ω _ => ?_
    have h1 : HasDerivAt (fun δ => r0 ω + δ * t ω) (t ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (t ω)).const_add (r0 ω)
    have h2 := (hU (r0 ω + 0 * t ω)).comp 0 h1
    rw [zero_mul, add_zero] at h2
    exact h2.const_mul (P.prob ω)
  have hφ' : ∑ ω, P.prob ω * (U' (r0 ω) * t ω) = EUp * ((m - c) - q) / (4 * n) := by
    have e : ∀ ω, P.prob ω * (U' (r0 ω) * t ω) =
        k * (P.prob ω * U' (r0 ω)) - 1 / (2 * n) * (P.prob ω * (U' (r0 ω) * (d ω - γ ω - c))) :=
      fun ω => by simp only [ht]; ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    change k * EUp - 1 / (2 * n) * EUx = _
    rw [← hqEU, hk]
    field_simp
    ring
  have hφpos : 0 < ∑ ω, P.prob ω * (U' (r0 ω) * t ω) := by
    rw [hφ']
    exact div_pos (mul_pos hEUp0 (by linarith)) (by positivity)
  obtain ⟨ωa, -, hmina⟩ := Finset.exists_min_image Finset.univ (fun ω => d ω - γ ω)
    ⟨ω₀, Finset.mem_univ _⟩
  set ε := min (d ωa - γ ωa - c) (((m - c) - q) / 2) with hε
  have hεpos : 0 < ε := lt_min (by linarith [hx ωa]) (by linarith)
  have hev1 := hder.tendsto_slope_zero_right.eventually (lt_mem_nhds hφpos)
  obtain ⟨δ, hδ1, hδ2⟩ := (hev1.and (Ioo_mem_nhdsGT hεpos)).exists
  simp only [smul_eq_mul, zero_add] at hδ1
  have hδ0 : 0 < δ := hδ2.1
  have hδε : δ < ε := hδ2.2
  have hδa : δ < d ωa - γ ωa - c := lt_of_lt_of_le hδε (min_le_left _ _)
  have hδq : δ < ((m - c) - q) / 2 := lt_of_lt_of_le hδε (min_le_right _ _)
  have hφδ : φ 0 < φ δ := by
    have h := mul_pos hδ0 hδ1
    rw [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at h
    linarith
  refine ⟨c + δ, A - k * δ, by linarith, fun ω => ?_, ?_, ?_⟩
  · have := hmina ω (Finset.mem_univ _)
    linarith
  · have hr' : ∀ ω, r0 ω + δ * t ω ≤ rwRetailProfit d γ (rwTerrPrices d γ (c + δ)) n (c + δ)
        (A - k * δ) ω := by
      intro ω
      rw [rw_retail_terr d γ hn]
      have e : 1 / (4 * n) * (d ω - γ ω - (c + δ)) ^ 2 - (A - k * δ) - (r0 ω + δ * t ω) =
          δ ^ 2 * (1 / (4 * n)) := by
        simp only [hr0, ht]
        field_simp
        ring
      have : 0 ≤ δ ^ 2 * (1 / (4 * (n : ℝ))) := by positivity
      linarith
    have h0 : φ 0 = P.expect (fun ω => U (r0 ω)) := by
      simp only [hφ, zero_mul, add_zero]
      rfl
    have h1 : φ δ ≤ P.expect (fun ω => U (rwRetailProfit d γ (rwTerrPrices d γ (c + δ)) n
        (c + δ) (A - k * δ) ω)) := rc_expect_le P fun ω => hUmono.monotone (hr' ω)
    unfold IsRCParticipating at hacc ⊢
    linarith
  · rw [rw_manuf_terr P d γ hn, rw_manuf_terr P d γ hn, ← hm]
    have hnk : (n : ℝ) * k = ((m - c) + q) / 4 := by
      rw [hk]
      field_simp
    have hgap : 0 < δ * (((m - c) - q) / 4 - δ / 2) := mul_pos hδ0 (by linarith)
    nlinarith

/-- **Claim** (Tirole, §4.6.1.3, p. 192: "the manufacturer decides to share some of this risk by
setting `p_w > c`"), strict form for smooth strictly concave `U`: with `U` differentiable, `U'`
strictly decreasing and positive, integrated sales positive in every state and
`var(d − γ) > 0`, every optimal exclusive-territory tariff has `p_w > c`. -/
theorem claim_4_6_1_k_strict {P : RCDist Ω} {U U' : ℝ → ℝ}
    (hU : ∀ y, HasDerivAt U (U' y) y) (hanti : StrictAnti U') (hpos : ∀ y, 0 < U' y)
    {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c : ℝ} (hx : ∀ ω, c < d ω - γ ω)
    (hv : 0 < rwVar P (fun ω => d ω - γ ω)) {w A : ℝ}
    (hE : IsRWTerrOptimal (IsRCParticipating P U) P d γ n c w A) : c < w := by
  have hUd : Differentiable ℝ U := fun y => (hU y).differentiableAt
  have hderiv : deriv U = U' := funext fun y => (hU y).deriv
  have hconc : ConcaveOn ℝ Set.univ U :=
    Antitone.concaveOn_univ_of_deriv hUd (hderiv ▸ hanti.antitone)
  have hcw := claim_4_6_1_k_wholesale hn hx (rw_concave_accept P hconc) hE
  rcases hcw.lt_or_eq with h | h
  · exact h
  exfalso
  subst h
  obtain ⟨w', A', -, hf, hacc, hlt⟩ := claim_4_6_1_k_strict_improve hU hanti hpos hn hx hv hE.2.1
  exact absurd (hE.2.2 w' A' hf hacc) (not_le.2 hlt)

/-- Instance of `claim_4_6_1_k_strict_improve` and `claim_4_6_1_k_strict` (Tirole, p. 192):
CARA utility `U(y) = −e^{−y}` (`U' = e^{−y}` strictly decreasing and positive), two equally
likely states `d ∈ {1, 3}`, `γ = c = 0`, one retailer; the tariff `(0, 0)` is accepted and is
strictly improved upon by an accepted tariff with `p_w > 0`. -/
theorem claim_4_6_1_k_strict_instance :
    (∀ y, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-y)) y) ∧
    StrictAnti (fun y : ℝ => Real.exp (-y)) ∧ (∀ y : ℝ, 0 < Real.exp (-y)) ∧
    0 < rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) ∧
    IsRCParticipating rcCoin (fun y => -Real.exp (-y))
      (rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0) ∧
    ∃ w' A', (0 : ℝ) < w' ∧ (∀ ω, w' < (![1, 3] : Fin 2 → ℝ) ω - 0) ∧
      IsRCParticipating rcCoin (fun y => -Real.exp (-y))
        (rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) w') 1 w' A') ∧
      rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0 0 <
        rwManufProfit rcCoin ![1, 3] (rwTerrPrices ![1, 3] (fun _ => 0) w') 1 0 w' A' := by
  have hU : ∀ y, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-y)) y := fun y => by
    have h := ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).neg
    rw [show -(Real.exp (-y) * -1) = Real.exp (-y) by ring] at h
    exact h
  have hanti : StrictAnti (fun y : ℝ => Real.exp (-y)) := fun a b hab =>
    Real.exp_lt_exp.2 (by linarith)
  have hpos : ∀ y : ℝ, 0 < Real.exp (-y) := fun y => Real.exp_pos _
  have hv : 0 < rwVar rcCoin (fun ω => (![1, 3] : Fin 2 → ℝ) ω - 0) := by
    rw [claim_4_6_1_prop2_instance.2.2.2]
    norm_num
  have hx : ∀ ω, (0 : ℝ) < (![1, 3] : Fin 2 → ℝ) ω - 0 := claim_4_6_1_prop2_instance.2.2.1
  have hacc : IsRCParticipating rcCoin (fun y => -Real.exp (-y))
      (rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0 0) := by
    unfold IsRCParticipating
    have h := rc_expect_le rcCoin (f := fun _ => -Real.exp (-0)) (g := fun ω =>
      -Real.exp (-(rwRetailProfit ![1, 3] (fun _ => 0) (rwTerrPrices ![1, 3] (fun _ => 0) 0) 1 0
        0 ω))) fun ω => by
      rw [rw_retail_terr _ _ one_pos]
      have : 0 ≤ 1 / (4 * ((1 : ℕ) : ℝ)) * ((![1, 3] : Fin 2 → ℝ) ω - 0 - 0) ^ 2 - 0 := by
        simp only [sub_zero]
        positivity
      simp only [neg_le_neg_iff, Real.exp_le_exp]
      linarith
    rwa [rc_expect_const] at h
  exact ⟨hU, hanti, hpos, hv, hacc,
    claim_4_6_1_k_strict_improve hU hanti hpos one_pos hx hv hacc⟩

/-! ### Footnote 48 with risk-averse retailers -/

/-- **Footnote 48, welfare gap** (Tirole, p. 192). For any acceptance criterion under which
competing retailers accept exactly the tariffs with `A ≤ 0`, at the optimal competitive tariff
and for ANY RPM contract `(p_w, A, p₀)` (optimal or not), with `p* = (dᵉ + c + γᵉ)/2` the
risk-neutral RPM price:
`W_comp − W_RPM = var γ/2 + (p₀ − p*)²/2 + (E(d − γ) − c)(p₀ − p*)/2 + n E r`,
`r` the RPM retailer's random profit. -/
theorem footnote_4_48_welfare_gap {acc : (Ω → ℝ) → Prop} {P : RCDist Ω} {d γ : Ω → ℝ} {n : ℕ}
    (hn : 0 < n) {c wC AC : ℝ}
    (hcomp : ∀ w A, acc (rwRetailProfit d γ (rwCompPrices γ w) n w A) ↔ A ≤ 0)
    (hC : IsRWCompOptimal acc P d γ n c wC AC) (w A p₀ : ℝ) :
    rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) -
      rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
    rwVar P γ / 2 + (p₀ - (P.expect d + c + P.expect γ) / 2) ^ 2 / 2 +
      (P.expect (fun ω => d ω - γ ω) - c) / 2 * (p₀ - (P.expect d + c + P.expect γ) / 2) +
      n * P.expect (rwRetailProfit d γ (fun _ => p₀) n w A) := by
  obtain ⟨hwC, hAC⟩ := rw_comp_optimal_eq hn hcomp hC
  simp only [rwAggWelfare]
  rw [rw_surplus_comp, rw_manuf_comp P d γ hn, rw_surplus_rpm, rw_manuf_split P d γ _ hn,
    rw_rpm_total, rw_rpm_total_vertex, hwC, hAC, rc_expect_sub]
  ring

/-- **Footnote 48, welfare, risk-averse retailers** (Tirole, p. 192: "aggregate welfare [is]
higher under competition than under RPM"). For every concave strictly increasing `U` and every
ACCEPTED RPM contract whose price `p₀` lies outside the interval `(p* − (E(d − γ) − c), p*)`,
`p* = (dᵉ + c + γᵉ)/2` (in particular whenever `p₀ ≥ p*`), welfare is (weakly) higher under
competition (at its optimal tariff), and strictly when `var γ > 0`. -/
theorem footnote_4_48_welfare_concave {P : RCDist Ω} {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) {d γ : Ω → ℝ} {n : ℕ} (hn : 0 < n) {c wC AC w A p₀ : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d γ n c wC AC)
    (hacc : IsRCParticipating P U (rwRetailProfit d γ (fun _ => p₀) n w A))
    (hp : 0 ≤ (p₀ - (P.expect d + c + P.expect γ) / 2) *
      (p₀ - (P.expect d + c + P.expect γ) / 2 + (P.expect (fun ω => d ω - γ ω) - c))) :
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) ≤
      rwAggWelfare P d (rwCompPrices γ wC) (rwManufProfit P d (rwCompPrices γ wC) n c wC AC) ∧
    (0 < rwVar P γ →
      rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) <
        rwAggWelfare P d (rwCompPrices γ wC)
          (rwManufProfit P d (rwCompPrices γ wC) n c wC AC)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap := footnote_4_48_welfare_gap hn (rw_concave_comp_iff P hmono d γ n) hC w A p₀
  have hr := mul_nonneg hn'.le (rw_concave_mean P hU hmono _ hacc)
  have hvγ := rw_var_nonneg P γ
  set u := p₀ - (P.expect d + c + P.expect γ) / 2
  set h := P.expect (fun ω => d ω - γ ω) - c
  set E := (n : ℝ) * P.expect (rwRetailProfit d γ (fun _ => p₀) n w A)
  have e : rwVar P γ / 2 + u ^ 2 / 2 + h / 2 * u + E = rwVar P γ / 2 + u * (u + h) / 2 + E := by
    ring
  refine ⟨?_, fun hv => ?_⟩
  · rw [← sub_nonneg, hgap, e]
    exact add_nonneg (add_nonneg (div_nonneg hvγ two_pos.le) (div_nonneg hp two_pos.le)) hr
  · rw [← sub_pos, hgap, e]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (half_pos hv)
      (div_nonneg hp two_pos.le)) hr

/-- Demand uncertainty only (`γ ≡ γ₀`): for every concave strictly increasing `U`, the RPM
contract `(p* − γ₀, 0, p*)`, `p* = (dᵉ + c + γ₀)/2`, is optimal (the retailers bear no risk);
an instance of `IsRWRPMOptimal` for every such `U`. -/
theorem rw_rpm_optimal_demandOnly (P : RCDist Ω) {U : ℝ → ℝ} (hU : ConcaveOn ℝ Set.univ U)
    (hmono : StrictMono U) (d : Ω → ℝ) {n : ℕ} (hn : 0 < n) (c γ₀ : ℝ) :
    IsRWRPMOptimal (IsRCParticipating P U) P d (fun _ => γ₀) n c
      ((P.expect d + c + γ₀) / 2 - γ₀) 0 ((P.expect d + c + γ₀) / 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz : rwRetailProfit d (fun _ => γ₀) (fun _ => (P.expect d + c + γ₀) / 2) n
      ((P.expect d + c + γ₀) / 2 - γ₀) 0 = fun _ => 0 := by
    funext ω
    simp only [rwRetailProfit, rcRetailerProfit]
    ring
  have hacc : IsRCParticipating P U (rwRetailProfit d (fun _ => γ₀)
      (fun _ => (P.expect d + c + γ₀) / 2) n ((P.expect d + c + γ₀) / 2 - γ₀) 0) := by
    rw [hz]
    unfold IsRCParticipating
    rw [rc_expect_const]
  refine ⟨hacc, fun w' A' p₀' h' => ?_⟩
  have hr := mul_nonneg hn'.le (rw_concave_mean P hU hmono _ h')
  rw [rw_manuf_split P d (fun _ => γ₀) _ hn, rw_manuf_split P d (fun _ => γ₀) _ hn, hz,
    rc_expect_const, mul_zero,
    sub_zero, rw_rpm_total P d _ c p₀', rc_expect_const]
  nlinarith [sq_nonneg (p₀' - (P.expect d + c + γ₀) / 2)]

/-- **Footnote 48, welfare, demand uncertainty only** (Tirole, p. 192), every concave strictly
increasing `U`: if `γ ≡ γ₀`, every optimal RPM contract fixes `p₀ = (dᵉ + c + γ₀)/2`, leaves the
retailers zero expected profit, and gives exactly the welfare of competition (so welfare is
weakly higher under competition; the gap `var γ/2` vanishes). -/
theorem footnote_4_48_welfare_demandOnly {P : RCDist Ω} {U : ℝ → ℝ}
    (hU : ConcaveOn ℝ Set.univ U) (hmono : StrictMono U) {d : Ω → ℝ} {n : ℕ} (hn : 0 < n)
    {c γ₀ wC AC w A p₀ : ℝ}
    (hC : IsRWCompOptimal (IsRCParticipating P U) P d (fun _ => γ₀) n c wC AC)
    (hR : IsRWRPMOptimal (IsRCParticipating P U) P d (fun _ => γ₀) n c w A p₀) :
    p₀ = (P.expect d + c + γ₀) / 2 ∧
    P.expect (rwRetailProfit d (fun _ => γ₀) (fun _ => p₀) n w A) = 0 ∧
    rwAggWelfare P d (fun _ => p₀) (rwManufProfit P d (fun _ => p₀) n c w A) =
      rwAggWelfare P d (rwCompPrices (fun _ => γ₀) wC)
        (rwManufProfit P d (rwCompPrices (fun _ => γ₀) wC) n c wC AC) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hO := rw_rpm_optimal_demandOnly P hU hmono d hn c γ₀
  have h1 := hR.2 _ _ _ hO.1
  have hr0 := rw_concave_mean P hU hmono _ hR.1
  have hz : rwRetailProfit d (fun _ => γ₀) (fun _ => (P.expect d + c + γ₀) / 2) n
      ((P.expect d + c + γ₀) / 2 - γ₀) 0 = fun _ => 0 := by
    funext ω
    simp only [rwRetailProfit, rcRetailerProfit]
    ring
  rw [rw_manuf_split P d (fun _ => γ₀) _ hn, rw_manuf_split P d (fun _ => γ₀) _ hn, hz,
    rc_expect_const, mul_zero,
    sub_zero, rw_rpm_total P d _ c p₀, rc_expect_const] at h1
  have hnr := mul_nonneg hn'.le hr0
  have hsq : (p₀ - (P.expect d + c + γ₀) / 2) ^ 2 ≤ 0 := by linarith
  have hp := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  have hEr : P.expect (rwRetailProfit d (fun _ => γ₀) (fun _ => p₀) n w A) = 0 := by
    have : (n : ℝ) * P.expect (rwRetailProfit d (fun _ => γ₀) (fun _ => p₀) n w A) ≤ 0 := by
      linarith [sq_nonneg (p₀ - (P.expect d + c + γ₀) / 2)]
    have h2 := le_antisymm (nonpos_of_mul_nonpos_right this hn') hr0
    exact h2
  have hgap := footnote_4_48_welfare_gap hn (rw_concave_comp_iff P hmono d _ n) hC w A p₀
  have hvγ : rwVar P (fun _ => γ₀) = 0 := by
    simp only [rwVar, rc_expect_const, sub_self]
    norm_num
  rw [hvγ, hEr, rc_expect_const, show p₀ - (P.expect d + c + γ₀) / 2 = 0 by linarith] at hgap
  refine ⟨by linarith, hEr, by linarith⟩

end TIO.VerticalControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Market foreclosure: contracts as barriers to entry (Aghion-Bolton)

Tirole, §4.6.2 "Market Foreclosure", pp. 193-198: §4.6.2.1 (generalities, verbal) and §4.6.2.2
"Contracts as Barriers to Entry" (Aghion and Bolton 1987), with footnotes 60-62.

**Model.** An incumbent seller with unit cost `1/2` and a buyer with unit demand and valuation
`1`; after contracting, an entrant appears with cost `c` uniformly distributed on `[0, 1]`,
known only to the entrant. Expectations over `c` are the real integrals `∫₀¹ g(c) dc`
(`fcUnifExp`); `fcProb` is the probability of an event and `fcCdf t = max 0 (min t 1)` the
uniform cdf. A contract is a price `P` and liquidated damages `d`; the buyer accepts an
entrant's offer `q` iff `q + d ≤ P` (`fcEntrantProfit`). In the continuation the entrant offers
`P − d` iff `c < P − d`; the realised payment of the buyer, the incumbent's and the entrant's
profits are `fcBuyerPay`, `fcIncProfit`, `fcEntProfit`. Without a contract, entry and Bertrand
competition (`fcBertEntrant`, `fcBertIncumbent`, `IsFCBertrandNash`) give price `1/2` when
`c < 1/2`, otherwise the incumbent's monopoly price `1` (`fcMonopolyProfit`).

**Results.**
* `claim_4_6_2_a`: the integrated structure's expected cost of offering `p` to the entrant is
  `p Prob(c ≤ p) + ½ Prob(c > p) = p² + (1 − p)/2` on `[0, 1]`, uniquely minimised over all real
  `p` at `p = 1/4` (value `7/16`); `claim_4_6_2_a_strict`: acceptance iff `c < p` gives the
  same cost.
* `claim_4_6_2_b`: for `c ∈ (1/4, 1/2)` the incumbent supplies although `c < 1/2`; the social
  production cost is `13/32` against the efficient `3/8`.
* `fc_entrant_best`, `claim_4_6_2_c`: under the contract `(3/4, 1/2)` the buyer accepts iff the
  offer is at most `1/4`; the entrant offers exactly `1/4` iff `c < 1/4`; same allocation (up to
  the null event `c = 1/4`) and expected joint profit `1 − 7/16` as the integrated structure.
* `claim_4_6_2_d`: Bertrand price `1/2` after entry, monopoly price `1`, expected price `3/4`.
* `claim_4_6_2_e`: with the contract the buyer pays `3/4` whatever `c`, the same in expectation
  as without; `footnote_4_60`: integrated surplus `9/16`, incumbent's profit `5/16`, buyer `1/4`,
  entrant `1/32`, and no acceptable contract gives the incumbent more than `5/16`.
* `claim_4_6_2_f`: entry probability `1/4` against the efficient `1/2`; the threshold `1/2`
  uniquely minimises social cost, while among ALL contracts `(P, d)` the incumbent-buyer pair's
  expected payoff is maximised iff `P − d = 1/4`, and the incumbent's best contract that the
  buyer accepts is uniquely `(3/4, 1/2)`.
* `claim_4_6_2_g`: with a fixed entry cost `F > 1`, supplying one buyer is never profitable and
  the incumbent's monopoly price is `1`.

**Departures.** The post-entry Bertrand game is modelled directly (unit demand is
discontinuous, so MWG's Exercise 12.C.4(a) does not apply); ties go to the low-cost entrant and
the selection "the incumbent does not price below cost" pins down the price `1/2`. At `c = 1/4`
the indifferent entrant is taken not to offer, as in the book. Contracts in `claim_4_6_2_f`
range over all real `(P, d)`; the buyer's contract payoff `1 − P` is compared with his
no-contract expected payoff `1/4`.
-/

namespace TIO.VerticalControl

/-- Expectation over the entrant's cost `c ∼ U[0, 1]` (Tirole, §4.6.2.2, p. 196):
`E g = ∫₀¹ g(c) dc`. -/
noncomputable def fcUnifExp (g : ℝ → ℝ) : ℝ := ∫ c in (0 : ℝ)..1, g c

/-- Probability of an event `E` under `c ∼ U[0, 1]` (Tirole, §4.6.2.2, p. 196). -/
noncomputable def fcProb (E : ℝ → Prop) [DecidablePred E] : ℝ :=
  fcUnifExp (fun c => if E c then 1 else 0)

/-- The uniform cdf on `[0, 1]`, `F(t) = max 0 (min t 1)`. -/
noncomputable def fcCdf (t : ℝ) : ℝ := max 0 (min t 1)

theorem fcCdf_of_nonpos {t : ℝ} (ht : t ≤ 0) : fcCdf t = 0 := by
  unfold fcCdf; exact max_eq_left (le_trans (min_le_left _ _) ht)

theorem fcCdf_of_one_le {t : ℝ} (ht : 1 ≤ t) : fcCdf t = 1 := by
  unfold fcCdf; rw [min_eq_right ht]; norm_num

theorem fcCdf_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : fcCdf t = t := by
  unfold fcCdf; rw [min_eq_left h1, max_eq_right h0]

/-- Splitting the uniform expectation of a function that switches from `f` to `g` at `t`. -/
theorem fc_unifExp_split {E : ℝ → Prop} [DecidablePred E] {f g : ℝ → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hf : Continuous f) (hg : Continuous g)
    (hlt : ∀ c, c < t → E c) (hgt : ∀ c, t < c → ¬ E c) :
    fcUnifExp (fun c => if E c then f c else g c) =
      (∫ c in (0 : ℝ)..t, f c) + ∫ c in t..1, g c := by
  have h1 : Set.EqOn f (fun c => if E c then f c else g c) (Set.Ioo 0 t) := fun c hc => by
    simp only [hlt c hc.2, ↓reduceIte]
  have h2 : Set.EqOn g (fun c => if E c then f c else g c) (Set.Ioo t 1) := fun c hc => by
    simp only [hgt c hc.1, ↓reduceIte]
  have i1 : IntervalIntegrable (fun c => if E c then f c else g c) MeasureTheory.volume 0 t :=
    (hf.intervalIntegrable 0 t).congr_uIoo (by rwa [Set.uIoo_of_le ht0])
  have i2 : IntervalIntegrable (fun c => if E c then f c else g c) MeasureTheory.volume t 1 :=
    (hg.intervalIntegrable t 1).congr_uIoo (by rwa [Set.uIoo_of_le ht1])
  unfold fcUnifExp
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le ht0 h1.symm,
    intervalIntegral.integral_congr_Ioo_of_le ht1 h2.symm]

/-- Uniform expectation of a two-valued function switching at an arbitrary real `t`:
`a F(t) + b (1 − F(t))`. -/
theorem fc_exp_ite {E : ℝ → Prop} [DecidablePred E] {t : ℝ} (a b : ℝ)
    (hlt : ∀ c, c < t → E c) (hgt : ∀ c, t < c → ¬ E c) :
    fcUnifExp (fun c => if E c then a else b) = a * fcCdf t + b * (1 - fcCdf t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [fcCdf_of_nonpos ht]
    unfold fcUnifExp
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => b) (fun c hc => by
      simp only [hgt c (by linarith [hc.1]), ↓reduceIte])]
    simp
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [fcCdf_of_one_le ht1]
    unfold fcUnifExp
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one (g := fun _ => a) (fun c hc => by
      simp only [hlt c (by linarith [hc.2]), ↓reduceIte])]
    simp
  · rw [fcCdf_of_mem ht.le ht1.le,
      fc_unifExp_split (f := fun _ => a) (g := fun _ => b) ht.le ht1.le continuous_const
        continuous_const hlt hgt]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- `Prob(c ≤ p) = F(p)`, `Prob(c < p) = F(p)` and `Prob(c > p) = 1 − F(p)` for `c ∼ U[0, 1]`
(Tirole, §4.6.2.2, p. 196). -/
theorem fc_prob (p : ℝ) :
    fcProb (fun c => c ≤ p) = fcCdf p ∧ fcProb (fun c => c < p) = fcCdf p ∧
      fcProb (fun c => p < c) = 1 - fcCdf p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fcProb
    rw [fc_exp_ite (t := p) 1 0 (fun c h => h.le) (fun c h => not_le.mpr h)]; ring
  · unfold fcProb
    rw [fc_exp_ite (t := p) 1 0 (fun c h => h) (fun c h => not_lt.mpr h.le)]; ring
  · unfold fcProb
    have hfun : (fun c : ℝ => if p < c then (1 : ℝ) else 0) =
        fun c => if c ≤ p then 0 else 1 := by
      funext c
      by_cases h : c ≤ p
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
    rw [hfun, fc_exp_ite (t := p) 0 1 (fun c h => h.le) (fun c h => not_le.mpr h)]; ring

/-! ## The integrated structure -/

/-- The incumbent-buyer structure's expected procurement cost when it offers the price `p` to
the entrant, who accepts iff `c ≤ p`, the incumbent producing at `1/2` otherwise (Tirole,
§4.6.2.2, p. 196). -/
noncomputable def fcIntegratedCost (p : ℝ) : ℝ :=
  fcUnifExp (fun c => if c ≤ p then p else 1 / 2)

theorem fcIntegratedCost_cdf (p : ℝ) :
    fcIntegratedCost p = p * fcCdf p + 1 / 2 * (1 - fcCdf p) :=
  fc_exp_ite p (1 / 2) (fun _ h => h.le) (fun _ h => not_le.mpr h)

theorem fcIntegratedCost_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    fcIntegratedCost p = p ^ 2 + (1 - p) / 2 := by
  rw [fcIntegratedCost_cdf, fcCdf_of_mem h0 h1]; ring

/-- The cost `p² + (1 − p)/2` exceeds its minimum `7/16` by `(p − 1/4)²` on `[0, 1]`, and by
more outside. -/
theorem fcIntegratedCost_ge (p : ℝ) :
    7 / 16 + (if 0 ≤ p ∧ p ≤ 1 then (p - 1 / 4) ^ 2 else 1 / 16) ≤ fcIntegratedCost p := by
  rw [fcIntegratedCost_cdf]
  rcases le_or_gt p 0 with h | h
  · have hn : ¬ (0 ≤ p ∧ p ≤ 1) ∨ p = 0 := by
      rcases eq_or_lt_of_le h with h' | h'
      · exact Or.inr h'
      · exact Or.inl fun hh => absurd hh.1 (not_le.mpr h')
    rw [fcCdf_of_nonpos h]
    rcases hn with hn | hn
    · simp only [hn, ↓reduceIte]; norm_num
    · subst hn; norm_num
  rcases le_or_gt 1 p with h1 | h1
  · rw [fcCdf_of_one_le h1]
    split_ifs with hh
    · have : p = 1 := le_antisymm hh.2 h1
      subst this; norm_num
    · linarith
  · rw [fcCdf_of_mem h.le h1.le]
    simp only [h.le, h1.le, and_self, ↓reduceIte]
    nlinarith [sq_nonneg (p - 1 / 4)]

/-- **Claim** (Tirole, §4.6.2.2, p. 196). The integrated incumbent-buyer structure minimises
`p Prob(c ≤ p) + ½ Prob(c > p) = p² + ½(1 − p)` (on `[0, 1]`); over all real offers `p` the
unique minimiser is `p = 1/4`, with expected cost `7/16`. -/
theorem claim_4_6_2_a :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      fcIntegratedCost p = p * fcProb (fun c => c ≤ p) + 1 / 2 * fcProb (fun c => p < c) ∧
      fcIntegratedCost p = p ^ 2 + 1 / 2 * (1 - p)) ∧
    fcIntegratedCost (1 / 4) = 7 / 16 ∧
    ∀ p : ℝ, fcIntegratedCost (1 / 4) ≤ fcIntegratedCost p ∧
      (fcIntegratedCost p = fcIntegratedCost (1 / 4) → p = 1 / 4) := by
  have h14 : fcIntegratedCost (1 / 4) = 7 / 16 := by
    rw [fcIntegratedCost_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨fun p h0 h1 => ⟨?_, ?_⟩, h14, fun p => ⟨?_, fun hp => ?_⟩⟩
  · obtain ⟨ha, -, hc⟩ := fc_prob p
    rw [ha, hc, fcIntegratedCost_cdf]
  · rw [fcIntegratedCost_eq h0 h1]; ring
  · have := fcIntegratedCost_ge p
    rw [h14]
    split_ifs at this <;> nlinarith [sq_nonneg (p - 1 / 4)]
  · have := fcIntegratedCost_ge p
    rw [hp, h14] at this
    split_ifs at this
    · nlinarith [sq_nonneg (p - 1 / 4)]
    · linarith

/-- **Claim** (Tirole, §4.6.2.2, p. 196). The text says the offer is accepted iff it EXCEEDS
`c`; the displayed formula uses `c ≤ p`. On `[0, 1]` both give the same expected cost. -/
theorem claim_4_6_2_a_strict {p : ℝ} :
    fcUnifExp (fun c => if c < p then p else 1 / 2) = fcIntegratedCost p := by
  rw [fcIntegratedCost_cdf]
  exact fc_exp_ite p (1 / 2) (fun _ h => h) (fun _ h => not_lt.mpr h.le)

/-- Social (resource) production cost when the entrant produces iff `c < t`:
`E[c 1{c < t} + ½ 1{c ≥ t}]` (Tirole, §4.6.2.2, pp. 196-197). -/
noncomputable def fcSocialCost (t : ℝ) : ℝ := fcUnifExp (fun c => if c < t then c else 1 / 2)

theorem fcSocialCost_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    fcSocialCost t = t ^ 2 / 2 + (1 - t) / 2 := by
  unfold fcSocialCost
  rw [fc_unifExp_split (f := fun c => c) (g := fun _ => 1 / 2) h0 h1 continuous_id
    continuous_const (fun _ h => h) (fun _ h => not_lt.mpr h.le)]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Claim** (Tirole, §4.6.2.2, p. 196). The integrated structure's offer `1/4` yields an
inefficient production structure: when `c ∈ (1/4, 1/2)` the entrant's offer is refused and the
incumbent supplies at cost `1/2 > c`; the social production cost is `13/32`, above the efficient
`E min(c, 1/2) = 3/8`. -/
theorem claim_4_6_2_b :
    (∀ c : ℝ, 1 / 4 < c → c < 1 / 2 → ¬ (c ≤ 1 / 4) ∧ c < 1 / 2) ∧
    fcSocialCost (1 / 4) = 13 / 32 ∧ fcSocialCost (1 / 2) = 3 / 8 ∧
    fcUnifExp (fun c => min c (1 / 2)) = 3 / 8 := by
  refine ⟨fun c h1 h2 => ⟨not_le.mpr h1, h2⟩, ?_, ?_, ?_⟩
  · rw [fcSocialCost_eq (by norm_num) (by norm_num)]; norm_num
  · rw [fcSocialCost_eq (by norm_num) (by norm_num)]; norm_num
  · have hfun : (fun c : ℝ => min c (1 / 2)) = fun c => if c ≤ 1 / 2 then c else 1 / 2 := by
      funext c
      by_cases h : c ≤ 1 / 2
      · simp only [h, ↓reduceIte, min_eq_left]
      · simp only [h, ↓reduceIte]; exact min_eq_right (not_le.mp h).le
    rw [hfun, fc_unifExp_split (f := fun c => c) (g := fun _ => 1 / 2) (by norm_num)
      (by norm_num) continuous_id continuous_const (fun _ h => h.le) (fun _ h => not_le.mpr h)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-! ## The exclusionary contract -/

/-- The entrant's profit from a take-it-or-leave-it offer `q` to a buyer bound by the contract
`(P, d)` (price `P`, liquidated damages `d`): the buyer accepts iff `q + d ≤ P` (Tirole,
§4.6.2.2, pp. 196-197). A refused offer, or no offer, earns `0`. -/
noncomputable def fcEntrantProfit (P d c q : ℝ) : ℝ := if q + d ≤ P then q - c else 0

/-- The entrant's best offer under any contract `(P, d)`, threshold `t = P − d`: if `c < t`
the offer `t` is the unique best offer and is profitable; if `c ≥ t` no offer is profitable,
and if `c > t` every accepted offer loses money (Tirole, §4.6.2.2, p. 197). -/
theorem fc_entrant_best (P d c : ℝ) :
    (c < P - d → (∀ q, fcEntrantProfit P d c q ≤ fcEntrantProfit P d c (P - d)) ∧
      0 < fcEntrantProfit P d c (P - d) ∧
      ∀ q, fcEntrantProfit P d c q = fcEntrantProfit P d c (P - d) → q = P - d) ∧
    (P - d ≤ c → ∀ q, fcEntrantProfit P d c q ≤ 0) ∧
    (P - d < c → ∀ q, q + d ≤ P → fcEntrantProfit P d c q < 0) := by
  have hself : fcEntrantProfit P d c (P - d) = P - d - c := by
    unfold fcEntrantProfit; simp only [sub_add_cancel, le_refl, ↓reduceIte]
  refine ⟨fun hc => ⟨fun q => ?_, ?_, fun q hq => ?_⟩, fun hc q => ?_, fun hc q hq => ?_⟩
  · rw [hself]; unfold fcEntrantProfit; split_ifs <;> linarith
  · rw [hself]; linarith
  · rw [hself] at hq; unfold fcEntrantProfit at hq; split_ifs at hq <;> linarith
  · unfold fcEntrantProfit; split_ifs <;> linarith
  · unfold fcEntrantProfit; simp only [hq, ↓reduceIte]; linarith

/-- The buyer's realised payment under the contract `(P, d)` when the entrant offers `P − d`
iff `c < P − d` (Tirole, §4.6.2.2, p. 197): the entrant's price plus damages, or `P`. -/
noncomputable def fcBuyerPay (P d c : ℝ) : ℝ := if c < P - d then (P - d) + d else P

/-- The incumbent's realised profit under the contract `(P, d)`: damages `d` on entry,
otherwise `P − 1/2` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcIncProfit (P d c : ℝ) : ℝ := if c < P - d then d else P - 1 / 2

/-- The entrant's realised profit under the contract `(P, d)` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcEntProfit (P d c : ℝ) : ℝ := if c < P - d then (P - d) - c else 0

/-- The buyer pays `P` whatever `c`. -/
theorem fcBuyerPay_eq (P d c : ℝ) : fcBuyerPay P d c = P := by
  unfold fcBuyerPay; split_ifs <;> ring

/-- Expected joint payoff of the incumbent-buyer pair under ANY contract `(P, d)` equals the
integrated structure's surplus `1 − fcIntegratedCost (P − d)`. -/
theorem fc_pair_exp (P d : ℝ) :
    fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
      1 - fcIntegratedCost (P - d) := by
  have hfun : (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
      fun c => if c < P - d then 1 - P + d else 1 / 2 := by
    funext c; unfold fcBuyerPay fcIncProfit; split_ifs <;> ring
  rw [hfun, fc_exp_ite (t := P - d) (1 - P + d) (1 / 2) (fun _ h => h)
    (fun _ h => not_lt.mpr h.le), fcIntegratedCost_cdf]
  ring

/-- Expected profit of the incumbent under the contract `(P, d)`. -/
theorem fc_inc_exp (P d : ℝ) :
    fcUnifExp (fcIncProfit P d) = d * fcCdf (P - d) + (P - 1 / 2) * (1 - fcCdf (P - d)) :=
  fc_exp_ite d (P - 1 / 2) (fun _ h => h) (fun _ h => not_lt.mpr h.le)

/-- **Claim** (Tirole, §4.6.2.2, pp. 196-197). Under the contract "price `3/4`, damages `1/2`"
the buyer accepts the entrant's offer iff it does not exceed `3/4 − 1/2 = 1/4`; the
profit-maximising entrant offers exactly `1/4` iff `c < 1/4` (no profitable offer otherwise);
the allocation is that of the integrated structure (entry iff `c < 1/4` vs `c ≤ 1/4`, the same
probability) and the vertical structure's expected joint profit is the integrated one,
`1 − 7/16`. -/
theorem claim_4_6_2_c :
    (∀ q : ℝ, q + 1 / 2 ≤ 3 / 4 ↔ q ≤ 1 / 4) ∧
    (∀ c : ℝ, c < 1 / 4 →
      (∀ q, fcEntrantProfit (3 / 4) (1 / 2) c q ≤ fcEntrantProfit (3 / 4) (1 / 2) c (1 / 4)) ∧
      0 < fcEntrantProfit (3 / 4) (1 / 2) c (1 / 4) ∧
      ∀ q, fcEntrantProfit (3 / 4) (1 / 2) c q = fcEntrantProfit (3 / 4) (1 / 2) c (1 / 4) →
        q = 1 / 4) ∧
    (∀ c : ℝ, 1 / 4 ≤ c → ∀ q, fcEntrantProfit (3 / 4) (1 / 2) c q ≤ 0) ∧
    fcProb (fun c => c < 1 / 4) = fcProb (fun c => c ≤ 1 / 4) ∧
    fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c + fcIncProfit (3 / 4) (1 / 2) c) =
      1 - fcIntegratedCost (1 / 4) ∧
    1 - fcIntegratedCost (1 / 4) = 9 / 16 := by
  have ht : (3 / 4 : ℝ) - 1 / 2 = 1 / 4 := by norm_num
  have hlow := fun c => (fc_entrant_best (3 / 4) (1 / 2) c).1
  have hhigh := fun c => (fc_entrant_best (3 / 4) (1 / 2) c).2.1
  refine ⟨fun q => ⟨fun h => by linarith, fun h => by linarith⟩, fun c hc => ?_,
    fun c hc => ?_, ?_, ?_, ?_⟩
  · have := (hlow c) (by rw [ht]; exact hc)
    rw [ht] at this; exact this
  · exact (hhigh c) (by rw [ht]; exact hc)
  · rw [(fc_prob (1 / 4)).1, (fc_prob (1 / 4)).2.1]
  · rw [fc_pair_exp, ht]
  · rw [(claim_4_6_2_a).2.1]; norm_num

/-! ## No contract: Bertrand competition or monopoly -/

/-- The entrant's profit in post-entry price competition for the unit-demand buyer: it sells
iff its price is at most the incumbent's (ties to the low-cost entrant) and at most the
valuation `1` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcBertEntrant (c pE pI : ℝ) : ℝ := if pE ≤ pI ∧ pE ≤ 1 then pE - c else 0

/-- The incumbent's profit (cost `1/2`) in post-entry price competition. -/
noncomputable def fcBertIncumbent (pE pI : ℝ) : ℝ := if pI < pE ∧ pI ≤ 1 then pI - 1 / 2 else 0

/-- Pure-strategy Nash equilibrium `(pE, pI)` of the post-entry price game. -/
def IsFCBertrandNash (c pE pI : ℝ) : Prop :=
  (∀ q, fcBertEntrant c q pI ≤ fcBertEntrant c pE pI) ∧
    ∀ q, fcBertIncumbent pE q ≤ fcBertIncumbent pE pI

/-- The incumbent's profit as a monopolist (no entry): the buyer buys iff `p ≤ 1`. -/
noncomputable def fcMonopolyProfit (p : ℝ) : ℝ := if p ≤ 1 then p - 1 / 2 else 0

/-- The price paid by a buyer who signs no contract: Bertrand price `1/2` if `c < 1/2`,
otherwise the monopoly price `1` (Tirole, §4.6.2.2, p. 197). -/
noncomputable def fcNoContractPrice (c : ℝ) : ℝ := if c < 1 / 2 then 1 / 2 else 1

/-- **Claim** (Tirole, §4.6.2.2, p. 197). Without a contract: if `c < 1/2` the entrant enters
and Bertrand competition drives the price to `1/2` (`(1/2, 1/2)` is an equilibrium, and in every
equilibrium in which the incumbent does not price below cost the entrant sells at `1/2`); if
`c ≥ 1/2` the incumbent charges the monopoly price `1` (unique maximiser); the expected price
is `Prob(c < ½)·½ + Prob(c ≥ ½)·1 = 3/4`. -/
theorem claim_4_6_2_d :
    (∀ c : ℝ, c < 1 / 2 → IsFCBertrandNash c (1 / 2) (1 / 2) ∧
      ∀ pE pI, IsFCBertrandNash c pE pI → 1 / 2 ≤ pI →
        pE = 1 / 2 ∧ pE ≤ pI ∧ pE ≤ 1) ∧
    (∀ p : ℝ, fcMonopolyProfit p ≤ fcMonopolyProfit 1 ∧
      (fcMonopolyProfit p = fcMonopolyProfit 1 → p = 1)) ∧
    fcUnifExp fcNoContractPrice =
      fcProb (fun c => c < 1 / 2) * (1 / 2) + fcProb (fun c => 1 / 2 ≤ c) * 1 ∧
    fcUnifExp fcNoContractPrice = 3 / 4 := by
  have hF : fcCdf (1 / 2) = 1 / 2 := fcCdf_of_mem (by norm_num) (by norm_num)
  have hE : fcUnifExp fcNoContractPrice = 3 / 4 := by
    unfold fcNoContractPrice
    rw [fc_exp_ite (t := 1 / 2) (1 / 2) 1 (fun _ h => h) (fun _ h => not_lt.mpr h.le), hF]
    norm_num
  refine ⟨fun c hc => ⟨⟨fun q => ?_, fun q => ?_⟩, fun pE pI hN hpI => ?_⟩,
    fun p => ⟨?_, fun hp => ?_⟩, ?_, hE⟩
  · unfold fcBertEntrant
    simp only [le_refl, true_and, show (1 / 2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    split_ifs with h
    · linarith [h.1]
    · linarith
  · unfold fcBertIncumbent
    simp only [lt_self_iff_false, false_and, ↓reduceIte]
    split_ifs with h
    · linarith [h.1]
    · linarith
  · obtain ⟨hNE, hNI⟩ := hN
    set m := min pI 1 with hm
    have hm1 : m ≤ pI := min_le_left _ _
    have hm2 : m ≤ 1 := min_le_right _ _
    have hm3 : 1 / 2 ≤ m := le_min hpI (by norm_num)
    have hdev := hNE m
    have hdevv : fcBertEntrant c m pI = m - c := by
      unfold fcBertEntrant; simp only [hm1, hm2, and_self, ↓reduceIte]
    rw [hdevv] at hdev
    unfold fcBertEntrant at hdev
    split_ifs at hdev with hs
    swap
    · linarith
    have hpE : pE = m := le_antisymm (le_min hs.1 hs.2) (by linarith)
    refine ⟨le_antisymm ?_ (by linarith), hs.1, hs.2⟩
    by_contra hgt'
    have hgt : 1 / 2 < pE := not_le.mp hgt'
    have hdevI := hNI ((1 / 2 + pE) / 2)
    unfold fcBertIncumbent at hdevI
    simp only [show ¬ (pI < pE) from not_lt.mpr hs.1, false_and, ↓reduceIte,
      show (1 / 2 + pE) / 2 < pE by linarith, show (1 / 2 + pE) / 2 ≤ 1 by linarith [hs.2],
      and_self] at hdevI
    linarith
  · unfold fcMonopolyProfit; norm_num; split_ifs <;> linarith
  · unfold fcMonopolyProfit at hp; norm_num at hp; split_ifs at hp <;> linarith
  · have hfun : (fun c : ℝ => if 1 / 2 ≤ c then (1 : ℝ) else 0) =
        fun c => if c < 1 / 2 then 0 else 1 := by
      funext c
      by_cases h : c < 1 / 2
      · simp only [h, not_le.mpr h, ↓reduceIte]
      · simp only [h, not_lt.mp h, ↓reduceIte]
    unfold fcProb
    rw [hfun, fc_exp_ite (t := 1 / 2) 1 0 (fun _ h => h) (fun _ h => not_lt.mpr h.le),
      fc_exp_ite (t := 1 / 2) 0 1 (fun _ h => h) (fun _ h => not_lt.mpr h.le), hF, hE]
    norm_num

/-- **Claim** (Tirole, §4.6.2.2, p. 197). Accepting the contract `(3/4, 1/2)` the buyer pays
`3/4` whatever `c` once the penalty for breach is included (`1/4 + 1/2` on entry, `3/4`
otherwise), exactly his expected payment `3/4` without the contract: he (weakly) accepts the
exclusionary contract. -/
theorem claim_4_6_2_e :
    (∀ c : ℝ, c < 1 / 4 → fcBuyerPay (3 / 4) (1 / 2) c = 1 / 4 + 1 / 2) ∧
    (∀ c : ℝ, fcBuyerPay (3 / 4) (1 / 2) c = 3 / 4) ∧
    fcUnifExp (fcBuyerPay (3 / 4) (1 / 2)) = fcUnifExp fcNoContractPrice ∧
    1 - fcUnifExp fcNoContractPrice ≤ 1 - fcUnifExp (fcBuyerPay (3 / 4) (1 / 2)) := by
  have hc : ∀ c : ℝ, fcBuyerPay (3 / 4) (1 / 2) c = 3 / 4 := fun c => fcBuyerPay_eq _ _ c
  have hexp : fcUnifExp (fcBuyerPay (3 / 4) (1 / 2)) = 3 / 4 := by
    unfold fcUnifExp; simp only [hc, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  refine ⟨fun c h => ?_, hc, ?_, ?_⟩
  · unfold fcBuyerPay; simp only [show c < (3 : ℝ) / 4 - 1 / 2 by linarith, ↓reduceIte]; norm_num
  · rw [hexp, claim_4_6_2_d.2.2.2]
  · rw [hexp, claim_4_6_2_d.2.2.2]

/-- **Footnote 60** (Tirole, p. 197). Even with all the bargaining power vis-à-vis the buyer,
the incumbent cannot obtain the integrated structure's whole profit `9/16`: under `(3/4, 1/2)`
his expected profit is only `5/16 = 9/16 − 1/4`, because the buyer can get `1/4` by rejecting
(the entrant gets `1/32`); and no contract the buyer accepts gives the incumbent more. -/
theorem footnote_4_60 :
    1 - fcIntegratedCost (1 / 4) = 9 / 16 ∧
    1 - fcUnifExp fcNoContractPrice = 1 / 4 ∧
    fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) = 5 / 16 ∧
    fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) =
      (1 - fcIntegratedCost (1 / 4)) - (1 - fcUnifExp fcNoContractPrice) ∧
    fcUnifExp (fcEntProfit (3 / 4) (1 / 2)) = 1 / 32 ∧
    ∀ P d : ℝ, 1 - fcUnifExp fcNoContractPrice ≤ 1 - P →
      fcUnifExp (fcIncProfit P d) ≤ 5 / 16 := by
  have h9 : 1 - fcIntegratedCost (1 / 4) = 9 / 16 := claim_4_6_2_c.2.2.2.2.2
  have h3 := claim_4_6_2_d.2.2.2
  have h5 : fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) = 5 / 16 := by
    rw [fc_inc_exp, fcCdf_of_mem (by norm_num) (by norm_num)]; norm_num
  refine ⟨h9, by rw [h3]; norm_num, h5, by rw [h5, h9, h3]; norm_num, ?_, fun P d hP => ?_⟩
  · unfold fcEntProfit
    rw [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
      fc_unifExp_split (f := fun c => 1 / 4 - c) (g := fun _ => 0) (by norm_num)
        (by norm_num) (continuous_const.sub continuous_id) continuous_const (fun _ h => h)
        (fun _ h => not_lt.mpr h.le),
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable (0 : ℝ) (1 / 4))]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · rw [h3] at hP
    have hpair := fc_pair_exp P d
    have hmin := (claim_4_6_2_a.2.2 (P - d)).1
    have hsplit : fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
        (1 - P) + fcUnifExp (fcIncProfit P d) := by
      rw [fc_inc_exp, fc_pair_exp, fcIntegratedCost_cdf]; ring
    linarith

/-- **Claim** (Tirole, §4.6.2.2, p. 197). The contract creates an inefficiently low probability
of entry: `Prob(c < 1/4) = 1/4` against the efficient `Prob(c < 1/2) = 1/2` (the threshold
`1/2` uniquely minimises social production cost among thresholds in `[0, 1]`, and `1/4` costs
strictly more): too much foreclosure. Yet it is the private optimum of the incumbent-buyer
pair: for EVERY contract `(P, d)` their expected joint payoff is at most `9/16`, with equality
iff the entry threshold `P − d` is `1/4`; and the incumbent's best contract among those the
buyer accepts is uniquely `(3/4, 1/2)`, giving `5/16`. -/
theorem claim_4_6_2_f :
    fcProb (fun c => c < 1 / 4) = 1 / 4 ∧ fcProb (fun c => c < 1 / 2) = 1 / 2 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → fcSocialCost (1 / 2) ≤ fcSocialCost t ∧
      (fcSocialCost t = fcSocialCost (1 / 2) → t = 1 / 2)) ∧
    fcSocialCost (1 / 2) < fcSocialCost (1 / 4) ∧
    (∀ P d : ℝ,
      fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) ≤
        fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c + fcIncProfit (3 / 4) (1 / 2) c) ∧
      (fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
        fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c + fcIncProfit (3 / 4) (1 / 2) c)
        ↔ P - d = 1 / 4)) ∧
    ∀ P d : ℝ, 1 - fcUnifExp fcNoContractPrice ≤ 1 - P →
      fcUnifExp (fcIncProfit P d) ≤ fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) ∧
      (fcUnifExp (fcIncProfit P d) = fcUnifExp (fcIncProfit (3 / 4) (1 / 2)) →
        P = 3 / 4 ∧ d = 1 / 2) := by
  have ht : (3 / 4 : ℝ) - 1 / 2 = 1 / 4 := by norm_num
  have hpair34 : fcUnifExp (fun c => 1 - fcBuyerPay (3 / 4) (1 / 2) c +
      fcIncProfit (3 / 4) (1 / 2) c) = 1 - fcIntegratedCost (1 / 4) := by
    rw [fc_pair_exp, ht]
  have hA := claim_4_6_2_a
  obtain ⟨-, -, h5, -, -, hbound⟩ := footnote_4_60
  have h3 := claim_4_6_2_d.2.2.2
  refine ⟨?_, ?_, fun t h0 h1 => ⟨?_, fun h => ?_⟩, ?_, fun P d => ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun P d hP => ⟨by rw [h5]; exact hbound P d hP, fun h => ?_⟩⟩
  · rw [(fc_prob _).2.1, fcCdf_of_mem (by norm_num) (by norm_num)]
  · rw [(fc_prob _).2.1, fcCdf_of_mem (by norm_num) (by norm_num)]
  · rw [fcSocialCost_eq h0 h1, fcSocialCost_eq (by norm_num) (by norm_num)]
    nlinarith [sq_nonneg (t - 1 / 2)]
  · rw [fcSocialCost_eq h0 h1, fcSocialCost_eq (by norm_num) (by norm_num)] at h
    nlinarith [sq_nonneg (t - 1 / 2)]
  · rw [fcSocialCost_eq (by norm_num) (by norm_num),
      fcSocialCost_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [fc_pair_exp, hpair34]; linarith [(hA.2.2 (P - d)).1]
  · rw [fc_pair_exp, hpair34] at h
    exact (hA.2.2 (P - d)).2 (by linarith)
  · rw [fc_pair_exp, hpair34, h]
  · rw [h5] at h
    rw [h3] at hP
    have hpair := fc_pair_exp P d
    have hmin := (hA.2.2 (P - d)).1
    have hsplit : fcUnifExp (fun c => 1 - fcBuyerPay P d c + fcIncProfit P d c) =
        (1 - P) + fcUnifExp (fcIncProfit P d) := by
      rw [fc_inc_exp, fc_pair_exp, fcIntegratedCost_cdf]; ring
    have h14 : fcIntegratedCost (1 / 4) = 7 / 16 := hA.2.1
    have hP34 : P = 3 / 4 := by linarith
    have hcost : fcIntegratedCost (P - d) = fcIntegratedCost (1 / 4) := by linarith
    have hpd := (hA.2.2 (P - d)).2 hcost
    exact ⟨hP34, by linarith⟩

/-- **Claim** (Tirole, §4.6.2.2, p. 197), precise small version of the many-buyers remark: if
the entrant's fixed cost `F` exceeds `1`, supplying a single uncommitted buyer is never
profitable (any price the buyer pays is at most his valuation `1`), so that buyer has no threat
to turn to the entrant and the incumbent obtains the natural-monopoly price `1`. -/
theorem claim_4_6_2_g {F : ℝ} (hF : 1 < F) :
    (∀ c q : ℝ, 0 ≤ c → q ≤ 1 → q - c - F < 0) ∧
    ∀ p : ℝ, fcMonopolyProfit p ≤ fcMonopolyProfit 1 ∧
      (fcMonopolyProfit p = fcMonopolyProfit 1 → p = 1) :=
  ⟨fun _ _ hc hq => by linarith, claim_4_6_2_d.2.1⟩

end TIO.VerticalControl

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Review Exercise 19 (first tag [4]): exclusive territories in interbrand competition

Tirole, Review Exercises, pp. 465-466, Exercise 19 [4, 7, 8] (Rey and Stiglitz 1986). Two
manufacturers `i = 1, 2` with unit cost `c` sell imperfect substitutes with symmetric demands
`q_i = D(p_i, p_j)` (`D` is brand 1's demand, own price first). Symmetric two-player games are
MWG normal forms (`rsGame`, payoff `F(s_i, s_j)`), and Nash equilibrium is MWG's
`IsNashEquilibrium` (Ch 8); `rs_nash_symm_iff` reduces a symmetric profile to `F(t, a) ≤ F(a, a)`.

* (i) Manufacturers distribute themselves (`rsDirectProfit`): a symmetric Nash equilibrium
  price satisfies `(p − c)/p = 1/ε(p)`, with Ch 1's elasticity `TIO.Monopoly.elasticity`
  (`review_exercise_19_i`); linear instance `q_i = 12 − 2p_i + p_j`, `c = 1`, unique symmetric
  equilibrium `p = 14/3` (`review_exercise_19_i_instance`).
* (ii) Two undifferentiated retailers per brand. Stage 2 is the four-retailer game
  `rsRetailGame`: it is the product of the two intrabrand Bertrand games of MWG
  (`rs_retailGame_nash_iff`), whose unique equilibrium (MWG Proposition 12.C.1, via
  `claim_4_3_5_a_bertrand`) prices brand `i` at `p_{w_i}` with zero retail margin
  (`review_exercise_19_ii_bertrand`). Retailers then net `−A_i`; at stage 1
  (`rsTwoRetailerPayoff`) a symmetric equilibrium has `A_i = 0` and its wholesale price is an
  equilibrium of (i) (`review_exercise_19_ii`), so the retail price obeys (i)'s formula
  (`review_exercise_19_ii_outcome`); instance `review_exercise_19_ii_instance`.
* (iii) One exclusive retailer per brand with stage-2 retail equilibrium prices
  `p_i* = r(p_{w_i}, p_{w_j})` (`IsRSRetailNash`). The fee equals the retailer's stage-2 profit
  and the stage-1 game in wholesale prices has payoff `(p_i* − c) D_i`
  (`review_exercise_19_iii_fee`);
  with explicit differentiability (chain rule through `p_i*`) a symmetric equilibrium satisfies
  `(p − c)/p = 1/(ε − ε̃ m̃/m)` (`review_exercise_19_iii`). At given elasticities the markup
  exceeds (i)'s when `ε̃, m, m̃ > 0` (`review_exercise_19_iii_markup`). Linear instance: retail
  responses `(60 + 8x + 2y)/15`, unique symmetric equilibrium `p_w = 3/2`, fee `49/2`, retail
  price `5`, `m = 4/25`, `m̃ = 1/25` (`review_exercise_19_iii_instance`); retail price and
  manufacturers' profit are higher than in (i)-(ii) (`5 > 14/3`, `28 > 242/9`):
  `review_exercise_19_iii_private` (exclusive territories are privately desirable).

Departures (docs/corrections.md): the book defines only `ε(p) ≡ ε(p, p)`; `ε̃`, `m`, `m̃` are
read at the symmetric point; in (iii) a deviating manufacturer's rival retailer is taken to
carry its brand (acceptance is not re-examined after a deviation), and a retailer rejecting
its contract leaves the manufacturer with zero; the linear instances of (i) and (iii) use
untruncated linear demand, (ii)'s Bertrand stage uses `max(12 − 2p_i + p_j, 0)`; "private
desirability" is proved for the instance; the "comment" on `m, m̃ > 0` and the Ch 8 taxonomy
question are verbal.
-/

namespace TIO.VerticalControl

open Function

/-! ### Symmetric two-player games -/

/-- A symmetric two-player game (Review Exercise 19): player `i`'s payoff is `F(s_i, s_j)`,
`j = i.rev` the other player, as an MWG normal form. -/
def rsGame {S : Type*} (F : S → S → ℝ) :
    MWG.NoncooperativeGames.NormalForm (Fin 2) (fun _ => S) where
  payoff i s := F (s i) (s i.rev)

/-- The other player of `Fin 2` differs from the player. -/
theorem rs_rev_ne (i : Fin 2) : i.rev ≠ i := by
  fin_cases i <;> decide

/-- A symmetric profile `(a, a)` is an MWG Nash equilibrium of `rsGame F` iff `a` is a best
response to itself: `F(t, a) ≤ F(a, a)` for every `t`. -/
theorem rs_nash_symm_iff {S : Type*} (F : S → S → ℝ) (a : S) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame F) (fun _ => a) ↔
      ∀ t, F t a ≤ F a a := by
  constructor
  · intro h t
    have h0 := h 0 t
    change F (update (fun _ => a) 0 t 0) (update (fun _ => a) 0 t (Fin.rev 0)) ≤ F a a at h0
    rwa [update_self, update_of_ne (rs_rev_ne 0)] at h0
  · intro h i t
    change F (update (fun _ => a) i t i) (update (fun _ => a) i t i.rev) ≤ F a a
    rw [update_self, update_of_ne (rs_rev_ne i)]
    exact h t

/-! ### Elasticities -/

/-- The cross-price elasticity `ε̃ = (∂D₁/∂p₂)/(D₁/p₂)` (Review Exercise 19, p. 465), at a point
where `D₁ = q`, `∂D₁/∂p₂ = D₂` and `p₂ = p`. -/
noncomputable def rsCrossElasticity (D₂ q p : ℝ) : ℝ := D₂ * p / q

/-- The elasticity of a retail-price response `(∂p*/∂p_w)/(p*/p_w)` (Review Exercise 19,
p. 466: `m` with `P = ∂p₁*/∂p_{w₁}`, `m̃` with `P = ∂p₁*/∂p_{w₂}`), at retail price `pstar` and
wholesale price `pw`. -/
noncomputable def rsResponseElasticity (P pstar pw : ℝ) : ℝ := P * pw / pstar

/-! ### (i) Manufacturers distribute themselves -/

/-- Manufacturer `i`'s profit `(p_i − c) D(p_i, p_j)` when it distributes its good itself at no
cost (Review Exercise 19 (i)). -/
def rsDirectProfit (c : ℝ) (D : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (x - c) * D x y

/-- **Review Exercise 19 (i)** (Tirole, p. 465). If the manufacturers distribute the good
themselves, then in a symmetric Nash equilibrium `(p, p)` (with `D(·, p)` differentiable at
`p`, positive demand and `p ≠ 0`) the price satisfies `(p − c)/p = 1/ε(p)`. -/
theorem review_exercise_19_i {c p D₁ : ℝ} {D : ℝ → ℝ → ℝ}
    (hN : MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit c D))
      (fun _ => p))
    (hD : HasDerivAt (fun x => D x p) D₁ p) (hq : 0 < D p p) (hp : p ≠ 0) :
    (p - c) / p = 1 / TIO.Monopoly.elasticity D₁ (D p p) p := by
  have hmax := (rs_nash_symm_iff _ _).1 hN
  have hd : HasDerivAt (fun x => rsDirectProfit c D x p) (1 * D p p + (p - c) * D₁) p :=
    ((hasDerivAt_id p).sub_const c).mul hD
  have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) hd
  have hpc : p - c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero, one_mul] at hfoc
    linarith
  have hD1 : D₁ = -D p p / (p - c) := by
    field_simp
    linarith
  unfold TIO.Monopoly.elasticity
  rw [hD1]
  field_simp

/-! ### (ii) Two undifferentiated retailers per brand -/

/-- Brand `j`'s retail price when its two retailers charge `s (j, 0)` and `s (j, 1)`:
consumers buy brand `j` from the cheaper retailer (Review Exercise 19 (ii)). -/
noncomputable def rsBrandPrice (s : Fin 2 × Fin 2 → ℝ) (j : Fin 2) : ℝ := min (s (j, 0)) (s (j, 1))

/-- **The stage-2 retail game** of Review Exercise 19 (ii) (Tirole, p. 465): retailer `(i, k)`
(retailer `k` of brand `i`) pays the wholesale price `w i` and names `s (i, k)`; brand `i`'s two
retailers split brand `i`'s demand `D(p_i, p_j)` as in MWG's Bertrand model, with `p_j` the
rival brand's retail price. The fee `A_i` is sunk and omitted. -/
noncomputable def rsRetailGame (D : ℝ → ℝ → ℝ) (w : Fin 2 → ℝ) :
    MWG.NoncooperativeGames.NormalForm (Fin 2 × Fin 2) (fun _ => ℝ) where
  payoff ik s := MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice s ik.1.rev))
    (w ik.1) (fun k => s (ik.1, k)) ik.2

/-- The four-retailer game is the product of the two intrabrand Bertrand games: a profile is a
Nash equilibrium iff each brand's pair of retail prices is a Nash equilibrium of MWG's Bertrand
duopoly with demand `D(·, p_j)` and cost `p_{w_i}`. -/
theorem rs_retailGame_nash_iff (D : ℝ → ℝ → ℝ) (w : Fin 2 → ℝ) (s : Fin 2 × Fin 2 → ℝ) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame D w) s ↔
      ∀ i, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (MWG.MarketPower.bertrandGame (Fin 2) (fun p => D p (rsBrandPrice s i.rev)) (w i))
        (fun k => s (i, k)) := by
  have hP : ∀ i k t, rsBrandPrice (update s (i, k) t) i.rev = rsBrandPrice s i.rev := by
    intro i k t
    have h0 : ((i.rev, (0 : Fin 2)) : Fin 2 × Fin 2) ≠ (i, k) := fun h =>
      rs_rev_ne i (Prod.ext_iff.1 h).1
    have h1 : ((i.rev, (1 : Fin 2)) : Fin 2 × Fin 2) ≠ (i, k) := fun h =>
      rs_rev_ne i (Prod.ext_iff.1 h).1
    unfold rsBrandPrice
    rw [update_of_ne h0, update_of_ne h1]
  have hU : ∀ i k t, (fun k' => update s (i, k) t (i, k')) = update (fun k' => s (i, k')) k t := by
    intro i k t
    funext k'
    simp only [update_apply, Prod.mk.injEq, true_and]
  constructor
  · intro h i k t
    have h' := h (i, k) t
    change MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice (update s (i, k) t) i.rev))
      (w i) (fun k' => update s (i, k) t (i, k')) k ≤
      MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice s i.rev)) (w i)
        (fun k' => s (i, k')) k at h'
    rw [hP, hU] at h'
    exact h'
  · intro h ik t
    obtain ⟨i, k⟩ := ik
    have h' := h i k t
    change MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice (update s (i, k) t) i.rev))
      (w i) (fun k' => update s (i, k) t (i, k')) k ≤
      MWG.MarketPower.bertrandProfit (fun p => D p (rsBrandPrice s i.rev)) (w i)
        (fun k' => s (i, k')) k
    rw [hP, hU]
    exact h'

/-- **Review Exercise 19 (ii)**, stage 2 (Tirole, p. 465). Intrabrand Bertrand competition
drives each brand's retail price to its wholesale price: with Bertrand demands `D(·, p_{w_j})`
(MWG), positive wholesale prices and positive demand there, every retailer pricing at its
wholesale price is a Nash equilibrium of the four-retailer game, each retailer's variable profit
is zero (so it nets `−A_i`), and in every equilibrium in which brand `i`'s demand `D(·, p_j)` is
a Bertrand demand, positive at `p_{w_i}`, both brand-`i` retailers charge `p_{w_i}`
(MWG Proposition 12.C.1 via `claim_4_3_5_a_bertrand`). -/
theorem review_exercise_19_ii_bertrand {D : ℝ → ℝ → ℝ} {w pbar : Fin 2 → ℝ}
    (hB : ∀ i, MWG.MarketPower.IsBertrandDemand (fun p => D p (w i.rev)) (pbar i))
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < D (w i) (w i.rev)) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame D w) (fun ik => w ik.1) ∧
      (∀ ik, (rsRetailGame D w).payoff ik (fun ik => w ik.1) = 0) ∧
      ∀ s, MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame D w) s → ∀ i (pb : ℝ),
        MWG.MarketPower.IsBertrandDemand (fun p => D p (rsBrandPrice s i.rev)) pb →
        0 < D (w i) (rsBrandPrice s i.rev) → ∀ k, s (i, k) = w i := by
  have hmin : ∀ j, rsBrandPrice (fun ik : Fin 2 × Fin 2 => w ik.1) j = w j := fun j => min_self _
  refine ⟨?_, ?_, ?_⟩
  · rw [rs_retailGame_nash_iff]
    intro i
    rw [hmin]
    exact (claim_4_3_5_a_bertrand (hB i) (hw i) (hx i)).1
  · intro ik
    change MWG.MarketPower.bertrandProfit _ (w ik.1) (fun _ => w ik.1) ik.2 = 0
    simp [MWG.MarketPower.bertrandProfit]
  · intro s hs i pb hBs hxs k
    have h := (claim_4_3_5_a_bertrand hBs (hw i) hxs).2.1 _ ((rs_retailGame_nash_iff D w s).1 hs i)
    exact congrFun h k

/-- Manufacturer `i`'s stage-1 payoff in Review Exercise 19 (ii) from its contract `s = (A_i,
p_{w_i})` against the rival's `t = (A_j, p_{w_j})`. Its two retailers earn zero in stage 2 and
accept iff `A_i ≤ 0`; it then collects `2A_i` and `p_{w_i} − c` per unit sold at the retail
price `p_{w_i}`, its demand being `D(p_{w_i}, p_{w_j})` if the rival's retailers accept
(`A_j ≤ 0`) and the monopoly demand `Dm(p_{w_i})` otherwise. -/
noncomputable def rsTwoRetailerPayoff (c : ℝ) (D : ℝ → ℝ → ℝ) (Dm : ℝ → ℝ) (s t : ℝ × ℝ) : ℝ :=
  if s.1 ≤ 0 then 2 * s.1 + (s.2 - c) * (if t.1 ≤ 0 then D s.2 t.2 else Dm s.2) else 0

/-- **Review Exercise 19 (ii)** (Tirole, p. 465). If selling alone is profitable at some price
(so that no-trade is not an equilibrium), a symmetric contract profile `(A, p_w)` is a Nash
equilibrium of the stage-1 game iff `A = 0` and `p_w` is a symmetric Nash equilibrium price of
the game of (i): the fee must be zero and the outcome is that of (i). -/
theorem review_exercise_19_ii {c A w : ℝ} {D : ℝ → ℝ → ℝ} {Dm : ℝ → ℝ}
    (hm : ∃ x, 0 < (x - c) * Dm x) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsTwoRetailerPayoff c D Dm))
        (fun _ => (A, w)) ↔
      A = 0 ∧ MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit c D))
        (fun _ => w) := by
  rw [rs_nash_symm_iff, rs_nash_symm_iff]
  constructor
  · intro h
    have hA0 : A ≤ 0 := by
      by_contra hA
      push Not at hA
      obtain ⟨x, hx⟩ := hm
      have h1 := h (0, x)
      simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, not_le.2 hA] at h1
      linarith
    have h2 := h (0, w)
    simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, hA0] at h2
    have hA : A = 0 := by linarith
    refine ⟨hA, fun x => ?_⟩
    have h3 := h (0, x)
    simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, hA] at h3
    simpa [rsDirectProfit] using h3
  · rintro ⟨hA, h⟩ ⟨A', x⟩
    subst hA
    have hc := h c
    simp only [rsDirectProfit, sub_self, zero_mul] at hc
    simp only [rsTwoRetailerPayoff, le_refl, ↓reduceIte, mul_zero, zero_add]
    split_ifs with hA'
    · have := h x
      simp only [rsDirectProfit] at this
      linarith
    · exact hc

/-- **Review Exercise 19 (ii)** (Tirole, p. 465): the outcome is the same as in (i). In a
symmetric stage-1 equilibrium `(A, p_w)` the retail price (`p_w`, by
`review_exercise_19_ii_bertrand`) satisfies `(p_w − c)/p_w = 1/ε(p_w)`. -/
theorem review_exercise_19_ii_outcome {c A w D₁ : ℝ} {D : ℝ → ℝ → ℝ} {Dm : ℝ → ℝ}
    (hm : ∃ x, 0 < (x - c) * Dm x)
    (hN : MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsTwoRetailerPayoff c D Dm))
        (fun _ => (A, w)))
    (hD : HasDerivAt (fun x => D x w) D₁ w) (hq : 0 < D w w) (hw : w ≠ 0) :
    A = 0 ∧ (w - c) / w = 1 / TIO.Monopoly.elasticity D₁ (D w w) w := by
  obtain ⟨hA, hi⟩ := (review_exercise_19_ii hm).1 hN
  exact ⟨hA, review_exercise_19_i hi hD hq hw⟩

/-! ### (iii) Exclusive retailers -/

/-- Retailer `i`'s stage-2 variable profit `(p_i* − p_{w_i}) D(p_i*, p_j*)` in Review
Exercise 19 (iii), where `r x y` is retailer `i`'s equilibrium retail price when its wholesale
price is `x` and the rival's is `y`, so `p_i* = r(p_{w_i}, p_{w_j})`, `p_j* = r(p_{w_j},
p_{w_i})` (the retail game is symmetric). -/
def rsETRetailProfit (D r : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (r x y - x) * D (r x y) (r y x)

/-- `r` gives the stage-2 Nash equilibrium retail prices of Review Exercise 19 (iii): for all
wholesale prices, `p_i* = r(p_{w_i}, p_{w_j})` maximises `(p_i − p_{w_i}) D(p_i, p_j*)`. -/
def IsRSRetailNash (D r : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y p, (p - x) * D p (r y x) ≤ rsETRetailProfit D r x y

/-- Manufacturer `i`'s stage-1 payoff in Review Exercise 19 (iii) from the contract `(A_i,
p_{w_i})` against the rival's wholesale price `p_{w_j}`: the exclusive retailer accepts iff the
fee does not exceed its stage-2 profit; the manufacturer then collects `A_i` plus
`(p_{w_i} − c)` per unit sold at the retail prices `r`. The rival's retailer is taken to carry
the rival brand. -/
noncomputable def rsETPayoff (c : ℝ) (D r : ℝ → ℝ → ℝ) (s t : ℝ × ℝ) : ℝ :=
  if s.1 ≤ rsETRetailProfit D r s.2 t.2 then s.1 + (s.2 - c) * D (r s.2 t.2) (r t.2 s.2) else 0

/-- The reduced stage-1 profit `(p_i* − c) D(p_i*, p_j*)` as a function of the wholesale prices
(Review Exercise 19 (iii)). -/
def rsETProfit (c : ℝ) (D r : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := (r x y - c) * D (r x y) (r y x)

/-- **Review Exercise 19 (iii)**, the fee (Tirole, p. 466). With stage-2 retail equilibrium
prices `r`, and some wholesale price against `p_w` earning a positive reduced profit, a
symmetric contract profile `(A, p_w)` is a Nash equilibrium of the stage-1 game iff the fee
equals the retailer's stage-2 profit, `A = [p_i* − p_w] D_i(p_i*, p_j*)`, and `p_w` is a
symmetric equilibrium of the game in wholesale prices with payoff `(p_i* − c) D_i(p_i*, p_j*)`. -/
theorem review_exercise_19_iii_fee {c A w : ℝ} {D r : ℝ → ℝ → ℝ} (hR : IsRSRetailNash D r)
    (hpos : ∃ x, 0 < rsETProfit c D r x w) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsETPayoff c D r)) (fun _ => (A, w)) ↔
      A = rsETRetailProfit D r w w ∧ ∀ x, rsETProfit c D r x w ≤ rsETProfit c D r w w := by
  rw [rs_nash_symm_iff]
  have hsplit : ∀ x y, rsETProfit c D r x y =
      rsETRetailProfit D r x y + (x - c) * D (r x y) (r y x) := by
    intro x y
    unfold rsETProfit rsETRetailProfit
    ring
  constructor
  · intro h
    have hA : A ≤ rsETRetailProfit D r w w := by
      by_contra hA
      obtain ⟨x, hx⟩ := hpos
      have h1 := h (rsETRetailProfit D r x w, x)
      simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h1
      rw [hsplit] at hx
      linarith
    have h2 := h (rsETRetailProfit D r w w, w)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h2
    have hAe : A = rsETRetailProfit D r w w := le_antisymm hA (by linarith)
    refine ⟨hAe, fun x => ?_⟩
    have h3 := h (rsETRetailProfit D r x w, x)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h3
    rw [hsplit, hsplit]
    linarith
  · rintro ⟨hA, h⟩ ⟨A', x⟩
    have h0 := hR c w c
    rw [sub_self, zero_mul] at h0
    have hcc : rsETProfit c D r c w = rsETRetailProfit D r c w := by
      rw [hsplit, sub_self, zero_mul, add_zero]
    have hx := h x
    rw [hsplit, hsplit] at hx
    simp only [rsETPayoff, hA, le_refl, ↓reduceIte]
    split_ifs with hA'
    · linarith
    · have hc2 := h c
      rw [hcc, hsplit w w] at hc2
      linarith

/-- **Review Exercise 19 (iii)** (Tirole, p. 466). Suppose the stage-1 wholesale price `p_w`
maximises the reduced profit `(p_i* − c) D(p_i*, p_j*)` against `p_w` (a symmetric equilibrium,
`review_exercise_19_iii_fee`), with retail price `p = r(p_w, p_w)`. Assume `D` is (Fréchet)
differentiable at `(p, p)` with partials `D₁`, `D₂`, the retail responses are differentiable,
`P = ∂p₁*/∂p_{w₁}`, `Q = ∂p₁*/∂p_{w₂}` (so `∂p_j*/∂p_{w_i} = Q` by symmetry), demand is
positive and `m > 0`. Then `(p − c)/p = 1/(ε − ε̃ m̃/m)`, all evaluated at the symmetric point. -/
theorem review_exercise_19_iii {c w p P Q D₁ D₂ : ℝ} {D r : ℝ → ℝ → ℝ}
    (hN : ∀ x, rsETProfit c D r x w ≤ rsETProfit c D r w w) (hp : r w w = p)
    (hP : HasDerivAt (fun x => r x w) P w) (hQ : HasDerivAt (fun x => r w x) Q w)
    (hD : HasFDerivAt (fun q : ℝ × ℝ => D q.1 q.2)
      (D₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, p))
    (hq : 0 < D p p) (hm : 0 < rsResponseElasticity P p w) :
    (p - c) / p = 1 / (TIO.Monopoly.elasticity D₁ (D p p) p -
      rsCrossElasticity D₂ (D p p) p * rsResponseElasticity Q p w /
        rsResponseElasticity P p w) := by
  subst hp
  have hγ : HasDerivAt (fun x => (r x w, r w x)) (P, Q) w := hP.prodMk hQ
  have hDγ := hD.comp_hasDerivAt w hγ
  have hf : HasDerivAt (fun x => rsETProfit c D r x w)
      (P * D (r w w) (r w w) + (r w w - c) * (D₁ * P + D₂ * Q)) w := by
    have h := (hP.sub_const c).mul hDγ
    simp only [comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h
    exact h
  have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hN) hf
  set p := r w w with hpdef
  set q := D p p with hqdef
  have hm' := hm
  unfold rsResponseElasticity at hm'
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hm'
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hm'
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hm'
    exact lt_irrefl 0 hm'
  have hpc : p - c ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hfoc
    exact mul_ne_zero hP0 hq.ne' hfoc
  have hS : D₁ * P + D₂ * Q = -(P * q) / (p - c) := by
    field_simp
    linarith
  have key : TIO.Monopoly.elasticity D₁ q p -
      rsCrossElasticity D₂ q p * rsResponseElasticity Q p w / rsResponseElasticity P p w =
      -(p * (D₁ * P + D₂ * Q)) / (q * P) := by
    unfold TIO.Monopoly.elasticity rsCrossElasticity rsResponseElasticity
    field_simp
    ring
  rw [key, hS]
  field_simp

/-- **Review Exercise 19 (iii)** (Tirole, p. 466): at given elasticities, the exclusive-
retailer markup `1/(ε − ε̃ m̃/m)` exceeds the markup `1/ε` of (i)-(ii) when `ε̃, m, m̃ > 0` and
`ε − ε̃ m̃/m > 0`. -/
theorem review_exercise_19_iii_markup {ε εt m mt : ℝ} (hεt : 0 < εt) (hm : 0 < m) (hmt : 0 < mt)
    (hpos : 0 < ε - εt * mt / m) : 1 / ε < 1 / (ε - εt * mt / m) := by
  apply one_div_lt_one_div_of_lt hpos
  have : 0 < εt * mt / m := by positivity
  linarith

/-! ### Linear instances -/

/-- Linear differentiated demand `q_i = 12 − 2p_i + p_j` (instances of Review Exercise 19). -/
def rsLinDemand (x y : ℝ) : ℝ := 12 - 2 * x + y

/-- The same demand truncated at zero, `max(12 − 2p_i + p_j, 0)` (Review Exercise 19 (ii)). -/
noncomputable def rsLinDemandPos (x y : ℝ) : ℝ := max (12 - 2 * x + y) 0

/-- A brand's demand `max(12 − 2p, 0)` when the rival brand is not sold (instance of Review
Exercise 19 (ii)). -/
noncomputable def rsLinMonopolyDemand (x : ℝ) : ℝ := max (12 - 2 * x) 0

/-- The stage-2 equilibrium retail price `(60 + 8p_{w_i} + 2p_{w_j})/15` of exclusive
retailers facing `rsLinDemand` (instance of Review Exercise 19 (iii)). -/
noncomputable def rsLinResponse (x y : ℝ) : ℝ := (60 + 8 * x + 2 * y) / 15

/-- For each rival price `y`, `max(12 − 2p + y, 0)` is an MWG Bertrand demand with choke price
`(12 + y)/2`. -/
theorem rs_linPos_bertrand (y : ℝ) :
    MWG.MarketPower.IsBertrandDemand (fun p => rsLinDemandPos p y) ((12 + y) / 2) where
  cont := ((continuous_const.sub (continuous_const.mul continuous_id)).add
    continuous_const).max continuous_const
  nonneg _ := le_max_right _ _
  strictAnti p p' hpp' hpos := by
    simp only [rsLinDemandPos] at hpos ⊢
    have h1 : 0 < 12 - 2 * p' + y := by
      rcases lt_max_iff.mp hpos with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    rw [max_eq_left h1.le, max_eq_left (by linarith)]
    linarith
  zero p hp := by
    simp only [rsLinDemandPos]
    exact max_eq_right (by linarith)

/-- **Review Exercise 19 (i)**, instance (Tirole, p. 465). With `q_i = 12 − 2p_i + p_j` and
`c = 1`, `p = 14/3` is the unique symmetric Nash equilibrium price; it is also an equilibrium
with the demand truncated at zero; and it satisfies `(p − c)/p = 1/ε(p)` with `ε = 14/11`
(`review_exercise_19_i` applies). -/
theorem review_exercise_19_i_instance :
    MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemand))
        (fun _ => 14 / 3) ∧
      (∀ p, MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemand))
        (fun _ => p) → p = 14 / 3) ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemandPos))
        (fun _ => 14 / 3) ∧
      ((14 / 3 : ℝ) - 1) / (14 / 3) =
        1 / TIO.Monopoly.elasticity (-2) (rsLinDemand (14 / 3) (14 / 3)) (14 / 3) ∧
      TIO.Monopoly.elasticity (-2) (rsLinDemand (14 / 3) (14 / 3)) (14 / 3) = 14 / 11 := by
  have hN : MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsDirectProfit 1 rsLinDemand))
      (fun _ => (14 / 3 : ℝ)) := by
    rw [rs_nash_symm_iff]
    intro t
    simp only [rsDirectProfit, rsLinDemand]
    nlinarith [sq_nonneg (t - 14 / 3)]
  have hd : HasDerivAt (fun x => rsLinDemand x (14 / 3)) (-2) (14 / 3) := by
    have h := (((hasDerivAt_id (14 / 3 : ℝ)).const_mul 2).const_sub 12).add_const (14 / 3 : ℝ)
    simp only [id, mul_one] at h
    exact h
  refine ⟨hN, ?_, ?_, review_exercise_19_i hN hd (by norm_num [rsLinDemand]) (by norm_num), ?_⟩
  · intro p hp
    have h := (rs_nash_symm_iff _ _).1 hp ((14 + p) / 4)
    simp only [rsDirectProfit, rsLinDemand] at h
    have hsq : (p - (14 + p) / 4) ^ 2 ≤ 0 := by nlinarith
    have h0 : p - (14 + p) / 4 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm hsq (sq_nonneg _))
    linarith
  · rw [rs_nash_symm_iff]
    intro t
    simp only [rsDirectProfit, rsLinDemandPos]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 12 - 2 * (14 / 3) + 14 / 3)]
    rcases le_total (12 - 2 * t + 14 / 3) 0 with h | h
    · rw [max_eq_right h]
      norm_num
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (t - 14 / 3)]
  · norm_num [TIO.Monopoly.elasticity, rsLinDemand]

/-- **Review Exercise 19 (ii)**, instance (Tirole, p. 465). With demand `max(12 − 2p_i + p_j, 0)`,
`c = 1` and monopoly demand `max(12 − 2p, 0)`: the contracts `A_i = 0`, `p_{w_i} = 14/3` form a
symmetric stage-1 equilibrium earning each manufacturer `242/9`, and in stage 2 all four
retailers price at `14/3` (the price of (i)) and earn zero. -/
theorem review_exercise_19_ii_instance :
    MWG.SimultaneousMoveGames.IsNashEquilibrium
        (rsGame (rsTwoRetailerPayoff 1 rsLinDemandPos rsLinMonopolyDemand))
        (fun _ => ((0 : ℝ), (14 / 3 : ℝ))) ∧
      rsTwoRetailerPayoff 1 rsLinDemandPos rsLinMonopolyDemand (0, 14 / 3) (0, 14 / 3) =
        242 / 9 ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium (rsRetailGame rsLinDemandPos fun _ => 14 / 3)
        (fun _ => 14 / 3) ∧
      ∀ ik, (rsRetailGame rsLinDemandPos fun _ => 14 / 3).payoff ik (fun _ => 14 / 3) = 0 := by
  have hm : ∃ x : ℝ, 0 < (x - 1) * rsLinMonopolyDemand x :=
    ⟨2, by norm_num [rsLinMonopolyDemand]⟩
  obtain ⟨-, -, hi, -⟩ := review_exercise_19_i_instance
  obtain ⟨h1, h2, -⟩ := review_exercise_19_ii_bertrand (D := rsLinDemandPos)
    (w := fun _ => 14 / 3) (pbar := fun _ => (12 + 14 / 3) / 2)
    (fun _ => rs_linPos_bertrand _) (fun _ => by norm_num)
    (fun _ => by norm_num [rsLinDemandPos])
  refine ⟨(review_exercise_19_ii hm).2 ⟨rfl, hi⟩, ?_, h1, h2⟩
  norm_num [rsTwoRetailerPayoff, rsLinDemandPos]

/-- The retail prices `rsLinResponse` are the stage-2 Nash equilibrium of exclusive retailers
facing `q_i = 12 − 2p_i + p_j` (Review Exercise 19 (iii)). -/
theorem rs_linResponse_retailNash : IsRSRetailNash rsLinDemand rsLinResponse := by
  intro x y p
  simp only [rsETRetailProfit, rsLinDemand, rsLinResponse]
  nlinarith [sq_nonneg (p - (60 + 8 * x + 2 * y) / 15)]

/-- **Review Exercise 19 (iii)**, instance (Tirole, p. 466). With `q_i = 12 − 2p_i + p_j`,
`c = 1` and exclusive retailers: the contracts `A_i = 49/2` (the retailer's stage-2 profit),
`p_{w_i} = 3/2` form a symmetric stage-1 equilibrium, the only one with trade; the retail price is
`5`, the response elasticities are `m = 4/25 > 0`, `m̃ = 1/25 > 0`, and
`(p − c)/p = 1/(ε − ε̃ m̃/m)` (`review_exercise_19_iii` applies; `ε = 10/7`, `ε̃ = 5/7`). -/
theorem review_exercise_19_iii_instance :
    IsRSRetailNash rsLinDemand rsLinResponse ∧
      MWG.SimultaneousMoveGames.IsNashEquilibrium (rsGame (rsETPayoff 1 rsLinDemand rsLinResponse))
        (fun _ => ((49 / 2 : ℝ), (3 / 2 : ℝ))) ∧
      (∀ A w, MWG.SimultaneousMoveGames.IsNashEquilibrium
        (rsGame (rsETPayoff 1 rsLinDemand rsLinResponse)) (fun _ => (A, w)) →
        A ≤ rsETRetailProfit rsLinDemand rsLinResponse w w → A = 49 / 2 ∧ w = 3 / 2) ∧
      rsLinResponse (3 / 2) (3 / 2) = 5 ∧
      rsResponseElasticity (8 / 15) 5 (3 / 2) = 4 / 25 ∧
      rsResponseElasticity (2 / 15) 5 (3 / 2) = 1 / 25 ∧
      ((5 : ℝ) - 1) / 5 = 1 / (TIO.Monopoly.elasticity (-2) (rsLinDemand 5 5) 5 -
        rsCrossElasticity 1 (rsLinDemand 5 5) 5 * rsResponseElasticity (2 / 15) 5 (3 / 2) /
          rsResponseElasticity (8 / 15) 5 (3 / 2)) := by
  have hR := rs_linResponse_retailNash
  have hmax : ∀ x, rsETProfit 1 rsLinDemand rsLinResponse x (3 / 2) ≤
      rsETProfit 1 rsLinDemand rsLinResponse (3 / 2) (3 / 2) := by
    intro x
    simp only [rsETProfit, rsLinDemand, rsLinResponse]
    nlinarith [sq_nonneg (x - 3 / 2)]
  have hNE : MWG.SimultaneousMoveGames.IsNashEquilibrium
      (rsGame (rsETPayoff 1 rsLinDemand rsLinResponse)) (fun _ => ((49 / 2 : ℝ), (3 / 2 : ℝ))) :=
    (review_exercise_19_iii_fee hR ⟨3 / 2, by norm_num [rsETProfit, rsLinDemand, rsLinResponse]⟩).2
      ⟨by norm_num [rsETRetailProfit, rsLinDemand, rsLinResponse], hmax⟩
  have hP : HasDerivAt (fun x => rsLinResponse x (3 / 2)) (8 / 15) (3 / 2) := by
    have h := (((hasDerivAt_id (3 / 2 : ℝ)).const_mul (8 / 15 : ℝ)).add_const (21 / 5 : ℝ))
    have he : (fun x => rsLinResponse x (3 / 2)) = fun x => 8 / 15 * id x + 21 / 5 := by
      funext x
      simp only [rsLinResponse, id]
      ring
    rw [he]
    simpa using h
  have hQ : HasDerivAt (fun x => rsLinResponse (3 / 2) x) (2 / 15) (3 / 2) := by
    have h := (((hasDerivAt_id (3 / 2 : ℝ)).const_mul (2 / 15 : ℝ)).add_const (24 / 5 : ℝ))
    have he : (fun x => rsLinResponse (3 / 2) x) = fun x => 2 / 15 * id x + 24 / 5 := by
      funext x
      simp only [rsLinResponse, id]
      ring
    rw [he]
    simpa using h
  have hD : HasFDerivAt (fun q : ℝ × ℝ => rsLinDemand q.1 q.2)
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((5 : ℝ), (5 : ℝ)) := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((5 : ℝ), (5 : ℝ)))).const_mul 2).const_sub 12
      |>.add (hasFDerivAt_snd (𝕜 := ℝ) (p := ((5 : ℝ), (5 : ℝ))))
    refine h.congr_fderiv ?_
    ext <;> simp
  refine ⟨hR, hNE, ?_, by norm_num [rsLinResponse], by norm_num [rsResponseElasticity],
    by norm_num [rsResponseElasticity], ?_⟩
  · intro A w hN hA
    have h := (rs_nash_symm_iff _ _).1 hN
    have h2 := h (rsETRetailProfit rsLinDemand rsLinResponse w w, w)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h2
    have hAe : A = rsETRetailProfit rsLinDemand rsLinResponse w w := le_antisymm hA (by linarith)
    have h3 := h (rsETRetailProfit rsLinDemand rsLinResponse ((330 + 4 * w) / 224) w,
      (330 + 4 * w) / 224)
    simp only [rsETPayoff, le_refl, ↓reduceIte, hA] at h3
    rw [hAe] at h3
    simp only [rsETRetailProfit, rsLinDemand, rsLinResponse] at h3
    have hsq : (w - (330 + 4 * w) / 224) ^ 2 ≤ 0 := by nlinarith
    have h0 : w - (330 + 4 * w) / 224 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm hsq (sq_nonneg _))
    have hw : w = 3 / 2 := by linarith
    refine ⟨?_, hw⟩
    rw [hAe, hw]
    norm_num [rsETRetailProfit, rsLinDemand, rsLinResponse]
  · have h5 : rsLinResponse (3 / 2) (3 / 2) = 5 := by norm_num [rsLinResponse]
    exact review_exercise_19_iii hmax h5 hP hQ (h5 ▸ hD) (by norm_num [rsLinDemand])
      (by norm_num [rsResponseElasticity])

/-- **Review Exercise 19 (iii)**, private desirability of retail competition (Tirole, p. 466),
for the linear instance: exclusive territories (no intrabrand competition) raise the
equilibrium retail price from `14/3` ((i) and (ii)) to `5` and each manufacturer's profit from
`242/9` to `28`, so manufacturers prefer to suppress retail competition. -/
theorem review_exercise_19_iii_private :
    (14 / 3 : ℝ) < rsLinResponse (3 / 2) (3 / 2) ∧
      rsDirectProfit 1 rsLinDemand (14 / 3) (14 / 3) = 242 / 9 ∧
      rsETPayoff 1 rsLinDemand rsLinResponse (49 / 2, 3 / 2) (49 / 2, 3 / 2) = 28 ∧
      rsTwoRetailerPayoff 1 rsLinDemandPos rsLinMonopolyDemand (0, 14 / 3) (0, 14 / 3) <
        rsETPayoff 1 rsLinDemand rsLinResponse (49 / 2, 3 / 2) (49 / 2, 3 / 2) := by
  have hET : rsETPayoff 1 rsLinDemand rsLinResponse (49 / 2, 3 / 2) (49 / 2, 3 / 2) = 28 := by
    norm_num [rsETPayoff, rsETRetailProfit, rsLinDemand, rsLinResponse]
  obtain ⟨-, h2, -⟩ := review_exercise_19_ii_instance
  refine ⟨by norm_num [rsLinResponse], by norm_num [rsDirectProfit, rsLinDemand], hET, ?_⟩
  rw [h2, hET]
  norm_num

end TIO.VerticalControl

set_option linter.style.longLine false
#print axioms TIO.VerticalControl.Contract
#print axioms TIO.VerticalControl.Contract.mk
#print axioms TIO.VerticalControl.Contract.T
#print axioms TIO.VerticalControl.Contract.prices
#print axioms TIO.VerticalControl.Contract.quantities
#print axioms TIO.VerticalControl.Contract.nonlinear
#print axioms TIO.VerticalControl.Contract.linear
#print axioms TIO.VerticalControl.Contract.franchise
#print axioms TIO.VerticalControl.Contract.royalty
#print axioms TIO.VerticalControl.Contract.addFee
#print axioms TIO.VerticalControl.Contract.priceCeiling
#print axioms TIO.VerticalControl.Contract.priceFloor
#print axioms TIO.VerticalControl.Contract.rpm
#print axioms TIO.VerticalControl.Contract.quantityForcing
#print axioms TIO.VerticalControl.Contract.rationing
#print axioms TIO.VerticalControl.Contract.quantityFixing
#print axioms TIO.VerticalControl.retailerProfit
#print axioms TIO.VerticalControl.manufacturerProfit
#print axioms TIO.VerticalControl.aggregateProfit
#print axioms TIO.VerticalControl.IsRetailerChoice
#print axioms TIO.VerticalControl.Accepts
#print axioms TIO.VerticalControl.IsIntegratedPrice
#print axioms TIO.VerticalControl.retailer_add_manufacturer
#print axioms TIO.VerticalControl.aggregateProfit_eq_priceProfit
#print axioms TIO.VerticalControl.retailerProfit_linear
#print axioms TIO.VerticalControl.manufacturerProfit_linear
#print axioms TIO.VerticalControl.isRetailerChoice_linear_iff
#print axioms TIO.VerticalControl.isIntegratedPrice_iff
#print axioms TIO.VerticalControl.isRetailerChoice_congr
#print axioms TIO.VerticalControl.claim_4_1_1_a
#print axioms TIO.VerticalControl.claim_4_1_1_b
#print axioms TIO.VerticalControl.vc_le_of_concaveOn_hasDerivAt_zero
#print axioms TIO.VerticalControl.vc_isLocalMax_of_choice
#print axioms TIO.VerticalControl.claim_4_1_1_c
#print axioms TIO.VerticalControl.footnote_4_7
#print axioms TIO.VerticalControl.FeeClosed
#print axioms TIO.VerticalControl.IsSufficient
#print axioms TIO.VerticalControl.IsConstrainedEfficient
#print axioms TIO.VerticalControl.IsOptimalContract
#print axioms TIO.VerticalControl.retailerProfit_addFee
#print axioms TIO.VerticalControl.manufacturerProfit_addFee
#print axioms TIO.VerticalControl.isRetailerChoice_addFee
#print axioms TIO.VerticalControl.footnote_4_10
#print axioms TIO.VerticalControl.footnote_4_10_independent
#print axioms TIO.VerticalControl.franchiseClass
#print axioms TIO.VerticalControl.franchiseClass_feeClosed
#print axioms TIO.VerticalControl.isSufficient_of_feeClosed
#print axioms TIO.VerticalControl.franchiseClass_isSufficient
#print axioms TIO.VerticalControl.vc_retailer_foc
#print axioms TIO.VerticalControl.vc_choice_mono
#print axioms TIO.VerticalControl.claim_4_2_2_a_increment
#print axioms TIO.VerticalControl.claim_4_2_2_a_externality
#print axioms TIO.VerticalControl.claim_4_2_2_a
#print axioms TIO.VerticalControl.IsLinearPricingEqm
#print axioms TIO.VerticalControl.claim_4_2_2_g_le
#print axioms TIO.VerticalControl.claim_4_2_2_g
#print axioms TIO.VerticalControl.claim_4_2_2_h
#print axioms TIO.VerticalControl.claim_4_2_2_h_upstream
#print axioms TIO.VerticalControl.linearDemand
#print axioms TIO.VerticalControl.linearDemand_strictAntiOn
#print axioms TIO.VerticalControl.linearDemand_hasDerivAt
#print axioms TIO.VerticalControl.claim_4_2_2_b
#print axioms TIO.VerticalControl.claim_4_2_2_c
#print axioms TIO.VerticalControl.claim_4_2_2_c_eqm
#print axioms TIO.VerticalControl.claim_4_2_2_d
#print axioms TIO.VerticalControl.claim_4_2_2_e
#print axioms TIO.VerticalControl.claim_4_2_2_e_manufacturer
#print axioms TIO.VerticalControl.claim_4_2_2_f
#print axioms TIO.VerticalControl.expDemand
#print axioms TIO.VerticalControl.expDemand_hasDerivAt
#print axioms TIO.VerticalControl.expDemand_hasDerivAt_deriv
#print axioms TIO.VerticalControl.expDemand_strictAntiOn
#print axioms TIO.VerticalControl.expDemand_choice
#print axioms TIO.VerticalControl.expDemand_manufacturer
#print axioms TIO.VerticalControl.claim_4_2_2_g_instance
#print axioms TIO.VerticalControl.footnote_4_10_instance
#print axioms TIO.VerticalControl.claim_4_1_1_c_instance
#print axioms TIO.VerticalControl.exercise_4_1
#print axioms TIO.VerticalControl.exercise_4_1_linear
#print axioms TIO.VerticalControl.exercise_4_1_convex
#print axioms TIO.VerticalControl.exercise_4_1_concave
#print axioms TIO.VerticalControl.exercise_4_1_linear_instance
#print axioms TIO.VerticalControl.exercise_4_1_convex_instance
#print axioms TIO.VerticalControl.exercise_4_1_convex_counterexample
#print axioms TIO.VerticalControl.cmProfit
#print axioms TIO.VerticalControl.IsCMBestResponse
#print axioms TIO.VerticalControl.IsCMNash
#print axioms TIO.VerticalControl.IsCMStackelberg
#print axioms TIO.VerticalControl.exercise_4_2_i_profits
#print axioms TIO.VerticalControl.exercise_4_2_i_bestResponse
#print axioms TIO.VerticalControl.exercise_4_2_i
#print axioms TIO.VerticalControl.ceDemand
#print axioms TIO.VerticalControl.ceDemand_elasticity
#print axioms TIO.VerticalControl.ce_markup
#print axioms TIO.VerticalControl.ce_foc
#print axioms TIO.VerticalControl.ce_isMax_iff
#print axioms TIO.VerticalControl.exercise_4_2_ii
#print axioms TIO.VerticalControl.ceFollower
#print axioms TIO.VerticalControl.cm_bestResponse_iff
#print axioms TIO.VerticalControl.ce_bestResponse_iff
#print axioms TIO.VerticalControl.exercise_4_2_iii_follower
#print axioms TIO.VerticalControl.exercise_4_2_iii_magnified
#print axioms TIO.VerticalControl.ce_leader_payoff
#print axioms TIO.VerticalControl.exercise_4_2_iii
#print axioms TIO.VerticalControl.exercise_4_2_iii_price
#print axioms TIO.VerticalControl.exercise_4_2_iv
#print axioms TIO.VerticalControl.exercise_4_2_iv_price
#print axioms TIO.VerticalControl.exercise_4_2_iv_none
#print axioms TIO.VerticalControl.exercise_4_2_iv_comparison
#print axioms TIO.VerticalControl.exercise_4_2_iv_interpret
#print axioms TIO.VerticalControl.claim_4_2_2_i
#print axioms TIO.VerticalControl.footnote_4_12_demand
#print axioms TIO.VerticalControl.footnote_4_12_cost
#print axioms TIO.VerticalControl.rpmClass
#print axioms TIO.VerticalControl.ceilingClass
#print axioms TIO.VerticalControl.forcingClass
#print axioms TIO.VerticalControl.floorClass
#print axioms TIO.VerticalControl.claim_4_2_2_k
#print axioms TIO.VerticalControl.claim_4_2_2_l
#print axioms TIO.VerticalControl.claim_4_2_2_m
#print axioms TIO.VerticalControl.claim_4_2_2_m_instance
#print axioms TIO.VerticalControl.consumerSurplusAt
#print axioms TIO.VerticalControl.welfareAt
#print axioms TIO.VerticalControl.claim_4_2_2_n
#print axioms TIO.VerticalControl.claim_4_2_2_n_instance
#print axioms TIO.VerticalControl.mhRetailerProfit
#print axioms TIO.VerticalControl.mhManufacturerProfit
#print axioms TIO.VerticalControl.mhAggregateProfit
#print axioms TIO.VerticalControl.IsMHRetailerChoice
#print axioms TIO.VerticalControl.IsMHIntegrated
#print axioms TIO.VerticalControl.IsMHSufficient
#print axioms TIO.VerticalControl.mh_retailer_add_manufacturer
#print axioms TIO.VerticalControl.mh_bridge
#print axioms TIO.VerticalControl.mh_linear_profits
#print axioms TIO.VerticalControl.claim_4_2_2_o_externality
#print axioms TIO.VerticalControl.mh_revealed
#print axioms TIO.VerticalControl.claim_4_2_2_o
#print axioms TIO.VerticalControl.claim_4_2_2_o_strict
#print axioms TIO.VerticalControl.mh_exp_bound
#print axioms TIO.VerticalControl.mhExpDemand
#print axioms TIO.VerticalControl.claim_4_2_2_o_instance
#print axioms TIO.VerticalControl.claim_4_2_2_o_extreme
#print axioms TIO.VerticalControl.claim_4_2_2_p
#print axioms TIO.VerticalControl.claim_4_2_2_q
#print axioms TIO.VerticalControl.mhExp_integrated
#print axioms TIO.VerticalControl.claim_4_2_2_q_instance
#print axioms TIO.VerticalControl.exercise_4_3
#print axioms TIO.VerticalControl.exercise_4_3_unconstrained
#print axioms TIO.VerticalControl.exercise_4_3_instance
#print axioms TIO.VerticalControl.e44Integrated
#print axioms TIO.VerticalControl.IsE44Integrated
#print axioms TIO.VerticalControl.e44Retailer
#print axioms TIO.VerticalControl.e44Manufacturer
#print axioms TIO.VerticalControl.e44Source
#print axioms TIO.VerticalControl.IsE44Eqm
#print axioms TIO.VerticalControl.exercise_4_4_i
#print axioms TIO.VerticalControl.e44Coalition
#print axioms TIO.VerticalControl.exercise_4_4_ii
#print axioms TIO.VerticalControl.exercise_4_4_ii_deviation
#print axioms TIO.VerticalControl.exercise_4_4_instance
#print axioms TIO.VerticalControl.mhSurplus
#print axioms TIO.VerticalControl.mhWelfare
#print axioms TIO.VerticalControl.claim_4_2_2_n_example2_profit
#print axioms TIO.VerticalControl.mh_surplus_shift
#print axioms TIO.VerticalControl.claim_4_2_2_n_example2
#print axioms TIO.VerticalControl.claim_4_2_2_n_example2_mono
#print axioms TIO.VerticalControl.mh_exp_sq_bound
#print axioms TIO.VerticalControl.claim_4_2_2_n_example2_instance
#print axioms TIO.VerticalControl.isProfit
#print axioms TIO.VerticalControl.IsISIntegrated
#print axioms TIO.VerticalControl.IsHomOne
#print axioms TIO.VerticalControl.IsCostMin
#print axioms TIO.VerticalControl.ISContract
#print axioms TIO.VerticalControl.ISContract.mk
#print axioms TIO.VerticalControl.ISContract.A
#print axioms TIO.VerticalControl.ISContract.pw
#print axioms TIO.VerticalControl.ISContract.pw'
#print axioms TIO.VerticalControl.ISContract.royalty
#print axioms TIO.VerticalControl.ISContract.prices
#print axioms TIO.VerticalControl.isDownstreamProfit
#print axioms TIO.VerticalControl.isUpstreamProfit
#print axioms TIO.VerticalControl.IsISDownstreamChoice
#print axioms TIO.VerticalControl.IsISSufficient
#print axioms TIO.VerticalControl.IsISCompetitive
#print axioms TIO.VerticalControl.IsISCompSufficient
#print axioms TIO.VerticalControl.isLinear
#print axioms TIO.VerticalControl.isFranchise
#print axioms TIO.VerticalControl.isFranchiseClass
#print axioms TIO.VerticalControl.isTieRPM
#print axioms TIO.VerticalControl.isTieRPMClass
#print axioms TIO.VerticalControl.isTie
#print axioms TIO.VerticalControl.isTieClass
#print axioms TIO.VerticalControl.isRoyalty
#print axioms TIO.VerticalControl.isRoyaltyClass
#print axioms TIO.VerticalControl.cobbDouglas
#print axioms TIO.VerticalControl.is_downstream_add_upstream
#print axioms TIO.VerticalControl.is_bridge
#print axioms TIO.VerticalControl.isHomOne_zero
#print axioms TIO.VerticalControl.is_downstreamChoice_costMin
#print axioms TIO.VerticalControl.is_integrated_costMin
#print axioms TIO.VerticalControl.is_costMin_revealed
#print axioms TIO.VerticalControl.is_costMin_scale
#print axioms TIO.VerticalControl.footnote_4_18
#print axioms TIO.VerticalControl.claim_4_2_2_r
#print axioms TIO.VerticalControl.is_ratio_min
#print axioms TIO.VerticalControl.eq_4_2
#print axioms TIO.VerticalControl.is_partials
#print axioms TIO.VerticalControl.footnote_4_16
#print axioms TIO.VerticalControl.footnote_4_16_rays
#print axioms TIO.VerticalControl.cobbDouglas_isHomOne
#print axioms TIO.VerticalControl.cobbDouglas_hasDerivAt
#print axioms TIO.VerticalControl.footnote_4_16_cobbDouglas
#print axioms TIO.VerticalControl.claim_4_2_2_r_strict
#print axioms TIO.VerticalControl.claim_4_2_2_r_fixedProportions
#print axioms TIO.VerticalControl.claim_4_2_2_r_cobbDouglas
#print axioms TIO.VerticalControl.isDownstreamProfit_franchise
#print axioms TIO.VerticalControl.claim_4_2_2_s
#print axioms TIO.VerticalControl.claim_4_2_2_s_price
#print axioms TIO.VerticalControl.eq_4_1
#print axioms TIO.VerticalControl.eq_4_3
#print axioms TIO.VerticalControl.footnote_4_17
#print axioms TIO.VerticalControl.is_tie_bound
#print axioms TIO.VerticalControl.claim_4_2_2_t
#print axioms TIO.VerticalControl.claim_4_2_2_u
#print axioms TIO.VerticalControl.claim_4_2_2_v
#print axioms TIO.VerticalControl.footnote_4_19
#print axioms TIO.VerticalControl.claim_4_2_2_w
#print axioms TIO.VerticalControl.exercise_4_5_i_presentValue
#print axioms TIO.VerticalControl.exercise_4_5_i_presentValue_solution
#print axioms TIO.VerticalControl.exercise_4_5_i
#print axioms TIO.VerticalControl.exercise_4_5_ii
#print axioms TIO.VerticalControl.exercise_4_5_ii_remedy
#print axioms TIO.VerticalControl.exercise_4_5_iii
#print axioms TIO.VerticalControl.exercise_4_5_iii_shape
#print axioms TIO.VerticalControl.cobbDouglas_half
#print axioms TIO.VerticalControl.is_instance
#print axioms TIO.VerticalControl.isWelfare
#print axioms TIO.VerticalControl.claim_4_2_2_n_example3
#print axioms TIO.VerticalControl.claim_4_2_2_n_example3_instance
#print axioms TIO.VerticalControl.IsCompetitiveRetail
#print axioms TIO.VerticalControl.ccr_surplus_hasDerivAt_price
#print axioms TIO.VerticalControl.eq_4_4
#print axioms TIO.VerticalControl.ccr_competitive_hasDerivAt
#print axioms TIO.VerticalControl.eq_4_5
#print axioms TIO.VerticalControl.claim_4_3_1_a
#print axioms TIO.VerticalControl.claim_4_3_1_a_separable
#print axioms TIO.VerticalControl.claim_4_3_1_a_instance
#print axioms TIO.VerticalControl.ccr_exp_tangent
#print axioms TIO.VerticalControl.ccr_exp_tangent_eq
#print axioms TIO.VerticalControl.ccr_exists_gt_of_deriv_pos
#print axioms TIO.VerticalControl.ccr_exists_lt_of_deriv_neg
#print axioms TIO.VerticalControl.claim_4_3_1_b
#print axioms TIO.VerticalControl.caDemand
#print axioms TIO.VerticalControl.caSurplus
#print axioms TIO.VerticalControl.caCost
#print axioms TIO.VerticalControl.ca_exp_mul
#print axioms TIO.VerticalControl.ca_surplus_eq
#print axioms TIO.VerticalControl.ca_comp_surplus
#print axioms TIO.VerticalControl.ca_comp_demand
#print axioms TIO.VerticalControl.ca_integrated
#print axioms TIO.VerticalControl.ca_competitive
#print axioms TIO.VerticalControl.ca_manufacturer_bound
#print axioms TIO.VerticalControl.ca_derivs
#print axioms TIO.VerticalControl.claim_4_3_1_b_tooMany
#print axioms TIO.VerticalControl.cbMean
#print axioms TIO.VerticalControl.cbDemand
#print axioms TIO.VerticalControl.cbSurplus
#print axioms TIO.VerticalControl.cbCost
#print axioms TIO.VerticalControl.cb_comp_surplus
#print axioms TIO.VerticalControl.cb_integrated
#print axioms TIO.VerticalControl.claim_4_3_1_b_tooFew
#print axioms TIO.VerticalControl.ccrWelfare
#print axioms TIO.VerticalControl.ccrWelfareAt
#print axioms TIO.VerticalControl.claim_4_3_1_c
#print axioms TIO.VerticalControl.ca_deadweight
#print axioms TIO.VerticalControl.IsCRLinearEqm
#print axioms TIO.VerticalControl.claim_4_3_1_c_integrationWorse
#print axioms TIO.VerticalControl.cwDemand
#print axioms TIO.VerticalControl.cwSurplus
#print axioms TIO.VerticalControl.cw_hasDerivAt
#print axioms TIO.VerticalControl.cw_exp_bound
#print axioms TIO.VerticalControl.claim_4_3_1_c_integrationBetter
#print axioms TIO.VerticalControl.footnote_4_23
#print axioms TIO.VerticalControl.footnote_4_23_instance
#print axioms TIO.VerticalControl.IsCRFranchiseSufficient
#print axioms TIO.VerticalControl.exercise_4_6_i_fee
#print axioms TIO.VerticalControl.exercise_4_6_i
#print axioms TIO.VerticalControl.exercise_4_6_i_instance
#print axioms TIO.VerticalControl.IsRPMCompetitive
#print axioms TIO.VerticalControl.exercise_4_6_ii
#print axioms TIO.VerticalControl.IsQFCompetitive
#print axioms TIO.VerticalControl.exercise_4_6_ii_quantityFixing
#print axioms TIO.VerticalControl.exercise_4_6_ii_instance
#print axioms TIO.VerticalControl.hxShare
#print axioms TIO.VerticalControl.hxProfit
#print axioms TIO.VerticalControl.IsHXNash
#print axioms TIO.VerticalControl.hxShare_nonneg
#print axioms TIO.VerticalControl.hxShare_of_lt
#print axioms TIO.VerticalControl.hxShare_self
#print axioms TIO.VerticalControl.hxShare_margin
#print axioms TIO.VerticalControl.hxShare_cost
#print axioms TIO.VerticalControl.hx_sum
#print axioms TIO.VerticalControl.hx_undercut
#print axioms TIO.VerticalControl.hx_margin_nonpos
#print axioms TIO.VerticalControl.claim_4_3_2_a
#print axioms TIO.VerticalControl.claim_4_3_2_a_instance
#print axioms TIO.VerticalControl.ccr_bertrand_integrableOn
#print axioms TIO.VerticalControl.claim_4_3_5_a_bertrand
#print axioms TIO.VerticalControl.claim_4_3_5_a
#print axioms TIO.VerticalControl.claim_4_3_5_a_instance
#print axioms TIO.VerticalControl.RCDist
#print axioms TIO.VerticalControl.RCDist.mk
#print axioms TIO.VerticalControl.RCDist.prob
#print axioms TIO.VerticalControl.RCDist.prob_nonneg
#print axioms TIO.VerticalControl.RCDist.prob_sum
#print axioms TIO.VerticalControl.RCDist.expect
#print axioms TIO.VerticalControl.rc_expect_const
#print axioms TIO.VerticalControl.rc_expect_le
#print axioms TIO.VerticalControl.rc_expect_add
#print axioms TIO.VerticalControl.rc_expect_sub
#print axioms TIO.VerticalControl.rc_expect_const_mul
#print axioms TIO.VerticalControl.rc_exists_pos
#print axioms TIO.VerticalControl.rc_exists_certaintyEquiv
#print axioms TIO.VerticalControl.rc_jensen
#print axioms TIO.VerticalControl.footnote_4_42
#print axioms TIO.VerticalControl.footnote_4_42_pratt
#print axioms TIO.VerticalControl.rcExpUtility
#print axioms TIO.VerticalControl.footnote_4_42_exp_index
#print axioms TIO.VerticalControl.footnote_4_42_exp
#print axioms TIO.VerticalControl.rcRetailerProfit
#print axioms TIO.VerticalControl.rcManufacturerProfit
#print axioms TIO.VerticalControl.IsRCParticipating
#print axioms TIO.VerticalControl.IsRCParticipatingMin
#print axioms TIO.VerticalControl.IsRCTerritoryChoice
#print axioms TIO.VerticalControl.rcCompProfits
#print axioms TIO.VerticalControl.rcTerritoryProfits
#print axioms TIO.VerticalControl.rc_manufacturerProfit_eq
#print axioms TIO.VerticalControl.rc_profit_split
#print axioms TIO.VerticalControl.rc_comp_retailerProfit
#print axioms TIO.VerticalControl.rc_territoryChoice_iff
#print axioms TIO.VerticalControl.claim_4_6_1_noUncertainty_et
#print axioms TIO.VerticalControl.claim_4_6_1_noUncertainty_rpm
#print axioms TIO.VerticalControl.claim_4_6_1_a
#print axioms TIO.VerticalControl.claim_4_6_1_b
#print axioms TIO.VerticalControl.claim_4_6_1_b_linear
#print axioms TIO.VerticalControl.rc_maxLinear_bertrand
#print axioms TIO.VerticalControl.claim_4_6_1_b_instance
#print axioms TIO.VerticalControl.claim_4_6_1_c
#print axioms TIO.VerticalControl.claim_4_6_1_d
#print axioms TIO.VerticalControl.claim_4_6_1_e
#print axioms TIO.VerticalControl.eq_4_6
#print axioms TIO.VerticalControl.claim_4_6_1_f
#print axioms TIO.VerticalControl.claim_4_6_1_f_instance
#print axioms TIO.VerticalControl.rc_comp_participating_iff
#print axioms TIO.VerticalControl.claim_4_6_1_g
#print axioms TIO.VerticalControl.claim_4_6_1_g_fee
#print axioms TIO.VerticalControl.rc_participating_of_moreRiskAverse
#print axioms TIO.VerticalControl.claim_4_6_1_h
#print axioms TIO.VerticalControl.claim_4_6_1_prop1
#print axioms TIO.VerticalControl.rc_proposition_1
#print axioms TIO.VerticalControl.claim_4_6_1_prop1_instance
#print axioms TIO.VerticalControl.claim_4_6_1_i
#print axioms TIO.VerticalControl.rcCoin
#print axioms TIO.VerticalControl.claim_4_6_1_i_strict
#print axioms TIO.VerticalControl.claim_4_6_1_prop1_linear
#print axioms TIO.VerticalControl.rc_sufficient_of_deriv
#print axioms TIO.VerticalControl.exercise_4_7_demand_bound
#print axioms TIO.VerticalControl.exercise_4_7_fee
#print axioms TIO.VerticalControl.exercise_4_7
#print axioms TIO.VerticalControl.rc_maxLinear_integrated
#print axioms TIO.VerticalControl.exercise_4_7_instance
#print axioms TIO.VerticalControl.rwSurplus
#print axioms TIO.VerticalControl.claim_4_6_1_surplus
#print axioms TIO.VerticalControl.claim_4_6_1_surplus_misprint
#print axioms TIO.VerticalControl.claim_4_6_1_surplus_truncated
#print axioms TIO.VerticalControl.rwVar
#print axioms TIO.VerticalControl.rw_var_nonneg
#print axioms TIO.VerticalControl.rw_expect_mul_sq_sub
#print axioms TIO.VerticalControl.rw_expect_affine
#print axioms TIO.VerticalControl.claim_4_6_1_j
#print axioms TIO.VerticalControl.claim_4_6_1_j_mono
#print axioms TIO.VerticalControl.rwExpSurplus
#print axioms TIO.VerticalControl.rwAggWelfare
#print axioms TIO.VerticalControl.rwManufProfit
#print axioms TIO.VerticalControl.rwRetailProfit
#print axioms TIO.VerticalControl.claim_4_6_1_welfare
#print axioms TIO.VerticalControl.rwCompPrices
#print axioms TIO.VerticalControl.rwTerrPrice
#print axioms TIO.VerticalControl.rwTerrPrices
#print axioms TIO.VerticalControl.IsRWCompOptimal
#print axioms TIO.VerticalControl.IsRWTerrOptimal
#print axioms TIO.VerticalControl.rw_retail_comp
#print axioms TIO.VerticalControl.rw_retail_terr
#print axioms TIO.VerticalControl.rw_manuf_comp
#print axioms TIO.VerticalControl.rw_manuf_terr
#print axioms TIO.VerticalControl.rw_surplus_comp
#print axioms TIO.VerticalControl.rw_surplus_terr
#print axioms TIO.VerticalControl.rw_retail_terr_expect
#print axioms TIO.VerticalControl.claim_4_6_1_variance
#print axioms TIO.VerticalControl.rw_concave_chord
#print axioms TIO.VerticalControl.rw_concave_spread
#print axioms TIO.VerticalControl.rw_concave_mean
#print axioms TIO.VerticalControl.rw_concave_accept
#print axioms TIO.VerticalControl.rw_min_mean
#print axioms TIO.VerticalControl.rw_min_accept
#print axioms TIO.VerticalControl.rw_min_comp_iff
#print axioms TIO.VerticalControl.rw_concave_comp_iff
#print axioms TIO.VerticalControl.rw_comp_optimal_eq
#print axioms TIO.VerticalControl.rw_comp_optimal_of
#print axioms TIO.VerticalControl.footnote_4_46
#print axioms TIO.VerticalControl.footnote_4_47_choice
#print axioms TIO.VerticalControl.footnote_4_47
#print axioms TIO.VerticalControl.claim_4_6_1_k_wholesale
#print axioms TIO.VerticalControl.rw_prop2_core
#print axioms TIO.VerticalControl.claim_4_6_1_prop2
#print axioms TIO.VerticalControl.rw_proposition_2
#print axioms TIO.VerticalControl.claim_4_6_1_prop2_min
#print axioms TIO.VerticalControl.rw_terr_optimal_riskNeutral
#print axioms TIO.VerticalControl.claim_4_6_1_k_riskNeutral
#print axioms TIO.VerticalControl.claim_4_6_1_k
#print axioms TIO.VerticalControl.claim_4_6_1_k_strict_min
#print axioms TIO.VerticalControl.claim_4_6_1_prop2_instance
#print axioms TIO.VerticalControl.claim_4_6_1_prop2_planner
#print axioms TIO.VerticalControl.claim_4_6_1_k_strict_min_instance
#print axioms TIO.VerticalControl.IsRWRPMOptimal
#print axioms TIO.VerticalControl.rwTotalProfit
#print axioms TIO.VerticalControl.rw_manuf_split
#print axioms TIO.VerticalControl.rw_rpm_total
#print axioms TIO.VerticalControl.rw_rpm_total_vertex
#print axioms TIO.VerticalControl.rw_rpm_optimal_riskNeutral
#print axioms TIO.VerticalControl.rw_rpm_optimal_eq
#print axioms TIO.VerticalControl.rw_surplus_rpm
#print axioms TIO.VerticalControl.footnote_4_48_welfare
#print axioms TIO.VerticalControl.footnote_4_48_surplus
#print axioms TIO.VerticalControl.footnote_4_48_counterexample
#print axioms TIO.VerticalControl.rw_welfareCRS_eq
#print axioms TIO.VerticalControl.claim_4_6_1_l
#print axioms TIO.VerticalControl.claim_4_6_1_k_strict_improve
#print axioms TIO.VerticalControl.claim_4_6_1_k_strict
#print axioms TIO.VerticalControl.claim_4_6_1_k_strict_instance
#print axioms TIO.VerticalControl.footnote_4_48_welfare_gap
#print axioms TIO.VerticalControl.footnote_4_48_welfare_concave
#print axioms TIO.VerticalControl.rw_rpm_optimal_demandOnly
#print axioms TIO.VerticalControl.footnote_4_48_welfare_demandOnly
#print axioms TIO.VerticalControl.fcUnifExp
#print axioms TIO.VerticalControl.fcProb
#print axioms TIO.VerticalControl.fcCdf
#print axioms TIO.VerticalControl.fcCdf_of_nonpos
#print axioms TIO.VerticalControl.fcCdf_of_one_le
#print axioms TIO.VerticalControl.fcCdf_of_mem
#print axioms TIO.VerticalControl.fc_unifExp_split
#print axioms TIO.VerticalControl.fc_exp_ite
#print axioms TIO.VerticalControl.fc_prob
#print axioms TIO.VerticalControl.fcIntegratedCost
#print axioms TIO.VerticalControl.fcIntegratedCost_cdf
#print axioms TIO.VerticalControl.fcIntegratedCost_eq
#print axioms TIO.VerticalControl.fcIntegratedCost_ge
#print axioms TIO.VerticalControl.claim_4_6_2_a
#print axioms TIO.VerticalControl.claim_4_6_2_a_strict
#print axioms TIO.VerticalControl.fcSocialCost
#print axioms TIO.VerticalControl.fcSocialCost_eq
#print axioms TIO.VerticalControl.claim_4_6_2_b
#print axioms TIO.VerticalControl.fcEntrantProfit
#print axioms TIO.VerticalControl.fc_entrant_best
#print axioms TIO.VerticalControl.fcBuyerPay
#print axioms TIO.VerticalControl.fcIncProfit
#print axioms TIO.VerticalControl.fcEntProfit
#print axioms TIO.VerticalControl.fcBuyerPay_eq
#print axioms TIO.VerticalControl.fc_pair_exp
#print axioms TIO.VerticalControl.fc_inc_exp
#print axioms TIO.VerticalControl.claim_4_6_2_c
#print axioms TIO.VerticalControl.fcBertEntrant
#print axioms TIO.VerticalControl.fcBertIncumbent
#print axioms TIO.VerticalControl.IsFCBertrandNash
#print axioms TIO.VerticalControl.fcMonopolyProfit
#print axioms TIO.VerticalControl.fcNoContractPrice
#print axioms TIO.VerticalControl.claim_4_6_2_d
#print axioms TIO.VerticalControl.claim_4_6_2_e
#print axioms TIO.VerticalControl.footnote_4_60
#print axioms TIO.VerticalControl.claim_4_6_2_f
#print axioms TIO.VerticalControl.claim_4_6_2_g
#print axioms TIO.VerticalControl.rsGame
#print axioms TIO.VerticalControl.rs_rev_ne
#print axioms TIO.VerticalControl.rs_nash_symm_iff
#print axioms TIO.VerticalControl.rsCrossElasticity
#print axioms TIO.VerticalControl.rsResponseElasticity
#print axioms TIO.VerticalControl.rsDirectProfit
#print axioms TIO.VerticalControl.review_exercise_19_i
#print axioms TIO.VerticalControl.rsBrandPrice
#print axioms TIO.VerticalControl.rsRetailGame
#print axioms TIO.VerticalControl.rs_retailGame_nash_iff
#print axioms TIO.VerticalControl.review_exercise_19_ii_bertrand
#print axioms TIO.VerticalControl.rsTwoRetailerPayoff
#print axioms TIO.VerticalControl.review_exercise_19_ii
#print axioms TIO.VerticalControl.review_exercise_19_ii_outcome
#print axioms TIO.VerticalControl.rsETRetailProfit
#print axioms TIO.VerticalControl.IsRSRetailNash
#print axioms TIO.VerticalControl.rsETPayoff
#print axioms TIO.VerticalControl.rsETProfit
#print axioms TIO.VerticalControl.review_exercise_19_iii_fee
#print axioms TIO.VerticalControl.review_exercise_19_iii
#print axioms TIO.VerticalControl.review_exercise_19_iii_markup
#print axioms TIO.VerticalControl.rsLinDemand
#print axioms TIO.VerticalControl.rsLinDemandPos
#print axioms TIO.VerticalControl.rsLinMonopolyDemand
#print axioms TIO.VerticalControl.rsLinResponse
#print axioms TIO.VerticalControl.rs_linPos_bertrand
#print axioms TIO.VerticalControl.review_exercise_19_i_instance
#print axioms TIO.VerticalControl.review_exercise_19_ii_instance
#print axioms TIO.VerticalControl.rs_linResponse_retailNash
#print axioms TIO.VerticalControl.review_exercise_19_iii_instance
#print axioms TIO.VerticalControl.review_exercise_19_iii_private
