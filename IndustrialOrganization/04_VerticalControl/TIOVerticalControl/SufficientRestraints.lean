/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOVerticalControl.DoubleMarginalization
import TIOMonopoly.PricingExercises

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
