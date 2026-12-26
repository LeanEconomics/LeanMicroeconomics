/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.SymmetricModel
import KrishnaPrivateValues.HighestRivalValue

/-!
# First-price auctions

Krishna, *Auction Theory*, §2.3 (pp. 13-16). Values are independent draws from a distribution `F` on
`[0, ω]`, `ω = ∞` allowed, there are `N ≥ 2` bidders, and `G = F^{N-1}`.

* `firstPrice_interimPayoff`: the expected profit from the bid `b ≥ 0` is `Prob[Win] (x - b)`; if
  the others follow an increasing `β` and `b = β(z)` it is `G(z) (x - β(z))`.
* `proposition_2_2`: `β^I(x) = E[Y₁ | Y₁ < x]` is a symmetric equilibrium. The bid `β(x)` is optimal
  at every `x ∈ [0, ω]` against every real bid, including those outside the range of `β`.
* The derivation of `β` as a necessary condition: `equation_2_2`, `equation_2_3`, `claim_2_e`, and
  `proposition_2_2_unique`: every symmetric equilibrium that is strictly increasing on `[0, ω]`
  with nonnegative bids equals `β^I` there. Differentiability is not needed for uniqueness.
* `claim_2_g` is the loss from a wrong bid (Figure 2.1), `claim_2_h` the effect of the number of
  bidders on the shading `x - β(x)`.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Expected profits -/

/-- **p. 14** (Krishna): the expected profit from the bid `b` is the probability of winning times
`x - b`. -/
theorem firstPrice_interimPayoff (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (x b : ℝ) :
    (firstPrice ι r).interimPayoff μ β i x b = winChance r μ β i b * (x - b) := by
  simp only [Format.interimPayoff, firstPrice_payoff, Function.update_self]
  exact integral_mul_const _ _

/-- **p. 14** (Krishna): if the others follow the increasing strategy `β`, the expected profit from
the bid `β(z) ≥ 0` is `G(z) (x - β(z))`. In the book's notation `z = β⁻¹(b)`. -/
theorem firstPrice_interimPayoff_symmetric {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) (x : ℝ) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (h0 : 0 ≤ β z) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
      D.F z ^ (Fintype.card ι - 1) * (x - β z) := by
  rw [firstPrice_interimPayoff, winChance_symmetric hβ i hz h0]

/-- The expected profit from bidding `β^I(z)` with value `x`:
`G(z) (x - z) + ∫₀ᶻ G(y) dy` (Krishna, p. 15). -/
theorem firstPrice_profit_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    D.F z ^ (N - 1) * (x - firstPriceBid D N z) =
      D.F z ^ (N - 1) * (x - z) + ∫ y in (0 : ℝ)..z, D.F y ^ (N - 1) := by
  rw [mul_sub, firstPriceBid_F_mul D hN hz]; ring

/-- The loss from bidding `β^I(z)` instead of `β^I(x)` with value `x` is
`G(z) (z - x) - ∫ₓᶻ G(y) dy ≥ 0`, whether `z ≥ x` or `z ≤ x` (Krishna, p. 15). -/
theorem firstPrice_loss (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x z : ℝ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) :
    D.F x ^ (N - 1) * (x - firstPriceBid D N x) - D.F z ^ (N - 1) * (x - firstPriceBid D N z) =
        D.F z ^ (N - 1) * (z - x) - ∫ y in x..z, D.F y ^ (N - 1) ∧
      0 ≤ D.F z ^ (N - 1) * (z - x) - ∫ y in x..z, D.F y ^ (N - 1) := by
  have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  have hm : Monotone fun y => D.F y ^ (N - 1) := fun a b hab =>
    pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _
  constructor
  · rw [firstPrice_profit_eq D hN x hx, firstPrice_profit_eq D hN x hz,
      ← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 z)
        (hc.intervalIntegrable 0 x)]
    ring
  · rcases le_total x z with h | h
    · have := intervalIntegral.integral_mono_on h (hc.intervalIntegrable x z)
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) fun t ht => hm ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      nlinarith
    · have := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) (hc.intervalIntegrable z x)
        fun t ht => hm ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]
      nlinarith

/-! ### Proposition 2.2 -/

/-- The bids `β^I(z)`, `z ∈ [0, ω]`, and the bids above all of them are all the nonnegative
bids. -/
theorem firstPriceBid_cover (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    (∃ z ∈ closedSupport D.ω, firstPriceBid D N z = b) ∨
      ∀ y ∈ openSupport D.ω, firstPriceBid D N y < b := by
  by_cases h : ∀ y ∈ openSupport D.ω, firstPriceBid D N y < b
  · exact Or.inr h
  · push Not at h
    obtain ⟨y, hy, hle⟩ := h
    obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc hy.1.le
      (firstPriceBid_continuous D hN).continuousOn
      (show b ∈ Set.Icc (firstPriceBid D N 0) (firstPriceBid D N y) from
        ⟨by rwa [firstPriceBid_of_nonpos D hN le_rfl], hle⟩)
    exact Or.inl ⟨z, ⟨hz.1, (EReal.coe_le_coe_iff.2 hz.2).trans hy.2.le⟩, hzb⟩

/-- **Proposition 2.2** (Krishna, p. 15). In a first-price auction with `N ≥ 2` bidders whose values
are independent draws from `F` on `[0, ω]`, the strategy

`β^I(x) = E[Y₁ | Y₁ < x]`,

where `Y₁` is the highest of `N - 1` independently drawn values, is a symmetric equilibrium: if the
others follow it, the bid `β^I(x)` maximizes the expected profit of a bidder with value `x` over all
bids, for every `x ∈ [0, ω]`. The mean of `F` need not be finite, and `ω` may be infinite. -/
theorem proposition_2_2 [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).IsSymmetricEq D (firstPriceBid D (Fintype.card ι)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := firstPriceBid_strictMonoOn D hN
  rw [Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
    (firstPriceBid_monotone D hN).measurable.aemeasurable]
  intro i x hx b
  rw [firstPrice_interimPayoff_symmetric hβ i x hx (firstPriceBid_nonneg D hN x)]
  have hprofit : 0 ≤ D.F x ^ (Fintype.card ι - 1) *
      (x - firstPriceBid D (Fintype.card ι) x) := by
    rw [firstPrice_profit_eq D hN x hx.1, sub_self, mul_zero, zero_add]
    exact intervalIntegral.integral_nonneg hx.1 fun y _ => pow_nonneg (D.F_nonneg y) _
  have key : ∀ z, 0 ≤ z → D.F z ^ (Fintype.card ι - 1) *
      (x - firstPriceBid D (Fintype.card ι) z) ≤ D.F x ^ (Fintype.card ι - 1) *
        (x - firstPriceBid D (Fintype.card ι) x) := fun z hz => by
    have := firstPrice_loss D hN hx.1 hz
    linarith [this.1, this.2]
  rcases lt_or_ge b 0 with hb | hb
  · rwa [firstPrice_interimPayoff, winChance_of_lt_reserve _ _ i hb, zero_mul]
  rcases firstPriceBid_cover D hN hb with ⟨z, hz, rfl⟩ | habove
  · rw [firstPrice_interimPayoff_symmetric hβ i x hz hb]
    exact key z hz.1
  · -- `b` is above all bids: compare with `β(z)` as `z → ω`
    rw [firstPrice_interimPayoff, winChance_of_forall_lt hβ i hb habove, one_mul]
    have := upperEnd_neBot D.ω_pos
    have hlim : Tendsto (fun z => D.F z ^ (Fintype.card ι - 1) * (x - b)) (upperEnd D.ω)
        (𝓝 (x - b)) := by
      simpa using (D.F_tendsto_upperEnd.pow (Fintype.card ι - 1)).mul_const (x - b)
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_upperEnd (x := 0) (by simpa using D.ω_pos)] with z hz
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (D.F_nonneg z) _)) (key z hz.1.le)
    linarith [habove z hz]

/-- The equilibrium profit of a bidder with value `x` is `∫₀ˣ G(y) dy`. -/
theorem proposition_2_2_profit [Nontrivial ι] (D : ValueDist) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law)
      (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) =
        ∫ y in (0 : ℝ)..x, D.F y ^ (Fintype.card ι - 1) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [firstPrice_interimPayoff_symmetric (firstPriceBid_strictMonoOn D hN) i x hx
    (firstPriceBid_nonneg D hN x), firstPrice_profit_eq D hN x hx.1, sub_self, mul_zero, zero_add]

omit [DecidableEq ι] in
/-- **p. 15** (Krishna): in equilibrium the bidder with the highest value wins, so the first-price
auction is efficient. -/
theorem firstPrice_isEfficient [Nontrivial ι] (D : ValueDist) :
    (firstPrice ι 0).IsEfficient (fun _ => D.law) fun _ => firstPriceBid D (Fintype.card ι) :=
  Format.isEfficient_of_strictMonoOn (firstPriceBid_strictMonoOn D Fintype.one_lt_card)
    fun x _ => firstPriceBid_nonneg D Fintype.one_lt_card x

/-! ### Remarks on optimal bids -/

/-- **p. 14** (Krishna): bidding one's value yields an expected profit of `0`, for any behaviour of
the others. -/
theorem claim_2_c (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (x : ℝ) :
    (firstPrice ι 0).interimPayoff μ β i x x = 0 := by
  rw [firstPrice_interimPayoff, sub_self, mul_zero]

/-- **p. 14** (Krishna): "no bidder would bid an amount equal to his value". If the others follow an
increasing strategy with nonnegative bids, and a bidder with value `x` can win with positive
probability by some bid below `x`, then that bid is better than `x`. -/
theorem claim_2_c_strict {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (i : ι) {x z : ℝ} (hz : z ∈ closedSupport D.ω) (hz0 : 0 < z) (h0 : 0 ≤ β z) (hzx : β z < x) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x x <
      (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) := by
  rw [claim_2_c, firstPrice_interimPayoff_symmetric hβ i x hz h0]
  exact mul_pos (pow_pos (D.F_pos hz0) _) (sub_pos.2 hzx)

/-- **p. 14** (Krishna): it is never optimal to bid more than `β(ω)`. If `c` is an upper bound of
the others' bids and `b > c`, a slightly lower bid still wins for sure and costs less. -/
theorem claim_2_d {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι)
    (x : ℝ) {b c : ℝ} (hc : 0 ≤ c) (hbound : ∀ y ∈ openSupport D.ω, β y ≤ c) (hb : c < b) :
    ∃ b' < b, (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x b <
      (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x b' := by
  refine ⟨(b + c) / 2, by linarith, ?_⟩
  rw [firstPrice_interimPayoff, firstPrice_interimPayoff,
    winChance_of_forall_lt hβ i (hc.trans hb.le) fun y hy => (hbound y hy).trans_lt hb,
    winChance_of_forall_lt hβ i (by linarith) fun y hy => (hbound y hy).trans_lt (by linarith)]
  linarith

/-! ### The derivation: necessary conditions -/

/-- What an increasing symmetric equilibrium means for the function `G(z) (x - β(z))`. -/
theorem firstPrice_eq_condition [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x z : ℝ} (hx : x ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) :
    D.F z ^ (Fintype.card ι - 1) * (x - β z) ≤ D.F x ^ (Fintype.card ι - 1) * (x - β x) := by
  have i : ι := Classical.arbitrary ι
  have h := (Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
    (aemeasurable_of_monotoneOn hβ.monotoneOn)).1 heq i x hx (β z)
  rwa [firstPrice_interimPayoff_symmetric hβ i x hz (h0 z hz),
    firstPrice_interimPayoff_symmetric hβ i x hx (h0 x hx)] at h

/-- In an increasing symmetric equilibrium nobody bids more than his value. -/
theorem firstPrice_eq_le [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x : ℝ} (hx : x ∈ closedSupport D.ω)
    (hx0 : 0 < x) : β x ≤ x := by
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have h := firstPrice_eq_condition hβ h0 heq hx
    (z := 0) ⟨le_rfl, by simpa using D.ω_pos.le⟩
  rw [D.F_zero, zero_pow hN, zero_mul] at h
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h (pow_pos (D.F_pos hx0) _))

/-- **p. 14** (Krishna): `β(0) = 0` in an increasing symmetric equilibrium. A bidder with value `0`
wins with probability zero whatever he bids in `[0, β(0)]`, so his own optimality does not give
this. It follows from the optimality of the bids at small positive values. -/
theorem claim_2_e [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) : β 0 = 0 := by
  have hz : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (h0 0 hz)
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hpos : 0 < min ε c := lt_min hε hc.1
  have hm : min ε c ∈ closedSupport D.ω :=
    ⟨hpos.le, (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans hc.2.le⟩
  have h1 := hβ hz hm hpos
  have h2 := firstPrice_eq_le hβ h0 heq hm hpos
  linarith [min_le_left ε c]

/-- The increments of the equilibrium profit `U(x) = G(x) (x - β(x))` lie between `G(x) (y - x)` and
`G(y) (y - x)`. -/
theorem firstPrice_eq_increment [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x y : ℝ} (hx : x ∈ closedSupport D.ω)
    (hy : y ∈ closedSupport D.ω) :
    D.F x ^ (Fintype.card ι - 1) * (y - x) ≤
      D.F y ^ (Fintype.card ι - 1) * (y - β y) - D.F x ^ (Fintype.card ι - 1) * (x - β x) := by
  have h := firstPrice_eq_condition hβ h0 heq hy hx
  nlinarith

/-- **p. 15** (Krishna), the derivation of (2.4), without assuming differentiability: a symmetric
equilibrium that is strictly increasing on `[0, ω]`, with nonnegative bids, equals
`β^I(x) = E[Y₁ | Y₁ < x]` at every `x ∈ [0, ω]`. -/
theorem proposition_2_2_unique [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ x ∈ closedSupport D.ω, 0 ≤ β x)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) :
    Set.EqOn β (firstPriceBid D (Fintype.card ι)) (closedSupport D.ω) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set m := Fintype.card ι - 1 with hm
  have hm0 : m ≠ 0 := by omega
  have hz : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  have hc : Continuous fun y => D.F y ^ m := D.F_continuous.pow _
  have hmono : Monotone fun y => D.F y ^ m := fun a b hab =>
    pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _
  intro x hx
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, claim_2_e hβ h0 heq, firstPriceBid_of_nonpos D hN le_rfl]
  -- the profit `U` minus `∫₀ˣ G` is constant on `[0, x]`, because its derivative is `0`
  set W : ℝ → ℝ := fun y => D.F y ^ m * (y - β y) - ∫ t in (0 : ℝ)..y, D.F t ^ m with hW
  have hmem : ∀ y ∈ Set.Icc 0 x, y ∈ closedSupport D.ω := fun y hy =>
    ⟨hy.1, (EReal.coe_le_coe_iff.2 hy.2).trans hx.2⟩
  have hbound : ∀ a ∈ Set.Icc 0 x, ∀ b ∈ Set.Icc 0 x, a ≤ b →
      |W b - W a| ≤ (D.F b ^ m - D.F a ^ m) * (b - a) := by
    intro a ha b hb hab
    have h1 := firstPrice_eq_increment hβ h0 heq (hmem a ha) (hmem b hb)
    have h2 := firstPrice_eq_increment hβ h0 heq (hmem b hb) (hmem a ha)
    have h3 := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (μ := volume) (c := D.F a ^ m)) (hc.intervalIntegrable a b)
      fun t ht => hmono ht.1
    have h4 := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable a b)
      (intervalIntegrable_const (μ := volume) (c := D.F b ^ m)) fun t ht => hmono ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
    have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
    simp only [hW]
    rw [← hm] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith
  have hW0 : W 0 = 0 := by simp [hW, D.F_zero, hm0]
  have hWx : W x = 0 := by
    -- split `[0, x]` into `n` equal parts
    have hn : ∀ n : ℕ, 0 < n → |W x| ≤ x / n := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      set p : ℕ → ℝ := fun k => k * (x / n) with hp
      have hstep : ∀ k, p (k + 1) - p k = x / n := fun k => by simp only [hp]; push_cast; ring
      have hd : 0 < x / n := div_pos hx0 hn'
      have hpm : ∀ k ≤ n, p k ∈ Set.Icc 0 x := fun k hk => by
        have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
        refine ⟨by positivity, ?_⟩
        calc (k : ℝ) * (x / n) ≤ n * (x / n) := mul_le_mul_of_nonneg_right hk' hd.le
          _ = x := by field_simp
      have hpn : p n = x := by simp only [hp]; field_simp
      have hp0 : p 0 = 0 := by simp [hp]
      have hind : ∀ k ≤ n, |W (p k)| ≤ D.F (p k) ^ m * (x / n) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [hp0, hW0, abs_zero]
          exact mul_nonneg (pow_nonneg (D.F_nonneg _) _) hd.le
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hbound _ (hpm k (by omega)) _ (hpm (k + 1) hk) (by linarith [hstep k])
          rw [hstep k] at h2
          have h3 := abs_add_le (W (p (k + 1)) - W (p k)) (W (p k))
          rw [sub_add_cancel] at h3
          linarith
      have h1 := hind n le_rfl
      rw [hpn] at h1
      refine h1.trans (mul_le_of_le_one_left hd.le (pow_le_one₀ (D.F_nonneg x) (D.F_le_one x)))
    have hlim : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat x
    have := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hn)
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  have hG : 0 < D.F x ^ m := pow_pos (D.F_pos hx0) _
  have h1 := firstPrice_profit_eq D hN x hx.1
  rw [sub_self, mul_zero, zero_add, ← hm] at h1
  have h2 : D.F x ^ m * (x - β x) = D.F x ^ m * (x - firstPriceBid D (Fintype.card ι) x) := by
    rw [h1]; exact sub_eq_zero.1 hWx
  have h3 := mul_left_cancel₀ hG.ne' h2
  linarith

/-- The derivative of `G = F^{N-1}` is `g = (N-1) F^{N-2} f`, the density of `Y₁`. -/
theorem hasDerivAt_F_pow (D : ValueDist) (m : ℕ) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun y => D.F y ^ m) (highestPDF D m x) x := by
  simpa [highestPDF] using (D.hasDerivAt_F hx).fun_pow m

/-- **(2.2)** (Krishna, p. 14), the first-order condition. Suppose that the others follow the
increasing strategy `β`, that `β` is differentiable at `z ∈ (0, ω)` with `β'(z) ≠ 0`, and that the
bid `b = β(z)`, `z = β⁻¹(b)`, is optimal for a bidder with value `x`. Then

`g(β⁻¹(b)) / β'(β⁻¹(b)) (x - b) - G(β⁻¹(b)) = 0`,

and the left-hand side is the derivative at `b` of the expected profit `G(β⁻¹(b)) (x - b)`. Here
`β⁻¹` is any inverse of `β` on `(0, ω)`. -/
theorem equation_2_2 [Nontrivial ι] {D : ValueDist} {β γ : ℝ → ℝ} {β' : ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ y ∈ closedSupport D.ω, 0 ≤ β y)
    (hcont : ContinuousOn β (openSupport D.ω)) (hγ : ∀ y ∈ openSupport D.ω, γ (β y) = y)
    (i : ι) (x : ℝ) {z : ℝ} (hz : z ∈ openSupport D.ω) (hd : HasDerivAt β β' z) (hne : β' ≠ 0)
    (hopt : ∀ b, (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
      (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β z)) :
    HasDerivAt (fun b => D.F (γ b) ^ (Fintype.card ι - 1) * (x - b))
        (highestPDF D (Fintype.card ι - 1) (γ (β z)) / β' * (x - β z) -
          D.F (γ (β z)) ^ (Fintype.card ι - 1)) (β z) ∧
      highestPDF D (Fintype.card ι - 1) (γ (β z)) / β' * (x - β z) -
        D.F (γ (β z)) ^ (Fintype.card ι - 1) = 0 := by
  have hopen := isOpen_openSupport D.ω
  have hsub := openSupport_subset_closedSupport D.ω
  -- `β` maps neighbourhoods of `z` to neighbourhoods of `β z`
  have himage : ∀ s ∈ 𝓝 z, β '' (s ∩ openSupport D.ω) ∈ 𝓝 (β z) := by
    intro s hs
    obtain ⟨a, c, hzac, hac⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (Filter.inter_mem hs (hopen.mem_nhds hz))
    obtain ⟨a', ha1, ha2⟩ := exists_between hzac.1
    obtain ⟨c', hc1, hc2⟩ := exists_between hzac.2
    have hIcc : Set.Icc a' c' ⊆ s ∩ openSupport D.ω := fun t ht =>
      hac ⟨ha1.trans_le ht.1, ht.2.trans_lt hc2⟩
    have hle : a' ≤ c' := (ha2.trans hc1).le
    have hiv := intermediate_value_Icc hle (hcont.mono fun t ht => (hIcc ht).2)
    refine mem_of_superset (Icc_mem_nhds ?_ ?_) (hiv.trans (Set.image_mono hIcc))
    · exact hβ (hsub (hIcc (Set.left_mem_Icc.2 hle)).2) (hsub hz) ha2
    · exact hβ (hsub hz) (hsub (hIcc (Set.right_mem_Icc.2 hle)).2) hc1
  have hγz := hγ z hz
  have hγcont : ContinuousAt γ (β z) := by
    intro s hs
    rw [hγz] at hs
    refine mem_map.2 (mem_of_superset (himage s hs) ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_preimage, hγ t ht.2]
    exact ht.1
  have hinv : ∀ᶠ b in 𝓝 (β z), β (γ b) = b ∧ γ b ∈ openSupport D.ω := by
    refine mem_of_superset (himage Set.univ univ_mem) ?_
    rintro _ ⟨t, ht, rfl⟩
    change β (γ (β t)) = β t ∧ γ (β t) ∈ openSupport D.ω
    rw [hγ t ht.2]
    exact ⟨rfl, ht.2⟩
  have hγd : HasDerivAt γ β'⁻¹ (β z) :=
    HasDerivAt.of_local_left_inverse hγcont (by rwa [hγz]) hne (hinv.mono fun b hb => hb.1)
  have hder : HasDerivAt (fun b => D.F (γ b) ^ (Fintype.card ι - 1) * (x - b))
      (highestPDF D (Fintype.card ι - 1) (γ (β z)) / β' * (x - β z) -
        D.F (γ (β z)) ^ (Fintype.card ι - 1)) (β z) := by
    have h1 := (hasDerivAt_F_pow D (Fintype.card ι - 1) (by rwa [hγz] : γ (β z) ∈ _)).comp (β z) hγd
    have h2 := h1.mul ((hasDerivAt_id (β z)).const_sub x)
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, id_eq]
    ring
  refine ⟨hder, ?_⟩
  refine IsLocalMax.hasDerivAt_eq_zero (f := fun b => D.F (γ b) ^ (Fintype.card ι - 1) * (x - b))
    (a := β z) ?_ hder
  filter_upwards [hinv] with b hb
  have hmem := hsub hb.2
  have h1 := hopt b
  rw [firstPrice_interimPayoff_symmetric hβ i x (hsub hz) (h0 z (hsub hz))] at h1
  rw [hγz]
  calc D.F (γ b) ^ (Fintype.card ι - 1) * (x - b)
      = (firstPrice ι 0).interimPayoff (fun _ => D.law) (fun _ => β) i x (β (γ b)) := by
        rw [firstPrice_interimPayoff_symmetric hβ i x hmem (h0 _ hmem), hb.1]
    _ ≤ _ := by rw [hb.1]; exact h1

/-- **(2.3)** (Krishna, p. 14): an increasing symmetric equilibrium satisfies
`G(x) β'(x) + g(x) β(x) = x g(x)` wherever it is differentiable in `(0, ω)`, or equivalently
`d/dx (G(x) β(x)) = x g(x)`. -/
theorem equation_2_3 [Nontrivial ι] {D : ValueDist} {β : ℝ → ℝ} {β' : ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (h0 : ∀ y ∈ closedSupport D.ω, 0 ≤ β y)
    (heq : (firstPrice ι 0).IsSymmetricEq D β) {x : ℝ} (hx : x ∈ openSupport D.ω)
    (hd : HasDerivAt β β' x) :
    D.F x ^ (Fintype.card ι - 1) * β' + highestPDF D (Fintype.card ι - 1) x * β x =
        x * highestPDF D (Fintype.card ι - 1) x ∧
      HasDerivAt (fun y => D.F y ^ (Fintype.card ι - 1) * β y)
        (x * highestPDF D (Fintype.card ι - 1) x) x := by
  have hsub := openSupport_subset_closedSupport D.ω
  have hG := hasDerivAt_F_pow D (Fintype.card ι - 1) hx
  have hder := hG.mul (hd.const_sub x)
  have hmax : IsLocalMax (fun z => D.F z ^ (Fintype.card ι - 1) * (x - β z)) x := by
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with z hz
    exact firstPrice_eq_condition hβ h0 heq (hsub hx) (hsub hz)
  have hzero := hmax.hasDerivAt_eq_zero hder
  have h1 : D.F x ^ (Fintype.card ι - 1) * β' + highestPDF D (Fintype.card ι - 1) x * β x =
      x * highestPDF D (Fintype.card ι - 1) x := by linarith
  exact ⟨h1, (hG.mul hd).congr_deriv (by linarith)⟩

/-- The derivative of `β^I` on `(0, ω)`, from (2.3): `β'(x) = g(x) (x - β(x)) / G(x) > 0`. In
particular `β'(x) ≠ 0`, as (2.2) requires. -/
theorem firstPriceBid_hasDerivAt (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstPriceBid D N)
        (highestPDF D (N - 1) x * (x - firstPriceBid D N x) / D.F x ^ (N - 1)) x ∧
      0 < highestPDF D (N - 1) x * (x - firstPriceBid D N x) / D.F x ^ (N - 1) := by
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx.1) _
  have hc : Continuous fun y => D.F y ^ (N - 1) := D.F_continuous.pow _
  have hg := hasDerivAt_F_pow D (N - 1) hx
  have hg0 : 0 < highestPDF D (N - 1) x :=
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < N - 1)) (pow_pos (D.F_pos hx.1) _))
      (D.f_pos_of_mem hx)
  constructor
  · have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    have h1 := (hasDerivAt_id x).sub (hint.div hg hG.ne')
    have h2 : firstPriceBid D N =ᶠ[𝓝 x]
        fun y => y - (∫ t in (0 : ℝ)..y, D.F t ^ (N - 1)) / D.F y ^ (N - 1) := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      rw [firstPriceBid_eq_sub D hN hy, intervalIntegral.integral_div]
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [h2.eq_of_nhds]
    field_simp
    ring
  · exact div_pos (mul_pos hg0 (sub_pos.2 (firstPriceBid_mem_Ioo D hN hx.1).2)) hG

omit [DecidableEq ι] in
/-- (2.2) at the equilibrium strategy: with value `x ∈ (0, ω)` the bid `β^I(x)` satisfies the
first-order condition. So the hypotheses of `equation_2_2` can be met for every distribution. -/
theorem equation_2_2_equilibrium [Nontrivial ι] (D : ValueDist) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    highestPDF D (Fintype.card ι - 1) x / deriv (firstPriceBid D (Fintype.card ι)) x *
        (x - firstPriceBid D (Fintype.card ι) x) - D.F x ^ (Fintype.card ι - 1) = 0 := by
  classical
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := firstPriceBid_strictMonoOn D hN
  have hsub := openSupport_subset_closedSupport D.ω
  have hd := firstPriceBid_hasDerivAt D hN hx
  have hinv : ∀ y ∈ openSupport D.ω, Function.invFunOn (firstPriceBid D (Fintype.card ι))
      (openSupport D.ω) (firstPriceBid D (Fintype.card ι) y) = y := fun y hy =>
    (hβ.mono hsub).injOn.leftInvOn_invFunOn hy
  have i : ι := Classical.arbitrary ι
  have h := (equation_2_2 hβ (fun y _ => firstPriceBid_nonneg D hN y)
    (firstPriceBid_continuous D hN).continuousOn hinv i x hx hd.1 hd.2.ne'
    ((Format.isSymmetricEq_iff (firstPrice_isMeasurable 0)
      (firstPriceBid_monotone D hN).measurable.aemeasurable).1 (proposition_2_2 D) i x
        (hsub hx))).2
  rwa [hinv x hx, ← hd.1.deriv] at h

/-! ### Losses and shading -/

/-- **Figure 2.1** (Krishna, p. 16): the loss from bidding `β(z)` instead of `β(x)` is the area
between `G` and the horizontal line at `G(z)`, over the interval between `x` and `z`. -/
theorem claim_2_g [Nontrivial ι] (D : ValueDist) (i : ι) {x z : ℝ} (hx : x ∈ closedSupport D.ω)
    (hz : z ∈ closedSupport D.ω) :
    (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) x) -
        (firstPrice ι 0).interimPayoff (fun _ => D.law)
          (fun _ => firstPriceBid D (Fintype.card ι)) i x (firstPriceBid D (Fintype.card ι) z) =
      ∫ y in x..z, (D.F z ^ (Fintype.card ι - 1) - D.F y ^ (Fintype.card ι - 1)) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := firstPriceBid_strictMonoOn D hN
  have hc : Continuous fun y => D.F y ^ (Fintype.card ι - 1) := D.F_continuous.pow _
  rw [firstPrice_interimPayoff_symmetric hβ i x hx (firstPriceBid_nonneg D hN x),
    firstPrice_interimPayoff_symmetric hβ i x hz (firstPriceBid_nonneg D hN z),
    (firstPrice_loss D hN hx.1 hz.1).1,
    intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable x z),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **p. 16** (Krishna): the shading `x - β(x) = ∫₀ˣ (F(y)/F(x))^{N-1} dy` falls as the number of
bidders rises. -/
theorem claim_2_h_mono (D : ValueDist) {N N' : ℕ} (hN : 2 ≤ N) (hNN : N < N') {x : ℝ}
    (hx : x ∈ openSupport D.ω) : firstPriceBid D N x < firstPriceBid D N' x := by
  have hF := D.F_pos hx.1
  have hc : ∀ n : ℕ, Continuous fun y => D.F y ^ n / D.F x ^ n := fun n =>
    (D.F_continuous.pow n).div_const _
  rw [firstPriceBid_eq_sub D hN hx.1, firstPriceBid_eq_sub D (by omega) hx.1]
  refine sub_lt_sub_left ?_ x
  have hle : ∀ y ∈ Set.Icc 0 x, D.F y ^ (N' - 1) / D.F x ^ (N' - 1) ≤
      D.F y ^ (N - 1) / D.F x ^ (N - 1) := fun y hy => by
    rw [← div_pow, ← div_pow]
    exact pow_le_pow_of_le_one (div_nonneg (D.F_nonneg y) hF.le)
      ((div_le_one hF).2 (D.F_mono hy.2)) (by omega)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx.1
    (hc _).continuousOn (hc _).continuousOn (fun y hy => hle y ⟨hy.1.le, hy.2⟩)
    ⟨x / 2, ⟨by linarith [hx.1], by linarith [hx.1]⟩, ?_⟩
  rw [← div_pow, ← div_pow]
  have h2 : 0 < x / 2 := half_pos hx.1
  exact pow_lt_pow_right_of_lt_one₀ (div_pos (D.F_pos h2) hF)
    ((div_lt_one hF).2 (D.F_strictMonoOn_of_lt h2.le hx (half_lt_self hx.1))) (by omega)

/-- **p. 16** (Krishna): as the number of bidders increases, the shading tends to `0` and the
equilibrium bid `β(x)` tends to the value `x`. -/
theorem claim_2_h (D : ValueDist) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    Tendsto (fun N => firstPriceBid D N x) atTop (𝓝 x) := by
  rcases hx.1.eq_or_lt with h | hx0
  · refine (tendsto_const_nhds (x := x)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [firstPriceBid_of_nonpos D hN h.symm.le, h]
  have hF := D.F_pos hx0
  have hlim : Tendsto (fun N : ℕ => ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) / D.F x ^ (N - 1)) atTop
      (𝓝 (∫ _ in (0 : ℝ)..x, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun N =>
        ((D.F_continuous.pow (N - 1)).div_const _).aestronglyMeasurable) ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun N => Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le hx0.le] at hy
      rw [← div_pow, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (div_nonneg (D.F_nonneg y) hF.le) _)]
      exact pow_le_one₀ (div_nonneg (D.F_nonneg y) hF.le) ((div_le_one hF).2 (D.F_mono hy.2))
    · have hne : ∀ᵐ y : ℝ, y ∉ ({x} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
      filter_upwards [hne] with y hne hy
      rw [Set.uIoc_of_le hx0.le] at hy
      have hyx : y < x := lt_of_le_of_ne hy.2 hne
      have h1 : D.F y / D.F x < 1 := (div_lt_one hF).2 (D.F_strictMonoOn
        ⟨hy.1.le, (EReal.coe_le_coe_iff.2 hy.2).trans hx.2⟩ hx hyx)
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (D.F_nonneg y) hF.le) h1).comp
        (tendsto_sub_atTop_nat 1)
      refine h2.congr fun N => ?_
      simp only [Function.comp_apply, div_pow]
  have h3 := hlim.const_sub x
  rw [intervalIntegral.integral_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [firstPriceBid_eq_sub D hN hx0]

end Krishna.PrivateValues
