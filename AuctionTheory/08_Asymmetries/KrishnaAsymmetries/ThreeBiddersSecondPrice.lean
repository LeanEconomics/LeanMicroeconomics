/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.UniformSignals
import KrishnaPrivateValues.RevenueComparison

/-!
# Example 8.1: the second-price auction with three asymmetric bidders

Krishna, *Auction Theory*, pp. 113-114. Bidders 1 and 2 have the common value `x₁/2 + x₂/2` and
bidder 3 has the private value `x₃`; the signals are independent and uniform on `[0, 1]`. The
bidders are numbered `0, 1, 2` here.

* `threeValue`, `threeAuction`, `linearBids k`: the values, the second-price auction, and the
  strategies `k x₁`, `k x₂`, `x₃`.
* `example_8_1_dominant`: bidding her value is a weakly dominant strategy of bidder 3.
* `threeAuction_interim`, `example_8_1_payoff`: the expected payoff `Π₁(b, x₁)` from every bid.
* `example_8_1_best_reply`: for `7/8 ≤ k ≤ 1` the best reply to `k x₂` is a linear strategy too.
* `example_8_1_equilibrium`: `linearBids k` is an equilibrium if and only if `k = 7/8`.
* `example_8_1_price_law`, `example_8_1_revenue`: the distribution `L^II` of the price and the
  expected revenue `175/384`.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The values in Example 8.1 (Krishna, p. 114). -/
noncomputable def threeValue (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = 2 then x 2 else 1 / 2 * x 0 + 1 / 2 * x 1

/-- The second-price auction of Example 8.1. -/
noncomputable def threeAuction : IncompleteGame (fun _ : Fin 3 => ℝ) (fun _ : Fin 3 => ℝ) :=
  sealedBidGame (secondPrice (Fin 3) 0) (unitSignals 3) threeValue

/-- Bidders 1 and 2 bid `k` times their signals and bidder 3 bids her value. -/
noncomputable def linearBids (k : ℝ) (i : Fin 3) (t : ℝ) : ℝ := if i = 2 then t else k * t

theorem measurable_linearBids (k : ℝ) (i : Fin 3) : Measurable (linearBids k i) := by
  unfold linearBids; split_ifs <;> fun_prop

theorem measurable_threeValue (i : Fin 3) : Measurable (threeValue i) := by
  unfold threeValue; split_ifs <;> fun_prop

/-- **Example 8.1: bidder 3's strategy** (Krishna, p. 114). It is a weakly dominant strategy of
bidder 3 to bid her value: this is optimal whatever the signals and the bids of the others, and any
other strategy is dominated if at some value `z ≥ 0` it submits a bid `β(z) ≥ 0` other than `z`. -/
theorem example_8_1_dominant :
    threeAuction.IsAlwaysOptimal 2 (fun x => x) ∧
      ∀ β : ℝ → ℝ, (∃ z, 0 ≤ z ∧ 0 ≤ β z ∧ β z ≠ z) →
        threeAuction.Dominates 2 (fun x => x) β := by
  have hv : ∀ x : Fin 3 → ℝ, threeValue 2 x = x 2 := fun x => by simp [threeValue]
  have key : threeAuction.IsAlwaysOptimal 2 (fun x => x) := fun x a b => by
    change (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 x) ≤
      (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 x)
    rw [hv]
    exact secondPrice_payoff_le_self 0 a 2 (x 2) b
  refine ⟨key, fun β ⟨z, hz, hb, hne⟩ => ⟨fun x a => key x a _, fun _ => z, fun _ => (β z + z) / 2,
    ?_⟩⟩
  change (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 _) <
    (secondPrice (Fin 3) 0).payoff _ _ (threeValue 2 _)
  rw [hv]
  exact secondPrice_payoff_lt_self hz hb hne 2

/-! ### The expected payoff from a bid -/

/-- The profit of bidder 1 from the bid `b`, if bidder 2 has the signal `s` and bidder 3 the value
`c`, when nobody else bids exactly `b`. -/
noncomputable def threeProfit (k t b s c : ℝ) : ℝ :=
  if max (k * s) c < b then (t + s) / 2 - max (k * s) c else 0

theorem measurable_threeProfit (k t b : ℝ) :
    Measurable fun p : ℝ × ℝ => threeProfit k t b p.1 p.2 := by
  unfold threeProfit
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

theorem secondPrice_three_payoff {b y z V : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hyb : y ≠ b) (hzb : z ≠ b)
    {a : Fin 3 → ℝ} {i j : Fin 3} (hij : j ≠ i) (hi : i ≠ 2) (hj : j ≠ 2) (h1 : a i = b)
    (h2 : a j = y) (h3 : a 2 = z) :
    (secondPrice (Fin 3) 0).payoff a i V = if max y z < b then V - max y z else 0 := by
  have hall : ∀ l, l ≠ i → l = j ∨ l = 2 := by omega
  rw [secondPrice_payoff]
  split_ifs with h
  · have hh : highestRival a i = max y z := by
      refine le_antisymm ((highestRival_le_iff _ _ _).2 fun l hl => ?_) (max_le ?_ ?_)
      · rcases hall l hl with rfl | rfl
        · rw [h2]; exact le_max_left _ _
        · rw [h3]; exact le_max_right _ _
      · rw [← h2]; exact le_highestRival a hij
      · rw [← h3]; exact le_highestRival a hi.symm
    rw [winProb_of_forall_lt (h1 ▸ hb), hh, max_eq_right (hy.trans (le_max_left _ _)), one_mul]
    intro l hl
    rcases hall l hl with rfl | rfl
    · rw [h1, h2]; exact (le_max_left _ _).trans_lt h
    · rw [h1, h3]; exact (le_max_right _ _).trans_lt h
  · rcases le_max_iff.1 (not_lt.1 h) with h' | h'
    · rw [winProb_of_lt (j := j) (by rw [h1, h2]; exact lt_of_le_of_ne h' hyb.symm), zero_mul]
    · rw [winProb_of_lt (j := 2) (by rw [h1, h3]; exact lt_of_le_of_ne h' hzb.symm), zero_mul]

/-- The expected payoff of bidder 1 or 2 from a bid `b ≥ 0` as an iterated integral over the signals
of the other two bidders. -/
theorem threeAuction_interim_eq {k t b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) {i : Fin 3} (hi : i ≠ 2) :
    threeAuction.interim (linearBids k) i t b =
      ∫ s in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, threeProfit k t b s c := by
  have := isProbabilityMeasure_unitLaw
  obtain ⟨j, hij, hj⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ 2 := by revert i; decide
  have hm : Measurable fun x : Fin 3 → ℝ => (secondPrice (Fin 3) 0).payoff
      (Function.update (playAt (linearBids k) x) i b) i (threeValue i x) :=
    measurable_deviation (secondPrice_isMeasurable 0) (measurable_linearBids k)
      (measurable_threeValue i) i b
  refine (IncompleteGame.interim_indep (fun _ : Fin 3 => unitLaw)
    (fun i b x => (secondPrice (Fin 3) 0).payoff b i (threeValue i x)) (linearBids k) i t b
    hm).trans ?_
  have hint : Integrable (fun x : Fin 3 → ℝ => threeProfit k t b (x j) (x 2)) (cubeLaw 3) := by
    have hm' : Measurable fun x : Fin 3 → ℝ => threeProfit k t b (x j) (x 2) := by
      have h1 : Measurable fun x : Fin 3 → ℝ => (x j, x 2) :=
        (measurable_pi_apply j).prodMk (measurable_pi_apply 2)
      have h2 := (measurable_threeProfit k t b).comp h1
      exact h2
    refine integrable_cubeLaw hm' (C := (|t| + 1) / 2 + (k + 1)) fun x hx => ?_
    unfold threeProfit
    split_ifs
    · have h1 := hx j
      have h2 := hx 2
      have h3 : 0 ≤ max (k * x j) (x 2) := h2.1.trans (le_max_right _ _)
      have h4 : max (k * x j) (x 2) ≤ k + 1 := max_le (by nlinarith [h1.2]) (by linarith [h2.2])
      rw [abs_le]
      have := neg_abs_le t
      have := le_abs_self t
      constructor <;> linarith [h1.1, h1.2]
    · rw [abs_zero]; positivity
  have h1 : ∫ x, (secondPrice (Fin 3) 0).payoff (Function.update (playAt (linearBids k) x) i b) i
      (threeValue i (Function.update x i t)) ∂(cubeLaw 3) =
      ∫ x, threeProfit k t b (x j) (x 2) ∂(cubeLaw 3) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_cubeLaw_mem 3, ae_cubeLaw_ne j (b / k), ae_cubeLaw_ne 2 b] with x hx h1 h2
    have hv : threeValue i (Function.update x i t) = (t + x j) / 2 := by
      have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [threeValue] <;> ring
    rw [hv]
    refine secondPrice_three_payoff hb (mul_nonneg hk.le (hx j).1)
      (fun h => h1 ((eq_div_iff hk.ne').2 (by rw [mul_comm]; exact h))) h2 hij hi hj
      (Function.update_self _ _ _) ?_ ?_
    · rw [Function.update_of_ne hij]; simp [playAt, linearBids, hj]
    · rw [Function.update_of_ne hi.symm]; simp [playAt, linearBids]
  refine h1.trans ((integral_cube hint).trans ?_)
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- The expected payoff of a bidder with signal `t` who wins against the signals `s < A` and `c < B`
of the others. -/
noncomputable def threePi (k t A B : ℝ) : ℝ :=
  t * B * A / 2 + B * A ^ 2 / 4 - B ^ 2 * A / 2 - k ^ 2 * A ^ 3 / 6

/-- **The expected payoff from every bid `b ≥ 0`** in the auction of Example 8.1, if bidder 2 bids
`k x₂` with `0 < k`. A bid above `k` wins against all signals of bidder 2, and a bid above `1` wins
against all values of bidder 3. -/
theorem threeAuction_interim {k t b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hkb : k ≤ 1 ∨ b ≤ 1)
    {i : Fin 3} (hi : i ≠ 2) :
    threeAuction.interim (linearBids k) i t b = threePi k t (min (b / k) 1) (min b 1) := by
  rw [threeAuction_interim_eq hk hb hi]
  set A := min (b / k) 1
  set B := min b 1
  have hA0 : 0 ≤ A := le_min (div_nonneg hb hk.le) zero_le_one
  have hB0 : 0 ≤ B := le_min hb zero_le_one
  have hAB : ∀ s, s ≤ A → k * s ≤ B := fun s hs => by
    have h1 : k * s ≤ b := by
      have := (le_div_iff₀ hk).1 (hs.trans (min_le_left _ _)); linarith
    refine le_min h1 ?_
    rcases hkb with h | h
    · have := hs.trans (min_le_right _ _)
      nlinarith
    · exact h1.trans h
  have h1 : ∫ s in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, threeProfit k t b s c =
      ∫ s in (0 : ℝ)..A, ((t + s) / 2 * B - (B ^ 2 + (k * s) ^ 2) / 2) := by
    refine integral_cut hA0 (min_le_right _ _) (fun s h0 hs => ?_) fun s hs h1 => ?_
    · have h2 : k * s < b := by
        have := (lt_div_iff₀ hk).1 (hs.trans_le (min_le_left _ _)); linarith
      rw [← integral_max (mul_nonneg hk.le h0.le) (hAB s hs.le)]
      refine integral_cut hB0 (min_le_right _ _) (fun c _ hc => ?_) fun c hc hc1 => ?_
      · simp only [threeProfit, max_lt h2 (hc.trans_le (min_le_left _ _)), ↓reduceIte]
      · have h3 : b < c := by
          rcases min_lt_iff.1 hc with h | h
          · exact h
          · exact absurd h (lt_asymm hc1)
        simp only [threeProfit, not_lt.2 (h3.le.trans (le_max_right (k * s) c)), ↓reduceIte]
    · have h2 : b < k * s := by
        rcases min_lt_iff.1 hs with h | h
        · have := (div_lt_iff₀ hk).1 h; linarith
        · exact absurd h (lt_asymm h1)
      have h3 : ∀ c, threeProfit k t b s c = 0 := fun c => by
        simp only [threeProfit, not_lt.2 (h2.le.trans (le_max_left (k * s) c)), ↓reduceIte]
      simp [h3]
  rw [h1, integral_eq_quartic hA0 (t * B / 2 - B ^ 2 / 2) (B / 2) (-(k ^ 2 / 2)) 0 0
    fun s _ _ => by ring]
  unfold threePi
  ring

/-- **Example 8.1: the expected payoff** (Krishna, p. 114). For `0 ≤ b ≤ k ≤ 1` the expected payoff
of bidder 1 is the iterated integral in the text, and equals
`(6 x₁ b² k + 3 b³ - 8 b³ k) / (12 k²)`. -/
theorem example_8_1_payoff {k t b : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hb : 0 ≤ b) (hbk : b ≤ k)
    {i : Fin 3} (hi : i ≠ 2) :
    threeAuction.interim (linearBids k) i t b =
        ∫ x₂ in (0 : ℝ)..(b / k), ((∫ _x₃ in (0 : ℝ)..(k * x₂), ((t + x₂) / 2 - k * x₂)) +
          ∫ x₃ in (k * x₂)..b, ((t + x₂) / 2 - x₃)) ∧
      threeAuction.interim (linearBids k) i t b =
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k) := by
  have e : threeAuction.interim (linearBids k) i t b =
      1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k) := by
    rw [threeAuction_interim hk hb (Or.inl hk1) hi, min_eq_left ((div_le_one hk).2 hbk),
      min_eq_left (hbk.trans hk1), threePi]
    field_simp
    ring
  refine ⟨?_, e⟩
  rw [e, integral_eq_quartic (div_nonneg hb hk.le) (t * b / 2 - b ^ 2 / 2) (b / 2) (-(k ^ 2 / 2))
    0 0 fun s h0 hs => ?_]
  · field_simp
    ring
  · have h2 : k * s ≤ b := by have := (lt_div_iff₀ hk).1 hs; linarith
    rw [intervalIntegral.integral_const, integral_eq_quartic h2 ((t + s) / 2) (-1) 0 0 0
      fun x _ _ => by ring, smul_eq_mul]
    ring

theorem threeAuction_interim_neg {k t b : ℝ} (hb : b < 0) (i : Fin 3) :
    threeAuction.interim (linearBids k) i t b = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  change (secondPrice (Fin 3) 0).payoff _ i _ = 0
  rw [secondPrice_payoff, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]

/-- **The best reply is linear** (Krishna, p. 114). If bidder 2 bids `k x₂` with `7/8 ≤ k ≤ 1` and
bidder 3 bids her value, then for bidder 1 with the signal `t` the bid `4 k t / (8 k - 3)` is
optimal among all bids. For `k < 7/8` this bid exceeds `k` when `t` is near `1`. -/
theorem example_8_1_best_reply {k t : ℝ} (hk : 7 / 8 ≤ k) (hk1 : k ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {i : Fin 3} (hi : i ≠ 2) (b : ℝ) :
    threeAuction.interim (linearBids k) i t b ≤
      threeAuction.interim (linearBids k) i t (4 * k * t / (8 * k - 3)) := by
  have hk0 : 0 < k := by linarith
  have hd : 0 < 8 * k - 3 := by linarith
  set y := 4 * k * t / (8 * k - 3) with hy
  have hyt : 4 * k * t = y * (8 * k - 3) := by rw [hy, div_mul_cancel₀ _ hd.ne']
  have hy0 : 0 ≤ y := div_nonneg (by nlinarith [ht.1]) hd.le
  have hyk : y ≤ k := by rw [hy, div_le_iff₀ hd]; nlinarith [ht.2]
  have hval : ∀ b, 0 ≤ b → b ≤ k → threeAuction.interim (linearBids k) i t b =
      1 / (12 * k ^ 2) * ((8 * k - 3) * (3 / 2 * y * b ^ 2 - b ^ 3)) := fun b h0 h1 => by
    rw [(example_8_1_payoff hk0 hk1 h0 h1 hi).2]
    congr 1
    linear_combination (3 / 2 * b ^ 2) * hyt
  have hc : 0 ≤ 1 / (12 * k ^ 2) := by positivity
  have hmain : ∀ b, 0 ≤ b → b ≤ k → threeAuction.interim (linearBids k) i t b ≤
      threeAuction.interim (linearBids k) i t y := fun b h0 h1 => by
    rw [hval b h0 h1, hval y hy0 hyk]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hd.le) hc
    have : 0 ≤ (b - y) ^ 2 * (2 * b + y) := by positivity
    nlinarith
  rcases lt_or_ge b 0 with h | h
  · rw [threeAuction_interim_neg h]
    refine le_trans (le_of_eq ?_) (hmain 0 le_rfl hk0.le)
    rw [hval 0 le_rfl hk0.le]; ring
  rcases le_total b k with h' | h'
  · exact hmain b h h'
  · refine le_trans ?_ (hmain k hk0.le le_rfl)
    rw [threeAuction_interim hk0 h (Or.inl hk1) hi, threeAuction_interim hk0 hk0.le (Or.inl hk1) hi,
      min_eq_right ((one_le_div hk0).2 h'), div_self hk0.ne', min_self, min_eq_left hk1]
    have hB : k ≤ min b 1 := le_min h' hk1
    unfold threePi
    nlinarith [mul_nonneg (sub_nonneg.2 hB) (by linarith [ht.2] :
      (0 : ℝ) ≤ min b 1 + k - t - 1 / 2)]

/-- **Example 8.1: equilibrium of the second-price auction** (Krishna, p. 114). For `k > 0` the
strategies `k x₁`, `k x₂`, `x₃` form an equilibrium if and only if `k = 7/8`. Every bid is optimal
against all other bids at every signal in `[0, 1]`. -/
theorem example_8_1_equilibrium {k : ℝ} (hk : 0 < k) :
    threeAuction.IsBNEOn (fun _ => Set.Icc 0 1) (linearBids k) ↔ k = 7 / 8 := by
  constructor
  · intro h
    set m := min k 1
    have hm : 0 < m := lt_min hk one_pos
    set t := m / (2 * k) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]; linarith [min_le_left k 1]
    have hkt : k * t = m / 2 := by rw [ht]; field_simp
    have hopt := h 0 t ⟨ht0.le, ht1⟩
    have hval : ∀ b ∈ Set.Ioo 0 m, threeAuction.interim (linearBids k) 0 t b =
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k) := fun b hb => by
      have h1 := hb.2.le.trans (min_le_left k 1)
      have h2 := hb.2.le.trans (min_le_right k 1)
      rw [threeAuction_interim hk hb.1.le (Or.inr h2) (by decide),
        min_eq_left ((div_le_one hk).2 h1), min_eq_left h2, threePi]
      field_simp
      ring
    have hmem : k * t ∈ Set.Ioo 0 m := by rw [hkt]; constructor <;> linarith
    have hmax : IsLocalMax (fun b : ℝ =>
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k)) (k * t) := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with b hb
      rw [← hval b hb, ← hval _ hmem]
      have h3 := hopt b
      have h4 : linearBids k 0 t = k * t := by simp [linearBids]
      rwa [h4] at h3
    have hder : HasDerivAt (fun b : ℝ =>
        1 / (12 * k ^ 2) * (6 * t * b ^ 2 * k + 3 * b ^ 3 - 8 * b ^ 3 * k))
        (1 / (12 * k ^ 2) * (12 * t * (k * t) * k + 9 * (k * t) ^ 2 - 24 * (k * t) ^ 2 * k))
        (k * t) := by
      have h1 := ((hasDerivAt_pow 2 (k * t)).const_mul (6 * t)).mul_const k
      have h2 := (hasDerivAt_pow 3 (k * t)).const_mul 3
      have h3 := ((hasDerivAt_pow 3 (k * t)).const_mul 8).mul_const k
      refine (((h1.add h2).sub h3).const_mul (1 / (12 * k ^ 2))).congr_deriv ?_
      push_cast
      ring
    have h0 := hmax.hasDerivAt_eq_zero hder
    have h1 : 1 / (12 * k ^ 2) * (12 * t * (k * t) * k + 9 * (k * t) ^ 2 - 24 * (k * t) ^ 2 * k) =
        t ^ 2 * (21 - 24 * k) / 12 := by field_simp; ring
    rw [h1] at h0
    have h2 : 21 - 24 * k = 0 := by
      have h3 : t ^ 2 ≠ 0 := by positivity
      have h4 : t ^ 2 * (21 - 24 * k) = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left h3
    linarith
  · rintro rfl i t ht b
    by_cases hi : i = 2
    · subst hi
      have hm : ∀ j, Measurable (linearBids (7 / 8) j) :=
        measurable_linearBids _
      have hint := secondPrice_interimIntegrable 0 (unitSignals 3) hm 2 t
      have hb : linearBids (7 / 8) 2 t = t := by simp [linearBids]
      rw [hb]
      have own := ((unitSignals 3).post_spec 2).own t
      refine integral_mono_ae (hint b) (hint t) ?_
      filter_upwards [own] with x hx
      have hx' : x 2 = t := hx
      have := example_8_1_dominant.1 x (playAt (linearBids (7 / 8)) x) b
      rwa [hx'] at this
    · have h1 := example_8_1_best_reply (k := 7 / 8) le_rfl (by norm_num) ht hi b
      have h2 : 4 * (7 / 8) * t / (8 * (7 / 8) - 3) = linearBids (7 / 8) i t := by
        simp only [linearBids, hi, ↓reduceIte]; ring
      rwa [h2] at h1

/-! ### The price and the expected revenue -/

/-- The price in the second-price auction when bidders 1 and 2 bid `k` times their signals. -/
noncomputable def threePrice (k : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (secondPrice (Fin 3) 0).revenueAt (playAt (linearBids k) x)

theorem measurable_threePrice (k : ℝ) : Measurable (threePrice k) := by
  refine (secondPrice_isMeasurable 0).revenueAt.comp (measurable_pi_iff.2 fun l => ?_)
  exact (measurable_linearBids k l).comp (measurable_pi_apply l)

/-- The price is the second-highest of `k x₁`, `k x₂` and `x₃`: it is at most `p` if at least two of
the three bids are. -/
theorem threePrice_le_iff {k : ℝ} (hk : 0 < k) {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j) (p : ℝ) :
    threePrice k x ≤ p ↔ (k * x 0 ≤ p ∧ k * x 1 ≤ p) ∨ (k * x 0 ≤ p ∧ x 2 ≤ p) ∨
      (k * x 1 ≤ p ∧ x 2 ≤ p) := by
  have h0 : ∀ j, 0 ≤ playAt (linearBids k) x j := fun j => by
    simp only [playAt, linearBids]
    split_ifs
    · exact hx j
    · exact mul_nonneg hk.le (hx j)
  rw [threePrice, secondPrice_revenueAt _ h0, orderStat_le_iff (by norm_num) (by simp)]
  have e : (Finset.univ.filter fun i => p < playAt (linearBids k) x i).card =
      (if p < k * x 0 then 1 else 0) + (if p < k * x 1 then 1 else 0) +
        (if p < x 2 then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp [playAt, linearBids]
  rw [e]
  by_cases h1 : p < k * x 0 <;> by_cases h2 : p < k * x 1 <;> by_cases h3 : p < x 2 <;>
    simp only [h1, h2, h3, ↓reduceIte, not_le.2, not_lt.1, and_true, and_self, or_false,
      and_false, or_true, not_false_eq_true] <;> norm_num

/-- The distribution function `L^II(p) = (p² + 2 k p² - 2 p³) / k²` (Krishna, p. 114). -/
noncomputable def priceCdf (k p : ℝ) : ℝ := (p ^ 2 + 2 * k * p ^ 2 - 2 * p ^ 3) / k ^ 2

/-- **Example 8.1: the distribution of the price** (Krishna, p. 114). For `0 < k ≤ 1` and
`0 ≤ p ≤ k` the price is at most `p` with probability `(p² + 2 k p² - 2 p³) / k²`; and the price
never exceeds `k`. -/
theorem example_8_1_price_law {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    (∀ p ∈ Set.Icc 0 k, (cubeLaw 3).real {x | threePrice k x ≤ p} = priceCdf k p) ∧
      ∀ᵐ x ∂(cubeLaw 3), threePrice k x ∈ Set.Icc 0 k := by
  have := isProbabilityMeasure_cubeLaw 3
  refine ⟨fun p hp => ?_, ?_⟩
  · have hms : MeasurableSet {x | threePrice k x ≤ p} :=
      measurableSet_le (measurable_threePrice k) measurable_const
    set A := p / k
    have hA0 : 0 ≤ A := div_nonneg hp.1 hk.le
    have hA1 : A ≤ 1 := (div_le_one hk).2 hp.2
    have hp1 : p ≤ 1 := hp.2.trans hk1
    have hlt : ∀ s, k * s ≤ p ↔ s ≤ A := fun s => by rw [le_div_iff₀ hk, mul_comm]
    rw [← integral_indicator_one hms, integral_cube]
    · have hone : ∀ d : ℝ, (∫ c in (0 : ℝ)..1, d) = d := fun d => by simp
      -- the innermost integral
      have hin : ∀ a b, 0 < a → a < 1 → 0 < b → b < 1 → a ≠ A → b ≠ A →
          ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
              (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
            if a < A then (if b < A then 1 else p) else (if b < A then p else 0) := by
        intro a b ha0 ha1 hb0 hb1 haA hbA
        have key : ∀ c, 0 < c → (![a, b, c] ∈ {x | threePrice k x ≤ p} ↔
            (a ≤ A ∧ b ≤ A) ∨ (a ≤ A ∧ c ≤ p) ∨ (b ≤ A ∧ c ≤ p)) := fun c hc => by
          have hx : ∀ j, 0 ≤ (![a, b, c] : Fin 3 → ℝ) j := by
            intro j; fin_cases j
            · exact ha0.le
            · exact hb0.le
            · exact hc.le
          have h1 := threePrice_le_iff hk hx p
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hlt] at h1
          exact h1
        have hcut : ∀ g : ℝ → ℝ, (∀ c, 0 < c → g c = if c ≤ p then 1 else 0) →
            ∫ c in (0 : ℝ)..1, g c = p := fun g hg => by
          rw [integral_cut hp.1 hp1 (g := fun _ => 1)
            (fun z h0 hz => by rw [hg z h0]; simp only [hz.le, ↓reduceIte])
            fun z hz h1 => by rw [hg z (hp.1.trans_lt hz)]; simp only [not_le.2 hz, ↓reduceIte]]
          simp
        have hcg : ∀ d : ℝ, (∀ c, 0 < c → ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
              (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] = d) →
            ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
              (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] = d := fun d hd => by
          rw [integral_eq_quartic zero_le_one d 0 0 0 0 fun c hc _ => by rw [hd c hc]; ring]
          ring
        have hind : ∀ c, 0 < c → ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator
            (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
              if (a ≤ A ∧ b ≤ A) ∨ (a ≤ A ∧ c ≤ p) ∨ (b ≤ A ∧ c ≤ p) then 1 else 0 :=
          fun c hc => by
            rw [Set.indicator_apply]
            simp only [key c hc, Pi.one_apply]
        rcases lt_or_gt_of_ne haA with ha | ha <;> rcases lt_or_gt_of_ne hbA with hb | hb
        · simp only [ha, hb, ↓reduceIte]
          refine hcg 1 fun c hc => ?_
          rw [hind c hc]; simp [ha.le, hb.le]
        · simp only [ha, not_lt.2 hb.le, ↓reduceIte]
          refine hcut _ fun c hc => ?_
          rw [hind c hc]; simp [ha.le, not_le.2 hb]
        · simp only [hb, not_lt.2 ha.le, ↓reduceIte]
          refine hcut _ fun c hc => ?_
          rw [hind c hc]; simp [hb.le, not_le.2 ha]
        · simp only [not_lt.2 ha.le, not_lt.2 hb.le, ↓reduceIte]
          refine hcg 0 fun c hc => ?_
          rw [hind c hc]; simp [not_le.2 ha, not_le.2 hb]
      have hne : ∀ᵐ z : ℝ, z ≠ A := measure_eq_zero_iff_ae_notMem.1 (measure_singleton A)
      have hmid : ∀ a, 0 < a → a < 1 → a ≠ A →
          ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} :
              Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
            if a < A then A + p * (1 - A) else p * A := by
        intro a ha0 ha1 haA
        have h1 : ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ({x | threePrice k x ≤ p} :
              Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ) ![a, b, c] =
            ∫ b in (0 : ℝ)..1,
              if a < A then (if b < A then 1 else p) else (if b < A then p else 0) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [hne] with b hbA hb
          exact hin a b ha0 ha1 hb.1 hb.2 haA hbA
        rw [h1]
        by_cases ha : a < A
        · simp only [ha, ↓reduceIte]
          rw [integral_two_quartics hA0 hA1 1 0 0 0 0 p 0 0 0 0
            (fun x _ hx => by simp only [hx, ↓reduceIte]; ring)
            fun x hx _ => by simp only [not_lt.2 hx.le, ↓reduceIte]; ring]
          ring
        · simp only [ha, ↓reduceIte]
          rw [integral_two_quartics hA0 hA1 p 0 0 0 0 0 0 0 0 0
            (fun x _ hx => by simp only [hx, ↓reduceIte]; ring)
            fun x hx _ => by simp only [not_lt.2 hx.le, ↓reduceIte]; ring]
          ring
      have hout : ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1,
            ({x | threePrice k x ≤ p} : Set (Fin 3 → ℝ)).indicator (1 : (Fin 3 → ℝ) → ℝ)
              ![a, b, c] =
          ∫ a in (0 : ℝ)..1, if a < A then A + p * (1 - A) else p * A := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [hne] with a haA ha
        exact hmid a ha.1 ha.2 haA
      rw [hout, integral_two_quartics hA0 hA1 (A + p * (1 - A)) 0 0 0 0 (p * A) 0 0 0 0
        (fun x _ hx => by simp only [hx, ↓reduceIte]; ring)
        fun x hx _ => by simp only [not_lt.2 hx.le, ↓reduceIte]; ring]
      simp only [A, priceCdf]
      field_simp
      ring
    · exact (integrable_const (1 : ℝ)).indicator hms
  · filter_upwards [ae_cubeLaw_mem 3] with x hx
    refine ⟨?_, (threePrice_le_iff hk (fun j => (hx j).1) k).2 (Or.inl ⟨?_, ?_⟩)⟩
    · have h0 : ∀ i, 0 ≤ (secondPrice (Fin 3) 0).payment (playAt (linearBids k) x) i := fun i => by
        rw [secondPrice_payment]
        exact mul_nonneg (winProb_nonneg _ _ _) (le_max_left _ _)
      have h : 0 ≤ ∑ i, (secondPrice (Fin 3) 0).payment (playAt (linearBids k) x) i :=
        Finset.sum_nonneg fun i _ => h0 i
      exact h
    · nlinarith [(hx 0).2]
    · nlinarith [(hx 1).2]

/-- **Example 8.1: the expected revenue of the second-price auction** (Krishna, p. 114). It is
`∫₀ᵏ p dL^II(p) = 2 k / 3 - k² / 6`, which is `175/384` for `k = 7/8`. -/
theorem example_8_1_revenue {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∫ x, threePrice k x ∂threeAuction.prior = 2 * k / 3 - k ^ 2 / 6 ∧
      ∫ p in (0 : ℝ)..k, p * deriv (priceCdf k) p = 2 * k / 3 - k ^ 2 / 6 ∧
      ∫ x, threePrice (7 / 8) x ∂threeAuction.prior = 175 / 384 := by
  have := isProbabilityMeasure_cubeLaw 3
  have main : ∀ k : ℝ, 0 < k → k ≤ 1 →
      ∫ x, threePrice k x ∂threeAuction.prior = 2 * k / 3 - k ^ 2 / 6 := fun k hk hk1 => by
    change ∫ x, threePrice k x ∂(cubeLaw 3) = _
    obtain ⟨h1, h2⟩ := example_8_1_price_law hk hk1
    rw [integral_of_cdf (measurable_threePrice k) hk.le h2 h1,
      integral_eq_quartic hk.le 1 0 (-((1 + 2 * k) / k ^ 2)) (2 / k ^ 2) 0
        fun p _ _ => by rw [priceCdf]; field_simp; ring]
    field_simp
    ring
  refine ⟨main k hk hk1, ?_, by rw [main _ (by norm_num) (by norm_num)]; norm_num⟩
  have hd : ∀ p, deriv (priceCdf k) p = (2 * p + 4 * k * p - 6 * p ^ 2) / k ^ 2 := fun p => by
    have h1 := (hasDerivAt_pow 2 p).add ((hasDerivAt_pow 2 p).const_mul (2 * k))
    have h2 := (hasDerivAt_pow 3 p).const_mul 2
    refine HasDerivAt.deriv (((h1.sub h2).div_const (k ^ 2)).congr_deriv ?_)
    push_cast
    ring
  rw [integral_eq_quartic hk.le 0 0 ((2 + 4 * k) / k ^ 2) (-(6 / k ^ 2)) 0
    fun p _ _ => by rw [hd]; field_simp; ring]
  field_simp
  ring

end Krishna.Asymmetries
