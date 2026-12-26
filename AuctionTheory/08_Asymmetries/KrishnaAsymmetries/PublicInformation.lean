/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaAsymmetries.UniformSignals
import KrishnaAsymmetries.TwoBidderSecondPrice
import KrishnaPrivateValues.RevenueComparison

/-!
# Example 8.2: public information may decrease revenue

Krishna, *Auction Theory*, pp. 116-118. Two bidders have the values `v₁ = x₁ + α (x₂ + s)` and
`v₂ = x₂`, where `x₁`, `x₂` and the public signal `s` are independent and uniform on `[0, 1]`.

* `hiddenAuction`, `openAuction`: the second-price auction if `S` is not disclosed, and if `S = s`
  is disclosed.
* `example_8_2_hidden`, `example_8_2_open`: the equilibria. They hold for all `0 ≤ α < 1`; the
  condition `α < 2/3` of the text says that `β₁(0) < 1` (`claim_8_2_two_thirds`).
* `example_8_2_regret_printed_false`: at `x₁ = x₂ = 1` bidder 1 does have regrets. The equilibria
  are Bayesian-Nash equilibria, because this happens with probability zero.
* `example_8_2_conditional`, `example_8_2_conditional_printed_false`: given `x₁` and `x₂`,
  disclosure does not raise the expected price, but lowers it strictly only for some of them.
* `example_8_2`: the expected revenue is strictly lower if `S` is disclosed.
-/

namespace Krishna.Asymmetries

open MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.InterdependentValues

/-- The values in Example 8.2 (Krishna, p. 117). -/
def publicValue (α s : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then x 0 + α * (x 1 + s) else x 1

/-- The second-price auction after the public signal `s` has been disclosed. -/
noncomputable def openAuction (α s : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) :=
  sealedBidGame (secondPrice (Fin 2) 0) (unitSignals 2) (publicValue α s)

/-- The second-price auction if the public signal is not disclosed: payoffs are averages over
`s`. -/
noncomputable def hiddenAuction (α : ℝ) :
    IncompleteGame (fun _ : Fin 2 => ℝ) (fun _ : Fin 2 => ℝ) where
  signals := unitSignals 2
  payoff i b x := ∫ s in (0 : ℝ)..1, (secondPrice (Fin 2) 0).payoff b i (publicValue α s i x)

/-- The strategies of Example 8.2 (Krishna, p. 117), where `c` is the disclosed value of `S`, or
`E[S] = 1/2` if it is not disclosed. -/
noncomputable def cappedBids (α c : ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then min (1 / (1 - α) * t + α / (1 - α) * c) 1 else t

/-- Without disclosure the auction is the one in which `s` is replaced by `E[S] = 1/2`. -/
theorem hiddenAuction_eq (α : ℝ) : hiddenAuction α = openAuction α (1 / 2) := by
  have h : ∀ (i : Fin 2) (b x : Fin 2 → ℝ),
      ∫ s in (0 : ℝ)..1, (secondPrice (Fin 2) 0).payoff b i (publicValue α s i x) =
        (secondPrice (Fin 2) 0).payoff b i (publicValue α (1 / 2) i x) := fun i b x => by
    simp only [secondPrice_payoff, publicValue]
    set w := winProb 0 b i
    set p := max 0 (highestRival b i)
    split_ifs
    · rw [integral_eq_quartic zero_le_one (w * (x 0 + α * x 1 - p)) (w * α) 0 0 0
        fun s _ _ => by ring]
      ring
    · simp
  unfold hiddenAuction openAuction sealedBidGame
  congr 1
  funext i b x
  exact h i b x

theorem measurable_cappedBids (α c : ℝ) (i : Fin 2) : Measurable (cappedBids α c i) := by
  unfold cappedBids; split_ifs <;> fun_prop

theorem measurable_publicValue (α s : ℝ) (i : Fin 2) : Measurable (publicValue α s i) := by
  unfold publicValue; split_ifs <;> fun_prop

/-- The bid of bidder 1 exceeds a bid `y < 1` of bidder 2 if and only if his value does. -/
theorem lt_cappedBid_iff {α c x y : ℝ} (hα1 : α < 1) (hy : y < 1) :
    (y < cappedBids α c 0 x ↔ y < x + α * (y + c)) ∧
      (cappedBids α c 0 x < y ↔ x + α * (y + c) < y) := by
  have hd : 0 < 1 - α := by linarith
  have e : 1 / (1 - α) * x + α / (1 - α) * c = (x + α * c) / (1 - α) := by ring
  simp only [cappedBids, ↓reduceIte, e, lt_min_iff, min_lt_iff, hy, and_true, not_lt.2 hy.le,
    or_false]
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> constructor <;> intro h <;> linarith

/-- **Example 8.2: the equilibrium for a disclosed signal** (Krishna, p. 117). For every `s ≥ 0` the
strategies `β̂₁(x₁, s) = min(x₁/(1-α) + α s/(1-α), 1)` and `β̂₂(x₂, s) = x₂` form an equilibrium of
the second-price auction, for all `0 ≤ α < 1`. -/
theorem example_8_2_open {α s : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hs : 0 ≤ s) :
    (openAuction α s).IsBNEOn (fun _ => Set.Icc 0 1) (cappedBids α s) := by
  have := isProbabilityMeasure_unitLaw
  have := isProbabilityMeasure_cubeLaw 2
  intro i t ht b
  have hint : ∀ b, (openAuction α s).interim (cappedBids α s) i t b =
      ∫ x, (secondPrice (Fin 2) 0).payoff (Function.update (playAt (cappedBids α s) x) i b) i
        (publicValue α s i (Function.update x i t)) ∂(cubeLaw 2) := fun b =>
    IncompleteGame.interim_indep (fun _ : Fin 2 => unitLaw)
      (fun i b x => (secondPrice (Fin 2) 0).payoff b i (publicValue α s i x)) (cappedBids α s) i t b
      (measurable_deviation (secondPrice_isMeasurable 0) (measurable_cappedBids α s)
        (measurable_publicValue α s i) i b)
  have hV : Measurable fun x : Fin 2 → ℝ => publicValue α s i (Function.update x i t) :=
    (measurable_publicValue α s i).comp measurable_update_left
  have hI : ∀ b, Integrable (fun x : Fin 2 → ℝ => (secondPrice (Fin 2) 0).payoff
      (Function.update (playAt (cappedBids α s) x) i b) i
        (publicValue α s i (Function.update x i t))) (cubeLaw 2) := fun b => by
    refine integrable_cubeLaw (measurable_deviation (secondPrice_isMeasurable 0)
      (measurable_cappedBids α s) hV i b) (C := (1 + α * (1 + s)) + (|(0 : ℝ)| + |b|))
      fun x hx => ?_
    refine (abs_secondPrice_payoff_le _ _ _ _).trans ?_
    rw [Function.update_self]
    refine add_le_add ?_ le_rfl
    have hu : ∀ j, Function.update x i t j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne hj]; exact hx j
    have h0 := hu 0
    have h1 := hu 1
    unfold publicValue
    split_ifs
    · rw [abs_of_nonneg (by have := h0.1; have := h1.1; positivity)]
      have := mul_le_mul_of_nonneg_left (add_le_add_left h1.2 s) hα0
      linarith [h0.2]
    · rw [abs_of_nonneg h1.1]
      have : 0 ≤ α * (1 + s) := by positivity
      linarith [h1.2]
  rw [hint, hint]
  refine integral_mono_ae (hI b) (hI _) ?_
  filter_upwards [ae_cubeLaw_mem 2, ae_cubeLaw_ne 1 1] with x hx hne
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
  · have e : ∀ b, (secondPrice (Fin 2) 0).payoff
        (Function.update (playAt (cappedBids α s) x) 0 b) 0
        (publicValue α s 0 (Function.update x 0 t)) = duelProfit b (x 1) (t + α * (x 1 + s)) :=
      fun b => by
        rw [secondPrice_two_payoff, Function.update_self]
        congr 1
    rw [e, e]
    have hx1 := (hx 1).1
    have hlt : x 1 < 1 := lt_of_le_of_ne (hx 1).2 hne
    obtain ⟨c1, c2⟩ := lt_cappedBid_iff (c := s) (x := t) hα1 hlt
    have hβ : 0 ≤ cappedBids α s 0 t := by
      simp only [cappedBids, ↓reduceIte]
      have := ht.1
      have : 0 < 1 - α := by linarith
      exact le_min (by positivity) zero_le_one
    refine (duelProfit_le _ _ _).trans ?_
    rw [max_eq_right hx1]
    rcases lt_trichotomy (x 1) (cappedBids α s 0 t) with h | h | h
    · rw [duelProfit_win hβ h, max_eq_right hx1, max_eq_right (sub_nonneg.2 (c1.1 h).le)]
    · have h3 : x 1 = t + α * (x 1 + s) :=
        le_antisymm (not_lt.1 fun hc => absurd (c2.2 hc) (by rw [h]; exact lt_irrefl _))
          (not_lt.1 fun hc => absurd (c1.2 hc) (by rw [← h]; exact lt_irrefl _))
      rw [← h, duelProfit_tie hx1, ← h3]; simp
    · rw [duelProfit_lose h, max_eq_left (sub_nonpos.2 (c2.1 h).le)]
  · have e : publicValue α s 1 (Function.update x 1 t) = t := by simp [publicValue]
    have e2 : cappedBids α s 1 t = t := by simp [cappedBids]
    rw [e, e2]
    exact secondPrice_payoff_le_self 0 _ 1 t b

/-- **Example 8.2: the equilibrium without disclosure** (Krishna, p. 117):
`β₁(x₁) = min(x₁/(1-α) + α E[S]/(1-α), 1)` with `E[S] = 1/2`, and `β₂(x₂) = x₂`. -/
theorem example_8_2_hidden {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (hiddenAuction α).IsBNEOn (fun _ => Set.Icc 0 1) (cappedBids α (∫ s in (0 : ℝ)..1, s)) := by
  have h : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by rw [integral_id]; norm_num
  rw [hiddenAuction_eq, h]
  exact example_8_2_open hα0 hα1 (by norm_num)

/-- **Why `α < 2/3`** (Krishna, p. 117). For `α < 1` this says that without disclosure the bid of
the signal `0` is below the cap `1`. For `2/3 ≤ α < 1` bidder 1 bids `1` whatever his signal, which
still is an equilibrium. -/
theorem claim_8_2_two_thirds {α : ℝ} (hα1 : α < 1) :
    cappedBids α (1 / 2) 0 0 < 1 ↔ α < 2 / 3 := by
  have hd : 0 < 1 - α := by linarith
  simp only [cappedBids, ↓reduceIte, min_lt_iff, lt_irrefl, or_false]
  rw [mul_zero, zero_add, div_mul_eq_mul_div, div_lt_one hd]
  constructor <;> intro h <;> linarith

/-- **Bidder 1 may have regrets** if `x₂ = 1`. The text (p. 117) states that `β₁(x₁) > β₂(x₂)` if
and only if `E[v₁(x₁, x₂, S)] > β₂(x₂)`, so that he never has regrets. This holds for `x₂ < 1`
(`lt_cappedBid_iff`). At `x₁ = x₂ = 1` his expected value `1 + 3α/2` exceeds the bid `1` of bidder
2, but the bids are equal; he wins with probability `1/2` only, and would gain by any higher
bid. -/
theorem example_8_2_regret_printed_false {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∫ s in (0 : ℝ)..1, publicValue α s 0 (fun _ => 1) > cappedBids α (1 / 2) 1 1 ∧
      cappedBids α (1 / 2) 0 1 = cappedBids α (1 / 2) 1 1) ∧
      ¬ (hiddenAuction α).NoRegret (cappedBids α (1 / 2)) := by
  have hd : 0 < 1 - α := by linarith
  have h1 : cappedBids α (1 / 2) 0 1 = 1 := by
    simp only [cappedBids, ↓reduceIte]
    refine min_eq_right ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd]
    linarith
  have h2 : cappedBids α (1 / 2) 1 1 = 1 := by simp [cappedBids]
  refine ⟨⟨?_, by rw [h1, h2]⟩, fun h => ?_⟩
  · rw [h2, integral_eq_quartic zero_le_one (1 + α) α 0 0 0 fun s _ _ => by
      simp only [publicValue, ↓reduceIte]; ring]
    linarith
  · have h3 := h 0 (fun _ => 1) 2
    rw [hiddenAuction_eq] at h3
    change (secondPrice (Fin 2) 0).payoff _ 0 (publicValue α (1 / 2) 0 _) ≤
      (secondPrice (Fin 2) 0).payoff _ 0 (publicValue α (1 / 2) 0 _) at h3
    rw [secondPrice_two_payoff, secondPrice_two_payoff, Function.update_self] at h3
    have e : Function.update (playAt (cappedBids α (1 / 2)) fun _ => 1) 0 2 (Fin.rev 0) = 1 := h2
    have e' : playAt (cappedBids α (1 / 2)) (fun _ => 1) (Fin.rev 0) = 1 := h2
    have e'' : playAt (cappedBids α (1 / 2)) (fun _ => 1) 0 = 1 := h1
    rw [e, e', e'', duelProfit_win (by norm_num) (by norm_num), duelProfit_tie zero_le_one] at h3
    simp only [publicValue, ↓reduceIte] at h3
    rw [max_eq_right zero_le_one] at h3
    linarith

/-! ### Revenue -/

/-- With two bidders the revenue is the lower bid. -/
theorem secondPrice_two_revenue {b : Fin 2 → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (secondPrice (Fin 2) 0).revenueAt b = min (b 0) (b 1) := by
  rw [secondPrice_revenueAt b hb]
  refine eq_of_forall_ge_iff fun c => ?_
  rw [orderStat_le_iff (by norm_num) (by simp), Finset.card_filter, Fin.sum_univ_two, min_le_iff]
  by_cases h1 : c < b 0 <;> by_cases h2 : c < b 1 <;>
    simp [h1, h2, not_lt.1, not_le.2]

/-- **The equilibrium price** (Krishna, p. 117) for signals in `[0, 1]`:
`min(x₁/(1-α) + α c/(1-α), x₂)`, where `c` is `E[S]` or the disclosed `s`. -/
theorem example_8_2_price {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 ≤ c) {x : Fin 2 → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    (secondPrice (Fin 2) 0).revenueAt (playAt (cappedBids α c) x) =
      min (1 / (1 - α) * x 0 + α / (1 - α) * c) (x 1) := by
  have hd : 0 < 1 - α := by linarith
  have h0 := (hx 0).1
  rw [secondPrice_two_revenue]
  · change min (min _ 1) (x 1) = _
    rw [min_assoc, min_eq_right (hx 1).2]
  · intro j
    simp only [playAt, cappedBids]
    split_ifs
    · subst j; exact le_min (by positivity) zero_le_one
    · have := (hx j).1; exact this

/-- The average of `min(A + B s, y)` over `s` in `[0, 1]`. -/
theorem integral_min_line {A B y : ℝ} (hB : 0 < B) :
    (y ≤ A → ∫ s in (0 : ℝ)..1, min (A + B * s) y = y) ∧
      (A + B ≤ y → ∫ s in (0 : ℝ)..1, min (A + B * s) y = A + B / 2) ∧
      (A < y → y < A + B → ∫ s in (0 : ℝ)..1, min (A + B * s) y = y - (y - A) ^ 2 / (2 * B)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [integral_eq_quartic zero_le_one y 0 0 0 0 fun s h0 _ => ?_]
    · ring
    · rw [min_eq_right (by nlinarith)]; ring
  · rw [integral_eq_quartic zero_le_one A B 0 0 0 fun s _ h1 => ?_]
    · ring
    · rw [min_eq_left (by nlinarith)]; ring
  · have hm0 : 0 ≤ (y - A) / B := div_nonneg (by linarith) hB.le
    have hm1 : (y - A) / B ≤ 1 := by rw [div_le_one hB]; linarith
    rw [integral_two_quartics hm0 hm1 A B 0 0 0 y 0 0 0 0 (fun s _ hs => ?_) fun s hs _ => ?_]
    · field_simp; ring
    · rw [lt_div_iff₀ hB] at hs
      rw [min_eq_left (by linarith)]; ring
    · rw [div_lt_iff₀ hB] at hs
      rw [min_eq_right (by linarith)]; ring

/-- **Example 8.2: the expected price given `x₁` and `x₂`** (Krishna, p. 117). The disclosure of `S`
does not raise it, since `min` is concave; and it lowers it strictly if and only if
`x₁/(1-α) < x₂ < x₁/(1-α) + α/(1-α)`, that is, if the public signal can be pivotal. -/
theorem example_8_2_conditional {α x₁ x₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in (0 : ℝ)..1, min (1 / (1 - α) * x₁ + α / (1 - α) * s) x₂ ≤
        min (1 / (1 - α) * x₁ + α / (1 - α) * (1 / 2)) x₂ ∧
      (∫ s in (0 : ℝ)..1, min (1 / (1 - α) * x₁ + α / (1 - α) * s) x₂ <
          min (1 / (1 - α) * x₁ + α / (1 - α) * (1 / 2)) x₂ ↔
        1 / (1 - α) * x₁ < x₂ ∧ x₂ < 1 / (1 - α) * x₁ + α / (1 - α)) := by
  have hB : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  generalize 1 / (1 - α) * x₁ = A
  generalize α / (1 - α) = B at hB
  obtain ⟨c1, c2, c3⟩ := integral_min_line (A := A) (y := x₂) hB
  rcases le_or_gt x₂ A with h | h
  · rw [c1 h, min_eq_right (by linarith)]
    exact ⟨le_rfl, fun hc => absurd hc (lt_irrefl _), fun hc => absurd h (not_le.2 hc.1)⟩
  rcases le_or_gt (A + B) x₂ with h' | h'
  · rw [c2 h', min_eq_left (by linarith)]
    exact ⟨by linarith, fun hc => by linarith, fun hc => absurd h' (not_le.2 hc.2)⟩
  · have hlt : ∫ s in (0 : ℝ)..1, min (A + B * s) x₂ < min (A + B * (1 / 2)) x₂ := by
      rw [c3 h h', lt_min_iff]
      constructor
      · have h1 : A + B * (1 / 2) - (x₂ - (x₂ - A) ^ 2 / (2 * B)) =
            (A + B - x₂) ^ 2 / (2 * B) := by field_simp; ring
        have h2 : 0 < (A + B - x₂) ^ 2 / (2 * B) := by
          have : 0 < A + B - x₂ := by linarith
          positivity
        linarith
      · have : 0 < (x₂ - A) ^ 2 / (2 * B) := by
          have : 0 < x₂ - A := by linarith
          positivity
        linarith
    exact ⟨hlt.le, fun _ => ⟨h, h'⟩, fun _ => hlt⟩

/-- **The conditional inequality is not always strict.** The text (p. 117) states that disclosure
lowers the expected price strictly given any `x₁` and `x₂`. For `x₁ = 1/2` and `x₂ = 1/4` the price
is `x₂ = 1/4` in any case. -/
theorem example_8_2_conditional_printed_false {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ s in (0 : ℝ)..1, min (1 / (1 - α) * (1 / 2) + α / (1 - α) * s) (1 / 4) =
      min (1 / (1 - α) * (1 / 2) + α / (1 - α) * (1 / 2)) (1 / 4) := by
  have hd : 0 < 1 - α := by linarith
  have h1 : (1 : ℝ) / 4 ≤ 1 / (1 - α) * (1 / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]; linarith
  have hB : 0 < α / (1 - α) := div_pos hα0 hd
  rw [(integral_min_line hB).1 h1, min_eq_right (by linarith)]

/-- The expected revenue without disclosure. -/
noncomputable def hiddenRevenue (α : ℝ) : ℝ :=
  ∫ x, (secondPrice (Fin 2) 0).revenueAt (playAt (cappedBids α (1 / 2)) x) ∂(cubeLaw 2)

/-- The expected revenue with disclosure. The third coordinate is the public signal. -/
noncomputable def openRevenue (α : ℝ) : ℝ :=
  ∫ y, (secondPrice (Fin 2) 0).revenueAt (playAt (cappedBids α (y 2)) ![y 0, y 1]) ∂(cubeLaw 3)

/-- **Example 8.2** (Krishna, pp. 116-118). With asymmetric bidders the release of public
information may lower the expected revenue of a second-price auction: here it does so strictly, for
all `0 < α < 1`. -/
theorem example_8_2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : openRevenue α < hiddenRevenue α := by
  have := isProbabilityMeasure_cubeLaw 2
  have := isProbabilityMeasure_cubeLaw 3
  have hd : 0 < 1 - α := by linarith
  set f : (Fin 2 → ℝ) → ℝ → ℝ := fun x s => min (1 / (1 - α) * x 0 + α / (1 - α) * s) (x 1) with hf
  have hfc : Continuous (Function.uncurry f) := by
    simp only [hf, Function.uncurry_def]; fun_prop
  have hφc : Continuous fun x => ∫ s in (0 : ℝ)..1, f x s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc 0 1
  have hf01 : ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → ∀ s, 0 ≤ s → |f x s| ≤ 1 :=
    fun x hx s hs => by
      have h0 := (hx 0).1
      rw [abs_of_nonneg (le_min (by positivity) (hx 1).1)]
      exact (min_le_right _ _).trans (hx 1).2
  have e1 : hiddenRevenue α = ∫ x, f x (1 / 2) ∂(cubeLaw 2) :=
    integral_congr_ae ((ae_cubeLaw_mem 2).mono fun x hx =>
      example_8_2_price hα0.le hα1 (by norm_num) hx)
  have hi1 : Integrable (fun x => f x (1 / 2)) (cubeLaw 2) :=
    integrable_cubeLaw (by fun_prop) fun x hx => hf01 x hx _ (by norm_num)
  have hi2 : Integrable (fun x => ∫ s in (0 : ℝ)..1, f x s) (cubeLaw 2) := by
    refine integrable_cubeLaw hφc.measurable (C := 1) fun x hx => ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := f x) (a := 0) (b := 1) (C := 1)
      fun s hs => by
        rw [Set.uIoc_of_le zero_le_one] at hs
        exact hf01 x hx s hs.1.le
    simpa using this
  have e2 : openRevenue α = ∫ x, (∫ s in (0 : ℝ)..1, f x s) ∂(cubeLaw 2) := by
    have h1 : openRevenue α = ∫ y, f ![y 0, y 1] (y 2) ∂(cubeLaw 3) := by
      refine integral_congr_ae ((ae_cubeLaw_mem 3).mono fun y hy => ?_)
      refine example_8_2_price hα0.le hα1 (hy 2).1 fun j => ?_
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
      · exact hy 0
      · exact hy 1
    have h2 : Integrable (fun y : Fin 3 → ℝ => f ![y 0, y 1] (y 2)) (cubeLaw 3) := by
      refine integrable_cubeLaw ?_ (C := 1) fun y hy => hf01 _ (fun j => ?_) _ (hy 2).1
      · simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]; fun_prop
      · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
        · exact hy 0
        · exact hy 1
    rw [h1, integral_cube h2, integral_square hi2]
    rfl
  rw [e1, e2]
  rw [← sub_pos, ← integral_sub hi1 hi2]
  have hle : ∀ x, 0 ≤ f x (1 / 2) - ∫ s in (0 : ℝ)..1, f x s := fun x =>
    sub_nonneg.2 (example_8_2_conditional hα0 hα1).1
  rw [integral_pos_iff_support_of_nonneg hle (hi1.sub hi2)]
  set U : Set (Fin 2 → ℝ) := {x | 1 / (1 - α) * x 0 < x 1 ∧
    x 1 < 1 / (1 - α) * x 0 + α / (1 - α)} with hUdef
  have c0 : ∀ i, Continuous fun x : Fin 2 → ℝ => x i := fun i => continuous_apply i
  have c1 : Continuous fun x : Fin 2 → ℝ => 1 / (1 - α) * x 0 := (c0 0).const_mul _
  have o1 : IsOpen {x : Fin 2 → ℝ | 1 / (1 - α) * x 0 < x 1} := isOpen_lt c1 (c0 1)
  have o2 : IsOpen {x : Fin 2 → ℝ | x 1 < 1 / (1 - α) * x 0 + α / (1 - α)} :=
    isOpen_lt (c0 1) (c1.add_const _)
  have hU : IsOpen U := o1.inter o2
  have hB : 0 < α / (1 - α) := div_pos hα0 hd
  have hm : 0 < min (α / (1 - α)) (1 / 2) := lt_min hB (by norm_num)
  have hm1 := min_le_left (α / (1 - α)) (1 / 2)
  have hm2 := min_le_right (α / (1 - α)) (1 / 2)
  have hx : ![(1 - α) / 4, 1 / 4 + min (α / (1 - α)) (1 / 2) / 2] ∈ U := by
    have e : 1 / (1 - α) * ((1 - α) / 4) = 1 / 4 := by field_simp
    simp only [hUdef, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, e]
    constructor <;> linarith
  refine (cubeLaw_pos hU hx fun j => ?_).trans_le (measure_mono fun x hx => ?_)
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
    · change (0 : ℝ) < (1 - α) / 4 ∧ (1 - α) / 4 < 1
      constructor <;> linarith
    · change (0 : ℝ) < 1 / 4 + min (α / (1 - α)) (1 / 2) / 2 ∧
        1 / 4 + min (α / (1 - α)) (1 / 2) / 2 < 1
      constructor <;> linarith
  · exact (sub_pos.2 ((example_8_2_conditional hα0 hα1).2.2 hx)).ne'

end Krishna.Asymmetries
