/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.ThresholdAuctions

/-!
# Reserve prices

Krishna, *Auction Theory*, §2.5 (pp. 21-22). The seller does not sell at a price below `r ≥ 0`.

* `claim_2_k`: a bidder with a value below `r` cannot make a positive profit.
* `equation_2_9`: in the second-price auction bidding one's value is still optimal
  (`proposition_2_1_reserve`), and the expected payment is `r G(r) + ∫_r^x y g(y) dy`.
* `reserveBid D N r x = E[max{Y₁, r} | Y₁ < x]` for `x > r`, and `x` for `x ≤ r`, so that bidders
  with values below `r` bid too little to win. `firstPrice_reserve_eq`: this is a symmetric
  equilibrium of the first-price auction, on all of `[0, ω]` and against all bids.
* `firstPrice_reserve_unique`: every strictly increasing symmetric equilibrium has these bids at
  the values above `r`. `claim_2_l`: `β(x) → r` as `x ↓ r`. The bid of the value `r` itself is not
  determined (`claim_2_l_printed_false`), because this bidder earns `0` in any case.
* `equation_2_10`: the expected payment is the same as in the second-price auction.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **p. 21** (Krishna): with a reserve price `r` no bidder with a value `x < r` can make a positive
profit, at any bids in either auction. -/
theorem claim_2_k (r : ℝ) (b : ι → ℝ) (i : ι) {x : ℝ} (hx : x < r) :
    (firstPrice ι r).payoff b i x ≤ 0 ∧ (secondPrice ι r).payoff b i x ≤ 0 := by
  rw [firstPrice_payoff, secondPrice_payoff]
  by_cases h : i ∈ winners r b
  · have h1 := reserve_le_of_mem_winners h
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) (by linarith),
      mul_nonpos_of_nonneg_of_nonpos (winProb_nonneg _ _ _) ?_⟩
    linarith [le_max_left r (highestRival b i)]
  · rw [winProb_of_notMem h, zero_mul, zero_mul]
    exact ⟨le_rfl, le_rfl⟩

/-! ### The second-price auction -/

/-- **(2.9)** (Krishna, p. 21): in a second-price auction with reserve price `r ≥ 0`, when everybody
bids his value, the expected payment of a bidder with value `x ≥ r` is
`m^II(x, r) = r G(r) + ∫_r^x y g(y) dy`. At `x = r` it is `r G(r)`, and below `r` it is `0`. -/
theorem equation_2_9 [Nontrivial ι] (D : ValueDist) (i : ι) {r : ℝ} (hr : 0 ≤ r) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    (r ≤ x → (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i x =
        r * D.F r ^ (Fintype.card ι - 1) +
          ∫ y in r..x, y * highestPDF D (Fintype.card ι - 1) y) ∧
      (x < r → (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i x = 0) := by
  constructor
  · intro hrx
    have h := integral_winProb_mul (ρ := r) (D := D) (β := fun y => y) (fun _ _ _ _ h => h) i hx
      hrx (ψ := fun t => max t r) (measurable_id.max measurable_const)
    rw [integral_max_highestPDF D Fintype.one_lt_card hr hrx] at h
    change _ = thresholdPayment D (Fintype.card ι) r x
    rw [← h]
    unfold Format.interimPayment
    simp only [secondPrice_payment, highestRival_update, max_comm r]
  · intro hxr
    have h : ∀ y : ι → ℝ,
        (secondPrice ι r).payment (Function.update (fun j => y j) i x) i = 0 := fun y => by
      rw [secondPrice_payment, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
    unfold Format.interimPayment
    simp only [h, integral_zero]

/-! ### The equilibrium of the first-price auction -/

/-- **p. 21** (Krishna): the bidding strategy with a reserve price `r`. For `x > r` it is
`β^I(x) = E[max{Y₁, r} | Y₁ < x]`, where `Y₁` is the highest of `N - 1` independent draws. A bidder
with value `x ≤ r` bids `x`; if `x < r` this bid cannot win. -/
noncomputable def reserveBid (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  if x ≤ r then x
  else ∫ y, max y r ∂(ProbabilityTheory.cond (orderStatLaw D.law (N - 1) 1) (Set.Iio x))

theorem reserveBid_of_le (D : ValueDist) (N : ℕ) {r x : ℝ} (h : x ≤ r) :
    reserveBid D N r x = x := by simp [reserveBid, h]

/-- `G(x) β(x) = r G(r) + ∫_r^x y g(y) dy`. -/
theorem reserveBid_F_mul (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) : D.F x ^ (N - 1) * reserveBid D N r x = thresholdPayment D N r x := by
  have hm : 1 ≤ N - 1 := by omega
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [reserveBid_of_le D N le_rfl, thresholdPayment_self, mul_comm]
  · have hx0 : 0 < x := hr.trans_lt h
    have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
    have h1 := (highestDist D (N - 1) hm).condBelow_eq_cond (fun y => max y r) hx0.le
    rw [highestDist_law] at h1
    simp only [reserveBid, not_le.2 h, ↓reduceIte]
    rw [← h1, ValueDist.condBelow, highestDist_F, ← mul_assoc, mul_one_div_cancel hG.ne', one_mul]
    exact integral_max_highestPDF D hN hr hx

/-- **p. 21** (Krishna): `β^I(x) = r G(r)/G(x) + (1/G(x)) ∫_r^x y g(y) dy` for `x ≥ r`. -/
theorem reserveBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x)
    (hx0 : 0 < x) :
    reserveBid D N r x = r * (D.F r ^ (N - 1) / D.F x ^ (N - 1)) +
      1 / D.F x ^ (N - 1) * ∫ y in r..x, y * highestPDF D (N - 1) y := by
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
  have h := reserveBid_F_mul D hN hr hx
  unfold thresholdPayment at h
  field_simp
  linarith

/-- Without a reserve price this is the strategy of Proposition 2.2. -/
theorem reserveBid_zero (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    reserveBid D N 0 x = firstPriceBid D N x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, reserveBid_of_le D N le_rfl, firstPriceBid_of_nonpos D hN le_rfl]
  · have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos h) _
    have h1 := reserveBid_F_mul D hN le_rfl hx
    rw [thresholdPayment_zero D hN hx] at h1
    exact mul_left_cancel₀ hG.ne' h1

theorem reserveBid_mem (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    r ≤ reserveBid D N r x ∧ reserveBid D N r x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · subst h; rw [reserveBid_of_le D N le_rfl]; exact ⟨le_rfl, le_rfl⟩
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos (hr.trans_lt h)) _
  have h1 := reserveBid_F_mul D hN hr hx
  have h2 := threshold_le_payment D hN hr hx
  have h3 := threshold_profit_nonneg D hN hr hx
  exact ⟨le_of_mul_le_mul_left (by linarith) hG, le_of_mul_le_mul_left (by linarith) hG⟩

/-- The bid is below the value for values above `r`. -/
theorem reserveBid_lt (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r < x) :
    reserveBid D N r x < x := by
  have hx0 := hr.trans_lt hx
  have hG : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
  have h1 := reserveBid_F_mul D hN hr hx.le
  rw [thresholdPayment_eq D hN hr hx0.le] at h1
  have h2 : 0 < ∫ y in r..x, D.F y ^ (N - 1) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((D.F_continuous.pow _).intervalIntegrable r x)
      (fun y hy => pow_pos (D.F_pos (hr.trans_lt hy.1)) _) hx
  exact lt_of_mul_lt_mul_left (by linarith) hG.le

theorem reserveBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (reserveBid D N r) (closedSupport D.ω) := by
  have key : ∀ x ∈ closedSupport D.ω, ∀ y ∈ closedSupport D.ω, r ≤ x → x < y →
      reserveBid D N r x < reserveBid D N r y := by
    intro x hx y hy hrx hxy
    have hGy : 0 < D.F y ^ (N - 1) := pow_pos (D.F_pos (hx.1.trans_lt hxy)) _
    have hGlt : D.F x ^ (N - 1) < D.F y ^ (N - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hx hy hxy) (D.F_nonneg x) (by omega)
    have h1 := threshold_increment D hN hr hrx hxy.le
    rw [← reserveBid_F_mul D hN hr hrx, ← reserveBid_F_mul D hN hr (hrx.trans hxy.le)] at h1
    refine lt_of_mul_lt_mul_left ?_ hGy.le
    rcases hrx.eq_or_lt with h | h
    · -- `x = r`: use the strict inequality for a value in between
      subst h
      rw [reserveBid_of_le D N le_rfl] at h1 ⊢
      set w := (r + y) / 2
      have hw1 : r < w := by simp only [w]; linarith
      have hw2 : w < y := by simp only [w]; linarith
      have hwS : w ∈ closedSupport D.ω :=
        ⟨hr.trans hw1.le, (EReal.coe_le_coe_iff.2 hw2.le).trans hy.2⟩
      have h2 := threshold_increment D hN hr hw1.le hw2.le
      have h3 := threshold_le_payment D hN hr hw1.le
      have h4 : D.F w ^ (N - 1) < D.F y ^ (N - 1) :=
        pow_lt_pow_left₀ (D.F_strictMonoOn hwS hy hw2) (D.F_nonneg w) (by omega)
      rw [← reserveBid_F_mul D hN hr (hw1.le.trans hw2.le)] at h2
      nlinarith
    · have h2 := reserveBid_lt D hN hr h
      nlinarith
  intro x hx y hy hxy
  rcases le_or_gt r x with h | h
  · exact key x hx y hy h hxy
  · rw [reserveBid_of_le D N h.le]
    rcases le_or_gt y r with h' | h'
    · rwa [reserveBid_of_le D N h']
    · exact h.trans_le (reserveBid_mem D hN hr h'.le).1

/-! ### Equilibrium -/

theorem firstPrice_interimPayment (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) :
    (firstPrice ι r).interimPayment μ β i b = winChance r μ β i b * b := by
  simp only [Format.interimPayment, firstPrice_payment, Function.update_self]
  exact integral_mul_const _ _

/-- **p. 21** (Krishna), in general form. A strategy that is strictly increasing on `[0, ω]`, equals
`E[max{Y₁, r} | Y₁ < x]` for `x > r`, is below `r` for `x < r`, and at most `r` for `x = r`, is a
symmetric equilibrium of the first-price auction with reserve price `r ≥ 0`. -/
theorem firstPrice_reserve_eq_general [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (hlow : ∀ x ∈ closedSupport D.ω, x < r → β x < r) (hat : r ∈ closedSupport D.ω → β r ≤ r)
    (hhigh : ∀ x ∈ closedSupport D.ω, r < x → β x = reserveBid D (Fintype.card ι) r x) :
    (firstPrice ι r).IsSymmetricEq D β := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hin : ∀ z ∈ closedSupport D.ω, r ≤ β z → r ≤ z →
      β z = reserveBid D (Fintype.card ι) r z → ∀ i,
        (firstPrice ι r).interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
          thresholdPayment D (Fintype.card ι) r z := by
    intro z hz h1 h2 h3 i
    rw [firstPrice_interimPayment, winChance_symmetric hβ i hz h1, h3,
      reserveBid_F_mul D hN hr h2]
  refine isSymmetricEq_of_threshold (firstPrice_isMeasurable r) hr hβ (fun i x b => ?_)
    (fun i b hb => ?_) (fun i a b ha hab => ?_) (fun i b hb => ?_) hlow (fun z hz hrz => ?_)
    fun h => ?_
  · rw [firstPrice_interimPayoff, firstPrice_interimPayment, mul_sub]; rfl
  · have hb' : b < r := hb
    rw [firstPrice_interimPayment, winChance_of_lt_reserve _ _ i hb', zero_mul]
  · rw [firstPrice_interimPayment, firstPrice_interimPayment]
    exact mul_le_mul (winChance_mono hβ i hab) hab (hr.trans ha)
      (integral_nonneg fun y => winProb_nonneg _ _ _)
  · rw [firstPrice_interimPayment, mul_comm]
    have hw : 0 ≤ winChance r (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => winProb_nonneg _ _ _
    exact mul_le_mul (min_le_left _ _) hb hr hw
  · have h1 : r ≤ β z := by rw [hhigh z hz hrz]; exact (reserveBid_mem D hN hr hrz.le).1
    exact ⟨h1, hin z hz h1 hrz.le (hhigh z hz hrz)⟩
  · rcases (hat h).lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.ge, hin r h h'.ge le_rfl (by rw [h', reserveBid_of_le D _ le_rfl])⟩

/-- **p. 21** (Krishna): `β^I(x) = E[max{Y₁, r} | Y₁ < x]` for `x ≥ r`, with bidders with values
below `r` not winning at any price, is a symmetric equilibrium of the first-price auction with
reserve price `r ≥ 0`. -/
theorem firstPrice_reserve_eq [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    (firstPrice ι r).IsSymmetricEq D (reserveBid D (Fintype.card ι) r) :=
  firstPrice_reserve_eq_general D hr (reserveBid_strictMonoOn D Fintype.one_lt_card hr)
    (fun x _ hx => by rwa [reserveBid_of_le D _ hx.le])
    (fun _ => (reserveBid_of_le D _ le_rfl).le) fun _ _ _ => rfl

/-- **(2.10)** (Krishna, p. 22): in the first-price auction with reserve price `r ≥ 0` the expected
payment of a bidder with value `x ≥ r` is `m^I(x, r) = G(x) β^I(x) = r G(r) + ∫_r^x y g(y) dy`, the
same as (2.9). Below `r` it is `0`. -/
theorem equation_2_10 [Nontrivial ι] (D : ValueDist) (i : ι) {r : ℝ} (hr : 0 ≤ r) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    (r ≤ x → (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        D.F x ^ (Fintype.card ι - 1) * reserveBid D (Fintype.card ι) r x ∧
      (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        r * D.F r ^ (Fintype.card ι - 1) +
          ∫ y in r..x, y * highestPDF D (Fintype.card ι - 1) y) ∧
      (x < r → (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        0) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r x) =
        D.F x ^ (Fintype.card ι - 1) * reserveBid D (Fintype.card ι) r x := by
      rw [firstPrice_interimPayment, winChance_symmetric (reserveBid_strictMonoOn D hN hr) i hx
        (reserveBid_mem D hN hr h).1]
    exact ⟨h1, h1.trans (reserveBid_F_mul D hN hr h)⟩
  · rw [firstPrice_interimPayment, winChance_of_lt_reserve _ _ i
      (by rwa [reserveBid_of_le D _ h.le]), zero_mul]

/-! ### Necessary conditions -/

/-- A function whose increments lie between `K(a) (b - a)` and `K(b) (b - a)`, for a continuous `K`,
is an integral of `K`. -/
theorem eq_integral_of_increments {U K : ℝ → ℝ} {r x : ℝ} (hrx : r ≤ x) (hK : Continuous K)
    (h : ∀ a ∈ Set.Icc r x, ∀ b ∈ Set.Icc r x, a ≤ b →
      K a * (b - a) ≤ U b - U a ∧ U b - U a ≤ K b * (b - a)) :
    U x - U r = ∫ t in r..x, K t := by
  rcases hrx.eq_or_lt with hrx | hrx
  · rw [← hrx, sub_self, intervalIntegral.integral_same]
  have hcont : ContinuousOn U (Set.Icc r x) := by
    intro a ha
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc r x) hK.continuousOn
    have hbd : ∀ b ∈ Set.Icc r x, ‖U b - U a‖ ≤ C * ‖b - a‖ := by
      intro b hb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      have hCa := abs_le.1 (hC a ha)
      have hCb := abs_le.1 (hC b hb)
      rcases le_total a b with hab | hab
      · have := h a ha b hb hab
        rw [abs_of_nonneg (sub_nonneg.2 hab)]
        constructor <;> nlinarith [this.1, this.2, hCa.1, hCb.2]
      · have := h b hb a ha hab
        rw [abs_of_nonpos (sub_nonpos.2 hab)]
        constructor <;> nlinarith [this.1, this.2, hCa.2, hCb.1]
    have h0 : Tendsto (fun b => C * ‖b - a‖) (𝓝[Set.Icc r x] a) (𝓝 0) := by
      have : Continuous fun b : ℝ => C * ‖b - a‖ := by fun_prop
      simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_mem_nhdsWithin.mono hbd) h0
  have hd : ∀ a ∈ Set.Ioo r x, HasDerivAt U (K a) a := by
    intro a ha
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun b => |K b - K a|) (𝓝[≠] a) (𝓝 0) := by
      have : Continuous fun b => |K b - K a| := by fun_prop
      simpa using (this.tendsto a).mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha.1 ha.2)]
      with b hne hb
    have hne' : b ≠ a := hne
    rw [slope_def_field, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 := h b ⟨hb.1.le, hb.2.le⟩ a ⟨ha.1.le, ha.2.le⟩ hlt.le
      have h2 : (U b - U a) / (b - a) = (U a - U b) / (a - b) := by
        rw [← neg_sub (U a), ← neg_sub a, neg_div_neg_eq]
      have h3 : K b ≤ (U a - U b) / (a - b) := (le_div_iff₀ (sub_pos.2 hlt)).2 h1.1
      have h4 : (U a - U b) / (a - b) ≤ K a := (div_le_iff₀ (sub_pos.2 hlt)).2 h1.2
      rw [h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := h a ⟨ha.1.le, ha.2.le⟩ b ⟨hb.1.le, hb.2.le⟩ hlt.le
      have h3 : K a ≤ (U b - U a) / (b - a) := (le_div_iff₀ (sub_pos.2 hlt)).2 h1.1
      have h4 : (U b - U a) / (b - a) ≤ K b := (div_le_iff₀ (sub_pos.2 hlt)).2 h1.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrx.le hcont hd
    (hK.intervalIntegrable r x)).symm

/-- **p. 21** (Krishna), necessity. Let `β` be a symmetric equilibrium of the first-price auction
with reserve price `r`, `0 < r < ω`, that is strictly increasing on `[0, ω]`. Then bidders with
values below `r` bid less than `r`, a bidder with value `r` bids at most `r`, and a bidder with
value `x > r` bids `E[max{Y₁, r} | Y₁ < x]`. -/
theorem firstPrice_reserve_unique [Nontrivial ι] {D : ValueDist} {r : ℝ}
    (hr : r ∈ openSupport D.ω) {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (heq : (firstPrice ι r).IsSymmetricEq D β) :
    (∀ x ∈ closedSupport D.ω, x < r → β x < r) ∧ β r ≤ r ∧
      ∀ x ∈ closedSupport D.ω, r < x → β x = reserveBid D (Fintype.card ι) r x := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hrS := openSupport_subset_closedSupport _ hr
  rw [Format.isSymmetricEq_iff (firstPrice_isMeasurable r)
    (aemeasurable_of_monotoneOn hβ.monotoneOn)] at heq
  have hopt := heq i
  simp only [firstPrice_interimPayoff] at hopt
  have hG : ∀ z, 0 < z → 0 < D.F z ^ (Fintype.card ι - 1) := fun z hz => pow_pos (D.F_pos hz) _
  have hW := fun z hz h => winChance_symmetric (r := r) hβ i (z := z) hz h
  -- nobody bids more than his value if he can win
  have hle : ∀ x ∈ closedSupport D.ω, 0 < x → r ≤ β x → β x ≤ x := by
    intro x hx hx0 h
    have h1 := hopt x hx (r - 1)
    rw [winChance_of_lt_reserve _ _ i (by linarith), zero_mul, hW x hx h] at h1
    by_contra hlt
    exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (hG x hx0) (by linarith [not_le.1 hlt])))
  have hlow : ∀ x ∈ closedSupport D.ω, x < r → β x < r := by
    intro x hx hxr
    set w := (x + r) / 2
    have hw1 : x < w := by simp only [w]; linarith
    have hw2 : w < r := by simp only [w]; linarith
    have hwS : w ∈ closedSupport D.ω :=
      ⟨hx.1.trans hw1.le, (EReal.coe_le_coe_iff.2 hw2.le).trans hrS.2⟩
    refine (hβ hx hwS hw1).trans ?_
    by_contra h
    exact absurd (hle w hwS (hx.1.trans_lt hw1) (not_lt.1 h)) (by linarith [not_lt.1 h])
  have hatr : β r ≤ r := by
    by_contra h
    exact h (hle r hrS hr.1 (not_le.1 h).le)
  -- the bid `r` wins at least with probability `G(r)`
  have hWr : D.F r ^ (Fintype.card ι - 1) ≤ winChance r (fun _ => D.law) (fun _ => β) i r := by
    rw [winChance_symmetric' hβ i le_rfl]
    refine pow_le_pow_left₀ (D.F_nonneg r) ?_ _
    rw [← D.law_real_Iio r]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.ae_mem_openSupport] with y hy hyr
    exact hlow y (openSupport_subset_closedSupport _ hy) hyr
  have hhigh : ∀ x ∈ closedSupport D.ω, r < x → r ≤ β x := by
    intro x hx hrx
    by_contra h
    have h1 := hopt x hx r
    rw [winChance_of_lt_reserve _ _ i (not_le.1 h), zero_mul] at h1
    exact absurd h1 (not_le.2 (mul_pos ((hG r hr.1).trans_le hWr) (by linarith)))
  refine ⟨hlow, hatr, fun x hx hrx => ?_⟩
  -- the equilibrium profit, set to `0` at `r`
  set U : ℝ → ℝ := fun y => if y ≤ r then 0 else D.F y ^ (Fintype.card ι - 1) * (y - β y) with hU
  have hUr : U r = 0 := by simp [hU]
  have hUgt : ∀ y, r < y → U y = D.F y ^ (Fintype.card ι - 1) * (y - β y) := fun y hy => by
    simp [hU, not_le.2 hy]
  have hmem : ∀ y ∈ Set.Icc r x, y ∈ closedSupport D.ω := fun y hy =>
    ⟨hr.1.le.trans hy.1, (EReal.coe_le_coe_iff.2 hy.2).trans hx.2⟩
  have hinc := eq_integral_of_increments (U := U) (K := fun y => D.F y ^ (Fintype.card ι - 1))
    hrx.le (D.F_continuous.pow _) (by
      intro a ha b hb hab
      rcases hab.eq_or_lt with hab | hab
      · subst hab; simp
      have hrb : r < b := ha.1.trans_lt hab
      have hbS := hmem b hb
      have hWb := hW b hbS (hhigh b hbS hrb)
      rcases ha.1.eq_or_lt with har | har
      · -- `a = r`
        subst har
        rw [hUr, hUgt b hrb]
        have h1 := hopt b hbS r
        rw [hWb] at h1
        have h2 := hopt r hrS (β b)
        rw [hWb] at h2
        have h3 : winChance r (fun _ => D.law) (fun _ => β) i (β r) * (r - β r) ≤ 0 := by
          rcases hatr.lt_or_eq with h | h
          · rw [winChance_of_lt_reserve _ _ i h, zero_mul]
          · rw [h, sub_self, mul_zero]
        constructor
        · have : D.F r ^ (Fintype.card ι - 1) * (b - r) ≤
              winChance r (fun _ => D.law) (fun _ => β) i r * (b - r) :=
            mul_le_mul_of_nonneg_right hWr (by linarith)
          linarith
        · linarith [h2.trans h3]
      · have haS := hmem a ha
        have hWa := hW a haS (hhigh a haS har)
        rw [hUgt a har, hUgt b hrb]
        have h1 := hopt b hbS (β a)
        have h2 := hopt a haS (β b)
        rw [hWa, hWb] at h1 h2
        constructor <;> linarith)
  rw [hUr, hUgt x hrx, sub_zero] at hinc
  have h1 := reserveBid_F_mul D hN hr.1.le hrx.le
  rw [thresholdPayment_eq D hN hr.1.le hx.1] at h1
  refine mul_left_cancel₀ (hG x (hr.1.trans hrx)).ne' ?_
  linarith

/-- **p. 21** (Krishna): "it must be that `β^I(r) = r`" holds in the limit. In a strictly increasing
symmetric equilibrium of the first-price auction with reserve price `r`, `0 < r < ω`, the bid of a
bidder with value `x > r` tends to `r` as `x` falls to `r`; and `β(r) = r` if a bidder with value
`r` takes part. -/
theorem claim_2_l [Nontrivial ι] {D : ValueDist} {r : ℝ} (hr : r ∈ openSupport D.ω) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (heq : (firstPrice ι r).IsSymmetricEq D β) :
    Tendsto β (𝓝[>] r) (𝓝 r) ∧ (r ≤ β r → β r = r) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨-, h2, h3⟩ := firstPrice_reserve_unique hr hβ heq
  refine ⟨?_, fun h => le_antisymm h2 h⟩
  have hev : ∀ᶠ x in 𝓝[>] r, r ≤ β x ∧ β x ≤ x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_openSupport D.ω).mem_nhds hr)] with x hx hxS
    rw [h3 x (openSupport_subset_closedSupport _ hxS) hx]
    exact reserveBid_mem D hN hr.1.le (le_of_lt hx)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2)

/-- **p. 21** (Krishna), literally: `β^I(r) = r` is not necessary at the value `r` itself. A bidder
with value `r` earns `0` whether or not he takes part. For every distribution and every
`0 < r < ω` there is a strictly increasing symmetric equilibrium in which he bids less than `r` and
never wins. -/
theorem claim_2_l_printed_false [Nontrivial ι] (D : ValueDist) {r : ℝ}
    (hr : r ∈ openSupport D.ω) :
    ∃ β, StrictMonoOn β (closedSupport D.ω) ∧ (firstPrice ι r).IsSymmetricEq D β ∧ β r ≠ r := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set β : ℝ → ℝ := fun x => if x ≤ r then x - 1 else reserveBid D (Fintype.card ι) r x with hβd
  have h1 : ∀ x, x ≤ r → β x = x - 1 := fun x hx => by simp [hβd, hx]
  have h2 : ∀ x, r < x → β x = reserveBid D (Fintype.card ι) r x := fun x hx => by
    simp [hβd, not_le.2 hx]
  have hβ : StrictMonoOn β (closedSupport D.ω) := by
    intro x hx y hy hxy
    rcases le_or_gt y r with h | h
    · rw [h1 x (hxy.le.trans h), h1 y h]; linarith
    · rcases le_or_gt x r with h' | h'
      · rw [h1 x h', h2 y h]
        linarith [(reserveBid_mem D hN hr.1.le h.le).1]
      · rw [h2 x h', h2 y h]
        exact reserveBid_strictMonoOn D hN hr.1.le hx hy hxy
  refine ⟨β, hβ, firstPrice_reserve_eq_general D hr.1.le hβ (fun x _ hx => ?_) (fun _ => ?_)
    fun x _ hx => h2 x hx, ?_⟩
  · rw [h1 x hx.le]; linarith
  · rw [h1 r le_rfl]; linarith
  · rw [h1 r le_rfl]; linarith

end Krishna.PrivateValues
