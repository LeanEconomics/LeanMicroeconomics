/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.FirstPrice
import KrishnaPrivateValues.SecondPrice

/-!
# Auctions in which only bidders with values above a threshold take part

Tools for Krishna, *Auction Theory*, §2.4-§2.5 and Problem 2.4 (pp. 17-25).

With a reserve price or an entry fee, the bidders with values below some `r ≥ 0` stay out. In all
the auctions of §2.4-§2.5 the expected payment of a bidder with value `x ≥ r` is then

`thresholdPayment D N r x = r G(r) + ∫_r^x y g(y) dy`, where `G = F^{N-1}`, `g = G'`.

* `thresholdPayment_eq`: this is `x G(x) - ∫_r^x G`; `threshold_loss`: with these payments nobody
  gains by imitating another value or by coming in at the threshold.
* `isSymmetricEq_of_threshold`: a strictly increasing strategy with these expected payments is a
  symmetric equilibrium of any auction in which higher bids cost more and winning costs at least
  `r` in expectation. All deviations are covered, including bids outside the range of the
  strategy.
* `integral_winProb_mul`: expectations of functions of the highest rival value on the event of
  winning.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The payment function -/

/-- `r G(r) + ∫_r^x y g(y) dy`, the expected payment in (2.9) and (2.10). -/
noncomputable def thresholdPayment (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  r * D.F r ^ (N - 1) + ∫ y in r..x, y * highestPDF D (N - 1) y

theorem intervalIntegrable_id_mul_highestPDF (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) :
    IntervalIntegrable (fun y => y * highestPDF D (N - 1) y) volume a b :=
  (highestDist D (N - 1) (by omega)).intervalIntegrable_id_mul_f a b

/-- Integration by parts: `r G(r) + ∫_r^x y g(y) dy = x G(x) - ∫_r^x G(y) dy`. -/
theorem thresholdPayment_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : 0 ≤ x) :
    thresholdPayment D N r x = x * D.F x ^ (N - 1) - ∫ y in r..x, D.F y ^ (N - 1) := by
  have hm : 1 ≤ N - 1 := by omega
  have h1 := (highestDist D (N - 1) hm).integral_id_mul_f hx
  have h2 := (highestDist D (N - 1) hm).integral_id_mul_f hr
  simp only [highestDist_F] at h1 h2
  have hi := intervalIntegrable_id_mul_highestPDF D hN
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r x)
  have hc : ∀ a b, IntervalIntegrable (fun y => D.F y ^ (N - 1)) volume a b :=
    fun a b => (D.F_continuous.pow _).intervalIntegrable a b
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hc 0 r) (hc r x)
  have h1' : ∫ y in (0 : ℝ)..x, y * highestPDF D (N - 1) y =
      x * D.F x ^ (N - 1) - ∫ y in (0 : ℝ)..x, D.F y ^ (N - 1) := h1
  have h2' : ∫ y in (0 : ℝ)..r, y * highestPDF D (N - 1) y =
      r * D.F r ^ (N - 1) - ∫ y in (0 : ℝ)..r, D.F y ^ (N - 1) := h2
  unfold thresholdPayment
  linarith

theorem thresholdPayment_self (D : ValueDist) (N : ℕ) (r : ℝ) :
    thresholdPayment D N r r = r * D.F r ^ (N - 1) := by
  rw [thresholdPayment, intervalIntegral.integral_same, add_zero]

/-- Without a threshold the expected payment is `∫₀ˣ y g(y) dy = G(x) E[Y₁ | Y₁ < x]`. -/
theorem thresholdPayment_zero (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    thresholdPayment D N 0 x = D.F x ^ (N - 1) * firstPriceBid D N x := by
  rw [thresholdPayment_eq D hN le_rfl hx, firstPriceBid_F_mul D hN hx]

/-- The profit `x G(x) - T(x) = ∫_r^x G` of a participant is nonnegative. -/
theorem threshold_profit_nonneg (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) : 0 ≤ D.F x ^ (N - 1) * x - thresholdPayment D N r x := by
  rw [thresholdPayment_eq D hN hr (hr.trans hx)]
  have := intervalIntegral.integral_nonneg (μ := volume) hx
    fun y _ => pow_nonneg (D.F_nonneg y) (N - 1)
  linarith

/-- A bidder with value `x ≥ r` does not gain by imitating a value `z ≥ r`, and one with value
`x < r` makes a loss by imitating it. -/
theorem threshold_loss (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x z : ℝ} (hr : 0 ≤ r)
    (hz : r ≤ z) :
    (r ≤ x → D.F z ^ (N - 1) * x - thresholdPayment D N r z ≤
        D.F x ^ (N - 1) * x - thresholdPayment D N r x) ∧
      (x ≤ r → D.F z ^ (N - 1) * x - thresholdPayment D N r z ≤
        D.F r ^ (N - 1) * (x - r)) := by
  have hc : ∀ a b, IntervalIntegrable (fun y => D.F y ^ (N - 1)) volume a b :=
    fun a b => (D.F_continuous.pow _).intervalIntegrable a b
  have hm : Monotone fun y => D.F y ^ (N - 1) := fun a b hab =>
    pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [thresholdPayment_eq D hN hr (hr.trans hz), thresholdPayment_eq D hN hr (hr.trans hx)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hc r x) (hc x z)
    rcases le_total x z with h | h
    · have h2 := intervalIntegral.integral_mono_on h (hc x z)
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) fun t ht => hm ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      linarith
    · have h2 := intervalIntegral.integral_mono_on h
        (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) (hc z x)
        fun t ht => hm ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      rw [intervalIntegral.integral_symm z x] at h1
      linarith
  · rw [thresholdPayment_eq D hN hr (hr.trans hz)]
    have h2 := intervalIntegral.integral_mono_on hz (hc r z)
      (intervalIntegrable_const (μ := volume) (c := D.F z ^ (N - 1))) fun t ht => hm ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : D.F r ^ (N - 1) ≤ D.F z ^ (N - 1) := hm hz
    nlinarith

/-- `r G(x) ≤ T(x)`: on average a participant pays at least `r` when he wins. -/
theorem threshold_le_payment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) : r * D.F x ^ (N - 1) ≤ thresholdPayment D N r x := by
  have := (threshold_loss D hN hr hx (x := r)).1 le_rfl
  rw [thresholdPayment_self] at this
  linarith

/-- The payment rises by at least `x (G(y) - G(x))` between two values `r ≤ x ≤ y`. -/
theorem threshold_increment (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x y : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) (hxy : x ≤ y) :
    x * (D.F y ^ (N - 1) - D.F x ^ (N - 1)) ≤
      thresholdPayment D N r y - thresholdPayment D N r x := by
  have := (threshold_loss D hN hr (hx.trans hxy) (x := x)).1 hx
  linarith

/-- `T(x) = ∫₀ˣ max{y, r} g(y) dy`: the winner pays the highest rival value, or `r` if that is
larger. -/
theorem integral_max_highestPDF (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r)
    (hx : r ≤ x) :
    ∫ y in (0 : ℝ)..x, max y r * highestPDF D (N - 1) y = thresholdPayment D N r x := by
  have hm : 1 ≤ N - 1 := by omega
  have hi := intervalIntegrable_id_mul_highestPDF D hN
  have hg : ∀ a b, IntervalIntegrable (highestPDF D (N - 1)) volume a b := fun a b =>
    (highestPDF_integrable D hm).1.intervalIntegrable
  have e1 : ∀ y ∈ Set.uIcc 0 r, max y r * highestPDF D (N - 1) y = r * highestPDF D (N - 1) y :=
    fun y hy => by rw [Set.uIcc_of_le hr] at hy; rw [max_eq_right hy.2]
  have e2 : ∀ y ∈ Set.uIcc r x, max y r * highestPDF D (N - 1) y = y * highestPDF D (N - 1) y :=
    fun y hy => by rw [Set.uIcc_of_le hx] at hy; rw [max_eq_left hy.1]
  have i1 : IntervalIntegrable (fun y => max y r * highestPDF D (N - 1) y) volume 0 r :=
    ((hg 0 r).const_mul r).congr fun y hy => (e1 y (Set.uIoc_subset_uIcc hy)).symm
  have i2 : IntervalIntegrable (fun y => max y r * highestPDF D (N - 1) y) volume r x :=
    (hi r x).congr fun y hy => (e2 y (Set.uIoc_subset_uIcc hy)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    intervalIntegral.integral_const_mul]
  have h := (highestDist D (N - 1) hm).F_eq_integral r
  rw [highestDist_F] at h
  rw [thresholdPayment, h]
  rfl

/-! ### Winning -/

/-- A higher own bid wins with a higher probability at any bids of the others. -/
theorem winProb_mono_own (ρ : ℝ) (b : ι → ℝ) (i : ι) :
    Monotone fun a => winProb ρ (Function.update b i a) i := by
  intro a a' h
  rcases h.eq_or_lt with h | h
  · rw [h]
  by_cases hw : i ∈ winners ρ (Function.update b i a)
  · have hw' := mem_winners.1 hw
    rw [Function.update_self] at hw'
    have : winProb ρ (Function.update b i a') i = 1 := by
      refine winProb_of_forall_lt (by rw [Function.update_self]; exact hw'.1.trans h.le)
        fun j hj => ?_
      have := hw'.2 j
      rw [Function.update_of_ne hj] at this
      rw [Function.update_self, Function.update_of_ne hj]
      exact this.trans_lt h
    simp only [this]
    exact winProb_le_one _ _ _
  · simp only [winProb_of_notMem hw]
    exact winProb_nonneg _ _ _

/-- The highest rival bid is the bid of the highest rival value. -/
theorem highestRival_comp [Nontrivial ι] {β : ℝ → ℝ} {S : Set ℝ} (hβ : MonotoneOn β S)
    {y : ι → ℝ} (hy : ∀ j, y j ∈ S) (i : ι) :
    highestRival (fun j => β (y j)) i = β (highestRival y i) := by
  obtain ⟨j, hj, h⟩ := exists_highestRival_eq y i
  rw [h]
  refine le_antisymm ((highestRival_le_iff _ i _).2 fun k hk => ?_)
    (le_highestRival (fun j => β (y j)) hj)
  exact hβ (hy k) (hy j) (h ▸ le_highestRival y hk)

omit [DecidableEq ι] in
/-- Almost surely all values lie in the open support. -/
theorem ae_values_mem (D : ValueDist) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, y j ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  exact ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) D.ae_mem_openSupport

/-- If the others follow the strictly increasing strategy `β`, a bidder who bids `β(z)` wins almost
surely iff `z` exceeds the highest rival value. -/
theorem winProb_ae_eq_highestRival [Nontrivial ι] {ρ : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hρ : ρ ≤ β z) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
      winProb ρ (Function.update (fun j => β (y j)) i (β z)) i =
        (Set.Iio z).indicator (fun _ => 1) (highestRival y i) := by
  have := D.isProbabilityMeasure_law
  filter_upwards [winProb_ae_eq_indicator (β := fun _ => β) (μ := fun _ : ι => D.law) (i := i)
    hρ (fun j _ => law_eq_zero_of_strictMonoOn hβ _), ae_values_mem D] with y hy hy0
  rw [hy]
  have hiff : (∀ j, j ≠ i → β (y j) < β z) ↔ highestRival y i < z := by
    rw [highestRival_lt_iff]
    exact forall₂_congr fun j _ => hβ.lt_iff_lt (openSupport_subset_closedSupport _ (hy0 j)) hz
  by_cases h : highestRival y i < z
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < β z} from hiff.2 h),
      Set.indicator_of_mem (Set.mem_Iio.2 h)]
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β (y j) < β z} from
        fun h' => h (hiff.1 h')),
      Set.indicator_of_notMem (show highestRival y i ∉ Set.Iio z from h)]

/-- The expectation of `ψ(Y₁)` on the event that the bid `β(z)` wins is `∫₀ᶻ ψ(y) g(y) dy`, where
`g` is the density of the highest rival value `Y₁`. -/
theorem integral_winProb_mul [Nontrivial ι] {ρ : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hρ : ρ ≤ β z) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    ∫ y, winProb ρ (Function.update (fun j => β (y j)) i (β z)) i * ψ (highestRival y i)
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ y in (0 : ℝ)..z, ψ y * highestPDF D (Fintype.card ι - 1) y := by
  have hN : 1 ≤ Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
  have h1 : (fun y : ι → ℝ => winProb ρ (Function.update (fun j => β (y j)) i (β z)) i *
      ψ (highestRival y i)) =ᵐ[Measure.pi fun _ : ι => D.law]
        fun y => (Set.Iio z).indicator ψ (highestRival y i) := by
    filter_upwards [winProb_ae_eq_highestRival hβ i hz hρ] with y hy
    rw [hy]
    by_cases h : highestRival y i ∈ Set.Iio z
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [integral_congr_ae h1,
    ← integral_map (f := (Set.Iio z).indicator ψ) (measurable_highestRival i).aemeasurable
      (hψ.indicator measurableSet_Iio).aestronglyMeasurable,
    map_highestRival, integral_indicator measurableSet_Iio, ← highestDist_law D hN,
    setIntegral_law_Iio _ ψ hz.1]
  rfl

/-- If the bid `b` wins with positive probability, this probability is approximated by `G(z)` for
values `z` with `β(z) < b`. -/
theorem winChance_approx [Nontrivial ι] {ρ : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (closedSupport D.ω)) (i : ι) {b : ℝ} (hb : ρ ≤ b) {ε : ℝ} (hε : 0 < ε) :
    winChance ρ (fun _ => D.law) (fun _ => β) i b ≤ ε ∨ ∃ z ∈ closedSupport D.ω, β z < b ∧
      winChance ρ (fun _ => D.law) (fun _ => β) i b < D.F z ^ (Fintype.card ι - 1) + ε := by
  have := D.isProbabilityMeasure_law
  have hm : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  rw [winChance_symmetric' hβ i hb]
  set m := Fintype.card ι - 1
  set p := D.law.real {y | β y < b} with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  -- values with `F ≤ c` have probability at most `c`
  have hle : ∀ c : ℝ, 0 ≤ c → D.law.real {y | D.F y ≤ c} ≤ c := by
    intro c hc
    have h1 : D.law {y | D.F y ≤ c} = volume.restrict (Set.Icc 0 1) (Set.Iic c) := by
      rw [← D.map_F_law, Measure.map_apply D.F_continuous.measurable measurableSet_Iic]
      rfl
    rw [measureReal_def, h1, Measure.restrict_apply measurableSet_Iic]
    have h2 : volume (Set.Iic c ∩ Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc (0 : ℝ) c) :=
      measure_mono fun t ht => ⟨ht.2.1, ht.1⟩
    refine (ENNReal.toReal_mono (by simp) h2).trans ?_
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hc]
  by_cases hpε : p ^ m ≤ ε
  · exact Or.inl hpε
  right
  -- otherwise some `c < p` has `c^m > p^m - ε`
  have hppos : 0 < p := by
    rcases hp0.eq_or_lt with h | h
    · rw [← h, zero_pow hm] at hpε; exact absurd hε.le hpε
    · exact h
  obtain ⟨c, hc0, hcp, hc⟩ : ∃ c, 0 ≤ c ∧ c < p ∧ p ^ m - ε < c ^ m := by
    have h1 : Tendsto (fun c : ℝ => c ^ m) (𝓝[<] p) (𝓝 (p ^ m)) :=
      ((continuous_pow m).tendsto p).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually (lt_mem_nhds (show p ^ m - ε < p ^ m by linarith))
    obtain ⟨c, h3, h4⟩ := (h2.and (Ico_mem_nhdsLT hppos)).exists
    exact ⟨c, h4.1, h4.2, h3⟩
  by_contra hno
  push Not at hno
  have hsub : D.law.real {y | β y < b} ≤ D.law.real {y | D.F y ≤ c} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.ae_mem_openSupport] with y hy hyb
    have h3 := hno y (openSupport_subset_closedSupport _ hy) hyb
    by_contra hlt
    have h4 : c ^ m ≤ D.F y ^ m := pow_le_pow_left₀ hc0 (not_le.1 hlt).le _
    linarith
  exact absurd (hsub.trans (hle c hc0)) (not_le.2 hcp)

/-! ### Equilibria with a threshold -/

/-- **Equilibrium with a threshold.** Let `β` be strictly increasing on `[0, ω]`, and suppose that

* bids below the reserve price cost nothing, higher bids cost at least as much, and a bid that wins
  with probability `w ≤ G(r)` costs at least `r w` in expectation,
* bidders with values below `r` bid below the reserve price, and those with values `z > r` have
  the expected payment `r G(r) + ∫_r^z y g(y) dy`,
* a bidder with value `r` stays out or has the expected payment `r G(r)`.

Then `β` is a symmetric equilibrium. -/
theorem isSymmetricEq_of_threshold [Nontrivial ι] {A : Format ι} (hA : A.IsMeasurable)
    {D : ValueDist} {r : ℝ} (hr : 0 ≤ r) {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (hpay : ∀ i x b, A.interimPayoff (fun _ => D.law) (fun _ => β) i x b =
      winChance A.reserve (fun _ => D.law) (fun _ => β) i b * x -
        A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hout : ∀ i, ∀ b < A.reserve, A.interimPayment (fun _ => D.law) (fun _ => β) i b = 0)
    (hmono : ∀ i a b, A.reserve ≤ a → a ≤ b →
      A.interimPayment (fun _ => D.law) (fun _ => β) i a ≤
        A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hmin : ∀ i b, A.reserve ≤ b →
      r * min (winChance A.reserve (fun _ => D.law) (fun _ => β) i b)
        (D.F r ^ (Fintype.card ι - 1)) ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hlow : ∀ z ∈ closedSupport D.ω, z < r → β z < A.reserve)
    (hhigh : ∀ z ∈ closedSupport D.ω, r < z → A.reserve ≤ β z ∧
      ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        thresholdPayment D (Fintype.card ι) r z)
    (hat : r ∈ closedSupport D.ω → β r < A.reserve ∨ (A.reserve ≤ β r ∧
      ∀ i, A.interimPayment (fun _ => D.law) (fun _ => β) i (β r) =
        thresholdPayment D (Fintype.card ι) r r)) :
    A.IsSymmetricEq D β := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  rw [Format.isSymmetricEq_iff hA (aemeasurable_of_monotoneOn hβ.monotoneOn)]
  intro i x hx b
  -- the equilibrium payoff
  have hstay : ∀ a, a < A.reserve →
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x a = 0 := fun a ha => by
    rw [hpay, hout i a ha, winChance_of_lt_reserve _ _ i ha, zero_mul, sub_zero]
  have hin : ∀ z ∈ closedSupport D.ω, A.reserve ≤ β z →
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        thresholdPayment D (Fintype.card ι) r z →
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
        D.F z ^ (Fintype.card ι - 1) * x - thresholdPayment D (Fintype.card ι) r z := by
    intro z hz h1 h2
    rw [hpay, h2, winChance_symmetric hβ i hz h1]
  have heq : (r ≤ x → A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) =
        D.F x ^ (Fintype.card ι - 1) * x - thresholdPayment D (Fintype.card ι) r x) ∧
      (x < r → A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) = 0) := by
    refine ⟨fun h => ?_, fun h => hstay _ (hlow x hx h)⟩
    rcases h.eq_or_lt with h | h
    · subst h
      rcases hat hx with h' | h'
      · rw [hstay _ h', thresholdPayment_self]; ring
      · exact hin r hx h'.1 (h'.2 i)
    · exact hin x hx (hhigh x hx h).1 ((hhigh x hx h).2 i)
  have heq0 : 0 ≤ A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) := by
    rcases le_or_gt r x with h | h
    · rw [heq.1 h]; exact threshold_profit_nonneg D hN hr h
    · rw [heq.2 h]
  rcases lt_or_ge b A.reserve with hb | hb
  · rwa [hstay b hb]
  -- a participating bid `b`: approximate from below
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεx⟩ : ∃ ε > 0, ε * x ≤ δ :=
    ⟨δ / (x + 1), div_pos hδ (by linarith [hx.1]), by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hx.1])]; nlinarith⟩
  -- bids that win with probability at most `G(r) + ε`
  have hlowcase : winChance A.reserve (fun _ => D.law) (fun _ => β) i b ≤
      D.F r ^ (Fintype.card ι - 1) + ε →
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) + δ := by
    intro hw
    have h1 := hmin i b hb
    have hw0 : 0 ≤ winChance A.reserve (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => winProb_nonneg _ _ _
    set w := winChance A.reserve (fun _ => D.law) (fun _ => β) i b
    have hG : 0 ≤ D.F r ^ (Fintype.card ι - 1) := pow_nonneg (D.F_nonneg r) _
    have hkey : A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        max 0 (D.F r ^ (Fintype.card ι - 1) * (x - r)) + δ := by
      rw [hpay]
      change w * x - _ ≤ _
      rcases le_total w (D.F r ^ (Fintype.card ι - 1)) with h | h
      · rw [min_eq_left h] at h1
        rcases le_total x r with hxr | hxr
        · have := le_max_left 0 (D.F r ^ (Fintype.card ι - 1) * (x - r))
          nlinarith
        · have := le_max_right 0 (D.F r ^ (Fintype.card ι - 1) * (x - r))
          nlinarith
      · rw [min_eq_right h] at h1
        have := le_max_right 0 (D.F r ^ (Fintype.card ι - 1) * (x - r))
        nlinarith [hx.1]
    refine hkey.trans (add_le_add ?_ le_rfl)
    refine max_le heq0 ?_
    rcases le_or_gt r x with h | h
    · rw [heq.1 h]
      have := (threshold_loss D hN hr le_rfl (x := x) (z := r)).1 h
      rw [thresholdPayment_self] at this
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hG (by linarith)).trans heq0
  rcases winChance_approx (ρ := A.reserve) hβ i hb hε with h | ⟨z, hz, hzb, hw⟩
  · exact hlowcase (h.trans (by linarith [pow_nonneg (D.F_nonneg r) (Fintype.card ι - 1)]))
  rcases le_or_gt z r with hzr | hzr
  · refine hlowcase (hw.le.trans (add_le_add ?_ le_rfl))
    exact pow_le_pow_left₀ (D.F_nonneg z) (D.F_mono hzr) _
  · have h1 := hmono i _ _ (hhigh z hz hzr).1 hzb.le
    rw [(hhigh z hz hzr).2 i] at h1
    have h2 : A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        D.F z ^ (Fintype.card ι - 1) * x - thresholdPayment D (Fintype.card ι) r z + δ := by
      rw [hpay]
      nlinarith [hx.1]
    refine h2.trans (add_le_add ?_ le_rfl)
    have h3 := threshold_loss D hN hr hzr.le (x := x)
    rcases le_or_gt r x with h | h
    · rw [heq.1 h]; exact h3.1 h
    · rw [heq.2 h]
      refine (h3.2 h.le).trans ?_
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (D.F_nonneg r) _) (by linarith)

end Krishna.PrivateValues
