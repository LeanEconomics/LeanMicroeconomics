/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.SymmetricModel
import KrishnaPrivateValues.HighestRivalValue
import KrishnaRevenueEquivalence.Envelope

/-!
# Standard auctions and their increasing equilibria

Krishna, *Auction Theory*, §3.1 (pp. 27-28). A standard auction is a `Format` of the project
`KrishnaPrivateValues`: the highest bidder gets the object, and what winners and losers pay is any
function of the bids.

* `IsStandardRule`: the property of allocation rules that defines standard auctions;
  `claim_3_a` shows that every `Format` has it, `claim_3_lottery` that a lottery does not.
* `IsSymmetricEqBelow A D β`: `β(x)` is optimal, against all bids, at every value `x ∈ [0, ω)`.
  This is the equilibrium notion of the chapter. It leaves out only the value `ω` when `ω` is
  finite, which has probability zero. In several auctions of this chapter bids are unbounded as
  `x → ω`, and a bidder with value `ω` would have no optimal bid. An equilibrium in the sense of
  Chapter 2 is one in this sense, and for `ω = ∞` the two notions agree.
* `IsIncreasingEq A D β`: an equilibrium that is strictly increasing, in which every bid reaches the
  reserve price, and in which the expected payments exist.
* `PaysAtMostBid A`: nobody pays more than what he bid, and nobody is paid. All formats of the
  chapter have this property. It guarantees that expected payments exist.
* `optimal_of_envPay`: a sufficient condition for an equilibrium in terms of winning probabilities
  and expected payments. It is used for every auction of this chapter.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Standard allocation rules, and the lottery -/

omit [Fintype ι] [DecidableEq ι] in
/-- An allocation rule gives the probability `q b i` that bidder `i` gets the object at the bids
`b`. It is **standard** (Krishna, p. 27) if only a highest bidder can get the object. Bids are
nonnegative. -/
def IsStandardRule (q : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∀ i, 0 < q b i → ∀ j, b j ≤ b i

omit [DecidableEq ι] in
/-- **p. 27** (Krishna): in a `Format` with any reserve price the object goes to a highest bidder,
so it is a standard auction. In particular first-price and second-price auctions are. -/
theorem claim_3_a (r : ℝ) : IsStandardRule fun (b : ι → ℝ) i => winProb r b i :=
  fun _ _ _ hi j => (mem_winners.1 (winProb_pos_iff.1 hi)).2 j

omit [DecidableEq ι] in
/-- **p. 27** (Krishna): in a lottery a bidder wins with probability equal to the ratio of his bid
to the sum of all bids. -/
noncomputable def lotteryProb (b : ι → ℝ) (i : ι) : ℝ := b i / ∑ j, b j

omit [DecidableEq ι] in
/-- The lottery is an allocation rule: the probabilities are nonnegative and add up to one if some
bid is positive. -/
theorem lotteryProb_sum {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) (h : ∃ j, 0 < b j) :
    (∀ i, 0 ≤ lotteryProb b i) ∧ ∑ i, lotteryProb b i = 1 := by
  obtain ⟨j, hj⟩ := h
  have hs : 0 < ∑ j, b j := Finset.sum_pos' (fun j _ => hb j) ⟨j, Finset.mem_univ j, hj⟩
  refine ⟨fun i => div_nonneg (hb i) hs.le, ?_⟩
  simp only [lotteryProb]
  rw [← Finset.sum_div, div_self hs.ne']

omit [DecidableEq ι] in
/-- **p. 27** (Krishna): a lottery with at least two bidders is not a standard auction. A bidder who
bids a positive amount wins with positive probability even if somebody else bids more. -/
theorem claim_3_lottery [Nontrivial ι] :
    ¬ IsStandardRule (lotteryProb : (ι → ℝ) → ι → ℝ) ∧
      ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∀ i j, 0 < b i → b i < b j → 0 < lotteryProb b i := by
  have h2 : ∀ b : ι → ℝ, (∀ j, 0 ≤ b j) → ∀ i j, 0 < b i → b i < b j → 0 < lotteryProb b i :=
    fun b hb i _ hi _ => div_pos hi
      (Finset.sum_pos' (fun j _ => hb j) ⟨i, Finset.mem_univ i, hi⟩)
  classical
  refine ⟨fun h => ?_, h2⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  set b : ι → ℝ := fun k => if k = i then 1 else 2 with hbd
  have hb : ∀ k, 0 ≤ b k := fun k => by simp only [hbd]; split_ifs <;> norm_num
  have hbi : b i = 1 := by simp [hbd]
  have hbj : b j = 2 := by simp [hbd, hij.symm]
  have := h b hb i (h2 b hb i j (by rw [hbi]; norm_num) (by rw [hbi, hbj]; norm_num)) j
  rw [hbi, hbj] at this
  norm_num at this

/-! ### Winning probabilities of a strategy that is increasing on `[0, ω)` -/

/-- A strategy that is increasing on `[0, ω)` is measurable for the law of the values. -/
theorem half_aemeasurable {D : ValueDist} {β : ℝ → ℝ} (hβ : MonotoneOn β (halfSupport D.ω)) :
    AEMeasurable β D.law := by
  have h := aemeasurable_restrict_of_monotoneOn (μ := D.law) (measurableSet_openSupport D.ω)
    (hβ.mono (openSupport_subset_half D.ω))
  rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_openSupport] at h

/-- No bid is made with positive probability. -/
theorem half_law_eq_zero {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    (b : ℝ) : D.law {y | β y = b} = 0 := by
  have := D.noAtoms_law
  have hs : ({y | β y = b} ∩ openSupport D.ω).Subsingleton := fun y hy z hz =>
    hβ.injOn (openSupport_subset_half _ hy.2) (openSupport_subset_half _ hz.2)
      (hy.1.trans hz.1.symm)
  refine measure_mono_null (t := ({y | β y = b} ∩ openSupport D.ω) ∪ (openSupport D.ω)ᶜ)
    (fun y hy => ?_) (measure_union_null (hs.measure_zero D.law) D.ae_mem_openSupport)
  by_cases h : y ∈ openSupport D.ω
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr h

/-- `Prob[β(X) < β(z)] = F(z)` for `z ∈ [0, ω)`. -/
theorem half_law_lt {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω)) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) : D.law.real {y | β y < β z} = D.F z := by
  rw [← D.law_real_Iio z]
  refine measureReal_congr ?_
  filter_upwards [D.ae_mem_openSupport] with y hy
  exact propext (hβ.lt_iff_lt (openSupport_subset_half _ hy) hz)

/-- If the others follow `β`, a bid `b ≥ r` wins with probability `Prob[β(X) < b]^{N-1}`. -/
theorem half_winChance' {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {b : ℝ} (hr : r ≤ b) :
    winChance r (fun _ => D.law) (fun _ => β) i b =
      D.law.real {y | β y < b} ^ (Fintype.card ι - 1) := by
  have := D.isProbabilityMeasure_law
  rw [winChance_eq_prod (fun _ => half_aemeasurable hβ.monotoneOn) hr
    fun _ _ => half_law_eq_zero hβ _]
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **p. 28** (Krishna): the bid `β(z)` wins with probability `G(z) = F(z)^{N-1}`. -/
theorem half_winChance {r : ℝ} {D : ValueDist} {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (i : ι) {z : ℝ} (hz : z ∈ halfSupport D.ω)
    (hr : r ≤ β z) :
    winChance r (fun _ => D.law) (fun _ => β) i (β z) = D.F z ^ (Fintype.card ι - 1) := by
  rw [half_winChance' hβ i hr, half_law_lt hβ hz]

theorem winChance_nonneg' (r : ℝ) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) :
    0 ≤ winChance r μ β i b := integral_nonneg fun _ => winProb_nonneg _ _ _

theorem winChance_le_one' (r : ℝ) (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) :
    winChance r (fun _ => D.law) (fun _ => β) i b ≤ 1 := by
  have := D.isProbabilityMeasure_law
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := 1)
    (Eventually.of_forall fun y => ?_)).trans (by simp))
  rw [Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
  exact winProb_le_one _ _ _

/-- A bid below the bids of all positive values never wins if there is a rival. -/
theorem winChance_low [Nontrivial ι] {r : ℝ} {D : ValueDist} {β : ℝ → ℝ} (i : ι) {b : ℝ}
    (hb : ∀ y ∈ openSupport D.ω, b < β y) :
    winChance r (fun _ => D.law) (fun _ => β) i b = 0 := by
  have := D.isProbabilityMeasure_law
  obtain ⟨j, hj⟩ := exists_ne i
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_pi_of_ae (μ := fun _ : ι => D.law) (j := j) D.ae_mem_openSupport] with y hy
  refine winProb_of_lt (j := j) ?_
  rw [Function.update_self, Function.update_of_ne hj]
  exact hb _ hy

/-! ### Optimality from winning probabilities and payments -/

/-- A bid is `β(z)` for some `z ∈ (0, ω)`, or below all these bids, or above all of them. -/
theorem bid_cover {ω : EReal} {β : ℝ → ℝ} (hc : ContinuousOn β (openSupport ω)) (b : ℝ) :
    (∃ z ∈ openSupport ω, β z = b) ∨ (∀ y ∈ openSupport ω, b < β y) ∨
      ∀ y ∈ openSupport ω, β y < b := by
  by_cases h1 : ∀ y ∈ openSupport ω, b < β y
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∀ y ∈ openSupport ω, β y < b
  · exact Or.inr (Or.inr h2)
  push Not at h1 h2
  obtain ⟨y, hy, hyb⟩ := h1
  obtain ⟨z, hz, hzb⟩ := h2
  have := (openSupport_convex ω).isPreconnected.intermediate_value hy hz hc ⟨hyb, hzb⟩
  exact Or.inl this

/-- **Sufficient condition for an equilibrium.** Let `W b` and `M b` be the winning probability and
the expected payment at the bid `b`. Suppose that on the bids `β(z)`, `z ∈ [0, ω)`, they equal
`P(z)` and `envPay P z` for a nondecreasing `P` with limit `1` at `ω`; that low bids win at most
with probability `P(0)` and do not have a negative cost; and that bids above the range of `β` cost
at least as much as the bids in the range. Then `β(x)` is optimal against every bid. -/
theorem optimal_of_envPay {ω : EReal} (hω : 0 < ω) {P W M β : ℝ → ℝ} {r : ℝ}
    (hP : MonotoneOn P (halfSupport ω)) (hlim : Tendsto P (upperEnd ω) (𝓝 1))
    (hc : ContinuousOn β (openSupport ω)) (hW : ∀ z ∈ halfSupport ω, W (β z) = P z)
    (hM : ∀ z ∈ halfSupport ω, M (β z) = envPay P z) (hW1 : ∀ b, W b ≤ 1)
    (hlow : ∀ b, (b < r ∨ ∀ y ∈ openSupport ω, b < β y) → W b ≤ P 0 ∧ 0 ≤ M b)
    (hhigh : ∀ b, r ≤ b → (∀ y ∈ openSupport ω, β y < b) → ∀ z ∈ halfSupport ω,
      envPay P z ≤ M b)
    {x : ℝ} (hx : x ∈ halfSupport ω) (b : ℝ) : W b * x - M b ≤ W (β x) * x - M (β x) := by
  have hsub : ∀ z ∈ halfSupport ω, Set.Icc 0 z ⊆ halfSupport ω := fun z hz y hy =>
    half_of_le hz hy.1 hy.2
  have key : ∀ z ∈ halfSupport ω, P z * x - envPay P z ≤ P x * x - envPay P x := fun z hz =>
    envelope_optimal hP hx.1 hz.1 (hsub x hx) (hsub z hz)
  rw [hW x hx, hM x hx]
  have hlow' : (b < r ∨ ∀ y ∈ openSupport ω, b < β y) →
      W b * x - M b ≤ P x * x - envPay P x := fun h => by
    obtain ⟨h1, h2⟩ := hlow b h
    have h3 := key 0 (zero_mem_half hω)
    rw [envPay_zero] at h3
    have := mul_le_mul_of_nonneg_right h1 hx.1
    linarith
  rcases lt_or_ge b r with hr | hr
  · exact hlow' (Or.inl hr)
  rcases bid_cover hc b with ⟨z, hz, rfl⟩ | h | h
  · have hz' := openSupport_subset_half _ hz
    rw [hW z hz', hM z hz']
    exact key z hz'
  · exact hlow' (Or.inr h)
  · have := upperEnd_neBot hω
    have hl : Tendsto (fun z => P x * x - envPay P x + (1 - P z) * x) (upperEnd ω)
        (𝓝 (P x * x - envPay P x)) := by
      simpa using ((hlim.const_sub 1).mul_const x).const_add (P x * x - envPay P x)
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_upperEnd (x := 0) (by simpa using hω)] with z hz
    have hz' : z ∈ halfSupport ω := ⟨hz.1.le, hz.2⟩
    have h1 := key z hz'
    have h2 := hhigh b hr h z hz'
    have h3 := mul_le_mul_of_nonneg_right (hW1 b) hx.1
    linarith

/-- If `ω` is finite, `P` is strictly increasing and the bids `β(z)` are unbounded, then **a bidder
with value `ω` has no optimal bid**: every bid is beaten by a higher one. This is why equilibrium is
required at the values below `ω` only. -/
theorem no_optimal_at_top {w : ℝ} (hw : 0 < w) {P W M β : ℝ → ℝ} {r : ℝ}
    (hP : StrictMonoOn P (halfSupport (w : EReal)))
    (hc : ContinuousOn β (openSupport (w : EReal)))
    (hW : ∀ z ∈ halfSupport (w : EReal), W (β z) = P z)
    (hM : ∀ z ∈ halfSupport (w : EReal), M (β z) = envPay P z)
    (hlow : ∀ b, (b < r ∨ ∀ y ∈ openSupport (w : EReal), b < β y) → W b ≤ P 0 ∧ 0 ≤ M b)
    (hunb : ∀ b, ∃ y ∈ openSupport (w : EReal), b ≤ β y) (b : ℝ) :
    ∃ b', W b * w - M b < W b' * w - M b' := by
  have hsub : ∀ z ∈ halfSupport (w : EReal), Set.Icc 0 z ⊆ halfSupport (w : EReal) :=
    fun z hz y hy => half_of_le hz hy.1 hy.2
  have key : ∀ z ∈ halfSupport (w : EReal), ∃ b', P z * w - envPay P z < W b' * w - M b' := by
    intro z hz
    have hzw : z < w := EReal.coe_lt_coe_iff.1 hz.2
    have hz' : (z + w) / 2 ∈ halfSupport (w : EReal) :=
      ⟨by linarith [hz.1], EReal.coe_lt_coe_iff.2 (by linarith)⟩
    refine ⟨β ((z + w) / 2), ?_⟩
    rw [hW _ hz', hM _ hz']
    have h1 := (envPay_increment hP.monotoneOn (hsub _ hz') hz.1
      (show z ≤ (z + w) / 2 by linarith)).2
    have h2 := hP hz hz' (by linarith)
    have := mul_pos (show 0 < w - (z + w) / 2 by linarith) (sub_pos.2 h2)
    linarith
  have h0 : (0 : ℝ) ∈ halfSupport (w : EReal) := ⟨le_rfl, by exact_mod_cast hw⟩
  have hlow' : (b < r ∨ ∀ y ∈ openSupport (w : EReal), b < β y) →
      ∃ b', W b * w - M b < W b' * w - M b' := fun h => by
    obtain ⟨h1, h2⟩ := hlow b h
    obtain ⟨b', hb'⟩ := key 0 h0
    rw [envPay_zero] at hb'
    exact ⟨b', by linarith [mul_le_mul_of_nonneg_right h1 hw.le]⟩
  rcases bid_cover hc b with ⟨z, hz, rfl⟩ | h | h
  · have hz' := openSupport_subset_half _ hz
    rw [hW z hz', hM z hz']
    exact key z hz'
  · exact hlow' (Or.inr h)
  · obtain ⟨y, hy, hle⟩ := hunb b
    exact absurd (h y hy) (not_lt.2 hle)

/-! ### Equilibrium at the values below `ω` -/

variable (A : Format ι)

/-- **Symmetric equilibrium** at the values `x ∈ [0, ω)`: if all others follow `β`, the bid `β(x)`
is optimal against *all* bids for every value `x ∈ [0, ω)`, in the Bayesian game of the auction with
independent draws from `D`. -/
def IsSymmetricEqBelow (D : ValueDist) (β : ℝ → ℝ) : Prop :=
  (A.game (iidSignals ι D)).IsBNEOn (fun _ => halfSupport D.ω) fun _ => β

variable {A}

/-- The equilibrium condition in terms of the expected payoff as an integral over the others'
values. -/
theorem isSymmetricEqBelow_iff (hA : A.IsMeasurable) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) :
    IsSymmetricEqBelow A D β ↔ ∀ i, ∀ x ∈ halfSupport D.ω, ∀ b,
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b ≤
        A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β x) := by
  have := D.isProbabilityMeasure_law
  have h : ∀ i x b, (A.game (iidSignals ι D)).interim (fun _ => β) i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := fun i x b =>
    Format.interim_eq_interimPayoff hA (fun _ => hβ) i x b
  simp only [IsSymmetricEqBelow, IncompleteGame.IsBNEOn, h]

/-- An equilibrium in the sense of Chapter 2, at all values in `[0, ω]`, is one at the values below
`ω`. -/
theorem symmetricEq_below {D : ValueDist} {β : ℝ → ℝ} (h : A.IsSymmetricEq D β) :
    IsSymmetricEqBelow A D β :=
  fun i x hx b => h i x (halfSupport_subset_closed _ hx) b

/-- For `ω = ∞` the two notions of equilibrium agree. -/
theorem symmetricEqBelow_iff_of_top {D : ValueDist} (hω : D.ω = ⊤) {β : ℝ → ℝ} :
    IsSymmetricEqBelow A D β ↔ A.IsSymmetricEq D β := by
  unfold IsSymmetricEqBelow Format.IsSymmetricEq
  rw [hω, halfSupport_eq_closed]

/-- In general the difference is a set of values of probability zero, so an equilibrium at the
values below `ω` is optimal ex ante for every bidder whenever expected payoffs exist. -/
theorem symmetricEqBelow_exAnte {D : ValueDist} {β : ℝ → ℝ} (h : IsSymmetricEqBelow A D β)
    (hint : ∀ i, Integrable (fun x : ι → ℝ => A.payoff (fun j => β (x j)) i (x i))
      (Measure.pi fun _ => D.law)) :
    (A.game (iidSignals ι D)).IsExAnteEq fun _ => β := by
  have := D.isProbabilityMeasure_law
  refine IncompleteGame.equation_F_2_on _ h (fun i => ?_) hint
  change ∀ᵐ t ∂((Measure.pi fun _ : ι => D.law).map fun x => x i), t ∈ halfSupport D.ω
  rw [(measurePreserving_eval (fun _ : ι => D.law) i).map_eq]
  exact D.ae_mem_openSupport.mono fun x hx => openSupport_subset_half _ hx

/-! ### Payments between zero and the bid -/

omit [DecidableEq ι] in
variable (A) in
/-- Nobody pays more than his bid, and nobody is paid. A bid below `0` stands for staying out and
costs nothing. The payment of a winner only matters at bids at which he can win. -/
structure PaysAtMostBid : Prop where
  win : ∀ b i, i ∈ winners A.reserve b → A.payWin b i ∈ Set.Icc 0 (max (b i) 0)
  lose : ∀ b i, A.payLose b i ∈ Set.Icc 0 (max (b i) 0)

omit [DecidableEq ι] in
theorem PaysAtMostBid.payment (h : PaysAtMostBid A) (b : ι → ℝ) (i : ι) :
    A.payment b i ∈ Set.Icc 0 (max (b i) 0) := by
  have hl := h.lose b i
  have h0 := winProb_nonneg A.reserve b i
  have h1 := winProb_le_one A.reserve b i
  unfold Format.payment
  by_cases hi : i ∈ winners A.reserve b
  · have hw := h.win b i hi
    constructor
    · exact add_nonneg (mul_nonneg h0 hw.1) (mul_nonneg (sub_nonneg.2 h1) hl.1)
    · have h2 := mul_le_mul_of_nonneg_left hw.2 h0
      have h3 := mul_le_mul_of_nonneg_left hl.2 (sub_nonneg.2 h1)
      linarith
  · rw [winProb_of_notMem hi, zero_mul, zero_add, sub_zero, one_mul]
    exact hl

/-- The payments of a bidder are integrable, whatever strategies the others use. -/
theorem PaysAtMostBid.integrable (h : PaysAtMostBid A) (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (i : ι) (b : ℝ) :
    Integrable (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i b) i)
      (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  refine Format.integrable_payment hA (μ := fun _ => D.law) (β := fun _ => β) (fun _ => hβ) i b
    (C := max b 0) fun a ha => ?_
  have := h.payment a i
  rw [abs_of_nonneg this.1, ← ha]
  exact this.2

theorem PaysAtMostBid.interim_nonneg (h : PaysAtMostBid A) (D : ValueDist) (β : ℝ → ℝ) (i : ι)
    (b : ℝ) : 0 ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b :=
  integral_nonneg fun _ => (h.payment _ i).1

/-- A bid of `0` or less costs nothing. -/
theorem PaysAtMostBid.interim_nonpos_bid (h : PaysAtMostBid A) (D : ValueDist) (β : ℝ → ℝ) (i : ι)
    {b : ℝ} (hb : b ≤ 0) : A.interimPayment (fun _ => D.law) (fun _ => β) i b = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have := h.payment (Function.update (fun j => β (y j)) i b) i
  rw [Function.update_self, max_eq_right hb] at this
  exact le_antisymm this.2 this.1

/-! ### Increasing equilibria -/

variable (A) in
/-- The equilibria of **Proposition 3.1** (Krishna, p. 28): a symmetric equilibrium `β` that is
strictly increasing. Two things that the book leaves implicit are part of the definition. The
object is always sold, that is, the bids reach the reserve price if there is one; and the expected
payments in equilibrium exist. -/
structure IsIncreasingEq (D : ValueDist) (β : ℝ → ℝ) : Prop where
  isEq : IsSymmetricEqBelow A D β
  strictMono : StrictMonoOn β (halfSupport D.ω)
  sold : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x
  integrable : ∀ i, ∀ x ∈ halfSupport D.ω,
    Integrable (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i (β x)) i)
      (Measure.pi fun _ => D.law)

/-- Being an increasing equilibrium depends only on the strategy on `[0, ω)`. -/
theorem IsIncreasingEq.congr (hA : A.IsMeasurable) {D : ValueDist} {β β' : ℝ → ℝ}
    (h : IsIncreasingEq A D β) (heq : Set.EqOn β β' (halfSupport D.ω)) :
    IsIncreasingEq A D β' := by
  have := D.isProbabilityMeasure_law
  have hs : StrictMonoOn β' (halfSupport D.ω) := h.strictMono.congr heq
  have hae : ∀ᵐ t ∂D.law, β t = β' t :=
    D.ae_mem_openSupport.mono fun x hx => heq (openSupport_subset_half _ hx)
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), ∀ j, β (y j) = β' (y j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
  have hpay : ∀ (i : ι) x b, A.interimPayoff (fun _ => D.law) (fun _ => β') i x b =
      A.interimPayoff (fun _ => D.law) (fun _ => β) i x b := fun i x b =>
    integral_congr_ae (hall.mono fun y hy => by simp only [hy])
  refine ⟨(isSymmetricEqBelow_iff hA (half_aemeasurable hs.monotoneOn)).2 fun i x hx b => ?_, hs,
    fun x hx => (h.sold x hx).trans_eq (heq hx), fun i x hx => ?_⟩
  · rw [hpay, hpay, ← heq hx]
    exact (isSymmetricEqBelow_iff hA (half_aemeasurable h.strictMono.monotoneOn)).1 h.isEq i x hx b
  · refine (h.integrable i x hx).congr (hall.mono fun y hy => ?_)
    simp only [hy, heq hx]

/-- **p. 28** (Krishna): the expected payoff `G(z) x - m(z)` of a bidder with value `x` who bids
`β(z)`. The payment `m(z)` does not depend on `x`. -/
theorem claim_3_b {D : ValueDist} {β : ℝ → ℝ} (h : IsIncreasingEq A D β) (i : ι) (x : ℝ) {z : ℝ}
    (hz : z ∈ halfSupport D.ω) :
    A.interimPayoff (fun _ => D.law) (fun _ => β) i x (β z) =
      D.F z ^ (Fintype.card ι - 1) * x -
        A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) := by
  have := D.isProbabilityMeasure_law
  rw [Format.interimPayoff_eq (fun _ => half_aemeasurable h.strictMono.monotoneOn)
    (h.integrable i z hz), half_winChance h.strictMono i hz (h.sold z hz)]

/-- An equilibrium with payments between zero and the bid is an increasing equilibrium in the sense
of the definition if it is strictly increasing and its bids reach the reserve price. -/
theorem PaysAtMostBid.isIncreasingEq (hp : PaysAtMostBid A) (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (h : IsSymmetricEqBelow A D β) (hβ : StrictMonoOn β (halfSupport D.ω))
    (hs : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x) : IsIncreasingEq A D β :=
  ⟨h, hβ, hs, fun i x _ => hp.integrable hA (half_aemeasurable hβ.monotoneOn) i (β x)⟩

/-- If nobody pays more than his bid and nobody is paid, a bidder with value `0` pays nothing in
equilibrium: he could bid `0`. So the condition `m(0) = 0` of Proposition 3.1 is automatic. -/
theorem PaysAtMostBid.payment_zero (hp : PaysAtMostBid A) (hA : A.IsMeasurable) {D : ValueDist}
    {β : ℝ → ℝ} (h : IsIncreasingEq A D β) (i : ι) :
    A.interimPayment (fun _ => D.law) (fun _ => β) i (β 0) = 0 := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have h1 := (isSymmetricEqBelow_iff hA hm).1 h.isEq i 0 (zero_mem_half D.ω_pos) 0
  rw [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _),
    Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _),
    hp.interim_nonpos_bid D β i le_rfl, mul_zero, mul_zero] at h1
  exact le_antisymm (by linarith) (hp.interim_nonneg D β i _)

/-- `F^m` is nondecreasing, and strictly increasing on the support if `m ≥ 1`. -/
theorem F_pow_mono (D : ValueDist) (m : ℕ) : Monotone fun y => D.F y ^ m := fun a _ hab =>
  pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab) _

theorem F_pow_strictMonoOn (D : ValueDist) {m : ℕ} (hm : m ≠ 0) :
    StrictMonoOn (fun y => D.F y ^ m) (halfSupport D.ω) := fun a ha _ hb hab =>
  pow_lt_pow_left₀ (D.F_strictMonoOn (halfSupport_subset_closed _ ha)
    (halfSupport_subset_closed _ hb) hab) (D.F_nonneg a) hm

/-- **Verification of an equilibrium** in a format without a reserve price in which nobody pays more
than his bid: it is enough that the expected payments at the bids `β(z)` are those of
revenue equivalence, and that bids above the range of `β` cost at least as much as those in the
range. -/
theorem PaysAtMostBid.eq_of_payment [Nontrivial ι] (hp : PaysAtMostBid A) (hA : A.IsMeasurable)
    (hr : A.reserve = 0) {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    (h0 : 0 ≤ β 0) (hc : ContinuousOn β (openSupport D.ω))
    (hpay : ∀ i, ∀ z ∈ halfSupport D.ω, A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z)
    (hhigh : ∀ i b, 0 ≤ b → (∀ y ∈ openSupport D.ω, β y < b) → ∀ z ∈ halfSupport D.ω,
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z ≤
        A.interimPayment (fun _ => D.law) (fun _ => β) i b) : IsIncreasingEq A D β := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable hβ.monotoneOn
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hz := zero_mem_half D.ω_pos
  have hs : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x := fun x hx => by
    rw [hr]; exact h0.trans (hβ.monotoneOn hz hx hx.1)
  refine hp.isIncreasingEq hA ((isSymmetricEqBelow_iff hA hm).2 fun i x hx b => ?_) hβ hs
  rw [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _),
    Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _)]
  refine optimal_of_envPay (P := fun y => D.F y ^ (Fintype.card ι - 1))
    (W := winChance A.reserve (fun _ => D.law) (fun _ => β) i)
    (M := A.interimPayment (fun _ => D.law) (fun _ => β) i) (r := 0) D.ω_pos
    ((F_pow_mono D _).monotoneOn _) (by simpa using D.F_tendsto_upperEnd.pow _) hc
    (fun z hz => half_winChance hβ i hz (hs z hz)) (hpay i)
    (winChance_le_one' _ D β i) (fun b hb => ⟨?_, hp.interim_nonneg D β i b⟩)
    (fun b hb h => hhigh i b hb h) hx b
  rcases hb with hb | hb
  · rw [winChance_of_lt_reserve _ _ i (by rwa [hr])]
    exact pow_nonneg (D.F_nonneg 0) _
  · rw [winChance_low i hb]
    exact pow_nonneg (D.F_nonneg 0) _

/-- In such an equilibrium with unbounded bids and a finite `ω`, a bidder with value `ω` has no
optimal bid. -/
theorem PaysAtMostBid.no_optimal_at_top [Nontrivial ι] (hp : PaysAtMostBid A)
    (hA : A.IsMeasurable) (hr : A.reserve = 0) {D : ValueDist} {w : ℝ} (hw : D.ω = w) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (halfSupport D.ω)) (h0 : 0 ≤ β 0) (hc : ContinuousOn β (openSupport D.ω))
    (hpay : ∀ i, ∀ z ∈ halfSupport D.ω, A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z)
    (hunb : ∀ b, ∃ y ∈ openSupport D.ω, b ≤ β y) (i : ι) (b : ℝ) :
    ∃ b', A.interimPayoff (fun _ => D.law) (fun _ => β) i w b <
      A.interimPayoff (fun _ => D.law) (fun _ => β) i w b' := by
  have := D.isProbabilityMeasure_law
  have hm := half_aemeasurable hβ.monotoneOn
  have hN : Fintype.card ι - 1 ≠ 0 := by have := Fintype.one_lt_card (α := ι); omega
  have hz := zero_mem_half D.ω_pos
  have hw0 : 0 < w := by have := D.ω_pos; rw [hw] at this; exact_mod_cast this
  have hs : ∀ x ∈ halfSupport D.ω, A.reserve ≤ β x := fun x hx => by
    rw [hr]; exact h0.trans (hβ.monotoneOn hz hx hx.1)
  simp only [Format.interimPayoff_eq (fun _ => hm) (hp.integrable hA hm i _)]
  refine Krishna.RevenueEquivalence.no_optimal_at_top (β := β)
    (P := fun y => D.F y ^ (Fintype.card ι - 1))
    (W := winChance A.reserve (fun _ => D.law) (fun _ => β) i)
    (M := A.interimPayment (fun _ => D.law) (fun _ => β) i) (r := 0) hw0
    (hw ▸ F_pow_strictMonoOn D hN) (hw ▸ hc)
    (fun z hz => half_winChance hβ i (hw ▸ hz) (hs z (hw ▸ hz))) (fun z hz => hpay i z (hw ▸ hz))
    (fun b hb => ⟨?_, hp.interim_nonneg D β i _⟩) (hw ▸ hunb) b
  rw [← hw] at hb
  rcases hb with hb | hb
  · rw [winChance_of_lt_reserve _ _ i (by rwa [hr])]
    exact pow_nonneg (D.F_nonneg 0) _
  · rw [winChance_low i hb]
    exact pow_nonneg (D.F_nonneg 0) _

end Krishna.RevenueEquivalence
