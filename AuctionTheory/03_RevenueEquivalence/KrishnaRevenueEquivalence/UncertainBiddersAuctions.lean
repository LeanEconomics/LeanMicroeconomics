/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaRevenueEquivalence.AllPay
import KrishnaRevenueEquivalence.UncertainBidders

/-!
# First- and second-price auctions with an uncertain number of bidders

Krishna, *Auction Theory*, §3.2.2 (pp. 33-34).

* `claim_3_i_dominant`: in a second-price auction it is still dominant to bid one's value;
  `claim_3_i_payment`: the expected payment `m^II`.
* `entryFirstBid`: the strategy in the first-price auction, and `claim_3_j_average`: it is a
  weighted average of the strategies `β⁽ⁿ⁾` for a known number of bidders.
* `claim_3_j`: it is an equilibrium against all bids, and the only strictly increasing one, if a
  participant does not know for sure that he is alone (`p₀ < 1`).
* `claim_3_j_alone`: if `p₀ = 1`, the first-price auction has no strictly increasing equilibrium.
* `claim_3_i_j_revenue`: the two auctions yield the same expected revenue.
* `independentEntry_equilibria`: an instance.

A participant without rivals pays the reserve price `0` in a second-price auction.
-/

namespace Krishna.RevenueEquivalence

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Verification of an equilibrium -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mixG_monotone (D : ValueDist) (N : ℕ) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) :
    Monotone (mixG D N p) := fun _ _ hab =>
  Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (F_pow_mono D n hab) (hp n)

theorem mixG_nonneg (D : ValueDist) (N : ℕ) {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (x : ℝ) :
    0 ≤ mixG D N p x :=
  Finset.sum_nonneg fun n _ => mul_nonneg (hp n) (pow_nonneg (D.F_nonneg x) _)

theorem mixG_tendsto (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (h1 : ∑ n ∈ Finset.range N, p n = 1) :
    Tendsto (mixG D N p) (upperEnd D.ω) (𝓝 1) := by
  rw [← h1]
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa using (D.F_tendsto_upperEnd.pow n).const_mul (p n)

/-- If it is possible to have rivals, some `p_n` with `n ≥ 1` is positive. -/
theorem exists_belief_pos {N : ℕ} {p : ℕ → ℝ} (h1 : ∑ n ∈ Finset.range N, p n = 1) (h0 : p 0 < 1) :
    ∃ n ∈ Finset.range N, n ≠ 0 ∧ 0 < p n := by
  by_contra h
  push Not at h
  have h2 : ∑ n ∈ Finset.range N, p n ≤ ∑ n ∈ Finset.range N, if n = 0 then p 0 else 0 :=
    Finset.sum_le_sum fun n hn => by
      split_ifs with hn0
      · rw [hn0]
      · exact h n hn hn0
  rw [h1, Finset.sum_ite_eq'] at h2
  split_ifs at h2 <;> linarith

theorem mixG_strictMonoOn (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) (h0 : p 0 < 1) :
    StrictMonoOn (mixG D N p) (halfSupport D.ω) := by
  obtain ⟨n, hn, hn0, hpn⟩ := exists_belief_pos h1 h0
  exact fun x hx y hy hxy => Finset.sum_lt_sum
    (fun k _ => mul_le_mul_of_nonneg_left (F_pow_mono D k hxy.le) (hp k))
    ⟨n, hn, mul_lt_mul_of_pos_left (F_pow_strictMonoOn D hn0 hx hy hxy) hpn⟩

theorem mixG_pos (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) {x : ℝ} (hx : 0 < x) : 0 < mixG D N p x := by
  have h2 : ∃ n ∈ Finset.range N, 0 < p n := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    linarith
  obtain ⟨n, hn, hpn⟩ := h2
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hp k) (pow_nonneg (D.F_nonneg x) _))
    ⟨n, hn, mul_pos hpn (pow_pos (D.F_pos hx) _)⟩

variable {P : Participation ι} {M : ∀ A : Finset ι, Format {j // j ∈ A}}

theorem beliefs_nonneg {p : ℕ → ℝ} (hp : P.HasBeliefs p) [Nonempty ι] (n : ℕ) : 0 ≤ p n := by
  rw [← hp (Classical.arbitrary ι) n]
  exact Participation.belief_nonneg _ _

theorem beliefs_sum {p : ℕ → ℝ} (hp : P.HasBeliefs p) [Nonempty ι] :
    ∑ n ∈ Finset.range (Fintype.card ι), p n = 1 := by
  rw [← Participation.sum_belief (P := P) (Classical.arbitrary ι)]
  exact Finset.sum_congr rfl fun n _ => (hp _ n).symm

/-- If nobody pays more than his bid and nobody is paid, a participant with value `0` pays nothing
in equilibrium. -/
theorem entryPayment_zero (hP : ∀ A, PaysAtMostBid (M A)) (hM : ∀ A, (M A).IsMeasurable)
    {D : ValueDist} {β : ℝ → ℝ} (hβ : AEMeasurable β D.law) (h : IsEntryEq P M D β) (i : ι) :
    entryPayment P M D β i (β 0) = 0 := by
  have h1 := h i 0 (zero_mem_half D.ω_pos) 0
  rw [entryPayoff_eq_sub hβ i (fun A hA => (hP A).integrable (hM A) hβ ⟨i, hA⟩ _),
    entryPayoff_eq_sub hβ i (fun A hA => (hP A).integrable (hM A) hβ ⟨i, hA⟩ _), mul_zero,
    mul_zero] at h1
  have h2 : entryPayment P M D β i 0 = 0 := by
    rw [entryPayment, Participation.condE_congr (ψ := fun _ _ => 0) fun A hA =>
      (hP A).interim_nonpos_bid D β ⟨i, hA⟩ le_rfl]
    simp [Participation.condE]
  have h3 : 0 ≤ entryPayment P M D β i (β 0) :=
    Participation.condE_nonneg fun A hA => (hP A).interim_nonneg D β ⟨i, hA⟩ (β 0)
  linarith

/-- **Verification of an equilibrium** with a random set of bidders, as in
`PaysAtMostBid.eq_of_payment`. -/
theorem entryEq_of_payment [Nonempty ι] (hP : ∀ A, PaysAtMostBid (M A))
    (hM : ∀ A, (M A).IsMeasurable) (hr : ∀ A, (M A).reserve = 0) {p : ℕ → ℝ}
    (hp : P.HasBeliefs p) {D : ValueDist} {β : ℝ → ℝ} (hβ : StrictMonoOn β (halfSupport D.ω))
    (h0 : 0 ≤ β 0) (hc : ContinuousOn β (openSupport D.ω))
    (hpay : ∀ i, ∀ z ∈ halfSupport D.ω,
      entryPayment P M D β i (β z) = envPay (mixG D (Fintype.card ι) p) z)
    (hhigh : ∀ i b, 0 ≤ b → (∀ y ∈ openSupport D.ω, β y < b) → ∀ z ∈ halfSupport D.ω,
      envPay (mixG D (Fintype.card ι) p) z ≤ entryPayment P M D β i b) :
    IsIncreasingEntryEq P M D β := by
  have hm := half_aemeasurable hβ.monotoneOn
  have hz := zero_mem_half D.ω_pos
  have hs : ∀ A, ∀ x ∈ halfSupport D.ω, (M A).reserve ≤ β x := fun A x hx => by
    rw [hr A]; exact h0.trans (hβ.monotoneOn hz hx hx.1)
  refine ⟨fun i x hx b => ?_, hβ, hs, fun A i x _ => (hP A).integrable (hM A) hm i _⟩
  rw [entryPayoff_eq_sub hm i (fun A hA => (hP A).integrable (hM A) hm ⟨i, hA⟩ _),
    entryPayoff_eq_sub hm i (fun A hA => (hP A).integrable (hM A) hm ⟨i, hA⟩ _)]
  refine optimal_of_envPay (P := mixG D (Fintype.card ι) p) (W := entryWin P M D β i)
    (M := entryPayment P M D β i) (r := 0) D.ω_pos
    ((mixG_monotone D _ (beliefs_nonneg hp)).monotoneOn _) (mixG_tendsto D (beliefs_sum hp)) hc
    (fun z hz => entryWin_eq hp hβ hz (fun A => hs A z hz) i) (hpay i) (fun b => ?_)
    (fun b hb => ⟨?_, ?_⟩) (fun b hb h => hhigh i b hb h) hx b
  · rw [← Participation.condE_one (P := P) i]
    exact Participation.condE_mono fun A hA => winChance_le_one' _ D β _ b
  · -- a low bid wins only if there is no rival
    have h1 : mixG D (Fintype.card ι) p 0 = P.condE i fun A _ => D.F 0 ^ (A.card - 1) := by
      rw [Participation.condE_card i fun n => D.F 0 ^ n]
      exact Finset.sum_congr rfl fun n _ => by rw [hp i n]
    rw [h1]
    refine Participation.condE_mono fun A hA => ?_
    rcases hb with hb | hb
    · rw [winChance_of_lt_reserve _ _ _ (by rwa [hr A])]
      exact pow_nonneg (D.F_nonneg 0) _
    · rcases Nat.lt_or_ge 1 A.card with h2 | h2
      · have : Nontrivial {j // j ∈ A} := by
          rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; exact h2
        have h3 := winChance_low (ι := {j // j ∈ A}) (r := (M A).reserve) ⟨i, hA⟩ hb
        exact h3.le.trans (pow_nonneg (D.F_nonneg 0) _)
      · rw [show A.card - 1 = 0 by omega, pow_zero]
        exact winChance_le_one' _ D β _ b
  · exact Participation.condE_nonneg fun A hA => (hP A).interim_nonneg D β ⟨i, hA⟩ b

omit [Fintype ι] [DecidableEq ι] in
/-- Payments are integrable ex ante if nobody pays more than his bid, the bids are between `0` and
the value, and values have a finite mean. -/
theorem entry_integrable_exAnte (hP : ∀ A, PaysAtMostBid (M A)) (hM : ∀ A, (M A).IsMeasurable)
    {D : ValueDist} (hD : Integrable (fun x => x) D.law) {β : ℝ → ℝ} (hβ : AEMeasurable β D.law)
    (hle : ∀ x ∈ openSupport D.ω, β x ≤ x) (A : Finset ι) (i : {j // j ∈ A}) :
    Integrable (fun y : {j // j ∈ A} → ℝ => (M A).payment (fun j => β (y j)) i)
      (Measure.pi fun _ => D.law) := by
  classical
  have := D.isProbabilityMeasure_law
  refine integrable_exAnte (hM A) hβ i (fun b => ((hP A).payment b i).1) hD
    (Eventually.of_forall fun x => (hP A).integrable (hM A) hβ i _) ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  have h1 : (M A).interimPayment (fun _ => D.law) (fun _ => β) i (β x) ≤
      ∫ _, x ∂(Measure.pi fun _ : {j // j ∈ A} => D.law) := by
    refine integral_mono ((hP A).integrable (hM A) hβ i _) (integrable_const _) fun y => ?_
    have h2 := ((hP A).payment (Function.update (fun j => β (y j)) i (β x)) i).2
    rw [Function.update_self] at h2
    exact h2.trans (max_le (hle x hx) hx.1.le)
  simpa using h1

/-! ### The second-price auction -/

omit [DecidableEq ι] in
/-- Without rivals the highest competing bid is `0`. -/
theorem highestRival_of_subsingleton [DecidableEq ι] [Subsingleton ι] (b : ι → ℝ) (i : ι) :
    highestRival b i = 0 := by
  have : IsEmpty {j // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
  simp [highestRival, orderStat]

theorem secondPrice_paysAtMostBid' : PaysAtMostBid (secondPrice ι 0) := by
  rcases subsingleton_or_nontrivial ι with h | h
  · refine ⟨fun b i _ => ?_, fun _ _ => ⟨le_rfl, le_max_right _ _⟩⟩
    simp only [secondPrice, highestRival_of_subsingleton, max_self]
    exact ⟨le_rfl, le_max_right _ _⟩
  · exact secondPrice_paysAtMostBid

/-- Bidding one's value is at least as good as any other bid, for every set of rivals, also the
empty one. -/
theorem secondPrice_payoff_le_self' (b : ι → ℝ) (i : ι) {v : ℝ} (hv : 0 ≤ v) (z : ℝ) :
    (secondPrice ι 0).payoff (Function.update b i z) i v ≤
      (secondPrice ι 0).payoff (Function.update b i v) i v := by
  rcases subsingleton_or_nontrivial ι with h | h
  · rw [secondPrice_payoff, secondPrice_payoff, highestRival_of_subsingleton,
      highestRival_of_subsingleton, max_self, sub_zero,
      winProb_of_forall_lt (b := Function.update b i v) (by rwa [Function.update_self])
        fun j hj => absurd (Subsingleton.elim j i) hj]
    exact mul_le_mul_of_nonneg_right (winProb_le_one _ _ _) hv
  · exact secondPrice_payoff_le_self 0 b i v z

/-- The expected payment `F(z)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < z]` in a second-price auction with `n` rivals,
also for `n = 0`. -/
theorem secondPrice_payment_card (D : ValueDist) (i : ι) {z : ℝ} (hz : z ∈ halfSupport D.ω) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ x => x) i z =
      envPay (fun y => D.F y ^ (Fintype.card ι - 1)) z := by
  rcases subsingleton_or_nontrivial ι with h | h
  · have h1 : Fintype.card ι - 1 = 0 := by have := Fintype.card_le_one_iff_subsingleton.2 h; omega
    have h2 : ∀ b, (secondPrice ι 0).payment b i = 0 := fun b => by
      rw [secondPrice_payment, highestRival_of_subsingleton, max_self, mul_zero]
    simp [Format.interimPayment, h1, h2, envPay]
  · have h1 := increasingEq_payment (secondPrice_isMeasurable 0)
      (secondPrice_isIncreasingEq (ι := ι) D) i hz
    rwa [secondPrice_paysAtMostBid.payment_zero (secondPrice_isMeasurable 0)
      (secondPrice_isIncreasingEq (ι := ι) D) i, zero_add] at h1

variable (ι) in
/-- The second-price auction with reserve price `0` for a variable set of bidders. -/
noncomputable def entrySecond (A : Finset ι) : Format {j // j ∈ A} := secondPrice {j // j ∈ A} 0

variable (ι) in
/-- The first-price auction with reserve price `0` for a variable set of bidders. -/
noncomputable def entryFirst (A : Finset ι) : Format {j // j ∈ A} := firstPrice {j // j ∈ A} 0

omit [Fintype ι] in
/-- **p. 33** (Krishna): in a second-price auction "it is still a dominant strategy" for a
participant to bid his value, although he does not know the number of his rivals. For every set `A`
of participants and all bids of the others, no bid `z` does better than the value `v ≥ 0`. If there
is at least one rival, every other bid `z ≥ 0` does strictly worse against some bids. -/
theorem claim_3_i_dominant (A : Finset ι) (i : {j // j ∈ A}) {v : ℝ} (hv : 0 ≤ v) :
    (∀ (b : {j // j ∈ A} → ℝ) (z : ℝ), (entrySecond ι A).payoff (Function.update b i z) i v ≤
        (entrySecond ι A).payoff (Function.update b i v) i v) ∧
      (2 ≤ A.card → ∀ z, 0 ≤ z → z ≠ v → ∃ b : {j // j ∈ A} → ℝ,
        (entrySecond ι A).payoff (Function.update b i z) i v <
          (entrySecond ι A).payoff (Function.update b i v) i v) := by
  refine ⟨fun b z => secondPrice_payoff_le_self' b i hv z, fun h2 z hz hne => ?_⟩
  have : Nontrivial {j // j ∈ A} := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; omega
  exact ⟨_, secondPrice_payoff_lt_self hv hz hne i⟩

/-- **p. 33** (Krishna): the expected payment of a participant with value `x` in the second-price
auction, `m^II(x) = ∑ p_n F(x)ⁿ E[Y₁⁽ⁿ⁾ | Y₁⁽ⁿ⁾ < x]`. The term `n = 0` is `0`. -/
theorem claim_3_i_payment {p : ℕ → ℝ} (hp : P.HasBeliefs p) (D : ValueDist) (i : ι) {x : ℝ}
    (hx : x ∈ halfSupport D.ω) :
    entryPayment P (entrySecond ι) D (fun x => x) i x =
        ∑ n ∈ Finset.range (Fintype.card ι), p n * (D.F x ^ n * firstPriceBid D (n + 1) x) ∧
      entryPayment P (entrySecond ι) D (fun x => x) i x =
        envPay (mixG D (Fintype.card ι) p) x := by
  have h1 : entryPayment P (entrySecond ι) D (fun x => x) i x =
      ∑ n ∈ Finset.range (Fintype.card ι), p n * envPay (fun y => D.F y ^ n) x := by
    rw [entryPayment, Participation.condE_congr
      (ψ := fun A _ => envPay (fun y => D.F y ^ (A.card - 1)) x) fun A hA => by
        rw [entrySecond, secondPrice_payment_card D _ hx, Fintype.card_coe],
      Participation.condE_card i fun n => envPay (fun y => D.F y ^ n) x]
    exact Finset.sum_congr rfl fun n _ => by rw [hp i n]
  refine ⟨h1.trans (Finset.sum_congr rfl fun n _ => by rw [envPay_eq_bid' D n hx.1]), ?_⟩
  rw [h1, envPay_mixG]

/-- Bidding one's value is an increasing equilibrium of the second-price auction with a random set
of bidders. -/
theorem claim_3_i_isEq (P : Participation ι) (D : ValueDist) :
    IsIncreasingEntryEq P (entrySecond ι) D fun x => x := by
  have := D.isProbabilityMeasure_law
  have hm : AEMeasurable (fun x : ℝ => x) D.law := aemeasurable_id'
  have hint : ∀ (A : Finset ι) (i : {j // j ∈ A}) b, Integrable (fun y : {j // j ∈ A} → ℝ =>
      (entrySecond ι A).payoff (Function.update (fun j => y j) i b) i 0)
      (Measure.pi fun _ => D.law) ∧ Integrable (fun y : {j // j ∈ A} → ℝ =>
      (entrySecond ι A).payment (Function.update (fun j => y j) i b) i)
      (Measure.pi fun _ => D.law) := fun A i b => by
    have h1 := secondPrice_paysAtMostBid'.integrable (secondPrice_isMeasurable 0) hm i b
    refine ⟨?_, h1⟩
    simp only [Format.payoff_eq, mul_zero, zero_sub]
    exact h1.neg
  refine ⟨fun i x hx b => Participation.condE_mono fun A hA => ?_, fun _ _ _ _ h => h,
    fun A x hx => hx.1, fun A i x _ => (hint A i x).2⟩
  have hpay : ∀ b, Integrable (fun y : {j // j ∈ A} → ℝ => (entrySecond ι A).payoff
      (Function.update (fun j => y j) ⟨i, hA⟩ b) ⟨i, hA⟩ x) (Measure.pi fun _ => D.law) := by
    intro b
    have hu := aemeasurable_bids (ι := {j // j ∈ A}) (μ := fun _ => D.law)
      (β := fun _ x => x) (fun _ => hm) ⟨i, hA⟩ b
    have hw := (measurable_winProb (entrySecond ι A).reserve ⟨i, hA⟩).comp_aemeasurable hu
    have h2 : Integrable (fun y : {j // j ∈ A} → ℝ => winProb (entrySecond ι A).reserve
        (Function.update (fun j => y j) ⟨i, hA⟩ b) ⟨i, hA⟩) (Measure.pi fun _ => D.law) :=
      Integrable.of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (winProb_nonneg _ _ _)]
        exact winProb_le_one _ _ _)
    simp only [Format.payoff_eq]
    exact (h2.mul_const x).sub (hint A ⟨i, hA⟩ b).2
  exact integral_mono (hpay b) (hpay x) fun y => secondPrice_payoff_le_self' _ _ hx.1 b

/-! ### The first-price auction -/

/-- **p. 34** (Krishna), the strategy in a first-price auction with an uncertain number of bidders:
`β(x) = x - ∫₀ˣ G(y) dy / G(x)` with `G = ∑ p_n Fⁿ`. For the formula of the book see
`claim_3_j_average`. -/
noncomputable def entryFirstBid (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  envPay (mixG D N p) x / mixG D N p x

/-- **p. 34** (Krishna): "the equilibrium bid is a weighted average of the equilibrium bids in
auctions when the number of bidders is known to all": `β(x) = ∑ (p_n F(x)ⁿ / G(x)) β⁽ⁿ⁾(x)`. The
weights are nonnegative and add to one. `β⁽ⁿ⁾` is the strategy for `n + 1` bidders. -/
theorem claim_3_j_average (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) {x : ℝ} (hx : 0 < x) :
    entryFirstBid D N p x = ∑ n ∈ Finset.range N,
        p n * D.F x ^ n / mixG D N p x * firstPriceBid D (n + 1) x ∧
      (∀ n, 0 ≤ p n * D.F x ^ n / mixG D N p x) ∧
      ∑ n ∈ Finset.range N, p n * D.F x ^ n / mixG D N p x = 1 := by
  refine ⟨?_, fun n => div_nonneg (mul_nonneg (hp n) (pow_nonneg (D.F_nonneg x) _))
    (mixG_nonneg D N hp x), ?_⟩
  · rw [entryFirstBid, envPay_mixG, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [envPay_eq_bid' D n hx.le]
    ring
  · rw [← Finset.sum_div]
    exact div_self (mixG_pos D hp h1 hx).ne'

theorem entryFirstBid_zero (D : ValueDist) (N : ℕ) (p : ℕ → ℝ) : entryFirstBid D N p 0 = 0 := by
  rw [entryFirstBid, envPay_zero, zero_div]

theorem mixG_mul_entryFirstBid (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) {x : ℝ} (hx : 0 ≤ x) :
    mixG D N p x * entryFirstBid D N p x = envPay (mixG D N p) x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, entryFirstBid_zero, envPay_zero, mul_zero]
  · exact mul_div_cancel₀ _ (mixG_pos D hp h1 h).ne'

/-- The bid is between `0` and the value. -/
theorem entryFirstBid_mem (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {x : ℝ}
    (hx : 0 ≤ x) : entryFirstBid D N p x ∈ Set.Icc 0 x := by
  have hG := mixG_nonneg D N hp
  refine ⟨div_nonneg (envPay_nonneg ((mixG_monotone D N hp).monotoneOn Set.univ)
    (Set.subset_univ _) hx) (hG x), div_le_of_le_mul₀ (hG x) hx ?_⟩
  have : 0 ≤ ∫ t in (0 : ℝ)..x, mixG D N p t :=
    intervalIntegral.integral_nonneg hx fun t _ => hG t
  unfold envPay
  linarith

/-- The strategy is strictly increasing if `p₀ < 1`. The weights depend on `x`, so this does not
follow from the monotonicity of the `β⁽ⁿ⁾` alone. -/
theorem entryFirstBid_strictMonoOn (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) (h0 : p 0 < 1) :
    StrictMonoOn (entryFirstBid D N p) (halfSupport D.ω) := by
  have hG := mixG_strictMonoOn D hp h1 h0
  have hc := mixG_continuous D N p
  intro x hx y hy hxy
  have hy0 := hx.1.trans_lt hxy
  have hsub : Set.Icc 0 y ⊆ halfSupport D.ω := fun t ht => half_of_le hy ht.1 ht.2
  have hGy := mixG_pos D hp h1 hy0
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, entryFirstBid_zero]
    refine div_pos ?_ hGy
    rw [← envPay_zero (mixG D N p)]
    exact envPay_strictMono hG hsub le_rfl hy0
  · have h2 := (envPay_increment hG.monotoneOn hsub hx.1 hxy.le).1
    have h3 : entryFirstBid D N p x < x := by
      have hGx := mixG_pos D hp h1 h
      rw [entryFirstBid, div_lt_iff₀ hGx, envPay]
      have : 0 < ∫ t in (0 : ℝ)..x, mixG D N p t :=
        intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
          (fun t ht => mixG_pos D hp h1 ht.1) h
      linarith
    have h4 := mul_pos (sub_pos.2 h3) (sub_pos.2 (hG hx hy hxy))
    have h5 := mixG_mul_entryFirstBid D hp h1 hx.1
    have h6 : entryFirstBid D N p y = envPay (mixG D N p) y / mixG D N p y := rfl
    rw [h6, lt_div_iff₀ hGy]
    linarith

theorem entryFirstBid_continuousOn (D : ValueDist) {N : ℕ} {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (h1 : ∑ n ∈ Finset.range N, p n = 1) :
    ContinuousOn (entryFirstBid D N p) (openSupport D.ω) := by
  have hc := mixG_continuous D N p
  have hc' : Continuous (envPay (mixG D N p)) := (continuous_id.mul hc).sub
    (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0)
  exact hc'.continuousOn.div hc.continuousOn fun x hx => (mixG_pos D hp h1 hx.1).ne'

/-- **p. 33** (Krishna): `m^I = G β`: the expected payment in the first-price auction is the bid
times the probability of winning. -/
theorem entryFirst_payment (D : ValueDist) (β : ℝ → ℝ) (i : ι) (b : ℝ) :
    entryPayment P (entryFirst ι) D β i b = entryWin P (entryFirst ι) D β i b * b := by
  rw [entryWin, ← Participation.condE_mul_const]
  refine Participation.condE_congr fun A hA => ?_
  simp only [Format.interimPayment, entryFirst, firstPrice_payment, Function.update_self]
  exact integral_mul_const _ _

omit [Fintype ι] [DecidableEq ι] in
theorem entryFirst_isMeasurable (A : Finset ι) : (entryFirst ι A).IsMeasurable :=
  firstPrice_isMeasurable 0

omit [Fintype ι] [DecidableEq ι] in
theorem entryFirst_paysAtMostBid (A : Finset ι) : PaysAtMostBid (entryFirst ι A) :=
  firstPrice_paysAtMostBid

/-- **p. 34** (Krishna), the equilibrium: if a participant does not know for sure that he is alone,
`β(x) = ∑ (p_n F(x)ⁿ / G(x)) β⁽ⁿ⁾(x)` is a strictly increasing symmetric equilibrium of the
first-price auction with an uncertain number of bidders. For every `x ∈ [0, ω)` the bid `β(x)` is
optimal against all bids. -/
theorem claim_3_j_isEq [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 < 1)
    (D : ValueDist) :
    IsIncreasingEntryEq P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) := by
  have := D.isProbabilityMeasure_law
  have hnn := beliefs_nonneg hp
  have h1 := beliefs_sum hp
  have hβ := entryFirstBid_strictMonoOn D hnn h1 h0
  have hz0 := (entryFirstBid_zero D (Fintype.card ι) p).ge
  have hz := zero_mem_half D.ω_pos
  refine entryEq_of_payment entryFirst_paysAtMostBid entryFirst_isMeasurable (fun _ => rfl) hp hβ
    hz0 (entryFirstBid_continuousOn D hnn h1) (fun i z hz' => ?_) fun i b hb habove z hz' => ?_
  · rw [entryFirst_payment, entryWin_eq hp hβ hz' (fun _ => hz0.trans
      (hβ.monotoneOn hz hz' hz'.1)), mixG_mul_entryFirstBid D hnn h1 hz'.1]
  · -- a bid above all others wins for sure
    have hW : entryWin P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) i b = 1 := by
      rw [← Participation.condE_one (P := P) i]
      refine Participation.condE_congr fun A hA => ?_
      have h2 : D.law.real {y | entryFirstBid D (Fintype.card ι) p y < b} = 1 := by
        rw [← probReal_univ (μ := D.law)]
        refine measureReal_congr ?_
        filter_upwards [D.ae_mem_openSupport] with y hy
        exact propext ⟨fun _ => trivial, fun _ => habove y hy⟩
      have h3 := half_winChance' (ι := {j // j ∈ A}) (r := 0) hβ ⟨i, hA⟩ hb
      rw [h2, one_pow] at h3
      exact h3
    rw [entryFirst_payment, hW, one_mul, ← mixG_mul_entryFirstBid D hnn h1 hz'.1]
    have h3 : entryFirstBid D (Fintype.card ι) p z ≤ b := by
      rcases hz'.1.eq_or_lt with h | h
      · rw [← h, entryFirstBid_zero]; exact hb
      · exact (habove z (open_of_half hz' h)).le
    have h4 : mixG D (Fintype.card ι) p z ≤ 1 := by
      rw [← h1]
      exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (hnn n)
        (pow_le_one₀ (D.F_nonneg z) (D.F_le_one z))
    exact (mul_le_of_le_one_left (entryFirstBid_mem D hnn hz'.1).1 h4).trans h3

/-- **p. 34** (Krishna), the derivation from revenue equivalence: `m^I = m^II` determines `β`. -/
theorem claim_3_j_necessary [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) {D : ValueDist}
    {β : ℝ → ℝ} (h : IsIncreasingEntryEq P (entryFirst ι) D β) :
    Set.EqOn β (entryFirstBid D (Fintype.card ι) p) (halfSupport D.ω) := by
  have i : ι := Classical.arbitrary ι
  have hnn := beliefs_nonneg hp
  have h1 := beliefs_sum hp
  have hz := zero_mem_half D.ω_pos
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have h0 := entryPayment_zero entryFirst_paysAtMostBid entryFirst_isMeasurable hm h.isEq i
  have key : ∀ x ∈ openSupport D.ω, β x = entryFirstBid D (Fintype.card ι) p x := by
    intro x hx
    have hx' := openSupport_subset_half _ hx
    have h2 := (claim_3_h hp h i h0 hx').1
    rw [entryFirst_payment, entryWin_eq hp h.strictMono hx' fun A => h.sold A x hx'] at h2
    rw [entryFirstBid, eq_div_iff (mixG_pos D hnn h1 hx.1).ne', mul_comm, h2]
  intro x hx
  rcases hx.1.eq_or_lt with hx0 | hx0
  · rw [← hx0, entryFirstBid_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (h.sold ∅ 0 hz)
    obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
    have hpos : 0 < min ε c := lt_min hε hc.1
    have hm' : min ε c ∈ openSupport D.ω :=
      ⟨hpos, (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans_lt hc.2⟩
    have h3 := h.strictMono hz (openSupport_subset_half _ hm') hpos
    rw [key _ hm'] at h3
    linarith [(entryFirstBid_mem D (N := Fintype.card ι) hnn hpos.le).2, min_le_left ε c]
  · exact key x (open_of_half hx hx0)

/-- **p. 34** (Krishna): if `p₀ < 1`, the first-price auction with an uncertain number of bidders
has exactly one strictly increasing symmetric equilibrium with nonnegative bids, on `[0, ω)`: the
weighted average of the `β⁽ⁿ⁾`. -/
theorem claim_3_j [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 < 1) (D : ValueDist)
    (β : ℝ → ℝ) : IsIncreasingEntryEq P (entryFirst ι) D β ↔
      Set.EqOn β (entryFirstBid D (Fintype.card ι) p) (halfSupport D.ω) := by
  refine ⟨claim_3_j_necessary hp, fun heq => ?_⟩
  have hh := claim_3_j_isEq hp h0 D
  have := D.isProbabilityMeasure_law
  have hs : StrictMonoOn β (halfSupport D.ω) := hh.strictMono.congr heq.symm
  have hae : ∀ᵐ t ∂D.law, β t = entryFirstBid D (Fintype.card ι) p t :=
    D.ae_mem_openSupport.mono fun x hx => heq (openSupport_subset_half _ hx)
  have hpay : ∀ (i : ι) x b, entryPayoff P (entryFirst ι) D β i x b =
      entryPayoff P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) i x b := by
    intro i x b
    refine Participation.condE_congr fun A hA => integral_congr_ae ?_
    have hall : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∈ A} => D.law), ∀ j,
        β (y j) = entryFirstBid D (Fintype.card ι) p (y j) :=
      ae_all_iff.2 fun j => ae_pi_of_ae (μ := fun _ => D.law) hae
    exact hall.mono fun y hy => by simp only [hy]
  refine ⟨fun i x hx b => ?_, hs, fun A x hx => (hh.sold A x hx).trans_eq (heq hx).symm,
    fun A i x _ => (entryFirst_paysAtMostBid A).integrable (entryFirst_isMeasurable A)
      (half_aemeasurable hs.monotoneOn) i _⟩
  rw [hpay, hpay, heq hx]
  exact hh.isEq i x hx b

/-- If a participant is alone for sure (`p₀ = 1`), the formula gives the bid `0`, and the
first-price auction has no strictly increasing symmetric equilibrium. So `p₀ < 1` is needed. -/
theorem claim_3_j_alone [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 = 1)
    (D : ValueDist) : (∀ x ∈ halfSupport D.ω, entryFirstBid D (Fintype.card ι) p x = 0) ∧
      ¬ ∃ β, IsIncreasingEntryEq P (entryFirst ι) D β := by
  have hnn := beliefs_nonneg hp
  have h1 := beliefs_sum hp
  have hN : 0 ∈ Finset.range (Fintype.card ι) := Finset.mem_range.2 Fintype.card_pos
  have h2 : ∀ n ∈ Finset.range (Fintype.card ι), n ≠ 0 → p n = 0 := by
    rw [← Finset.add_sum_erase _ _ hN, h0, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun n _ => hnn n] at h1
    exact fun n hn hn0 => h1 n (Finset.mem_erase.2 ⟨hn0, hn⟩)
  have h3 : ∀ x, entryFirstBid D (Fintype.card ι) p x = 0 := fun x => by
    rw [entryFirstBid, envPay_mixG, Finset.sum_eq_single_of_mem 0 hN fun n hn hn0 => by
      rw [h2 n hn hn0, zero_mul]]
    simp [envPay]
  refine ⟨fun x _ => h3 x, fun ⟨β, h⟩ => ?_⟩
  obtain ⟨c, hc⟩ := openSupport_nonempty D.ω_pos
  have hz := zero_mem_half D.ω_pos
  have hc' := openSupport_subset_half _ hc
  have h4 := h.strictMono hz hc' hc.1
  rw [claim_3_j_necessary hp h hz, claim_3_j_necessary hp h hc', h3, h3] at h4
  exact lt_irrefl _ h4

/-! ### Revenue, and an instance -/

/-- **pp. 33-34** (Krishna): with an uncertain number of bidders, the first-price and the
second-price auction yield the same expected revenue. -/
theorem claim_3_i_j_revenue [Nonempty ι] {p : ℕ → ℝ} (hp : P.HasBeliefs p) (h0 : p 0 < 1)
    {D : ValueDist} (hD : Integrable (fun x => x) D.law) :
    entryRevenue P (entryFirst ι) D (entryFirstBid D (Fintype.card ι) p) =
      entryRevenue P (entrySecond ι) D fun x => x := by
  have h := claim_3_j_isEq hp h0 D
  have h' := claim_3_i_isEq P D
  have hP' : ∀ A : Finset ι, PaysAtMostBid (entrySecond ι A) := fun A => secondPrice_paysAtMostBid'
  have hM' : ∀ A : Finset ι, (entrySecond ι A).IsMeasurable := fun A => secondPrice_isMeasurable 0
  have hm := half_aemeasurable h.strictMono.monotoneOn
  have hm' := half_aemeasurable h'.strictMono.monotoneOn
  have z := entryPayment_zero entryFirst_paysAtMostBid entryFirst_isMeasurable hm h.isEq
  have z' := entryPayment_zero hP' hM' hm' h'.isEq
  have e := entry_integrable_exAnte (M := entryFirst ι) entryFirst_paysAtMostBid
    entryFirst_isMeasurable hD hm
    fun x hx => (entryFirstBid_mem D (beliefs_nonneg hp) hx.1.le).2
  have e' := entry_integrable_exAnte hP' hM' hD hm' fun x _ => le_rfl
  exact claim_3_h_revenue hp entryFirst_isMeasurable hM' h h' z z' e e'

/-- An instance: at least two potential bidders who take part independently with probability
`q ∈ (0, 1]`. -/
theorem independentEntry_equilibria [Nontrivial ι] {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1)
    (D : ValueDist) : IsIncreasingEntryEq (independentEntry ι h0 h1) (entryFirst ι) D
        (entryFirstBid D (Fintype.card ι) (binomialBelief (Fintype.card ι) q)) ∧
      IsIncreasingEntryEq (independentEntry ι h0 h1) (entrySecond ι) D fun x => x := by
  have h2 := Fintype.one_lt_card (α := ι)
  have h3 : binomialBelief (Fintype.card ι) q 0 < 1 := by
    rw [binomialBelief, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero]
    exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  exact ⟨claim_3_j_isEq (independentEntry_beliefs h0 h1) h3 D, claim_3_i_isEq _ D⟩

end Krishna.RevenueEquivalence
