/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.ExpectedPayments

/-!
# The revenue equivalence principle for sequential auctions

Krishna, *Auction Theory*, p. 221: since the sequential first- and second-price formats allocate the
`K` objects in the same way, the expected payments are the same. Here this is proved from the
incentive constraints alone, for all price rules.

* `won`, `paid`: the number of objects that a bidder has won, and his total payment.
* `AllocatesEfficiently R D K σ`: if all bidders follow `σ`, a bidder with value `x` wins one object
  if fewer than `K` rivals have higher values and none otherwise.
* `claim_15_payment_equivalence`: in any two sequential formats, efficient symmetric equilibria in
  which a bidder with value `0` has the same expected payment have the same expected payments.
* `claim_15_efficient_payment`: if that payment is `0`, the expected payment is `E[Y_K; Y_K < x]`.
* `first_allocatesEfficiently`, `second_allocatesEfficiently`, `increasing_allocatesEfficiently`:
  the hypotheses hold in the equilibria of both formats, and in all equilibria that increase in the
  value.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist} {R : PriceRule ι}

omit [Fintype ι] in
/-- The number of objects that bidder `i` has won. -/
def won (i : ι) (r : List (ι × ℝ)) : ℝ := (r.map fun q => if q.1 = i then 1 else 0).sum

omit [Fintype ι] in
/-- The sum of the prices that bidder `i` has paid. -/
def paid (i : ι) (r : List (ι × ℝ)) : ℝ := (r.map fun q => if q.1 = i then q.2 else 0).sum

omit [Fintype ι] in
theorem profit_eq (i : ι) (x : ℝ) (r : List (ι × ℝ)) :
    profit i x r = x * won i r + -1 * paid i r := by
  unfold profit won paid
  induction r with
  | nil => simp
  | cons q r ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

theorem expect_linear (s : ι → List ℝ → ℝ) (Φ Ψ : List (ι × ℝ) → ℝ) (a b : ℝ) (m : ℕ) :
    ∀ r, expect R s (fun r => a * Φ r + b * Ψ r) m r =
      a * expect R s Φ m r + b * expect R s Ψ m r := by
  induction m with
  | zero => exact fun r => rfl
  | succ m ih =>
    intro r
    simp only [expect_succ, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- The expected total payment of bidder `i` with value `x`, if all bidders follow `σ`. -/
noncomputable def payment (R : PriceRule ι) (D : ValueDist) (K : ℕ) (σ : Strategy) (i : ι)
    (x : ℝ) : ℝ :=
  ∫ y, expect R (plansAt σ i (σ x) y) (paid i) K [] ∂(Measure.pi fun _ : ι => D.law)

/-- If all bidders follow `σ`, a bidder with value `x` in `[0, ω]` wins one object if the `K`-th
highest value of the rivals is below `x`, and no object otherwise, almost surely. -/
def AllocatesEfficiently (R : PriceRule ι) (D : ValueDist) (K : ℕ) (σ : Strategy) : Prop :=
  ∀ i : ι, ∀ x ∈ closedSupport D.ω, ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law),
    expect R (plansAt σ i (σ x) y) (won i) K [] =
      {v | kth (Finset.univ.erase i) K v < x}.indicator (fun _ => 1) y

/-- The probability that fewer than `K` rivals have values above `x`. -/
noncomputable def efficientProb (D : ValueDist) (i : ι) (K : ℕ) (x : ℝ) : ℝ :=
  (Measure.pi fun _ : ι => D.law).real {v | kth (Finset.univ.erase i) K v < x}

theorem efficientProb_mono (D : ValueDist) (i : ι) (K : ℕ) : Monotone (efficientProb D i K) :=
  fun _ _ h => by
    have := D.isProbabilityMeasure_law
    exact measureReal_mono fun v hv => lt_of_lt_of_le hv h

/-- The payoff of a bidder with value `x` who acts as if his value were `z`. -/
theorem interimPayoff_efficient {K : ℕ} {σ : Strategy} (hσ : AllocatesEfficiently R D K σ) (i : ι)
    {z : ℝ} (hz : z ∈ closedSupport D.ω)
    (hp : Integrable (fun y => expect R (plansAt σ i (σ z) y) (paid i) K [])
      (Measure.pi fun _ : ι => D.law)) (x : ℝ) :
    interimPayoff R D K σ i x (σ z) = x * efficientProb D i K z - payment R D K σ i z := by
  have := D.isProbabilityMeasure_law
  have hm : MeasurableSet {v : ι → ℝ | kth (Finset.univ.erase i) K v < z} :=
    measurableSet_lt (measurable_kth _ _) measurable_const
  have hw : Integrable (fun y => expect R (plansAt σ i (σ z) y) (won i) K [])
      (Measure.pi fun _ : ι => D.law) :=
    ((integrable_const (1 : ℝ)).indicator hm).congr
      (Filter.EventuallyEq.symm (hσ i z hz))
  have he : ∀ y, expect R (plansAt σ i (σ z) y) (profit i x) K [] =
      x * expect R (plansAt σ i (σ z) y) (won i) K [] +
        -1 * expect R (plansAt σ i (σ z) y) (paid i) K [] := fun y => by
    rw [← expect_linear]; congr 1; funext r; exact profit_eq i x r
  rw [interimPayoff, continuationPayoff]
  simp only [he]
  rw [integral_add (hw.const_mul x) (hp.const_mul (-1)), integral_const_mul, integral_const_mul,
    integral_congr_ae (hσ i z hz), integral_indicator hm, setIntegral_const, payment, efficientProb]
  simp only [smul_eq_mul, mul_one]
  ring

/-- **The revenue equivalence principle** (Krishna, p. 221): efficient symmetric equilibria of any
two sequential formats have the same expected payments, if the expected payments of a bidder with
value `0` are the same. -/
theorem claim_15_payment_equivalence {R₁ R₂ : PriceRule ι} {K : ℕ} {σ₁ σ₂ : Strategy}
    (h₁ : IsSymmetricEq R₁ D K σ₁) (h₂ : IsSymmetricEq R₂ D K σ₂)
    (e₁ : AllocatesEfficiently R₁ D K σ₁) (e₂ : AllocatesEfficiently R₂ D K σ₂) (i : ι)
    (p₁ : ∀ x ∈ closedSupport D.ω, Integrable
      (fun y => expect R₁ (plansAt σ₁ i (σ₁ x) y) (paid i) K []) (Measure.pi fun _ : ι => D.law))
    (p₂ : ∀ x ∈ closedSupport D.ω, Integrable
      (fun y => expect R₂ (plansAt σ₂ i (σ₂ x) y) (paid i) K []) (Measure.pi fun _ : ι => D.law))
    (h0 : payment R₁ D K σ₁ i 0 = payment R₂ D K σ₂ i 0) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    payment R₁ D K σ₁ i x = payment R₂ D K σ₂ i x := by
  set q := efficientProb D i K with hq
  set m₁ := payment R₁ D K σ₁ i
  set m₂ := payment R₂ D K σ₂ i
  have c₁ : ∀ y ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω, y * q z - m₁ z ≤ y * q y - m₁ y :=
    fun y hy z hz => by
      have h := h₁ i y hy (σ₁ z)
      rwa [interimPayoff_efficient e₁ i hz (p₁ z hz),
        interimPayoff_efficient e₁ i hy (p₁ y hy)] at h
  have c₂ : ∀ y ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω, y * q z - m₂ z ≤ y * q y - m₂ y :=
    fun y hy z hz => by
      have h := h₂ i y hy (σ₂ z)
      rwa [interimPayoff_efficient e₂ i hz (p₂ z hz),
        interimPayoff_efficient e₂ i hy (p₂ y hy)] at h
  have hstep : ∀ y ∈ closedSupport D.ω, ∀ z ∈ closedSupport D.ω,
      |(m₁ z - m₂ z) - (m₁ y - m₂ y)| ≤ (z - y) * (q z - q y) := fun y hy z hz => by
    have a1 := c₁ y hy z hz
    have a2 := c₁ z hz y hy
    have a3 := c₂ y hy z hz
    have a4 := c₂ z hz y hy
    rw [abs_le]
    constructor <;> nlinarith
  have hbound : ∀ n : ℕ, |m₁ x - m₂ x| ≤ x / (n + 1) * (q x - q 0) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    set t : ℕ → ℝ := fun k => k * (x / (n + 1)) with ht
    have htn : t (n + 1) = x := by simp only [ht]; push_cast; field_simp
    have ht0 : t 0 = 0 := by simp [ht]
    have hts : ∀ k ≤ n + 1, t k ∈ closedSupport D.ω := fun k hk => by
      have h1 : 0 ≤ t k := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hx.1 hn.le)
      have h2 : t k ≤ x := by
        rw [← htn]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (div_nonneg hx.1 hn.le)
      exact ⟨h1, (EReal.coe_le_coe_iff.2 h2).trans hx.2⟩
    have hsum : m₁ x - m₂ x = ∑ k ∈ Finset.range (n + 1),
        ((m₁ (t (k + 1)) - m₂ (t (k + 1))) - (m₁ (t k) - m₂ (t k))) := by
      rw [Finset.sum_range_sub fun k => m₁ (t k) - m₂ (t k), htn, ht0, h0]; ring
    have hq' : q x - q 0 = ∑ k ∈ Finset.range (n + 1), (q (t (k + 1)) - q (t k)) := by
      rw [Finset.sum_range_sub fun k => q (t k), htn, ht0]
    rw [hsum, hq', Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    refine (hstep _ (hts k (by omega)) _ (hts (k + 1) (by omega))).trans_eq ?_
    have : t (k + 1) - t k = x / (n + 1) := by simp only [ht]; push_cast; ring
    rw [this]
  have hlim : Filter.Tendsto (fun n : ℕ => x / ((n : ℝ) + 1) * (q x - q 0)) Filter.atTop
      (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x * (q x - q 0))
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    ring
  have := le_antisymm (ge_of_tendsto' hlim hbound) (abs_nonneg _)
  linarith [abs_eq_zero.1 this]

/-! ### The hypotheses hold in the equilibria -/

omit [Fintype ι] in
theorem won_saleRecord (i : ι) (w : ℕ → ι) (p : ℕ → ℝ) (K : ℕ) :
    won i (saleRecord w p K) = ∑ k ∈ Finset.range K, if w k = i then 1 else 0 := by
  induction K with
  | zero => simp [won]
  | succ K ih =>
    rw [saleRecord_succ, Finset.sum_range_succ, ← ih]
    simp [won]

omit [Fintype ι] in
theorem paid_saleRecord (i : ι) (w : ℕ → ι) (p : ℕ → ℝ) (K : ℕ) :
    paid i (saleRecord w p K) = ∑ k ∈ Finset.range K, paidIn i k (saleRecord w p K) := by
  have h : paid i (saleRecord w p K) = ∑ k ∈ Finset.range K, if w k = i then p k else 0 := by
    induction K with
    | zero => simp [paid]
    | succ K ih =>
      rw [saleRecord_succ, Finset.sum_range_succ, ← ih]
      simp [paid]
  rw [h]
  exact Finset.sum_congr rfl fun k hk =>
    (paidIn_saleRecord i w p (Finset.mem_range.1 hk)).symm

/-- If the objects are sold in the order of values, bidder `i` wins one object iff fewer than `K`
rivals have higher values. -/
theorem won_ranking {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι} (hw : IsRanking v w)
    (p : ℕ → ℝ) {K : ℕ} (h1 : 1 ≤ K) (hK : K < Fintype.card ι) (i : ι) :
    won i (saleRecord w p K) =
      {u : ι → ℝ | kth (Finset.univ.erase i) K u < v i}.indicator (fun _ => 1) v := by
  obtain ⟨l, hl, hli⟩ := hw.exists_rank i
  have hc := card_rivals i
  have hcard := (hw.eq_iff hv hl i).1 hli
  have hiff : v ∈ {u : ι → ℝ | kth (Finset.univ.erase i) K u < v i} ↔ l < K := by
    obtain ⟨j, hj, hjv⟩ := exists_kth_eq h1 (show K ≤ (Finset.univ.erase i).card by omega) v
    have hne : kth (Finset.univ.erase i) K v ≠ v i := fun h =>
      (Finset.mem_erase.1 hj).1 (hv (hjv ▸ h))
    simp only [Set.mem_ofPred_eq]
    rw [lt_iff_le_and_ne, and_iff_left hne, kth_le_iff h1 (by omega), filter_rivals, hcard]
  rw [won_saleRecord]
  have hs : ∀ k ∈ Finset.range K, (if w k = i then (1 : ℝ) else 0) = if l = k then 1 else 0 := by
    intro k hk
    have : w k = i ↔ l = k := by
      constructor
      · intro h
        exact (hw.injOn ((Finset.mem_range.1 hk).trans hK) hl (h.trans hli.symm)).symm
      · rintro rfl; exact hli
    simp only [this]
  rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq]
  by_cases h : l < K
  · rw [Set.indicator_of_mem (hiff.2 h)]; simp [h]
  · rw [Set.indicator_of_notMem fun h' => h (hiff.1 h')]; simp [h]

/-- **p. 221** (Krishna): if the bids after every history increase with the value, the objects are
allocated efficiently, in every sequential format. -/
theorem increasing_allocatesEfficiently {σ : Strategy}
    (hσ : ∀ h, StrictMonoOn (fun x => σ x h) (closedSupport D.ω)) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) : AllocatesEfficiently R D K σ := fun i x hx => by
  have : Nonempty ι := ⟨i⟩
  filter_upwards [ae_update D i hx] with y ⟨hv, hvω⟩
  obtain ⟨w, hw⟩ := exists_isRanking (Function.update y i x)
  obtain ⟨p, hp⟩ := sold_in_order (R := R) hσ hv hvω hw hK.le
  rw [plansAt_eq_update, hp, won_ranking hv hw p h1 hK i]
  simp only [Set.indicator, Set.mem_ofPred_eq, kth_update_self, Function.update_self]

theorem first_allocatesEfficiently {K : ℕ} (h1 : 1 ≤ K) (hK : K < Fintype.card ι) :
    AllocatesEfficiently (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) := fun i x hx => by
  have : Nonempty ι := ⟨i⟩
  filter_upwards [ae_update D i hx] with y ⟨hv, hvω⟩
  obtain ⟨w, hw⟩ := exists_isRanking (Function.update y i x)
  rw [plansAt_eq_update, first_path hK hv hvω hw, won_ranking hv hw _ h1 hK i]
  simp only [Set.indicator, Set.mem_ofPred_eq, kth_update_self, Function.update_self]

theorem second_allocatesEfficiently {K : ℕ} (h1 : 1 ≤ K) (hK : K < Fintype.card ι) :
    AllocatesEfficiently (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) :=
  increasing_allocatesEfficiently (fun h => (isBidFunction_secondBid D hK h.length).strict) h1 hK

/-- The payments in the first-price format are the sums of the payments in the auctions. -/
theorem first_payment {K : ℕ} (hK : K < Fintype.card ι) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    Integrable (fun y => expect (firstRule ι) (plansAt (firstStrategy D (Fintype.card ι) K) i
      (firstStrategy D (Fintype.card ι) K x) y) (paid i) K []) (Measure.pi fun _ : ι => D.law) ∧
    payment (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) i x =
      paymentTotal (firstRule ι) D (firstStrategy D (Fintype.card ι) K) K i x := by
  have := D.isProbabilityMeasure_law
  have : Nonempty ι := ⟨i⟩
  have hsum : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i (firstStrategy D (Fintype.card ι) K x) y)
      (paid i) K [] = ∑ k ∈ Finset.range K, expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i (firstStrategy D (Fintype.card ι) K x) y)
      (paidIn i k) K [] := by
    filter_upwards [ae_update D i hx] with y ⟨hv, hvω⟩
    obtain ⟨w, hw⟩ := exists_isRanking (Function.update y i x)
    rw [plansAt_eq_update, first_path hK hv hvω hw, paid_saleRecord]
    exact Finset.sum_congr rfl fun k _ => (first_path hK hv hvω hw _).symm
  have hint : ∀ k ∈ Finset.range K, Integrable (fun y => expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i (firstStrategy D (Fintype.card ι) K x) y)
      (paidIn i k) K []) (Measure.pi fun _ : ι => D.law) := fun k hk =>
    ((integrable_const (firstBid D (Fintype.card ι) K k x)).indicator
      (measurableSet_winsAt (Finset.univ.erase i) k x)).congr
      (Filter.EventuallyEq.symm (first_paidIn_ae hK (Finset.mem_range.1 hk) i hx))
  refine ⟨(integrable_finsetSum _ hint).congr (Filter.EventuallyEq.symm hsum), ?_⟩
  rw [payment, integral_congr_ae hsum, integral_finsetSum _ hint]
  rfl

/-- **p. 221** (Krishna): in every sequential format, an efficient symmetric equilibrium in which a
bidder with value `0` pays nothing has the expected payments `E[Y_K; Y_K < x]`. -/
theorem claim_15_efficient_payment (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) {σ : Strategy} (hσ : IsSymmetricEq R D K σ)
    (he : AllocatesEfficiently R D K σ) (i : ι)
    (hp : ∀ x ∈ closedSupport D.ω, Integrable
      (fun y => expect R (plansAt σ i (σ x) y) (paid i) K []) (Measure.pi fun _ : ι => D.law))
    (h0 : payment R D K σ i 0 = 0) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    payment R D K σ i x = ∫ v in {v | kth (Finset.univ.erase i) K v < x},
      kth (Finset.univ.erase i) K v ∂(Measure.pi fun _ : ι => D.law) := by
  have h00 : (0 : ℝ) ∈ closedSupport D.ω := ⟨le_rfl, by simpa using D.ω_pos.le⟩
  have hz : payment (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) i 0 = 0 := by
    rw [(first_payment hK i h00).2]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [first_paymentIn hK (Finset.mem_range.1 hk) i h00, (isBidFunction_firstBid D hK k).zero,
      mul_zero]
  rw [claim_15_payment_equivalence hσ (firstStrategy_isSymmetricEq hD h1 hK) he
    (first_allocatesEfficiently h1 hK) i hp (fun x hx => (first_payment hK i hx).1)
    (h0.trans hz.symm) hx, (first_payment hK i hx).2]
  exact (claim_15_total_payments hD h1 hK i hx).1

end Krishna.SequentialSales
