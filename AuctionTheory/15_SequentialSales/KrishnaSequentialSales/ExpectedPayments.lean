/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.BidFormulas

/-!
# Expected payments, auction by auction

Krishna, *Auction Theory*, §15.2.1 and pp. 222-223.

* `paymentIn R D σ K i k x`: the expected payment of bidder `i` with value `x` in auction `k + 1`,
  if all bidders follow `σ`; `paymentTotal` is the expected payment in all `K` auctions.
* `first_paymentIn`, `second_paymentIn`: in the equilibria of the two formats the payments are
  `P(Y_{k+1} < x < Y_k) β^I_{k+1}(x)` and `E[β^II_{k+1}(Y_{k+1}); Y_{k+1} < x < Y_k]`.
* `claim_15_payments_equal`: the two are equal for every `k` and every `x`.
* `claim_15_total_payments`: in both formats the total is `E[Y_K; Y_K < x]`, the expected payment
  of a bidder in the simultaneous uniform-price and Vickrey auctions with single-unit demand, where
  a winner pays the highest losing bid.
* `claim_15_expected_revenue`: the expected revenue is `K E[X_(K+1)]` in both formats.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist} {R : PriceRule ι}

/-! ### Payments in a record -/

omit [Fintype ι] in
/-- The payment of bidder `i` in auction `k + 1` according to the record. -/
def paidIn (i : ι) (k : ℕ) (r : List (ι × ℝ)) : ℝ :=
  (r[k]?.map fun q => if q.1 = i then q.2 else 0).getD 0

omit [Fintype ι] in
theorem paidIn_saleRecord (i : ι) (w : ℕ → ι) (p : ℕ → ℝ) {k K : ℕ} (hk : k < K) :
    paidIn i k (saleRecord w p K) = if w k = i then p k else 0 := by
  simp [paidIn, saleRecord, hk]

/-- **p. 221** (Krishna): `m_{k+1}(x)`, the expected payment in auction `k + 1` of bidder `i` with
value `x`, if all bidders follow `σ`. -/
noncomputable def paymentIn (R : PriceRule ι) (D : ValueDist) (σ : Strategy) (K : ℕ) (i : ι)
    (k : ℕ) (x : ℝ) : ℝ :=
  ∫ y, expect R (plansAt σ i (σ x) y) (paidIn i k) K [] ∂(Measure.pi fun _ : ι => D.law)

/-- **p. 221** (Krishna): `m(x) = ∑ m_k(x)`, the expected payment in all auctions. -/
noncomputable def paymentTotal (R : PriceRule ι) (D : ValueDist) (σ : Strategy) (K : ℕ) (i : ι)
    (x : ℝ) : ℝ := ∑ k ∈ Finset.range K, paymentIn R D σ K i k x

/-! ### Ranks and the values of rivals -/

omit [Fintype ι] in
theorem plansAt_eq_update (σ : Strategy) (i : ι) (x : ℝ) (y : ι → ℝ) :
    plansAt σ i (σ x) y = fun j => σ (Function.update y i x j) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [plansAt_of_ne _ _ _ h, Function.update_of_ne h]

/-- Almost surely the values of all bidders are different, also if one of them is replaced by a
given number `x` of the support. -/
theorem ae_update (D : ValueDist) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), Function.Injective (Function.update y i x) ∧
      ∀ j, Function.update y i x j ∈ closedSupport D.ω := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h : ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ l, v l ≠ x :=
    ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : ι => D.law) l).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) x))
  filter_upwards [h, ae_injective D.law, ae_mem_support (ι := ι) D] with v hv hinj hvω
  refine ⟨fun a b hab => ?_, fun j => ?_⟩
  · by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hv b)
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hv a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hinj hab
  · by_cases hj : j = i
    · rw [hj, Function.update_self]; exact hx
    · rw [Function.update_of_ne hj]; exact openSupport_subset_closedSupport _ (hvω j)

omit [DecidableEq ι] in
/-- The number of bidders with higher values is the rank. -/
theorem IsRanking.card_filter {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι}
    (hw : IsRanking v w) {l : ℕ} (hl : l < Fintype.card ι) :
    (Finset.univ.filter fun j => v (w l) < v j).card = l := by
  classical
  have : (Finset.univ.filter fun j => v (w l) < v j) = (Finset.range l).image w := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      obtain ⟨l', hl', rfl⟩ := hw.exists_rank j
      refine ⟨l', not_le.1 fun hle => ?_, rfl⟩
      rcases hle.eq_or_lt with h' | h'
      · rw [h'] at h; exact lt_irrefl _ h
      · exact lt_asymm h (hw.lt hv h' hl')
    · rintro ⟨l', hl', rfl⟩
      exact hw.lt hv hl' hl
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact hw.injOn ((Finset.mem_range.1 ha).trans hl) ((Finset.mem_range.1 hb).trans hl) hab

omit [DecidableEq ι] in
theorem IsRanking.eq_iff {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι}
    (hw : IsRanking v w) {l : ℕ} (hl : l < Fintype.card ι) (i : ι) :
    w l = i ↔ (Finset.univ.filter fun j => v i < v j).card = l := by
  constructor
  · rintro rfl; exact hw.card_filter hv hl
  · intro h
    obtain ⟨l', hl', rfl⟩ := hw.exists_rank i
    rw [hw.card_filter hv hl'] at h
    rw [h]

theorem filter_rivals (v : ι → ℝ) (i : ι) :
    ((Finset.univ.erase i).filter fun j => v i < v j) = Finset.univ.filter fun j => v i < v j := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
    and_iff_right_iff_imp]
  rintro h rfl
  exact lt_irrefl _ h

/-- Without ties, bidder `i` has rank `k` iff `Y_{k+1} < v i < Y_k`. -/
theorem mem_winsAt_iff {v : ι → ℝ} (hv : Function.Injective v) (i : ι) {k : ℕ}
    (hk : k + 1 < Fintype.card ι) :
    v ∈ WinsAt (Finset.univ.erase i) k (v i) ↔
      (Finset.univ.filter fun j => v i < v j).card = k := by
  have hc := card_rivals i
  have hlt : ∀ m, 1 ≤ m → m ≤ (Finset.univ.erase i).card →
      kth (Finset.univ.erase i) m v ≠ v i := fun m h1 h2 h => by
    obtain ⟨j, hj, hjv⟩ := exists_kth_eq h1 h2 v
    exact (Finset.mem_erase.1 hj).1 (hv (hjv ▸ h))
  simp only [WinsAt, Set.mem_ofPred_eq]
  rw [lt_iff_le_and_ne, and_iff_left (hlt _ (by omega) (by omega)),
    kth_le_iff (by omega) (by omega), filter_rivals]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · omega
    · have := (h2 h0).not_ge
      rw [kth_le_iff h0 (by omega), filter_rivals] at this
      omega
  · intro h
    refine ⟨by omega, fun h0 => not_le.1 fun h' => ?_⟩
    rw [kth_le_iff h0 (by omega), filter_rivals] at h'
    omega

/-- If bidder `i` has rank `k`, the `k + 2`-nd highest value of all is the `k + 1`-st highest value
of the rivals. -/
theorem kth_rivals {v : ι → ℝ} (i : ι) {k : ℕ} (hk : k + 1 < Fintype.card ι)
    (h : (Finset.univ.filter fun j => v i < v j).card = k) :
    orderStat (k + 2) v = kth (Finset.univ.erase i) (k + 1) v := by
  have hc := card_rivals i
  refine eq_of_forall_ge_iff fun c => ?_
  rw [← kth_univ, kth_le_iff (by omega) (by rw [Finset.card_univ]; omega),
    kth_le_iff (by omega) (by omega)]
  by_cases hci : c < v i
  · have : (Finset.univ.filter fun j => c < v j) =
        insert i ((Finset.univ.erase i).filter fun j => c < v j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
        and_true]
      by_cases hj : j = i
      · simp [hj, hci]
      · simp [hj]
    rw [this, Finset.card_insert_of_notMem (by simp)]
    omega
  · have h1 : (Finset.univ.filter fun j => c < v j).card ≤ k := by
      rw [← h]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (not_lt.1 hci).trans_lt hj
    have h2 : ((Finset.univ.erase i).filter fun j => c < v j).card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans h1
    exact ⟨fun _ => by omega, fun _ => by omega⟩

omit [Fintype ι] in
theorem kth_update_self (A : Finset ι) (i : ι) (m : ℕ) (y : ι → ℝ) (x : ℝ) :
    kth (A.erase i) m (Function.update y i x) = kth (A.erase i) m y :=
  kth_congr m fun _ hj => Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _

omit [Fintype ι] in
theorem winsAt_update (A : Finset ι) (i : ι) (k : ℕ) (y : ι → ℝ) (x : ℝ) :
    Function.update y i x ∈ WinsAt (A.erase i) k (Function.update y i x i) ↔
      y ∈ WinsAt (A.erase i) k x := by
  simp only [WinsAt, Set.mem_ofPred_eq, kth_update_self, Function.update_self]

/-! ### The payments in equilibrium -/

/-- In the first-price equilibrium, bidder `i` pays `β^I_{k+1}(x)` in auction `k + 1` if
`Y_{k+1} < x < Y_k` and nothing otherwise, almost surely. -/
theorem first_paidIn_ae {K k : ℕ} (hK : K < Fintype.card ι) (hk : k < K) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i (firstStrategy D (Fintype.card ι) K x) y)
      (paidIn i k) K [] = (WinsAt (Finset.univ.erase i) k x).indicator
        (fun _ => firstBid D (Fintype.card ι) K k x) y := by
  have : Nonempty ι := ⟨i⟩
  filter_upwards [ae_update D i hx] with y ⟨hv, hvω⟩
  obtain ⟨w, hw⟩ := exists_isRanking (Function.update y i x)
  rw [plansAt_eq_update, first_path hK hv hvω hw, paidIn_saleRecord _ _ _ hk]
  have h1 := (hw.eq_iff hv (show k < Fintype.card ι by omega) i).trans
    ((mem_winsAt_iff hv i (by omega)).symm.trans (winsAt_update _ i k y x))
  by_cases hwi : w k = i
  · rw [ite_eq_left hwi, Set.indicator_of_mem (h1.1 hwi), hwi, Function.update_self]
  · rw [ite_eq_right hwi, Set.indicator_of_notMem fun h' => hwi (h1.2 h')]

/-- **p. 222** (Krishna): in the first-price format
`m^I_{k+1}(x) = P(Y_{k+1} < x < Y_k) β^I_{k+1}(x)`. -/
theorem first_paymentIn {K k : ℕ} (hK : K < Fintype.card ι) (hk : k < K) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    paymentIn (firstRule ι) D (firstStrategy D (Fintype.card ι) K) K i k x =
      (Measure.pi fun _ : ι => D.law).real (WinsAt (Finset.univ.erase i) k x) *
        firstBid D (Fintype.card ι) K k x := by
  have := D.isProbabilityMeasure_law
  rw [paymentIn, integral_congr_ae (first_paidIn_ae hK hk i hx),
    integral_indicator (measurableSet_winsAt _ _ _), setIntegral_const, smul_eq_mul]

/-- **p. 222** (Krishna): in the second-price format
`m^II_{k+1}(x) = E[β^II_{k+1}(Y_{k+1}); Y_{k+1} < x < Y_k]`. -/
theorem second_paymentIn {K k : ℕ} (hK : K < Fintype.card ι) (hk : k < K) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) :
    paymentIn (secondRule ι) D (secondStrategy D (Fintype.card ι) K) K i k x =
      ∫ v in WinsAt (Finset.univ.erase i) k x,
        secondBid D (Fintype.card ι) K k (kth (Finset.univ.erase i) (k + 1) v)
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have : Nonempty ι := ⟨i⟩
  have h : ∀ᵐ y ∂(Measure.pi fun _ : ι => D.law), expect (secondRule ι)
      (plansAt (secondStrategy D (Fintype.card ι) K) i (secondStrategy D (Fintype.card ι) K x) y)
      (paidIn i k) K [] = (WinsAt (Finset.univ.erase i) k x).indicator
        (fun v => secondBid D (Fintype.card ι) K k (kth (Finset.univ.erase i) (k + 1) v)) y := by
    filter_upwards [ae_update D i hx] with y ⟨hv, hvω⟩
    obtain ⟨w, hw⟩ := exists_isRanking (Function.update y i x)
    rw [plansAt_eq_update, second_path hK hv hvω hw, paidIn_saleRecord _ _ _ hk]
    have h0 := hw.eq_iff hv (show k < Fintype.card ι by omega) i
    have h1 := h0.trans ((mem_winsAt_iff hv i (by omega)).symm.trans (winsAt_update _ i k y x))
    by_cases hwi : w k = i
    · rw [ite_eq_left hwi, Set.indicator_of_mem (h1.1 hwi), hw.value (by omega),
        kth_rivals i (by omega) (h0.1 hwi), kth_update_self]
    · rw [ite_eq_right hwi, Set.indicator_of_notMem fun h' => hwi (h1.2 h')]
  rw [paymentIn, integral_congr_ae h, integral_indicator (measurableSet_winsAt _ _ _)]

/-- **Payment equivalence, auction by auction** (Krishna, pp. 221-222): for every auction and every
value, the expected payments in the equilibria of the two formats are equal,
`m^I_k(x) = m^II_k(x)`. -/
theorem claim_15_payments_equal (hD : Integrable (fun x => x) D.law) {K k : ℕ}
    (hK : K < Fintype.card ι) (hk : k < K) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    paymentIn (firstRule ι) D (firstStrategy D (Fintype.card ι) K) K i k x =
      paymentIn (secondRule ι) D (secondStrategy D (Fintype.card ι) K) K i k x := by
  have hc := card_rivals i
  rw [first_paymentIn hK hk i hx, second_paymentIn hK hk i hx]
  have h := setIntegral_winsAt_restMean (A := Finset.univ.erase i) (k := k) (q := K - 1 - k) hD
    (by omega) x
  rw [hc, show Fintype.card ι - 1 - k - 1 = Fintype.card ι - 2 - k by omega,
    show K - 1 - k + 1 = K - k by omega] at h
  exact h.symm

omit [DecidableEq ι] in
/-- The events of winning in the different auctions make up the event `Y_K < x`. -/
theorem sum_setIntegral_winsAt {A : Finset ι} {K : ℕ} (hK : K ≤ A.card)
    {g : (ι → ℝ) → ℝ} (hg : Integrable g (Measure.pi fun _ : ι => D.law)) (x : ℝ) :
    ∑ k ∈ Finset.range K, ∫ v in WinsAt A k x, g v ∂(Measure.pi fun _ => D.law) =
      if K = 0 then 0 else ∫ v in {v | kth A K v < x}, g v ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih (by omega), ite_eq_right (Nat.succ_ne_zero K)]
    rcases Nat.eq_zero_or_pos K with rfl | h0
    · rw [ite_eq_left rfl, zero_add, winsAt_first]
    · rw [ite_eq_right h0.ne', setIntegral_congr_set (kth_lt_ae_eq D h0 (by omega) x)]
      have hsub : {v : ι → ℝ | kth A K v < x} ⊆ {v | kth A (K + 1) v < x} := fun v hv =>
        lt_of_le_of_lt (orderStat_anti h0 (Nat.le_succ K) (by rwa [Fintype.card_coe]) _) hv
      have hset : (WinsAt A K x : Set (ι → ℝ)) =
          {v | kth A (K + 1) v < x} \ {v | kth A K v ≤ x} := by
        ext v; simp [WinsAt, Nat.one_le_iff_ne_zero.2 h0.ne']
      have hae : (WinsAt A K x : Set (ι → ℝ)) =ᵐ[Measure.pi fun _ : ι => D.law]
          {v | kth A (K + 1) v < x} \ {v | kth A K v < x} := by
        rw [hset]
        filter_upwards [kth_lt_ae_eq (A := A) D h0 (by omega) x] with v hv
        have hv' : (v ∈ {v | kth A K v < x}) = (v ∈ {v | kth A K v ≤ x}) := hv
        exact (congrArg (fun p : Prop => v ∈ {v | kth A (K + 1) v < x} ∧ ¬ p) hv').symm
      rw [setIntegral_congr_set hae, ← setIntegral_congr_set (kth_lt_ae_eq D h0 (by omega) x),
        setIntegral_sdiff (measurableSet_lt (measurable_kth A K) measurable_const)
          hg.integrableOn hsub]
      ring

/-- **pp. 221-222** (Krishna): the total expected payment in the equilibria of both formats is
`E[Y_K; Y_K < x]`, the expected payment of a bidder who gets an object whenever fewer than `K`
rivals have higher values and then pays the `K`-th highest value of the rivals. -/
theorem claim_15_total_payments (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    paymentTotal (firstRule ι) D (firstStrategy D (Fintype.card ι) K) K i x =
      ∫ v in {v | kth (Finset.univ.erase i) K v < x}, kth (Finset.univ.erase i) K v
        ∂(Measure.pi fun _ : ι => D.law) ∧
    paymentTotal (secondRule ι) D (secondStrategy D (Fintype.card ι) K) K i x =
      ∫ v in {v | kth (Finset.univ.erase i) K v < x}, kth (Finset.univ.erase i) K v
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hc := card_rivals i
  have h : paymentTotal (firstRule ι) D (firstStrategy D (Fintype.card ι) K) K i x =
      ∫ v in {v | kth (Finset.univ.erase i) K v < x}, kth (Finset.univ.erase i) K v
        ∂(Measure.pi fun _ : ι => D.law) := by
    have h2 := sum_setIntegral_winsAt (A := Finset.univ.erase i) (K := K) (by omega)
      (integrable_kth hD (Finset.univ.erase i) K) x
    rw [ite_eq_right (by omega)] at h2
    rw [← h2, paymentTotal]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [first_paymentIn hK hk i hx]
    have h3 := setIntegral_winsAt_kth (A := Finset.univ.erase i) (k := k) (q := K - k - 1) hD
      (by omega) x
    rw [show k + 1 + (K - k - 1) = K by omega, hc, show K - k - 1 + 1 = K - k by omega] at h3
    exact h3.symm
  refine ⟨h, ?_⟩
  rw [← h]
  exact Finset.sum_congr rfl fun k hk =>
    (claim_15_payments_equal hD hK (Finset.mem_range.1 hk) i hx).symm

/-- **Revenue** (Krishna, p. 221): in both formats the expected sum of the `K` prices is
`K E[X_(K+1)]`, `K` times the expected highest losing value, as in the simultaneous standard formats
with single-unit demand. -/
theorem claim_15_expected_revenue (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) :
    ∑ k ∈ Finset.range K, ∫ v, pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v
        ∂(Measure.pi fun _ : ι => D.law) =
      K * ∫ v : ι → ℝ, orderStat (K + 1) v ∂(Measure.pi fun _ => D.law) ∧
    ∑ k ∈ Finset.range K, ∫ v, pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v
        ∂(Measure.pi fun _ : ι => D.law) =
      K * ∫ v : ι → ℝ, orderStat (K + 1) v ∂(Measure.pi fun _ => D.law) := by
  constructor
  · rw [Finset.sum_congr rfl fun k hk => (expected_price hD hK (Finset.mem_range.1 hk)).1]
    simp
  · rw [Finset.sum_congr rfl fun k hk => (expected_price hD hK (Finset.mem_range.1 hk)).2]
    simp

end Krishna.SequentialSales
