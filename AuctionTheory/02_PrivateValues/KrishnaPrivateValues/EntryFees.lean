/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaPrivateValues.RevenueComparison

/-!
# Entry fees

Krishna, *Auction Theory*, §2.5 (pp. 23-24). An entry fee is an amount `e` that a bidder must pay in
order to submit a bid. In the auctions here a negative bid means that the bidder stays out. The
decision to enter and the bid are made together, so nobody observes who else has entered.

* `Format.withEntryFee`: an auction with an entry fee.
* `secondPrice_entryFee_eq`, `firstPrice_entryFee_eq`: the equilibria of the two auctions with the
  entry fee `e = r G(r)`. Exactly the bidders with values of at least `r` enter.
* `claim_2_y`: the expected payments, for every value, and the expected revenue are the same as
  with the reserve price `r`. `claim_2_y_loss`: a bidder with a value below `r` loses by entering.
* `claim_2_z`: every entry fee `e ≥ 0` is `r G(r)` for exactly one `r ≥ 0`, so every entry fee can
  be replaced by a reserve price as well.
-/

namespace Krishna.PrivateValues

open MeasureTheory Filter Topology Krishna.Foundations Krishna.Foundations.ValueDist

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Auctions with an entry fee -/

/-- The entry fee paid by a bidder with the bid `b`; a negative bid stands for staying out. -/
noncomputable def entryCost (e b : ℝ) : ℝ := if b < 0 then 0 else e

omit [Fintype ι] [DecidableEq ι] in
/-- **p. 23** (Krishna): the auction `A` with the entry fee `e`. All bidders who enter pay `e`,
whether or not they win. -/
noncomputable def Format.withEntryFee (A : Format ι) (e : ℝ) : Format ι where
  reserve := A.reserve
  payWin b i := A.payWin b i + entryCost e (b i)
  payLose b i := A.payLose b i + entryCost e (b i)

omit [DecidableEq ι] in
theorem withEntryFee_payment (A : Format ι) (e : ℝ) (b : ι → ℝ) (i : ι) :
    (A.withEntryFee e).payment b i = A.payment b i + entryCost e (b i) := by
  simp only [Format.payment, Format.withEntryFee]
  ring

theorem measurable_entryCost (e : ℝ) : Measurable (entryCost e) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

omit [Fintype ι] [DecidableEq ι] in
theorem withEntryFee_isMeasurable {A : Format ι} (hA : A.IsMeasurable) (e : ℝ) :
    (A.withEntryFee e).IsMeasurable :=
  ⟨fun i => (hA.win i).add ((measurable_entryCost e).comp (measurable_pi_apply i)),
    fun i => (hA.lose i).add ((measurable_entryCost e).comp (measurable_pi_apply i))⟩

/-- The payments in the two auctions without a reserve price are nonnegative and at most the
bidder's own bid. -/
theorem payment_bounds [Nontrivial ι] (b : ι → ℝ) (i : ι) :
    (0 ≤ (firstPrice ι 0).payment b i ∧ (firstPrice ι 0).payment b i ≤ |b i|) ∧
      0 ≤ (secondPrice ι 0).payment b i ∧ (secondPrice ι 0).payment b i ≤ |b i| := by
  rw [firstPrice_payment, secondPrice_payment]
  by_cases h : i ∈ winners 0 b
  · have h1 := highestRival_le_of_mem_winners h
    have h3 := reserve_le_of_mem_winners h
    have hw := winProb_nonneg 0 b i
    have hw' := winProb_le_one 0 b i
    have hm : 0 ≤ max 0 (highestRival b i) := le_max_left _ _
    rw [abs_of_nonneg h3]
    exact ⟨⟨mul_nonneg hw h3, mul_le_of_le_one_left h3 hw'⟩, mul_nonneg hw hm,
      (mul_le_of_le_one_left hm hw').trans (max_le h3 h1)⟩
  · rw [winProb_of_notMem h, zero_mul, zero_mul]
    exact ⟨⟨le_rfl, abs_nonneg _⟩, le_rfl, abs_nonneg _⟩

theorem withEntryFee_interimPayment {A : Format ι} (hA : A.IsMeasurable)
    (hb : ∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|) (e : ℝ) {D : ValueDist} {β : ℝ → ℝ}
    (hβ : AEMeasurable β D.law) (i : ι) (b : ℝ) :
    (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i b =
      A.interimPayment (fun _ => D.law) (fun _ => β) i b + entryCost e b := by
  have := D.isProbabilityMeasure_law
  have h1 : Integrable (fun y : ι → ℝ => A.payment (Function.update (fun j => β (y j)) i b) i)
      (Measure.pi fun _ : ι => D.law) :=
    Format.integrable_payment hA (fun _ => hβ) i b (C := |b|) fun a ha => by
      rw [abs_of_nonneg (hb a i).1, ← ha]; exact (hb a i).2
  unfold Format.interimPayment
  simp only [withEntryFee_payment, Function.update_self]
  rw [integral_add h1 (integrable_const _)]
  simp

/-- An auction with an entry fee `e = r G(r)`, no reserve price and increasing payments, in which
those with values `x ≥ r` enter and pay `∫_r^x y g(y) dy` in addition to the fee, is in
equilibrium. -/
theorem entryFee_isSymmetricEq [Nontrivial ι] {A : Format ι} (hA : A.IsMeasurable)
    (hres : A.reserve = 0) (hb : ∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|)
    {D : ValueDist} {r : ℝ} (hr : 0 ≤ r) {β : ℝ → ℝ} (hβ : StrictMonoOn β (closedSupport D.ω))
    (hlow : ∀ z ∈ closedSupport D.ω, z < r → β z < 0)
    (hin : ∀ z ∈ closedSupport D.ω, r ≤ z → 0 ≤ β z)
    (hout : ∀ i, ∀ b < 0, A.interimPayment (fun _ => D.law) (fun _ => β) i b = 0)
    (hmono : ∀ i a b, 0 ≤ a → a ≤ b → A.interimPayment (fun _ => D.law) (fun _ => β) i a ≤
      A.interimPayment (fun _ => D.law) (fun _ => β) i b)
    (hpay : ∀ z ∈ closedSupport D.ω, r ≤ z → ∀ i,
      A.interimPayment (fun _ => D.law) (fun _ => β) i (β z) =
        ∫ y in r..z, y * highestPDF D (Fintype.card ι - 1) y) :
    (A.withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).IsSymmetricEq D β ∧
      ∀ i, ∀ z ∈ closedSupport D.ω,
        (r ≤ z → (A.withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => β) i (β z) = thresholdPayment D (Fintype.card ι) r z) ∧
          (z < r → (A.withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => β) i (β z) = 0) := by
  have := D.isProbabilityMeasure_law
  have hβm := aemeasurable_of_monotoneOn hβ.monotoneOn
  set e := r * D.F r ^ (Fintype.card ι - 1) with he
  have hA' := withEntryFee_isMeasurable hA e
  have hres' : (A.withEntryFee e).reserve = 0 := hres
  have hP := withEntryFee_interimPayment hA hb e hβm
  have hin' : ∀ z ∈ closedSupport D.ω, r ≤ z → ∀ i, (A.withEntryFee e).interimPayment
      (fun _ => D.law) (fun _ => β) i (β z) = thresholdPayment D (Fintype.card ι) r z := by
    intro z hz hrz i
    rw [hP, hpay z hz hrz i, entryCost, ite_eq_right (not_lt.2 (hin z hz hrz)), thresholdPayment]
    ring
  refine ⟨isSymmetricEq_of_threshold hA' hr hβ (fun i x b => ?_) (fun i b h => ?_)
    (fun i a b ha hab => ?_) (fun i b h => ?_) (by rw [hres']; exact hlow)
    (fun z hz hrz => ⟨by rw [hres']; exact hin z hz hrz.le, hin' z hz hrz.le⟩)
    fun h => Or.inr ⟨by rw [hres']; exact hin r h le_rfl, hin' r h le_rfl⟩,
    fun i z hz => ⟨fun h => hin' z hz h i, fun h => ?_⟩⟩
  · refine Format.interimPayoff_eq (fun _ => hβm) (Format.integrable_payment hA'
      (fun _ => hβm) i b (C := |b| + |e|) fun a ha => ?_) x
    rw [withEntryFee_payment]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (hb a i).1, ← ha]; exact (hb a i).2
    · rw [entryCost]; split_ifs
      · rw [abs_zero]; exact abs_nonneg e
      · exact le_rfl
  · rw [hres'] at h
    rw [hP, hout i b h, entryCost, ite_eq_left h, add_zero]
  · rw [hres'] at ha
    rw [hP, hP, entryCost, entryCost, ite_eq_right (not_lt.2 ha),
      ite_eq_right (not_lt.2 (ha.trans hab))]
    exact add_le_add (hmono i a b ha hab) le_rfl
  · rw [hres'] at h
    rw [hP, entryCost, ite_eq_right (not_lt.2 h)]
    have h1 : 0 ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => (hb _ i).1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (winChance (A.withEntryFee e).reserve
      (fun _ => D.law) (fun _ => β) i b) (D.F r ^ (Fintype.card ι - 1))) hr
    linarith
  · rw [hP, hout i _ (hlow z hz h), entryCost, ite_eq_left (hlow z hz h), add_zero]

/-! ### The second-price auction with an entry fee -/

/-- The strategy in the second-price auction with an entry fee: enter and bid the value if it is at
least `r`, and stay out otherwise. -/
noncomputable def entryValueBid (r x : ℝ) : ℝ := if x < r then x - r else x

theorem entryValueBid_strictMono {r : ℝ} (hr : 0 ≤ r) : StrictMono (entryValueBid r) := by
  intro x y hxy
  rw [entryValueBid, entryValueBid]
  split_ifs <;> linarith

/-- The payments in the second-price auction if the rivals use `entryValueBid`. -/
theorem entryValueBid_payment [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) (i : ι) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) (hrz : r ≤ z) :
    (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ => entryValueBid r) i
      (entryValueBid r z) = ∫ y in r..z, y * highestPDF D (Fintype.card ι - 1) y := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hσ := entryValueBid_strictMono hr
  have hz' : entryValueBid r z = z := by rw [entryValueBid, ite_eq_right (not_lt.2 hrz)]
  set ψ : ℝ → ℝ := fun t => if t < r then 0 else t with hψ
  have hψm : Measurable ψ := Measurable.ite measurableSet_Iio measurable_const measurable_id
  have h := integral_winProb_mul (ρ := 0) (D := D) (hσ.strictMonoOn _) i hz
    (by rw [hz']; exact hz.1) hψm
  have h1 : (secondPrice ι 0).interimPayment (fun _ => D.law) (fun _ => entryValueBid r) i
      (entryValueBid r z) = ∫ y, winProb 0 (Function.update (fun j => entryValueBid r (y j)) i
        (entryValueBid r z)) i * ψ (highestRival y i) ∂(Measure.pi fun _ : ι => D.law) := by
    refine integral_congr_ae ((ae_values_mem D).mono fun y hy => ?_)
    beta_reduce
    rw [secondPrice_payment, highestRival_update,
      highestRival_comp (S := Set.univ) (hσ.monotone.monotoneOn _) (fun _ => trivial) i]
    obtain ⟨j, -, hj⟩ := exists_highestRival_eq y i
    congr 1
    rw [hψ, entryValueBid]
    beta_reduce
    split_ifs with h2
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by rw [hj]; exact (hy j).1.le)
  have hii : ∀ a b, IntervalIntegrable (fun y => ψ y * highestPDF D (Fintype.card ι - 1) y)
      volume a b := by
    intro a b
    have h3 : (fun y => ψ y * highestPDF D (Fintype.card ι - 1) y) =
        (Set.Ici r).indicator fun y => y * highestPDF D (Fintype.card ι - 1) y := by
      funext y
      by_cases hy : y < r
      · rw [Set.indicator_of_notMem (by simpa using hy), hψ]
        simp [hy]
      · rw [Set.indicator_of_mem (by simpa using hy), hψ]
        simp [hy]
    have h4 := intervalIntegrable_id_mul_highestPDF D hN a b
    rw [h3]
    exact ⟨h4.1.indicator measurableSet_Ici, h4.2.indicator measurableSet_Ici⟩
  rw [h1, h, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 r) (hii r z)]
  have h5 : ∫ y in (0 : ℝ)..r, ψ y * highestPDF D (Fintype.card ι - 1) y = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hr fun y hy => by
      simp only [hψ, hy.2, ↓reduceIte, zero_mul]]
    simp
  rw [h5, zero_add]
  refine intervalIntegral.integral_congr_Ioo_of_le hrz fun y hy => ?_
  simp only [hψ, not_lt.2 hy.1.le, ↓reduceIte]

/-- **p. 23** (Krishna): the second-price auction with the entry fee `e = r G(r)`. It is an
equilibrium that exactly the bidders with values `x ≥ r` enter, and bid their values. A bidder with
value `x ≥ r` has the expected payment (2.9), all others pay nothing. -/
theorem secondPrice_entryFee_eq [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).IsSymmetricEq D
        (entryValueBid r) ∧
      ∀ i, ∀ z ∈ closedSupport D.ω,
        (r ≤ z → ((secondPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryValueBid r) i (entryValueBid r z) =
                thresholdPayment D (Fintype.card ι) r z) ∧
          (z < r → ((secondPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryValueBid r) i (entryValueBid r z) = 0) := by
  have := D.isProbabilityMeasure_law
  have hσ := entryValueBid_strictMono hr
  have hσm : AEMeasurable (entryValueBid r) D.law := hσ.monotone.measurable.aemeasurable
  refine entryFee_isSymmetricEq (secondPrice_isMeasurable 0) rfl
    (fun b i => (payment_bounds b i).2) hr (hσ.strictMonoOn _) (fun z _ h => ?_)
    (fun z hz h => ?_) (fun i b hb => ?_) (fun i a b ha hab => ?_)
    fun z hz h i => entryValueBid_payment D hr i hz h
  · rw [entryValueBid, ite_eq_left h]; linarith
  · rw [entryValueBid, ite_eq_right (not_lt.2 h)]; exact hz.1
  · have h : ∀ y : ι → ℝ, (secondPrice ι 0).payment
        (Function.update (fun j => entryValueBid r (y j)) i b) i = 0 := fun y => by
      rw [secondPrice_payment, winProb_of_lt_reserve (by rwa [Function.update_self]), zero_mul]
    unfold Format.interimPayment
    simp only [h, integral_zero]
  · have hi : ∀ c : ℝ, Integrable (fun y : ι → ℝ => (secondPrice ι 0).payment
        (Function.update (fun j => entryValueBid r (y j)) i c) i)
        (Measure.pi fun _ : ι => D.law) := fun c =>
      Format.integrable_payment (secondPrice_isMeasurable 0) (fun _ => hσm) i c (C := |c|)
        fun a ha => by
          rw [abs_of_nonneg (payment_bounds a i).2.1, ← ha]; exact (payment_bounds a i).2.2
    refine integral_mono (hi a) (hi b) fun y => ?_
    beta_reduce
    rw [secondPrice_payment, secondPrice_payment, highestRival_update, highestRival_update]
    exact mul_le_mul_of_nonneg_right (winProb_mono_own 0 _ i hab) (le_max_left _ _)

/-! ### The first-price auction with an entry fee -/

/-- The strategy in the first-price auction with the entry fee `r G(r)`: enter if the value is at
least `r`, and bid `(1/G(x)) ∫_r^x y g(y) dy`, the bid with the reserve price `r` less
`r G(r)/G(x)`. Stay out otherwise. -/
noncomputable def entryFeeBid (D : ValueDist) (N : ℕ) (r x : ℝ) : ℝ :=
  if x < r then x - r else 1 / D.F x ^ (N - 1) * ∫ y in r..x, y * highestPDF D (N - 1) y

theorem entryFeeBid_nonneg (D : ValueDist) {N : ℕ} {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    0 ≤ entryFeeBid D N r x := by
  rw [entryFeeBid, ite_eq_right (not_lt.2 hx)]
  exact mul_nonneg (one_div_nonneg.2 (pow_nonneg (D.F_nonneg x) _))
    (intervalIntegral.integral_nonneg hx fun y hy =>
      mul_nonneg (hr.trans hy.1) (highestPDF_nonneg D _ y))

theorem entryFeeBid_F_mul (D : ValueDist) {N : ℕ} {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    D.F x ^ (N - 1) * entryFeeBid D N r x = ∫ y in r..x, y * highestPDF D (N - 1) y := by
  rw [entryFeeBid, ite_eq_right (not_lt.2 hx)]
  rcases (hr.trans hx).eq_or_lt with h | h
  · have hr0 : r = x := le_antisymm hx (h ▸ hr)
    rw [hr0, intervalIntegral.integral_same, mul_zero, mul_zero]
  · have := (pow_pos (D.F_pos h) (N - 1)).ne'
    field_simp

/-- The bid is lower than with the reserve price `r`, by `r G(r)/G(x)`. -/
theorem entryFeeBid_eq (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x)
    (hx0 : 0 < x) :
    entryFeeBid D N r x = reserveBid D N r x - r * D.F r ^ (N - 1) / D.F x ^ (N - 1) := by
  rw [entryFeeBid, ite_eq_right (not_lt.2 hx), reserveBid_eq D hN hr hx hx0]
  ring

theorem entryFeeBid_strictMonoOn (D : ValueDist) {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    StrictMonoOn (entryFeeBid D N r) (closedSupport D.ω) := by
  intro x hx y hy hxy
  rcases lt_or_ge x r with hxr | hxr
  · have h1 : entryFeeBid D N r x < 0 := by rw [entryFeeBid, ite_eq_left hxr]; linarith
    rcases lt_or_ge y r with hyr | hyr
    · rw [entryFeeBid, entryFeeBid, ite_eq_left hxr, ite_eq_left hyr]; linarith
    · exact h1.trans_le (entryFeeBid_nonneg D hr hyr)
  have hyr := hxr.trans hxy.le
  have hy0 : 0 < y := hx.1.trans_lt hxy
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    have h1 := reserveBid_strictMonoOn D hN le_rfl hx hy hxy
    rw [entryFeeBid_eq D hN le_rfl hyr hy0, zero_mul, zero_div, sub_zero]
    rcases hx.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1 ⊢
      have h3 : entryFeeBid D N 0 0 = 0 := by simp [entryFeeBid]
      rw [h3]
      rwa [reserveBid_of_le D N (le_refl (0 : ℝ))] at h1
    · rwa [entryFeeBid_eq D hN le_rfl hxr h2, zero_mul, zero_div, sub_zero]
  · have hx0 : 0 < x := h0.trans_le hxr
    have hGx : 0 < D.F x ^ (N - 1) := pow_pos (D.F_pos hx0) _
    have hGy : 0 < D.F y ^ (N - 1) := pow_pos (D.F_pos hy0) _
    have hG : D.F x ^ (N - 1) < D.F y ^ (N - 1) :=
      pow_lt_pow_left₀ (D.F_strictMonoOn hx hy hxy) (D.F_nonneg x) (by omega)
    have h1 := threshold_increment D hN hr hxr hxy.le
    have h2 := threshold_profit_nonneg D hN hr hxr
    have h3 := entryFeeBid_F_mul D (N := N) hr hxr
    have h4 := entryFeeBid_F_mul D (N := N) hr hyr
    simp only [thresholdPayment] at h1 h2
    rw [← h3] at h1 h2
    rw [← h4] at h1
    have h5 : 0 < r * D.F r ^ (N - 1) := mul_pos h0 (pow_pos (D.F_pos h0) _)
    -- the bid of `x` is below `x`
    have h6 : entryFeeBid D N r x < x := by nlinarith
    nlinarith

/-- **p. 23** (Krishna): the first-price auction with the entry fee `e = r G(r)`. It is an
equilibrium that exactly the bidders with values `x ≥ r` enter, and bid
`(1/G(x)) ∫_r^x y g(y) dy`. The expected payments, the fee included, are those of the first-price
auction with the reserve price `r`. -/
theorem firstPrice_entryFee_eq [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).IsSymmetricEq D
        (entryFeeBid D (Fintype.card ι) r) ∧
      ∀ i, ∀ z ∈ closedSupport D.ω,
        (r ≤ z → ((firstPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryFeeBid D (Fintype.card ι) r) i (entryFeeBid D (Fintype.card ι) r z) =
                thresholdPayment D (Fintype.card ι) r z) ∧
          (z < r → ((firstPrice ι 0).withEntryFee
            (r * D.F r ^ (Fintype.card ι - 1))).interimPayment (fun _ => D.law)
              (fun _ => entryFeeBid D (Fintype.card ι) r) i (entryFeeBid D (Fintype.card ι) r z) =
                0) := by
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hβ := entryFeeBid_strictMonoOn D hN hr
  refine entryFee_isSymmetricEq (firstPrice_isMeasurable 0) rfl
    (fun b i => (payment_bounds b i).1) hr hβ (fun z _ h => ?_)
    (fun z hz h => entryFeeBid_nonneg D hr h) (fun i b hb => ?_) (fun i a b ha hab => ?_)
    fun z hz h i => ?_
  · rw [entryFeeBid, ite_eq_left h]; linarith
  · rw [firstPrice_interimPayment, winChance_of_lt_reserve _ _ i hb, zero_mul]
  · rw [firstPrice_interimPayment, firstPrice_interimPayment]
    exact mul_le_mul (winChance_mono hβ i hab) hab ha
      (integral_nonneg fun y => winProb_nonneg _ _ _)
  · rw [firstPrice_interimPayment, winChance_symmetric hβ i hz (entryFeeBid_nonneg D hr h),
      entryFeeBid_F_mul D hr h]

/-! ### Entry fees and reserve prices -/

/-- **p. 23** (Krishna): "a reserve price of `r` excludes all bidders with value `x < r`. The same
set of bidders can be excluded by asking each bidder to pay an entry fee `e = G(r) × r`". In the
equilibria with this fee a bidder with value `x` enters iff `x ≥ r`. For every value the expected
payment is the same as with the reserve price `r`, and if the values have a finite mean so is the
expected revenue. -/
theorem claim_2_y [Nontrivial ι] (D : ValueDist) {r : ℝ} (hr : 0 ≤ r) :
    (∀ z ∈ closedSupport D.ω, (0 ≤ entryValueBid r z ↔ r ≤ z) ∧
      (0 ≤ entryFeeBid D (Fintype.card ι) r z ↔ r ≤ z)) ∧
      (∀ i, ∀ z ∈ closedSupport D.ω,
        ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => entryValueBid r) i (entryValueBid r z) =
          (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i z ∧
        ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
            (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i
              (entryFeeBid D (Fintype.card ι) r z) =
          (firstPrice ι r).interimPayment (fun _ => D.law)
            (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r z)) ∧
      (Integrable (fun x => x) D.law →
        ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).expRevenue
            (fun _ => D.law) (fun _ => entryValueBid r) =
          (secondPrice ι r).expRevenue (fun _ => D.law) (fun _ y => y) ∧
        ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).expRevenue
            (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) =
          (firstPrice ι r).expRevenue (fun _ => D.law)
            (fun _ => reserveBid D (Fintype.card ι) r)) := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hσ := entryValueBid_strictMono hr
  have hβ := entryFeeBid_strictMonoOn D hN hr
  have hPII : ∀ i, ∀ z ∈ closedSupport D.ω,
      ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
        (fun _ => D.law) (fun _ => entryValueBid r) i (entryValueBid r z) =
          (secondPrice ι r).interimPayment (fun _ => D.law) (fun _ y => y) i z := by
    intro i z hz
    obtain ⟨h1, h2⟩ := (secondPrice_entryFee_eq (ι := ι) D hr).2 i z hz
    obtain ⟨h3, h4⟩ := equation_2_9 D i hr hz
    rcases le_or_gt r z with h | h
    · rw [h1 h, h3 h]; rfl
    · rw [h2 h, h4 h]
  have hPI : ∀ i, ∀ z ∈ closedSupport D.ω,
      ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayment
        (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i
          (entryFeeBid D (Fintype.card ι) r z) =
        (firstPrice ι r).interimPayment (fun _ => D.law)
          (fun _ => reserveBid D (Fintype.card ι) r) i (reserveBid D (Fintype.card ι) r z) := by
    intro i z hz
    obtain ⟨h1, h2⟩ := (firstPrice_entryFee_eq (ι := ι) D hr).2 i z hz
    obtain ⟨h3, h4⟩ := equation_2_10 D i hr hz
    rcases le_or_gt r z with h | h
    · rw [h1 h, (h3 h).2]; rfl
    · rw [h2 h, h4 h]
  refine ⟨fun z hz => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, entryFeeBid_nonneg D hr⟩⟩,
    fun i z hz => ⟨hPII i z hz, hPI i z hz⟩, fun hD => ?_⟩
  · by_contra h'
    rw [entryValueBid, ite_eq_left (not_le.1 h')] at h
    linarith [not_le.1 h']
  · rw [entryValueBid, ite_eq_right (not_lt.2 h)]; exact hz.1
  · by_contra h'
    rw [entryFeeBid, ite_eq_left (not_le.1 h')] at h
    linarith [not_le.1 h']
  · have hR := hasFiniteRevenue_of_mean hD hN
    set e := r * D.F r ^ (Fintype.card ι - 1) with he
    have he0 : 0 ≤ e := mul_nonneg hr (pow_nonneg (D.F_nonneg r) _)
    -- the expected revenue from the interim payments
    have key : ∀ {A : Format ι} {β : ℝ → ℝ} {m : ι → ℝ → ℝ}, A.IsMeasurable →
        (∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|) → AEMeasurable β D.law →
        (∀ z ∈ closedSupport D.ω, |β z| ≤ z + r) →
        (∀ i, ∀ z ∈ closedSupport D.ω,
          (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i (β z) = m i z) →
        (∀ i, ∫ z, m i z ∂D.law = exAntePayment D (Fintype.card ι) r) →
        (A.withEntryFee e).expRevenue (fun _ => D.law) (fun _ => β) =
          Fintype.card ι * exAntePayment D (Fintype.card ι) r := by
      intro A β m hA hb hβm hbd hm hint
      have hA' := withEntryFee_isMeasurable hA e
      rw [Format.expRevenue_eq_sum hA' (fun _ => hβm) fun i => ?_]
      · have h1 : ∀ i, ∫ z, (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i
            (β z) ∂D.law = exAntePayment D (Fintype.card ι) r := fun i => by
          rw [← hint i]
          exact integral_congr_ae (D.ae_mem_openSupport.mono fun z hz =>
            hm i z (openSupport_subset_closedSupport _ hz))
        simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · have h2 : Integrable (fun y : ι → ℝ => (y i + r) + e) (Measure.pi fun _ : ι => D.law) :=
          (((measurePreserving_eval (fun _ : ι => D.law) i).integrable_comp_of_integrable
            hD).add (integrable_const r)).add (integrable_const e)
        refine h2.mono' ((hA'.payment i).comp_aemeasurable
          (aemeasurable_strategy hβm)).aestronglyMeasurable ?_
        filter_upwards [ae_values_mem (ι := ι) D] with y hy
        rw [withEntryFee_payment]
        have h3 := hb (fun j => β (y j)) i
        have h4 := hbd _ (openSupport_subset_closedSupport _ (hy i))
        have h5 : 0 ≤ entryCost e (β (y i)) ∧ entryCost e (β (y i)) ≤ e := by
          rw [entryCost]; split_ifs
          · exact ⟨le_rfl, he0⟩
          · exact ⟨he0, le_rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg h3.1 h5.1)]
        exact add_le_add (h3.2.trans h4) h5.2
    obtain ⟨h1, h2⟩ := proposition_2_3_reserve (ι := ι) D hr
    constructor
    · rw [h2 hR]
      refine key (secondPrice_isMeasurable 0) (fun b i => (payment_bounds b i).2)
        hσ.monotone.measurable.aemeasurable (fun z hz => ?_) hPII
        fun i => (equation_2_6_reserve hR i hr).2
      rw [entryValueBid]
      split_ifs with h
      · rw [abs_of_neg (by linarith)]; linarith [hz.1]
      · rw [abs_of_nonneg hz.1]; linarith
    · rw [h1, h2 hR]
      refine key (firstPrice_isMeasurable 0) (fun b i => (payment_bounds b i).1)
        (aemeasurable_of_monotoneOn hβ.monotoneOn) (fun z hz => ?_) hPI
        fun i => (equation_2_6_reserve hR i hr).1
      rcases lt_or_ge z r with h | h
      · rw [entryFeeBid, ite_eq_left h, abs_of_neg (by linarith)]; linarith [hz.1]
      · rw [abs_of_nonneg (entryFeeBid_nonneg D hr h)]
        rcases hz.1.eq_or_lt with h0 | h0
        · have hr0 : r = 0 := le_antisymm (h.trans h0.ge) hr
          rw [← h0, hr0]; simp [entryFeeBid]
        · rw [entryFeeBid_eq D hN hr h h0]
          have h6 := (reserveBid_mem D hN hr h).2
          have h7 : 0 ≤ r * D.F r ^ (Fintype.card ι - 1) / D.F z ^ (Fintype.card ι - 1) :=
            div_nonneg he0 (pow_nonneg (D.F_nonneg z) _)
          linarith

/-- **p. 23** (Krishna): with the entry fee `r G(r)`, `0 < r ≤ ω`, a bidder with value `r` has
expected payoff `0`. If a bidder with a value `x < r` enters he makes a loss, whatever he bids. -/
theorem claim_2_y_loss [Nontrivial ι] {D : ValueDist} {r : ℝ} (hr : 0 < r)
    (hω : (r : EReal) ≤ D.ω) (i : ι) :
    ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
        (fun _ => D.law) (fun _ => entryValueBid r) i r (entryValueBid r r) = 0 ∧
      ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
        (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i r
          (entryFeeBid D (Fintype.card ι) r r) = 0 ∧
      ∀ x < r, ∀ b, 0 ≤ b →
        ((secondPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
          (fun _ => D.law) (fun _ => entryValueBid r) i x b < 0 ∧
        ((firstPrice ι 0).withEntryFee (r * D.F r ^ (Fintype.card ι - 1))).interimPayoff
          (fun _ => D.law) (fun _ => entryFeeBid D (Fintype.card ι) r) i x b < 0 := by
  have := D.isProbabilityMeasure_law
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  have hrS : r ∈ closedSupport D.ω := ⟨hr.le, hω⟩
  set e := r * D.F r ^ (Fintype.card ι - 1) with he
  have he0 : 0 < e := mul_pos hr (pow_pos (D.F_pos hr) _)
  have key : ∀ {A : Format ι} {β : ℝ → ℝ}, A.IsMeasurable → A.reserve = 0 →
      (∀ b i, 0 ≤ A.payment b i ∧ A.payment b i ≤ |b i|) →
      StrictMonoOn β (closedSupport D.ω) → 0 ≤ β r → (A.withEntryFee e).IsSymmetricEq D β →
      (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i (β r) =
        thresholdPayment D (Fintype.card ι) r r →
      (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i r (β r) = 0 ∧
        ∀ x < r, ∀ b, 0 ≤ b →
          (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i x b < 0 := by
    intro A β hA hres hb hβ hβr heq hpay
    have hβm := aemeasurable_of_monotoneOn hβ.monotoneOn
    have hA' := withEntryFee_isMeasurable hA e
    have hres' : (A.withEntryFee e).reserve = 0 := hres
    have hP : ∀ x b, (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i x b =
        winChance (A.withEntryFee e).reserve (fun _ => D.law) (fun _ => β) i b * x -
          (A.withEntryFee e).interimPayment (fun _ => D.law) (fun _ => β) i b := by
      intro x b
      refine Format.interimPayoff_eq (fun _ => hβm) (Format.integrable_payment hA'
        (fun _ => hβm) i b (C := |b| + |e|) fun a ha => ?_) x
      rw [withEntryFee_payment]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (hb a i).1, ← ha]; exact (hb a i).2
      · rw [entryCost]; split_ifs
        · rw [abs_zero]; exact abs_nonneg e
        · exact le_rfl
    have h0 : (A.withEntryFee e).interimPayoff (fun _ => D.law) (fun _ => β) i r (β r) = 0 := by
      rw [hP, hpay, thresholdPayment_self, winChance_symmetric hβ i hrS (by rwa [hres'])]
      ring
    refine ⟨h0, fun x hx b hb0 => ?_⟩
    have h1 := (Format.isSymmetricEq_iff hA' hβm).1 heq i r hrS b
    rw [h0, hP] at h1
    rw [hP]
    have h2 : 0 ≤ winChance (A.withEntryFee e).reserve (fun _ => D.law) (fun _ => β) i b :=
      integral_nonneg fun y => winProb_nonneg _ _ _
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3, withEntryFee_interimPayment hA hb e hβm, entryCost,
        ite_eq_right (not_lt.2 hb0)]
      have h4 : 0 ≤ A.interimPayment (fun _ => D.law) (fun _ => β) i b :=
        integral_nonneg fun y => (hb _ i).1
      linarith
    · nlinarith
  obtain ⟨h1, h2⟩ := secondPrice_entryFee_eq (ι := ι) D hr.le
  obtain ⟨h3, h4⟩ := firstPrice_entryFee_eq (ι := ι) D hr.le
  obtain ⟨h5, h6⟩ := key (secondPrice_isMeasurable 0) rfl (fun b i => (payment_bounds b i).2)
    ((entryValueBid_strictMono hr.le).strictMonoOn _)
    (by rw [entryValueBid, ite_eq_right (lt_irrefl r)]; exact hr.le) h1 ((h2 i r hrS).1 le_rfl)
  obtain ⟨h7, h8⟩ := key (firstPrice_isMeasurable 0) rfl (fun b i => (payment_bounds b i).1)
    (entryFeeBid_strictMonoOn D hN hr.le) (entryFeeBid_nonneg D hr.le le_rfl) h3
    ((h4 i r hrS).1 le_rfl)
  exact ⟨h5, h7, fun x hx b hb => ⟨h6 x hx b hb, h8 x hx b hb⟩⟩

/-- **p. 24** (Krishna): "the exclusion effect of a reserve price can be replicated with an entry
fee, or vice versa". For every `e ≥ 0` there is exactly one `r ≥ 0` with `r G(r) = e`, so the
auctions with the entry fee `e` are those of `claim_2_y` for this `r`. If `e ≥ ω` this is `r = e`,
and almost surely nobody enters; if `e < ω` then `r < ω`. -/
theorem claim_2_z (D : ValueDist) (N : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (∃! r, 0 ≤ r ∧ r * D.F r ^ (N - 1) = e) ∧
      (D.ω ≤ e → e * D.F e ^ (N - 1) = e) ∧
      ∀ r, 0 ≤ r → r * D.F r ^ (N - 1) = e → (e : EReal) < D.ω → (r : EReal) < D.ω := by
  have hmono : StrictMonoOn (fun r => r * D.F r ^ (N - 1)) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 < b := ha0.trans_lt hab
    have h1 : D.F a ^ (N - 1) ≤ D.F b ^ (N - 1) :=
      pow_le_pow_left₀ (D.F_nonneg a) (D.F_mono hab.le) _
    have h2 : 0 < D.F b ^ (N - 1) := pow_pos (D.F_pos hb0) _
    change a * D.F a ^ (N - 1) < b * D.F b ^ (N - 1)
    calc a * D.F a ^ (N - 1) ≤ a * D.F b ^ (N - 1) := mul_le_mul_of_nonneg_left h1 ha0
      _ < b * D.F b ^ (N - 1) := mul_lt_mul_of_pos_right hab h2
  have hcont : Continuous fun r => r * D.F r ^ (N - 1) := continuous_id.mul (D.F_continuous.pow _)
  have htop : Tendsto (fun r => r * D.F r ^ (N - 1)) atTop atTop :=
    tendsto_id.atTop_mul_pos one_pos (by simpa using D.F_tendsto_atTop.pow (N - 1))
  refine ⟨?_, fun h => by rw [D.F_eq_one h, one_pow, mul_one], fun r hr hre h => ?_⟩
  · obtain ⟨R, hR1, hR2⟩ := ((htop.eventually_ge_atTop e).and (eventually_ge_atTop 0)).exists
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hR2 hcont.continuousOn
      (show e ∈ Set.Icc _ _ from ⟨by simpa using he, hR1⟩)
    exact ⟨r, ⟨hr.1, hre⟩, fun s hs => hmono.injOn hs.1 hr.1 (hs.2.trans hre.symm)⟩
  · by_contra h'
    rw [D.F_eq_one (not_lt.1 h'), one_pow, mul_one] at hre
    rw [hre] at h'
    exact h' h

end Krishna.PrivateValues
