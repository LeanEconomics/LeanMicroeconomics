/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEquilibriumExistence.DiscreteEquilibrium

/-!
# Limits of equilibria with discrete bids: payoffs

Krishna, *Auction Theory*, Appendix G, p. 303 ("Taking limits"). The book gives no proof of the
passage to the limit. This module and the next one contain it.

`IsGridLimit μ w ω T βn β` says that `βn n` is an equilibrium of the first-price auction with bids
in `B^{T n}`, where `T n → ∞`, and that `βn n` converges to `β` at every value.

The payoffs are not continuous, because in the limit there may be ties that do not occur in the
sequence. Let `capLe μ β i b` be the probability that all others bid at most `b`, which would be the
probability of winning if bidder `i` won all ties. Then

* `IsGridLimit.optimal`: `β_i(x)` maximizes `capLe μ β i b * (x - b)`;
* `IsGridLimit.tendsto_winChance`: along the sequence the probability of winning of bidder `i` with
  value `x` converges to `capLe μ β i (β_i(x))`. In the limit he wins all ties;
* `IsGridLimit.unique_winner`: as the probabilities of winning add up to one, there is almost surely
  only one highest bid under `β`.
-/

namespace Krishna.EquilibriumExistence

open Filter Topology MeasureTheory Krishna.Foundations Krishna.PrivateValues Krishna.Extensions

/-! ### Convergence of probabilities -/

/-- If almost every point is eventually in `A n` iff it is in `S`, the probabilities converge. -/
theorem tendsto_real_of_eventually_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {S : Set Ω} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hS : NullMeasurableSet S ν) (h : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, (y ∈ A n ↔ y ∈ S)) :
    Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real S)) := by
  have he : ∀ {B : Set Ω}, NullMeasurableSet B ν →
      ν.real B = ∫ y, B.indicator (fun _ => (1 : ℝ)) y ∂ν := fun hB => by
    rw [integral_indicator₀ hB, setIntegral_const, smul_eq_mul, mul_one]
  rw [he hS]
  simp only [fun n => he (hA n)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((integrable_const (1 : ℝ)).indicator₀ (hA n)).1) (integrable_const _)
    (fun n => Eventually.of_forall fun y => ?_) ?_
  · by_cases hy : y ∈ A n <;> simp [hy]
  · filter_upwards [h] with y hy
    refine tendsto_nhds_of_eventually_eq (hy.mono fun n hn => ?_)
    by_cases hyS : y ∈ S <;> simp [hn, hyS]

theorem eventually_real_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {S : Set Ω} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hS : NullMeasurableSet S ν) (h : ∀ᵐ y ∂ν, y ∉ S → ∀ᶠ n in atTop, y ∉ A n) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ν.real (A n) ≤ ν.real S + ε := by
  have h1 := tendsto_real_of_eventually_iff (A := fun n => S ∪ A n) (fun n => hS.union (hA n)) hS
    (h.mono fun y hy => by
      by_cases hyS : y ∈ S
      · exact Eventually.of_forall fun n => by simp [hyS]
      · exact (hy hyS).mono fun n hn => by simp [hyS, hn])
  filter_upwards [h1.eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
  exact (measureReal_mono Set.subset_union_right).trans hn.le

theorem eventually_le_real {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {A : ℕ → Set Ω} {S : Set Ω} (hA : ∀ n, NullMeasurableSet (A n) ν)
    (hS : NullMeasurableSet S ν) (h : ∀ᵐ y ∂ν, y ∈ S → ∀ᶠ n in atTop, y ∈ A n) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ν.real S - ε ≤ ν.real (A n) := by
  have h1 := tendsto_real_of_eventually_iff (A := fun n => S ∩ A n) (fun n => hS.inter (hA n)) hS
    (h.mono fun y hy => by
      by_cases hyS : y ∈ S
      · exact (hy hyS).mono fun n hn => by simp [hyS, hn]
      · exact Eventually.of_forall fun n => by simp [hyS])
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ hε)] with n hn
  exact hn.le.trans (measureReal_mono Set.inter_subset_right)

/-! ### The probability that all others bid at most `b` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that all bidders other than `i` bid at most `b`. -/
noncomputable def capLe (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) : ℝ :=
  (Measure.pi μ).real {y | ∀ j, j ≠ i → β j (y j) ≤ b}

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {β : ι → ℝ → ℝ}

omit [DecidableEq ι] in
theorem nullMeasurableSet_others {I : Set ℝ} (hI : MeasurableSet I)
    (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) :
    NullMeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ I} (Measure.pi μ) := by
  have : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ I} =
      ⋂ j, ⋂ _ : j ≠ i, (fun y : ι → ℝ => β j (y j)) ⁻¹' I := by ext y; simp
  rw [this]
  exact NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
    ((hβ j).comp_quasiMeasurePreserving
      (measurePreserving_eval μ j).quasiMeasurePreserving).nullMeasurableSet_preimage hI

theorem capLe_eq_prod (β : ι → ℝ → ℝ) (i : ι) (b : ℝ) :
    capLe μ β i b = ∏ j ∈ Finset.univ.erase i, (μ j).real {x | β j x ≤ b} := by
  have hset : {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ≤ b} =
      Set.univ.pi fun j => if j = i then Set.univ else {x | β j x ≤ b} := by
    ext y
    simp only [Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i <;> simp [hj]
  rw [capLe, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  rfl

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (μ i)] in
theorem capLe_nonneg (i : ι) (b : ℝ) : 0 ≤ capLe μ β i b := measureReal_nonneg

omit [DecidableEq ι] in
theorem capLe_le_one (i : ι) (b : ℝ) : capLe μ β i b ≤ 1 := measureReal_le_one

omit [DecidableEq ι] in
theorem capLe_mono (i : ι) : Monotone (capLe μ β i) := fun _ _ hbc =>
  measureReal_mono fun _ hy j hj => (hy j hj).trans hbc

omit [DecidableEq ι] in
/-- All others bid at most `b` with positive probability iff each of them does. -/
theorem capLe_pos_iff {i : ι} {b : ℝ} :
    0 < capLe μ β i b ↔ ∀ j, j ≠ i → 0 < (μ j).real {x | β j x ≤ b} := by
  classical
  rw [capLe_eq_prod]
  constructor
  · intro h j hj
    refine measureReal_nonneg.lt_of_ne fun h0 => h.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) h0.symm
  · intro h
    exact Finset.prod_pos fun j hj => h j (Finset.ne_of_mem_erase hj)

/-- A bid cannot win when somebody else bids more. -/
theorem winChance_le_capLe (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) (b : ℝ) :
    winChance 0 μ β i b ≤ capLe μ β i b := by
  have hm := nullMeasurableSet_others (I := Set.Iic b) measurableSet_Iic hβ i
  have h1 : capLe μ β i b = ∫ y, {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iic b}.indicator
      (fun _ => (1 : ℝ)) y ∂(Measure.pi μ) := by
    rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [h1]
  refine integral_mono (integrable_winProb hβ i b)
    ((integrable_const (1 : ℝ)).indicator₀ hm) fun y => ?_
  by_cases hy : ∀ j, j ≠ i → β j (y j) ≤ b
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iic b}
      from hy)]
    exact winProb_le_one _ _ _
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iic b}
      from hy)]
    push Not at hy
    obtain ⟨j, hj, hlt⟩ := hy
    refine (winProb_of_lt (j := j) ?_).le
    rwa [Function.update_self, Function.update_of_ne hj]

/-- A bid wins when all others bid less. -/
theorem lt_real_le_winChance (hβ : ∀ j, AEMeasurable (β j) (μ j)) (i : ι) {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi μ).real {y | ∀ j, j ≠ i → β j (y j) < b} ≤ winChance 0 μ β i b := by
  have hm := nullMeasurableSet_others (I := Set.Iio b) measurableSet_Iio hβ i
  have h1 : (Measure.pi μ).real {y | ∀ j, j ≠ i → β j (y j) < b} =
      ∫ y, {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iio b}.indicator
        (fun _ => (1 : ℝ)) y ∂(Measure.pi μ) := by
    rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [h1]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator₀ hm) (integrable_winProb hβ i b)
    fun y => ?_
  by_cases hy : ∀ j, j ≠ i → β j (y j) < b
  · rw [Set.indicator_of_mem (show y ∈ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iio b}
      from hy)]
    refine (winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => ?_).ge
    rw [Function.update_self, Function.update_of_ne hj]
    exact hy j hj
  · rw [Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ∈ Set.Iio b}
      from hy)]
    exact winProb_nonneg _ _ _

/-! ### Limits of equilibria -/

variable (μ) (w : ι → ℝ) in
/-- Krishna, p. 303: for every `n` the strategies `βn n` are an equilibrium of the first-price
auction with bids in `B^{T n}`, the number `T n` of steps goes to infinity, and `βn n → β` at every
value. The bid increment of the `n`-th auction is `ω / T n`, where `ω` is at least the highest
value of every bidder. -/
structure IsGridLimit (ω : ℝ) (T : ℕ → ℕ) (βn : ℕ → ι → ℝ → ℝ) (β : ι → ℝ → ℝ) : Prop where
  law : ∀ i, IsValueLaw (μ i) (w i)
  le : ∀ i, w i ≤ ω
  meas : ∀ n j, AEMeasurable (βn n j) (μ j)
  eq : ∀ n, IsDiscreteEq (firstPrice ι 0) μ (fun i => Set.Icc 0 (w i)) (gridBids ω (T n)) (βn n)
  steps : Tendsto T atTop atTop
  lim : ∀ i, ∀ x ∈ Set.Icc 0 (w i), Tendsto (fun n => βn n i x) atTop (𝓝 (β i x))

variable {w : ι → ℝ} {ω : ℝ} {T : ℕ → ℕ} {βn : ℕ → ι → ℝ → ℝ}

theorem IsValueLaw.width_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ}
    (h : IsValueLaw ν c) : 0 < c := by
  obtain ⟨x, hx⟩ := h.mem.exists
  exact hx.1.trans_le hx.2

namespace IsGridLimit

variable (h : IsGridLimit μ w ω T βn β)

include h

theorem omega_pos (i : ι) : 0 < ω := (h.law i).width_pos.trans_le (h.le i)

theorem bounds {i : ι} {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) : 0 ≤ β i x ∧ β i x ≤ x :=
  ⟨ge_of_tendsto' (h.lim i x hx) fun n =>
      (discreteEq_bounds h.law (h.omega_pos i).le (h.meas n) (h.eq n) hx).1,
    le_of_tendsto' (h.lim i x hx) fun n =>
      (discreteEq_bounds h.law (h.omega_pos i).le (h.meas n) (h.eq n) hx).2⟩

/-- **p. 303** (Krishna): the limits of the strategies are nondecreasing. -/
theorem monotoneOn (i : ι) : MonotoneOn (β i) (Set.Icc 0 (w i)) := fun x hx y hy hxy =>
  le_of_tendsto_of_tendsto' (h.lim i x hx) (h.lim i y hy) fun n =>
    proposition_G_1_nondecreasing h.law (h.omega_pos i).le (h.meas n) (h.eq n) i hx hy hxy

theorem aemeasurable (j : ι) : AEMeasurable (β j) (μ j) := by
  have h1 := aemeasurable_restrict_of_monotoneOn (μ := μ j) measurableSet_Icc (h.monotoneOn j)
  have h2 : ∀ᵐ x ∂(μ j), x ∈ Set.Icc 0 (w j) :=
    (h.law j).mem.mono fun x hx => ⟨hx.1.le, hx.2⟩
  rwa [Measure.restrict_eq_self_of_ae_mem h2] at h1

theorem ae_tendsto :
    ∀ᵐ y ∂(Measure.pi μ), ∀ j, Tendsto (fun n => βn n j (y j)) atTop (𝓝 (β j (y j))) := by
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ x ∂(μ j), Tendsto (fun n => βn n j x) atTop (𝓝 (β j x)) :=
    (h.law j).mem.mono fun x hx => h.lim j x ⟨hx.1.le, hx.2⟩
  exact ae_pi_of_ae h1

/-- Upper bound for the chances of winning along the sequence. -/
theorem winChance_upper (i : ι) {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 b)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, winChance 0 μ (βn n) i (c n) ≤ capLe μ β i b + ε := by
  have h1 := eventually_real_le (ν := Measure.pi μ)
    (A := fun n => {y | ∀ j, j ≠ i → βn n j (y j) ≤ c n})
    (S := {y | ∀ j, j ≠ i → β j (y j) ≤ b})
    (fun n => nullMeasurableSet_others (I := Set.Iic (c n)) measurableSet_Iic (h.meas n) i)
    (nullMeasurableSet_others (I := Set.Iic b) measurableSet_Iic h.aemeasurable i)
    (h.ae_tendsto.mono fun y hy hyS => by
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hyS
      obtain ⟨j, hj, hlt⟩ := hyS
      exact (hc.eventually_lt (hy j) hlt).mono fun n hn hA => absurd (hA j hj) (not_le.2 hn)) hε
  exact h1.mono fun n hn => (winChance_le_capLe (h.meas n) i _).trans hn

/-- Lower bound for the chances of winning along the sequence, for bids with a limit above `b`. -/
theorem winChance_lower (i : ι) {c : ℕ → ℝ} {b b' : ℝ} (hc : Tendsto c atTop (𝓝 b'))
    (hb : b < b') (hc0 : ∀ᶠ n in atTop, 0 ≤ c n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, capLe μ β i b - ε ≤ winChance 0 μ (βn n) i (c n) := by
  have h1 := eventually_le_real (ν := Measure.pi μ)
    (A := fun n => {y | ∀ j, j ≠ i → βn n j (y j) < c n})
    (S := {y | ∀ j, j ≠ i → β j (y j) ≤ b})
    (fun n => nullMeasurableSet_others (I := Set.Iio (c n)) measurableSet_Iio (h.meas n) i)
    (nullMeasurableSet_others (I := Set.Iic b) measurableSet_Iic h.aemeasurable i)
    (h.ae_tendsto.mono fun y hy hyS => by
      have h2 : ∀ᶠ n in atTop, ∀ j, j ≠ i → βn n j (y j) < c n := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = i
        · exact Eventually.of_forall fun n hn => absurd hj hn
        · exact ((hy j).eventually_lt hc ((hyS j hj).trans_lt hb)).mono fun n hn _ => hn
      exact h2) hε
  filter_upwards [h1, hc0] with n hn hn0
  exact hn.trans (lt_real_le_winChance (h.meas n) i hn0)

/-- Allowed bids of the sequence of auctions that converge to a given bid. -/
theorem exists_bids {i : ι} {b : ℝ} (hb : b ∈ Set.Icc 0 ω) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 b) ∧ ∀ᶠ n in atTop, 0 ≤ c n ∧ c n ∈ gridBids ω (T n) := by
  have hω := h.omega_pos i
  have hT : ∀ᶠ n in atTop, 0 < T n := h.steps.eventually_gt_atTop 0
  have hex : ∀ n, ∃ c, 0 < T n → c ∈ gridBids ω (T n) ∧ b ≤ c ∧ c ≤ b + ω / T n := fun n => by
    by_cases hn : 0 < T n
    · obtain ⟨c, hc⟩ := exists_gridBid hω hn hb
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose c hc using hex
  refine ⟨c, ?_, hT.mono fun n hn => ⟨hb.1.trans (hc n hn).2.1, (hc n hn).1⟩⟩
  have h1 : Tendsto (fun n => b + ω / (T n : ℝ)) atTop (𝓝 (b + 0)) :=
    tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat ω).comp h.steps)
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (hT.mono fun n hn => (hc n hn).2.1) (hT.mono fun n hn => (hc n hn).2.2)

/-- Optimality along the sequence, compared with bids that converge to `b' > b`. -/
theorem payoff_lower {i : ι} {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) {b b' : ℝ} (hb : 0 ≤ b)
    (hbb' : b < b') (hb' : b' < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 b') ∧ ∀ᶠ n in atTop,
      (capLe μ β i b - ε) * (x - c n) ≤
        winChance 0 μ (βn n) i (βn n i x) * (x - βn n i x) := by
  obtain ⟨c, hc, hc'⟩ := h.exists_bids (i := i) (b := b')
    ⟨hb.trans hbb'.le, hb'.le.trans (hx.2.trans (h.le i))⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hc', h.winChance_lower i hc hbb' (hc'.mono fun n hn => hn.1) hε,
    hc.eventually_lt_const hb'] with n hn1 hn2 hn3
  exact (mul_le_mul_of_nonneg_right hn2 (sub_nonneg.2 hn3.le)).trans
    (((isDiscreteEq_iff (h.meas n)).1 (h.eq n) i x hx).2 _ hn1.2)

/-- **The limiting strategies are optimal if every bidder wins all ties**: `β_i(x)` maximizes the
probability that all others bid at most `b`, times `x - b`. -/
theorem optimal {i : ι} {x : ℝ} (hx : x ∈ Set.Icc 0 (w i)) {b : ℝ} (hb : 0 ≤ b) :
    capLe μ β i b * (x - b) ≤ capLe μ β i (β i x) * (x - β i x) := by
  obtain ⟨h0, h1⟩ := h.bounds hx
  have hr : 0 ≤ capLe μ β i (β i x) * (x - β i x) :=
    mul_nonneg (capLe_nonneg i _) (sub_nonneg.2 h1)
  rcases le_or_gt x b with hxb | hxb
  · exact (mul_nonpos_of_nonneg_of_nonpos (capLe_nonneg i b) (sub_nonpos.2 hxb)).trans hr
  have key : ∀ ε, 0 < ε → b + ε < x →
      (capLe μ β i b - ε) * (x - (b + ε)) ≤ (capLe μ β i (β i x) + ε) * (x - β i x) := by
    intro ε hε hεx
    obtain ⟨c, hc, hc'⟩ := h.payoff_lower hx hb (lt_add_of_pos_right b hε) hεx hε
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.sub hc))
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.lim i x hx))) ?_
    filter_upwards [hc', h.winChance_upper i (h.lim i x hx) hε] with n hn1 hn2
    refine hn1.trans (mul_le_mul_of_nonneg_right hn2 (sub_nonneg.2 ?_))
    exact (discreteEq_bounds h.law (h.omega_pos i).le (h.meas n) (h.eq n) hx).2
  have hL : Tendsto (fun ε => (capLe μ β i b - ε) * (x - (b + ε))) (𝓝[>] 0)
      (𝓝 ((capLe μ β i b - 0) * (x - (b + 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun ε => (capLe μ β i (β i x) + ε) * (x - β i x)) (𝓝[>] 0)
      (𝓝 ((capLe μ β i (β i x) + 0) * (x - β i x))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hxb)] with ε hε
    exact key ε hε.1 (by linarith [hε.2]))
  simpa using h3

/-- Positive bids win with positive probability. -/
theorem capLe_pos (i : ι) {b : ℝ} (hb : 0 < b) : 0 < capLe μ β i b := by
  refine capLe_pos_iff.2 fun j _ => measureReal_nonneg.lt_of_ne fun h0 => ?_
  rw [eq_comm, measureReal_eq_zero_iff] at h0
  obtain ⟨x, hx, hx1, hx2⟩ := exists_mem_of_ae
    ((measure_eq_zero_iff_ae_notMem.1 h0).and (h.law j).mem) ((h.law j).low b hb)
  exact hx1 ((h.bounds ⟨hx2.1.le, hx2.2⟩).2.trans hx.2.le)

/-- At a positive value the limiting bid is below the value, and the limiting profit is positive. -/
theorem profit_pos {i : ι} {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) :
    0 < capLe μ β i (β i x) ∧ β i x < x := by
  have h1 := h.optimal ⟨hx.1.le, hx.2⟩ (half_pos hx.1).le
  have h2 := mul_pos (h.capLe_pos i (half_pos hx.1)) (sub_pos.2 (half_lt_self hx.1))
  have h3 := h2.trans_le h1
  have h4 := capLe_nonneg (μ := μ) (β := β) i (β i x)
  have h5 := (h.bounds ⟨hx.1.le, hx.2⟩).2
  refine ⟨h4.lt_of_ne fun h6 => ?_, h5.lt_of_ne fun h6 => ?_⟩
  · rw [← h6, zero_mul] at h3; exact lt_irrefl _ h3
  · rw [h6, sub_self, mul_zero] at h3; exact lt_irrefl _ h3

/-- **In the limit all ties are won**: the probability of winning in equilibrium converges to the
probability that all others bid at most `β_i(x)`. -/
theorem tendsto_winChance {i : ι} {x : ℝ} (hx : x ∈ Set.Ioc 0 (w i)) :
    Tendsto (fun n => winChance 0 μ (βn n) i (βn n i x)) atTop (𝓝 (capLe μ β i (β i x))) := by
  have hx' : x ∈ Set.Icc 0 (w i) := ⟨hx.1.le, hx.2⟩
  obtain ⟨-, hlt⟩ := h.profit_pos hx
  have h0 := (h.bounds hx').1
  set P := capLe μ β i (β i x) with hP
  rw [tendsto_order]
  constructor
  · intro a ha
    -- a small `ε` for which the bound along the sequence has a limit above `a`
    have h1 : Tendsto (fun ε => (P - ε) * (x - (β i x + ε)) - a * (x - β i x)) (𝓝[>] 0)
        (𝓝 ((P - 0) * (x - (β i x + 0)) - a * (x - β i x))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 : 0 < (P - 0) * (x - (β i x + 0)) - a * (x - β i x) := by
      have := mul_pos (sub_pos.2 ha) (sub_pos.2 hlt)
      linarith
    obtain ⟨ε, hε1, hε2⟩ :=
      ((h1.eventually_const_lt h2).and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
    obtain ⟨c, hc, hc'⟩ := h.payoff_lower hx' h0 (lt_add_of_pos_right (β i x) hε2.1)
      (by linarith [hε2.2]) hε2.1
    have h3 : Tendsto (fun n => (P - ε) * (x - c n) - a * (x - βn n i x)) atTop
        (𝓝 ((P - ε) * (x - (β i x + ε)) - a * (x - β i x))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hc)).sub
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (h.lim i x hx')))
    filter_upwards [h3.eventually_const_lt hε1, hc',
      (h.lim i x hx').eventually_lt_const hlt] with n hn1 hn2 hn3
    have h4 : 0 < (winChance 0 μ (βn n) i (βn n i x) - a) * (x - βn n i x) := by linarith
    exact sub_pos.1 (pos_of_mul_pos_left h4 (sub_pos.2 hn3).le)
  · intro a ha
    filter_upwards [h.winChance_upper i (h.lim i x hx') (half_pos (sub_pos.2 ha))] with n hn
    linarith

end IsGridLimit

/-! ### Only one bidder makes the highest bid -/

/-- An auxiliary auction in which a winner pays `1`: the expected payment is the probability of
winning. -/
def unitFormat (ι : Type*) : Format ι where
  reserve := 0
  payWin _ _ := 1
  payLose _ _ := 0

/-- An auxiliary auction in which a winner pays the number of highest bidders: the expected payment
is `1` for each highest bidder. -/
noncomputable def countFormat (ι : Type*) [Fintype ι] : Format ι where
  reserve := 0
  payWin b _ := (winners 0 b).card
  payLose _ _ := 0

omit [DecidableEq ι] in
theorem unitFormat_payment (b : ι → ℝ) (i : ι) : (unitFormat ι).payment b i = winProb 0 b i := by
  simp [Format.payment, unitFormat]

theorem countFormat_payment (b : ι → ℝ) (i : ι) :
    (countFormat ι).payment b i = if i ∈ winners 0 b then 1 else 0 := by
  by_cases h : i ∈ winners 0 b
  · have h1 : ((winners 0 b).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i, h⟩).ne'
    simp [Format.payment, countFormat, winProb_of_mem h, h, h1]
  · simp [Format.payment, countFormat, winProb_of_notMem h, h]

omit [Fintype ι] [DecidableEq ι] in
theorem unitFormat_isMeasurable : (unitFormat ι).IsMeasurable :=
  ⟨fun _ => measurable_const, fun _ => measurable_const⟩

omit [DecidableEq ι] in
theorem measurable_card_winners : Measurable fun b : ι → ℝ => ((winners 0 b).card : ℝ) := by
  classical
  have hs : ∀ j : ι, MeasurableSet {b : ι → ℝ | j ∈ winners 0 b} := by
    intro j
    have : {b : ι → ℝ | j ∈ winners 0 b} = {b | 0 ≤ b j} ∩ ⋂ k, {b : ι → ℝ | b k ≤ b j} := by
      ext b; simp [mem_winners]
    rw [this]
    exact (measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (MeasurableSet.iInter fun k =>
        measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j))
  have : (fun b : ι → ℝ => ((winners 0 b).card : ℝ)) =
      fun b => ∑ j, if j ∈ winners 0 b then (1 : ℝ) else 0 := by
    funext b; simp
  rw [this]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (hs j) measurable_const measurable_const

omit [DecidableEq ι] in
theorem countFormat_isMeasurable : (countFormat ι).IsMeasurable :=
  ⟨fun _ => measurable_card_winners, fun _ => measurable_const⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem countFormat_interimPayment (i : ι) {b : ℝ} (hb : 0 ≤ b)
    (hm : NullMeasurableSet {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ≤ b} (Measure.pi μ)) :
    (countFormat ι).interimPayment μ β i b = capLe μ β i b := by
  have h1 : ∀ y : ι → ℝ,
      (countFormat ι).payment (Function.update (fun j => β j (y j)) i b) i =
        {y : ι → ℝ | ∀ j, j ≠ i → β j (y j) ≤ b}.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    have h2 : i ∈ winners 0 (Function.update (fun j => β j (y j)) i b) ↔
        ∀ j, j ≠ i → β j (y j) ≤ b := by
      rw [mem_winners, Function.update_self]
      constructor
      · intro h j hj
        have := h.2 j
        rwa [Function.update_of_ne hj] at this
      · intro h
        refine ⟨hb, fun j => ?_⟩
        by_cases hj : j = i
        · rw [hj, Function.update_self]
        · rw [Function.update_of_ne hj]; exact h j hj
    rw [countFormat_payment, Set.indicator_apply]
    simp only [h2, Set.mem_ofPred_eq]
  unfold Format.interimPayment
  simp only [h1]
  rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one, capLe]

/-- **There is almost surely only one highest bid in the limit.** The probabilities of winning add
up to one along the sequence. In the limit they are the probabilities of making the highest bid,
and these add up to the expected number of highest bids. -/
theorem IsGridLimit.unique_winner [Nonempty ι] (h : IsGridLimit μ w ω T βn β) :
    ∀ᵐ y ∂(Measure.pi μ), (winners 0 fun j => β j (y j)).card = 1 := by
  have hω := (h.omega_pos (Classical.arbitrary ι)).le
  have hmem : ∀ᵐ y ∂(Measure.pi μ), ∀ j, y j ∈ Set.Ioc 0 (w j) :=
    ae_all_iff.2 fun j => ae_pi_of_ae (h.law j).mem
  -- along the sequence
  have hb : ∀ {γ : ι → ℝ → ℝ}, (∀ j, AEMeasurable (γ j) (μ j)) → ∀ i,
      Integrable (fun y : ι → ℝ => (unitFormat ι).payment (fun j => γ j (y j)) i)
        (Measure.pi μ) := fun hγ i => by
    refine Integrable.of_bound ((unitFormat_isMeasurable.payment i).comp_aemeasurable
      (aemeasurable_allBids hγ)).aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [unitFormat_payment, Real.norm_eq_abs, abs_of_nonneg (winProb_nonneg _ _ _)]
    exact winProb_le_one _ _ _
  have hseq : ∀ n, ∑ i, ∫ x, winChance 0 μ (βn n) i (βn n i x) ∂(μ i) = 1 := by
    intro n
    have h1 : ∀ i, ∫ x, winChance 0 μ (βn n) i (βn n i x) ∂(μ i) =
        ∫ y, winProb 0 (fun j => βn n j (y j)) i ∂(Measure.pi μ) := fun i => by
      have h2 := (Format.integral_payment_eq unitFormat_isMeasurable (h.meas n) i
        (hb (h.meas n) i)).2
      simp only [Format.interimPayment, unitFormat_payment] at h2
      exact h2.symm
    simp only [h1]
    rw [← integral_finsetSum _ fun i _ => by
      simpa only [unitFormat_payment] using hb (h.meas n) i]
    have h3 : (fun y : ι → ℝ => ∑ i, winProb 0 (fun j => βn n j (y j)) i) =ᵐ[Measure.pi μ]
        fun _ => 1 := by
      filter_upwards [hmem] with y hy
      refine sum_winProb ⟨Classical.arbitrary ι, ?_⟩
      exact (discreteEq_bounds h.law hω (h.meas n) (h.eq n)
        ⟨(hy _).1.le, (hy _).2⟩).1
    rw [integral_congr_ae h3]
    simp
  have hlim : ∀ i, Tendsto (fun n => ∫ x, winChance 0 μ (βn n) i (βn n i x) ∂(μ i)) atTop
      (𝓝 (∫ x, capLe μ β i (β i x) ∂(μ i))) := by
    intro i
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun x => ?_)
      ((h.law i).mem.mono fun x hx => h.tendsto_winChance hx)
    · have h2 := (Format.integral_payment_eq unitFormat_isMeasurable (h.meas n) i
        (hb (h.meas n) i)).1
      simp only [Format.interimPayment, unitFormat_payment] at h2
      exact h2.1
    · rw [Real.norm_eq_abs, abs_of_nonneg (winChance_nonneg _ _)]
      exact winChance_le_one (h.meas n) _ _
  have hsum : ∑ i, ∫ x, capLe μ β i (β i x) ∂(μ i) = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hlim i)
      (by simp only [hseq]; exact tendsto_const_nhds)
  -- in the limit
  have hc : ∀ i, Integrable (fun y : ι → ℝ => (countFormat ι).payment (fun j => β j (y j)) i)
      (Measure.pi μ) := fun i => by
    refine Integrable.of_bound ((countFormat_isMeasurable.payment i).comp_aemeasurable
      (aemeasurable_allBids h.aemeasurable)).aestronglyMeasurable 1
      (Eventually.of_forall fun y => ?_)
    rw [countFormat_payment]
    split_ifs <;> simp
  have h4 : ∀ i, ∫ x, capLe μ β i (β i x) ∂(μ i) =
      ∫ y, (countFormat ι).payment (fun j => β j (y j)) i ∂(Measure.pi μ) := fun i => by
    rw [(Format.integral_payment_eq countFormat_isMeasurable h.aemeasurable i (hc i)).2]
    refine integral_congr_ae ((h.law i).mem.mono fun x hx => ?_)
    exact (countFormat_interimPayment i (h.bounds ⟨hx.1.le, hx.2⟩).1
      (nullMeasurableSet_others (I := Set.Iic (β i x)) measurableSet_Iic h.aemeasurable i)).symm
  simp only [h4] at hsum
  rw [← integral_finsetSum _ fun i _ => hc i] at hsum
  have h5 : ∀ y : ι → ℝ, ∑ i, (countFormat ι).payment (fun j => β j (y j)) i =
      ((winners 0 fun j => β j (y j)).card : ℝ) := fun y => by
    simp [countFormat_payment]
  have hint : Integrable (fun y : ι → ℝ => ((winners 0 fun j => β j (y j)).card : ℝ))
      (Measure.pi μ) := by
    have := integrable_finsetSum Finset.univ fun i _ => hc i
    simpa only [h5] using this
  simp only [h5] at hsum
  have hge : ∀ᵐ y ∂(Measure.pi μ), (1 : ℝ) ≤ (winners 0 fun j => β j (y j)).card := by
    filter_upwards [hmem] with y hy
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => β j (y j)
    have : i ∈ winners 0 fun j => β j (y j) :=
      mem_winners.2 ⟨(h.bounds ⟨(hy i).1.le, (hy i).2⟩).1, hi⟩
    exact_mod_cast Finset.card_pos.2 ⟨i, this⟩
  have h6 : ∫ y, (((winners 0 fun j => β j (y j)).card : ℝ) - 1) ∂(Measure.pi μ) = 0 := by
    rw [integral_sub hint (integrable_const _), hsum]
    simp
  have h7 := (integral_eq_zero_iff_of_nonneg_ae (hge.mono fun y hy => sub_nonneg.2 hy)
    (hint.sub (integrable_const _))).1 h6
  filter_upwards [h7] with y hy
  have : (((winners 0 fun j => β j (y j)).card : ℝ)) = 1 := sub_eq_zero.1 hy
  exact_mod_cast this

end Krishna.EquilibriumExistence
