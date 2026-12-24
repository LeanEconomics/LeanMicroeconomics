/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultiunitPrivate.EnglishInformation
import KrishnaMultiunitPrivate.EnglishTwoUnits
import KrishnaMultiunitPrivate.FirstUnitBids
import KrishnaMultiunitPrivate.LearningExample

/-!
# A uniform-price equilibrium that no English auction equilibrium reproduces

Krishna, *Auction Theory*, pp. 186-187: every equilibrium of a sealed-bid auction is said to be
outcome equivalent to an equilibrium of the corresponding open auction (with a remark on p. 180 that
with private values the information released by the open auction is irrelevant).

`claim_13_english_equivalence_printed_false` refutes this for the uniform-price and the English
auction: in the symmetric undominated equilibrium `kindBid` of `LearningExample`, no profile of
strategies of the English auction that has the same outcomes for almost all types is an equilibrium.

The reason: two bidders of the kinds `0` and `1` get one unit each at the price `0`. Hence one of
the bidders, say `j`, gives up a unit at once if he is of such a kind, and only then. If his
opponent is of kind `3`, he learns this. Against kind `1` he would rather give up a unit at the
price `1` than, as in the uniform-price auction, at the price `3`; and this does not cost anything
against kind `0`, who gives up at a price below `1`. In the sealed-bid auction the second bid `3` is
needed against kind `2`, but this kind has been ruled out.
-/

namespace Krishna.MultiunitPrivate

open MeasureTheory Krishna.Foundations

/-! ### Two independent types -/

theorem fin_two_add (j : Fin 2) : j + 1 + 1 = j ∧ j + 1 ≠ j := by
  revert j
  decide

theorem ae_two_types {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A : (Fin 2 → X) → Prop} (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => μ), A x) (i : Fin 2) :
    ∀ᵐ t ∂μ, ∀ᵐ y ∂μ, ∀ x, x i = t → x (i + 1) = y → A x := by
  have h1 := (measurePreserving_piFinTwo fun _ : Fin 2 => μ).symm.quasiMeasurePreserving.ae h
  have h2 : ∀ (z : X × X) (x : Fin 2 → X), x 0 = z.1 → x 1 = z.2 →
      (MeasurableEquiv.piFinTwo fun _ : Fin 2 => X).symm z = x := fun z x h3 h4 => by
    rw [MeasurableEquiv.symm_apply_eq]
    exact Prod.ext h3.symm h4.symm
  fin_cases i
  · filter_upwards [Measure.ae_ae_of_ae_prod h1] with t ht
    filter_upwards [ht] with y hy x hx hx'
    exact h2 (t, y) x hx hx' ▸ hy
  · have h3 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h1
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with t ht
    filter_upwards [ht] with y hy x hx hx'
    exact h2 (y, t) x hx' hx ▸ hy

/-- If a payoff is almost surely a function of the rival's type, the interim expected payoff is the
expectation of this function. -/
theorem integral_post_two {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : (Fin 2 → X) → ℝ} {g : X → ℝ} (hg : Measurable g)
    (i : Fin 2) (t : X) (h : ∀ᵐ y ∂μ, ∀ x, x i = t → x (i + 1) = y → F x = g y) :
    ∫ x, F x ∂((SignalStructure.indep fun _ : Fin 2 => μ).post i t) = ∫ y, g y ∂μ := by
  have hne := (fin_two_add i).2
  have hm : MeasurePreserving (fun x : Fin 2 → X => x (i + 1))
      ((SignalStructure.indep fun _ : Fin 2 => μ).post i t) μ := by
    refine ⟨measurable_pi_apply _, ?_⟩
    change ((Measure.pi fun _ : Fin 2 => μ).map fun x => Function.update x i t).map _ = μ
    rw [Measure.map_map (measurable_pi_apply _) measurable_update_left]
    have h1 : ((fun x : Fin 2 → X => x (i + 1)) ∘ fun x => Function.update x i t) =
        Function.eval (i + 1) := funext fun x => Function.update_of_ne hne _ _
    rw [h1]
    exact (measurePreserving_eval (fun _ : Fin 2 => μ) (i + 1)).map_eq
  have h2 : ∀ᵐ x ∂((SignalStructure.indep fun _ : Fin 2 => μ).post i t), F x = g (x (i + 1)) := by
    filter_upwards [((SignalStructure.indep fun _ : Fin 2 => μ).post_spec i).own t,
      hm.quasiMeasurePreserving.ae h] with x h3 h4
    exact h4 x h3 rfl
  rw [integral_congr_ae h2]
  have h3 := integral_map (μ := (SignalStructure.indep fun _ : Fin 2 => μ).post i t)
    hm.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [← h3, hm.map_eq]

/-! ### Outcomes of the uniform-price auction -/

/-- Two units, two bidders: the outcome if bidder `i` wins both units, and if each gets one. -/
theorem uniform_two_outcome {b : Fin 2 → Fin 2 → ℝ} (hb : ∀ k, Antitone (b k)) (i : Fin 2)
    {T : Finset (Fin 2 × Fin 2)} (hT : IsWinning b T) :
    (b (i + 1) 0 < b i 1 → units T i = 2 ∧ clearingPrice b = b (i + 1) 0) ∧
      (b i 1 < b (i + 1) 0 → b (i + 1) 1 < b i 0 →
        units T i = 1 ∧ clearingPrice b = max (b i 1) (b (i + 1) 1)) := by
  have hc : ∀ k, competing b i k = b (i + 1) k :=
    competing_of_two hb (fin_two_add i).2 (by clear hT; revert i; decide)
  constructor
  · intro h
    have h1 : units T i = 2 := (claim_12_units_iff b hb i le_rfl).2 ⟨fun k hk => by
      obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [hc]; exact h, fun k hk => absurd hk k.2.ne⟩ T hT
    exact ⟨h1, ((claim_12_price_a hb hT (i := i) (k := 1) (by simpa using h1)).2 rfl).trans (hc _)⟩
  · intro h h'
    have h1 : units T i = 1 := (claim_12_units_iff b hb i one_le_two).2 ⟨fun k hk => by
      obtain rfl : k = 0 := Fin.ext (by simpa using hk)
      rw [hc]; exact h', fun k hk => by
        obtain rfl : k = 1 := Fin.ext (by simpa using hk)
        rw [hc]; exact h⟩ T hT
    refine ⟨h1, ((claim_12_price_a hb hT (i := i) (k := 0) (by simpa using h1)).1 1 rfl).trans ?_⟩
    rw [hc]; rfl

/-- The outcome of the English auction, if it is the same as in the uniform-price auction and
the latter does not depend on the tie-breaking. -/
theorem SameOutcome.payoff {ρ : Fin 2 → ClockStrategy (Fin 2) 2} {b : Fin 2 → Fin 2 → ℝ}
    (h : SameOutcome ρ b) {i : Fin 2} {n : ℕ} {p : ℝ}
    (hT : ∀ T, IsWinning b T → units T i = n ∧ clearingPrice b = p) :
    endPrice ρ = p ∧ (∀ S ∈ ascendingSales ρ, units S i = n) ∧
      ∀ v : ℕ → ℝ, englishPayoff ρ i v = v n - n * p := by
  have h1 : endPrice ρ = p := by
    obtain ⟨T, hT'⟩ := exists_isWinning b
    exact h.1.trans (hT T hT').2
  have h2 : ∀ S ∈ ascendingSales ρ, units S i = n := fun S hS => by
    obtain ⟨T, hT1, hT2⟩ := h.2 S hS
    rw [hT2 i, (hT T hT1).1]
  exact ⟨h1, h2, fun v => saleAverage_eq (ascendingSales_nonempty (by norm_num) ρ) fun S hS => by
    rw [h2 S hS, h1]⟩

/-- The profile of bids at given types. -/
noncomputable def kindBids (x : Fin 2 → KindType) : Fin 2 → Fin 2 → ℝ := fun k => (kindBid (x k)).1

theorem kindBids_antitone (x : Fin 2 → KindType) (k : Fin 2) : Antitone (kindBids x k) :=
  (kindBid (x k)).2.1

/-- The outcomes for a bidder of kind `3`. -/
theorem kind_three_outcome {x : Fin 2 → KindType} {i : Fin 2} {u : unitInterval}
    (hi : x i = (3, u)) {y : KindType} (hy : x (i + 1) = y) (hy1 : (y.2 : ℝ) < 1)
    {T : Finset (Fin 2 × Fin 2)} (hT : IsWinning (kindBids x) T) :
    units T i = ![2, 1, 2, 1] y.1 ∧
      clearingPrice (kindBids x) = ![(y.2 : ℝ), 3, 2 + y.2, 3] y.1 := by
  obtain ⟨h1, h2⟩ := uniform_two_outcome (kindBids_antitone x) i hT
  have e0 : kindBids x i 0 = 10 := by rw [kindBids, hi]; rfl
  have e1 : kindBids x i 1 = 3 := by rw [kindBids, hi]; rfl
  have f0 : kindBids x (i + 1) 0 = kindFirst y := by rw [kindBids, hy]; rfl
  have f1 : kindBids x (i + 1) 1 = kindSecond y.1 := by rw [kindBids, hy]; rfl
  rw [e1, f0] at h1 h2
  rw [e0, f1] at h2
  obtain ⟨k, v⟩ := y
  change (v : ℝ) < 1 at hy1
  fin_cases k
  · exact h1 (show (v : ℝ) < 3 by linarith)
  · have h3 := h2 (show (3 : ℝ) < 10 by norm_num) (show (0 : ℝ) < 10 by norm_num)
    exact ⟨h3.1, h3.2.trans (max_eq_left (show (0 : ℝ) ≤ 3 by norm_num))⟩
  · exact h1 (show 2 + (v : ℝ) < 3 by linarith)
  · have h3 := h2 (show (3 : ℝ) < 10 by norm_num) (show (3 : ℝ) < 10 by norm_num)
    exact ⟨h3.1, h3.2.trans (max_self 3)⟩

/-- Two bidders with a demand for one unit get one unit each at the price `0`. -/
theorem kind_single_price {x : Fin 2 → KindType} {T : Finset (Fin 2 × Fin 2)}
    (hT : IsWinning (kindBids x) T) (hx : ∀ i, ((x i).1 = 0 ∨ (x i).1 = 1) ∧ 0 < ((x i).2 : ℝ)) :
    clearingPrice (kindBids x) = 0 := by
  have h1 : ∀ i, 0 < kindBids x i 0 ∧ kindBids x i 1 = 0 := fun i => by
    have h0 := hx i
    change 0 < kindFirst (x i) ∧ kindSecond (x i).1 = 0
    generalize x i = z at h0
    obtain ⟨k, v⟩ := z
    obtain ⟨rfl | rfl, h2⟩ : (k = 0 ∨ k = 1) ∧ 0 < (v : ℝ) := h0
    · exact ⟨h2, rfl⟩
    · exact ⟨show (0 : ℝ) < 10 by norm_num, rfl⟩
  have h2 := ((uniform_two_outcome (kindBids_antitone x) 0 hT).2 ((h1 0).2.trans_lt (h1 1).1)
    ((h1 1).2.trans_lt (h1 0).1)).2
  rw [h2, (h1 0).2]
  exact (congrArg _ (h1 1).2).trans (max_self 0)

/-- A bidder of the kinds `2` and `3` gets both units if his opponent is of kind `0`. -/
theorem kind_large_outcome {x : Fin 2 → KindType} {j : Fin 2} {u : unitInterval}
    (hj : (x j).1 = 2 ∨ (x j).1 = 3) (hy : x (j + 1) = (0, u)) (hu : (u : ℝ) < 1)
    {T : Finset (Fin 2 × Fin 2)} (hT : IsWinning (kindBids x) T) :
    units T j = 2 ∧ clearingPrice (kindBids x) = u := by
  have f0 : kindBids x (j + 1) 0 = u := by rw [kindBids, hy]; rfl
  have e1 : 1 ≤ kindBids x j 1 := by
    change 1 ≤ kindSecond (x j).1
    rcases hj with h | h <;> rw [h]
    · exact le_rfl
    · exact (by norm_num : (1 : ℝ) ≤ 3)
  have h := (uniform_two_outcome (kindBids_antitone x) j hT).1
  rw [f0] at h
  exact h (hu.trans_le e1)

/-! ### The English auction -/

/-- The payoff of a bidder of kind `3` as a function of the type of his opponent: in the
uniform-price equilibrium. -/
noncomputable def kindPayoff (y : KindType) : ℝ :=
  ![18 - 2 * (y.2 : ℝ), 7, 14 - 2 * (y.2 : ℝ), 7] y.1

/-- The gain from using the information. -/
noncomputable def kindLearning (y : KindType) : ℝ := ![0, 2, 0, 0] y.1

theorem measurable_kindPayoff : Measurable kindPayoff :=
  measurable_from_prod_countable_right fun k => by
    fin_cases k <;> simp only [kindPayoff] <;> dsimp <;> fun_prop

theorem measurable_kindLearning : Measurable kindLearning :=
  (measurable_of_finite fun k : Fin 4 => (![0, 2, 0, 0] k : ℝ)).comp measurable_fst

theorem integral_kindLearning : ∫ y, (kindPayoff y + kindLearning y) ∂kindLaw =
    ∫ y, kindPayoff y ∂kindLaw + 1 / 2 := by
  have := isProbabilityMeasure_kindLaw
  have h1 : Integrable kindPayoff kindLaw := by
    refine Integrable.of_bound measurable_kindPayoff.aestronglyMeasurable 18
      (Filter.Eventually.of_forall fun ⟨k, u, hu0, hu1⟩ => ?_)
    rw [Real.norm_eq_abs, abs_le]
    fin_cases k
    · change -18 ≤ 18 - 2 * u ∧ 18 - 2 * u ≤ 18
      constructor <;> linarith
    · change (-18 : ℝ) ≤ 7 ∧ (7 : ℝ) ≤ 18
      norm_num
    · change -18 ≤ 14 - 2 * u ∧ 14 - 2 * u ≤ 18
      constructor <;> linarith
    · change (-18 : ℝ) ≤ 7 ∧ (7 : ℝ) ≤ 18
      norm_num
  have h2 : Integrable kindLearning kindLaw := by
    refine Integrable.of_bound measurable_kindLearning.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun ⟨k, u⟩ => ?_)
    fin_cases k <;> simp [kindLearning]
  rw [integral_add h1 h2, integral_kindLaw h2, Fin.sum_univ_four]
  simp only [kindLearning]
  simp
  norm_num

open Classical in
/-- The deviation: if bidder `j` has given up exactly one unit at the price `0`, plan to give up a
unit at the price `1`. -/
noncomputable def learningStrategy (j : Fin 2) (s : ClockStrategy (Fin 2) 2) :
    ClockStrategy (Fin 2) 2 := fun z =>
  if z = oneClosed j then pairBid 1000 1 (by norm_num) zero_le_one else s z

theorem ae_kind_interior : ∀ᵐ y ∂kindLaw, 0 < (y.2 : ℝ) ∧ (y.2 : ℝ) < 1 := by
  refine ae_kindLaw.2 fun k => ?_
  have hne : ∀ z : unitInterval, ∀ᵐ u : unitInterval, u ≠ z := fun z =>
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton z)
  filter_upwards [hne 0, hne 1] with u h0 h1
  exact ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩

/-- The payoffs of a bidder of kind `3` whose opponent `j` gives up a unit at the start if and only
if he is of the kinds `0` and `1`. -/
theorem kind_three_payoffs {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2} {j : Fin 2}
    {u : unitInterval} {y : KindType} {x : Fin 2 → KindType} (hx : x (j + 1) = (3, u))
    (hxj : x j = y) (hS : SameOutcome (playAt σ x) (kindBids x))
    (hy : 0 < (y.2 : ℝ) ∧ (y.2 : ℝ) < 1)
    (h01 : y.1 = 0 ∨ y.1 = 1 → (σ j y (clockStart (Fin 2) 2 0)).1 1 = 0)
    (h23 : y.1 = 2 ∨ y.1 = 3 → (σ j y (clockStart (Fin 2) 2 0)).1 1 ≠ 0) :
    englishPayoff (playAt σ x) (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff y ∧
      englishPayoff (Function.update (playAt σ x) (j + 1) (learningStrategy j (σ (j + 1) (3, u))))
        (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff y + kindLearning y := by
  obtain ⟨hjj, hne⟩ := fin_two_add j
  set ρ := playAt σ x with hρ
  set ρ' := Function.update ρ (j + 1) (learningStrategy j (σ (j + 1) (3, u))) with hρ'
  have r1 : ρ j = σ j y := by rw [hρ, playAt, hxj]
  have r2 : ρ (j + 1) = σ (j + 1) (3, u) := by rw [hρ, playAt, hx]
  have r3 : ρ' j = ρ j := Function.update_of_ne hne.symm _ _
  have r4 : ρ' (j + 1) = learningStrategy j (σ (j + 1) (3, u)) := Function.update_self _ _ _
  have r5 : ∀ z, z ≠ oneClosed j → ∀ k, ρ' k z = ρ k z := fun z hz k => by
    by_cases hk : k = j + 1
    · rw [hk, r4, r2]
      simp only [learningStrategy, hz, ↓reduceIte]
    · rw [hρ', Function.update_of_ne hk]
  obtain ⟨v1, v2⟩ : totalValue (kindValue (3, u)).1 1 = 10 ∧
      totalValue (kindValue (3, u)).1 2 = 18 := by
    have h := totalValue_pair _ _ (kind_bounds (3, u)).2.2.1
      ((kind_bounds (3, u)).2.1.trans (kind_bounds (3, u)).2.2.2.1)
    exact ⟨h.2.1, h.2.2.trans (show (10 : ℝ) + 8 = 18 by norm_num)⟩
  obtain ⟨p1, p2, p3⟩ := hS.payoff (i := j + 1) fun T hT =>
    kind_three_outcome hx (hjj.symm ▸ hxj) hy.2 hT
  have hpay := p3 (totalValue (kindValue (3, u)).1)
  have hne' : (ascendingSales ρ').Nonempty := ascendingSales_nonempty (by norm_num) ρ'
  have hzero : ∀ {n : ℕ}, (∀ S ∈ ascendingSales ρ, units S (j + 1) = n) →
      ∀ S ∈ ascendingSales ρ, units S j = 2 - n := fun h S hS' => by
    have h1 := sum_units S
    rw [(mem_ascendingSales.1 hS').1, Fin.sum_univ_two] at h1
    have h2 := h S hS'
    have h3 : units S j + units S (j + 1) = 2 := by
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h4 | h4
      · rw [h4]; exact h1
      · rw [h4]; exact (add_comm _ _).trans h1
    omega
  have hfirst : (y.1 = 0 ∨ y.1 = 1) → 0 < endPrice ρ →
      ascendingPath ρ 1 = oneClosed j ∧ ascendingPath ρ' 1 = oneClosed j := fun h hp => by
    have h1 := path_one_of_closed (r1 ▸ h01 h) hp
    exact ⟨h1, (path_one_congr fun k => r5 _ (oneClosed_ne_start j) k).trans h1⟩
  have hsame : (y.1 = 2 ∨ y.1 = 3) → ∀ v, englishPayoff ρ' (j + 1) v = englishPayoff ρ (j + 1) v :=
    fun h v => by
      obtain ⟨h1, h2⟩ := ascending_congr (ρ := ρ) (ρ' := ρ') fun t k =>
        r5 _ (path_ne_oneClosed (r1 ▸ h23 h) t) k
      rw [englishPayoff, englishPayoff, h1, h2]
  have q0 : (ρ' (j + 1) (oneClosed j)).1 0 = 1000 ∧ (ρ' (j + 1) (oneClosed j)).1 1 = 1 := by
    rw [r4]
    simp only [learningStrategy, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  obtain ⟨k, v⟩ := y
  fin_cases k
  · change endPrice ρ = v at p1
    change ∀ S ∈ ascendingSales ρ, units S (j + 1) = 2 at p2
    change _ = totalValue _ 2 - ((2 : ℕ) : ℝ) * (v : ℝ) at hpay
    rw [v2] at hpay
    obtain ⟨a1, a2⟩ := hfirst (Or.inl rfl) (p1 ▸ hy.1)
    obtain ⟨S, hS'⟩ := ascendingSales_nonempty (K := 2) (by norm_num) ρ
    have b1 := ((plan_of_oneClosed a1).2 ⟨S, hS', hzero p2 S hS'⟩).trans p1
    have b2 := (outcome_of_oneClosed a2 q0.1 q0.2).1 (by rw [r3, b1]; exact hy.2)
    rw [r3, b1] at b2
    refine ⟨hpay.trans (by push_cast; rfl), ?_⟩
    rw [englishPayoff, saleAverage_eq (a := 18 - 2 * (v : ℝ)) hne' fun S hS => by
      rw [b2.2 S hS, b2.1, v2]; push_cast; rfl]
    exact (add_zero _).symm
  · change endPrice ρ = 3 at p1
    change _ = totalValue _ 1 - ((1 : ℕ) : ℝ) * 3 at hpay
    rw [v1] at hpay
    obtain ⟨a1, a2⟩ := hfirst (Or.inr rfl) (by rw [p1]; norm_num)
    have b1 := (plan_of_oneClosed a1).1
    rw [p1] at b1
    have b2 := (outcome_of_oneClosed a2 q0.1 q0.2).2 (by rw [r3]; linarith)
    refine ⟨hpay.trans (show (10 : ℝ) - ((1 : ℕ) : ℝ) * 3 = 7 by norm_num), ?_⟩
    rw [englishPayoff, saleAverage_eq (a := 9) hne' fun S hS => by
      rw [b2.2 S hS, b2.1, v1]; norm_num]
    exact (by norm_num : (9 : ℝ) = 7 + 2)
  · change _ = totalValue _ 2 - ((2 : ℕ) : ℝ) * (2 + (v : ℝ)) at hpay
    rw [v2] at hpay
    have h1 : englishPayoff ρ (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff (2, v) :=
      hpay.trans (show 18 - ((2 : ℕ) : ℝ) * (2 + (v : ℝ)) = 14 - 2 * (v : ℝ) by push_cast; ring)
    exact ⟨h1, ((hsame (Or.inl rfl) _).trans h1).trans (add_zero _).symm⟩
  · change _ = totalValue _ 1 - ((1 : ℕ) : ℝ) * 3 at hpay
    rw [v1] at hpay
    have h1 : englishPayoff ρ (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff (3, v) :=
      hpay.trans (show (10 : ℝ) - ((1 : ℕ) : ℝ) * 3 = 7 by norm_num)
    exact ⟨h1, ((hsame (Or.inr rfl) _).trans h1).trans (add_zero _).symm⟩

/-- If the outcomes are those of the uniform-price equilibrium, one of the bidders gives up a unit
at the start whenever he is of the kinds `0` and `1`. -/
theorem exists_early_bidder {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2}
    (hS : ∀ᵐ t ∂kindLaw, ∀ᵐ y ∂kindLaw, ∀ x : Fin 2 → KindType, x 0 = t → x (0 + 1) = y →
      SameOutcome (playAt σ x) (kindBids x)) :
    ∃ j, ∀ᵐ y ∂kindLaw, y.1 = 0 ∨ y.1 = 1 → (σ j y (clockStart (Fin 2) 2 0)).1 1 = 0 := by
  by_cases h : ∀ᵐ y ∂kindLaw, y.1 = 0 ∨ y.1 = 1 → (σ 1 y (clockStart (Fin 2) 2 0)).1 1 = 0
  · exact ⟨1, h⟩
  refine ⟨0, ?_⟩
  filter_upwards [hS, ae_kind_interior] with t ht htu ht1
  by_contra h1
  refine h ?_
  filter_upwards [ht, ae_kind_interior] with y hy hyu hy1
  have h2 := hy ![t, y] rfl rfl
  obtain ⟨T, hT⟩ := exists_isWinning (kindBids ![t, y])
  have h3 := kind_single_price hT (Fin.forall_fin_two.2 ⟨⟨ht1, htu.1⟩, ⟨hy1, hyu.1⟩⟩)
  obtain ⟨j, hj⟩ := exists_closed_at_start (h2.1.trans h3)
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with h4 | h4 <;> subst h4
  · exact absurd hj h1
  · exact hj

/-- Bidders of the kinds `2` and `3` do not give up a unit at the start. -/
theorem ae_no_early_exit {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2} {j : Fin 2}
    (hS : ∀ᵐ t ∂kindLaw, ∀ᵐ y ∂kindLaw, ∀ x : Fin 2 → KindType, x j = t → x (j + 1) = y →
      SameOutcome (playAt σ x) (kindBids x)) :
    ∀ᵐ t ∂kindLaw, t.1 = 2 ∨ t.1 = 3 → (σ j t (clockStart (Fin 2) 2 0)).1 1 ≠ 0 := by
  filter_upwards [hS] with t ht ht1 h0
  obtain ⟨u, hu, hu0, hu1⟩ := (ae_kindLaw.1 (ht.and ae_kind_interior) 0).exists
  set x : Fin 2 → KindType := Function.update (fun _ => (0, u)) j t with hx
  have h1 : x j = t := Function.update_self _ _ _
  have h2 : x (j + 1) = (0, u) := Function.update_of_ne (fin_two_add j).2 _ _
  have h3 := hu x h1 h2
  obtain ⟨p1, p2, -⟩ := h3.payoff (i := j) fun T hT =>
    kind_large_outcome (h1.symm ▸ ht1) h2 hu1 hT
  obtain ⟨S, hS'⟩ := ascendingSales_nonempty (K := 2) (by norm_num) (playAt σ x)
  have h4 : (playAt σ x j (clockStart (Fin 2) 2 0)).1 1 = 0 := by rw [playAt, h1]; exact h0
  have h5 := (units_le_one_of_closed h4 (p1.symm ▸ hu0) hS').2
  rw [p2 S hS'] at h5
  omega

/-- No equilibrium of the English auction has the outcomes of the uniform-price equilibrium. -/
theorem not_isBNE_of_sameOutcome {σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2}
    (hS : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => kindLaw), SameOutcome (playAt σ x) (kindBids x)) :
    haveI := isProbabilityMeasure_kindLaw
    ¬ (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      (privateValue fun _ => kindValue)).IsBNE σ := by
  have := isProbabilityMeasure_kindLaw
  intro hB
  have hA := ae_two_types hS
  obtain ⟨j, hj⟩ := exists_early_bidder (hA 0)
  have hj' := ae_no_early_exit (hA j)
  obtain ⟨u, hu⟩ := (ae_kindLaw.1 (hA (j + 1)) 3).exists
  have key : ∀ᵐ y ∂kindLaw, ∀ x : Fin 2 → KindType, x (j + 1) = (3, u) → x (j + 1 + 1) = y →
      englishPayoff (playAt σ x) (j + 1) (totalValue (kindValue (3, u)).1) = kindPayoff y ∧
        englishPayoff (Function.update (playAt σ x) (j + 1)
          (learningStrategy j (σ (j + 1) (3, u)))) (j + 1) (totalValue (kindValue (3, u)).1) =
            kindPayoff y + kindLearning y := by
    filter_upwards [hu, hj, hj', ae_kind_interior] with y h1 h2 h3 h4 x hx hx'
    exact kind_three_payoffs hx ((congrArg x (fin_two_add j).1).symm.trans hx') (h1 x hx hx') h4
      h2 h3
  have h1 := hB (j + 1) (3, u) (learningStrategy j (σ (j + 1) (3, u)))
  have e1 : (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      (privateValue fun _ => kindValue)).interim σ (j + 1) (3, u) (σ (j + 1) (3, u)) =
        ∫ y, kindPayoff y ∂kindLaw := by
    refine integral_post_two measurable_kindPayoff (j + 1) (3, u) ?_
    filter_upwards [key] with y hy x hx hx'
    have h2 := (hy x hx hx').1
    change englishPayoff (Function.update (playAt σ x) (j + 1) (σ (j + 1) (3, u))) (j + 1)
      (totalValue (kindValue (x (j + 1))).1) = _
    rw [hx, ← h2]
    have h3 := playAt_update_self σ (j + 1) x
    rw [hx] at h3
    rw [h3]
  have e2 : (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      (privateValue fun _ => kindValue)).interim σ (j + 1) (3, u)
        (learningStrategy j (σ (j + 1) (3, u))) =
          ∫ y, (kindPayoff y + kindLearning y) ∂kindLaw := by
    refine integral_post_two (g := fun y => kindPayoff y + kindLearning y)
      (measurable_kindPayoff.add measurable_kindLearning) (j + 1) (3, u) ?_
    filter_upwards [key] with y hy x hx hx'
    have h2 := (hy x hx hx').2
    change englishPayoff (Function.update (playAt σ x) (j + 1) _) (j + 1)
      (totalValue (kindValue (x (j + 1))).1) = _
    rw [hx]
    exact h2
  rw [e1, e2, integral_kindLearning] at h1
  linarith

/-- **pp. 186-187** (Krishna): "every equilibrium of the uniform-price auction is outcome equivalent
to an equilibrium of the English auction" is false, even for symmetric undominated equilibria with
independent private values, two units and two bidders. `kindBid` is such an equilibrium of the
uniform-price auction. But no profile `σ` of strategies of the English auction which, for almost all
types, leads to the same price and the same numbers of units is an equilibrium. -/
theorem claim_13_english_equivalence_printed_false :
    haveI := isProbabilityMeasure_kindLaw
    ((uniformPrice (Fin 2) 2).privateGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
      fun _ => kindValue).IsUndominatedEq (fun _ => kindBid) ∧
    ∀ σ : Fin 2 → KindType → ClockStrategy (Fin 2) 2,
      (∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => kindLaw),
        SameOutcome (playAt σ x) fun k => (kindBid (x k)).1) →
      ¬ (englishGame (SignalStructure.indep fun _ : Fin 2 => kindLaw)
        (privateValue fun _ => kindValue)).IsBNE σ := by
  have := isProbabilityMeasure_kindLaw
  have : Nonempty KindType := ⟨(0, 0)⟩
  refine ⟨⟨kindBid_isBNE, fun i => ?_⟩, fun σ hσ => not_isBNE_of_sameOutcome hσ⟩
  exact (isUndominated_iff_bids _ _ _ i _).2 fun t =>
    (claim_13_undominated_two i (kindValue t) (kindBid t)).2 ⟨rfl, (kind_bounds t).2.2.2.1⟩

end Krishna.MultiunitPrivate
