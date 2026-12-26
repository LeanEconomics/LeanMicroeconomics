/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.BudgetConstraintsSecondPrice
import KrishnaRevenueEquivalence.Envelope

/-!
# The first-price auction with budget constraints

Krishna, *Auction Theory*, §4.2.2 (pp. 44-45), (4.13)-(4.15).

`IsBudgetEq ι δ μ β` says that `B^I(x, w) = min{β(x), w}`, with `β` strictly increasing, is a
symmetric equilibrium of the first-price auction. The book replaces the type `(x, w)` by the type
`(x', 1)` with `β(x') = min{β(x), w}`, and finds the expected revenue `E[Y₂]`, where `Y₂` is the
second-highest of `N` draws from `F^I`. It assumes that `x'` exists and that `F^I` has a density.

Neither is needed. `equalValue β b` is the largest value `z ∈ [0, 1]` at which `min{β(z), 1} ≤ b`.
It is `x'` if the latter exists (`equation_4_13_equal_type`), and in all cases the equilibrium
conditions imply that the bid `b = min{β(x), w}` gives type `(x', 1)` his equilibrium payoff
(`BudgetOptimal.payoff_equalValue`). With the envelope theorem of Chapter 3 this gives (4.15)
(`equation_4_15`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues
  Krishna.RevenueEquivalence

/-! ### The equilibrium conditions -/

/-- The equilibrium conditions of the first-price auction in terms of the probability `P(b)` that
the bid `b` wins: each type `(x, w)` prefers `min{β(x), w}` to all bids `b ∈ [0, w]`. -/
structure BudgetOptimal (P β : ℝ → ℝ) : Prop where
  mono : Monotone P
  nonneg : ∀ b, 0 ≤ P b
  le_one : ∀ b, P b ≤ 1
  top : P 1 = 1
  strictMono : StrictMonoOn β (Set.Icc 0 1)
  bid_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x
  opt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc 0 w,
    P b * (x - b) ≤ P (min (β x) w) * (x - min (β x) w)

/-- The bid `min{β(x), 1}` of type `(x, 1)`. -/
noncomputable def richBid (β : ℝ → ℝ) (x : ℝ) : ℝ := min (β x) 1

/-- The value `x'` of a type `(x', 1)` whose bid is `b`: the largest value in `[0, 1]` at which the
bid of the unconstrained type is at most `b`. -/
noncomputable def equalValue (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  sSup {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ b}

theorem equalValue_bdd (β : ℝ → ℝ) (b : ℝ) :
    BddAbove {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ b} := ⟨1, fun _ hz => hz.1.2⟩

theorem equalValue_mem (β : ℝ → ℝ) (b : ℝ) : equalValue β b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sSup_nonneg fun _ hz => hz.1.1, Real.sSup_le (fun _ hz => hz.1.2) zero_le_one⟩

theorem le_equalValue {β : ℝ → ℝ} {b z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (h : richBid β z ≤ b) :
    z ≤ equalValue β b := le_csSup (equalValue_bdd β b) ⟨hz, h⟩

theorem equalValue_mono (β : ℝ → ℝ) : Monotone (equalValue β) := fun _ b hab =>
  Real.sSup_le (fun _ hz => le_equalValue hz.1 (hz.2.trans hab)) (equalValue_mem β b).1

namespace BudgetOptimal

variable {P β : ℝ → ℝ}

theorem rich_mem (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    richBid β x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (h.bid_nonneg x hx) zero_le_one, min_le_right _ _⟩

/-- The payoff of type `(x, 1)` is at least that from every bid in `[0, 1]`. -/
theorem rich_opt (h : BudgetOptimal P β) {x b : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    P b * (x - b) ≤ P (richBid β x) * (x - richBid β x) :=
  h.opt x hx 1 ⟨zero_le_one, le_rfl⟩ b hb

theorem payoff_nonneg (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ P (richBid β x) * (x - richBid β x) := by
  have := h.rich_opt hx ⟨le_rfl, zero_le_one⟩
  rw [sub_zero] at this
  exact (mul_nonneg (h.nonneg 0) hx.1).trans this

/-- **p. 44** (Krishna): a type that wins with positive probability does not bid more than his
value. -/
theorem rich_le (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hP : 0 < P (richBid β x)) : richBid β x ≤ x :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_right (h.payoff_nonneg hx) hP)

theorem rich_strictMono (h : BudgetOptimal P β) : StrictMonoOn (richBid β) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases lt_or_ge (β x) 1 with h1 | h1
  · rw [richBid, min_eq_left h1.le]
    exact lt_min (h.strictMono hx hy hxy) h1
  · have h2 : richBid β x = 1 := min_eq_right h1
    have h3 := h.rich_le hx (by rw [h2, h.top]; exact one_pos)
    rw [h2] at h3
    linarith [hy.2]

/-- The increment of the equilibrium payoff of the unconstrained types. -/
theorem payoff_increment (h : BudgetOptimal P β) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    P (richBid β x) * (y - x) ≤ P (richBid β y) * (y - richBid β y) -
      P (richBid β x) * (x - richBid β x) := by
  have := h.rich_opt hy (h.rich_mem hx)
  linarith

theorem payoff_zero (h : BudgetOptimal P β) :
    P (richBid β 0) * (0 - richBid β 0) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine le_antisymm (mul_nonpos_of_nonneg_of_nonpos (h.nonneg _) ?_) (h.payoff_nonneg h0)
  linarith [(h.rich_mem h0).1]

/-- **The envelope formula**: the equilibrium payoff of type `(x, 1)` is `∫₀ˣ G^I`. -/
theorem payoff_eq_integral (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    P (richBid β x) * (x - richBid β x) = ∫ t in (0 : ℝ)..x, P (richBid β t) := by
  have hsub : Set.Icc 0 x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hx.2
  have := envelope_formula (P := fun t => P (richBid β t))
    (U := fun t => P (richBid β t) * (t - richBid β t)) hx.1
    fun s hs t ht => h.payoff_increment (hsub hs) (hsub ht)
  rw [← this]
  simp only [h.payoff_zero, sub_zero]

/-- A bid below that of type `(z, 1)` belongs to a value of at most `z`. -/
theorem equalValue_le (h : BudgetOptimal P β) {b z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hb : b < richBid β z) : equalValue β b ≤ z :=
  Real.sSup_le (fun _ hy => le_of_not_gt fun hzy =>
    absurd (h.rich_strictMono hz hy.1 hzy) (not_lt.2 (hy.2.trans hb.le))) hz.1

theorem equalValue_rich (h : BudgetOptimal P β) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    equalValue β (richBid β x) = x :=
  le_antisymm (Real.sSup_le (fun _ hy => (h.rich_strictMono.le_iff_le hy.1 hx).1 hy.2) hx.1)
    (le_equalValue hx le_rfl)

/-- The bid `b = min{β(x), w}` gives the unconstrained type with the value `x' = equalValue β b` his
equilibrium payoff. This is what the book obtains from `β(x') = min{β(x), w}`. -/
theorem payoff_equalValue (h : BudgetOptimal P β) {x w : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    P (min (β x) w) * (equalValue β (min (β x) w) - min (β x) w) =
      P (richBid β (equalValue β (min (β x) w))) *
        (equalValue β (min (β x) w) - richBid β (equalValue β (min (β x) w))) := by
  rcases le_or_gt (richBid β x) w with hcw | hcw
  · have hb : min (β x) w = richBid β x := by
      refine le_antisymm (le_min (min_le_left _ _) ((min_le_right _ _).trans hw.2)) (le_min ?_ hcw)
      exact min_le_left _ _
    rw [hb, h.equalValue_rich hx]
  · have hβw : w < β x := hcw.trans_le (min_le_left _ _)
    rw [min_eq_right hβw.le]
    set s := equalValue β w with hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := equalValue_mem β w
    have hsx : s ≤ x := h.equalValue_le hx hcw
    refine le_antisymm (h.rich_opt hsI hw) ?_
    rcases Set.eq_empty_or_nonempty {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ w} with he | hne
    · -- no unconstrained type bids at most `w`
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hs0 : s = 0 := by rw [hs, equalValue, he, Real.sSup_empty]
      have h1 : w < richBid β 0 := not_le.1 fun hle => by
        have : (0 : ℝ) ∈ {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ richBid β z ≤ w} := ⟨h0, hle⟩
        rw [he] at this; exact this
      have h2 : P (richBid β 0) = 0 := by
        refine (mul_eq_zero.1 h.payoff_zero).resolve_right fun e => ?_
        linarith [hw.1]
      have h3 : P w = 0 := le_antisymm (h2 ▸ h.mono h1.le) (h.nonneg w)
      rw [hs0, h2, h3, zero_mul, zero_mul]
    · -- the constrained types with values just above `s` prefer `w` to the lower bids
      have key : ∀ z ∈ Set.Icc (0 : ℝ) 1, richBid β z ≤ w →
          P (richBid β z) * (z - richBid β z) ≤ P w * (s - w) := by
        intro z hz hzw
        have h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, w < β y →
            P (richBid β z) * (y - richBid β z) - P w * (y - w) ≤ 0 := fun y hy hwy => by
          have := h.opt y hy w hw _ ⟨(h.rich_mem hz).1, hzw⟩
          rw [min_eq_right hwy.le] at this
          linarith
        have h2 : P (richBid β z) * (s - richBid β z) - P w * (s - w) ≤ 0 := by
          rcases hsx.eq_or_lt with e | hlt
          · rw [e]; exact h1 x hx hβw
          · have hc : Continuous fun y => P (richBid β z) * (y - richBid β z) - P w * (y - w) := by
              fun_prop
            refine le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi s) (x := s)) ?_
            filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
            have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hsI.1.trans hy.1.le, hy.2.le.trans hx.2⟩
            refine h1 y hyI (lt_of_not_ge fun hle => ?_)
            exact absurd (le_equalValue hyI ((min_le_left _ _).trans hle)) (not_le.2 hy.1)
        have h3 := mul_nonneg (h.nonneg (richBid β z)) (sub_nonneg.2 (le_equalValue hz hzw))
        linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨z, hz, hzε⟩ := exists_lt_of_lt_csSup hne (sub_lt_self s hε)
      have h1 := key z hz.1 hz.2
      have h2 := h.payoff_increment hsI hz.1
      have h3 : P (richBid β s) * (s - z) ≤ s - z :=
        mul_le_of_le_one_left (sub_nonneg.2 (le_equalValue hz.1 hz.2)) (h.le_one _)
      linarith

end BudgetOptimal

/-! ### The equilibrium -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ℝ × ℝ)} {δ : ℝ} {β : ℝ → ℝ}

/-- **(4.13)** (Krishna, p. 44): the strategy `B^I(x, w) = min{β(x), w}`. -/
noncomputable def firstBudgetBid (β : ℝ → ℝ) (t : ℝ × ℝ) : ℝ := min (β t.1) t.2

variable (ι) in
/-- **p. 44** (Krishna): the first-price auction has an equilibrium in which all bidders follow
`B^I(x, w) = min{β(x), w}`, with a strictly increasing `β`. At every type in `[0, 1]²` the bid is
optimal against all bids. -/
structure IsBudgetEq (δ : ℝ) (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (β : ℝ → ℝ) : Prop where
  isEq : (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).IsBNEOn
    (fun _ => typeSquare) fun _ => firstBudgetBid β
  strictMono : StrictMonoOn β (Set.Icc 0 1)
  nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x

theorem aemeasurable_firstBudgetBid (h : IsTypeLaw μ) (hβ : MonotoneOn β (Set.Icc 0 1)) :
    AEMeasurable (firstBudgetBid β) μ := by
  have hm : Monotone fun x => β (max 0 (min x 1)) := fun a b hab =>
    hβ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
      (max_le_max le_rfl (min_le_min hab le_rfl))
  refine ⟨fun t => min (β (max 0 (min t.1 1))) t.2,
    (hm.measurable.comp measurable_fst).min measurable_snd, h.mem.mono fun t ht => ?_⟩
  simp only [firstBudgetBid, min_eq_left ht.1.2, max_eq_right ht.1.1]

/-- The bids have a law on `[0, 1]` without atoms. -/
theorem isBidLaw_firstBudgetBid (h : IsTypeLaw μ) (hβ : StrictMonoOn β (Set.Icc 0 1))
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) : IsBidLaw (μ.map (firstBudgetBid β)) := by
  have := h.prob
  have hB := aemeasurable_firstBudgetBid h hβ.monotoneOn
  refine ⟨(Measure.isProbabilityMeasure_map_iff hB).2 inferInstance, ?_, fun c => ?_⟩
  · refine (ae_map_iff hB measurableSet_Icc).2 (h.mem.mono fun t ht => ?_)
    exact ⟨le_min (h0 _ ht.1) ht.2.1, (min_le_right _ _).trans ht.2.2⟩
  · rw [Measure.map_apply_of_aemeasurable hB (measurableSet_singleton c)]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    have h1 : ∀ᵐ t ∂μ, t.1 ∈ Set.Icc (0 : ℝ) 1 → β t.1 ≠ c := by
      by_cases hc : ∃ x ∈ Set.Icc (0 : ℝ) 1, β x = c
      · obtain ⟨x, hx, hxc⟩ := hc
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.value_null x)] with t ht htI he
        exact ht (hβ.injOn htI hx (he.trans hxc.symm))
      · exact Eventually.of_forall fun t ht he => hc ⟨t.1, ht, he⟩
    filter_upwards [h.mem, h1, measure_eq_zero_iff_ae_notMem.1 (h.budget_null c)]
      with t ht ht1 ht2 he
    have he' : min (β t.1) t.2 = c := he
    rcases min_choice (β t.1) t.2 with e | e
    · exact ht1 ht.1 (e.symm.trans he')
    · exact ht2 (e.symm.trans he')

/-- The interim payoff in the first-price auction. The bid `b` wins with probability
`Prob[B^I < b]^{N-1}`. If `b` exceeds the budget the winner defaults. -/
theorem firstPrice_budget_interim (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : StrictMonoOn β (Set.Icc 0 1)) (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β x) (i : ι)
    (t : ℝ × ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
        (fun _ => firstBudgetBid β) i t b =
      (μ.map (firstBudgetBid β)).real (Set.Iio b) ^ (Fintype.card ι - 1) *
        if b ≤ t.2 then t.1 - b else -δ := by
  have hB := aemeasurable_firstBudgetBid h hβ.monotoneOn
  have hν := isBidLaw_firstBudgetBid h hβ h0
  rw [budgetGame_interim (firstPrice_isMeasurable 0) δ hB, ← hν.winChance_eq i hb, integral_bids hB
    (Φ := fun y => budgetPayoff (firstPrice ι 0) δ (Function.update y i b) i t)
    ((measurable_budgetPayoff (firstPrice_isMeasurable 0) δ i t).comp measurable_update_left),
    winChance, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [budgetPayoff, firstPrice]

/-- An equilibrium satisfies the conditions `BudgetOptimal`. -/
theorem IsBudgetEq.budgetOptimal [Nonempty ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) :
    BudgetOptimal (fun b => (μ.map (firstBudgetBid β)).real (Set.Iio b) ^ (Fintype.card ι - 1))
      β := by
  have hν := isBidLaw_firstBudgetBid h hβ.strictMono hβ.nonneg
  have := hν.prob
  refine ⟨fun a b hab => ?_, fun b => pow_nonneg measureReal_nonneg _,
    fun b => pow_le_one₀ measureReal_nonneg measureReal_le_one, ?_, hβ.strictMono, hβ.nonneg, ?_⟩
  · exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Set.Iio_subset_Iio hab)) _
  · have : (μ.map (firstBudgetBid β)).real (Set.Iio 1) = 1 := by
      rw [← hν.real_Iic]
      exact (measureReal_congr (hν.mem.mono fun y hy =>
        propext ⟨fun _ => trivial, fun _ => Set.mem_Iic.2 hy.2⟩)).trans probReal_univ
    simp only [this, one_pow]
  · intro x hx w hw b hb
    have h1 := hβ.isEq (Classical.arbitrary ι) (x, w) ⟨hx, hw⟩ b
    have h2 : 0 ≤ min (β x) w := le_min (hβ.nonneg x hx) hw.1
    change _ ≤ (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
      (fun _ => firstBudgetBid β) _ (x, w) (min (β x) w) at h1
    rw [firstPrice_budget_interim h hβ.strictMono hβ.nonneg _ _ hb.1,
      firstPrice_budget_interim h hβ.strictMono hβ.nonneg _ _ h2] at h1
    simpa only [hb.2, min_le_right, ↓reduceIte] using h1

/-- Conversely, the conditions `BudgetOptimal` are sufficient. -/
theorem isBudgetEq_of_budgetOptimal (hδ : 0 ≤ δ) (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hP : BudgetOptimal
      (fun b => (μ.map (firstBudgetBid β)).real (Set.Iio b) ^ (Fintype.card ι - 1)) β) :
    IsBudgetEq ι δ μ β := by
  refine ⟨fun i t ht b => ?_, hP.strictMono, hP.bid_nonneg⟩
  have h2 : 0 ≤ min (β t.1) t.2 := le_min (hP.bid_nonneg _ ht.1) ht.2.1
  have hB := aemeasurable_firstBudgetBid h hP.strictMono.monotoneOn
  have h3 : 0 ≤ (μ.map (firstBudgetBid β)).real (Set.Iio (min (β t.1) t.2)) ^
      (Fintype.card ι - 1) * (t.1 - min (β t.1) t.2) := by
    refine le_trans ?_ (hP.opt _ ht.1 _ ht.2 0 ⟨le_rfl, ht.2.1⟩)
    exact mul_nonneg (hP.nonneg 0) (by linarith [ht.1.1])
  change _ ≤ (budgetGame (firstPrice ι 0) δ (SignalStructure.indep fun _ => μ)).interim
    (fun _ => firstBudgetBid β) i t (min (β t.1) t.2)
  rw [firstPrice_budget_interim h hP.strictMono hP.bid_nonneg i t h2]
  simp only [min_le_right, ↓reduceIte]
  rcases lt_or_ge b 0 with hb | hb
  · refine le_trans (le_of_eq ?_) h3
    rw [budgetGame_interim (firstPrice_isMeasurable 0) δ hB]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have : winProb 0 (Function.update (fun j => firstBudgetBid β (y j)) i b) i = 0 :=
      winProb_of_lt_reserve (by rwa [Function.update_self])
    simp [budgetPayoff, firstPrice, this]
  · rw [firstPrice_budget_interim h hP.strictMono hP.bid_nonneg i t hb]
    split_ifs with hbw
    · exact hP.opt _ ht.1 _ ht.2 b ⟨hb, hbw⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos (hP.nonneg b) (neg_nonpos.2 hδ)).trans h3

/-! ### The type `(x', 1)` and `F^I` -/

/-- **p. 44** (Krishna): "for every type `(x, w)` define `x'` to be a value such that
`β(x') = min{β(x), w}`". If `β` is continuous such an `x'` exists for each type with `w ≥ β(0)`,
and it is `equalValue β (min{β(x), w})`; types `(x, w)` and `(x', 1)` make the same bid. -/
theorem equation_4_13_equal_type {P : ℝ → ℝ} (hP : BudgetOptimal P β)
    (hc : ContinuousOn β (Set.Icc 0 1)) {t : ℝ × ℝ} (ht : t ∈ typeSquare) (hw : β 0 ≤ t.2) :
    ∃ x' ∈ Set.Icc (0 : ℝ) 1, β x' = min (β t.1) t.2 ∧
      x' = equalValue β (firstBudgetBid β t) ∧
      firstBudgetBid β (x', 1) = firstBudgetBid β t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨x', hx', he⟩ := intermediate_value_Icc ht.1.1
    (hc.mono (Set.Icc_subset_Icc_right ht.1.2))
    ⟨le_min (hP.strictMono.monotoneOn h0 ht.1 ht.1.1) hw, min_le_left (β t.1) t.2⟩
  have hI : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨hx'.1, hx'.2.trans ht.1.2⟩
  have h1 : richBid β x' = firstBudgetBid β t := by
    rw [richBid, he]
    exact min_eq_left ((min_le_right _ _).trans ht.2.2)
  exact ⟨x', hI, he, by rw [← h1, hP.equalValue_rich hI], h1⟩

/-- **(4.14)** and **p. 45** (Krishna): `F^I(z)`, the probability that type `(z, 1)` outbids one
other bidder, is the distribution function of `x'`, up to the convention at jumps:
`Prob[x' < z] ≤ F^I(z) ≤ Prob[x' ≤ z]`. -/
theorem equation_4_14 (h : IsTypeLaw μ) {P : ℝ → ℝ} (hP : BudgetOptimal P β) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    outbidProb μ (firstBudgetBid β) z =
        (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) ∧
      μ.real {t | equalValue β (firstBudgetBid β t) < z} ≤ outbidProb μ (firstBudgetBid β) z ∧
      outbidProb μ (firstBudgetBid β) z ≤ μ.real {t | equalValue β (firstBudgetBid β t) ≤ z} := by
  have := h.prob
  have hB := aemeasurable_firstBudgetBid h hP.strictMono.monotoneOn
  refine ⟨?_, measureReal_mono fun t ht => ?_, measureReal_mono fun t ht => ?_⟩
  · rw [measureReal_def, Measure.map_apply_of_aemeasurable hB measurableSet_Iio]
    rfl
  · change firstBudgetBid β t < richBid β z
    exact not_le.1 fun hle => absurd (le_equalValue hz hle) (not_le.2 ht)
  · exact hP.equalValue_le hz ht

/-! ### Revenue, (4.15) -/

omit [DecidableEq ι] in
/-- The sum of the values `x'` of the winners is the highest `x'`. -/
theorem sum_winProb_equalValue [Nonempty ι] (β : ℝ → ℝ) {b : ι → ℝ} (hb : ∀ j, 0 ≤ b j) :
    ∑ i, winProb 0 b i * equalValue β (b i) = orderStat 1 fun j => equalValue β (b j) := by
  have h : ∀ i, winProb 0 b i * equalValue β (b i) =
      winProb 0 b i * orderStat 1 fun j => equalValue β (b j) := fun i => by
    by_cases hi : i ∈ winners 0 b
    · rw [orderStat_one_eq_of_forall_le (i := i) fun j =>
        equalValue_mono β ((mem_winners.1 hi).2 j)]
    · rw [winProb_of_notMem hi, zero_mul, zero_mul]
  simp only [h]
  rw [← Finset.sum_mul, sum_winProb ⟨Classical.arbitrary ι, hb _⟩, one_mul]

/-- **(4.15)** (Krishna, p. 45): `E[R^I] = E[Y₂]`, where `Y₂` is the second-highest of `N` draws
from `F^I`, the law of `x'`. The second formula is in terms of the probabilities `F^I(t)`. -/
theorem equation_4_15 [Nontrivial ι] (h : IsTypeLaw μ) [IsProbabilityMeasure μ]
    (hβ : IsBudgetEq ι δ μ β) :
    budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) =
        ∫ y, y ∂(orderStatLaw (μ.map fun t => equalValue β (firstBudgetBid β t))
          (Fintype.card ι) 2) ∧
      budgetRevenue (firstPrice ι 0) μ (firstBudgetBid β) =
        ∫ t in (0 : ℝ)..1, secondTail (Fintype.card ι) (outbidProb μ (firstBudgetBid β) t) := by
  have hP := hβ.budgetOptimal h
  have hB := aemeasurable_firstBudgetBid h hβ.strictMono.monotoneOn
  have hν := isBidLaw_firstBudgetBid h hβ.strictMono hβ.nonneg
  have hF : ∀ z ∈ Set.Icc (0 : ℝ) 1, outbidProb μ (firstBudgetBid β) z =
      (μ.map (firstBudgetBid β)).real (Set.Iio (richBid β z)) :=
    fun z hz => (equation_4_14 h hP hz).1
  set ν := μ.map (firstBudgetBid β) with hνdef
  have hνp := hν.prob
  have hN : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  set N := Fintype.card ι
  set s := equalValue β with hs
  have hsm : Measurable s := (equalValue_mono β).measurable
  have hsm' : AEMeasurable (fun t => s (firstBudgetBid β t)) μ := hsm.comp_aemeasurable hB
  set P : ℝ → ℝ := fun b => ν.real (Set.Iio b) ^ (N - 1) with hPdef
  have hlaw : μ.map (fun t => s (firstBudgetBid β t)) = ν.map s :=
    (AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hB).symm
  set ν' := ν.map s with hν'
  have hν'p : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have hν'mem : ∀ᵐ y ∂ν', y ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hsm.aemeasurable measurableSet_Icc).2
      (Eventually.of_forall fun b => equalValue_mem β b)
  -- integrability of bounded functions of the bids
  have hbdd : ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ᵐ b ∂ν, |φ b| ≤ 1) → Integrable φ ν :=
    fun hφ hb => Integrable.of_bound hφ.aestronglyMeasurable 1 hb
  have hPm : Measurable P := hP.mono.measurable
  have hPabs : ∀ b y : ℝ, |y| ≤ 1 → |P b * y| ≤ 1 := fun b y hy => by
    rw [abs_mul, abs_of_nonneg (hP.nonneg b)]
    exact (mul_le_of_le_one_left (abs_nonneg y) (hP.le_one b)).trans hy
  have habs : ∀ y ∈ Set.Icc (0 : ℝ) 1, |y| ≤ 1 := fun y hy => by rw [abs_of_nonneg hy.1]; exact hy.2
  have i1 : Integrable (fun b => P b * b) ν :=
    hbdd (hPm.mul measurable_id) (hν.mem.mono fun b hb => hPabs b b (habs b hb))
  have i2 : Integrable (fun b => P b * s b) ν :=
    hbdd (hPm.mul hsm) (Eventually.of_forall fun b => hPabs b _ (habs _ (equalValue_mem β b)))
  -- a payment rule under which the winner pays `x'`
  set A : Format ι := ⟨0, fun b i => s (b i), fun _ _ => 0⟩ with hA
  have hAm : A.IsMeasurable :=
    ⟨fun i => hsm.comp (measurable_pi_apply i), fun _ => measurable_const⟩
  have hApay : ∀ (b : ι → ℝ) i, A.payment b i = winProb 0 b i * s (b i) := fun b i => by
    simp [hA, Format.payment]
  have hwin : ∀ (b : ι → ℝ) (i : ι) (y : ℝ), |y| ≤ 1 → |winProb 0 b i * y| ≤ 1 :=
    fun b i y hy => by
      rw [abs_mul, abs_of_nonneg (winProb_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg y) (winProb_le_one _ _ _)).trans hy
  have r1 : (firstPrice ι 0).expRevenue (fun _ => ν) (fun _ y => y) = N * ∫ b, P b * b ∂ν := by
    rw [Format.expRevenue_eq_sum (firstPrice_isMeasurable 0) (β := fun _ y => y)
      (fun _ => aemeasurable_id) fun i => ?_]
    · have : ∀ i : ι, ∫ b, (firstPrice ι 0).interimPayment (fun _ => ν) (fun _ y => y) i b ∂ν =
          ∫ b, P b * b ∂ν := fun i => integral_congr_ae (hν.mem.mono fun b hb => by
        simp only [firstPrice_interimPayment, hν.winChance_eq i hb.1]; rfl)
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    · refine Integrable.of_bound
        ((firstPrice_isMeasurable 0).payment i).aestronglyMeasurable 1 ?_
      filter_upwards [hν.ae_mem] with y hy
      rw [firstPrice_payment]
      exact hwin _ i _ (habs _ (hy i))
  have r2 : A.expRevenue (fun _ => ν) (fun _ y => y) = N * ∫ b, P b * s b ∂ν := by
    rw [Format.expRevenue_eq_sum hAm (β := fun _ y => y) (fun _ => aemeasurable_id) fun i => ?_]
    · have : ∀ i : ι, ∫ b, A.interimPayment (fun _ => ν) (fun _ y => y) i b ∂ν =
          ∫ b, P b * s b ∂ν := fun i => integral_congr_ae (hν.mem.mono fun b hb => by
        simp only [Format.interimPayment, hApay, Function.update_self]
        rw [integral_mul_const]
        change winChance 0 (fun _ : ι => ν) (fun _ y => y) i b * s b = _
        rw [hν.winChance_eq i hb.1])
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    · refine Integrable.of_bound (hAm.payment i).aestronglyMeasurable 1
        (Eventually.of_forall fun y => ?_)
      rw [hApay]
      exact hwin _ i _ (habs _ (equalValue_mem β _))
  -- the highest `x'`
  have r3 : A.expRevenue (fun _ => ν) (fun _ y => y) = ∫ y, y ∂(orderStatLaw ν' N 1) := by
    have h1 : A.expRevenue (fun _ => ν) (fun _ y => y) =
        ∫ y : ι → ℝ, orderStat 1 (fun j => s (y j)) ∂(Measure.pi fun _ : ι => ν) := by
      refine integral_congr_ae (hν.ae_mem.mono fun y hy => ?_)
      simp only [Format.revenueAt, hApay]
      exact sum_winProb_equalValue β fun j => (hy j).1
    have hpi : Measurable fun (y : ι → ℝ) j => s (y j) :=
      measurable_pi_iff.2 fun j => hsm.comp (measurable_pi_apply j)
    rw [h1, ← map_orderStat_pi (ι := ι) ν' rfl 1, integral_map (f := fun y => y)
      (measurable_orderStat 1).aemeasurable measurable_id.aestronglyMeasurable, hν',
      ← Measure.pi_map_pi fun _ => hsm.aemeasurable]
    exact (integral_map hpi.aemeasurable (measurable_orderStat 1).aestronglyMeasurable).symm
  -- the probabilities `Q(u) = G^I(u)`, extended to a monotone function
  set Q : ℝ → ℝ := fun u => P (richBid β (max 0 (min u 1))) with hQ
  have hcl : ∀ u : ℝ, max 0 (min u 1) ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclI : ∀ u ∈ Set.Icc (0 : ℝ) 1, max 0 (min u 1) = u := fun u hu => by
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hQmono : Monotone Q := fun a b hab => hP.mono
    (hP.rich_strictMono.monotoneOn (hcl a) (hcl b) (max_le_max le_rfl (min_le_min hab le_rfl)))
  have hQ0 : ∀ u, 0 ≤ Q u := fun u => hP.nonneg _
  have hQ1 : ∀ u, Q u ≤ 1 := fun u => hP.le_one _
  set K : ℝ → ℝ := fun u => ν'.real (Set.Iic u) with hK
  have hKmono : Monotone K := fun a b hab => measureReal_mono (Set.Iic_subset_Iic.2 hab)
  have hKeq : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      outbidProb μ (firstBudgetBid β) u = K u := by
    filter_upwards [meas_le_ae_eq_meas_lt ν' (volume : Measure ℝ) fun y => y] with u hu huI
    obtain ⟨-, h1, h2⟩ := equation_4_14 h hP huI
    have e1 : ∀ S : Set ℝ, MeasurableSet S →
        μ.real {t | equalValue β (firstBudgetBid β t) ∈ S} = ν'.real S := fun S hS => by
      rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hsm' hS]
      rfl
    have e2 := e1 (Set.Iio u) measurableSet_Iio
    have e3 := e1 (Set.Iic u) measurableSet_Iic
    have e4 : ν'.real (Set.Iio u) = ν'.real (Set.Iic u) := by
      have h3 : ν'.real (Set.Ici u) = ν'.real (Set.Ioi u) := congrArg ENNReal.toReal hu
      have h4 := probReal_compl_eq_one_sub (μ := ν') (measurableSet_Ici (a := u))
      have h5 := probReal_compl_eq_one_sub (μ := ν') (measurableSet_Ioi (a := u))
      rw [Set.compl_Ici] at h4
      rw [Set.compl_Ioi] at h5
      rw [h4, h5, h3]
    refine le_antisymm (h2.trans e3.le) ?_
    rw [hK]
    simp only
    rw [← e4, ← e2]
    exact h1
  have hQK : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.Icc (0 : ℝ) 1 → Q u = K u ^ (N - 1) := by
    filter_upwards [hKeq] with u hu huI
    rw [← hu huI, hF u huI]
    simp only [hQ, hPdef, hclI u huI]
  -- the expected payoff of a bidder
  have r4 : ∫ b, P b * s b ∂ν - ∫ b, P b * b ∂ν = ∫ u in (0 : ℝ)..1, Q u * (1 - K u) := by
    have hQi : ∀ a b, IntervalIntegrable Q volume a b := fun a b => hQmono.intervalIntegrable
    have hV : Continuous fun y => ∫ u in (0 : ℝ)..y, Q u :=
      intervalIntegral.continuous_primitive hQi 0
    have h1 : ∫ b, P b * s b ∂ν - ∫ b, P b * b ∂ν = ∫ y, (∫ u in (0 : ℝ)..y, Q u) ∂ν' := by
      rw [← integral_sub i2 i1, hν', integral_map hsm.aemeasurable hV.aestronglyMeasurable,
        hνdef, integral_map (f := fun b => P b * s b - P b * b) hB
          ((hPm.mul hsm).sub (hPm.mul measurable_id)).aestronglyMeasurable,
        integral_map hB (hV.comp_aestronglyMeasurable hsm.aestronglyMeasurable)]
      refine integral_congr_ae (h.mem.mono fun t ht => ?_)
      have h2 := hP.payoff_equalValue ht.1 ht.2
      have h3 := equalValue_mem β (min (β t.1) t.2)
      rw [hP.payoff_eq_integral h3] at h2
      have h4 : ∫ u in (0 : ℝ)..equalValue β (min (β t.1) t.2), Q u =
          ∫ u in (0 : ℝ)..equalValue β (min (β t.1) t.2), P (richBid β u) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le h3.1] at hu
        simp only [hQ, hclI u ⟨hu.1, hu.2.trans h3.2⟩]
      simp only [hs, firstBudgetBid]
      rw [h4, ← h2]
      ring
    have h2 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫ u in (0 : ℝ)..y, Q u =
        ∫ u in Set.Ioc (0 : ℝ) 1, (Set.Iio y).indicator Q u := fun y hy => by
      rw [setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hy.1,
        integral_Ioc_eq_integral_Ioo]
      congr 2
      ext u
      exact ⟨fun h => ⟨⟨h.1, h.2.le.trans hy.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hmS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hJ : (fun p : ℝ × ℝ => (Set.Iio p.1).indicator Q p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator fun p => Q p.2 := by
      funext p
      by_cases hp : p.2 < p.1
      · rw [Set.indicator_of_mem (show p.2 ∈ Set.Iio p.1 from hp),
          Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < p.1} from hp)]
      · rw [Set.indicator_of_notMem (show p.2 ∉ Set.Iio p.1 from hp),
          Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < p.1} from hp)]
    have hint : Integrable (fun p : ℝ × ℝ => (Set.Iio p.1).indicator Q p.2)
        (ν'.prod (volume.restrict (Set.Ioc 0 1))) := by
      rw [hJ]
      refine Integrable.of_bound ((hQmono.measurable.comp
        measurable_snd).indicator hmS).aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun p _ => hQ0 p.2) p)]
      exact Set.indicator_le' (fun p _ => hQ1 p.2) (fun _ _ => zero_le_one) p
    rw [h1, integral_congr_ae (hν'mem.mono h2),
      integral_integral_swap (f := fun y u => (Set.Iio y).indicator Q u) hint,
      intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have h3 : (fun y => (Set.Iio y).indicator Q u) = (Set.Ioi u).indicator fun _ => Q u := by
      funext y
      by_cases hy : u < y
      · rw [Set.indicator_of_mem (show u ∈ Set.Iio y from hy),
          Set.indicator_of_mem (show y ∈ Set.Ioi u from hy)]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Iio y from hy),
          Set.indicator_of_notMem (show y ∉ Set.Ioi u from hy)]
    simp only [h3]
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm,
      ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  -- the two formulas
  have r5 : (firstPrice ι 0).expRevenue (fun _ => ν) (fun _ y => y) =
      ∫ t in (0 : ℝ)..1, secondTail N (K t) := by
    have hKi : ∀ m : ℕ, IntervalIntegrable (fun u => K u ^ m) volume 0 1 := fun m =>
      Monotone.intervalIntegrable fun a b hab =>
        pow_le_pow_left₀ measureReal_nonneg (hKmono hab) m
    have e1 : ∫ u in (0 : ℝ)..1, Q u * (1 - K u) =
        ∫ u in (0 : ℝ)..1, (K u ^ (N - 1) - K u ^ N) := by
      refine intervalIntegral.integral_congr_ae (hQK.mono fun u hu huI => ?_)
      rw [Set.uIoc_of_le zero_le_one] at huI
      rw [hu ⟨huI.1.le, huI.2⟩]
      obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring
    have e2 : ∀ t, secondTail N (K t) =
        (1 - K t ^ N) - N * (K t ^ (N - 1) - K t ^ N) := fun t => by
      rw [secondTail]; ring
    simp only [e2]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (hKi N))
      (((hKi (N - 1)).sub (hKi N)).const_mul _), intervalIntegral.integral_const_mul, ← e1, ← r4,
      ← integral_first_eq hν'mem (show 1 ≤ N by omega), ← r3, r2, r1]
    ring
  have r6 := budgetRevenue_eq (firstPrice_isMeasurable (ι := ι) 0) hB
  constructor
  · rw [r6, ← hνdef, r5, hlaw, integral_second_eq hν'mem hN]
  · rw [r6, ← hνdef, r5]
    refine intervalIntegral.integral_congr_ae (hKeq.mono fun u hu huI => ?_)
    rw [Set.uIoc_of_le zero_le_one] at huI
    rw [hu ⟨huI.1.le, huI.2⟩]

end Krishna.Extensions
