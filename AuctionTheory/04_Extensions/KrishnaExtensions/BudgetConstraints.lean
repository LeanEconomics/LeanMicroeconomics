/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaExtensions.RiskAversion

/-!
# Auctions with budget constraints

Krishna, *Auction Theory*, §4.2 and §4.2.1 (pp. 42-43): the model, and Proposition 4.2.

A type is a pair `(x, w)` of a value and a budget. `IsTypeLaw μ` says that `μ` is a probability law
on `[0, 1]²` with a density. If the price that a bidder has to pay on winning exceeds his budget he
defaults: he does not get the object, and he pays a penalty `δ > 0` (`budgetPayoff`). After a
default the object stays with the seller; it is not offered to the other bidders.

**Proposition 4.2** says that `B^II(x, w) = min{x, w}` is a dominant strategy in the second-price
auction. This is false if ties are broken at random, for types with `x > w`: if the highest
competing bid is exactly `w`, a bid above `w` wins for sure at the affordable price `w`, but the bid
`w` wins only with some probability. Such types have no dominant strategy
(`proposition_4_2_printed_false`). The statement is right except for this tie (`proposition_4_2`),
and it is right in full for types with `x ≤ w`. Under the distributional assumptions of the
section the tie has probability zero, so that `B^II` is optimal at every type and is a
symmetric equilibrium (`proposition_4_2_equilibrium`).
-/

namespace Krishna.Extensions

open MeasureTheory Filter Topology Krishna.Foundations Krishna.PrivateValues

/-! ### Types -/

/-- **p. 42** (Krishna): the set `[0, 1] × [0, 1]` of value-budget pairs. -/
def typeSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

theorem measurableSet_typeSquare : MeasurableSet typeSquare :=
  measurableSet_Icc.prod measurableSet_Icc

/-- **p. 42** (Krishna): the law of the value-budget pair of a bidder is a probability law on
`[0, 1]²` with a density. Values and budgets of one bidder may be dependent (footnote 1). -/
structure IsTypeLaw (μ : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  mem : ∀ᵐ t ∂μ, t ∈ typeSquare
  ac : μ ≪ volume

/-- The law with a density `f` on `[0, 1]²`, as in the book. -/
theorem isTypeLaw_of_density {f : ℝ × ℝ → ℝ}
    (hf : ∫⁻ t in typeSquare, ENNReal.ofReal (f t) = 1) :
    IsTypeLaw ((volume.restrict typeSquare).withDensity fun t => ENNReal.ofReal (f t)) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf]
  · exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_typeSquare)
  · exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

variable {μ : Measure (ℝ × ℝ)}

/-- No single value has positive probability. -/
theorem IsTypeLaw.value_null (h : IsTypeLaw μ) (c : ℝ) : μ {t | t.1 = c} = 0 := by
  refine h.ac ?_
  have : {t : ℝ × ℝ | t.1 = c} = {c} ×ˢ Set.univ := by ext t; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- No single budget has positive probability. -/
theorem IsTypeLaw.budget_null (h : IsTypeLaw μ) (c : ℝ) : μ {t | t.2 = c} = 0 := by
  refine h.ac ?_
  have : {t : ℝ × ℝ | t.2 = c} = Set.univ ×ˢ {c} := by ext t; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The smaller of the value and the budget has no atoms. -/
theorem IsTypeLaw.min_null (h : IsTypeLaw μ) (c : ℝ) : μ {t | min t.1 t.2 = c} = 0 := by
  refine measure_mono_null (fun t ht => ?_)
    (measure_union_null (h.value_null c) (h.budget_null c))
  have ht' : min t.1 t.2 = c := ht
  rcases min_choice t.1 t.2 with e | e
  · exact Or.inl (e.symm.trans ht')
  · exact Or.inr (e.symm.trans ht')

/-! ### Payoffs with a budget constraint -/

variable {ι : Type*} [Fintype ι]

/-- **p. 42** (Krishna): the expected payoff of bidder `i` with the value-budget pair `t = (x, w)`
at the bids `b`. If he wins and the price is at most `w`, he gets the object and pays the price. If
the price exceeds `w` he defaults, "does not get the object, and pays the fine" `δ`. -/
noncomputable def budgetPayoff (A : Format ι) (δ : ℝ) (b : ι → ℝ) (i : ι) (t : ℝ × ℝ) : ℝ :=
  winProb A.reserve b i * (if A.payWin b i ≤ t.2 then t.1 - A.payWin b i else -δ) +
    (1 - winProb A.reserve b i) * (0 - A.payLose b i)

/-- If the budget covers the price, the payoff is that of the auction without budgets. -/
theorem budgetPayoff_of_le {A : Format ι} {δ : ℝ} {b : ι → ℝ} {i : ι} {t : ℝ × ℝ}
    (h : A.payWin b i ≤ t.2) : budgetPayoff A δ b i t = A.payoff b i t.1 := by
  simp only [budgetPayoff, Format.payoff, h, ↓reduceIte]

theorem measurable_budgetPayoff {A : Format ι} (hA : A.IsMeasurable) (δ : ℝ) (i : ι) (t : ℝ × ℝ) :
    Measurable fun b => budgetPayoff A δ b i t :=
  ((measurable_winProb _ i).mul (Measurable.ite (measurableSet_le (hA.win i) measurable_const)
    (measurable_const.sub (hA.win i)) measurable_const)).add
    ((measurable_const.sub (measurable_winProb _ i)).mul (measurable_const.sub (hA.lose i)))

variable [DecidableEq ι]

/-- **p. 42** (Krishna): the game in which each bidder knows his own value-budget pair. -/
noncomputable def budgetGame (A : Format ι) (δ : ℝ) (S : SignalStructure fun _ : ι => ℝ × ℝ) :
    IncompleteGame (fun _ : ι => ℝ) (fun _ : ι => ℝ × ℝ) where
  signals := S
  payoff i b t := budgetPayoff A δ b i (t i)

/-- The interim payoff as an integral over the others' types. -/
theorem budgetGame_interim [IsProbabilityMeasure μ] {A : Format ι} (hA : A.IsMeasurable) (δ : ℝ)
    {B : ℝ × ℝ → ℝ} (hB : AEMeasurable B μ) (i : ι) (t : ℝ × ℝ) (b : ℝ) :
    (budgetGame A δ (SignalStructure.indep fun _ => μ)).interim (fun _ => B) i t b =
      ∫ y, budgetPayoff A δ (Function.update (fun j => B (y j)) i b) i t
        ∂(Measure.pi fun _ : ι => μ) :=
  interim_eq_integral_prior (fun _ => hB) (fun i b t => budgetPayoff A δ b i t)
    (measurable_budgetPayoff hA δ i t) b

/-! ### The second-price auction -/

theorem secondPrice_budgetPayoff (δ : ℝ) (b : ι → ℝ) (i : ι) (t : ℝ × ℝ) :
    budgetPayoff (secondPrice ι 0) δ b i t = winProb 0 b i *
      if max 0 (highestRival b i) ≤ t.2 then t.1 - max 0 (highestRival b i) else -δ := by
  simp [budgetPayoff, secondPrice]

theorem budget_winProb_one [Nontrivial ι] {b : ι → ℝ} {i : ι} {z : ℝ} (hz : 0 ≤ z)
    (h : highestRival b i < z) : winProb 0 (Function.update b i z) i = 1 :=
  winProb_of_forall_lt (by rwa [Function.update_self]) fun j hj => by
    rw [Function.update_self, Function.update_of_ne hj]
    exact (highestRival_lt_iff b i z).1 h j hj

theorem budget_winProb_zero [Nontrivial ι] {b : ι → ℝ} {i : ι} {z : ℝ}
    (h : z < highestRival b i) : winProb 0 (Function.update b i z) i = 0 := by
  obtain ⟨j, hj, hb⟩ := exists_highestRival_eq b i
  exact winProb_of_lt (j := j) (by rwa [Function.update_self, Function.update_of_ne hj, ← hb])

/-- With an affordable price the payoff is at most `max(x - p, 0)`; with a price above the budget
it is at most `0`. -/
theorem secondPrice_budget_le {δ : ℝ} (hδ : 0 ≤ δ) (b : ι → ℝ) (i : ι) (z x w : ℝ) :
    budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
      if max 0 (highestRival b i) ≤ w then max (x - max 0 (highestRival b i)) 0 else 0 := by
  rw [secondPrice_budgetPayoff, highestRival_update]
  have h0 := winProb_nonneg 0 (Function.update b i z) i
  have h1 := winProb_le_one 0 (Function.update b i z) i
  simp only
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) h0).trans
      (mul_le_of_le_one_left (le_max_right _ _) h1)
  · exact mul_nonpos_of_nonneg_of_nonpos h0 (neg_nonpos.2 hδ)

/-- The payoff from the bid `min{x, w}`, except in a tie at the budget. -/
theorem secondPrice_budget_min [Nontrivial ι] (δ : ℝ) (b : ι → ℝ) (i : ι) {x w : ℝ} (hx : 0 ≤ x)
    (hw : 0 ≤ w) (h : x ≤ w ∨ highestRival b i ≠ w) :
    budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w) =
      if max 0 (highestRival b i) ≤ w then max (x - max 0 (highestRival b i)) 0 else 0 := by
  rw [secondPrice_budgetPayoff, highestRival_update]
  have hm : 0 ≤ min x w := le_min hx hw
  have hr := le_max_right 0 (highestRival b i)
  simp only
  rcases lt_trichotomy (highestRival b i) (min x w) with h1 | h1 | h1
  · have h2 : max 0 (highestRival b i) ≤ x := max_le hx (h1.le.trans (min_le_left x w))
    have h3 : max 0 (highestRival b i) ≤ w := max_le hw (h1.le.trans (min_le_right x w))
    rw [budget_winProb_one hm h1, one_mul]
    simp only [h3, ↓reduceIte]
    exact (max_eq_left (sub_nonneg.2 h2)).symm
  · have h2 : min x w = x := by
      rcases h with h | h
      · exact min_eq_left h
      · exact (min_choice x w).resolve_right fun e => h (h1.trans e)
    have h3 : max 0 (highestRival b i) = x := by rw [h1, h2, max_eq_right hx]
    have h4 : x ≤ w := h2 ▸ min_le_right x w
    simp [h3, h4]
  · rw [budget_winProb_zero h1, zero_mul]
    split_ifs with h2
    · have h3 : min x w = x := (min_choice x w).resolve_right fun e => by
        rw [e] at h1; linarith
      rw [h3] at h1
      exact (max_eq_right (by linarith)).symm
    · rfl

theorem highestRival_const [Nontrivial ι] (c : ℝ) (i : ι) :
    highestRival (fun _ : ι => c) i = c := by
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun _ : ι => c) i
  exact hj

/-- **Proposition 4.2** (Krishna, p. 42), corrected. Let `x, w ≥ 0`, and `δ > 0`.

* Against all competing bids whose highest is not exactly `w`, the bid `min{x, w}` is optimal among
  all bids. For types with `x ≤ w` it is optimal against all competing bids.
* If `x > w`, "bidding `w` dominates bidding less": it is at least as good as each lower bid,
  whatever the competing bids, the tie included.
* Each other bid `z ≥ 0` is strictly worse than `min{x, w}` against some competing bids, whose
  highest is not `w`. -/
theorem proposition_4_2 [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) (i : ι) {x w : ℝ} (hx : 0 ≤ x)
    (hw : 0 ≤ w) :
    (∀ (b : ι → ℝ) (z : ℝ), (x ≤ w ∨ highestRival b i ≠ w) →
        budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
          budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w)) ∧
      (∀ (b : ι → ℝ) (z : ℝ), w < x → z ≤ w →
        budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
          budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w)) ∧
      ∀ z, 0 ≤ z → z ≠ min x w → ∃ c, 0 ≤ c ∧ c ≠ w ∧
        budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i z) i (x, w) <
          budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i (min x w)) i
            (x, w) := by
  have h1 : ∀ (b : ι → ℝ) (z : ℝ), (x ≤ w ∨ highestRival b i ≠ w) →
      budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
        budgetPayoff (secondPrice ι 0) δ (Function.update b i (min x w)) i (x, w) := fun b z h =>
    (secondPrice_budget_le hδ.le b i z x w).trans (secondPrice_budget_min δ b i hx hw h).ge
  refine ⟨h1, fun b z hwx hz => ?_, fun z hz hne => ?_⟩
  · by_cases h : highestRival b i = w
    · rcases hz.eq_or_lt with h2 | h2
      · rw [h2, min_eq_right hwx.le]
      · rw [secondPrice_budgetPayoff, secondPrice_budgetPayoff, highestRival_update,
          highestRival_update, budget_winProb_zero (h.symm ▸ h2), zero_mul, h, max_eq_right hw]
        simp only [le_refl, ↓reduceIte]
        exact mul_nonneg (winProb_nonneg _ _ _) (sub_nonneg.2 hwx.le)
    · exact h1 b z (Or.inr h)
  · have hm : 0 ≤ min x w := le_min hx hw
    rcases lt_or_gt_of_ne hne with h | h
    · -- a lower bid loses a profitable opportunity
      obtain ⟨c, hc1, hc2⟩ := exists_between h
      have hc0 : 0 ≤ c := hz.trans hc1.le
      have hcw : c < w := hc2.trans_le (min_le_right x w)
      have hcx : c < x := hc2.trans_le (min_le_left x w)
      have hr := highestRival_const c i
      refine ⟨c, hc0, hcw.ne, ?_⟩
      rw [secondPrice_budget_min δ _ i hx hw (Or.inr (hr.symm ▸ hcw.ne)),
        secondPrice_budgetPayoff, budget_winProb_zero (hr.symm ▸ hc1), zero_mul, hr,
        max_eq_right hc0]
      simp only [hcw.le, ↓reduceIte]
      exact lt_max_of_lt_left (sub_pos.2 hcx)
    · -- a higher bid wins at a price above the value or above the budget
      obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, min x w < c ∧ c < z ∧ c ≠ w := by
        obtain ⟨c, hc1, hc2⟩ := exists_between h
        by_cases e : c = w
        · obtain ⟨c', h3, h4⟩ := exists_between hc1
          exact ⟨c', h3, h4.trans hc2, (e ▸ h4).ne⟩
        · exact ⟨c, hc1, hc2, e⟩
      have hc0 : 0 ≤ c := hm.trans hc1.le
      have hr := highestRival_const c i
      refine ⟨c, hc0, hc3, ?_⟩
      rw [secondPrice_budgetPayoff δ (Function.update _ i (min x w)),
        budget_winProb_zero (hr.symm ▸ hc1), zero_mul, secondPrice_budgetPayoff,
        budget_winProb_one hz (hr.symm ▸ hc2), one_mul, highestRival_update, hr,
        max_eq_right hc0]
      simp only
      split_ifs with h2
      · refine sub_neg.2 (lt_of_not_ge fun h3 => ?_)
        exact absurd hc1 (not_lt.2 (le_min h3 h2))
      · linarith

/-- **p. 43** (Krishna): for types with `x ≤ w` "the budget constraint does not bind and the same
argument as in the unconstrained situation implies that it is a weakly dominant strategy to bid
`x`". -/
theorem claim_4_2_a [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) (i : ι) {x w : ℝ} (hx : 0 ≤ x)
    (hxw : x ≤ w) (b : ι → ℝ) (z : ℝ) :
    budgetPayoff (secondPrice ι 0) δ (Function.update b i z) i (x, w) ≤
      budgetPayoff (secondPrice ι 0) δ (Function.update b i x) i (x, w) := by
  have := (proposition_4_2 hδ i hx (hx.trans hxw)).1 b z (Or.inl hxw)
  rwa [min_eq_left hxw] at this

/-- The second-price auction as a game in which the types are the pairs in `[0, 1]²` and the bids
are nonnegative. -/
noncomputable def secondPriceBudgetGame (δ : ℝ) (S : SignalStructure fun _ : ι => typeSquare) :
    IncompleteGame (fun _ : ι => Set.Ici (0 : ℝ)) (fun _ : ι => typeSquare) where
  signals := S
  payoff i b t := budgetPayoff (secondPrice ι 0) δ (fun j => (b j : ℝ)) i (t i)

/-- **Proposition 4.2** (Krishna, p. 42) is false as printed, whatever the law of the types and the
penalty. No strategy is dominant, or even optimal against all bids at all types. For a type with
`x > w` the bid `w` is worse than a higher bid if the highest competing bid is exactly `w`: the
higher bid wins for sure, also at the price `w`. The step "he would have also won by bidding `w_i`"
fails in this case, in which the second-highest bid is not above the budget. -/
theorem proposition_4_2_printed_false [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ)
    (S : SignalStructure fun _ : ι => typeSquare) (i : ι) (α : typeSquare → Set.Ici (0 : ℝ)) :
    ¬ (secondPriceBudgetGame δ S).IsAlwaysOptimal i α ∧
      ¬ (secondPriceBudgetGame δ S).IsDominant i α := by
  have key : ¬ (secondPriceBudgetGame δ S).IsAlwaysOptimal i α := by
    intro h
    have hw : (0 : ℝ) ≤ 1 / 2 := by norm_num
    set t : typeSquare := ⟨((1 : ℝ), (1 / 2 : ℝ)), by constructor <;> constructor <;> norm_num⟩
      with ht
    have h' : ∀ c z : ℝ, 0 ≤ c → 0 ≤ z →
        budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i z) i (1, 1 / 2) ≤
          budgetPayoff (secondPrice ι 0) δ (Function.update (fun _ => c) i (α t : ℝ)) i
            (1, 1 / 2) := fun c z hc hz => by
      have := h (fun _ => t) (fun _ => ⟨c, hc⟩) ⟨z, hz⟩
      simpa only [secondPriceBudgetGame, coe_update] using this
    have ha : (0 : ℝ) ≤ α t := (α t).2
    rcases eq_or_ne ((α t : Set.Ici (0 : ℝ)) : ℝ) (1 / 2) with e | e
    · -- in a tie at the budget the bid `1` is better
      have h2 := h' (1 / 2) 1 hw zero_le_one
      have hr := highestRival_const (1 / 2) i
      rw [e, Function.update_eq_self_iff.2 rfl, secondPrice_budgetPayoff, secondPrice_budgetPayoff,
        highestRival_update, hr, max_eq_right hw,
        budget_winProb_one zero_le_one (hr.symm ▸ by norm_num)] at h2
      simp only [le_refl, ↓reduceIte, one_mul] at h2
      obtain ⟨j, hj⟩ := exists_ne i
      have hsum := sum_winProb (r := 0) (b := fun _ : ι => (1 / 2 : ℝ)) ⟨i, hw⟩
      have hjpos : 0 < winProb 0 (fun _ : ι => (1 / 2 : ℝ)) j :=
        winProb_pos_iff.2 (mem_winners.2 ⟨hw, fun _ => le_rfl⟩)
      have h3 := Finset.add_le_sum (f := fun j => winProb 0 (fun _ : ι => (1 / 2 : ℝ)) j)
        (s := Finset.univ) (fun k _ => winProb_nonneg _ _ _) (Finset.mem_univ i)
        (Finset.mem_univ j) hj.symm
      linarith
    · obtain ⟨-, -, h3⟩ := proposition_4_2 hδ i (x := 1) zero_le_one hw
      rw [min_eq_right (by norm_num)] at h3
      obtain ⟨c, hc, -, h4⟩ := h3 _ ha e
      exact absurd (h' c (1 / 2) hc hw) (not_le.2 h4)
  exact ⟨key, fun h => key h.isAlwaysOptimal⟩

/-! ### Equilibrium of the second-price auction -/

/-- **Proposition 4.2** (Krishna, p. 42), under the assumptions of the section. If the value-budget
pairs are independent draws from a law on `[0, 1]²` with a density, all bidders following
`B^II(x, w) = min{x, w}` is a Bayesian-Nash equilibrium: at every type the bid is optimal against
all bids. -/
theorem proposition_4_2_equilibrium [Nontrivial ι] {δ : ℝ} (hδ : 0 < δ) [IsProbabilityMeasure μ]
    (h : IsTypeLaw μ) :
    (budgetGame (secondPrice ι 0) δ (SignalStructure.indep fun _ => μ)).IsBNEOn
      (fun _ => typeSquare) fun _ t => min t.1 t.2 := by
  intro i t ht z
  have hB : AEMeasurable (fun t : ℝ × ℝ => min t.1 t.2) μ :=
    (measurable_fst.min measurable_snd).aemeasurable
  rw [budgetGame_interim (secondPrice_isMeasurable 0) δ hB,
    budgetGame_interim (secondPrice_isMeasurable 0) δ hB]
  have hbids : ∀ z, AEMeasurable (fun y : ι → ℝ × ℝ =>
      Function.update (fun j => min (y j).1 (y j).2) i z) (Measure.pi fun _ : ι => μ) := fun z => by
    have : Measurable fun y : ι → ℝ × ℝ => fun j => min (y j).1 (y j).2 := by fun_prop
    exact (measurable_update_left.comp this).aemeasurable
  have hint : ∀ z, Integrable (fun y : ι → ℝ × ℝ => budgetPayoff (secondPrice ι 0) δ
      (Function.update (fun j => min (y j).1 (y j).2) i z) i t) (Measure.pi fun _ : ι => μ) :=
    fun z => by
      refine Integrable.of_bound (C := 1 + δ) ((measurable_budgetPayoff (secondPrice_isMeasurable 0)
        δ i t).comp_aemeasurable (hbids z)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [secondPrice_budgetPayoff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (winProb_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (winProb_le_one _ _ _)).trans ?_
      split_ifs with h1
      · have h2 := le_max_left 0
          (highestRival (Function.update (fun j => min (y j).1 (y j).2) i z) i)
        have h3 := ht.1.1; have h4 := ht.1.2; have h5 := ht.2.2
        rw [abs_le]
        constructor <;> linarith
      · rw [abs_neg, abs_of_pos hδ]; linarith
  refine integral_mono_ae (hint z) (hint _) ?_
  have hne : ∀ᵐ y ∂(Measure.pi fun _ : ι => μ), ∀ j, min (y j).1 (y j).2 ≠ t.2 :=
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (h.min_null t.2))
  filter_upwards [hne] with y hy
  obtain ⟨j, -, hj⟩ := exists_highestRival_eq (fun j => min (y j).1 (y j).2) i
  exact (proposition_4_2 hδ i ht.1.1 ht.2.1).1 _ z (Or.inr (hj ▸ hy j))

end Krishna.Extensions
