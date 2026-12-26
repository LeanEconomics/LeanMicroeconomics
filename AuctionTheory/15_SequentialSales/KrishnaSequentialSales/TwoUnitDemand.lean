/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaSequentialSales.BidFunctions
import KrishnaFoundations.DistributionExamples
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two bidders with multiunit demand

The game of Problems 15.2 and 15.3 (Krishna, *Auction Theory*, pp. 224-225). Two objects are sold to
two bidders in two sequential second-price auctions. A bidder draws two values independently; his
value for the first unit is the larger one, `X₁`, and his marginal value for the second unit is the
smaller one, `X₂`.

* `TwoUnitPlan`: a bid for the first auction, and bids for the second auction, which depend on
  whether the bidder has won and on the announced price.
* `twoUnitProfit`: the profit from both auctions, ties being broken at random.
* `IsTwoUnitEq D σ`: `σ` is a symmetric equilibrium if both values are drawn from `D`.
* `secondStage_le`, `secondStage_truthful`: in the second auction it is optimal to bid the marginal
  value, whatever the other bidder does.
* `integral_typeLaw`: expectations over the pair `(X₁, X₂)`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist

/-- A plan for two auctions: the bid in the first one, and the bids in the second one after winning
or losing the first one, as functions of the announced price. -/
structure TwoUnitPlan where
  first : ℝ
  afterWin : ℝ → ℝ
  afterLoss : ℝ → ℝ

/-- The expected profit in the second auction of a bidder with the marginal value `v` and the bid
`c` against the bid `c'`: a second-price auction with random ties. -/
noncomputable def secondStage (v c c' : ℝ) : ℝ :=
  if c' < c then v - c' else if c = c' then (v - c') / 2 else 0

/-- The profit after winning the first auction against the bid of the plan `q`: the first unit has
the value `x.1`, the price is the other's bid, and the second unit has the value `x.2`. -/
noncomputable def profitWin (x : ℝ × ℝ) (p q : TwoUnitPlan) : ℝ :=
  x.1 - q.first + secondStage x.2 (p.afterWin q.first) (q.afterLoss q.first)

/-- The profit after losing the first auction: the announced price is the own bid, and in the second
auction the bidder competes for his first unit. -/
noncomputable def profitLose (x : ℝ × ℝ) (p q : TwoUnitPlan) : ℝ :=
  secondStage x.1 (p.afterLoss p.first) (q.afterWin p.first)

/-- The expected profit from both auctions of a bidder with the values `x` and the plan `p` against
the plan `q`. -/
noncomputable def twoUnitProfit (x : ℝ × ℝ) (p q : TwoUnitPlan) : ℝ :=
  if q.first < p.first then profitWin x p q
  else if p.first = q.first then (profitWin x p q + profitLose x p q) / 2
  else profitLose x p q

/-- Bidding the marginal value in the second auction gives `max(v - c', 0)`. -/
theorem secondStage_truthful (v c' : ℝ) : secondStage v v c' = max (v - c') 0 := by
  unfold secondStage
  split_ifs with h1 h2
  · exact (max_eq_left (by linarith)).symm
  · rw [h2]; simp
  · exact (max_eq_right (by linarith [not_lt.1 h1])).symm

/-- **The second auction** (Krishna, pp. 225-226): no bid is better than the marginal value,
whatever the other bidder bids. -/
theorem secondStage_le (v c c' : ℝ) : secondStage v c c' ≤ secondStage v v c' := by
  rw [secondStage_truthful]
  unfold secondStage
  split_ifs with h1 h2
  · exact le_max_left _ _
  · rcases le_total 0 (v - c') with h | h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · exact le_max_right _ _

/-! ### Types -/

/-- The values `(X₁, X₂)` that belong to the two draws `z`. -/
def drawType (z : ℝ × ℝ) : ℝ × ℝ := (max z.1 z.2, min z.1 z.2)

theorem measurable_drawType : Measurable drawType :=
  (measurable_fst.max measurable_snd).prodMk (measurable_fst.min measurable_snd)

/-- The law of the values `(X₁, X₂)` of a bidder. -/
noncomputable def typeLaw (D : ValueDist) : Measure (ℝ × ℝ) := (D.law.prod D.law).map drawType

variable {D : ValueDist}

theorem isProbabilityMeasure_typeLaw (D : ValueDist) : IsProbabilityMeasure (typeLaw D) := by
  have := D.isProbabilityMeasure_law
  exact ⟨by rw [typeLaw, Measure.map_apply measurable_drawType MeasurableSet.univ]; simp⟩

/-- `0 < X₂ < X₁` almost surely, and both values are in the support. -/
theorem ae_typeLaw (D : ValueDist) : ∀ᵐ x ∂(typeLaw D),
    x.2 < x.1 ∧ x.1 ∈ openSupport D.ω ∧ x.2 ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hm : MeasurableSet {x : ℝ × ℝ |
      x.2 < x.1 ∧ x.1 ∈ openSupport D.ω ∧ x.2 ∈ openSupport D.ω} :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      ((measurable_fst (measurableSet_openSupport _)).inter
        (measurable_snd (measurableSet_openSupport _)))
  rw [typeLaw, ae_map_iff measurable_drawType.aemeasurable hm]
  have h1 : ∀ᵐ z ∂(D.law.prod D.law), z.1 ∈ openSupport D.ω :=
    Measure.quasiMeasurePreserving_fst.ae D.ae_mem_openSupport
  have h2 : ∀ᵐ z ∂(D.law.prod D.law), z.2 ∈ openSupport D.ω :=
    Measure.quasiMeasurePreserving_snd.ae D.ae_mem_openSupport
  have h3 : ∀ᵐ z ∂(D.law.prod D.law), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
    refine Filter.Eventually.of_forall fun a => ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) a)] with c hc
    exact fun h => hc h.symm
  filter_upwards [h1, h2, h3] with z a1 a2 a3
  simp only [drawType]
  rcases lt_or_gt_of_ne a3 with h | h
  · rw [max_eq_right h.le, min_eq_left h.le]; exact ⟨h, a2, a1⟩
  · rw [max_eq_left h.le, min_eq_right h.le]; exact ⟨h, a1, a2⟩

/-- The expectation of a function of `(X₁, X₂)` is twice its integral over the draws with
`z₂ < z₁`. -/
theorem integral_typeLaw {G : ℝ × ℝ → ℝ} (hG : Integrable G (typeLaw D)) :
    Integrable ({x : ℝ × ℝ | x.2 < x.1}.indicator G) (D.law.prod D.law) ∧
    ∫ x, G x ∂(typeLaw D) =
      2 * ∫ z, {x : ℝ × ℝ | x.2 < x.1}.indicator G z ∂(D.law.prod D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hT : MeasurableSet {x : ℝ × ℝ | x.2 < x.1} := measurableSet_lt measurable_snd measurable_fst
  have hi : Integrable (fun z => G (drawType z)) (D.law.prod D.law) :=
    (integrable_map_measure hG.aestronglyMeasurable measurable_drawType.aemeasurable).1 hG
  have hi1 : Integrable ({x : ℝ × ℝ | x.2 < x.1}.indicator G) (D.law.prod D.law) := by
    refine (hi.indicator hT).congr (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ {x : ℝ × ℝ | x.2 < x.1}
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      have h : z.2 < z.1 := hz
      simp [drawType, max_eq_left h.le, min_eq_right h.le]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  refine ⟨hi1, ?_⟩
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (D.law.prod D.law)
      (D.law.prod D.law) := Measure.measurePreserving_swap
  have hi2 : Integrable (fun z => {x : ℝ × ℝ | x.2 < x.1}.indicator G z.swap)
      (D.law.prod D.law) := (hsw.integrable_comp hi1.aestronglyMeasurable).2 hi1
  have h3 : ∀ᵐ z ∂(D.law.prod D.law), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
    refine Filter.Eventually.of_forall fun a => ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) a)] with c hc
    exact fun h => hc h.symm
  have hsum : (fun z => G (drawType z)) =ᵐ[D.law.prod D.law] fun z =>
      {x : ℝ × ℝ | x.2 < x.1}.indicator G z + {x : ℝ × ℝ | x.2 < x.1}.indicator G z.swap := by
    filter_upwards [h3] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [Set.indicator_of_notMem (show z ∉ {x : ℝ × ℝ | x.2 < x.1} from h.not_gt),
        Set.indicator_of_mem (show z.swap ∈ {x : ℝ × ℝ | x.2 < x.1} from h), zero_add]
      simp [drawType, max_eq_right h.le, min_eq_left h.le, Prod.swap]
    · rw [Set.indicator_of_mem (show z ∈ {x : ℝ × ℝ | x.2 < x.1} from h),
        Set.indicator_of_notMem (show z.swap ∉ {x : ℝ × ℝ | x.2 < x.1} from h.not_gt), add_zero]
      simp [drawType, max_eq_left h.le, min_eq_right h.le]
  have hswi : ∫ z, {x : ℝ × ℝ | x.2 < x.1}.indicator G z.swap ∂(D.law.prod D.law) =
      ∫ z, {x : ℝ × ℝ | x.2 < x.1}.indicator G z ∂(D.law.prod D.law) := by
    have hmap := integral_map (μ := D.law.prod D.law) hsw.measurable.aemeasurable
      (f := {x : ℝ × ℝ | x.2 < x.1}.indicator G) (by
        rw [hsw.map_eq]; exact hi1.aestronglyMeasurable)
    rw [hsw.map_eq] at hmap
    exact hmap.symm
  rw [typeLaw, integral_map measurable_drawType.aemeasurable hG.aestronglyMeasurable,
    integral_congr_ae hsum, integral_add hi1 hi2, hswi]
  ring

/-- Expectations over `(X₁, X₂)`, the larger value first. -/
theorem integral_typeLaw_high {G : ℝ × ℝ → ℝ} (hG : Integrable G (typeLaw D)) :
    ∫ x, G x ∂(typeLaw D) = 2 * ∫ t, ∫ u in Set.Iio t, G (t, u) ∂D.law ∂D.law := by
  have := D.isProbabilityMeasure_law
  obtain ⟨h1, h2⟩ := integral_typeLaw hG
  rw [h2, integral_prod _ h1]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_indicator measurableSet_Iio]
  rfl

/-- Expectations over `(X₁, X₂)`, the smaller value first. -/
theorem integral_typeLaw_low {G : ℝ × ℝ → ℝ} (hG : Integrable G (typeLaw D)) :
    ∫ x, G x ∂(typeLaw D) = 2 * ∫ u, ∫ t in Set.Ioi u, G (t, u) ∂D.law ∂D.law := by
  have := D.isProbabilityMeasure_law
  obtain ⟨h1, h2⟩ := integral_typeLaw hG
  rw [h2, integral_prod_symm _ h1]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [← integral_indicator measurableSet_Ioi]
  rfl

/-! ### Equilibrium -/

/-- The expected profit of a bidder with the values `x` and the plan `p`, if the other bidder
follows `σ` and his values are drawn from `D`. -/
noncomputable def twoUnitPayoff (D : ValueDist) (σ : ℝ × ℝ → TwoUnitPlan) (x : ℝ × ℝ)
    (p : TwoUnitPlan) : ℝ := ∫ y, twoUnitProfit x p (σ y) ∂(typeLaw D)

/-- `σ` is a symmetric equilibrium: for all values `x₂ ≤ x₁` in `[0, ω]`, the plan `σ x` is optimal
against all plans. -/
def IsTwoUnitEq (D : ValueDist) (σ : ℝ × ℝ → TwoUnitPlan) : Prop :=
  ∀ x : ℝ × ℝ, x.1 ∈ closedSupport D.ω → x.2 ∈ closedSupport D.ω → x.2 ≤ x.1 →
    ∀ p, twoUnitPayoff D σ x p ≤ twoUnitPayoff D σ x (σ x)

/-- The strategy with the first bid `β x` that is truthful in the second auction: the bid is the
marginal value, `x₂` after winning and `x₁` after losing, whatever price has been announced. -/
def truthfulSecond (β : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : TwoUnitPlan where
  first := β x
  afterWin := fun _ => x.2
  afterLoss := fun _ => x.1

/-- The profit after winning against a bidder with the values `y` who is truthful in the second
auction, if the second bid is optimal. -/
noncomputable def bestWin (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) : ℝ := x.1 - β y + max (x.2 - y.1) 0

/-- The same after losing. -/
def bestLose (x y : ℝ × ℝ) : ℝ := max (x.1 - y.2) 0

theorem profitWin_le (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) (p : TwoUnitPlan) :
    profitWin x p (truthfulSecond β y) ≤ bestWin β x y := by
  have h := secondStage_le x.2 (p.afterWin (β y)) y.1
  rw [secondStage_truthful] at h
  simp only [profitWin, truthfulSecond, bestWin]
  linarith

theorem profitLose_le (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) (p : TwoUnitPlan) :
    profitLose x p (truthfulSecond β y) ≤ bestLose x y := by
  have h := secondStage_le x.1 (p.afterLoss p.first) y.2
  rwa [secondStage_truthful] at h

theorem profitWin_truthful (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) :
    profitWin x (truthfulSecond β x) (truthfulSecond β y) = bestWin β x y := by
  simp only [profitWin, truthfulSecond, bestWin, secondStage_truthful]

theorem profitLose_truthful (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) :
    profitLose x (truthfulSecond β x) (truthfulSecond β y) = bestLose x y := by
  simp only [profitLose, truthfulSecond, bestLose, secondStage_truthful]

/-- The profit from the first bid `c` if the second bids are optimal. -/
noncomputable def bestProfit (β : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (c : ℝ) (y : ℝ × ℝ) : ℝ :=
  if β y < c then bestWin β x y
  else if c = β y then (bestWin β x y + bestLose x y) / 2
  else bestLose x y

theorem twoUnitProfit_le (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) (p : TwoUnitPlan) :
    twoUnitProfit x p (truthfulSecond β y) ≤ bestProfit β x p.first y := by
  have h1 := profitWin_le β x y p
  have h2 := profitLose_le β x y p
  unfold twoUnitProfit bestProfit
  change (if β y < p.first then _ else if p.first = β y then _ else _) ≤ _
  split_ifs <;> linarith

theorem twoUnitProfit_truthful (β : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) :
    twoUnitProfit x (truthfulSecond β x) (truthfulSecond β y) = bestProfit β x (β x) y := by
  unfold twoUnitProfit bestProfit
  rw [profitWin_truthful, profitLose_truthful]
  rfl

theorem integrable_bestProfit {β : ℝ × ℝ → ℝ} (hβ : Measurable β) {x : ℝ × ℝ}
    (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2) (c : ℝ)
    (hβi : Integrable β (typeLaw D)) : Integrable (bestProfit β x c) (typeLaw D) := by
  have := isProbabilityMeasure_typeLaw D
  have hW : Measurable (bestWin β x) := (measurable_const.sub hβ).add
    ((measurable_const.sub measurable_fst).max measurable_const)
  have hL : Measurable (bestLose x) := (measurable_const.sub measurable_snd).max measurable_const
  have hm : Measurable (bestProfit β x c) :=
    Measurable.ite (measurableSet_lt hβ measurable_const) hW
      (Measurable.ite (measurableSet_eq_fun measurable_const hβ) ((hW.add hL).div_const 2) hL)
  refine Integrable.mono' (g := fun y => x.1 + x.2 + |β y|)
    ((integrable_const _).add hβi.abs) hm.aestronglyMeasurable ?_
  filter_upwards [ae_typeLaw D] with y hy
  have h1 := hy.2.1.1
  have h2 := hy.2.2.1
  have a1 : max (x.2 - y.1) 0 ∈ Set.Icc 0 x.2 := ⟨le_max_right _ _, max_le (by linarith) hx2⟩
  have a2 : max (x.1 - y.2) 0 ∈ Set.Icc 0 x.1 := ⟨le_max_right _ _, max_le (by linarith) hx1⟩
  have a3 := neg_abs_le (β y)
  have a4 := le_abs_self (β y)
  rw [Real.norm_eq_abs, abs_le]
  unfold bestProfit bestWin bestLose
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  split_ifs <;> constructor <;> linarith

/-- To prove that a strategy that is truthful in the second auction is an equilibrium, it is enough
to compare the first bids. -/
theorem isTwoUnitEq_of_first {β : ℝ × ℝ → ℝ} (hβ : Measurable β) (hβi : Integrable β (typeLaw D))
    (h0 : ∀ x : ℝ × ℝ, x.1 ∈ closedSupport D.ω → x.2 ∈ closedSupport D.ω → x.2 ≤ x.1 →
      0 ≤ ∫ y, bestProfit β x (β x) y ∂(typeLaw D))
    (h : ∀ x : ℝ × ℝ, x.1 ∈ closedSupport D.ω → x.2 ∈ closedSupport D.ω → x.2 ≤ x.1 → ∀ c,
      ∫ y, bestProfit β x c y ∂(typeLaw D) ≤ ∫ y, bestProfit β x (β x) y ∂(typeLaw D)) :
    IsTwoUnitEq D (truthfulSecond β) := by
  intro x h1 h2 h21 p
  have he : twoUnitPayoff D (truthfulSecond β) x (truthfulSecond β x) =
      ∫ y, bestProfit β x (β x) y ∂(typeLaw D) := by
    simp only [twoUnitPayoff, twoUnitProfit_truthful]
  rw [he, twoUnitPayoff]
  by_cases hint : Integrable (fun y => twoUnitProfit x p (truthfulSecond β y)) (typeLaw D)
  · exact (integral_mono hint (integrable_bestProfit hβ h1.1 h2.1 p.first hβi)
      fun y => twoUnitProfit_le β x y p).trans (h x h1 h2 h21 p.first)
  · rw [integral_undef hint]
    exact h0 x h1 h2 h21

/-! ### Prices -/

/-- The first price: the lower of the two first bids. -/
noncomputable def firstPriceOf (β : ℝ × ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := min (β v.1) (β v.2)

/-- The second price: the lower of the two second bids, the winner of the first auction bidding his
lower value and the loser his higher value; an average if the first bids are equal. -/
noncomputable def secondPriceOf (β : ℝ × ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if β v.2 < β v.1 then min v.1.2 v.2.1
  else if β v.1 = β v.2 then (min v.1.2 v.2.1 + min v.2.2 v.1.1) / 2
  else min v.2.2 v.1.1

/-- The law of the values of both bidders. -/
noncomputable abbrev pairLaw (D : ValueDist) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (typeLaw D).prod (typeLaw D)

/-- The expectation of a symmetric function of the two bidders' values is twice its integral over
the event that the first bidder wins the first auction. -/
theorem integral_symmetric {β : ℝ × ℝ → ℝ} (hβ : Measurable β)
    (hne : ∀ᵐ v ∂(pairLaw D), β v.1 ≠ β v.2) {Q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hQ : Integrable Q (pairLaw D)) (hs : ∀ v, Q v.swap = Q v) :
    ∫ v, Q v ∂(pairLaw D) =
      2 * ∫ y, ∫ x, {x | β y < β x}.indicator (fun x => Q (x, y)) x ∂(typeLaw D) ∂(typeLaw D) := by
  have := isProbabilityMeasure_typeLaw D
  set E : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {v | β v.2 < β v.1} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt (hβ.comp measurable_snd) (hβ.comp measurable_fst)
  have hsw : MeasurePreserving (Prod.swap : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) (pairLaw D)
      (pairLaw D) := Measure.measurePreserving_swap
  have hi1 := hQ.indicator hEm
  have hi2 : Integrable (fun v => E.indicator Q v.swap) (pairLaw D) :=
    (hsw.integrable_comp hi1.aestronglyMeasurable).2 hi1
  have hsum : Q =ᵐ[pairLaw D] fun v => E.indicator Q v + E.indicator Q v.swap := by
    filter_upwards [hne] with v hv
    rcases lt_or_gt_of_ne hv with h | h
    · rw [Set.indicator_of_notMem (show v ∉ E from h.not_gt),
        Set.indicator_of_mem (show v.swap ∈ E from h), zero_add, hs]
    · rw [Set.indicator_of_mem (show v ∈ E from h),
        Set.indicator_of_notMem (show v.swap ∉ E from h.not_gt), add_zero]
  have hswi : ∫ v, E.indicator Q v.swap ∂(pairLaw D) = ∫ v, E.indicator Q v ∂(pairLaw D) := by
    have hmap := integral_map (μ := pairLaw D) hsw.measurable.aemeasurable
      (f := E.indicator Q) (by rw [hsw.map_eq]; exact hi1.aestronglyMeasurable)
    rw [hsw.map_eq] at hmap
    exact hmap.symm
  rw [integral_congr_ae hsum, integral_add hi1 hi2, hswi, integral_prod_symm _ hi1, two_mul]
  rfl

theorem firstPriceOf_swap (β : ℝ × ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    firstPriceOf β v.swap = firstPriceOf β v := min_comm _ _

theorem secondPriceOf_swap (β : ℝ × ℝ → ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    secondPriceOf β v.swap = secondPriceOf β v := by
  unfold secondPriceOf
  simp only [Prod.fst_swap, Prod.snd_swap]
  rcases lt_trichotomy (β v.1) (β v.2) with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp only [h, lt_irrefl, ↓reduceIte]; ring
  · simp [h, h.not_gt, h.ne]

theorem measurable_firstPriceOf {β : ℝ × ℝ → ℝ} (hβ : Measurable β) :
    Measurable (firstPriceOf β) := (hβ.comp measurable_fst).min (hβ.comp measurable_snd)

theorem measurable_secondPriceOf {β : ℝ × ℝ → ℝ} (hβ : Measurable β) :
    Measurable (secondPriceOf β) := by
  have h1 := hβ.comp (measurable_fst : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1)
  have h2 := hβ.comp (measurable_snd : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.2)
  have a1 : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => min v.1.2 v.2.1 :=
    (measurable_snd.comp measurable_fst).min (measurable_fst.comp measurable_snd)
  have a2 : Measurable fun v : (ℝ × ℝ) × (ℝ × ℝ) => min v.2.2 v.1.1 :=
    (measurable_snd.comp measurable_snd).min (measurable_fst.comp measurable_fst)
  exact Measurable.ite (measurableSet_lt h2 h1) a1
    (Measurable.ite (measurableSet_eq_fun h1 h2) ((a1.add a2).div_const 2) a2)

/-- The conditional expectation of the second price given the first one, from the integral over the
other bidder's values. If for almost all values `y` of the loser
`E[g(P₁) P₂; β y < β X] = E[g(P₁) h(P₁); β y < β X]` after integration over `y`, for all bounded
measurable `g`, then `E[P₂ given P₁] = h(P₁)`. -/
theorem condExp_secondPrice {β : ℝ × ℝ → ℝ} (hβ : Measurable β)
    (hne : ∀ᵐ v ∂(pairLaw D), β v.1 ≠ β v.2) {h : ℝ → ℝ} (hh : Measurable h)
    (hi : Integrable (secondPriceOf β) (pairLaw D))
    (hih : Integrable (fun v => h (firstPriceOf β v)) (pairLaw D))
    (key : ∀ B : Set ℝ, MeasurableSet B →
      ∫ y, B.indicator (fun _ => 1) (β y) * ∫ x, {x : ℝ × ℝ | β y < β x}.indicator
          (fun x => min x.2 y.1) x ∂(typeLaw D) ∂(typeLaw D) =
      ∫ y, B.indicator (fun _ => 1) (β y) * (h (β y) *
        (typeLaw D).real {x | β y < β x}) ∂(typeLaw D)) :
    (fun v => h (firstPriceOf β v)) =ᵐ[pairLaw D]
      (pairLaw D)[secondPriceOf β | MeasurableSpace.comap (firstPriceOf β) inferInstance] := by
  have := isProbabilityMeasure_typeLaw D
  have hP := measurable_firstPriceOf hβ
  refine ae_eq_condExp_of_forall_setIntegral_eq hP.comap_le hi
    (fun s _ _ => hih.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨B, hB, rfl⟩ := hs
    have hBm : MeasurableSet (firstPriceOf β ⁻¹' B) := hP hB
    have e : ∀ {Q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}, Integrable Q (pairLaw D) → (∀ v, Q v.swap = Q v) →
        ∫ v in firstPriceOf β ⁻¹' B, Q v ∂(pairLaw D) =
        2 * ∫ y, B.indicator (fun _ => 1) (β y) * ∫ x, {x : ℝ × ℝ | β y < β x}.indicator
          (fun x => Q (x, y)) x ∂(typeLaw D) ∂(typeLaw D) := by
      intro Q hQ hs
      rw [← integral_indicator hBm, integral_symmetric hβ hne (hQ.indicator hBm) fun v => ?_]
      · congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ {x : ℝ × ℝ | β y < β x}
        · simp only [Set.indicator_of_mem hx]
          have hmin : firstPriceOf β (x, y) = β y := min_eq_right (le_of_lt hx)
          by_cases hyB : β y ∈ B
          · rw [Set.indicator_of_mem hyB, one_mul, Set.indicator_of_mem]
            simpa only [Set.mem_preimage, hmin] using hyB
          · rw [Set.indicator_of_notMem hyB, zero_mul, Set.indicator_of_notMem]
            simpa only [Set.mem_preimage, hmin] using hyB
        · simp only [Set.indicator_of_notMem hx, mul_zero]
      · by_cases hv : v ∈ firstPriceOf β ⁻¹' B
        · rw [Set.indicator_of_mem hv, Set.indicator_of_mem, hs]
          simpa only [Set.mem_preimage, firstPriceOf_swap] using hv
        · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem]
          simpa only [Set.mem_preimage, firstPriceOf_swap] using hv
    rw [e hi (secondPriceOf_swap β), e hih fun v => by rw [firstPriceOf_swap]]
    congr 1
    refine Eq.trans ?_ (key B hB).symm |>.trans ?_
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      congr 1
      have hm : MeasurableSet {x : ℝ × ℝ | β y < β x} := measurableSet_lt measurable_const hβ
      rw [integral_indicator hm, setIntegral_congr_fun hm (g := fun _ => h (β y)) fun x hx => by
        simp only [firstPriceOf]; rw [min_eq_right (le_of_lt hx)], setIntegral_const, smul_eq_mul,
        mul_comm]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ {x : ℝ × ℝ | β y < β x}
      · simp only [Set.indicator_of_mem hx]
        exact (ite_eq_left (show β y < β x from hx)).symm
      · simp only [Set.indicator_of_notMem hx]
  · exact (hh.comp (comap_measurable _)).aestronglyMeasurable

end Krishna.SequentialSales
