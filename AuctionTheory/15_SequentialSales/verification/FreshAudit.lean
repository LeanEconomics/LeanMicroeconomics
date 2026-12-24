import KrishnaFoundations.Distributions
import KrishnaFoundations.OrderStatistics
import KrishnaFoundations.OrderStatisticsLaws
import KrishnaFoundations.ProductMeasures
import KrishnaPrivateValues.HighestRivalValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import KrishnaPrivateValues.SymmetricModel
import Mathlib.Probability.Martingale.Basic
import Mathlib.Data.Fin.VecNotation
import KrishnaFoundations.DistributionExamples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Sequential auctions of identical objects

Krishna, *Auction Theory*, §15.1 and §15.2 (pp. 213-214, 221): `K` identical objects are sold one
after the other to `N > K` bidders, each of whom has use for one object. After each sale the price
is announced. A bidder who has won leaves.

* A *record* is the list of pairs (winner, price) of the auctions held so far; `active r` is the set
  of bidders who have not yet won, and `announced r` is the list of announced prices.
* A *plan* of a bidder gives his bid as a function of the announced prices; the number of prices
  tells the period. A *strategy* is a plan for each value, `σ x h = β_{k+1}(x, p₁, …, p_k)` for
  `h = [p₁, …, p_k]`.
* `expect R s Φ m r`: the expected value of the final record's `Φ`, if `m` more auctions are held
  after the record `r`, the bidders follow the plans `s`, and each highest active bidder wins with
  the same probability. `R` is the price rule: `firstRule` or `secondRule`.
* `interimPayoff`: the expected profit of bidder `i` with value `x` and any plan `a`, as an integral
  over the values of the others, who follow the strategy `σ`.
* `IsSymmetricEq`: the plan `σ x` is optimal against every plan, for every value `x ∈ [0, ω]`.

Bids are arbitrary real numbers. A plan may depend on the prices in every possible way, so the
equilibrium condition covers deviations in several periods and deviations that depend on the
history. A plan need not be measurable. For a measurable plan the integrand is measurable
(`measurable_expect`) and it is bounded above, so that an integral which does not exist, and is `0`
by convention, stands for the expected profit `-∞`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Records -/

/-- The bidders who have not yet won an object. -/
def active (r : List (ι × ℝ)) : Finset ι := Finset.univ.filter fun j => j ∉ r.map Prod.fst

omit [Fintype ι] [DecidableEq ι] in
/-- The announced prices, in the order of the sales. -/
def announced (r : List (ι × ℝ)) : List ℝ := r.map Prod.snd

theorem mem_active {r : List (ι × ℝ)} {j : ι} : j ∈ active r ↔ j ∉ r.map Prod.fst := by
  simp [active]

@[simp] theorem active_nil : active ([] : List (ι × ℝ)) = Finset.univ := by simp [active]

/-- The winner leaves. -/
theorem active_append (r : List (ι × ℝ)) (w : ι) (p : ℝ) :
    active (r ++ [(w, p)]) = (active r).erase w := by
  ext j
  simp only [mem_active, List.map_append, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton, Finset.mem_erase, not_or]
  tauto

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem announced_nil : announced ([] : List (ι × ℝ)) = [] := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem announced_append (r : List (ι × ℝ)) (w : ι) (p : ℝ) :
    announced (r ++ [(w, p)]) = announced r ++ [p] := by simp [announced]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem length_announced (r : List (ι × ℝ)) : (announced r).length = r.length := by
  simp [announced]

/-! ### One auction -/

omit [Fintype ι] [DecidableEq ι] in
/-- The highest bidders among the bidders in `A`. -/
noncomputable def topBidders (A : Finset ι) (b : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i => ∀ j ∈ A, b j ≤ b i) (Classical.decPred _) A

omit [Fintype ι] [DecidableEq ι] in
theorem mem_topBidders {A : Finset ι} {b : ι → ℝ} {i : ι} :
    i ∈ topBidders A b ↔ i ∈ A ∧ ∀ j ∈ A, b j ≤ b i := by simp [topBidders]

omit [Fintype ι] [DecidableEq ι] in
/-- Somebody makes the highest bid. -/
theorem topBidders_nonempty {A : Finset ι} (hA : A.Nonempty) (b : ι → ℝ) :
    (topBidders A b).Nonempty := by
  obtain ⟨i, hi, h⟩ := A.exists_max_image b hA
  exact ⟨i, mem_topBidders.2 ⟨hi, h⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A bidder who bids more than all others is the only highest bidder. -/
theorem topBidders_eq_singleton {A : Finset ι} {b : ι → ℝ} {i : ι} (hi : i ∈ A)
    (h : ∀ j ∈ A, j ≠ i → b j < b i) : topBidders A b = {i} := by
  ext j
  rw [mem_topBidders, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, hle⟩
    by_contra hne
    exact absurd (hle i hi) (not_le.2 (h j hj hne))
  · rintro rfl
    refine ⟨hi, fun k hk => ?_⟩
    by_cases hkj : k = j
    · rw [hkj]
    · exact (h k hk hkj).le

omit [Fintype ι] [DecidableEq ι] in
theorem topBidders_congr {A : Finset ι} {b b' : ι → ℝ} (h : ∀ j ∈ A, b j = b' j) :
    topBidders A b = topBidders A b' := by
  ext i
  simp only [mem_topBidders]
  refine and_congr_right fun hi => forall₂_congr fun j hj => ?_
  rw [h i hi, h j hj]

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- A price rule: the price paid by the winner, given the active bidders and their bids. -/
abbrev PriceRule := Finset ι → (ι → ℝ) → ι → ℝ

omit [Fintype ι] [DecidableEq ι] in
variable (ι) in
/-- Krishna, p. 213: in a first-price auction the winner pays his bid. -/
def firstRule : PriceRule ι := fun _ b w => b w

omit [Fintype ι] in
variable (ι) in
/-- Krishna, p. 221: in a second-price auction the winner pays the highest of the other active
bidders' bids. -/
noncomputable def secondRule : PriceRule ι :=
  fun A b w => orderStat 1 fun j : {j // j ∈ A.erase w} => b j

omit [Fintype ι] [DecidableEq ι] in
/-- The price depends on the bids of the active bidders only. -/
def IsLocalRule (R : PriceRule ι) : Prop :=
  ∀ A b b' w, w ∈ A → (∀ j ∈ A, b j = b' j) → R A b w = R A b' w

omit [Fintype ι] [DecidableEq ι] in
theorem isLocalRule_first : IsLocalRule (firstRule ι) := fun _ _ _ w hw h => h w hw

omit [Fintype ι] in
theorem isLocalRule_second : IsLocalRule (secondRule ι) := fun A b b' w _ h => by
  unfold secondRule
  congr 1
  funext j
  exact h j (Finset.mem_of_mem_erase j.2)

/-! ### The sequence of auctions -/

/-- The expected value of `Φ` at the final record, if `m` more auctions are held after the record
`r`, bidder `j` bids `s j h` when the prices `h` have been announced, and each highest active bidder
wins with equal probability. -/
noncomputable def expect (R : PriceRule ι) (s : ι → List ℝ → ℝ) (Φ : List (ι × ℝ) → ℝ) :
    ℕ → List (ι × ℝ) → ℝ
  | 0, r => Φ r
  | m + 1, r =>
      ((topBidders (active r) fun j => s j (announced r)).card : ℝ)⁻¹ *
        ∑ w ∈ topBidders (active r) (fun j => s j (announced r)),
          expect R s Φ m (r ++ [(w, R (active r) (fun j => s j (announced r)) w)])

variable {R : PriceRule ι} {s : ι → List ℝ → ℝ} {Φ : List (ι × ℝ) → ℝ}

@[simp] theorem expect_zero (r : List (ι × ℝ)) : expect R s Φ 0 r = Φ r := rfl

theorem expect_succ (m : ℕ) (r : List (ι × ℝ)) : expect R s Φ (m + 1) r =
      ((topBidders (active r) fun j => s j (announced r)).card : ℝ)⁻¹ *
        ∑ w ∈ topBidders (active r) (fun j => s j (announced r)),
          expect R s Φ m (r ++ [(w, R (active r) (fun j => s j (announced r)) w)]) := rfl

/-- If one active bidder bids more than all others, he wins. -/
theorem expect_succ_of_lt {m : ℕ} {r : List (ι × ℝ)} {w : ι} (hw : w ∈ active r)
    (h : ∀ j ∈ active r, j ≠ w → s j (announced r) < s w (announced r)) :
    expect R s Φ (m + 1) r =
      expect R s Φ m (r ++ [(w, R (active r) (fun j => s j (announced r)) w)]) := by
  rw [expect_succ, topBidders_eq_singleton hw h]
  simp

/-- An average of numbers in a convex set of reals lies in the set. -/
theorem expect_succ_mem {m : ℕ} {r : List (ι × ℝ)} (hr : (active r).Nonempty) {C : Set ℝ}
    (hC : Convex ℝ C)
    (h : ∀ w ∈ topBidders (active r) (fun j => s j (announced r)),
      expect R s Φ m (r ++ [(w, R (active r) (fun j => s j (announced r)) w)]) ∈ C) :
    expect R s Φ (m + 1) r ∈ C := by
  have hne := topBidders_nonempty hr fun j => s j (announced r)
  have hc : ((topBidders (active r) fun j => s j (announced r)).card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  rw [expect_succ, Finset.mul_sum]
  refine hC.sum_mem (fun _ _ => by positivity) ?_ h
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- Only the plans of the active bidders matter. -/
theorem expect_congr (hR : IsLocalRule R) {s s' : ι → List ℝ → ℝ} (m : ℕ) :
    ∀ r : List (ι × ℝ), (∀ j ∈ active r, s j = s' j) →
      expect R s Φ m r = expect R s' Φ m r := by
  induction m with
  | zero => exact fun r _ => rfl
  | succ m ih =>
    intro r h
    have hb : ∀ j ∈ active r, s j (announced r) = s' j (announced r) := fun j hj => by rw [h j hj]
    rw [expect_succ, expect_succ, topBidders_congr hb]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hR _ _ _ w (mem_topBidders.1 hw).1 hb]
    refine ih _ fun j hj => h j ?_
    rw [active_append] at hj
    exact Finset.mem_of_mem_erase hj

theorem card_active_append {r : List (ι × ℝ)} {w : ι} (hw : w ∈ active r) (p : ℝ) :
    (active (r ++ [(w, p)])).card = (active r).card - 1 := by
  rw [active_append, Finset.card_erase_of_mem hw]

/-- Induction over the possible developments of the sale. If `Φ` lies in the convex set `C` at every
final record that can be reached, so does its expected value. The predicate `Q` is an invariant of
the reachable records. -/
theorem expect_mem {C : Set ℝ} (hC : Convex ℝ C) (Q : List (ι × ℝ) → Prop)
    (hQ : ∀ r, Q r → ∀ w ∈ active r,
      Q (r ++ [(w, R (active r) (fun j => s j (announced r)) w)])) (hΦ : ∀ r, Q r → Φ r ∈ C)
    (m : ℕ) : ∀ r, m ≤ (active r).card → Q r → expect R s Φ m r ∈ C := by
  induction m with
  | zero => exact fun r _ hr => hΦ r hr
  | succ m ih =>
    intro r hm hr
    refine expect_succ_mem (Finset.card_pos.1 (by omega)) hC fun w hw => ?_
    have hw' := (mem_topBidders.1 hw).1
    exact ih _ (by rw [card_active_append hw']; omega) (hQ r hr w hw')

/-! ### Profit -/

omit [Fintype ι] in
/-- The profit of bidder `i` with value `x` at the end of the sale: the value less the price if he
has won an object, and `0` otherwise. -/
def profit (i : ι) (x : ℝ) (r : List (ι × ℝ)) : ℝ :=
  (r.map fun q => if q.1 = i then x - q.2 else 0).sum

omit [Fintype ι] in
theorem profit_append (i : ι) (x : ℝ) (r : List (ι × ℝ)) (w : ι) (p : ℝ) :
    profit i x (r ++ [(w, p)]) = profit i x r + if w = i then x - p else 0 := by
  simp [profit]

/-- A bidder who has not won has no profit. -/
theorem profit_of_mem_active {i : ι} {r : List (ι × ℝ)} (h : i ∈ active r) (x : ℝ) :
    profit i x r = 0 := by
  rw [mem_active] at h
  unfold profit
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  have : q.1 ≠ i := fun hqi => h (hqi ▸ List.mem_map_of_mem hq)
  simp [this]

/-- After he has won, a bidder's profit does not change. -/
theorem expect_profit_of_notMem {i : ι} (x : ℝ) {m : ℕ} {r : List (ι × ℝ)}
    (hm : m ≤ (active r).card) (hi : i ∉ active r) :
    expect R s (profit i x) m r = profit i x r := by
  refine expect_mem (R := R) (s := s) (Φ := profit i x) (convex_singleton (profit i x r))
    (fun r' => i ∉ active r' ∧ profit i x r' = profit i x r) (fun r' hr' w hw => ?_)
    (fun r' hr' => hr'.2) m r hm ⟨hi, rfl⟩
  have hwi : w ≠ i := fun h => hr'.1 (h ▸ hw)
  refine ⟨fun h => ?_, ?_⟩
  · rw [active_append] at h
    exact hr'.1 (Finset.mem_of_mem_erase h)
  · rw [profit_append]; simp [hwi, hr'.2]

/-- The profit of a bidder who wins the present auction at the price `p`. -/
theorem expect_profit_win {i : ι} (x : ℝ) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m + 1 ≤ (active r).card) (p : ℝ) :
    expect R s (profit i x) m (r ++ [(i, p)]) = x - p := by
  rw [expect_profit_of_notMem x (by rw [card_active_append hi]; omega)
    (by rw [active_append]; simp), profit_append, profit_of_mem_active hi]
  simp

/-! ### Strategies and equilibrium -/

omit [Fintype ι] [DecidableEq ι] in
/-- A bidding strategy (Krishna, p. 213): the bid as a function of the own value and of the prices
announced so far. -/
abbrev Strategy := ℝ → List ℝ → ℝ

omit [Fintype ι] in
/-- The plans that are carried out if bidder `i` uses the plan `a` and each other bidder `j` follows
the strategy `σ` with the value `y j`. -/
def plansAt (σ : Strategy) (i : ι) (a : List ℝ → ℝ) (y : ι → ℝ) : ι → List ℝ → ℝ :=
  Function.update (fun j => σ (y j)) i a

omit [Fintype ι] in
@[simp] theorem plansAt_self (σ : Strategy) (i : ι) (a : List ℝ → ℝ) (y : ι → ℝ) :
    plansAt σ i a y i = a := Function.update_self _ _ _

omit [Fintype ι] in
theorem plansAt_of_ne (σ : Strategy) {i j : ι} (a : List ℝ → ℝ) (y : ι → ℝ) (h : j ≠ i) :
    plansAt σ i a y j = σ (y j) := Function.update_of_ne h _ _

/-- The expected profit of bidder `i` with value `x` who uses the plan `a` after the record `r`,
when `m` more objects are sold, the others follow `σ`, and `i` believes that the others' values have
the joint law `ν`. The values of `i` himself and of those who have won do not matter. -/
noncomputable def continuationPayoff (R : PriceRule ι) (σ : Strategy) (ν : Measure (ι → ℝ)) (m : ℕ)
    (r : List (ι × ℝ)) (i : ι) (x : ℝ) (a : List ℝ → ℝ) : ℝ :=
  ∫ y, expect R (plansAt σ i a y) (profit i x) m r ∂ν

/-- The expected profit, before the first of `K` auctions, of bidder `i` with value `x` who uses the
plan `a`, if the others' values are independent draws from `D` and the others follow `σ`. -/
noncomputable def interimPayoff (R : PriceRule ι) (D : ValueDist) (K : ℕ) (σ : Strategy) (i : ι)
    (x : ℝ) (a : List ℝ → ℝ) : ℝ :=
  continuationPayoff R σ (Measure.pi fun _ => D.law) K [] i x a

/-- **Symmetric equilibrium** of the sequential auction of `K` objects: for every bidder `i` and
every value `x ∈ [0, ω]`, the plan `σ x` is optimal against *all* plans when the others follow
`σ`. -/
def IsSymmetricEq (R : PriceRule ι) (D : ValueDist) (K : ℕ) (σ : Strategy) : Prop :=
  ∀ i : ι, ∀ x ∈ closedSupport D.ω, ∀ a : List ℝ → ℝ,
    interimPayoff R D K σ i x a ≤ interimPayoff R D K σ i x (σ x)

/-! ### Measurability -/

omit [Fintype ι] [DecidableEq ι] in
/-- Records with fixed winners and prices that are measurable functions of `z`. -/
def IsMeasurableRecord {Z : Type*} [MeasurableSpace Z] (r : Z → List (ι × ℝ)) : Prop :=
  ∃ (k : ℕ) (ws : Fin k → ι) (p : Fin k → Z → ℝ), (∀ l, Measurable (p l)) ∧
    ∀ z, r z = List.ofFn fun l => (ws l, p l z)

omit [Fintype ι] [DecidableEq ι] in
/-- Histories of a fixed length with prices that are measurable functions of `z`. -/
def IsMeasurableHistory {Z : Type*} [MeasurableSpace Z] (h : Z → List ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → Z → ℝ), (∀ l, Measurable (p l)) ∧ ∀ z, h z = List.ofFn fun l => p l z

omit [Fintype ι] [DecidableEq ι] in
/-- A plan is measurable if in every period the bid is a measurable function of the prices. -/
def IsMeasurablePlan (a : List ℝ → ℝ) : Prop :=
  ∀ k, Measurable fun p : Fin k → ℝ => a (List.ofFn p)

omit [Fintype ι] [DecidableEq ι] in
/-- A strategy is measurable if in every period the bid is a measurable function of the value and
the prices. -/
def IsMeasurableStrategy (σ : Strategy) : Prop :=
  ∀ k, Measurable fun q : ℝ × (Fin k → ℝ) => σ q.1 (List.ofFn q.2)

omit [Fintype ι] in
/-- The price is a measurable function of the bids. -/
def IsMeasurableRule (R : PriceRule ι) : Prop := ∀ A w, Measurable fun b => R A b w

omit [Fintype ι] [DecidableEq ι] in
theorem isMeasurableRule_first : IsMeasurableRule (firstRule ι) := fun _ w => measurable_pi_apply w

omit [Fintype ι] in
theorem isMeasurableRule_second : IsMeasurableRule (secondRule ι) := fun _ _ =>
  (measurable_orderStat 1).comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

omit [Fintype ι] [DecidableEq ι] in
theorem IsMeasurableRecord.const {Z : Type*} [MeasurableSpace Z] (r : List (ι × ℝ)) :
    IsMeasurableRecord fun _ : Z => r :=
  ⟨r.length, fun l => (r.get l).1, fun l _ => (r.get l).2, fun _ => measurable_const,
    fun _ => (List.ofFn_get r).symm⟩

omit [Fintype ι] [DecidableEq ι] in
theorem IsMeasurableRecord.append {Z : Type*} [MeasurableSpace Z] {r : Z → List (ι × ℝ)}
    (hr : IsMeasurableRecord r) (w : ι) {p : Z → ℝ} (hp : Measurable p) :
    IsMeasurableRecord fun z => r z ++ [(w, p z)] := by
  obtain ⟨k, ws, q, hq, h⟩ := hr
  refine ⟨k + 1, Fin.snoc (α := fun _ => ι) ws w, Fin.snoc (α := fun _ => Z → ℝ) q p,
    fun l => ?_, fun z => ?_⟩
  · refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa using hp
    · simpa using hq l
  · simp only [List.ofFn_succ', h z, List.concat_eq_append, Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype ι] [DecidableEq ι] in
theorem IsMeasurableRecord.announced {Z : Type*} [MeasurableSpace Z] {r : Z → List (ι × ℝ)}
    (hr : IsMeasurableRecord r) : IsMeasurableHistory fun z => announced (r z) := by
  obtain ⟨k, ws, q, hq, h⟩ := hr
  refine ⟨k, q, hq, fun z => ?_⟩
  simp only [SequentialSales.announced, h z, List.map_ofFn]
  rfl

theorem IsMeasurableRecord.active_eq {Z : Type*} [MeasurableSpace Z] {r : Z → List (ι × ℝ)}
    (hr : IsMeasurableRecord r) (z z' : Z) : active (r z) = active (r z') := by
  obtain ⟨k, ws, q, hq, h⟩ := hr
  ext j
  simp only [mem_active, h, List.map_ofFn]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_mem_topBidders (A : Finset ι) (i : ι) :
    MeasurableSet {b : ι → ℝ | i ∈ topBidders A b} := by
  have : {b : ι → ℝ | i ∈ topBidders A b} = {_b | i ∈ A} ∩ ⋂ j ∈ A, {b : ι → ℝ | b j ≤ b i} := by
    ext b; simp [mem_topBidders]
  rw [this]
  exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter A fun j _ =>
    measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))

/-- The expected value at the end of the sale is a measurable function of any parameter `z` on which
the plans, the criterion `Φ` and the prices so far depend measurably. -/
theorem measurable_expect {Z : Type*} [MeasurableSpace Z] (hR : IsMeasurableRule R)
    {s : Z → ι → List ℝ → ℝ} {Φ : Z → List (ι × ℝ) → ℝ}
    (hs : ∀ j, ∀ h : Z → List ℝ, IsMeasurableHistory h → Measurable fun z => s z j (h z))
    (hΦ : ∀ r : Z → List (ι × ℝ), IsMeasurableRecord r → Measurable fun z => Φ z (r z)) (m : ℕ) :
    ∀ r : Z → List (ι × ℝ), IsMeasurableRecord r →
      Measurable fun z => expect R (s z) (Φ z) m (r z) := by
  induction m with
  | zero => exact fun r hr => hΦ r hr
  | succ m ih =>
    intro r hr
    rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
    · exact measurable_of_empty _
    have hA : ∀ z, active (r z) = active (r z₀) := fun z => hr.active_eq z z₀
    set A := active (r z₀)
    have hb : Measurable fun z => fun j => s z j (announced (r z)) :=
      measurable_pi_iff.2 fun j => hs j _ hr.announced
    have hset : ∀ w, MeasurableSet
        {z | w ∈ topBidders A fun j => s z j (announced (r z))} := fun w =>
      hb (measurableSet_mem_topBidders A w)
    have hcard : Measurable fun z =>
        ((topBidders A fun j => s z j (announced (r z))).card : ℝ) := by
      have : (fun z => ((topBidders A fun j => s z j (announced (r z))).card : ℝ)) =
          fun z => ∑ w, if w ∈ topBidders A (fun j => s z j (announced (r z)))
            then (1 : ℝ) else 0 := by
        funext z; simp
      rw [this]
      exact Finset.measurable_sum _ fun w _ =>
        Measurable.ite (hset w) measurable_const measurable_const
    have hform : (fun z => expect R (s z) (Φ z) (m + 1) (r z)) = fun z =>
        ((topBidders A fun j => s z j (announced (r z))).card : ℝ)⁻¹ *
          ∑ w, if w ∈ topBidders A (fun j => s z j (announced (r z))) then
            expect R (s z) (Φ z) m
              (r z ++ [(w, R A (fun j => s z j (announced (r z))) w)]) else 0 := by
      funext z
      rw [expect_succ, hA z, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hform]
    refine hcard.inv.mul (Finset.measurable_sum _ fun w _ =>
      Measurable.ite (hset w) (ih _ (hr.append w ((hR A w).comp hb))) measurable_const)

omit [Fintype ι] in
theorem measurable_profit {Z : Type*} [MeasurableSpace Z] (i : ι) {x : Z → ℝ} (hx : Measurable x)
    (r : Z → List (ι × ℝ)) (hr : IsMeasurableRecord r) :
    Measurable fun z => profit i (x z) (r z) := by
  obtain ⟨k, ws, q, hq, h⟩ := hr
  have : (fun z => profit i (x z) (r z)) =
      fun z => ∑ l, if ws l = i then x z - q l z else 0 := by
    funext z
    rw [profit, h z, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [this]
  refine Finset.measurable_sum _ fun l _ => ?_
  by_cases hl : ws l = i
  · simp only [hl, ↓reduceIte]
    exact hx.sub (hq l)
  · simp [hl]

omit [Fintype ι] in
/-- If the strategy and the plan are measurable, the bids are measurable functions of the values. -/
theorem measurable_plansAt {σ : Strategy} (hσ : IsMeasurableStrategy σ) (i : ι) {a : List ℝ → ℝ}
    (ha : IsMeasurablePlan a) (j : ι) (h : (ι → ℝ) → List ℝ) (hh : IsMeasurableHistory h) :
    Measurable fun y => plansAt σ i a y j (h y) := by
  obtain ⟨k, p, hp, hhp⟩ := hh
  have hp' : Measurable fun y l => p l y := measurable_pi_iff.2 hp
  by_cases hj : j = i
  · subst hj
    simp only [plansAt_self, hhp]
    exact (ha k).comp hp'
  · simp only [plansAt_of_ne σ a _ hj, hhp]
    exact (hσ k).comp ((measurable_pi_apply j).prodMk hp')

omit [Fintype ι] [DecidableEq ι] in
theorem IsMeasurableStrategy.plan {σ : Strategy} (hσ : IsMeasurableStrategy σ) (x : ℝ) :
    IsMeasurablePlan (σ x) := fun k => (hσ k).comp (measurable_const.prodMk measurable_id)

/-- For measurable plans, the profit is a measurable function of the others' values. -/
theorem measurable_expect_profit (hR : IsMeasurableRule R) {σ : Strategy}
    (hσ : IsMeasurableStrategy σ) (i : ι) (x : ℝ) {a : List ℝ → ℝ} (ha : IsMeasurablePlan a) (m : ℕ)
    (r : List (ι × ℝ)) :
    Measurable fun y => expect R (plansAt σ i a y) (profit i x) m r :=
  measurable_expect (Z := ι → ℝ) hR (measurable_plansAt hσ i ha)
    (measurable_profit i measurable_const) m _ (IsMeasurableRecord.const r)

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Removing the highest of independent draws

Krishna, *Auction Theory*, (15.2) and (C.6): given that the highest of `n` independent values is
`t`, the other `n - 1` values are independent draws, conditional on being below `t`. This is the
step from one auction of a sequential sale to the next.

* `Below A s`: the event that the values of all bidders in `A` lie in `s`.
* `kth A m v`: the `m`-th highest of the values of the bidders in `A`.
* `setIntegral_below`: the integral over `Below A s`, for a lower set `s`, as the sum over the
  bidder `j ∈ A` with the highest value and the integral over this value `t` and over the values of
  the others, which are below `t`. `ae_integrable_below`, `integrable_below`: the integrals exist.
* `kth_update`: when the highest is removed, the `m + 1`-st highest becomes the `m`-th highest.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The event that the values of all bidders in `A` lie in `s`. -/
def Below (A : Finset ι) (s : Set ℝ) : Set (ι → ℝ) := {v | ∀ j ∈ A, v j ∈ s}

omit [Fintype ι] [DecidableEq ι] in
theorem mem_below {A : Finset ι} {s : Set ℝ} {v : ι → ℝ} : v ∈ Below A s ↔ ∀ j ∈ A, v j ∈ s :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem below_univ (A : Finset ι) : Below A Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => trivial

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_below (A : Finset ι) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (Below A s) := by
  have : Below A s = ⋂ j ∈ A, (fun v : ι → ℝ => v j) ⁻¹' s := by ext; simp [Below]
  rw [this]
  exact Finset.measurableSet_biInter A fun j _ => measurable_pi_apply j hs

omit [DecidableEq ι] in
/-- The probability that the values of all bidders in `A` lie in `s`. -/
theorem measure_below (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) (s : Set ℝ) :
    (Measure.pi fun _ : ι => μ) (Below A s) = μ s ^ A.card := by
  classical
  have : Below A s = Set.univ.pi fun j => if j ∈ A then s else Set.univ := by
    ext v
    simp only [mem_below, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ A <;> simp [hj]
  rw [this, Measure.pi_pi]
  have h : ∀ j, μ (if j ∈ A then s else Set.univ) = if j ∈ A then μ s else 1 := fun j => by
    split_ifs <;> simp
  simp only [h, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

omit [DecidableEq ι] in
theorem measureReal_below (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) (s : Set ℝ) :
    (Measure.pi fun _ : ι => μ).real (Below A s) = μ.real s ^ A.card := by
  rw [measureReal_def, measure_below, ENNReal.toReal_pow, measureReal_def]

omit [DecidableEq ι] in
/-- Two events for a single value that differ with probability zero give the same event `Below`. -/
theorem below_congr_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) {s s' : Set ℝ}
    (h : s =ᵐ[μ] s') : Below A s =ᵐ[Measure.pi fun _ : ι => μ] Below A s' := by
  have : ∀ᵐ v ∂(Measure.pi fun _ : ι => μ), ∀ j, v j ∈ s ↔ v j ∈ s' := by
    rw [ae_all_iff]
    exact fun j => (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving.ae
      (h.mono fun t ht => iff_of_eq ht)
  filter_upwards [this] with v hv
  exact propext (forall₂_congr fun j _ => hv j)

/-! ### Replacing one coordinate -/

/-- Independent draws: replacing the value of one bidder by a new independent draw does not change
the joint law. -/
theorem measurePreserving_replace (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ι) :
    MeasurePreserving (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1)
      (μ.prod (Measure.pi fun _ : ι => μ)) (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1 := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases h : l = j
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply l).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1) ⁻¹' Set.univ.pi s =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun l => ?_⟩
      by_cases hl : l = j
      · subst hl; simp
      · simpa [Function.update_of_ne hl] using h l
    · rintro ⟨h1, h2⟩ l
      by_cases hl : l = j
      · subst hl; simpa using h1
      · simpa [Function.update_of_ne hl] using h2 l
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun l => μ (s l)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-! ### The bidder with the highest value -/

omit [Fintype ι] in
/-- The event that `j` has the highest value among the bidders in `A`, that this value lies in `s`,
and that no other bidder has the same value. -/
def TopAt (A : Finset ι) (s : Set ℝ) (j : ι) : Set (ι → ℝ) :=
  {v | v j ∈ s ∧ ∀ l ∈ A.erase j, v l < v j}

omit [Fintype ι] in
theorem measurableSet_topAt (A : Finset ι) {s : Set ℝ} (hs : MeasurableSet s) (j : ι) :
    MeasurableSet (TopAt A s j) := by
  have : TopAt A s j = (fun v : ι → ℝ => v j) ⁻¹' s ∩
      ⋂ l ∈ A.erase j, {v : ι → ℝ | v l < v j} := by ext; simp [TopAt]
  rw [this]
  exact (measurable_pi_apply j hs).inter (Finset.measurableSet_biInter _ fun l _ =>
    measurableSet_lt (measurable_pi_apply l) (measurable_pi_apply j))

omit [DecidableEq ι] in
/-- Ties have probability zero. -/
theorem ae_injective (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => μ), Function.Injective v := by
  have h : ∀ᵐ v ∂(Measure.pi fun _ : ι => μ), ∀ i j, i ≠ j → v i ≠ v j := by
    classical
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun v h => absurd hij h
    · exact (ae_ne_of_ne (fun _ : ι => μ) hij).mono fun v hv _ => hv
  filter_upwards [h] with v hv i j hij
  by_contra hne
  exact hv i j hne hij

theorem below_ae_eq_iUnion_topAt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {A : Finset ι} (hA : A.Nonempty) {s : Set ℝ} (hs : IsLowerSet s) :
    Below A s =ᵐ[Measure.pi fun _ : ι => μ] ⋃ j ∈ A, TopAt A s j := by
  filter_upwards [ae_injective μ] with v hv
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, hj, hmax⟩ := A.exists_max_image v hA
    refine Set.mem_iUnion₂.2 ⟨j, hj, h j hj, fun l hl => ?_⟩
    exact lt_of_le_of_ne (hmax l (Finset.mem_of_mem_erase hl))
      fun h' => Finset.ne_of_mem_erase hl (hv h')
  · obtain ⟨j, hj, h1, h2⟩ := Set.mem_iUnion₂.1 h
    intro l hl
    by_cases hlj : l = j
    · rw [hlj]; exact h1
    · exact hs (h2 l (Finset.mem_erase.2 ⟨hlj, hl⟩)).le h1

omit [Fintype ι] in
theorem pairwiseDisjoint_topAt (A : Finset ι) (s : Set ℝ) :
    (A : Set ι).PairwiseDisjoint (TopAt A s) := by
  intro j hj l hl hjl
  refine Set.disjoint_left.2 fun v hv hv' => ?_
  exact lt_asymm (hv.2 l (Finset.mem_erase.2 ⟨hjl.symm, hl⟩))
    (hv'.2 j (Finset.mem_erase.2 ⟨hjl, hj⟩))

omit [Fintype ι] in
theorem update_mem_topAt {A : Finset ι} {s : Set ℝ} {j : ι} {t : ℝ} {w : ι → ℝ} :
    Function.update w j t ∈ TopAt A s j ↔ t ∈ s ∧ w ∈ Below (A.erase j) (Set.Iio t) := by
  simp only [TopAt, Set.mem_ofPred_eq, Function.update_self, Below, Set.mem_Iio]
  refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- The integrals over the event that `j` has the highest value. -/
theorem integrable_topAt (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Finset ι} {s : Set ℝ}
    (hs : MeasurableSet s) (j : ι) {g : (ι → ℝ) → ℝ}
    (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    Integrable (fun q : ℝ × (ι → ℝ) => s.indicator (fun t =>
      (Below (A.erase j) (Set.Iio t)).indicator (fun w => g (Function.update w j t)) q.2) q.1)
      (μ.prod (Measure.pi fun _ : ι => μ)) := by
  have hp := measurePreserving_replace (ι := ι) μ j
  have h1 := (integrable_indicator_iff (measurableSet_topAt A hs j)).2 hg
  have h2 := (hp.integrable_comp h1.aestronglyMeasurable).2 h1
  refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply]
  by_cases hq : Function.update q.2 j q.1 ∈ TopAt A s j
  · have := update_mem_topAt.1 hq
    rw [Set.indicator_of_mem hq, Set.indicator_of_mem this.1, Set.indicator_of_mem this.2]
  · rw [Set.indicator_of_notMem hq]
    by_cases h : q.1 ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem fun h' => hq (update_mem_topAt.2 ⟨h, h'⟩)]
    · rw [Set.indicator_of_notMem h]

theorem setIntegral_topAt (μ : Measure ℝ) [IsProbabilityMeasure μ] {A : Finset ι} {s : Set ℝ}
    (hs : MeasurableSet s) (j : ι) {g : (ι → ℝ) → ℝ}
    (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    ∫ v in TopAt A s j, g v ∂(Measure.pi fun _ : ι => μ) =
      ∫ t in s, ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
        ∂(Measure.pi fun _ : ι => μ) ∂μ := by
  have hp := measurePreserving_replace (ι := ι) μ j
  have h1 := (integrable_indicator_iff (measurableSet_topAt A hs j)).2 hg
  have hI := integrable_topAt μ hs j hg
  have hmap := integral_map (f := (TopAt A s j).indicator g) hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact h1.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  rw [← integral_indicator (measurableSet_topAt A hs j), hmap, ← integral_indicator hs]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
    ((integral_prod _ hI).trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)))
  · by_cases hq : Function.update q.2 j q.1 ∈ TopAt A s j
    · have := update_mem_topAt.1 hq
      simp only
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem this.1, Set.indicator_of_mem this.2]
    · simp only
      rw [Set.indicator_of_notMem hq]
      by_cases h : q.1 ∈ s
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_notMem fun h' => hq (update_mem_topAt.2 ⟨h, h'⟩)]
      · rw [Set.indicator_of_notMem h]
  · by_cases h : t ∈ s
    · simp only [Set.indicator_of_mem h]
      rw [integral_indicator (measurableSet_below _ measurableSet_Iio)]
    · simp only [Set.indicator_of_notMem h, integral_zero]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem ae_integrableOn_topAt {A : Finset ι} {s : Set ℝ} (hs : MeasurableSet s) (j : ι)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    ∀ᵐ t ∂(μ.restrict s), IntegrableOn (fun w => g (Function.update w j t))
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ : ι => μ) := by
  have h := (integrable_topAt μ hs j hg).prod_right_ae
  rw [ae_restrict_iff' hs]
  filter_upwards [h] with t ht hts
  simp only [Set.indicator_of_mem hts] at ht
  exact (integrable_indicator_iff (measurableSet_below _ measurableSet_Iio)).1 ht

theorem integrableOn_topAt {A : Finset ι} {s : Set ℝ} (hs : MeasurableSet s) (j : ι)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ)) :
    IntegrableOn (fun t => ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
      ∂(Measure.pi fun _ : ι => μ)) s μ := by
  have h := (integrable_topAt μ hs j hg).integral_prod_left
  rw [← integrable_indicator_iff hs]
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · simp only [Set.indicator_of_mem ht]
    rw [integral_indicator (measurableSet_below _ measurableSet_Iio)]
  · simp only [Set.indicator_of_notMem ht, integral_zero]

variable [NullSingletonClass μ]

theorem integrableOn_topAt_of_below {A : Finset ι} {s : Set ℝ} (hs : IsLowerSet s) {j : ι}
    (hj : j ∈ A) {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    IntegrableOn g (TopAt A s j) (Measure.pi fun _ : ι => μ) :=
  (hg.congr_set_ae (below_ae_eq_iUnion_topAt μ ⟨j, hj⟩ hs).symm).mono_set
    (Set.subset_biUnion_of_mem (u := TopAt A s) hj)

/-- If a function is integrable over the event that all values in `A` lie in the lower set `s`, it
is integrable for almost every highest value `t`, over the event that the others are below `t`. -/
theorem ae_integrable_below {A : Finset ι} {s : Set ℝ} (hs : IsLowerSet s) {j : ι} (hj : j ∈ A)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    ∀ᵐ t ∂(μ.restrict s), IntegrableOn (fun w => g (Function.update w j t))
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ : ι => μ) :=
  ae_integrableOn_topAt hs.ordConnected.measurableSet j (integrableOn_topAt_of_below hs hj hg)

theorem integrable_below {A : Finset ι} {s : Set ℝ} (hs : IsLowerSet s) {j : ι} (hj : j ∈ A)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    IntegrableOn (fun t => ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
      ∂(Measure.pi fun _ : ι => μ)) s μ :=
  integrableOn_topAt hs.ordConnected.measurableSet j (integrableOn_topAt_of_below hs hj hg)

/-- **Removing the highest value** (Krishna, (15.2) and (C.6)). The integral over independent draws
that all lie in the lower set `s` is a sum over the bidder `j` with the highest value: integrate
over this value `t ∈ s` and over the values of the others, which are independent draws below `t`. -/
theorem setIntegral_below {A : Finset ι} (hA : A.Nonempty) {s : Set ℝ} (hs : IsLowerSet s)
    {g : (ι → ℝ) → ℝ} (hg : IntegrableOn g (Below A s) (Measure.pi fun _ : ι => μ)) :
    ∫ v in Below A s, g v ∂(Measure.pi fun _ : ι => μ) =
      ∑ j ∈ A, ∫ t in s, ∫ w in Below (A.erase j) (Set.Iio t), g (Function.update w j t)
        ∂(Measure.pi fun _ : ι => μ) ∂μ := by
  have hm := hs.ordConnected.measurableSet
  rw [setIntegral_congr_set (below_ae_eq_iUnion_topAt μ hA hs),
    integral_biUnion_finset A (fun j _ => measurableSet_topAt A hm j)
      (pairwiseDisjoint_topAt A s) fun j hj => integrableOn_topAt_of_below hs hj hg]
  exact Finset.sum_congr rfl fun j hj =>
    setIntegral_topAt μ hm j (integrableOn_topAt_of_below hs hj hg)

/-! ### Order statistics of a set of bidders -/

omit [Fintype ι] [DecidableEq ι] in
/-- The `m`-th highest of the values of the bidders in `A`. -/
noncomputable def kth (A : Finset ι) (m : ℕ) (v : ι → ℝ) : ℝ :=
  orderStat m fun j : {j // j ∈ A} => v j

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_kth (A : Finset ι) (m : ℕ) : Measurable (kth A m) :=
  (measurable_orderStat m).comp (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

omit [Fintype ι] [DecidableEq ι] in
theorem kth_le_iff {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ A.card) (v : ι → ℝ) (y : ℝ) :
    kth A m v ≤ y ↔ (A.filter fun j => y < v j).card < m := by
  rw [kth, orderStat_le_iff h1 (by simpa using h2)]
  have : (Finset.univ.filter fun j : {j // j ∈ A} => y < v j).card =
      (A.filter fun j => y < v j).card := by
    refine Finset.card_bij (fun j _ => j.1) (fun j hj => ?_) (fun _ _ _ _ h => Subtype.ext h)
      fun j hj => ?_
    · exact Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      exact ⟨⟨j, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  rw [this]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_kth_eq {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ A.card) (v : ι → ℝ) :
    ∃ j ∈ A, kth A m v = v j := by
  obtain ⟨j, hj⟩ := exists_orderStat_eq h1 (by simpa using h2) fun j : {j // j ∈ A} => v j
  exact ⟨j, j.2, hj⟩

omit [Fintype ι] [DecidableEq ι] in
theorem kth_congr {A : Finset ι} (m : ℕ) {v v' : ι → ℝ} (h : ∀ j ∈ A, v j = v' j) :
    kth A m v = kth A m v' := by
  unfold kth
  congr 1
  funext j
  exact h j j.2

omit [Fintype ι] [DecidableEq ι] in
/-- For all bidders together, `kth` is the order statistic. -/
theorem kth_univ [Fintype ι] (m : ℕ) (v : ι → ℝ) : kth Finset.univ m v = orderStat m v :=
  orderStat_comp_equiv (Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j) m v

omit [Fintype ι] [DecidableEq ι] in
theorem kth_one_of_forall_le {A : Finset ι} {v : ι → ℝ} {j : ι} (hj : j ∈ A)
    (h : ∀ l ∈ A, v l ≤ v j) : kth A 1 v = v j :=
  orderStat_one_eq_of_forall_le (x := fun j : {j // j ∈ A} => v j) (i := ⟨j, hj⟩) fun l => h l l.2

omit [Fintype ι] in
/-- When the highest is removed, the `m + 1`-st highest value is the `m`-th highest of the rest. -/
theorem kth_succ_of_forall_le {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 1 ≤ A.card)
    {v : ι → ℝ} {j : ι} (hj : j ∈ A) (h : ∀ l ∈ A, v l ≤ v j) :
    kth A (m + 1) v = kth (A.erase j) m v := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [kth_le_iff (by omega) h2, kth_le_iff h1 (by rw [Finset.card_erase_of_mem hj]; omega),
    Finset.filter_erase]
  by_cases hy : y < v j
  · have hm : j ∈ A.filter fun l => y < v l := Finset.mem_filter.2 ⟨hj, hy⟩
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨j, hm⟩
    omega
  · have he : A.filter (fun l => y < v l) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun l hl h' => hy (h'.trans_le (h l hl))
    rw [he]
    simp only [Finset.card_empty, Finset.erase_empty]
    omega

omit [Fintype ι] in
theorem update_le_of_mem_below {A : Finset ι} {j : ι} {t : ℝ} {w : ι → ℝ}
    (hw : w ∈ Below (A.erase j) (Set.Iio t)) :
    ∀ l ∈ A, Function.update w j t l ≤ Function.update w j t j := by
  intro l hl
  rw [Function.update_self]
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]
  · rw [Function.update_of_ne hlj]
    exact (Set.mem_Iio.1 (hw l (Finset.mem_erase.2 ⟨hlj, hl⟩))).le

omit [Fintype ι] in
theorem kth_one_update {A : Finset ι} {j : ι} (hj : j ∈ A) {t : ℝ} {w : ι → ℝ}
    (hw : w ∈ Below (A.erase j) (Set.Iio t)) : kth A 1 (Function.update w j t) = t := by
  rw [kth_one_of_forall_le hj (update_le_of_mem_below hw), Function.update_self]

omit [Fintype ι] in
theorem kth_update {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A)
    {t : ℝ} {w : ι → ℝ} (hw : w ∈ Below (A.erase j) (Set.Iio t)) :
    kth A (m + 1) (Function.update w j t) = kth (A.erase j) m w := by
  rw [kth_succ_of_forall_le h1 h2 hj (update_le_of_mem_below hw)]
  exact kth_congr m fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _

omit [Fintype ι] in
/-- No value in `A` exceeds the highest. -/
theorem kth_update_le {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ A.card) {j : ι} {t : ℝ}
    {w : ι → ℝ} (hw : w ∈ Below (A.erase j) (Set.Iio t)) :
    kth A m (Function.update w j t) ≤ t := by
  obtain ⟨l, hl, h⟩ := exists_kth_eq h1 h2 (Function.update w j t)
  rw [h]
  simpa using update_le_of_mem_below hw l hl

omit [NullSingletonClass μ] [DecidableEq ι] in
/-- The values of the bidders in `A` are independent draws. -/
theorem measurePreserving_restrict (A : Finset ι) :
    MeasurePreserving (fun (v : ι → ℝ) (j : {j // j ∈ A}) => v j) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : {j // j ∈ A} => μ) := by
  classical
  have hp := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) fun j => j ∈ A)
  convert measurePreserving_fst.comp hp
  rfl

omit [NullSingletonClass μ] [DecidableEq ι] in
/-- Order statistics have finite expectations if the values have. -/
theorem integrable_kth (hμ : Integrable (fun x => x) μ) (A : Finset ι) (m : ℕ) :
    Integrable (kth A m) (Measure.pi fun _ : ι => μ) := by
  have h := integrable_orderStat (ι := {j // j ∈ A}) hμ m
  exact ((measurePreserving_restrict A).integrable_comp h.aestronglyMeasurable).2 h

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The bidding strategies of the sequential auctions

Krishna, *Auction Theory*, (15.3), (15.5), (15.6), (15.9), (15.10) and Proposition 15.3
(pp. 215-223).

`restMean D r q t` is the expected `q`-th highest of `r` independent draws, given that all of them
are below `t`; for `q = 0` it is `t`. It is defined by the recursion (15.9). With it

* `firstBid D N K k = restMean D (N - 1 - k) (K - k)` is the bid in auction `k + 1` of a sequence of
  `K` first-price auctions with `N` bidders, `k = 0, …, K - 1`;
* `secondBid D N K k = restMean D (N - 2 - k) (K - 1 - k)` is the bid in auction `k + 1` of a
  sequence of second-price auctions; `secondBid D N K k = firstBid D N K (k + 1)`, and the bid in
  the last auction is the value.

The bids are continuous, increasing on `[0, ω]`, positive and less than the value (except in the
last second-price auction). `setIntegral_kth` shows that `restMean` is the conditional expectation
that it should be. `BookFormulas` has the formulas of the text for the bids.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

open scoped Topology

/-! ### Conditional expectations of increasing functions -/

variable {E : ValueDist} {φ : ℝ → ℝ}

theorem condBelow_of_nonpos {x : ℝ} (hx : x ≤ 0) : E.condBelow φ x = 0 := by
  rw [ValueDist.condBelow, E.F_eq_zero hx, div_zero, zero_mul]

theorem F_mul_condBelow {x : ℝ} (hx : 0 ≤ x) :
    E.F x * E.condBelow φ x = ∫ t in (0 : ℝ)..x, φ t * E.f t := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, E.F_zero]; simp
  · rw [ValueDist.condBelow, ← mul_assoc, mul_one_div_cancel (E.F_pos h).ne', one_mul]

/-- The properties of a bid function: continuous, nondecreasing, increasing on `[0, ω]`, and `0` at
the value `0`. -/
structure IsBidFunction (ω : EReal) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  mono : Monotone φ
  strict : StrictMonoOn φ (closedSupport ω)
  zero : φ 0 = 0

theorem isBidFunction_id (ω : EReal) : IsBidFunction ω fun t => t where
  cont := continuous_id
  mono := monotone_id
  strict := strictMono_id.strictMonoOn _
  zero := rfl

variable (hφ : IsBidFunction E.ω φ)

include hφ

theorem IsBidFunction.nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ φ x := hφ.zero ▸ hφ.mono hx

theorem intervalIntegrable_mul_f (a b : ℝ) :
    IntervalIntegrable (fun t => φ t * E.f t) volume a b :=
  (E.f_int.intervalIntegrable).continuousOn_mul hφ.cont.continuousOn

/-- For a positive `y`, the increasing function `φ` is less than `φ(y)` on average below `y`, and
positive on average. -/
theorem condBelow_mem_Ioo {y : ℝ} (hy : 0 < y) : E.condBelow φ y ∈ Set.Ioo 0 (φ y) := by
  obtain ⟨c, hc⟩ := openSupport_nonempty E.ω_pos
  set m := min y c with hm
  have hm0 : 0 < m := lt_min hy hc.1
  have hmω : (m : EReal) < E.ω := lt_of_le_of_lt (by exact_mod_cast min_le_right y c) hc.2
  have hin : ∀ t ∈ Set.Ioo 0 m, t ∈ openSupport E.ω := fun t ht =>
    ⟨ht.1, lt_trans (by exact_mod_cast ht.2) hmω⟩
  have h0c : (0 : ℝ) ∈ closedSupport E.ω := ⟨le_rfl, by exact_mod_cast E.ω_pos.le⟩
  have hmc : m ∈ closedSupport E.ω := ⟨hm0.le, hmω.le⟩
  have hi := intervalIntegrable_mul_f hφ
  have hF := E.F_pos hy
  have h1 := F_mul_condBelow (E := E) (φ := φ) hy.le
  constructor
  · have hp : 0 < ∫ t in (0 : ℝ)..m, φ t * E.f t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi 0 m) (fun t ht => ?_) hm0
      refine mul_pos ?_ (E.f_pos_of_mem (hin t ht))
      have := hφ.strict h0c (openSupport_subset_closedSupport _ (hin t ht)) ht.1
      rwa [hφ.zero] at this
    have hq : 0 ≤ ∫ t in m..y, φ t * E.f t :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun t ht =>
        mul_nonneg (hφ.nonneg (hm0.le.trans ht.1)) (E.f_nonneg t)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 m) (hi m y)] at h1
    exact pos_of_mul_pos_right (by rw [h1]; linarith) hF.le
  · have hi' : ∀ a b, IntervalIntegrable (fun t => (φ y - φ t) * E.f t) volume a b := fun a b =>
      (E.f_int.intervalIntegrable).continuousOn_mul (continuous_const.sub hφ.cont).continuousOn
    have hp : 0 < ∫ t in (0 : ℝ)..m, (φ y - φ t) * E.f t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi' 0 m) (fun t ht => ?_) hm0
      refine mul_pos (sub_pos.2 ?_) (E.f_pos_of_mem (hin t ht))
      exact (hφ.strict (openSupport_subset_closedSupport _ (hin t ht)) hmc ht.2).trans_le
        (hφ.mono (min_le_left _ _))
    have hq : 0 ≤ ∫ t in m..y, (φ y - φ t) * E.f t :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun t ht =>
        mul_nonneg (sub_nonneg.2 (hφ.mono ht.2)) (E.f_nonneg t)
    have h2 : ∫ t in (0 : ℝ)..y, (φ y - φ t) * E.f t =
        φ y * E.F y - E.F y * E.condBelow φ y := by
      rw [h1, E.F_eq_integral y, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((E.f_int.intervalIntegrable).const_mul _) (hi 0 y)]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi' 0 m) (hi' m y)] at h2
    have h3 : E.F y * E.condBelow φ y < E.F y * φ y := by linarith
    exact lt_of_mul_lt_mul_left h3 hF.le

theorem condBelow_nonneg (x : ℝ) : 0 ≤ E.condBelow φ x := by
  rcases le_or_gt x 0 with h | h
  · rw [condBelow_of_nonpos h]
  · exact (condBelow_mem_Ioo hφ h).1.le

/-- `φ(x) (F(y) - F(x)) ≤ F(y) E[φ(X) | X < y] - F(x) E[φ(X) | X < x]` for `0 ≤ x ≤ y`. -/
theorem condBelow_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ x * (E.F y - E.F x) ≤ E.F y * E.condBelow φ y - E.F x * E.condBelow φ x := by
  have hi := intervalIntegrable_mul_f hφ
  rw [F_mul_condBelow hx, F_mul_condBelow (hx.trans hxy), E.F_sub_F,
    intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hxy ((E.f_int.intervalIntegrable).const_mul _) (hi x y)
    fun t ht => mul_le_mul_of_nonneg_right (hφ.mono ht.1) (E.f_nonneg t)

/-- The conditional expectation `E[φ(X) | X < x]` of a bid function is a bid function. -/
theorem IsBidFunction.condBelow : IsBidFunction E.ω (E.condBelow φ) where
  cont := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases lt_trichotomy x 0 with hx | hx | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hx] with y hy using (condBelow_of_nonpos (le_of_lt hy)).symm
    · subst hx
      rw [ContinuousAt, condBelow_of_nonpos le_rfl]
      refine squeeze_zero (condBelow_nonneg hφ) (g := fun y => φ (max y 0)) (fun y => ?_) ?_
      · rcases le_or_gt y 0 with h | h
        · rw [condBelow_of_nonpos h, max_eq_right h, hφ.zero]
        · rw [max_eq_left h.le]; exact (condBelow_mem_Ioo hφ h).2.le
      · have : Continuous fun y : ℝ => φ (max y 0) :=
          hφ.cont.comp (continuous_id.max continuous_const)
        have h := this.tendsto 0
        simpa [hφ.zero] using h
    · have h1 : ContinuousAt (fun y => 1 / E.F y * ∫ t in (0 : ℝ)..y, φ t * E.f t) x :=
        (continuousAt_const.div E.F_continuous.continuousAt (E.F_pos hx).ne').mul
          (intervalIntegral.continuous_primitive (intervalIntegrable_mul_f hφ) 0).continuousAt
      exact h1
  mono := by
    intro x y hxy
    rcases le_or_gt x 0 with hx | hx
    · rw [condBelow_of_nonpos hx]; exact condBelow_nonneg hφ y
    · have h1 := condBelow_increment hφ hx.le hxy
      have h2 := (condBelow_mem_Ioo hφ hx).2
      have hy := E.F_pos (hx.trans_le hxy)
      have h3 := E.F_mono hxy
      have h4 : 0 ≤ E.F y * (E.condBelow φ y - E.condBelow φ x) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h3)]
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h4 hy)
  strict := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with h | h
    · rw [condBelow_of_nonpos h.symm.le]
      exact (condBelow_mem_Ioo hφ (hx.1.trans_lt hxy)).1
    · have h1 := condBelow_increment hφ hx.1 hxy.le
      have h2 := (condBelow_mem_Ioo hφ h).2
      have h3 := E.F_strictMonoOn hx hy hxy
      have hyp := E.F_pos (h.trans hxy)
      have h4 : 0 < E.F y * (E.condBelow φ y - E.condBelow φ x) := by
        nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]
      exact sub_pos.1 (pos_of_mul_pos_right h4 hyp.le)
  zero := condBelow_of_nonpos le_rfl

omit hφ

/-! ### The recursion -/

variable {D : ValueDist}

/-- The expected `q`-th highest of `r` independent draws from `D`, given that all are below `t`,
defined by the recursion (15.9): the highest `u` of the `r` draws is distributed according to
`F(u)^r / F(t)^r`, and the other `r - 1` draws are below `u`. For `q = 0` it is `t`. -/
noncomputable def restMean (D : ValueDist) : ℕ → ℕ → ℝ → ℝ
  | _, 0, t => t
  | r, q + 1, t => (D.F t ^ r)⁻¹ *
      ∫ u in Set.Iio t, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law

@[simp] theorem restMean_zero (D : ValueDist) (r : ℕ) (t : ℝ) : restMean D r 0 t = t := by
  cases r <;> rfl

theorem restMean_succ (D : ValueDist) (r q : ℕ) (t : ℝ) : restMean D r (q + 1) t =
    (D.F t ^ r)⁻¹ * ∫ u in Set.Iio t, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law := by
  cases r <;> rfl

/-- The recursion is the conditional expectation `E[φ(Y₁) | Y₁ < t]` for the highest `Y₁` of `r`
draws. -/
theorem restMean_succ_eq (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    restMean D r (q + 1) = (highestDist D r hr).condBelow (restMean D (r - 1) q) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · rw [condBelow_of_nonpos ht, restMean_succ, D.F_eq_zero ht, zero_pow (by omega), inv_zero,
      zero_mul]
  · rw [restMean_succ, D.setIntegral_law_Iio _ ht.le, ValueDist.condBelow, highestDist_F, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    change _ = _ * highestPDF D r u
    unfold highestPDF
    ring

/-- `restMean D r q` is a bid function if `q ≤ r`. -/
theorem isBidFunction_restMean (D : ValueDist) (q : ℕ) :
    ∀ r, q ≤ r → IsBidFunction D.ω (restMean D r q) := by
  induction q with
  | zero =>
    intro r _
    have : restMean D r 0 = fun t => t := funext (restMean_zero D r)
    rw [this]
    exact isBidFunction_id _
  | succ q ih =>
    intro r hr
    rw [restMean_succ_eq D (by omega) q]
    exact IsBidFunction.condBelow (E := highestDist D r (by omega)) (ih (r - 1) (by omega))

/-- `0 < restMean D r (q + 1) t < restMean D (r - 1) q t` at positive values `t`. -/
theorem restMean_succ_mem_Ioo (D : ValueDist) {r q : ℕ} (hq : q + 1 ≤ r) {t : ℝ} (ht : 0 < t) :
    restMean D r (q + 1) t ∈ Set.Ioo 0 (restMean D (r - 1) q t) := by
  rw [restMean_succ_eq D (by omega) q]
  exact condBelow_mem_Ioo (E := highestDist D r (by omega))
    (isBidFunction_restMean D q (r - 1) (by omega)) ht

theorem restMean_nonneg (D : ValueDist) {r q : ℕ} (hq : q ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ restMean D r q t := (isBidFunction_restMean D q r hq).nonneg (E := D) ht

theorem restMean_le (D : ValueDist) (q : ℕ) :
    ∀ r, q ≤ r → ∀ {t : ℝ}, 0 ≤ t → restMean D r q t ≤ t := by
  induction q with
  | zero => exact fun r _ t _ => (restMean_zero D r t).le
  | succ q ih =>
    intro r hr t ht
    rcases ht.eq_or_lt with h | h
    · rw [← h, (isBidFunction_restMean D (q + 1) r hr).zero]
    · exact (restMean_succ_mem_Ioo D hr h).2.le.trans (ih (r - 1) (by omega) ht)

theorem restMean_lt (D : ValueDist) {r q : ℕ} (hq : q + 1 ≤ r) {t : ℝ} (ht : 0 < t) :
    restMean D r (q + 1) t < t :=
  (restMean_succ_mem_Ioo D hq ht).2.trans_le (restMean_le D q (r - 1) (by omega) ht.le)

theorem integrable_restMean (hD : Integrable (fun x => x) D.law) {r q : ℕ} (hq : q ≤ r) :
    Integrable (restMean D r q) D.law := by
  refine hD.mono' (isBidFunction_restMean D q r hq).cont.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_openSupport] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (restMean_nonneg D hq ht.1.le)]
  exact restMean_le D q r hq ht.1.le

theorem integrable_weight_mul {g : ℝ → ℝ} (hg : Integrable g D.law) (r : ℕ) :
    Integrable (fun u => r * D.F u ^ (r - 1) * g u) D.law := by
  refine hg.bdd_mul (c := r) ((continuous_const.mul
    (D.F_continuous.pow _)).aestronglyMeasurable) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (D.F_nonneg u) _))]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (D.F_nonneg u) (D.F_le_one u))

/-- `∫_{u < t} r F(u)^{r-1} M(u) dF(u) = F(t)^r restMean D r (q + 1) t`. -/
theorem setIntegral_weight (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) (q : ℕ) (t : ℝ) :
    ∫ u in Set.Iio t, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law =
      D.F t ^ r * restMean D r (q + 1) t := by
  rcases le_or_gt t 0 with ht | ht
  · have h0 : D.law (Set.Iio t) = 0 := measure_mono_null Set.Iio_subset_Iic_self (by
      rw [D.law_Iic, D.F_eq_zero ht, ENNReal.ofReal_zero])
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, D.F_eq_zero ht, zero_pow (by omega),
      zero_mul]
  · rw [restMean_succ, mul_inv_cancel_left₀ (pow_ne_zero _ (D.F_pos ht).ne')]

/-- `∫_{u < t} r F(u)^{r-1} dF(u) = F(t)^r`. -/
theorem setIntegral_weight_one (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    ∫ u in Set.Iio t, r * D.F u ^ (r - 1) ∂D.law = D.F t ^ r := by
  have h := (highestDist D r hr).law_real_Iio t
  rw [highestDist_F, measureReal_def, ← ENNReal.toReal_ofReal (r := D.F t ^ r)
    (pow_nonneg (D.F_nonneg t) _)] at h
  rcases le_or_gt t 0 with ht | ht
  · have h0 : D.law (Set.Iio t) = 0 := measure_mono_null Set.Iio_subset_Iic_self (by
      rw [D.law_Iic, D.F_eq_zero ht, ENNReal.ofReal_zero])
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, D.F_eq_zero ht, zero_pow (by omega)]
  · rw [D.setIntegral_law_Iio _ ht.le, ← highestDist_F D hr, ValueDist.F_eq_integral]
    exact intervalIntegral.integral_congr fun u _ => rfl

/-- A bid `b` that is at least the bid `restMean D r (q + 1) t` for every `t` in the lower set `T`
is at least the average of `restMean D (r - 1) q` on the event that the highest of `r` draws lies in
`T`. This is where the bid in the first-price auction pays for the option to wait. -/
theorem setIntegral_weight_le (hD : Integrable (fun x => x) D.law) {r q : ℕ} (hq : q + 1 ≤ r)
    {T : Set ℝ} (hT : IsLowerSet T) {b : ℝ} (hb : ∀ t ∈ T, restMean D r (q + 1) t ≤ b) :
    ∫ u in T, r * D.F u ^ (r - 1) * restMean D (r - 1) q u ∂D.law ≤
      ∫ u in T, r * D.F u ^ (r - 1) * b ∂D.law := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hi1 := integrable_weight_mul (integrable_restMean hD (r := r - 1) (q := q) (by omega)) r
  have hi2 := integrable_weight_mul (D := D) (integrable_const b) r
  have hi := hi1.sub hi2
  set g : ℝ → ℝ := fun u => r * D.F u ^ (r - 1) * restMean D (r - 1) q u -
    r * D.F u ^ (r - 1) * b with hg
  have key : ∀ z ∈ T, ∫ u in Set.Iio z, g u ∂D.law ≤ 0 := by
    intro z hz
    rw [integral_sub hi1.integrableOn hi2.integrableOn, setIntegral_weight D (by omega),
      integral_mul_const, setIntegral_weight_one D (by omega), ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (D.F_nonneg z) _) (sub_nonpos.2 (hb z hz))
  suffices h : ∫ u in T, g u ∂D.law ≤ 0 by
    rw [integral_sub hi1.integrableOn hi2.integrableOn] at h
    linarith
  rcases T.eq_empty_or_nonempty with h | hne
  · simp [h]
  by_cases hbdd : BddAbove T
  · have hsub1 : Set.Iio (sSup T) ⊆ T := fun u hu => by
      obtain ⟨z, hz, huz⟩ := exists_lt_of_lt_csSup hne hu
      exact hT huz.le hz
    have hae : T =ᵐ[D.law] Set.Iio (sSup T) := by
      have h1 : ∀ᵐ u ∂D.law, u ≠ sSup T := by
        rw [ae_iff]; simp
      filter_upwards [h1] with u hu
      exact propext ⟨fun h => lt_of_le_of_ne (le_csSup hbdd h) hu, fun h => hsub1 h⟩
    rw [setIntegral_congr_set hae]
    obtain ⟨z, hzm, hzlim, hzmem⟩ := exists_seq_tendsto_sSup hne hbdd
    have hU : Set.Iio (sSup T) =ᵐ[D.law] ⋃ n, Set.Iio (z n) := by
      refine Filter.Eventually.of_forall fun u => propext ⟨fun hu => ?_, fun hu => ?_⟩
      · obtain ⟨n, hn⟩ := (hzlim.eventually (lt_mem_nhds hu)).exists
        exact Set.mem_iUnion.2 ⟨n, hn⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hu
        exact lt_of_lt_of_le hn (le_csSup hbdd (hzmem n))
    rw [setIntegral_congr_set hU]
    exact le_of_tendsto' (tendsto_setIntegral_of_monotone (fun n => measurableSet_Iio)
      (fun m n hmn => Set.Iio_subset_Iio (hzm hmn)) hi.integrableOn) fun n => key _ (hzmem n)
  · have hU : T = Set.univ := Set.eq_univ_of_forall fun u => by
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨z, hz, huz⟩ := hbdd u
      exact hT huz.le hz
    rw [hU, Measure.restrict_univ]
    refine le_of_tendsto' ((aecover_Iio (μ := D.law)
      Filter.tendsto_id).integral_tendsto_of_countably_generated hi) fun z => key z ?_
    rw [hU]; trivial

/-! ### The meaning of `restMean` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `Prob[all values in A below t] = F(t)^{|A|}`. -/
theorem prob_below_Iio (D : ValueDist) (A : Finset ι) (t : ℝ) :
    (Measure.pi fun _ : ι => D.law).real (Below A (Set.Iio t)) = D.F t ^ A.card := by
  have := D.isProbabilityMeasure_law
  rw [measureReal_below, D.law_real_Iio]

/-- The integral of the `q + 1`-st highest value over the event that `j` has the highest value `t`,
and the same for all lower ranks. This and `setIntegral_kth` are proved together. -/
theorem setIntegral_kth_aux (hD : Integrable (fun x => x) D.law) (q : ℕ) :
    (∀ (A : Finset ι) (j : ι), j ∈ A → q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1) (Function.update w j t)
        ∂(Measure.pi fun _ => D.law) =
          D.F t ^ (A.card - 1) * restMean D (A.card - 1) q t) ∧
    (∀ A : Finset ι, q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ v in Below A (Set.Iio t), kth A (q + 1) v ∂(Measure.pi fun _ => D.law) =
        D.F t ^ A.card * restMean D A.card (q + 1) t) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have step : ∀ q : ℕ, (∀ (A : Finset ι) (j : ι), j ∈ A → q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1) (Function.update w j t)
        ∂(Measure.pi fun _ => D.law) =
          D.F t ^ (A.card - 1) * restMean D (A.card - 1) q t) →
      ∀ A : Finset ι, q + 1 ≤ A.card → ∀ t : ℝ,
      ∫ v in Below A (Set.Iio t), kth A (q + 1) v ∂(Measure.pi fun _ => D.law) =
        D.F t ^ A.card * restMean D A.card (q + 1) t := by
    intro q h A hA t
    rw [setIntegral_below (Finset.card_pos.1 (by omega)) (isLowerSet_Iio t)
      (integrable_kth hD A _).integrableOn, Finset.sum_congr rfl fun j hj =>
        setIntegral_congr_fun measurableSet_Iio fun u _ => h A j hj hA u,
      Finset.sum_const, nsmul_eq_mul, ← integral_const_mul,
      ← setIntegral_weight D (by omega)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (mul_assoc _ _ _).symm)
  induction q with
  | zero =>
    refine ⟨fun A j hj hA t => ?_, step 0 fun A j hj hA t => ?_⟩ <;>
    · rw [setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio)
        fun w hw => kth_one_update hj hw, setIntegral_const, prob_below_Iio,
        Finset.card_erase_of_mem hj, smul_eq_mul, restMean_zero]
  | succ q ih =>
    have h1 : ∀ (A : Finset ι) (j : ι), j ∈ A → q + 1 + 1 ≤ A.card → ∀ t : ℝ,
        ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1 + 1) (Function.update w j t)
          ∂(Measure.pi fun _ => D.law) =
            D.F t ^ (A.card - 1) * restMean D (A.card - 1) (q + 1) t := by
      intro A j hj hA t
      have hc := Finset.card_erase_of_mem hj
      rw [setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio)
        fun w hw => kth_update (by omega) hA hj hw,
        ih.2 (A.erase j) (by omega) t, hc]
    exact ⟨h1, step _ h1⟩

omit [DecidableEq ι] in
/-- The expected `q + 1`-st highest value in `A`, integrated over the event that all values in `A`
are below `t`: `F(t)^r restMean D r (q + 1) t` for `r = |A|`. -/
theorem setIntegral_kth (hD : Integrable (fun x => x) D.law) {q : ℕ} {A : Finset ι}
    (hA : q + 1 ≤ A.card) (t : ℝ) :
    ∫ v in Below A (Set.Iio t), kth A (q + 1) v ∂(Measure.pi fun _ => D.law) =
      D.F t ^ A.card * restMean D A.card (q + 1) t := by
  classical
  exact (setIntegral_kth_aux hD q).2 A hA t

/-- The same integral over the event that `j` has the highest value `t`. -/
theorem setIntegral_kth_update (hD : Integrable (fun x => x) D.law) {q : ℕ} {A : Finset ι} {j : ι}
    (hj : j ∈ A) (hA : q + 1 ≤ A.card) (t : ℝ) :
    ∫ w in Below (A.erase j) (Set.Iio t), kth A (q + 1) (Function.update w j t)
      ∂(Measure.pi fun _ => D.law) = D.F t ^ (A.card - 1) * restMean D (A.card - 1) q t :=
  (setIntegral_kth_aux hD q).1 A j hj hA t

theorem integrable_kth_update (hD : Integrable (fun x => x) D.law) (A : Finset ι) {q : ℕ}
    (hA : q + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t : ℝ) :
    IntegrableOn (fun w => kth A (q + 1) (Function.update w j t))
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have hm := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    exact (integrableOn_const (C := t)).congr_fun (fun w hw => (kth_one_update hj hw).symm) hm
  · exact (integrable_kth hD (A.erase j) q).integrableOn.congr_fun
      (fun w hw => (kth_update h hA hj hw).symm) hm

/-! ### The bids -/

/-- The bid of a bidder with value `x` in auction `k + 1` (`k = 0, …, K - 1`) of `K` sequential
first-price auctions with `N` bidders. In that auction `N - 1 - k` rivals are left and `K - k`
objects are still to be sold, including the present one. -/
noncomputable def firstBid (D : ValueDist) (N K k : ℕ) : ℝ → ℝ := restMean D (N - 1 - k) (K - k)

/-- The bid of a bidder with value `x` in auction `k + 1` (`k = 0, …, K - 1`) of `K` sequential
second-price auctions with `N` bidders. -/
noncomputable def secondBid (D : ValueDist) (N K k : ℕ) : ℝ → ℝ :=
  restMean D (N - 2 - k) (K - 1 - k)

/-- **(15.11)** (Krishna, p. 222): `β^II_k = β^I_{k+1}`. -/
theorem secondBid_eq_firstBid (D : ValueDist) (N K k : ℕ) :
    secondBid D N K k = firstBid D N K (k + 1) := by
  unfold secondBid firstBid
  congr 1 <;> omega

/-- Krishna, p. 222: in the last second-price auction the bid is the value. -/
theorem secondBid_last (D : ValueDist) (N : ℕ) {K k : ℕ} (hk : K ≤ k + 1) (x : ℝ) :
    secondBid D N K k x = x := by
  rw [secondBid, show K - 1 - k = 0 by omega, restMean_zero]

theorem isBidFunction_firstBid (D : ValueDist) {N K : ℕ} (hK : K < N) (k : ℕ) :
    IsBidFunction D.ω (firstBid D N K k) := isBidFunction_restMean D _ _ (by omega)

theorem isBidFunction_secondBid (D : ValueDist) {N K : ℕ} (hK : K < N) (k : ℕ) :
    IsBidFunction D.ω (secondBid D N K k) := isBidFunction_restMean D _ _ (by omega)

/-- **p. 219** (Krishna): `β^I_{k+1}(x) > β^I_k(x)`, and **p. 224**: `β^II_k(x) > β^I_k(x)`, for
`x > 0`. -/
theorem firstBid_mem_Ioo (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : 0 < x) : firstBid D N K k x ∈ Set.Ioo 0 (firstBid D N K (k + 1) x) := by
  have h := restMean_succ_mem_Ioo D (r := N - 1 - k) (q := K - 1 - k) (by omega) hx
  unfold firstBid
  rwa [show K - k = K - 1 - k + 1 by omega, show N - 1 - (k + 1) = N - 1 - k - 1 by omega,
    show K - (k + 1) = K - 1 - k by omega]

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strategies that use the announced prices

Krishna, *Auction Theory*, pp. 214-215. If the first-period strategy `β₁` is increasing, the price
`p₁ = β₁(y₁)` of a first-price auction reveals the value `y₁` of the winner, and the complete
strategy for the second period is to bid `β₂(x)` if `x ≤ y₁` and `β₂(y₁)` if `x > y₁`.

* `revealed β ω h`: the values that are revealed by the prices `h`; a price that is not a bid
  `β_k(t)` of any value `t ∈ [0, ω]` reveals nothing.
* `cappedStrategy β ω`: in period `k` bid `β_k(z)`, where `z` is the smallest of the own value and
  the values revealed so far.
* `lowerBounds (revealed β ω h)`: the values that a rival who is still active can have.
* `first_top_win`, `first_top_lose`: one first-price auction when the active rivals follow such a
  strategy, and rival `j` has the highest value `t`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ℕ → ℝ → ℝ} {ω : EReal}

/-- The values revealed by the prices `h`, if the bid in period `k` is `β k`: all `t ∈ [0, ω]` such
that `β k t` is the price announced in period `k`, for some `k`. -/
def revealed (β : ℕ → ℝ → ℝ) (ω : EReal) (h : List ℝ) : Set ℝ :=
  {t | t ∈ closedSupport ω ∧ ∃ k, h[k]? = some (β k t)}

/-- The value that determines the bid: the smallest of the own value and the revealed values. -/
noncomputable def cap (β : ℕ → ℝ → ℝ) (ω : EReal) (x : ℝ) (h : List ℝ) : ℝ :=
  sInf (insert x (revealed β ω h))

/-- The strategy that bids `β_k` at the smallest of the own value and the revealed values. -/
noncomputable def cappedStrategy (β : ℕ → ℝ → ℝ) (ω : EReal) : Strategy :=
  fun x h => β h.length (cap β ω x h)

@[simp] theorem revealed_nil (β : ℕ → ℝ → ℝ) (ω : EReal) : revealed β ω [] = ∅ := by
  ext t; simp [revealed]

theorem cap_eq_self {x : ℝ} {h : List ℝ} (hx : x ∈ lowerBounds (revealed β ω h)) :
    cap β ω x h = x :=
  IsLeast.csInf_eq ⟨Set.mem_insert _ _, by
    rintro t (rfl | ht)
    · exact le_rfl
    · exact hx ht⟩

theorem bddBelow_insert_revealed (x : ℝ) (h : List ℝ) :
    BddBelow (insert x (revealed β ω h)) :=
  BddBelow.insert x ⟨0, fun _ ht => ht.1.1⟩

theorem cap_le (x : ℝ) (h : List ℝ) : cap β ω x h ≤ x :=
  csInf_le (bddBelow_insert_revealed x h) (Set.mem_insert _ _)

theorem cap_mem {x : ℝ} (hx : x ∈ closedSupport ω) (h : List ℝ) :
    cap β ω x h ∈ closedSupport ω := by
  refine ⟨le_csInf (Set.insert_nonempty _ _) ?_, le_trans (by exact_mod_cast cap_le x h) hx.2⟩
  rintro t (rfl | ht)
  · exact hx.1
  · exact ht.1.1

/-- Values below the cap are possible values of an active rival. -/
theorem Iio_cap_subset (x : ℝ) (h : List ℝ) :
    Set.Iio (cap β ω x h) ⊆ lowerBounds (revealed β ω h) := fun _ hz _ ht =>
  (le_of_lt hz).trans (csInf_le (bddBelow_insert_revealed x h) (Set.mem_insert_of_mem _ ht))

/-- If the own value is above a revealed value, no active rival has a value above the cap. -/
theorem lowerBounds_subset_Iic_cap {x : ℝ} {h : List ℝ}
    (hx : x ∉ lowerBounds (revealed β ω h)) :
    lowerBounds (revealed β ω h) ⊆ Set.Iic (cap β ω x h) := by
  intro z hz
  simp only [mem_lowerBounds, not_forall, not_le] at hx
  obtain ⟨t, ht, htx⟩ := hx
  change z ≤ sInf _
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro u (rfl | hu)
  · exact (hz ht).trans htx.le
  · exact hz hu

/-- After the price `β_k(t)` in period `k`, active rivals have values below `t`. -/
theorem Iio_subset_lowerBounds_append (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω))
    {h : List ℝ} {t : ℝ} (htω : t ∈ closedSupport ω) (ht : t ∈ lowerBounds (revealed β ω h)) :
    Set.Iio t ⊆ lowerBounds (revealed β ω (h ++ [β h.length t])) := by
  rintro z hz u ⟨huω, k, hk⟩
  refine (le_of_lt hz).trans ?_
  rcases lt_trichotomy k h.length with hlt | rfl | hgt
  · rw [List.getElem?_append_left hlt] at hk
    exact ht ⟨huω, k, hk⟩
  · simp only [List.getElem?_concat_length, Option.some.injEq] at hk
    exact ((hβ _).injOn htω huω hk).le
  · rw [List.getElem?_eq_none (by simp; omega)] at hk
    simp at hk

theorem cappedStrategy_eq {x : ℝ} {h : List ℝ} (hx : x ∈ lowerBounds (revealed β ω h)) :
    cappedStrategy β ω x h = β h.length x := by rw [cappedStrategy, cap_eq_self hx]

/-- The strategy is a measurable function of the value and the prices. -/
theorem isMeasurableStrategy_capped (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω))
    (hm : ∀ k, Measurable (β k)) : IsMeasurableStrategy (cappedStrategy β ω) := by
  intro n
  have hcap : Measurable fun q : ℝ × (Fin n → ℝ) => cap β ω q.1 (List.ofFn q.2) := by
    refine measurable_of_Iio fun a => ?_
    have hset : (fun q : ℝ × (Fin n → ℝ) => cap β ω q.1 (List.ofFn q.2)) ⁻¹' Set.Iio a =
        (Prod.fst ⁻¹' Set.Iio a) ∪ ⋃ k : Fin n, (fun q : ℝ × (Fin n → ℝ) => q.2 k) ⁻¹'
          (β k '' (closedSupport ω ∩ Set.Iio a)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iUnion]
      rw [cap, csInf_lt_iff (bddBelow_insert_revealed _ _) (Set.insert_nonempty _ _)]
      constructor
      · rintro ⟨t, (rfl | ⟨htω, k, hk⟩), hta⟩
        · exact Or.inl hta
        · have hkn : k < n := by
            by_contra hkn
            rw [List.getElem?_eq_none (by simpa using hkn)] at hk
            simp at hk
          refine Or.inr ⟨⟨k, hkn⟩, t, ⟨htω, hta⟩, ?_⟩
          rw [List.getElem?_ofFn] at hk
          simpa [hkn, eq_comm] using hk
      · rintro (h | ⟨k, t, ⟨htω, hta⟩, ht⟩)
        · exact ⟨_, Set.mem_insert _ _, h⟩
        · refine ⟨t, Set.mem_insert_of_mem _ ⟨htω, k, ?_⟩, hta⟩
          rw [List.getElem?_ofFn]
          simp [ht]
    rw [hset]
    refine (measurable_fst measurableSet_Iio).union (MeasurableSet.iUnion fun k => ?_)
    refine ((measurable_pi_apply k).comp measurable_snd) ?_
    refine MeasurableSet.image_of_measurable_injOn ?_ (hm k)
      ((hβ k).injOn.mono Set.inter_subset_left)
    exact (ordConnected_closedSupport ω).measurableSet.inter measurableSet_Iio
  have : (fun q : ℝ × (Fin n → ℝ) => cappedStrategy β ω q.1 (List.ofFn q.2)) =
      fun q => β n (cap β ω q.1 (List.ofFn q.2)) := by
    funext q; simp [cappedStrategy]
  rw [this]
  exact (hm n).comp hcap

/-! ### One first-price auction -/

variable {i : ι} {x : ℝ} {a : List ℝ → ℝ} {m : ℕ} {r : List (ι × ℝ)} {j : ι} {t : ℝ} {w : ι → ℝ}

/-- The bids of the active rivals when `j` has the highest value `t`. -/
theorem rival_bid (hs : t ∈ lowerBounds (revealed β ω (announced r)))
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t)) {l : ι} (hl : l ∈ active r)
    (hli : l ≠ i) :
    plansAt (cappedStrategy β ω) i a (Function.update w j t) l (announced r) =
      β r.length (Function.update w j t l) := by
  rw [plansAt_of_ne _ _ _ hli, cappedStrategy_eq, length_announced]
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]; exact hs
  · rw [Function.update_of_ne hlj]
    intro u hu
    exact (le_of_lt (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))).trans (hs hu)

/-- If bidder `i` bids more than the bid `β_k(t)` of the rival with the highest value, he wins and
pays his bid. -/
theorem first_top_win (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω)) (hi : i ∈ active r)
    (hm : m + 1 ≤ (active r).card) (htω : t ∈ closedSupport ω)
    (hs : t ∈ lowerBounds (revealed β ω (announced r)))
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t))
    (hwω : ∀ l, w l ∈ closedSupport ω) (hb : β r.length t < a (announced r)) :
    expect (firstRule ι) (plansAt (cappedStrategy β ω) i a (Function.update w j t)) (profit i x)
      (m + 1) r = x - a (announced r) := by
  rw [expect_succ_of_lt hi fun l hl hli => ?_, firstRule, plansAt_self, expect_profit_win x hi hm]
  rw [rival_bid hs hw hl hli, plansAt_self]
  refine lt_of_le_of_lt ?_ hb
  by_cases hlj : l = j
  · rw [hlj, Function.update_self]
  · rw [Function.update_of_ne hlj]
    exact ((hβ _) (hwω l) htω
      (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))).le

/-- If bidder `i` bids less than the bid `β_k(t)` of the rival `j` with the highest value, `j` wins,
`β_k(t)` is announced, and the sale continues without `j`. -/
theorem first_top_lose (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω))
    (hj : j ∈ (active r).erase i) (htω : t ∈ closedSupport ω)
    (hs : t ∈ lowerBounds (revealed β ω (announced r)))
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t))
    (hwω : ∀ l, w l ∈ closedSupport ω) (hb : a (announced r) < β r.length t) :
    expect (firstRule ι) (plansAt (cappedStrategy β ω) i a (Function.update w j t)) (profit i x)
      (m + 1) r =
    expect (firstRule ι) (plansAt (cappedStrategy β ω) i a w) (profit i x) m
      (r ++ [(j, β r.length t)]) := by
  obtain ⟨hji, hjr⟩ := Finset.mem_erase.1 hj
  have hbj : plansAt (cappedStrategy β ω) i a (Function.update w j t) j (announced r) =
      β r.length t := by rw [rival_bid hs hw hjr hji, Function.update_self]
  rw [expect_succ_of_lt hjr fun l hl hlj => ?_, firstRule, hbj]
  · refine expect_congr isLocalRule_first m _ fun l hl => ?_
    rw [active_append] at hl
    by_cases hli : l = i
    · rw [hli, plansAt_self, plansAt_self]
    · rw [plansAt_of_ne _ _ _ hli, plansAt_of_ne _ _ _ hli,
        Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  · rw [hbj]
    by_cases hli : l = i
    · rw [hli, plansAt_self]; exact hb
    · rw [rival_bid hs hw hl hli, Function.update_of_ne hlj]
      exact (hβ _) (hwω l) htω (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium of the sequential first-price auctions

Krishna, *Auction Theory*, Propositions 15.1 and 15.2 (pp. 214-219).

`firstStrategy D N K` bids `β^I_k(x)` in auction `k`, or `β^I_k(y)` if the announced prices reveal
that no active rival has a value above `y < x`. Fix a bidder `i` with value `x`, and suppose that
the others follow this strategy and that the `n` active rivals' values are independent draws, given
that they lie in the lower set `s`. If `m` objects remain, then

* no plan gives `i` more than `E[max(x - Y_m, 0)]`, where `Y_m` is the `m`-th highest value of the
  active rivals (`first_le`): the price that `i` pays when he wins is on average at least `Y_m`;
* the strategy gives exactly this (`first_eq`).

Both are proved by induction over the number of auctions that remain, and they hold after every
record. Hence `firstStrategy` is a symmetric equilibrium (`firstStrategy_isSymmetricEq`), and it is
optimal after every history (`firstStrategy_sequentially_optimal`), given the belief that the active
rivals' values are independent draws below all revealed values.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-- Krishna, pp. 215-219: in auction `k` bid `β^I_k(x)`, or `β^I_k(y)` if the smallest value `y`
that is revealed by the announced prices is below `x`. -/
noncomputable def firstStrategy (D : ValueDist) (N K : ℕ) : Strategy :=
  cappedStrategy (firstBid D N K) D.ω

theorem isMeasurable_firstStrategy (D : ValueDist) {N K : ℕ} (hK : K < N) :
    IsMeasurableStrategy (firstStrategy D N K) :=
  isMeasurableStrategy_capped (fun k => (isBidFunction_firstBid D hK k).strict)
    fun k => (isBidFunction_firstBid D hK k).cont.measurable

omit [DecidableEq ι] in
/-- Almost surely all values lie in the interior of the support. -/
theorem ae_mem_support (D : ValueDist) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ j, v j ∈ openSupport D.ω := by
  have := D.isProbabilityMeasure_law
  rw [ae_all_iff]
  exact fun j => (measurePreserving_eval (fun _ : ι => D.law) j).quasiMeasurePreserving.ae
    D.ae_mem_openSupport

omit [DecidableEq ι] in
theorem integrable_gain (hD : Integrable (fun x => x) D.law) (A : Finset ι) (m : ℕ) (x : ℝ) :
    Integrable (fun v => max (x - kth A m v) 0) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  exact ((integrable_const x).sub (integrable_kth hD A m)).pos_part

theorem integrable_gain_update (hD : Integrable (fun x => x) D.law) (A : Finset ι) {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t x : ℝ) :
    IntegrableOn (fun w => max (x - kth A (m + 1) (Function.update w j t)) 0)
      (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  exact ((integrable_const x).sub (integrable_kth_update hD A hA hj t)).pos_part

/-- The expected value of `x - Y_{m+1}` when `j` has the highest value `t`. -/
theorem setIntegral_sub_kth_update (hD : Integrable (fun x => x) D.law) {A : Finset ι} {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t x : ℝ) :
    ∫ w in Below (A.erase j) (Set.Iio t), (x - kth A (m + 1) (Function.update w j t))
      ∂(Measure.pi fun _ => D.law) =
        D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) := by
  have := D.isProbabilityMeasure_law
  rw [integral_sub (integrable_const x).integrableOn (integrable_kth_update hD A hA hj t),
    setIntegral_kth_update hD hj hA, setIntegral_const, prob_below_Iio,
    Finset.card_erase_of_mem hj, smul_eq_mul]
  ring

theorem setIntegral_sub_kth_update_le (hD : Integrable (fun x => x) D.law) {A : Finset ι} {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) (t x : ℝ) :
    D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) ≤
      ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth A (m + 1) (Function.update w j t)) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  rw [← setIntegral_sub_kth_update hD hA hj]
  exact setIntegral_mono ((integrable_const x).sub (integrable_kth_update hD A hA hj t))
    (integrable_gain_update hD A hA hj t x) fun w => le_max_left _ _

theorem setIntegral_gain_update_of_le (hD : Integrable (fun x => x) D.law) {A : Finset ι} {m : ℕ}
    (hA : m + 1 ≤ A.card) {j : ι} (hj : j ∈ A) {t x : ℝ} (htx : t ≤ x) :
    ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth A (m + 1) (Function.update w j t)) 0
      ∂(Measure.pi fun _ => D.law) =
        D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) := by
  rw [← setIntegral_sub_kth_update hD hA hj]
  refine setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) fun w hw => ?_
  exact max_eq_left (sub_nonneg.2 ((kth_update_le (by omega) hA hw).trans htx))

/-- The gain when the highest rival `j` is removed. -/
theorem setIntegral_gain_update_succ {A : Finset ι} {m : ℕ} (hm : 1 ≤ m) (hA : m + 1 ≤ A.card)
    {j : ι} (hj : j ∈ A) (t x : ℝ) :
    ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth A (m + 1) (Function.update w j t)) 0
      ∂(Measure.pi fun _ => D.law) =
    ∫ w in Below (A.erase j) (Set.Iio t), max (x - kth (A.erase j) m w) 0
      ∂(Measure.pi fun _ => D.law) :=
  setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) fun w hw => by
    simp only [kth_update hm hA hj hw]

/-- **No plan is better** (Krishna, pp. 214-219). After any record `r`, if the others follow
`firstStrategy` and the active rivals' values are independent draws from the lower set `s` of
possible values, the expected profit of any plan `a` is at most the expectation of
`max(x - Y_m, 0)`. -/
theorem first_le (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι) (i : ι)
    (x : ℝ) (a : List ℝ → ℝ) (m : ℕ) : ∀ (r : List (ι × ℝ)) (s : Set ℝ), i ∈ active r →
      (active r).card + r.length = Fintype.card ι → r.length + m = K → IsLowerSet s →
      s ⊆ lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r)) →
      IntegrableOn (fun v => expect (firstRule ι)
        (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) m r)
        (Below ((active r).erase i) s) (Measure.pi fun _ => D.law) →
      ∫ v in Below ((active r).erase i) s, expect (firstRule ι)
        (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) m r
        ∂(Measure.pi fun _ => D.law) ≤
      ∫ v in Below ((active r).erase i) s, max (x - kth ((active r).erase i) m v) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  have hβ := fun k => (isBidFunction_firstBid D hK k).strict
  induction m with
  | zero =>
    intro r s hi _ _ _ _ _
    simp only [expect_zero, profit_of_mem_active hi, integral_zero]
    exact integral_nonneg fun v => le_max_right _ _
  | succ m ih =>
    intro r s hi hcard hKm hs hsR hint
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    set b := a (announced r)
    have hbid : firstBid D N K r.length = restMean D A.card (m + 1) := by
      rw [firstBid, hAc]; congr 1; omega
    set W := {t | t ∈ s ∧ firstBid D N K r.length t < b} with hW
    have hWlow : IsLowerSet W := fun u u' huu' hu =>
      ⟨hs huu' hu.1, ((isBidFunction_firstBid D hK _).mono huu').trans_lt hu.2⟩
    have hsm := hs.ordConnected.measurableSet
    have hWm := hWlow.ordConnected.measurableSet
    have hWs : W ⊆ s := fun u hu => hu.1
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hgi := (integrable_gain hD A (m + 1) x).integrableOn (s := Below A s)
    rw [setIntegral_below hne hs hint, setIntegral_below hne hs hgi]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjr := Finset.mem_erase.1 hj
    have hI := integrable_below hs hj hint
    have hJ := integrable_below hs hj hgi
    have hIae := ae_integrable_below hs hj hint
    rw [← Set.union_sdiff_cancel hWs, setIntegral_union Set.disjoint_sdiff_right
      (hsm.diff hWm) (hI.mono_set hWs) (hI.mono_set Set.sdiff_subset),
      setIntegral_union Set.disjoint_sdiff_right (hsm.diff hWm) (hJ.mono_set hWs)
        (hJ.mono_set Set.sdiff_subset)]
    refine add_le_add ?_ ?_
    · -- bidder `i` wins now
      have h1 : ∫ t in W, ∫ w in Below (A.erase j) (Set.Iio t), expect (firstRule ι)
          (plansAt (firstStrategy D N K) i a (Function.update w j t)) (profit i x) (m + 1) r
          ∂(Measure.pi fun _ => D.law) ∂D.law =
          ∫ t in W, D.F t ^ (A.card - 1) * (x - b) ∂D.law := by
        refine setIntegral_congr_ae hWm ?_
        filter_upwards [D.ae_mem_openSupport] with t ht htW
        have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
            expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
              (profit i x) (m + 1) r = x - b := by
          filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
          exact first_top_win hβ hi hma (openSupport_subset_closedSupport _ ht) (hsR htW.1) hw
            (fun l => openSupport_subset_closedSupport _ (hwω l)) htW.2
        rw [setIntegral_congr_ae (measurableSet_below _ measurableSet_Iio) h2, setIntegral_const,
          prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul]
      rw [h1]
      have h3 := setIntegral_weight_le hD (r := A.card) (q := m) hmA hWlow (b := b)
        fun t ht => hbid ▸ ht.2.le
      have hn : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
      have hw1 := integrable_weight_mul (D := D) (integrable_const (μ := D.law) (1 : ℝ)) A.card
      have hiF : Integrable (fun t => D.F t ^ (A.card - 1)) D.law :=
        Integrable.of_bound (D.F_continuous.pow _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (D.F_nonneg u) _)]
            exact pow_le_one₀ (D.F_nonneg u) (D.F_le_one u))
      have hiM : Integrable (fun t => D.F t ^ (A.card - 1) * restMean D (A.card - 1) m t) D.law :=
        (integrable_restMean hD (by omega)).bdd_mul (c := 1)
          (D.F_continuous.pow _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (D.F_nonneg u) _)]
            exact pow_le_one₀ (D.F_nonneg u) (D.F_le_one u))
      have h4 : ∫ t in W, D.F t ^ (A.card - 1) * restMean D (A.card - 1) m t ∂D.law ≤
          ∫ t in W, D.F t ^ (A.card - 1) * b ∂D.law := by
        simp only [mul_assoc, integral_const_mul] at h3
        exact le_of_mul_le_mul_left h3 hn
      calc ∫ t in W, D.F t ^ (A.card - 1) * (x - b) ∂D.law
          ≤ ∫ t in W, D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) ∂D.law := by
            simp only [mul_sub]
            rw [integral_sub (hiF.mul_const x).integrableOn (hiF.mul_const b).integrableOn,
              integral_sub (hiF.mul_const x).integrableOn hiM.integrableOn]
            linarith
        _ ≤ _ := by
            refine setIntegral_mono ?_ (hJ.mono_set hWs)
              fun t => setIntegral_sub_kth_update_le hD hmA hj t x
            simp only [mul_sub]
            exact ((hiF.mul_const x).sub hiM).integrableOn
    · -- bidder `i` loses now
      refine setIntegral_mono_ae_restrict (hI.mono_set Set.sdiff_subset)
        (hJ.mono_set Set.sdiff_subset) ?_
      have hne' : ∀ᵐ t ∂D.law, t ∈ openSupport D.ω → firstBid D N K r.length t ≠ b := by
        have h0 := Krishna.PrivateValues.law_eq_zero_of_strictMonoOn (hβ r.length) b
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with t ht _
        exact ht
      rw [Filter.EventuallyLE, ae_restrict_iff' (hsm.diff hWm)]
      rw [ae_restrict_iff' hsm] at hIae
      filter_upwards [D.ae_mem_openSupport, hne', hIae] with t ht hneb hint' htW
      have hts := htW.1
      have hbt : b < firstBid D N K r.length t :=
        lt_of_le_of_ne (not_lt.1 fun h => htW.2 ⟨hts, h⟩) (hneb ht).symm
      have htc := openSupport_subset_closedSupport _ ht
      have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
            (profit i x) (m + 1) r =
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a w) (profit i x) m
            (r ++ [(j, firstBid D N K r.length t)]) := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_lose hβ hj htc (hsR hts) hw
          (fun l => openSupport_subset_closedSupport _ (hwω l)) hbt
      have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
      have hint2 := (hint' hts).congr_fun_ae ((ae_restrict_iff' hmB).2 h2)
      rw [setIntegral_congr_ae hmB h2]
      have hact : (active (r ++ [(j, firstBid D N K r.length t)])).erase i = A.erase j := by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : i ∈ active (r ++ [(j, firstBid D N K r.length t)]) := by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      have hann : announced (r ++ [(j, firstBid D N K r.length t)]) =
          announced r ++ [firstBid D N K (announced r).length t] := by
        rw [announced_append, length_announced]
      have hih := ih (r ++ [(j, firstBid D N K r.length t)]) (Set.Iio t) hir
        (by rw [card_active_append hjr.2]; simp only [List.length_append, List.length_singleton]
            omega)
        (by simp only [List.length_append, List.length_singleton]; omega) (isLowerSet_Iio t)
        (by rw [hann]; exact Iio_subset_lowerBounds_append hβ htc (hsR hts))
        (by rw [hact]; exact hint2)
      rw [hact] at hih
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [expect_zero, profit_of_mem_active hir, integral_zero]
        exact integral_nonneg fun w => le_max_right _ _
      · rw [setIntegral_gain_update_succ hpos hmA hj t x]
        exact hih

/-! ### The strategy attains the bound -/

/-- The profit of a bidder who follows `firstStrategy` is between `0` and his value, whatever the
others do. -/
theorem first_profit_mem {K : ℕ} (hK : K < Fintype.card ι) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (s : ι → List ℝ → ℝ)
    (hs : s i = firstStrategy D (Fintype.card ι) K x) {m : ℕ} {r : List (ι × ℝ)}
    (hi : i ∈ active r) (hm : m ≤ (active r).card) :
    expect (firstRule ι) s (profit i x) m r ∈ Set.Icc 0 x := by
  refine expect_mem (convex_Icc 0 x) (fun r => profit i x r ∈ Set.Icc 0 x) (fun r hr w hw => ?_)
    (fun r hr => hr) m r hm (by rw [profit_of_mem_active hi]; exact ⟨le_rfl, hx.1⟩)
  rw [profit_append]
  by_cases hwi : w = i
  · subst hwi
    have hc := cap_mem (β := firstBid D (Fintype.card ι) K) hx (announced r)
    have h1 : firstRule ι (active r) (fun j => s j (announced r)) w =
        firstBid D (Fintype.card ι) K (announced r).length
          (cap (firstBid D (Fintype.card ι) K) D.ω x (announced r)) := by
      rw [firstRule, hs]; rfl
    rw [profit_of_mem_active hw, h1]
    have h2 := restMean_nonneg D (r := Fintype.card ι - 1 - (announced r).length)
      (q := K - (announced r).length) (by omega) hc.1
    have h3 := restMean_le D (K - (announced r).length)
      (Fintype.card ι - 1 - (announced r).length) (by omega) hc.1
    have h4 := cap_le (β := firstBid D (Fintype.card ι) K) (ω := D.ω) x (announced r)
    simp only [↓reduceIte, zero_add, firstBid]
    exact ⟨by unfold firstBid at *; linarith, by unfold firstBid at *; linarith⟩
  · simpa [hwi] using hr

theorem first_integrable {K : ℕ} (hK : K < Fintype.card ι) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport D.ω) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) :
    Integrable (fun v => expect (firstRule ι) (plansAt (firstStrategy D (Fintype.card ι) K) i
      (firstStrategy D (Fintype.card ι) K x) v) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hσ := isMeasurable_firstStrategy D hK
  refine Integrable.of_bound (measurable_expect_profit isMeasurableRule_first hσ i x (hσ.plan x) m
    r).aestronglyMeasurable x (Filter.Eventually.of_forall fun v => ?_)
  have h := first_profit_mem hK hx (plansAt (firstStrategy D (Fintype.card ι) K) i
      (firstStrategy D (Fintype.card ι) K x) v) (plansAt_self _ _ _ _) hi hm
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **The strategy attains the bound of `first_le`** (Krishna, pp. 214-219). After any record `r`
with `m ≥ 1` objects left, if the others follow `firstStrategy` and the active rivals' values are
independent draws from the lower set `s`, a bidder with value `x ∈ [0, ω]` who follows
`firstStrategy` has the expected profit `E[max(x - Y_m, 0)]`. The set `s` consists of possible
values of an active rival; if `x` is not one of them, `s` is the set of the values up to the
cap. -/
theorem first_eq (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι) (i : ι)
    {x : ℝ} (hx : x ∈ closedSupport D.ω) (m : ℕ) : ∀ (r : List (ι × ℝ)) (s : Set ℝ),
      1 ≤ m → i ∈ active r →
      (active r).card + r.length = Fintype.card ι → r.length + m = K → IsLowerSet s →
      s ⊆ lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r)) →
      (x ∉ s → Set.Iio (cap (firstBid D (Fintype.card ι) K) D.ω x (announced r)) ⊆ s ∧
        s ⊆ Set.Iic (cap (firstBid D (Fintype.card ι) K) D.ω x (announced r))) →
      ∫ v in Below ((active r).erase i) s, expect (firstRule ι)
        (plansAt (firstStrategy D (Fintype.card ι) K) i (firstStrategy D (Fintype.card ι) K x) v)
        (profit i x) m r ∂(Measure.pi fun _ => D.law) =
      ∫ v in Below ((active r).erase i) s, max (x - kth ((active r).erase i) m v) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  have hβ := fun k => (isBidFunction_firstBid D hK k).strict
  induction m with
  | zero => intro r s h1; omega
  | succ m ih =>
    intro r s _ hi hcard hKm hs hsR hxs
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    have hint := (first_integrable hK hx hi hma).integrableOn (s := Below A s)
    set a := firstStrategy D N K x with ha
    set c := cap (firstBid D N K) D.ω x (announced r) with hc
    have hcω : c ∈ closedSupport D.ω := cap_mem hx _
    have hcx : c ≤ x := cap_le _ _
    have hcs : Set.Iio c ⊆ s := by
      by_cases h : x ∈ s
      · exact fun u hu => hs ((le_of_lt hu).trans hcx) h
      · exact (hxs h).1
    have hcs' : ∀ u ∈ s, c < u → x < u ∧ x ∈ s := by
      intro u hu hcu
      by_cases h : x ∈ s
      · rw [hc, cap_eq_self (hsR h)] at hcu
        exact ⟨hcu, h⟩
      · exact absurd ((hxs h).2 hu) (not_le.2 hcu)
    have hb : a (announced r) = firstBid D N K r.length c := by
      rw [ha, firstStrategy, cappedStrategy, length_announced]
    have hbid : firstBid D N K r.length = restMean D A.card (m + 1) := by
      rw [firstBid, hAc]; congr 1; omega
    have hsm := hs.ordConnected.measurableSet
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hgi := (integrable_gain hD A (m + 1) x).integrableOn (s := Below A s)
    rw [setIntegral_below hne hs hint, setIntegral_below hne hs hgi]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := Finset.mem_erase.1 hj
    have hI := integrable_below hs hj hint
    have hJ := integrable_below hs hj hgi
    rw [← Set.union_sdiff_cancel hcs, setIntegral_union Set.disjoint_sdiff_right
      (hsm.diff measurableSet_Iio) (hI.mono_set hcs) (hI.mono_set Set.sdiff_subset),
      setIntegral_union Set.disjoint_sdiff_right (hsm.diff measurableSet_Iio) (hJ.mono_set hcs)
        (hJ.mono_set Set.sdiff_subset)]
    congr 1
    · -- bidder `i` wins now
      have h1 : ∫ t in Set.Iio c, ∫ w in Below (A.erase j) (Set.Iio t), expect (firstRule ι)
          (plansAt (firstStrategy D N K) i a (Function.update w j t)) (profit i x) (m + 1) r
          ∂(Measure.pi fun _ => D.law) ∂D.law =
          ∫ t in Set.Iio c, D.F t ^ (A.card - 1) * (x - firstBid D N K r.length c) ∂D.law := by
        refine setIntegral_congr_ae measurableSet_Iio ?_
        filter_upwards [D.ae_mem_openSupport] with t ht htW
        have htc := openSupport_subset_closedSupport _ ht
        have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
            expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
              (profit i x) (m + 1) r = x - firstBid D N K r.length c := by
          filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
          rw [← hb]
          exact first_top_win hβ hi hma htc (hsR (hcs htW)) hw
            (fun l => openSupport_subset_closedSupport _ (hwω l))
            (by rw [hb]; exact hβ _ htc hcω htW)
        rw [setIntegral_congr_ae (measurableSet_below _ measurableSet_Iio) h2, setIntegral_const,
          prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul]
      have h2 : ∫ t in Set.Iio c, ∫ w in Below (A.erase j) (Set.Iio t),
          max (x - kth A (m + 1) (Function.update w j t)) 0
          ∂(Measure.pi fun _ => D.law) ∂D.law =
          ∫ t in Set.Iio c, D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t) ∂D.law :=
        setIntegral_congr_fun measurableSet_Iio fun t ht =>
          setIntegral_gain_update_of_le hD hmA hj ((le_of_lt ht).trans hcx)
      rw [h1, h2]
      have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (show A.card ≠ 0 by omega)
      have hiF : Integrable (fun t => A.card * D.F t ^ (A.card - 1) * x) D.law :=
        integrable_weight_mul (integrable_const x) A.card
      have hiM := integrable_weight_mul
        (integrable_restMean hD (r := A.card - 1) (q := m) (by omega)) A.card
      refine mul_left_cancel₀ hn ?_
      rw [← integral_const_mul, ← integral_const_mul]
      have e1 : ∀ t, (A.card : ℝ) * (D.F t ^ (A.card - 1) * (x - firstBid D N K r.length c)) =
          A.card * D.F t ^ (A.card - 1) * (x - firstBid D N K r.length c) := fun t => by ring
      have e2 : ∀ t, (A.card : ℝ) * (D.F t ^ (A.card - 1) * (x - restMean D (A.card - 1) m t)) =
          A.card * D.F t ^ (A.card - 1) * x -
            A.card * D.F t ^ (A.card - 1) * restMean D (A.card - 1) m t := fun t => by ring
      simp only [e1, e2]
      rw [integral_sub hiF.integrableOn hiM.integrableOn, integral_mul_const, integral_mul_const,
        setIntegral_weight_one D (by omega), setIntegral_weight D (by omega), hbid]
      ring
    · -- bidder `i` loses now
      refine setIntegral_congr_ae (hsm.diff measurableSet_Iio) ?_
      have hnec : ∀ᵐ t ∂D.law, t ≠ c := by rw [ae_iff]; simp
      filter_upwards [D.ae_mem_openSupport, hnec] with t ht htne htW
      have hts := htW.1
      have hct : c < t := lt_of_le_of_ne (not_lt.1 htW.2) htne.symm
      obtain ⟨hxt, hxs'⟩ := hcs' t hts hct
      have htc := openSupport_subset_closedSupport _ ht
      have h2 : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a (Function.update w j t))
            (profit i x) (m + 1) r =
          expect (firstRule ι) (plansAt (firstStrategy D N K) i a w) (profit i x) m
            (r ++ [(j, firstBid D N K r.length t)]) := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_lose hβ hj htc (hsR hts) hw
          (fun l => openSupport_subset_closedSupport _ (hwω l))
          (by rw [hb]; exact hβ _ hcω htc hct)
      have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
      rw [setIntegral_congr_ae hmB h2]
      have hact : (active (r ++ [(j, firstBid D N K r.length t)])).erase i = A.erase j := by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : i ∈ active (r ++ [(j, firstBid D N K r.length t)]) := by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      have hann : announced (r ++ [(j, firstBid D N K r.length t)]) =
          announced r ++ [firstBid D N K (announced r).length t] := by
        rw [announced_append, length_announced]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [expect_zero, profit_of_mem_active hir, integral_zero]
        refine (setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_).symm
        rw [kth_one_update hj hw]
        exact max_eq_right (sub_nonpos.2 hxt.le)
      · have hih := ih (r ++ [(j, firstBid D N K r.length t)]) (Set.Iio t) hpos hir
          (by rw [card_active_append hjr.2]
              simp only [List.length_append, List.length_singleton]
              omega)
          (by simp only [List.length_append, List.length_singleton]; omega) (isLowerSet_Iio t)
          (by rw [hann]; exact Iio_subset_lowerBounds_append hβ htc (hsR hts))
          (fun h => absurd hxt h)
        rw [hact] at hih
        rw [setIntegral_gain_update_succ hpos hmA hj t x]
        exact hih

/-! ### Equilibrium -/

/-- The equilibrium profit, `E[max(x - Y_K, 0)]`: the bidder wins an object iff his value exceeds
the `K`-th highest value of the others, and on average he pays that value. -/
theorem first_interimPayoff (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    interimPayoff (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) i x
      (firstStrategy D (Fintype.card ι) K x) =
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  have h := first_eq hD hK i hx K [] Set.univ h1 (by simp) (by simp) (by simp) isLowerSet_univ
    (by simp) (fun h => absurd trivial h)
  simpa [interimPayoff, continuationPayoff] using h

theorem first_interimPayoff_le (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) (i : ι) (x : ℝ) (a : List ℝ → ℝ) :
    interimPayoff (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) i x a ≤
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  by_cases hint : Integrable (fun v => expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) K [])
      (Measure.pi fun _ : ι => D.law)
  · have h := first_le hD hK i x a K [] Set.univ (by simp) (by simp) (by simp) isLowerSet_univ
      (by simp) (by simpa using hint)
    simpa [interimPayoff, continuationPayoff] using h
  · rw [interimPayoff, continuationPayoff, integral_undef hint]
    exact integral_nonneg fun v => le_max_right _ _

/-- **Propositions 15.1 and 15.2** (Krishna, pp. 217, 219), equilibrium. `K` objects are sold in a
sequence of first-price auctions to `N > K` bidders with single-unit demand, whose values are
independent draws from `D` with a finite mean. Then `firstStrategy` is a symmetric equilibrium: no
plan, however it depends on the announced prices, gives a bidder more. -/
theorem firstStrategy_isSymmetricEq (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) := fun i x hx a => by
  rw [first_interimPayoff hD h1 hK i hx]
  exact first_interimPayoff_le hD hK i x a

/-- The belief of bidder `i` after the record `r`: the values are independent draws, conditional on
the event that the values of the active rivals of `i` lie in `s`. -/
noncomputable def belief (D : ValueDist) (r : List (ι × ℝ)) (i : ι) (s : Set ℝ) :
    Measure (ι → ℝ) :=
  ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law) (Below ((active r).erase i) s)

theorem integral_belief (r : List (ι × ℝ)) (i : ι) (s : Set ℝ) (g : (ι → ℝ) → ℝ) :
    ∫ v, g v ∂(belief D r i s) =
      ((Measure.pi fun _ : ι => D.law) (Below ((active r).erase i) s))⁻¹.toReal *
        ∫ v in Below ((active r).erase i) s, g v ∂(Measure.pi fun _ : ι => D.law) := by
  rw [belief, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]

/-- If no bidder wins twice, `N - k` bidders are active after `k` auctions. -/
theorem card_active {r : List (ι × ℝ)} (hr : (r.map Prod.fst).Nodup) :
    (active r).card + r.length = Fintype.card ι := by
  have h : active r = Finset.univ \ (r.map Prod.fst).toFinset := by
    ext j; simp [mem_active]
  have hle := Finset.card_le_univ (r.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup hr, List.length_map] at hle
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), List.toFinset_card_of_nodup hr,
    List.length_map, Finset.card_univ]
  omega

/-- **Sequential rationality** (Krishna, pp. 214-215). After *every* record `r` of fewer than `K`
auctions, that is, whatever prices have been announced and whatever bidder `i` himself has bid
before, `firstStrategy` is optimal for `i` against every plan for the remaining auctions, given that
the others follow it and that the values of the active rivals are independent draws conditional on
being at most every revealed value. -/
theorem firstStrategy_sequentially_optimal (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {r : List (ι × ℝ)} (hr : (r.map Prod.fst).Nodup) (hrK : r.length < K)
    {i : ι} (hi : i ∈ active r) {x : ℝ} (hx : x ∈ closedSupport D.ω) (a : List ℝ → ℝ) :
    continuationPayoff (firstRule ι) (firstStrategy D (Fintype.card ι) K)
      (belief D r i (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))))
      (K - r.length) r i x a ≤
    continuationPayoff (firstRule ι) (firstStrategy D (Fintype.card ι) K)
      (belief D r i (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))))
      (K - r.length) r i x (firstStrategy D (Fintype.card ι) K x) := by
  have hs : IsLowerSet (lowerBounds
      (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))) := fun u u' huu' hu t ht =>
    le_trans huu' (hu ht)
  unfold continuationPayoff
  rw [integral_belief, integral_belief]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [first_eq hD hK i hx (K - r.length) r _ (by omega) hi (card_active hr) (by omega) hs
    subset_rfl fun h => ⟨Iio_cap_subset x _, lowerBounds_subset_Iic_cap h⟩]
  by_cases hint : IntegrableOn (fun v => expect (firstRule ι)
      (plansAt (firstStrategy D (Fintype.card ι) K) i a v) (profit i x) (K - r.length) r)
      (Below ((active r).erase i)
        (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced r))))
      (Measure.pi fun _ : ι => D.law)
  · exact first_le hD hK i x a (K - r.length) r _ hi (card_active hr) (by omega) hs subset_rfl hint
  · rw [integral_undef hint]
    exact integral_nonneg fun v => le_max_right _ _

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equilibrium of the sequential second-price auctions

Krishna, *Auction Theory*, Proposition 15.3 (pp. 221-224).

`secondStrategy D N K` bids `β^II_k(x) = β^I_{k+1}(x)` in auction `k < K` and the value `x` in the
last auction, whatever prices have been announced. The announced price of a second-price auction
reveals the value of the runner-up, who is still active, and not the value of the winner. Therefore
the statements here fix the rival `j` with the highest value `t` among the active rivals; the values
of the others are independent draws below `t`.

* `second_le_top`: no plan gives more than `E[max(x - Y_m, 0)]`, for *each* such `t`;
* `second_eq_top`: the strategy gives exactly this, for each `t`.

So the strategy is optimal whatever a bidder has learnt about the highest value of his active rivals
(`secondStrategy_sequentially_optimal`), and in particular before the first auction
(`secondStrategy_isSymmetricEq`).
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-- **Proposition 15.3** (Krishna, p. 223), the strategy: in auction `k` bid `β^II_k(x)`,
independently of the announced prices. -/
noncomputable def secondStrategy (D : ValueDist) (N K : ℕ) : Strategy :=
  fun x h => secondBid D N K h.length x

theorem isMeasurable_secondStrategy (D : ValueDist) {N K : ℕ} (hK : K < N) :
    IsMeasurableStrategy (secondStrategy D N K) := fun k => by
  have : (fun q : ℝ × (Fin k → ℝ) => secondStrategy D N K q.1 (List.ofFn q.2)) =
      fun q => secondBid D N K k q.1 := by
    funext q; simp [secondStrategy]
  rw [this]
  exact (isBidFunction_secondBid D hK k).cont.measurable.comp measurable_fst

/-! ### One second-price auction -/

variable {N K : ℕ} {i : ι} {x : ℝ} {a : List ℝ → ℝ} {m : ℕ} {r : List (ι × ℝ)} {j : ι} {t : ℝ}
  {w : ι → ℝ}

omit [Fintype ι] in
theorem second_rival_bid (v : ι → ℝ) {l : ι} (hli : l ≠ i) :
    plansAt (secondStrategy D N K) i a v l (announced r) = secondBid D N K r.length (v l) := by
  rw [plansAt_of_ne _ _ _ hli, secondStrategy, length_announced]

omit [Fintype ι] in
/-- The price is the bid of a highest bidder among the other active bidders. -/
theorem secondRule_eq {A : Finset ι} {b : ι → ℝ} {l l' : ι} (hl' : l' ∈ A.erase l)
    (h : ∀ u ∈ A.erase l, b u ≤ b l') : secondRule ι A b l = b l' :=
  orderStat_one_eq_of_forall_le (x := fun u : {u // u ∈ A.erase l} => b u) (i := ⟨l', hl'⟩)
    fun u => h u u.2

/-- The weight of winning: `1` if the bid `b` is above the highest rival bid `c`, `1/2` in a tie,
and `0` if it is below. -/
noncomputable def winWeight (b c : ℝ) : ℝ := if c < b then 1 else if b = c then 1 / 2 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem winWeight_mem (b c : ℝ) : winWeight b c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold winWeight; split_ifs <;> norm_num

/-- One second-price auction when rival `j` has the highest value `t`: bidder `i` wins at the price
`β_k(t)` with probability `winWeight`, and otherwise the sale continues without `j`. -/
theorem second_step (hK : K < N) (hi : i ∈ active r) (hm : m + 1 ≤ (active r).card)
    (hj : j ∈ (active r).erase i) (htω : t ∈ closedSupport D.ω)
    (hw : w ∈ Below (((active r).erase i).erase j) (Set.Iio t))
    (hwω : ∀ l, w l ∈ closedSupport D.ω) :
    expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j t))
      (profit i x) (m + 1) r =
    winWeight (a (announced r)) (secondBid D N K r.length t) *
        (x - secondBid D N K r.length t) +
      (1 - winWeight (a (announced r)) (secondBid D N K r.length t)) *
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a w) (profit i x) m
          (r ++ [(j, secondRule ι (active r) (fun l =>
            plansAt (secondStrategy D N K) i a w l (announced r)) j)]) := by
  obtain ⟨hji, hjr⟩ := Finset.mem_erase.1 hj
  have hβ := (isBidFunction_secondBid D hK r.length).strict
  set s := plansAt (secondStrategy D N K) i a (Function.update w j t) with hsdef
  have hsi : s i (announced r) = a (announced r) := by rw [hsdef, plansAt_self]
  have hsj : s j (announced r) = secondBid D N K r.length t := by
    rw [hsdef, second_rival_bid _ hji, Function.update_self]
  have hsl : ∀ l ∈ active r, l ≠ i → l ≠ j → s l (announced r) < s j (announced r) := by
    intro l hl hli hlj
    rw [hsj, hsdef, second_rival_bid _ hli, Function.update_of_ne hlj]
    exact hβ (hwω l) htω (hw l (Finset.mem_erase.2 ⟨hlj, Finset.mem_erase.2 ⟨hli, hl⟩⟩))
  have hle : ∀ l ∈ (active r).erase i, s l (announced r) ≤ s j (announced r) := by
    intro l hl
    obtain ⟨hli, hlr⟩ := Finset.mem_erase.1 hl
    by_cases hlj : l = j
    · rw [hlj]
    · exact (hsl l hlr hli hlj).le
  have hpi : secondRule ι (active r) (fun l => s l (announced r)) i =
      secondBid D N K r.length t := by rw [secondRule_eq hj hle, hsj]
  have hwin : expect (secondRule ι) s (profit i x) m (r ++ [(i,
      secondRule ι (active r) (fun l => s l (announced r)) i)]) =
      x - secondBid D N K r.length t := by rw [expect_profit_win x hi hm, hpi]
  have hpj : secondRule ι (active r) (fun l => s l (announced r)) j =
      secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j := by
    unfold secondRule
    congr 1
    funext l
    have hlj := Finset.ne_of_mem_erase l.2
    by_cases hli : l.1 = i
    · simp only [hsdef, hli, plansAt_self]
    · simp only [hsdef]
      rw [ plansAt_of_ne _ _ _ hli, plansAt_of_ne _ _ _ hli, Function.update_of_ne hlj]
  have hlose : expect (secondRule ι) s (profit i x) m (r ++ [(j,
      secondRule ι (active r) (fun l => s l (announced r)) j)]) =
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a w) (profit i x) m
          (r ++ [(j, secondRule ι (active r) (fun l =>
            plansAt (secondStrategy D N K) i a w l (announced r)) j)]) := by
    rw [hpj]
    refine expect_congr isLocalRule_second m _ fun l hl => ?_
    rw [active_append] at hl
    by_cases hli : l = i
    · rw [hsdef, hli, plansAt_self, plansAt_self]
    · rw [hsdef, plansAt_of_ne _ _ _ hli, plansAt_of_ne _ _ _ hli,
        Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [← hlose]
  rcases lt_trichotomy (a (announced r)) (secondBid D N K r.length t) with h | h | h
  · have hW : winWeight (a (announced r)) (secondBid D N K r.length t) = 0 := by
      simp [winWeight, h.not_gt, h.ne]
    rw [hW, expect_succ_of_lt hjr fun l hl hlj => ?_]
    · ring
    · by_cases hli : l = i
      · rw [hli, hsi, hsj]; exact h
      · exact hsl l hl hli hlj
  · have hW : winWeight (a (announced r)) (secondBid D N K r.length t) = 1 / 2 := by
      simp [winWeight, h]
    have htop : topBidders (active r) (fun l => s l (announced r)) = {i, j} := by
      ext l
      rw [mem_topBidders, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hlm⟩
        by_contra hne
        rw [not_or] at hne
        exact absurd (hlm j hjr) (not_le.2 (hsl l hl hne.1 hne.2))
      · have hall : ∀ l ∈ active r, s l (announced r) ≤ secondBid D N K r.length t := by
          intro l hl
          by_cases hli : l = i
          · rw [hli, hsi, h]
          · rw [← hsj]; exact hle l (Finset.mem_erase.2 ⟨hli, hl⟩)
        rintro (rfl | rfl)
        · exact ⟨hi, fun l hl => by rw [hsi, h]; exact hall l hl⟩
        · exact ⟨hjr, fun l hl => by rw [hsj]; exact hall l hl⟩
    rw [hW, expect_succ, htop, Finset.sum_pair hji.symm, Finset.card_pair hji.symm, hwin]
    push_cast
    ring
  · have hW : winWeight (a (announced r)) (secondBid D N K r.length t) = 1 := by
      simp [winWeight, h]
    rw [hW, expect_succ_of_lt hi fun l hl hli => ?_, hwin]
    · ring
    · rw [hsi]
      refine lt_of_le_of_lt (hle l (Finset.mem_erase.2 ⟨hli, hl⟩)) ?_
      rw [hsj]; exact h

/-- The price when `j` wins and `j'` has the highest value `t'` among the other rivals: the larger
of the bids of `i` and `j'`. -/
theorem second_price_next (hK : K < N) (hi : i ∈ active r) (hj : j ∈ (active r).erase i)
    {j' : ι} (hj' : j' ∈ ((active r).erase i).erase j) {t' : ℝ}
    (hw : w ∈ Below ((((active r).erase i).erase j).erase j') (Set.Iio t')) :
    secondRule ι (active r) (fun l => plansAt (secondStrategy D N K) i a
      (Function.update w j' t') l (announced r)) j =
      max (a (announced r)) (secondBid D N K r.length t') := by
  have hβ := (isBidFunction_secondBid D hK r.length).mono
  obtain ⟨hj'j, hj'A⟩ := Finset.mem_erase.1 hj'
  obtain ⟨hj'i, hj'r⟩ := Finset.mem_erase.1 hj'A
  have hji := Finset.ne_of_mem_erase hj
  have hbj' : plansAt (secondStrategy D N K) i a (Function.update w j' t') j' (announced r) =
      secondBid D N K r.length t' := by rw [second_rival_bid _ hj'i, Function.update_self]
  have hall : ∀ l ∈ (active r).erase j, l ≠ i →
      plansAt (secondStrategy D N K) i a (Function.update w j' t') l (announced r) ≤
        secondBid D N K r.length t' := by
    intro l hl hli
    rw [second_rival_bid _ hli]
    refine hβ ?_
    have hl' := Finset.mem_erase.1 hl
    have := update_le_of_mem_below hw l
      (Finset.mem_erase.2 ⟨hl'.1, Finset.mem_erase.2 ⟨hli, hl'.2⟩⟩)
    rwa [Function.update_self] at this
  rcases le_total (a (announced r)) (secondBid D N K r.length t') with h | h
  · rw [max_eq_right h, ← hbj']
    refine secondRule_eq (Finset.mem_erase.2 ⟨hj'j, hj'r⟩) fun l hl => ?_
    rw [hbj']
    by_cases hli : l = i
    · rw [hli, plansAt_self]; exact h
    · exact hall l hl hli
  · rw [max_eq_left h]
    have hbi : plansAt (secondStrategy D N K) i a (Function.update w j' t') i (announced r) =
      a (announced r) := by rw [plansAt_self]
    rw [← hbi]
    refine secondRule_eq (Finset.mem_erase.2 ⟨hji.symm, hi⟩) fun l hl => ?_
    rw [hbi]
    by_cases hli : l = i
    · rw [hli, plansAt_self]
    · exact (hall l hl hli).trans h

/-- The event that `m + 1` objects remain and bidder `i` loses the present auction: the expected
profit from the remaining auctions, by the highest value `t'` among the rivals who stay. -/
theorem second_lose_integral (hK : K < N) (hi : i ∈ active r) (hj : j ∈ (active r).erase i)
    (hne : (((active r).erase i).erase j).Nonempty) (x t : ℝ)
    (hL : IntegrableOn (fun w => expect (secondRule ι) (plansAt (secondStrategy D N K) i a w)
      (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j)]))
      (Below (((active r).erase i).erase j) (Set.Iio t)) (Measure.pi fun _ => D.law)) :
    (∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a w) (profit i x) m
        (r ++ [(j, secondRule ι (active r) (fun l =>
          plansAt (secondStrategy D N K) i a w l (announced r)) j)])
      ∂(Measure.pi fun _ => D.law) =
    ∑ j' ∈ ((active r).erase i).erase j, ∫ t' in Set.Iio t,
      ∫ w in Below ((((active r).erase i).erase j).erase j') (Set.Iio t'),
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
          (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))])
        ∂(Measure.pi fun _ => D.law) ∂D.law) ∧
    ∀ j' ∈ ((active r).erase i).erase j,
      IntegrableOn (fun t' => ∫ w in Below ((((active r).erase i).erase j).erase j') (Set.Iio t'),
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
          (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))])
        ∂(Measure.pi fun _ => D.law)) (Set.Iio t) D.law ∧
      ∀ᵐ t' ∂(D.law.restrict (Set.Iio t)), IntegrableOn (fun w =>
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
          (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]))
        (Below ((((active r).erase i).erase j).erase j') (Set.Iio t'))
        (Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hcongr : ∀ j' ∈ ((active r).erase i).erase j, ∀ t' : ℝ,
      ∀ w ∈ Below ((((active r).erase i).erase j).erase j') (Set.Iio t'),
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
        (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
          plansAt (secondStrategy D N K) i a (Function.update w j' t') l (announced r)) j)]) =
      expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j' t'))
        (profit i x) m (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]) :=
    fun j' hj' t' w hw => by rw [second_price_next hK hi hj hj' hw]
  refine ⟨?_, fun j' hj' => ⟨?_, ?_⟩⟩
  · rw [setIntegral_below hne (isLowerSet_Iio t) hL]
    exact Finset.sum_congr rfl fun j' hj' => integral_congr_ae (Filter.Eventually.of_forall
      fun t' => setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) (hcongr j' hj' t'))
  · exact (integrable_below (isLowerSet_Iio t) hj' hL).congr (Filter.Eventually.of_forall
      fun t' => setIntegral_congr_fun (measurableSet_below _ measurableSet_Iio) (hcongr j' hj' t'))
  · filter_upwards [ae_integrable_below (isLowerSet_Iio t) hj' hL] with t' ht'
    exact ht'.congr_fun (hcongr j' hj' t') (measurableSet_below _ measurableSet_Iio)

/-! ### No plan is better -/

/-- **No plan is better** (Krishna, pp. 221-224). After any record `r`, if the others follow
`secondStrategy`, the active rival `j` has the highest value `t` and the values of the other active
rivals are independent draws below `t`, the expected profit of any plan `a` is at most the
expectation of `max(x - Y_m, 0)`. -/
theorem second_le_top (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    (i : ι) (x : ℝ) (a : List ℝ → ℝ) (m : ℕ) : ∀ (r : List (ι × ℝ)) (j : ι) (t : ℝ),
      i ∈ active r → (active r).card + r.length = Fintype.card ι → r.length + m = K →
      j ∈ (active r).erase i → t ∈ closedSupport D.ω →
      IntegrableOn (fun w => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K)
        i a (Function.update w j t)) (profit i x) m r)
        (Below (((active r).erase i).erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) →
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t), expect (secondRule ι)
        (plansAt (secondStrategy D (Fintype.card ι) K) i a (Function.update w j t)) (profit i x) m r
        ∂(Measure.pi fun _ => D.law) ≤
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
        max (x - kth ((active r).erase i) m (Function.update w j t)) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  induction m with
  | zero =>
    intro r j t hi _ _ _ _ _
    simp only [expect_zero, profit_of_mem_active hi, integral_zero]
    exact integral_nonneg fun v => le_max_right _ _
  | succ m ih =>
    intro r j t hi hcard hKm hj htω hint
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    have hjr := Finset.mem_erase.1 hj
    have hbid : secondBid D N K r.length t = restMean D (A.card - 1) m t := by
      rw [secondBid, hAc]; congr 1 <;> omega
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    set θ := winWeight (a (announced r)) (secondBid D N K r.length t) with hθ
    obtain ⟨hθ0, hθ1⟩ := winWeight_mem (a (announced r)) (secondBid D N K r.length t)
    rw [← hθ] at hθ0 hθ1
    set L : (ι → ℝ) → ℝ := fun w => expect (secondRule ι) (plansAt (secondStrategy D N K) i a w)
      (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j)]) with hLdef
    have hstep : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j t))
          (profit i x) (m + 1) r =
          θ * (x - secondBid D N K r.length t) + (1 - θ) * L w := by
      filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
      exact second_step hK hi hma hj htω hw
        fun l => openSupport_subset_closedSupport _ (hwω l)
    have hint2 := hint.congr_fun_ae ((ae_restrict_iff' hmB).2 hstep)
    rw [setIntegral_congr_ae hmB hstep]
    set R := ∫ w in Below (A.erase j) (Set.Iio t),
        max (x - kth A (m + 1) (Function.update w j t)) 0 ∂(Measure.pi fun _ => D.law) with hR
    have hwin : ∫ _ in Below (A.erase j) (Set.Iio t), (x - secondBid D N K r.length t)
        ∂(Measure.pi fun _ : ι => D.law) ≤ R := by
      rw [setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul, hbid]
      exact setIntegral_sub_kth_update_le hD hmA hj t x
    rcases hθ1.eq_or_lt with h1 | h1
    · simp only [h1, one_mul, sub_self, zero_mul, add_zero]
      exact hwin
    have hci : IntegrableOn (fun _ : ι → ℝ => θ * (x - secondBid D N K r.length t))
        (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) :=
      (integrable_const _).integrableOn
    have hLi : IntegrableOn L (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
      have h2 := (hint2.sub hci).const_mul (1 - θ)⁻¹
      refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
      have : 1 - θ ≠ 0 := by linarith
      simp only [Pi.sub_apply]
      field_simp
      ring
    have hlose : ∫ w in Below (A.erase j) (Set.Iio t), L w ∂(Measure.pi fun _ => D.law) ≤ R := by
      have hact : ∀ p : ℝ, (active (r ++ [(j, p)])).erase i = A.erase j := fun p => by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : ∀ p : ℝ, i ∈ active (r ++ [(j, p)]) := fun p => by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [hLdef, expect_zero, profit_of_mem_active (hir _), integral_zero]
        exact integral_nonneg fun w => le_max_right _ _
      have hne : (A.erase j).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hj]; omega)
      have hgi := (integrable_gain hD (A.erase j) m x).integrableOn
        (s := Below (A.erase j) (Set.Iio t))
      obtain ⟨h2, h3⟩ := second_lose_integral hK hi hj hne x t hLi
      rw [hLdef, h2, hR, setIntegral_gain_update_succ hpos hmA hj t x,
        setIntegral_below hne (isLowerSet_Iio t) hgi]
      refine Finset.sum_le_sum fun j' hj' => ?_
      obtain ⟨h4, h5⟩ := h3 j' hj'
      refine setIntegral_mono_ae_restrict h4 (integrable_below (isLowerSet_Iio t) hj' hgi) ?_
      filter_upwards [h5, ae_restrict_of_ae D.ae_mem_openSupport] with t' ht' ht'ω
      have hih := ih (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]) j' t'
        (hir _) (by
          rw [card_active_append hjr.2]
          simp only [List.length_append, List.length_singleton]
          omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hact]; exact hj') (openSupport_subset_closedSupport _ ht'ω)
        (by rw [hact]; exact ht')
      rw [hact] at hih
      exact hih
    rw [integral_add hci (hLi.const_mul _), integral_const_mul, integral_const_mul]
    calc _ ≤ θ * R + (1 - θ) * R :=
          add_le_add (mul_le_mul_of_nonneg_left hwin hθ0)
            (mul_le_mul_of_nonneg_left hlose (by linarith))
      _ = R := by ring

/-! ### The strategy attains the bound -/

omit [Fintype ι] in
/-- The second price is a bid of an active bidder, or `0` if there is no other active bidder. -/
theorem secondRule_mem {A : Finset ι} {b : ι → ℝ} {l : ι} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, b u ∈ Set.Icc 0 M) : secondRule ι A b l ∈ Set.Icc 0 M := by
  unfold secondRule
  rcases Nat.eq_zero_or_pos (Fintype.card {u // u ∈ A.erase l}) with h0 | h0
  · have : IsEmpty {u // u ∈ A.erase l} := Fintype.card_eq_zero_iff.1 h0
    have h1 : (orderStat 1 fun u : {u // u ∈ A.erase l} => b u) = 0 := by
      unfold orderStat
      simp
    rw [h1]
    exact ⟨le_rfl, hM⟩
  · obtain ⟨u, hu⟩ := exists_orderStat_eq le_rfl h0 fun u : {u // u ∈ A.erase l} => b u
    rw [hu]
    exact h u

/-- If all bids are in `[0, M]`, the profit is at most `|x| + M` in absolute value. -/
theorem second_abs_profit_le {s : ι → List ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ l h', s l h' ∈ Set.Icc 0 M) (x : ℝ) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) : |expect (secondRule ι) s (profit i x) m r| ≤ |x| + M := by
  rw [abs_le, ← Set.mem_Icc]
  refine expect_mem (convex_Icc _ _) (fun r => profit i x r ∈ Set.Icc (-(|x| + M)) (|x| + M))
    (fun r hr w hw => ?_) (fun r hr => hr) m r hm (by
      rw [profit_of_mem_active hi]
      exact ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩)
  rw [profit_append]
  by_cases hwi : w = i
  · subst hwi
    have hp := secondRule_mem (A := active r) (l := w) hM fun u => h u (announced r)
    rw [profit_of_mem_active hw]
    simp only [↓reduceIte, zero_add]
    exact ⟨by linarith [neg_abs_le x, hp.2], by linarith [le_abs_self x, hp.1]⟩
  · simpa [hwi] using hr

/-- Integrability of the equilibrium profit, if the others' values are given by `u`. -/
theorem second_integrable_comp {K : ℕ} (hK : K < Fintype.card ι) {i : ι} {x : ℝ}
    (hx : x ∈ closedSupport D.ω) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) {u : (ι → ℝ) → ι → ℝ} (hu : Measurable u) {g : (ι → ℝ) → ℝ}
    (hg : Integrable g (Measure.pi fun _ : ι => D.law))
    (hug : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), 0 ≤ g w ∧
      ∀ l, u w l ∈ closedSupport D.ω ∧ u w l ≤ g w) :
    Integrable (fun w => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K) i
      (secondStrategy D (Fintype.card ι) K x) (u w)) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hσ := isMeasurable_secondStrategy D hK
  have hsum : Integrable (fun w : ι → ℝ => |x| + (x + g w)) (Measure.pi fun _ : ι => D.law) :=
    (integrable_const _).add ((integrable_const _).add hg)
  refine hsum.mono' ((measurable_expect_profit isMeasurableRule_second hσ i x (hσ.plan x) m
    r).comp hu).aestronglyMeasurable ?_
  filter_upwards [hug] with w hw
  have hbd : ∀ (z : ℝ) (h' : List ℝ), z ∈ closedSupport D.ω →
      secondStrategy D (Fintype.card ι) K z h' ∈ Set.Icc 0 z := fun z h' hz =>
    ⟨restMean_nonneg D (by omega) hz.1, restMean_le D _ _ (by omega) hz.1⟩
  refine second_abs_profit_le (add_nonneg hx.1 hw.1) (fun l h' => ?_) x hi hm
  by_cases hl : l = i
  · rw [hl, plansAt_self]
    have := hbd x h' hx
    exact ⟨this.1, by linarith [this.2, hw.1]⟩
  · rw [plansAt_of_ne _ _ _ hl]
    have h1 := hbd (u w l) h' (hw.2 l).1
    exact ⟨h1.1, by linarith [h1.2, (hw.2 l).2, hx.1]⟩

omit [DecidableEq ι] in
theorem integrable_sum_abs (hD : Integrable (fun x => x) D.law) :
    Integrable (fun v : ι → ℝ => ∑ l, |v l|) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine integrable_finsetSum _ fun l _ => ?_
  exact ((measurePreserving_eval (fun _ : ι => D.law) l).integrable_comp
    hD.aestronglyMeasurable).2 hD |>.abs

omit [DecidableEq ι] in
theorem le_sum_abs (v : ι → ℝ) (l : ι) : v l ≤ ∑ l, |v l| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |v l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ l))

theorem second_integrable (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {i : ι} {x : ℝ} (hx : x ∈ closedSupport D.ω) {m : ℕ} {r : List (ι × ℝ)} (hi : i ∈ active r)
    (hm : m ≤ (active r).card) :
    Integrable (fun v => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K) i
      (secondStrategy D (Fintype.card ι) K x) v) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  refine second_integrable_comp hK hx hi hm measurable_id (integrable_sum_abs hD) ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv
  exact ⟨Finset.sum_nonneg fun l _ => abs_nonneg _,
    fun l => ⟨openSupport_subset_closedSupport _ (hv l), le_sum_abs v l⟩⟩

theorem second_integrable_update (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {i : ι} {x : ℝ} (hx : x ∈ closedSupport D.ω) {m : ℕ}
    {r : List (ι × ℝ)} (hi : i ∈ active r) (hm : m ≤ (active r).card) (j : ι) {t : ℝ}
    (ht : t ∈ closedSupport D.ω) :
    Integrable (fun w => expect (secondRule ι) (plansAt (secondStrategy D (Fintype.card ι) K) i
      (secondStrategy D (Fintype.card ι) K x) (Function.update w j t)) (profit i x) m r)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine second_integrable_comp hK hx hi hm (u := fun w => Function.update w j t)
    measurable_update_left ((integrable_const t).add (integrable_sum_abs hD)) ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv
  have hS : 0 ≤ ∑ l, |v l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨add_nonneg ht.1 hS, fun l => ?_⟩
  simp only [Pi.add_apply]
  by_cases hl : l = j
  · rw [hl, Function.update_self]
    exact ⟨ht, by linarith⟩
  · rw [Function.update_of_ne hl]
    exact ⟨openSupport_subset_closedSupport _ (hv l), by linarith [le_sum_abs v l, ht.1]⟩

/-- **The strategy attains the bound of `second_le_top`** (Krishna, pp. 221-224). After any record
`r` with `m ≥ 1` objects left, if the others follow `secondStrategy`, the active rival `j` has the
highest value `t` and the values of the other active rivals are independent draws below `t`, a
bidder with value `x ∈ [0, ω]` who follows `secondStrategy` has the expected profit
`E[max(x - Y_m, 0)]`. -/
theorem second_eq_top (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) (m : ℕ) : ∀ (r : List (ι × ℝ)) (j : ι) (t : ℝ),
      1 ≤ m → i ∈ active r → (active r).card + r.length = Fintype.card ι → r.length + m = K →
      j ∈ (active r).erase i → t ∈ closedSupport D.ω →
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t), expect (secondRule ι)
        (plansAt (secondStrategy D (Fintype.card ι) K) i (secondStrategy D (Fintype.card ι) K x)
          (Function.update w j t)) (profit i x) m r ∂(Measure.pi fun _ => D.law) =
      ∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
        max (x - kth ((active r).erase i) m (Function.update w j t)) 0
        ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι
  induction m with
  | zero => intro r j t h1; omega
  | succ m ih =>
    intro r j t _ hi hcard hKm hj htω
    set A := (active r).erase i with hAdef
    have hAc : A.card = N - 1 - r.length := by
      rw [hAdef, Finset.card_erase_of_mem hi]; omega
    have hmA : m + 1 ≤ A.card := by omega
    have hma : m + 1 ≤ (active r).card := by omega
    have hjr := Finset.mem_erase.1 hj
    have hbid : secondBid D N K r.length t = restMean D (A.card - 1) m t := by
      rw [secondBid, hAc]; congr 1 <;> omega
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hint := (second_integrable_update hD hK hx hi hma j htω).integrableOn
      (s := Below (A.erase j) (Set.Iio t))
    set a := secondStrategy D N K x with ha
    have hb : a (announced r) = secondBid D N K r.length x := by
      rw [ha, secondStrategy, length_announced]
    have hstrict := (isBidFunction_secondBid D hK r.length).strict
    set θ := winWeight (a (announced r)) (secondBid D N K r.length t) with hθ
    have hθ1 : t < x → θ = 1 := fun h => by
      rw [hθ, hb, winWeight]
      simp [hstrict htω hx h]
    have hθ0 : x < t → θ = 0 := fun h => by
      have := hstrict hx htω h
      rw [hθ, hb, winWeight]
      simp [this.not_gt, this.ne]
    set L : (ι → ℝ) → ℝ := fun w => expect (secondRule ι) (plansAt (secondStrategy D N K) i a w)
      (profit i x) m (r ++ [(j, secondRule ι (active r) (fun l =>
        plansAt (secondStrategy D N K) i a w l (announced r)) j)]) with hLdef
    have hstep : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below (A.erase j) (Set.Iio t) →
        expect (secondRule ι) (plansAt (secondStrategy D N K) i a (Function.update w j t))
          (profit i x) (m + 1) r =
          θ * (x - secondBid D N K r.length t) + (1 - θ) * L w := by
      filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
      exact second_step hK hi hma hj htω hw
        fun l => openSupport_subset_closedSupport _ (hwω l)
    have hint2 := hint.congr_fun_ae ((ae_restrict_iff' hmB).2 hstep)
    rw [setIntegral_congr_ae hmB hstep]
    set R := ∫ w in Below (A.erase j) (Set.Iio t),
        max (x - kth A (m + 1) (Function.update w j t)) 0 ∂(Measure.pi fun _ => D.law) with hR
    have hwin : t ≤ x → ∫ _ in Below (A.erase j) (Set.Iio t), (x - secondBid D N K r.length t)
        ∂(Measure.pi fun _ : ι => D.law) = R := fun htx => by
      rw [setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul, hbid]
      exact (setIntegral_gain_update_of_le hD hmA hj htx).symm
    rcases lt_or_ge t x with h1 | hxt
    · simp only [hθ1 h1, one_mul, sub_self, zero_mul, add_zero]
      exact hwin h1.le
    have hci : IntegrableOn (fun _ : ι → ℝ => θ * (x - secondBid D N K r.length t))
        (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) :=
      (integrable_const _).integrableOn
    have h1θ : 1 - θ ≠ 0 := by
      rcases hxt.eq_or_lt with h | h
      · have : θ = 1 / 2 := by rw [hθ, hb, winWeight, h]; simp
        rw [this]; norm_num
      · rw [hθ0 h]; norm_num
    have hLi : IntegrableOn L (Below (A.erase j) (Set.Iio t)) (Measure.pi fun _ => D.law) := by
      have h2 := (hint2.sub hci).const_mul (1 - θ)⁻¹
      refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.sub_apply]
      field_simp
      ring
    have hlose : ∫ w in Below (A.erase j) (Set.Iio t), L w ∂(Measure.pi fun _ => D.law) = R := by
      have hact : ∀ p : ℝ, (active (r ++ [(j, p)])).erase i = A.erase j := fun p => by
        rw [active_append, hAdef, Finset.erase_right_comm]
      have hir : ∀ p : ℝ, i ∈ active (r ++ [(j, p)]) := fun p => by
        rw [active_append]; exact Finset.mem_erase.2 ⟨hjr.1.symm, hi⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [hLdef, expect_zero, profit_of_mem_active (hir _), integral_zero]
        refine (setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_).symm
        rw [kth_one_update hj hw]
        exact max_eq_right (sub_nonpos.2 hxt)
      have hne : (A.erase j).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hj]; omega)
      have hgi := (integrable_gain hD (A.erase j) m x).integrableOn
        (s := Below (A.erase j) (Set.Iio t))
      obtain ⟨h2, -⟩ := second_lose_integral hK hi hj hne x t hLi
      rw [hLdef, h2, hR, setIntegral_gain_update_succ hpos hmA hj t x,
        setIntegral_below hne (isLowerSet_Iio t) hgi]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae D.ae_mem_openSupport] with t' ht'ω
      have hih := ih (r ++ [(j, max (a (announced r)) (secondBid D N K r.length t'))]) j' t'
        hpos (hir _) (by
          rw [card_active_append hjr.2]
          simp only [List.length_append, List.length_singleton]
          omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hact]; exact hj') (openSupport_subset_closedSupport _ ht'ω)
      rw [hact] at hih
      exact hih
    rw [integral_add hci (hLi.const_mul _), integral_const_mul, integral_const_mul, hlose]
    rcases hxt.eq_or_lt with h | h
    · rw [hwin h.symm.le]; ring
    · rw [hθ0 h]; ring

/-! ### Equilibrium -/

/-- The equilibrium profit is `E[max(x - Y_K, 0)]`, as in the first-price format. -/
theorem second_interimPayoff (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) (i : ι) {x : ℝ} (hx : x ∈ closedSupport D.ω) :
    interimPayoff (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) i x
      (secondStrategy D (Fintype.card ι) K x) =
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hc : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
  have hint := second_integrable hD hK hx (m := K) (r := []) (i := i) (by simp)
    (by rw [active_nil, Finset.card_univ]; omega)
  have hgi := integrable_gain hD (Finset.univ.erase i) K x
  have e1 := setIntegral_below hne isLowerSet_univ (hint.integrableOn (s := Below _ Set.univ))
  have e2 := setIntegral_below hne isLowerSet_univ (hgi.integrableOn (s := Below _ Set.univ))
  simp only [below_univ, Measure.restrict_univ] at e1 e2
  rw [interimPayoff, continuationPayoff, e1, e2]
  refine Finset.sum_congr rfl fun j hj => integral_congr_ae ?_
  filter_upwards [D.ae_mem_openSupport] with t ht
  have h := second_eq_top hD hK i hx K [] j t h1 (by simp) (by simp) (by simp) (by simpa using hj)
    (openSupport_subset_closedSupport _ ht)
  simpa using h

theorem second_interimPayoff_le (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) (i : ι) (x : ℝ) (a : List ℝ → ℝ) :
    interimPayoff (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) i x a ≤
      ∫ v, max (x - kth (Finset.univ.erase i) K v) 0 ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  rcases Nat.eq_zero_or_pos K with h0 | h1
  · subst h0
    simp only [interimPayoff, continuationPayoff, expect_zero, profit, List.map_nil, List.sum_nil,
      integral_zero]
    exact integral_nonneg fun v => le_max_right _ _
  by_cases hint : Integrable (fun v => expect (secondRule ι)
      (plansAt (secondStrategy D (Fintype.card ι) K) i a v) (profit i x) K [])
      (Measure.pi fun _ : ι => D.law)
  · have hc : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
    have hgi := integrable_gain hD (Finset.univ.erase i) K x
    have i1 := hint.integrableOn (s := Below (Finset.univ.erase i) Set.univ)
    have i2 := hgi.integrableOn (s := Below (Finset.univ.erase i) Set.univ)
    have e1 := setIntegral_below hne isLowerSet_univ i1
    have e2 := setIntegral_below hne isLowerSet_univ i2
    simp only [below_univ, Measure.restrict_univ] at e1 e2
    rw [interimPayoff, continuationPayoff, e1, e2]
    refine Finset.sum_le_sum fun j hj => ?_
    have j1 := integrable_below isLowerSet_univ hj i1
    have j2 := integrable_below isLowerSet_univ hj i2
    have j3 := ae_integrable_below isLowerSet_univ hj i1
    simp only [IntegrableOn, Measure.restrict_univ] at j1 j2 j3
    refine integral_mono_ae j1 j2 ?_
    filter_upwards [D.ae_mem_openSupport, j3] with t ht ht3
    have h := second_le_top hD hK i x a K [] j t (by simp) (by simp) (by simp)
      (by simpa using hj) (openSupport_subset_closedSupport _ ht)
      (by simpa [IntegrableOn] using ht3)
    simpa using h
  · rw [interimPayoff, continuationPayoff, integral_undef hint]
    exact integral_nonneg fun v => le_max_right _ _

/-- **Proposition 15.3** (Krishna, p. 223), equilibrium. `K` objects are sold in a sequence of
second-price auctions to `N > K` bidders with single-unit demand, whose values are independent draws
from `D` with a finite mean. Then `secondStrategy` is a symmetric equilibrium: no plan, however it
depends on the announced prices, gives a bidder more. -/
theorem secondStrategy_isSymmetricEq (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) := fun i x hx a => by
  rw [second_interimPayoff hD h1 hK i hx]
  exact second_interimPayoff_le hD hK i x a

/-- The belief of bidder `i`, after the record `r`, that the active rival `j` has the highest value
`t` and that the values of the other active rivals are independent draws below `t`. -/
noncomputable def topBelief (D : ValueDist) (r : List (ι × ℝ)) (i j : ι) (t : ℝ) :
    Measure (ι → ℝ) :=
  (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
    (Below (((active r).erase i).erase j) (Set.Iio t))).map fun w => Function.update w j t

/-- **Sequential rationality** in the second-price format. After *every* record `r` of fewer than
`K` auctions, whatever prices have been announced and whatever bidder `i` himself has bid before,
`secondStrategy` is optimal for `i` against every plan for the remaining auctions, given that the
others follow it, for every rival `j` and every value `t` of `j`, if `j` has the highest value among
the active rivals and the values of the others are independent draws below `t`. Since the strategy
does not depend on `j` and `t`, it is optimal for every belief about them. -/
theorem secondStrategy_sequentially_optimal (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {r : List (ι × ℝ)} (hr : (r.map Prod.fst).Nodup) (hrK : r.length < K)
    {i j : ι} (hi : i ∈ active r) (hj : j ∈ (active r).erase i) {x t : ℝ}
    (hx : x ∈ closedSupport D.ω) (ht : t ∈ closedSupport D.ω) (a : List ℝ → ℝ) :
    continuationPayoff (secondRule ι) (secondStrategy D (Fintype.card ι) K) (topBelief D r i j t)
      (K - r.length) r i x a ≤
    continuationPayoff (secondRule ι) (secondStrategy D (Fintype.card ι) K) (topBelief D r i j t)
      (K - r.length) r i x (secondStrategy D (Fintype.card ι) K x) := by
  have := D.isProbabilityMeasure_law
  have hcard := card_active hr
  have hσ := isMeasurable_secondStrategy D hK
  have hu : Measurable fun w : ι → ℝ => Function.update w j t := measurable_update_left
  have key : ∀ g : (ι → ℝ) → ℝ, ∫ w, g w ∂(ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
      (Below (((active r).erase i).erase j) (Set.Iio t))) =
      ((Measure.pi fun _ : ι => D.law) (Below (((active r).erase i).erase j)
        (Set.Iio t)))⁻¹.toReal * ∫ w in Below (((active r).erase i).erase j) (Set.Iio t), g w
          ∂(Measure.pi fun _ : ι => D.law) := fun g => by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have hnn : 0 ≤ ((Measure.pi fun _ : ι => D.law) (Below (((active r).erase i).erase j)
        (Set.Iio t)))⁻¹.toReal := ENNReal.toReal_nonneg
  have heq := second_eq_top hD hK i hx (K - r.length) r j t (by omega) hi hcard (by omega) hj ht
  have hR : 0 ≤ ∫ w in Below (((active r).erase i).erase j) (Set.Iio t),
      max (x - kth ((active r).erase i) (K - r.length) (Function.update w j t)) 0
      ∂(Measure.pi fun _ => D.law) := integral_nonneg fun v => le_max_right _ _
  unfold continuationPayoff topBelief
  rw [integral_map hu.aemeasurable (measurable_expect_profit isMeasurableRule_second hσ i x
    (hσ.plan x) _ r).aestronglyMeasurable, key, heq]
  by_cases hint : Integrable (fun y => expect (secondRule ι)
      (plansAt (secondStrategy D (Fintype.card ι) K) i a y) (profit i x) (K - r.length) r)
      ((ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
        (Below (((active r).erase i).erase j) (Set.Iio t))).map fun w => Function.update w j t)
  · rw [integral_map hu.aemeasurable hint.aestronglyMeasurable, key]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    by_cases h2 : IntegrableOn (fun w => expect (secondRule ι)
        (plansAt (secondStrategy D (Fintype.card ι) K) i a (Function.update w j t)) (profit i x)
        (K - r.length) r) (Below (((active r).erase i).erase j) (Set.Iio t))
        (Measure.pi fun _ => D.law)
    · exact second_le_top hD hK i x a (K - r.length) r j t hi hcard (by omega) hj ht h2
    · rw [integral_undef h2]; exact hR
  · rw [integral_undef hint]
    exact mul_nonneg hnn hR

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# What happens in equilibrium

Krishna, *Auction Theory*, pp. 213, 220-221, 224. If the bids increase with the value, the objects
are sold in the order of decreasing values, and the `K` objects go to the `K` bidders with the
highest values.

* `IsRanking v w`: `w 0, w 1, …` lists the bidders in the order of decreasing values.
* `saleRecord w p k`: the record of `k` sales in which `w l` wins the `l + 1`-st auction at the
  price `p l`.
* `sold_in_order`: for every price rule and every symmetric strategy that is increasing in the value
  after each history, the record is `saleRecord w p K`; in particular the allocation is efficient.
* `first_path`, `second_path`: in the equilibria of Propositions 15.2 and 15.3 the price in auction
  `k` is `β^I_k(X_(k))` and `β^II_k(X_(k+1))`, where `X_(k)` is the `k`-th highest of all `N`
  values.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : PriceRule ι} {s : ι → List ℝ → ℝ}
  {Φ : List (ι × ℝ) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- The record of the first `k` sales, if `w l` wins the `l + 1`-st auction at the price `p l`. -/
def saleRecord (w : ℕ → ι) (p : ℕ → ℝ) (k : ℕ) : List (ι × ℝ) :=
  (List.range k).map fun l => (w l, p l)

omit [Fintype ι] [DecidableEq ι] in
theorem saleRecord_succ (w : ℕ → ι) (p : ℕ → ℝ) (k : ℕ) :
    saleRecord w p (k + 1) = saleRecord w p k ++ [(w k, p k)] := by
  simp [saleRecord, List.range_succ]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem saleRecord_zero (w : ℕ → ι) (p : ℕ → ℝ) : saleRecord w p 0 = [] := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem length_saleRecord (w : ℕ → ι) (p : ℕ → ℝ) (k : ℕ) :
    (saleRecord w p k).length = k := by simp [saleRecord]

omit [Fintype ι] [DecidableEq ι] in
theorem saleRecord_congr (w : ℕ → ι) {p p' : ℕ → ℝ} {k : ℕ} (h : ∀ l < k, p l = p' l) :
    saleRecord w p k = saleRecord w p' k := by
  refine List.map_congr_left fun l hl => ?_
  rw [h l (List.mem_range.1 hl)]

theorem mem_active_saleRecord {w : ℕ → ι} {p : ℕ → ℝ} {k : ℕ} {j : ι} :
    j ∈ active (saleRecord w p k) ↔ ∀ l < k, w l ≠ j := by
  simp [mem_active, saleRecord]

/-- If in every auction `w k` bids more than all other active bidders and the price is `p k`, the
final record is `saleRecord w p K`, whatever happens in ties. -/
theorem expect_saleRecord {w : ℕ → ι} {p : ℕ → ℝ} {K : ℕ}
    (h : ∀ k < K, w k ∈ active (saleRecord w p k) ∧
      (∀ j ∈ active (saleRecord w p k), j ≠ w k → s j (announced (saleRecord w p k)) <
        s (w k) (announced (saleRecord w p k))) ∧
      R (active (saleRecord w p k)) (fun j => s j (announced (saleRecord w p k))) (w k) = p k) :
    expect R s Φ K [] = Φ (saleRecord w p K) := by
  have key : ∀ m k, k + m = K → expect R s Φ m (saleRecord w p k) = Φ (saleRecord w p K) := by
    intro m
    induction m with
    | zero => rintro k rfl; rfl
    | succ m ih =>
      intro k hk
      obtain ⟨h1, h2, h3⟩ := h k (by omega)
      rw [expect_succ_of_lt h1 h2, h3, ← saleRecord_succ]
      exact ih (k + 1) (by omega)
  exact key K 0 (by omega)

omit [DecidableEq ι] in
/-- `w` lists the bidders in the order of decreasing values. -/
def IsRanking (v : ι → ℝ) (w : ℕ → ι) : Prop :=
  ∃ e : Fin (Fintype.card ι) ≃ ι, (Antitone fun l => v (e l)) ∧
    ∀ l : Fin (Fintype.card ι), w l = e l

omit [DecidableEq ι] in
theorem exists_isRanking [Nonempty ι] (v : ι → ℝ) : ∃ w, IsRanking v w := by
  obtain ⟨e, he⟩ := exists_antitone_equiv rfl v
  exact ⟨fun l => if h : l < Fintype.card ι then e ⟨l, h⟩ else Classical.arbitrary ι, e, he,
    fun l => by simp⟩

omit [DecidableEq ι] in
theorem IsRanking.value {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {l : ℕ}
    (hl : l < Fintype.card ι) : v (w l) = orderStat (l + 1) v := by
  obtain ⟨e, he, hw⟩ := h
  rw [orderStat_eq_of_antitone e he ⟨l, hl⟩, ← hw ⟨l, hl⟩]

omit [DecidableEq ι] in
theorem IsRanking.injOn {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {l l' : ℕ}
    (hl : l < Fintype.card ι) (hl' : l' < Fintype.card ι) (hw : w l = w l') : l = l' := by
  obtain ⟨e, -, hwe⟩ := h
  have h1 := hwe ⟨l, hl⟩
  have h2 := hwe ⟨l', hl'⟩
  simp only at h1 h2
  rw [h1, h2] at hw
  simpa using e.injective hw

omit [DecidableEq ι] in
/-- Every bidder has a rank. -/
theorem IsRanking.exists_rank {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) (j : ι) :
    ∃ l < Fintype.card ι, w l = j := by
  obtain ⟨e, -, hwe⟩ := h
  exact ⟨e.symm j, (e.symm j).2, by rw [hwe]; simp⟩

omit [DecidableEq ι] in
/-- Without ties, a bidder with a lower rank has a higher value. -/
theorem IsRanking.lt {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι} (h : IsRanking v w)
    {l l' : ℕ} (hll' : l < l') (hl' : l' < Fintype.card ι) : v (w l') < v (w l) := by
  have hne : v (w l') ≠ v (w l) := fun h' =>
    hll'.ne (h.injOn (hll'.trans hl') hl' (hv h').symm)
  obtain ⟨e, he, hw⟩ := h
  refine lt_of_le_of_ne ?_ hne
  have h1 := hw ⟨l, hll'.trans hl'⟩
  have h2 := hw ⟨l', hl'⟩
  simp only at h1 h2
  rw [h1, h2]
  exact he (Fin.mk_le_mk.2 hll'.le)

/-- The active bidders after `k` sales in the order of decreasing values: those of rank above
`k`. -/
theorem IsRanking.mem_active {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {p : ℕ → ℝ} {k : ℕ}
    {j : ι} (hj : j ∈ active (saleRecord w p k)) :
    ∃ l, k ≤ l ∧ l < Fintype.card ι ∧ w l = j := by
  obtain ⟨l, hl, hlj⟩ := h.exists_rank j
  exact ⟨l, not_lt.1 fun hlk => mem_active_saleRecord.1 hj l hlk hlj, hl, hlj⟩

theorem IsRanking.self_mem_active {v : ι → ℝ} {w : ℕ → ι} (h : IsRanking v w) {p : ℕ → ℝ} {k : ℕ}
    {l : ℕ} (hkl : k ≤ l) (hl : l < Fintype.card ι) : w l ∈ active (saleRecord w p k) :=
  mem_active_saleRecord.2 fun l' hl' hw => by
    have := h.injOn (by omega) hl hw
    omega

/-- **Selling in the order of decreasing values** (Krishna, pp. 213, 221). Suppose that all bidders
follow a strategy that is increasing in the value after every history, and that no two values are
equal. Then in every sequential auction format the first object goes to the bidder with the highest
value, the second to the bidder with the second-highest value, and so on. -/
theorem sold_in_order {S : Set ℝ} {σ : Strategy} (hσ : ∀ h, StrictMonoOn (fun x => σ x h) S)
    {v : ι → ℝ} (hv : Function.Injective v) (hvS : ∀ j, v j ∈ S) {w : ℕ → ι} (hw : IsRanking v w)
    {K : ℕ} (hK : K ≤ Fintype.card ι) :
    ∃ p : ℕ → ℝ, ∀ Φ : List (ι × ℝ) → ℝ,
      expect R (fun j => σ (v j)) Φ K [] = Φ (saleRecord w p K) := by
  have hex : ∃ p : ℕ → ℝ, ∀ k < K, R (active (saleRecord w p k))
      (fun j => σ (v j) (announced (saleRecord w p k))) (w k) = p k := by
    clear hK
    induction K with
    | zero => exact ⟨fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ K ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨Function.update p K (R (active (saleRecord w p K))
        (fun j => σ (v j) (announced (saleRecord w p K))) (w K)), fun k hk => ?_⟩
      have hc : saleRecord w (Function.update p K (R (active (saleRecord w p K))
          (fun j => σ (v j) (announced (saleRecord w p K))) (w K))) k = saleRecord w p k :=
        saleRecord_congr w fun l hl => Function.update_of_ne (by omega) _ _
      rw [hc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hp k h
      · rw [Function.update_self]
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, fun Φ => expect_saleRecord fun k hk => ⟨hw.self_mem_active le_rfl (by omega),
    fun j hj hne => ?_, hp k hk⟩⟩
  obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
  exact hσ _ (hvS _) (hvS _) (hw.lt hv (lt_of_le_of_ne hkl fun h => hne (by rw [h])) hl)

/-! ### The equilibrium of the first-price format -/

variable {D : ValueDist}

/-- **The equilibrium path of the first-price format** (Krishna, pp. 213, 220). At different values
in `[0, ω]`, the bidder with the `k + 1`-st highest value wins auction `k + 1` and pays his bid
`β^I_{k+1}`. -/
theorem first_path {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) {w : ℕ → ι} (hw : IsRanking v w)
    (Φ : List (ι × ℝ) → ℝ) :
    expect (firstRule ι) (fun j => firstStrategy D (Fintype.card ι) K (v j)) Φ K [] =
      Φ (saleRecord w (fun k => firstBid D (Fintype.card ι) K k (v (w k))) K) := by
  set N := Fintype.card ι
  set p : ℕ → ℝ := fun k => firstBid D N K k (v (w k)) with hp
  have hβ := fun k => (isBidFunction_firstBid D hK k).strict
  have hinv : ∀ k ≤ K, ∀ j ∈ active (saleRecord w p k),
      v j ∈ lowerBounds (revealed (firstBid D N K) D.ω (announced (saleRecord w p k))) := by
    intro k
    induction k with
    | zero => intro _ j _; simp
    | succ k ih =>
      intro hk j hj
      obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
      rw [saleRecord_succ, announced_append]
      have h1 := Iio_subset_lowerBounds_append hβ (hvω (w k))
        (ih (by omega) (w k) (hw.self_mem_active le_rfl (by omega)))
      have h2 : (announced (saleRecord w p k)).length = k := by simp
      rw [h2] at h1
      exact h1 (hw.lt hv (by omega) hl)
  have hbid : ∀ k < K, ∀ j ∈ active (saleRecord w p k),
      firstStrategy D N K (v j) (announced (saleRecord w p k)) = firstBid D N K k (v j) := by
    intro k hk j hj
    rw [firstStrategy, cappedStrategy_eq (hinv k hk.le j hj)]
    simp
  refine expect_saleRecord fun k hk => ?_
  have hmem := hw.self_mem_active (p := p) (le_refl k) (show k < N by omega)
  refine ⟨hmem, fun j hj hne => ?_, ?_⟩
  · simp only [hbid k hk j hj, hbid k hk _ hmem]
    obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
    exact hβ k (hvω _) (hvω _) (hw.lt hv (lt_of_le_of_ne hkl fun h => hne (by rw [h])) hl)
  · exact hbid k hk _ hmem

/-- **The equilibrium path of the second-price format** (Krishna, pp. 221-224). At different values
in `[0, ω]`, the bidder with the `k + 1`-st highest value wins auction `k + 1` and pays the bid
`β^II_{k+1}` of the bidder with the `k + 2`-nd highest value. -/
theorem second_path {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) {w : ℕ → ι} (hw : IsRanking v w)
    (Φ : List (ι × ℝ) → ℝ) :
    expect (secondRule ι) (fun j => secondStrategy D (Fintype.card ι) K (v j)) Φ K [] =
      Φ (saleRecord w (fun k => secondBid D (Fintype.card ι) K k (v (w (k + 1)))) K) := by
  set N := Fintype.card ι
  set p : ℕ → ℝ := fun k => secondBid D N K k (v (w (k + 1))) with hp
  have hβ := fun k => (isBidFunction_secondBid D hK k).strict
  have hbid : ∀ k, ∀ j, secondStrategy D N K (v j) (announced (saleRecord w p k)) =
      secondBid D N K k (v j) := fun k j => by simp [secondStrategy]
  refine expect_saleRecord fun k hk => ?_
  have hmem := hw.self_mem_active (p := p) (le_refl k) (show k < N by omega)
  have hmem' := hw.self_mem_active (p := p) (Nat.le_succ k) (show k + 1 < N by omega)
  refine ⟨hmem, fun j hj hne => ?_, ?_⟩
  · simp only [hbid k]
    obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
    exact hβ k (hvω _) (hvω _) (hw.lt hv (lt_of_le_of_ne hkl fun h => hne (by rw [h])) hl)
  · simp only [hbid k]
    refine secondRule_eq (l' := w (k + 1)) (b := fun j => secondBid D N K k (v j))
      (Finset.mem_erase.2 ⟨fun h => ?_, hmem'⟩) fun j hj => ?_
    · have := hw.injOn (show k + 1 < N by omega) (show k < N by omega) h
      omega
    · obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
      obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
      have hkl' : k + 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_ne hkl fun h => hne (by rw [h]))
      rcases hkl'.eq_or_lt with h | h
      · rw [h]
      · exact (hβ k (hvω _) (hvω _) (hw.lt hv h hl)).le

/-! ### Prices and efficiency -/

omit [Fintype ι] [DecidableEq ι] in
/-- The price in auction `k + 1` according to the record, `0` if there was no such auction. -/
def priceAt (k : ℕ) (r : List (ι × ℝ)) : ℝ := (r[k]?.map Prod.snd).getD 0

omit [Fintype ι] [DecidableEq ι] in
theorem priceAt_saleRecord (w : ℕ → ι) (p : ℕ → ℝ) {k K : ℕ} (hk : k < K) :
    priceAt k (saleRecord w p K) = p k := by
  simp [priceAt, saleRecord, hk]

/-- The price in auction `k + 1` at the values `v`, if all bidders follow `σ`. -/
noncomputable def pricePath (R : PriceRule ι) (σ : Strategy) (K k : ℕ) (v : ι → ℝ) : ℝ :=
  expect R (fun j => σ (v j)) (priceAt k) K []

/-- **p. 220** (Krishna): the price in auction `k + 1` of the first-price format is
`β^I_{k+1}(X_(k+1))`, almost surely. -/
theorem first_pricePath {K : ℕ} (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v =
        firstBid D (Fintype.card ι) K k (orderStat (k + 1) v) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_injective D.law, ae_mem_support (ι := ι) D] with v hv hvω
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [pricePath, first_path hK hv (fun j => openSupport_subset_closedSupport _ (hvω j)) hw,
    priceAt_saleRecord _ _ hk, hw.value (by omega)]

/-- **pp. 222, 224** (Krishna): the price in auction `k + 1` of the second-price format is
`β^II_{k+1}(X_(k+2))`, almost surely. -/
theorem second_pricePath {K : ℕ} (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v =
        secondBid D (Fintype.card ι) K k (orderStat (k + 2) v) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_injective D.law, ae_mem_support (ι := ι) D] with v hv hvω
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [pricePath, second_path hK hv (fun j => openSupport_subset_closedSupport _ (hvω j)) hw,
    priceAt_saleRecord _ _ hk, hw.value (by omega)]

omit [Fintype ι] in
/-- `1` if bidder `i` has won an object according to the record, `0` otherwise. -/
def wonBy (i : ι) (r : List (ι × ℝ)) : ℝ := if i ∈ r.map Prod.fst then 1 else 0

/-- `i` wins an object in `saleRecord w p K` iff fewer than `K` bidders have higher values. -/
theorem wonBy_saleRecord {v : ι → ℝ} (hv : Function.Injective v) {w : ℕ → ι} (hw : IsRanking v w)
    (p : ℕ → ℝ) {K : ℕ} (hK : K ≤ Fintype.card ι) (i : ι) :
    wonBy i (saleRecord w p K) =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  obtain ⟨l, hl, rfl⟩ := hw.exists_rank i
  have hc : (Finset.univ.filter fun j => v (w l) < v j).card = l := by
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
  rw [hc, wonBy]
  congr 1
  simp only [saleRecord, List.map_map, List.mem_map, List.mem_range, Function.comp_apply,
    eq_iff_iff]
  exact ⟨fun ⟨l', hl', h⟩ => hw.injOn (by omega) hl h ▸ hl', fun h => ⟨l, h, rfl⟩⟩

/-- **Efficiency** (Krishna, pp. 213, 221). If all bidders follow a strategy that is increasing in
the value after every history, then in every sequential format the `K` objects go to the `K` bidders
with the highest values. -/
theorem allocated_efficiently {S : Set ℝ} {σ : Strategy}
    (hσ : ∀ h, StrictMonoOn (fun x => σ x h) S) {v : ι → ℝ} (hv : Function.Injective v)
    (hvS : ∀ j, v j ∈ S) {K : ℕ} (hK : K ≤ Fintype.card ι) (i : ι) :
    expect R (fun j => σ (v j)) (wonBy i) K [] =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_isRanking v
  obtain ⟨p, hp⟩ := sold_in_order (R := R) hσ hv hvS hw hK
  rw [hp, wonBy_saleRecord hv hw p hK]

/-- The equilibrium of the first-price format is efficient. -/
theorem first_efficient {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) (i : ι) :
    expect (firstRule ι) (fun j => firstStrategy D (Fintype.card ι) K (v j)) (wonBy i) K [] =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [first_path hK hv hvω hw, wonBy_saleRecord hv hw _ hK.le]

/-- The equilibrium of the second-price format is efficient. -/
theorem second_efficient {K : ℕ} (hK : K < Fintype.card ι) {v : ι → ℝ} (hv : Function.Injective v)
    (hvω : ∀ j, v j ∈ closedSupport D.ω) (i : ι) :
    expect (secondRule ι) (fun j => secondStrategy D (Fintype.card ι) K (v j)) (wonBy i) K [] =
      if (Finset.univ.filter fun j => v i < v j).card < K then 1 else 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_isRanking v
  rw [second_path hK hv hvω hw, wonBy_saleRecord hv hw _ hK.le]

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The beliefs are the conditional distributions

Krishna, *Auction Theory*, pp. 214-215, 217-218, 221-222. The sequential optimality of the
strategies is stated for the beliefs `belief` (first-price format) and `topBelief` (second-price
format). Here these beliefs are derived by Bayes' rule on the path of play.

* `claim_15_posterior`: if it is known that the values of the bidders in `S` are below a number `c`
  that is a function of the other bidders' values, then, given the other values, those in `S` are
  independent draws conditional on being below `c`. This is (15.2) for the joint distribution.
* `claim_15_revealed`: on the path of play the prices of the first-price format reveal the values of
  the winners, and the active bidders are known to have values below the last one.
* `claim_15_belief_first`: after each sale of the first-price format, `belief` is the conditional
  distribution of the active rivals' values.
* `claim_15_belief_second`: the same for `topBelief` in the second-price format, where `j` is the
  active rival with the highest value.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

omit [Fintype ι] in
/-- The profile with the values `u` in `S` and the values `w` outside `S`. -/
def merge (S : Finset ι) (u w : ι → ℝ) : ι → ℝ := fun l => if l ∈ S then u l else w l

omit [Fintype ι] in
theorem merge_mem {S : Finset ι} {l : ι} (h : l ∈ S) (u w : ι → ℝ) : merge S u w l = u l := by
  simp [merge, h]

omit [Fintype ι] in
theorem merge_notMem {S : Finset ι} {l : ι} (h : l ∉ S) (u w : ι → ℝ) : merge S u w l = w l := by
  simp [merge, h]

omit [Fintype ι] in
@[simp] theorem merge_merge (S : Finset ι) (u u' w : ι → ℝ) :
    merge S u (merge S u' w) = merge S u w := by
  funext l; by_cases h : l ∈ S <;> simp [merge, h]

omit [Fintype ι] in
@[simp] theorem merge_self (S : Finset ι) (w : ι → ℝ) : merge S w w = w := by
  funext l; simp [merge]

omit [Fintype ι] in
theorem measurable_merge (S : Finset ι) :
    Measurable fun q : (ι → ℝ) × (ι → ℝ) => merge S q.2 q.1 := by
  refine measurable_pi_iff.2 fun l => ?_
  by_cases h : l ∈ S
  · simp only [merge, h, ↓reduceIte]
    exact (measurable_pi_apply l).comp measurable_snd
  · simp only [merge, h, ↓reduceIte]
    exact (measurable_pi_apply l).comp measurable_fst

/-- Independent draws remain independent draws if those in `S` are replaced by new ones. -/
theorem measurePreserving_merge (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Finset ι) :
    MeasurePreserving (fun q : (ι → ℝ) × (ι → ℝ) => merge S q.2 q.1)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => μ))
      (Measure.pi fun _ : ι => μ) := by
  refine ⟨measurable_merge S, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_merge S) (MeasurableSet.univ_pi hs)]
  have : (fun q : (ι → ℝ) × (ι → ℝ) => merge S q.2 q.1) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun l => if l ∈ S then Set.univ else s l) ×ˢ
        (Set.univ.pi fun l => if l ∈ S then s l else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun l => ?_
    by_cases h : l ∈ S <;> simp [merge, h]
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l ∈ S <;> simp [h]

omit [Fintype ι] in
/-- The event that `C` occurs and that the values in `S` are below `c`. -/
def KnownBelow (S : Finset ι) (C : Set (ι → ℝ)) (c : (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  {v | v ∈ C ∧ ∀ l ∈ S, v l < c v}

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_knownBelow (S : Finset ι) {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    {c : (ι → ℝ) → ℝ} (hc : Measurable c) : MeasurableSet (KnownBelow S C c) := by
  have : KnownBelow S C c = C ∩ ⋂ l ∈ S, {v : ι → ℝ | v l < c v} := by ext; simp [KnownBelow]
  rw [this]
  exact hC.inter (Finset.measurableSet_biInter S fun l _ =>
    measurableSet_lt (measurable_pi_apply l) hc)

/-- **p. 215** (Krishna), (15.2) for the joint distribution. Let `C` be an event and `c` a number
that depend only on the values outside `S`. On the event that `C` occurs and all values in `S` are
below `c`, the conditional distribution of the values in `S`, given all others, is that of
independent draws conditional on being below `c`: the average of `G` is the average of its
conditional expectation computed from this distribution. Since `C` may be any event about the values
outside `S`, this is the definition of a conditional expectation. -/
theorem claim_15_posterior (D : ValueDist) (S : Finset ι) {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    (hCS : ∀ u w, merge S u w ∈ C ↔ w ∈ C) {c : (ι → ℝ) → ℝ} (hc : Measurable c)
    (hcS : ∀ u w, c (merge S u w) = c w) {G : (ι → ℝ) → ℝ} (hG : Measurable G) {M : ℝ}
    (hM : ∀ v, |G v| ≤ M) :
    ∫ v in KnownBelow S C c, G v ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v in KnownBelow S C c, (∫ u, G (merge S u v) ∂(ProbabilityTheory.cond
        (Measure.pi fun _ : ι => D.law) (Below S (Set.Iio (c v)))))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  set P : Measure (ι → ℝ) := Measure.pi fun _ : ι => D.law with hP
  set E := KnownBelow S C c with hE
  have hEm : MeasurableSet E := measurableSet_knownBelow S hC hc
  have hmem : ∀ u w, merge S u w ∈ E ↔ w ∈ C ∧ u ∈ Below S (Set.Iio (c w)) := fun u w => by
    simp only [hE, KnownBelow, Set.mem_ofPred_eq, hCS, hcS, mem_below, Set.mem_Iio]
    refine and_congr_right fun _ => forall₂_congr fun l hl => ?_
    rw [merge_mem hl]
  have hmp := measurePreserving_merge D.law S
  -- integration over the values in `S` and outside `S`
  have hfub : ∀ {H : (ι → ℝ) → ℝ}, Integrable (E.indicator H) P →
      ∫ v in E, H v ∂P = ∫ w, C.indicator (fun w =>
        ∫ u in Below S (Set.Iio (c w)), H (merge S u w) ∂P) w ∂P := by
    intro H hH
    have h1 : Integrable (fun q : (ι → ℝ) × (ι → ℝ) => E.indicator H (merge S q.2 q.1))
        (P.prod P) := (hmp.integrable_comp hH.aestronglyMeasurable).2 hH
    have h2 := integral_map (μ := P.prod P) hmp.measurable.aemeasurable (f := E.indicator H)
      (by rw [hmp.map_eq]; exact hH.aestronglyMeasurable)
    rw [hmp.map_eq] at h2
    rw [← integral_indicator hEm, h2, integral_prod _ h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    by_cases hw : w ∈ C
    · rw [Set.indicator_of_mem hw, ← integral_indicator (measurableSet_below S measurableSet_Iio)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Below S (Set.Iio (c w))
      · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmem u w).2 ⟨hw, hu⟩)]
      · simp only [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem fun h => hu ((hmem u w).1 h).2]
    · rw [Set.indicator_of_notMem hw]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
      exact Set.indicator_of_notMem (fun h => hw ((hmem u w).1 h).1) _
  set J : (ι → ℝ) → ℝ := fun v => ∫ u, G (merge S u v) ∂(ProbabilityTheory.cond P
    (Below S (Set.Iio (c v)))) with hJ
  have hJe : ∀ v, J v = (P (Below S (Set.Iio (c v))))⁻¹.toReal *
      ∫ u in Below S (Set.Iio (c v)), G (merge S u v) ∂P := fun v => by
    simp only [hJ]
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  have hJS : ∀ u w, J (merge S u w) = J w := fun u w => by
    simp only [hJ, hcS, merge_merge]
  have hJb : ∀ v, |J v| ≤ M := fun v => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM v)
    by_cases h0 : P (Below S (Set.Iio (c v))) = 0
    · rw [hJe, Measure.restrict_eq_zero.2 h0, integral_zero_measure, mul_zero, abs_zero]
      exact hM0
    · have := ProbabilityTheory.cond_isProbabilityMeasure h0
      have h := norm_integral_le_of_norm_le_const (μ := ProbabilityTheory.cond P
        (Below S (Set.Iio (c v)))) (f := fun u => G (merge S u v)) (C := M)
        (Filter.Eventually.of_forall fun u => hM (merge S u v))
      simpa using h
  have hB : MeasurableSet {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))} := by
    have : {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))} =
        ⋂ l ∈ S, {q | q.2 l < c q.1} := by ext; simp [Below]
    rw [this]
    exact Finset.measurableSet_biInter S fun l _ => measurableSet_lt
      ((measurable_pi_apply l).comp measurable_snd) (hc.comp measurable_fst)
  have hJm : Measurable J := by
    have h1 : Measurable fun v => (P (Below S (Set.Iio (c v))))⁻¹.toReal :=
      ((measurable_measure_prodMk_left hB).inv).ennreal_toReal
    have h2 : StronglyMeasurable fun v => ∫ u,
        {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))}.indicator
          (fun q => G (merge S q.2 q.1)) (v, u) ∂P :=
      ((hG.comp (measurable_merge S)).indicator hB).stronglyMeasurable.integral_prod_right'
    have h3 : J = fun v => (P (Below S (Set.Iio (c v))))⁻¹.toReal * ∫ u,
        {q : (ι → ℝ) × (ι → ℝ) | q.2 ∈ Below S (Set.Iio (c q.1))}.indicator
          (fun q => G (merge S q.2 q.1)) (v, u) ∂P := by
      funext v
      rw [hJe, ← integral_indicator (measurableSet_below S measurableSet_Iio)]
      rfl
    rw [h3]
    exact h1.mul h2.measurable
  have hint : ∀ {H : (ι → ℝ) → ℝ}, Measurable H → (∀ v, |H v| ≤ M) →
      Integrable (E.indicator H) P := fun {H} hH hHM =>
    (Integrable.of_bound hH.aestronglyMeasurable M (Filter.Eventually.of_forall hHM)).indicator hEm
  rw [hfub (hint hG hM), hfub (hint hJm hJb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ C
  · simp only [Set.indicator_of_mem hw, hJS]
    rw [setIntegral_const, smul_eq_mul, hJe, ← mul_assoc]
    by_cases h0 : P (Below S (Set.Iio (c w))) = 0
    · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, mul_zero]
    · rw [measureReal_def, ENNReal.toReal_inv, mul_inv_cancel₀, one_mul]
      exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩
  · simp only [Set.indicator_of_notMem hw]

/-! ### The first-price format -/

omit [Fintype ι] [DecidableEq ι] in
/-- **pp. 214, 217** (Krishna). After the prices `β_1(y_1), ..., β_{k+1}(y_{k+1})` with
`y_1 > ... > y_{k+1}`, the winners' values are known, and what is known of the active bidders is
that their values are at most `y_{k+1}`. -/
theorem claim_15_revealed {β : ℕ → ℝ → ℝ} {ω : EReal}
    (hβ : ∀ k, StrictMonoOn (β k) (closedSupport ω)) {v : ι → ℝ} (hv : ∀ l, v l ∈ closedSupport ω)
    {w : ℕ → ι} {k : ℕ} (hdec : ∀ l ≤ k, v (w k) ≤ v (w l)) :
    revealed β ω (announced (saleRecord w (fun l => β l (v (w l))) (k + 1))) =
        {t | ∃ l ≤ k, t = v (w l)} ∧
      lowerBounds (revealed β ω (announced (saleRecord w (fun l => β l (v (w l))) (k + 1)))) =
        Set.Iic (v (w k)) := by
  have h1 : revealed β ω (announced (saleRecord w (fun l => β l (v (w l))) (k + 1))) =
      {t | ∃ l ≤ k, t = v (w l)} := by
    ext t
    simp only [revealed, announced, saleRecord, List.map_map, Set.mem_ofPred_eq,
      List.getElem?_map, Option.map_eq_some_iff, Function.comp]
    constructor
    · rintro ⟨ht, l, l', hl', hll⟩
      obtain ⟨hlk, rfl⟩ := List.getElem?_eq_some_iff.1 hl'
      simp only [List.length_range] at hlk
      simp only [List.getElem_range] at hll
      exact ⟨l, by omega, ((hβ l).injOn (hv _) ht hll).symm⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hv _, l, l, by simp [List.getElem?_range (show l < k + 1 by omega)], rfl⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  ext z
  constructor
  · exact fun hz => hz ⟨k, le_rfl, rfl⟩
  · rintro hz t ⟨l, hl, rfl⟩
    exact le_trans hz (hdec l hl)

/-- **pp. 214-215, 217-218** (Krishna). The first-price format after `k + 1` sales on the path of
play: `w 0, ..., w k` have won in this order, and bidder `i` is still active. Whatever `i` knows in
addition about the values other than those of his active rivals (the event `C`; for example the
winners' values and his own), `belief` is the conditional distribution of the active rivals' values
at the record of the sales. -/
theorem claim_15_belief_first (D : ValueDist) {K : ℕ} (hK : K < Fintype.card ι) {w : ℕ → ι} {k : ℕ}
    {i : ι} (S : Finset ι) (hS : ∀ p, (active (saleRecord w p (k + 1))).erase i = S)
    {C : Set (ι → ℝ)} (hC : MeasurableSet C) (hCS : ∀ u v, merge S u v ∈ C ↔ v ∈ C)
    (hCdec : ∀ v ∈ C, ∀ l ≤ k, v (w k) ≤ v (w l)) {G : (ι → ℝ) → ℝ} (hG : Measurable G) {M : ℝ}
    (hM : ∀ v, |G v| ≤ M) :
    ∫ v in KnownBelow S C (fun v => v (w k)), G v ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v in KnownBelow S C (fun v => v (w k)), (∫ u, G (merge S u v) ∂(belief D
          (saleRecord w (fun l => firstBid D (Fintype.card ι) K l (v (w l))) (k + 1)) i
          (lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω (announced (saleRecord w
            (fun l => firstBid D (Fintype.card ι) K l (v (w l))) (k + 1)))))))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hwk : w k ∉ S := by
    rw [← hS fun _ => 0]
    intro h
    exact mem_active_saleRecord.1 (Finset.mem_of_mem_erase h) k (Nat.lt_succ_self k) rfl
  rw [claim_15_posterior D S hC hCS (measurable_pi_apply (w k)) (fun u v => merge_notMem hwk u v)
    hG hM]
  refine setIntegral_congr_ae (measurableSet_knownBelow S hC (measurable_pi_apply _)) ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv hvE
  have hrev := (claim_15_revealed (fun l => (isBidFunction_firstBid D hK l).strict)
    (fun l => openSupport_subset_closedSupport _ (hv l)) (hCdec v hvE.1)).2
  rw [belief, hrev, hS]
  congr 1
  have hae := below_congr_ae D.law S (Iio_ae_eq_Iic (μ := D.law) (a := v (w k)))
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hae,
    Measure.restrict_congr_set hae]

/-! ### The second-price format -/

/-- **pp. 221-222, 224** (Krishna). The second-price format after the record `r`: whatever bidder
`i` knows about the values of the winners, his own value and the value of the active rival `j` with
the highest value (the event `C`), `topBelief` at the value of `j` is the conditional distribution
of the active rivals' values. On the path of play the last price reveals the value of `j`. -/
theorem claim_15_belief_second (D : ValueDist) {r : List (ι × ℝ)} {i j : ι}
    {C : Set (ι → ℝ)} (hC : MeasurableSet C)
    (hCS : ∀ u v, merge (((active r).erase i).erase j) u v ∈ C ↔ v ∈ C) {G : (ι → ℝ) → ℝ}
    (hG : Measurable G) {M : ℝ} (hM : ∀ v, |G v| ≤ M) :
    ∫ v in KnownBelow (((active r).erase i).erase j) C (fun v => v j), G v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v in KnownBelow (((active r).erase i).erase j) C (fun v => v j),
        (∫ u, G (merge ((active r).erase i) u (Function.update v j (u j)))
          ∂(topBelief D r i j (v j))) ∂(Measure.pi fun _ : ι => D.law) := by
  set S := ((active r).erase i).erase j with hS
  have hj : j ∉ S := by simp [hS]
  rw [claim_15_posterior D S hC hCS (measurable_pi_apply j) (fun u v => merge_notMem hj u v) hG hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hup : Measurable fun u : ι → ℝ => Function.update u j (v j) := measurable_update_left
  have hm : Measurable fun u : ι → ℝ =>
      merge ((active r).erase i) u (Function.update v j (u j)) := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases hl : l ∈ (active r).erase i
    · simpa only [merge, hl, ↓reduceIte] using measurable_pi_apply l
    · simp only [merge, hl, ↓reduceIte]
      by_cases hlj : l = j
      · subst hlj; simpa using measurable_pi_apply l
      · simp only [Function.update_of_ne hlj]; exact measurable_const
  simp only
  rw [topBelief, integral_map (f := fun u : ι → ℝ =>
    G (merge ((active r).erase i) u (Function.update v j (u j)))) hup.aemeasurable
    (hG.comp hm).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  congr 1
  funext l
  by_cases hlj : l = j
  · subst hlj
    simp [merge, hj]
  · by_cases hl : l ∈ (active r).erase i <;> simp [merge, hS, hl, hlj, Function.update_of_ne]

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The price path is a martingale

Krishna, *Auction Theory*, §15.1.3 and §15.2.2 (pp. 219-220, 224).

* `setIntegral_rank`: for independent draws, given the `k` highest values `Y₁, …, Y_k`, the
  expectation of `Y_{k+q}` is `restMean D (n - k) q Y_k`. It is a statement about all integrals of
  functions of `(Y₁, …, Y_k)`.
* `first_price_condExp`, `second_price_condExp`: with `N` bidders, the equilibrium price in every
  auction of both formats is the conditional expectation of `X_(K+1)`, the `K + 1`-st highest of all
  values, given the highest values that have been revealed.
* `first_price_martingale`, `second_price_martingale`: the sequences of prices are martingales with
  respect to the information in the announced prices; `first_next_price`, `second_next_price` are
  the book's `E[P_{k+1} given P_k = p_k] = p_k`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-! ### The next values given the highest ones -/

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_kths (A : Finset ι) (k : ℕ) :
    Measurable fun (v : ι → ℝ) (l : Fin k) => kth A (l + 1) v :=
  measurable_pi_iff.2 fun _ => measurable_kth A _

omit [DecidableEq ι] in
theorem integrable_restMean_kth (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k r q : ℕ}
    (h1 : 1 ≤ k) (hkA : k ≤ A.card) (hq : q ≤ r) :
    Integrable (fun v => restMean D r q (kth A k v)) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine (integrable_kth hD A k).mono'
    ((isBidFunction_restMean D q r hq).cont.measurable.comp
      (measurable_kth A k)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_support (ι := ι) D] with v hv
  obtain ⟨j, -, hj⟩ := exists_kth_eq h1 hkA v
  rw [hj, Real.norm_eq_abs, abs_of_nonneg (restMean_nonneg D hq (hv j).1.le)]
  exact restMean_le D q r hq (hv j).1.le

omit [DecidableEq ι] in
/-- **The value of the next bidders given the highest values.** Let `Y₁ ≥ ⋯ ≥ Y_n` be the values of
the bidders in `A`, independent draws given that they lie in the lower set `s`. For every bounded
measurable function `G` of `(Y₁, …, Y_k)`, the expectations of `G Y_{k+q}` and of
`G restMean D (n - k) q Y_k` are equal. -/
theorem setIntegral_rank (hD : Integrable (fun x => x) D.law) (q k : ℕ) : ∀ (A : Finset ι)
    (s : Set ℝ) (G : (Fin (k + 1) → ℝ) → ℝ), IsLowerSet s → Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
      k + 1 + q ≤ A.card →
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) * kth A (k + 1 + q) v
        ∂(Measure.pi fun _ => D.law) =
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) *
        restMean D (A.card - (k + 1)) q (kth A (k + 1) v) ∂(Measure.pi fun _ => D.law) := by
  classical
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  induction k with
  | zero =>
    intro A s G hs hG ⟨C, hC⟩ hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hGm := (hG.comp (measurable_kths A 1)).aestronglyMeasurable
      (μ := Measure.pi fun _ : ι => D.law)
    have i1 := ((integrable_kth hD A (0 + 1 + q)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    have i2 := ((integrable_restMean_kth hD (A := A) (k := 0 + 1) (r := A.card - (0 + 1)) (q := q)
      le_rfl (by omega) (by omega)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    simp only [Function.comp_def] at i1 i2
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) = fun _ => t := by
      intro w hw
      funext l
      have : (l : ℕ) = 0 := by omega
      rw [this]
      exact kth_one_update hj hw
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hk1 : ∀ w ∈ Below (A.erase j) (Set.Iio t), kth A (0 + 1) (Function.update w j t) = t :=
      fun w hw => kth_one_update hj hw
    have hq1 : 0 + 1 + q = q + 1 := by omega
    have e1 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          kth A (0 + 1 + q) (Function.update w j t) =
        G (fun _ => t) * kth A (q + 1) (Function.update w j t) := fun w hw => by rw [hv w hw, hq1]
    have e2 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          restMean D (A.card - (0 + 1)) q (kth A (0 + 1) (Function.update w j t)) =
        G (fun _ => t) * restMean D (A.card - (0 + 1)) q t := fun w hw => by
      simp only [hk1 w hw, hv w hw]
    simp only
    rw [setIntegral_congr_fun hmB e1, setIntegral_congr_fun hmB e2, integral_const_mul,
      setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj,
      setIntegral_kth_update hD hj (by omega), smul_eq_mul]
    exact mul_left_comm _ _ _
  | succ k ih =>
    intro A s G hs hG ⟨C, hC⟩ hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hGm := (hG.comp (measurable_kths A (k + 1 + 1))).aestronglyMeasurable
      (μ := Measure.pi fun _ : ι => D.law)
    have i1 := ((integrable_kth hD A (k + 1 + 1 + q)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    have i2 := ((integrable_restMean_kth hD (A := A) (k := k + 1 + 1) (r := A.card - (k + 1 + 1))
      (q := q) (by omega) (by omega) (by omega)).bdd_mul (c := C) hGm
      (Filter.Eventually.of_forall fun v => hC _)).integrableOn (s := Below A s)
    simp only [Function.comp_def] at i1 i2
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hc := Finset.card_erase_of_mem hj
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (k + 1 + 1) => kth A (l + 1) (Function.update w j t)) =
          Fin.cons t fun l : Fin (k + 1) => kth (A.erase j) (l + 1) w := by
      intro w hw
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.val_zero, zero_add, Fin.cons_zero]
        exact kth_one_update hj hw
      · simp only [Fin.val_succ, Fin.cons_succ]
        exact kth_update (by omega) (by omega) hj hw
    have hcons : Measurable fun z : Fin (k + 1) → ℝ => (Fin.cons t z : Fin (k + 1 + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun l => ?_
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.cons_zero]; exact measurable_const
      · simp only [Fin.cons_succ]; exact measurable_pi_apply l
    have h := ih (A.erase j) (Set.Iio t) (fun z => G (Fin.cons t z)) (isLowerSet_Iio t)
      (hG.comp hcons) ⟨C, fun z => hC _⟩ (by omega)
    simp only
    rw [setIntegral_congr_fun hmB (g := fun w => G (Fin.cons t fun l : Fin (k + 1) =>
        kth (A.erase j) (l + 1) w) * kth (A.erase j) (k + 1 + q) w) fun w hw => by
          simp only [hv w hw]
          rw [show k + 1 + 1 + q = k + 1 + q + 1 by omega, kth_update (by omega) (by omega) hj hw],
      h]
    refine setIntegral_congr_fun hmB fun w hw => ?_
    simp only [hv w hw]
    rw [kth_update (by omega) (by omega) hj hw, hc,
      show A.card - 1 - (k + 1) = A.card - (k + 1 + 1) by omega]

/-- The information in the `k` highest of all values. -/
noncomputable abbrev topInfo (ι : Type*) [Fintype ι] (k : ℕ) : MeasurableSpace (ι → ℝ) :=
  MeasurableSpace.comap (fun (v : ι → ℝ) (l : Fin k) => orderStat (l + 1) v) inferInstance

omit [DecidableEq ι] in
theorem measurable_topVec (k : ℕ) :
    Measurable fun (v : ι → ℝ) (l : Fin k) => orderStat (l + 1) v :=
  measurable_pi_iff.2 fun _ => measurable_orderStat _

omit [DecidableEq ι] in
theorem topInfo_le (k : ℕ) : topInfo ι k ≤ MeasurableSpace.pi := (measurable_topVec k).comap_le

omit [DecidableEq ι] in
theorem measurable_topInfo {k l : ℕ} (hl : l < k) :
    Measurable[topInfo ι k] fun v : ι → ℝ => orderStat (l + 1) v :=
  (measurable_pi_apply (X := fun _ : Fin k => ℝ) (⟨l, hl⟩ : Fin k)).comp
    (comap_measurable fun (v : ι → ℝ) (l : Fin k) => orderStat (l + 1) v)

omit [DecidableEq ι] in
theorem topInfo_mono {k k' : ℕ} (h : k ≤ k') : topInfo ι k ≤ topInfo ι k' := by
  refine Measurable.comap_le ?_
  exact @measurable_pi_iff _ _ _ (topInfo ι k') _ _ |>.2 fun l => measurable_topInfo (by omega)

omit [DecidableEq ι] in
/-- **The `K + 1`-st highest value given the highest `k + 1` values**: its conditional expectation
is `restMean D (N - k - 1) q X_(k+1)`, where `K = k + q`. -/
theorem condExp_orderStat (hD : Integrable (fun x => x) D.law) {k q : ℕ}
    (hN : k + 1 + q ≤ Fintype.card ι) :
    (fun v : ι → ℝ => restMean D (Fintype.card ι - (k + 1)) q (orderStat (k + 1) v))
      =ᵐ[Measure.pi fun _ => D.law]
    (Measure.pi fun _ => D.law)[orderStat (k + 1 + q) | topInfo ι (k + 1)] := by
  classical
  have := D.isProbabilityMeasure_law
  have hint1 : Integrable (orderStat (k + 1 + q)) (Measure.pi fun _ : ι => D.law) :=
    integrable_orderStat hD _
  have hint2 : Integrable (fun v : ι → ℝ =>
      restMean D (Fintype.card ι - (k + 1)) q (orderStat (k + 1) v))
      (Measure.pi fun _ : ι => D.law) := by
    have := integrable_restMean_kth hD (A := (Finset.univ : Finset ι)) (k := k + 1)
      (r := Fintype.card ι - (k + 1)) (q := q) (by omega) (by rw [Finset.card_univ]; omega)
      (by omega)
    simpa only [kth_univ] using this
  refine ae_eq_condExp_of_forall_setIntegral_eq (topInfo_le _) hint1
    (fun s _ _ => hint2.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨B, hB, rfl⟩ := hs
    have h := setIntegral_rank hD q k (Finset.univ : Finset ι) Set.univ (B.indicator fun _ => 1)
      isLowerSet_univ (measurable_const.indicator hB)
      ⟨1, fun z => by by_cases hz : z ∈ B <;> simp [hz]⟩ (by rwa [Finset.card_univ])
    simp only [below_univ, Measure.restrict_univ, kth_univ, Finset.card_univ] at h
    have hBm : MeasurableSet ((fun (v : ι → ℝ) (l : Fin (k + 1)) => orderStat (l + 1) v) ⁻¹' B) :=
      measurable_topVec _ hB
    have e : ∀ g : (ι → ℝ) → ℝ, ∫ v in (fun (v : ι → ℝ) (l : Fin (k + 1)) =>
        orderStat (l + 1) v) ⁻¹' B, g v ∂(Measure.pi fun _ : ι => D.law) =
        ∫ v, B.indicator (fun _ => (1 : ℝ)) (fun l : Fin (k + 1) => orderStat (l + 1) v) * g v
          ∂(Measure.pi fun _ : ι => D.law) := fun g => by
      rw [← integral_indicator hBm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hv : (fun l : Fin (k + 1) => orderStat (l + 1) v) ∈ B
      · simp only [Set.indicator_of_mem hv, one_mul]
        exact Set.indicator_of_mem (s := (fun (v : ι → ℝ) (l : Fin (k + 1)) =>
          orderStat (l + 1) v) ⁻¹' B) hv _
      · simp only [Set.indicator_of_notMem hv, zero_mul]
        exact Set.indicator_of_notMem (s := (fun (v : ι → ℝ) (l : Fin (k + 1)) =>
          orderStat (l + 1) v) ⁻¹' B) hv _
    rw [e, e]
    exact h.symm
  · exact ((isBidFunction_restMean D q _ (by omega)).cont.measurable.comp
      (measurable_topInfo (Nat.lt_succ_self k))).aestronglyMeasurable

/-! ### Martingales from conditional expectations -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Type*} [Preorder κ]

/-- If `P_k = E[Z given 𝓕_k]` almost surely for increasing `σ`-algebras `𝓕_k`, then `P_k` is the
conditional expectation of the later value `P_l` given every countable family of earlier values that
includes `P_k`. -/
theorem condExp_of_projections {P Q : κ → Ω → ℝ} {Z : Ω → ℝ} {𝓕 : κ → MeasurableSpace Ω}
    (hle : ∀ k, 𝓕 k ≤ m₀) (hmono : Monotone 𝓕) (hP : ∀ k, StronglyMeasurable (P k))
    (hPQ : ∀ k, P k =ᵐ[μ] Q k) (hQ : ∀ k, Measurable[𝓕 k] (Q k))
    (hZ : ∀ k, Q k =ᵐ[μ] μ[Z | 𝓕 k]) (hZi : Integrable Z μ) {k l : κ} (hkl : k ≤ l) {J : Type*}
    [Countable J] (u : J → κ) (hu : ∀ j, u j ≤ k) (hk : ∃ j, u j = k) :
    μ[P l | MeasurableSpace.comap (fun ω j => P (u j) ω) MeasurableSpace.pi] =ᵐ[μ] P k := by
  have hint : ∀ k, Integrable (P k) μ := fun k =>
    integrable_condExp.congr ((hPQ k).trans (hZ k)).symm
  have hPm : Measurable fun ω j => P (u j) ω :=
    measurable_pi_iff.2 fun j => (hP (u j)).measurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hPm.comap_le (hint l)
    (fun s _ _ => (hint k).integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨B, hB, rfl⟩ := hs
    have hQm : Measurable[𝓕 k] fun ω j => Q (u j) ω :=
      @measurable_pi_iff _ _ _ (𝓕 k) _ _ |>.2 fun j => (hQ (u j)).mono (hmono (hu j)) le_rfl
    have hS : MeasurableSet[𝓕 k] ((fun ω j => Q (u j) ω) ⁻¹' B) := hQm hB
    have hae : (fun ω j => P (u j) ω) ⁻¹' B =ᵐ[μ] (fun ω j => Q (u j) ω) ⁻¹' B := by
      have h : ∀ᵐ ω ∂μ, ∀ j, P (u j) ω = Q (u j) ω := ae_all_iff.2 fun j => hPQ (u j)
      filter_upwards [h] with ω hω
      have : (fun j => P (u j) ω) = fun j => Q (u j) ω := funext hω
      exact propext (by simp only [Set.mem_preimage, this] : _ ↔ _)
    have key : ∀ k', k ≤ k' → ∫ ω in (fun ω j => P (u j) ω) ⁻¹' B, P k' ω ∂μ =
        ∫ ω in (fun ω j => Q (u j) ω) ⁻¹' B, Z ω ∂μ := fun k' hk' => by
      rw [setIntegral_congr_set hae, setIntegral_congr_ae (hle k _ hS)
        (((hPQ k').trans (hZ k')).mono fun ω hω _ => hω)]
      exact setIntegral_condExp (hle k') hZi (hmono hk' _ hS)
    rw [key k le_rfl, key l hkl]
  · obtain ⟨j, rfl⟩ := hk
    have h : Measurable[MeasurableSpace.comap (fun ω j => P (u j) ω) MeasurableSpace.pi]
        (P (u j)) := (measurable_pi_apply (X := fun _ : J => ℝ) j).comp
      (comap_measurable fun ω j => P (u j) ω)
    exact h.aestronglyMeasurable

/-- If `P_k = E[Z given 𝓕_k]` almost surely for increasing `σ`-algebras `𝓕_k`, then `P` is a
martingale with respect to the information in `P` itself. -/
theorem martingale_natural [Countable κ] {P Q : κ → Ω → ℝ} {Z : Ω → ℝ}
    {𝓕 : κ → MeasurableSpace Ω} (hle : ∀ k, 𝓕 k ≤ m₀) (hmono : Monotone 𝓕)
    (hP : ∀ k, StronglyMeasurable (P k)) (hPQ : ∀ k, P k =ᵐ[μ] Q k)
    (hQ : ∀ k, Measurable[𝓕 k] (Q k)) (hZ : ∀ k, Q k =ᵐ[μ] μ[Z | 𝓕 k]) (hZi : Integrable Z μ) :
    Martingale P (Filtration.natural P hP) μ := by
  refine ⟨Filtration.stronglyAdapted_natural hP, fun k l hkl => ?_⟩
  rw [Filtration.natural_eq_comap]
  exact condExp_of_projections hle hmono hP hPQ hQ hZ hZi hkl
    (fun j : Set.Iic k => (j : κ)) (fun j => j.2) ⟨⟨k, le_rfl⟩, rfl⟩

/-! ### The equilibrium prices -/

/-- The price paths are measurable functions of the values. -/
theorem measurable_pricePath {R : PriceRule ι} (hR : IsMeasurableRule R) {σ : Strategy}
    (hσ : IsMeasurableStrategy σ) (K k : ℕ) : Measurable (pricePath R σ K k) := by
  refine measurable_expect (Z := ι → ℝ) (s := fun v j => σ (v j)) (Φ := fun _ => priceAt k) hR
    (fun j h hh => ?_) (fun r hr => ?_) K _ (IsMeasurableRecord.const [])
  · obtain ⟨n, p, hp, hhp⟩ := hh
    simp only [hhp]
    exact (hσ n).comp ((measurable_pi_apply j).prodMk (measurable_pi_iff.2 hp))
  · obtain ⟨n, ws, p, hp, hrp⟩ := hr
    by_cases hk : k < n
    · have : (fun z => priceAt k (r z)) = p ⟨k, hk⟩ := by
        funext z; simp [priceAt, hrp, hk]
      rw [this]; exact hp _
    · have : (fun z => priceAt k (r z)) = fun _ => 0 := by
        funext z; simp [priceAt, hrp, hk]
      rw [this]; exact measurable_const

/-- **p. 220** (Krishna). In the first-price format the price in auction `k + 1` is almost surely
the conditional expectation of the `K + 1`-st highest value, given the `k + 1` highest values. -/
theorem first_price_condExp (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law]
    (Measure.pi fun _ => D.law)[orderStat (K + 1) | topInfo ι (k + 1)] := by
  have h := condExp_orderStat (ι := ι) hD (k := k) (q := K - k) (by omega)
  rw [show k + 1 + (K - k) = K + 1 by omega] at h
  refine Filter.EventuallyEq.trans ?_ h
  filter_upwards [first_pricePath (D := D) hK hk] with v hv
  rw [hv, firstBid, show Fintype.card ι - 1 - k = Fintype.card ι - (k + 1) by omega]

/-- **p. 224** (Krishna). In the second-price format the price in auction `k + 1` is almost surely
the conditional expectation of the `K + 1`-st highest value, given the `k + 2` highest values. -/
theorem second_price_condExp (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) {k : ℕ} (hk : k < K) :
    pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law]
    (Measure.pi fun _ => D.law)[orderStat (K + 1) | topInfo ι (k + 2)] := by
  have h := condExp_orderStat (ι := ι) hD (k := k + 1) (q := K - 1 - k) (by omega)
  rw [show k + 1 + 1 + (K - 1 - k) = K + 1 by omega] at h
  refine Filter.EventuallyEq.trans ?_ h
  filter_upwards [second_pricePath (D := D) hK hk] with v hv
  rw [hv, secondBid, show Fintype.card ι - 2 - k = Fintype.card ι - (k + 1 + 1) by omega]

theorem stronglyMeasurable_first_price {K : ℕ} (hK : K < Fintype.card ι) (k : ℕ) :
    StronglyMeasurable (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k) :=
  (measurable_pricePath isMeasurableRule_first (isMeasurable_firstStrategy D hK) K
    k).stronglyMeasurable

theorem stronglyMeasurable_second_price {K : ℕ} (hK : K < Fintype.card ι) (k : ℕ) :
    StronglyMeasurable (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k) :=
  (measurable_pricePath isMeasurableRule_second (isMeasurable_secondStrategy D hK) K
    k).stronglyMeasurable

omit [DecidableEq ι] in
theorem measurable_bid_orderStat {φ : ℝ → ℝ} (hφ : Measurable φ) {k l : ℕ} (hl : l < k) :
    Measurable[topInfo ι k] fun v : ι → ℝ => φ (orderStat (l + 1) v) :=
  hφ.comp (measurable_topInfo hl)

/-- **The price path is a martingale** (Krishna, p. 220). In the equilibrium of the sequential
first-price auctions, the sequence of prices `P₁, …, P_K` is a martingale with respect to the
information contained in the announced prices. -/
theorem first_price_martingale (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) :
    Martingale (fun k : Fin K => pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k)
      (Filtration.natural _ fun k => stronglyMeasurable_first_price (D := D) hK k)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine martingale_natural (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 1))
    (Q := fun k v => firstBid D (Fintype.card ι) K k (orderStat (k + 1) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.succ_le_succ h)) _ (fun k => first_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_firstBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (first_pricePath (D := D) hK k.2)).trans
      (first_price_condExp hD hK k.2))
    (integrable_orderStat hD _)

/-- **p. 224** (Krishna). In the equilibrium of the sequential second-price auctions, the sequence
of prices is also a martingale with respect to the information contained in the announced prices. -/
theorem second_price_martingale (hD : Integrable (fun x => x) D.law) {K : ℕ}
    (hK : K < Fintype.card ι) :
    Martingale
      (fun k : Fin K => pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k)
      (Filtration.natural _ fun k => stronglyMeasurable_second_price (D := D) hK k)
      (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  refine martingale_natural (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 2))
    (Q := fun k v => secondBid D (Fintype.card ι) K k (orderStat (k + 2) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.add_le_add_right h 2)) _ (fun k => second_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_secondBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (second_pricePath (D := D) hK k.2)).trans
      (second_price_condExp hD hK k.2))
    (integrable_orderStat hD _)

/-- **p. 220** (Krishna): `E[P_{k+1} given P_k] = P_k` in the sequential first-price auctions; more
generally for every later price `P_l`. The conditional expectation is given the price `P_k`
alone. -/
theorem first_next_price (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {k l : ℕ} (hkl : k ≤ l) (hl : l < K) :
    (Measure.pi fun _ : ι => D.law)[pricePath (firstRule ι)
      (firstStrategy D (Fintype.card ι) K) K l | MeasurableSpace.comap (fun v (_ : Unit) =>
        pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v) MeasurableSpace.pi]
      =ᵐ[Measure.pi fun _ => D.law]
    pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k := by
  have := D.isProbabilityMeasure_law
  exact condExp_of_projections (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 1))
    (P := fun k => pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k)
    (Q := fun k v => firstBid D (Fintype.card ι) K k (orderStat (k + 1) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.succ_le_succ h))
    (fun k => stronglyMeasurable_first_price hK k) (fun k => first_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_firstBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (first_pricePath (D := D) hK k.2)).trans
      (first_price_condExp hD hK k.2))
    (integrable_orderStat hD _) (k := ⟨k, by omega⟩) (l := ⟨l, hl⟩) hkl
    (fun _ : Unit => ⟨k, by omega⟩) (fun _ => le_rfl) ⟨(), rfl⟩

/-- **p. 224** (Krishna): `E[P_{k+1} given P_k] = P_k` in the sequential second-price auctions. -/
theorem second_next_price (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {k l : ℕ} (hkl : k ≤ l) (hl : l < K) :
    (Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
      (secondStrategy D (Fintype.card ι) K) K l | MeasurableSpace.comap (fun v (_ : Unit) =>
        pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v) MeasurableSpace.pi]
      =ᵐ[Measure.pi fun _ => D.law]
    pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k := by
  have := D.isProbabilityMeasure_law
  exact condExp_of_projections (κ := Fin K) (𝓕 := fun k : Fin K => topInfo ι (k + 2))
    (P := fun k => pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k)
    (Q := fun k v => secondBid D (Fintype.card ι) K k (orderStat (k + 2) v))
    (Z := orderStat (K + 1)) (fun k => topInfo_le _)
    (fun k l h => topInfo_mono (Nat.add_le_add_right h 2))
    (fun k => stronglyMeasurable_second_price hK k) (fun k => second_pricePath hK k.2)
    (fun k => measurable_bid_orderStat (isBidFunction_secondBid D hK k).cont.measurable
      (Nat.lt_succ_self _))
    (fun k => (Filter.EventuallyEq.symm (second_pricePath (D := D) hK k.2)).trans
      (second_price_condExp hD hK k.2))
    (integrable_orderStat hD _) (k := ⟨k, by omega⟩) (l := ⟨l, hl⟩) hkl
    (fun _ : Unit => ⟨k, by omega⟩) (fun _ => le_rfl) ⟨(), rfl⟩

/-- **Expected prices** (Krishna, pp. 220-224): in both formats the expected price in every auction
is `E[X_(K+1)]`, the expected `K + 1`-st highest value. -/
theorem expected_price (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K < Fintype.card ι)
    {k : ℕ} (hk : k < K) :
    ∫ v, pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v : ι → ℝ, orderStat (K + 1) v ∂(Measure.pi fun _ => D.law) ∧
    ∫ v, pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v : ι → ℝ, orderStat (K + 1) v ∂(Measure.pi fun _ => D.law) := by
  have := D.isProbabilityMeasure_law
  constructor
  · rw [integral_congr_ae (first_price_condExp hD hK hk), integral_condExp (topInfo_le _)]
  · rw [integral_congr_ae (second_price_condExp hD hK hk), integral_condExp (topInfo_le _)]

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The auction in which a bidder wins

Krishna, *Auction Theory*, pp. 215-219, 222. A bidder with value `x` wins auction `k` if
`Y_k < x < Y_{k-1}`, where `Y_1 ≥ Y_2 ≥ ⋯` are the values of the rivals. As everywhere in this
project, periods are counted from `0`: `WinsAt A k x` is the event that the bidder wins auction
`k + 1` against the rivals in `A`.

* `measureReal_winsAt`: the probability of the event, `C(n, k) (1 - F(x))^k F(x)^{n-k}`.
* `setIntegral_winsAt`: given the event, `Y_{k+1}` is distributed as the highest of `n - k` draws,
  given that it is below `x`.
* `setIntegral_winsAt_kth`, `condExp_winsAt`: the expectation of a later `Y_{k+q}` given the event
  is `restMean D (n - k) q x`. These are the conditional expectations of the book, taken with
  respect to `ProbabilityTheory.cond` on an event of positive probability.
* `setIntegral_next_lt`: the distribution of `Y_{k+2}` given `Y_1, …, Y_{k+1}`, equation (15.2).
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] {D : ValueDist}

omit [Fintype ι] in
/-- The event `Y_{k+1} < x < Y_k` (without the upper bound if `k = 0`): a bidder with value `x` wins
auction `k + 1` against the rivals in `A`, if the objects are sold in the order of values. -/
def WinsAt (A : Finset ι) (k : ℕ) (x : ℝ) : Set (ι → ℝ) :=
  {v | kth A (k + 1) v < x ∧ (1 ≤ k → x < kth A k v)}

omit [Fintype ι] in
theorem measurableSet_winsAt (A : Finset ι) (k : ℕ) (x : ℝ) : MeasurableSet (WinsAt A k x) := by
  refine (measurableSet_lt (measurable_kth A _) measurable_const).inter ?_
  by_cases hk : 1 ≤ k
  · simp only [hk, forall_const]
    exact measurableSet_lt measurable_const (measurable_kth A k)
  · simp only [hk, false_imp_iff]
    exact MeasurableSet.univ

omit [Fintype ι] in
theorem winsAt_zero {A : Finset ι} (hA : A.Nonempty) (x : ℝ) :
    WinsAt A 0 x = Below A (Set.Iio x) := by
  ext v
  have : Nonempty {j // j ∈ A} := hA.coe_sort
  simp [WinsAt, kth, orderStat_one_lt_iff, mem_below]

/-- A function of one of the ordered values is integrable if it is integrable for one draw. -/
theorem integrable_comp_kth {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (hm : Measurable φ)
    {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (hA : m ≤ A.card) :
    Integrable (fun v => φ (kth A m v)) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hs : Integrable (fun v : ι → ℝ => ∑ l, |φ (v l)|) (Measure.pi fun _ : ι => D.law) := by
    refine integrable_finsetSum _ fun l _ => ?_
    exact ((measurePreserving_eval (fun _ : ι => D.law) l).integrable_comp
      hφ.aestronglyMeasurable).2 hφ |>.abs
  refine hs.mono' (hm.comp (measurable_kth A m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  obtain ⟨j, -, hj⟩ := exists_kth_eq h1 hA v
  rw [hj, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun l => |φ (v l)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

theorem setIntegral_winsAt_aux {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (hm : Measurable φ) (x : ℝ)
    (k : ℕ) : ∀ (A : Finset ι) (s : Set ℝ), k + 1 ≤ A.card → IsLowerSet s → x ∈ s →
      D.F x ^ (A.card - k) * ∫ v in Below A s,
        (WinsAt A k x).indicator (fun v => φ (kth A (k + 1) v)) v ∂(Measure.pi fun _ => D.law) =
      (∫ v in Below A s, (WinsAt A k x).indicator (fun _ => 1) v ∂(Measure.pi fun _ => D.law)) *
        ∫ u in Set.Iio x, (A.card - k : ℕ) * D.F u ^ (A.card - k - 1) * φ u ∂D.law := by
  classical
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  induction k with
  | zero =>
    intro A s hA hs hx
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hsub : WinsAt A 0 x ∩ Below A s = Below A (Set.Iio x) := by
      rw [winsAt_zero hne]
      exact Set.inter_eq_left.2 fun v hv j hj => hs (le_of_lt (hv j hj)) hx
    have hmW := measurableSet_winsAt A 0 x
    rw [integral_indicator hmW, integral_indicator hmW, Measure.restrict_restrict hmW, hsub,
      setIntegral_const, smul_eq_mul, mul_one, prob_below_Iio]
    have hi := (integrable_comp_kth hφ hm (A := A) (m := 0 + 1) le_rfl hA).integrableOn
      (s := Below A (Set.Iio x))
    rw [setIntegral_below hne (isLowerSet_Iio x) hi]
    have hj : ∀ j ∈ A, ∫ t in Set.Iio x, ∫ w in Below (A.erase j) (Set.Iio t),
        φ (kth A (0 + 1) (Function.update w j t)) ∂(Measure.pi fun _ => D.law) ∂D.law =
        ∫ u in Set.Iio x, D.F u ^ (A.card - 1) * φ u ∂D.law := by
      intro j hj
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
      simp only
      rw [setIntegral_congr_fun hmB (g := fun _ => φ t) fun w hw => by
          simp only [zero_add, kth_one_update hj hw],
        setIntegral_const, prob_below_Iio, Finset.card_erase_of_mem hj, smul_eq_mul]
    rw [Finset.sum_congr rfl hj, Finset.sum_const, nsmul_eq_mul, Nat.sub_zero,
      ← integral_const_mul]
    simp only [mul_assoc]
  | succ k ih =>
    intro A s hA hs hx
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hmW := measurableSet_winsAt A (k + 1) x
    have i1 := ((integrable_comp_kth hφ hm (A := A) (m := k + 1 + 1) (by omega) hA).indicator
      hmW).integrableOn (s := Below A s)
    have i2 := ((integrable_const (μ := Measure.pi fun _ : ι => D.law) (1 : ℝ)).indicator
      hmW).integrableOn (s := Below A s)
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (μ := D.law) x))] with t ht
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hc := Finset.card_erase_of_mem hj
    rcases lt_or_gt_of_ne (show t ≠ x from ht) with htx | htx
    · have h0 : ∀ g : (ι → ℝ) → ℝ, ∀ w ∈ Below (A.erase j) (Set.Iio t),
          (WinsAt A (k + 1) x).indicator g (Function.update w j t) = 0 := fun g w hw => by
        refine Set.indicator_of_notMem (fun h => ?_) _
        have h1 := h.2 (by omega)
        exact absurd (h1.trans_le (kth_update_le (by omega) (by omega) hw)) htx.not_gt
      rw [setIntegral_eq_zero_of_forall_eq_zero (h0 _),
        setIntegral_eq_zero_of_forall_eq_zero (h0 _)]
      simp
    · have hiff : ∀ w ∈ Below (A.erase j) (Set.Iio t),
          (Function.update w j t ∈ WinsAt A (k + 1) x ↔ w ∈ WinsAt (A.erase j) k x) := by
        intro w hw
        simp only [WinsAt, Set.mem_ofPred_eq]
        rw [kth_update (by omega) (by omega) hj hw]
        refine and_congr_right fun _ => ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [zero_add, le_refl, forall_const, kth_one_update hj hw]
          simpa using htx
        · rw [kth_update hk (by omega) hj hw]
          exact ⟨fun h _ => h (by omega), fun h _ => h hk⟩
      have h1 : ∀ (g g' : (ι → ℝ) → ℝ), (∀ w ∈ Below (A.erase j) (Set.Iio t),
          g (Function.update w j t) = g' w) → ∀ w ∈ Below (A.erase j) (Set.Iio t),
          (WinsAt A (k + 1) x).indicator g (Function.update w j t) =
            (WinsAt (A.erase j) k x).indicator g' w := fun g g' hg w hw => by
        by_cases h : w ∈ WinsAt (A.erase j) k x
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hiff w hw).2 h), hg w hw]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hiff w hw).1 h')]
      have h := ih (A.erase j) (Set.Iio t) (by omega) (isLowerSet_Iio t) htx
      rw [hc, show A.card - 1 - k = A.card - (k + 1) by omega] at h
      rw [setIntegral_congr_fun hmB (h1 _ (fun w => φ (kth (A.erase j) (k + 1) w)) fun w hw => by
          rw [kth_update (by omega) (by omega) hj hw]),
        setIntegral_congr_fun hmB (h1 _ (fun _ => 1) fun _ _ => rfl)]
      exact h

/-- Given that `Y_{k+1} < x < Y_k`, the value `Y_{k+1}` is distributed as the highest of `n - k`
independent draws, given that it is below `x` (Krishna, pp. 215, 218). -/
theorem setIntegral_winsAt {φ : ℝ → ℝ} (hφ : Integrable φ D.law) (hm : Measurable φ) (x : ℝ)
    {A : Finset ι} {k : ℕ} (hA : k + 1 ≤ A.card) :
    D.F x ^ (A.card - k) * ∫ v in WinsAt A k x, φ (kth A (k + 1) v)
        ∂(Measure.pi fun _ => D.law) =
      (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) *
        ∫ u in Set.Iio x, (A.card - k : ℕ) * D.F u ^ (A.card - k - 1) * φ u ∂D.law := by
  have := D.isProbabilityMeasure_law
  have h := setIntegral_winsAt_aux hφ hm x k A Set.univ hA isLowerSet_univ (Set.mem_univ x)
  simp only [below_univ, Measure.restrict_univ] at h
  rw [integral_indicator (measurableSet_winsAt A k x),
    integral_indicator (measurableSet_winsAt A k x)] at h
  simpa using h

/-! ### The probability of winning auction `k + 1` -/

theorem measureReal_kth_le (D : ValueDist) (A : Finset ι) (m : ℕ) (x : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {v | kth A m v ≤ x} = orderStatCDF D.law A.card m x := by
  have := D.isProbabilityMeasure_law
  rw [orderStatCDF_eq D.law (ι := {j // j ∈ A}) (Fintype.card_coe A)]
  have hs : MeasurableSet {y : {j // j ∈ A} → ℝ | orderStat m y ≤ x} :=
    measurableSet_le (measurable_orderStat m) measurable_const
  rw [← (measurePreserving_restrict (μ := D.law) A).measureReal_preimage hs.nullMeasurableSet]
  rfl

/-- The values below and at most `x` have the same probability. -/
theorem kth_lt_ae_eq (D : ValueDist) {A : Finset ι} {m : ℕ} (h1 : 1 ≤ m) (hA : m ≤ A.card) (x : ℝ) :
    ({v | kth A m v < x} : Set (ι → ℝ)) =ᵐ[Measure.pi fun _ : ι => D.law] {v | kth A m v ≤ x} := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have h : ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ l, v l ≠ x :=
    ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : ι => D.law) l).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) x))
  filter_upwards [h] with v hv
  obtain ⟨j, -, hj⟩ := exists_kth_eq h1 hA v
  refine propext (show kth A m v < x ↔ kth A m v ≤ x from ?_)
  rw [hj]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hv j)⟩

/-- The probability that a bidder with value `x` wins auction `k + 1` against `n` rivals is
`C(n, k) (1 - F(x))^k F(x)^{n-k}`. -/
theorem measureReal_winsAt {A : Finset ι} {k : ℕ} (hA : k + 1 ≤ A.card) (x : ℝ) :
    (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) =
      A.card.choose k * (D.F x ^ (A.card - k) * (1 - D.F x) ^ k) := by
  have := D.isProbabilityMeasure_law
  have hlt : ∀ m, 1 ≤ m → m ≤ A.card → (Measure.pi fun _ : ι => D.law).real {v | kth A m v < x} =
      ∑ j ∈ Finset.range m, (A.card.choose j : ℝ) * (D.F x ^ (A.card - j) * (1 - D.F x) ^ j) := by
    intro m h1 h2
    rw [measureReal_congr (kth_lt_ae_eq D h1 h2 x), measureReal_kth_le,
      orderStatCDF_eq_sum D.law h1 h2, D.F_eq_measureReal]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : (WinsAt A 0 x : Set (ι → ℝ)) = {v | kth A (0 + 1) v < x} := by
      ext v; simp [WinsAt]
    rw [this, hlt _ (by omega) hA]
    simp
  · have hset : (WinsAt A k x : Set (ι → ℝ)) = {v | kth A (k + 1) v < x} \ {v | kth A k v ≤ x} := by
      ext v; simp [WinsAt, Nat.one_le_iff_ne_zero.2 hk.ne']
    have hsub : {v : ι → ℝ | kth A k v < x} ⊆ {v | kth A (k + 1) v < x} := fun v hv =>
      lt_of_le_of_lt (orderStat_anti hk (Nat.le_succ k) (by rwa [Fintype.card_coe]) _) hv
    have hae : ({v | kth A (k + 1) v < x} \ {v | kth A k v < x} : Set (ι → ℝ))
        =ᵐ[Measure.pi fun _ : ι => D.law] {v | kth A (k + 1) v < x} \ {v | kth A k v ≤ x} := by
      filter_upwards [kth_lt_ae_eq (A := A) D hk (by omega) x] with v hv
      have hv' : (v ∈ {v | kth A k v < x}) = (v ∈ {v | kth A k v ≤ x}) := hv
      exact congrArg (fun p : Prop => v ∈ {v | kth A (k + 1) v < x} ∧ ¬ p) hv'
    rw [hset, ← measureReal_congr hae, measureReal_sdiff hsub
      (measurableSet_lt (measurable_kth A k) measurable_const), hlt _ (by omega) hA,
      hlt _ hk (by omega), Finset.sum_range_succ]
    ring

theorem winsAt_pos {A : Finset ι} {k : ℕ} (hA : k + 1 ≤ A.card) {x : ℝ}
    (hx : x ∈ openSupport D.ω) : 0 < (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) := by
  rw [measureReal_winsAt hA]
  have h := D.F_mem_Ioo hx
  exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega))
    (mul_pos (pow_pos h.1 _) (pow_pos (sub_pos.2 h.2) _))

/-! ### Later values given that auction `k + 1` is won -/

/-- For every `x`, the expectation of `restMean D (n - k - 1) q Y_{k+1}` on the event
`Y_{k+1} < x < Y_k` is `P(Y_{k+1} < x < Y_k) restMean D (n - k) (q + 1) x`. -/
theorem setIntegral_winsAt_restMean (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) (x : ℝ) :
    ∫ v in WinsAt A k x, restMean D (A.card - k - 1) q (kth A (k + 1) v)
        ∂(Measure.pi fun _ => D.law) =
      (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) *
        restMean D (A.card - k) (q + 1) x := by
  have h := setIntegral_winsAt (A := A) (k := k)
    (integrable_restMean hD (show q ≤ A.card - k - 1 by omega))
    (isBidFunction_restMean D q _ (by omega)).cont.measurable x (by omega)
  rw [setIntegral_weight D (by omega) q x] at h
  by_cases h0 : D.F x = 0
  · have h1 : (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) = 0 := by
      rw [measureReal_winsAt (by omega), h0, zero_pow (by omega)]; simp
    have := D.isProbabilityMeasure_law
    rw [h1, zero_mul, setIntegral_measure_zero]
    exact (measureReal_eq_zero_iff).1 h1
  · refine mul_left_cancel₀ (pow_ne_zero (A.card - k) h0) ?_
    rw [h]; ring

/-- For every `x`, the expectation of `Y_{k+1+q}` on the event `Y_{k+1} < x < Y_k` is
`P(Y_{k+1} < x < Y_k) restMean D (n - k) (q + 1) x`. -/
theorem setIntegral_winsAt_kth (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) (x : ℝ) :
    ∫ v in WinsAt A k x, kth A (k + 1 + q) v ∂(Measure.pi fun _ => D.law) =
      (Measure.pi fun _ : ι => D.law).real (WinsAt A k x) *
        restMean D (A.card - k) (q + 1) x := by
  rw [← setIntegral_winsAt_restMean hD hA x]
  set B : Set (Fin (k + 1) → ℝ) := {z | z ⟨k, by omega⟩ < x ∧
    ∀ h : 1 ≤ k, x < z ⟨k - 1, by omega⟩} with hB
  have hBm : MeasurableSet B := by
    refine (measurableSet_lt (measurable_pi_apply _) measurable_const).inter ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, forall_true_left]
      exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · simp only [hk, IsEmpty.forall_iff]
      exact MeasurableSet.univ
  have hiff : ∀ v : ι → ℝ, (fun l : Fin (k + 1) => kth A (l + 1) v) ∈ B ↔ v ∈ WinsAt A k x := by
    intro v
    simp only [hB, WinsAt, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h hk => ?_, fun h hk => ?_⟩
    · have := h hk; rwa [Nat.sub_add_cancel hk] at this
    · have := h hk; rwa [Nat.sub_add_cancel hk]
  have h := setIntegral_rank hD q k A Set.univ (B.indicator fun _ => 1) isLowerSet_univ
    (measurable_const.indicator hBm)
    ⟨1, fun z => by by_cases hz : z ∈ B <;> simp [hz]⟩ hA
  simp only [below_univ, Measure.restrict_univ] at h
  have e : ∀ g : (ι → ℝ) → ℝ, ∫ v in WinsAt A k x, g v ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v, B.indicator (fun _ => (1 : ℝ)) (fun l : Fin (k + 1) => kth A (l + 1) v) * g v
        ∂(Measure.pi fun _ : ι => D.law) := fun g => by
    rw [← integral_indicator (measurableSet_winsAt A k x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ WinsAt A k x
    · simp only [Set.indicator_of_mem hv, Set.indicator_of_mem ((hiff v).2 hv), one_mul]
    · simp only [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem fun h' => hv ((hiff v).1 h'), zero_mul]
  rw [e, e, h, show A.card - k - 1 = A.card - (k + 1) by omega]

/-- The conditional expectation of `g` given the event `Y_{k+1} < x < Y_k` for the values of the
rivals in `A`. -/
noncomputable def condWin (D : ValueDist) (A : Finset ι) (k : ℕ) (x : ℝ) (g : (ι → ℝ) → ℝ) : ℝ :=
  ∫ v, g v ∂(ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law) (WinsAt A k x))

theorem condWin_eq (A : Finset ι) (k : ℕ) (x : ℝ) (g : (ι → ℝ) → ℝ) :
    condWin D A k x g = ((Measure.pi fun _ : ι => D.law).real (WinsAt A k x))⁻¹ *
      ∫ v in WinsAt A k x, g v ∂(Measure.pi fun _ => D.law) := by
  rw [condWin, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

/-- `E[Y_{k+1+q} given Y_{k+1} < x < Y_k] = restMean D (n - k) (q + 1) x`. -/
theorem condWin_kth (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    condWin D A k x (kth A (k + 1 + q)) = restMean D (A.card - k) (q + 1) x := by
  rw [condWin_eq, setIntegral_winsAt_kth hD hA, inv_mul_cancel_left₀]
  exact (winsAt_pos (by omega) hx).ne'

theorem condWin_restMean (hD : Integrable (fun x => x) D.law) {A : Finset ι} {k q : ℕ}
    (hA : k + 1 + q ≤ A.card) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    condWin D A k x (fun v => restMean D (A.card - k - 1) q (kth A (k + 1) v)) =
      restMean D (A.card - k) (q + 1) x := by
  rw [condWin_eq, setIntegral_winsAt_restMean hD hA, inv_mul_cancel_left₀]
  exact (winsAt_pos (by omega) hx).ne'

/-! ### The next value given the highest ones -/

/-- **Equation (15.2) and p. 218** (Krishna), with `n = N - 1` rivals. Given `Y₁, …, Y_{k+1}`, the
probability that `Y_{k+2} < z` is `F(min(z, Y_{k+1}))^{n-k-1} / F(Y_{k+1})^{n-k-1}`; it depends on
`Y_{k+1}` only. The statement gives all integrals of bounded functions of `(Y₁, …, Y_{k+1})`. -/
theorem setIntegral_next_lt (z : ℝ) (k : ℕ) : ∀ (A : Finset ι)
    (s : Set ℝ) (G : (Fin (k + 1) → ℝ) → ℝ), IsLowerSet s → Measurable G → (∃ C, ∀ z, |G z| ≤ C) →
      k + 2 ≤ A.card →
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) *
        {v | kth A (k + 2) v < z}.indicator (fun _ => 1) v ∂(Measure.pi fun _ => D.law) =
      ∫ v in Below A s, G (fun l => kth A (l + 1) v) *
        (D.F (min z (kth A (k + 1) v)) ^ (A.card - (k + 1)) /
          D.F (kth A (k + 1) v) ^ (A.card - (k + 1))) ∂(Measure.pi fun _ => D.law) := by
  classical
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hfrac : ∀ (r : ℕ) (y : ℝ), D.F (min z y) ^ r / D.F y ^ r ∈ Set.Icc (0 : ℝ) 1 := fun r y =>
    ⟨div_nonneg (pow_nonneg (D.F_nonneg _) _) (pow_nonneg (D.F_nonneg _) _),
      div_le_one_of_le₀ (pow_le_pow_left₀ (D.F_nonneg _) (D.F_mono (min_le_right _ _)) _)
        (pow_nonneg (D.F_nonneg _) _)⟩
  have hint : ∀ (k : ℕ) (A : Finset ι) (s : Set ℝ) (G : (Fin (k + 1) → ℝ) → ℝ), Measurable G →
      (∃ C, ∀ z, |G z| ≤ C) →
      IntegrableOn (fun v => G (fun l => kth A (l + 1) v) *
        {v | kth A (k + 2) v < z}.indicator (fun _ => 1) v) (Below A s)
        (Measure.pi fun _ : ι => D.law) ∧
      IntegrableOn (fun v => G (fun l => kth A (l + 1) v) *
        (D.F (min z (kth A (k + 1) v)) ^ (A.card - (k + 1)) /
          D.F (kth A (k + 1) v) ^ (A.card - (k + 1)))) (Below A s)
        (Measure.pi fun _ : ι => D.law) := by
    intro k A s G hG ⟨C, hC⟩
    have hGm := (hG.comp (measurable_kths A (k + 1))).aestronglyMeasurable
      (μ := Measure.pi fun _ : ι => D.law)
    constructor
    · exact (((integrable_const (1 : ℝ)).indicator (measurableSet_lt (measurable_kth A _)
        measurable_const)).bdd_mul (c := C) hGm
        (Filter.Eventually.of_forall fun v => hC _)).integrableOn
    · refine (Integrable.bdd_mul (c := C) ?_ hGm
        (Filter.Eventually.of_forall fun v => hC _)).integrableOn
      refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
      · have h1 := measurable_kth A (k + 1)
        have h2 := D.F_continuous.measurable
        exact (((h2.comp (measurable_const.min h1)).pow_const _).div
          ((h2.comp h1).pow_const _)).aestronglyMeasurable
      · have := hfrac (A.card - (k + 1)) (kth A (k + 1) v)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  induction k with
  | zero =>
    intro A s G hs hG hC hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i1, i2⟩ := hint 0 A s G hG hC
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hne' : (A.erase j).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hj]; omega)
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) = fun _ => t := by
      intro w hw
      funext l
      have : (l : ℕ) = 0 := by omega
      rw [this]
      exact kth_one_update hj hw
    have e1 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          {v | kth A (0 + 2) v < z}.indicator (fun _ => (1 : ℝ)) (Function.update w j t) =
        (Below (A.erase j) (Set.Iio z)).indicator (fun _ => G fun _ => t) w := fun w hw => by
      have h1 : Function.update w j t ∈ {v | kth A (0 + 2) v < z} ↔
          w ∈ Below (A.erase j) (Set.Iio z) := by
        rw [← winsAt_zero hne']
        simp only [WinsAt, Set.mem_ofPred_eq]
        rw [kth_update le_rfl hA hj hw]
        simp
      rw [hv w hw]
      by_cases h : w ∈ Below (A.erase j) (Set.Iio z)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h1.2 h), mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (h1.1 h'), mul_zero]
    have hk1 : ∀ w ∈ Below (A.erase j) (Set.Iio t), kth A (0 + 1) (Function.update w j t) = t :=
      fun w hw => kth_one_update hj hw
    have e2 : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        G (fun l : Fin (0 + 1) => kth A (l + 1) (Function.update w j t)) *
          (D.F (min z (kth A (0 + 1) (Function.update w j t))) ^ (A.card - (0 + 1)) /
            D.F (kth A (0 + 1) (Function.update w j t)) ^ (A.card - (0 + 1))) =
        G (fun _ => t) * (D.F (min z t) ^ (A.card - (0 + 1)) / D.F t ^ (A.card - (0 + 1))) :=
      fun w hw => by simp only [hk1 w hw, hv w hw]
    have hinter : Below (A.erase j) (Set.Iio z) ∩ Below (A.erase j) (Set.Iio t) =
        Below (A.erase j) (Set.Iio (min z t)) := by
      ext w; simp only [Set.mem_inter_iff, mem_below, Set.mem_Iio, lt_min_iff]
      exact ⟨fun h l hl => ⟨h.1 l hl, h.2 l hl⟩, fun h => ⟨fun l hl => (h l hl).1,
        fun l hl => (h l hl).2⟩⟩
    simp only
    rw [setIntegral_congr_fun hmB e1, setIntegral_congr_fun hmB e2,
      integral_indicator (measurableSet_below _ measurableSet_Iio),
      Measure.restrict_restrict (measurableSet_below _ measurableSet_Iio), hinter,
      setIntegral_const, setIntegral_const, prob_below_Iio, prob_below_Iio,
      Finset.card_erase_of_mem hj, smul_eq_mul, smul_eq_mul]
    change _ = D.F t ^ (A.card - 1) *
      (G (fun _ => t) * (D.F (min z t) ^ (A.card - 1) / D.F t ^ (A.card - 1)))
    by_cases h0 : D.F t = 0
    · have h1 : D.F (min z t) = 0 := le_antisymm
        ((D.F_mono (min_le_right z t)).trans_eq h0) (D.F_nonneg _)
      rw [h0, h1, zero_pow (by omega)]; simp
    · have := pow_ne_zero (A.card - 1) h0
      field_simp
  | succ k ih =>
    intro A s G hs hG hC hA
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i1, i2⟩ := hint (k + 1) A s G hG hC
    rw [setIntegral_below hne hs i1, setIntegral_below hne hs i2]
    refine Finset.sum_congr rfl fun j hj => integral_congr_ae (Filter.Eventually.of_forall
      fun t => ?_)
    have hmB := measurableSet_below (A.erase j) (measurableSet_Iio (a := t))
    have hc := Finset.card_erase_of_mem hj
    have hv : ∀ w ∈ Below (A.erase j) (Set.Iio t),
        (fun l : Fin (k + 1 + 1) => kth A (l + 1) (Function.update w j t)) =
          Fin.cons t fun l : Fin (k + 1) => kth (A.erase j) (l + 1) w := by
      intro w hw
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.val_zero, zero_add, Fin.cons_zero]
        exact kth_one_update hj hw
      · simp only [Fin.val_succ, Fin.cons_succ]
        exact kth_update (by omega) (by omega) hj hw
    have hcons : Measurable fun z : Fin (k + 1) → ℝ => (Fin.cons t z : Fin (k + 1 + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun l => ?_
      refine Fin.cases ?_ (fun l => ?_) l
      · simp only [Fin.cons_zero]; exact measurable_const
      · simp only [Fin.cons_succ]; exact measurable_pi_apply l
    obtain ⟨C, hC⟩ := hC
    have h := ih (A.erase j) (Set.Iio t) (fun z => G (Fin.cons t z)) (isLowerSet_Iio t)
      (hG.comp hcons) ⟨C, fun z => hC _⟩ (by omega)
    simp only
    rw [setIntegral_congr_fun hmB (g := fun w => G (Fin.cons t fun l : Fin (k + 1) =>
        kth (A.erase j) (l + 1) w) *
          {v | kth (A.erase j) (k + 2) v < z}.indicator (fun _ => 1) w) fun w hw => by
          simp only [hv w hw, Set.indicator, Set.mem_ofPred_eq]
          rw [show k + 1 + 2 = k + 2 + 1 by omega, kth_update (by omega) (by omega) hj hw],
      h]
    refine setIntegral_congr_fun hmB fun w hw => ?_
    simp only [hv w hw]
    rw [kth_update (by omega) (by omega) hj hw, hc,
      show A.card - 1 - (k + 1) = A.card - (k + 1 + 1) by omega]

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The equilibrium strategies of sequential auctions

Krishna, *Auction Theory*, pp. 213-224: equations (15.1)-(15.6), (15.9)-(15.11) and Propositions
15.1-15.3.

`Y_k` is the `k`-th highest value of the `N - 1` rivals of a bidder, `kth (univ.erase i) k`. Periods
are counted from `0`, so `firstBid D N K k` is the book's `β^I_{k+1}`; the conditional expectation
`condWin D A k x g` is `E[g given Y_{k+1} < x < Y_k]`. It is an elementary conditional expectation,
which needs an event of positive probability; the formulas therefore hold for `0 < x < ω`. The bid
functions are defined and continuous on all of `[0, ω]` and the equilibrium statements hold there.

The propositions say that no plan whatsoever, contingent on the announced prices in any way, does
better than the equilibrium strategy, for every value in `[0, ω]`. Optimality after every history of
prices is in `firstStrategy_sequentially_optimal` and `secondStrategy_sequentially_optimal`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

theorem card_rivals (i : ι) : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-! ### The bids as conditional expectations -/

/-- **Equation (15.10)** (Krishna, p. 219): `β_{k+1}(x) = E[Y_K given Y_{k+1} < x < Y_k]`, for every
auction `k + 1 ≤ K` and every `x` in `(0, ω)`. -/
theorem equation_15_10 (hD : Integrable (fun x => x) D.law) {K k : ℕ} (hK : K < Fintype.card ι)
    (hk : k < K) (i : ι) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) K k x =
      condWin D (Finset.univ.erase i) k x (kth (Finset.univ.erase i) K) := by
  have hc := card_rivals i
  have h := condWin_kth (A := Finset.univ.erase i) (k := k) (q := K - k - 1) hD (by omega) hx
  rw [show k + 1 + (K - k - 1) = K by omega, hc, show K - k - 1 + 1 = K - k by omega] at h
  exact h.symm

/-- **Equation (15.9)** (Krishna, p. 218), last line:
`β_{k+1}(x) = E[β_{k+2}(Y_{k+1}) given Y_{k+1} < x < Y_k]`. -/
theorem equation_15_9 (hD : Integrable (fun x => x) D.law) {K k : ℕ} (hK : K < Fintype.card ι)
    (hk : k < K) (i : ι) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) K k x = condWin D (Finset.univ.erase i) k x
      (fun v => firstBid D (Fintype.card ι) K (k + 1) (kth (Finset.univ.erase i) (k + 1) v)) := by
  have hc := card_rivals i
  have h := condWin_restMean (A := Finset.univ.erase i) (k := k) (q := K - (k + 1)) hD
    (by omega) hx
  rw [hc, show K - (k + 1) + 1 = K - k by omega,
    show Fintype.card ι - 1 - k - 1 = Fintype.card ι - 1 - (k + 1) by omega] at h
  exact h.symm

/-- **Equation (15.9)** (Krishna, p. 218), first two lines: `β_{k+1}(x)` is
`F(x)^{-(N-k-1)} ∫₀ˣ β_{k+2}(y) dF(y)^{N-k-1}`, the expectation of `β_{k+2}` at the highest of
`N - k - 1` draws given that it is below `x`. -/
theorem equation_15_9_integral (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) (x : ℝ) :
    firstBid D N K k x = 1 / D.F x ^ (N - 1 - k) * ∫ y in (0 : ℝ)..x,
      firstBid D N K (k + 1) y * ((N - 1 - k : ℕ) * D.F y ^ (N - 1 - k - 1) * D.f y) := by
  have h := restMean_succ_eq D (show 1 ≤ N - 1 - k by omega) (K - (k + 1))
  rw [show K - (k + 1) + 1 = K - k by omega] at h
  rw [firstBid, h, ValueDist.condBelow, highestDist_F,
    show N - 1 - k - 1 = N - 1 - (k + 1) by omega]
  rfl

/-- **Equation (15.6)** (Krishna, p. 217): in the last auction
`β_K(x) = E[Y_K given Y_K < x < Y_{K-1}]`. -/
theorem equation_15_6 (hD : Integrable (fun x => x) D.law) {K : ℕ} (hK : K + 1 < Fintype.card ι)
    (i : ι) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) (K + 1) K x =
      condWin D (Finset.univ.erase i) K x (kth (Finset.univ.erase i) (K + 1)) :=
  equation_15_10 hD hK (Nat.lt_succ_self K) i hx

/-- **Equation (15.3)** (Krishna, p. 215): with two objects, the bid `β₂(x)` in the second auction
is `F(x)^{-(N-2)} ∫₀ˣ y dF(y)^{N-2}`, the expectation of the highest of `N - 2` draws given that it
is below `x`, and it is `E[Y₂ given Y₂ < x < Y₁]`. -/
theorem equation_15_3 (hD : Integrable (fun x => x) D.law) (hN : 2 < Fintype.card ι) (i : ι)
    {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) 2 1 x = 1 / D.F x ^ (Fintype.card ι - 2) * ∫ y in (0 : ℝ)..x,
        y * ((Fintype.card ι - 2 : ℕ) * D.F y ^ (Fintype.card ι - 3) * D.f y) ∧
    firstBid D (Fintype.card ι) 2 1 x =
      (highestDist D (Fintype.card ι - 2) (by omega)).condMeanBelow x ∧
    firstBid D (Fintype.card ι) 2 1 x =
      condWin D (Finset.univ.erase i) 1 x (kth (Finset.univ.erase i) 2) := by
  have h := equation_15_9_integral D hN (show 1 < 2 by omega) x
  simp only [show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega,
    show Fintype.card ι - 2 - 1 = Fintype.card ι - 3 by omega] at h
  have h2 : ∀ y, firstBid D (Fintype.card ι) 2 (1 + 1) y = y := fun y => by simp [firstBid]
  simp only [h2] at h
  refine ⟨h, ?_, equation_15_10 hD hN (by omega) i hx⟩
  rw [h, ValueDist.condMeanBelow, highestDist_F]
  rfl

/-- **Equation (15.5)** (Krishna, p. 217): with two objects, the bid `β₁(x)` in the first auction is
`F₁(x)^{-1} ∫₀ˣ β₂(y) f₁(y) dy`, where `F₁ = F^{N-1}` is the distribution of `Y₁`; it is
`E[β₂(Y₁) given Y₁ < x]` and `E[Y₂ given Y₁ < x]`. -/
theorem equation_15_5 (hD : Integrable (fun x => x) D.law) (hN : 2 < Fintype.card ι) (i : ι)
    {x : ℝ} (hx : x ∈ openSupport D.ω) :
    firstBid D (Fintype.card ι) 2 0 x = 1 / D.F x ^ (Fintype.card ι - 1) * ∫ y in (0 : ℝ)..x,
        firstBid D (Fintype.card ι) 2 1 y * highestPDF D (Fintype.card ι - 1) y ∧
    firstBid D (Fintype.card ι) 2 0 x = condWin D (Finset.univ.erase i) 0 x
      (fun v => firstBid D (Fintype.card ι) 2 1 (kth (Finset.univ.erase i) 1 v)) ∧
    firstBid D (Fintype.card ι) 2 0 x =
      condWin D (Finset.univ.erase i) 0 x (kth (Finset.univ.erase i) 2) :=
  ⟨equation_15_9_integral D hN (by omega) x, equation_15_9 hD hN (by omega) i hx,
    equation_15_10 hD hN (by omega) i hx⟩

omit [Fintype ι] [DecidableEq ι] in
/-- `E[g given Y₁ < x]`: for `k = 0` the conditioning event of `condWin` is `Y₁ < x`. -/
theorem winsAt_first {A : Finset ι} (x : ℝ) :
    (WinsAt A 0 x : Set (ι → ℝ)) = {v | kth A 1 v < x} := by
  ext v; simp [WinsAt]

/-- **Equation (15.2)** (Krishna, p. 215), and the corresponding formula on p. 218. For `k + 1`
earlier winners among the rivals, the conditional distribution function of `Y_{k+2}` given
`(Y₁, …, Y_{k+1})` is `z ↦ F(z)^{N-k-2} / F(Y_{k+1})^{N-k-2}` for `z ≤ Y_{k+1}`, in the sense that
both have the same integral against every bounded measurable function of `(Y₁, …, Y_{k+1})`. It is
the probability that the highest of `N - k - 2` draws is below `z`, given that it is below
`Y_{k+1}`. -/
theorem equation_15_2 (i : ι) {k : ℕ} (hk : k + 2 < Fintype.card ι) (z : ℝ)
    {G : (Fin (k + 1) → ℝ) → ℝ} (hG : Measurable G) (hGb : ∃ C, ∀ u, |G u| ≤ C) :
    ∫ v, G (fun l => kth (Finset.univ.erase i) (l + 1) v) *
        {v | kth (Finset.univ.erase i) (k + 2) v < z}.indicator (fun _ => 1) v
        ∂(Measure.pi fun _ : ι => D.law) =
      ∫ v, G (fun l => kth (Finset.univ.erase i) (l + 1) v) *
        (D.F (min z (kth (Finset.univ.erase i) (k + 1) v)) ^ (Fintype.card ι - k - 2) /
          D.F (kth (Finset.univ.erase i) (k + 1) v) ^ (Fintype.card ι - k - 2))
        ∂(Measure.pi fun _ : ι => D.law) := by
  have hc := card_rivals i
  have h := setIntegral_next_lt (D := D) z k (Finset.univ.erase i) Set.univ G isLowerSet_univ hG hGb
    (by omega)
  simp only [below_univ, Measure.restrict_univ, hc] at h
  rwa [show Fintype.card ι - 1 - (k + 1) = Fintype.card ι - k - 2 by omega] at h

omit [DecidableEq ι] in
/-- **Equation (15.2)** (Krishna, p. 215), right-hand side: the probability that all draws in `B`
are below `z`, given that all are below `y`, is `F(z)^n / F(y)^n` for `z ≤ y`. -/
theorem equation_15_2_highest (B : Finset ι) {z y : ℝ} (hzy : z ≤ y) :
    (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law) (Below B (Set.Iio y))).real
      (Below B (Set.Iio z)) = D.F z ^ B.card / D.F y ^ B.card := by
  have := D.isProbabilityMeasure_law
  have hsub : Below B (Set.Iio z) ⊆ Below B (Set.Iio y) := fun v hv j hj =>
    lt_of_lt_of_le (hv j hj) hzy
  rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_below B measurableSet_Iio),
    Set.inter_eq_right.2 hsub, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, prob_below_Iio, prob_below_Iio, div_eq_inv_mul]

/-! ### The differential equations -/

theorem hasDerivAt_primitive (D : ValueDist) {g : ℝ → ℝ} (hg : Continuous g) {r : ℕ} {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, g y * (r * D.F y ^ (r - 1) * D.f y))
      (g x * (r * D.F x ^ (r - 1) * D.f x)) x := by
  have hg' : Continuous fun y => g y * (r * D.F y ^ (r - 1)) :=
    hg.mul (continuous_const.mul (D.F_continuous.pow _))
  have hi : IntervalIntegrable (fun y => g y * (r * D.F y ^ (r - 1) * D.f y)) volume 0 x := by
    refine ((D.f_int.intervalIntegrable (a := 0) (b := x)).continuousOn_mul
      hg'.continuousOn).congr fun y _ => ?_
    ring
  have hc : ContinuousOn (fun y => g y * (r * D.F y ^ (r - 1) * D.f y)) (openSupport D.ω) :=
    hg.continuousOn.mul ((continuous_const.mul (D.F_continuous.pow _)).continuousOn.mul D.f_cont)
  have hnh := (isOpen_openSupport D.ω).mem_nhds hx
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) x hx) (hc.continuousAt hnh)

/-- The equation in product form (Krishna, pp. 215, 216):
`(F(x)^{N-k-1} β_{k+1}(x))' = (N - k - 1) F(x)^{N-k-2} f(x) β_{k+2}(x)`. -/
theorem claim_15_ode_product (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (fun x => D.F x ^ (N - 1 - k) * firstBid D N K k x)
      ((N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x * firstBid D N K (k + 1) x) x := by
  have h := hasDerivAt_primitive D (isBidFunction_firstBid D hK (k + 1)).cont (r := N - 1 - k) hx
  rw [mul_comm]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with y hy
  rw [equation_15_9_integral D hK hk y, ← mul_assoc, mul_one_div_cancel, one_mul]
  exact pow_ne_zero _ (D.F_pos hy.1).ne'

/-- **The differential equation for the bids** (Krishna, pp. 216, 218):
`β_{k+1}'(x) = ((N - k - 1) f(x) / F(x)) (β_{k+2}(x) - β_{k+1}(x))` on `(0, ω)`. -/
theorem claim_15_ode (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstBid D N K k) ((N - 1 - k : ℕ) * D.f x / D.F x *
      (firstBid D N K (k + 1) x - firstBid D N K k x)) x := by
  have hF := D.F_pos hx.1
  have h1 := claim_15_ode_product D hK hk hx
  have h2 := (D.hasDerivAt_F hx).pow (N - 1 - k)
  have h := h1.div h2 (pow_ne_zero _ hF.ne')
  have he : (fun x => D.F x ^ (N - 1 - k) * firstBid D N K k x) / (D.F ^ (N - 1 - k)) =ᶠ[nhds x]
      firstBid D N K k := by
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with y hy
    simp only [Pi.div_apply, Pi.pow_apply]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (D.F_pos hy.1).ne')
  refine (h.congr_of_eventuallyEq he.symm).congr_deriv ?_
  obtain ⟨r, hr⟩ : ∃ r, N - 1 - k = r + 1 := ⟨N - 1 - k - 1, by omega⟩
  simp only [Pi.pow_apply, hr, Nat.add_sub_cancel]
  field_simp
  ring

/-- The first factor of the differential equation is the ratio of the conditional density and
distribution function of `Y_{k+1}` given `Y_k = y` (Krishna, pp. 214-215, 218). -/
theorem claim_15_ratio (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hx : x ∈ openSupport D.ω)
    (hy : 0 < y) :
    HasDerivAt (fun z => D.F z ^ r / D.F y ^ r) (r * D.F x ^ (r - 1) * D.f x / D.F y ^ r) x ∧
    r * D.F x ^ (r - 1) * D.f x / D.F y ^ r / (D.F x ^ r / D.F y ^ r) = r * D.f x / D.F x := by
  have hF := (D.F_pos hx.1).ne'
  have hF' := (D.F_pos hy).ne'
  refine ⟨((D.hasDerivAt_F hx).pow r).div_const _, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- **Equation (15.1)** (Krishna, p. 214): the bid in the second of two auctions solves
`β₂'(x) = (f₂(x given Y₁ = y₁) / F₂(x given Y₁ = y₁)) (x - β₂(x))` with `β₂(0) = 0`, for every
`y₁`; here `F₂(x given Y₁ = y₁) = F(x)^{N-2} / F(y₁)^{N-2}`, by (15.2). -/
theorem equation_15_1 (D : ValueDist) {N : ℕ} (hN : 2 < N) {x y₁ : ℝ} (hx : x ∈ openSupport D.ω)
    (hy : 0 < y₁) :
    HasDerivAt (firstBid D N 2 1) (((N - 2 : ℕ) * D.F x ^ (N - 2 - 1) * D.f x / D.F y₁ ^ (N - 2)) /
      (D.F x ^ (N - 2) / D.F y₁ ^ (N - 2)) * (x - firstBid D N 2 1 x)) x ∧
    firstBid D N 2 1 0 = 0 := by
  refine ⟨?_, (isBidFunction_firstBid D hN 1).zero⟩
  have h := claim_15_ode D hN (show 1 < 2 by omega) hx
  rw [(claim_15_ratio D (show 1 ≤ N - 2 by omega) hx hy).2]
  have h2 : firstBid D N 2 (1 + 1) x = x := by simp [firstBid]
  rwa [h2, show N - 1 - 1 = N - 2 by omega] at h

/-- **Equation (15.4)** (Krishna, p. 216): the bid in the first of two auctions solves
`β₁'(x) = (f₁(x) / F₁(x)) (β₂(x) - β₁(x))` with `β₁(0) = 0`, where `F₁ = F^{N-1}` and `f₁` are the
distribution function and density of `Y₁`. -/
theorem equation_15_4 (D : ValueDist) {N : ℕ} (hN : 2 < N) {x : ℝ} (hx : x ∈ openSupport D.ω) :
    HasDerivAt (firstBid D N 2 0) (highestPDF D (N - 1) x / D.F x ^ (N - 1) *
      (firstBid D N 2 1 x - firstBid D N 2 0 x)) x ∧ firstBid D N 2 0 0 = 0 := by
  refine ⟨?_, (isBidFunction_firstBid D hN 0).zero⟩
  have h := claim_15_ode D hN (show 0 < 2 by omega) hx
  refine h.congr_deriv ?_
  have hF := (D.F_pos hx.1).ne'
  obtain ⟨m, hm⟩ : ∃ m, N - 1 = m + 1 := ⟨N - 1 - 1, by omega⟩
  simp only [highestPDF, Nat.sub_zero, hm, Nat.add_sub_cancel, zero_add]
  field_simp
  ring

/-- **Uniqueness of the solution** (Krishna, pp. 214-218). For every continuous `g`, a function `b`
that is continuous at `0` with `b(0) = 0` and solves `b' = (r f / F) (g - b)` on `(0, ω)` is
determined there. With `equation_15_1`, `equation_15_4` and `claim_15_ode` this shows that the
first-order conditions with the boundary conditions have no other solutions than the bids. -/
theorem claim_15_ode_unique (D : ValueDist) {r : ℕ} (hr : 1 ≤ r) {g b c : ℝ → ℝ}
    (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hbc : ContinuousWithinAt b (Set.Ici 0) 0)
    (hcc : ContinuousWithinAt c (Set.Ici 0) 0)
    (hb : ∀ x ∈ openSupport D.ω, HasDerivAt b (r * D.f x / D.F x * (g x - b x)) x)
    (hc : ∀ x ∈ openSupport D.ω, HasDerivAt c (r * D.f x / D.F x * (g x - c x)) x) :
    ∀ x ∈ openSupport D.ω, b x = c x := by
  set h : ℝ → ℝ := fun x => D.F x ^ r * (b x - c x) with hh
  have hd : ∀ x ∈ openSupport D.ω, HasDerivAt h 0 x := fun x hx => by
    have hF := (D.F_pos hx.1).ne'
    refine (((D.hasDerivAt_F hx).pow r).mul ((hb x hx).sub (hc x hx))).congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Pi.pow_apply, Pi.sub_apply, Nat.add_sub_cancel]
    field_simp
    ring
  have hconst : ∀ x ∈ openSupport D.ω, ∀ y ∈ openSupport D.ω, h x = h y := fun x hx y hy =>
    (isOpen_openSupport D.ω).is_const_of_deriv_eq_zero (openSupport_convex D.ω).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hx hy
  have hlim : Filter.Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : ContinuousWithinAt h (Set.Ici 0) 0 :=
      (D.F_continuous.continuousWithinAt.pow r).mul (hbc.sub hcc)
    have h2 := h1.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have h3 : h 0 = 0 := by simp [hh, hb0, hc0]
    rwa [h3] at h2
  intro x hx
  have hx0 : h x = 0 := by
    refine tendsto_nhds_unique ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hconst x hx y ⟨hy.1, (EReal.coe_lt_coe_iff.2 hy.2).trans hx.2⟩
  have hF := pow_pos (D.F_pos hx.1) r
  have : b x - c x = 0 := by
    rcases mul_eq_zero.1 hx0 with h' | h'
    · exact absurd h' hF.ne'
    · exact h'
  linarith

/-! ### The two formats -/

omit [DecidableEq ι] in
/-- **Equation (15.11)** (Krishna, p. 222): `β^II_{k+1}(x) = β^I_{k+2}(x)`, and this is the only
continuous solution. If a continuous function `b` gives in auction `k + 1` of the second-price
format, for every `x`, the same expected payment as `β^I_{k+2}`, that is
`E[b(Y_{k+1}); Y_{k+1} < x < Y_k] = E[β^I_{k+2}(Y_{k+1}); Y_{k+1} < x < Y_k]`, then `b = β^I_{k+2}`
on `(0, ω)`. -/
theorem equation_15_11_unique {g b : ℝ → ℝ} (hg : Continuous g) (hb : Continuous b)
    (hgi : Integrable g D.law) (hbi : Integrable b D.law) {A : Finset ι} {k : ℕ}
    (hA : k + 1 ≤ A.card)
    (h : ∀ x ∈ openSupport D.ω, ∫ v in WinsAt A k x, b (kth A (k + 1) v)
      ∂(Measure.pi fun _ => D.law) = ∫ v in WinsAt A k x, g (kth A (k + 1) v)
      ∂(Measure.pi fun _ => D.law)) : ∀ x ∈ openSupport D.ω, b x = g x := by
  have hprim : ∀ {φ : ℝ → ℝ} {x : ℝ}, x ∈ openSupport D.ω →
      ∫ u in Set.Iio x, (A.card - k : ℕ) * D.F u ^ (A.card - k - 1) * φ u ∂D.law =
      ∫ y in (0 : ℝ)..x, φ y * ((A.card - k : ℕ) * D.F y ^ (A.card - k - 1) * D.f y) := by
    intro φ x hx
    rw [D.setIntegral_law_Iio _ hx.1.le]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring
  have heq : ∀ x ∈ openSupport D.ω,
      ∫ y in (0 : ℝ)..x, b y * ((A.card - k : ℕ) * D.F y ^ (A.card - k - 1) * D.f y) =
      ∫ y in (0 : ℝ)..x, g y * ((A.card - k : ℕ) * D.F y ^ (A.card - k - 1) * D.f y) := by
    intro x hx
    have h1 := setIntegral_winsAt hbi hb.measurable x hA
    have h2 := setIntegral_winsAt hgi hg.measurable x hA
    rw [h x hx, h2] at h1
    rw [← hprim hx, ← hprim hx]
    exact (mul_left_cancel₀ (winsAt_pos hA hx).ne' h1).symm
  intro x hx
  have h1 := hasDerivAt_primitive D hb (r := A.card - k) hx
  have h2 := hasDerivAt_primitive D hg (r := A.card - k) hx
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [(isOpen_openSupport D.ω).mem_nhds hx] with y hy using heq y hy))
  have hpos : (0 : ℝ) < (A.card - k : ℕ) * D.F x ^ (A.card - k - 1) * D.f x :=
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < A.card - k)) (pow_pos (D.F_pos hx.1) _))
      (D.f_pos_of_mem hx)
  exact mul_right_cancel₀ hpos.ne' h3

/-- **p. 219** (Krishna): a bidder who fails to win bids more in the next auction,
`β_{k+2}(x) > β_{k+1}(x)`, for `x > 0`. -/
theorem claim_15_bids_increase (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : 0 < x) : firstBid D N K k x < firstBid D N K (k + 1) x :=
  (firstBid_mem_Ioo D hK hk hx).2

/-- **p. 224** (Krishna): in every auction the bid in the second-price format exceeds the bid in the
first-price format, `β^II_{k+1}(x) > β^I_{k+1}(x)`, for `x > 0`. -/
theorem claim_15_second_higher (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ}
    (hx : 0 < x) : firstBid D N K k x < secondBid D N K k x := by
  rw [secondBid_eq_firstBid]
  exact claim_15_bids_increase D hK hk hx

/-- Both comparisons are printed without a restriction on `x`; at `x = 0` all bids are `0`. -/
theorem claim_15_bids_printed_false (D : ValueDist) {N K : ℕ} (hK : K < N) (k : ℕ) :
    ¬ firstBid D N K k 0 < firstBid D N K (k + 1) 0 ∧
      ¬ firstBid D N K k 0 < secondBid D N K k 0 := by
  rw [(isBidFunction_firstBid D hK k).zero, (isBidFunction_firstBid D hK (k + 1)).zero,
    (isBidFunction_secondBid D hK k).zero]
  exact ⟨lt_irrefl _, lt_irrefl _⟩

/-! ### The propositions -/

/-- As long as no announced price reveals a value below `x`, the strategy of the first-price format
bids `β_{k+1}(x)` after `k` auctions: the announced prices do not matter (Krishna, pp. 215-218). -/
theorem firstStrategy_apply {N K : ℕ} {x : ℝ} {h : List ℝ}
    (hx : x ∈ lowerBounds (revealed (firstBid D N K) D.ω h)) :
    firstStrategy D N K x h = firstBid D N K h.length x := cappedStrategy_eq hx

/-- After the prices that the others' strategies announce for winners with values `y₀, …, y_{k-1}`
at least `x`, the bid is `β_{k+1}(x)`, whatever these values are. -/
theorem firstStrategy_on_path {N K k : ℕ} (hK : K < N) {x : ℝ} {y : Fin k → ℝ}
    (hy : ∀ l, y l ∈ closedSupport D.ω) (hxy : ∀ l, x ≤ y l) :
    firstStrategy D N K x (List.ofFn fun l : Fin k => firstBid D N K l (y l)) =
      firstBid D N K k x := by
  rw [firstStrategy_apply, List.length_ofFn]
  rintro t ⟨ht, l, hl⟩
  rw [List.getElem?_ofFn] at hl
  by_cases hlk : l < k
  · rw [dite_eq_left hlk, Option.some.injEq] at hl
    rw [← (isBidFunction_firstBid D hK l).strict.injOn (hy ⟨l, hlk⟩) ht hl]
    exact hxy _
  · rw [dite_eq_right hlk] at hl
    exact absurd hl (by simp)

/-- **The complete second-period strategy** (Krishna, p. 215): after the price that reveals the
value `y₁` of the winner, bid `β₂(x)` if `x ≤ y₁` and `β₂(y₁)` if `x > y₁`. -/
theorem claim_15_second_period {N : ℕ} (hN : 2 < N) {x y₁ : ℝ} (hy : y₁ ∈ closedSupport D.ω) :
    firstStrategy D N 2 x [firstBid D N 2 0 y₁] = firstBid D N 2 1 (min x y₁) := by
  have hr : revealed (firstBid D N 2) D.ω [firstBid D N 2 0 y₁] = {y₁} := by
    ext t
    simp only [revealed, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, k, hk⟩
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact ((isBidFunction_firstBid D hN 0).strict.injOn hy ht hk).symm
      · simp at hk
    · rintro rfl
      exact ⟨hy, 0, by simp⟩
  rw [firstStrategy, cappedStrategy, cap, hr]
  simp only [List.length_singleton]
  congr 1
  exact csInf_pair x y₁

/-- **Proposition 15.1** (Krishna, p. 217). Two objects are sold in sequential first-price auctions
to `N ≥ 3` bidders with single-unit demand, whose values are independent draws from a distribution
with finite mean. The strategies `β₁(x) = E[Y₂ given Y₁ < x]` in the first auction and
`β₂(x) = E[Y₂ given Y₂ < x < Y₁]` in the second one are a symmetric equilibrium, against all plans
for both auctions. In the second auction the bid is `β₂(x)` after every price that does not reveal a
value `y₁ < x` of the winner; after such a price it is `β₂(y₁)` (`claim_15_second_period`). -/
theorem proposition_15_1 (hD : Integrable (fun x => x) D.law) (hN : 2 < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) D 2 (firstStrategy D (Fintype.card ι) 2) ∧
    (∀ (i : ι), ∀ x ∈ openSupport D.ω, firstStrategy D (Fintype.card ι) 2 x [] =
      condWin D (Finset.univ.erase i) 0 x (kth (Finset.univ.erase i) 2)) ∧
    ∀ (i : ι), ∀ x ∈ openSupport D.ω, ∀ y₁ ∈ closedSupport D.ω, x ≤ y₁ →
      firstStrategy D (Fintype.card ι) 2 x [firstBid D (Fintype.card ι) 2 0 y₁] =
        condWin D (Finset.univ.erase i) 1 x (kth (Finset.univ.erase i) 2) := by
  refine ⟨firstStrategy_isSymmetricEq hD (by omega) hN, fun i x hx => ?_,
    fun i x hx y hy hxy => ?_⟩
  · rw [firstStrategy_apply (by simp [revealed]), ← equation_15_10 hD hN (by omega) i hx]
    rfl
  · rw [claim_15_second_period hN hy, min_eq_left hxy,
      ← equation_15_10 hD hN (by omega) i hx]

/-- **Proposition 15.2** (Krishna, p. 219). `K` objects are sold in sequential first-price auctions
to `N > K` bidders with single-unit demand, whose values are independent draws from a distribution
with finite mean. The strategy that bids `β_{k+1}(x) = E[Y_K given Y_{k+1} < x < Y_k]` in auction
`k + 1`, whatever values of at least `x` the announced prices have revealed, is a symmetric
equilibrium, against all plans for the `K` auctions. -/
theorem proposition_15_2 (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) D K (firstStrategy D (Fintype.card ι) K) ∧
    ∀ (i : ι), ∀ x ∈ openSupport D.ω, ∀ h : List ℝ, h.length < K →
      x ∈ lowerBounds (revealed (firstBid D (Fintype.card ι) K) D.ω h) →
      firstStrategy D (Fintype.card ι) K x h =
        condWin D (Finset.univ.erase i) h.length x (kth (Finset.univ.erase i) K) :=
  ⟨firstStrategy_isSymmetricEq hD h1 hK, fun i x hx h hh hr => by
    rw [firstStrategy_apply hr, ← equation_15_10 hD hK hh i hx]⟩

/-- **Proposition 15.3** (Krishna, p. 223). `K` objects are sold in sequential second-price auctions
to `N > K` bidders with single-unit demand, whose values are independent draws from a distribution
with finite mean. The strategy that bids the value in the last auction and
`β^II_{k+1}(x) = β^I_{k+2}(x)` in auction `k + 1 < K`, after all announced prices, is a symmetric
equilibrium, against all plans for the `K` auctions. -/
theorem proposition_15_3 (hD : Integrable (fun x => x) D.law) {K : ℕ} (h1 : 1 ≤ K)
    (hK : K < Fintype.card ι) :
    IsSymmetricEq (secondRule ι) D K (secondStrategy D (Fintype.card ι) K) ∧
    (∀ x, ∀ h : List ℝ, h.length + 1 = K → secondStrategy D (Fintype.card ι) K x h = x) ∧
    ∀ x, ∀ h : List ℝ, h.length + 1 < K →
      secondStrategy D (Fintype.card ι) K x h = firstBid D (Fintype.card ι) K (h.length + 1) x :=
  ⟨secondStrategy_isSymmetricEq hD h1 hK, fun x _ hh => secondBid_last D _ hh.ge x,
    fun x _ _ => congrFun (secondBid_eq_firstBid D _ K _) x⟩

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two units: the payoffs and the first-order conditions

Krishna, *Auction Theory*, §15.1.1 (pp. 214-217). Two objects are sold by sequential first-price
auctions. The others follow arbitrary increasing bid functions `b 0` in the first and `b 1` in the
second auction (`cappedStrategy b`), and the payoffs are computed in the game itself.

* `claim_15_last_payoff`: the payoff `F(z)^{N-2}/F(y₁)^{N-2} (x - β₂(z))` of the second auction;
  `claim_15_overbid`: bids above `β₂(y₁)` are never better.
* `claim_15_deviation_high`, `claim_15_deviation_low`: the payoff of bidding `β₁(z)` in the first
  auction and following `β₂` in the second one, for `z ≥ x` and for `z < x`.
* `claim_15_focs`: the two first-order conditions.
* `claim_15_second_necessary`, `claim_15_first_necessary`: differentiable increasing equilibrium
  bids satisfy (15.1) and (15.4), so they are the bids of Proposition 15.1.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist} {b : ℕ → ℝ → ℝ}

/-! ### The last auction -/

/-- The last auction after the record `r`: against rivals whose values are below everything that has
been revealed, the bid `b(u)` wins if all their values are below `u`. -/
theorem last_auction {ω : EReal} (hb : ∀ k, StrictMonoOn (b k) (closedSupport ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {a : List ℝ → ℝ} {u : ℝ} (hu : u ∈ closedSupport ω)
    (ha : a (announced r) = b r.length u) (x : ℝ) {w : ι → ℝ}
    (hw : w ∈ Below ((active r).erase i) (lowerBounds (revealed b ω (announced r))))
    (hwω : ∀ l, w l ∈ closedSupport ω) (hwu : ∀ l, w l ≠ u) :
    expect (firstRule ι) (plansAt (cappedStrategy b ω) i a w) (profit i x) 1 r =
      (Below ((active r).erase i) (Set.Iio u)).indicator (fun _ => x - b r.length u) w := by
  have hbid : ∀ l ∈ (active r).erase i, plansAt (cappedStrategy b ω) i a w l (announced r) =
      b r.length (w l) := fun l hl => by
    rw [plansAt_of_ne _ _ _ (Finset.mem_erase.1 hl).1, cappedStrategy_eq (hw l hl),
      length_announced]
  by_cases h : w ∈ Below ((active r).erase i) (Set.Iio u)
  · rw [Set.indicator_of_mem h, expect_succ_of_lt hi fun j hj hji => ?_]
    · rw [expect_profit_win x hi (Finset.card_pos.2 ⟨i, hi⟩), firstRule, plansAt_self, ha]
    · have hj' := Finset.mem_erase.2 ⟨hji, hj⟩
      rw [hbid j hj', plansAt_self, ha]
      exact hb _ (hwω j) hu (h j hj')
  · rw [Set.indicator_of_notMem h, expect_succ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l hl => ?_)
    have hli : l ≠ i := by
      rintro rfl
      refine h fun j hj => ?_
      have h1 := (mem_topBidders.1 hl).2 j (Finset.mem_of_mem_erase hj)
      rw [hbid j hj, plansAt_self, ha] at h1
      exact lt_of_le_of_ne (not_lt.1 fun h' => absurd (hb _ hu (hwω j) h') h1.not_gt) (hwu j)
    rw [expect_zero, profit_append, profit_of_mem_active hi]
    simp [hli]

omit [DecidableEq ι] in
theorem ae_ne (D : ValueDist) (u : ℝ) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law), ∀ l, v l ≠ u := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  exact ae_all_iff.2 fun l => (measurePreserving_eval (fun _ : ι => D.law)
    l).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) u))

theorem setIntegral_last_auction (hb : ∀ k, StrictMonoOn (b k) (closedSupport D.ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {a : List ℝ → ℝ} {u : ℝ} (hu : u ∈ closedSupport D.ω)
    (ha : a (announced r) = b r.length u) (x : ℝ) {s : Set ℝ} (hsm : MeasurableSet s)
    (hs : s ⊆ lowerBounds (revealed b D.ω (announced r))) (hus : Set.Iio u ⊆ s) :
    ∫ w in Below ((active r).erase i) s, expect (firstRule ι)
      (plansAt (cappedStrategy b D.ω) i a w) (profit i x) 1 r ∂(Measure.pi fun _ => D.law) =
      D.F u ^ ((active r).erase i).card * (x - b r.length u) := by
  have hm := measurableSet_below ((active r).erase i) hsm
  have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law), w ∈ Below ((active r).erase i) s →
      expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i a w) (profit i x) 1 r =
        (Below ((active r).erase i) (Set.Iio u)).indicator (fun _ => x - b r.length u) w := by
    filter_upwards [ae_ne (ι := ι) D u, ae_mem_support (ι := ι) D] with w h1 h2 hw
    exact last_auction hb hi hu ha x (fun l hl => hs (hw l hl))
      (fun l => openSupport_subset_closedSupport _ (h2 l)) h1
  have hsub : Below ((active r).erase i) (Set.Iio u) ⊆ Below ((active r).erase i) s :=
    fun v hv l hl => hus (hv l hl)
  rw [setIntegral_congr_ae hm hae, integral_indicator (measurableSet_below _ measurableSet_Iio),
    Measure.restrict_restrict (measurableSet_below _ measurableSet_Iio),
    Set.inter_eq_left.2 hsub, setIntegral_const, prob_below_Iio,
    smul_eq_mul]

/-- **The payoff in the last auction** (Krishna, p. 214): if the values of the `n` active rivals are
independent draws below `y`, the bid `b(z)` with `z ≤ y` gives a bidder with value `x` the expected
payoff `F(z)^n / F(y)^n (x - b(z))`. For two objects `n = N - 2` and `y = y₁`. -/
theorem claim_15_last_payoff (hb : ∀ k, StrictMonoOn (b k) (closedSupport D.ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {y : ℝ}
    (hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced r))) {z : ℝ}
    (hz : z ∈ closedSupport D.ω) (hzy : z ≤ y) (x : ℝ) :
    continuationPayoff (firstRule ι) (cappedStrategy b D.ω) (belief D r i (Set.Iio y)) 1 r i x
      (fun _ => b r.length z) =
      D.F z ^ ((active r).erase i).card / D.F y ^ ((active r).erase i).card *
        (x - b r.length z) := by
  have := D.isProbabilityMeasure_law
  rw [continuationPayoff, integral_belief, setIntegral_last_auction hb hi hz rfl x
    measurableSet_Iio hs (Set.Iio_subset_Iio hzy), ENNReal.toReal_inv, ← measureReal_def,
    prob_below_Iio, div_eq_inv_mul, mul_assoc]

/-- **p. 214** (Krishna): "it makes no sense to bid more than `β₂(y₁)`": a higher bid wins for sure,
as the bid `b(y)` does, and costs more. -/
theorem claim_15_overbid (hb : ∀ k, StrictMonoOn (b k) (closedSupport D.ω)) {i : ι}
    {r : List (ι × ℝ)} (hi : i ∈ active r) {y : ℝ} (hy : y ∈ closedSupport D.ω) (hy0 : 0 < y)
    (hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced r))) {c : ℝ}
    (hc : b r.length y < c) (x : ℝ) :
    continuationPayoff (firstRule ι) (cappedStrategy b D.ω) (belief D r i (Set.Iio y)) 1 r i x
      (fun _ => c) = x - c ∧
    x - c < continuationPayoff (firstRule ι) (cappedStrategy b D.ω) (belief D r i (Set.Iio y)) 1 r i
      x (fun _ => b r.length y) := by
  have := D.isProbabilityMeasure_law
  have hF := pow_ne_zero ((active r).erase i).card (D.F_pos hy0).ne'
  have hm := measurableSet_below (ι := ι) ((active r).erase i) (measurableSet_Iio (a := y))
  constructor
  · have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law),
        w ∈ Below ((active r).erase i) (Set.Iio y) → expect (firstRule ι)
          (plansAt (cappedStrategy b D.ω) i (fun _ => c) w) (profit i x) 1 r = x - c := by
      filter_upwards [ae_mem_support (ι := ι) D] with w h2 hw
      rw [expect_succ_of_lt hi fun j hj hji => ?_]
      · rw [expect_profit_win x hi (Finset.card_pos.2 ⟨i, hi⟩), firstRule, plansAt_self]
      · have hj' := Finset.mem_erase.2 ⟨hji, hj⟩
        rw [plansAt_of_ne _ _ _ hji, cappedStrategy_eq (hs (hw j hj')), length_announced,
          plansAt_self]
        exact (hb _ (openSupport_subset_closedSupport _ (h2 j)) hy (hw j hj')).trans hc
    rw [continuationPayoff, integral_belief, setIntegral_congr_ae hm hae, setIntegral_const,
      ENNReal.toReal_inv, ← measureReal_def, prob_below_Iio, smul_eq_mul, inv_mul_cancel_left₀ hF]
  · rw [claim_15_last_payoff hb hi hs hy le_rfl x, div_self hF, one_mul]
    linarith

/-! ### The first auction -/

/-- The plan of a bidder with value `x` who bids as if his value were `z` in the first auction, and
follows the common strategy afterwards. -/
noncomputable def pretendFirst (b : ℕ → ℝ → ℝ) (ω : EReal) (z x : ℝ) : List ℝ → ℝ :=
  fun h => if h = [] then b 0 z else cappedStrategy b ω x h

theorem pretendFirst_self (b : ℕ → ℝ → ℝ) (ω : EReal) (x : ℝ) :
    pretendFirst b ω x x = cappedStrategy b ω x := by
  funext h
  by_cases hh : h = []
  · subst hh
    simp only [pretendFirst, ↓reduceIte]
    exact (cappedStrategy_eq (β := b) (ω := ω) (x := x) (h := []) (by simp [revealed])).symm
  · simp [pretendFirst, hh]

theorem isMeasurablePlan_pretendFirst (hb : ∀ k, IsBidFunction D.ω (b k)) (z x : ℝ) :
    IsMeasurablePlan (pretendFirst b D.ω z x) := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [List.ofFn_zero]
    exact measurable_const
  · have h : (fun p : Fin k → ℝ => pretendFirst b D.ω z x (List.ofFn p)) =
        fun p => cappedStrategy b D.ω x (List.ofFn p) := by
      funext p
      have : List.ofFn p ≠ [] := by simp [hk.ne']
      simp [pretendFirst, this]
    rw [h]
    exact (isMeasurableStrategy_capped (fun k => (hb k).strict)
      fun k => (hb k).cont.measurable).plan x k

theorem pretendFirst_mem (hb : ∀ k, IsBidFunction D.ω (b k)) {z x : ℝ}
    (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) {h : List ℝ} (hh : h.length ≤ 1) :
    pretendFirst b D.ω z x h ∈ Set.Icc 0 (b 0 z + b 1 x) := by
  have h1 := (hb 0).nonneg hz.1
  have h2 := (hb 1).nonneg hx.1
  by_cases h0 : h = []
  · simp only [pretendFirst, h0, ↓reduceIte]
    exact ⟨h1, by linarith⟩
  · have hl : h.length = 1 := le_antisymm hh (List.length_pos_iff.2 h0)
    simp only [pretendFirst, h0, ↓reduceIte, cappedStrategy, hl]
    have hc := cap_mem (β := b) hx h
    exact ⟨(hb 1).nonneg hc.1, by linarith [(hb 1).mono (cap_le (β := b) (ω := D.ω) x h)]⟩

theorem integrable_pretendFirst (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) :
    Integrable (fun y => expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i
      (pretendFirst b D.ω z x) y) (profit i x) 2 []) (Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have hσ := isMeasurableStrategy_capped (fun k => (hb k).strict) fun k => (hb k).cont.measurable
  have hM : 0 ≤ b 0 z + b 1 x := add_nonneg ((hb 0).nonneg hz.1) ((hb 1).nonneg hx.1)
  refine Integrable.of_bound (C := x + (b 0 z + b 1 x)) (measurable_expect_profit
    isMeasurableRule_first hσ i x (isMeasurablePlan_pretendFirst hb z x) 2 []).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have key : ∀ m : ℕ, ∀ r : List (ι × ℝ), r.length + m = 2 → i ∈ active r →
      (active r).card + r.length = Fintype.card ι →
      expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) y)
        (profit i x) m r ∈ Set.Icc (-(x + (b 0 z + b 1 x))) (x + (b 0 z + b 1 x)) := by
    intro m
    induction m with
    | zero =>
      intro r _ hi _
      rw [expect_zero, profit_of_mem_active hi]
      exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
    | succ m ih =>
      intro r hr hi hcard
      refine expect_succ_mem ⟨i, hi⟩ (convex_Icc _ _) fun w hw => ?_
      have hw' := (mem_topBidders.1 hw).1
      by_cases hwi : w = i
      · subst hwi
        rw [expect_profit_win x hi (by omega), firstRule, plansAt_self]
        have h := pretendFirst_mem hb hz hx (h := announced r)
          (by rw [length_announced]; omega)
        exact ⟨by linarith [hx.1, h.2], by linarith [hx.1, h.1]⟩
      · refine ih _ (by simp only [List.length_append, List.length_singleton]; omega) ?_ ?_
        · rw [active_append]; exact Finset.mem_erase.2 ⟨Ne.symm hwi, hi⟩
        · rw [card_active_append hw']
          simp only [List.length_append, List.length_singleton]; omega
  have h := key 2 [] (by simp) (by simp) (by simp)
  rw [Real.norm_eq_abs]
  exact abs_le.2 h

theorem integrable_min_gain {c : ℝ → ℝ} (hc : IsBidFunction D.ω c) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t => D.F (min x t) ^ n * (x - c (min x t))) D.law := by
  have := D.isProbabilityMeasure_law
  have hcm : Continuous fun t => min x t := continuous_const.min continuous_id
  refine Integrable.of_bound (C := x + c x) (((D.F_continuous.comp hcm).pow _).mul
    (continuous_const.sub (hc.cont.comp hcm))).aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_openSupport] with t ht
  have hm0 : 0 ≤ min x t := le_min hx ht.1.le
  have h1 := hc.nonneg hm0
  have h2 := hc.mono (min_le_left x t)
  have h3 := pow_nonneg (D.F_nonneg (min x t)) n
  have h4 := pow_le_one₀ (n := n) (D.F_nonneg (min x t)) (D.F_le_one _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3]
  refine (mul_le_of_le_one_left (abs_nonneg _) h4).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith

/-- **The payoff of a deviation in the first auction**, for all `z` and `x`: the first term is the
profit from winning the first auction, the second one the profit from the second auction, in which
the bid is `β₂(min(x, y₁))`. -/
theorem claim_15_deviation (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) :
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) =
      D.F z ^ (Fintype.card ι - 1) * (x - b 0 z) +
      ∫ t in Set.Ioi z, (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^ (Fintype.card ι - 2) *
        (x - b 1 (min x t))) ∂D.law := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hc := card_rivals i
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
  have hstrict := fun k => (hb k).strict
  have hint := integrable_pretendFirst hb hN i hz hx
  have e1 := setIntegral_below hne isLowerSet_univ (hint.integrableOn (s := Below _ Set.univ))
  simp only [below_univ, Measure.restrict_univ] at e1
  have hrev : ∀ t : ℝ, t ∈ lowerBounds (revealed b D.ω (announced ([] : List (ι × ℝ)))) :=
    fun t => by simp [revealed]
  have hinner : ∀ j ∈ Finset.univ.erase i, ∀ᵐ t ∂D.law,
      ∫ w in Below ((Finset.univ.erase i).erase j) (Set.Iio t), expect (firstRule ι)
        (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) (Function.update w j t))
        (profit i x) 2 [] ∂(Measure.pi fun _ => D.law) =
      (Set.Iio z).indicator (fun t => D.F t ^ (Fintype.card ι - 2) * (x - b 0 z)) t +
        (Set.Ioi z).indicator (fun t => D.F (min x t) ^ (Fintype.card ι - 2) *
          (x - b 1 (min x t))) t := by
    intro j hj
    have hcj : ((Finset.univ.erase i).erase j).card = Fintype.card ι - 2 := by
      rw [Finset.card_erase_of_mem hj, hc]; omega
    filter_upwards [D.ae_mem_openSupport,
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) z)] with t ht htz
    have htω := openSupport_subset_closedSupport _ ht
    have hmB := measurableSet_below (ι := ι) ((Finset.univ.erase i).erase j)
      (measurableSet_Iio (a := t))
    rcases lt_or_gt_of_ne (show t ≠ z from htz) with h | h
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio z from h),
        Set.indicator_of_notMem (show t ∉ Set.Ioi z from h.not_gt), add_zero]
      have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law),
          w ∈ Below ((Finset.univ.erase i).erase j) (Set.Iio t) → expect (firstRule ι)
          (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) (Function.update w j t))
          (profit i x) 2 [] = x - b 0 z := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_win (m := 1) (r := []) hstrict (by simp) (by simp; omega) htω (hrev t)
          (by simpa using hw) (fun l => openSupport_subset_closedSupport _ (hwω l))
          (by simpa [pretendFirst] using hstrict 0 htω hz h)
      rw [setIntegral_congr_ae hmB hae, setIntegral_const, prob_below_Iio, hcj, smul_eq_mul]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Iio z from h.not_gt),
        Set.indicator_of_mem (show t ∈ Set.Ioi z from h), zero_add]
      have hae : ∀ᵐ w ∂(Measure.pi fun _ : ι => D.law),
          w ∈ Below ((Finset.univ.erase i).erase j) (Set.Iio t) → expect (firstRule ι)
          (plansAt (cappedStrategy b D.ω) i (pretendFirst b D.ω z x) (Function.update w j t))
          (profit i x) 2 [] = expect (firstRule ι) (plansAt (cappedStrategy b D.ω) i
            (pretendFirst b D.ω z x) w) (profit i x) 1 [(j, b 0 t)] := by
        filter_upwards [ae_mem_support (ι := ι) D] with w hwω hw
        exact first_top_lose (m := 1) (r := []) hstrict (by simpa using hj) htω (hrev t)
          (by simpa using hw) (fun l => openSupport_subset_closedSupport _ (hwω l))
          (by simpa [pretendFirst] using hstrict 0 hz htω h)
      rw [setIntegral_congr_ae hmB hae]
      have hact : (active [(j, b 0 t)]).erase i = (Finset.univ.erase i).erase j := by
        have := active_append ([] : List (ι × ℝ)) j (b 0 t)
        rw [List.nil_append, active_nil] at this
        rw [this, Finset.erase_right_comm]
      have hiact : i ∈ active [(j, b 0 t)] := by
        have := active_append ([] : List (ι × ℝ)) j (b 0 t)
        rw [List.nil_append, active_nil] at this
        rw [this]
        exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1.symm, Finset.mem_univ i⟩
      have hs : Set.Iio t ⊆ lowerBounds (revealed b D.ω [b 0 t]) := by
        have := Iio_subset_lowerBounds_append hstrict htω (hrev t)
        simpa using this
      have hrevt : revealed b D.ω [b 0 t] = {t} := by
        ext u
        simp only [revealed, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hu, k, hk⟩
          rcases k with _ | k
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            exact ((hb 0).strict.injOn htω hu hk).symm
          · simp at hk
        · rintro rfl
          exact ⟨htω, 0, by simp⟩
      have hminω : min x t ∈ closedSupport D.ω := by
        rcases min_choice x t with h' | h' <;> rw [h'] <;> assumption
      have hlast := setIntegral_last_auction (r := [(j, b 0 t)]) hstrict hiact
        (a := pretendFirst b D.ω z x) (u := min x t) hminω (by
          simp only [announced, List.map_cons, List.map_nil, pretendFirst, List.cons_ne_nil,
            ↓reduceIte, cappedStrategy, cap, hrevt, List.length_singleton]
          congr 1
          exact csInf_pair x t) x (measurableSet_Iio (a := t)) hs
          (Set.Iio_subset_Iio (min_le_right x t))
      rw [hact, hcj] at hlast
      exact hlast
  have hF1 : Integrable (fun t => (Set.Iio z).indicator
      (fun t => D.F t ^ (Fintype.card ι - 2) * (x - b 0 z)) t) D.law := by
    refine Integrable.indicator ?_ measurableSet_Iio
    refine (Integrable.of_bound (C := 1) (D.F_continuous.pow _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)).mul_const _
    rw [Real.norm_eq_abs, Pi.pow_apply, abs_of_nonneg (pow_nonneg (D.F_nonneg t) _)]
    exact pow_le_one₀ (D.F_nonneg t) (D.F_le_one t)
  have hF2 : Integrable (fun t => (Set.Ioi z).indicator (fun t =>
      D.F (min x t) ^ (Fintype.card ι - 2) * (x - b 1 (min x t))) t) D.law := by
    exact (integrable_min_gain (hb 1) _ hx.1).indicator measurableSet_Ioi
  rw [interimPayoff, continuationPayoff, e1, Finset.sum_congr rfl fun j hj =>
    integral_congr_ae (hinner j hj), Finset.sum_const, hc, nsmul_eq_mul,
    integral_add hF1 hF2, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ioi, integral_mul_const, integral_const_mul, mul_add]
  congr 1
  rw [← mul_assoc, ← integral_const_mul]
  have h1 := setIntegral_weight_one D (show 1 ≤ Fintype.card ι - 1 by omega) z
  rw [show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega] at h1
  rw [h1]

/-- The formula for `z ≥ x` (Krishna, p. 216), as a function of the bid `β₁(z)`. -/
noncomputable def highFormula (D : ValueDist) (N : ℕ) (b₁ b₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  D.F z ^ (N - 1) * (x - b₁ z) +
    (N - 1 : ℕ) * (1 - D.F z) * D.F x ^ (N - 2) * (x - b₂ x)

/-- The formula for `z < x` (Krishna, p. 216). Here `F₁ = F^{N-1}` and `F₂` are the distribution
functions of `Y₁` and `Y₂`, and `f₁` is the density of `Y₁`. -/
noncomputable def lowFormula (D : ValueDist) (N : ℕ) (b₁ b₂ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  D.F z ^ (N - 1) * (x - b₁ z) + (orderStatCDF D.law (N - 1) 2 x - orderStatCDF D.law (N - 1) 1 x) *
    (x - b₂ x) + ∫ y in z..x, (x - b₂ y) * highestPDF D (N - 1) y

/-- **p. 216** (Krishna): for `z ≥ x` the payoff from bidding `β₁(z)` in the first auction is
`F₁(z) (x - β₁(z)) + (N - 1) (1 - F(z)) F(x)^{N-2} (x - β₂(x))`. -/
theorem claim_15_deviation_high (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) (hxz : x ≤ z) :
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) =
      highFormula D (Fintype.card ι) (b 0) (b 1) x z := by
  have := D.isProbabilityMeasure_law
  rw [claim_15_deviation hb hN i hz hx, highFormula]
  congr 1
  rw [setIntegral_congr_fun (g := fun _ => (Fintype.card ι - 1 : ℕ) *
      (D.F x ^ (Fintype.card ι - 2) * (x - b 1 x))) measurableSet_Ioi fun t ht => by
    simp only [min_eq_left (hxz.trans (le_of_lt ht))], setIntegral_const, smul_eq_mul]
  have h : D.law.real (Set.Ioi z) = 1 - D.F z := by
    rw [D.F_eq_measureReal, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h]; ring

/-- **p. 216** (Krishna): for `z ≤ x` the payoff from bidding `β₁(z)` in the first auction is
`F₁(z) (x - β₁(z)) + (F₂(x) - F₁(x)) (x - β₂(x)) + ∫_z^x (x - β₂(y)) f₁(y) dy`. -/
theorem claim_15_deviation_low (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (i : ι) {z x : ℝ} (hz : z ∈ closedSupport D.ω) (hx : x ∈ closedSupport D.ω) (hzx : z ≤ x) :
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) =
      lowFormula D (Fintype.card ι) (b 0) (b 1) x z := by
  have := D.isProbabilityMeasure_law
  rw [claim_15_deviation hb hN i hz hx, lowFormula, add_assoc]
  congr 1
  have h : D.law.real (Set.Ioi x) = 1 - D.F x := by
    rw [D.F_eq_measureReal, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have e1 : ∫ t in Set.Ioi x, (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^ (Fintype.card ι - 2) *
      (x - b 1 (min x t))) ∂D.law = (orderStatCDF D.law (Fintype.card ι - 1) 2 x -
        orderStatCDF D.law (Fintype.card ι - 1) 1 x) * (x - b 1 x) := by
    rw [setIntegral_congr_fun (g := fun _ => (Fintype.card ι - 1 : ℕ) *
        (D.F x ^ (Fintype.card ι - 2) * (x - b 1 x))) measurableSet_Ioi fun t ht => by
      simp only [min_eq_left (le_of_lt (show x < t from ht))], setIntegral_const, smul_eq_mul, h,
      orderStatCDF_two' D.law (by omega), orderStatCDF_one D.law (by omega), ← D.F_eq_measureReal,
      show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
    ring
  have e2 : ∫ t in Set.Ioc z x, (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^ (Fintype.card ι - 2) *
      (x - b 1 (min x t))) ∂D.law =
      ∫ y in z..x, (x - b 1 y) * highestPDF D (Fintype.card ι - 1) y := by
    rw [ValueDist.law, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      D.f_aemeasurable.ennreal_ofReal.restrict (Filter.Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top) _ measurableSet_Ioc, intervalIntegral.integral_of_le hzx]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [min_eq_right hy.2, smul_eq_mul, ENNReal.toReal_ofReal (D.f_nonneg y), highestPDF,
      show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
    ring
  have hbd : IntegrableOn (fun t => (Fintype.card ι - 1 : ℕ) * (D.F (min x t) ^
      (Fintype.card ι - 2) * (x - b 1 (min x t)))) (Set.Ioi z) D.law :=
    ((integrable_min_gain (hb 1) _ hx.1).const_mul _).integrableOn
  rw [← Set.Ioc_union_Ioi_eq_Ioi hzx, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hbd.mono_set Set.Ioc_subset_Ioi_self)
    (hbd.mono_set (Set.Ioi_subset_Ioi hzx)), e1, e2, add_comm]

/-! ### The first-order conditions -/

/-- **The first-order conditions** (Krishna, p. 216): the derivatives of the two formulas with
respect to `z`. At `z = x` both are `f₁(x) (x - β₁(x)) - F₁(x) β₁'(x) - f₁(x) (x - β₂(x))`. -/
theorem claim_15_focs {N : ℕ} (hN : 2 < N) {b₁ b₂ : ℝ → ℝ} (h₂ : Continuous b₂) {x z d : ℝ}
    (hz : z ∈ openSupport D.ω) (hd : HasDerivAt b₁ d z) :
    HasDerivAt (highFormula D N b₁ b₂ x) (highestPDF D (N - 1) z * (x - b₁ z) -
      D.F z ^ (N - 1) * d - (N - 1 : ℕ) * D.f z * D.F x ^ (N - 2) * (x - b₂ x)) z ∧
    HasDerivAt (lowFormula D N b₁ b₂ x) (highestPDF D (N - 1) z * (x - b₁ z) -
      D.F z ^ (N - 1) * d - highestPDF D (N - 1) z * (x - b₂ z)) z := by
  have hF := D.hasDerivAt_F hz
  have h1 : HasDerivAt (fun z => D.F z ^ (N - 1) * (x - b₁ z))
      (highestPDF D (N - 1) z * (x - b₁ z) - D.F z ^ (N - 1) * d) z := by
    refine ((hF.pow (N - 1)).mul (hd.const_sub x)).congr_deriv ?_
    simp only [Pi.pow_apply, highestPDF]; ring
  constructor
  · refine (h1.add ((((hF.const_sub 1).const_mul ((N - 1 : ℕ) : ℝ)).mul_const
      (D.F x ^ (N - 2))).mul_const (x - b₂ x))).congr_deriv ?_
    ring
  · have hpc : ContinuousOn (fun y => (x - b₂ y) * highestPDF D (N - 1) y) (openSupport D.ω) :=
      (continuous_const.sub h₂).continuousOn.mul
        ((continuousOn_const.mul (D.F_continuous.continuousOn.pow _)).mul D.f_cont)
    have hi : IntervalIntegrable (fun y => (x - b₂ y) * highestPDF D (N - 1) y) volume z x :=
      (highestPDF_integrable D (by omega)).1.intervalIntegrable.continuousOn_mul
        (continuous_const.sub h₂).continuousOn
    have h2 := intervalIntegral.integral_hasDerivAt_left hi
      (hpc.stronglyMeasurableAtFilter (isOpen_openSupport D.ω) z hz)
      (hpc.continuousAt ((isOpen_openSupport D.ω).mem_nhds hz))
    refine ((h1.add_const ((orderStatCDF D.law (N - 1) 2 x - orderStatCDF D.law (N - 1) 1 x) *
      (x - b₂ x))).add h2).congr_deriv ?_
    ring

/-- **Necessity of (15.4)** (Krishna, pp. 216-217). If increasing bid functions `β₁, β₂` (with
`β(0) = 0`) form a symmetric equilibrium of the two auctions and `β₁` is differentiable on `(0, ω)`,
then `β₁' = (f₁/F₁) (β₂ - β₁)` there. -/
theorem claim_15_first_ode (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (heq : IsSymmetricEq (firstRule ι) D 2 (cappedStrategy b D.ω)) {x d : ℝ}
    (hx : x ∈ openSupport D.ω) (hd : HasDerivAt (b 0) d x) :
    d = highestPDF D (Fintype.card ι - 1) x / D.F x ^ (Fintype.card ι - 1) *
      (b 1 x - b 0 x) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have i : ι := Classical.arbitrary ι
  have hxc := openSupport_subset_closedSupport _ hx
  obtain ⟨h1, h2⟩ := claim_15_focs (D := D) (x := x) hN (hb 1).cont hx hd
  set P : ℝ → ℝ := fun z =>
    interimPayoff (firstRule ι) D 2 (cappedStrategy b D.ω) i x (pretendFirst b D.ω z x) with hP
  have hnh := (isOpen_openSupport D.ω).mem_nhds hx
  set c := highestPDF D (Fintype.card ι - 1) x * (x - b 0 x) - D.F x ^ (Fintype.card ι - 1) * d -
    highestPDF D (Fintype.card ι - 1) x * (x - b 1 x) with hc
  have hcc : highestPDF D (Fintype.card ι - 1) x * (x - b 0 x) -
      D.F x ^ (Fintype.card ι - 1) * d - (Fintype.card ι - 1 : ℕ) * D.f x *
        D.F x ^ (Fintype.card ι - 2) * (x - b 1 x) = c := by
    rw [hc, highestPDF, show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]; ring
  rw [hcc] at h1
  have hr : HasDerivWithinAt P c (Set.Ici x) x := by
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with z hz hzω
      exact claim_15_deviation_high hb hN i (openSupport_subset_closedSupport _ hzω) hxc hz
    · exact claim_15_deviation_high hb hN i hxc hxc le_rfl
  have hl : HasDerivWithinAt P c (Set.Iic x) x := by
    refine h2.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with z hz hzω
      exact claim_15_deviation_low hb hN i (openSupport_subset_closedSupport _ hzω) hxc hz
    · exact claim_15_deviation_low hb hN i hxc hxc le_rfl
  have hder : HasDerivAt P c x := by
    have := hl.union hr
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  have hmax : IsLocalMax P x := Filter.Eventually.of_forall fun z => by
    simp only [hP]
    have := heq i x hxc (pretendFirst b D.ω z x)
    rwa [← pretendFirst_self b D.ω x] at this
  have h0 := hmax.hasDerivAt_eq_zero hder
  have hF := (pow_pos (D.F_pos hx.1) (Fintype.card ι - 1)).ne'
  rw [hc] at h0
  field_simp
  linarith

/-- **The first-period bid is determined** (Krishna, pp. 216-217): if, in addition, the second bid
is `β₂(x) = E[Y₂ given Y₂ < x < Y₁]`, then `β₁(x) = E[Y₂ given Y₁ < x]` on `(0, ω)`. -/
theorem claim_15_first_necessary (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    (heq : IsSymmetricEq (firstRule ι) D 2 (cappedStrategy b D.ω))
    (hd : ∀ x ∈ openSupport D.ω, DifferentiableAt ℝ (b 0) x)
    (h₂ : ∀ x ∈ openSupport D.ω, b 1 x = firstBid D (Fintype.card ι) 2 1 x) {x : ℝ}
    (hx : x ∈ openSupport D.ω) : b 0 x = firstBid D (Fintype.card ι) 2 0 x := by
  have hB := isBidFunction_firstBid D hN 0
  have hr : ∀ x ∈ openSupport D.ω, highestPDF D (Fintype.card ι - 1) x /
      D.F x ^ (Fintype.card ι - 1) = (Fintype.card ι - 1 : ℕ) * D.f x / D.F x := fun x hx => by
    have hF := (D.F_pos hx.1).ne'
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι - 1 = m + 1 := ⟨Fintype.card ι - 1 - 1, by omega⟩
    simp only [highestPDF, hm, Nat.add_sub_cancel]
    field_simp
    ring
  refine claim_15_ode_unique D (r := Fintype.card ι - 1) (by omega)
    (g := firstBid D (Fintype.card ι) 2 1) (hb 0).zero hB.zero
    (hb 0).cont.continuousWithinAt hB.cont.continuousWithinAt (fun y hy => ?_)
    (fun y hy => ?_) x hx
  · have h1 := (hd y hy).hasDerivAt
    rwa [claim_15_first_ode hb hN heq hy h1, h₂ y hy, hr y hy] at h1
  · have h1 := (equation_15_4 D hN hy).1
    rwa [hr y hy] at h1

/-- **Necessity in the last auction** (Krishna, pp. 214-215). Let `n ≥ 1` rivals be active after the
record `r`, whose values are independent draws below `y`, and let the others follow increasing bids
`b`. If for the value `x < y` the bid `b(x)` is optimal among the bids `b(z)`, `z ≤ y`, and `b` is
differentiable at `x`, then `b'(x) = (n f(x) / F(x)) (x - b(x))`, the equation (15.1). -/
theorem claim_15_second_ode (hb : ∀ k, IsBidFunction D.ω (b k)) {i : ι} {r : List (ι × ℝ)}
    (hi : i ∈ active r) (hr : 1 ≤ ((active r).erase i).card) {y : ℝ} (hy : y ∈ openSupport D.ω)
    (hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced r))) {x d : ℝ} (hx : 0 < x)
    (hxy : x < y) (hd : HasDerivAt (b r.length) d x)
    (hopt : ∀ z ∈ Set.Icc 0 y, continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D r i (Set.Iio y)) 1 r i x (fun _ => b r.length z) ≤
      continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D r i (Set.Iio y)) 1 r i x (fun _ => b r.length x)) :
    d = ((active r).erase i).card * D.f x / D.F x * (x - b r.length x) := by
  have hxω : x ∈ openSupport D.ω := ⟨hx, (EReal.coe_lt_coe_iff.2 hxy).trans hy.2⟩
  have hF := D.F_pos hx
  have hFy := D.F_pos hy.1
  set n := ((active r).erase i).card with hn
  have hder : HasDerivAt (fun z => D.F z ^ n / D.F y ^ n * (x - b r.length z))
      (n * D.F x ^ (n - 1) * D.f x / D.F y ^ n * (x - b r.length x) -
        D.F x ^ n / D.F y ^ n * d) x := by
    refine ((((D.hasDerivAt_F hxω).pow n).div_const _).mul (hd.const_sub x)).congr_deriv ?_
    simp only [Pi.pow_apply]; ring
  have hmax : IsLocalMax (fun z => D.F z ^ n / D.F y ^ n * (x - b r.length z)) x := by
    filter_upwards [Ioo_mem_nhds hx hxy] with z hz
    have hzω : z ∈ closedSupport D.ω :=
      ⟨hz.1.le, ((EReal.coe_lt_coe_iff.2 hz.2).trans hy.2).le⟩
    have h := hopt z ⟨hz.1.le, hz.2.le⟩
    rwa [claim_15_last_payoff (fun k => (hb k).strict) hi hs hzω hz.2.le,
      claim_15_last_payoff (fun k => (hb k).strict) hi hs
        (openSupport_subset_closedSupport _ hxω) hxy.le] at h
  have h0 := hmax.hasDerivAt_eq_zero hder
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at h0
  rw [hm]
  have hp := pow_pos hF m
  field_simp at h0 ⊢
  rw [pow_succ] at h0
  have h1 : D.F x ^ m * (((m : ℝ) + 1) * D.f x * (x - b r.length x) - D.F x * d) = 0 := by
    push_cast at h0
    linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left hp.ne'
  push_cast
  linarith

/-- **The second-period bid is determined** (Krishna, pp. 214-215). Suppose that after every price
that reveals the value `y₁` of the winner `j`, it is optimal in the second auction for another
bidder `i` with a value `x < y₁` to bid `β₂(x)` among the bids `β₂(z)`, `z ≤ y₁`, and that `β₂` is
increasing and differentiable. Then `β₂(x) = E[Y₂ given Y₂ < x < Y₁]` on `(0, ω)`, for all
`y₁`. -/
theorem claim_15_second_necessary (hb : ∀ k, IsBidFunction D.ω (b k)) (hN : 2 < Fintype.card ι)
    {i j : ι} (hij : i ≠ j) (hd : ∀ x ∈ openSupport D.ω, DifferentiableAt ℝ (b 1) x)
    (hopt : ∀ y₁ ∈ openSupport D.ω, ∀ x ∈ Set.Ioo 0 y₁, ∀ z ∈ Set.Icc 0 y₁,
      continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D [(j, b 0 y₁)] i (Set.Iio y₁)) 1 [(j, b 0 y₁)] i x (fun _ => b 1 z) ≤
      continuationPayoff (firstRule ι) (cappedStrategy b D.ω)
        (belief D [(j, b 0 y₁)] i (Set.Iio y₁)) 1 [(j, b 0 y₁)] i x (fun _ => b 1 x))
    {x : ℝ} (hx : x ∈ openSupport D.ω) : b 1 x = firstBid D (Fintype.card ι) 2 1 x := by
  have hB := isBidFunction_firstBid D hN 1
  refine claim_15_ode_unique D (r := Fintype.card ι - 2) (by omega) (g := fun x => x) (hb 1).zero
    hB.zero (hb 1).cont.continuousWithinAt hB.cont.continuousWithinAt (fun x hx => ?_)
    (fun y hy => ?_) x hx
  · obtain ⟨y, hxy, hy⟩ := exists_real_between hx.2
    have hyω : y ∈ openSupport D.ω := ⟨hx.1.trans hxy, hy⟩
    have hact : active [(j, b 0 y)] = Finset.univ.erase j := by
      have := active_append ([] : List (ι × ℝ)) j (b 0 y)
      rwa [List.nil_append, active_nil] at this
    have hi : i ∈ active [(j, b 0 y)] := by
      rw [hact]; exact Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩
    have hcard : ((active [(j, b 0 y)]).erase i).card = Fintype.card ι - 2 := by
      rw [Finset.card_erase_of_mem hi, hact, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ]
      omega
    have hs : Set.Iio y ⊆ lowerBounds (revealed b D.ω (announced [(j, b 0 y)])) := by
      have := Iio_subset_lowerBounds_append (h := []) (fun k => (hb k).strict)
        (openSupport_subset_closedSupport _ hyω) (by simp [revealed])
      simpa [announced] using this
    have h1 := (hd x hx).hasDerivAt
    have h2 := claim_15_second_ode (r := [(j, b 0 y)]) hb hi (by omega) hyω hs hx.1 hxy h1
      (fun z hz => hopt y hyω x ⟨hx.1, hxy⟩ z hz)
    rw [hcard] at h2
    exact h1.congr_deriv h2
  · have h := (equation_15_1 D hN hy hy.1).1
    rwa [(claim_15_ratio D (show 1 ≤ Fintype.card ι - 2 by omega) hy hy.1).2] at h

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The loss and the gain from bidding slightly more

Krishna, *Auction Theory*, p. 218. In auction `k + 1`, given that the previous winner has the value
`y`, `F(z)^n / F(y)^n` with `n = N - k - 1` is the distribution function of the highest value of the
active rivals.

* `equation_15_7`, `equation_15_8`: the expected loss and the expected gain from bidding
  `β(x + ε)` instead of `β(x)`, divided by `ε`, have the same limit as `ε ↓ 0`; this is the
  differential equation `claim_15_ode`.
* `claim_15_two_in_interval`: the probability that the two highest values of the rivals are both in
  `(x, x + ε)` is of smaller order than `ε`, so that the approximation (15.8) is justified.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] {D : ValueDist}

/-- A difference quotient from the right converges to the derivative. -/
theorem tendsto_right_slope {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) :
    Filter.Tendsto (fun ε => (g (x + ε) - g x) / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds g') := by
  have h1 := h.tendsto_slope_zero_right
  refine h1.congr fun ε => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

/-- **Equation (15.7)** (Krishna, p. 218). The expected loss from bidding `β_{k+1}(x + ε)`, which is
`F_{k+1}(x given Y_k = y) (β_{k+1}(x + ε) - β_{k+1}(x))`, is
`f_{k+1}(x given Y_k = y) (β_{k+2}(x) - β_{k+1}(x)) ε + o(ε)` in equilibrium. -/
theorem equation_15_7 (D : ValueDist) {N K k : ℕ} (hK : K < N) (hk : k < K) {x y : ℝ}
    (hx : x ∈ openSupport D.ω) :
    Filter.Tendsto (fun ε => D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k) *
        (firstBid D N K k (x + ε) - firstBid D N K k x) / ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x / D.F y ^ (N - 1 - k) *
        (firstBid D N K (k + 1) x - firstBid D N K k x))) := by
  have h := (tendsto_right_slope (claim_15_ode D hK hk hx)).const_mul
    (D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k))
  have hF := (D.F_pos hx.1).ne'
  obtain ⟨m, hm⟩ : ∃ m, N - 1 - k = m + 1 := ⟨N - 1 - k - 1, by omega⟩
  have he : D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k) * ((N - 1 - k : ℕ) * D.f x / D.F x *
      (firstBid D N K (k + 1) x - firstBid D N K k x)) =
      (N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x / D.F y ^ (N - 1 - k) *
        (firstBid D N K (k + 1) x - firstBid D N K k x) := by
    simp only [hm, Nat.add_sub_cancel]
    field_simp
    ring
  rw [he] at h
  exact h.congr fun ε => by rw [mul_div_assoc]

/-- **Equation (15.8)** (Krishna, p. 218). The approximate expected gain from bidding
`β_{k+1}(x + ε)`, the probability that `x < Y_{k+1} < x + ε` times the difference between the price
paid in the next auction and the price paid now, has the same limit after division by `ε`, for
`y > 0`. -/
theorem equation_15_8 (D : ValueDist) {N K k : ℕ} {x y : ℝ} (hx : x ∈ openSupport D.ω) :
    Filter.Tendsto (fun ε => (D.F (x + ε) ^ (N - 1 - k) / D.F y ^ (N - 1 - k) -
        D.F x ^ (N - 1 - k) / D.F y ^ (N - 1 - k)) *
        ((x - firstBid D N K k x) - (x - firstBid D N K (k + 1) x)) / ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((N - 1 - k : ℕ) * D.F x ^ (N - 1 - k - 1) * D.f x / D.F y ^ (N - 1 - k) *
        (firstBid D N K (k + 1) x - firstBid D N K k x))) := by
  have h := (tendsto_right_slope (((D.hasDerivAt_F hx).pow (N - 1 - k)).div_const
    (D.F y ^ (N - 1 - k)))).mul_const (firstBid D N K (k + 1) x - firstBid D N K k x)
  refine h.congr fun ε => ?_
  simp only [Pi.pow_apply]
  ring

/-- The probability that two of the values are in `(x, x + ε)`. -/
theorem two_in_interval_le {A : Finset ι} (hA : 2 ≤ A.card) (x ε : ℝ) :
    (Measure.pi fun _ : ι => D.law).real {v | x < kth A 2 v ∧ kth A 1 v < x + ε} ≤
      A.card * A.card * (D.F (x + ε) - D.F x) ^ 2 := by
  have := D.isProbabilityMeasure_law
  classical
  have hsub : {v : ι → ℝ | x < kth A 2 v ∧ kth A 1 v < x + ε} ⊆
      ⋃ q ∈ A.offDiag, Below {q.1, q.2} (Set.Ioc x (x + ε)) := by
    rintro v ⟨h1, h2⟩
    have h3 : 1 < (A.filter fun j => x < v j).card := by
      have := mt (kth_le_iff (by norm_num) hA v x).2 h1.not_ge
      omega
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 h3
    have h4 : ∀ j ∈ A, v j ≤ x + ε := by
      have := (kth_le_iff (le_refl 1) (by omega) v (x + ε)).1 h2.le
      intro j hj
      by_contra hj'
      have : 0 < (A.filter fun j => x + ε < v j).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, not_le.1 hj'⟩⟩
      omega
    have ha' := Finset.mem_filter.1 ha
    have hc' := Finset.mem_filter.1 hc
    simp only [Set.mem_iUnion]
    refine ⟨(a, c), Finset.mem_offDiag.2 ⟨ha'.1, hc'.1, hac⟩, fun j hj => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨ha'.2, h4 _ ha'.1⟩
    · exact ⟨hc'.2, h4 _ hc'.1⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hp : D.law.real (Set.Ioc x (x + ε)) ^ 2 ≤ (D.F (x + ε) - D.F x) ^ 2 := by
    rcases le_total 0 ε with h0 | h0
    · have h5 : D.law.real (Set.Ioc x (x + ε)) = D.F (x + ε) - D.F x := by
        rw [D.F_eq_measureReal, D.F_eq_measureReal, ← Set.Iic_sdiff_Iic,
          measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
      rw [h5]
    · rw [Set.Ioc_eq_empty (by linarith)]
      simpa using sq_nonneg (D.F (x + ε) - D.F x)
  have hterm : ∀ q ∈ A.offDiag, (Measure.pi fun _ : ι => D.law).real
      (Below {q.1, q.2} (Set.Ioc x (x + ε))) ≤ (D.F (x + ε) - D.F x) ^ 2 := by
    intro q hq
    rw [measureReal_below, Finset.card_pair (Finset.mem_offDiag.1 hq).2.2]
    exact hp
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : A.offDiag.card ≤ A.card * A.card := by
    rw [Finset.offDiag_card]; exact Nat.sub_le _ _
  exact_mod_cast this

/-- **p. 218** (Krishna): given that the values of the rivals in `A` are below `y`, the probability
that the two highest of them lie in `(x, x + ε)`, so that a bidder with value `x` would lose this
auction and the next one, is `o(ε)`. -/
theorem claim_15_two_in_interval {A : Finset ι} (hA : 2 ≤ A.card) {x : ℝ}
    (hx : x ∈ openSupport D.ω) (y : ℝ) :
    Filter.Tendsto (fun ε => (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
        (Below A (Set.Iio y))).real {v | x < kth A 2 v ∧ kth A 1 v < x + ε} / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have := D.isProbabilityMeasure_law
  have hd := D.hasDerivAt_F hx
  have h1 := tendsto_right_slope hd
  have h2 : Filter.Tendsto (fun ε => D.F (x + ε) - D.F x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Continuous fun ε => D.F (x + ε) - D.F x :=
      (D.F_continuous.comp (continuous_const.add continuous_id)).sub continuous_const
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  set c := ((Measure.pi fun _ : ι => D.law).real (Below A (Set.Iio y)))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 measureReal_nonneg
  have h3 := ((h1.mul h2).const_mul (c * (A.card * A.card)))
  rw [mul_zero, mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg measureReal_nonneg (le_of_lt hε)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hle : (ProbabilityTheory.cond (Measure.pi fun _ : ι => D.law)
        (Below A (Set.Iio y))).real {v | x < kth A 2 v ∧ kth A 1 v < x + ε} ≤
        c * (A.card * A.card * (D.F (x + ε) - D.F x) ^ 2) := by
      rw [measureReal_def, ProbabilityTheory.cond_apply (measurableSet_below A measurableSet_Iio),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
      exact mul_le_mul_of_nonneg_left ((measureReal_mono Set.inter_subset_right).trans
        (two_in_interval_le hA x ε)) hc0
    rw [div_le_iff₀ hε0]
    refine hle.trans_eq ?_
    field_simp

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dominant strategies and the option value

Krishna, *Auction Theory*, pp. 222-224. In the last of the second-price auctions it is weakly
dominant to bid the value; in earlier auctions no bid is dominant, because losing has the option
value of winning later.

* `second_price_step`: one second-price auction against arbitrary plans of the others.
* `last_second_price`: the payoff in the last auction.
* `claim_15_last_dominant`: there, bidding the value is optimal against all plans of the others, and
  `claim_15_last_dominant_strict`: every other bid is worse against some plans.
* `claim_15_none_dominant`: with two auctions and three bidders, for every plan there are plans of
  the others against which it is not optimal; this includes bidding the value and the equilibrium
  strategy (`claim_15_equilibrium_not_dominant`).
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One second-price auction in which the active rival `j` bids more than all other active rivals of
`i`: bidder `i` wins at `j`'s bid with probability `winWeight`, and otherwise `j` wins. -/
theorem second_price_step {s : ι → List ℝ → ℝ} {i j : ι} {m : ℕ} {r : List (ι × ℝ)} {x : ℝ}
    (hi : i ∈ active r) (hm : m + 1 ≤ (active r).card) (hj : j ∈ (active r).erase i)
    (hlt : ∀ l ∈ (active r).erase i, l ≠ j → s l (announced r) < s j (announced r)) :
    expect (secondRule ι) s (profit i x) (m + 1) r =
      winWeight (s i (announced r)) (s j (announced r)) * (x - s j (announced r)) +
        (1 - winWeight (s i (announced r)) (s j (announced r))) *
          expect (secondRule ι) s (profit i x) m
            (r ++ [(j, secondRule ι (active r) (fun l => s l (announced r)) j)]) := by
  obtain ⟨hji, hjr⟩ := Finset.mem_erase.1 hj
  have hsl : ∀ l ∈ active r, l ≠ i → l ≠ j → s l (announced r) < s j (announced r) :=
    fun l hl hli hlj => hlt l (Finset.mem_erase.2 ⟨hli, hl⟩) hlj
  have hle : ∀ l ∈ (active r).erase i, s l (announced r) ≤ s j (announced r) := by
    intro l hl
    by_cases hlj : l = j
    · rw [hlj]
    · exact (hlt l hl hlj).le
  have hpi : secondRule ι (active r) (fun l => s l (announced r)) i = s j (announced r) :=
    secondRule_eq hj hle
  have hwin : expect (secondRule ι) s (profit i x) m (r ++ [(i,
      secondRule ι (active r) (fun l => s l (announced r)) i)]) = x - s j (announced r) := by
    rw [expect_profit_win x hi hm, hpi]
  rcases lt_trichotomy (s i (announced r)) (s j (announced r)) with h | h | h
  · rw [expect_succ_of_lt hjr fun l hl hlj => ?_]
    · simp [winWeight, h.not_gt, h.ne]
    · by_cases hli : l = i
      · rw [hli]; exact h
      · exact hsl l hl hli hlj
  · have htop : topBidders (active r) (fun l => s l (announced r)) = {i, j} := by
      ext l
      rw [mem_topBidders, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, hmax⟩
        by_contra hne
        push Not at hne
        exact absurd (hmax j hjr) (not_le.2 (hsl l hl hne.1 hne.2))
      · have hall : ∀ u ∈ active r, s u (announced r) ≤ s j (announced r) := fun u hu => by
          by_cases hui : u = i
          · rw [hui, h]
          · exact hle u (Finset.mem_erase.2 ⟨hui, hu⟩)
        rintro (rfl | rfl)
        · exact ⟨hi, fun u hu => by rw [h]; exact hall u hu⟩
        · exact ⟨hjr, hall⟩
    rw [expect_succ, htop, Finset.card_pair (Ne.symm hji), Finset.sum_pair (Ne.symm hji), hwin]
    simp only [winWeight, h, lt_irrefl, ↓reduceIte]
    push_cast
    ring
  · rw [expect_succ_of_lt hi fun l hl hli => ?_, hwin]
    · simp [winWeight, h]
    · exact (hle l (Finset.mem_erase.2 ⟨hli, hl⟩)).trans_lt h

/-! ### The last auction -/

/-- The highest bid of the active rivals of `i` after the record `r`. -/
noncomputable def rivalBid (s : ι → List ℝ → ℝ) (r : List (ι × ℝ)) (i : ι) : ℝ :=
  secondRule ι (active r) (fun l => s l (announced r)) i

/-- The payoff of the last second-price auction, for arbitrary plans: if `i` bids more than the
highest rival bid `M` he gets `x - M`, if he bids less he gets nothing, and in a tie he gets a share
of `x - M`. -/
theorem last_second_price {s : ι → List ℝ → ℝ} {i : ι} {r : List (ι × ℝ)} (x : ℝ)
    (hi : i ∈ active r) (h2 : 2 ≤ (active r).card) :
    (rivalBid s r i < s i (announced r) →
      expect (secondRule ι) s (profit i x) 1 r = x - rivalBid s r i) ∧
    (s i (announced r) < rivalBid s r i → expect (secondRule ι) s (profit i x) 1 r = 0) ∧
    ∃ q ∈ Set.Icc (0 : ℝ) 1, expect (secondRule ι) s (profit i x) 1 r =
      q * (x - rivalBid s r i) := by
  have hne : ((active r).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj, hmax⟩ := ((active r).erase i).exists_max_image (fun l => s l (announced r)) hne
  have hM : rivalBid s r i = s j (announced r) := secondRule_eq hj hmax
  have hgen : expect (secondRule ι) s (profit i x) 1 r =
      ((topBidders (active r) fun l => s l (announced r)).card : ℝ)⁻¹ *
        if i ∈ topBidders (active r) (fun l => s l (announced r)) then x - rivalBid s r i
          else 0 := by
    rw [expect_succ]
    congr 1
    have : ∀ w ∈ topBidders (active r) (fun l => s l (announced r)),
        expect (secondRule ι) s (profit i x) 0 (r ++ [(w, secondRule ι (active r)
          (fun l => s l (announced r)) w)]) = if w = i then x - rivalBid s r i else 0 := by
      intro w _
      rw [expect_zero, profit_append, profit_of_mem_active hi, zero_add]
      by_cases hw : w = i
      · subst hw; simp [rivalBid]
      · simp [hw]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  have hcard : 0 < (topBidders (active r) fun l => s l (announced r)).card :=
    (topBidders_nonempty ⟨i, hi⟩ _).card_pos
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [expect_succ_of_lt hi fun l hl hli => ?_, expect_profit_win x hi (by omega)]
    · rfl
    · exact (hmax l (Finset.mem_erase.2 ⟨hli, hl⟩)).trans_lt (hM ▸ h)
  · rw [hgen, ite_eq_right fun h' => ?_, mul_zero]
    exact absurd ((mem_topBidders.1 h').2 j (Finset.mem_of_mem_erase hj))
      (not_le.2 (hM ▸ h))
  · by_cases h : i ∈ topBidders (active r) fun l => s l (announced r)
    · refine ⟨((topBidders (active r) fun l => s l (announced r)).card : ℝ)⁻¹,
        ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hcard)⟩, ?_⟩
      rw [hgen, ite_eq_left h]
    · exact ⟨0, by simp, by rw [hgen, ite_eq_right h]; simp⟩

/-- Changing the plan of `i` does not change the highest rival bid. -/
theorem rivalBid_update (s : ι → List ℝ → ℝ) (r : List (ι × ℝ)) (i : ι) (a : List ℝ → ℝ) :
    rivalBid (Function.update s i a) r i = rivalBid s r i := by
  unfold rivalBid secondRule
  congr 1
  funext l
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase l.2)]

/-- **pp. 222-224** (Krishna). In the last auction of the sequential second-price format it is
weakly dominant to bid the value: after every record, whatever plans the others use, no plan is
better than one that bids the value now. -/
theorem claim_15_last_dominant (s : ι → List ℝ → ℝ) {i : ι} {r : List (ι × ℝ)} {x : ℝ}
    (hi : i ∈ active r) (h2 : 2 ≤ (active r).card) (a : List ℝ → ℝ) :
    expect (secondRule ι) (Function.update s i a) (profit i x) 1 r ≤
      expect (secondRule ι) (Function.update s i fun _ => x) (profit i x) 1 r := by
  obtain ⟨-, -, q, hq, h1⟩ := last_second_price (s := Function.update s i a) x hi h2
  obtain ⟨t1, t2, q', hq', t3⟩ := last_second_price (s := Function.update s i fun _ => x) x hi h2
  rw [rivalBid_update] at h1 t1 t2 t3
  rw [Function.update_self] at t1 t2
  rcases lt_trichotomy (rivalBid s r i) x with h | h | h
  · rw [h1, t1 h]
    exact mul_le_of_le_one_left (by linarith) hq.2
  · rw [h1, t3, h]; simp
  · rw [h1, t2 h]
    exact mul_nonpos_of_nonneg_of_nonpos hq.1 (by linarith)

/-- **pp. 222-224** (Krishna). Every bid other than the value is worse than the value against some
plans of the others, so that bidding the value is the only weakly dominant bid. -/
theorem claim_15_last_dominant_strict {i : ι} {r : List (ι × ℝ)} {x : ℝ} (hi : i ∈ active r)
    (h2 : 2 ≤ (active r).card) {a : List ℝ → ℝ} (ha : a (announced r) ≠ x) :
    ∃ s : ι → List ℝ → ℝ, expect (secondRule ι) (Function.update s i a) (profit i x) 1 r <
      expect (secondRule ι) (Function.update s i fun _ => x) (profit i x) 1 r := by
  set c := (a (announced r) + x) / 2 with hc
  have hne : ((active r).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := hne
  have hr : rivalBid (fun (_ : ι) (_ : List ℝ) => c) r i = c :=
    secondRule_eq hj fun _ _ => le_rfl
  refine ⟨fun _ _ => c, ?_⟩
  obtain ⟨a1, a2, -⟩ := last_second_price (s := Function.update (fun _ _ => c) i a) x hi h2
  obtain ⟨t1, t2, -⟩ := last_second_price
    (s := Function.update (fun _ _ => c) i fun _ => x) x hi h2
  rw [rivalBid_update, hr, Function.update_self] at a1 a2 t1 t2
  rcases lt_or_gt_of_ne ha with h | h
  · rw [a2 (by linarith), t1 (by linarith)]; linarith
  · rw [a1 (by linarith), t2 (by linarith)]; linarith

/-! ### Earlier auctions -/

/-- The plans of bidders `1` and `2`: bidder `1` bids `c` in the first auction, and bidder `2` bids
`d` in the second one; their other bids are lower. -/
noncomputable def rivalPlans (c d : ℝ) (a : List ℝ → ℝ) : Fin 3 → List ℝ → ℝ :=
  ![a, fun h => if h = [] then c else d - 1, fun h => if h = [] then c - 1 else d]

/-- The payoff of bidder `0` with two auctions against `rivalPlans c d`. -/
theorem rivalPlans_payoff (c d x : ℝ) (a : List ℝ → ℝ) : ∃ p : ℝ,
    expect (secondRule (Fin 3)) (rivalPlans c d a) (profit 0 x) 2 [] =
      winWeight (a []) c * (x - c) + (1 - winWeight (a []) c) *
        (winWeight (a [p]) d * (x - d)) := by
  have hact : active ([] : List (Fin 3 × ℝ)) = Finset.univ := active_nil
  set p := secondRule (Fin 3) (active []) (fun l => rivalPlans c d a l (announced [])) 1 with hp
  refine ⟨p, ?_⟩
  have h1 := second_price_step (s := rivalPlans c d a) (i := 0) (j := 1) (m := 1) (r := [])
    (x := x) (by simp) (by simp) (by simp) fun l hl hlj => by
      have : l = 2 := by
        have := Finset.ne_of_mem_erase hl
        omega
      subst this
      simp [rivalPlans]
  have hact1 : active ([] ++ [((1 : Fin 3), p)]) = {0, 2} := by
    rw [active_append, active_nil]; decide
  have h2 := second_price_step (s := rivalPlans c d a) (i := 0) (j := 2) (m := 0)
    (r := [] ++ [((1 : Fin 3), p)]) (x := x) (by rw [hact1]; simp) (by rw [hact1]; simp)
    (by rw [hact1]; decide) fun l hl hlj => by
      rw [hact1] at hl
      have h3 := Finset.ne_of_mem_erase hl
      have h4 := Finset.mem_of_mem_erase hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      tauto
  have hact2 : (0 : Fin 3) ∈ active ([] ++ [((1 : Fin 3), p)] ++ [((2 : Fin 3),
      secondRule (Fin 3) (active ([] ++ [((1 : Fin 3), p)]))
        (fun l => rivalPlans c d a l (announced ([] ++ [((1 : Fin 3), p)]))) 2)]) := by
    rw [active_append, hact1]; decide
  rw [expect_zero, profit_of_mem_active hact2, mul_zero, add_zero] at h2
  rw [h1, ← hp, h2]
  simp [rivalPlans, announced]

/-- **p. 224** (Krishna). "While it is a dominant strategy to bid one's value in the last period,
this is not the case in earlier periods." With two sequential second-price auctions and three
bidders, a bidder with a positive value has no dominant plan at all: for every plan `a` there are
plans of the others against which another plan is better. -/
theorem claim_15_none_dominant {x : ℝ} (hx : 0 < x) (a : List ℝ → ℝ) :
    ∃ (s : Fin 3 → List ℝ → ℝ) (a' : List ℝ → ℝ),
      expect (secondRule (Fin 3)) (Function.update s 0 a) (profit 0 x) 2 [] <
        expect (secondRule (Fin 3)) (Function.update s 0 a') (profit 0 x) 2 [] := by
  have hup : ∀ c d b, Function.update (rivalPlans c d 0) 0 b = rivalPlans c d b := by
    intro c d b
    funext l
    fin_cases l <;> simp [rivalPlans]
  by_cases ha : 0 < a []
  · -- the option value of losing: the second object will be sold at the price `0`
    refine ⟨rivalPlans (a [] / 2) 0 0, fun h => if h = [] then 0 else 1, ?_⟩
    rw [hup, hup]
    obtain ⟨p, hp⟩ := rivalPlans_payoff (a [] / 2) 0 x a
    obtain ⟨p', hp'⟩ := rivalPlans_payoff (a [] / 2) 0 x fun h => if h = [] then 0 else 1
    rw [hp, hp']
    have h1 : winWeight (a []) (a [] / 2) = 1 := ite_eq_left (by linarith)
    have h2 : winWeight 0 (a [] / 2) = 0 := by
      unfold winWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have h3 : winWeight 1 0 = 1 := ite_eq_left one_pos
    simp only [h1, ↓reduceIte, h2, h3, List.cons_ne_nil]
    linarith
  · -- the second object will be too expensive
    refine ⟨rivalPlans (x / 2) (x + 1) 0, fun _ => x, ?_⟩
    rw [hup, hup]
    obtain ⟨p, hp⟩ := rivalPlans_payoff (x / 2) (x + 1) x a
    obtain ⟨p', hp'⟩ := rivalPlans_payoff (x / 2) (x + 1) x fun _ => x
    rw [hp, hp']
    have h1 : winWeight (a []) (x / 2) = 0 := by
      unfold winWeight
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have h2 : winWeight x (x / 2) = 1 := ite_eq_left (by linarith)
    have h3 := (winWeight_mem (a [p]) (x + 1)).1
    simp only [h1, h2]
    linarith

/-- **p. 224** (Krishna). "The strategies in a sequential second-price auction are optimal only if
other bidders also adopt them": the equilibrium strategy of Proposition 15.3 is not optimal against
some plans of the others. -/
theorem claim_15_equilibrium_not_dominant (D : ValueDist) {x : ℝ} (hx : 0 < x) :
    ∃ (s : Fin 3 → List ℝ → ℝ) (a' : List ℝ → ℝ),
      expect (secondRule (Fin 3)) (Function.update s 0 (secondStrategy D 3 2 x)) (profit 0 x) 2 [] <
        expect (secondRule (Fin 3)) (Function.update s 0 a') (profit 0 x) 2 [] :=
  claim_15_none_dominant hx _

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Declining prices when the number of units is uncertain

Krishna, *Auction Theory*, p. 226 (chapter notes, on Jeitschko 1999). At most two units are sold;
at the time of the first auction the bidders only know that a second unit will be sold with
probability `q`. The notes assert that this drives up the price in the first auction, so that prices
decline. Here this is proved for second-price auctions.

* `uncertainStrategy`: bid `(1 - q) x + q β^II_1(x)` first, and the value `x` in the second auction.
* `claim_15_uncertain_equilibrium`: this is a symmetric equilibrium against all plans.
* `claim_15_uncertain_higher`: for `q < 1` the first bid is higher than with a certain second unit.
* `claim_15_uncertain_declining`: for `q < 1` the price in the second auction, if it is held, is on
  average lower than the first price, given the first price; for `q = 1` it is equal on average.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ValueDist}

/-- The first bid if the second unit is sold with probability `q`. -/
noncomputable def uncertainBid (D : ValueDist) (N : ℕ) (q x : ℝ) : ℝ :=
  (1 - q) * x + q * secondBid D N 2 0 x

/-- The strategy: `uncertainBid` in the first auction and the value in the second one. -/
noncomputable def uncertainStrategy (D : ValueDist) (N : ℕ) (q : ℝ) : Strategy :=
  fun x h => if h = [] then uncertainBid D N q x else x

/-- The expected profit of bidder `i` with the value `x` and the plan `a`, if the others follow `σ`
and a second unit is sold with probability `q`. -/
noncomputable def uncertainPayoff (R : PriceRule ι) (D : ValueDist) (σ : Strategy) (q : ℝ) (i : ι)
    (x : ℝ) (a : List ℝ → ℝ) : ℝ :=
  ∫ y, ((1 - q) * expect R (plansAt σ i a y) (profit i x) 1 [] +
    q * expect R (plansAt σ i a y) (profit i x) 2 []) ∂(Measure.pi fun _ : ι => D.law)

theorem isBidFunction_uncertainBid (D : ValueDist) {N : ℕ} (hN : 2 < N) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : IsBidFunction D.ω (uncertainBid D N q) := by
  have h := isBidFunction_secondBid D hN 0
  have hq1 := sub_nonneg.2 hq.2
  refine ⟨(continuous_const.mul continuous_id).add (continuous_const.mul h.cont),
    fun x y hxy => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hxy hq1) (mul_le_mul_of_nonneg_left (h.mono hxy)
      hq.1)
  · have h1 := h.strict hx hy hxy
    unfold uncertainBid
    rcases hq.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 h0, mul_le_mul_of_nonneg_left hxy.le hq1]
  · simp [uncertainBid, h.zero]

/-- The highest and the second-highest value of the rivals of `i`. -/
noncomputable def topTwo (i : ι) (y : ι → ℝ) : ℝ × ℝ :=
  (kth (Finset.univ.erase i) 1 y, kth (Finset.univ.erase i) 2 y)

/-- The profit in terms of the two highest values of the rivals, if the second bid is optimal. -/
noncomputable def uncertainProfit (D : ValueDist) (N : ℕ) (q x b : ℝ) (z : ℝ × ℝ) : ℝ :=
  winWeight b (uncertainBid D N q z.1) * (x - uncertainBid D N q z.1) +
    (1 - winWeight b (uncertainBid D N q z.1)) * (q * max (x - z.2) 0)

theorem topTwo_le (hN : 2 < Fintype.card ι) (i : ι) (y : ι → ℝ) :
    (topTwo i y).2 ≤ (topTwo i y).1 := by
  have hcE : 2 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
  have h1 := (kth_le_iff (A := Finset.univ.erase i) (m := 1) le_rfl (by omega) y _).1
    (le_refl (topTwo i y).1)
  exact (kth_le_iff (by norm_num) hcE y _).2 (by omega)

/-- The payoff at given values of the others: at most `uncertainProfit`, with equality for
`uncertainStrategy`. -/
theorem uncertain_pointwise (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    (x : ℝ) {y : ι → ℝ} (hy : Function.Injective y) (hyω : ∀ l, y l ∈ closedSupport D.ω) :
    (∀ a : List ℝ → ℝ,
      (1 - q) * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i a y)
          (profit i x) 1 [] +
        q * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i a y)
          (profit i x) 2 [] ≤
      uncertainProfit D (Fintype.card ι) q x (a []) (topTwo i y)) ∧
    (1 - q) * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i
          (uncertainStrategy D (Fintype.card ι) q x) y) (profit i x) 1 [] +
        q * expect (secondRule ι) (plansAt (uncertainStrategy D (Fintype.card ι) q) i
          (uncertainStrategy D (Fintype.card ι) q x) y) (profit i x) 2 [] =
      uncertainProfit D (Fintype.card ι) q x (uncertainBid D (Fintype.card ι) q x)
        (topTwo i y) := by
  set N := Fintype.card ι with hNdef
  set σ := uncertainStrategy D N q with hσ
  have hcE : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.erase i).exists_max_image y
    (Finset.card_pos.1 (by omega))
  have hji := Finset.ne_of_mem_erase hj
  have h1 : (topTwo i y).1 = y j := kth_one_of_forall_le hj hmax
  have h2 : (topTwo i y).2 = kth ((Finset.univ.erase i).erase j) 1 y :=
    kth_succ_of_forall_le le_rfl (by omega) hj hmax
  have hβ := (isBidFunction_uncertainBid D hN hq).strict
  have hstep : ∀ (a : List ℝ → ℝ) (m : ℕ), m + 1 ≤ N → ∃ p,
      expect (secondRule ι) (plansAt σ i a y) (profit i x) (m + 1) [] =
        winWeight (a []) (uncertainBid D N q (y j)) * (x - uncertainBid D N q (y j)) +
          (1 - winWeight (a []) (uncertainBid D N q (y j))) *
            expect (secondRule ι) (plansAt σ i a y) (profit i x) m [(j, p)] := by
    intro a m hm
    have hs : ∀ l, l ≠ i → plansAt σ i a y l (announced ([] : List (ι × ℝ))) =
        uncertainBid D N q (y l) :=
      fun l hl => by rw [plansAt_of_ne _ _ _ hl]; simp [hσ, uncertainStrategy]
    have h := second_price_step (s := plansAt σ i a y) (i := i) (j := j) (m := m) (r := []) (x := x)
      (by simp) (by rw [active_nil, Finset.card_univ]; exact hm) (by rw [active_nil]; exact hj)
      fun l hl hlj => by
        rw [active_nil] at hl
        rw [hs l (Finset.ne_of_mem_erase hl), hs j hji]
        exact hβ (hyω l) (hyω j) (lt_of_le_of_ne (hmax l hl) fun h => hlj (hy h))
    rw [hs j hji, plansAt_self, announced_nil] at h
    exact ⟨_, h⟩
  -- the second auction
  have hact : ∀ p : ℝ, active [((j : ι), p)] = Finset.univ.erase j := fun p => by
    have := active_append ([] : List (ι × ℝ)) j p
    simpa using this
  have hiact : ∀ p : ℝ, i ∈ active [((j : ι), p)] := fun p => by
    rw [hact]; exact Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩
  have hcact : ∀ p : ℝ, 2 ≤ (active [((j : ι), p)]).card := fun p => by
    rw [hact, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]; omega
  have hriv : ∀ (a : List ℝ → ℝ) (p : ℝ), rivalBid (plansAt σ i a y) [(j, p)] i =
      (topTwo i y).2 := by
    intro a p
    have h3 : rivalBid (plansAt σ i a y) [(j, p)] i = kth ((active [(j, p)]).erase i) 1
        (fun l => plansAt σ i a y l (announced [(j, p)])) := rfl
    rw [h2, h3, hact, Finset.erase_right_comm]
    refine kth_congr 1 fun l hl => ?_
    rw [plansAt_of_ne _ _ _ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))]
    simp [hσ, uncertainStrategy, announced]
  have hzero : ∀ (a : List ℝ → ℝ) (p : ℝ),
      expect (secondRule ι) (plansAt σ i a y) (profit i x) 0 [(j, p)] = 0 := fun a p => by
    rw [expect_zero, profit_of_mem_active (hiact p)]
  constructor
  · intro a
    obtain ⟨p, hp⟩ := hstep a 0 (by omega)
    obtain ⟨p', hp'⟩ := hstep a 1 (by omega)
    obtain ⟨-, -, w, hw, hlast⟩ := last_second_price (s := plansAt σ i a y) x (hiact p') (hcact p')
    rw [hriv] at hlast
    have hle : w * (x - (topTwo i y).2) ≤ max (x - (topTwo i y).2) 0 := by
      rcases le_total 0 (x - (topTwo i y).2) with h | h
      · exact (mul_le_of_le_one_left h hw.2).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hw.1 h).trans (le_max_right _ _)
    have hW := winWeight_mem (a []) (uncertainBid D N q (y j))
    rw [hp, hp', hzero, hlast, uncertainProfit, h1]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hq.1)
      (sub_nonneg.2 hW.2)
    linarith
  · obtain ⟨p, hp⟩ := hstep (σ x) 0 (by omega)
    obtain ⟨p', hp'⟩ := hstep (σ x) 1 (by omega)
    obtain ⟨t1, t2, w, -, t3⟩ := last_second_price (s := plansAt σ i (σ x) y) x (hiact p')
      (hcact p')
    have hbid : plansAt σ i (σ x) y i (announced [((j : ι), p')]) = x := by
      rw [plansAt_self]; simp [hσ, uncertainStrategy, announced]
    rw [hriv, hbid] at t1 t2
    rw [hriv] at t3
    have hlast : expect (secondRule ι) (plansAt σ i (σ x) y) (profit i x) 1 [(j, p')] =
        max (x - (topTwo i y).2) 0 := by
      rcases lt_trichotomy (topTwo i y).2 x with h | h | h
      · rw [t1 h, max_eq_left (by linarith)]
      · rw [t3, h]; simp
      · rw [t2 h, max_eq_right (by linarith)]
    have h0 : σ x [] = uncertainBid D N q x := by simp [hσ, uncertainStrategy]
    rw [hp, hp', hzero, hlast, uncertainProfit, h1, h0]
    ring

theorem measurable_winWeight {b : ℝ} : Measurable fun c : ℝ => winWeight b c :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const
      measurable_const)

/-- **p. 226** (Krishna, on Jeitschko 1999). Two second-price auctions, the second of which is held
with probability `q`: to bid `(1 - q) x + q β^II_1(x)` in the first auction and the value in the
second one is a symmetric equilibrium, against all plans. For `q = 1` this is Proposition 15.3 for
`K = 2`. -/
theorem claim_15_uncertain_equilibrium (hD : Integrable (fun x => x) D.law)
    (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : ι) {x : ℝ}
    (hx : x ∈ closedSupport D.ω) (a : List ℝ → ℝ) :
    uncertainPayoff (secondRule ι) D (uncertainStrategy D (Fintype.card ι) q) q i x a ≤
      uncertainPayoff (secondRule ι) D (uncertainStrategy D (Fintype.card ι) q) q i x
        (uncertainStrategy D (Fintype.card ι) q x) := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  set N := Fintype.card ι with hNdef
  set P : Measure (ι → ℝ) := Measure.pi fun _ : ι => D.law with hP
  have hcE : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hBF := isBidFunction_uncertainBid D hN hq
  have hSB := isBidFunction_secondBid D hN 0
  have hbm : Measurable (uncertainBid D N q) := hBF.cont.measurable
  have hm1 : Measurable fun y : ι → ℝ => (topTwo i y).1 := measurable_kth _ _
  have hm2 : Measurable fun y : ι → ℝ => (topTwo i y).2 := measurable_kth _ _
  have hi1 : Integrable (fun y : ι → ℝ => (topTwo i y).1) P := integrable_kth hD _ _
  have hi2 : Integrable (fun y : ι → ℝ => (topTwo i y).2) P := integrable_kth hD _ _
  have hmem1 : ∀ᵐ y ∂P, (topTwo i y).1 ∈ closedSupport D.ω := by
    filter_upwards [ae_mem_support (ι := ι) D] with y hy
    obtain ⟨j, -, hj⟩ := exists_kth_eq (A := Finset.univ.erase i) (m := 1) le_rfl (by omega) y
    change kth _ 1 y ∈ _
    rw [hj]
    exact openSupport_subset_closedSupport _ (hy j)
  have hbound : ∀ t : ℝ, 0 ≤ t → uncertainBid D N q t ∈ Set.Icc 0 t := fun t ht => by
    refine ⟨hBF.nonneg (E := D) ht, ?_⟩
    have h1 : secondBid D N 2 0 t ≤ t := restMean_le D _ _ (by omega) ht
    unfold uncertainBid
    nlinarith [mul_le_mul_of_nonneg_left h1 hq.1]
  have hiS : Integrable (fun y : ι → ℝ => secondBid D N 2 0 (topTwo i y).1) P := by
    refine hi1.mono' (hSB.cont.measurable.comp hm1).aestronglyMeasurable ?_
    filter_upwards [hmem1] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hSB.nonneg (E := D) hy.1)]
    exact restMean_le D _ _ (by omega) hy.1
  have hib : Integrable (fun y : ι → ℝ => uncertainBid D N q (topTwo i y).1) P :=
    (hi1.const_mul (1 - q)).add (hiS.const_mul q)
  have hWm : ∀ b, Measurable fun y : ι → ℝ => winWeight b (uncertainBid D N q (topTwo i y).1) :=
    fun b => measurable_winWeight.comp (hbm.comp hm1)
  have hWb : ∀ b, ∀ᵐ y ∂P, ‖winWeight b (uncertainBid D N q (topTwo i y).1)‖ ≤ 1 := fun b =>
    Filter.Eventually.of_forall fun y => by
      have h := winWeight_mem b (uncertainBid D N q (topTwo i y).1)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2
  have hWb' : ∀ b, ∀ᵐ y ∂P, ‖1 - winWeight b (uncertainBid D N q (topTwo i y).1)‖ ≤ 1 := fun b =>
    Filter.Eventually.of_forall fun y => by
      have h := winWeight_mem b (uncertainBid D N q (topTwo i y).1)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h.2)]; linarith [h.1]
  have hU : ∀ b, Integrable (fun y => uncertainProfit D N q x b (topTwo i y)) P := fun b => by
    refine Integrable.add (((integrable_const x).sub hib).bdd_mul (hWm b).aestronglyMeasurable
      (hWb b)) (Integrable.bdd_mul ?_ (measurable_const.sub (hWm b)).aestronglyMeasurable (hWb' b))
    exact (((integrable_const x).sub hi2).sup (integrable_const 0)).const_mul q
  -- the average of `Y_2 - β^II_1(Y_1)` is zero, also after multiplication with functions of `Y_1`
  have hrank : ∀ g : ℝ → ℝ, Measurable g → (∀ t, |g t| ≤ 1) →
      ∫ y, g (topTwo i y).1 * ((topTwo i y).2 - secondBid D N 2 0 (topTwo i y).1) ∂P = 0 := by
    intro g hg hgb
    have h := setIntegral_rank (ι := ι) hD 1 0 (Finset.univ.erase i) Set.univ (fun z => g (z 0))
      isLowerSet_univ (hg.comp (measurable_pi_apply 0)) ⟨1, fun z => hgb _⟩ (by omega)
    rw [below_univ, setIntegral_univ, setIntegral_univ, hcE] at h
    have hgi : ∀ {f : (ι → ℝ) → ℝ}, Integrable f P →
        Integrable (fun y => g (topTwo i y).1 * f y) P := fun hf =>
      hf.bdd_mul (c := 1) (hg.comp hm1).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hgb _)
    simp only [mul_sub]
    rw [integral_sub (hgi hi2) (hgi hiS), sub_eq_zero]
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · rfl
  have hstar : uncertainPayoff (secondRule ι) D (uncertainStrategy D N q) q i x
      (uncertainStrategy D N q x) =
        ∫ y, uncertainProfit D N q x (uncertainBid D N q x) (topTwo i y) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_injective (ι := ι) D.law, ae_mem_support (ι := ι) D] with y hy hyω
    exact (uncertain_pointwise hN hq x hy fun l => openSupport_subset_closedSupport _ (hyω l)).2
  rw [hstar]
  -- winning is worth more than losing on average iff the own value is higher
  have hcmp : ∀ b, ∫ y, uncertainProfit D N q x b (topTwo i y) ∂P ≤
      ∫ y, uncertainProfit D N q x (uncertainBid D N q x) (topTwo i y) ∂P := by
    intro b
    set g : ℝ → ℝ := fun t => winWeight (uncertainBid D N q x) (uncertainBid D N q t) -
      winWeight b (uncertainBid D N q t) with hg
    have hgm : Measurable g :=
      (measurable_winWeight.comp hbm).sub (measurable_winWeight.comp hbm)
    have hgb : ∀ t, |g t| ≤ 1 := fun t => by
      have h1 := winWeight_mem (uncertainBid D N q x) (uncertainBid D N q t)
      have h2 := winWeight_mem b (uncertainBid D N q t)
      rw [abs_le]; constructor <;> simp only [hg] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h0 := hrank g hgm hgb
    have hint0 : Integrable (fun y => g (topTwo i y).1 * ((topTwo i y).2 -
        secondBid D N 2 0 (topTwo i y).1)) P := (hi2.sub hiS).bdd_mul (c := 1)
      (hgm.comp hm1).aestronglyMeasurable (Filter.Eventually.of_forall fun y => hgb _)
    have hle : ∫ y, (uncertainProfit D N q x b (topTwo i y) + q * (g (topTwo i y).1 *
        ((topTwo i y).2 - secondBid D N 2 0 (topTwo i y).1))) ∂P ≤
        ∫ y, uncertainProfit D N q x (uncertainBid D N q x) (topTwo i y) ∂P := by
      refine integral_mono_ae ((hU b).add (hint0.const_mul q)) (hU _) ?_
      filter_upwards [hmem1] with y hy
      set t := (topTwo i y).1
      set u := (topTwo i y).2
      have hW := winWeight_mem b (uncertainBid D N q t)
      have hmax := le_max_left (x - u) 0
      have hmul := mul_le_mul_of_nonneg_left hmax hq.1
      have hq1 := sub_nonneg.2 hq.2
      have hexp : x - uncertainBid D N q t - q * (x - u) =
          (1 - q) * (x - t) + q * (u - secondBid D N 2 0 t) := by unfold uncertainBid; ring
      change uncertainProfit D N q x b (t, u) + _ ≤ uncertainProfit D N q x _ (t, u)
      simp only [uncertainProfit, hg]
      rcases lt_trichotomy t x with h | h | h
      · have hw : winWeight (uncertainBid D N q x) (uncertainBid D N q t) = 1 :=
          ite_eq_left (hBF.strict hy hx h)
        have hut : u ≤ t := topTwo_le hN i y
        rw [hw, max_eq_left (by linarith)]
        have h1 : 0 ≤ (1 - winWeight b (uncertainBid D N q t)) * ((1 - q) * (x - t)) :=
          mul_nonneg (sub_nonneg.2 hW.2) (mul_nonneg hq1 (by linarith))
        have h2 : (1 - winWeight b (uncertainBid D N q t)) *
            (x - uncertainBid D N q t - q * (x - u)) =
          (1 - winWeight b (uncertainBid D N q t)) * ((1 - q) * (x - t)) +
            (1 - winWeight b (uncertainBid D N q t)) * (q * (u - secondBid D N 2 0 t)) := by
          rw [hexp]; ring
        linarith
      · rw [h]
        have h3 : uncertainBid D N q x = (1 - q) * x + q * secondBid D N 2 0 x := rfl
        have hux : u ≤ x := (topTwo_le hN i y).trans h.le
        rw [max_eq_left (by linarith), h3]
        refine le_of_eq ?_
        ring
      · have hlt := hBF.strict hx hy h
        have hw : winWeight (uncertainBid D N q x) (uncertainBid D N q t) = 0 := by
          unfold winWeight
          rw [ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]
        rw [hw]
        have h1 : winWeight b (uncertainBid D N q t) * ((1 - q) * (x - t)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hW.1
            (mul_nonpos_of_nonneg_of_nonpos hq1 (by linarith))
        have h2 : winWeight b (uncertainBid D N q t) *
            (x - uncertainBid D N q t - q * (x - u)) =
          winWeight b (uncertainBid D N q t) * ((1 - q) * (x - t)) +
            winWeight b (uncertainBid D N q t) * (q * (u - secondBid D N 2 0 t)) := by
          rw [hexp]; ring
        have h3 := mul_le_mul_of_nonneg_left hmul hW.1
        linarith
    rwa [integral_add (hU b) (hint0.const_mul q), integral_const_mul, h0, mul_zero,
      add_zero] at hle
  rw [uncertainPayoff]
  by_cases hint : Integrable (fun y => (1 - q) * expect (secondRule ι)
      (plansAt (uncertainStrategy D N q) i a y) (profit i x) 1 [] + q * expect (secondRule ι)
      (plansAt (uncertainStrategy D N q) i a y) (profit i x) 2 []) P
  · refine (integral_mono_ae hint (hU (a [])) ?_).trans (hcmp _)
    filter_upwards [ae_injective (ι := ι) D.law, ae_mem_support (ι := ι) D] with y hy hyω
    exact (uncertain_pointwise hN hq x hy fun l =>
      openSupport_subset_closedSupport _ (hyω l)).1 a
  · rw [integral_undef hint]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hmem1] with y hy
    have hW := winWeight_mem (uncertainBid D N q x) (uncertainBid D N q (topTwo i y).1)
    have h2 : 0 ≤ (1 - winWeight (uncertainBid D N q x) (uncertainBid D N q (topTwo i y).1)) *
        (q * max (x - (topTwo i y).2) 0) :=
      mul_nonneg (sub_nonneg.2 hW.2) (mul_nonneg hq.1 (le_max_right _ _))
    refine add_nonneg ?_ h2
    rcases le_or_gt (topTwo i y).1 x with h | h
    · exact mul_nonneg hW.1 (sub_nonneg.2 ((hbound _ hy.1).2.trans h))
    · have hlt := hBF.strict hx hy h
      have hw : winWeight (uncertainBid D N q x) (uncertainBid D N q (topTwo i y).1) = 0 := by
        unfold winWeight
        rw [ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]
      rw [hw, zero_mul]

/-! ### Prices -/

/-- **p. 226** (Krishna). Uncertainty about the second unit drives up the first bid. -/
theorem claim_15_uncertain_higher (D : ValueDist) {N : ℕ} (hN : 2 < N) {q : ℝ} (hq : q < 1) {x : ℝ}
    (hx : 0 < x) : secondBid D N 2 0 x < uncertainBid D N q x := by
  have h : secondBid D N 2 0 x < x := by
    have := restMean_lt D (r := N - 2 - 0) (q := 0) (by omega) hx
    exact this
  unfold uncertainBid
  nlinarith

/-- The prices of the two auctions: the bid of the bidder with the second-highest value, and the
third-highest value. -/
theorem uncertain_prices (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 1 0 v =
          uncertainBid D (Fintype.card ι) q (orderStat 2 v) ∧
        pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 2 0 v =
          uncertainBid D (Fintype.card ι) q (orderStat 2 v) ∧
        pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 2 1 v =
          orderStat 3 v := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_injective (ι := ι) D.law, ae_mem_support (ι := ι) D] with v hv hvω
  have hvω' := fun j => openSupport_subset_closedSupport _ (hvω j)
  obtain ⟨w, hw⟩ := exists_isRanking v
  set N := Fintype.card ι with hNdef
  have hβ := (isBidFunction_uncertainBid D hN hq).strict
  set p : ℕ → ℝ := fun k => if k = 0 then uncertainBid D N q (v (w 1)) else v (w (k + 1)) with hp
  have hmono : ∀ h, ∀ i j, v i < v j →
      uncertainStrategy D N q (v i) h < uncertainStrategy D N q (v j) h := fun h i j hij => by
    unfold uncertainStrategy
    split_ifs
    · exact hβ (hvω' i) (hvω' j) hij
    · exact hij
  have hpath : ∀ K ≤ 2, ∀ Φ : List (ι × ℝ) → ℝ, expect (secondRule ι)
      (fun j => uncertainStrategy D N q (v j)) Φ K [] = Φ (saleRecord w p K) := by
    intro K hK Φ
    refine expect_saleRecord fun k hk => ?_
    have hmem := hw.self_mem_active (p := p) (le_refl k) (show k < Fintype.card ι by omega)
    have hmem' := hw.self_mem_active (p := p) (Nat.le_succ k)
      (show k + 1 < Fintype.card ι by omega)
    have hne : w (k + 1) ≠ w k := fun h => by
      have := hw.injOn (show k + 1 < Fintype.card ι by omega) (by omega) h
      omega
    refine ⟨hmem, fun j hj hjw => ?_, ?_⟩
    · obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj
      refine hmono _ _ _ (hw.lt hv (lt_of_le_of_ne hkl fun h => hjw (h ▸ rfl)) hl)
    · rw [secondRule_eq (l' := w (k + 1)) (Finset.mem_erase.2 ⟨hne, hmem'⟩) fun j hj => ?_]
      · by_cases hk0 : k = 0
        · subst hk0; simp [hp, uncertainStrategy]
        · have : announced (saleRecord w p k) ≠ [] := by
            rw [← List.length_pos_iff_ne_nil, length_announced, length_saleRecord]; omega
          have e : ∀ j, uncertainStrategy D N q (v j) (announced (saleRecord w p k)) = v j :=
            fun j => ite_eq_right this
          exact (e _).trans (by simp only [hp, hk0, ↓reduceIte])
      · obtain ⟨hjk, hj'⟩ := Finset.mem_erase.1 hj
        obtain ⟨l, hkl, hl, rfl⟩ := hw.mem_active hj'
        have hlk : k < l := lt_of_le_of_ne hkl fun h => hjk (h ▸ rfl)
        rcases (show k + 1 ≤ l from hlk).eq_or_lt with h | h
        · rw [h]
        · exact (hmono _ _ _ (hw.lt hv h hl)).le
  have h1 : v (w 1) = orderStat 2 v := hw.value (by omega)
  have h2 : v (w 2) = orderStat 3 v := hw.value (by omega)
  unfold pricePath
  refine ⟨?_, ?_, ?_⟩
  · rw [hpath 1 (by omega), priceAt_saleRecord _ _ (by omega), ← h1]; simp [hp]
  · rw [hpath 2 le_rfl, priceAt_saleRecord _ _ (by omega), ← h1]; simp [hp]
  · rw [hpath 2 le_rfl, priceAt_saleRecord _ _ (by omega), ← h2]; simp [hp]

/-- **p. 226** (Krishna, on Jeitschko 1999). Prices decline: if the second auction is held, then
given the first price `P₁` (and even given the two highest values), the expected second price is
`P₁ - (1 - q) (X₂ - β^II_1(X₂))`, where `X₂` is the second-highest value. For `q < 1` this is almost
surely less than `P₁`. -/
theorem claim_15_uncertain_declining (hD : Integrable (fun x => x) D.law)
    (hN : 2 < Fintype.card ι) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ((Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
        (uncertainStrategy D (Fintype.card ι) q) 2 1 | topInfo ι 2]
      =ᵐ[Measure.pi fun _ => D.law] fun v => secondBid D (Fintype.card ι) 2 0 (orderStat 2 v)) ∧
    (∀ᵐ v ∂(Measure.pi fun _ : ι => D.law),
      (Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
        (uncertainStrategy D (Fintype.card ι) q) 2 1 | topInfo ι 2] v <
      pricePath (secondRule ι) (uncertainStrategy D (Fintype.card ι) q) 2 0 v) := by
  have := D.isProbabilityMeasure_law
  have hprices := uncertain_prices (D := D) (ι := ι) hN ⟨hq.1, hq.2.le⟩
  have h := condExp_orderStat (ι := ι) hD (k := 1) (q := 1) (by omega)
  have h1 : (Measure.pi fun _ : ι => D.law)[pricePath (secondRule ι)
        (uncertainStrategy D (Fintype.card ι) q) 2 1 | topInfo ι 2]
      =ᵐ[Measure.pi fun _ => D.law] fun v => secondBid D (Fintype.card ι) 2 0 (orderStat 2 v) :=
    (condExp_congr_ae (hprices.mono fun v hv => hv.2.2)).trans h.symm
  refine ⟨h1, ?_⟩
  filter_upwards [h1, hprices, ae_mem_support (ι := ι) D] with v e1 e2 hv
  rw [e1, e2.2.1]
  obtain ⟨j, hj⟩ := exists_orderStat_eq (k := 2) (by norm_num) (by omega) v
  exact claim_15_uncertain_higher D hN hq.2 (hj ▸ (hv j).1)

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples of sequential auctions

Krishna, *Auction Theory*, pp. 219-220, 223-224.

* `power_restMean`: if `F(x) = x^m` on `[0, 1]`, all bids are linear in the value.
* `example_15_1`, `example_15_2`: the bids for uniform values, and the slopes in Figures 15.1 and
  15.2 (`K = 3`, `N = 5`).
* `problem_15_1_a`, `problem_15_1_b`: the equilibria for `F(x) = x²`, `N = 3`, `K = 2`.
* `problem_15_1_c`: the distribution functions of the prices; the price in the second first-price
  auction has the same distribution as the price in the first second-price auction, and all four
  prices have the mean `16/35`.
* `second_prices_riskier`: for every distribution and every `K`, in each auction the price of the
  second-price format is a mean-preserving spread of the price of the first-price format.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist Krishna.PrivateValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Power distributions -/

/-- The slope of `restMean D r q` if `F(x) = x^m`: a product of `q` factors. -/
noncomputable def powerSlope (m : ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | r, q + 1 => powerSlope m (r - 1) q * ((m * r : ℕ) / ((m * r : ℕ) + 1))

/-- The distribution of `D` is `F(x) = x^m` on `[0, 1]`, with density `m x^{m-1}`. -/
structure IsPower (D : ValueDist) (m : ℕ) : Prop where
  pos : 1 ≤ m
  support : D.ω = ((1 : ℝ) : EReal)
  cdf : ∀ x ∈ Set.Icc (0 : ℝ) 1, D.F x = x ^ m
  density : ∀ x ∈ Set.Ioo (0 : ℝ) 1, D.f x = m * x ^ (m - 1)

theorem isPower_uniform : IsPower (uniformDist 1 one_pos) 1 where
  pos := le_rfl
  support := rfl
  cdf x hx := by rw [uniformDist_F one_pos hx]; simp
  density x hx := by rw [uniformDist_f one_pos hx]; simp

theorem isPower_square : IsPower (powerDist 2 two_pos) 2 where
  pos := by norm_num
  support := rfl
  cdf x hx := by rw [powerDist_F two_pos hx]; norm_cast
  density x hx := by
    rw [powerDist_f two_pos hx]
    norm_num

theorem power_restMean {D : ValueDist} {m : ℕ} (hD : IsPower D m) (q : ℕ) :
    ∀ r, q ≤ r → ∀ x ∈ Set.Icc (0 : ℝ) 1, restMean D r q x = powerSlope m r q * x := by
  induction q with
  | zero => intro r _ x _; simp [restMean_zero, powerSlope]
  | succ q ih =>
    intro r hr x hx
    have hr1 : 1 ≤ r := by omega
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, (isBidFunction_restMean D (q + 1) r hr).zero, mul_zero]
    have hm := hD.pos
    obtain ⟨n, hn⟩ : ∃ n, m * r = n + 1 := ⟨m * r - 1, by
      have := Nat.mul_pos hm hr1; omega⟩
    have hint : ∫ t in (0 : ℝ)..x, restMean D (r - 1) q t * (highestDist D r hr1).f t =
        ∫ t in (0 : ℝ)..x, powerSlope m (r - 1) q * (m * r : ℕ) * t ^ (n + 1) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hx.1 fun t ht => ?_
      have ht1 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
      change restMean D (r - 1) q t * highestPDF D r t = _
      rw [ih (r - 1) (by omega) t ⟨ht1.1.le, ht1.2.le⟩, highestPDF,
        hD.cdf t ⟨ht1.1.le, ht1.2.le⟩, hD.density t ht1]
      have hexp : t * ((t ^ m) ^ (r - 1) * t ^ (m - 1)) = t ^ (n + 1) := by
        rw [← pow_mul, ← pow_add, ← pow_succ']
        congr 1
        obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
      rw [← hexp]
      push_cast
      ring
    rw [restMean_succ_eq D hr1 q, ValueDist.condBelow, highestDist_F, hint,
      intervalIntegral.integral_const_mul, integral_pow, hD.cdf x hx, ← pow_mul, hn]
    have hx0 := (pow_pos h0 (n + 1)).ne'
    have hn2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    simp only [powerSlope, hn]
    push_cast
    rw [pow_succ x (n + 1)]
    field_simp
    ring

theorem uniform_slope (q : ℕ) : ∀ r, q ≤ r → powerSlope 1 r q = ((r : ℝ) + 1 - q) / (r + 1) := by
  induction q with
  | zero =>
    intro r _
    have : ((r : ℝ) + 1) ≠ 0 := by positivity
    simp [powerSlope, this]
  | succ q ih =>
    intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [powerSlope, Nat.add_sub_cancel, ih s (by omega)]
    push_cast
    have : ((s : ℝ) + 1) ≠ 0 := by positivity
    have : ((s : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- **Example 15.1** (Krishna, p. 219). For uniform values, the bid in auction `k + 1` of the
sequential first-price auctions is `(N - K) / (N - k) x`; in the book's numbering
`β_k(x) = (N - K) / (N - k + 1) x`. In the last auction it is `(N - K) / (N - K + 1) x`. -/
theorem example_15_1 {N K k : ℕ} (hK : K < N) (hk : k < K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstBid (uniformDist 1 one_pos) N K k x = ((N : ℝ) - K) / (N - k) * x := by
  rw [firstBid, power_restMean isPower_uniform _ _ (by omega) x hx, uniform_slope _ _ (by omega)]
  have h1 : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have h2 : ((K - k : ℕ) : ℝ) = K - k := Nat.cast_sub hk.le
  rw [h1, h2]
  congr 1
  congr 1 <;> ring

/-- **Example 15.1** (Krishna, p. 219): the bid in the last auction. -/
theorem example_15_1_last {N K : ℕ} (hK : K + 1 < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstBid (uniformDist 1 one_pos) N (K + 1) K x =
      ((N : ℝ) - (K + 1 : ℕ)) / (N - (K + 1 : ℕ) + 1) * x := by
  rw [example_15_1 hK (Nat.lt_succ_self K) hx]
  push_cast
  congr 2
  ring

/-- **Figure 15.1** (Krishna, p. 220): for `K = 3` and `N = 5` the slopes are `2/5`, `1/2`,
`2/3`. -/
theorem example_15_1_figure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    firstBid (uniformDist 1 one_pos) 5 3 0 x = 2 / 5 * x ∧
    firstBid (uniformDist 1 one_pos) 5 3 1 x = 1 / 2 * x ∧
    firstBid (uniformDist 1 one_pos) 5 3 2 x = 2 / 3 * x := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [example_15_1 (by norm_num) (by norm_num) hx] <;> norm_num

/-- **Example 15.2** (Krishna, p. 223). For uniform values, the bid in auction `k + 1 < K` of the
sequential second-price auctions is `(N - K) / (N - k - 1) x`; in the book's numbering
`β_k(x) = (N - K) / (N - k) x`. In the last auction it is `x`. -/
theorem example_15_2 {N K : ℕ} (hK : K < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ k, k + 1 < K → secondBid (uniformDist 1 one_pos) N K k x =
      ((N : ℝ) - K) / (N - (k + 1 : ℕ)) * x) ∧
    ∀ k, k + 1 = K → secondBid (uniformDist 1 one_pos) N K k x = x :=
  ⟨fun k hk => by rw [secondBid_eq_firstBid, example_15_1 hK hk hx],
    fun _ hk => secondBid_last _ _ hk.ge x⟩

/-- **Figure 15.2** (Krishna, p. 223): for `K = 3` and `N = 5` the slopes are `1/2`, `2/3`, `1`. -/
theorem example_15_2_figure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    secondBid (uniformDist 1 one_pos) 5 3 0 x = 1 / 2 * x ∧
    secondBid (uniformDist 1 one_pos) 5 3 1 x = 2 / 3 * x ∧
    secondBid (uniformDist 1 one_pos) 5 3 2 x = x := by
  obtain ⟨h1, h2⟩ := example_15_2 (N := 5) (K := 3) (by norm_num) hx
  refine ⟨?_, ?_, h2 2 rfl⟩
  · rw [h1 0 (by norm_num)]; norm_num
  · rw [h1 1 (by norm_num)]; norm_num

theorem power_integrable {D : ValueDist} {m : ℕ} (hD : IsPower D m) :
    Integrable (fun x => x) D.law := by
  have := D.isProbabilityMeasure_law
  refine Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable ?_
  filter_upwards [D.ae_mem_openSupport] with x hx
  rw [hD.support, openSupport_coe] at hx
  rw [Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

/-- The equilibria of Examples 15.1 and 15.2. -/
theorem example_15_1_2_equilibrium {K : ℕ} (h1 : 1 ≤ K) (hK : K < Fintype.card ι) :
    IsSymmetricEq (firstRule ι) (uniformDist 1 one_pos) K
      (firstStrategy (uniformDist 1 one_pos) (Fintype.card ι) K) ∧
    IsSymmetricEq (secondRule ι) (uniformDist 1 one_pos) K
      (secondStrategy (uniformDist 1 one_pos) (Fintype.card ι) K) :=
  ⟨firstStrategy_isSymmetricEq (power_integrable isPower_uniform) h1 hK,
    secondStrategy_isSymmetricEq (power_integrable isPower_uniform) h1 hK⟩

/-! ### Problem 15.1 -/

/-- The distribution `F(x) = x²` on `[0, 1]` of Problem 15.1. -/
noncomputable abbrev squareDist : ValueDist := powerDist 2 two_pos

/-- **Problem 15.1 (a)** (Krishna, p. 224). For `F(x) = x²` on `[0, 1]`, three bidders and two
objects, the bids `β₁(x) = 8x/15` in the first auction and, as long as no lower value has been
revealed, `β₂(x) = 2x/3` in the second one are a symmetric equilibrium of the sequential first-price
auctions. -/
theorem problem_15_1_a :
    IsSymmetricEq (firstRule (Fin 3)) squareDist 2 (firstStrategy squareDist 3 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, firstStrategy squareDist 3 2 x [] = 8 / 15 * x) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc x 1,
      firstStrategy squareDist 3 2 x [8 / 15 * y₁] = 2 / 3 * x := by
  have h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, firstBid squareDist 3 2 0 x = 8 / 15 * x := fun x hx => by
    rw [firstBid, power_restMean isPower_square _ _ (by norm_num) x hx]
    norm_num [powerSlope]
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, firstBid squareDist 3 2 1 x = 2 / 3 * x := fun x hx => by
    rw [firstBid, power_restMean isPower_square _ _ (by norm_num) x hx]
    norm_num [powerSlope]
  refine ⟨?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h := firstStrategy_isSymmetricEq (ι := Fin 3) (K := 2) (power_integrable isPower_square)
      (by norm_num) (by simp)
    simpa using h
  · rw [firstStrategy_apply (by simp [revealed])]
    exact h0 x hx
  · have hy1 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
    have hyc : y ∈ closedSupport squareDist.ω := by
      rw [isPower_square.support, closedSupport_coe]; exact hy1
    rw [← h0 y hy1, claim_15_second_period (by norm_num) hyc, min_eq_left hy.1, h1 x hx]

/-- **Problem 15.1 (b)** (Krishna, p. 224). In the sequential second-price auctions with the same
data, `β₁(x) = 2x/3` in the first auction and `β₂(x) = x` in the second one, after every announced
price, are a symmetric equilibrium. -/
theorem problem_15_1_b :
    IsSymmetricEq (secondRule (Fin 3)) squareDist 2 (secondStrategy squareDist 3 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, secondStrategy squareDist 3 2 x [] = 2 / 3 * x) ∧
    ∀ x p : ℝ, secondStrategy squareDist 3 2 x [p] = x := by
  refine ⟨?_, fun x hx => ?_, fun x p => secondBid_last _ _ (by simp) x⟩
  · have h := secondStrategy_isSymmetricEq (ι := Fin 3) (K := 2) (power_integrable isPower_square)
      (by norm_num) (by simp)
    simpa using h
  · change secondBid squareDist 3 2 0 x = _
    rw [secondBid_eq_firstBid, firstBid, power_restMean isPower_square _ _ (by norm_num) x hx]
    norm_num [powerSlope]

/-- The distribution function of a price that is `c` times the `m`-th highest value. -/
theorem linear_price_cdf {P : (Fin 3 → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hP : ∀ᵐ v ∂(Measure.pi fun _ : Fin 3 => squareDist.law), P v = c * orderStat m v) (p : ℝ) :
    (Measure.pi fun _ : Fin 3 => squareDist.law).real {v | P v ≤ p} =
      orderStatCDF squareDist.law 3 m (p / c) := by
  have := squareDist.isProbabilityMeasure_law
  rw [orderStatCDF_eq squareDist.law (Fintype.card_fin 3)]
  refine measureReal_congr ?_
  filter_upwards [hP] with v hv
  refine propext (show P v ≤ p ↔ orderStat m v ≤ p / c from ?_)
  rw [hv, le_div_iff₀ hc, mul_comm]

/-- The equilibrium prices of Problem 15.1 as multiples of the ordered values. -/
theorem square_prices : ∀ᵐ v ∂(Measure.pi fun _ : Fin 3 => squareDist.law),
    pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 0 v = 8 / 15 * orderStat 1 v ∧
    pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 1 v = 2 / 3 * orderStat 2 v ∧
    pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 0 v =
      2 / 3 * orderStat 2 v ∧
    pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 1 v = 1 * orderStat 3 v := by
  have h1 := first_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 0) (by simp) (by simp)
  have h2 := first_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 1) (by simp) (by simp)
  have h3 := second_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 0) (by simp) (by simp)
  have h4 := second_pricePath (ι := Fin 3) (D := squareDist) (K := 2) (k := 1) (by simp) (by simp)
  simp only [Fintype.card_fin] at h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4, ae_mem_support (ι := Fin 3) squareDist] with v e1 e2 e3 e4 hv
  have ho : ∀ m, 1 ≤ m → m ≤ 3 → orderStat m v ∈ Set.Icc (0 : ℝ) 1 := fun m hm1 hm3 => by
    obtain ⟨j, hj⟩ := exists_orderStat_eq hm1 (by simpa using hm3) v
    have h := openSupport_subset_closedSupport _ (hv j)
    rw [isPower_square.support, closedSupport_coe] at h
    rwa [hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, firstBid, power_restMean isPower_square _ _ (by norm_num) _ (ho 1 le_rfl (by simp))]
    norm_num [powerSlope]
  · rw [e2, firstBid, power_restMean isPower_square _ _ (by norm_num) _ (ho 2 (by simp) (by simp))]
    norm_num [powerSlope]
  · rw [e3, secondBid, power_restMean isPower_square _ _ (by norm_num) _
      (ho 2 (by simp) (by simp))]
    norm_num [powerSlope]
  · rw [e4, secondBid_last _ _ (by simp), one_mul]

/-- **Problem 15.1 (c)** (Krishna, p. 224): the distribution functions of the equilibrium prices.
First-price format: `P₁` has the distribution function `(15p/8)^6` on `[0, 8/15]`, and `P₂` has
`3u⁴ - 2u⁶` with `u = 3p/2` on `[0, 2/3]`. Second-price format: `P₁` has the same distribution as
the second price of the first-price format, and `P₂` has `1 - (1 - p²)³` on `[0, 1]`. -/
theorem problem_15_1_c :
    (∀ p ∈ Set.Icc (0 : ℝ) (8 / 15), (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 0 v ≤ p} =
        (15 * p / 8) ^ 6) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) (2 / 3), (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 1 v ≤ p} =
        3 * (3 * p / 2) ^ 4 - 2 * (3 * p / 2) ^ 6) ∧
    (∀ p : ℝ, (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 0 v ≤ p} =
        (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 1 v ≤ p}) ∧
    ∀ p ∈ Set.Icc (0 : ℝ) 1, (Measure.pi fun _ : Fin 3 => squareDist.law).real
      {v | pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 1 v ≤ p} =
        1 - (1 - p ^ 2) ^ 3 := by
  have := squareDist.isProbabilityMeasure_law
  have h1 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.1)
  have h2 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.2.1)
  have h3 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.2.2.1)
  have h4 := linear_price_cdf (by norm_num) (square_prices.mono fun v h => h.2.2.2)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p => by rw [h2, h3], fun p hp => ?_⟩
  · rw [h1, orderStatCDF_one _ (by norm_num), ← squareDist.F_eq_measureReal,
      isPower_square.cdf _ ⟨div_nonneg hp.1 (by norm_num),
        (div_le_one (by norm_num)).2 hp.2⟩]
    ring
  · rw [h2, orderStatCDF_two _ (by norm_num), ← squareDist.F_eq_measureReal,
      isPower_square.cdf _ ⟨div_nonneg hp.1 (by norm_num),
        (div_le_one (by norm_num)).2 hp.2⟩]
    push_cast
    ring
  · rw [h4, orderStatCDF_eq_sum _ (by norm_num) (by norm_num), ← squareDist.F_eq_measureReal,
      isPower_square.cdf _ ⟨by simpa using hp.1, by simpa using hp.2⟩]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring

/-- **Problem 15.1 (c)**, means: all four prices have the expectation `16/35`. -/
theorem problem_15_1_c_mean : ∀ k < 2,
    ∫ v, pricePath (firstRule (Fin 3)) (firstStrategy squareDist 3 2) 2 k v
      ∂(Measure.pi fun _ : Fin 3 => squareDist.law) = 16 / 35 ∧
    ∫ v, pricePath (secondRule (Fin 3)) (secondStrategy squareDist 3 2) 2 k v
      ∂(Measure.pi fun _ : Fin 3 => squareDist.law) = 16 / 35 := by
  have := squareDist.isProbabilityMeasure_law
  have hE := fun k (hk : k < 2) => expected_price (ι := Fin 3) (D := squareDist)
    (power_integrable isPower_square) (K := 2) (by simp) hk
  simp only [Fintype.card_fin] at hE
  have hmean : ∫ v : Fin 3 → ℝ, orderStat 1 v ∂(Measure.pi fun _ => squareDist.law) = 6 / 7 := by
    have h1 : ∫ v : Fin 3 → ℝ, orderStat 1 v ∂(Measure.pi fun _ => squareDist.law) =
        (highestDist squareDist 3 (by norm_num)).mean := by
      rw [highestDist_mean, orderStatLaw]
      exact (integral_map (f := fun y : ℝ => y) (measurable_orderStat 1).aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [h1, mean_eq]
    change ∫ x in openSupport squareDist.ω, x * highestPDF squareDist 3 x = _
    rw [isPower_square.support, openSupport_coe, setIntegral_congr_fun measurableSet_Ioo
      (g := fun x => 6 * x ^ 6) (fun x hx => ?_), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow]
    · norm_num
    · simp only [highestPDF]
      rw [isPower_square.cdf x ⟨hx.1.le, hx.2.le⟩, isPower_square.density x hx]
      norm_num
      ring
  have h3 : ∫ v : Fin 3 → ℝ, orderStat 3 v ∂(Measure.pi fun _ => squareDist.law) = 16 / 35 := by
    rw [← (hE 0 (by norm_num)).1, integral_congr_ae (square_prices.mono fun v h => h.1),
      integral_const_mul, hmean]
    norm_num
  exact fun k hk => ⟨(hE k hk).1.trans h3, (hE k hk).2.trans h3⟩

/-! ### Comparison of the prices in general -/

/-- **Problem 15.1 (c)**, for all distributions and all `K`: in each auction the price of the
first-price format is the conditional expectation of the price of the second-price format given the
higher values, so that for every convex function `φ` the expectation of `φ` is at least as large in
the second-price format. -/
theorem second_prices_riskier {D : ValueDist} (hD : Integrable (fun x => x) D.law) {K k : ℕ}
    (hK : K < Fintype.card ι) (hk : k < K) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hφi : Integrable (fun v => φ (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K)
      K k v)) (Measure.pi fun _ : ι => D.law))
    (hφi' : Integrable (fun v => φ (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K)
      K k v)) (Measure.pi fun _ : ι => D.law)) :
    (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law] (Measure.pi fun _ => D.law)[pricePath (secondRule ι)
        (secondStrategy D (Fintype.card ι) K) K k | topInfo ι (k + 1)]) ∧
    ∫ v, φ (pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k v)
        ∂(Measure.pi fun _ : ι => D.law) ≤
      ∫ v, φ (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k v)
        ∂(Measure.pi fun _ : ι => D.law) := by
  have := D.isProbabilityMeasure_law
  have h1 := first_price_condExp (ι := ι) hD hK hk
  have h2 := second_price_condExp (ι := ι) hD hK hk
  have hint : Integrable (pricePath (secondRule ι) (secondStrategy D (Fintype.card ι) K) K k)
      (Measure.pi fun _ : ι => D.law) := integrable_condExp.congr h2.symm
  have hrep : pricePath (firstRule ι) (firstStrategy D (Fintype.card ι) K) K k
      =ᵐ[Measure.pi fun _ => D.law] (Measure.pi fun _ => D.law)[pricePath (secondRule ι)
        (secondStrategy D (Fintype.card ι) K) K k | topInfo ι (k + 1)] :=
    h1.trans ((condExp_condExp_of_le (topInfo_mono (Nat.le_succ (k + 1))) (topInfo_le _)).symm.trans
      (condExp_congr_ae h2.symm))
  refine ⟨hrep, ?_⟩
  have hφc : Continuous φ := by
    have := hφ.continuousOn isOpen_univ
    rwa [continuousOn_univ] at this
  have hJ := hφ.map_condExp_le_univ (topInfo_le (ι := ι) (k + 1)) hφc.lowerSemicontinuous hint hφi
  rw [← integral_condExp (topInfo_le (ι := ι) (k + 1)) (f := fun v => φ (pricePath (secondRule ι)
    (secondStrategy D (Fintype.card ι) K) K k v))]
  refine integral_mono_ae hφi' integrable_condExp ?_
  filter_upwards [hrep, hJ] with v hv hJv
  rw [hv]
  exact hJv

end Krishna.SequentialSales

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Problems 15.2 and 15.3

Krishna, *Auction Theory*, p. 225. Two objects are sold to two bidders in two sequential
second-price auctions; the values of a bidder are the larger one `X₁` and the smaller one `X₂` of
two uniform draws.

* `problem_15_2_a`: bidding `x₁/2` first and truthfully afterwards is a symmetric equilibrium;
  `problem_15_2_a_rival`: it is optimal for every value `y₁` of the other bidder.
* `problem_15_2_b`: `E[P₂ given P₁ = p] = 2p/(1 + 2p)`, which exceeds `p` almost surely.
* `problem_15_3_a`: bidding `x₂` first and truthfully afterwards is a symmetric equilibrium, for all
  distributions with finite mean; `problem_15_3_a_ex_post`: it is optimal for all values of the
  other bidder.
* `problem_15_3_b`: the price never falls, it rises almost surely, and
  `E[P₂ given P₁ = p] = (1 + 3p)/4`.
-/

namespace Krishna.SequentialSales

open MeasureTheory Krishna.Foundations Krishna.Foundations.ValueDist

variable {D : ValueDist}

/-! ### Problem 15.3 (a) -/

/-- Winning against `y₂ ≤ x₂` and losing against `y₂ ≥ x₂` is optimal for every pair `y`. -/
theorem problem_15_3_a_ex_post {x y : ℝ × ℝ} (hx : x.2 ≤ x.1) (hy : y.2 ≤ y.1) (p : TwoUnitPlan) :
    twoUnitProfit x p (truthfulSecond Prod.snd y) ≤
      twoUnitProfit x (truthfulSecond Prod.snd x) (truthfulSecond Prod.snd y) := by
  refine (twoUnitProfit_le _ x y p).trans ?_
  rw [twoUnitProfit_truthful]
  have hL : y.2 < x.2 → bestLose x y ≤ bestWin Prod.snd x y := fun h => by
    unfold bestLose bestWin
    exact max_le (by linarith [le_max_right (x.2 - y.1) 0])
      (by linarith [le_max_right (x.2 - y.1) 0])
  have hW : x.2 ≤ y.2 → bestWin Prod.snd x y ≤ bestLose x y := fun h => by
    unfold bestLose bestWin
    rw [max_eq_right (show x.2 - y.1 ≤ 0 by linarith), add_zero]
    exact le_max_left _ _
  have hE : x.2 = y.2 → bestLose x y = bestWin Prod.snd x y := fun h => by
    unfold bestLose bestWin
    rw [max_eq_right (show x.2 - y.1 ≤ 0 by linarith), max_eq_left (by linarith), add_zero]
  unfold bestProfit
  rcases lt_trichotomy y.2 x.2 with h | h | h
  · have := hL h
    rw [ite_eq_left h]
    split_ifs <;> linarith
  · have := hE h.symm
    split_ifs <;> linarith
  · have := hW h.le
    rw [ite_eq_right h.not_gt, ite_eq_right h.ne]
    split_ifs <;> linarith

theorem integrable_fst_typeLaw (hD : Integrable (fun x => x) D.law) :
    Integrable Prod.fst (typeLaw D) ∧ Integrable Prod.snd (typeLaw D) := by
  have := D.isProbabilityMeasure_law
  have h1 : Integrable (fun z : ℝ × ℝ => z.1) (D.law.prod D.law) := hD.comp_fst D.law
  have h2 : Integrable (fun z : ℝ × ℝ => z.2) (D.law.prod D.law) := hD.comp_snd D.law
  constructor
  · rw [typeLaw, integrable_map_measure measurable_fst.aestronglyMeasurable
      measurable_drawType.aemeasurable]
    exact h1.sup h2
  · rw [typeLaw, integrable_map_measure measurable_snd.aestronglyMeasurable
      measurable_drawType.aemeasurable]
    exact h1.inf h2

/-- **Problem 15.3 (a)** (Krishna, p. 225). In the sequential second-price auctions with two bidders
who want two units, bidding `β₁(x₁, x₂) = x₂` in the first auction and the marginal value in the
second one is a symmetric equilibrium. This holds for every distribution with a finite mean. -/
theorem problem_15_3_a (hD : Integrable (fun x => x) D.law) :
    IsTwoUnitEq D (truthfulSecond Prod.snd) := by
  have hi := (integrable_fst_typeLaw hD).2
  refine isTwoUnitEq_of_first measurable_snd hi (fun x h1 h2 h21 => ?_) fun x h1 h2 h21 c => ?_
  · refine integral_nonneg fun y => ?_
    unfold bestProfit bestWin bestLose
    have a1 := le_max_right (x.2 - y.1) 0
    have a2 := le_max_right (x.1 - y.2) 0
    split_ifs with h h'
    · change 0 ≤ x.1 - y.2 + _; linarith
    · change 0 ≤ (x.1 - y.2 + _ + _) / 2; linarith
    · exact a2
  · refine integral_mono_ae (integrable_bestProfit measurable_snd h1.1 h2.1 c hi)
      (integrable_bestProfit measurable_snd h1.1 h2.1 _ hi) ?_
    filter_upwards [ae_typeLaw D] with y hy
    have h := problem_15_3_a_ex_post h21 hy.1.le
      ⟨c, fun _ => x.2, fun _ => x.1⟩
    rw [twoUnitProfit_truthful] at h
    refine le_trans (le_of_eq ?_) h
    unfold bestProfit twoUnitProfit profitWin profitLose bestWin bestLose
    simp only [truthfulSecond, secondStage_truthful]

/-! ### Uniform draws -/

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev unitDist : ValueDist := uniformDist 1 one_pos

theorem unit_integrable : Integrable (fun x => x) unitDist.law := by
  have := unitDist.isProbabilityMeasure_law
  refine Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable ?_
  filter_upwards [unitDist.ae_mem_openSupport] with x hx
  rw [uniformDist_ω, openSupport_coe] at hx
  rw [Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2.le

theorem unit_law : unitDist.law = volume.restrict (Set.Ioo 0 1) := by
  have : unitDist.law = (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [ValueDist.law, ← withDensity_indicator_one measurableSet_Ioo]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, uniformDist_f one_pos hx]
      simp
    · simp only [Set.indicator_of_notMem hx]
      have h0 : unitDist.f x = 0 := by
        change (openSupport ((1 : ℝ) : EReal)).indicator (fun _ => 1 / (1 : ℝ)) x = 0
        rw [openSupport_coe, Set.indicator_of_notMem hx]
      rw [h0]; simp
  exact this

theorem unit_ae : ∀ᵐ x ∂unitDist.law, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unit_law]; exact ae_restrict_mem measurableSet_Ioo

theorem unit_integral_Iio (g : ℝ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ u in Set.Iio t, g u ∂unitDist.law = ∫ u in (0 : ℝ)..t, g u := by
  rw [unit_law, Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le h0,
    integral_Ioc_eq_integral_Ioo]
  congr 2
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩

theorem unit_integral_Ioi (g : ℝ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ u in Set.Ioi t, g u ∂unitDist.law = ∫ u in t..1, g u := by
  rw [unit_law, Measure.restrict_restrict measurableSet_Ioi, intervalIntegral.integral_of_le h1,
    integral_Ioc_eq_integral_Ioo]
  congr 2
  ext u
  simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.trans_lt h.1, h.2⟩⟩

/-! ### Problem 15.2 (a) -/

/-- The first bid `x₁/2` of Problem 15.2. -/
noncomputable def halfBid (x : ℝ × ℝ) : ℝ := x.1 / 2

theorem measurable_halfBid : Measurable halfBid := measurable_fst.div_const 2

/-- The expected profit from losing the first auction to a bidder with the higher value `t`, times
`t`: his lower value is uniform on `[0, t]`. -/
theorem lose_integral {x₁ t : ℝ} (hx : 0 ≤ x₁) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Iio t, max (x₁ - u) 0 ∂unitDist.law =
      if t ≤ x₁ then t * (x₁ - t / 2) else x₁ ^ 2 / 2 := by
  rw [unit_integral_Iio _ ht.1.le ht.2.le]
  split_ifs with h
  · rw [intervalIntegral.integral_congr (g := fun u => x₁ - u) fun u hu => ?_,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    · simp only [smul_eq_mul]; ring
    · rw [Set.uIcc_of_le ht.1.le] at hu
      exact max_eq_left (by linarith [hu.2])
  · have h := not_le.1 h
    have hc : Continuous fun u : ℝ => max (x₁ - u) 0 :=
      (continuous_const.sub continuous_id).max continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x₁)
      (hc.intervalIntegrable x₁ t),
      intervalIntegral.integral_congr (g := fun u => x₁ - u) fun u hu => ?_,
      intervalIntegral.integral_congr (a := x₁) (b := t) (g := fun _ => (0 : ℝ)) fun u hu => ?_,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    · simp only [smul_eq_mul, intervalIntegral.integral_zero]; ring
    · rw [Set.uIcc_of_le h.le] at hu
      exact max_eq_right (by linarith [hu.1])
    · rw [Set.uIcc_of_le hx] at hu
      exact max_eq_left (by linarith [hu.2])

/-- The expected profit from the first bid `c`, given that the other bidder's higher value is
`t`, times `t`. -/
theorem half_integral {x : ℝ × ℝ} (hx : 0 ≤ x.1) (c : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Iio t, bestProfit halfBid x c (t, u) ∂unitDist.law =
      if t / 2 < c then t * (x.1 - t / 2 + max (x.2 - t) 0)
      else if c = t / 2 then (t * (x.1 - t / 2 + max (x.2 - t) 0) +
        if t ≤ x.1 then t * (x.1 - t / 2) else x.1 ^ 2 / 2) / 2
      else if t ≤ x.1 then t * (x.1 - t / 2) else x.1 ^ 2 / 2 := by
  have hconst : ∀ a : ℝ, ∫ _ in Set.Iio t, a ∂unitDist.law = t * a := fun a => by
    rw [unit_integral_Iio _ ht.1.le ht.2.le, intervalIntegral.integral_const]; simp
  have hc : Continuous fun u : ℝ => max (x.1 - u) 0 :=
    (continuous_const.sub continuous_id).max continuous_const
  have := unitDist.isProbabilityMeasure_law
  have hci : IntegrableOn (fun u : ℝ => max (x.1 - u) 0) (Set.Iio t) unitDist.law := by
    refine Integrable.integrableOn (Integrable.of_bound (C := x.1) hc.aestronglyMeasurable ?_)
    filter_upwards [unit_ae] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hu.1]) hx
  simp only [bestProfit, halfBid, bestWin, bestLose]
  by_cases h1 : t / 2 < c
  · simp only [h1, ↓reduceIte]
    exact hconst _
  · by_cases h2 : c = t / 2
    · simp only [h2, lt_irrefl, ↓reduceIte]
      rw [integral_div, integral_add (integrable_const _).integrableOn hci, hconst,
        lose_integral hx ht]
    · simp only [h1, h2, ↓reduceIte]
      exact lose_integral hx ht

/-- **Problem 15.2 (a)**, for every value of the other bidder: given his higher value `t`, the first
bid `x₁/2` is optimal. It wins if `t < x₁`; for `t > x₁` winning is worse than losing by
`(t - x₁)²/(2t)`. -/
theorem problem_15_2_a_rival {x : ℝ × ℝ} (hx2 : 0 ≤ x.2) (hx : x.2 ≤ x.1) (c : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ u in Set.Iio t, bestProfit halfBid x c (t, u) ∂unitDist.law ≤
      ∫ u in Set.Iio t, bestProfit halfBid x (halfBid x) (t, u) ∂unitDist.law := by
  have hx1 := hx2.trans hx
  rw [half_integral hx1 c ht, half_integral hx1 _ ht]
  have ht0 := ht.1
  have hm := le_max_right (x.2 - t) 0
  rcases lt_trichotomy t x.1 with h | h | h
  · have h1 : t / 2 < halfBid x := by unfold halfBid; linarith
    have h2 : t * (x.1 - t / 2) ≤ t * (x.1 - t / 2 + max (x.2 - t) 0) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0.le
    simp only [h1, h.le, ↓reduceIte]
    split_ifs <;> linarith
  · have h1 : halfBid x = t / 2 := by unfold halfBid; rw [h]
    have h2 : max (x.2 - t) 0 = 0 := max_eq_right (by linarith)
    simp only [h1, h.le, h2, lt_irrefl, ↓reduceIte, add_zero]
    split_ifs <;> linarith
  · have h1 : ¬ t / 2 < halfBid x := by unfold halfBid; linarith
    have h1' : halfBid x ≠ t / 2 := by unfold halfBid; intro h'; linarith
    have h2 : max (x.2 - t) 0 = 0 := max_eq_right (by linarith)
    have h3 : t * (x.1 - t / 2) ≤ x.1 ^ 2 / 2 := by nlinarith [sq_nonneg (t - x.1)]
    simp only [h1, h1', h.not_ge, h2, ↓reduceIte, add_zero]
    split_ifs <;> linarith

/-- **Problem 15.2 (a)** (Krishna, pp. 224-225). Two bidders draw two values from the uniform
distribution on `[0, 1]`. In the sequential second-price auctions, bidding `β₁(x₁, x₂) = x₁/2` in
the first auction and, in the second one, `x₂` after winning and `x₁` after losing the first auction
is a symmetric equilibrium, against all plans. -/
theorem problem_15_2_a : IsTwoUnitEq unitDist (truthfulSecond halfBid) := by
  have hβi : Integrable halfBid (typeLaw unitDist) :=
    (integrable_fst_typeLaw unit_integrable).1.div_const 2
  refine isTwoUnitEq_of_first measurable_halfBid hβi (fun x h1 h2 h21 => ?_)
    fun x h1 h2 h21 c => ?_
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_typeLaw unitDist] with y hy
    have hy1 := hy.2.1.1
    have hx1 := h1.1
    unfold bestProfit bestWin bestLose halfBid
    have a1 := le_max_right (x.2 - y.1) 0
    have a2 := le_max_right (x.1 - y.2) 0
    split_ifs with h h'
    · change 0 ≤ x.1 - y.1 / 2 + _; linarith
    · change 0 ≤ (x.1 - y.1 / 2 + _ + _) / 2; linarith
    · exact a2
  · have i1 := integrable_bestProfit measurable_halfBid h1.1 h2.1 c hβi
    have i2 := integrable_bestProfit measurable_halfBid h1.1 h2.1 (halfBid x) hβi
    have := unitDist.isProbabilityMeasure_law
    have hfub : ∀ {G : ℝ × ℝ → ℝ}, Integrable G (typeLaw unitDist) →
        Integrable (fun t => ∫ u in Set.Iio t, G (t, u) ∂unitDist.law) unitDist.law :=
      fun {G} hG => by
        refine (integral_typeLaw hG).1.integral_prod_left.congr
          (Filter.Eventually.of_forall fun t => ?_)
        simp only
        rw [← integral_indicator measurableSet_Iio]
        rfl
    rw [integral_typeLaw_high i1, integral_typeLaw_high i2]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (hfub i1) (hfub i2) ?_) (by norm_num)
    filter_upwards [unit_ae] with t ht
    exact problem_15_2_a_rival h2.1 h21 c ht

/-! ### The prices -/

theorem typeLaw_ne (a : ℝ) : ∀ᵐ x ∂(typeLaw D), x.1 ≠ a ∧ x.2 ≠ a := by
  have := D.isProbabilityMeasure_law
  have := D.noAtoms_law
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 ≠ a ∧ x.2 ≠ a} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hne := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := D.law) a)
  rw [typeLaw, ae_map_iff measurable_drawType.aemeasurable hm]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := D.law) (ν := D.law)).ae hne,
    (Measure.quasiMeasurePreserving_snd (μ := D.law) (ν := D.law)).ae hne] with z h1 h2
  have h1' : z.1 ≠ a := h1
  have h2' : z.2 ≠ a := h2
  simp only [drawType]
  constructor
  · rcases max_choice z.1 z.2 with h | h <;> rw [h] <;> assumption
  · rcases min_choice z.1 z.2 with h | h <;> rw [h] <;> assumption

/-- With probability one the higher values of the two bidders are different, and also the lower
ones. -/
theorem pairLaw_ne (D : ValueDist) :
    (∀ᵐ v ∂(pairLaw D), v.1.1 ≠ v.2.1) ∧ ∀ᵐ v ∂(pairLaw D), v.1.2 ≠ v.2.2 := by
  have := isProbabilityMeasure_typeLaw D
  constructor
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).compl).2 (Filter.Eventually.of_forall fun x => ?_)
    filter_upwards [typeLaw_ne (D := D) x.1] with y hy using hy.1.symm
  · refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)).compl).2 (Filter.Eventually.of_forall fun x => ?_)
    filter_upwards [typeLaw_ne (D := D) x.2] with y hy using hy.2.symm

/-- Almost surely the values of both bidders are in the support and ordered. -/
theorem ae_pairLaw (D : ValueDist) : ∀ᵐ v ∂(pairLaw D),
    (v.1.2 < v.1.1 ∧ v.1.1 ∈ openSupport D.ω ∧ v.1.2 ∈ openSupport D.ω) ∧
      v.2.2 < v.2.1 ∧ v.2.1 ∈ openSupport D.ω ∧ v.2.2 ∈ openSupport D.ω := by
  have := isProbabilityMeasure_typeLaw D
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := typeLaw D)
    (ν := typeLaw D)).ae (ae_typeLaw D),
    (Measure.quasiMeasurePreserving_snd (μ := typeLaw D)
    (ν := typeLaw D)).ae (ae_typeLaw D)] with v h1 h2
  exact ⟨h1, h2⟩

theorem unit_openSupport {x : ℝ} : x ∈ openSupport unitDist.ω ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uniformDist_ω, openSupport_coe]

/-- The second price is between `0` and `1` for uniform values. -/
theorem integrable_secondPrice {β : ℝ × ℝ → ℝ} (hβ : Measurable β) :
    Integrable (secondPriceOf β) (pairLaw unitDist) := by
  have := isProbabilityMeasure_typeLaw unitDist
  refine Integrable.of_bound (C := 1) (measurable_secondPriceOf hβ).aestronglyMeasurable ?_
  filter_upwards [ae_pairLaw unitDist] with v ⟨⟨_, h1, h2⟩, _, h3, h4⟩
  rw [unit_openSupport] at h1 h2 h3 h4
  have a1 : min v.1.2 v.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min h2.1.le h3.1.le, (min_le_left _ _).trans h2.2.le⟩
  have a2 : min v.2.2 v.1.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min h4.1.le h1.1.le, (min_le_left _ _).trans h4.2.le⟩
  unfold secondPriceOf
  rw [Real.norm_eq_abs, abs_le]
  split_ifs
  · exact ⟨by linarith [a1.1], a1.2⟩
  · exact ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  · exact ⟨by linarith [a2.1], a2.2⟩

/-- In Problem 15.2, given that the loser of the first auction has the higher value `t`: the
probability of the event, and the expectation of the second price on it. -/
theorem half_prices {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (typeLaw unitDist).real {x | t / 2 < halfBid x} = 1 - t ^ 2 ∧
    ∫ x, {x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => min x.2 t) x ∂(typeLaw unitDist) =
      t * (1 - t) := by
  have := isProbabilityMeasure_typeLaw unitDist
  have hm : MeasurableSet {x : ℝ × ℝ | t / 2 < halfBid x} :=
    measurableSet_lt measurable_const measurable_halfBid
  have hmem : ∀ s u : ℝ, (s, u) ∈ {x : ℝ × ℝ | t / 2 < halfBid x} ↔ s ∈ Set.Ioi t := fun s u => by
    simp only [halfBid, Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hgen : ∀ (g : ℝ → ℝ) (P : ℝ → ℝ), Integrable
      ({x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => g x.2)) (typeLaw unitDist) →
      (∀ s ∈ Set.Ioo t 1, ∫ u in (0 : ℝ)..s, g u = P s) →
      ∫ x, {x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => g x.2) x ∂(typeLaw unitDist) =
        2 * ∫ s in t..1, P s := by
    intro g P hi hP
    rw [integral_typeLaw_high hi]
    congr 1
    have h1 : ∀ᵐ s ∂unitDist.law, ∫ u in Set.Iio s,
        {x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => g x.2) (s, u) ∂unitDist.law =
          (Set.Ioi t).indicator P s := by
      filter_upwards [unit_ae] with s hs
      by_cases h : s ∈ Set.Ioi t
      · simp only [Set.indicator_of_mem ((hmem s _).2 h)]
        rw [Set.indicator_of_mem h, unit_integral_Iio _ hs.1.le hs.2.le]
        exact hP s ⟨h, hs.2⟩
      · simp only [Set.indicator_of_notMem fun h' => h ((hmem s _).1 h')]
        rw [Set.indicator_of_notMem h, integral_zero]
    rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi,
      unit_integral_Ioi _ ht.1.le ht.2.le]
  have hid : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => x) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_id
  constructor
  · have h := hgen (fun _ => 1) (fun s => s) ((integrable_const (1 : ℝ)).indicator hm)
      fun s _ => by rw [intervalIntegral.integral_const]; simp
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, integral_id] at h
    rw [h]; ring
  · have hc : Continuous fun u : ℝ => min u t := continuous_id.min continuous_const
    have hi : Integrable ({x : ℝ × ℝ | t / 2 < halfBid x}.indicator (fun x => min x.2 t))
        (typeLaw unitDist) := by
      refine Integrable.indicator ?_ hm
      refine Integrable.of_bound (C := 1)
        (measurable_snd.min measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_typeLaw unitDist] with x ⟨_, _, h2⟩
      rw [unit_openSupport] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h2.1.le ht.1.le)]
      exact (min_le_right _ _).trans ht.2.le
    rw [hgen (fun u => min u t) (fun s => t * s - t ^ 2 / 2) hi fun s hs => ?_]
    · rw [intervalIntegral.integral_sub ((hid _ _).const_mul t) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
        (hc.intervalIntegrable t s),
        intervalIntegral.integral_congr (g := fun u => u) fun u hu => ?_,
        intervalIntegral.integral_congr (a := t) (b := s) (g := fun _ => t) fun u hu => ?_,
        integral_id, intervalIntegral.integral_const]
      · simp only [smul_eq_mul]; ring
      · rw [Set.uIcc_of_le hs.1.le] at hu
        exact min_eq_right hu.1
      · rw [Set.uIcc_of_le ht.1.le] at hu
        exact min_eq_left hu.2

/-- **Problem 15.2 (b)** (Krishna, p. 225). In the equilibrium of part (a),
`E[P₂ given P₁] = 2P₁/(1 + 2P₁)`, and this is larger than `P₁` with probability one, since
`P₁ < 1/2`. In particular `(P₁, P₂)` is a submartingale, and the inequality is strict with positive
probability. -/
theorem problem_15_2_b :
    ((pairLaw unitDist)[secondPriceOf halfBid |
        MeasurableSpace.comap (firstPriceOf halfBid) inferInstance]
      =ᵐ[pairLaw unitDist] fun v => 2 * firstPriceOf halfBid v / (1 + 2 * firstPriceOf halfBid v)) ∧
    ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf halfBid v < (pairLaw unitDist)[secondPriceOf halfBid |
      MeasurableSpace.comap (firstPriceOf halfBid) inferInstance] v := by
  have := isProbabilityMeasure_typeLaw unitDist
  have hrange : ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf halfBid v ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [ae_pairLaw unitDist] with v ⟨⟨_, h1, _⟩, _, h3, _⟩
    rw [unit_openSupport] at h1 h3
    unfold firstPriceOf halfBid
    exact ⟨lt_min (by linarith [h1.1]) (by linarith [h3.1]),
      (min_le_left _ _).trans_lt (by linarith [h1.2])⟩
  have hhm : Measurable fun p : ℝ => 2 * p / (1 + 2 * p) :=
    (measurable_id.const_mul 2).div (measurable_const.add (measurable_id.const_mul 2))
  have hmain : (fun v => 2 * firstPriceOf halfBid v / (1 + 2 * firstPriceOf halfBid v))
      =ᵐ[pairLaw unitDist] (pairLaw unitDist)[secondPriceOf halfBid |
        MeasurableSpace.comap (firstPriceOf halfBid) inferInstance] := by
    refine condExp_secondPrice (h := fun p => 2 * p / (1 + 2 * p)) measurable_halfBid ?_ hhm
      (integrable_secondPrice measurable_halfBid) ?_ fun B hB => ?_
    · filter_upwards [(pairLaw_ne unitDist).1] with v hv h
      unfold halfBid at h
      exact hv (by linarith)
    · refine Integrable.of_bound (C := 1)
        (hhm.comp (measurable_firstPriceOf measurable_halfBid)).aestronglyMeasurable ?_
      filter_upwards [hrange] with v hv
      have h1 : 0 < 1 + 2 * firstPriceOf halfBid v := by linarith [hv.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hv.1]) h1.le),
        div_le_one h1]
      linarith
    · refine integral_congr_ae ?_
      filter_upwards [ae_typeLaw unitDist] with y ⟨_, hy, _⟩
      rw [unit_openSupport] at hy
      obtain ⟨h1, h2⟩ := half_prices hy
      have hh : halfBid y = y.1 / 2 := rfl
      have h3 : (1 : ℝ) + y.1 ≠ 0 := by linarith [hy.1]
      simp only [hh]
      rw [h1, h2, show 2 * (y.1 / 2) = y.1 by ring]
      congr 1
      field_simp
      ring
  refine ⟨hmain.symm, ?_⟩
  filter_upwards [hmain, hrange] with v hv hp
  rw [← hv, lt_div_iff₀ (by linarith [hp.1])]
  nlinarith [hp.1, hp.2]

/-! ### Problem 15.3 (b) -/

/-- **Problem 15.3 (b)** (Krishna, p. 225), first part, for all distributions: in the equilibrium of
part (a) the second price is almost surely higher than the first one. For all values it is at least
as high (`problem_15_3_b_le`). -/
theorem problem_15_3_b_lt (D : ValueDist) :
    ∀ᵐ v ∂(pairLaw D), firstPriceOf Prod.snd v < secondPriceOf Prod.snd v := by
  filter_upwards [ae_pairLaw D, (pairLaw_ne D).2] with v ⟨⟨h1, _⟩, h2, _⟩ hne
  unfold firstPriceOf secondPriceOf
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne, min_eq_left h.le]
    exact lt_min h h1
  · rw [ite_eq_left h, min_eq_right h.le]
    exact lt_min h h2

/-- **Problem 15.3 (b)**: the price never falls. -/
theorem problem_15_3_b_le {v : (ℝ × ℝ) × (ℝ × ℝ)} (h1 : v.1.2 ≤ v.1.1) (h2 : v.2.2 ≤ v.2.1) :
    firstPriceOf Prod.snd v ≤ secondPriceOf Prod.snd v := by
  unfold firstPriceOf secondPriceOf
  rcases lt_trichotomy v.1.2 v.2.2 with h | h | h
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne, min_eq_left h.le]
    exact le_min h.le h1
  · rw [ite_eq_right (by rw [h]; exact lt_irrefl _), ite_eq_left h, h, min_self]
    have a1 := le_min le_rfl h2
    have a2 : v.2.2 ≤ min v.2.2 v.1.1 := le_min le_rfl (h ▸ h1)
    linarith
  · rw [ite_eq_left h, min_eq_right h.le]
    exact le_min h.le h2

/-- In Problem 15.3, given that the loser of the first auction has the values `t ≥ u`: the
probability of the event, and the expectation of the second price on it. -/
theorem low_prices {t u : ℝ} (hu : 0 < u) (hut : u < t) (ht : t < 1) :
    (typeLaw unitDist).real {x | u < x.2} = (1 - u) ^ 2 ∧
    ∫ x, {x : ℝ × ℝ | u < x.2}.indicator (fun x => min x.2 t) x ∂(typeLaw unitDist) =
      t - t ^ 2 + t ^ 3 / 3 - u ^ 2 + 2 * u ^ 3 / 3 := by
  have := isProbabilityMeasure_typeLaw unitDist
  have hu1 := hut.trans ht
  have hm : MeasurableSet {x : ℝ × ℝ | u < x.2} := measurableSet_lt measurable_const measurable_snd
  have hgen : ∀ g : ℝ → ℝ, Integrable
      ({x : ℝ × ℝ | u < x.2}.indicator (fun x => g x.2)) (typeLaw unitDist) →
      ∫ x, {x : ℝ × ℝ | u < x.2}.indicator (fun x => g x.2) x ∂(typeLaw unitDist) =
        2 * ∫ s in u..1, (1 - s) * g s := by
    intro g hi
    rw [integral_typeLaw_low hi]
    congr 1
    have h1 : ∀ᵐ s ∂unitDist.law, ∫ r in Set.Ioi s,
        {x : ℝ × ℝ | u < x.2}.indicator (fun x => g x.2) (r, s) ∂unitDist.law =
          (Set.Ioi u).indicator (fun s => (1 - s) * g s) s := by
      filter_upwards [unit_ae] with s hs
      by_cases h : s ∈ Set.Ioi u
      · have h' : ∀ r : ℝ, (r, s) ∈ {x : ℝ × ℝ | u < x.2} := fun r => h
        simp only [Set.indicator_of_mem (h' _)]
        rw [Set.indicator_of_mem h, unit_integral_Ioi _ hs.1.le hs.2.le,
          intervalIntegral.integral_const, smul_eq_mul]
      · have h' : ∀ r : ℝ, (r, s) ∉ {x : ℝ × ℝ | u < x.2} := fun r => h
        simp only [Set.indicator_of_notMem (h' _)]
        rw [Set.indicator_of_notMem h, integral_zero]
    rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi,
      unit_integral_Ioi _ hu.le hu1.le]
  have hpoly : ∀ (a b c₀ c₁ c₂ : ℝ), ∫ s in a..b, (c₀ + c₁ * s + c₂ * s ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
    intro a b c₀ c₁ c₂
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
    ring
  constructor
  · have h := hgen (fun _ => 1) ((integrable_const (1 : ℝ)).indicator hm)
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_congr (g := fun s => 1 + (-1) * s + 0 * s ^ 2) fun s _ => by ring,
      hpoly] at h
    rw [h]; ring
  · have hi : Integrable ({x : ℝ × ℝ | u < x.2}.indicator (fun x => min x.2 t))
        (typeLaw unitDist) := by
      refine Integrable.indicator ?_ hm
      refine Integrable.of_bound (C := 1)
        (measurable_snd.min measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_typeLaw unitDist] with x ⟨_, _, h2⟩
      rw [unit_openSupport] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h2.1.le (hu.trans hut).le)]
      exact (min_le_right _ _).trans ht.le
    have hc : Continuous fun s : ℝ => (1 - s) * min s t :=
      (continuous_const.sub continuous_id).mul (continuous_id.min continuous_const)
    rw [hgen (fun s => min s t) hi, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable u t) (hc.intervalIntegrable t 1),
      intervalIntegral.integral_congr (g := fun s => 0 + 1 * s + (-1) * s ^ 2) fun s hs => ?_,
      intervalIntegral.integral_congr (a := t) (b := 1)
        (g := fun s => t + (-t) * s + 0 * s ^ 2) fun s hs => ?_, hpoly, hpoly]
    · ring
    · rw [Set.uIcc_of_le ht.le] at hs
      simp only [min_eq_right hs.1]; ring
    · rw [Set.uIcc_of_le hut.le] at hs
      simp only [min_eq_left hs.2]; ring

/-- **Problem 15.3 (b)** (Krishna, p. 225), second part: for uniform values
`E[P₂ given P₁] = (1 + 3P₁)/4`, which exceeds `P₁` with probability one; so the prices form a
submartingale here, too. -/
theorem problem_15_3_b :
    ((pairLaw unitDist)[secondPriceOf Prod.snd |
        MeasurableSpace.comap (firstPriceOf Prod.snd) inferInstance]
      =ᵐ[pairLaw unitDist] fun v => (1 + 3 * firstPriceOf Prod.snd v) / 4) ∧
    ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf Prod.snd v < (pairLaw unitDist)[secondPriceOf Prod.snd |
      MeasurableSpace.comap (firstPriceOf Prod.snd) inferInstance] v := by
  have := isProbabilityMeasure_typeLaw unitDist
  have := unitDist.isProbabilityMeasure_law
  have hrange : ∀ᵐ v ∂(pairLaw unitDist), firstPriceOf Prod.snd v ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [ae_pairLaw unitDist] with v ⟨⟨_, _, h1⟩, _, _, h3⟩
    rw [unit_openSupport] at h1 h3
    exact ⟨lt_min h1.1 h3.1, (min_le_left _ _).trans_lt h1.2⟩
  have hhm : Measurable fun p : ℝ => (1 + 3 * p) / 4 :=
    (measurable_const.add (measurable_id.const_mul 3)).div_const 4
  have hmain : (fun v => (1 + 3 * firstPriceOf Prod.snd v) / 4)
      =ᵐ[pairLaw unitDist] (pairLaw unitDist)[secondPriceOf Prod.snd |
        MeasurableSpace.comap (firstPriceOf Prod.snd) inferInstance] := by
    refine condExp_secondPrice (h := fun p => (1 + 3 * p) / 4) measurable_snd
      (pairLaw_ne unitDist).2 hhm (integrable_secondPrice measurable_snd) ?_ fun B hB => ?_
    · refine Integrable.of_bound (C := 1)
        (hhm.comp (measurable_firstPriceOf measurable_snd)).aestronglyMeasurable ?_
      filter_upwards [hrange] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    · set b : ℝ → ℝ := B.indicator fun _ => 1 with hb
      have hbm : Measurable b := measurable_const.indicator hB
      have hb1 : ∀ p, b p ∈ Set.Icc (0 : ℝ) 1 := fun p => by
        by_cases hp : p ∈ B <;> simp [hb, hp]
      set G₁ : ℝ × ℝ → ℝ := fun y => b y.2 *
        (y.1 - y.1 ^ 2 + y.1 ^ 3 / 3 - y.2 ^ 2 + 2 * y.2 ^ 3 / 3) with hG₁
      set G₂ : ℝ × ℝ → ℝ := fun y => b y.2 * ((1 + 3 * y.2) / 4 * (1 - y.2) ^ 2) with hG₂
      have e1 : (fun y : ℝ × ℝ => b y.2 * ∫ x, {x : ℝ × ℝ | y.2 < x.2}.indicator
          (fun x => min x.2 y.1) x ∂(typeLaw unitDist)) =ᵐ[typeLaw unitDist] G₁ := by
        filter_upwards [ae_typeLaw unitDist] with y ⟨hy, hy1, hy2⟩
        rw [unit_openSupport] at hy1 hy2
        simp only [hG₁]
        rw [(low_prices hy2.1 hy hy1.2).2]
      have e2 : (fun y : ℝ × ℝ => b y.2 * ((1 + 3 * y.2) / 4 *
          (typeLaw unitDist).real {x | y.2 < x.2})) =ᵐ[typeLaw unitDist] G₂ := by
        filter_upwards [ae_typeLaw unitDist] with y ⟨hy, hy1, hy2⟩
        rw [unit_openSupport] at hy1 hy2
        simp only [hG₂]
        rw [(low_prices hy2.1 hy hy1.2).1]
      have hbound : ∀ {G : ℝ × ℝ → ℝ}, Measurable G → (∀ y : ℝ × ℝ, y.1 ∈ Set.Ioo (0 : ℝ) 1 →
          y.2 ∈ Set.Ioo (0 : ℝ) 1 → |G y| ≤ 4) → Integrable G (typeLaw unitDist) := by
        intro G hG hGb
        refine Integrable.of_bound (C := 4) hG.aestronglyMeasurable ?_
        filter_upwards [ae_typeLaw unitDist] with y ⟨_, hy1, hy2⟩
        rw [unit_openSupport] at hy1 hy2
        exact hGb y hy1 hy2
      have i1 : Integrable G₁ (typeLaw unitDist) := by
        refine hbound ((hbm.comp measurable_snd).mul (by fun_prop)) fun y h1 h2 => ?_
        have hq := hb1 y.2
        have p1 := pow_le_one₀ (n := 2) h1.1.le h1.2.le
        have p2 := pow_le_one₀ (n := 3) h1.1.le h1.2.le
        have p3 := pow_le_one₀ (n := 2) h2.1.le h2.2.le
        have p4 := pow_le_one₀ (n := 3) h2.1.le h2.2.le
        have q1 := pow_nonneg h1.1.le 2
        have q2 := pow_nonneg h1.1.le 3
        have q3 := pow_nonneg h2.1.le 2
        have q4 := pow_nonneg h2.1.le 3
        simp only [hG₁]
        rw [abs_mul, abs_of_nonneg hq.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [h1.1, h1.2]
      have i2 : Integrable G₂ (typeLaw unitDist) := by
        refine hbound ((hbm.comp measurable_snd).mul (by fun_prop)) fun y h1 h2 => ?_
        have hq := hb1 y.2
        have p1 := pow_le_one₀ (n := 2) (show 0 ≤ 1 - y.2 by linarith [h2.2])
          (show 1 - y.2 ≤ 1 by linarith [h2.1])
        have q1 := sq_nonneg (1 - y.2)
        simp only [hG₂]
        rw [abs_mul, abs_of_nonneg hq.1, abs_mul, abs_of_nonneg q1,
          abs_of_nonneg (show 0 ≤ (1 + 3 * y.2) / 4 by linarith [h2.1])]
        have h3 : (1 + 3 * y.2) / 4 ≤ 1 := by linarith [h2.2]
        have h4 : (1 + 3 * y.2) / 4 * (1 - y.2) ^ 2 ≤ 1 := by nlinarith
        have h5 : 0 ≤ (1 + 3 * y.2) / 4 * (1 - y.2) ^ 2 :=
          mul_nonneg (by linarith [h2.1]) q1
        nlinarith [hq.1, hq.2]
      change ∫ y : ℝ × ℝ, b y.2 * ∫ x, {x : ℝ × ℝ | y.2 < x.2}.indicator
          (fun x => min x.2 y.1) x ∂(typeLaw unitDist) ∂(typeLaw unitDist) =
        ∫ y : ℝ × ℝ, b y.2 * ((1 + 3 * y.2) / 4 *
          (typeLaw unitDist).real {x | y.2 < x.2}) ∂(typeLaw unitDist)
      rw [integral_congr_ae e1, integral_congr_ae e2, integral_typeLaw_low i1,
        integral_typeLaw_low i2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [unit_ae] with u hu
      simp only [hG₁, hG₂]
      rw [unit_integral_Ioi _ hu.1.le hu.2.le, unit_integral_Ioi _ hu.1.le hu.2.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hp : ∫ t in u..1, (t - t ^ 2 + t ^ 3 / 3 - u ^ 2 + 2 * u ^ 3 / 3) =
          (1 + 3 * u) / 4 * (1 - u) ^ 3 := by
        rw [intervalIntegral.integral_congr (g := fun t => (t - t ^ 2 + (1 / 3) * t ^ 3) +
          (2 * u ^ 3 / 3 - u ^ 2)) fun t _ => by ring,
          intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
          integral_pow, integral_pow]
        norm_num
        ring
      rw [hp]; ring
  refine ⟨hmain.symm, ?_⟩
  filter_upwards [hmain, hrange] with v hv hp
  rw [← hv]
  linarith [hp.2]

end Krishna.SequentialSales

set_option linter.style.longLine false
#print axioms Krishna.SequentialSales.active
#print axioms Krishna.SequentialSales.announced
#print axioms Krishna.SequentialSales.mem_active
#print axioms Krishna.SequentialSales.active_nil
#print axioms Krishna.SequentialSales.active_append
#print axioms Krishna.SequentialSales.announced_nil
#print axioms Krishna.SequentialSales.announced_append
#print axioms Krishna.SequentialSales.length_announced
#print axioms Krishna.SequentialSales.topBidders
#print axioms Krishna.SequentialSales.mem_topBidders
#print axioms Krishna.SequentialSales.topBidders_nonempty
#print axioms Krishna.SequentialSales.topBidders_eq_singleton
#print axioms Krishna.SequentialSales.topBidders_congr
#print axioms Krishna.SequentialSales.PriceRule
#print axioms Krishna.SequentialSales.firstRule
#print axioms Krishna.SequentialSales.secondRule
#print axioms Krishna.SequentialSales.IsLocalRule
#print axioms Krishna.SequentialSales.isLocalRule_first
#print axioms Krishna.SequentialSales.isLocalRule_second
#print axioms Krishna.SequentialSales.expect
#print axioms Krishna.SequentialSales.expect_zero
#print axioms Krishna.SequentialSales.expect_succ
#print axioms Krishna.SequentialSales.expect_succ_of_lt
#print axioms Krishna.SequentialSales.expect_succ_mem
#print axioms Krishna.SequentialSales.expect_congr
#print axioms Krishna.SequentialSales.card_active_append
#print axioms Krishna.SequentialSales.expect_mem
#print axioms Krishna.SequentialSales.profit
#print axioms Krishna.SequentialSales.profit_append
#print axioms Krishna.SequentialSales.profit_of_mem_active
#print axioms Krishna.SequentialSales.expect_profit_of_notMem
#print axioms Krishna.SequentialSales.expect_profit_win
#print axioms Krishna.SequentialSales.Strategy
#print axioms Krishna.SequentialSales.plansAt
#print axioms Krishna.SequentialSales.plansAt_self
#print axioms Krishna.SequentialSales.plansAt_of_ne
#print axioms Krishna.SequentialSales.continuationPayoff
#print axioms Krishna.SequentialSales.interimPayoff
#print axioms Krishna.SequentialSales.IsSymmetricEq
#print axioms Krishna.SequentialSales.IsMeasurableRecord
#print axioms Krishna.SequentialSales.IsMeasurableHistory
#print axioms Krishna.SequentialSales.IsMeasurablePlan
#print axioms Krishna.SequentialSales.IsMeasurableStrategy
#print axioms Krishna.SequentialSales.IsMeasurableRule
#print axioms Krishna.SequentialSales.isMeasurableRule_first
#print axioms Krishna.SequentialSales.isMeasurableRule_second
#print axioms Krishna.SequentialSales.IsMeasurableRecord.const
#print axioms Krishna.SequentialSales.IsMeasurableRecord.append
#print axioms Krishna.SequentialSales.IsMeasurableRecord.announced
#print axioms Krishna.SequentialSales.IsMeasurableRecord.active_eq
#print axioms Krishna.SequentialSales.measurableSet_mem_topBidders
#print axioms Krishna.SequentialSales.measurable_expect
#print axioms Krishna.SequentialSales.measurable_profit
#print axioms Krishna.SequentialSales.measurable_plansAt
#print axioms Krishna.SequentialSales.IsMeasurableStrategy.plan
#print axioms Krishna.SequentialSales.measurable_expect_profit
#print axioms Krishna.SequentialSales.Below
#print axioms Krishna.SequentialSales.mem_below
#print axioms Krishna.SequentialSales.below_univ
#print axioms Krishna.SequentialSales.measurableSet_below
#print axioms Krishna.SequentialSales.measure_below
#print axioms Krishna.SequentialSales.measureReal_below
#print axioms Krishna.SequentialSales.below_congr_ae
#print axioms Krishna.SequentialSales.measurePreserving_replace
#print axioms Krishna.SequentialSales.TopAt
#print axioms Krishna.SequentialSales.measurableSet_topAt
#print axioms Krishna.SequentialSales.ae_injective
#print axioms Krishna.SequentialSales.below_ae_eq_iUnion_topAt
#print axioms Krishna.SequentialSales.pairwiseDisjoint_topAt
#print axioms Krishna.SequentialSales.update_mem_topAt
#print axioms Krishna.SequentialSales.integrable_topAt
#print axioms Krishna.SequentialSales.setIntegral_topAt
#print axioms Krishna.SequentialSales.ae_integrableOn_topAt
#print axioms Krishna.SequentialSales.integrableOn_topAt
#print axioms Krishna.SequentialSales.integrableOn_topAt_of_below
#print axioms Krishna.SequentialSales.ae_integrable_below
#print axioms Krishna.SequentialSales.integrable_below
#print axioms Krishna.SequentialSales.setIntegral_below
#print axioms Krishna.SequentialSales.kth
#print axioms Krishna.SequentialSales.measurable_kth
#print axioms Krishna.SequentialSales.kth_le_iff
#print axioms Krishna.SequentialSales.exists_kth_eq
#print axioms Krishna.SequentialSales.kth_congr
#print axioms Krishna.SequentialSales.kth_univ
#print axioms Krishna.SequentialSales.kth_one_of_forall_le
#print axioms Krishna.SequentialSales.kth_succ_of_forall_le
#print axioms Krishna.SequentialSales.update_le_of_mem_below
#print axioms Krishna.SequentialSales.kth_one_update
#print axioms Krishna.SequentialSales.kth_update
#print axioms Krishna.SequentialSales.kth_update_le
#print axioms Krishna.SequentialSales.measurePreserving_restrict
#print axioms Krishna.SequentialSales.integrable_kth
#print axioms Krishna.SequentialSales.condBelow_of_nonpos
#print axioms Krishna.SequentialSales.F_mul_condBelow
#print axioms Krishna.SequentialSales.IsBidFunction
#print axioms Krishna.SequentialSales.IsBidFunction.mk
#print axioms Krishna.SequentialSales.IsBidFunction.cont
#print axioms Krishna.SequentialSales.IsBidFunction.mono
#print axioms Krishna.SequentialSales.IsBidFunction.strict
#print axioms Krishna.SequentialSales.IsBidFunction.zero
#print axioms Krishna.SequentialSales.isBidFunction_id
#print axioms Krishna.SequentialSales.IsBidFunction.nonneg
#print axioms Krishna.SequentialSales.intervalIntegrable_mul_f
#print axioms Krishna.SequentialSales.condBelow_mem_Ioo
#print axioms Krishna.SequentialSales.condBelow_nonneg
#print axioms Krishna.SequentialSales.condBelow_increment
#print axioms Krishna.SequentialSales.IsBidFunction.condBelow
#print axioms Krishna.SequentialSales.restMean
#print axioms Krishna.SequentialSales.restMean_zero
#print axioms Krishna.SequentialSales.restMean_succ
#print axioms Krishna.SequentialSales.restMean_succ_eq
#print axioms Krishna.SequentialSales.isBidFunction_restMean
#print axioms Krishna.SequentialSales.restMean_succ_mem_Ioo
#print axioms Krishna.SequentialSales.restMean_nonneg
#print axioms Krishna.SequentialSales.restMean_le
#print axioms Krishna.SequentialSales.restMean_lt
#print axioms Krishna.SequentialSales.integrable_restMean
#print axioms Krishna.SequentialSales.integrable_weight_mul
#print axioms Krishna.SequentialSales.setIntegral_weight
#print axioms Krishna.SequentialSales.setIntegral_weight_one
#print axioms Krishna.SequentialSales.setIntegral_weight_le
#print axioms Krishna.SequentialSales.prob_below_Iio
#print axioms Krishna.SequentialSales.setIntegral_kth_aux
#print axioms Krishna.SequentialSales.setIntegral_kth
#print axioms Krishna.SequentialSales.setIntegral_kth_update
#print axioms Krishna.SequentialSales.integrable_kth_update
#print axioms Krishna.SequentialSales.firstBid
#print axioms Krishna.SequentialSales.secondBid
#print axioms Krishna.SequentialSales.secondBid_eq_firstBid
#print axioms Krishna.SequentialSales.secondBid_last
#print axioms Krishna.SequentialSales.isBidFunction_firstBid
#print axioms Krishna.SequentialSales.isBidFunction_secondBid
#print axioms Krishna.SequentialSales.firstBid_mem_Ioo
#print axioms Krishna.SequentialSales.revealed
#print axioms Krishna.SequentialSales.cap
#print axioms Krishna.SequentialSales.cappedStrategy
#print axioms Krishna.SequentialSales.revealed_nil
#print axioms Krishna.SequentialSales.cap_eq_self
#print axioms Krishna.SequentialSales.bddBelow_insert_revealed
#print axioms Krishna.SequentialSales.cap_le
#print axioms Krishna.SequentialSales.cap_mem
#print axioms Krishna.SequentialSales.Iio_cap_subset
#print axioms Krishna.SequentialSales.lowerBounds_subset_Iic_cap
#print axioms Krishna.SequentialSales.Iio_subset_lowerBounds_append
#print axioms Krishna.SequentialSales.cappedStrategy_eq
#print axioms Krishna.SequentialSales.isMeasurableStrategy_capped
#print axioms Krishna.SequentialSales.rival_bid
#print axioms Krishna.SequentialSales.first_top_win
#print axioms Krishna.SequentialSales.first_top_lose
#print axioms Krishna.SequentialSales.firstStrategy
#print axioms Krishna.SequentialSales.isMeasurable_firstStrategy
#print axioms Krishna.SequentialSales.ae_mem_support
#print axioms Krishna.SequentialSales.integrable_gain
#print axioms Krishna.SequentialSales.integrable_gain_update
#print axioms Krishna.SequentialSales.setIntegral_sub_kth_update
#print axioms Krishna.SequentialSales.setIntegral_sub_kth_update_le
#print axioms Krishna.SequentialSales.setIntegral_gain_update_of_le
#print axioms Krishna.SequentialSales.setIntegral_gain_update_succ
#print axioms Krishna.SequentialSales.first_le
#print axioms Krishna.SequentialSales.first_profit_mem
#print axioms Krishna.SequentialSales.first_integrable
#print axioms Krishna.SequentialSales.first_eq
#print axioms Krishna.SequentialSales.first_interimPayoff
#print axioms Krishna.SequentialSales.first_interimPayoff_le
#print axioms Krishna.SequentialSales.firstStrategy_isSymmetricEq
#print axioms Krishna.SequentialSales.belief
#print axioms Krishna.SequentialSales.integral_belief
#print axioms Krishna.SequentialSales.card_active
#print axioms Krishna.SequentialSales.firstStrategy_sequentially_optimal
#print axioms Krishna.SequentialSales.secondStrategy
#print axioms Krishna.SequentialSales.isMeasurable_secondStrategy
#print axioms Krishna.SequentialSales.second_rival_bid
#print axioms Krishna.SequentialSales.secondRule_eq
#print axioms Krishna.SequentialSales.winWeight
#print axioms Krishna.SequentialSales.winWeight_mem
#print axioms Krishna.SequentialSales.second_step
#print axioms Krishna.SequentialSales.second_price_next
#print axioms Krishna.SequentialSales.second_lose_integral
#print axioms Krishna.SequentialSales.second_le_top
#print axioms Krishna.SequentialSales.secondRule_mem
#print axioms Krishna.SequentialSales.second_abs_profit_le
#print axioms Krishna.SequentialSales.second_integrable_comp
#print axioms Krishna.SequentialSales.integrable_sum_abs
#print axioms Krishna.SequentialSales.le_sum_abs
#print axioms Krishna.SequentialSales.second_integrable
#print axioms Krishna.SequentialSales.second_integrable_update
#print axioms Krishna.SequentialSales.second_eq_top
#print axioms Krishna.SequentialSales.second_interimPayoff
#print axioms Krishna.SequentialSales.second_interimPayoff_le
#print axioms Krishna.SequentialSales.secondStrategy_isSymmetricEq
#print axioms Krishna.SequentialSales.topBelief
#print axioms Krishna.SequentialSales.secondStrategy_sequentially_optimal
#print axioms Krishna.SequentialSales.saleRecord
#print axioms Krishna.SequentialSales.saleRecord_succ
#print axioms Krishna.SequentialSales.saleRecord_zero
#print axioms Krishna.SequentialSales.length_saleRecord
#print axioms Krishna.SequentialSales.saleRecord_congr
#print axioms Krishna.SequentialSales.mem_active_saleRecord
#print axioms Krishna.SequentialSales.expect_saleRecord
#print axioms Krishna.SequentialSales.IsRanking
#print axioms Krishna.SequentialSales.exists_isRanking
#print axioms Krishna.SequentialSales.IsRanking.value
#print axioms Krishna.SequentialSales.IsRanking.injOn
#print axioms Krishna.SequentialSales.IsRanking.exists_rank
#print axioms Krishna.SequentialSales.IsRanking.lt
#print axioms Krishna.SequentialSales.IsRanking.mem_active
#print axioms Krishna.SequentialSales.IsRanking.self_mem_active
#print axioms Krishna.SequentialSales.sold_in_order
#print axioms Krishna.SequentialSales.first_path
#print axioms Krishna.SequentialSales.second_path
#print axioms Krishna.SequentialSales.priceAt
#print axioms Krishna.SequentialSales.priceAt_saleRecord
#print axioms Krishna.SequentialSales.pricePath
#print axioms Krishna.SequentialSales.first_pricePath
#print axioms Krishna.SequentialSales.second_pricePath
#print axioms Krishna.SequentialSales.wonBy
#print axioms Krishna.SequentialSales.wonBy_saleRecord
#print axioms Krishna.SequentialSales.allocated_efficiently
#print axioms Krishna.SequentialSales.first_efficient
#print axioms Krishna.SequentialSales.second_efficient
#print axioms Krishna.SequentialSales.merge
#print axioms Krishna.SequentialSales.merge_mem
#print axioms Krishna.SequentialSales.merge_notMem
#print axioms Krishna.SequentialSales.merge_merge
#print axioms Krishna.SequentialSales.merge_self
#print axioms Krishna.SequentialSales.measurable_merge
#print axioms Krishna.SequentialSales.measurePreserving_merge
#print axioms Krishna.SequentialSales.KnownBelow
#print axioms Krishna.SequentialSales.measurableSet_knownBelow
#print axioms Krishna.SequentialSales.claim_15_posterior
#print axioms Krishna.SequentialSales.claim_15_revealed
#print axioms Krishna.SequentialSales.claim_15_belief_first
#print axioms Krishna.SequentialSales.claim_15_belief_second
#print axioms Krishna.SequentialSales.measurable_kths
#print axioms Krishna.SequentialSales.integrable_restMean_kth
#print axioms Krishna.SequentialSales.setIntegral_rank
#print axioms Krishna.SequentialSales.topInfo
#print axioms Krishna.SequentialSales.measurable_topVec
#print axioms Krishna.SequentialSales.topInfo_le
#print axioms Krishna.SequentialSales.measurable_topInfo
#print axioms Krishna.SequentialSales.topInfo_mono
#print axioms Krishna.SequentialSales.condExp_orderStat
#print axioms Krishna.SequentialSales.condExp_of_projections
#print axioms Krishna.SequentialSales.martingale_natural
#print axioms Krishna.SequentialSales.measurable_pricePath
#print axioms Krishna.SequentialSales.first_price_condExp
#print axioms Krishna.SequentialSales.second_price_condExp
#print axioms Krishna.SequentialSales.stronglyMeasurable_first_price
#print axioms Krishna.SequentialSales.stronglyMeasurable_second_price
#print axioms Krishna.SequentialSales.measurable_bid_orderStat
#print axioms Krishna.SequentialSales.first_price_martingale
#print axioms Krishna.SequentialSales.second_price_martingale
#print axioms Krishna.SequentialSales.first_next_price
#print axioms Krishna.SequentialSales.second_next_price
#print axioms Krishna.SequentialSales.expected_price
#print axioms Krishna.SequentialSales.WinsAt
#print axioms Krishna.SequentialSales.measurableSet_winsAt
#print axioms Krishna.SequentialSales.winsAt_zero
#print axioms Krishna.SequentialSales.integrable_comp_kth
#print axioms Krishna.SequentialSales.setIntegral_winsAt_aux
#print axioms Krishna.SequentialSales.setIntegral_winsAt
#print axioms Krishna.SequentialSales.measureReal_kth_le
#print axioms Krishna.SequentialSales.kth_lt_ae_eq
#print axioms Krishna.SequentialSales.measureReal_winsAt
#print axioms Krishna.SequentialSales.winsAt_pos
#print axioms Krishna.SequentialSales.setIntegral_winsAt_restMean
#print axioms Krishna.SequentialSales.setIntegral_winsAt_kth
#print axioms Krishna.SequentialSales.condWin
#print axioms Krishna.SequentialSales.condWin_eq
#print axioms Krishna.SequentialSales.condWin_kth
#print axioms Krishna.SequentialSales.condWin_restMean
#print axioms Krishna.SequentialSales.setIntegral_next_lt
#print axioms Krishna.SequentialSales.card_rivals
#print axioms Krishna.SequentialSales.equation_15_10
#print axioms Krishna.SequentialSales.equation_15_9
#print axioms Krishna.SequentialSales.equation_15_9_integral
#print axioms Krishna.SequentialSales.equation_15_6
#print axioms Krishna.SequentialSales.equation_15_3
#print axioms Krishna.SequentialSales.equation_15_5
#print axioms Krishna.SequentialSales.winsAt_first
#print axioms Krishna.SequentialSales.equation_15_2
#print axioms Krishna.SequentialSales.equation_15_2_highest
#print axioms Krishna.SequentialSales.hasDerivAt_primitive
#print axioms Krishna.SequentialSales.claim_15_ode_product
#print axioms Krishna.SequentialSales.claim_15_ode
#print axioms Krishna.SequentialSales.claim_15_ratio
#print axioms Krishna.SequentialSales.equation_15_1
#print axioms Krishna.SequentialSales.equation_15_4
#print axioms Krishna.SequentialSales.claim_15_ode_unique
#print axioms Krishna.SequentialSales.equation_15_11_unique
#print axioms Krishna.SequentialSales.claim_15_bids_increase
#print axioms Krishna.SequentialSales.claim_15_second_higher
#print axioms Krishna.SequentialSales.claim_15_bids_printed_false
#print axioms Krishna.SequentialSales.firstStrategy_apply
#print axioms Krishna.SequentialSales.firstStrategy_on_path
#print axioms Krishna.SequentialSales.claim_15_second_period
#print axioms Krishna.SequentialSales.proposition_15_1
#print axioms Krishna.SequentialSales.proposition_15_2
#print axioms Krishna.SequentialSales.proposition_15_3
#print axioms Krishna.SequentialSales.paidIn
#print axioms Krishna.SequentialSales.paidIn_saleRecord
#print axioms Krishna.SequentialSales.paymentIn
#print axioms Krishna.SequentialSales.paymentTotal
#print axioms Krishna.SequentialSales.plansAt_eq_update
#print axioms Krishna.SequentialSales.ae_update
#print axioms Krishna.SequentialSales.IsRanking.card_filter
#print axioms Krishna.SequentialSales.IsRanking.eq_iff
#print axioms Krishna.SequentialSales.filter_rivals
#print axioms Krishna.SequentialSales.mem_winsAt_iff
#print axioms Krishna.SequentialSales.kth_rivals
#print axioms Krishna.SequentialSales.kth_update_self
#print axioms Krishna.SequentialSales.winsAt_update
#print axioms Krishna.SequentialSales.first_paidIn_ae
#print axioms Krishna.SequentialSales.first_paymentIn
#print axioms Krishna.SequentialSales.second_paymentIn
#print axioms Krishna.SequentialSales.claim_15_payments_equal
#print axioms Krishna.SequentialSales.sum_setIntegral_winsAt
#print axioms Krishna.SequentialSales.claim_15_total_payments
#print axioms Krishna.SequentialSales.claim_15_expected_revenue
#print axioms Krishna.SequentialSales.won
#print axioms Krishna.SequentialSales.paid
#print axioms Krishna.SequentialSales.profit_eq
#print axioms Krishna.SequentialSales.expect_linear
#print axioms Krishna.SequentialSales.payment
#print axioms Krishna.SequentialSales.AllocatesEfficiently
#print axioms Krishna.SequentialSales.efficientProb
#print axioms Krishna.SequentialSales.efficientProb_mono
#print axioms Krishna.SequentialSales.interimPayoff_efficient
#print axioms Krishna.SequentialSales.claim_15_payment_equivalence
#print axioms Krishna.SequentialSales.won_saleRecord
#print axioms Krishna.SequentialSales.paid_saleRecord
#print axioms Krishna.SequentialSales.won_ranking
#print axioms Krishna.SequentialSales.increasing_allocatesEfficiently
#print axioms Krishna.SequentialSales.first_allocatesEfficiently
#print axioms Krishna.SequentialSales.second_allocatesEfficiently
#print axioms Krishna.SequentialSales.first_payment
#print axioms Krishna.SequentialSales.claim_15_efficient_payment
#print axioms Krishna.SequentialSales.last_auction
#print axioms Krishna.SequentialSales.ae_ne
#print axioms Krishna.SequentialSales.setIntegral_last_auction
#print axioms Krishna.SequentialSales.claim_15_last_payoff
#print axioms Krishna.SequentialSales.claim_15_overbid
#print axioms Krishna.SequentialSales.pretendFirst
#print axioms Krishna.SequentialSales.pretendFirst_self
#print axioms Krishna.SequentialSales.isMeasurablePlan_pretendFirst
#print axioms Krishna.SequentialSales.pretendFirst_mem
#print axioms Krishna.SequentialSales.integrable_pretendFirst
#print axioms Krishna.SequentialSales.integrable_min_gain
#print axioms Krishna.SequentialSales.claim_15_deviation
#print axioms Krishna.SequentialSales.highFormula
#print axioms Krishna.SequentialSales.lowFormula
#print axioms Krishna.SequentialSales.claim_15_deviation_high
#print axioms Krishna.SequentialSales.claim_15_deviation_low
#print axioms Krishna.SequentialSales.claim_15_focs
#print axioms Krishna.SequentialSales.claim_15_first_ode
#print axioms Krishna.SequentialSales.claim_15_first_necessary
#print axioms Krishna.SequentialSales.claim_15_second_ode
#print axioms Krishna.SequentialSales.claim_15_second_necessary
#print axioms Krishna.SequentialSales.tendsto_right_slope
#print axioms Krishna.SequentialSales.equation_15_7
#print axioms Krishna.SequentialSales.equation_15_8
#print axioms Krishna.SequentialSales.two_in_interval_le
#print axioms Krishna.SequentialSales.claim_15_two_in_interval
#print axioms Krishna.SequentialSales.second_price_step
#print axioms Krishna.SequentialSales.rivalBid
#print axioms Krishna.SequentialSales.last_second_price
#print axioms Krishna.SequentialSales.rivalBid_update
#print axioms Krishna.SequentialSales.claim_15_last_dominant
#print axioms Krishna.SequentialSales.claim_15_last_dominant_strict
#print axioms Krishna.SequentialSales.rivalPlans
#print axioms Krishna.SequentialSales.rivalPlans_payoff
#print axioms Krishna.SequentialSales.claim_15_none_dominant
#print axioms Krishna.SequentialSales.claim_15_equilibrium_not_dominant
#print axioms Krishna.SequentialSales.uncertainBid
#print axioms Krishna.SequentialSales.uncertainStrategy
#print axioms Krishna.SequentialSales.uncertainPayoff
#print axioms Krishna.SequentialSales.isBidFunction_uncertainBid
#print axioms Krishna.SequentialSales.topTwo
#print axioms Krishna.SequentialSales.uncertainProfit
#print axioms Krishna.SequentialSales.topTwo_le
#print axioms Krishna.SequentialSales.uncertain_pointwise
#print axioms Krishna.SequentialSales.measurable_winWeight
#print axioms Krishna.SequentialSales.claim_15_uncertain_equilibrium
#print axioms Krishna.SequentialSales.claim_15_uncertain_higher
#print axioms Krishna.SequentialSales.uncertain_prices
#print axioms Krishna.SequentialSales.claim_15_uncertain_declining
#print axioms Krishna.SequentialSales.powerSlope
#print axioms Krishna.SequentialSales.IsPower
#print axioms Krishna.SequentialSales.IsPower.mk
#print axioms Krishna.SequentialSales.IsPower.pos
#print axioms Krishna.SequentialSales.IsPower.support
#print axioms Krishna.SequentialSales.IsPower.cdf
#print axioms Krishna.SequentialSales.IsPower.density
#print axioms Krishna.SequentialSales.isPower_uniform
#print axioms Krishna.SequentialSales.isPower_square
#print axioms Krishna.SequentialSales.power_restMean
#print axioms Krishna.SequentialSales.uniform_slope
#print axioms Krishna.SequentialSales.example_15_1
#print axioms Krishna.SequentialSales.example_15_1_last
#print axioms Krishna.SequentialSales.example_15_1_figure
#print axioms Krishna.SequentialSales.example_15_2
#print axioms Krishna.SequentialSales.example_15_2_figure
#print axioms Krishna.SequentialSales.power_integrable
#print axioms Krishna.SequentialSales.example_15_1_2_equilibrium
#print axioms Krishna.SequentialSales.squareDist
#print axioms Krishna.SequentialSales.problem_15_1_a
#print axioms Krishna.SequentialSales.problem_15_1_b
#print axioms Krishna.SequentialSales.linear_price_cdf
#print axioms Krishna.SequentialSales.square_prices
#print axioms Krishna.SequentialSales.problem_15_1_c
#print axioms Krishna.SequentialSales.problem_15_1_c_mean
#print axioms Krishna.SequentialSales.second_prices_riskier
#print axioms Krishna.SequentialSales.TwoUnitPlan
#print axioms Krishna.SequentialSales.TwoUnitPlan.mk
#print axioms Krishna.SequentialSales.TwoUnitPlan.first
#print axioms Krishna.SequentialSales.TwoUnitPlan.afterWin
#print axioms Krishna.SequentialSales.TwoUnitPlan.afterLoss
#print axioms Krishna.SequentialSales.secondStage
#print axioms Krishna.SequentialSales.profitWin
#print axioms Krishna.SequentialSales.profitLose
#print axioms Krishna.SequentialSales.twoUnitProfit
#print axioms Krishna.SequentialSales.secondStage_truthful
#print axioms Krishna.SequentialSales.secondStage_le
#print axioms Krishna.SequentialSales.drawType
#print axioms Krishna.SequentialSales.measurable_drawType
#print axioms Krishna.SequentialSales.typeLaw
#print axioms Krishna.SequentialSales.isProbabilityMeasure_typeLaw
#print axioms Krishna.SequentialSales.ae_typeLaw
#print axioms Krishna.SequentialSales.integral_typeLaw
#print axioms Krishna.SequentialSales.integral_typeLaw_high
#print axioms Krishna.SequentialSales.integral_typeLaw_low
#print axioms Krishna.SequentialSales.twoUnitPayoff
#print axioms Krishna.SequentialSales.IsTwoUnitEq
#print axioms Krishna.SequentialSales.truthfulSecond
#print axioms Krishna.SequentialSales.bestWin
#print axioms Krishna.SequentialSales.bestLose
#print axioms Krishna.SequentialSales.profitWin_le
#print axioms Krishna.SequentialSales.profitLose_le
#print axioms Krishna.SequentialSales.profitWin_truthful
#print axioms Krishna.SequentialSales.profitLose_truthful
#print axioms Krishna.SequentialSales.bestProfit
#print axioms Krishna.SequentialSales.twoUnitProfit_le
#print axioms Krishna.SequentialSales.twoUnitProfit_truthful
#print axioms Krishna.SequentialSales.integrable_bestProfit
#print axioms Krishna.SequentialSales.isTwoUnitEq_of_first
#print axioms Krishna.SequentialSales.firstPriceOf
#print axioms Krishna.SequentialSales.secondPriceOf
#print axioms Krishna.SequentialSales.pairLaw
#print axioms Krishna.SequentialSales.integral_symmetric
#print axioms Krishna.SequentialSales.firstPriceOf_swap
#print axioms Krishna.SequentialSales.secondPriceOf_swap
#print axioms Krishna.SequentialSales.measurable_firstPriceOf
#print axioms Krishna.SequentialSales.measurable_secondPriceOf
#print axioms Krishna.SequentialSales.condExp_secondPrice
#print axioms Krishna.SequentialSales.problem_15_3_a_ex_post
#print axioms Krishna.SequentialSales.integrable_fst_typeLaw
#print axioms Krishna.SequentialSales.problem_15_3_a
#print axioms Krishna.SequentialSales.unitDist
#print axioms Krishna.SequentialSales.unit_integrable
#print axioms Krishna.SequentialSales.unit_law
#print axioms Krishna.SequentialSales.unit_ae
#print axioms Krishna.SequentialSales.unit_integral_Iio
#print axioms Krishna.SequentialSales.unit_integral_Ioi
#print axioms Krishna.SequentialSales.halfBid
#print axioms Krishna.SequentialSales.measurable_halfBid
#print axioms Krishna.SequentialSales.lose_integral
#print axioms Krishna.SequentialSales.half_integral
#print axioms Krishna.SequentialSales.problem_15_2_a_rival
#print axioms Krishna.SequentialSales.problem_15_2_a
#print axioms Krishna.SequentialSales.typeLaw_ne
#print axioms Krishna.SequentialSales.pairLaw_ne
#print axioms Krishna.SequentialSales.ae_pairLaw
#print axioms Krishna.SequentialSales.unit_openSupport
#print axioms Krishna.SequentialSales.integrable_secondPrice
#print axioms Krishna.SequentialSales.half_prices
#print axioms Krishna.SequentialSales.problem_15_2_b
#print axioms Krishna.SequentialSales.problem_15_3_b_lt
#print axioms Krishna.SequentialSales.problem_15_3_b_le
#print axioms Krishna.SequentialSales.low_prices
#print axioms Krishna.SequentialSales.problem_15_3_b
