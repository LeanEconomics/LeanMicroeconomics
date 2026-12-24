/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaFoundations.Distributions
import KrishnaFoundations.OrderStatistics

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
