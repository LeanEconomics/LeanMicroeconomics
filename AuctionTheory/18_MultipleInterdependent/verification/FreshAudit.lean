import KrishnaEnglishEfficiency.ValuationExamples
import KrishnaMultiunitPrivate.SealedBidAuctions
import KrishnaMultiunitPrivate.VickreyAuction
import KrishnaInterdependentMechanisms.GeneralizedVCG
import KrishnaEnglishEfficiency.BreakEvenStrategies
import KrishnaMultiunitPrivate.AusubelEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Matrix.Mul
import KrishnaFoundations.Basic
import KrishnaInterdependentMechanisms.CrossingNecessity
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Interdependent marginal values for several units

Krishna, *Auction Theory*, §18.1, pp. 251-252.

* `MultiunitValuations ι K`: `K` identical units, buyers `ι` with signals in `[0, ω_i]`, and the
  marginal value `v i k x` of buyer `i` for unit `k` (counted from `0`) at the signals `x`.
  Marginal values decrease in `k`, are continuously differentiable on the box of signals,
  nondecreasing in all signals (18.1), and have a positive derivative in the own signal.
* `MultiunitValuations.SingleCrossing`: the multiunit single crossing condition (18.2). "Among the
  `K` highest" means that fewer than `K` of the `N K` marginal values are strictly higher. With one
  unit this is the condition of Chapter 9, `singleCrossing_one_iff`.
* `MultiunitValuations.slice`: the single-unit valuations of Chapter 9 in which every buyer has one
  fixed marginal value.
* `linearUnits`: the values `a_k x_i + b ∑_{j ≠ i} x_j` with `a_k > b ≥ 0`, an instance for every
  number of buyers and units.

The values at the signals `0` need not be `0`; they only have to be nonnegative.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] {K : ℕ}

/-- **Interdependent valuations for `K` units** (Krishna, pp. 251-252). The marginal value of buyer
`i` for unit `k` is the function `v i k` of all signals, with partial derivatives
`dv i k j = ∂v_k^i/∂x^j` on the closed box `∏ [0, ω_i]`. Condition (18.1) consists of `dv_nonneg`
and `dv_own_pos`. -/
structure MultiunitValuations (ι : Type*) [Fintype ι] (K : ℕ) where
  ω : ι → ℝ
  ω_pos : ∀ i, 0 < ω i
  v : ι → Fin K → (ι → ℝ) → ℝ
  dv : ι → Fin K → ι → (ι → ℝ) → ℝ
  hasFDeriv : ∀ i k, ∀ x ∈ Set.Icc 0 ω, HasFDerivWithinAt (v i k)
    (∑ j, dv i k j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) (Set.Icc 0 ω) x
  dv_cont : ∀ i k j, ContinuousOn (dv i k j) (Set.Icc 0 ω)
  v_zero_nonneg : ∀ i k, 0 ≤ v i k 0
  decreasing : ∀ i, ∀ x ∈ Set.Icc 0 ω, Antitone fun k => v i k x
  dv_nonneg : ∀ i k j, ∀ x ∈ Set.Icc 0 ω, 0 ≤ dv i k j x
  dv_own_pos : ∀ i k, ∀ x ∈ Set.Icc 0 ω, 0 < dv i k i x

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- The set of signal profiles, `∏_i [0, ω_i]`. -/
abbrev box : Set (ι → ℝ) := Set.Icc 0 V.ω

/-- The vectors of marginal values `v^i(x)` of all buyers (Krishna, p. 252), in the form of bids. -/
def marginals (x : ι → ℝ) (i : ι) (k : Fin K) : ℝ := V.v i k x

/-- Marginal values decrease in the unit. -/
theorem marginals_antitone {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) : Antitone (V.marginals x i) :=
  V.decreasing i x hx

/-- The valuations of Chapter 9 for one object in which buyer `i`'s value is his marginal value for
unit `κ i`, normalised to `0` at the zero signals. -/
def slice (κ : ι → Fin K) : Valuations ι where
  ω := V.ω
  ω_pos := V.ω_pos
  v i x := V.v i (κ i) x - V.v i (κ i) 0
  dv i j x := V.dv i (κ i) j x
  hasFDeriv i x hx := (V.hasFDeriv i (κ i) x hx).sub_const _
  dv_cont i j := V.dv_cont i (κ i) j
  v_zero _ := sub_self _
  dv_nonneg i j := V.dv_nonneg i (κ i) j
  dv_own_pos i := V.dv_own_pos i (κ i)

/-- Marginal values are continuous. -/
theorem v_cont (i : ι) (k : Fin K) : ContinuousOn (V.v i k) V.box := fun x hx =>
  (V.hasFDeriv i k x hx).continuousWithinAt

/-- Marginal values are nondecreasing in all signals. -/
theorem v_mono (i : ι) (k : Fin K) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxy : x ≤ y) :
    V.v i k x ≤ V.v i k y :=
  (sub_le_sub_iff_right _).1 ((V.slice fun _ => k).v_mono i hx hy hxy)

/-- Marginal values are strictly increasing in the own signal. -/
theorem v_strict (i : ι) (k : Fin K) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxy : x ≤ y)
    (hi : x i < y i) : V.v i k x < V.v i k y :=
  (sub_lt_sub_iff_right _).1 ((V.slice fun _ => k).v_strict i hx hy hxy hi)

/-- The zero profile is a signal profile. -/
theorem zero_mem : (0 : ι → ℝ) ∈ V.box := ⟨le_rfl, fun i => (V.ω_pos i).le⟩

/-- Marginal values are nonnegative. -/
theorem v_nonneg (i : ι) (k : Fin K) {x : ι → ℝ} (hx : x ∈ V.box) : 0 ≤ V.v i k x :=
  (V.v_zero_nonneg i k).trans (V.v_mono i k V.zero_mem hx hx.1)

/-- **(18.1)** (Krishna, p. 252): `∂v_k^i/∂x^j` is the derivative of the marginal value with respect
to the signal of `j` alone. It is nonnegative, and positive if `j = i`. -/
theorem equation_18_1 [DecidableEq ι] (i : ι) (k : Fin K) (j : ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    HasDerivWithinAt (fun t => V.v i k (Function.update x j t)) (V.dv i k j x)
      (Set.Icc 0 (V.ω j)) (x j) ∧ 0 ≤ V.dv i k j x ∧ (j = i → 0 < V.dv i k j x) := by
  refine ⟨?_, V.dv_nonneg i k j x hx, fun h => h ▸ V.dv_own_pos _ k x hx⟩
  have h := ((V.slice fun _ => k).equation_9_2 i j hx).add_const (V.v i k 0)
  refine h.congr (fun t _ => ?_) ?_ <;> simp [slice]

/-- **Multiunit single crossing condition** (Krishna, (18.2), p. 252): for buyers `i ≠ j` and all
units `k` and `l`, `∂v_k^j/∂x^j > ∂v_l^i/∂x^j` at every signal profile at which `v_k^j` and `v_l^i`
are equal and among the `K` highest of all marginal values, that is, at least equal to the `K`-th
highest. -/
def SingleCrossing : Prop :=
  ∀ j i, i ≠ j → ∀ k l, ∀ x ∈ V.box, V.v j k x = V.v i l x →
    lowestWinningBid (V.marginals x) ≤ V.v j k x → V.dv i l j x < V.dv j k j x

/-- A marginal value is among the `K` highest iff fewer than `K` marginal values are higher. -/
theorem amongHighest_iff [Nonempty ι] (hK : 0 < K) (x : ι → ℝ) (y : ℝ) :
    lowestWinningBid (V.marginals x) ≤ y ↔
      (Finset.univ.filter fun c : ι × Fin K => y < V.v c.1 c.2 x).card < K := by
  refine orderStat_le_iff hK ?_ _ _
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_mul_of_pos_left K Fintype.card_pos

/-- With one unit for sale, (18.2) is the single crossing condition (9.1) of Chapter 9. -/
theorem singleCrossing_one_iff [Nonempty ι] (W : MultiunitValuations ι 1) :
    W.SingleCrossing ↔ SingleCrossingOn W.box (fun i => W.v i 0) fun i j => W.dv i 0 j := by
  have key : ∀ x i, lowestWinningBid (W.marginals x) ≤ W.v i 0 x ↔
      IsMaximal (fun i => W.v i 0) x i := by
    intro x i
    rw [W.amongHighest_iff one_pos, Nat.lt_one_iff, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    constructor
    · intro h l
      exact not_lt.1 (h (Finset.mem_univ (l, 0)))
    · rintro h ⟨l, m⟩ -
      rw [Subsingleton.elim m 0]
      exact not_lt.2 (h l)
  constructor
  · intro h i j hij x hx hi hj
    exact h j i hij 0 0 x hx (le_antisymm (hi j) (hj i)) ((key x j).2 hj)
  · intro h j i hij k l x hx heq hle
    rw [Subsingleton.elim k 0, Subsingleton.elim l 0] at *
    have hj := (key x j).1 hle
    exact h i j hij x hx (fun m => (hj m).trans heq.le) hj

end MultiunitValuations

/-! ### Linear marginal values -/

/-- The linear marginal values `v_k^i(x) = a_k x_i + b ∑_{j ≠ i} x_j`. -/
noncomputable def linearUnits (ι : Type*) [Fintype ι] [DecidableEq ι] (a : Fin K → ℝ) (b : ℝ)
    (ha : Antitone a) (hb : 0 ≤ b) (hab : ∀ k, b < a k) : MultiunitValuations ι K where
  ω _ := 1
  ω_pos _ := one_pos
  v i k x := ∑ j, (if j = i then a k else b) * x j
  dv i k j _ := if j = i then a k else b
  hasFDeriv i k x _ := by
    have h : HasFDerivAt (fun x : ι → ℝ => ∑ j, (if j = i then a k else b) * x j)
        (∑ j, (if j = i then a k else b) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ι => ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul _
    exact h.hasFDerivWithinAt
  dv_cont _ _ _ := continuousOn_const
  v_zero_nonneg i k := by simp
  decreasing i x hx k l hkl := Finset.sum_le_sum fun j _ => by
    refine mul_le_mul_of_nonneg_right ?_ (hx.1 j)
    split_ifs
    exacts [ha hkl, le_rfl]
  dv_nonneg i k j x _ := by
    split_ifs
    exacts [hb.trans (hab k).le, hb]
  dv_own_pos i k x _ := by simpa using hb.trans_lt (hab k)

/-- The linear marginal values satisfy the multiunit single crossing condition, and they vanish at
the zero signals. So the hypotheses of Propositions 18.1 and 18.2 can be satisfied for every number
of buyers and units. -/
theorem linearUnits_singleCrossing (ι : Type*) [Fintype ι] [DecidableEq ι] {a : Fin K → ℝ} {b : ℝ}
    (ha : Antitone a) (hb : 0 ≤ b) (hab : ∀ k, b < a k) :
    (linearUnits ι a b ha hb hab).SingleCrossing ∧
      ∀ i k, (linearUnits ι a b ha hb hab).v i k 0 = 0 := by
  constructor
  · intro j i hij k l x _ _ _
    change (if j = i then a l else b) < if j = j then a k else b
    simpa [hij.symm] using hab k
  · intro i k
    simp [linearUnits]

/-- The marginal values `v_k^i(x) = (K + 1 - k) x_i + ∑_{j ≠ i} x_j / 2` for `k = 1, …, K` satisfy
all assumptions of §18.1. -/
theorem multiunit_instance (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) :
    ∃ V : MultiunitValuations ι K, V.SingleCrossing ∧ (∀ i k, V.v i k 0 = 0) ∧
      ∀ i k x, V.v i k x = (K - k) * x i + ∑ j with j ≠ i, 1 / 2 * x j := by
  have ha : Antitone fun k : Fin K => (K : ℝ) - k := fun k l hkl => by
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    simp only
    linarith
  have hab : ∀ k : Fin K, (1 / 2 : ℝ) < (K : ℝ) - k := fun k => by
    have : (k : ℝ) + 1 ≤ K := by exact_mod_cast k.2
    linarith
  obtain ⟨h1, h2⟩ := linearUnits_singleCrossing ι ha (by norm_num) hab
  refine ⟨linearUnits ι _ (1 / 2) ha (by norm_num) hab, h1, h2, fun i k x => ?_⟩
  change ∑ j, (if j = i then (K : ℝ) - k else 1 / 2) * x j = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j = i)]
  congr 1
  · rw [Finset.filter_eq' Finset.univ i]
    simp
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_filter.1 hj).2
    simp only [this, ↓reduceIte]

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Marginal values and competing bids cross once

Krishna, *Auction Theory*, §18.1.1, pp. 252-253. The signals of the others are fixed and the signal
of buyer `i` varies.

* `V.competingValues x i l`: the competing bid `c_l^{-i}(x)`, the `l`-th highest of the others'
  marginal values, counted from `0`. To win unit `k` (from `0`) buyer `i` must defeat the one with
  the index `Fin.rev k`, the book's `c_{K-k+1}`.
* `competing_raise`: if `v_k^i ≥ c_l` at some signal of buyer `i`, then `v_k^i > c_l` at all his
  higher signals. This holds for the units `k` and `l` with `k + l ≤ K + 1` in the book's counting,
  which covers `l = K - k + 1`. The identity of the buyer whose value is `c_l` may change along the
  way, and (18.2) is used only where it is assumed.
* `claim_18_crosses_once`, `claim_18_crosses_locally`: the statement of p. 252 for these `k`, `l`.
* `claim_18_crosses_once_printed_false`: for other units it fails, because (18.2) says nothing about
  values that are not among the `K` highest.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

/-! ### Order statistics are continuous -/

/-- Adding a constant to all members of a family shifts its order statistics. -/
theorem orderStat_add_const {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card α) (x : α → ℝ) (d : ℝ) :
    orderStat k (fun a => x a + d) = orderStat k x + d := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [orderStat_le_iff hk hkn, ← le_sub_iff_add_le, orderStat_le_iff hk hkn]
  simp only [sub_lt_iff_lt_add]

/-- An order statistic is a continuous function of the family. -/
theorem continuous_orderStat {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card α) : Continuous fun x : α → ℝ => orderStat k x := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun x y => ?_)
  rw [← orderStat_add_const hk hkn]
  refine orderStat_mono hk hkn fun a => ?_
  have h := dist_le_pi_dist x y a
  rw [Real.dist_eq] at h
  linarith [le_abs_self (x a - y a)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- **Competing bids** `c^{-i}(x)` (Krishna, p. 252): the `K` highest marginal values of the buyers
other than `i` at the signals `x`, in decreasing order. -/
noncomputable def competingValues (x : ι → ℝ) (i : ι) (l : Fin K) : ℝ :=
  competing (V.marginals x) i l

variable {V} [Nontrivial ι]

/-- A competing bid is at most `y` iff at most `l` of the others' marginal values exceed `y`. -/
theorem competingValues_le_iff {x : ι → ℝ} {i : ι} {l : Fin K} {y : ℝ} :
    V.competingValues x i l ≤ y ↔
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => y < V.v c.1 c.2 x).card ≤ l := by
  rw [competingValues, competing, orderStat_le_iff (by omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i))]
  exact Nat.lt_succ_iff

/-- A competing bid is less than `y` iff at most `l` of the others' marginal values reach `y`. -/
theorem competingValues_lt_iff {x : ι → ℝ} {i : ι} {l : Fin K} {y : ℝ} :
    V.competingValues x i l < y ↔
      (Finset.univ.filter fun c : {j // j ≠ i} × Fin K => y ≤ V.v c.1 c.2 x).card ≤ l := by
  rw [competingValues, competing, ← not_le, le_orderStat_iff (by omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i)), not_le]
  exact Nat.lt_succ_iff

/-- If buyer `i`'s value for unit `k` is at least `c_l` and `k + l ≤ K + 1` (counted from `1`), it
is among the `K` highest marginal values. -/
theorem amongHighest_of_competing {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k l : Fin K}
    (hl : l ≤ Fin.rev k) (h : V.competingValues x i l ≤ V.v i k x) :
    lowestWinningBid (V.marginals x) ≤ V.v i k x := by
  have hk := k.2
  rw [V.amongHighest_iff (by omega)]
  set S := Finset.univ.filter fun c : ι × Fin K => V.v i k x < V.v c.1 c.2 x with hS
  have h1 := card_rivalWins S i
  have h2 : rivalWins S i =
      Finset.univ.filter fun c : {j // j ≠ i} × Fin K => V.v i k x < V.v c.1 c.2 x := by
    ext c; simp [rivalWins, hS]
  have h3 : units S i ≤ k := by
    rw [← card_wonUnits, ← Fin.card_Iio k]
    refine Finset.card_le_card fun m hm => ?_
    rw [Finset.mem_Iio]
    by_contra hkm
    have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 hm).2).2
    exact absurd (V.decreasing i x hx (not_lt.1 hkm)) (not_le.2 h4)
  have h5 := competingValues_le_iff.1 h
  rw [← h2] at h5
  have h6 : (l : ℕ) ≤ (Fin.rev k : ℕ) := hl
  rw [Fin.val_rev] at h6
  omega

omit [Nontrivial ι] in
/-- The signals of the others are fixed at `x`. At a signal `s` of buyer `i` at which his value for
unit `k` is among the `K` highest, every marginal value of another buyer that is not higher is lower
at slightly higher signals, and every one that is not lower is higher at slightly lower ones. -/
theorem SingleCrossing.near (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    {s : ℝ} (hs : s ∈ Set.Icc 0 (V.ω i))
    (htop : lowestWinningBid (V.marginals (Function.update x i s)) ≤
      V.v i k (Function.update x i s)) :
    ∀ᶠ t in nhdsWithin s (Set.Icc 0 (V.ω i)), ∀ c : {j // j ≠ i} × Fin K,
      (s < t → V.v c.1 c.2 (Function.update x i s) ≤ V.v i k (Function.update x i s) →
        V.v c.1 c.2 (Function.update x i t) < V.v i k (Function.update x i t)) ∧
      (t < s → V.v i k (Function.update x i s) ≤ V.v c.1 c.2 (Function.update x i s) →
        V.v i k (Function.update x i t) < V.v c.1 c.2 (Function.update x i t)) := by
  rw [Filter.eventually_all]
  intro c
  have hsb : Function.update x i s ∈ V.box := Valuations.update_mem_Icc hx hs
  have hder : ∀ j m, HasDerivWithinAt (fun t => V.v j m (Function.update x i t))
      (V.dv j m i (Function.update x i s)) (Set.Icc 0 (V.ω i)) s := by
    intro j m
    have := (V.equation_18_1 j m i hsb).1
    simpa only [Function.update_idem, Function.update_self] using this
  have hcont : ∀ j m, ContinuousWithinAt (fun t => V.v j m (Function.update x i t))
      (Set.Icc 0 (V.ω i)) s := fun j m => (hder j m).continuousWithinAt
  rcases lt_trichotomy (V.v c.1 c.2 (Function.update x i s)) (V.v i k (Function.update x i s))
    with hlt | heq | hgt
  · filter_upwards [(hcont c.1 c.2).eventually_lt (hcont i k) hlt] with t ht
    exact ⟨fun _ _ => ht, fun _ h => absurd h (not_le.2 hlt)⟩
  · have hd := (hder i k).sub (hder c.1 c.2)
    have hpos : 0 < V.dv i k i (Function.update x i s) - V.dv c.1 c.2 i (Function.update x i s) :=
      sub_pos.2 (hV i c.1 c.1.2 k c.2 _ hsb heq.symm htop)
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hd).eventually_const_lt hpos
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1] with t ht htI
    have key : t ≠ s → 0 < (t - s)⁻¹ * ((V.v i k (Function.update x i t) -
        V.v c.1 c.2 (Function.update x i t))) := fun hne => by
      have := ht ⟨htI, hne⟩
      rw [slope_def_module] at this
      simpa [heq] using this
    constructor
    · intro hst _
      have h2 := key hst.ne'
      exact sub_pos.1 ((pos_iff_pos_of_mul_pos h2).1 (inv_pos.2 (sub_pos.2 hst)))
    · intro hts _
      have h2 := key hts.ne
      have h3 : (t - s)⁻¹ < 0 := inv_lt_zero.2 (sub_neg.2 hts)
      exact sub_neg.1 (neg_of_mul_pos_right h2 h3.le)
  · filter_upwards [(hcont i k).eventually_lt (hcont c.1 c.2) hgt] with t ht
    exact ⟨fun _ h => absurd h (not_le.2 hgt), fun _ _ => ht⟩

/-- **Local crossing** (Krishna, p. 252). If `v_k^i = c_l` at the signal `s` of buyer `i`, with
`k + l ≤ K + 1` counted from `1`, then `v_k^i > c_l` at slightly higher and `v_k^i < c_l` at
slightly lower signals: the marginal value has the greater slope. -/
theorem claim_18_crosses_locally (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k l : Fin K} (hl : l ≤ Fin.rev k) {s : ℝ} (hs : s ∈ Set.Icc 0 (V.ω i))
    (heq : V.v i k (Function.update x i s) = V.competingValues (Function.update x i s) i l) :
    ∀ᶠ t in nhdsWithin s (Set.Icc 0 (V.ω i)),
      (s < t → V.competingValues (Function.update x i t) i l < V.v i k (Function.update x i t)) ∧
      (t < s → V.v i k (Function.update x i t) <
        V.competingValues (Function.update x i t) i l) := by
  have hsb : Function.update x i s ∈ V.box := Valuations.update_mem_Icc hx hs
  filter_upwards [hV.near hx hs (amongHighest_of_competing hsb hl heq.ge)] with t ht
  constructor
  · intro hst
    rw [competingValues_lt_iff]
    refine (Finset.card_le_card fun c hc => ?_).trans (competingValues_le_iff.1 heq.ge)
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    by_contra h
    exact absurd ((ht c).1 hst (not_lt.1 h)) (not_lt.2 hc.2)
  · intro hts
    rw [← not_le, competingValues_le_iff, not_le]
    refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := Finset.univ.filter
      fun c : {j // j ≠ i} × Fin K =>
        V.v i k (Function.update x i s) ≤ V.v c.1 c.2 (Function.update x i s)) fun c hc => ?_)
    · rw [← not_le, ← competingValues_lt_iff, not_lt]
      exact heq.le
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, (ht c).2 hts hc.2⟩

omit [Nontrivial ι] in
/-- Marginal values are continuous in one signal. -/
theorem continuousOn_update (V : MultiunitValuations ι K) {x : ι → ℝ} (hx : x ∈ V.box) (i j : ι)
    (k : Fin K) : ContinuousOn (fun t => V.v j k (Function.update x i t)) (Set.Icc 0 (V.ω i)) :=
  (V.v_cont j k).comp (Continuous.continuousOn (f := Function.update x i)
    (continuous_const.update i continuous_id)) fun _ ht => Valuations.update_mem_Icc hx ht

/-- Competing bids are continuous in the signal of buyer `i`. -/
theorem competingValues_continuousOn (V : MultiunitValuations ι K) {x : ι → ℝ} (hx : x ∈ V.box)
    (i : ι) (l : Fin K) :
    ContinuousOn (fun t => V.competingValues (Function.update x i t) i l)
      (Set.Icc 0 (V.ω i)) := by
  have hc : ContinuousOn (fun t => fun c : {j // j ≠ i} × Fin K =>
      V.v c.1 c.2 (Function.update x i t)) (Set.Icc 0 (V.ω i)) :=
    continuousOn_pi.2 fun c => V.continuousOn_update hx i c.1 c.2
  exact (continuous_orderStat (by omega)
    ((Nat.succ_le_of_lt l.2).trans (le_card_rivalBids i))).comp_continuousOn hc

/-- **How (18.2) is used** (Krishna, pp. 252-253). If the marginal value `v_k^i` is at least `c_l`
at the signals `x`, and the signal of buyer `i` alone increases, then `v_k^i` is above `c_l`. Here
`k + l ≤ K + 1` if units are counted from `1`. -/
theorem competing_raise (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k l : Fin K}
    (hl : l ≤ Fin.rev k) (h : V.competingValues x i l ≤ V.v i k x) {t : ℝ} (ht : x i < t)
    (ht' : t ≤ V.ω i) :
    V.competingValues (Function.update x i t) i l < V.v i k (Function.update x i t) := by
  have hI : Set.Icc (x i) t ⊆ Set.Icc 0 (V.ω i) := Set.Icc_subset_Icc (hx.1 i) ht'
  have hweak : Set.Icc (x i) t ⊆ {s | V.competingValues (Function.update x i s) i l ≤
      V.v i k (Function.update x i s)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_
      (by simpa only [Set.mem_ofPred_eq, Function.update_eq_self] using h) ?_
    · rw [Set.inter_comm]
      exact isClosed_Icc.isClosed_le ((V.competingValues_continuousOn hx i l).mono hI)
        ((V.continuousOn_update hx i i k).mono hI)
    · rintro s ⟨hs, hs'⟩
      have hsI := hI (Set.Ico_subset_Icc_self hs')
      have hIoc : ∀ᶠ r in nhdsWithin s (Set.Ioi s), r ∈ Set.Ioc s t := Ioc_mem_nhdsGT hs'.2
      have hle : nhdsWithin s (Set.Ioi s) ≤ nhdsWithin s (Set.Icc 0 (V.ω i)) := by
        refine nhdsWithin_le_of_mem ?_
        filter_upwards [hIoc] with r hr
        exact ⟨hsI.1.trans hr.1.le, hr.2.trans ht'⟩
      rcases (show V.competingValues (Function.update x i s) i l ≤
        V.v i k (Function.update x i s) from hs).lt_or_eq with hlt | heq
      · exact ((V.competingValues_continuousOn hx i l s hsI).eventually_lt
          (V.continuousOn_update hx i i k s hsI) hlt).filter_mono hle |>.mono fun r hr => hr.le
      · filter_upwards [(claim_18_crosses_locally hV hx hl hsI heq.symm).filter_mono hle, hIoc]
          with r hr hr'
        exact (hr.1 hr'.1).le
  have hend : t ∈ Set.Icc (x i) t := ⟨ht.le, le_rfl⟩
  refine lt_of_le_of_ne (hweak hend) fun heq => ?_
  have hleft := claim_18_crosses_locally hV hx hl (hI hend) heq.symm
  have hIco : ∀ᶠ r in nhdsWithin t (Set.Iio t), r ∈ Set.Ico (x i) t := Ico_mem_nhdsLT ht
  have hle : nhdsWithin t (Set.Iio t) ≤ nhdsWithin t (Set.Icc 0 (V.ω i)) := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [hIco] with r hr
    exact hI ⟨hr.1, hr.2.le⟩
  obtain ⟨r, hr, hr'⟩ := ((hleft.filter_mono hle).and hIco).exists
  exact absurd (hweak ⟨hr'.1, hr'.2.le⟩) (not_le.2 (hr.2 hr'.2))

/-- **p. 252** (Krishna), for the units to which it applies: as functions of the signal of buyer
`i`, his marginal value `v_k^i` and the competing bid `c_l^{-i}` are equal at most once, if
`k + l ≤ K + 1` (units counted from `1`). This includes the bid `c_{K-k+1}` that unit `k` must
defeat. -/
theorem claim_18_crosses_once (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k l : Fin K} (hl : l ≤ Fin.rev k) :
    {s ∈ Set.Icc 0 (V.ω i) | V.v i k (Function.update x i s) =
      V.competingValues (Function.update x i s) i l}.Subsingleton := by
  have key : ∀ s ∈ Set.Icc 0 (V.ω i), ∀ t ∈ Set.Icc 0 (V.ω i), s < t →
      V.v i k (Function.update x i s) = V.competingValues (Function.update x i s) i l →
      V.v i k (Function.update x i t) ≠ V.competingValues (Function.update x i t) i l := by
    intro s hs t ht hst h
    have := competing_raise hV (Valuations.update_mem_Icc hx hs) hl h.ge (t := t)
      (by simpa using hst) ht.2
    rw [Function.update_idem] at this
    exact this.ne'
  rintro s ⟨hs, h⟩ t ⟨ht, h'⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd h' (key s hs t ht hlt h)
  · exact heq
  · exact absurd h (key t ht s hs hgt h')

end MultiunitValuations

/-! ### A counterexample for other units -/

/-- Two buyers and two units: `v_1^1 = 10 x_1`, `v_2^1 = x_1`, `v_1^2 = 10 x_2` and
`v_2^2 = x_2 (1 + 8 x_1^2)`, with signals in `[0, 1]`. -/
def twiceCrossingValue (i : Fin 2) (k : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if k = 0 then 10 * x i else if i = 0 then x 0 else x 1 * (1 + 8 * x 0 ^ 2)

/-- The partial derivatives of `twiceCrossingValue`. -/
def twiceCrossingDeriv (i : Fin 2) (k : Fin 2) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if k = 0 then (if i = j then 10 else 0) else if i = 0 then (if j = 0 then 1 else 0) else
    if j = 0 then 16 * x 0 * x 1 else 1 + 8 * x 0 ^ 2

/-- The valuations `twiceCrossingValue` satisfy the assumptions of §18.1. -/
def twiceCrossing : MultiunitValuations (Fin 2) 2 where
  ω _ := 1
  ω_pos _ := one_pos
  v := twiceCrossingValue
  dv := twiceCrossingDeriv
  hasFDeriv i k x _ := by
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 x
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 x
    refine HasFDerivAt.hasFDerivWithinAt ?_
    fin_cases k
    · refine ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) i x).const_mul
        (10 : ℝ)).congr_fderiv ?_
      ext y
      fin_cases i <;> simp [twiceCrossingDeriv]
    · fin_cases i
      · refine h0.congr_fderiv ?_
        ext y
        simp [twiceCrossingDeriv]
      · refine (h1.mul (((h0.pow 2).const_mul (8 : ℝ)).const_add 1)).congr_fderiv ?_
        ext y
        simp [twiceCrossingDeriv]
        ring
  dv_cont i k j := by
    refine Continuous.continuousOn ?_
    unfold twiceCrossingDeriv
    split_ifs <;> fun_prop
  v_zero_nonneg i k := by
    fin_cases i <;> fin_cases k <;> simp [twiceCrossingValue]
  decreasing i x hx := by
    have h0 := hx.1 0
    have h1 := hx.1 1
    have h2 := hx.2 0
    simp only [Pi.zero_apply] at h0 h1
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases k
    fin_cases i
    · simp [twiceCrossingValue]; linarith
    · simp [twiceCrossingValue]; nlinarith [mul_nonneg h1 h0, mul_nonneg h1 (sub_nonneg.2 h2)]
  dv_nonneg i k j x hx := by
    have h0 := hx.1 0
    have h1 := hx.1 1
    simp only [Pi.zero_apply] at h0 h1
    unfold twiceCrossingDeriv
    split_ifs <;> positivity
  dv_own_pos i k x hx := by
    have h : 0 < 1 + 8 * x 0 ^ 2 := by positivity
    fin_cases i <;> fin_cases k <;> simp [twiceCrossingDeriv, h]

/-- The valuations `twiceCrossingValue` satisfy the multiunit single crossing condition. -/
theorem twiceCrossing_singleCrossing : twiceCrossing.SingleCrossing := by
  intro j i hij k l x hx heq hle
  have h0 : 0 ≤ x 0 := hx.1 0
  have h1 : 0 ≤ x 1 := hx.1 1
  have h2 : x 0 ≤ 1 := hx.2 0
  have h3 : x 1 ≤ 1 := hx.2 1
  rw [twiceCrossing.amongHighest_iff two_pos] at hle
  change twiceCrossingValue j k x = twiceCrossingValue i l x at heq
  change twiceCrossingDeriv i l j x < twiceCrossingDeriv j k j x
  -- the two second values are equal and among the highest only at the zero signals
  have hsecond : x 0 = x 1 * (1 + 8 * x 0 ^ 2) →
      (Finset.univ.filter fun c : Fin 2 × Fin 2 => x 0 < twiceCrossingValue c.1 c.2 x).card < 2 →
        x 0 * x 1 = 0 := by
    intro he hc
    by_contra hne
    have hp0 : 0 < x 0 := lt_of_le_of_ne h0 fun h => hne (by rw [← h, zero_mul])
    have hp1 : 0 < x 1 := lt_of_le_of_ne h1 fun h => hne (by rw [← h, mul_zero])
    have hsub : ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) ⊆
        Finset.univ.filter fun c : Fin 2 × Fin 2 => x 0 < twiceCrossingValue c.1 c.2 x := by
      intro c hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · simp only [twiceCrossingValue, ↓reduceIte]
        linarith
      · rw [Finset.mem_singleton.1 hc]
        simp only [twiceCrossingValue, ↓reduceIte]
        nlinarith [mul_nonneg h1 h0, mul_nonneg h1 (sub_nonneg.2 h2),
          mul_nonneg (mul_nonneg h1 h0) (sub_nonneg.2 h2)]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at this
    omega
  have hq : 0 < 1 + 8 * x 0 ^ 2 := by positivity
  have hj : j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0 := by omega
  have hk : k = 0 ∨ k = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk with rfl | rfl <;>
    rcases hl with rfl | rfl <;>
    simp only [twiceCrossingDeriv, twiceCrossingValue, one_ne_zero, zero_ne_one,
      ↓reduceIte] at heq ⊢
  · norm_num
  · by_contra hc
    rw [not_lt] at hc
    have h5 : 5 / 8 ≤ x 0 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h2), mul_nonneg hq.le (sub_nonneg.2 h3)]
  · exact one_pos
  · have h4 := hsecond heq hle
    nlinarith
  · norm_num
  · norm_num
  · exact hq
  · exact hq

/-- **p. 252** (Krishna), as printed, is false: under the single crossing condition a marginal value
`v_k^i` need not cross every competing bid `c_l^{-i}` at most once. In the example the second value
of buyer 1 is `x_1`, and with `x_2 = 1/6` the second competing bid is `(1 + 8 x_1^2)/6`. They are
equal at `x_1 = 1/4` and at `x_1 = 1/2`. Condition (18.2) does not apply to these values, which are
the two lowest of the four. -/
theorem claim_18_crosses_once_printed_false : twiceCrossing.SingleCrossing ∧
    ∃ x ∈ twiceCrossing.box, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, s ≠ t ∧
      ∀ r ∈ ({s, t} : Set ℝ), twiceCrossing.v 0 1 (Function.update x 0 r) =
        twiceCrossing.competingValues (Function.update x 0 r) 0 1 := by
  have hx : (fun _ => 1 / 6 : Fin 2 → ℝ) ∈ twiceCrossing.box :=
    ⟨fun _ => by simp, fun _ => by change (1 / 6 : ℝ) ≤ 1; norm_num⟩
  refine ⟨twiceCrossing_singleCrossing, fun _ => 1 / 6, hx, 1 / 4, by norm_num, 1 / 2,
    by norm_num, by norm_num, fun r hr => ?_⟩
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hr with rfl | rfl <;> norm_num
  have hb := Valuations.update_mem_Icc hx (j := 0) hrI
  rw [MultiunitValuations.competingValues, competing_of_two (j := 1)
    (fun j => twiceCrossing.marginals_antitone hb j) (by decide) (by decide)]
  simp only [MultiunitValuations.marginals, twiceCrossing, twiceCrossingValue, one_ne_zero,
    ↓reduceIte, Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne]
  rcases hr with rfl | rfl <;> norm_num

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Winning signals and prices in the generalized VCG mechanism

Krishna, *Auction Theory*, §18.1.1, pp. 253-254. The signals of the others are fixed.

* `V.winningSignals x i k`: the signals of buyer `i` at which `v_k^i` is at least the competing bid
  that unit `k` must defeat, and `V.threshold x i k` their infimum, the book's `y_k^i(x^{-i})`.
* `V.price x i k`: the competing bid at the threshold, the book's `p_k^i`.
* `RaisesAbove`: the global form of the crossing condition that the mechanism needs. The multiunit
  single crossing condition implies it, `SingleCrossing.raisesAbove`.
* `threshold_isLeast`: the infimum is attained if buyer `i` can win unit `k` at all.
* `RaisesAbove.price_le` and `RaisesAbove.le_price`: buyer `i` values a unit at least at its price
  if it is efficient to give it to him, and at most at its price if it is not.
* `claim_18_thresholds_monotone`, `claim_18_next_threshold`, `claim_18_threshold_value`,
  `claim_18_surplus`: the statements of pp. 253-254 on thresholds and prices.

If buyer `i` cannot win unit `k` at any signal, there is no threshold; the definitions then give
irrelevant numbers, which never enter a payment.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- The signals of buyer `i` with which his value for unit `k` is at least the competing bid that it
must defeat, `v_k^i(z, x^{-i}) ≥ c_{K-k+1}^{-i}(z, x^{-i})` (Krishna, p. 253). -/
def winningSignals (x : ι → ℝ) (i : ι) (k : Fin K) : Set ℝ :=
  {z ∈ Set.Icc 0 (V.ω i) | V.competingValues (Function.update x i z) i (Fin.rev k) ≤
    V.v i k (Function.update x i z)}

/-- `y_k^i(x^{-i})` (Krishna, p. 253): the smallest signal for `i` with which he wins `k` units. -/
noncomputable def threshold (x : ι → ℝ) (i : ι) (k : Fin K) : ℝ := sInf (V.winningSignals x i k)

/-- `p_k^i = c_{K-k+1}^{-i}(y_k^i(x^{-i}), x^{-i})` (Krishna, p. 253): the price of the `k`-th unit
for buyer `i`. -/
noncomputable def price (x : ι → ℝ) (i : ι) (k : Fin K) : ℝ :=
  V.competingValues (Function.update x i (V.threshold x i k)) i (Fin.rev k)

/-- **The global crossing condition**: if the value of buyer `i` for unit `k` is at least the
competing bid that it must defeat, then it is higher than that bid at every higher signal of `i`. -/
def RaisesAbove : Prop :=
  ∀ x ∈ V.box, ∀ i k, V.competingValues x i (Fin.rev k) ≤ V.v i k x → ∀ t, x i < t → t ≤ V.ω i →
    V.competingValues (Function.update x i t) i (Fin.rev k) < V.v i k (Function.update x i t)

variable {V}

/-- The multiunit single crossing condition implies the global crossing condition. -/
theorem SingleCrossing.raisesAbove [Nontrivial ι] (hV : V.SingleCrossing) : V.RaisesAbove :=
  fun _ hx _ _ h _ ht ht' => competing_raise hV hx le_rfl h ht ht'

/-- The winning signals do not depend on the own report. -/
theorem winningSignals_update (x : ι → ℝ) (i : ι) (z : ℝ) (k : Fin K) :
    V.winningSignals (Function.update x i z) i k = V.winningSignals x i k := by
  simp only [winningSignals, Function.update_idem]

/-- The threshold does not depend on the own report. -/
theorem threshold_update (x : ι → ℝ) (i : ι) (z : ℝ) (k : Fin K) :
    V.threshold (Function.update x i z) i k = V.threshold x i k := by
  rw [threshold, winningSignals_update, threshold]

/-- **p. 255** (Krishna): the prices that a buyer pays are independent of his own report. -/
theorem price_update (x : ι → ℝ) (i : ι) (z : ℝ) (k : Fin K) :
    V.price (Function.update x i z) i k = V.price x i k := by
  rw [price, threshold_update, Function.update_idem, price]

/-- The own signal is a winning signal for unit `k` iff `v_k^i(x) ≥ c_{K-k+1}^{-i}(x)`. -/
theorem mem_winningSignals_self {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) (k : Fin K) :
    x i ∈ V.winningSignals x i k ↔ V.competingValues x i (Fin.rev k) ≤ V.v i k x := by
  simp only [winningSignals, Set.mem_sep_iff, Function.update_eq_self]
  exact and_iff_right ⟨hx.1 i, hx.2 i⟩

/-- If buyer `i` can win unit `k`, there is a smallest signal with which he does: the infimum in the
definition of the threshold is a minimum. -/
theorem threshold_isLeast [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : (V.winningSignals x i k).Nonempty) :
    IsLeast (V.winningSignals x i k) (V.threshold x i k) := by
  have hc : IsClosed (V.winningSignals x i k) :=
    isClosed_Icc.isClosed_le (V.competingValues_continuousOn hx i _)
      (V.continuousOn_update hx i i k)
  exact ⟨hc.csInf_mem h ⟨0, fun z hz => hz.1.1⟩, fun z hz => csInf_le ⟨0, fun z hz => hz.1.1⟩ hz⟩

/-- At a positive threshold the value for unit `k` is at most the competing bid: below the threshold
the unit is not won. -/
theorem le_competing_threshold [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : (V.winningSignals x i k).Nonempty) (h0 : 0 < V.threshold x i k) :
    V.v i k (Function.update x i (V.threshold x i k)) ≤ V.price x i k := by
  have hy := threshold_isLeast hx h
  set y := V.threshold x i k with hydef
  have hle : nhdsWithin y (Set.Iio y) ≤ nhdsWithin y (Set.Icc 0 (V.ω i)) := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [Ico_mem_nhdsLT h0] with r hr
    exact ⟨hr.1, hr.2.le.trans hy.1.1.2⟩
  refine le_of_tendsto_of_tendsto ((V.continuousOn_update hx i i k y hy.1.1).mono_left hle)
    ((V.competingValues_continuousOn hx i _ y hy.1.1).mono_left hle) ?_
  filter_upwards [Ico_mem_nhdsLT h0] with r hr
  by_contra hr'
  exact absurd (hy.2 ⟨⟨hr.1, hr.2.le.trans hy.1.1.2⟩, (not_le.1 hr').le⟩) (not_le.2 hr.2)

/-- **p. 254** (Krishna): at a positive threshold the value for the unit equals the competing bid,
`v_k^i = c_{K-k+1}^{-i}`, and so does the price. -/
theorem claim_18_threshold_value [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : (V.winningSignals x i k).Nonempty) (h0 : 0 < V.threshold x i k) :
    V.price x i k = V.v i k (Function.update x i (V.threshold x i k)) :=
  le_antisymm (threshold_isLeast hx h).1.2 (le_competing_threshold hx h h0)

/-- A marginal value does not decrease if the own signal alone increases. -/
theorem v_update_mono {x : ι → ℝ} (hx : x ∈ V.box) (i j : ι) (k : Fin K) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ V.ω i) :
    V.v j k (Function.update x i s) ≤ V.v j k (Function.update x i t) :=
  V.v_mono j k (Valuations.update_mem_Icc hx ⟨hs, hst.trans ht⟩)
    (Valuations.update_mem_Icc hx ⟨hs.trans hst, ht⟩) (update_le_update_iff.2
      ⟨hst, fun _ _ => le_rfl⟩)

/-- A marginal value increases if the own signal alone increases. -/
theorem v_update_strict {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) (k : Fin K) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ V.ω i) :
    V.v i k (Function.update x i s) < V.v i k (Function.update x i t) :=
  V.v_strict i k (Valuations.update_mem_Icc hx ⟨hs, hst.le.trans ht⟩)
    (Valuations.update_mem_Icc hx ⟨hs.trans hst.le, ht⟩) (update_le_update_iff.2
      ⟨hst.le, fun _ _ => le_rfl⟩) (by simpa using hst)

/-- **p. 255** (Krishna): if unit `k` goes to buyer `i` in an efficient allocation, its price is at
most its value to him. -/
theorem price_le [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι} {k : Fin K}
    (h : V.competingValues x i (Fin.rev k) ≤ V.v i k x) : V.price x i k ≤ V.v i k x := by
  have hself := (mem_winningSignals_self hx i k).2 h
  have hy := threshold_isLeast hx ⟨_, hself⟩
  refine hy.1.2.trans ?_
  have := v_update_mono hx i i k hy.1.1.1 (hy.2 hself) (hx.2 i)
  rwa [Function.update_eq_self] at this

/-- **p. 255** (Krishna): if the value of unit `k` to buyer `i` is not above the competing bid, its
price is at least its value to him, provided that he can win the unit at some report. -/
theorem RaisesAbove.le_price [Nontrivial ι] (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box)
    {i : ι} {k : Fin K} (h : V.v i k x ≤ V.competingValues x i (Fin.rev k))
    (hne : (V.winningSignals x i k).Nonempty) : V.v i k x ≤ V.price x i k := by
  have hy := threshold_isLeast hx hne
  have hxy : x i ≤ V.threshold x i k := by
    by_contra hlt
    rw [not_le] at hlt
    have := hV _ (Valuations.update_mem_Icc hx hy.1.1) i k hy.1.2 (x i) (by simpa using hlt)
      (hx.2 i)
    rw [Function.update_idem, Function.update_eq_self] at this
    exact absurd h (not_le.2 this)
  rcases (hx.1 i).lt_or_eq with h0 | h0
  · refine le_trans ?_ (le_competing_threshold hx hne (h0.trans_le hxy))
    have := v_update_mono hx i i k (hx.1 i) hxy hy.1.1.2
    rwa [Function.update_eq_self] at this
  · rcases hxy.lt_or_eq with hlt | heq
    · refine le_trans ?_ (le_competing_threshold hx hne ((hx.1 i).trans_lt hlt))
      have := v_update_mono hx i i k (hx.1 i) hlt.le hy.1.1.2
      rwa [Function.update_eq_self] at this
    · rw [price, ← heq, Function.update_eq_self]
      exact h

/-- **p. 253** (Krishna): "if `l < k`, then `y_l^i(x^{-i}) ≤ y_k^i(x^{-i})`". Buyer `i` has to be
able to win unit `k`; otherwise `y_k^i` does not exist. -/
theorem claim_18_thresholds_monotone [Nontrivial ι] {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {l k : Fin K} (hlk : l ≤ k) (h : (V.winningSignals x i k).Nonempty) :
    (V.winningSignals x i l).Nonempty ∧ V.threshold x i l ≤ V.threshold x i k := by
  have hsub : V.winningSignals x i k ⊆ V.winningSignals x i l := fun z hz =>
    ⟨hz.1, (competing_antitone _ i (Fin.rev_le_rev.2 hlk)).trans (hz.2.trans
      (V.decreasing i _ (Valuations.update_mem_Icc hx hz.1) hlk))⟩
  exact ⟨h.mono hsub, (threshold_isLeast hx (h.mono hsub)).2
    (hsub (threshold_isLeast hx h).1)⟩

/-- Buyer `i` wins a unit in an efficient allocation only with a signal at or above its threshold.
With a signal above the threshold he wins it in every efficient allocation, and his surplus on the
unit is positive (Krishna, pp. 253-254). -/
theorem claim_18_surplus [Nontrivial ι] (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k : Fin K} (h : (V.winningSignals x i k).Nonempty) :
    (V.competingValues x i (Fin.rev k) ≤ V.v i k x ↔ V.threshold x i k ≤ x i) ∧
      (V.threshold x i k < x i →
        V.competingValues x i (Fin.rev k) < V.v i k x ∧ V.price x i k < V.v i k x) := by
  have hy := threshold_isLeast hx h
  have key : V.threshold x i k < x i → V.competingValues x i (Fin.rev k) < V.v i k x ∧
      V.price x i k < V.v i k x := by
    intro hlt
    constructor
    · have := hV _ (Valuations.update_mem_Icc hx hy.1.1) i k hy.1.2 (x i) (by simpa using hlt)
        (hx.2 i)
      rwa [Function.update_idem, Function.update_eq_self] at this
    · refine hy.1.2.trans_lt ?_
      have := v_update_strict hx i k hy.1.1.1 hlt (hx.2 i)
      rwa [Function.update_eq_self] at this
  refine ⟨⟨fun hle => hy.2 ((mem_winningSignals_self hx i k).2 hle), fun hle => ?_⟩, key⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact (key hlt).1.le
  · rw [← mem_winningSignals_self hx, ← heq]
    exact hy.1

/-- **p. 253** (Krishna): "if buyer `i` wins `k^i` units when he reports his true signal `x^i`, then
`x^i ≤ y_{k^i+1}^i(x^{-i})`", for every way to break ties. -/
theorem claim_18_next_threshold [Nontrivial ι] (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box)
    {i : ι} {S : Finset (ι × Fin K)} (hS : IsWinning (V.marginals x) S) {k : Fin K}
    (hk : (k : ℕ) = units S i) (h : (V.winningSignals x i k).Nonempty) :
    x i ≤ V.threshold x i k := by
  by_contra hlt
  exact absurd (hS.le_competing (V.marginals_antitone hx) hk.ge)
    (not_le.2 ((claim_18_surplus hV hx h).2 (not_le.1 hlt)).1)

end MultiunitValuations

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 18.1: the generalized VCG mechanism for several units

Krishna, *Auction Theory*, §18.1.1, pp. 252-255.

* `vcgPayoff V r i y`: the payoff of buyer `i` at the reports `r` if the marginal values are `y`. A
  winning set, that is, `K` highest marginal values at the reports, is drawn (uniformly, if there
  are ties), and buyer `i` pays the price `p_k^i` for the `k`-th unit that he wins.
* `proposition_18_1`: truth-telling is an ex post equilibrium: no buyer gains from any other report
  at any signals, and every possible outcome is efficient. `proposition_18_1_nonneg`: nobody has a
  negative payoff. `proposition_18_1_game`: the statement for the game of incomplete information,
  for every joint distribution of the signals; the payoffs are measurable.
* `proposition_18_1_raisesAbove`: the same from the global crossing condition alone.
* `claim_18_private_values`: with private values the mechanism is the Vickrey multiunit auction and
  truth-telling is optimal whatever the others report.
* `claim_18_vickrey_prices`: with Vickrey's own prices, the defeated competing bids at the reports,
  a buyer gains by reporting a lower signal.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}

namespace MultiunitValuations

variable (V : MultiunitValuations ι K)

/-- **The generalized VCG mechanism for `K` units** (Krishna, pp. 252-253). The reports are `r`. The
units go to the `K` highest marginal values at the reports, and buyer `i` pays `∑_{k ≤ k^i} p_k^i`
for `k^i` units. The payoff is that of buyer `i` if his marginal values are `y`. -/
noncomputable def vcgPayoff (r : ι → ℝ) (i : ι) (y : Fin K → ℝ) : ℝ :=
  tieAverage (V.marginals r) fun S =>
    totalValue y (units S i) - totalValue (V.price r i) (units S i)

variable {V} [Nontrivial ι]

/-- Truth-telling is optimal at every profile of signals under the global crossing condition. -/
theorem RaisesAbove.no_regret (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc 0 (V.ω i)) :
    V.vcgPayoff (Function.update x i z) i (V.marginals x i) ≤
      V.vcgPayoff x i (V.marginals x i) := by
  have hr := Valuations.update_mem_Icc hx hz
  set y : Fin K → ℝ := fun k => V.marginals x i k - V.price x i k with hy
  have hp : V.price (Function.update x i z) i = V.price x i := funext fun k => price_update x i z k
  simp only [vcgPayoff, hp, totalValue_sub_totalValue]
  refine tieAverage_le fun S hS => le_tieAverage fun T hT => ?_
  -- units that cannot be won at any report never count
  set m := units S i with hm
  have h1 : totalValue y m = totalValue (fun k => if (k : ℕ) < m then y k else min (y k) 0) m := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < m <;> simp [hk]
  rw [h1]
  refine (totalValue_le_of_sign (n := units T i) (fun k hk => ?_) (fun k hk => ?_) m).trans
    (totalValue_mono_left (fun k => ?_) _)
  · have h2 : 0 ≤ y k :=
      sub_nonneg.2 (price_le hx (hT.competing_le (V.marginals_antitone hx) hk))
    split_ifs
    exacts [h2, (min_eq_right h2).ge]
  · split_ifs with h
    · refine sub_nonpos.2 (hV.le_price hx (hT.le_competing (V.marginals_antitone hx) hk)
        ⟨z, hz, hS.competing_le (V.marginals_antitone hr) h⟩)
    · exact min_le_right _ _
  · split_ifs
    exacts [le_rfl, min_le_left _ _]

/-- No buyer has a negative payoff from the truth. -/
theorem vcgPayoff_truthful_nonneg {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) :
    0 ≤ V.vcgPayoff x i (V.marginals x i) := by
  refine le_tieAverage fun S hS => ?_
  rw [totalValue_sub_totalValue]
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs with hk
  · exact sub_nonneg.2 (price_le hx (hS.competing_le (V.marginals_antitone hx) hk))
  · exact le_rfl

/-- **Proposition 18.1** (Krishna, p. 255) under the global crossing condition. -/
theorem proposition_18_1_raisesAbove (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) :
    (∀ i, ∀ z ∈ Set.Icc 0 (V.ω i), V.vcgPayoff (Function.update x i z) i (V.marginals x i) ≤
      V.vcgPayoff x i (V.marginals x i)) ∧
    ∀ S, IsWinning (V.marginals x) S → IsEfficientAlloc (V.marginals x) (units S) :=
  ⟨fun i _ hz => hV.no_regret hx i hz, fun _ hS =>
    hS.isEfficientAlloc (V.marginals_antitone hx) fun i k => V.v_nonneg i k hx⟩

/-- **Proposition 18.1** (Krishna, p. 255). Signals are one-dimensional and the valuations satisfy
the multiunit single crossing condition. Then truth-telling is an efficient ex post equilibrium of
the generalized VCG mechanism: at every profile `x` of signals no buyer `i` gains from any report
`z` when the others tell the truth, and every winning set at the true signals gives an efficient
allocation. -/
theorem proposition_18_1 (hV : V.SingleCrossing) {x : ι → ℝ} (hx : x ∈ V.box) :
    (∀ i, ∀ z ∈ Set.Icc 0 (V.ω i), V.vcgPayoff (Function.update x i z) i (V.marginals x i) ≤
      V.vcgPayoff x i (V.marginals x i)) ∧
    ∀ S, IsWinning (V.marginals x) S → IsEfficientAlloc (V.marginals x) (units S) :=
  proposition_18_1_raisesAbove hV.raisesAbove hx

/-- **p. 255** (Krishna): a buyer who tells the truth makes a nonnegative profit, on each unit that
he wins and altogether. -/
theorem proposition_18_1_nonneg {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) :
    (∀ S, IsWinning (V.marginals x) S → ∀ k : Fin K, (k : ℕ) < units S i →
      V.price x i k ≤ V.v i k x) ∧ 0 ≤ V.vcgPayoff x i (V.marginals x i) :=
  ⟨fun _ hS _ hk => price_le hx (hS.competing_le (V.marginals_antitone hx) hk),
    vcgPayoff_truthful_nonneg hx i⟩

/-- **p. 255** (Krishna): with a report above the true signal buyer `i` wins at least as many units
as with the truth, and with a lower report at most as many. If there are ties this holds up to the
way in which they are broken: every unit that he may win at the lower report defeats its competing
bid at the higher one. -/
theorem claim_18_units_monotone (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) {z : ℝ}
    (hxz : x i < z) (hz : z ≤ V.ω i) {S T : Finset (ι × Fin K)}
    (hS : IsWinning (V.marginals x) S)
    (hT : IsWinning (V.marginals (Function.update x i z)) T) : units S i ≤ units T i := by
  have hr := Valuations.update_mem_Icc hx ⟨(hx.1 i).trans hxz.le, hz⟩
  by_contra hlt
  rw [not_le] at hlt
  have hk : units T i < K := hlt.trans_le (units_le S i)
  have h1 := hT.le_competing (V.marginals_antitone hr) (k := ⟨units T i, hk⟩) le_rfl
  have h2 := hS.competing_le (V.marginals_antitone hx) (k := ⟨units T i, hk⟩) hlt
  exact absurd (hV x hx i _ h2 z hxz hz) (not_lt.2 h1)

/-! ### The game of incomplete information -/

omit [DecidableEq ι] [Nontrivial ι] in
/-- The marginal values depend measurably on the signals. -/
theorem measurable_marginals (V : MultiunitValuations ι K) :
    Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => V.marginals fun j => (x j : ℝ) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => Continuous.measurable ?_
  have h : Continuous fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => (fun j => (x j : ℝ) : ι → ℝ) :=
    continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  exact continuousOn_univ.1 ((V.v_cont i k).comp h.continuousOn
    fun x _ => ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩)

/-- The threshold is a possible signal. -/
theorem threshold_mem {x : ι → ℝ} (hx : x ∈ V.box) (i : ι) (k : Fin K) :
    V.threshold x i k ∈ Set.Icc 0 (V.ω i) := by
  rcases (V.winningSignals x i k).eq_empty_or_nonempty with h | h
  · rw [threshold, h, Real.sInf_empty]
    exact ⟨le_rfl, (V.ω_pos i).le⟩
  · exact (threshold_isLeast hx h).1.1

omit [Nontrivial ι] in
/-- The set of winning signals is an interval up to the highest signal. -/
theorem RaisesAbove.winning_upward (hV : V.RaisesAbove) {x : ι → ℝ} (hx : x ∈ V.box) {i : ι}
    {k : Fin K} {s t : ℝ} (hs : s ∈ V.winningSignals x i k) (hst : s ≤ t) (ht : t ≤ V.ω i) :
    t ∈ V.winningSignals x i k := by
  rcases hst.lt_or_eq with h | rfl
  · refine ⟨⟨hs.1.1.trans hst, ht⟩, ?_⟩
    have := hV _ (Valuations.update_mem_Icc hx hs.1) i k hs.2 t (by simpa using h) ht
    rw [Function.update_idem] at this
    exact this.le
  · exact hs

/-- The prices of the generalized VCG mechanism are measurable functions of the signals. -/
theorem RaisesAbove.measurable_price (hV : V.RaisesAbove) (i : ι) (k : Fin K) :
    Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => V.price (fun j => (x j : ℝ)) i k := by
  have hbox : ∀ x : ∀ j, Set.Icc (0 : ℝ) (V.ω j), (fun j => (x j : ℝ)) ∈ V.box :=
    fun x => ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  -- competing bids at a measurable own report
  have hcomp : ∀ g : (∀ j, Set.Icc (0 : ℝ) (V.ω j)) → Set.Icc (0 : ℝ) (V.ω i), Measurable g →
      Measurable fun x => V.marginals (Function.update (fun j => (x j : ℝ)) i (g x)) := by
    intro g hg
    have h1 : Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) => Function.update x i (g x) :=
      measurable_update'.comp (measurable_id.prodMk hg)
    have h2 := V.measurable_marginals.comp h1
    refine (congrArg Measurable (funext fun x => ?_)).mp h2
    exact congrArg V.marginals (InterdependentMechanisms.coe_update x i (g x))
  have hc : ∀ g : (∀ j, Set.Icc (0 : ℝ) (V.ω j)) → Set.Icc (0 : ℝ) (V.ω i), Measurable g →
      Measurable fun x =>
        V.competingValues (Function.update (fun j => (x j : ℝ)) i (g x)) i (Fin.rev k) :=
    fun g hg => (measurable_competing i (Fin.rev k)).comp (hcomp g hg)
  -- whether a fixed signal is winning
  have hwin : ∀ z : Set.Icc (0 : ℝ) (V.ω i), MeasurableSet {x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) |
      (z : ℝ) ∈ V.winningSignals (fun j => (x j : ℝ)) i k} := by
    intro z
    have h1 := measurableSet_le (hc (fun _ => z) measurable_const)
      ((measurable_bid i k).comp (hcomp (fun _ => z) measurable_const))
    convert h1 using 1
    ext x
    exact and_iff_right z.2
  have hthr : Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) =>
      V.threshold (fun j => (x j : ℝ)) i k := by
    refine measurable_of_Iic fun c => ?_
    by_cases hc0 : 0 ≤ c
    · have hω : V.ω i ∈ Set.Icc 0 (V.ω i) := ⟨(V.ω_pos i).le, le_rfl⟩
      have hcω : min c (V.ω i) ∈ Set.Icc 0 (V.ω i) :=
        ⟨le_min hc0 (V.ω_pos i).le, min_le_right _ _⟩
      convert (hwin ⟨_, hω⟩).compl.union (hwin ⟨_, hcω⟩) using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases hx : V.ω i ∈ V.winningSignals (fun j => (x j : ℝ)) i k
        · have hy := threshold_isLeast (hbox x) ⟨_, hx⟩
          exact Or.inr (hV.winning_upward (hbox x) hy.1 (le_min h hy.1.1.2) (min_le_right _ _))
        · exact Or.inl hx
      · rintro (h | h)
        · have he : V.winningSignals (fun j => (x j : ℝ)) i k = ∅ := by
            refine Set.eq_empty_iff_forall_notMem.2 fun z hz => h ?_
            exact hV.winning_upward (hbox x) hz hz.1.2 le_rfl
          rw [threshold, he, Real.sInf_empty]
          exact hc0
        · exact ((threshold_isLeast (hbox x) ⟨_, h⟩).2 h).trans (min_le_left _ _)
    · convert MeasurableSet.empty using 1
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hc0 ?_
      exact (threshold_mem (hbox x) i k).1.trans hx
  exact hc (fun x => ⟨_, threshold_mem (hbox x) i k⟩) (hthr.subtype_mk)

/-- The generalized VCG mechanism as a game of incomplete information. The signals have any joint
distribution, and actions are reports of signals. -/
noncomputable def vcgGame (V : MultiunitValuations ι K)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    IncompleteGame (fun j => Set.Icc (0 : ℝ) (V.ω j)) fun j => Set.Icc (0 : ℝ) (V.ω j) where
  signals := S
  payoff i r x := V.vcgPayoff (fun j => (r j : ℝ)) i (V.marginals (fun j => (x j : ℝ)) i)

/-- **Proposition 18.1** (Krishna, p. 255) in the sense of Appendix F. Whatever the joint
distribution of the signals, truth-telling is an ex post equilibrium of the game: a Bayesian-Nash
equilibrium without regret at any profile of signals. All expectations exist. -/
theorem proposition_18_1_game (hV : V.SingleCrossing)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    (V.vcgGame S).IsExPost fun _ x => x := by
  have hbox : ∀ x : ∀ j, Set.Icc (0 : ℝ) (V.ω j), (fun j => (x j : ℝ)) ∈ V.box :=
    fun x => ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  have hω : V.ω ∈ V.box := ⟨fun j => (V.ω_pos j).le, le_rfl⟩
  refine noRegret_isExPost (C := fun i _ => totalValue (V.marginals V.ω i) K) ?_ ?_ ?_ ?_
  · intro i x z
    change V.vcgPayoff (fun j => ((Function.update x i z j : Set.Icc (0 : ℝ) (V.ω j)) : ℝ)) i _ ≤ _
    rw [InterdependentMechanisms.coe_update]
    exact (proposition_18_1 hV (hbox x)).1 i z z.2
  · intro i
    refine measurable_tieAverage V.measurable_marginals fun T => ?_
    exact ((measurable_totalValue _).comp (measurable_pi_iff.1 V.measurable_marginals i)).sub
      ((measurable_totalValue _).comp
        (measurable_pi_iff.2 fun k => hV.raisesAbove.measurable_price i k))
  · exact fun i x => vcgPayoff_truthful_nonneg (hbox x) i
  · intro i x
    refine tieAverage_le fun T _ => ?_
    have h1 : 0 ≤ totalValue (V.price (fun j => (x j : ℝ)) i) (units T i) :=
      totalValue_nonneg (fun k => competing_nonneg (fun j l =>
        V.v_nonneg j l (Valuations.update_mem_Icc (hbox x) (threshold_mem (hbox x) i k))) i _) _
    have h2 := totalValue_mono_left (x := V.marginals (fun j => (x j : ℝ)) i)
      (y := V.marginals V.ω i) (fun k => V.v_mono i k (hbox x) hω (hbox x).2) (units T i)
    have h3 : totalValue (V.marginals V.ω i) (units T i) ≤ totalValue (V.marginals V.ω i) K := by
      refine Finset.sum_le_sum fun k _ => ?_
      have := V.v_nonneg i k hω
      simp only [k.2, ↓reduceIte]
      split_ifs
      exacts [le_rfl, this]
    exact (sub_le_self _ h1).trans (h2.trans h3)

/-! ### Private values -/

/-- **p. 255** (Krishna): "in the case of private values, the generalized VCG mechanism reduces to
the Vickrey multiunit auction", in which the bids are the marginal values at the reports, and it is
optimal to tell the truth whatever the others report. Here `x i` is the true signal of buyer `i`,
and `r` are the reports. The signals `x` of the others are irrelevant to him. -/
theorem claim_18_private_values
    (hp : ∀ i k, ∀ x ∈ V.box, ∀ y ∈ V.box, x i = y i → V.v i k x = V.v i k y)
    {r x : ι → ℝ} (hr : r ∈ V.box) (hx : x ∈ V.box) (i : ι) :
    (∀ y, V.vcgPayoff r i y = (vickrey ι K).payoff (V.marginals r) i (totalValue y)) ∧
      V.vcgPayoff r i (V.marginals x i) ≤
        V.vcgPayoff (Function.update r i (x i)) i (V.marginals x i) := by
  have key : ∀ s ∈ V.box, ∀ y, V.vcgPayoff s i y =
      (vickrey ι K).payoff (V.marginals s) i (totalValue y) := by
    intro s hs y
    have hpr : V.price s i = fun k => competing (V.marginals s) i (Fin.rev k) := by
      funext k
      refine congrFun (competing_congr fun j hj => funext fun l => ?_) _
      exact hp j l _ (Valuations.update_mem_Icc hs (threshold_mem hs i k)) _ hs
        (Function.update_of_ne hj _ _)
    rw [vcgPayoff, hpr]
    rfl
  refine ⟨key r hr, ?_⟩
  have hu := Valuations.update_mem_Icc hr (j := i) (t := x i) ⟨hx.1 i, hx.2 i⟩
  rw [key r hr, key _ hu, vickrey_payoff_eq]
  have hxi : V.marginals x i = V.marginals (Function.update r i (x i)) i :=
    funext fun k => hp i k _ hx _ hu (Function.update_self i (x i) r).symm
  have hcomp : ∀ k, competing (V.marginals r) i k =
      competing (V.marginals (Function.update r i (x i))) i k := fun k =>
    congrFun (competing_congr fun j hj => funext fun l => hp j l _ hr _ hu
      (Function.update_of_ne hj _ _).symm) k
  rw [hxi]
  simp only [hcomp]
  exact tieAverage_le fun T _ => vickrey_le_truthful (V.marginals_antitone hu) i _

end MultiunitValuations

/-- **p. 255** (Krishna): if buyers paid the competing bids at the reports that they defeat, as in
the Vickrey auction, they would report lower signals. Two units are sold to two buyers with
`v^i(x) = (3 x_i + x_j, 2 x_i + x_j)`, which satisfy the single crossing condition. At the signals
`(1, 1/4)` buyer 1 wins both units with the truth and also with the report `3/4`, which lowers the
defeated bids and raises the payoff from `9/4` to `11/4`. -/
theorem claim_18_vickrey_prices :
    ∃ V : MultiunitValuations (Fin 2) 2, V.SingleCrossing ∧ ∃ x ∈ V.box, ∃ z ∈ Set.Icc 0 (V.ω 0),
      z < x 0 ∧
        (vickrey (Fin 2) 2).payoff (V.marginals x) 0 (totalValue (V.marginals x 0)) = 9 / 4 ∧
        (vickrey (Fin 2) 2).payoff (V.marginals (Function.update x 0 z)) 0
          (totalValue (V.marginals x 0)) = 11 / 4 := by
  have ha : Antitone (![3, 2] : Fin 2 → ℝ) := by
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    fin_cases k
    simp
    norm_num
  have hab : ∀ k, (1 : ℝ) < (![3, 2] : Fin 2 → ℝ) k := fun k => by
    fin_cases k <;> simp
  set V := linearUnits (Fin 2) ![3, 2] 1 ha zero_le_one hab with hV
  have hval : ∀ t : ℝ, V.marginals ![t, 1 / 4] =
      ![![3 * t + 1 / 4, 2 * t + 1 / 4], ![t + 3 / 4, t + 1 / 2]] := by
    intro t
    funext i k
    change ∑ j, (if j = i then (![3, 2] : Fin 2 → ℝ) k else 1) * (![t, 1 / 4] : Fin 2 → ℝ) j = _
    fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> ring
  have hx : (![1, 1 / 4] : Fin 2 → ℝ) ∈ V.box := by
    constructor <;> intro j <;> fin_cases j <;> norm_num [hV, linearUnits]
  have hz : (3 / 4 : ℝ) ∈ Set.Icc 0 (V.ω 0) := by
    change (3 / 4 : ℝ) ∈ Set.Icc 0 1
    norm_num
  have hu : Function.update (![1, 1 / 4] : Fin 2 → ℝ) 0 (3 / 4) = ![3 / 4, 1 / 4] := by
    funext j; fin_cases j <;> simp
  have hpay : ∀ t : ℝ, 1 / 2 < t → t ≤ 1 →
      (vickrey (Fin 2) 2).payoff (V.marginals ![t, 1 / 4]) 0
        (totalValue (V.marginals ![1, 1 / 4] 0)) = 11 / 2 - (2 * t + 5 / 4) := by
    intro t ht ht1
    have hb : (![t, 1 / 4] : Fin 2 → ℝ) ∈ V.box := by
      constructor <;> intro j <;> fin_cases j <;> simp [hV, linearUnits] <;> linarith
    have hanti := V.marginals_antitone hb
    have hcomp : ∀ k, competing (V.marginals ![t, 1 / 4]) 0 k = V.marginals ![t, 1 / 4] 1 k :=
      competing_of_two hanti (by decide) (by decide)
    have hun : ∀ S, IsWinning (V.marginals ![t, 1 / 4]) S → units S 0 = 2 := by
      rw [claim_12_units_iff _ hanti 0 le_rfl]
      refine ⟨fun k hk => ?_, fun k hk => absurd k.2 (by omega)⟩
      obtain rfl : k = 1 := Fin.ext (by simpa using hk)
      rw [hcomp, hval]
      simp
      linarith
    have hpr : (fun k : Fin 2 => competing (V.marginals ![t, 1 / 4]) 0 (Fin.rev k)) =
        ![t + 1 / 2, t + 3 / 4] := by
      funext k
      rw [hcomp, hval]
      fin_cases k <;> rfl
    rw [MultiunitFormat.payoff_eq_of_units _ hun]
    change _ - totalValue (fun k => competing _ 0 (Fin.rev k)) 2 = _
    rw [hpr, hval]
    simp [totalValue, Fin.sum_univ_two]
    ring
  refine ⟨V, (linearUnits_singleCrossing (Fin 2) ha zero_le_one hab).1, _, hx, 3 / 4, hz,
    ?_, ?_, ?_⟩
  · simp; norm_num
  · rw [hpay 1 (by norm_num) le_rfl]; norm_num
  · rw [hu, hpay (3 / 4) (by norm_num) (by norm_num)]; norm_num

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two bidders: break-even bids for each unit

Krishna, *Auction Theory*, §18.1.2, pp. 256-258.

With two bidders the `K`-unit Vickrey auction consists of `K` second-price auctions: the `k`-th unit
of bidder `i` is the unit `l = K - k + 1` of the other bidder `j`.

* `claim_18_decomposition`: this decomposition for arbitrary bids without ties across bidders.
* `pairedUnit V i k`: the two-bidder, single-unit valuations `(v_k^i, v_l^j)`. They inherit the
  single crossing condition, and Chapter 9 supplies the break-even path `(φ_k^i, φ_l^j)` of (18.3).
* `unitBid V i k t`: the bid `β_k^i(t) = (φ_k^i)⁻¹(t)`; `equation_18_3` collects its properties.
* `unitBid_antitone`: `β_{k+1}^i ≤ β_k^i`, so the bids of one bidder form a bid vector.
* `unitBid_wins`, `unitBid_loses`: at the bids of all the units, winning is profitable and efficient
  exactly for the units that are won.

The marginal values at the signals `0` are assumed to be `0`, as in Chapters 6 and 9. Otherwise the
equations (18.3) need not have a solution at low prices.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {K : ℕ}

/-- In a two-bidder auction the competing bids of `i` are the bids of the other bidder. -/
theorem competing_two {b : Fin 2 → Fin K → ℝ} (hb : ∀ j, Antitone (b j)) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) : competing b i k = b j k :=
  competing_of_two hb hij.symm (fun l => by omega) k

/-- **p. 256** (Krishna): with two bidders the `K`-unit Vickrey auction can be decomposed into `K`
second-price auctions. In the auction for his `k`-th unit bidder `i`, with the bid `b_k^i` and the
value `y k`, competes with bidder `j`, whose bid is `b_{K-k+1}^j`. If no two bids that compete in
this way are equal, the units won and the payoff are those of the `K` separate auctions together. If
there are ties, the Vickrey auction draws the units jointly, and the separate auctions draw them one
by one. -/
theorem claim_18_decomposition {b : Fin 2 → Fin K → ℝ} (hb : ∀ j, Antitone (b j))
    (h0 : ∀ j k, 0 ≤ b j k) {i j : Fin 2} (hij : i ≠ j) (hne : ∀ k, b i k ≠ b j (Fin.rev k))
    (y : Fin K → ℝ) :
    (∀ S, IsWinning b S → ∀ k : Fin K, (k : ℕ) < units S i ↔ b j (Fin.rev k) < b i k) ∧
      (vickrey (Fin 2) K).payoff b i (totalValue y) =
        ∑ k, (PrivateValues.secondPrice (Fin 2) 0).payoff
          (fun m => if m = i then b i k else b m (Fin.rev k)) i (y k) := by
  have hwin : ∀ S, IsWinning b S → ∀ k : Fin K, (k : ℕ) < units S i ↔
      b j (Fin.rev k) < b i k := by
    intro S hS k
    rw [← competing_two hb hij]
    constructor
    · intro h
      refine lt_of_le_of_ne (hS.competing_le hb h) ?_
      rw [competing_two hb hij]
      exact (hne k).symm
    · intro h
      by_contra hk
      exact absurd (hS.le_competing hb (not_lt.1 hk)) (not_le.2 h)
  refine ⟨hwin, ?_⟩
  rw [vickrey_payoff_eq]
  refine tieAverage_eq fun S hS => Finset.sum_congr rfl fun k _ => ?_
  set c : Fin 2 → ℝ := fun m => if m = i then b i k else b m (Fin.rev k) with hc
  have hci : c i = b i k := by simp [hc]
  have hcj : c j = b j (Fin.rev k) := by simp [hc, hij.symm]
  have hhr : PrivateValues.highestRival c i = b j (Fin.rev k) := by
    obtain ⟨m, hm, h⟩ := PrivateValues.exists_highestRival_eq c i
    obtain rfl : m = j := by omega
    rw [h, hcj]
  have hc0 : ∀ m, 0 ≤ c m := fun m => by
    simp only [hc]
    split_ifs
    exacts [h0 _ _, h0 _ _]
  have h2 := PrivateValues.claim_2_a c hc0 i (y k)
  rw [hhr, hci] at h2
  change (if (k : ℕ) < units S i then y k - competing b i (Fin.rev k) else 0) = _
  rw [competing_two hb hij]
  by_cases hk : (k : ℕ) < units S i
  · simp only [hk, ↓reduceIte]
    exact (h2.1 ((hwin S hS k).1 hk)).symm
  · simp only [hk, ↓reduceIte]
    exact (h2.2.1 (lt_of_le_of_ne (not_lt.1 fun h => hk ((hwin S hS k).2 h)) (hne k))).symm

/-! ### The paired units -/

variable (V : MultiunitValuations (Fin 2) K)

/-- The valuations in the second-price auction for the `k`-th unit of bidder `i`: he has the value
`v_k^i`, and the other bidder `j` has the value `v_{K-k+1}^j`. -/
def pairedUnit (i : Fin 2) (k : Fin K) : Valuations (Fin 2) :=
  V.slice fun j => if j = i then k else Fin.rev k

/-- The `k`-th unit of one bidder is the unit `K - k + 1` of the other one. -/
theorem pairedUnit_other {i j : Fin 2} (hij : i ≠ j) (k : Fin K) :
    pairedUnit V j (Fin.rev k) = pairedUnit V i k := by
  unfold pairedUnit
  congr 1
  funext m
  have : m = i ∨ m = j := by omega
  rcases this with rfl | rfl
  · simp [hij]
  · simp [hij.symm]

variable {V}

/-- The own value in the paired unit. -/
theorem pairedUnit_v_self (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2) (k : Fin K) (x : Fin 2 → ℝ) :
    (pairedUnit V i k).v i x = V.v i k x := by
  simp [pairedUnit, MultiunitValuations.slice, hzero]

/-- The other bidder's value in the paired unit. -/
theorem pairedUnit_v_other (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2} (hij : i ≠ j) (k : Fin K)
    (x : Fin 2 → ℝ) : (pairedUnit V i k).v j x = V.v j (Fin.rev k) x := by
  simp [pairedUnit, MultiunitValuations.slice, hzero, hij.symm]

/-- If `v_k^i = v_{K-k+1}^j`, these values are among the `K` highest: at most `k - 1` values of `i`
and at most `K - k` values of `j` are higher. -/
theorem amongHighest_of_paired {x : Fin 2 → ℝ} (hx : x ∈ V.box) {i j : Fin 2} (hij : i ≠ j)
    {k : Fin K} (h : V.v i k x = V.v j (Fin.rev k) x) :
    lowestWinningBid (V.marginals x) ≤ V.v i k x := by
  refine MultiunitValuations.amongHighest_of_competing hx le_rfl ?_
  rw [MultiunitValuations.competingValues, competing_two (V.marginals_antitone hx) hij]
  exact h.ge

/-- The multiunit single crossing condition gives the single crossing condition of Chapter 9 for
every pair of units. -/
theorem pairedUnit_singleCrossing (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (i : Fin 2) (k : Fin K) : (pairedUnit V i k).SingleCrossing := by
  intro m n hmn x hx hm hn
  have heq := le_antisymm (hn m) (hm n)
  have hor : m = i ∨ n = i := by omega
  rcases hor with rfl | rfl
  · rw [pairedUnit_v_self hzero, pairedUnit_v_other hzero hmn] at heq
    have := hV n m hmn (Fin.rev k) k x hx heq.symm (heq ▸ amongHighest_of_paired hx hmn heq)
    simpa [pairedUnit, MultiunitValuations.slice, hmn.symm] using this
  · rw [pairedUnit_v_self hzero, pairedUnit_v_other hzero hmn.symm] at heq
    have := hV n m hmn k (Fin.rev k) x hx heq.symm (amongHighest_of_paired hx hmn.symm heq.symm)
    simpa [pairedUnit, MultiunitValuations.slice, hmn] using this

/-- Break-even paths exist for every pair of units. -/
theorem pairedUnit_paths (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    (k : Fin K) : HasBreakEvenPaths (pairedUnit V i k) :=
  averageCrossing_hasBreakEvenPaths ((averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2
    (pairedUnit_singleCrossing hV hzero i k))

variable (V) in
/-- **The bid `β_k^i(t)`** (Krishna, p. 257) of bidder `i` with the signal `t` for his `k`-th unit:
the price at which the break-even path of the paired unit reaches `t`. -/
noncomputable def unitBid (i : Fin 2) (k : Fin K) (t : ℝ) : ℝ :=
  exitTime (pairedUnit V i k) V.ω i t

/-- The bid of the other bidder in terms of the same paired unit. -/
theorem unitBid_other {i j : Fin 2} (hij : i ≠ j) (k : Fin K) (t : ℝ) :
    unitBid V j (Fin.rev k) t = exitTime (pairedUnit V i k) V.ω j t := by
  rw [unitBid, pairedUnit_other V hij]

theorem unitBid_nonneg (i : Fin 2) (k : Fin K) (t : ℝ) : 0 ≤ unitBid V i k t := exitTime_nonneg i t

/-- **(18.3)** (Krishna, p. 257). For bidder `i`, his unit `k` and the unit `l = K - k + 1` of
bidder `j` there are functions `φ_k^i` and `φ_l^j` of the price, the components of `φ`, that are
continuous, start at `0`, and satisfy `v_k^i(φ_k^i(p), φ_l^j(p)) = p = v_l^j(φ_k^i(p), φ_l^j(p))` at
all prices up to `min (β_k^i(ω_i), β_l^j(ω_j))`, where one of them reaches the highest signal (in
the book the upper bound is misprinted). They are increasing there, and the bids are their
inverses. -/
theorem equation_18_3 (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) :
    ∃ φ : ℝ → Fin 2 → ℝ, φ 0 = 0 ∧ ContinuousOn φ (Set.Ici 0) ∧ (∀ p, 0 ≤ p → φ p ∈ V.box) ∧
      (∀ p, 0 ≤ p → p ≤ min (unitBid V i k (V.ω i)) (unitBid V j (Fin.rev k) (V.ω j)) →
        V.v i k (φ p) = p ∧ V.v j (Fin.rev k) (φ p) = p) ∧
      (∀ p q, 0 ≤ p → p < q →
        q ≤ min (unitBid V i k (V.ω i)) (unitBid V j (Fin.rev k) (V.ω j)) → ∀ m, φ p m < φ q m) ∧
      (∀ t ∈ Set.Icc 0 (V.ω i), φ (unitBid V i k t) i = t) ∧
      ∀ t ∈ Set.Icc 0 (V.ω j), φ (unitBid V j (Fin.rev k) t) j = t := by
  have H := pairedUnit_paths hV hzero i k
  have hA := (averageCrossing_iff_singleCrossing (Fintype.card_fin 2)).2
    (pairedUnit_singleCrossing hV hzero i k)
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  refine ⟨breakEvenPath (pairedUnit V i k) V.ω, breakEvenPath_zero H hω, breakEvenPath_cont H hω,
    fun p hp => breakEvenPath_mem H hω hp, fun p hp hle => ?_, fun p q hp hpq hq m => ?_,
    fun t ht => breakEvenPath_exitTime H hω ht.1 ht.2, fun t ht => ?_⟩
  · rw [le_min_iff, unitBid_other hij] at hle
    constructor
    · rw [← pairedUnit_v_self hzero]
      exact v_eq_of_le_exitTime H hω le_rfl hp hle.1
    · rw [← pairedUnit_v_other hzero hij]
      exact v_eq_of_le_exitTime H hω le_rfl hp hle.2
  · rw [le_min_iff, unitBid_other hij] at hq
    refine breakEvenPath_strict hA hω hp hpq ?_
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · exact (lt_exitTime_iff H hω le_rfl hp).1 (hpq.trans_le hq.1)
    · exact (lt_exitTime_iff H hω le_rfl hp).1 (hpq.trans_le hq.2)
  · rw [unitBid_other hij]
    exact breakEvenPath_exitTime H hω ht.1 ht.2

/-- The bids increase in the signal. -/
theorem unitBid_strictMono (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    (k : Fin K) : StrictMonoOn (unitBid V i k) (Set.Icc 0 (V.ω i)) :=
  exitTime_strictMono (pairedUnit_paths hV hzero i k) (pairedUnit V i k).omega_mem i

/-- **p. 257** (Krishna): `β_{k+1}^i ≤ β_k^i`, so that `β^i(t)` is a bid vector. The book derives
this from `v_{k+1}^i ≤ v_k^i` and `v_{l-1}^j ≥ v_l^j`; the proof also uses the single crossing
condition. -/
theorem unitBid_antitone (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (V.ω i)) : Antitone fun k => unitBid V i k t := by
  intro k k' hkk
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
  have H := pairedUnit_paths hV hzero i k
  have H' := pairedUnit_paths hV hzero i k'
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  have hω' : V.ω ∈ (pairedUnit V i k').box := (pairedUnit V i k').omega_mem
  by_contra hlt
  simp only [not_le] at hlt
  set p := unitBid V i k t with hp
  have hp0 : 0 ≤ p := unitBid_nonneg i k t
  -- the two paths at the price `p`
  set z := breakEvenPath (pairedUnit V i k) V.ω p with hz
  set z' := breakEvenPath (pairedUnit V i k') V.ω p with hz'
  have hzb : z ∈ V.box := breakEvenPath_mem H hω hp0
  have hzb' : z' ∈ V.box := breakEvenPath_mem H' hω' hp0
  have hzi : z i = t := breakEvenPath_exitTime H hω ht.1 ht.2
  have hzi' : z' i < t := (lt_exitTime_iff H' hω' ht.2 hp0).1 hlt
  have hv : V.v i k z = p := by
    rw [← pairedUnit_v_self hzero]; exact v_exitTime H hω ht.2
  have hv' : V.v i k' z' = p := by
    rw [← pairedUnit_v_self hzero]; exact v_eq_of_le_exitTime H' hω' ht.2 hp0 hlt.le
  have hw' : V.v j (Fin.rev k') z' ≤ p := by
    rw [← pairedUnit_v_other hzero hij]; exact ((breakEvenPath_spec H' hω' hp0).2.2 j).1
  have h1 : p ≤ V.v i k z' := hv' ▸ V.decreasing i z' hzb' hkk
  have h2 : V.v j (Fin.rev k) z' ≤ p :=
    (V.decreasing j z' hzb' (Fin.rev_le_rev.2 hkk)).trans hw'
  have hzj : z j < z' j := by
    by_contra h
    have hle : z' ≤ z := by
      intro m
      have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      · exact hzi ▸ hzi'.le
      · exact not_lt.1 h
    exact absurd (V.v_strict i k hzb' hzb hle (hzi ▸ hzi')) (not_lt.2 (hv.trans_le h1))
  have hw : V.v j (Fin.rev k) z = p := by
    have := ((breakEvenPath_spec H hω hp0).2.2 j).2 (hzj.trans_le (hzb'.2 j))
    rwa [pairedUnit_v_other hzero hij] at this
  -- lower the signal of `i`, then raise the signal of `j`
  have hSC := pairedUnit_singleCrossing hV hzero i k
  set a := Function.update z i (z' i) with ha
  have hab : a ∈ V.box := Valuations.update_mem_Icc hzb ⟨hzb'.1 i, hzb'.2 i⟩
  have hlow : V.v i k a < V.v j (Fin.rev k) a := by
    by_contra h
    have hmax : IsMaximal (pairedUnit V i k).v a i := by
      intro m
      have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      · exact le_rfl
      · rw [pairedUnit_v_other hzero hij, pairedUnit_v_self hzero]; exact not_lt.1 h
    have := Valuations.singleCrossing_raise hSC hab hmax (t := z i) (by simpa [ha, hzi] using hzi')
      (hzb.2 i) hij.symm
    rw [ha, Function.update_idem, Function.update_eq_self, pairedUnit_v_other hzero hij,
      pairedUnit_v_self hzero, hv, hw] at this
    exact lt_irrefl _ this
  have hmax : IsMaximal (pairedUnit V i k).v a j := by
    intro m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · rw [pairedUnit_v_other hzero hij, pairedUnit_v_self hzero]; exact hlow.le
    · exact le_rfl
  have := Valuations.singleCrossing_raise hSC hab hmax (t := z' j)
    (by simpa [ha, hij.symm] using hzj) (hzb'.2 j) hij
  have he : Function.update a j (z' j) = z' := by
    funext m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · simp [ha, hij]
    · simp
  rw [he, pairedUnit_v_other hzero hij, pairedUnit_v_self hzero] at this
  exact absurd (this.trans_le h2) (not_lt.2 h1)

/-- **pp. 257-258** (Krishna). Suppose that bidder `i`'s bid for his unit `k` is at least the bid of
`j` for the paired unit, which is the price. Then at the true signals the unit is worth at least the
price to `i`, and at least as much as to `j`. Both inequalities are strict if the bids differ. -/
theorem unitBid_wins (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) {x : Fin 2 → ℝ} (hx : x ∈ V.box) :
    (unitBid V j (Fin.rev k) (x j) ≤ unitBid V i k (x i) →
      unitBid V j (Fin.rev k) (x j) ≤ V.v i k x ∧ V.v j (Fin.rev k) x ≤ V.v i k x) ∧
    (unitBid V j (Fin.rev k) (x j) < unitBid V i k (x i) →
      unitBid V j (Fin.rev k) (x j) < V.v i k x ∧ V.v j (Fin.rev k) x < V.v i k x) := by
  have H := pairedUnit_paths hV hzero i k
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  rw [unitBid_other hij]
  set q := exitTime (pairedUnit V i k) V.ω j (x j) with hq
  have hq0 : 0 ≤ q := exitTime_nonneg _ _
  set z := breakEvenPath (pairedUnit V i k) V.ω q with hz
  have hzb : z ∈ V.box := breakEvenPath_mem H hω hq0
  have hzj : z j = x j := breakEvenPath_exitTime H hω (hx.1 j) (hx.2 j)
  have hvj : V.v j (Fin.rev k) z = q := by
    rw [← pairedUnit_v_other hzero hij]; exact v_exitTime H hω (hx.2 j)
  have hxz : Function.update z i (x i) = x := by
    funext m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · simp
    · simp [hij.symm, hzj]
  have hstrict : q ≤ unitBid V i k (x i) → z i < x i →
      q < V.v i k x ∧ V.v j (Fin.rev k) x < V.v i k x := by
    intro hle hlt
    have hvi : V.v i k z = q := by
      rw [← pairedUnit_v_self hzero]; exact v_eq_of_le_exitTime H hω (hx.2 i) hq0 hle
    have hmax : IsMaximal (pairedUnit V i k).v z i := by
      intro m
      have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      · exact le_rfl
      · rw [pairedUnit_v_other hzero hij, pairedUnit_v_self hzero, hvi, hvj]
    have h1 := Valuations.singleCrossing_raise (pairedUnit_singleCrossing hV hzero i k) hzb hmax hlt
      (hx.2 i) hij.symm
    rw [hxz, pairedUnit_v_other hzero hij, pairedUnit_v_self hzero] at h1
    refine ⟨?_, h1⟩
    have h2 := V.v_strict i k hzb hx (fun m => ?_) hlt
    · rwa [hvi] at h2
    · have hm : m = i ∨ m = j := by omega
      rcases hm with rfl | rfl
      exacts [hlt.le, hzj.le]
  constructor
  · intro hle
    have hzx := breakEvenPath_mono H hω hq0 hle i
    rw [unitBid, breakEvenPath_exitTime H hω (hx.1 i) (hx.2 i)] at hzx
    rcases hzx.lt_or_eq with hlt | heq
    · exact ⟨(hstrict hle hlt).1.le, (hstrict hle hlt).2.le⟩
    · have : z = x := by rw [← hxz, ← heq, Function.update_eq_self]
      have hvi : V.v i k z = q := by
        rw [← pairedUnit_v_self hzero]; exact v_eq_of_le_exitTime H hω (hx.2 i) hq0 hle
      rw [← this, hvi, hvj]
      exact ⟨le_rfl, le_rfl⟩
  · intro hlt
    exact hstrict hlt.le ((lt_exitTime_iff H hω (hx.2 i) hq0).1 hlt)

/-- **p. 257** (Krishna). If bidder `i`'s bid for his unit `k` is at most the bid of `j` for the
paired unit, then the price that `i` would have to pay for it is at least its value to him. -/
theorem unitBid_loses (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) {i j : Fin 2}
    (hij : i ≠ j) (k : Fin K) {x : Fin 2 → ℝ} (hx : x ∈ V.box)
    (h : unitBid V i k (x i) ≤ unitBid V j (Fin.rev k) (x j)) :
    V.v i k x ≤ unitBid V j (Fin.rev k) (x j) := by
  have H := pairedUnit_paths hV hzero i k
  have hω : V.ω ∈ (pairedUnit V i k).box := (pairedUnit V i k).omega_mem
  rw [unitBid_other hij] at h ⊢
  set q := exitTime (pairedUnit V i k) V.ω j (x j) with hq
  have hq0 : 0 ≤ q := exitTime_nonneg _ _
  have hz := breakEvenPath_spec H hω hq0
  have h1 : x ≤ breakEvenPath (pairedUnit V i k) V.ω q := by
    intro m
    have hm : m = i ∨ m = j := by omega
    rcases hm with rfl | rfl
    · exact (exitTime_le_iff H hω (hx.2 _) hq0).1 h
    · exact (breakEvenPath_exitTime H hω (hx.1 _) (hx.2 _)).ge
  refine (V.v_mono i k hx (breakEvenPath_mem H hω hq0) h1).trans ?_
  rw [← pairedUnit_v_self hzero]
  exact (hz.2.2 i).1

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 18.2: two bidders in the Vickrey and Ausubel auctions

Krishna, *Auction Theory*, §18.1.2, pp. 256-258.

* `breakEvenBids`: the bid vectors `β^i(x^i)` of the proof of Proposition 18.2.
* `proposition_18_2_strategy`, `proposition_18_2`: under the multiunit single crossing condition
  these bids are an ex post equilibrium of the Vickrey auction for two bidders, and every way to
  break ties gives an efficient allocation. No bid vector whatsoever gives a higher payoff, at any
  signals. `proposition_18_2_game` is the statement for the game of incomplete information.
* `claim_18_ausubel`: reducing the demand from `k` to `k - 1` units at the price `β_k^i(x^i)` is an
  efficient ex post equilibrium of the Ausubel auction. The deviations are all strategies that
  depend on the public history of the clock in any way. `claim_18_ausubel_game` is the game.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {K : ℕ} {V : MultiunitValuations (Fin 2) K}

/-- **The strategies `β^i`** (Krishna, p. 257): with the signal `t` bidder `i` bids the vector
`(β_1^i(t), …, β_K^i(t))`. -/
noncomputable def breakEvenBids (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) (i : Fin 2)
    (t : Set.Icc (0 : ℝ) (V.ω i)) : BidVec K :=
  ⟨fun k => unitBid V i k t, unitBid_antitone hV hzero i t.2, fun k => unitBid_nonneg i k t⟩

/-- The signs of the profits on the units that are won and lost with the bids `β`. -/
theorem breakEvenBids_signs (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) (i : Fin 2) {S : Finset (Fin 2 × Fin K)}
    (hS : IsWinning (fun j => (breakEvenBids hV hzero j (x j)).1) S) :
    (∀ k : Fin K, (k : ℕ) < units S i → 0 ≤ V.marginals (fun j => (x j : ℝ)) i k -
      competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k)) ∧
    ∀ k : Fin K, units S i ≤ (k : ℕ) → V.marginals (fun j => (x j : ℝ)) i k -
      competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k) ≤ 0 := by
  have hx : (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := (exists_ne i).imp fun _ h => h.symm
  have hb : ∀ j, Antitone (breakEvenBids hV hzero j (x j)).1 := fun j => (breakEvenBids _ _ _ _).2.1
  constructor
  · intro k hk
    have h := hS.competing_le hb hk
    rw [competing_two hb hij] at h ⊢
    exact sub_nonneg.2 ((unitBid_wins hV hzero hij k hx).1 h).1
  · intro k hk
    have h := hS.le_competing hb hk
    rw [competing_two hb hij] at h ⊢
    exact sub_nonpos.2 (unitBid_loses hV hzero hij k hx h)

/-- The payoff from `β`, at true signals `x`, is the greatest sum of profits that bidder `i` can
have by winning some number `m` of units at the prices given by the other's bids. -/
theorem breakEvenBids_optimal (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) (i : Fin 2) (m : ℕ) :
    totalValue (fun k => V.marginals (fun j => (x j : ℝ)) i k -
      competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k)) m ≤
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) := by
  rw [vickrey_payoff_eq]
  refine le_tieAverage fun S hS => ?_
  obtain ⟨h1, h2⟩ := breakEvenBids_signs hV hzero x i hS
  exact totalValue_le_of_sign h1 h2 m

/-- With the bids `β` every winning set gives an efficient allocation (Krishna, p. 258). -/
theorem breakEvenBids_efficient (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) {S : Finset (Fin 2 × Fin K)}
    (hS : IsWinning (fun j => (breakEvenBids hV hzero j (x j)).1) S) :
    IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  have hx : (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  have hb : ∀ j, Antitone (breakEvenBids hV hzero j (x j)).1 := fun j => (breakEvenBids _ _ _ _).2.1
  have hsum : ∑ i, units S i = K := (sum_units S).trans hS.card
  rw [isEfficientAlloc_iff (V.marginals_antitone hx) fun j k => V.v_nonneg j k hx]
  refine ⟨firstUnits K (units S), ⟨?_, ?_⟩, funext fun i => units_firstUnits (units_le S i)⟩
  · rw [card_firstUnits (units_le S), hsum]
  · rintro ⟨i, k⟩ hc ⟨j, l⟩ hd
    rw [mem_firstUnits] at hc hd
    simp only [not_lt] at hc hd
    by_cases hij : i = j
    · subst hij
      exact V.marginals_antitone hx i (Fin.le_def.2 (hc.le.trans hd))
    · have hs : units S i + units S j = K := by
        refine Eq.trans ?_ hsum
        rw [Fin.sum_univ_two]
        have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      -- the last unit that `i` wins
      have hi := units_le S i
      set m : Fin K := ⟨units S i - 1, by omega⟩ with hm
      have h1 := hS.competing_le hb (i := i) (k := m) (by simp only [hm]; omega)
      rw [competing_two hb hij] at h1
      have h2 := ((unitBid_wins hV hzero hij m hx).1 h1).2
      refine (V.marginals_antitone hx j (Fin.le_def.2 ?_)).trans
        (h2.trans (V.marginals_antitone hx i (Fin.le_def.2 ?_)))
      · rw [Fin.val_rev]
        simp only [hm]
        omega
      · simp only [hm]
        omega

/-- **Proposition 18.2** (Krishna, pp. 256-258), with the strategies. There are two bidders, and the
valuations satisfy the multiunit single crossing condition and vanish at the zero signals. At all
signals `x`, no bidder `i` gains in the Vickrey auction by submitting any other bids `c` when both
follow `β`, and every winning set gives an efficient allocation. -/
theorem proposition_18_2_strategy (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) :
    (∀ i, ∀ c : Fin K → ℝ, (vickrey (Fin 2) K).payoff
        (Function.update (fun j => (breakEvenBids hV hzero j (x j)).1) i c) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i))) ∧
    ∀ S, IsWinning (fun j => (breakEvenBids hV hzero j (x j)).1) S →
      IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  refine ⟨fun i c => ?_, fun S hS => breakEvenBids_efficient hV hzero x hS⟩
  rw [vickrey_payoff_eq]
  refine tieAverage_le fun S _ => ?_
  rw [competing_update]
  exact breakEvenBids_optimal hV hzero x i _

/-- **Proposition 18.2** (Krishna, p. 256). Suppose that there are two bidders and the valuations
satisfy the multiunit single crossing condition (and vanish at the zero signals). Then there are
strategies, functions of the own signal, that are an ex post equilibrium of the Vickrey multiunit
auction and always lead to an efficient allocation. -/
theorem proposition_18_2 (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0) :
    ∃ β : ∀ i : Fin 2, Set.Icc (0 : ℝ) (V.ω i) → BidVec K, ∀ x : ∀ j, Set.Icc (0 : ℝ) (V.ω j),
      (∀ i, ∀ c : BidVec K, (vickrey (Fin 2) K).payoff
          (fun j => (Function.update (playAt β x) i c j).1) i
            (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤
        (vickrey (Fin 2) K).payoff (fun j => (β j (x j)).1) i
            (totalValue (V.marginals (fun j => (x j : ℝ)) i))) ∧
      ∀ S, IsWinning (fun j => (β j (x j)).1) S →
        IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  refine ⟨breakEvenBids hV hzero, fun x => ⟨fun i c => ?_,
    (proposition_18_2_strategy hV hzero x).2⟩⟩
  refine le_trans (le_of_eq ?_) ((proposition_18_2_strategy hV hzero x).1 i c.1)
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, playAt]

/-- The hypotheses of Proposition 18.2 hold for `v_k^i(x) = (K + 1 - k) x_i + x_j / 2`. -/
theorem proposition_18_2_instance (K : ℕ) :
    ∃ V : MultiunitValuations (Fin 2) K, V.SingleCrossing ∧ ∀ i k, V.v i k 0 = 0 := by
  obtain ⟨V, h1, h2, -⟩ := multiunit_instance (Fin 2) K
  exact ⟨V, h1, h2⟩

/-! ### The games of incomplete information -/

/-- The equilibrium bids are measurable functions of the signal. -/
theorem measurable_breakEvenBids (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (i : Fin 2) : Measurable (breakEvenBids hV hzero i) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun k => Monotone.measurable ?_)
  exact fun s t hst => (unitBid_strictMono hV hzero i k).monotoneOn s.2 t.2 hst

/-- Bounds for the equilibrium payoffs. -/
theorem breakEvenBids_bounds (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) (i : Fin 2) :
    0 ≤ (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ∧
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤ totalValue (V.marginals V.ω i) K := by
  have hx : (fun j => (x j : ℝ)) ∈ V.box := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
  have hω : V.ω ∈ V.box := ⟨fun j => (V.ω_pos j).le, le_rfl⟩
  constructor
  · have := breakEvenBids_optimal hV hzero x i 0
    rwa [totalValue_zero] at this
  · rw [vickrey_payoff_eq]
    refine tieAverage_le fun S _ => Finset.sum_le_sum fun k _ => ?_
    have h1 : 0 ≤ competing (fun j => (breakEvenBids hV hzero j (x j)).1) i (Fin.rev k) :=
      competing_nonneg (fun j => (breakEvenBids hV hzero j (x j)).2.2) i _
    have h2 := V.v_mono i k hx hω hx.2
    have h3 := V.v_nonneg i k hω
    simp only [k.2, ↓reduceIte, MultiunitValuations.marginals]
    split_ifs
    · linarith
    · exact h3

/-- The equilibrium payoffs are measurable. -/
theorem measurable_breakEvenBids_payoff (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (i : Fin 2) : Measurable fun x : ∀ j, Set.Icc (0 : ℝ) (V.ω j) =>
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) :=
  vickrey_isMeasurable.payoff i (measurable_pi_iff.2 fun j => measurable_subtype_coe.comp
    ((measurable_breakEvenBids hV hzero j).comp (measurable_pi_apply j)))
    fun n => (measurable_totalValue n).comp
      ((measurable_pi_apply i).comp V.measurable_marginals)

/-- **Proposition 18.2** (Krishna, p. 256) in the sense of Appendix F: whatever the joint
distribution of the signals, `β` is an ex post equilibrium of the Vickrey auction. -/
theorem proposition_18_2_game (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    ((vickrey (Fin 2) K).game S fun i x =>
      totalValue (V.marginals (fun j => (x j : ℝ)) i)).IsExPost (breakEvenBids hV hzero) := by
  refine noRegret_isExPost (C := fun i _ => totalValue (V.marginals V.ω i) K) (fun i x c => ?_)
    (measurable_breakEvenBids_payoff hV hzero) (fun i x => (breakEvenBids_bounds hV hzero x i).1)
    fun i x => (breakEvenBids_bounds hV hzero x i).2
  refine le_trans (le_of_eq ?_) ((proposition_18_2_strategy hV hzero x).1 i c.1)
  change (vickrey (Fin 2) K).payoff _ i _ = _
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, playAt]

/-! ### The Ausubel auction -/

/-- **p. 258** (Krishna). With two bidders the Ausubel open ascending price auction has an efficient
ex post equilibrium: at a price of zero both demand all units, and bidder `i` with the signal `x^i`
reduces the demand from `k` to `k - 1` units at the price `β_k^i(x^i)`, whatever happens. No
strategy `σ`, however it reacts to the history of the clock, gives bidder `i` a higher payoff at
any signals, and every way to ration at the last price is efficient. -/
theorem claim_18_ausubel (hK : 0 < K) (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)) :
    (∀ i, ∀ σ : ClockStrategy (Fin 2) K, ausubelPayoff
        (Function.update (fun j => constStrategy (breakEvenBids hV hzero j (x j))) i σ) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i)) ≤
      ausubelPayoff (fun j => constStrategy (breakEvenBids hV hzero j (x j))) i
          (totalValue (V.marginals (fun j => (x j : ℝ)) i))) ∧
    ∀ S ∈ ascendingSales fun j => constStrategy (breakEvenBids hV hzero j (x j)),
      IsEfficientAlloc (V.marginals fun j => (x j : ℝ)) (units S) := by
  constructor
  · intro i σ
    rw [claim_12_ausubel hK]
    refine saleAverage_le (ascendingSales_nonempty hK _) fun S hS => ?_
    rw [ausubelPay_eq (y := fun j => breakEvenBids hV hzero j (x j))
      (fun j hj => Function.update_of_ne hj _ _) hS hK]
    change _ - totalValue _ _ ≤ _
    rw [totalValue_sub_totalValue]
    exact breakEvenBids_optimal hV hzero x i _
  · intro S hS
    rw [(ascending_const hK _).1, mem_winningSets] at hS
    exact breakEvenBids_efficient hV hzero x hS

/-- **p. 258** (Krishna) in the sense of Appendix F: these strategies are an ex post equilibrium of
the Ausubel auction as a game of incomplete information. -/
theorem claim_18_ausubel_game (hK : 0 < K) (hV : V.SingleCrossing) (hzero : ∀ i k, V.v i k 0 = 0)
    (S : SignalStructure fun j => Set.Icc (0 : ℝ) (V.ω j)) :
    (ausubelGame S fun i x => totalValue (V.marginals (fun j => (x j : ℝ)) i)).IsExPost
      fun i t => constStrategy (breakEvenBids hV hzero i t) := by
  have hpay : ∀ i (x : ∀ j, Set.Icc (0 : ℝ) (V.ω j)),
      (ausubelGame S fun i x => totalValue (V.marginals (fun j => (x j : ℝ)) i)).payoff i
        (playAt (fun i t => constStrategy (breakEvenBids hV hzero i t)) x) x =
      (vickrey (Fin 2) K).payoff (fun j => (breakEvenBids hV hzero j (x j)).1) i
        (totalValue (V.marginals (fun j => (x j : ℝ)) i)) := fun i x =>
    claim_12_ausubel hK (fun j => breakEvenBids hV hzero j (x j)) i _
  refine noRegret_isExPost (C := fun i _ => totalValue (V.marginals V.ω i) K)
    (fun i x σ => (claim_18_ausubel hK hV hzero x).1 i σ) (fun i => ?_) (fun i x => ?_)
    fun i x => ?_
  · simp only [hpay]
    exact measurable_breakEvenBids_payoff hV hzero i
  · rw [hpay]
    exact (breakEvenBids_bounds hV hzero x i).1
  · rw [hpay]
    exact (breakEvenBids_bounds hV hzero x i).2

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Vickrey auction with three bidders

Krishna, *Auction Theory*, Chapter 18, Chapter Notes, p. 265: the efficiency of the Vickrey auction
with two bidders (Proposition 18.2) "does not hold once there are three or more bidders with
multiunit demand". The book gives no example. Here there are two units and three bidders, and all
marginal values are positive multiples of the signals:

* bidder 1: `x_1 + x_2 / 4` for the first unit and half of it for the second one;
* bidders 2 and 3: `x_2` and `x_3` for the first unit and half of it for the second one.

The multiunit single crossing condition holds, with strict inequalities at all signals and for all
units. `claim_18_vickrey_three_bidders`: no strategies, whether in equilibrium or not, make the
allocation of the Vickrey auction efficient at all signals. In fact two signal profiles are enough.
The signal of bidder 2 determines which of the bidders 1 and 3 should get a unit, but neither of
their bids can depend on it.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

/-- The factor of unit `k`: `1` for the first unit and `1/2` for the second one. -/
noncomputable def unitFactor (k : Fin 2) : ℝ := if k = 0 then 1 else 1 / 2

/-- The weight of the signal of `j` in the value of bidder `i`. -/
noncomputable def threeWeight (i j : Fin 3) : ℝ :=
  if j = i then 1 else if i = 0 ∧ j = 1 then 1 / 4 else 0

theorem unitFactor_pos (k : Fin 2) : 1 / 2 ≤ unitFactor k := by
  unfold unitFactor; split_ifs <;> norm_num

theorem threeWeight_nonneg (i j : Fin 3) : 0 ≤ threeWeight i j := by
  unfold threeWeight; split_ifs <;> norm_num

/-- The marginal values of the three bidders: `x_1 + x_2 / 4`, `x_2` and `x_3` for the first unit,
and half of these values for the second unit. Signals lie in `[0, 1]`. -/
noncomputable def threeBidderValues : MultiunitValuations (Fin 3) 2 where
  ω _ := 1
  ω_pos _ := one_pos
  v i k x := ∑ j, unitFactor k * threeWeight i j * x j
  dv i k j _ := unitFactor k * threeWeight i j
  hasFDeriv i k x _ := by
    have h : HasFDerivAt (fun x : Fin 3 → ℝ => ∑ j, unitFactor k * threeWeight i j * x j)
        (∑ j, (unitFactor k * threeWeight i j) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 => ℝ) j) x :=
      HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul _
    exact h.hasFDerivWithinAt
  dv_cont _ _ _ := continuousOn_const
  v_zero_nonneg i k := by simp
  decreasing i x hx k l hkl := Finset.sum_le_sum fun j _ => by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (threeWeight_nonneg i j))
      (hx.1 j)
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · rw [show unitFactor 0 = 1 from rfl]
      unfold unitFactor
      split_ifs <;> norm_num
    · rw [show l = 1 by omega]
  dv_nonneg i k j x _ :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (unitFactor_pos k)) (threeWeight_nonneg i j)
  dv_own_pos i k x _ := by
    have := unitFactor_pos k
    simp only [threeWeight, ↓reduceIte, mul_one]
    linarith

/-- The multiunit single crossing condition holds: the effect of a signal on any marginal value of
the bidder himself is at least `1/2`, and on those of the others at most `1/4`. The marginal values
vanish at the zero signals. -/
theorem threeBidderValues_singleCrossing :
    threeBidderValues.SingleCrossing ∧ ∀ i k, threeBidderValues.v i k 0 = 0 := by
  constructor
  · intro j i hij k l x _ _ _
    change unitFactor l * threeWeight i j < unitFactor k * threeWeight j j
    have h1 := unitFactor_pos k
    have h2 : unitFactor l ≤ 1 := by unfold unitFactor; split_ifs <;> norm_num
    have h3 : threeWeight i j ≤ 1 / 4 := by
      simp only [threeWeight, hij.symm, ↓reduceIte]
      split_ifs <;> norm_num
    have h4 : threeWeight j j = 1 := by simp [threeWeight]
    have h5 := mul_le_mul h2 h3 (threeWeight_nonneg i j) zero_le_one
    rw [h4]
    linarith
  · intro i k
    simp [threeBidderValues]

/-- The total values of the three bidders for an allocation of at most two units each. -/
theorem threeBidderValues_total (x : Fin 3 → ℝ) (i : Fin 3) (n : ℕ) :
    totalValue (threeBidderValues.marginals x i) n = (if 0 < n then 1 else 0) *
      (∑ j, threeWeight i j * x j) + (if 1 < n then 1 / 2 else 0) *
        ∑ j, threeWeight i j * x j := by
  have h : ∀ k, threeBidderValues.marginals x i k =
      unitFactor k * ∑ j, threeWeight i j * x j := fun k => by
    simp only [Finset.mul_sum, ← mul_assoc]
    rfl
  simp only [totalValue, h, Fin.sum_univ_two, unitFactor, Fin.val_zero, Fin.val_one, ↓reduceIte,
    one_ne_zero, ite_mul, zero_mul]

/-- In a set of winning bids, a winning bid can be replaced by a losing bid that is at least as
high. -/
theorem isWinning_swap {ι : Type*} [DecidableEq ι] {K : ℕ} {b : ι → Fin K → ℝ}
    {S : Finset (ι × Fin K)} (hS : IsWinning b S) {c d : ι × Fin K} (hc : c ∈ S) (hd : d ∉ S)
    (h : b c.1 c.2 ≤ b d.1 d.2) : IsWinning b (insert d (S.erase c)) := by
  refine ⟨?_, fun s hs t ht => ?_⟩
  · rw [Finset.card_insert_of_notMem fun h => hd (Finset.mem_of_mem_erase h),
      Finset.card_erase_add_one hc, hS.card]
  · rw [Finset.mem_insert, not_or, Finset.mem_erase, not_and'] at ht
    have ht' : b t.1 t.2 ≤ b c.1 c.2 := by
      by_cases htS : t ∈ S
      · rw [not_not.1 (ht.2 htS)]
      · exact hS.le c hc t htS
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ht'.trans h
    · by_cases htS : t ∈ S
      · rw [not_not.1 (ht.2 htS)]
        exact h.trans (hS.le s (Finset.mem_of_mem_erase hs) d hd)
      · exact hS.le s (Finset.mem_of_mem_erase hs) t htS

/-- At the signals `(1/2, 1, 7/10)` bidders 1 and 2 get one unit each in every efficient allocation,
and at the signals `(1/2, 3/4, 7/10)` bidders 2 and 3. -/
theorem threeBidder_efficient {t : ℝ} {q : Fin 3 → ℕ}
    (h : IsEfficientAlloc (threeBidderValues.marginals ![1 / 2, t, 7 / 10]) q) :
    (t = 1 → q 0 = 1 ∧ q 2 = 0) ∧ (t = 3 / 4 → q 0 = 0 ∧ q 2 = 1) := by
  have hW : ∀ r : Fin 3 → ℕ, allocWelfare (threeBidderValues.marginals ![1 / 2, t, 7 / 10]) r =
      ((if 0 < r 0 then 1 else 0) + if 1 < r 0 then 1 / 2 else 0) * (1 / 2 + t / 4) +
        ((if 0 < r 1 then 1 else 0) + if 1 < r 1 then 1 / 2 else 0) * t +
          ((if 0 < r 2 then 1 else 0) + if 1 < r 2 then 1 / 2 else 0) * (7 / 10) := by
    intro r
    simp only [allocWelfare, threeBidderValues_total, Fin.sum_univ_three, threeWeight]
    simp only [Fin.isValue, ↓reduceIte, true_and, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, false_and, Fin.reduceEq, and_false, zero_mul, one_mul,
      add_zero, zero_add]
    ring
  have hsum := h.sum_eq
  rw [Fin.sum_univ_three] at hsum
  have h1 := h.opt ![1, 1, 0] (by simp [Fin.sum_univ_three])
  have h2 := h.opt ![0, 1, 1] (by simp [Fin.sum_univ_three])
  rw [hW, hW] at h1 h2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_lt_one,
    lt_self_iff_false, ↓reduceIte, not_lt_zero, add_zero, one_mul, zero_mul, zero_add] at h1 h2
  have h0 : q 0 ≤ 2 := by omega
  have h0' : q 1 ≤ 2 := by omega
  have h0'' : q 2 = 2 - q 0 - q 1 := by omega
  rw [h0''] at h1 h2 hsum ⊢
  generalize q 0 = a at *
  generalize q 1 = b at *
  constructor
  · rintro rfl
    interval_cases a <;> interval_cases b <;>
      first | omega | (exfalso; norm_num at h1)
  · rintro rfl
    interval_cases a <;> interval_cases b <;>
      first | omega | (exfalso; norm_num at h1; done) | (exfalso; norm_num at h2)

/-- **Chapter Notes, p. 265** (Krishna): the result of Proposition 18.2 "does not hold once there
are three or more bidders with multiunit demand". With the values `threeBidderValues`, which satisfy
the multiunit single crossing condition, there are no strategies `β`, functions of the own signals,
such that the Vickrey auction always allocates efficiently: with any bids, at one of two signal
profiles there is a set of winning bids for which the allocation is not efficient. So there is no
efficient ex post equilibrium, and the same holds for every other auction in which the highest bids
win. -/
theorem claim_18_vickrey_three_bidders (β : Fin 3 → ℝ → Fin 2 → ℝ) :
    ∃ x ∈ threeBidderValues.box, ∃ S, IsWinning (fun j => β j (x j)) S ∧
      ¬ IsEfficientAlloc (threeBidderValues.marginals x) (units S) := by
  by_contra hcon
  push Not at hcon
  have hbox : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ![1 / 2, t, 7 / 10] ∈ threeBidderValues.box := by
    intro t h0 h1
    constructor <;> intro j <;> fin_cases j
    · change (0 : ℝ) ≤ 1 / 2; norm_num
    · exact h0
    · change (0 : ℝ) ≤ 7 / 10; norm_num
    · change (1 / 2 : ℝ) ≤ 1; norm_num
    · exact h1
    · change (7 / 10 : ℝ) ≤ 1; norm_num
  have hpos : ∀ (S : Finset (Fin 3 × Fin 2)) i, units S i = 1 → ∃ k, (i, k) ∈ S := by
    intro S i h
    obtain ⟨⟨j, k⟩, hc⟩ := Finset.card_pos.1 (h.symm ▸ one_pos : 0 < units S i)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    simp only at h2
    exact ⟨k, h2 ▸ h1⟩
  have hzero : ∀ (S : Finset (Fin 3 × Fin 2)) i, units S i = 0 → ∀ k, (i, k) ∉ S := by
    intro S i h k hk
    have := Finset.card_eq_zero.1 h
    exact Finset.notMem_empty (i, k) (this ▸ Finset.mem_filter.2 ⟨hk, rfl⟩)
  -- signals at which bidder 1 has to win a unit, and bidder 3 no unit
  have hx := hbox 1 zero_le_one le_rfl
  obtain ⟨S, hS⟩ := exists_isWinning fun j => β j ((![1 / 2, 1, 7 / 10] : Fin 3 → ℝ) j)
  have he := (threeBidder_efficient (hcon _ hx S hS)).1 rfl
  obtain ⟨k, hk⟩ := hpos S 0 he.1
  -- signals at which bidder 3 has to win a unit, and bidder 1 no unit
  have hx' := hbox (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := exists_isWinning fun j => β j ((![1 / 2, 3 / 4, 7 / 10] : Fin 3 → ℝ) j)
  have he' := (threeBidder_efficient (hcon _ hx' T hT)).2 rfl
  obtain ⟨l, hl⟩ := hpos T 2 he'.2
  have h1 : β 0 (1 / 2) k ≤ β 2 (7 / 10) l := hT.le _ hl _ (hzero T 0 he'.1 k)
  -- so at the first signals bidder 3 can win too
  have hU := isWinning_swap hS hk (hzero S 2 he.2 l) h1
  have he'' := (threeBidder_efficient (hcon _ hx _ hU)).1 rfl
  exact hzero _ 2 he''.2 l (Finset.mem_insert_self _ _)

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Open auctions with unit demand

Krishna, *Auction Theory*, §18.1.2, pp. 258-259: the auction rules of Example 18.1.

* `unitDemand p`: the bid vector `(p, 0, …, 0)` of a bidder who wants one unit and drops out at the
  price `p`.
* `claim_18_unit_demand`: with such bidders the Ausubel auction and the multiunit English auction
  have the same payoffs, whatever the units are worth.
* `claim_18_unit_demand_end`: with three bidders and two units the auction ends at the lowest of the
  three drop-out prices, and only bidders who drop out last win.
* `claim_18_unit_demand_optimal`: a bidder with a private value for one unit cannot do better than
  to drop out at this value, whatever the others do.
* `clockStep_congr`: two auctions run in the same way as long as the plans differ only in claims
  that are to be closed later.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

variable {ι : Type*} [Fintype ι] {K : ℕ}

/-- A bidder with **unit demand** (Krishna, p. 258) who drops out at the price `p`: the first bid is
`p`, all others are `0`. -/
def unitDemand (K : ℕ) (p : ℝ) (hp : 0 ≤ p) : BidVec K :=
  ⟨fun k => if (k : ℕ) = 0 then p else 0, fun k l hkl => by
    have : (k : ℕ) ≤ l := hkl
    simp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact hp
    · exact le_rfl, fun k => ite_nonneg hp le_rfl⟩

theorem unitDemand_apply (p : ℝ) (hp : 0 ≤ p) (k : Fin K) :
    (unitDemand K p hp).1 k = if (k : ℕ) = 0 then p else 0 := rfl

variable [DecidableEq ι] [Nontrivial ι]

/-- **p. 259** (Krishna): "since each bidder wants at most one unit of the goods, the workings of
the Ausubel auction are the same as the workings of the multiunit English auction". For any drop-out
prices `d` the two auctions have the same possible outcomes, and in each of them everybody pays the
same: a winner pays the price at which the auction ends. -/
theorem claim_18_unit_demand (hK : 0 < K) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (∀ S ∈ ascendingSales (fun j => constStrategy (unitDemand K (d j) (hd j))), ∀ i,
      ausubelPay (fun j => constStrategy (unitDemand K (d j) (hd j))) i (units S i) =
        units S i * endPrice fun j => constStrategy (unitDemand K (d j) (hd j))) ∧
    ∀ i v, ausubelPayoff (fun j => constStrategy (unitDemand K (d j) (hd j))) i v =
      englishPayoff (fun j => constStrategy (unitDemand K (d j) (hd j))) i v := by
  set b : ι → Fin K → ℝ := fun j => (unitDemand K (d j) (hd j)).1 with hbdef
  have hb : ∀ j, Antitone (b j) := fun j => (unitDemand K (d j) (hd j)).2.1
  have h0 : ∀ j k, 0 ≤ b j k := fun j => (unitDemand K (d j) (hd j)).2.2
  obtain ⟨h1, h2⟩ := ascending_const hK fun j => unitDemand K (d j) (hd j)
  have key : ∀ S ∈ ascendingSales (fun j => constStrategy (unitDemand K (d j) (hd j))), ∀ i,
      ausubelPay (fun j => constStrategy (unitDemand K (d j) (hd j))) i (units S i) =
        units S i * endPrice fun j => constStrategy (unitDemand K (d j) (hd j)) := by
    intro S hS i
    rw [ausubelPay_eq (y := fun j => unitDemand K (d j) (hd j)) (fun _ _ => rfl) hS hK, h2]
    have hW : IsWinning b S := mem_winningSets.1 (h1 ▸ hS)
    change totalValue (fun k => competing b i (Fin.rev k)) (units S i) = _ * clearingPrice b
    -- every unit that is won costs the clearing price
    have hprice : ∀ m : Fin K, (m : ℕ) < units S i →
        competing b i (Fin.rev m) = clearingPrice b := by
      intro m hm
      have hu := units_le S i
      set k : Fin K := ⟨units S i - 1, by omega⟩ with hk
      have hki : units S i = k + 1 := by simp only [hk]; omega
      have hmk : m ≤ k := Fin.le_def.2 (by simp only [hk]; omega)
      have hcl : clearingPrice b = competing b i (Fin.rev k) := by
        obtain ⟨h3, h4⟩ := claim_12_price_a hb hW hki
        by_cases hlast : (k : ℕ) + 1 = K
        · exact h4 hlast
        · have hlt : (k : ℕ) + 1 < K := by omega
          rw [h3 ⟨k + 1, hlt⟩ rfl]
          refine max_eq_right (le_trans (le_of_eq ?_) (competing_nonneg h0 i _))
          simp [hbdef, unitDemand_apply]
      rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
      · have : m = k := Fin.ext (by have : (m : ℕ) ≤ k := hmk; omega)
        rw [this, hcl]
      · have h5 := hW.competing_le hb (i := i) (k := k) (by omega)
        have h6 : b i k = 0 := by simp [hbdef, unitDemand_apply, h.ne']
        have h7 := claim_13_prices_monotone b i hmk
        have h8 := competing_nonneg h0 i (Fin.rev m)
        have h9 := competing_nonneg h0 i (Fin.rev k)
        simp only at h7
        linarith
    have : totalValue (fun k => competing b i (Fin.rev k)) (units S i) =
        totalValue (fun _ : Fin K => clearingPrice b) (units S i) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hm
      exacts [hprice m hm, rfl]
    rw [this, totalValue_eq_sum_fin _ (units_le S i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  exact ⟨key, fun i v => saleAverage_congr fun S hS => by rw [key S hS i]⟩

/-- **p. 259** (Krishna): a bidder with private values who wants one unit cannot do better than to
drop out when the price reaches the value `v`. Here `d` are arbitrary drop-out prices of the
others, and `p` is another drop-out price of bidder `i`. -/
theorem claim_18_unit_demand_optimal (hK : 0 < K) (d : ι → ℝ) (hd : ∀ j, 0 ≤ d j) (i : ι) {v p : ℝ}
    (hv : 0 ≤ v) (hp : 0 ≤ p) :
    ausubelPayoff (fun j => constStrategy (Function.update (fun j => unitDemand K (d j) (hd j)) i
        (unitDemand K p hp) j)) i (totalValue (unitDemand K v hv).1) ≤
      ausubelPayoff (fun j => constStrategy (Function.update (fun j => unitDemand K (d j) (hd j)) i
        (unitDemand K v hv) j)) i (totalValue (unitDemand K v hv).1) := by
  rw [claim_12_ausubel hK (Function.update (fun j => unitDemand K (d j) (hd j)) i
    (unitDemand K v hv))]
  have := ausubelPayoff_le hK (i := i)
    (y := Function.update (fun j => unitDemand K (d j) (hd j)) i (unitDemand K v hv))
    (σ := fun j => constStrategy (Function.update (fun j => unitDemand K (d j) (hd j)) i
      (unitDemand K p hp) j)) fun j hj => by
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
  simpa only [Function.update_self] using this

omit [DecidableEq ι] [Nontrivial ι] in
/-- **p. 259** (Krishna): with three bidders and two units "the price rises until one of the bidders
drops out. At that stage the auction is over", and the two units go to the two others. The auction
ends at the lowest drop-out price, and if bidder `i` drops out before both others, `i` gets
nothing. -/
theorem claim_18_unit_demand_end (d : Fin 3 → ℝ) (hd : ∀ j, 0 ≤ d j) (i : Fin 3)
    (hi : ∀ j, d i ≤ d j) :
    endPrice (fun j => constStrategy (unitDemand 2 (d j) (hd j))) = d i ∧
      ((∀ j, j ≠ i → d i < d j) →
        ∀ S ∈ ascendingSales (fun j => constStrategy (unitDemand 2 (d j) (hd j))),
          ∀ j, units S j = if j = i then 0 else 1) := by
  obtain ⟨h1, h2⟩ := ascending_const two_pos fun j => unitDemand 2 (d j) (hd j)
  set b : Fin 3 → Fin 2 → ℝ := fun j => (unitDemand 2 (d j) (hd j)).1 with hbdef
  have hb : ∀ j, Antitone (b j) := fun j => (unitDemand 2 (d j) (hd j)).2.1
  have hb0 : ∀ j, b j 0 = d j := fun j => by simp [hbdef, unitDemand_apply]
  have hb1 : ∀ j, b j 1 = 0 := fun j => by simp [hbdef, unitDemand_apply]
  have hge : (Finset.univ.image fun j : Fin 3 => (j, (0 : Fin 2))).card = 3 := by decide
  constructor
  · rw [h2]
    refine orderStat_eq_of_card (by norm_num) (by simp) ?_ ?_
    · refine hge.ge.trans (Finset.card_le_card fun c hc => ?_)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by change _ ≤ b j 0; rw [hb0]; exact hi j⟩
    · have hsub : (Finset.univ.filter fun c : Fin 3 × Fin 2 => d i < b c.1 c.2) ⊆
          (Finset.univ.image fun j : Fin 3 => (j, (0 : Fin 2))).erase (i, 0) := by
        rintro ⟨j, k⟩ hc
        have hc := (Finset.mem_filter.1 hc).2
        have hk : k = 0 := by
          by_contra hk
          obtain rfl : k = 1 := by omega
          simp only [hb1] at hc
          exact absurd hc (not_lt.2 (hd i))
        subst hk
        simp only [hb0] at hc
        refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩⟩
        have hji : j = i := (Prod.ext_iff.1 h).1
        rw [hji] at hc
        exact lt_irrefl _ hc
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩), hge] at this
      omega
  · intro hlt S hS
    have hW : IsWinning b S := mem_winningSets.1 (h1 ▸ hS)
    have hone : ∀ j, j ≠ i → 1 ≤ units S j := by
      intro j hj
      by_contra hn
      have h3 := hW.le_competing hb (i := j) (k := 0) (by simp; omega)
      rw [hb0] at h3
      -- at most one other bid is at least `d j`
      have h4 : competing b j (Fin.rev 0) < d j := by
        rw [competing, ← not_le, le_orderStat_iff (by omega) (by simp), not_le]
        obtain ⟨m, hmi, hmj⟩ : ∃ m : Fin 3, m ≠ i ∧ m ≠ j :=
          (by decide : ∀ i j : Fin 3, ∃ m : Fin 3, m ≠ i ∧ m ≠ j) i j
        have hsub : (Finset.univ.filter fun c : {l // l ≠ j} × Fin 2 => d j ≤ b c.1 c.2) ⊆
            {(⟨m, hmj⟩, 0)} := by
          rintro ⟨⟨l, hl⟩, k⟩ hc
          have hc := (Finset.mem_filter.1 hc).2
          have hpos : 0 < d j := (hd i).trans_lt (hlt j hj)
          have hk : k = 0 := by
            by_contra hk
            obtain rfl : k = 1 := by omega
            simp only [hb1] at hc
            linarith
          subst hk
          simp only [hb0] at hc
          have hli : l ≠ i := fun h => absurd (h ▸ hc) (not_le.2 (hlt j hj))
          have : l = m := by omega
          subst this
          exact Finset.mem_singleton_self _
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        exact this.trans_lt (by decide)
      exact absurd h3 (not_le.2 h4)
    have hsum := (sum_units S).trans hW.card
    rw [Fin.sum_univ_three] at hsum
    intro j
    have h0 := hone 0
    have h1' := hone 1
    have h2' := hone 2
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;> simp at * <;> omega

/-! ### Auctions that differ only at higher prices -/

omit [DecidableEq ι] [Nontrivial ι] in
/-- If the next event under `plan` takes place at a price below `m`, and in the present state the
plans `plan` and `plan'` differ only for claims that both close at prices of at least `m`, then the
next event is the same under `plan'`. -/
theorem clockStep_congr {plan plan' : UnitClock ι K → ι × Fin K → ℝ} {s : UnitClock ι K} {m : ℝ}
    (h : ∀ c ∈ openClaims s, closingPlan plan s c = closingPlan plan' s c ∨
      (m ≤ closingPlan plan s c ∧ m ≤ closingPlan plan' s c)) (hq : nextPrice plan s < m) :
    clockStep plan' s = clockStep plan s := by
  have hprice : nextPrice plan' s = nextPrice plan s := by
    rcases (openClaims s).eq_empty_or_nonempty with he | hne
    · simp [nextPrice, he]
    · obtain ⟨c, hc, hcq⟩ := exists_nextPrice plan hne
      have hc' : closingPlan plan' s c = nextPrice plan s := by
        rcases h c hc with h1 | h1
        · rw [← h1, hcq]
        · exact absurd (hcq ▸ h1.1) (not_le.2 hq)
      refine nextPrice_eq plan' hc hc' fun e he => ?_
      rcases h e he with h1 | h1
      · exact h1 ▸ nextPrice_le plan he
      · exact hq.le.trans h1.2
  have hiff : ∀ c ∈ openClaims s, (closingPlan plan' s c = nextPrice plan s ↔
      closingPlan plan s c = nextPrice plan s) := by
    intro c hc
    rcases h c hc with h1 | h1
    · rw [h1]
    · exact ⟨fun h2 => absurd (h2 ▸ h1.2) (not_le.2 hq), fun h2 => absurd (h2 ▸ h1.1) (not_le.2 hq)⟩
  unfold MultiunitPrivate.clockStep
  rw [hprice]
  congr 1
  funext c
  by_cases hc : c ∈ openClaims s
  · simp only [hc, true_and, hiff c hc]
  · simp only [hc, false_and]

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Example 18.1: three bidders in the Ausubel auction

Krishna, *Auction Theory*, §18.1.2, pp. 258-259. Two units are sold to three bidders, each of whom
wants one unit, worth `v^1 = x^1 + α x^2`, `v^2 = x^2`, `v^3 = x^3`, with signals in `[0, 1]` and
`0 < α < 1`.

* `example_18_1_singleCrossing`: the values of the wanted units satisfy the single crossing
  condition, and for `α < 1/2` even the average crossing condition of Chapter 9.
* `example_18_1`: bidders 2 and 3 have private values and drop out at these values. Then bidder 1
  has no strategy, not even one that depends on the history of the auction, with which the auction
  is always efficient; the signal `x^1 = 0` alone rules it out. The reason is the one given on
  p. 259: at low prices bidder 1 cannot distinguish `x^2 = x^3 = α/4` from `x^2 = 1`, `x^3 = α/2`.
* `example_18_1_dropout`: the book's version, in which bidder 1 follows a function `β` of the own
  signal; it need be neither increasing nor continuous.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.EnglishEfficiency Krishna.MultiunitPrivate

/-- The values of the first unit in Example 18.1, as valuations in the sense of Chapter 9:
`v^1 = x^1 + α x^2`, `v^2 = x^2`, `v^3 = x^3`. -/
def unitDemandValues (α : ℝ) (hα : 0 < α) : Valuations (Fin 3) :=
  Valuations.linear (fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then α else 0) (fun _ => 1)
    (fun _ => one_pos) (fun i j => by split_ifs <;> linarith) fun i => by simp

/-- The values of Example 18.1. -/
theorem unitDemandValues_v (α : ℝ) (hα : 0 < α) (x : Fin 3 → ℝ) :
    (unitDemandValues α hα).v 0 x = x 0 + α * x 1 ∧ (unitDemandValues α hα).v 1 x = x 1 ∧
      (unitDemandValues α hα).v 2 x = x 2 := by
  simp [unitDemandValues, Valuations.linear, Fin.sum_univ_three]

/-- **p. 258** (Krishna): "Clearly, the single crossing condition is satisfied" by the values of the
units that the bidders want. If `α < 1/2`, also the average crossing condition holds, so even the
hypothesis of Proposition 9.2 does not help with two units. -/
theorem example_18_1_singleCrossing {α : ℝ} (hα : 0 < α) :
    (α < 1 → (unitDemandValues α hα).SingleCrossing) ∧
      (α < 1 / 2 → (unitDemandValues α hα).AverageCrossing) := by
  constructor
  · intro h1
    refine InterdependentMechanisms.linear_singleCrossing fun i j hij => ?_
    simp only [hij, ↓reduceIte]
    split_ifs <;> linarith
  · intro h2
    refine linear_averageCrossing fun A i hi j hj hij => ?_
    have hsum : 1 ≤ ∑ k ∈ A, (if k = j then (1 : ℝ) else if k = 0 ∧ j = 1 then α else 0) := by
      refine le_trans (by simp) (Finset.single_le_sum (fun k _ => ?_) hj)
      split_ifs <;> linarith
    simp only [hij, ↓reduceIte]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hsum' : 1 + α ≤
          ∑ k ∈ A, (if k = 1 then (1 : ℝ) else if k = 0 ∧ (1 : Fin 3) = 1 then α else 0) := by
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ A := by
          intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hk
          · exact hi
          · rwa [Finset.mem_singleton.1 hk]
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_)
        · rw [Finset.sum_pair (by decide)]
          simp [add_comm]
        · split_ifs <;> linarith
      have hcard : (A.card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin 3)
      nlinarith
    · linarith

/-- The marginal values of the three bidders in Example 18.1: the first unit has the value `v^i(x)`,
the second one is worth nothing. -/
def demandValues (α : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) (k : Fin 2) : ℝ :=
  if (k : ℕ) = 0 then (![x 0 + α * x 1, x 1, x 2] : Fin 3 → ℝ) i else 0

/-- The strategies when bidders 2 and 3 drop out at their values and bidder 1 follows `σ`. -/
def example181Strategies (σ : ClockStrategy (Fin 3) 2) (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Fin 3 → ClockStrategy (Fin 3) 2 :=
  ![σ, constStrategy (unitDemand 2 y hy), constStrategy (unitDemand 2 z hz)]

/-- Total welfare with unit demand. -/
theorem allocWelfare_demandValues (α : ℝ) (x : Fin 3 → ℝ) (q : Fin 3 → ℕ) :
    allocWelfare (demandValues α x) q = (if 0 < q 0 then x 0 + α * x 1 else 0) +
      (if 0 < q 1 then x 1 else 0) + if 0 < q 2 then x 2 else 0 := by
  simp [allocWelfare, totalValue, demandValues, Fin.sum_univ_three]

/-- Below the price at which the drop-out plans of bidders 2 and 3 differ, two auctions with the
same strategy of bidder 1 have the same history. -/
theorem example181_path {σ : ClockStrategy (Fin 3) 2} {y z y' z' m : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : 0 ≤ y') (hz' : 0 ≤ z') (h1 : m ≤ y) (h2 : m ≤ z) (h1' : m ≤ y') (h2' : m ≤ z') {T : ℕ}
    (hT : (ascendingPath (example181Strategies σ y z hy hz) T).price < m) :
    ∀ t ≤ T, ascendingPath (example181Strategies σ y' z' hy' hz') t =
      ascendingPath (example181Strategies σ y z hy hz) t := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    simp only [ascendingPath] at ih hT ⊢
    rw [clockPath_succ, clockPath_succ, ih]
    refine clockStep_congr (m := m) (fun c _ => ?_) ?_
    · obtain ⟨j, k⟩ := c
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hj with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hk with rfl | rfl
        · exact Or.inr ⟨h1.trans (le_max_right _ _), h1'.trans (le_max_right _ _)⟩
        · exact Or.inl rfl
      · rcases hk with rfl | rfl
        · exact Or.inr ⟨h2.trans (le_max_right _ _), h2'.trans (le_max_right _ _)⟩
        · exact Or.inl rfl
    · refine lt_of_le_of_lt ?_ hT
      exact clockPath_price_mono _ _ ht

/-- If bidders 2 and 3 drop out at the same price `m > 0` and bidder 1 never wins, then the auction
ends at a price below `m`: bidder 1 drops out strictly before the others. -/
theorem example181_end {σ : ClockStrategy (Fin 3) 2} {m : ℝ} (hm : 0 < m)
    (h : ∀ S ∈ ascendingSales (example181Strategies σ m m hm.le hm.le), units S 0 = 0) :
    endPrice (example181Strategies σ m m hm.le hm.le) < m := by
  set τ := example181Strategies σ m m hm.le hm.le with hτ
  by_contra hge
  rw [not_lt] at hge
  set T := ascendingEnd τ with hT
  have hT0 : 0 < T := zero_lt_ascendingEnd two_pos τ
  have hnot : ∀ S ∈ ascendingSales τ, ∀ k, ((0 : Fin 3), k) ∉ S := by
    intro S hS k hk
    have := h S hS
    rw [units, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this hk rfl
  have hplan : ∀ s, ∀ c ∈ {c : Fin 3 × Fin 2 | c.1 ≠ 0},
      ascendingPlan τ s c = if (c.2 : ℕ) = 0 then m else 0 := by
    rintro s ⟨j, k⟩ hj
    have hj : j = 1 ∨ j = 2 := by
      have : j ≠ 0 := hj
      omega
    rcases hj with rfl | rfl <;> rfl
  have hc := fun t => clockPath_const (plan := ascendingPlan τ) (s₀ := clockStart (Fin 3) 2 0)
    hplan (fun c _ => ite_nonneg hm.le le_rfl)
    (fun c _ => by rw [openClaims_start]; exact Finset.mem_univ c) t
  -- the claims for a second unit of bidders 2 and 3 are closed by the first event
  have hfirst : ∀ j : Fin 3, j ≠ 0 → (j, (1 : Fin 2)) ∉ openClaims (ascendingPath τ 1) := by
    intro j hj hmem
    have h1 := (mem_openClaims_step (ascendingPlan τ)).1 hmem
    have h2 : closingPlan (ascendingPlan τ) (clockStart (Fin 3) 2 0) (j, 1) = 0 := by
      rw [closingPlan, hplan _ _ hj]
      simp [clockStart]
    have h3 := nextPrice_le (ascendingPlan τ) h1.1
    have h4 := price_le_nextPrice (ascendingPlan τ) (clockStart (Fin 3) 2 0)
    refine h1.2 ?_
    change closingPlan (ascendingPlan τ) (clockStart (Fin 3) 2 0) (j, 1) = _
    change nextPrice (ascendingPlan τ) (clockStart (Fin 3) 2 0) ≤
      closingPlan (ascendingPlan τ) (clockStart (Fin 3) 2 0) (j, 1) at h3
    rw [h2] at h3 ⊢
    exact le_antisymm h4 h3
  have hT1 : 1 ≤ T - 1 := by
    by_contra hlt
    have hT1 : T = 1 := by omega
    have h1 : (ascendingPath τ 1).price ≤ 0 := by
      have h2 := nextPrice_le (ascendingPlan τ) (s := clockStart (Fin 3) 2 0) (c := (1, 1))
        (by rw [openClaims_start]; exact Finset.mem_univ _)
      rw [closingPlan, hplan _ _ (by decide)] at h2
      refine h2.trans ?_
      simp [clockStart]
    have h2 : m ≤ (ascendingPath τ T).price := hge
    rw [hT1] at h2
    linarith
  have hprev : ∀ j : Fin 3, j ≠ 0 → (j, (1 : Fin 2)) ∉ openClaims (ascendingPath τ (T - 1)) :=
    fun j hj hmem => hfirst j hj
      (openClaims_path_anti (ascendingPlan τ) (clockStart (Fin 3) 2 0) hT1 hmem)
  have hcard : 2 < (openClaims (ascendingPath τ (T - 1))).card :=
    lt_card_of_lt_stopRound (ascendingPlan τ) (clockStart (Fin 3) 2 0) (Nat.sub_lt hT0 Nat.one_pos)
  -- bidder 1 still has an open claim before the last event
  obtain ⟨k, hk⟩ : ∃ k, ((0 : Fin 3), k) ∈ openClaims (ascendingPath τ (T - 1)) := by
    by_contra hn
    push Not at hn
    have hsub : openClaims (ascendingPath τ (T - 1)) ⊆ {(1, 0), (2, 0)} := by
      rintro ⟨j, k⟩ hjk
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hj with rfl | rfl | rfl
      · exact absurd hjk (hn k)
      · rcases hk with rfl | rfl
        · simp
        · exact absurd hjk (hprev 1 (by decide))
      · rcases hk with rfl | rfl
        · simp
        · exact absurd hjk (hprev 2 (by decide))
    have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  have hend : T - 1 + 1 = T := by omega
  -- all claims are closed by the last event
  have hempty : ∀ j : Fin 3, j ≠ 0 → (j, (0 : Fin 2)) ∉ openClaims (ascendingPath τ T) := by
    intro j hj hmem
    rw [← hend] at hmem
    have h1 := (mem_openClaims_step (ascendingPlan τ)).1 hmem
    have h2 := (hc (T - 1)).1 (j, 0) hj h1.1
    have h3 := nextPrice_le (ascendingPlan τ) h1.1
    have h4 : closingPlan (ascendingPlan τ) (ascendingPath τ (T - 1)) (j, 0) = m := by
      rw [closingPlan, hplan _ _ hj]
      exact max_eq_right h2
    have h5 : m ≤ nextPrice (ascendingPlan τ) (ascendingPath τ (T - 1)) := by
      have : (ascendingPath τ (T - 1 + 1)).price = endPrice τ := by rw [hend]; rfl
      exact hge.trans_eq this.symm
    exact h1.2 (h4.trans (le_antisymm h5 (h3.trans_eq h4)))
  obtain ⟨S₀, hS₀⟩ := ascendingSales_nonempty two_pos τ
  have hlast : openClaims (ascendingPath τ T) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.2 ?_
    rintro ⟨j, k⟩ hjk
    have hk : k = 0 ∨ k = 1 := by omega
    by_cases hj : j = 0
    · subst hj
      exact hnot S₀ hS₀ k ((mem_ascendingSales.1 hS₀).2.1 hjk)
    · rcases hk with rfl | rfl
      · exact hempty j hj hjk
      · exact hprev j hj (openClaims_path_anti (ascendingPlan τ) (clockStart (Fin 3) 2 0)
          (Nat.sub_le T 1) hjk)
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq (n := 2)
    (Finset.singleton_subset_iff.2 hk) (by simp) hcard.le
  refine hnot S (mem_ascendingSales.2 ⟨hS3, ?_, hS2⟩) k (hS1 (Finset.mem_singleton_self _))
  rw [← hT, hlast]
  exact Finset.empty_subset S

/-- **Example 18.1** (Krishna, pp. 258-259), for all strategies of bidder 1. Two units are sold in
an Ausubel auction to three bidders with unit demand and the values `x^1 + α x^2`, `x^2` and `x^3`.
Bidders 2 and 3, who have private values, drop out at their values. Then whatever strategy bidder 1
follows with the signal `x^1 = 0`, even one that depends on the history, there are signals `x^2` and
`x^3` in `[0, 1]` such that the auction may end with an inefficient allocation. So the auction has
no efficient equilibrium in which bidders 2 and 3 do what is optimal for them. -/
theorem example_18_1 {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (σ : ClockStrategy (Fin 3) 2) :
    ∃ y z : ℝ, ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, ∃ hz : z ∈ Set.Icc (0 : ℝ) 1,
      ∃ S ∈ ascendingSales (example181Strategies σ y z hy.1 hz.1),
        ¬ IsEfficientAlloc (demandValues α ![0, y, z]) (units S) := by
  by_contra hcon
  push Not at hcon
  have hm : 0 < α / 4 := by positivity
  have hmI : α / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨hm.le, by linarith⟩
  have hzI : α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- with `x² = x³ = α/4` bidder 1 must not win
  have hB : ∀ S ∈ ascendingSales (example181Strategies σ (α / 4) (α / 4) hm.le hm.le),
      units S 0 = 0 := by
    intro S hS
    have heff := hcon _ _ hmI hmI S hS
    have h1 := heff.opt ![0, 1, 1] (by simp [Fin.sum_univ_three])
    have h2 := heff.sum_eq
    rw [Fin.sum_univ_three] at h2
    rw [allocWelfare_demandValues, allocWelfare_demandValues] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lt_self_iff_false,
      zero_lt_one, ↓reduceIte, zero_add] at h1
    by_contra hne
    have h0 : 0 < units S 0 := Nat.pos_of_ne_zero hne
    have h3 : units S 1 = 0 ∨ units S 2 = 0 := by omega
    have h4 : α * (α / 4) < α / 4 := by nlinarith
    rcases h3 with h3 | h3 <;> simp only [h0, h3, ↓reduceIte, lt_self_iff_false] at h1 <;>
      split_ifs at h1 <;> linarith
  -- with `x² = 1`, `x³ = α/2` bidder 1 must win
  have hA : ∀ S ∈ ascendingSales (example181Strategies σ 1 (α / 2) h1I.1 hzI.1),
      units S 0 ≠ 0 := by
    intro S hS hzero
    have heff := hcon _ _ h1I hzI S hS
    have h1 := heff.opt ![1, 1, 0] (by simp [Fin.sum_univ_three])
    rw [allocWelfare_demandValues, allocWelfare_demandValues] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lt_self_iff_false,
      zero_lt_one, ↓reduceIte, zero_add, hzero] at h1
    split_ifs at h1 <;> linarith
  -- but the two auctions have the same history
  have hend := example181_end hm hB
  set τ := example181Strategies σ (α / 4) (α / 4) hm.le hm.le with hτ
  set τ' := example181Strategies σ 1 (α / 2) h1I.1 hzI.1 with hτ'
  have hpath := example181_path hm.le hm.le h1I.1 hzI.1 le_rfl le_rfl hmI.2
    (by linarith : α / 4 ≤ α / 2) hend
  have hT0 : 0 < ascendingEnd τ := zero_lt_ascendingEnd two_pos τ
  have hT : ascendingEnd τ - 1 + 1 = ascendingEnd τ := by omega
  have hsame : ascendingEnd τ' = ascendingEnd τ := by
    rw [← hT]
    refine stopRound_eq _ _ ?_ ?_
    · have h1 := lt_card_of_lt_stopRound (ascendingPlan τ) (clockStart (Fin 3) 2 0)
        (Nat.sub_lt hT0 Nat.one_pos)
      have h2 := hpath (ascendingEnd τ - 1) (Nat.sub_le _ _)
      unfold ascendingPath at h2
      rw [h2]
      exact h1
    · have h1 := stopRound_spec (ascendingPlan τ) (clockStart (Fin 3) 2 0) 2
      have h2 := hpath (ascendingEnd τ) le_rfl
      unfold ascendingPath at h2
      rw [hT, h2]
      exact h1
  obtain ⟨S, hS⟩ := ascendingSales_nonempty two_pos τ
  refine hA S ?_ (hB S hS)
  rw [mem_ascendingSales] at hS ⊢
  rw [hsame, hpath _ le_rfl, hpath _ (Nat.sub_le _ _)]
  exact hS

/-- **Example 18.1** (Krishna, p. 259) as in the book: each bidder decides only when to drop out,
bidders 2 and 3 do so at their values, and bidder 1 at the price `β(x^1)`. For every function `β`,
whether increasing and continuous or not, the allocation is inefficient at some signals. -/
theorem example_18_1_dropout {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (β : ℝ → ℝ) (hβ : ∀ t, 0 ≤ β t) :
    ∃ x : Fin 3 → ℝ, ∃ hx : x ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
      ∃ S ∈ ascendingSales (example181Strategies (constStrategy (unitDemand 2 (β (x 0)) (hβ _)))
        (x 1) (x 2) (hx.1 1) (hx.1 2)),
          ¬ IsEfficientAlloc (demandValues α x) (units S) := by
  obtain ⟨y, z, hy, hz, S, hS, h⟩ :=
    example_18_1 hα hα1 (constStrategy (unitDemand 2 (β 0) (hβ 0)))
  refine ⟨![0, y, z], ⟨fun j => ?_, fun j => ?_⟩, S, hS, h⟩
  · fin_cases j
    exacts [le_rfl, hy.1, hz.1]
  · fin_cases j
    exacts [zero_le_one, hy.2, hz.2]

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two values of one multidimensional signal

Krishna, *Auction Theory*, §18.2.1, pp. 262-263: the calculus behind Proposition 18.3. A signal is a
vector in `ℝ^L`; the signals of the other buyers are fixed.

* `HasSignalGradient f a x`: the function `f` of the signal is differentiable at `x`, and `a` is the
  vector of its partial derivatives.
* `exists_direction`: unless `a = 0` or `b = c a` with `c ≤ 1`, there is a direction in which both
  functions increase, and the one with the gradient `b` faster.
* `gradient_weak_iff`, `gradient_strict_iff`: the weak and the strict form of (18.4), required for
  all directions, in terms of the gradients.
* `exists_reversal`: Figure 18.3. If the values of all rivals who tie with buyer `i` increase faster
  in some direction in which `i`'s value increases, then there are signals `y` and `z` near `x`
  such that `i` has the only highest value at `y` and not a highest value at `z`, but `i`'s value is
  higher at `z`.
-/

namespace Krishna.MultipleInterdependent

variable {L : ℕ}

/-- The linear form `t ↦ a · t`. -/
noncomputable def gradientForm (a : Fin L → ℝ) : (Fin L → ℝ) →L[ℝ] ℝ :=
  ∑ l, a l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) l

theorem gradientForm_apply (a t : Fin L → ℝ) : gradientForm a t = a ⬝ᵥ t := by
  simp [gradientForm, dotProduct]

/-- `f` is differentiable at `x`, and `a` is its gradient, the vector of the partial derivatives. -/
def HasSignalGradient (f : (Fin L → ℝ) → ℝ) (a x : Fin L → ℝ) : Prop :=
  HasFDerivAt f (gradientForm a) x

/-- The components of the gradient are the partial derivatives. -/
theorem HasSignalGradient.partial_deriv {f : (Fin L → ℝ) → ℝ} {a x : Fin L → ℝ}
    (h : HasSignalGradient f a x) (l : Fin L) :
    HasDerivAt (fun s => f (Function.update x l s)) (a l) (x l) := by
  have h1 := hasDerivAt_update x l (x l)
  have h2 : HasFDerivAt f (gradientForm a) (Function.update x l (x l)) := by
    rwa [Function.update_eq_self]
  have h3 := h2.comp_hasDerivAt (x l) h1
  have h4 : gradientForm a (Pi.single l 1) = a l := by
    rw [gradientForm_apply, dotProduct_single_one]
  rwa [h4] at h3

/-! ### Directions -/

/-- If `a ≠ 0` and `b` is not a multiple `c a` with `c ≤ 1`, there is a direction `t` with
`0 < a · t < b · t`. -/
theorem exists_direction {a b : Fin L → ℝ} (h0 : a ≠ 0) (h : ∀ c : ℝ, c ≤ 1 → b ≠ c • a) :
    ∃ t : Fin L → ℝ, 0 < a ⬝ᵥ t ∧ a ⬝ᵥ t < b ⬝ᵥ t := by
  -- a direction with `a · t₀ = 1`
  have hpos : 0 < a ⬝ᵥ a := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)) fun h1 => h0 ?_
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).1 h1.symm i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this
  obtain ⟨t₀, h1⟩ : ∃ t₀ : Fin L → ℝ, a ⬝ᵥ t₀ = 1 :=
    ⟨(a ⬝ᵥ a)⁻¹ • a, by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩
  set c := b ⬝ᵥ t₀ with hc
  by_cases hpar : b = c • a
  · refine ⟨t₀, by rw [h1]; exact one_pos, ?_⟩
    rw [h1]
    by_contra hle
    exact h c (not_lt.1 hle) hpar
  · -- a direction orthogonal to `a` but not to `b`
    obtain ⟨l, hl⟩ : ∃ l, b l ≠ (c • a) l := by
      by_contra hn
      push Not at hn
      exact hpar (funext hn)
    set n : Fin L → ℝ := Pi.single l 1 - a l • t₀ with hn
    have hna : a ⬝ᵥ n = 0 := by
      rw [hn, dotProduct_sub, dotProduct_single_one, dotProduct_smul, h1]; simp
    have hnb : b ⬝ᵥ n ≠ 0 := by
      rw [hn, dotProduct_sub, dotProduct_single_one, dotProduct_smul, ← hc, sub_ne_zero]
      simpa [mul_comm] using hl
    refine ⟨t₀ + ((2 - c) / (b ⬝ᵥ n)) • n, ?_, ?_⟩
    · rw [dotProduct_add, dotProduct_smul, hna, h1]; simp
    · rw [dotProduct_add, dotProduct_smul, hna, h1, dotProduct_add, dotProduct_smul, ← hc,
        smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hnb]
      norm_num

/-- **The weak form of (18.4)** (Krishna, p. 263): `a · t ≥ b · t` for all directions `t` with
`a · t > 0` if and only if `a = 0` or `b = c a` with `c ≤ 1`. -/
theorem gradient_weak_iff (a b : Fin L → ℝ) :
    (∀ t, 0 < a ⬝ᵥ t → b ⬝ᵥ t ≤ a ⬝ᵥ t) ↔ a = 0 ∨ ∃ c : ℝ, c ≤ 1 ∧ b = c • a := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨t, h1, h2⟩ := exists_direction hn.1 hn.2
    exact absurd (h t h1) (not_le.2 h2)
  · rintro (rfl | ⟨c, hc, rfl⟩) t ht
    · simp at ht
    · rw [smul_dotProduct, smul_eq_mul]
      nlinarith

/-- **The strict form of (18.4)** (Krishna, p. 263): `a · t > b · t` for all directions `t` with
`a · t > 0` if and only if `a = 0` or `b = c a` with `c < 1`. -/
theorem gradient_strict_iff (a b : Fin L → ℝ) :
    (∀ t, 0 < a ⬝ᵥ t → b ⬝ᵥ t < a ⬝ᵥ t) ↔ a = 0 ∨ ∃ c : ℝ, c < 1 ∧ b = c • a := by
  constructor
  · intro h
    rcases (gradient_weak_iff a b).1 fun t ht => (h t ht).le with h0 | ⟨c, hc, hb⟩
    · exact Or.inl h0
    · by_cases ha : a = 0
      · exact Or.inl ha
      · refine Or.inr ⟨c, lt_of_le_of_ne hc fun h1 => ?_, hb⟩
        have hpos : 0 < a ⬝ᵥ a := by
          refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)) fun h2 =>
            ha ?_
          funext i
          exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
            fun i _ => mul_self_nonneg (a i)).1 h2.symm i (Finset.mem_univ i))
        have := h a hpos
        rw [hb, h1, one_smul] at this
        exact lt_irrefl _ this
  · rintro (rfl | ⟨c, hc, rfl⟩) t ht
    · simp at ht
    · rw [smul_dotProduct, smul_eq_mul]
      nlinarith

/-! ### Signals near a tie -/

/-- A function increases in a direction in which its gradient is positive, and decreases in the
opposite direction. -/
theorem HasSignalGradient.increases {f : (Fin L → ℝ) → ℝ} {a x : Fin L → ℝ}
    (h : HasSignalGradient f a x) {t : Fin L → ℝ} (ht : 0 < a ⬝ᵥ t) :
    ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), f x < f (x + e • t) ∧ f (x - e • t) < f x := by
  have h1 : HasDerivAt (fun e : ℝ => x + e • t) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add x
  have h2 : HasDerivAt (fun e : ℝ => f (x + e • t)) (a ⬝ᵥ t) 0 := by
    have h3 : HasFDerivAt f (gradientForm a) (x + (0 : ℝ) • t) := by
      rw [zero_smul, add_zero]
      exact h
    have := h3.comp_hasDerivAt 0 h1
    rwa [gradientForm_apply] at this
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually_const_lt ht
  rw [eventually_nhdsWithin_iff] at h3
  have h4 : ∀ᶠ e : ℝ in nhds 0, -e ∈ ({0}ᶜ : Set ℝ) →
      0 < slope (fun e : ℝ => f (x + e • t)) 0 (-e) := by
    have hneg : Filter.Tendsto (fun e : ℝ => -e) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact hneg.eventually h3
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h3, h4] with e he he' hpos
  have hpos : 0 < e := hpos
  constructor
  · have := he hpos.ne'
    rw [slope_def_field] at this
    simp only [zero_smul, add_zero, sub_zero] at this
    have h5 := (div_pos_iff_of_pos_right hpos).1 this
    linarith
  · have := he' (neg_ne_zero.2 hpos.ne')
    rw [slope_def_field] at this
    simp only [zero_smul, add_zero, sub_zero, neg_smul, ← sub_eq_add_neg] at this
    rcases div_pos_iff.1 this with h5 | h5 <;> linarith

/-- **Figure 18.3** (Krishna, p. 262), for any number of rivals. `f` is the value of buyer `i` as a
function of the own signal, and `g k` are the values of the others. At `x` some of them, those in
`T`, tie with `i`; the others are lower and continuous. If in the direction `t` the value of `i`
increases, and those of all `k ∈ T` increase faster, then every neighbourhood `D` of `x` contains
signals `y` and `z` such that `i` has the only highest value at `y`, does not have a highest value
at `z`, and yet values the object more at `z`. -/
theorem exists_reversal {κ : Type*} [Finite κ] {f : (Fin L → ℝ) → ℝ} {g : κ → (Fin L → ℝ) → ℝ}
    {a x : Fin L → ℝ} {b : κ → Fin L → ℝ} {T : Set κ} (hT : T.Nonempty)
    (hf : HasSignalGradient f a x) (hg : ∀ k ∈ T, HasSignalGradient (g k) (b k) x ∧ g k x = f x)
    (hlow : ∀ k, k ∉ T → ContinuousAt (g k) x ∧ g k x < f x) {t : Fin L → ℝ}
    (ht : 0 < a ⬝ᵥ t) (ht' : ∀ k ∈ T, a ⬝ᵥ t < b k ⬝ᵥ t) {D : Set (Fin L → ℝ)}
    (hD : D ∈ nhds x) :
    ∃ y ∈ D, ∃ z ∈ D, (∀ k, g k y < f y) ∧ (∃ k, f z < g k z) ∧ f y < f z := by
  have hline : Filter.Tendsto (fun e : ℝ => x + e • t) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun e : ℝ => x + e • t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hline' : Filter.Tendsto (fun e : ℝ => x - e • t) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun e : ℝ => x - e • t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hall : ∀ k, ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
      g k (x - e • t) < f (x - e • t) ∧ (k ∈ T → f (x + e • t) < g k (x + e • t)) := by
    intro k
    by_cases hk : k ∈ T
    · have hd : HasSignalGradient (fun w => g k w - f w) (b k - a) x := by
        refine ((hg k hk).1.fun_sub hf).congr_fderiv ?_
        ext w
        simp [gradientForm_apply, sub_dotProduct]
      have h1 := hd.increases (t := t) (by rw [sub_dotProduct]; exact sub_pos.2 (ht' k hk))
      filter_upwards [h1] with e he
      rw [(hg k hk).2, sub_self] at he
      exact ⟨sub_neg.1 he.2, fun _ => sub_pos.1 he.1⟩
    · have h1 := (hlow k hk).1.eventually_lt hf.continuousAt (hlow k hk).2
      filter_upwards [hline'.eventually h1] with e he
      exact ⟨he, fun h => absurd h hk⟩
  obtain ⟨e, h1, h2, h3, h4⟩ := ((hf.increases ht).and ((hline.eventually hD).and
    ((hline'.eventually hD).and (Filter.eventually_all.2 hall)))).exists
  obtain ⟨k, hk⟩ := hT
  exact ⟨x - e • t, h3, x + e • t, h2, fun k => (h4 k).1, ⟨k, (h4 k).2 hk⟩, h1.2.trans h1.1⟩

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Proposition 18.3: efficiency with multidimensional signals

Krishna, *Auction Theory*, §18.2.1, pp. 261-263. One object is for sale. The signal of buyer `i` is
a vector in a set `D i ⊆ ℝ^L`, and values depend on all signals. Mechanisms, ex post equilibria and
efficient rules are those of Chapter 10; ties may be broken in any way, and also at random.

* `claim_18_monotone`: in an ex post equilibrium of any mechanism, if a change of the own signal
  raises a buyer's value, it does not lower the probability of getting the object.
* `equation_18_4`: the necessary condition in terms of directions, for a tie of any number of
  buyers. In every direction in which the value of `i` increases, the value of *some* rival who ties
  with `i` does not increase faster.
* `proposition_18_3`: if exactly two buyers tie, the gradient of the rival's value is a multiple
  `c a`, `c ≤ 1`, of the gradient `a` of the own value, or `a = 0`.
* `proposition_18_3_impossible`: so there is no efficient mechanism if the level curves cross.
* `claim_18_non_generic`: any efficient situation of this kind with `a ≠ 0` and `L ≥ 2` is destroyed
  by an arbitrarily small linear perturbation of the rival's value.
* `claim_18_statistic`: if every buyer's signals matter only through a one-dimensional statistic and
  the single crossing condition holds for the statistics, there is an efficient mechanism.

As printed, Proposition 18.3 requires *equal* gradients. This is refuted in the module
`EqualGradients`.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

variable {ι : Type*} {L : ℕ}

/-! ### Monotonicity in values -/

/-- **p. 262** (Krishna): "ex post incentive compatible mechanisms must be monotonic in values: an
increase in the value resulting from a change in his own signal must increase the chances that a
buyer wins". Here signals are elements of any sets, the mechanism is arbitrary, and efficiency is
not assumed. The chances cannot decrease; they may stay the same. -/
theorem claim_18_monotone [DecidableEq ι] {X B : ι → Type*} {Γ : Mechanism B}
    {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i} (h : IsExPostEq Γ v β) (i : ι) (x : ∀ j, X j)
    (y z : X i) (hv : v i (Function.update x i y) < v i (Function.update x i z)) :
    Γ.alloc (playAt β (Function.update x i y)) i ≤
      Γ.alloc (playAt β (Function.update x i z)) i := by
  have h1 := h (Function.update x i y) i (β i z)
  have h2 := h (Function.update x i z) i (β i y)
  rw [← playAt_update_signal, Function.update_idem] at h1 h2
  simp only [outcomePayoff] at h1 h2
  nlinarith

/-- **p. 261** (Krishna): if buyer `i` is pivotal at `x^{-i}` with the signals `y` and `z`, then
`v^i(y, x^{-i}) ≥ M^i(y, x^{-i}) - M^i(z, x^{-i}) ≥ v^i(z, x^{-i})`. This is (10.1), which holds for
signals in arbitrary sets. -/
theorem claim_18_pivotal [Fintype ι] [DecidableEq ι] {X B : ι → Type*} {Γ : Mechanism B}
    {v : ι → (∀ j, X j) → ℝ} {β : ∀ i, X i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i : ι} {x : ∀ j, X j} {y z : X i}
    (hp : IsPivotal v i x y z) :
    v i (Function.update x i z) ≤ Γ.pay (playAt β (Function.update x i y)) i -
        Γ.pay (playAt β (Function.update x i z)) i ∧
      Γ.pay (playAt β (Function.update x i y)) i - Γ.pay (playAt β (Function.update x i z)) i ≤
        v i (Function.update x i y) ∧
      v i (Function.update x i z) ≤ v i (Function.update x i y) :=
  have h1 := equation_10_1 h he hp
  ⟨h1.1, h1.2, h1.1.trans h1.2⟩

/-! ### Gradients with respect to the own signal -/

variable [DecidableEq ι] {D : ι → Set (Fin L → ℝ)}

/-- `∇w(x^i, x^{-i}) = a`: as a function of the signal vector of buyer `i`, `w` is differentiable at
`x^i`, and `a` is the vector of the `L` partial derivatives (Krishna, p. 263). -/
def OwnGradient (w : (∀ j, D j) → ℝ) (i : ι) (x : ∀ j, D j) (a : Fin L → ℝ) : Prop :=
  ∃ f : (Fin L → ℝ) → ℝ, (∀ z : D i, w (Function.update x i z) = f z) ∧
    HasSignalGradient f a (x i)

/-- As a function of the signal vector of buyer `i`, `w` is continuous at `x^i`. -/
def OwnContinuous (w : (∀ j, D j) → ℝ) (i : ι) (x : ∀ j, D j) : Prop :=
  ∃ f : (Fin L → ℝ) → ℝ, (∀ z : D i, w (Function.update x i z) = f z) ∧ ContinuousAt f (x i)

variable [Fintype ι]

/-- **(18.4)** (Krishna, p. 263), corrected and for any number of tied buyers. Suppose that a
mechanism has an efficient ex post equilibrium. At the signals `x` buyer `i` and the buyers in `T`
have the same value and all others a lower one, `x^i` is an interior signal, and the values are
differentiable in `x^i`, with the gradients `a` for `i` and `b k` for `k ∈ T`; the lower values need
only be continuous. Then for every direction `t` with `a · t > 0` there is a `k ∈ T` with
`b k · t ≤ a · t`. -/
theorem equation_18_4 {B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, D j) → ℝ}
    {β : ∀ i, D i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i : ι} {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {T : Set ι} (hiT : i ∉ T) (hT : T.Nonempty)
    {a : Fin L → ℝ} {b : ι → Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : ∀ k ∈ T, OwnGradient (v k) i x (b k) ∧ v k x = v i x)
    (hlow : ∀ k, k ≠ i → k ∉ T → OwnContinuous (v k) i x ∧ v k x < v i x) (t : Fin L → ℝ)
    (ht : 0 < a ⬝ᵥ t) : ∃ k ∈ T, b k ⬝ᵥ t ≤ a ⬝ᵥ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hfa⟩ := ha
  have hself : ∀ w : (∀ j, D j) → ℝ, ∀ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, w (Function.update x i z) = g z) → g (x i) = w x := fun w g hg => by
    rw [← hg (x i), Function.update_eq_self]
  -- the values of the others as functions of the signal of `i`
  have hg : ∀ k : {k // k ≠ i}, ∃ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, v k (Function.update x i z) = g z) ∧
        ((k : ι) ∈ T → HasSignalGradient g (b k) (x i)) ∧ ((k : ι) ∉ T → ContinuousAt g (x i)) := by
    intro k
    by_cases hk : (k : ι) ∈ T
    · obtain ⟨g, h1, h2⟩ := (hb k hk).1
      exact ⟨g, h1, fun _ => h2, fun h => absurd hk h⟩
    · obtain ⟨g, h1, h2⟩ := (hlow k k.2 hk).1
      exact ⟨g, h1, fun h => absurd h hk, fun _ => h2⟩
  choose g hg1 hg2 hg3 using hg
  obtain ⟨k₀, hk₀⟩ := hT
  obtain ⟨y, hy, z, hz, h1, ⟨k, h2⟩, h3⟩ := exists_reversal (g := g) (b := fun k => b k)
    (T := {k | (k : ι) ∈ T}) ⟨⟨k₀, fun h => hiT (h ▸ hk₀)⟩, hk₀⟩ hfa
    (fun k hk => ⟨hg2 k hk, by rw [hself _ _ (hg1 k), hself _ _ hf]; exact (hb k hk).2⟩)
    (fun k hk => ⟨hg3 k hk, by rw [hself _ _ (hg1 k), hself _ _ hf]; exact (hlow k k.2 hk).2⟩)
    ht (fun k hk => hcon k hk) hD
  have hp : IsPivotal v i x ⟨y, hy⟩ ⟨z, hz⟩ := by
    refine ⟨fun k hk => ?_, k, ?_⟩
    · rw [hg1 ⟨k, hk⟩, hf]
      exact h1 ⟨k, hk⟩
    · rw [hg1 k, hf]
      exact h2
  have h4 := (claim_18_pivotal h he hp).2.2
  rw [hf, hf] at h4
  exact absurd h3 (not_lt.2 h4)

/-- **Proposition 18.3** (Krishna, pp. 262-263), corrected. Suppose that a mechanism, direct or not,
has an efficient ex post equilibrium. Let `x` be signals, with `x^i` interior, at which the values
of buyers `i` and `j` are equal and higher than all others, and let `a` and `b` be the gradients of
`v^i` and `v^j` with respect to the signals of `i`. Then the gradients are parallel, with the
smaller one for `j`: `b = c a` for some `c ≤ 1`, or else `a = 0`. The gradients need not be equal,
as the book states. -/
theorem proposition_18_3 {B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, D j) → ℝ}
    {β : ∀ i, D i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i j : ι} (hij : i ≠ j) {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x) :
    a = 0 ∨ ∃ c : ℝ, c ≤ 1 ∧ b = c • a := by
  refine (gradient_weak_iff a b).1 fun t ht => ?_
  obtain ⟨k, -, h1⟩ := equation_18_4 h he hD (T := {j}) (b := fun _ => b)
    (fun h => hij (Set.mem_singleton_iff.1 h)) ⟨j, rfl⟩ ha
    (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact ⟨hb, htie⟩)
    (fun k hki hkj => hlow k hki fun h => hkj (Set.mem_singleton_iff.2 h)) t ht
  exact h1

/-- **Proposition 18.3** with the standing assumption of p. 259 that all signals have a nonnegative
effect on all values: if the own value reacts to the own signal at all, the rival's gradient is
`c a` with `0 ≤ c ≤ 1`. -/
theorem proposition_18_3_nonneg {B : ι → Type*} {Γ : Mechanism B} {v : ι → (∀ j, D j) → ℝ}
    {β : ∀ i, D i → B i} (h : IsExPostEq Γ v β)
    (he : EfficientRule v fun x => Γ.alloc (playAt β x)) {i j : ι} (hij : i ≠ j) {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hne : a ≠ 0) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ b = c • a := by
  obtain h1 | ⟨c, hc, hbc⟩ := proposition_18_3 h he hij hD ha hb htie hlow
  · exact absurd h1 hne
  · refine ⟨c, ?_, hc, hbc⟩
    obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (funext hn)
    have h2 : 0 < a l := lt_of_le_of_ne (ha0 l) (Ne.symm hl)
    have h3 : 0 ≤ c * a l := by
      have := hb0 l
      rw [hbc] at this
      exact this
    exact nonneg_of_mul_nonneg_left h3 h2

/-- **p. 262** (Krishna): "as long as the level curves `v^i = p` and `v^j = p` intersect, efficiency
is impossible". Precisely, if at a tie of `i` and `j` the gradients are linearly independent, then
no mechanism has an efficient ex post equilibrium. -/
theorem proposition_18_3_impossible {v : ι → (∀ j, D j) → ℝ} {i j : ι} (hij : i ≠ j)
    {x : ∀ j, D j} (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ}
    (ha : OwnGradient (v i) i x a) (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x)
    (hind : LinearIndependent ℝ ![a, b]) {B : ι → Type*} (Γ : Mechanism B) (β : ∀ i, D i → B i) :
    ¬ (IsExPostEq Γ v β ∧ EfficientRule v fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  rw [LinearIndependent.pair_iff] at hind
  obtain h1 | ⟨c, -, hbc⟩ := proposition_18_3 h he hij hD ha hb htie hlow
  · exact one_ne_zero (hind 1 0 (by rw [h1]; simp)).1
  · exact one_ne_zero (neg_eq_zero.1 (hind c (-1) (by rw [hbc]; simp)).2)

/-! ### Non-genericity -/

/-- **p. 263** (Krishna): the condition "is nongeneric in the sense that a slight perturbation in
the valuation functions will cause it to be violated". Suppose that buyers `i` and `j` tie at `x`,
that the gradient `a` of `v^i` is nonnegative and not zero, and that there are at least two
dimensions. For every `δ > 0`, however small, one can add `δ (z_l - x_l^i)` to the value of `j`,
where `z` is the signal of `i` and `l` one of any two given dimensions, such that no mechanism has
an efficient ex post equilibrium any more. The tie at `x` remains, and the partial derivatives of
`v^j` do not decrease. -/
theorem claim_18_non_generic {v : ι → (∀ j, D j) → ℝ} {i j : ι} (hij : i ≠ j) {x : ∀ j, D j}
    (hD : D i ∈ nhds (x i : Fin L → ℝ)) {a b : Fin L → ℝ} (ha : OwnGradient (v i) i x a)
    (hb : OwnGradient (v j) i x b) (htie : v j x = v i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v k) i x ∧ v k x < v i x) (ha0 : 0 ≤ a)
    (hne : a ≠ 0) {l m : Fin L} (hlm : l ≠ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n ∈ ({l, m} : Set (Fin L)), ∀ (B : ι → Type*) (Γ : Mechanism B) (β : ∀ i, D i → B i),
      ¬ (IsExPostEq Γ (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) β ∧
        EfficientRule (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n))
            fun x => Γ.alloc (playAt β x)) := by
  -- necessary conditions for the perturbed values
  have key : ∀ n : Fin L, (∃ (B : ι → Type _) (Γ : Mechanism B) (β : ∀ i, D i → B i),
      IsExPostEq Γ (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) β ∧
        EfficientRule (Function.update v j fun r =>
          v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n))
            fun x => Γ.alloc (playAt β x)) → ∃ c : ℝ, b + δ • Pi.single n 1 = c • a := by
    rintro n ⟨B, Γ, β, h, he⟩
    have hvi : Function.update v j (fun r =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) i = v i :=
      Function.update_of_ne hij _ _
    have hvj : Function.update v j (fun r =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) j = fun r =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n) := Function.update_self _ _ _
    have hgrad : OwnGradient (fun r : ∀ j, D j =>
        v j r + δ * ((r i : Fin L → ℝ) n - (x i : Fin L → ℝ) n)) i x (b + δ • Pi.single n 1) := by
      obtain ⟨g, hg1, hg2⟩ := hb
      refine ⟨fun z => g z + δ * (z n - (x i : Fin L → ℝ) n), fun z => ?_, ?_⟩
      · simp only [hg1, Function.update_self]
      · have h1 : HasFDerivAt (fun z : Fin L → ℝ => δ * (z n - (x i : Fin L → ℝ) n))
            (δ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) n)
            (x i : Fin L → ℝ) :=
          ((hasFDerivAt_apply n (x i : Fin L → ℝ)).sub_const _).const_mul δ
        refine (hg2.fun_add h1).congr_fderiv ?_
        ext w
        simp [gradientForm_apply, add_dotProduct, smul_dotProduct]
    have hres := proposition_18_3 (a := a) (b := b + δ • Pi.single n 1) h he hij hD
      (by rw [hvi]; exact ha) (by rw [hvj]; exact hgrad) (by rw [hvi, hvj]; simp [htie])
      (fun k hki hkj => by rw [Function.update_of_ne hkj, hvi]; exact hlow k hki hkj)
    obtain h1 | ⟨c, -, hc⟩ := hres
    · exact absurd h1 hne
    · exact ⟨c, hc⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := key l (hcon l (by simp))
  obtain ⟨c', hc'⟩ := key m (hcon m (by simp))
  -- then `a` would have components of opposite signs
  have h1 := congrFun hc l
  have h2 := congrFun hc m
  have h3 := congrFun hc' l
  have h4 := congrFun hc' m
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne hlm, Pi.single_eq_of_ne hlm.symm, mul_zero, add_zero] at h1 h2 h3 h4
  have h5 : δ = (c - c') * a l := by linarith
  have h6 : δ = (c' - c) * a m := by linarith
  have h7 := ha0 l
  have h8 := ha0 m
  simp only [Pi.zero_apply] at h7 h8
  rcases le_total c c' with hle | hle
  · have := mul_nonneg (sub_nonneg.2 hle) h7
    linarith
  · have := mul_nonneg (sub_nonneg.2 hle) h8
    linarith

/-! ### One-dimensional statistics -/

omit [DecidableEq ι] in
/-- **p. 263** (Krishna): "the one exception occurs when buyer `i`'s signals affect all buyers'
values in the same manner so the relevant information can effectively be reduced to a
one-dimensional variable". Suppose that the signal `x^i`, in any set, matters only through the
number `τ_i(x^i)` in `[0, ω_i]`, and that the values as functions of these numbers satisfy the
single crossing condition. Then the direct mechanism that computes the numbers and applies the
generalized VCG mechanism of Chapter 10 has truth-telling as an efficient ex post equilibrium. -/
theorem claim_18_statistic [DecidableEq ι] [Nonempty ι] {V : Valuations ι} (hV : V.SingleCrossing)
    {X : ι → Type*} (τ : ∀ i, X i → SignalOf V i) :
    IsExPostEq (directOf (generalizedVCG V) τ) (fun i x => valueOf V i (playAt τ x)) (truthful X) ∧
      EfficientRule (fun i x => valueOf V i (playAt τ x))
        (directOf (generalizedVCG V) τ).alloc := by
  obtain ⟨h1, h2⟩ := proposition_10_1 hV
  refine ⟨fun x i z => ?_, fun x => h2 (playAt τ x)⟩
  have := h1 (playAt τ x) i (τ i z)
  rw [playAt_truthful, ← playAt_update_signal] at this
  exact this

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Equal gradients are not necessary for efficiency

Krishna, *Auction Theory*, §18.2.1, pp. 262-263. As printed, Proposition 18.3 says that an efficient
direct mechanism with truth-telling as an ex post equilibrium exists only if the gradients of `v^i`
and `v^j` with respect to `x^i` are *equal* wherever `v^i` and `v^j` are equal and maximal.

* `proposition_18_3_printed_false`: two buyers with two-dimensional signals in the unit square and
  the values `v^1 = s_1 + s_2 / 2`, `v^2 = s_1 / 2 + s_2`, where `s_i` is the mean of the two
  signals of buyer `i`. An efficient direct mechanism exists, but at every tie the gradients with
  respect to `x^1` are `(1/2, 1/2)` and `(1/4, 1/4)`.
* `claim_18_three_way_tie`: if three buyers tie, the gradients need not even be parallel. So the
  corrected proposition cannot be extended to such ties.
* `equation_18_4_printed_false`: the strict inequality in (18.4) is not necessary either; with pure
  common values it fails, although always giving the object to buyer 1 is efficient.
* `claim_18_equal_gradients_strict`: the two printed conditions, equal gradients and the strict
  inequality (18.4), exclude each other.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

/-- The unit square `[0, 1]²` of signals for every buyer. -/
abbrev unitSquare {ι : Type*} (_ : ι) : Set (Fin 2 → ℝ) := Set.Icc 0 1

/-- The profile in which every signal is `1/2`. -/
noncomputable def centre {ι : Type*} (i : ι) : unitSquare i :=
  ⟨fun _ => 1 / 2, fun _ => by simp, fun _ => by simp; norm_num⟩

/-- The centre is an interior signal. -/
theorem centre_interior {ι : Type*} (i : ι) :
    unitSquare i ∈ nhds ((centre i : unitSquare i) : Fin 2 → ℝ) := by
  have h : Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) ∈
      nhds ((centre i : unitSquare i) : Fin 2 → ℝ) :=
    set_pi_mem_nhds Set.finite_univ fun _ _ => Icc_mem_nhds (by simp [centre]) (by
      simp only [centre]; norm_num)
  rwa [Set.pi_univ_Icc] at h

/-- The gradient of an affine function `z ↦ a · z + c`. -/
theorem hasSignalGradient_affine {L : ℕ} (a x : Fin L → ℝ) (c : ℝ) :
    HasSignalGradient (fun z => a ⬝ᵥ z + c) a x := by
  have h := ((gradientForm a).hasFDerivAt (x := x)).add_const c
  have he : (fun z => a ⬝ᵥ z + c) = fun z => gradientForm a z + c :=
    funext fun z => by rw [gradientForm_apply]
  rw [he]
  exact h

/-- The mean of the two signals of a buyer. -/
noncomputable def meanSignal (z : Fin 2 → ℝ) : ℝ := (z 0 + z 1) / 2

/-- The values `v^1 = s_1 + s_2 / 2` and `v^2 = s_1 / 2 + s_2`, where `s_i` is the mean of the
signals `x_1^i` and `x_2^i`. -/
noncomputable def meanValue (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  if i = 0 then meanSignal (x 0) + 1 / 2 * meanSignal (x 1)
  else 1 / 2 * meanSignal (x 0) + meanSignal (x 1)

/-- The mean of two signals in `[0, 1]` as a signal of the one-dimensional model. -/
noncomputable def meanStatistic (i : Fin 2) (z : unitSquare i) :
    SignalOf (symmetricLinear (1 / 2) (by norm_num)) i :=
  ⟨meanSignal z, by
    have h0 := z.2.1 0
    have h1 := z.2.1 1
    have h2 := z.2.2 0
    have h3 := z.2.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h2 h3
    constructor
    · unfold meanSignal; linarith
    · change meanSignal z ≤ 1
      unfold meanSignal; linarith⟩

/-- **Proposition 18.3, as printed, is false** (Krishna, pp. 262-263). In the example there are two
buyers with two-dimensional signals in the unit square, and all signals have a positive effect on
all values. There is a direct mechanism in which truth-telling is an efficient ex post equilibrium.
At the interior signals `x` the two values are equal, but the gradients with respect to the signal
of buyer 1 are different: `(1/2, 1/2)` for `v^1` and `(1/4, 1/4)` for `v^2`. -/
theorem proposition_18_3_printed_false :
    ∃ (v : Fin 2 → (∀ j : Fin 2, unitSquare j) → ℝ) (Γ : Mechanism fun j : Fin 2 => unitSquare j),
      IsExPostEq Γ v (truthful _) ∧ EfficientRule v Γ.alloc ∧
      ∃ x : ∀ j : Fin 2, unitSquare j, (∀ j, unitSquare j ∈ nhds (x j : Fin 2 → ℝ)) ∧
        v 0 x = v 1 x ∧ OwnGradient (v 0) 0 x (fun _ => 1 / 2) ∧
          OwnGradient (v 1) 0 x (fun _ => 1 / 4) := by
  obtain ⟨h1, h2⟩ := claim_18_statistic
    (symmetricLinear_singleCrossing (1 / 2) (by norm_num) (by norm_num))
    (X := fun j : Fin 2 => unitSquare j) meanStatistic
  have hv : (fun (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) =>
      valueOf (symmetricLinear (1 / 2) (by norm_num)) i (playAt meanStatistic x)) = meanValue := by
    funext i x
    fin_cases i
    · exact (symmetricLinear_v (1 / 2) _ _).1
    · exact (symmetricLinear_v (1 / 2) _ _).2
  rw [hv] at h1 h2
  refine ⟨meanValue, _, h1, h2, fun j => centre j, fun j => centre_interior j, ?_, ?_, ?_⟩
  · simp only [meanValue, meanSignal, centre, one_ne_zero, ↓reduceIte]; ring
  · refine ⟨fun z => (fun _ => 1 / 2) ⬝ᵥ z + 1 / 4, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp only [meanValue, meanSignal, centre, dotProduct, Fin.sum_univ_two, ↓reduceIte,
      Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    ring
  · refine ⟨fun z => (fun _ => 1 / 4) ⬝ᵥ z + 1 / 2, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp only [meanValue, meanSignal, centre, dotProduct, Fin.sum_univ_two, ↓reduceIte,
      Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    ring

/-! ### Ties of three buyers -/

/-- Three buyers whose values depend on the signals of buyer 1 only: `v^1 = (x_1^1 + x_2^1)/2`,
`v^2 = x_1^1` and `v^3 = x_2^1`. -/
noncomputable def middleValue (i : Fin 3) (x : ∀ j : Fin 3, unitSquare j) : ℝ :=
  if i = 0 then meanSignal (x 0) else if i = 1 then (x 0 : Fin 2 → ℝ) 0 else (x 0 : Fin 2 → ℝ) 1

open Classical in
/-- The object goes to buyer 2 if `x_1^1 ≥ x_2^1` and to buyer 3 otherwise, for free. -/
noncomputable def middleMechanism : Mechanism fun j : Fin 3 => unitSquare j where
  alloc r i := if i = (if (r 0 : Fin 2 → ℝ) 1 ≤ (r 0 : Fin 2 → ℝ) 0 then 1 else 2) then 1 else 0
  pay _ _ := 0

/-- **Three-way ties** (Krishna, pp. 262-263). In this example truth-telling is an efficient ex post
equilibrium, and at the interior signals `x` the values of all three buyers are equal. But the
gradients with respect to the signal of buyer 1 are `(1/2, 1/2)` for `v^1`, `(1, 0)` for `v^2` and
`(0, 1)` for `v^3`. The first two are linearly independent. Buyer 1 is never the only buyer with the
highest value, so no signal needs to make him win. -/
theorem claim_18_three_way_tie :
    IsExPostEq middleMechanism middleValue (truthful _) ∧
      EfficientRule middleValue middleMechanism.alloc ∧
      (∀ i, middleValue i (fun j => centre j) = 1 / 2) ∧
      OwnGradient (middleValue 0) 0 (fun j => centre j) (fun _ => 1 / 2) ∧
        OwnGradient (middleValue 1) 0 (fun j => centre j) ![1, 0] ∧
        OwnGradient (middleValue 2) 0 (fun j => centre j) ![0, 1] ∧
        LinearIndependent ℝ ![(fun _ => 1 / 2 : Fin 2 → ℝ), ![1, 0]] := by
  refine ⟨fun x i b => ?_, fun x => ⟨⟨fun i => ?_, ?_⟩, fun i hi k => ?_⟩, fun i => ?_, ?_, ?_,
    ?_, ?_⟩
  · -- buyer 1 never wins, and the reports of the others are ignored
    rw [playAt_truthful]
    simp only [outcomePayoff, middleMechanism, sub_zero]
    by_cases hi : i = 0
    · subst hi
      have h : ∀ p : Prop, ∀ [Decidable p], ¬ ((0 : Fin 3) = if p then 1 else 2) := by
        intro p _
        split_ifs <;> decide
      simp only [h, ↓reduceIte, zero_mul, le_refl]
    · rw [Function.update_of_ne (Ne.symm hi)]
  · simp only [middleMechanism]; split_ifs <;> norm_num
  · simp [middleMechanism]
  · have hi' : i = if (x 0 : Fin 2 → ℝ) 1 ≤ (x 0 : Fin 2 → ℝ) 0 then 1 else 2 := by
      by_contra hne
      simp [middleMechanism, hne] at hi
    by_cases h : (x 0 : Fin 2 → ℝ) 1 ≤ (x 0 : Fin 2 → ℝ) 0
    · simp only [h, ↓reduceIte] at hi'
      subst hi'
      fin_cases k <;> simp [middleValue, meanSignal] <;> linarith
    · simp only [h, ↓reduceIte] at hi'
      subst hi'
      fin_cases k <;> simp [middleValue, meanSignal] <;> linarith
  · fin_cases i <;> simp [middleValue, meanSignal, centre]
  · refine ⟨fun z => (fun _ => 1 / 2) ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [middleValue, meanSignal, dotProduct, Fin.sum_univ_two]
    ring
  · refine ⟨fun z => ![1, 0] ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [middleValue, dotProduct, Fin.sum_univ_two]
  · refine ⟨fun z => ![0, 1] ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [middleValue, dotProduct, Fin.sum_univ_two]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, Pi.zero_apply] at h0 h1
    constructor <;> linarith

/-! ### The strict inequality (18.4) -/

/-- **(18.4), as printed, is false** (Krishna, p. 263): "monotonicity now requires that for any such
`t_i`, `∇v^i · t_i > ∇v^j · t_i`". In the example the two buyers have the pure common value
`meanSignal (x 0)`. Buyer 1 always gets the object for free, which is efficient and an ex post
equilibrium. In the direction `t = (1, 1)` both values increase at the same rate. Only the weak
inequality is necessary, see `equation_18_4`. -/
theorem equation_18_4_printed_false :
    ∃ (v : Fin 2 → (∀ j : Fin 2, unitSquare j) → ℝ) (Γ : Mechanism fun j : Fin 2 => unitSquare j),
      IsExPostEq Γ v (truthful _) ∧ EfficientRule v Γ.alloc ∧
      ∃ x : ∀ j : Fin 2, unitSquare j, (∀ j, unitSquare j ∈ nhds (x j : Fin 2 → ℝ)) ∧
        v 0 x = v 1 x ∧ ∃ a b t : Fin 2 → ℝ, OwnGradient (v 0) 0 x a ∧ OwnGradient (v 1) 0 x b ∧
          0 < a ⬝ᵥ t ∧ ¬ b ⬝ᵥ t < a ⬝ᵥ t := by
  have hg : OwnGradient (fun x : ∀ j : Fin 2, unitSquare j => meanSignal (x 0)) 0
      (fun j => centre j) (fun _ => 1 / 2) := by
    refine ⟨fun z => (fun _ => 1 / 2) ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [meanSignal, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨fun _ x => meanSignal (x 0), ⟨fun _ i => if i = 0 then 1 else 0, fun _ _ => 0⟩,
    fun x i b => le_rfl, fun x => ⟨⟨fun i => ?_, by simp⟩, fun i _ k => le_rfl⟩, fun j => centre j,
    fun j => centre_interior j, rfl, _, _, fun _ => 1, hg, hg, ?_, lt_irrefl _⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [dotProduct]

/-- **p. 263** (Krishna): the conclusion of Proposition 18.3 and the condition (18.4) that is said
to be equivalent to it contradict each other. If the gradients are equal and not zero, the strict
inequality (18.4) fails in some direction in which the own value increases. -/
theorem claim_18_equal_gradients_strict {L : ℕ} {a b : Fin L → ℝ} (h : a = b) (ha : a ≠ 0) :
    ∃ t, 0 < a ⬝ᵥ t ∧ ¬ b ⬝ᵥ t < a ⬝ᵥ t := by
  subst h
  by_contra hn
  push Not at hn
  rcases (gradient_strict_iff a a).1 hn with h1 | ⟨c, hc, h1⟩
  · exact ha h1
  · obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (funext hn)
    have h2 := congrFun h1 l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (1 - c) * a l = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact hl h4

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Two examples without efficient mechanisms

Krishna, *Auction Theory*, §18.2.1, pp. 260-261. One object, two buyers, two-dimensional signals.

* `example_18_2`: buyer 1 knows both values, `v^1 = x_1^1` and `v^2 = x_2^1`, and buyer 2 is
  uninformed. No mechanism, with any message sets, has an efficient Bayesian-Nash equilibrium, let
  alone an ex post equilibrium (`example_18_2_exPost`). `example_18_2_payments` and
  `example_18_2_choice` are the steps of the book's argument.
* `example_18_sum`: the unnumbered example of p. 261 with `v^1 = x_1^1 + x_2^1` and
  `v^2 = x_1^2 + α x_2^1`. No mechanism has an efficient ex post equilibrium.
  `example_18_sum_bayesian`: with independent signals there is no efficient Bayesian-Nash
  equilibrium either, if the signal `x_1^2` of buyer 2 falls between `1 - α` and `1 - α/4` with
  positive probability, for example if it is uniform (`example_18_sum_uniform`).
* `claim_18_same_value`: signals that give a buyer the same value give the same payoffs from all
  messages, so a mechanism can extract only information about the own value.
-/

namespace Krishna.MultipleInterdependent

open MeasureTheory Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

/-- **pp. 261, 263** (Krishna): "Buyer 1 cares only about the sum of his own signals, so he cannot
be induced to reveal more than that"; "the information that can be extracted concerns the value of
the buyer, rather than his signal". If two profiles of signals give buyer `i` the same value, then
all messages give the same payoff at both. -/
theorem claim_18_same_value {ι : Type*} {X B : ι → Type*} (Γ : Mechanism B)
    (v : ι → (∀ j, X j) → ℝ) {i : ι} {x x' : ∀ j, X j} (h : v i x = v i x') (b : ∀ j, B j) :
    outcomePayoff Γ v i b x = outcomePayoff Γ v i b x' := by
  rw [outcomePayoff, outcomePayoff, h]

/-! ### Example 18.2 -/

/-- The signals in Example 18.2: buyer 1 has a signal in the unit square, and buyer 2, who is
uninformed, has only one possible signal. -/
def oneInformed (i : Fin 2) : Set (Fin 2 → ℝ) := if i = 0 then Set.Icc 0 1 else {0}

/-- The values in Example 18.2: `v^1 = x_1^1` and `v^2 = x_2^1`. -/
def oneInformedValue (i : Fin 2) (x : ∀ j, oneInformed j) : ℝ := (x 0 : Fin 2 → ℝ) i

/-- A signal of buyer 1 in Example 18.2. -/
def informedSignal (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    oneInformed 0 :=
  ⟨![s, t], by
    simp only [oneInformed, ↓reduceIte]
    constructor <;> intro l <;> fin_cases l
    exacts [hs.1, ht.1, hs.2, ht.2]⟩

/-- At given signals of the others, the profile is determined by the signal of buyer 1. -/
theorem oneInformed_eq {x x' : ∀ j, oneInformed j} (h : x 0 = x' 0) : x = x' := by
  funext j
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · exact h
  · have h1 : ∀ z : oneInformed 1, (z : Fin 2 → ℝ) = 0 := fun z => by
      have := z.2
      simpa [oneInformed] using this
    exact Subtype.ext ((h1 _).trans (h1 _).symm)

/-- The incentive constraints of buyer 1 in Example 18.2, given an efficient allocation: buyer 1
gets the object for sure if `x_1^1 > x_2^1` and never if `x_1^1 < x_2^1`. -/
theorem oneInformed_alloc {Q : (∀ j, oneInformed j) → Fin 2 → ℝ}
    (he : EfficientRule oneInformedValue Q) (x : ∀ j, oneInformed j) :
    ((x 0 : Fin 2 → ℝ) 1 < (x 0 : Fin 2 → ℝ) 0 → Q x 0 = 1) ∧
      ((x 0 : Fin 2 → ℝ) 0 < (x 0 : Fin 2 → ℝ) 1 → Q x 0 = 0) := by
  refine ⟨fun h => he.eq_one fun k hk => ?_, fun h => he.eq_zero (k := 1) h⟩
  obtain rfl : k = 1 := by omega
  exact h

/-- **Example 18.2, the payments** (Krishna, p. 260). Suppose that the allocation is efficient and
buyer 1 has no incentive to imitate another signal. Then there are numbers `m` and `m'` such that
buyer 1 pays `m` at all signals with `x_1^1 > x_2^1` and `m'` at all signals with
`x_1^1 < x_2^1`. -/
theorem example_18_2_payments {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, oneInformed i → B i}
    (h : ∀ (x : ∀ j, oneInformed j) (z : oneInformed 0),
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 (β 0 z)) x ≤
        outcomePayoff Γ oneInformedValue 0 (playAt β x) x)
    (he : EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x)) :
    ∃ m m' : ℝ, ∀ x : ∀ j, oneInformed j,
      ((x 0 : Fin 2 → ℝ) 1 < (x 0 : Fin 2 → ℝ) 0 → Γ.pay (playAt β x) 0 = m) ∧
        ((x 0 : Fin 2 → ℝ) 0 < (x 0 : Fin 2 → ℝ) 1 → Γ.pay (playAt β x) 0 = m') := by
  -- signals with the same allocation have the same payment
  have key : ∀ x x' : ∀ j, oneInformed j, Γ.alloc (playAt β x) 0 = Γ.alloc (playAt β x') 0 →
      Γ.pay (playAt β x) 0 ≤ Γ.pay (playAt β x') 0 := by
    intro x x' heq
    have h1 := h x (x' 0)
    rw [← playAt_update_signal, oneInformed_eq (x := Function.update x 0 (x' 0)) (x' := x')
      (Function.update_self _ _ _), outcomePayoff, outcomePayoff, heq] at h1
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : Fin 2 → ℝ) ∈ oneInformed 1 := by simp [oneInformed]
  let p : oneInformed 0 → ∀ j, oneInformed j := fun s =>
    Fin.cons (α := fun j => oneInformed j) s
      (Fin.cons (α := fun j : Fin 1 => oneInformed j.succ) ⟨0, hz⟩ fun k => k.elim0)
  refine ⟨Γ.pay (playAt β (p (informedSignal 1 0 h1 h0))) 0,
    Γ.pay (playAt β (p (informedSignal 0 1 h0 h1))) 0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hb := (oneInformed_alloc he (p (informedSignal 1 0 h1 h0))).1 zero_lt_one
    have hx' := (oneInformed_alloc he x).1 hx
    exact le_antisymm (key _ _ (hx'.trans hb.symm)) (key _ _ (hb.trans hx'.symm))
  · have hb := (oneInformed_alloc he (p (informedSignal 0 1 h0 h1))).2 zero_lt_one
    have hx' := (oneInformed_alloc he x).2 hx
    exact le_antisymm (key _ _ (hx'.trans hb.symm)) (key _ _ (hb.trans hx'.symm))

/-- **Example 18.2, the choice of buyer 1** (Krishna, p. 260). If the messages of the signal `y` get
the object for the payment `m`, and those of `z` do not get it for the payment `m'`, then at the
true signals `x` the first message is at least as good as the second one if and only if
`x_1^1 ≥ m - m'`. The signal `x_2^1` has no influence on this choice. -/
theorem example_18_2_choice {B : Fin 2 → Type*} (Γ : Mechanism B) (x : ∀ j, oneInformed j)
    (b c : ∀ j, B j) (hb : Γ.alloc b 0 = 1) (hc : Γ.alloc c 0 = 0) :
    outcomePayoff Γ oneInformedValue 0 c x ≤ outcomePayoff Γ oneInformedValue 0 b x ↔
      Γ.pay b 0 - Γ.pay c 0 ≤ (x 0 : Fin 2 → ℝ) 0 := by
  rw [outcomePayoff, outcomePayoff, hb, hc]
  change 0 * _ - _ ≤ 1 * (x 0 : Fin 2 → ℝ) 0 - _ ↔ _
  constructor <;> intro h <;> linarith

/-- The incentive constraints of buyer 1 contradict efficiency in Example 18.2: with the signal
`(1/2, 1/4)` buyer 1 has to win and with `(3/4, 1)` to lose, although the second one gives the
object a higher value. -/
theorem example_18_2_constraints {B : Fin 2 → Type*} {Γ : Mechanism B}
    {β : ∀ i, oneInformed i → B i}
    (h : ∀ (x : ∀ j, oneInformed j) (z : oneInformed 0),
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 (β 0 z)) x ≤
        outcomePayoff Γ oneInformedValue 0 (playAt β x) x) (x : ∀ j, oneInformed j) :
    ¬ EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x) := by
  intro he
  set y := informedSignal (1 / 2) (1 / 4) (by norm_num) (by norm_num) with hy
  set z := informedSignal (3 / 4) 1 (by norm_num) (by norm_num) with hz
  have h1 := h (Function.update x 0 y) z
  have h2 := h (Function.update x 0 z) y
  have hay : Γ.alloc (playAt β (Function.update x 0 y)) 0 = 1 :=
    (oneInformed_alloc he _).1 (by
      rw [Function.update_self]; simp [hy, informedSignal]; norm_num)
  have haz : Γ.alloc (playAt β (Function.update x 0 z)) 0 = 0 :=
    (oneInformed_alloc he _).2 (by
      rw [Function.update_self]; simp [hz, informedSignal]; norm_num)
  have hvy : oneInformedValue 0 (Function.update x 0 y) = 1 / 2 := by
    rw [oneInformedValue, Function.update_self]; rfl
  have hvz : oneInformedValue 0 (Function.update x 0 z) = 3 / 4 := by
    rw [oneInformedValue, Function.update_self]; rfl
  rw [← playAt_update_signal, Function.update_idem] at h1 h2
  simp only [outcomePayoff, hay, haz, hvy, hvz] at h1 h2
  linarith

/-- **Example 18.2** (Krishna, p. 260). Buyer 1 has a two-dimensional signal in the unit square and
the value `x_1^1`; buyer 2 is uninformed and has the value `x_2^1`. "There does not exist an
incentive compatible mechanism that is efficient": for no mechanism, direct or not, is there a
Bayesian-Nash equilibrium with an efficient allocation, whatever the distribution of the signals and
however ties are broken. -/
theorem example_18_2 {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i, oneInformed i → B i)
    (S : SignalStructure fun i => oneInformed i) :
    ¬ ((mechanismGame Γ oneInformedValue S).IsBNE β ∧
      EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have := S.prior_prob
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure S.prior
  refine example_18_2_constraints (fun x z => ?_) x₀ he
  -- given his own signal, buyer 1 knows the whole profile
  have key : ∀ b : B 0, (mechanismGame Γ oneInformedValue S).interim β 0 (x 0) b =
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 b) x := by
    intro b
    have := (S.post_spec 0).markov
    refine (integral_congr_ae (g := fun _ =>
      outcomePayoff Γ oneInformedValue 0 (Function.update (playAt β x) 0 b) x) ?_).trans ?_
    · filter_upwards [(S.post_spec 0).own (x 0)] with x' hx'
      rw [oneInformed_eq hx']
      rfl
    · rw [integral_const]
      change (S.post 0 (x 0)).real _ • _ = _
      rw [probReal_univ, one_smul]
  have h1 := h 0 (x 0) (β 0 z)
  rw [key, key, playAt_update_self] at h1
  exact h1

/-- **Example 18.2** (Krishna, p. 260) for ex post equilibria. -/
theorem example_18_2_exPost {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i, oneInformed i → B i) :
    ¬ (IsExPostEq Γ oneInformedValue β ∧
      EfficientRule oneInformedValue fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have hz : (0 : Fin 2 → ℝ) ∈ oneInformed 1 := by simp [oneInformed]
  exact example_18_2_constraints (fun x z => h x 0 (β 0 z))
    (Fin.cons (α := fun j => oneInformed j) (informedSignal 0 0 (by norm_num) (by norm_num))
      (Fin.cons (α := fun j : Fin 1 => oneInformed j.succ) ⟨0, hz⟩ fun k => k.elim0)) he

/-! ### The second example -/

/-- The values of the second example (Krishna, p. 261): `v^1 = x_1^1 + x_2^1` and
`v^2 = x_1^2 + α x_2^1`. -/
def sumValue (α : ℝ) (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  if i = 0 then (x 0 : Fin 2 → ℝ) 0 + (x 0 : Fin 2 → ℝ) 1
  else (x 1 : Fin 2 → ℝ) 0 + α * (x 0 : Fin 2 → ℝ) 1

/-- A signal in the unit square. -/
def squareSignal {i : Fin 2} (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unitSquare i :=
  ⟨![s, t], by
    constructor <;> intro l <;> fin_cases l
    exacts [hs.1, ht.1, hs.2, ht.2]⟩

/-- **p. 261** (Krishna): "now each buyer's signals have a greater impact on his own value than on
the value of the other buyer". This holds for both signals of buyer 1, whose effects on `v^1` and
`v^2` are `1 > 0` and `1 > α`, and for the first signal of buyer 2, with effects `0` and `1`. The
second signal of buyer 2 has no effect on any value. -/
theorem example_18_sum_effects (α : ℝ) (x : ∀ j : Fin 2, unitSquare j) :
    OwnGradient (sumValue α 0) 0 x ![1, 1] ∧ OwnGradient (sumValue α 1) 0 x ![0, α] ∧
      OwnGradient (sumValue α 0) 1 x ![0, 0] ∧ OwnGradient (sumValue α 1) 1 x ![1, 0] := by
  refine ⟨⟨fun z => ![1, 1] ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩,
    ⟨fun z => ![0, α] ⬝ᵥ z + (x 1 : Fin 2 → ℝ) 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩,
    ⟨fun z => ![0, 0] ⬝ᵥ z + ((x 0 : Fin 2 → ℝ) 0 + (x 0 : Fin 2 → ℝ) 1), fun z => ?_,
      hasSignalGradient_affine _ _ _⟩,
    ⟨fun z => ![1, 0] ⬝ᵥ z + α * (x 0 : Fin 2 → ℝ) 1, fun z => ?_,
      hasSignalGradient_affine _ _ _⟩⟩ <;>
    simp [sumValue, dotProduct, Fin.sum_univ_two, add_comm]

/-- **The second example** (Krishna, p. 261): "efficiency is impossible to achieve". For
`0 < α < 1` no mechanism has an ex post equilibrium with an efficient allocation. If buyer 2 has the
signal `x_1^2 = 1 - α/2`, then buyer 1 has to win with the signal `(1 - α/4, 0)` and to lose with
the signal `(0, 1)`, although his value is higher with the second one. -/
theorem example_18_sum {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {B : Fin 2 → Type*} (Γ : Mechanism B)
    (β : ∀ i : Fin 2, unitSquare i → B i) :
    ¬ (IsExPostEq Γ (sumValue α) β ∧
      EfficientRule (sumValue α) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have hs : 1 - α / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht : 1 - α / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let x : ∀ j : Fin 2, unitSquare j := fun _ => squareSignal (1 - α / 2) 0 hs h0
  have hv0 : ∀ z : unitSquare (0 : Fin 2), sumValue α 0 (Function.update x 0 z) =
      (z : Fin 2 → ℝ) 0 + (z : Fin 2 → ℝ) 1 := fun z => by simp [sumValue]
  have hv1 : ∀ z : unitSquare (0 : Fin 2), sumValue α 1 (Function.update x 0 z) =
      1 - α / 2 + α * (z : Fin 2 → ℝ) 1 := fun z => by simp [sumValue, x, squareSignal]
  have hp : IsPivotal (sumValue α) 0 x (squareSignal (1 - α / 4) 0 ht h0)
      (squareSignal 0 1 h0 h1) := by
    refine ⟨fun k hk => ?_, 1, ?_⟩
    · obtain rfl : k = 1 := by omega
      rw [hv0, hv1]
      simp only [squareSignal, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · rw [hv0, hv1]
      simp only [squareSignal, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have h2 := (claim_18_pivotal h he hp).2.2
  rw [hv0, hv0] at h2
  simp only [squareSignal, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  linarith

/-- **The second example for Bayesian-Nash equilibria** (Krishna, p. 261). The signals of the two
buyers are independent, with the distributions `μ i` on the unit square, and `x_1^2` falls between
`1 - α` and `1 - α/4` with positive probability. Then no mechanism has an efficient Bayesian-Nash
equilibrium in which interim payoffs exist. -/
theorem example_18_sum_bayesian {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (μ : ∀ i : Fin 2, Measure (unitSquare i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : μ 1 {z | 1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} ≠ 0)
    {B : Fin 2 → Type*} (Γ : Mechanism B) (β : ∀ i : Fin 2, unitSquare i → B i)
    (hint : (mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).InterimIntegrable β) :
    ¬ ((mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).IsBNE β ∧
      EfficientRule (sumValue α) fun x => Γ.alloc (playAt β x)) := by
  rintro ⟨h, he⟩
  have ht : 1 - α / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let y : unitSquare (0 : Fin 2) := squareSignal (1 - α / 4) 0 ht h0
  let z : unitSquare (0 : Fin 2) := squareSignal 0 1 h0 h1
  let w : unitSquare (0 : Fin 2) → ℝ := fun s => (s : Fin 2 → ℝ) 0 + (s : Fin 2 → ℝ) 1
  have hwy : w y = 1 - α / 4 := by simp [w, y, squareSignal]
  have hwz : w z = 1 := by simp [w, z, squareSignal]
  -- the payoff of the signal `t` from the message of the signal `s`, as a function of the profile
  let F : unitSquare (0 : Fin 2) → unitSquare (0 : Fin 2) → (∀ j : Fin 2, unitSquare j) → ℝ :=
    fun t s x => Γ.alloc (playAt β (Function.update x 0 s)) 0 * w t -
      Γ.pay (playAt β (Function.update x 0 s)) 0
  have hF : ∀ t s, Integrable (F t s) (Measure.pi μ) ∧
      (mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).interim β 0 t (β 0 s) =
        ∫ x, F t s x ∂(Measure.pi μ) := by
    intro t s
    have hm : Measurable fun x : ∀ j : Fin 2, unitSquare j => Function.update x 0 t :=
      measurable_update_left
    have hi := hint 0 t (β 0 s)
    have hcomp : ∀ x, (mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).devPayoff β 0
        (β 0 s) (Function.update x 0 t) = F t s x := by
      intro x
      change outcomePayoff Γ (sumValue α) 0
        (Function.update (playAt β (Function.update x 0 t)) 0 (β 0 s)) (Function.update x 0 t) = _
      rw [← playAt_update_signal, Function.update_idem, outcomePayoff]
      simp [F, w, sumValue]
    have hi' : Integrable ((mechanismGame Γ (sumValue α) (SignalStructure.indep μ)).devPayoff β 0
        (β 0 s)) ((Measure.pi μ).map fun x => Function.update x 0 t) := hi
    constructor
    · exact (hi'.comp_measurable hm).congr (.of_forall hcomp)
    · refine (integral_map hm.aemeasurable hi'.aestronglyMeasurable).trans ?_
      exact integral_congr_ae (.of_forall hcomp)
  have hb1 := h 0 y (β 0 z)
  have hb2 := h 0 z (β 0 y)
  rw [(hF _ _).2, (hF _ _).2] at hb1 hb2
  -- the sum of the two constraints
  let G : (∀ j : Fin 2, unitSquare j) → ℝ := fun x =>
    (F y y x - F y z x) + (F z z x - F z y x)
  have hG : ∀ x, G x = (Γ.alloc (playAt β (Function.update x 0 z)) 0 -
      Γ.alloc (playAt β (Function.update x 0 y)) 0) * (α / 4) := by
    intro x
    simp only [G, F, hwy, hwz]
    ring
  have hGi : Integrable G (Measure.pi μ) :=
    (((hF y y).1.sub (hF y z).1).add ((hF z z).1.sub (hF z y).1))
  have hGint : 0 ≤ ∫ x, G x ∂(Measure.pi μ) := by
    have h2 : ∫ x, G x ∂(Measure.pi μ) = (∫ x, F y y x ∂(Measure.pi μ) -
        ∫ x, F y z x ∂(Measure.pi μ)) + (∫ x, F z z x ∂(Measure.pi μ) -
          ∫ x, F z y x ∂(Measure.pi μ)) := by
      rw [← integral_sub (hF y y).1 (hF y z).1, ← integral_sub (hF z z).1 (hF z y).1]
      exact integral_add ((hF y y).1.sub (hF y z).1) ((hF z z).1.sub (hF z y).1)
    rw [h2]
    linarith
  -- the allocation at the two signals
  have hval : ∀ (x : ∀ j : Fin 2, unitSquare j) (s : unitSquare (0 : Fin 2)),
      sumValue α 0 (Function.update x 0 s) = w s ∧ sumValue α 1 (Function.update x 0 s) =
        (x 1 : Fin 2 → ℝ) 0 + α * (s : Fin 2 → ℝ) 1 := fun x s => by simp [sumValue, w]
  have hy1 : ∀ x : ∀ j : Fin 2, unitSquare j, (x 1 : Fin 2 → ℝ) 0 < 1 - α / 4 →
      Γ.alloc (playAt β (Function.update x 0 y)) 0 = 1 := by
    intro x hx
    refine he.eq_one (x := Function.update x 0 y) fun k hk => ?_
    obtain rfl : k = 1 := by omega
    rw [(hval x y).1, (hval x y).2, hwy]
    simpa [y, squareSignal] using hx
  have hz0 : ∀ x : ∀ j : Fin 2, unitSquare j, 1 - α < (x 1 : Fin 2 → ℝ) 0 →
      Γ.alloc (playAt β (Function.update x 0 z)) 0 = 0 := by
    intro x hx
    refine he.eq_zero (x := Function.update x 0 z) (k := 1) ?_
    rw [(hval x z).1, (hval x z).2, hwz]
    have hz1 : (z : Fin 2 → ℝ) 1 = 1 := rfl
    rw [hz1]
    linarith
  have hneg : ∀ x, G x ≤ 0 := by
    intro x
    rw [hG]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by positivity)
    by_cases hx : (x 1 : Fin 2 → ℝ) 0 < 1 - α / 4
    · rw [hy1 x hx]
      exact he.le_one (Function.update x 0 z) 0
    · rw [hz0 x (by linarith [not_lt.1 hx])]
      exact (he (Function.update x 0 y)).1.1 0
  have hzero : ∀ᵐ x ∂(Measure.pi μ), G x = 0 := by
    have h2 : ∫ x, -G x ∂(Measure.pi μ) = 0 := by
      rw [integral_neg]
      have := integral_nonpos (μ := Measure.pi μ) hneg
      linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => neg_nonneg.2 (hneg x))
      hGi.neg).1 h2] with x hx
    exact neg_eq_zero.1 hx
  refine hμ ?_
  have hpre : (Measure.pi μ) ((fun x : ∀ j : Fin 2, unitSquare j => x 1) ⁻¹'
      {z | 1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hzero)
    have hx : 1 - α < (x 1 : Fin 2 → ℝ) 0 ∧ (x 1 : Fin 2 → ℝ) 0 < 1 - α / 4 := hx
    change ¬ G x = 0
    rw [hG, hy1 x hx.2, hz0 x hx.1]
    linarith
  have hmeas : MeasurableSet {z : unitSquare (1 : Fin 2) |
      1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} := by
    have hc : Measurable fun z : unitSquare (1 : Fin 2) => (z : Fin 2 → ℝ) 0 :=
      (measurable_pi_apply 0).comp measurable_subtype_coe
    exact (measurableSet_lt measurable_const hc).inter (measurableSet_lt hc measurable_const)
  rwa [(measurePreserving_eval μ 1).measure_preimage hmeas.nullMeasurableSet] at hpre

/-- The uniform distribution on the unit square. -/
noncomputable def uniformSquare (i : Fin 2) : Measure (unitSquare i) :=
  (volume : Measure (Fin 2 → ℝ)).comap Subtype.val

theorem uniformSquare_prob (i : Fin 2) : IsProbabilityMeasure (uniformSquare i) := by
  constructor
  rw [uniformSquare, comap_subtype_coe_apply measurableSet_Icc, Set.image_univ,
    Subtype.range_coe, Real.volume_Icc_pi]
  simp

/-- The condition of `example_18_sum_bayesian` holds for the uniform distribution. -/
theorem example_18_sum_uniform {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    uniformSquare 1 {z | 1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} ≠ 0 := by
  rw [uniformSquare, comap_subtype_coe_apply measurableSet_Icc]
  have hsub : Set.pi Set.univ (fun l : Fin 2 => Set.Ioo (![1 - α, 0] l) (![1 - α / 4, 1] l)) ⊆
      Subtype.val '' {z : unitSquare (1 : Fin 2) |
        1 - α < (z : Fin 2 → ℝ) 0 ∧ (z : Fin 2 → ℝ) 0 < 1 - α / 4} := by
    intro w hw
    have h0 := hw 0 trivial
    have h1 := hw 1 trivial
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo] at h0 h1
    refine ⟨⟨w, fun l => ?_, fun l => ?_⟩, h0, rfl⟩ <;> fin_cases l
    · exact (sub_pos.2 hα1).le.trans h0.1.le
    · exact h1.1.le
    · change w 0 ≤ 1
      linarith [h0.2]
    · exact h1.2.le
  intro hz
  have h2 := measure_mono_null hsub hz
  rw [Real.volume_pi_Ioo] at h2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero,
    ENNReal.ofReal_eq_zero] at h2
  rcases h2 with h2 | h2 <;> linarith

end Krishna.MultipleInterdependent

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Several different objects

Krishna, *Auction Theory*, §18.2.2, pp. 263-265. A finite set `α` of different objects is for sale.
The value of a bundle is the sum of the values `v a i x` of its objects (additive separability).

* `ObjectMechanism`: for every profile of messages, the probabilities with which the buyers get each
  object, and one payment for every buyer. `claim_18_welfare`: a rule maximises the total value of
  all bundles if and only if it allocates every object efficiently.
* `objectwise`: one mechanism for each object, with the payments added. `objectwise_exPost`: if
  truth-telling is an ex post equilibrium of each, it is one of the combination, although a buyer
  may misreport to several mechanisms at once.
* `proposition_18_4`: with informationally separable values that satisfy the single crossing
  condition for every object, truth-telling is an efficient ex post equilibrium of the generalized
  VCG mechanism.
* `claim_18_sequence`: a sequence of English auctions is efficient too. Bidders may react to
  everything that happened in the earlier auctions.
* `claim_18_nonseparable`: the condition on gradients for each single object, from the arguments
  that lead to Proposition 18.3, and `claim_18_nonseparable_example`: nonseparable values for which
  no mechanism is efficient.
* `claim_18_nonseparable_printed_false`: efficiency can be attained for some values that are not
  separable.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

/-! ### Mechanisms for several objects -/

/-- A mechanism for the objects `α`: given the messages, `alloc b a i` is the probability that buyer
`i` gets object `a`, and `pay b i` is the expected payment of buyer `i`. With additive values the
joint distribution of the winners of different objects is irrelevant. -/
structure ObjectMechanism (α : Type*) {ι : Type*} (B : ι → Type*) where
  alloc : (∀ i, B i) → α → ι → ℝ
  pay : (∀ i, B i) → ι → ℝ

variable {α ι : Type*} [Fintype α] {X B : ι → Type*}

/-- The expected payoff of buyer `i` at the messages `b` and the signals `x`, if the value of a
bundle is the sum of the values `v a i x` of the objects in it. -/
def objectPayoff (Γ : ObjectMechanism α B) (v : α → ι → (∀ j, X j) → ℝ) (i : ι) (b : ∀ j, B j)
    (x : ∀ j, X j) : ℝ := ∑ a, Γ.alloc b a i * v a i x - Γ.pay b i

/-- **Ex post equilibrium** of a mechanism for several objects: at every profile of signals no other
message is better for any buyer while the others follow `β`. -/
def IsObjectExPostEq [DecidableEq ι] (Γ : ObjectMechanism α B) (v : α → ι → (∀ j, X j) → ℝ)
    (β : ∀ i, X i → B i) : Prop :=
  ∀ x i, ∀ b : B i, objectPayoff Γ v i (Function.update (playAt β x) i b) x ≤
    objectPayoff Γ v i (playAt β x) x

/-- **p. 264** (Krishna): "the problem of allocating the objects efficiently neatly decomposes". The
total value of all bundles is maximal at every profile of signals if and only if every object is
allocated efficiently, that is, only to buyers who value it most. -/
theorem claim_18_welfare [Fintype ι] {v : α → ι → (∀ j, X j) → ℝ}
    {Q : (∀ j, X j) → α → ι → ℝ} (hQ : ∀ x a, Q x a ∈ lotteries ι) :
    (∀ a, EfficientRule (v a) fun x => Q x a) ↔
      ∀ x, ∀ q : α → ι → ℝ, (∀ a, q a ∈ lotteries ι) →
        ∑ a, ∑ i, q a i * v a i x ≤ ∑ a, ∑ i, Q x a i * v a i x := by
  classical
  constructor
  · intro h x q hq
    exact Finset.sum_le_sum fun a _ =>
      (efficientRule_iff_welfare fun x => hQ x a).1 (h a) x (q a) (hq a)
  · intro h a
    rw [efficientRule_iff_welfare fun x => hQ x a]
    intro x l hl
    have h1 := h x (Function.update (Q x) a l) fun c => by
      by_cases hc : c = a
      · subst hc; rwa [Function.update_self]
      · rw [Function.update_of_ne hc]; exact hQ x c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun a => ∑ i, Q x a i * v a i x) (Finset.mem_univ a)] at h1
    have h2 : ∑ c ∈ Finset.univ.erase a, ∑ i, Function.update (Q x) a l c i * v c i x =
        ∑ c ∈ Finset.univ.erase a, ∑ i, Q x c i * v c i x :=
      Finset.sum_congr rfl fun c hc => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [h2, Function.update_self] at h1
    linarith

/-! ### One mechanism for every object -/

/-- The combination of one direct mechanism `Γ a` for every object `a`: all of them get the same
reports, and the payments are added. -/
def objectwise (Γ : α → Mechanism X) : ObjectMechanism α X where
  alloc r a i := (Γ a).alloc r i
  pay r i := ∑ a, (Γ a).pay r i

/-- The payoff in the combination is the sum of the payoffs. -/
theorem objectwise_payoff (Γ : α → Mechanism X) (v : α → ι → (∀ j, X j) → ℝ) (i : ι)
    (r x : ∀ j, X j) :
    objectPayoff (objectwise Γ) v i r x = ∑ a, outcomePayoff (Γ a) (v a) i r x := by
  simp only [objectPayoff, objectwise, outcomePayoff, Finset.sum_sub_distrib]

/-- **p. 265** (Krishna): if truth-telling is an ex post equilibrium of each mechanism in isolation,
then no buyer can gain from misreporting signals to several of them simultaneously. -/
theorem objectwise_exPost [DecidableEq ι] {Γ : α → Mechanism X} {v : α → ι → (∀ j, X j) → ℝ}
    (h : ∀ a, IsExPostEq (Γ a) (v a) (truthful X)) :
    IsObjectExPostEq (objectwise Γ) v (truthful X) := by
  intro x i z
  rw [objectwise_payoff, objectwise_payoff]
  exact Finset.sum_le_sum fun a _ => h a x i z

/-- The values in the **separable model** (Krishna, p. 264). The signal of buyer `i` is a vector
`(x_a^i)_a` with one number for every object, and the value `v_a^i(x_a^1, …, x_a^N)` of object `a`
depends only on the signals that pertain to `a`. -/
def separableValue [Fintype ι] (V : α → Valuations ι) (a : α) (i : ι)
    (x : ∀ j, ∀ a, SignalOf (V a) j) : ℝ := valueOf (V a) i fun j => x j a

/-- **The generalized VCG mechanism for several objects** (Krishna, pp. 264-265): each buyer reports
all signals. Object `a` goes to the buyer with the highest value for `a` at the reports that pertain
to `a`, for the price `v_a^i(y_a^i(x_a^{-i}), x_a^{-i})` of Chapter 10. -/
noncomputable def objectVCG [Fintype ι] [DecidableEq ι] (V : α → Valuations ι) :
    ObjectMechanism α fun i => ∀ a, SignalOf (V a) i :=
  objectwise fun a => directOf (X := fun i => ∀ a, SignalOf (V a) i) (generalizedVCG (V a))
    fun _ x => x a

/-- **Proposition 18.4** (Krishna, p. 265). The buyers' valuations for the objects are additively
and informationally separable, and for each object they satisfy the single crossing condition (the
book assumes this on p. 264 and does not repeat it in the proposition). Then truth-telling is an ex
post equilibrium of the generalized VCG mechanism, and every object goes to a buyer who values it
most. -/
theorem proposition_18_4 [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : α → Valuations ι}
    (hV : ∀ a, (V a).SingleCrossing) :
    IsObjectExPostEq (objectVCG V) (separableValue V) (truthful _) ∧
      ∀ a, EfficientRule (separableValue V a) fun x => (objectVCG V).alloc x a :=
  ⟨objectwise_exPost fun a =>
      (claim_18_statistic (hV a) (X := fun i => ∀ a, SignalOf (V a) i) fun _ x => x a).1,
    fun a => (claim_18_statistic (hV a) (X := fun i => ∀ a, SignalOf (V a) i) fun _ x => x a).2⟩

/-- **Proposition 18.4** in terms of total value: at all signals the allocation maximises the sum of
the values of all bundles over all lotteries. -/
theorem proposition_18_4_welfare [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : α → Valuations ι}
    (hV : ∀ a, (V a).SingleCrossing) (x : ∀ j, ∀ a, SignalOf (V a) j) (q : α → ι → ℝ)
    (hq : ∀ a, q a ∈ lotteries ι) :
    ∑ a, ∑ i, q a i * separableValue V a i x ≤
      ∑ a, ∑ i, (objectVCG V).alloc x a i * separableValue V a i x :=
  (claim_18_welfare fun x a => ((proposition_18_4 hV).2 a x).1).1 (proposition_18_4 hV).2 x q hq

omit [Fintype α] in
/-- The hypothesis of Proposition 18.4 holds, for any set of objects and two buyers, for the values
`v_a^i = x_a^i + x_a^j / 2`. -/
theorem proposition_18_4_instance :
    ∃ V : α → Valuations (Fin 2), (∀ a, (V a).SingleCrossing) ∧
      ∀ a x, separableValue V a 0 x = x 0 a + 1 / 2 * x 1 a ∧
        separableValue V a 1 x = 1 / 2 * x 0 a + x 1 a :=
  ⟨fun _ => symmetricLinear (1 / 2) (by norm_num),
    fun _ => symmetricLinear_singleCrossing (1 / 2) (by norm_num) (by norm_num),
    fun _ _ => symmetricLinear_v (1 / 2) (by norm_num) _⟩

/-! ### A sequence of English auctions -/

/-- A plan of one bidder for a sequence of `n` English auctions: for every auction `a` and every
history, that is, the contingent plans that all bidders carried out in the auctions before `a`, a
contingent plan for auction `a`. The history contains at least as much as a bidder can observe. -/
abbrev SequencePlan (ι : Type*) (n : ℕ) :=
  ∀ a : Fin n, (∀ b : Fin n, b < a → ι → ExitPlan ι) → ExitPlan ι

/-- The contingent plans that are carried out in the auctions of the sequence. -/
def sequencePlay {n : ℕ} (σ : ι → SequencePlan ι n) (a : Fin n) : ι → ExitPlan ι := fun i =>
  σ i a fun b _ => sequencePlay σ b
termination_by a

/-- **p. 265** (Krishna): "in the separable model the `K` objects would also be efficiently
allocated in a sequence of English auctions. This assumes, of course, that the valuations for each
object `a` are such that an efficient equilibrium exists." Let `β a` be an efficient ex post
equilibrium of the English auction for object `a`. If the bidders follow `β a` in each auction,
whatever has happened before, then every object goes to a bidder who values it most, and at no
signals `x` does any plan `d` for the whole sequence, however it depends on the history, give a
bidder a higher total payoff. -/
theorem claim_18_sequence [Fintype ι] [DecidableEq ι] {n : ℕ} {V : Fin n → Valuations ι}
    {β : Fin n → ι → ℝ → ExitPlan ι} (h : ∀ a, IsExPostEquilibrium (V a) (β a))
    (he : ∀ a, IsEfficient (V a) (β a)) (x : Fin n → ι → ℝ) (hx : ∀ a, x a ∈ (V a).box) :
    (∀ i, ∀ d : SequencePlan ι n,
      ∑ a, englishPayoff (V a) (x a)
          (sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a) i ≤
        ∑ a, englishPayoff (V a) (x a) (sequencePlay (fun j a _ => β a j (x a j)) a) i) ∧
      ∀ a, ∀ i ∈ winners (sequencePlay (fun j a _ => β a j (x a j)) a),
        IsMaximal (V a).v (x a) i := by
  have hplay : ∀ a, sequencePlay (fun j a _ => β a j (x a j)) a = plansAt (β a) (x a) := by
    intro a
    funext j
    rw [sequencePlay]
    rfl
  constructor
  · intro i d
    refine Finset.sum_le_sum fun a _ => ?_
    have hdev : sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a =
        Function.update (plansAt (β a) (x a)) i
          (sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a i) := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj, sequencePlay, Function.update_of_ne hj]
        rfl
    rw [hdev, hplay]
    exact h a (x a) (hx a) i _
  · intro a i hi
    rw [hplay] at hi
    exact he a (x a) (hx a) i hi

/-- **p. 265** (Krishna): an efficient equilibrium of the sequence of English auctions exists if the
valuations for each object satisfy the average crossing condition of Chapter 9. -/
theorem claim_18_sequence_averageCrossing [Fintype ι] [DecidableEq ι] {n : ℕ}
    {V : Fin n → Valuations ι} (hV : ∀ a, (V a).AverageCrossing) :
    ∃ β : Fin n → ι → ℝ → ExitPlan ι, ∀ x : Fin n → ι → ℝ, (∀ a, x a ∈ (V a).box) →
      (∀ i, ∀ d : SequencePlan ι n,
        ∑ a, englishPayoff (V a) (x a)
            (sequencePlay (Function.update (fun j a _ => β a j (x a j)) i d) a) i ≤
          ∑ a, englishPayoff (V a) (x a) (sequencePlay (fun j a _ => β a j (x a j)) a) i) ∧
        ∀ a, ∀ i ∈ winners (sequencePlay (fun j a _ => β a j (x a j)) a),
          IsMaximal (V a).v (x a) i := by
  choose β h1 h2 using fun a => proposition_9_2 (hV a)
  exact ⟨β, fun x hx => claim_18_sequence h1 h2 x hx⟩

/-! ### Values that are not separable -/

variable {L : ℕ} {D : ι → Set (Fin L → ℝ)}

/-- **p. 265** (Krishna): "the arguments leading up to Proposition 18.3" for several objects. Values
are additive, but the value of each object may depend on all signals. Suppose that a mechanism has
an efficient ex post equilibrium. At the signals `x`, with `x^i` interior, buyers `i` and `j` tie
for object `a₀` and all others value it less, while every other object `c` has a single buyer `m c`
with the highest value; and values are continuous in the signal of `i`. Then the gradients `a` and
`b` of the values of `i` and `j` for `a₀` satisfy `a = 0` or `b = c a` with `c ≤ 1`. -/
theorem claim_18_nonseparable [Fintype ι] [DecidableEq ι] {B : ι → Type*}
    {Γ : ObjectMechanism α B} {v : α → ι → (∀ j, D j) → ℝ} {β : ∀ i, D i → B i}
    (h : IsObjectExPostEq Γ v β) (he : ∀ a, EfficientRule (v a) fun x => Γ.alloc (playAt β x) a)
    {a₀ : α} {i j : ι} (hij : i ≠ j) {x : ∀ j, D j} (hD : D i ∈ nhds (x i : Fin L → ℝ))
    {a b : Fin L → ℝ} (ha : OwnGradient (v a₀ i) i x a) (hb : OwnGradient (v a₀ j) i x b)
    (htie : v a₀ j x = v a₀ i x)
    (hlow : ∀ k, k ≠ i → k ≠ j → OwnContinuous (v a₀ k) i x ∧ v a₀ k x < v a₀ i x) {m : α → ι}
    (hm : ∀ c, c ≠ a₀ → ∀ k, OwnContinuous (v c k) i x ∧ (k ≠ m c → v c k x < v c (m c) x)) :
    a = 0 ∨ ∃ c : ℝ, c ≤ 1 ∧ b = c • a := by
  classical
  refine (gradient_weak_iff a b).1 fun t ht => ?_
  by_contra hcon
  rw [not_le] at hcon
  have hself : ∀ w : (∀ j, D j) → ℝ, ∀ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, w (Function.update x i z) = g z) → g (x i) = w x := fun w g hg => by
    rw [← hg (x i), Function.update_eq_self]
  -- near `x` the other objects have the same winners
  have hnear : ∀ p : α × ι, ∀ᶠ z in nhds (x i : Fin L → ℝ), ∀ hz : z ∈ D i, p.1 ≠ a₀ →
      p.2 ≠ m p.1 →
        v p.1 p.2 (Function.update x i ⟨z, hz⟩) < v p.1 (m p.1) (Function.update x i ⟨z, hz⟩) := by
    rintro ⟨c, k⟩
    by_cases hc : c = a₀
    · exact .of_forall fun z hz h1 => absurd hc h1
    · by_cases hk : k = m c
      · exact .of_forall fun z hz _ h2 => absurd hk h2
      · obtain ⟨⟨g, hg1, hg2⟩, h1⟩ := hm c hc k
        obtain ⟨⟨g', hg1', hg2'⟩, -⟩ := hm c hc (m c)
        have h2 := hg2.eventually_lt hg2' (by
          rw [hself _ _ hg1, hself _ _ hg1']; exact h1 hk)
        filter_upwards [h2] with z hz hzD _ _
        simp only [hg1, hg1']
        exact hz
  have hN := (Filter.eventually_all.2 hnear).and hD
  obtain ⟨f, hf, hfa⟩ := ha
  have hg : ∀ k : {k // k ≠ i}, ∃ g : (Fin L → ℝ) → ℝ,
      (∀ z : D i, v a₀ k (Function.update x i z) = g z) ∧
        ((k : ι) = j → HasSignalGradient g b (x i)) ∧ ((k : ι) ≠ j → ContinuousAt g (x i)) := by
    intro k
    by_cases hk : (k : ι) = j
    · obtain ⟨g, h1, h2⟩ := hb
      exact ⟨g, fun z => by rw [hk]; exact h1 z, fun _ => h2, fun h => absurd hk h⟩
    · obtain ⟨g, h1, h2⟩ := (hlow k k.2 hk).1
      exact ⟨g, h1, fun h => absurd h hk, fun _ => h2⟩
  choose g hg1 hg2 hg3 using hg
  obtain ⟨y, hy, z, hz, h1, ⟨k, h2⟩, h3⟩ := exists_reversal (g := g) (b := fun _ => b)
    (T := {k | (k : ι) = j}) ⟨⟨j, hij.symm⟩, rfl⟩ hfa
    (fun k hk => ⟨hg2 k hk, by
      rw [hself _ _ (hg1 k), hself _ _ hf, show (k : ι) = j from hk]; exact htie⟩)
    (fun k hk => ⟨hg3 k hk, by rw [hself _ _ (hg1 k), hself _ _ hf]; exact (hlow k k.2 hk).2⟩)
    ht (fun k _ => hcon) hN
  set y' : D i := ⟨y, hy.2⟩ with hy'
  set z' : D i := ⟨z, hz.2⟩ with hz'
  -- the allocation of `a₀`
  have hay : Γ.alloc (playAt β (Function.update x i y')) a₀ i = 1 :=
    (he a₀).eq_one (x := Function.update x i y') fun k hk => by
      rw [hg1 ⟨k, hk⟩, hf]; exact h1 ⟨k, hk⟩
  have haz : Γ.alloc (playAt β (Function.update x i z')) a₀ i = 0 :=
    (he a₀).eq_zero (x := Function.update x i z') (k := k) (by rw [hg1 k, hf]; exact h2)
  -- the allocation of the other objects
  have hother : ∀ c, c ≠ a₀ → Γ.alloc (playAt β (Function.update x i y')) c i =
      Γ.alloc (playAt β (Function.update x i z')) c i := by
    intro c hc
    by_cases hi : i = m c
    · rw [(he c).eq_one (x := Function.update x i y') fun k hk => by
          have := hy.1 (c, k) hy.2 hc (hi ▸ hk)
          rw [← hi] at this; exact this,
        (he c).eq_one (x := Function.update x i z') fun k hk => by
          have := hz.1 (c, k) hz.2 hc (hi ▸ hk)
          rw [← hi] at this; exact this]
    · rw [(he c).eq_zero (x := Function.update x i y') (hy.1 (c, i) hy.2 hc hi),
        (he c).eq_zero (x := Function.update x i z') (hz.1 (c, i) hz.2 hc hi)]
  have hsum : ∀ w : ∀ j, D j, ∑ c ∈ Finset.univ.erase a₀,
      Γ.alloc (playAt β (Function.update x i y')) c i * v c i w = ∑ c ∈ Finset.univ.erase a₀,
        Γ.alloc (playAt β (Function.update x i z')) c i * v c i w := fun w =>
    Finset.sum_congr rfl fun c hc => by rw [hother c (Finset.ne_of_mem_erase hc)]
  have hpay : ∀ (s : D i) (w : ∀ j, D j),
      objectPayoff Γ v i (playAt β (Function.update x i s)) w =
        Γ.alloc (playAt β (Function.update x i s)) a₀ i * v a₀ i w + ∑ c ∈ Finset.univ.erase a₀,
          Γ.alloc (playAt β (Function.update x i s)) c i * v c i w -
            Γ.pay (playAt β (Function.update x i s)) i := fun s w => by
    rw [objectPayoff, Finset.add_sum_erase Finset.univ
      (fun c => Γ.alloc (playAt β (Function.update x i s)) c i * v c i w) (Finset.mem_univ a₀)]
  have h4 := h (Function.update x i y') i (β i z')
  have h5 := h (Function.update x i z') i (β i y')
  rw [← playAt_update_signal, Function.update_idem, hpay, hpay, hay, haz, hsum] at h4
  rw [← playAt_update_signal, Function.update_idem, hpay, hpay, hay, haz, hsum] at h5
  rw [hf] at h4 h5
  linarith

/-- The values of the nonseparable example: buyer 1 values each object at the own signal for it.
Buyer 2 has the value `x_a^2 + x_b^1 / 2` for the first object, which depends on the signal of buyer
1 for the second one, and the value `x_b^2` for the second object. -/
noncomputable def nonseparableValue (a i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  if a = 0 ∧ i = 1 then (x 1 : Fin 2 → ℝ) 0 + (x 0 : Fin 2 → ℝ) 1 / 2 else (x i : Fin 2 → ℝ) a

/-- **p. 265** (Krishna): "in general, the valuations need not be separable. In that case,
efficiency cannot be attained." An example with two buyers, two objects and signals in the unit
square: the value of the first object to buyer 2 is `x_a^2 + x_b^1 / 2`, all other values depend
only on the signal of the same buyer for the same object. No mechanism has an efficient ex post
equilibrium. -/
theorem claim_18_nonseparable_example {B : Fin 2 → Type*} (Γ : ObjectMechanism (Fin 2) B)
    (β : ∀ i : Fin 2, unitSquare i → B i) :
    ¬ (IsObjectExPostEq Γ nonseparableValue β ∧
      ∀ a, EfficientRule (nonseparableValue a) fun x => Γ.alloc (playAt β x) a) := by
  rintro ⟨h, he⟩
  -- `x¹ = (1/2, 1/2)` and `x² = (1/4, 1/4)`
  let q : unitSquare (1 : Fin 2) :=
    ⟨fun _ => 1 / 4, fun _ => by simp, fun _ => by simp only [Pi.one_apply]; norm_num⟩
  let x : ∀ j : Fin 2, unitSquare j := Function.update (fun j => centre j) 1 q
  have hx0 : x 0 = centre 0 := Function.update_of_ne (by decide) _ _
  have hx1 : x 1 = q := Function.update_self _ _ _
  have hu : ∀ z : unitSquare (0 : Fin 2), Function.update x 0 z 1 = q := fun z => by
    rw [Function.update_of_ne (by decide), hx1]
  have hc : ∀ a s : Fin 2 → ℝ, ∀ r : ℝ, ContinuousAt (fun z => a ⬝ᵥ z + r) s := fun a s r =>
    (hasSignalGradient_affine a s r).continuousAt
  have hv00 : OwnGradient (nonseparableValue 0 0) 0 x ![1, 0] :=
    ⟨fun z => ![1, 0] ⬝ᵥ z + 0, fun z => by
      simp [nonseparableValue, dotProduct, Fin.sum_univ_two], hasSignalGradient_affine _ _ _⟩
  have hv01 : OwnGradient (nonseparableValue 0 1) 0 x ![0, 1 / 2] :=
    ⟨fun z => ![0, 1 / 2] ⬝ᵥ z + 1 / 4, fun z => by
      simp only [nonseparableValue, and_self, ↓reduceIte, hu, Function.update_self, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, q]
      ring, hasSignalGradient_affine _ _ _⟩
  have hres := claim_18_nonseparable (a₀ := 0) (i := 0) (j := 1) (m := fun _ => 0) h he
    (by decide) (x := x) (by rw [hx0]; exact centre_interior 0) hv00 hv01 ?_ ?_ ?_
  · rcases hres with h1 | ⟨c, -, h1⟩
    · have := congrFun h1 0
      simp at this
    · have := congrFun h1 1
      simp at this
  · simp only [nonseparableValue, and_self, ↓reduceIte, hx0, hx1, q, centre, zero_ne_one,
      and_false]
    norm_num
  · intro k h0 h1
    omega
  · intro c hc0 k
    obtain rfl : c = 1 := by omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · refine ⟨⟨fun z => ![0, 1] ⬝ᵥ z + 0, fun z => ?_, hc _ _ _⟩, fun h1 => absurd rfl h1⟩
      simp [nonseparableValue, dotProduct, Fin.sum_univ_two]
    · refine ⟨⟨fun z => ![0, 0] ⬝ᵥ z + 1 / 4, fun z => ?_, hc _ _ _⟩, fun _ => ?_⟩
      · simp only [nonseparableValue, one_ne_zero, false_and, ↓reduceIte, hu, q, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [nonseparableValue, one_ne_zero, false_and, ↓reduceIte, hx0, hx1, q, centre]
        norm_num

/-- Private values that are not separable: object `a` is worth `x_a^i + x_c^i / 2` to buyer `i`,
where `c` is the other object. -/
noncomputable def mixedValue (a i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  (x i : Fin 2 → ℝ) a + (x i : Fin 2 → ℝ) (Fin.rev a) / 2

/-- **p. 265** (Krishna), as a statement about all nonseparable values, is false: "in general, the
valuations need not be separable and buyers' valuations for object `a` may depend on both `x_a^i`
and `x_b^i`. In that case, efficiency cannot be attained." The private values
`x_a^i + x_c^i / 2` depend on both signals, but there is a direct mechanism with truth-telling as an
efficient ex post equilibrium, a second-price auction for each object. What is not possible in
general is to extract two different numbers for the same object. -/
theorem claim_18_nonseparable_printed_false :
    ∃ Γ : ObjectMechanism (Fin 2) fun j : Fin 2 => unitSquare j,
      IsObjectExPostEq Γ mixedValue (truthful _) ∧
        ∀ a, EfficientRule (mixedValue a) fun x => Γ.alloc x a := by
  set V : Valuations (Fin 2) := Valuations.linear (fun i j => if i = j then 1 else 0)
    (fun _ => 3 / 2) (fun _ => by norm_num) (fun i j => by split_ifs <;> norm_num)
    (fun i => by simp) with hVdef
  have hV : V.SingleCrossing := linear_singleCrossing fun i j hij => by simp [hij]
  let τ : Fin 2 → ∀ i : Fin 2, unitSquare i → SignalOf V i := fun a i z =>
    ⟨(z : Fin 2 → ℝ) a + (z : Fin 2 → ℝ) (Fin.rev a) / 2, by
      have h0 := z.2.1 a
      have h1 := z.2.1 (Fin.rev a)
      have h2 := z.2.2 a
      have h3 := z.2.2 (Fin.rev a)
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h2 h3
      constructor
      · linarith
      · change _ ≤ (3 / 2 : ℝ)
        linarith⟩
  have hval : ∀ a, (fun (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) =>
      valueOf V i (playAt (τ a) x)) = mixedValue a := by
    intro a
    funext i x
    have h1 : ∀ r : ∀ j, SignalOf V j, valueOf V i r =
        ∑ j, (if i = j then (1 : ℝ) else 0) * (r j : ℝ) := fun r => rfl
    simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have key := fun a => claim_18_statistic hV (τ a)
  simp only [hval] at key
  exact ⟨objectwise fun a => directOf (generalizedVCG V) (τ a),
    objectwise_exPost fun a => (key a).1, fun a => (key a).2⟩

end Krishna.MultipleInterdependent

set_option linter.style.longLine false
#print axioms Krishna.MultipleInterdependent.MultiunitValuations
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.mk
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.ω
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.ω_pos
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.dv
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.hasFDeriv
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.dv_cont
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_zero_nonneg
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.decreasing
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.dv_nonneg
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.dv_own_pos
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.box
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.marginals
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.marginals_antitone
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.slice
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_cont
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_mono
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_strict
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.zero_mem
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_nonneg
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.equation_18_1
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.SingleCrossing
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.amongHighest_iff
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.singleCrossing_one_iff
#print axioms Krishna.MultipleInterdependent.linearUnits
#print axioms Krishna.MultipleInterdependent.linearUnits_singleCrossing
#print axioms Krishna.MultipleInterdependent.multiunit_instance
#print axioms Krishna.MultipleInterdependent.orderStat_add_const
#print axioms Krishna.MultipleInterdependent.continuous_orderStat
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.competingValues
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.competingValues_le_iff
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.competingValues_lt_iff
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.amongHighest_of_competing
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.SingleCrossing.near
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_crosses_locally
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.continuousOn_update
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.competingValues_continuousOn
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.competing_raise
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_crosses_once
#print axioms Krishna.MultipleInterdependent.twiceCrossingValue
#print axioms Krishna.MultipleInterdependent.twiceCrossingDeriv
#print axioms Krishna.MultipleInterdependent.twiceCrossing
#print axioms Krishna.MultipleInterdependent.twiceCrossing_singleCrossing
#print axioms Krishna.MultipleInterdependent.claim_18_crosses_once_printed_false
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.winningSignals
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.threshold
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.price
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.RaisesAbove
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.SingleCrossing.raisesAbove
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.winningSignals_update
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.threshold_update
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.price_update
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.mem_winningSignals_self
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.threshold_isLeast
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.le_competing_threshold
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_threshold_value
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_update_mono
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.v_update_strict
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.price_le
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.RaisesAbove.le_price
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_thresholds_monotone
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_surplus
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_next_threshold
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.vcgPayoff
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.RaisesAbove.no_regret
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.vcgPayoff_truthful_nonneg
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.proposition_18_1_raisesAbove
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.proposition_18_1
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.proposition_18_1_nonneg
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_units_monotone
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.measurable_marginals
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.threshold_mem
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.RaisesAbove.winning_upward
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.RaisesAbove.measurable_price
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.vcgGame
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.proposition_18_1_game
#print axioms Krishna.MultipleInterdependent.MultiunitValuations.claim_18_private_values
#print axioms Krishna.MultipleInterdependent.claim_18_vickrey_prices
#print axioms Krishna.MultipleInterdependent.competing_two
#print axioms Krishna.MultipleInterdependent.claim_18_decomposition
#print axioms Krishna.MultipleInterdependent.pairedUnit
#print axioms Krishna.MultipleInterdependent.pairedUnit_other
#print axioms Krishna.MultipleInterdependent.pairedUnit_v_self
#print axioms Krishna.MultipleInterdependent.pairedUnit_v_other
#print axioms Krishna.MultipleInterdependent.amongHighest_of_paired
#print axioms Krishna.MultipleInterdependent.pairedUnit_singleCrossing
#print axioms Krishna.MultipleInterdependent.pairedUnit_paths
#print axioms Krishna.MultipleInterdependent.unitBid
#print axioms Krishna.MultipleInterdependent.unitBid_other
#print axioms Krishna.MultipleInterdependent.unitBid_nonneg
#print axioms Krishna.MultipleInterdependent.equation_18_3
#print axioms Krishna.MultipleInterdependent.unitBid_strictMono
#print axioms Krishna.MultipleInterdependent.unitBid_antitone
#print axioms Krishna.MultipleInterdependent.unitBid_wins
#print axioms Krishna.MultipleInterdependent.unitBid_loses
#print axioms Krishna.MultipleInterdependent.breakEvenBids
#print axioms Krishna.MultipleInterdependent.breakEvenBids_signs
#print axioms Krishna.MultipleInterdependent.breakEvenBids_optimal
#print axioms Krishna.MultipleInterdependent.breakEvenBids_efficient
#print axioms Krishna.MultipleInterdependent.proposition_18_2_strategy
#print axioms Krishna.MultipleInterdependent.proposition_18_2
#print axioms Krishna.MultipleInterdependent.proposition_18_2_instance
#print axioms Krishna.MultipleInterdependent.measurable_breakEvenBids
#print axioms Krishna.MultipleInterdependent.breakEvenBids_bounds
#print axioms Krishna.MultipleInterdependent.measurable_breakEvenBids_payoff
#print axioms Krishna.MultipleInterdependent.proposition_18_2_game
#print axioms Krishna.MultipleInterdependent.claim_18_ausubel
#print axioms Krishna.MultipleInterdependent.claim_18_ausubel_game
#print axioms Krishna.MultipleInterdependent.unitFactor
#print axioms Krishna.MultipleInterdependent.threeWeight
#print axioms Krishna.MultipleInterdependent.unitFactor_pos
#print axioms Krishna.MultipleInterdependent.threeWeight_nonneg
#print axioms Krishna.MultipleInterdependent.threeBidderValues
#print axioms Krishna.MultipleInterdependent.threeBidderValues_singleCrossing
#print axioms Krishna.MultipleInterdependent.threeBidderValues_total
#print axioms Krishna.MultipleInterdependent.isWinning_swap
#print axioms Krishna.MultipleInterdependent.threeBidder_efficient
#print axioms Krishna.MultipleInterdependent.claim_18_vickrey_three_bidders
#print axioms Krishna.MultipleInterdependent.unitDemand
#print axioms Krishna.MultipleInterdependent.unitDemand_apply
#print axioms Krishna.MultipleInterdependent.claim_18_unit_demand
#print axioms Krishna.MultipleInterdependent.claim_18_unit_demand_optimal
#print axioms Krishna.MultipleInterdependent.claim_18_unit_demand_end
#print axioms Krishna.MultipleInterdependent.clockStep_congr
#print axioms Krishna.MultipleInterdependent.unitDemandValues
#print axioms Krishna.MultipleInterdependent.unitDemandValues_v
#print axioms Krishna.MultipleInterdependent.example_18_1_singleCrossing
#print axioms Krishna.MultipleInterdependent.demandValues
#print axioms Krishna.MultipleInterdependent.example181Strategies
#print axioms Krishna.MultipleInterdependent.allocWelfare_demandValues
#print axioms Krishna.MultipleInterdependent.example181_path
#print axioms Krishna.MultipleInterdependent.example181_end
#print axioms Krishna.MultipleInterdependent.example_18_1
#print axioms Krishna.MultipleInterdependent.example_18_1_dropout
#print axioms Krishna.MultipleInterdependent.gradientForm
#print axioms Krishna.MultipleInterdependent.gradientForm_apply
#print axioms Krishna.MultipleInterdependent.HasSignalGradient
#print axioms Krishna.MultipleInterdependent.HasSignalGradient.partial_deriv
#print axioms Krishna.MultipleInterdependent.exists_direction
#print axioms Krishna.MultipleInterdependent.gradient_weak_iff
#print axioms Krishna.MultipleInterdependent.gradient_strict_iff
#print axioms Krishna.MultipleInterdependent.HasSignalGradient.increases
#print axioms Krishna.MultipleInterdependent.exists_reversal
#print axioms Krishna.MultipleInterdependent.claim_18_monotone
#print axioms Krishna.MultipleInterdependent.claim_18_pivotal
#print axioms Krishna.MultipleInterdependent.OwnGradient
#print axioms Krishna.MultipleInterdependent.OwnContinuous
#print axioms Krishna.MultipleInterdependent.equation_18_4
#print axioms Krishna.MultipleInterdependent.proposition_18_3
#print axioms Krishna.MultipleInterdependent.proposition_18_3_nonneg
#print axioms Krishna.MultipleInterdependent.proposition_18_3_impossible
#print axioms Krishna.MultipleInterdependent.claim_18_non_generic
#print axioms Krishna.MultipleInterdependent.claim_18_statistic
#print axioms Krishna.MultipleInterdependent.unitSquare
#print axioms Krishna.MultipleInterdependent.centre
#print axioms Krishna.MultipleInterdependent.centre_interior
#print axioms Krishna.MultipleInterdependent.hasSignalGradient_affine
#print axioms Krishna.MultipleInterdependent.meanSignal
#print axioms Krishna.MultipleInterdependent.meanValue
#print axioms Krishna.MultipleInterdependent.meanStatistic
#print axioms Krishna.MultipleInterdependent.proposition_18_3_printed_false
#print axioms Krishna.MultipleInterdependent.middleValue
#print axioms Krishna.MultipleInterdependent.middleMechanism
#print axioms Krishna.MultipleInterdependent.claim_18_three_way_tie
#print axioms Krishna.MultipleInterdependent.equation_18_4_printed_false
#print axioms Krishna.MultipleInterdependent.claim_18_equal_gradients_strict
#print axioms Krishna.MultipleInterdependent.claim_18_same_value
#print axioms Krishna.MultipleInterdependent.oneInformed
#print axioms Krishna.MultipleInterdependent.oneInformedValue
#print axioms Krishna.MultipleInterdependent.informedSignal
#print axioms Krishna.MultipleInterdependent.oneInformed_eq
#print axioms Krishna.MultipleInterdependent.oneInformed_alloc
#print axioms Krishna.MultipleInterdependent.example_18_2_payments
#print axioms Krishna.MultipleInterdependent.example_18_2_choice
#print axioms Krishna.MultipleInterdependent.example_18_2_constraints
#print axioms Krishna.MultipleInterdependent.example_18_2
#print axioms Krishna.MultipleInterdependent.example_18_2_exPost
#print axioms Krishna.MultipleInterdependent.sumValue
#print axioms Krishna.MultipleInterdependent.squareSignal
#print axioms Krishna.MultipleInterdependent.example_18_sum_effects
#print axioms Krishna.MultipleInterdependent.example_18_sum
#print axioms Krishna.MultipleInterdependent.example_18_sum_bayesian
#print axioms Krishna.MultipleInterdependent.uniformSquare
#print axioms Krishna.MultipleInterdependent.uniformSquare_prob
#print axioms Krishna.MultipleInterdependent.example_18_sum_uniform
#print axioms Krishna.MultipleInterdependent.ObjectMechanism
#print axioms Krishna.MultipleInterdependent.ObjectMechanism.mk
#print axioms Krishna.MultipleInterdependent.ObjectMechanism.alloc
#print axioms Krishna.MultipleInterdependent.ObjectMechanism.pay
#print axioms Krishna.MultipleInterdependent.objectPayoff
#print axioms Krishna.MultipleInterdependent.IsObjectExPostEq
#print axioms Krishna.MultipleInterdependent.claim_18_welfare
#print axioms Krishna.MultipleInterdependent.objectwise
#print axioms Krishna.MultipleInterdependent.objectwise_payoff
#print axioms Krishna.MultipleInterdependent.objectwise_exPost
#print axioms Krishna.MultipleInterdependent.separableValue
#print axioms Krishna.MultipleInterdependent.objectVCG
#print axioms Krishna.MultipleInterdependent.proposition_18_4
#print axioms Krishna.MultipleInterdependent.proposition_18_4_welfare
#print axioms Krishna.MultipleInterdependent.proposition_18_4_instance
#print axioms Krishna.MultipleInterdependent.SequencePlan
#print axioms Krishna.MultipleInterdependent.sequencePlay
#print axioms Krishna.MultipleInterdependent.claim_18_sequence
#print axioms Krishna.MultipleInterdependent.claim_18_sequence_averageCrossing
#print axioms Krishna.MultipleInterdependent.claim_18_nonseparable
#print axioms Krishna.MultipleInterdependent.nonseparableValue
#print axioms Krishna.MultipleInterdependent.claim_18_nonseparable_example
#print axioms Krishna.MultipleInterdependent.mixedValue
#print axioms Krishna.MultipleInterdependent.claim_18_nonseparable_printed_false
