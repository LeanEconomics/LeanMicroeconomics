/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaEnglishEfficiency.ValuationExamples
import KrishnaMultiunitPrivate.SealedBidAuctions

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
