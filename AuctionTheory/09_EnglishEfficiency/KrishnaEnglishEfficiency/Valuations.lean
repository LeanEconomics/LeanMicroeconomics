/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# Interdependent valuations and crossing conditions

Krishna, *Auction Theory*, Sections 9.1 and 9.3, pp. 130-136, and Problem 9.2, p. 144.

* `Valuations ι`: the standing assumptions of Chapter 9. Signals lie in the box `∏ [0, ω_i]`; each
  value `v_i` is continuously differentiable there, with one-sided derivatives at the boundary;
  `v_i(0) = 0`, `∂v_i/∂x_j ≥ 0` and `∂v_i/∂x_i > 0`. The partial derivatives are the field `dv`,
  and `equation_9_2` identifies them with derivatives in one variable.
* `SingleCrossing` (9.1) and `AverageCrossing` (9.4), and their versions for arbitrary functions,
  `SingleCrossingOn` and `AverageCrossingOn`.
* `equation_9_5`, `averageCrossing_singleCrossing`, `averageCrossing_iff_singleCrossing`.
* `singleCrossing_raise`: if `j` has a maximal value, then after an increase of `x_j` alone he has
  the only maximal value. This is how the condition is used (Figure 9.1).
* Separable and private values satisfy the average crossing condition; pure common values violate
  the single crossing condition.
* `Valuations.linear`: linear valuations, which supply instances and examples.
* `problem_9_2`: ordinality. "Increasing" must mean a positive derivative
  (`problem_9_2_printed_false`).
-/

namespace Krishna.EnglishEfficiency

variable {ι : Type*}

/-- The value of bidder `l` is maximal at the signals `x`. -/
def IsMaximal (v : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (l : ι) : Prop := ∀ k, v k x ≤ v l x

/-- **Single crossing condition** (Krishna, (9.1), p. 130) for functions `v` with partial
derivatives `dv i j = ∂v_i/∂x_j` on a set `B` of signals: `∂v_j/∂x_j > ∂v_i/∂x_j` wherever the
values of `i` and `j` are equal and maximal. -/
def SingleCrossingOn (B : Set (ι → ℝ)) (v : ι → (ι → ℝ) → ℝ) (dv : ι → ι → (ι → ℝ) → ℝ) :
    Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ B, IsMaximal v x i → IsMaximal v x j → dv i j x < dv j j x

/-- The average over the bidders in `A` (Krishna, p. 134). It is used for values and for partial
derivatives. -/
noncomputable def average (A : Finset ι) (f : ι → ℝ) : ℝ := 1 / (A.card : ℝ) * ∑ i ∈ A, f i

/-- **Average crossing condition** (Krishna, (9.4), p. 134) for functions `v` with partial
derivatives `dv` on a set `B`: for every set `A` of bidders and `i ≠ j` in `A`, the influence of
`x_j` on `v_i` is less than its influence on the average of the values in `A`, wherever the values
of all bidders in `A` are maximal. -/
def AverageCrossingOn (B : Set (ι → ℝ)) (v : ι → (ι → ℝ) → ℝ) (dv : ι → ι → (ι → ℝ) → ℝ) :
    Prop :=
  ∀ A : Finset ι, ∀ x ∈ B, (∀ l ∈ A, IsMaximal v x l) →
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → dv i j x < average A fun k => dv k j x

/-- The inequality of the average crossing condition, multiplied by the number of bidders. -/
theorem lt_average_iff {A : Finset ι} (hA : A.Nonempty) {f : ι → ℝ} {t : ℝ} :
    t < average A f ↔ t * (A.card : ℝ) < ∑ k ∈ A, f k := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [average, one_div, inv_mul_eq_div, lt_div_iff₀ hc]

/-- Krishna, p. 134: not all influences can be below average, so the influence of `x_j` on `v_j`
is above average. -/
theorem average_lt_of_others_lt {A : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ A)
    (h2 : ∃ i ∈ A, i ≠ j) (h : ∀ i ∈ A, i ≠ j → f i < average A f) : average A f < f j := by
  classical
  by_contra hc
  obtain ⟨i, hi, hij⟩ := h2
  have hA : A.Nonempty := ⟨j, hj⟩
  have hc0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 : ∑ k ∈ A, f k < ∑ _k ∈ A, average A f := by
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨i, hi, h i hi hij⟩
    by_cases hkj : k = j
    · rw [hkj]; exact not_lt.1 hc
    · exact (h k hk hkj).le
  rw [Finset.sum_const, nsmul_eq_mul, average, ← mul_assoc, mul_one_div_cancel hc0.ne',
    one_mul] at h1
  exact lt_irrefl _ h1

/-- **(9.5)** (Krishna, p. 134): under the average crossing condition
`∂v_j/∂x_j > ∂v̄_A/∂x_j > ∂v_i/∂x_j` for `i ≠ j` in `A`, wherever the values in `A` are
maximal. -/
theorem equation_9_5 {B : Set (ι → ℝ)} {v : ι → (ι → ℝ) → ℝ} {dv : ι → ι → (ι → ℝ) → ℝ}
    (h : AverageCrossingOn B v dv) {A : Finset ι} {x : ι → ℝ} (hx : x ∈ B)
    (hA : ∀ l ∈ A, IsMaximal v x l) {i j : ι} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    (average A fun k => dv k j x) < dv j j x ∧ dv i j x < average A fun k => dv k j x :=
  ⟨average_lt_of_others_lt (f := fun k => dv k j x) hj ⟨i, hi, hij⟩
    fun k hk hkj => h A x hx hA k hk j hj hkj, h A x hx hA i hi j hj hij⟩

/-- **Average crossing implies single crossing** (Krishna, p. 134). -/
theorem averageCrossing_singleCrossing {B : Set (ι → ℝ)} {v : ι → (ι → ℝ) → ℝ}
    {dv : ι → ι → (ι → ℝ) → ℝ} (h : AverageCrossingOn B v dv) : SingleCrossingOn B v dv := by
  classical
  intro i j hij x hx hi hj
  have := equation_9_5 h (A := {i, j}) hx (by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hi
    · rw [Finset.mem_singleton.1 hl]; exact hj)
    (Finset.mem_insert_self i _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hij
  exact this.2.trans this.1

/-- **With two bidders the conditions are equivalent** (Krishna, p. 134). -/
theorem averageCrossing_iff_singleCrossing [Fintype ι] (h2 : Fintype.card ι = 2)
    {B : Set (ι → ℝ)} {v : ι → (ι → ℝ) → ℝ} {dv : ι → ι → (ι → ℝ) → ℝ} :
    AverageCrossingOn B v dv ↔ SingleCrossingOn B v dv := by
  classical
  refine ⟨averageCrossing_singleCrossing, fun h A x hx hA i hi j hj hij => ?_⟩
  have hAeq : A = {i, j} := by
    have hsub : ({i, j} : Finset ι) ⊆ A := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi
      · rwa [Finset.mem_singleton.1 hk]
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hij, ← h2]
    exact Finset.card_le_univ A
  rw [lt_average_iff ⟨i, hi⟩, hAeq, Finset.sum_pair hij, Finset.card_pair hij]
  have := h i j hij x hx (hA i hi) (hA j hj)
  push_cast
  linarith

/-- **Interdependent valuations** (Krishna, p. 130). Bidder `i`'s signal lies in `[0, ω_i]`, and
his value `v_i(x)` is a continuously differentiable function of all signals on the closed box, with
partial derivatives `dv i j = ∂v_i/∂x_j`. Moreover `v_i(0) = 0`, `∂v_i/∂x_j ≥ 0`, and
`∂v_i/∂x_i > 0`. -/
structure Valuations (ι : Type*) [Fintype ι] where
  ω : ι → ℝ
  ω_pos : ∀ i, 0 < ω i
  v : ι → (ι → ℝ) → ℝ
  dv : ι → ι → (ι → ℝ) → ℝ
  hasFDeriv : ∀ i, ∀ x ∈ Set.Icc 0 ω, HasFDerivWithinAt (v i)
    (∑ j, dv i j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) (Set.Icc 0 ω) x
  dv_cont : ∀ i j, ContinuousOn (dv i j) (Set.Icc 0 ω)
  v_zero : ∀ i, v i 0 = 0
  dv_nonneg : ∀ i j, ∀ x ∈ Set.Icc 0 ω, 0 ≤ dv i j x
  dv_own_pos : ∀ i, ∀ x ∈ Set.Icc 0 ω, 0 < dv i i x

variable [Fintype ι]

namespace Valuations

variable (V : Valuations ι)

/-- The set of signal profiles, `∏_i [0, ω_i]`. -/
abbrev box : Set (ι → ℝ) := Set.Icc 0 V.ω

/-- The zero profile is a signal profile. -/
theorem zero_mem : (0 : ι → ℝ) ∈ V.box := ⟨le_rfl, fun i => (V.ω_pos i).le⟩

/-- The highest signals form a signal profile. -/
theorem omega_mem : V.ω ∈ V.box := ⟨fun i => (V.ω_pos i).le, le_rfl⟩

/-- The set of signal profiles is convex. -/
theorem convex_box : Convex ℝ V.box := convex_Icc 0 V.ω

/-- Values are continuous. -/
theorem v_cont (i : ι) : ContinuousOn (V.v i) V.box := fun x hx =>
  (V.hasFDeriv i x hx).continuousWithinAt

/-- **Single crossing condition** (Krishna, (9.1), p. 130). -/
def SingleCrossing : Prop := SingleCrossingOn V.box V.v V.dv

/-- **Average crossing condition** (Krishna, (9.4), p. 134). -/
def AverageCrossing : Prop := AverageCrossingOn V.box V.v V.dv

/-- A mean value theorem for each value function. -/
theorem mean_value (i : ι) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) :
    ∃ z ∈ segment ℝ x y, V.v i y - V.v i x = ∑ j, V.dv i j z * (y j - x j) := by
  obtain ⟨z, hz, h⟩ := domain_mvt (V.hasFDeriv i) V.convex_box hx hy
  refine ⟨z, hz, h.trans ?_⟩
  simp

/-- Values are nondecreasing in all signals. -/
theorem v_mono (i : ι) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxy : x ≤ y) :
    V.v i x ≤ V.v i y := by
  obtain ⟨z, hz, h⟩ := V.mean_value i hx hy
  have hzb := V.convex_box.segment_subset hx hy hz
  have : 0 ≤ ∑ j, V.dv i j z * (y j - x j) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (V.dv_nonneg i j z hzb) (sub_nonneg.2 (hxy j))
  linarith

/-- Values are strictly increasing in the bidder's own signal. -/
theorem v_strict (i : ι) {x y : ι → ℝ} (hx : x ∈ V.box) (hy : y ∈ V.box) (hxy : x ≤ y)
    (hi : x i < y i) : V.v i x < V.v i y := by
  obtain ⟨z, hz, h⟩ := V.mean_value i hx hy
  have hzb := V.convex_box.segment_subset hx hy hz
  have : 0 < ∑ j, V.dv i j z * (y j - x j) := Finset.sum_pos'
    (fun j _ => mul_nonneg (V.dv_nonneg i j z hzb) (sub_nonneg.2 (hxy j)))
    ⟨i, Finset.mem_univ i, mul_pos (V.dv_own_pos i z hzb) (sub_pos.2 hi)⟩
  linarith

/-- Values are nonnegative. -/
theorem v_nonneg (i : ι) {x : ι → ℝ} (hx : x ∈ V.box) : 0 ≤ V.v i x := by
  rw [← V.v_zero i]
  exact V.v_mono i V.zero_mem hx hx.1

variable [DecidableEq ι]

omit [Fintype ι] in
/-- Changing one signal within its range. -/
theorem update_mem_Icc {ω x : ι → ℝ} (hx : x ∈ Set.Icc 0 ω) {j : ι} {t : ℝ}
    (ht : t ∈ Set.Icc 0 (ω j)) : Function.update x j t ∈ Set.Icc 0 ω := by
  constructor
  · intro k
    by_cases h : k = j
    · subst h; simpa using ht.1
    · simpa [h] using hx.1 k
  · intro k
    by_cases h : k = j
    · subst h; simpa using ht.2
    · simpa [h] using hx.2 k

/-- **(9.2)** (Krishna, p. 131): `v'_ij(x)` is the derivative of `v_i` with respect to `x_j`, the
other signals being fixed (one-sided at the ends of `[0, ω_j]`). -/
theorem equation_9_2 (i j : ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    HasDerivWithinAt (fun t => V.v i (Function.update x j t)) (V.dv i j x) (Set.Icc 0 (V.ω j))
      (x j) := by
  have h1 : HasDerivWithinAt (Function.update x j) (Pi.single j 1) (Set.Icc 0 (V.ω j)) (x j) :=
    (hasDerivAt_update x j (x j)).hasDerivWithinAt
  have h2 := V.hasFDeriv i x hx
  rw [← Function.update_eq_self j x] at h2
  have h3 := h2.comp_hasDerivWithinAt (x j) h1 (fun t ht => update_mem_Icc hx ht)
  have h4 : (∑ k, V.dv i k (Function.update x j (x j)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) (Pi.single j 1) = V.dv i j x := by
    simp [Pi.single_apply]
  rw [h4] at h3
  exact h3

/-- The derivative within `[0, ω_j]` is unique. -/
theorem dv_unique {i j : ι} {x : ι → ℝ} (hx : x ∈ V.box) {d : ℝ}
    (h : HasDerivWithinAt (fun t => V.v i (Function.update x j t)) d (Set.Icc 0 (V.ω j)) (x j)) :
    V.dv i j x = d :=
  (uniqueDiffOn_Icc (V.ω_pos j) (x j) ⟨hx.1 j, hx.2 j⟩).eq_deriv _ (V.equation_9_2 i j hx) h

/-- The average of the influences of `x_j` is its influence on the average value `v̄_A`
(Krishna, p. 134). -/
theorem hasDeriv_average (A : Finset ι) (j : ι) {x : ι → ℝ} (hx : x ∈ V.box) :
    HasDerivWithinAt (fun t => average A fun i => V.v i (Function.update x j t))
      (average A fun i => V.dv i j x) (Set.Icc 0 (V.ω j)) (x j) := by
  unfold average
  exact (HasDerivWithinAt.fun_sum fun i _ => V.equation_9_2 (x := x) i j hx).const_mul _

/-! ### Using the single crossing condition -/

variable {V}

omit [DecidableEq ι] in
/-- Near a point where `i` and `j` both have maximal values, an increase of `x_j` alone raises
`v_j` by more than `v_i`. -/
theorem SingleCrossing.local_gain (h : V.SingleCrossing) {i j : ι} (hij : i ≠ j) {x : ι → ℝ}
    (hx : x ∈ V.box) (hi : IsMaximal V.v x i) (hj : IsMaximal V.v x j) :
    ∃ ε > 0, ∀ y ∈ V.box, ∀ z ∈ V.box, dist y x < ε → dist z x < ε → (∀ k, k ≠ j → y k = z k) →
      y j < z j → V.v i z - V.v i y < V.v j z - V.v j y := by
  have hlt := h i j hij x hx hi hj
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  have h1 := (V.dv_cont i j x hx).eventually_lt continuousWithinAt_const hm1
  have h2 := continuousWithinAt_const.eventually_lt (V.dv_cont j j x hx) hm2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  refine ⟨ε, hε, fun y hy z hz hyx hzx hoff hyz => ?_⟩
  have hseg : segment ℝ y z ⊆ Metric.ball x ε ∩ V.box := fun u hu =>
    ⟨(convex_ball x ε).segment_subset hyx hzx hu, V.convex_box.segment_subset hy hz hu⟩
  have hsum : ∀ (l : ι) (u : ι → ℝ), ∑ k, V.dv l k u * (z k - y k) = V.dv l j u * (z j - y j) :=
    fun l u => Finset.sum_eq_single j (fun k _ hk => by rw [hoff k hk, sub_self, mul_zero])
      fun hj => absurd (Finset.mem_univ j) hj
  obtain ⟨u, hu, hu'⟩ := V.mean_value i hy hz
  obtain ⟨w, hw, hw'⟩ := V.mean_value j hy hz
  rw [hu', hw', hsum, hsum]
  exact mul_lt_mul_of_pos_right ((hball (hseg hu)).1.trans (hball (hseg hw)).2) (sub_pos.2 hyz)

/-- **How single crossing is used** (Krishna, Figure 9.1, pp. 131-132): if the value of `j` is
maximal at `x` and `x_j` alone increases, the value of `j` becomes strictly higher than all
others. In particular `v_j` and `v_i`, as functions of `x_j`, cross at most once at the top. -/
theorem singleCrossing_raise (h : V.SingleCrossing) {j : ι} {x : ι → ℝ} (hx : x ∈ V.box)
    (hj : IsMaximal V.v x j) {t : ℝ} (ht : x j < t) (ht' : t ≤ V.ω j) {i : ι} (hij : i ≠ j) :
    V.v i (Function.update x j t) < V.v j (Function.update x j t) := by
  have hmem : ∀ s ∈ Set.Icc (x j) t, Function.update x j s ∈ V.box := fun s hs =>
    update_mem_Icc hx ⟨(hx.1 j).trans hs.1, hs.2.trans ht'⟩
  have hupd : Continuous (Function.update x j) := continuous_const.update j continuous_id
  have hcont : ∀ k, ContinuousOn (fun s => V.v k (Function.update x j s)) (Set.Icc (x j) t) :=
    fun k => (V.v_cont k).comp hupd.continuousOn hmem
  -- local comparison along the path
  have hloc : ∀ s ∈ Set.Icc (x j) t, IsMaximal V.v (Function.update x j s) j → ∀ k, k ≠ j →
      V.v k (Function.update x j s) = V.v j (Function.update x j s) → ∃ δ > 0,
        ∀ r ∈ Set.Icc (x j) t, ∀ r' ∈ Set.Icc (x j) t, |r - s| < δ → |r' - s| < δ → r < r' →
          V.v k (Function.update x j r') - V.v k (Function.update x j r) <
            V.v j (Function.update x j r') - V.v j (Function.update x j r) := by
    intro s hs hmax k hk heq
    obtain ⟨ε, hε, hg⟩ := h.local_gain hk (hmem s hs) (fun l => heq ▸ hmax l) hmax
    obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hupd s ε hε
    refine ⟨δ, hδ, fun r hr r' hr' hrs hrs' hlt => ?_⟩
    refine hg _ (hmem r hr) _ (hmem r' hr') (hd r hrs) (hd r' hrs') (fun l hl => ?_) (by simpa)
    simp [hl]
  have hweak : Set.Icc (x j) t ⊆ {s | IsMaximal V.v (Function.update x j s) j} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simpa using hj) ?_
    · have : {s | IsMaximal V.v (Function.update x j s) j} ∩ Set.Icc (x j) t =
          Set.Icc (x j) t ∩ ⋂ k, {s ∈ Set.Icc (x j) t |
            V.v k (Function.update x j s) ≤ V.v j (Function.update x j s)} := by
        ext s
        exact ⟨fun h => ⟨h.2, Set.mem_iInter.2 fun k => ⟨h.2, h.1 k⟩⟩,
          fun h => ⟨fun k => (Set.mem_iInter.1 h.2 k).2, h.1⟩⟩
      rw [this]
      exact isClosed_Icc.inter (isClosed_iInter fun k =>
        isClosed_Icc.isClosed_le (hcont k) (hcont j))
    · rintro s ⟨hs, hs'⟩
      have hsI : s ∈ Set.Icc (x j) t := Set.Ico_subset_Icc_self hs'
      have hIoc : ∀ᶠ r in nhdsWithin s (Set.Ioi s), r ∈ Set.Ioc s t := Ioc_mem_nhdsGT hs'.2
      have : ∀ᶠ r in nhdsWithin s (Set.Ioi s), ∀ k,
          V.v k (Function.update x j r) ≤ V.v j (Function.update x j r) := by
        rw [Filter.eventually_all]
        intro k
        by_cases hk : k = j
        · exact Filter.Eventually.of_forall fun r => by rw [hk]
        rcases (hs k).lt_or_eq with hlt | heq
        · have h1 := (hcont k s hsI).eventually_lt (hcont j s hsI) hlt
          have hle : nhdsWithin s (Set.Ioi s) ≤ nhdsWithin s (Set.Icc (x j) t) := by
            refine nhdsWithin_le_of_mem ?_
            filter_upwards [hIoc] with r hr
            exact ⟨hs'.1.trans hr.1.le, hr.2⟩
          exact (h1.filter_mono hle).mono fun r hr => hr.le
        · obtain ⟨δ, hδ, hd⟩ := hloc s hsI hs k hk heq
          have hball : ∀ᶠ r in nhdsWithin s (Set.Ioi s), |r - s| < δ :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)
          filter_upwards [hIoc, hball] with r hr hrδ
          have := hd s hsI r ⟨hs'.1.trans hr.1.le, hr.2⟩ (by simpa using hδ) hrδ hr.1
          linarith
      exact this
  have hend : t ∈ Set.Icc (x j) t := ⟨ht.le, le_rfl⟩
  refine lt_of_le_of_ne (hweak hend i) fun heq => ?_
  obtain ⟨δ, hδ, hd⟩ := hloc t hend (hweak hend) i hij heq
  have hr : max (x j) (t - δ / 2) ∈ Set.Icc (x j) t := ⟨le_max_left _ _, max_le ht.le (by linarith)⟩
  have hrt : max (x j) (t - δ / 2) < t := max_lt ht (by linarith)
  have hrd : |max (x j) (t - δ / 2) - t| < δ := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hrt)]
    linarith [le_max_right (x j) (t - δ / 2)]
  have h1 := hd _ hr t hend hrd (by simpa using hδ) hrt
  have h2 := hweak hr i
  linarith

end Valuations

end Krishna.EnglishEfficiency
