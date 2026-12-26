/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Marginal
import StrzaleckiDiscreteChoice.DemandConditions

/-!
# Mixed differences and mixed partial derivatives

Tools for Theorem 10.5 of Strzalecki, *Stochastic Choice Theory* (p. 143). For a function `φ` on
`ℝ^X` and distinct coordinates `l = [y₁, …, y_k]` let `mixedDiff a b l φ` be the iterated decrease
of `φ` when each `y ∈ l` rises from `a y` to `b y`.

* If all mixed differences are at least `c ∏ (b y - a y)`, then `(-1)^k ∂^k φ/∂y₁⋯∂y_k ≥ c`
  (`mixedPartial_ge_of_mixedDiff`).
* If `(-1)^k ∂^k φ/∂y₁⋯∂y_k ≥ 0`, its integral over the box is the mixed difference
  (`lmarginal_mixedPartial`): the fundamental theorem of calculus in several variables.
* The mixed difference as an alternating sum over the corners, and its limit when all `b y → ∞`.
-/

namespace Strzalecki.DiscreteChoice

open Filter Topology MeasureTheory Strzalecki.LogitMixtures

variable {X : Type*} [DecidableEq X]

/-- The iterated decrease of `φ` when the coordinates `y ∈ l` rise from `a y` to `b y`. -/
def mixedDiff (a b : X → ℝ) : List X → ((X → ℝ) → ℝ) → (X → ℝ) → ℝ
  | [], φ, v => φ v
  | y :: l, φ, v => mixedDiff a b l
      (fun w => φ (Function.update w y (a y)) - φ (Function.update w y (b y))) v

/-- The mixed difference only depends on the values of `φ` at points that agree with `v` outside
`l`, and on the bounds for the coordinates in `l`. -/
theorem mixedDiff_congr {a b a' b' : X → ℝ} : ∀ (l : List X) {φ ψ : (X → ℝ) → ℝ} {v : X → ℝ},
    (∀ y ∈ l, a y = a' y) → (∀ y ∈ l, b y = b' y) →
      (∀ w : X → ℝ, (∀ z, z ∉ l → w z = v z) → φ w = ψ w) →
        mixedDiff a b l φ v = mixedDiff a' b' l ψ v
  | [], φ, ψ, v, _, _, h => h v fun _ _ => rfl
  | y :: l, φ, ψ, v, ha, hb, h => by
    refine mixedDiff_congr l (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) fun w hw => ?_
    have h1 : ∀ s, φ (Function.update w y s) = ψ (Function.update w y s) := fun s =>
      h _ fun z hz => by
        have hz' := not_or.1 (mt List.mem_cons.2 hz)
        rw [Function.update_of_ne hz'.1]
        exact hw z hz'.2
    rw [h1, h1, ha y List.mem_cons_self, hb y List.mem_cons_self]

/-- The product of the side lengths of the box. -/
def boxVolume (a b : X → ℝ) (l : List X) : ℝ := (l.map fun y => b y - a y).prod

omit [DecidableEq X] in
/-- The volume of a box only depends on its sides. -/
theorem boxVolume_congr {a b a' b' : X → ℝ} {l : List X} (ha : ∀ y ∈ l, a y = a' y)
    (hb : ∀ y ∈ l, b y = b' y) : boxVolume a b l = boxVolume a' b' l := by
  unfold boxVolume
  congr 1
  exact List.map_congr_left fun y hy => by rw [ha y hy, hb y hy]

omit [DecidableEq X] in
/-- The volume of a box is nonnegative. -/
theorem boxVolume_nonneg {a b : X → ℝ} {l : List X} (h : ∀ y ∈ l, a y ≤ b y) :
    0 ≤ boxVolume a b l := by
  refine List.prod_nonneg fun r hr => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
  exact sub_nonneg.2 (h y hy)

/-- A function that falls at least at the rate `c` near `t` has a derivative of at most `-c`. -/
theorem deriv_le_neg {h : ℝ → ℝ} {h' t c R : ℝ} (hd : HasDerivAt h h' t) (ht : |t| < R)
    (hc : ∀ α β, -R ≤ α → α ≤ β → β ≤ R → c * (β - α) ≤ h α - h β) : h' ≤ -c := by
  have h1 : Tendsto (slope h t) (𝓝[>] t) (𝓝 h') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  refine le_of_tendsto h1 ?_
  have h2 := abs_lt.1 ht
  filter_upwards [Ioc_mem_nhdsGT h2.2] with s hs
  have h3 := hc t s h2.1.le hs.1.le hs.2
  have h4 : 0 < s - t := sub_pos.2 hs.1
  rw [slope_def_field, div_le_iff₀ h4]
  linarith

variable [Fintype X]

/-- Fixing a coordinate is a smooth operation. -/
theorem contDiff_comp_update {φ : (X → ℝ) → ℝ} {n : WithTop ℕ∞} (h : ContDiff ℝ n φ) (y : X)
    (s : ℝ) : ContDiff ℝ n fun w => φ (Function.update w y s) := by
  refine h.comp (contDiff_pi.2 fun z => ?_)
  by_cases hz : z = y
  · subst hz
    simpa using contDiff_const
  · simpa [Function.update_of_ne hz] using contDiff_apply ℝ ℝ z

/-- The signed mixed partial derivative of the decrease of `φ` along the coordinate `y`. -/
theorem mixedPartial_decrease {φ : (X → ℝ) → ℝ} {y : X} {l : List X} (hy : y ∉ l)
    (h : ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ) (α β : ℝ) (v : X → ℝ) :
    mixedPartial (fun w => φ (Function.update w y α) - φ (Function.update w y β)) l v =
      mixedPartial φ l (Function.update v y α) - mixedPartial φ l (Function.update v y β) := by
  rw [mixedPartial_sub l (contDiff_comp_update h y α) (contDiff_comp_update h y β),
    mixedPartial_update α l hy, mixedPartial_update β l hy]

/-- **From mixed differences to mixed partial derivatives**: if inside the cube `|v z| ≤ R` every
mixed difference of `φ` along `l` is at least `c` times the volume of the box, then the signed mixed
partial derivative along `l` is at least `c`. -/
theorem mixedPartial_ge_of_mixedDiff {R : ℝ} : ∀ (l : List X), l.Nodup →
    ∀ (φ : (X → ℝ) → ℝ) (c : ℝ), ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ →
    (∀ v : X → ℝ, (∀ z, |v z| ≤ R) → ∀ a b : X → ℝ, (∀ y ∈ l, -R ≤ a y ∧ a y ≤ b y ∧ b y ≤ R) →
      c * boxVolume a b l ≤ mixedDiff a b l φ v) →
    ∀ v : X → ℝ, (∀ z, |v z| < R) → c ≤ (-1) ^ l.length * mixedPartial φ l v
  | [], _, φ, c, _, h, v, hv => by
    have h1 := h v (fun z => (hv z).le) 0 0 (by simp)
    simpa [boxVolume, mixedDiff, mixedPartial] using h1
  | y :: l, hl, φ, c, hφ, h, v, hv => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hφ' : ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ :=
      hφ.of_le (by exact_mod_cast Nat.le_succ _)
    have key : ∀ α β, -R ≤ α → α ≤ β → β ≤ R → c * (β - α) ≤
        (-1) ^ l.length * mixedPartial φ l (Function.update v y α) -
          (-1) ^ l.length * mixedPartial φ l (Function.update v y β) := by
      intro α β h1 h2 h3
      have ih := mixedPartial_ge_of_mixedDiff l hl
        (fun w => φ (Function.update w y α) - φ (Function.update w y β)) (c * (β - α))
        ((contDiff_comp_update hφ' y α).sub (contDiff_comp_update hφ' y β)) ?_ v hv
      · rw [mixedPartial_decrease hy hφ'] at ih
        rwa [← mul_sub]
      · intro v' hv' a b hab
        have hne : ∀ z ∈ l, z ≠ y := fun z hz e => hy (e ▸ hz)
        have h4 := h v' hv' (Function.update a y α) (Function.update b y β) (by
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · simpa using ⟨h1, h2, h3⟩
          · rw [Function.update_of_ne (hne z hz), Function.update_of_ne (hne z hz)]
            exact hab z hz)
        have h5 : boxVolume (Function.update a y α) (Function.update b y β) (y :: l) =
            (β - α) * boxVolume a b l := by
          have h6 : boxVolume (Function.update a y α) (Function.update b y β) l =
              boxVolume a b l :=
            boxVolume_congr (fun z hz => Function.update_of_ne (hne z hz) _ _)
              fun z hz => Function.update_of_ne (hne z hz) _ _
          rw [← h6]
          simp [boxVolume]
        rw [h5, ← mul_assoc] at h4
        refine h4.trans (le_of_eq ?_)
        simp only [mixedDiff, Function.update_self]
        exact mixedDiff_congr l (fun z hz => Function.update_of_ne (hne z hz) _ _)
          (fun z hz => Function.update_of_ne (hne z hz) _ _) fun _ _ => rfl
    have h1 := (hasDerivAt_mixedPartial hφ v (v y)).const_mul ((-1 : ℝ) ^ l.length)
    rw [Function.update_eq_self] at h1
    have h2 := deriv_le_neg h1 (hv y) key
    have h3 : (-1 : ℝ) ^ (y :: l).length = -(-1) ^ l.length := by
      rw [List.length_cons, pow_succ]
      ring
    rw [h3]
    linarith

/-! ### The fundamental theorem of calculus on boxes -/

omit [DecidableEq X] [Fintype X] in
/-- The box of the points with `a y < w y ≤ b y` for all `y ∈ l`; the other coordinates are free. -/
def coordBox (a b : X → ℝ) (l : List X) : Set (X → ℝ) := {w | ∀ y ∈ l, w y ∈ Set.Ioc (a y) (b y)}

omit [DecidableEq X] [Fintype X] in
/-- Boxes are measurable. -/
theorem measurableSet_coordBox (a b : X → ℝ) (l : List X) : MeasurableSet (coordBox a b l) := by
  have h : coordBox a b l = ⋂ y ∈ {y | y ∈ l}, {w : X → ℝ | w y ∈ Set.Ioc (a y) (b y)} := by
    ext w
    simp [coordBox]
  rw [h]
  exact MeasurableSet.biInter (List.finite_toSet l).countable fun y _ =>
    measurable_pi_apply y measurableSet_Ioc

/-- The integral of a nonnegative continuous derivative over an interval. -/
theorem lintegral_neg_deriv {h h' : ℝ → ℝ} (hd : ∀ s, HasDerivAt h (h' s) s) (hc : Continuous h')
    (h0 : ∀ s, 0 ≤ -h' s) {α β : ℝ} (hαβ : α ≤ β) :
    0 ≤ h α - h β ∧ ∫⁻ s in Set.Ioc α β, ENNReal.ofReal (-h' s) = ENNReal.ofReal (h α - h β) := by
  have h1 : ∫ s in α..β, -h' s = h α - h β := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -h s)
      (fun s _ => (hd s).neg) (hc.neg.intervalIntegrable _ _)]
    ring
  rw [intervalIntegral.integral_of_le hαβ] at h1
  refine ⟨h1 ▸ integral_nonneg h0, ?_⟩
  rw [← h1]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hc.neg.integrableOn_Icc (a := α) (b := β)).mono_set Set.Ioc_subset_Icc_self)
    (Eventually.of_forall h0)).symm

/-- **The fundamental theorem of calculus on a box**: if the signed mixed partial derivative of `φ`
along the distinct coordinates `l` is nonnegative, its integral over the box is the mixed
difference. -/
theorem lmarginal_mixedPartial {a b : X → ℝ} : ∀ (l : List X), l.Nodup → ∀ (φ : (X → ℝ) → ℝ),
    ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ →
    (∀ v, 0 ≤ (-1) ^ l.length * mixedPartial φ l v) → (∀ y ∈ l, a y ≤ b y) → ∀ v,
      0 ≤ mixedDiff a b l φ v ∧
      (∫⋯∫⁻_l.toFinset, (coordBox a b l).indicator
        (fun w => ENNReal.ofReal ((-1) ^ l.length * mixedPartial φ l w)) ∂fun _ => volume) v =
        ENNReal.ofReal (mixedDiff a b l φ v)
  | [], _, φ, _, h0, _, v => by
    have h1 := h0 v
    simp only [List.length_nil, pow_zero, one_mul, mixedPartial] at h1
    refine ⟨h1, ?_⟩
    have h2 : coordBox a b [] = Set.univ := by simp [coordBox]
    rw [h2]
    simp [mixedPartial, mixedDiff]
  | y :: l, hl, φ, hφ, h0, hab, v => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hφ' : ContDiff ℝ (((l.length : ℕ) : ℕ∞) : WithTop ℕ∞) φ :=
      hφ.of_le (by exact_mod_cast Nat.le_succ _)
    have hsgn : (-1 : ℝ) ^ (y :: l).length = -(-1) ^ l.length := by
      rw [List.length_cons, pow_succ]
      ring
    have hcont : Continuous (mixedPartial φ (y :: l)) :=
      (contDiff_mixedPartial (y :: l) 0 (by simpa using hφ)).continuous
    have hne : ∀ z ∈ l, z ≠ y := fun z hz e => hy (e ▸ hz)
    have hstep : ∀ x : X → ℝ, 0 ≤ (-1) ^ l.length * mixedPartial φ l (Function.update x y (a y)) -
        (-1) ^ l.length * mixedPartial φ l (Function.update x y (b y)) ∧
        ∫⁻ s in Set.Ioc (a y) (b y), ENNReal.ofReal
          ((-1) ^ (y :: l).length * mixedPartial φ (y :: l) (Function.update x y s)) =
        ENNReal.ofReal ((-1) ^ l.length * mixedPartial φ l (Function.update x y (a y)) -
          (-1) ^ l.length * mixedPartial φ l (Function.update x y (b y))) := by
      intro x
      have h1 := lintegral_neg_deriv
        (h := fun s => (-1) ^ l.length * mixedPartial φ l (Function.update x y s))
        (h' := fun s => (-1) ^ l.length * mixedPartial φ (y :: l) (Function.update x y s))
        (fun s => (hasDerivAt_mixedPartial hφ x s).const_mul _)
        (continuous_const.mul (hcont.comp (continuous_const.update y continuous_id)))
        (fun s => by
          have h2 := h0 (Function.update x y s)
          rw [hsgn] at h2
          linarith) (hab y List.mem_cons_self)
      refine ⟨h1.1, ?_⟩
      rw [← h1.2, hsgn]
      simp only [neg_mul]
    have hψ : ∀ x, (-1) ^ l.length * mixedPartial (fun w => φ (Function.update w y (a y)) -
        φ (Function.update w y (b y))) l x =
          (-1) ^ l.length * mixedPartial φ l (Function.update x y (a y)) -
          (-1) ^ l.length * mixedPartial φ l (Function.update x y (b y)) := fun x => by
      rw [mixedPartial_decrease hy hφ', mul_sub]
    have ih := lmarginal_mixedPartial (a := a) (b := b) l hl
      (fun w => φ (Function.update w y (a y)) - φ (Function.update w y (b y)))
      ((contDiff_comp_update hφ' y _).sub (contDiff_comp_update hφ' y _))
      (fun x => (hψ x).symm ▸ (hstep x).1) (fun z hz => hab z (List.mem_cons_of_mem _ hz)) v
    refine ⟨ih.1, Eq.trans ?_ ih.2⟩
    have hmeas : Measurable ((coordBox a b (y :: l)).indicator
        fun w => ENNReal.ofReal ((-1) ^ (y :: l).length * mixedPartial φ (y :: l) w)) :=
      (ENNReal.measurable_ofReal.comp (hcont.measurable.const_mul _)).indicator
        (measurableSet_coordBox _ _ _)
    rw [List.toFinset_cons, lmarginal_insert' _ hmeas (by simpa using hy)]
    congr 1
    funext x
    by_cases hx : x ∈ coordBox a b l
    · rw [Set.indicator_of_mem hx, hψ, ← (hstep x).2, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Ioc (a y) (b y)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem]
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simpa using hs
        · rw [Function.update_of_ne (hne z hz)]
          exact hx z hz
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem]
        intro hm
        exact hs (by simpa using hm y List.mem_cons_self)
    · rw [Set.indicator_of_notMem hx, ← lintegral_zero (μ := (volume : Measure ℝ))]
      refine lintegral_congr fun s => Set.indicator_of_notMem (fun hm => hx fun z hz => ?_) _
      have h1 := hm z (List.mem_cons_of_mem _ hz)
      rwa [Function.update_of_ne (hne z hz)] at h1

/-! ### Mixed differences as sums over the corners -/

omit [Fintype X] in
/-- The corner of the box with the upper bounds for the coordinates in `S` and the lower bounds for
the other coordinates in `l`. -/
def boxCorner (a b : X → ℝ) (l : List X) (S : Finset X) (v : X → ℝ) : X → ℝ :=
  fun z => if z ∈ S then b z else if z ∈ l then a z else v z

omit [Fintype X] in
/-- The mixed difference is the alternating sum of the values at the corners. -/
theorem mixedDiff_eq_sum {a b : X → ℝ} : ∀ (l : List X), l.Nodup → ∀ (φ : (X → ℝ) → ℝ) (v : X → ℝ),
    mixedDiff a b l φ v =
      ∑ S ∈ l.toFinset.powerset, (-1) ^ S.card * φ (boxCorner a b l S v)
  | [], _, φ, v => by
    have h : boxCorner a b [] ∅ v = v := funext fun z => by simp [boxCorner]
    simp [mixedDiff, h]
  | y :: l, hl, φ, v => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.1 hl
    have hy' : y ∉ l.toFinset := by simpa using hy
    rw [mixedDiff, mixedDiff_eq_sum l hl, List.toFinset_cons, Finset.sum_powerset_insert hy',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hyS : y ∉ S := fun h => hy' (Finset.mem_powerset.1 hS h)
    have h1 : Function.update (boxCorner a b l S v) y (a y) = boxCorner a b (y :: l) S v := by
      funext z
      by_cases hz : z = y
      · subst hz
        simp [boxCorner, hyS]
      · simp [boxCorner, hz]
    have h2 : Function.update (boxCorner a b l S v) y (b y) =
        boxCorner a b (y :: l) (insert y S) v := by
      funext z
      by_cases hz : z = y
      · subst hz
        simp [boxCorner]
      · simp [boxCorner, hz]
    rw [h1, h2, Finset.card_insert_of_notMem hyS, pow_succ]
    ring

omit [Fintype X] in
/-- The mixed difference when the upper bounds go to infinity: if `φ` vanishes along every corner
with at least one coordinate at the upper bound, only the lower corner remains. -/
theorem tendsto_mixedDiff {a : X → ℝ} {l : List X} (hl : l.Nodup) {φ : (X → ℝ) → ℝ} {v : X → ℝ}
    (h : ∀ S : Finset X, S ⊆ l.toFinset → S.Nonempty →
      Tendsto (fun n : ℕ => φ (boxCorner a (fun _ => (n : ℝ)) l S v)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => mixedDiff a (fun _ => (n : ℝ)) l φ v) atTop
      (𝓝 (φ fun z => if z ∈ l then a z else v z)) := by
  have h1 : ∀ S ∈ l.toFinset.powerset, Tendsto
      (fun n : ℕ => (-1) ^ S.card * φ (boxCorner a (fun _ => (n : ℝ)) l S v)) atTop
      (𝓝 (if S = ∅ then φ fun z => if z ∈ l then a z else v z else 0)) := by
    intro S hS
    by_cases he : S = ∅
    · subst he
      have h3 : ∀ n : ℕ, boxCorner a (fun _ => (n : ℝ)) l ∅ v =
          fun z => if z ∈ l then a z else v z := fun n => funext fun z => by simp [boxCorner]
      simp [h3]
    · rw [ite_eq_right he]
      simpa using (h S (Finset.mem_powerset.1 hS)
        (Finset.nonempty_iff_ne_empty.2 he)).const_mul ((-1 : ℝ) ^ S.card)
  have h2 := tendsto_finsetSum l.toFinset.powerset h1
  rw [Finset.sum_ite_eq' , ite_eq_left (Finset.empty_mem_powerset _)] at h2
  exact h2.congr fun n => (mixedDiff_eq_sum l hl φ v).symm

end Strzalecki.DiscreteChoice
