/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.BargainingDivision
import CEGames.BargainingSupergradients
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 10.8: construction of the common utilities

Chambers and Echenique, *Revealed Preference Theory*, §10.3, pp. 151-153. For comonotonic data there
is one profile of utilities such that in every observation all agents have the same utility and the
same marginal utility, so that every observation maximizes both the sum and the minimum of the
utilities.

As in the book, a utility is the integral of a strictly decreasing positive function `f i`, built
from the largest observation downwards (`exists_marginals`). On the new interval `[p, q]` the book
picks "any" decreasing function with prescribed end values and a prescribed integral; here it is a
constant plus a multiple of `((q - t) / (q - p)) ^ s`, where the power `s > 0` adjusts the integral
(`exists_marginal_step`). Below the smallest positive observation a multiple of
`max (1 / √t - 1 / √q) 0` is added, which makes the marginal utility at `0` infinite and the
utility finite.
-/

namespace CE.Games

variable {ι κ : Type*} [Fintype ι]

/-- A marginal utility: continuous, strictly decreasing and positive on the whole line. -/
def IsMarginal (f : ℝ → ℝ) : Prop := Continuous f ∧ StrictAnti f ∧ ∀ z, 0 < f z

/-- The new piece of the marginal utility below `q`. -/
noncomputable def marginalPiece (q T Z s : ℝ) (t : ℝ) : ℝ := Z * (max (q - t) 0 / T) ^ s

theorem marginalPiece_of_ge {q T Z s t : ℝ} (hs : 0 < s) (ht : q ≤ t) :
    marginalPiece q T Z s t = 0 := by
  rw [marginalPiece, max_eq_right (sub_nonpos.2 ht), zero_div, Real.zero_rpow hs.ne', mul_zero]

theorem marginalPiece_integral {p q Z s : ℝ} (hpq : p < q) (hs : 0 < s) :
    ∫ t in p..q, marginalPiece q (q - p) Z s t = Z * ((q - p) / (s + 1)) := by
  have hT : 0 < q - p := sub_pos.2 hpq
  have h1 : ∫ t in p..q, marginalPiece q (q - p) Z s t =
      ∫ t in p..q, Z * (q / (q - p) - t / (q - p)) ^ s := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hpq.le] at ht
    simp only [marginalPiece]
    rw [max_eq_left (sub_nonneg.2 ht.2), sub_div]
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_div (fun z => z ^ s) hT.ne', sub_self, ← sub_div,
    div_self hT.ne', integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith), sub_zero, smul_eq_mul, mul_one_div]

/-- Adding a piece below `q` to a marginal utility gives a marginal utility. -/
theorem isMarginal_add_piece {f : ℝ → ℝ} (hf : IsMarginal f) {q T Z s : ℝ} (hT : 0 < T)
    (hZ : 0 < Z) (hs : 0 < s) : IsMarginal fun t => f (max t q) + marginalPiece q T Z s t := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hp0 : ∀ t, 0 ≤ marginalPiece q T Z s t := fun t =>
    mul_nonneg hZ.le (Real.rpow_nonneg (div_nonneg (le_max_right _ _) hT.le) _)
  refine ⟨?_, fun x y hxy => ?_, fun t => add_pos_of_pos_of_nonneg (h3 _) (hp0 t)⟩
  · refine (h1.comp (continuous_id.max continuous_const)).add (continuous_const.mul ?_)
    exact (((continuous_const.sub continuous_id).max continuous_const).div_const T).rpow_const
      fun _ => Or.inr hs.le
  · simp only
    rcases lt_or_ge x q with hx | hx
    · refine add_lt_add_of_le_of_lt (h2.antitone (max_le_max hxy.le le_rfl)) ?_
      refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_nonneg (le_max_right _ _) hT.le) ?_ hs)
        hZ
      refine div_lt_div_of_pos_right ?_ hT
      rw [max_eq_left (sub_pos.2 hx).le]
      exact max_lt (by linarith) (sub_pos.2 hx)
    · rw [marginalPiece_of_ge hs hx, marginalPiece_of_ge hs (hx.trans hxy.le), max_eq_left hx,
        max_eq_left (hx.trans hxy.le), add_zero, add_zero]
      exact h2 hxy

omit [Fintype ι] in
/-- **The inductive step of the construction** (pp. 152-153, steps III-V): marginal utilities that
agree at `q` can be changed below `q` so that they agree at a lower point `p` and have the same
integral between `p` and `q`. -/
theorem exists_marginal_step [Finite ι] {f : ι → ℝ → ℝ} (hf : ∀ i, IsMarginal (f i)) {p q : ι → ℝ}
    (hpq : ∀ i, p i < q i) (hq : ∀ i j, f i (q i) = f j (q j)) :
    ∃ f' : ι → ℝ → ℝ, (∀ i, IsMarginal (f' i)) ∧ (∀ i t, q i ≤ t → f' i t = f i t) ∧
      (∀ i j, f' i (p i) = f' j (p j)) ∧
        ∀ i j, ∫ t in p i..q i, f' i t = ∫ t in p j..q j, f' j t := by
  have := Fintype.ofFinite ι
  have hT : ∀ i, 0 < q i - p i := fun i => sub_pos.2 (hpq i)
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, f i (q i) = c := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun i => (h.false i).elim⟩
    | inr h => exact ⟨f (Classical.arbitrary ι) (q (Classical.arbitrary ι)), fun i => hq _ _⟩
  have hc0 : ∀ i, 0 < c := fun i => hc i ▸ (hf i).2.2 _
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ i, c * (q i - p i) < Y := by
    refine ⟨∑ i, c * (q i - p i) + 1, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => c * (q i - p i))
      (fun i _ => (mul_pos (hc0 i) (hT i)).le) (Finset.mem_univ i)
    linarith
  have hY0 : ∀ i, 0 < Y := fun i => (mul_pos (hc0 i) (hT i)).trans (hY i)
  obtain ⟨Z, hZ⟩ : ∃ Z, ∀ i, Y / (q i - p i) < Z := by
    refine ⟨∑ i, Y / (q i - p i) + 1, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => Y / (q i - p i))
      (fun i _ => (div_pos (hY0 i) (hT i)).le) (Finset.mem_univ i)
    linarith
  have hZ0 : ∀ i, 0 < Z := fun i => (div_pos (hY0 i) (hT i)).trans (hZ i)
  let s : ι → ℝ := fun i => Z * (q i - p i) / (Y - c * (q i - p i)) - 1
  have hs : ∀ i, 0 < s i := by
    intro i
    simp only [s]
    rw [sub_pos, one_lt_div (sub_pos.2 (hY i))]
    have h1 := (div_lt_iff₀ (hT i)).1 (hZ i)
    have h2 := mul_pos (hc0 i) (hT i)
    linarith
  refine ⟨fun i t => f i (max t (q i)) + marginalPiece (q i) (q i - p i) Z (s i) t,
    fun i => isMarginal_add_piece (hf i) (hT i) (hZ0 i) (hs i), fun i t ht => ?_, fun i j => ?_,
      ?_⟩
  · beta_reduce
    rw [marginalPiece_of_ge (hs i) ht, max_eq_left ht, add_zero]
  · have : ∀ i, f i (max (p i) (q i)) + marginalPiece (q i) (q i - p i) Z (s i) (p i) = c + Z := by
      intro i
      rw [max_eq_right (hpq i).le, hc, marginalPiece, max_eq_left (hT i).le, div_self (hT i).ne',
        Real.one_rpow, mul_one]
    beta_reduce
    rw [this, this]
  · have : ∀ i, ∫ t in p i..q i, (f i (max t (q i)) +
        marginalPiece (q i) (q i - p i) Z (s i) t) = Y := by
      intro i
      have h1 : Continuous fun t => f i (max t (q i)) :=
        (hf i).1.comp (continuous_id.max continuous_const)
      have h2 : Continuous (marginalPiece (q i) (q i - p i) Z (s i)) :=
        continuous_const.mul ((((continuous_const.sub continuous_id).max
          continuous_const).div_const _).rpow_const fun _ => Or.inr (hs i).le)
      rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        marginalPiece_integral (hpq i) (hs i)]
      have h3 : ∫ t in p i..q i, f i (max t (q i)) = c * (q i - p i) := by
        rw [intervalIntegral.integral_congr (g := fun _ => c) fun t ht => ?_,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [Set.uIcc_of_le (hpq i).le] at ht
        simp only
        rw [max_eq_right ht.2, hc]
      have h4 := (sub_pos.2 (hY i)).ne'
      have h5 := (hT i).ne'
      have h6 := (hZ0 i).ne'
      rw [h3]
      simp only [s]
      rw [sub_add_cancel]
      field_simp
      ring
    exact fun i j => (this i).trans (this j).symm

omit [Fintype ι] in
/-- **The construction** (p. 152): marginal utilities that agree in every observation and have equal
integrals between any two observations. -/
theorem exists_marginals [Finite ι] {x : κ → ι → ℝ} (hx : ∀ i j k l, x k i < x l i → x k j < x l j)
    (s : Finset κ) : ∃ f : ι → ℝ → ℝ, (∀ i, IsMarginal (f i)) ∧
      (∀ k ∈ s, ∀ i j, f i (x k i) = f j (x k j)) ∧
        ∀ k ∈ s, ∀ l ∈ s, ∀ i j, ∫ t in x k i..x l i, f i t = ∫ t in x k j..x l j, f j t := by
  classical
  have hexp : ∀ q : ℝ, IsMarginal fun z => Real.exp (q - z) := fun q =>
    ⟨Real.continuous_exp.comp (continuous_const.sub continuous_id),
      fun y z hyz => Real.exp_lt_exp.2 (by linarith), fun z => Real.exp_pos _⟩
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨fun _ z => Real.exp (0 - z), fun _ => hexp 0, fun _ _ i => (h.false i).elim,
      fun _ _ _ _ i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i0⟩ := h
    have hle : ∀ {k l}, x k i0 ≤ x l i0 → ∀ i, x k i ≤ x l i := fun {k l} h i =>
      not_lt.1 fun h' => absurd (hx i i0 l k h') (not_lt.2 h)
    induction s using Finset.induction_on_min_value (fun k => x k i0) with
    | empty => exact ⟨fun _ z => Real.exp (0 - z), fun _ => hexp 0, by simp, by simp⟩
    | insert a s ha hmin ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · refine ⟨fun i z => Real.exp (x a i - z), fun i => hexp _, ?_, ?_⟩
        · intro k hk i j
          obtain rfl : k = a := by simpa using hk
          simp
        · intro k hk l hl i j
          obtain rfl : k = a := by simpa using hk
          obtain rfl : l = k := by simpa using hl
          simp
      · obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image s (fun k => x k i0) hne
        obtain ⟨f, hf, h1, h2⟩ := ih
        rcases (hmin b hb).eq_or_lt with heq | hlt
        · have hab : ∀ i, x a i = x b i := fun i => le_antisymm (hle heq.le i) (hle heq.ge i)
          have hrep : ∀ k ∈ insert a s, ∃ l ∈ s, ∀ i, x k i = x l i := by
            intro k hk
            rcases Finset.mem_insert.1 hk with rfl | hk
            · exact ⟨b, hb, hab⟩
            · exact ⟨k, hk, fun _ => rfl⟩
          refine ⟨f, hf, fun k hk i j => ?_, fun k hk l hl i j => ?_⟩
          · obtain ⟨k', hk', e⟩ := hrep k hk
            rw [e, e]
            exact h1 k' hk' i j
          · obtain ⟨k', hk', e⟩ := hrep k hk
            obtain ⟨l', hl', e'⟩ := hrep l hl
            rw [e, e, e', e']
            exact h2 k' hk' l' hl' i j
        · obtain ⟨f', hf', hge, hp, hint⟩ := exists_marginal_step hf
            (fun i => hx i0 i a b hlt) (h1 b hb)
          have hbk : ∀ k ∈ s, ∀ i, x b i ≤ x k i := fun k hk => hle (hbmin k hk)
          have hint' : ∀ k ∈ s, ∀ i, ∫ t in x b i..x k i, f' i t = ∫ t in x b i..x k i, f i t := by
            intro k hk i
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le (hbk k hk i)] at ht
            exact hge i t ht.1
          have hfrom : ∀ k ∈ insert a s, ∀ i j,
              ∫ t in x a i..x k i, f' i t = ∫ t in x a j..x k j, f' j t := by
            intro k hk i j
            rcases Finset.mem_insert.1 hk with rfl | hk
            · simp
            · have hi : ∀ i, IntervalIntegrable (f' i) MeasureTheory.volume (x a i) (x b i) :=
                fun i => (hf' i).1.intervalIntegrable _ _
              have hi' : ∀ i, IntervalIntegrable (f' i) MeasureTheory.volume (x b i) (x k i) :=
                fun i => (hf' i).1.intervalIntegrable _ _
              rw [← intervalIntegral.integral_add_adjacent_intervals (hi i) (hi' i),
                ← intervalIntegral.integral_add_adjacent_intervals (hi j) (hi' j), hint i j,
                hint' k hk i, hint' k hk j, h2 b hb k hk i j]
          refine ⟨f', hf', fun k hk i j => ?_, fun k hk l hl i j => ?_⟩
          · rcases Finset.mem_insert.1 hk with rfl | hk
            · exact hp i j
            · rw [hge i _ (hbk k hk i), hge j _ (hbk k hk j)]
              exact h1 k hk i j
          · have hsub : ∀ i, ∫ t in x k i..x l i, f' i t =
                (∫ t in x a i..x l i, f' i t) - ∫ t in x a i..x k i, f' i t := fun i =>
              (intervalIntegral.integral_interval_sub_left ((hf' i).1.intervalIntegrable _ _)
                ((hf' i).1.intervalIntegrable _ _)).symm
            rw [hsub i, hsub j, hfrom l hl i j, hfrom k hk i j]

/-- The part of the utility below `q` that creates the infinite slope at `0`. -/
noncomputable def rootPiece (q t : ℝ) : ℝ := √q - (max (√q - √t) 0) ^ 2 / √q

theorem rootPiece_zero {q : ℝ} (hq : 0 < q) : rootPiece q 0 = 0 := by
  have h := Real.sqrt_pos.2 hq
  rw [rootPiece, Real.sqrt_zero, sub_zero, max_eq_left h.le, sq, mul_div_cancel_right₀ _ h.ne',
    sub_self]

theorem rootPiece_of_ge {q t : ℝ} (h : q ≤ t) : rootPiece q t = √q := by
  rw [rootPiece, max_eq_right (sub_nonpos.2 (Real.sqrt_le_sqrt h))]
  simp

theorem continuous_rootPiece (q : ℝ) : Continuous (rootPiece q) :=
  continuous_const.sub ((((continuous_const.sub Real.continuous_sqrt).max
    continuous_const).pow 2).div_const _)

/-- The square of the positive part is differentiable. -/
theorem hasDerivAt_posPart_sq (r : ℝ) :
    HasDerivAt (fun r : ℝ => (max r 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [max_eq_right (le_of_lt hz)]
    norm_num
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun z : ℝ => z ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z => ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases le_total z 0 with hz | hz
      · rw [max_eq_right hz, abs_zero]; exact abs_nonneg z
      · rw [max_eq_left hz]
    · simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) one_lt_two
  · rw [max_eq_left h.le]
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    rw [max_eq_left (le_of_lt hz)]

theorem hasDerivAt_rootPiece {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (rootPiece q) (max (1 / √t - 1 / √q) 0) t := by
  have hsq := Real.sqrt_pos.2 hq
  have hst := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t => √q - √t) (-(1 / (2 * √t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_sub _
  have h2 := (((hasDerivAt_posPart_sq (√q - √t)).comp t h1).div_const √q).const_sub √q
  refine h2.congr_deriv ?_
  rcases le_total √t √q with h | h
  · rw [max_eq_left (sub_nonneg.2 h),
      max_eq_left (sub_nonneg.2 (one_div_le_one_div_of_le hst h))]
    field_simp
  · rw [max_eq_right (sub_nonpos.2 h),
      max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le hsq h))]
    simp

/-- The utility with marginal utility `f` above `q`. -/
noncomputable def constructedUtility (f : ℝ → ℝ) (q A : ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, f (max s q)) + A * rootPiece q t

/-- The constructed functions are admissible utilities. -/
theorem isBargainingUtility_constructed {f : ℝ → ℝ} (hf : IsMarginal f) {q A : ℝ} (hq : 0 < q)
    (hA : 0 < A) : IsBargainingUtility (constructedUtility f q A) := by
  have hcf : Continuous fun s => f (max s q) := hf.1.comp (continuous_id.max continuous_const)
  have hd : ∀ t, 0 < t → HasDerivAt (constructedUtility f q A)
      (f (max t q) + A * max (1 / √t - 1 / √q) 0) t := fun t ht =>
    (hcf.integral_hasStrictDerivAt 0 t).hasDerivAt.add ((hasDerivAt_rootPiece hq ht).const_mul A)
  have hcont : Continuous (constructedUtility f q A) :=
    (intervalIntegral.continuous_primitive (fun a b => hcf.intervalIntegrable a b) 0).add
      (continuous_const.mul (continuous_rootPiece q))
  have hpos : ∀ t, 0 < f (max t q) + A * max (1 / √t - 1 / √q) 0 := fun t =>
    add_pos_of_pos_of_nonneg (hf.2.2 _) (mul_nonneg hA.le (le_max_right _ _))
  refine ⟨?_, ?_, ?_, hcont.continuousOn, ?_, ?_⟩
  · rw [constructedUtility, intervalIntegral.integral_same, rootPiece_zero hq, mul_zero, add_zero]
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t ht).deriv]
    exact hpos t
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont.continuousOn ?_
    rw [interior_Ici]
    intro y hy z hz hyz
    rw [(hd y hy).deriv, (hd z hz).deriv]
    have hsy := Real.sqrt_pos.2 hy
    have hlt : √y < √z := Real.sqrt_lt_sqrt (le_of_lt hy) hyz
    have h1 : 1 / √z < 1 / √y := one_div_lt_one_div_of_lt hsy hlt
    have h2 : max (1 / √z - 1 / √q) 0 ≤ max (1 / √y - 1 / √q) 0 :=
      max_le_max (by linarith) le_rfl
    rcases lt_or_ge y q with h | h
    · refine add_lt_add_of_le_of_lt (hf.2.1.antitone (max_le_max hyz.le le_rfl))
        (mul_lt_mul_of_pos_left ?_ hA)
      have h3 : 0 < 1 / √y - 1 / √q :=
        sub_pos.2 (one_div_lt_one_div_of_lt hsy (Real.sqrt_lt_sqrt (le_of_lt hy) h))
      rw [max_eq_left h3.le]
      exact max_lt (by linarith) h3
    · refine add_lt_add_of_lt_of_le (hf.2.1 ?_) (mul_le_mul_of_nonneg_left h2 hA.le)
      rw [max_eq_left h, max_eq_left (h.trans hyz.le)]
      exact hyz
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have h1 : ContinuousOn (fun t => f (max t q) + A * max (1 / √t - 1 / √q) 0) (Set.Ioi 0) := by
      refine hcf.continuousOn.add (continuousOn_const.mul
        ((continuous_id.max continuous_const).comp_continuousOn ?_))
      exact (continuousOn_const.div Real.continuous_sqrt.continuousOn
        fun t ht => (Real.sqrt_pos.2 ht).ne').sub continuousOn_const
    exact h1.congr fun t ht => (hd t ht).deriv
  · have h1 : Filter.Tendsto (fun t : ℝ => A * (1 / √t - 1 / √q)) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop := by
      refine Filter.Tendsto.const_mul_atTop hA (Filter.tendsto_atTop_add_const_right _ _ ?_)
      have h2 : Filter.Tendsto (fun t : ℝ => √t) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := Real.continuous_sqrt.tendsto 0
          rw [Real.sqrt_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Real.sqrt_pos.2 ht
      simp only [one_div]
      exact tendsto_inv_nhdsGT_zero.comp h2
    refine Filter.tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(hd t ht).deriv]
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (1 / √t - 1 / √q) 0) hA.le
    linarith [hf.2.2 (max t q)]

/-- A concave function lies below its tangent at a point of differentiability. -/
theorem le_tangent {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {p : ℝ} (hp : 0 < p)
    (hd : DifferentiableAt ℝ f p) : IsHalfLineSupergradient f p (deriv f p) := by
  obtain ⟨μ, hμ⟩ := exists_halfLineSupergradient hf hp
  have hloc : IsLocalMax (fun z => f z - μ * z) p := by
    filter_upwards [Ioi_mem_nhds hp] with z hz
    have := hμ z (le_of_lt hz)
    linarith
  have h1 := hloc.hasDerivAt_eq_zero (hd.hasDerivAt.sub ((hasDerivAt_id p).const_mul μ))
  have h2 : deriv f p = μ := by linarith
  exact h2 ▸ hμ

/-- **The utilities of the proof of Theorem 10.8** (p. 151): for comonotonic data there are
admissible utilities for which, in every observation, all agents have the same utility and the sum
of the utilities is maximal among all divisions of the same amount. -/
theorem exists_common_utilities [Finite κ] {x : κ → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i)
    (hc : Comonotonic x) : ∃ u : ι → ℝ → ℝ, (∀ i, IsBargainingUtility (u i)) ∧
      (∀ k i j, u i (x k i) = u j (x k j)) ∧
        ∀ k, ∀ y ∈ divisionSet (∑ i, x k i) 0, ∑ i, u i (y i) ≤ ∑ i, u i (x k i) := by
  classical
  have := Fintype.ofFinite κ
  let s : Finset κ := Finset.univ.filter fun k => ∀ i, 0 < x k i
  obtain ⟨f, hf, h1, h2⟩ := exists_marginals hc.1 s
  obtain ⟨q, f, hf, hq0, hqq, hqk⟩ : ∃ (q : ι → ℝ) (f : ι → ℝ → ℝ), (∀ i, IsMarginal (f i)) ∧
      (∀ i, 0 < q i) ∧ (∀ i j, f i (q i) = f j (q j)) ∧ ∀ k ∈ s, (∀ i, q i ≤ x k i) ∧
        (∀ i j, f i (x k i) = f j (x k j)) ∧
          ∀ i j, ∫ t in q i..x k i, f i t = ∫ t in q j..x k j, f j t := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨fun _ => 1, fun _ z => Real.exp (0 - z), fun _ => ⟨Real.continuous_exp.comp
        (continuous_const.sub continuous_id), fun y z hyz => Real.exp_lt_exp.2 (by linarith),
          fun z => Real.exp_pos _⟩, fun _ => one_pos, fun _ _ => rfl, fun k hk => ?_⟩
      rw [hs] at hk
      exact absurd hk (Finset.notMem_empty k)
    · cases isEmpty_or_nonempty ι with
      | inl h => exact ⟨fun _ => 1, f, hf, fun _ => one_pos, fun i => (h.false i).elim,
          fun k _ => ⟨fun i => (h.false i).elim, fun i => (h.false i).elim,
            fun i => (h.false i).elim⟩⟩
      | inr h =>
        obtain ⟨i0⟩ := h
        obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image s (fun k => x k i0) hs
        exact ⟨x b, f, hf, (Finset.mem_filter.1 hb).2, h1 b hb, fun k hk =>
          ⟨fun i => not_lt.1 fun h' => absurd (hc.1 i i0 k b h') (not_lt.2 (hbmin k hk)),
            h1 k hk, h2 b hb k hk⟩⟩
  obtain ⟨c, hcq⟩ : ∃ c, ∀ i, f i (q i) = c := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0, fun i => (h.false i).elim⟩
    | inr h => exact ⟨f (Classical.arbitrary ι) (q (Classical.arbitrary ι)), fun i => hqq _ _⟩
  have hc0 : ∀ i, 0 < c := fun i => hcq i ▸ (hf i).2.2 _
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ i, c * q i < Y := by
    refine ⟨∑ i, c * q i + 1, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => c * q i)
      (fun i _ => (mul_pos (hc0 i) (hq0 i)).le) (Finset.mem_univ i)
    linarith
  let A : ι → ℝ := fun i => (Y - c * q i) / √(q i)
  have hA : ∀ i, 0 < A i := fun i => div_pos (sub_pos.2 (hY i)) (Real.sqrt_pos.2 (hq0 i))
  let u : ι → ℝ → ℝ := fun i => constructedUtility (f i) (q i) (A i)
  have hu : ∀ i, IsBargainingUtility (u i) := fun i =>
    isBargainingUtility_constructed (hf i) (hq0 i) (hA i)
  have hval : ∀ i t, q i ≤ t → u i t = Y + ∫ r in q i..t, f i r := by
    intro i t ht
    have hcf : Continuous fun s => f i (max s (q i)) :=
      (hf i).1.comp (continuous_id.max continuous_const)
    have e1 : ∫ r in (0 : ℝ)..q i, f i (max r (q i)) = c * q i := by
      rw [intervalIntegral.integral_congr (g := fun _ => c) fun r hr => ?_,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      rw [Set.uIcc_of_le (hq0 i).le] at hr
      rw [max_eq_right hr.2, hcq]
    have e2 : ∫ r in q i..t, f i (max r (q i)) = ∫ r in q i..t, f i r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le ht] at hr
      rw [max_eq_left hr.1]
    have e3 : A i * √(q i) = Y - c * q i := div_mul_cancel₀ _ (Real.sqrt_pos.2 (hq0 i)).ne'
    simp only [u, constructedUtility]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 (q i))
      (hcf.intervalIntegrable (q i) t), e1, e2, rootPiece_of_ge ht, e3]
    ring
  have hderiv : ∀ i t, q i ≤ t → deriv (u i) t = f i t := by
    intro i t ht
    have ht0 := (hq0 i).trans_le ht
    have hcf : Continuous fun s => f i (max s (q i)) :=
      (hf i).1.comp (continuous_id.max continuous_const)
    have := ((hcf.integral_hasStrictDerivAt 0 t).hasDerivAt.add
      ((hasDerivAt_rootPiece (hq0 i) ht0).const_mul (A i))).deriv
    rw [max_eq_left ht, max_eq_right (sub_nonpos.2 (one_div_le_one_div_of_le
      (Real.sqrt_pos.2 (hq0 i)) (Real.sqrt_le_sqrt ht))), mul_zero, add_zero] at this
    exact this
  have hdich : ∀ k, k ∈ s ∨ ∀ i, x k i = 0 := by
    intro k
    by_cases h : ∀ i, 0 < x k i
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr fun j => (hc.2 i j k).1 (le_antisymm hi (hx k i))
  refine ⟨u, hu, fun k i j => ?_, fun k y hy => ?_⟩
  · rcases hdich k with hk | hk
    · rw [hval i _ ((hqk k hk).1 i), hval j _ ((hqk k hk).1 j), (hqk k hk).2.2 i j]
    · rw [hk i, hk j, (hu i).zero, (hu j).zero]
  · rcases hdich k with hk | hk
    · obtain ⟨z, hz⟩ : ∃ z, ∀ i, f i (x k i) = z := by
        cases isEmpty_or_nonempty ι with
        | inl h => exact ⟨0, fun i => (h.false i).elim⟩
        | inr h => exact ⟨f (Classical.arbitrary ι) (x k (Classical.arbitrary ι)),
            fun i => (hqk k hk).2.1 _ _⟩
      have hterm : ∀ i, u i (y i) ≤ u i (x k i) + z * (y i - x k i) := by
        intro i
        have hxi := (hq0 i).trans_le ((hqk k hk).1 i)
        have := le_tangent (hu i).strictConcave.concaveOn hxi ((hu i).differentiableAt hxi) (y i)
          (hy.1 i)
        rwa [hderiv i _ ((hqk k hk).1 i), hz i] at this
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hz0 : 0 ≤ z ∨ IsEmpty ι := by
        cases isEmpty_or_nonempty ι with
        | inl h => exact Or.inr h
        | inr h => exact Or.inl (hz (Classical.arbitrary ι) ▸ ((hf _).2.2 _).le)
      rcases hz0 with hz0 | h
      · have := mul_nonpos_of_nonneg_of_nonpos hz0 (sub_nonpos.2 hy.2.1)
        linarith
      · simp
    · have hs0 : ∑ i, y i ≤ 0 := hy.2.1.trans (le_of_eq (Finset.sum_eq_zero fun i _ => hk i))
      have hy0 : ∀ i, y i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy.1 i).1
          (le_antisymm hs0 (Finset.sum_nonneg fun i _ => hy.1 i)) i (Finset.mem_univ i)
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [hy0 i, hk i]

end CE.Games
