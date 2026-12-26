/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import Mathlib.Probability.Independence.InfinitePi
import StrzaleckiBayesianChoice.MenuInformation

/-!
# Safonov's theorem on menu-dependent information

Strzalecki, *Stochastic Choice Theory*, Section 5.4 (p. 80): the sufficiency part of Theorem 5.27.

* `theorem_5_27`: for a finite set `X`, `ρ` has a menu-dependent Bayes representation if and only if
  `≿*` is acyclic, and then there is a representation with a finite set of states.
* `theorem_5_27_positivity`: Positivity is sufficient, for every set `X`.
* The construction (`FairCoins.menuBayesRep`): the state is a profile of independent fair coins
  `z_x`, one for every alternative, and `v(x) = u(x) + c(x) z_x`. The message on the menu `A` is the
  recommended alternative; it comes with the frequency `ρ(x, A)` and is slightly good news about
  its own coin and slightly bad news about the coins of the other alternatives that are chosen. The
  weight `c(x)` is large, so that small news matters more than differences in `u`; if `x` is chosen
  for sure there is no news, and `u` decides.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

variable {X : Type u}

/-! ### Fair coins -/

/-- `z x`, `x ∈ X`, are pairwise uncorrelated random variables with values in `[-1, 1]`, mean zero
and variance one. -/
structure FairCoins {S : Type*} [MeasurableSpace S] (p : Measure S) (z : X → S → ℝ) : Prop where
  prob : IsProbabilityMeasure p
  measurable : ∀ x, Measurable (z x)
  abs_le : ∀ x s, |z x s| ≤ 1
  mean : ∀ x, ∫ s, z x s ∂p = 0
  square : ∀ x, ∫ s, z x s * z x s ∂p = 1
  uncorrelated : ∀ x y, x ≠ y → ∫ s, z x s * z y s ∂p = 0

/-- The values `1` and `-1` of a coin. -/
def coinValue (b : Bool) : ℝ := if b then 1 else -1

/-- Independent fair coins exist for every set `X`. The set of states is the set of subsets of `X`,
which is finite if `X` is finite. -/
theorem exists_fairCoins (X : Type u) : ∃ p : Measure (X → Bool),
    FairCoins p fun (x : X) (s : X → Bool) => coinValue (s x) := by
  have hw : (fun _ : Bool => (1 / 2 : ℝ)) ∈ beliefSet Bool :=
    ⟨fun _ => by norm_num, by norm_num⟩
  have h1 := isProbabilityMeasure_finiteLaw hw.1 hw.2
  let p : Measure (X → Bool) := Measure.infinitePi fun _ => finiteLaw fun _ : Bool => (1 / 2 : ℝ)
  have hz : ∀ x : X, Measurable fun s : X → Bool => coinValue (s x) := fun x =>
    (measurable_of_finite coinValue).comp (measurable_pi_apply x)
  have hlaw : ∀ (x : X) (f : Bool → ℝ), ∫ s, f (s x) ∂p = ∑ b, 1 / 2 * f b := by
    intro x f
    have h2 : p.map (fun s => s x) = finiteLaw fun _ : Bool => (1 / 2 : ℝ) :=
      Measure.infinitePi_map_eval _ x
    rw [← integral_finiteLaw hw, ← h2, integral_map (measurable_pi_apply x).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable]
  have hmean : ∀ x : X, ∫ s, coinValue (s x) ∂p = 0 := by
    intro x
    rw [hlaw x coinValue]
    norm_num [coinValue]
  refine ⟨p, ⟨inferInstance, hz, fun x s => ?_, hmean, fun x => ?_, fun x y hxy => ?_⟩⟩
  · unfold coinValue
    split_ifs <;> norm_num
  · rw [hlaw x fun b => coinValue b * coinValue b]
    norm_num [coinValue]
  · have h2 : iIndepFun (fun (x : X) (s : X → Bool) => coinValue (s x)) p :=
      iIndepFun_infinitePi (X := fun _ => coinValue) fun _ => measurable_of_finite _
    have h3 := (h2.indepFun hxy).integral_mul_eq_mul_integral (hz x).aestronglyMeasurable
      (hz y).aestronglyMeasurable
    rw [hmean, zero_mul] at h3
    exact h3

/-! ### The message probabilities -/

open Classical in
/-- The probability of the recommendation `x` in the state `s`, on the menu `A`. -/
noncomputable def signalWeight {S : Type*} (ρ : SCF X) (z : X → S → ℝ) (e : ℝ) (A : Finset X)
    (x : X) (s : S) : ℝ :=
  if 0 < ρ.P A x then
    ρ.P A x + e * (z x s - ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s) else 0

variable {S : Type*} [MeasurableSpace S] {p : Measure S} {z : X → S → ℝ} {ρ : SCF X} {e : ℝ}
  {A : Finset X}

theorem FairCoins.integrable (h : FairCoins p z) (x : X) : Integrable (z x) p := by
  have := h.prob
  exact Integrable.of_bound (h.measurable x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => h.abs_le x s)

theorem FairCoins.integrable_mul (h : FairCoins p z) (x y : X) :
    Integrable (fun s => z x s * z y s) p :=
  (h.integrable y).bdd_mul (h.measurable x).aestronglyMeasurable (c := 1)
    (Filter.Eventually.of_forall fun s => h.abs_le x s)

omit [MeasurableSpace S] in
theorem signalWeight_nonneg (hz : ∀ x s, |z x s| ≤ 1) (he : 0 ≤ e)
    (hA : ∀ x ∈ A, 0 < ρ.P A x → e * (1 + A.card) ≤ ρ.P A x) {x : X} (hx : x ∈ A) (s : S) :
    0 ≤ signalWeight ρ z e A x s := by
  classical
  rw [signalWeight]
  split_ifs with h
  · have h1 : |∑ y ∈ A with 0 < ρ.P A y, z y s| ≤ A.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => hz y s).trans ?_
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _
    have h2 : |ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s| ≤ A.card := by
      rw [abs_mul, abs_of_pos h]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ρ.le_one A x)).trans h1
    have h3 : -(1 + A.card : ℝ) ≤ z x s - ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s := by
      have h4 := (abs_le.1 (hz x s)).1
      have h5 := (abs_le.1 h2).2
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 he
    have h5 := hA x hx h
    linarith
  · exact le_rfl

omit [MeasurableSpace S] in
theorem sum_signalWeight (hA : A.Nonempty) (s : S) : ∑ x ∈ A, signalWeight ρ z e A x s = 1 := by
  classical
  simp only [signalWeight]
  have h1 : ∑ x ∈ A with 0 < ρ.P A x, ρ.P A x = 1 := by
    rw [← ρ.sum_eq_one A hA]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
    exact le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)) (ρ.nonneg A x)
  rw [← Finset.sum_filter, Finset.sum_add_distrib, h1, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1]
  ring

theorem FairCoins.measurable_signalWeight (h : FairCoins p z) (x : X) :
    Measurable (signalWeight ρ z e A x) := by
  classical
  unfold signalWeight
  by_cases hx : 0 < ρ.P A x
  · simp only [hx, ↓reduceIte]
    exact measurable_const.add (((h.measurable x).sub
      ((Finset.measurable_fun_sum _ fun y _ => h.measurable y).const_mul _)).const_mul _)
  · simp only [hx, ↓reduceIte]
    exact measurable_const

/-- The recommendation `x` comes with the probability `ρ(x, A)`. -/
theorem FairCoins.integral_signalWeight (h : FairCoins p z) (x : X) :
    ∫ s, signalWeight ρ z e A x s ∂p = ρ.P A x := by
  classical
  have := h.prob
  by_cases hx : 0 < ρ.P A x
  · simp only [signalWeight, hx, ↓reduceIte]
    have h1 : Integrable (fun s => ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s) p :=
      (integrable_finsetSum _ fun y _ => h.integrable y).const_mul _
    have h2 : Integrable (fun s => z x s - ρ.P A x * ∑ y ∈ A with 0 < ρ.P A y, z y s) p :=
      (h.integrable x).sub h1
    rw [integral_add (integrable_const _) (h2.const_mul _), integral_const,
      integral_const_mul, integral_sub (h.integrable x) h1, integral_const_mul,
      integral_finsetSum _ fun y _ => h.integrable y, h.mean]
    simp [h.mean]
  · simp only [signalWeight, hx, ↓reduceIte, integral_zero]
    exact le_antisymm (ρ.nonneg A x) (not_lt.1 hx)

open Classical in
/-- The news in the recommendation `x` about the coin of `y`. -/
theorem FairCoins.integral_signalWeight_mul (h : FairCoins p z) {x y : X} (hx : 0 < ρ.P A x)
    (hy : y ∈ A) : ∫ s, signalWeight ρ z e A x s * z y s ∂p =
      e * ((if x = y then 1 else 0) - ρ.P A x * if 0 < ρ.P A y then 1 else 0) := by
  have h0 : ∀ a b, ∫ s, z a s * z b s ∂p = if a = b then 1 else 0 := by
    intro a b
    split_ifs with hab
    · rw [hab, h.square]
    · exact h.uncorrelated a b hab
  have h1 : ∀ s, signalWeight ρ z e A x s * z y s = ρ.P A x * z y s +
      e * (z x s * z y s - ρ.P A x * ∑ t ∈ A with 0 < ρ.P A t, z t s * z y s) := by
    intro s
    rw [signalWeight, ite_eq_left hx, ← Finset.sum_mul]
    ring
  have h2 : Integrable (fun s => ρ.P A x * ∑ t ∈ A with 0 < ρ.P A t, z t s * z y s) p :=
    (integrable_finsetSum _ fun t _ => h.integrable_mul t y).const_mul _
  have h3 : Integrable (fun s => z x s * z y s -
      ρ.P A x * ∑ t ∈ A with 0 < ρ.P A t, z t s * z y s) p := (h.integrable_mul x y).sub h2
  simp only [h1]
  rw [integral_add ((h.integrable y).const_mul _) (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (h.integrable_mul x y) h2,
    integral_const_mul, integral_finsetSum _ fun t _ => h.integrable_mul t y, h.mean, h0]
  simp only [h0]
  rw [Finset.sum_ite_eq' (Finset.filter _ A), mul_zero, zero_add]
  simp only [Finset.mem_filter, hy, true_and]

/-! ### The representation -/

/-- **The construction for Theorem 5.27**. Let `z` be fair coins, `c > 0` and `e A > 0` small enough
for the probabilities of `A`. If `u(y) < u(x) + c(x) e(A) (1 / ρ(x, A) - 1)` whenever `x` is chosen
from `A` with positive probability and `y ≠ x` is in `A`, then `ρ` has a menu-dependent Bayes
representation with the utility `u(x) + c(x) z_x`. -/
theorem FairCoins.menuBayesRep (h : FairCoins p z) {u c : X → ℝ} {e : Finset X → ℝ}
    (hc : ∀ x, 0 < c x) (he : ∀ A, 0 < e A)
    (hA : ∀ A, ∀ x ∈ A, 0 < ρ.P A x → e A * (1 + A.card) ≤ ρ.P A x)
    (hu : ∀ A, ∀ x ∈ A, ∀ y ∈ A, y ≠ x → 0 < ρ.P A x →
      u y < u x + c x * (e A * (1 / ρ.P A x - 1))) :
    MenuBayesRep p (fun x s => u x + c x * z x s) ρ := by
  classical
  have := h.prob
  have hvi : ∀ x, Integrable (fun s => u x + c x * z x s) p := fun x =>
    (integrable_const _).add ((h.integrable x).const_mul _)
  refine ⟨h.prob, fun x => measurable_const.add ((h.measurable x).const_mul _), hvi,
    fun A hne => ?_⟩
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let r : A → S → ℝ := fun m s => signalWeight ρ z (e A) A m s
  have hr0 : ∀ m s, 0 ≤ r m s := fun m s => signalWeight_nonneg h.abs_le (he A).le (hA A) m.2 s
  have hr1 : ∀ s, ∑ m, r m s = 1 := fun s => by
    rw [← sum_signalWeight (ρ := ρ) (z := z) (e := e A) hne s]
    exact Finset.sum_coe_sort A fun x => signalWeight ρ z (e A) A x s
  have hrm : ∀ m, Measurable (r m) := fun m => h.measurable_signalWeight (m : X)
  have hrle : ∀ m s, r m s ≤ 1 := fun m s => by
    rw [← hr1 s]
    exact Finset.single_le_sum (fun m _ => hr0 m s) (Finset.mem_univ m)
  have hri : ∀ m, Integrable (r m) p := fun m =>
    Integrable.of_bound (hrm m).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr0 m s)]
      exact hrle m s)
  let b : S → A → ENNReal := fun s m => ENNReal.ofReal (r m s)
  have hbm : ∀ m, Measurable fun s => b s m := fun m => (hrm m).ennreal_ofReal
  have hb : Measurable (Function.uncurry b) := measurable_from_prod_countable_left hbm
  -- the experiment
  let β : Kernel S A := Kernel.withDensity (Kernel.const S Measure.count) b
  have hβ : ∀ s, β s = Measure.count.withDensity (b s) := fun s => by
    rw [Kernel.withDensity_apply _ hb, Kernel.const_apply]
  have hβm : ∀ s m, β s {m} = b s m := fun s m => by
    rw [hβ, withDensity_apply _ (measurableSet_singleton m), Measure.restrict_singleton,
      Measure.count_singleton, one_smul, lintegral_dirac]
  have hβM : IsMarkovKernel β := ⟨fun s => ⟨by
    rw [hβ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun m _ => hr0 m s, hr1, ENNReal.ofReal_one]⟩⟩
  have hlin : ∀ m : A, ∫⁻ s, b s m ∂p = ENNReal.ofReal (ρ.P A m) := fun m => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hri m)
      (Filter.Eventually.of_forall fun s => hr0 m s)]
    exact congrArg _ (h.integral_signalWeight (m : X))
  -- the posterior
  let q : Kernel A S := ⟨fun m => if 0 < ρ.P A m then
    (ENNReal.ofReal (ρ.P A m))⁻¹ • p.withDensity (fun s => b s m) else p, measurable_from_top⟩
  have hqpos : ∀ m : A, 0 < ρ.P A m → q m = (ENNReal.ofReal (ρ.P A m))⁻¹ •
      p.withDensity fun s => b s m := fun m hm => ite_eq_left hm
  have hqM : IsMarkovKernel q := by
    refine ⟨fun m => ?_⟩
    by_cases hm : 0 < ρ.P A m
    · refine ⟨?_⟩
      rw [hqpos m hm, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, hlin, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hm).ne' ENNReal.ofReal_ne_top
    · have h1 : q m = p := ite_eq_right hm
      rw [h1]
      exact h.prob
  have hpost : IsPosterior p β q := by
    refine isPosterior_of_density hb hβ fun m h0 _ => ?_
    rw [hlin] at h0 ⊢
    exact hqpos m (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h0))
  -- the law of the recommendation
  have hlaw : β ∘ₘ p = finiteLaw fun m : A => ρ.P A m := by
    refine Measure.ext_of_singleton fun m => ?_
    have := isProbabilityMeasure_finiteLaw (p := fun m : A => ρ.P A m)
      (fun m => ρ.nonneg A m) (by
        rw [← ρ.sum_eq_one A hne]
        exact Finset.sum_coe_sort A fun x => ρ.P A x)
    rw [Measure.bind_apply (measurableSet_singleton m) β.aemeasurable, lintegral_congr fun s =>
      hβm s m, hlin, ← finiteLaw_real_singleton (fun m : A => ρ.nonneg A m) m, ofReal_measureReal]
  -- posterior expected utilities
  have hE : ∀ m : A, 0 < ρ.P A m → ∀ y ∈ A, ∫ s, u y + c y * z y s ∂q m = u y + c y * (e A *
      ((if (m : X) = y then 1 / ρ.P A m else 0) - if 0 < ρ.P A y then 1 else 0)) := by
    intro m hm y hy
    have h1 : Integrable (fun s => r m s * z y s) p :=
      (h.integrable y).bdd_mul (hrm m).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hr0 m s)]
          exact hrle m s)
    have h2 : ∀ s, (b s m).toReal • (u y + c y * z y s) = u y * r m s + c y * (r m s * z y s) := by
      intro s
      rw [ENNReal.toReal_ofReal (hr0 m s), smul_eq_mul]
      ring
    rw [hqpos m hm, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (hbm m)
      (Filter.Eventually.of_forall fun s => ENNReal.ofReal_lt_top)]
    simp only [h2]
    rw [integral_add ((hri m).const_mul _) (h1.const_mul _), integral_const_mul,
      integral_const_mul]
    have h3 : ∫ s, r m s ∂p = ρ.P A m := h.integral_signalWeight (m : X)
    have h4 : ∫ s, r m s * z y s ∂p = e A * ((if (m : X) = y then 1 else 0) -
        ρ.P A m * if 0 < ρ.P A y then 1 else 0) := h.integral_signalWeight_mul hm hy
    rw [h3, h4, ENNReal.toReal_inv, ENNReal.toReal_ofReal hm.le, smul_eq_mul]
    have h5 : ρ.P A m ≠ 0 := hm.ne'
    split_ifs <;> field_simp <;> ring
  -- after the recommendation `m` only `m` is optimal
  have hopt : ∀ m : A, 0 < ρ.P A m → ∀ x ∈ A, (∀ y ∈ A, ∫ s, u y + c y * z y s ∂q m ≤
      ∫ s, u x + c x * z x s ∂q m) ↔ (m : X) = x := by
    intro m hm x hx
    have h1 : ∀ y ∈ A, y ≠ m → ∫ s, u y + c y * z y s ∂q m < ∫ s, u m + c m * z m s ∂q m := by
      intro y hy hne'
      have h2 := hu A m m.2 y hy hne' hm
      rw [hE m hm y hy, hE m hm m m.2, ite_eq_right (Ne.symm hne'), ite_eq_left rfl,
        ite_eq_left hm]
      refine lt_of_le_of_lt ?_ h2
      have h3 : 0 ≤ c y * (e A * if 0 < ρ.P A y then (1 : ℝ) else 0) :=
        mul_nonneg (hc y).le (mul_nonneg (he A).le (by split_ifs <;> norm_num))
      rw [zero_sub, mul_neg, mul_neg]
      linarith
    constructor
    · intro h2
      by_contra hn
      exact absurd (h2 m m.2) (not_le.2 (h1 x hx (Ne.symm hn)))
    · rintro rfl y hy
      by_cases hym : y = m
      · rw [hym]
      · exact (h1 y hy hym).le
  refine ⟨A, ⊤, β, q, hβM, hqM, hpost, fun x hx => ?_⟩
  rw [integral_kernel_real p β trivial, hlaw, finiteLaw_real fun m : A => ρ.nonneg A m,
    Finset.sum_filter]
  rw [Finset.sum_eq_single (⟨x, hx⟩ : A)]
  · by_cases hx0 : 0 < ρ.P A x
    · exact (ite_eq_left ((hopt ⟨x, hx⟩ hx0 x hx).2 rfl)).symm
    · have h1 : ρ.P A x = 0 := le_antisymm (not_lt.1 hx0) (ρ.nonneg A x)
      simp [h1]
  · intro m _ hmx
    by_cases hm : 0 < ρ.P A m
    · exact ite_eq_right fun h1 => hmx (Subtype.ext ((hopt m hm x hx).1 h1))
    · have h1 : ρ.P A m = 0 := le_antisymm (not_lt.1 hm) (ρ.nonneg A m)
      simp [h1]
  · exact fun hn => absurd (Finset.mem_univ _) hn

/-- Small enough numbers `e(A)` exist. -/
theorem exists_small (ρ : SCF X) : ∃ e : Finset X → ℝ, (∀ A, 0 < e A) ∧
    ∀ A, ∀ x ∈ A, 0 < ρ.P A x → e A * (1 + A.card) ≤ ρ.P A x := by
  classical
  have h : ∀ A : Finset X, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ A, 0 < ρ.P A x → d * (1 + A.card) ≤ ρ.P A x := by
    intro A
    have hpos : (0 : ℝ) < 1 + A.card := by positivity
    rcases (A.filter fun x => 0 < ρ.P A x).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun x hx h => ?_⟩
      exact absurd (Finset.mem_filter.2 ⟨hx, h⟩) (h0 ▸ Finset.notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image _ (ρ.P A) h0
      refine ⟨ρ.P A x₀ / (1 + A.card), div_pos (Finset.mem_filter.1 hx₀).2 hpos, fun x hx h => ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne']
      exact hmin x (Finset.mem_filter.2 ⟨hx, h⟩)
  choose e he using h
  exact ⟨e, fun A => (he A).1, fun A => (he A).2⟩

/-- If `x` is chosen from `A` for sure, then nothing else is chosen; otherwise `ρ(x, A) < 1`. -/
theorem sureOver_or_lt (ρ : SCF X) {A : Finset X} {x y : X} (hy : y ∈ A) (hne : y ≠ x) :
    SureOver ρ x y ∨ ρ.P A x < 1 := by
  rcases (ρ.le_one A x).eq_or_lt with h | h
  · exact Or.inl ⟨Ne.symm hne, A, hy, h⟩
  · exact Or.inr h

/-- **Theorem 5.27, Positivity** (Safonov; Strzalecki, p. 80): if `ρ` satisfies Positivity, then it
has a menu-dependent Bayes representation. The set `X` is arbitrary. -/
theorem theorem_5_27_positivity {ρ : SCF X} (h : Positivity ρ) : HasMenuBayesRep ρ := by
  obtain ⟨p, hp⟩ := exists_fairCoins X
  obtain ⟨e, he, hA⟩ := exists_small ρ
  refine ⟨X → Bool, inferInstance, p, _, hp.menuBayesRep (u := fun _ => 0) (c := fun _ => 1)
    (fun _ => one_pos) he hA fun A x hx y hy hne hpos => ?_⟩
  have h1 : ρ.P A x < 1 := by
    have h2 : ρ.P A x + ρ.P A y ≤ ∑ t ∈ A, ρ.P A t := by
      classical
      rw [← Finset.sum_pair (Ne.symm hne)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) fun t _ _ => ρ.nonneg A t
    rw [ρ.sum_eq_one A ⟨x, hx⟩] at h2
    linarith [h A y hy]
  rw [zero_add, one_mul]
  exact mul_pos (he A) (sub_pos.2 (one_lt_one_div hpos h1))

/-- **Theorem 5.27, sufficiency for a finite set `X`** (Safonov; Strzalecki, p. 80): if `≿*` is
acyclic, then there is a menu-dependent Bayes representation with a finite set of states. -/
theorem theorem_5_27_sufficiency [Finite X] {ρ : SCF X}
    (h : CE.Foundations.AcyclicRel (SureOver ρ)) :
    ∃ (S : Type u) (_ : Finite S) (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S)
      (p : Measure S) (v : X → S → ℝ), MenuBayesRep p v ρ := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨p, hp⟩ := exists_fairCoins X
  obtain ⟨e, he, hA⟩ := exists_small ρ
  obtain ⟨u, -, hu⟩ := (CE.Foundations.acyclicPair_iff_exists_utility
    (R := SureOver ρ) (P := SureOver ρ) fun _ _ h => h).1 h
  -- one constant that is large enough for all menus and pairs of alternatives
  let g : Finset X × X → ℝ := fun a => e a.1 * (1 / ρ.P a.1 a.2 - 1)
  let C : ℝ := 1 + ∑ a : (Finset X × X) × X, |(u a.2 - u a.1.2) / g a.1|
  have hC : ∀ a : (Finset X × X) × X, (u a.2 - u a.1.2) / g a.1 < C := by
    intro a
    have h1 := Finset.single_le_sum (f := fun a : (Finset X × X) × X =>
      |(u a.2 - u a.1.2) / g a.1|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self ((u a.2 - u a.1.2) / g a.1)
    dsimp only [C]
    linarith
  have hC0 : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun a _ => abs_nonneg _)
  refine ⟨X → Bool, inferInstance, inferInstance, inferInstance, p, _,
    hp.menuBayesRep (u := u) (c := fun _ => C) (fun _ => hC0) he hA
      fun A x hx y hy hne hpos => ?_⟩
  rcases sureOver_or_lt ρ hy hne with h1 | h1
  · refine lt_of_lt_of_le (hu x y h1) (le_add_of_nonneg_right ?_)
    exact mul_nonneg hC0.le (mul_nonneg (he A).le
      (sub_nonneg.2 (one_le_one_div hpos (ρ.le_one A x))))
  · have h2 : 0 < e A * (1 / ρ.P A x - 1) := mul_pos (he A) (sub_pos.2 (one_lt_one_div hpos h1))
    have h3 := (div_lt_iff₀ h2).1 (hC ((A, x), y))
    linarith

/-- **Theorem 5.27** (Safonov 2017; Strzalecki, p. 80), for a finite set `X`: `ρ` has a
menu-dependent Bayes representation if and only if `≿*` is acyclic. -/
theorem theorem_5_27 [Finite X] (ρ : SCF X) :
    HasMenuBayesRep ρ ↔ CE.Foundations.AcyclicRel (SureOver ρ) := by
  constructor
  · rintro ⟨S, mS, p, v, h⟩
    exact theorem_5_27_necessity h
  · intro h
    obtain ⟨S, -, mS, -, p, v, h1⟩ := theorem_5_27_sufficiency h
    exact ⟨S, mS, p, v, h1⟩

end Strzalecki.BayesianChoice
