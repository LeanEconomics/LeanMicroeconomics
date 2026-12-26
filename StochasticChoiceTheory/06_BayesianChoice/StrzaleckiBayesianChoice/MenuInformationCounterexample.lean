/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiBayesianChoice.MenuInformation

/-!
# Safonov's theorem fails for infinitely many alternatives

Strzalecki, *Stochastic Choice Theory*, Section 5.4 (p. 80), Theorem 5.27. The theorem is true for a
finite set `X` and, under Positivity, for every set `X`. Without these assumptions acyclicity of
`≿*` is not sufficient, already for the countable set `X = ℕ` (`theorem_5_27_printed_false`).

In the example `0` is chosen for sure from `{0, 1}`, so that the expected utility of `0` under the
prior is higher. From `{0, 1, n}` the alternative `1` is chosen with probability `1 - 1 / (n + 1)`.
So a Bayesian agent considers `1` at least as good as `0` except on an event whose probability goes
to zero, and by integrability of the utilities `1` is then at least as good ex ante.
-/

namespace Strzalecki.BayesianChoice

open MeasureTheory ProbabilityTheory RandomUtility

universe u

/-- If `y` is chosen from a menu with `x`, then `x` can only be better on the event that `y` is not
chosen: for the conditional probability `f` of this event given the state,
`E_p (v(x) - v(y)) ≤ E_p f (v(x) - v(y))`. -/
theorem MenuBayesRep.exists_bound {X : Type u} {S : Type*} [MeasurableSpace S] {p : Measure S}
    {v : X → S → ℝ} {ρ : SCF X} (h : MenuBayesRep p v ρ) {A : Finset X} {x y : X} (hx : x ∈ A)
    (hy : y ∈ A) : ∃ f : S → ℝ, Measurable f ∧ (∀ s, 0 ≤ f s) ∧ (∀ s, f s ≤ 1) ∧
      ∫ s, f s ∂p = 1 - ρ.P A y ∧
        ∫ s, v x s - v y s ∂p ≤ ∫ s, f s * (v x s - v y s) ∂p := by
  have := h.prior
  obtain ⟨M, mM, β, q, hβ, hq, hpost, hc⟩ := h.choice A ⟨y, hy⟩
  set E : Set M := {m | ∀ z ∈ A, ∫ s', v z s' ∂q m ≤ ∫ s', v y s' ∂q m} with hE
  have mE : MeasurableSet E := measurableSet_optimal h.measurable q A y
  have hm : Measurable fun s => (β s).real E := (β.measurable_coe mE).ennreal_toReal
  have hb : ∀ s, ‖(β s).real E‖ ≤ 1 := fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hi : Integrable (fun s => (β s).real E) p :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have hD : Integrable (fun s => v x s - v y s) p := (h.integrable x).sub (h.integrable y)
  have hD' : Integrable (fun s => (β s).real E * (v x s - v y s)) p :=
    hD.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  -- on the event that `y` is optimal, `x` is not better
  have key : ∫ s, (β s).real E * (v x s - v y s) ∂p ≤ 0 := by
    have h1 : Integrable (Function.uncurry fun s m => E.indicator 1 m * (v x s - v y s))
        (p ⊗ₘ β) :=
      (integrable_uncurry_fst (β := β) hD).bdd_mul
        ((measurable_one.indicator mE).comp measurable_snd).aestronglyMeasurable (c := 1)
        (Filter.Eventually.of_forall fun z => by
          by_cases hz : z.2 ∈ E
          · simp [hz]
          · simp [hz])
    have h2 := hpost.integral_eq h1
    simp only [integral_mul_const, integral_const_mul, integral_indicator_one mE] at h2
    rw [h2]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hpost.ae_integrable (h.integrable x), hpost.ae_integrable (h.integrable y)]
      with m ix iy
    by_cases hmE : m ∈ E
    · rw [Set.indicator_of_mem hmE, integral_sub ix iy]
      simpa using hmE x hx
    · simp [hmE]
  refine ⟨fun s => 1 - (β s).real E, measurable_const.sub hm, fun s =>
    sub_nonneg.2 measureReal_le_one, fun s => sub_le_self _ measureReal_nonneg, ?_, ?_⟩
  · rw [integral_sub (integrable_const _) hi, ← hc y hy]
    simp
  · have h1 : ∀ s, (1 - (β s).real E) * (v x s - v y s) =
        (v x s - v y s) - (β s).real E * (v x s - v y s) := fun s => by ring
    simp only [h1]
    rw [integral_sub hD hD']
    linarith

/-- An integrable function `D` has `∫ f D` small if `0 ≤ f ≤ 1` has a small integral. -/
theorem exists_small_integral {S : Type*} [MeasurableSpace S] {p : Measure S}
    [IsProbabilityMeasure p] {D : S → ℝ} (hD : Integrable D p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ f : S → ℝ, Measurable f → (∀ s, 0 ≤ f s) → (∀ s, f s ≤ 1) →
      ∫ s, f s * D s ∂p ≤ K * ∫ s, f s ∂p + δ := by
  have hint : ∀ K : ℕ, Integrable (fun s => max (|D s| - K) 0) p := fun K =>
    ((hD.abs.sub (integrable_const _)).sup (integrable_const 0))
  have hlim : Filter.Tendsto (fun K : ℕ => ∫ s, max (|D s| - K) 0 ∂p) Filter.atTop
      (nhds (∫ _, (0 : ℝ) ∂p)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => |D s|)
      (fun K => (hint K).aestronglyMeasurable) hD.abs
      (fun K => Filter.Eventually.of_forall fun s => ?_)
      (Filter.Eventually.of_forall fun s => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (Nat.cast_nonneg K)) (abs_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_ge |D s|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with K hK
      have h1 : (N : ℝ) ≤ K := Nat.cast_le.2 hK
      exact (max_eq_right (by linarith)).symm
  rw [integral_zero] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually_lt_const hδ).exists
  refine ⟨K, fun f hf h0 h1 => ?_⟩
  have hfi : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]
      exact h1 s)
  have hfD : Integrable (fun s => f s * D s) p :=
    hD.bdd_mul hf.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 s)]
      exact h1 s)
  have h2 : ∀ s, f s * D s ≤ K * f s + max (|D s| - K) 0 := by
    intro s
    have h3 := le_abs_self (D s)
    have h4 := le_max_left (|D s| - K) 0
    have h5 := le_max_right (|D s| - K) 0
    have h6 := mul_le_mul_of_nonneg_left (show D s ≤ K + max (|D s| - K) 0 by linarith) (h0 s)
    have h7 := mul_le_mul_of_nonneg_right (h1 s) h5
    linarith
  calc ∫ s, f s * D s ∂p ≤ ∫ s, K * f s + max (|D s| - K) 0 ∂p :=
        integral_mono hfD ((hfi.const_mul _).add (hint K)) h2
    _ = K * ∫ s, f s ∂p + ∫ s, max (|D s| - K) 0 ∂p := by
        rw [integral_add (hfi.const_mul _) (hint K), integral_const_mul]
    _ ≤ _ := by linarith

/-! ### The example -/

open Classical in
/-- The choice probabilities of the example: from a menu with `0` and `1`, `0` is chosen with
probability one over the sum of the elements of the menu, and otherwise `1`. From the other
menus the choice is uniform. -/
noncomputable def slowSCF : SCF ℕ :=
  SCF.mk' (fun A x => if 0 ∈ A ∧ 1 ∈ A then
      (if x = 0 then (1 / ((∑ y ∈ A, y : ℕ) : ℝ)) else
        if x = 1 then 1 - 1 / ((∑ y ∈ A, y : ℕ) : ℝ) else 0)
      else 1 / (A.card : ℝ))
    (fun A x _ => by
      split_ifs with h
      · positivity
      · have h1 : 1 ≤ ∑ y ∈ A, y := Finset.single_le_sum (f := fun y => y)
          (fun y _ => Nat.zero_le y) h.2
        exact sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast h1))
      · exact le_rfl
      · positivity)
    fun A hA => by
      by_cases h : 0 ∈ A ∧ 1 ∈ A
      · simp only [h, and_self, ↓reduceIte]
        rw [← Finset.sum_subset (s₁ := {0, 1})
          (Finset.insert_subset h.1 (Finset.singleton_subset_iff.2 h.2)) fun x _ hx => ?_]
        · rw [Finset.sum_pair zero_ne_one]
          simp
        · have h0 : x ≠ 0 := fun h => hx (by simp [h])
          have h1 : x ≠ 1 := fun h => hx (by simp [h])
          simp [h0, h1]
      · simp only [h, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel (Nat.cast_ne_zero.2 hA.card_pos.ne')

theorem slowSCF_zero {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) :
    slowSCF.P A 0 = 1 / ((∑ y ∈ A, y : ℕ) : ℝ) := by
  rw [slowSCF, SCF.mk'_apply h0, ite_eq_left ⟨h0, h1⟩, ite_eq_left rfl]

theorem slowSCF_one {A : Finset ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A) :
    slowSCF.P A 1 = 1 - 1 / ((∑ y ∈ A, y : ℕ) : ℝ) := by
  rw [slowSCF, SCF.mk'_apply h1, ite_eq_left ⟨h0, h1⟩, ite_eq_right one_ne_zero, ite_eq_left rfl]

/-- In the example the only sure choice between different alternatives is `0` over `1`. -/
theorem sureOver_slowSCF {x y : ℕ} (h : SureOver slowSCF x y) : x = 0 ∧ y = 1 := by
  obtain ⟨hne, A, hy, h1⟩ := h
  have hx : x ∈ A := by
    by_contra hn
    rw [slowSCF.eq_zero A x hn] at h1
    exact zero_ne_one h1
  by_cases h : 0 ∈ A ∧ 1 ∈ A
  · have hle : ∀ z ∈ A, z ≠ 1 → 1 + z ≤ ∑ y ∈ A, y := by
      intro z hz hz1
      rw [← Finset.sum_pair (f := fun y => y) (Ne.symm hz1)]
      exact Finset.sum_le_sum_of_subset
        (Finset.insert_subset h.2 (Finset.singleton_subset_iff.2 hz))
    have hS : 1 ≤ ∑ y ∈ A, y := hle 0 h.1 zero_ne_one
    have hS' : (0 : ℝ) < ((∑ y ∈ A, y : ℕ) : ℝ) := by exact_mod_cast hS
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨rfl, ?_⟩
      by_contra hy1
      rw [slowSCF_zero h.1 h.2, div_eq_one_iff_eq hS'.ne'] at h1
      have h2 : 1 = ∑ y ∈ A, y := by exact_mod_cast h1
      have h3 := hle y hy hy1
      omega
    · exfalso
      rcases eq_or_ne x 1 with rfl | hx1
      · rw [slowSCF_one h.1 h.2] at h1
        have h2 := one_div_pos.2 hS'
        linarith
      · rw [slowSCF, SCF.mk'_apply hx, ite_eq_left h, ite_eq_right hx0, ite_eq_right hx1] at h1
        exact zero_ne_one h1
  · exfalso
    rw [slowSCF, SCF.mk'_apply hx, ite_eq_right h] at h1
    have h2 : (A.card : ℝ) = 1 := by
      have h3 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne'
      exact ((div_eq_one_iff_eq h3).1 h1).symm
    exact hne (Finset.card_le_one.1 (by exact_mod_cast h2.le) x hx y hy)

/-- **Theorem 5.27 is false for infinite sets of alternatives** (Strzalecki, p. 80): for `X = ℕ`
there is a stochastic choice function with an acyclic relation `≿*`, in fact only `0 ≿* 1` holds
between different alternatives, that has no menu-dependent Bayes representation, for any space of
states, prior and utility function. -/
theorem theorem_5_27_printed_false : CE.Foundations.AcyclicRel (SureOver slowSCF) ∧
    (∀ x y, SureOver slowSCF x y ↔ x = 0 ∧ y = 1) ∧
      ∀ (S : Type u) (_ : MeasurableSpace S) (p : Measure S) (v : ℕ → S → ℝ),
        ¬ MenuBayesRep p v slowSCF := by
  have h01 : SureOver slowSCF 0 1 := by
    refine ⟨zero_ne_one, {0, 1}, by simp, ?_⟩
    rw [slowSCF_zero (by simp) (by simp)]
    simp
  refine ⟨fun x y hxy hyx => ?_, fun x y => ⟨sureOver_slowSCF, ?_⟩, fun S mS p v h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := sureOver_slowSCF hyx
    rcases Relation.ReflTransGen.cases_tail hxy with h | ⟨z, -, h⟩
    · exact zero_ne_one h
    · exact zero_ne_one (sureOver_slowSCF h).2
  · rintro ⟨rfl, rfl⟩
    exact h01
  · have := h.prior
    have hD : Integrable (fun s => v 0 s - v 1 s) p := (h.integrable 0).sub (h.integrable 1)
    have hpos : 0 < ∫ s, v 0 s - v 1 s ∂p := by
      rw [integral_sub (h.integrable 0) (h.integrable 1)]
      exact sub_pos.2 (h.integral_lt h01)
    set d := ∫ s, v 0 s - v 1 s ∂p with hd
    obtain ⟨K, hK⟩ := exists_small_integral hD (half_pos hpos)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * K / d)
    obtain ⟨f, hf, h0, h1, h2, h3⟩ := h.exists_bound (A := {0, 1, n + 2}) (x := 0) (y := 1)
      (by simp) (by simp)
    have h4 := hK f hf h0 h1
    have h5 : ∑ y ∈ ({0, 1, n + 2} : Finset ℕ), y = n + 3 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      omega
    rw [h2, slowSCF_one (by simp) (by simp), h5, sub_sub_cancel] at h4
    have h6 : (K : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) < d / 2 := by
      rw [div_lt_iff₀ hpos] at hn
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    linarith

end Strzalecki.BayesianChoice
