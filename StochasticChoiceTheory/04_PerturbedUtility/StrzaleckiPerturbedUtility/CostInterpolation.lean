/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import StrzaleckiPerturbedUtility.CostExamples

/-!
# Costs with given marginal costs at finitely many points

Tools for Theorem 3.39 (Strzalecki, p. 43). A strictly increasing function on a finite subset of
`(0, 1)` is the derivative of a steep cost `φ`; a strictly increasing function on a finite subset of
`[0, 1]` consists of slopes of supporting lines of a cost `φ`. In both cases `φ` is real-valued and
continuous on `[0, 1]`.
-/

namespace Strzalecki.PerturbedUtility

open Filter Topology

/-- A weakly increasing function on a finite set of reals extends to a continuous and weakly
increasing function on the line. -/
theorem exists_monotone_extension (f : ℝ → ℝ) (s : Finset ℝ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a ≤ f b) :
    ∃ h : ℝ → ℝ, Continuous h ∧ Monotone h ∧ ∀ a ∈ s, h a = f a := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, continuous_const, monotone_const, fun a ha => by simp at ha⟩
  | insert a s ha ih =>
    obtain ⟨h, hc, hm, he⟩ := ih fun b hb c hc => hf b (Finset.mem_insert_of_mem hb) c
      (Finset.mem_insert_of_mem hc)
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have hms : m ∈ s := s.max'_mem hs
      have hma : m < a := ha m hms
      have hfm : f m ≤ f a := hf m (Finset.mem_insert_of_mem hms) a (Finset.mem_insert_self a s) hma
      have hc0 : 0 ≤ (f a - f m) / (a - m) := div_nonneg (by linarith) (by linarith)
      refine ⟨fun q => h (min q m) + (f a - f m) / (a - m) * max 0 (q - m), by fun_prop, ?_, ?_⟩
      · intro q r hqr
        exact add_le_add (hm (min_le_min_right m hqr))
          (mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hc0)
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · dsimp only
          rw [min_eq_right hma.le, max_eq_right (by linarith), he m hms,
            div_mul_cancel₀ _ (by linarith)]
          ring
        · have hbm : b ≤ m := s.le_max' b hb
          dsimp only
          rw [min_eq_left hbm, max_eq_left (by linarith), mul_zero, add_zero, he b hb]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨fun _ => f a, continuous_const, monotone_const, fun b hb => ?_⟩
      have hba : b = a := by simpa using hb
      rw [hba]

/-- The strictly increasing values `f` leave room for a small multiple of `u`. -/
theorem exists_small_slope (f u : ℝ → ℝ) (s : Finset ℝ)
    (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → f a - ε * u a ≤ f b - ε * u b := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ s, ∀ b ∈ s, a < b → f a - ε * u a ≤ f b - ε * u b := by
    refine (Filter.eventually_all_finset s).2 fun a ha =>
      (Filter.eventually_all_finset s).2 fun b hb => ?_
    by_cases hab : a < b
    · have h2 : Tendsto (fun ε : ℝ => f b - ε * u b - (f a - ε * u a)) (𝓝 0) (𝓝 (f b - f a)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h3 := h2.eventually (lt_mem_nhds (sub_pos.2 (hf a ha b hb hab)))
      exact (h3.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => by linarith
    · exact Eventually.of_forall fun ε h => absurd h hab
  obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

/-- A continuous function whose derivative on `(0, 1)` is continuous and strictly increasing is a
cost, and its marginal cost is this derivative. -/
theorem isCost_of_hasDerivAt {f g : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (hd : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g q) q) (hg : ContinuousOn g (Set.Ioo 0 1))
    (hm : StrictMonoOn g (Set.Ioo 0 1)) : IsCost (fun q => (f q : EReal)) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, marginal (fun q => (f q : EReal)) q = g q := by
  have h1 : Set.EqOn (deriv f) g (Set.Ioo 0 1) := fun q hq => (hd q hq).deriv
  refine ⟨isCost_of_real ?_ ?_, fun q hq => ?_⟩
  · refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hc ?_
    rw [interior_Icc]
    exact hm.congr h1.symm
  · refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).2
      ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hg.congr h1)
  · rw [marginal_of_real]
    exact h1 hq

theorem hasDerivAt_primitive {h : ℝ → ℝ} (hc : Continuous h) (q : ℝ) :
    HasDerivAt (fun q => ∫ t in (0 : ℝ)..q, h t) (h q) q :=
  (hc.integral_hasStrictDerivAt 0 q).hasDerivAt

/-- **A steep cost with given marginal costs** at finitely many points of `(0, 1)`. -/
theorem exists_steep_cost (w : ℝ → ℝ) (s : Finset ℝ) (hs : ∀ a ∈ s, a ∈ Set.Ioo (0 : ℝ) 1)
    (hw : ∀ a ∈ s, ∀ b ∈ s, a < b → w a < w b) : ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧
      IsCost (fun q => (f q : EReal)) ∧ IsSteep (fun q => (f q : EReal)) ∧
        ∀ a ∈ s, marginal (fun q => (f q : EReal)) a = w a := by
  obtain ⟨ε, hε, h1⟩ := exists_small_slope w Real.log s hw
  obtain ⟨h, hc, hm, he⟩ := exists_monotone_extension (fun q => w q - ε * Real.log q) s h1
  let f : ℝ → ℝ := fun q => ε * (q * Real.log q - q) + ∫ t in (0 : ℝ)..q, h t
  have hcf : Continuous f :=
    (continuous_const.mul (Real.continuous_mul_log.sub continuous_id)).add
      (continuous_iff_continuousAt.2 fun q => (hasDerivAt_primitive hc q).continuousAt)
  have hd : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (ε * Real.log q + h q) q := by
    intro q hq
    have h2 := (((Real.hasDerivAt_mul_log hq.1.ne').sub (hasDerivAt_id q)).const_mul ε).add
      (hasDerivAt_primitive hc q)
    have h3 : ε * Real.log q + h q = ε * (Real.log q + 1 - 1) + h q := by ring
    rw [h3]
    exact h2
  have hg : ContinuousOn (fun q => ε * Real.log q + h q) (Set.Ioo 0 1) := fun q hq =>
    ((continuousAt_const.mul (Real.continuousAt_log hq.1.ne')).add
      hc.continuousAt).continuousWithinAt
  have hgm : StrictMonoOn (fun q => ε * Real.log q + h q) (Set.Ioo 0 1) := fun a ha b _ hab =>
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Real.log_lt_log ha.1 hab) hε) (hm hab.le)
  obtain ⟨h3, h4⟩ := isCost_of_hasDerivAt hcf.continuousOn hd hg hgm
  refine ⟨f, hcf.continuousOn, h3, ?_, fun a ha => ?_⟩
  · have h5 : Tendsto (fun q => ε * Real.log q + h q) (𝓝[>] 0) atBot :=
      (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hε).atBot_add
        (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine h5.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with q hq
    exact (h4 q hq).symm
  · rw [h4 a (hs a ha), he a ha]
    ring

/-- **A cost with given supporting lines** at finitely many points of `[0, 1]`, the end points
included. -/
theorem exists_cost_support (w : ℝ → ℝ) (s : Finset ℝ)
    (hw : ∀ a ∈ s, ∀ b ∈ s, a < b → w a < w b) : ∃ f : ℝ → ℝ, Continuous f ∧
      IsCost (fun q => (f q : EReal)) ∧ ∀ a ∈ s, ∀ r, f a + w a * (r - a) ≤ f r := by
  obtain ⟨ε, hε, h1⟩ := exists_small_slope w id s hw
  obtain ⟨h, hc, hm, he⟩ := exists_monotone_extension (fun q => w q - ε * id q) s h1
  let g : ℝ → ℝ := fun q => ε * q + h q
  have hgc : Continuous g := by fun_prop
  have hgm : StrictMono g := fun a b hab =>
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab hε) (hm hab.le)
  let f : ℝ → ℝ := fun q => ∫ t in (0 : ℝ)..q, g t
  have hd : ∀ q, HasDerivAt f (g q) q := hasDerivAt_primitive hgc
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun q => (hd q).continuousAt
  refine ⟨f, hcf, (isCost_of_hasDerivAt hcf.continuousOn (fun q _ => hd q) hgc.continuousOn
    (hgm.strictMonoOn _)).1, fun a ha r => ?_⟩
  have hga : g a = w a := by
    simp only [g]
    rw [he a ha, id]
    ring
  rw [← hga]
  rcases lt_trichotomy a r with h2 | h2 | h2
  · obtain ⟨c, hcm, h3⟩ := exists_hasDerivAt_eq_slope f g h2 hcf.continuousOn fun q _ => hd q
    have h4 := hgm hcm.1
    rw [h3, lt_div_iff₀ (by linarith)] at h4
    linarith
  · rw [h2, sub_self, mul_zero, add_zero]
  · obtain ⟨c, hcm, h3⟩ := exists_hasDerivAt_eq_slope f g h2 hcf.continuousOn fun q _ => hd q
    have h4 := hgm hcm.2
    rw [h3, div_lt_iff₀ (by linarith)] at h4
    linarith

end Strzalecki.PerturbedUtility
