/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiDynamicChoice.HistoryAxioms
import Mathlib.Probability.Moments.Covariance

/-!
# History dependence: selection and state dependence

Strzalecki, *Stochastic Choice Theory*, Example 7.1 and the random effects model (pp. 99-101), and
Section 7.4 (pp. 105-107): state-dependent utility and Example 7.17 (random assignment).

* Example 7.1 is verbal; we make it exact with two types whose choices are independent over time
  (`example_7_1_persistent`) and with a habit-forming good (`example_7_1_habit`).
* In the random effects model with persistent `v` and shocks that are independent and identically
  distributed over time, a choice makes the same choice in the next period weakly more likely
  (`claim_7_1_random_effects`).
* Random assignment: if the first alternative is assigned by a lottery that is independent of the
  utilities, then the choices of period 2 depend on it only through state dependence.
-/

namespace Strzalecki.DynamicChoice

open MeasureTheory
open Strzalecki.RandomUtility

universe u v

variable {X₁ : Type u} {X₂ : Type v} {Ω : Type*} [MeasurableSpace Ω]

/-! ### State-dependent utility -/

/-- Every state-dependent random utility without ties defines joint choice probabilities. -/
theorem exists_sdruRep (P : Measure Ω) [IsProbabilityMeasure P] {U₁ : Ω → X₁ → ℝ}
    {U₂ : Ω → X₁ → X₂ → ℝ} (h₁ : Measurable U₁) (h₂ : ∀ x₁, Measurable fun ω => U₂ ω x₁)
    (p₁ : IsProper P U₁) (p₂ : ∀ x₁, IsProper P fun ω => U₂ ω x₁) :
    ∃ ρ : JointSCF X₁ X₂, SDRURep P U₁ U₂ ρ := by
  refine ⟨JointSCF.mk' (fun A₁ A₂ x₁ x₂ =>
      P.real (argmaxEvent U₁ A₁ x₁ ∩ argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂))
    (fun _ _ _ _ _ _ => measureReal_nonneg) (fun A₁ A₂ hA₁ hA₂ => ?_), inferInstance, h₁, h₂,
    fun A₁ A₂ x₁ hx₁ x₂ hx₂ => JointSCF.mk'_apply hx₁ hx₂⟩
  rw [Finset.sum_congr rfl fun x₁ _ => sum_real_inter_argmaxEvent (h₂ x₁) (p₂ x₁)
    (measurableSet_argmaxEvent h₁ A₁ x₁) hA₂]
  exact p₁.sum_real_argmaxEvent h₁ hA₁

/-- Every state-dependent random utility representation can be transported to the universe of
`X₁ × X₂`. -/
theorem SDRURep.hasSDRU {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₁ → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : SDRURep P U₁ U₂ ρ) : HasSDRU ρ := by
  obtain ⟨hP, h₁, h₂, h⟩ := h
  have hm : Measurable fun ω => (U₁ ω, U₂ ω) := h₁.prodMk (measurable_pi_iff.2 h₂)
  refine ⟨(X₁ → ℝ) × (X₁ → X₂ → ℝ), inferInstance, P.map fun ω => (U₁ ω, U₂ ω), Prod.fst, Prod.snd,
    inferInstance, measurable_fst, fun x₁ => (measurable_pi_apply x₁).comp measurable_snd,
    fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
  have hs : Measurable fun s : (X₁ → ℝ) × (X₁ → X₂ → ℝ) => s.2 x₁ :=
    (measurable_pi_apply x₁).comp measurable_snd
  rw [map_measureReal_apply hm ((measurableSet_argmaxEvent measurable_fst A₁ x₁).inter
    (measurableSet_argmaxEvent hs A₂ x₂))]
  exact h A₁ A₂ x₁ hx₁ x₂ hx₂

/-- **A finite population with state-dependent utilities** defines joint choice probabilities. -/
theorem exists_finite_sdru {ι : Type*} [Fintype ι] {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (u₁ : ι → X₁ → ℕ) (u₂ : ι → X₁ → X₂ → ℕ)
    (hu₁ : ∀ i, Function.Injective (u₁ i)) (hu₂ : ∀ i x₁, Function.Injective (u₂ i x₁)) :
    ∃ ρ : JointSCF X₁ X₂, HasSDRU ρ ∧ ∀ A₁ A₂, ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ρ.P A₁ A₂ x₁ x₂ =
      ∑ i with (∀ y ∈ A₁, u₁ i y ≤ u₁ i x₁) ∧ ∀ y ∈ A₂, u₂ i x₁ y ≤ u₂ i x₁ x₂, w i := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_finiteLaw h0 h1
  obtain ⟨ρ, h⟩ := exists_sdruRep (finiteLaw w) (U₁ := fun i x => (u₁ i x : ℝ))
    (U₂ := fun i x₁ x => (u₂ i x₁ x : ℝ)) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he =>
      hxy (hu₁ i (Nat.cast_injective he)))
    (fun x₁ => isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i he =>
      hxy (hu₂ i x₁ (Nat.cast_injective he)))
  refine ⟨ρ, h.hasSDRU, fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩
  rw [h.2.2.2 A₁ A₂ x₁ hx₁ x₂ hx₂, ← finiteLaw_real_setOf h0]
  congr 1
  ext i
  simp only [argmaxEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le]

/-- The choice of period 1 has probability `P(N(x₁, A₁))`, for each menu of period 2. -/
theorem SDRURep.sum_second {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₁ → X₂ → ℝ}
    {ρ : JointSCF X₁ X₂} (h : SDRURep P U₁ U₂ ρ) {A₁ : Finset X₁} {x₁ : X₁} (hx₁ : x₁ ∈ A₁)
    (A₂ : Menu X₂) : ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 x₁ x₂ = P.real (argmaxEvent U₁ A₁ x₁) := by
  obtain ⟨hP, -, -, h⟩ := h
  have hle : ∀ y ∈ A₁, P.real (argmaxEvent U₁ A₁ y) ≤ ∑ x₂ ∈ A₂.1, ρ.P A₁ A₂.1 y x₂ := by
    intro y hy
    rw [Finset.sum_congr rfl fun x₂ hx₂ => h A₁ A₂.1 y hy x₂ hx₂]
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)
    obtain ⟨z, hz, hmax⟩ := A₂.1.exists_max_image (U₂ ω y) A₂.2
    exact Set.mem_biUnion hz ⟨hω, hmax⟩
  have hone : 1 ≤ ∑ y ∈ A₁, P.real (argmaxEvent U₁ A₁ y) := by
    rw [← probReal_univ (μ := P)]
    refine (measureReal_mono (fun ω _ => ?_) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)
    obtain ⟨z, hz, hmax⟩ := A₁.exists_max_image (U₁ ω) ⟨x₁, hx₁⟩
    exact Set.mem_biUnion hz hmax
  have hsum := ρ.sum_eq_one A₁ A₂.1 ⟨x₁, hx₁⟩ A₂.2
  exact ((Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) (hsum.trans_le hone)) x₁ hx₁).symm

/-- State-dependent dynamic random utility satisfies the first half of Marginality; so it defines
`ρ₁` and `ρ₂`. The second half can fail. -/
theorem HasSDRU.firstMarginality {ρ : JointSCF X₁ X₂} (h : HasSDRU ρ) : FirstMarginality ρ := by
  obtain ⟨Ω, m, P, U₁, U₂, h⟩ := h
  exact fun A₁ x₁ hx₁ A₂ B₂ => (h.sum_second hx₁ A₂).trans (h.sum_second hx₁ B₂).symm

/-- **State-dependent utility in terms of conditional probabilities** (Strzalecki, p. 105):
`ρ₂(x₂, A₂ | x₁, A₁) = P(U₂(x₂; x₁) = max_{y₂ ∈ A₂} U₂(y₂; x₁) | N(x₁, A₁))`. -/
theorem claim_7_4_conditional {P : Measure Ω} {U₁ : Ω → X₁ → ℝ} {U₂ : Ω → X₁ → X₂ → ℝ}
    {d : DynamicSCF X₁ X₂} (h : SDRURep P U₁ U₂ d.joint) {A₁ : Finset X₁} {x₁ : X₁}
    (hx₁ : x₁ ∈ A₁) (hpos : 0 < d.first.P A₁ x₁) {A₂ : Finset X₂} {x₂ : X₂}
    (hx₂ : x₂ ∈ A₂) : (d.second A₁ x₁).P A₂ x₂ =
      (ProbabilityTheory.cond P (argmaxEvent U₁ A₁ x₁)).real
        (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) := by
  have h1 := h.2.2.2 A₁ A₂ x₁ hx₁ x₂ hx₂
  have hd : d.first.P A₁ x₁ = P.real (argmaxEvent U₁ A₁ x₁) :=
    (d.sum_joint A₁ ⟨A₂, x₂, hx₂⟩ x₁).symm.trans (h.sum_second hx₁ ⟨A₂, x₂, hx₂⟩)
  rw [d.second_eq_div hpos.ne', h1, hd, measureReal_def (ProbabilityTheory.cond P _),
    ProbabilityTheory.cond_apply (measurableSet_argmaxEvent h.2.1 A₁ x₁), ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-! ### Example 7.1 -/

/-- **Example 7.1, selection** (Strzalecki, pp. 99-100), as an exact model. A share `p` of the
population votes for `r = 0` with probability `a` in each period and the others with probability
`b`, independently over time given the type; `d = 1` is the other candidate. The choices have a
dynamic random utility representation, and
`ρ₂(r | r) = (p a² + (1 - p) b²) / (p a + (1 - p) b)` is larger than
`ρ₂(r | d) = (p a (1 - a) + (1 - p) b (1 - b)) / (1 - p a - (1 - p) b)`: this is (7.1), although
nobody's utility depends on past choices. -/
theorem example_7_1_persistent {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hab : a ≠ b) :
    ∃ d : DynamicSCF (Fin 2) (Fin 2), HasDRU d.joint ∧
      d.first.P {0, 1} 0 = p * a + (1 - p) * b ∧
      (d.second {0, 1} 0).P {0, 1} 0 = (p * a ^ 2 + (1 - p) * b ^ 2) / (p * a + (1 - p) * b) ∧
      (d.second {0, 1} 1).P {0, 1} 0 =
        (p * (a * (1 - a)) + (1 - p) * (b * (1 - b))) / (1 - (p * a + (1 - p) * b)) ∧
      (d.second {0, 1} 1).P {0, 1} 0 < (d.second {0, 1} 0).P {0, 1} 0 := by
  let c : Fin 2 → Fin 2 → ℝ := ![![a, 1 - a], ![b, 1 - b]]
  let w : Fin 2 × Fin 2 × Fin 2 → ℝ := fun t => ![p, 1 - p] t.1 * (c t.1 t.2.1 * c t.1 t.2.2)
  have hc : ∀ i j, 0 ≤ c i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c] <;> linarith
  have hw0 : ∀ t, 0 ≤ w t := fun t => by
    refine mul_nonneg ?_ (mul_nonneg (hc _ _) (hc _ _))
    obtain ⟨i, j⟩ := t
    fin_cases i <;> simp <;> linarith
  have hw1 : ∑ t, w t = 1 := by
    simp only [w, c, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let g : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  obtain ⟨ρ, hρ, h⟩ := exists_finite_dru hw0 hw1 (fun t => g t.2.1) (fun t => g t.2.2)
    (by decide) (by decide)
  obtain ⟨d, rfl⟩ := hρ.exists_dynamic
  have hJ : ∀ i j, d.joint.P {0, 1} {0, 1} i j =
      p * (c 0 i * c 0 j) + (1 - p) * (c 1 i * c 1 j) := by
    intro i j
    rw [h _ _ _ (by revert i; decide) _ (by revert j; decide)]
    refine (Finset.sum_congr (s₂ := {(0, i, j), (1, i, j)}) (by revert i j; decide)
      fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by simp)]
    rfl
  have h0 : d.first.P {0, 1} 0 = p * a + (1 - p) * b := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), hJ, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : d.first.P {0, 1} 1 = 1 - (p * a + (1 - p) * b) := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), hJ, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hq : 0 < 1 - p := by linarith
  have hm0 : 0 < p * a + (1 - p) * b := by positivity
  have hm1 : 0 < 1 - (p * a + (1 - p) * b) := by
    have : 1 - (p * a + (1 - p) * b) = p * (1 - a) + (1 - p) * (1 - b) := by ring
    rw [this]
    have h2 : 0 < 1 - a := by linarith
    have h3 : 0 < 1 - b := by linarith
    positivity
  have e0 : (d.second {0, 1} 0).P {0, 1} 0 =
      (p * a ^ 2 + (1 - p) * b ^ 2) / (p * a + (1 - p) * b) := by
    rw [d.second_eq_div (by rw [h0]; exact hm0.ne'), h0, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e1 : (d.second {0, 1} 1).P {0, 1} 0 =
      (p * (a * (1 - a)) + (1 - p) * (b * (1 - b))) / (1 - (p * a + (1 - p) * b)) := by
    rw [d.second_eq_div (by rw [h1]; exact hm1.ne'), h1, hJ]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨d, hρ, h0, e0, e1, ?_⟩
  rw [e0, e1, div_lt_div_iff₀ hm1 hm0]
  have h4 : 0 < p * (1 - p) * (a - b) ^ 2 :=
    mul_pos (mul_pos hp0 hq) (pow_pos (abs_pos.2 (sub_ne_zero.2 hab)) 2 |>.trans_eq (sq_abs _))
  nlinarith

/-- **Example 7.1, habit formation** (Strzalecki, p. 99), as an exact model. The good `r = 0` is
habit-forming: after `r` the agent chooses `r` with probability `h`, and after `d = 1` with
probability `l < h`. The first choice has probability `m` and is independent of the utilities of
period 2, so it reveals nothing about them; the representation is state-dependent, and (7.1) holds
because of state dependence alone. -/
theorem example_7_1_habit {m l h : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hl : 0 ≤ l) (hlh : l < h)
    (hh : h ≤ 1) : ∃ d : DynamicSCF (Fin 2) (Fin 2), HasSDRU d.joint ∧
      d.first.P {0, 1} 0 = m ∧ (d.second {0, 1} 0).P {0, 1} 0 = h ∧
        (d.second {0, 1} 1).P {0, 1} 0 = l ∧ ¬ HasDRU d.joint := by
  let w : Fin 2 × Fin 2 × Fin 2 → ℝ := fun t =>
    ![m, 1 - m] t.1 * (![h, 1 - h] t.2.1 * ![l, 1 - l] t.2.2)
  have hw0 : ∀ t, 0 ≤ w t := by
    rintro ⟨i, j, k⟩
    refine mul_nonneg ?_ (mul_nonneg ?_ ?_)
    · fin_cases i <;> simp <;> linarith
    · fin_cases j <;> simp <;> linarith
    · fin_cases k <;> simp <;> linarith
  have hw1 : ∑ t, w t = 1 := by
    simp only [w, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let g : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  obtain ⟨ρ, hρ, hr⟩ := exists_finite_sdru hw0 hw1 (fun t => g t.1)
    (fun t x₁ => g (![t.2.1, t.2.2] x₁)) (by decide) (by decide)
  have hρ' := hρ
  obtain ⟨d, rfl⟩ := (claim_7_1_dynamic_scf ρ).2 hρ.firstMarginality
  have j00 : d.joint.P {0, 1} {0, 1} 0 0 = m * h := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 0, 0), (0, 0, 1)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have j01 : d.joint.P {0, 1} {0, 1} 0 1 = m * (1 - h) := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 1, 0), (0, 1, 1)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have j10 : d.joint.P {0, 1} {0, 1} 1 0 = (1 - m) * l := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 0, 0), (1, 1, 0)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have j11 : d.joint.P {0, 1} {0, 1} 1 1 = (1 - m) * (1 - l) := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(1, 0, 1), (1, 1, 1)}) (by decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have s00 : d.joint.P {0} {0, 1} 0 0 = h := by
    rw [hr _ _ _ (by decide) _ (by decide)]
    refine (Finset.sum_congr (s₂ := {(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1)}) (by decide)
      fun _ _ => rfl).trans ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have f0 : d.first.P {0, 1} 0 = m := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), j00, j01]
    ring
  have f1 : d.first.P {0, 1} 1 = 1 - m := by
    rw [d.first_eq_pair _ _ (a := 0) (b := 1) (by decide), j10, j11]
    ring
  have hm1' : (1 - m) ≠ 0 := by linarith
  refine ⟨d, hρ', f0, ?_, ?_, fun hd => ?_⟩
  · rw [d.second_eq_div (by rw [f0]; exact hm0.ne'), f0, j00, mul_div_cancel_left₀ _ hm0.ne']
  · rw [d.second_eq_div (by rw [f1]; exact hm1'), f1, j10, mul_div_cancel_left₀ _ hm1']
  · have h2 := (claim_7_2_marginality hd).2 {0, 1} 0 (by decide)
      ⟨{0, 1}, Finset.insert_nonempty _ _⟩ ⟨{0}, Finset.singleton_nonempty _⟩
    simp only [Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), Finset.sum_singleton] at h2
    rw [j00, j10, s00] at h2
    nlinarith

/-! ### The random effects model -/

/-- For `f` with values in `[0, 1]`: `(∫ f)² ≤ ∫ f²`. -/
theorem sq_integral_le {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsProbabilityMeasure μ]
    {f : V → ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) :
    (∫ v, f v ∂μ) ^ 2 ≤ ∫ v, f v ^ 2 ∂μ := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
      exact h1 v)
  have hi2 : Integrable (fun v => f v ^ 2) μ :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (h0 v) (h1 v))
  let c := ∫ v, f v ∂μ
  have h2 : 0 ≤ ∫ v, (f v - c) ^ 2 ∂μ := integral_nonneg fun v => sq_nonneg _
  have h3 : ∫ v, (f v - c) ^ 2 ∂μ = ∫ v, f v ^ 2 ∂μ - c ^ 2 := by
    have h4 : (fun v => (f v - c) ^ 2) = fun v => f v ^ 2 - (2 * c * f v - c ^ 2) := by
      funext v
      ring
    have h5 : Integrable (fun v => 2 * c * f v - c ^ 2) μ :=
      (hi.const_mul _).sub (integrable_const _)
    rw [h4, integral_sub hi2 h5,
      integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change _ - (2 * c * c - c ^ 2) = _
    ring
  change c ^ 2 ≤ _
  linarith

/-- **The random effects model** (Strzalecki, p. 101): `U_t(x) = v(x) + ε_t(x)`, where the type `v`
has the distribution `μ` and is the same in both periods, and `ε₁`, `ε₂` are independent draws from
`ν`, independent of `v`. If the utilities have no ties, this defines joint choice probabilities with
a dynamic random utility representation. -/
theorem claim_7_1_random_effects_dru {X : Type u} (μ ν : Measure (X → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hp : IsProper (μ.prod ν) fun s x => s.1 x + s.2 x) :
    ∃ ρ : JointSCF X X, DRURep (μ.prod (ν.prod ν)) (fun s x => s.1 x + s.2.1 x)
      (fun s x => s.1 x + s.2.2 x) ρ := by
  have q₁ : MeasurePreserving (fun s : (X → ℝ) × (X → ℝ) × (X → ℝ) => (s.1, s.2.1))
      (μ.prod (ν.prod ν)) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := ν) (ν := ν))
  have q₂ : MeasurePreserving (fun s : (X → ℝ) × (X → ℝ) × (X → ℝ) => (s.1, s.2.2))
      (μ.prod (ν.prod ν)) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_snd (μ := ν) (ν := ν))
  have hm : Measurable fun s : (X → ℝ) × (X → ℝ) => fun x => s.1 x + s.2 x :=
    measurable_pi_iff.2 fun x => ((measurable_pi_apply x).comp measurable_fst).add
      ((measurable_pi_apply x).comp measurable_snd)
  exact exists_druRep _ (hm.comp q₁.measurable) (hm.comp q₂.measurable)
    (fun A hA => q₁.quasiMeasurePreserving.ae (hp A hA))
    fun A hA => q₂.quasiMeasurePreserving.ae (hp A hA)

/-- **Persistent types make choices persistent** (Strzalecki, pp. 100-101): in the random effects
model the probability of choosing `x` from `A` in both periods is at least `ρ₁(x, A)²`; so
`ρ₂(x, A | x, A) ≥ ρ₁(x, A)`. -/
theorem claim_7_1_random_effects {X : Type u} [Countable X] {μ ν : Measure (X → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : JointSCF X X}
    (h : DRURep (μ.prod (ν.prod ν)) (fun s x => s.1 x + s.2.1 x) (fun s x => s.1 x + s.2.2 x) ρ)
    {A : Finset X} {x : X} (hx : x ∈ A) :
    (ρ.fst ⟨A, x, hx⟩).P A x ^ 2 ≤ ρ.P A A x x := by
  let S : Set ((X → ℝ) × (X → ℝ)) := {s | ∀ y ∈ A, s.1 y + s.2 y ≤ s.1 x + s.2 x}
  have hm : Measurable fun s : (X → ℝ) × (X → ℝ) => fun x => s.1 x + s.2 x :=
    measurable_pi_iff.2 fun x => ((measurable_pi_apply x).comp measurable_fst).add
      ((measurable_pi_apply x).comp measurable_snd)
  have hS : MeasurableSet S := measurableSet_argmaxEvent hm A x
  let f : (X → ℝ) → ℝ := fun v => (ν (Prod.mk v ⁻¹' S)).toReal
  have hf : Measurable f := (measurable_measure_prodMk_left hS).ennreal_toReal
  have hf0 : ∀ v, 0 ≤ f v := fun v => ENNReal.toReal_nonneg
  have hf1 : ∀ v, f v ≤ 1 := fun v => measureReal_le_one
  have hE₁ : MeasurableSet {s : (X → ℝ) × (X → ℝ) × (X → ℝ) | (s.1, s.2.1) ∈ S} :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hS
  have hE₂ : MeasurableSet {s : (X → ℝ) × (X → ℝ) × (X → ℝ) | (s.1, s.2.2) ∈ S} :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hS
  have e1 : (ρ.fst ⟨A, x, hx⟩).P A x = ∫ v, f v ∂μ := by
    rw [(h.fst _).prob_eq A x hx]
    change (μ.prod (ν.prod ν)).real {s | (s.1, s.2.1) ∈ S} = _
    rw [measureReal_def, Measure.prod_apply hE₁, integral_toReal
      (measurable_measure_prodMk_left hS).aemeasurable
      (Filter.Eventually.of_forall fun v => measure_lt_top _ _)]
    congr 1
    refine lintegral_congr fun v => ?_
    have h1 : Prod.mk v ⁻¹' {s : (X → ℝ) × (X → ℝ) × (X → ℝ) | (s.1, s.2.1) ∈ S} =
        (Prod.mk v ⁻¹' S) ×ˢ Set.univ := by
      ext s
      simp
    rw [h1, Measure.prod_prod, measure_univ, mul_one]
  have e2 : ρ.P A A x x = ∫ v, f v ^ 2 ∂μ := by
    rw [h.prob_eq A A x hx x hx]
    change (μ.prod (ν.prod ν)).real ({s | (s.1, s.2.1) ∈ S} ∩ {s | (s.1, s.2.2) ∈ S}) = _
    have h2 : ∀ v, f v ^ 2 = (ν (Prod.mk v ⁻¹' S) * ν (Prod.mk v ⁻¹' S)).toReal := fun v => by
      rw [ENNReal.toReal_mul, sq]
    have h3 : Measurable fun v => ν (Prod.mk v ⁻¹' S) * ν (Prod.mk v ⁻¹' S) :=
      (measurable_measure_prodMk_left hS).mul (measurable_measure_prodMk_left hS)
    simp only [h2]
    rw [measureReal_def, Measure.prod_apply (hE₁.inter hE₂), integral_toReal h3.aemeasurable
      (Filter.Eventually.of_forall fun v =>
        ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))]
    congr 1
    refine lintegral_congr fun v => ?_
    rw [← Measure.prod_prod]
    congr 1
  rw [e1, e2]
  exact sq_integral_le hf hf0 hf1

/-- **Independent choices do not make the utilities independent** (Strzalecki, p. 102): "`U_t` is
independent over time" implies that the joint choice probabilities are the product of the marginals
(`claim_7_1_independent`), but the book's "equivalently" holds only for some representation
(`claim_7_1_independent_iff`). Here `U₁ = U₂` is `(1, 0)` or `(2, 0)` with equal probability: the
choices are constant, and so independent, but the utilities are not independent. -/
theorem claim_7_1_independence_converse_false : ∃ (P : Measure (Fin 2)) (U : Fin 2 → Fin 2 → ℝ)
    (d : DynamicSCF (Fin 2) (Fin 2)), DRURep P U U d.joint ∧
      (∃ ρ : SCF (Fin 2), d.joint = (productSCF ρ ρ).joint) ∧
        ¬ ProbabilityTheory.IndepFun U U P := by
  let P : Measure (Fin 2) := finiteLaw fun _ => 1 / 2
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteLaw (fun _ => by norm_num) (by norm_num)
  let U : Fin 2 → Fin 2 → ℝ := fun i x => if x = 0 then (i.1 : ℝ) + 1 else 0
  have hpos : ∀ i : Fin 2, (0 : ℝ) < (i.1 : ℝ) + 1 := fun i => by positivity
  have hU : Measurable U := measurable_of_countable U
  have hp : IsProper P U := isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun i => by
    have := hpos i
    fin_cases x <;> fin_cases y <;> simp [U] at hxy ⊢ <;> linarith
  obtain ⟨ρ, hr⟩ := exists_druRep P hU hU hp hp
  obtain ⟨d, rfl⟩ := hr.hasDRU.exists_dynamic
  refine ⟨P, U, d, hr, ⟨d.first, JointSCF.ext_of_mem fun A₁ A₂ x₁ hx₁ x₂ hx₂ => ?_⟩, fun hi => ?_⟩
  · have hc : ∀ (A : Finset (Fin 2)) (x : Fin 2), argmaxEvent U A x = Set.univ ∨
        argmaxEvent U A x = ∅ := by
      intro A x
      have h1 : ∀ i, i ∈ argmaxEvent U A x ↔ (0 ∈ A → x = 0) := by
        intro i
        have := hpos i
        constructor
        · intro h h0
          by_contra hx
          have h2 := h 0 h0
          simp only [U, ite_true, hx, ite_false] at h2
          linarith
        · intro h y hy
          by_cases hy0 : y = 0
          · rw [hy0, h (hy0 ▸ hy)]
          · simp only [U, hy0, ite_false]
            split_ifs
            · exact this.le
            · exact le_rfl
      by_cases h : 0 ∈ A → x = 0
      · exact Or.inl (Set.eq_univ_of_forall fun i => (h1 i).2 h)
      · exact Or.inr (Set.eq_empty_of_forall_notMem fun i hi => h ((h1 i).1 hi))
    change d.joint.P A₁ A₂ x₁ x₂ = d.first.P A₁ x₁ * d.first.P A₂ x₂
    rw [hr.prob_eq A₁ A₂ x₁ hx₁ x₂ hx₂, hr.first.prob_eq A₁ x₁ hx₁, hr.first.prob_eq A₂ x₂ hx₂]
    rcases hc A₁ x₁ with h | h <;> rcases hc A₂ x₂ with h' | h' <;> simp [h, h']
  · have hS : MeasurableSet {u : Fin 2 → ℝ | u 0 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 0) measurable_const
    have h1 := congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul _ _ hS hS)
    have h2 : U ⁻¹' {u | u 0 ≤ 1} = {i | i = 0} := by
      ext i
      fin_cases i <;> simp [U]
    have h3 : (P {i | i = 0}).toReal = 1 / 2 := by
      have h4 : P.real {i | i = 0} = 1 / 2 := by
        rw [finiteLaw_real_setOf (fun _ => by norm_num), Finset.filter_eq',
          ite_eq_left (Finset.mem_univ 0), Finset.sum_singleton]
      exact h4
    rw [h2, Set.inter_self, ENNReal.toReal_mul, h3] at h1
    norm_num at h1

/-- **Serial correlation** (Strzalecki, p. 101): written as `U_t = v + ε'_t` with a deterministic
`v`, the shocks `ε'_t = ṽ - v + ε_t` of the random effects model are correlated over time: their
covariance is the variance of the persistent utility `ṽ`. -/
theorem claim_7_1_serial_correlation {P : Measure Ω} [IsProbabilityMeasure P] {V ε₁ ε₂ : Ω → ℝ}
    (hV : MemLp V 2 P) (h₁ : MemLp ε₁ 2 P) (h₂ : MemLp ε₂ 2 P)
    (i₁ : ProbabilityTheory.IndepFun V ε₁ P) (i₂ : ProbabilityTheory.IndepFun V ε₂ P)
    (i₁₂ : ProbabilityTheory.IndepFun ε₁ ε₂ P) (v : ℝ) :
    ProbabilityTheory.covariance (fun ω => V ω - v + ε₁ ω) (fun ω => V ω - v + ε₂ ω) P =
      ProbabilityTheory.variance V P := by
  have hc : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P →
      ProbabilityTheory.covariance (fun ω => f ω - v + g ω) (fun ω => V ω - v + ε₂ ω) P =
        ProbabilityTheory.covariance (f + g) (V + ε₂) P := by
    intro f g hf hg
    have e1 : (fun ω => f ω - v + g ω) = fun ω => (f + g) ω + (-v) := by
      funext ω; simp only [Pi.add_apply]; ring
    have e2 : (fun ω => V ω - v + ε₂ ω) = fun ω => (V + ε₂) ω + (-v) := by
      funext ω; simp only [Pi.add_apply]; ring
    rw [e1, e2, ProbabilityTheory.covariance_add_const_left ((hf.add hg).integrable one_le_two),
      ProbabilityTheory.covariance_add_const_right ((hV.add h₂).integrable one_le_two)]
  rw [hc hV h₁, ProbabilityTheory.covariance_add_left hV h₁ (hV.add h₂),
    ProbabilityTheory.covariance_add_right hV hV h₂,
    ProbabilityTheory.covariance_add_right h₁ hV h₂,
    ProbabilityTheory.covariance_self hV.aestronglyMeasurable.aemeasurable,
    i₂.covariance_eq_zero hV h₂, i₁.symm.covariance_eq_zero h₁ hV, i₁₂.covariance_eq_zero h₁ h₂]
  ring

/-! ### Example 7.17: random assignment -/

/-- **Random assignment removes selection** (Strzalecki, pp. 100, 107; Example 7.17). If the first
alternative `Z` is assigned by a lottery that is independent of the utilities, then the choices of
those who are assigned `x₁` are the choices of the whole population with the utility `U₂(·; x₁)`. -/
theorem example_7_17_assignment [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X₁} {U₂ : Ω → X₁ → X₂ → ℝ} (hZ : Measurable Z)
    (hi : ProbabilityTheory.IndepFun Z U₂ P) {x₁ : X₁} (hpos : P {ω | Z ω = x₁} ≠ 0)
    (A₂ : Finset X₂) (x₂ : X₂) :
    (ProbabilityTheory.cond P {ω | Z ω = x₁}).real (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) =
      P.real (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) := by
  have hm : Measurable fun u : X₁ → X₂ → ℝ => u x₁ := measurable_pi_apply x₁
  have h1 := hi.measure_inter_preimage_eq_mul {x₁} ((fun u => u x₁) ⁻¹' utilityEvent A₂ x₂)
    (measurableSet_singleton x₁) (hm (measurableSet_utilityEvent A₂ x₂))
  have h2 : P ({ω | Z ω = x₁} ∩ argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) =
      P {ω | Z ω = x₁} * P (argmaxEvent (fun ω => U₂ ω x₁) A₂ x₂) := h1
  have h3 : MeasurableSet {ω | Z ω = x₁} := hZ (measurableSet_singleton x₁)
  rw [measureReal_def, ProbabilityTheory.cond_apply h3, h2,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
  rfl

/-- **After random assignment, history dependence proves state dependence** (Strzalecki, p. 107,
Example 7.17): if the choices differ between those assigned `x` and those assigned `y`, then the
utility of period 2 depends on the first alternative. So without state dependence the history
dependence disappears (p. 100). -/
theorem example_7_17 [MeasurableSpace X₁] [MeasurableSingletonClass X₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → X₁} {U₂ : Ω → X₁ → X₂ → ℝ} (hZ : Measurable Z)
    (hi : ProbabilityTheory.IndepFun Z U₂ P) {x y : X₁} (hx : P {ω | Z ω = x} ≠ 0)
    (hy : P {ω | Z ω = y} ≠ 0) {A₂ : Finset X₂} {x₂ : X₂}
    (h : (ProbabilityTheory.cond P {ω | Z ω = x}).real (argmaxEvent (fun ω => U₂ ω x) A₂ x₂) ≠
      (ProbabilityTheory.cond P {ω | Z ω = y}).real (argmaxEvent (fun ω => U₂ ω y) A₂ x₂)) :
    ¬ ∀ᵐ ω ∂P, U₂ ω x = U₂ ω y := by
  intro he
  refine h ?_
  rw [example_7_17_assignment hZ hi hx, example_7_17_assignment hZ hi hy]
  refine measureReal_congr ?_
  filter_upwards [he] with ω hω
  exact propext (by simp only [argmaxEvent, Set.mem_ofPred_eq, hω])

/-- **An instance of Example 7.17**: one of two drugs is assigned with equal probability, and
everybody continues with the drug assigned. The hypotheses hold, and the choice of drug `0` has
probability one after `0` and zero after `1`. -/
theorem example_7_17_instance : ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P)
    (Z : Fin 2 → Fin 2) (U₂ : Fin 2 → Fin 2 → Fin 2 → ℝ), Measurable Z ∧
      ProbabilityTheory.IndepFun Z U₂ P ∧ (∀ x, P {ω | Z ω = x} ≠ 0) ∧
      (ProbabilityTheory.cond P {ω | Z ω = 0}).real (argmaxEvent (fun ω => U₂ ω 0) {0, 1} 0) = 1 ∧
      (ProbabilityTheory.cond P {ω | Z ω = 1}).real
        (argmaxEvent (fun ω => U₂ ω 1) {0, 1} 0) = 0 := by
  let P : Measure (Fin 2) := finiteLaw fun _ => 1 / 2
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_finiteLaw (fun _ => by norm_num) (by norm_num)
  let U : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ x₁ y => if y = x₁ then 1 else 0
  have hi : ProbabilityTheory.IndepFun (fun ω : Fin 2 => ω) U P :=
    ProbabilityTheory.indepFun_const_right (fun ω : Fin 2 => ω) fun x₁ y => if y = x₁ then 1 else 0
  have hpos : ∀ x : Fin 2, P {ω | ω = x} ≠ 0 := by
    intro x h
    have h1 : P.real {ω | ω = x} = 1 / 2 := by
      rw [finiteLaw_real_setOf (fun _ => by norm_num)]
      fin_cases x <;> simp [Finset.filter_eq']
    rw [measureReal_def, h] at h1
    norm_num at h1
  have hid : Measurable fun ω : Fin 2 => ω := measurable_id
  refine ⟨P, hP, fun ω => ω, U, hid, hi, hpos, ?_, ?_⟩
  · rw [example_7_17_assignment hid hi (hpos 0)]
    have : argmaxEvent (fun ω => U ω 0) {0, 1} 0 = Set.univ := by
      ext ω
      simp [argmaxEvent, U]
    rw [this, probReal_univ]
  · rw [example_7_17_assignment hid hi (hpos 1)]
    have : argmaxEvent (fun ω => U ω 1) {0, 1} 0 = ∅ := by
      ext ω
      simp [argmaxEvent, U]
    rw [this, measureReal_empty]

/-- **Choices from one tree do not separate selection from habit** (Strzalecki, p. 107, Example
7.17, the left panel of Figure 7.3): every distribution `q` of the choices from `{x, y}` in both
periods is generated by a dynamic random utility, and also by a state-dependent utility `U₂` that is
independent of the utility `U₁` of the first choice, so that there is no selection. -/
theorem example_7_17_not_identified {q : Fin 2 → Fin 2 → ℝ} (h0 : ∀ i j, 0 ≤ q i j)
    (h1 : ∑ i, ∑ j, q i j = 1) :
    (∃ ρ : JointSCF (Fin 2) (Fin 2), HasDRU ρ ∧ ∀ i j, ρ.P {0, 1} {0, 1} i j = q i j) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U₁ : Ω → Fin 2 → ℝ)
        (U₂ : Ω → Fin 2 → Fin 2 → ℝ) (ρ : JointSCF (Fin 2) (Fin 2)), SDRURep P U₁ U₂ ρ ∧
          ProbabilityTheory.IndepFun U₁ U₂ P ∧ ∀ i j, ρ.P {0, 1} {0, 1} i j = q i j := by
  let g : Fin 2 → Fin 2 → ℕ := ![![1, 0], ![0, 1]]
  have hmem : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hg : ∀ i j : Fin 2, (∀ y ∈ ({0, 1} : Finset (Fin 2)), g i y ≤ g i j) ↔ i = j := by decide
  have hgi : ∀ i, Function.Injective (g i) := by decide
  constructor
  · obtain ⟨ρ, hρ, h⟩ := exists_finite_dru (w := fun t : Fin 2 × Fin 2 => q t.1 t.2)
      (fun t => h0 _ _) (by rw [Fintype.sum_prod_type]; exact h1) (fun t => g t.1) (fun t => g t.2)
      (fun t => hgi _) (fun t => hgi _)
    refine ⟨ρ, hρ, fun i j => ?_⟩
    rw [h _ _ i (hmem i) j (hmem j)]
    refine (Finset.sum_congr (s₂ := {(i, j)}) (by revert i j; decide) fun _ _ => rfl).trans ?_
    rw [Finset.sum_singleton]
  · let m : Fin 2 → ℝ := fun i => ∑ j, q i j
    have hm0 : ∀ i, 0 ≤ m i := fun i => Finset.sum_nonneg fun j _ => h0 i j
    let c : Fin 2 → Fin 2 → ℝ := fun i j => if m i = 0 then 1 / 2 else q i j / m i
    have hc0 : ∀ i j, 0 ≤ c i j := fun i j => by
      simp only [c]
      split_ifs
      · norm_num
      · exact div_nonneg (h0 i j) (hm0 i)
    have hc1 : ∀ i, ∑ j, c i j = 1 := fun i => by
      by_cases hi : m i = 0
      · simp [c, hi]
      · simp only [c, hi, ite_false]
        rw [← Finset.sum_div]
        exact div_self hi
    have hmc : ∀ i j, m i * c i j = q i j := fun i j => by
      by_cases hi : m i = 0
      · rw [hi, zero_mul]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => h0 i y).1 hi j (Finset.mem_univ j)).symm
      · simp only [c, hi, ite_false]
        exact mul_div_cancel₀ _ hi
    have := isProbabilityMeasure_finiteLaw hm0 h1
    let w : Fin 2 × Fin 2 → ℝ := fun t => c 0 t.1 * c 1 t.2
    have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hc0 _ _) (hc0 _ _)
    have hw1 : ∑ t, w t = 1 := by
      simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, hc1, mul_one]
    have := isProbabilityMeasure_finiteLaw hw0 hw1
    let Q := (finiteLaw m).prod (finiteLaw w)
    let U₁ : Fin 2 × Fin 2 × Fin 2 → Fin 2 → ℝ := fun s x => g s.1 x
    let U₂ : Fin 2 × Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ := fun s x₁ x => g (![s.2.1, s.2.2] x₁) x
    have hprop : ∀ (f : Fin 2 × Fin 2 × Fin 2 → Fin 2), IsProper Q fun s x => (g (f s) x : ℝ) :=
      fun f => isProper_iff.2 fun x y hxy => Filter.Eventually.of_forall fun s he =>
        hxy (hgi _ (Nat.cast_injective he))
    obtain ⟨ρ, hρ⟩ := exists_sdruRep Q (U₁ := U₁) (U₂ := U₂) (measurable_of_countable _)
      (fun _ => measurable_of_countable _) (hprop _) (fun x₁ => hprop _)
    have h3 := hc1 0
    have h4 := hc1 1
    rw [Fin.sum_univ_two] at h3 h4
    have hpair : ∀ a b : Fin 2 × Fin 2, a ≠ b →
        ∑ t ∈ {a, b}, w t = c 0 a.1 * c 1 a.2 + c 0 b.1 * c 1 b.2 := fun a b hab =>
      Finset.sum_pair hab
    have hmarg : ∀ i j : Fin 2, ∑ t : Fin 2 × Fin 2 with ![t.1, t.2] i = j, w t = c i j := by
      rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · refine ((Finset.sum_congr (s₂ := {(0, 0), (0, 1)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 0 0 * h4
      · refine ((Finset.sum_congr (s₂ := {(1, 0), (1, 1)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 0 1 * h4
      · refine ((Finset.sum_congr (s₂ := {(0, 0), (1, 0)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 1 0 * h3
      · refine ((Finset.sum_congr (s₂ := {(0, 1), (1, 1)}) (by decide) fun _ _ => rfl).trans
          (hpair _ _ (by decide))).trans ?_
        linear_combination c 1 1 * h3
    refine ⟨_, _, Q, U₁, U₂, ρ, hρ, ?_, fun i j => ?_⟩
    · exact ProbabilityTheory.indepFun_prod (X := fun (s : Fin 2) (x : Fin 2) => (g s x : ℝ))
        (Y := fun (s : Fin 2 × Fin 2) (x₁ x : Fin 2) => (g (![s.1, s.2] x₁) x : ℝ))
        (measurable_of_countable _) (measurable_of_countable _)
    · rw [hρ.2.2.2 _ _ i (hmem i) j (hmem j)]
      have h2 : argmaxEvent U₁ {0, 1} i ∩ argmaxEvent (fun ω => U₂ ω i) {0, 1} j =
          {s | s = i} ×ˢ {s | ![s.1, s.2] i = j} := by
        ext s
        simp only [argmaxEvent, U₁, U₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_le, hg,
          Set.mem_prod]
      rw [h2, measureReal_prod_prod, finiteLaw_real_setOf hm0, finiteLaw_real_setOf hw0,
        Finset.filter_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_singleton,
        ← hmc i j]
      exact congrArg _ (hmarg i j)

end Strzalecki.DynamicChoice
