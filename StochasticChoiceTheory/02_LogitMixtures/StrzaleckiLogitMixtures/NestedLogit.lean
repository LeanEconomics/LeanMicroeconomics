/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import StrzaleckiLogitMixtures.ExtremeValue
import StrzaleckiLogitMixtures.StableLaw

/-!
# Nested logit

Strzalecki, *Stochastic Choice Theory*, Section 3.4 (p. 35), Section 3.5.2 (p. 36) and Appendix
A.3.1 (p. 168). A function `n : X → I` assigns every alternative to its nest. The model is defined
as in the book, by a logit choice between the nests with noise parameter `lam₁`, where a nest has
its inclusive value, followed by a logit choice inside the nest with noise parameter `lam₂`.

* **Nested logit is an additive random utility model for `lam₂ ≤ lam₁`**
  (`claim_3_5_nested_shocks`), for every set `X`. The shocks do not depend on `v`; they are
  `lam₂ (log W_i + g(x))` for `x` in the nest `i`, with i.i.d. Gumbel variables `g(x)` and
  independent positive stable variables `W_i` of index `lam₂ / lam₁`. Their joint distribution
  function is the one of Appendix A.3.1.
* **Footnote 5.** "Consistent with random utility iff `lam₁ ≥ lam₂`" is true for the model with all
  utility functions `v` (`footnote_5`), if some nest has two elements and there is another nest. For
  a single `v` the condition is not necessary (`footnote_5_printed_false`).
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} {I : Type*} [DecidableEq I]

/-! ### The model -/

/-- The **inclusive value** `V_lam(B) = lam log ∑_{x ∈ B} e^{v(x)/lam}` (Strzalecki, p. 35). -/
noncomputable def inclusiveValue (lam : ℝ) (v : X → ℝ) (B : Finset X) : ℝ :=
  lam * Real.log (∑ x ∈ B, Real.exp (v x / lam))

/-- The part of the nest `i` that is available in the menu `A`. -/
def nest (n : X → I) (A : Finset X) (i : I) : Finset X := A.filter fun x => n x = i

theorem mem_nest {n : X → I} {A : Finset X} {i : I} {x : X} : x ∈ nest n A i ↔ x ∈ A ∧ n x = i :=
  Finset.mem_filter

/-- The **nested logit probabilities** (Strzalecki, p. 35): the probability of `x` in its nest times
the probability of the nest among the nests that are available in `A`. -/
noncomputable def nestedProb (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) (A : Finset X) (x : X) : ℝ :=
  (Real.exp (v x / lam₂) / ∑ y ∈ nest n A (n x), Real.exp (v y / lam₂)) *
    (Real.exp (inclusiveValue lam₂ v (nest n A (n x)) / lam₁) /
      ∑ i ∈ A.image n, Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁))

/-- The sum of `e^{v/lam₂}` over a nest. -/
noncomputable def nestSum (n : X → I) (lam₂ : ℝ) (v : X → ℝ) (A : Finset X) (i : I) : ℝ :=
  ∑ x ∈ nest n A i, Real.exp (v x / lam₂)

/-- The sum `∑_i (∑_{x ∈ B_i} e^{v(x)/lam₂})^{lam₂/lam₁}`, the function `H` of nested logit. -/
noncomputable def nestedSum (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) (A : Finset X) : ℝ :=
  ∑ i ∈ A.image n, nestSum n lam₂ v A i ^ (lam₂ / lam₁)

theorem nest_nonempty {n : X → I} {A : Finset X} {i : I} (hi : i ∈ A.image n) :
    (nest n A i).Nonempty := by
  obtain ⟨x, hx, h⟩ := Finset.mem_image.1 hi
  exact ⟨x, mem_nest.2 ⟨hx, h⟩⟩

theorem nestSum_pos (n : X → I) (lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) : 0 < nestSum n lam₂ v A i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (nest_nonempty hi)

theorem nestedSum_pos (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} (hA : A.Nonempty) :
    0 < nestedSum n lam₁ lam₂ v A :=
  Finset.sum_pos (fun _ hi => Real.rpow_pos_of_pos (nestSum_pos n lam₂ v hi) _) (hA.image n)

/-- `e^{V_{lam₂}(B_i)/lam₁} = (∑_{x ∈ B_i} e^{v(x)/lam₂})^{lam₂/lam₁}`. -/
theorem exp_inclusiveValue (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) : Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁) =
      nestSum n lam₂ v A i ^ (lam₂ / lam₁) := by
  rw [Real.rpow_def_of_pos (nestSum_pos n lam₂ v hi), inclusiveValue, nestSum]
  congr 1
  ring

/-- **The nested logit formula in closed form**, with `S_i = ∑_{y ∈ B_i} e^{v(y)/lam₂}`:
`ρ(x, A) = e^{v(x)/lam₂} S_{n(x)}^{lam₂/lam₁ - 1} / ∑_i S_i^{lam₂/lam₁}`. -/
theorem nestedProb_eq (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {x : X} (hx : x ∈ A) :
    nestedProb n lam₁ lam₂ v A x = Real.exp (v x / lam₂) *
      nestSum n lam₂ v A (n x) ^ (lam₂ / lam₁ - 1) / nestedSum n lam₁ lam₂ v A := by
  have hi := Finset.mem_image_of_mem n hx
  have hS := nestSum_pos n lam₂ v hi
  rw [nestedProb, exp_inclusiveValue n lam₁ lam₂ v hi,
    Finset.sum_congr rfl fun i hi => exp_inclusiveValue n lam₁ lam₂ v hi, Real.rpow_sub_one hS.ne']
  change Real.exp (v x / lam₂) / nestSum n lam₂ v A (n x) * _ = _
  rw [nestedSum]
  ring

theorem nestedProb_nonneg (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) (A : Finset X) (x : X) :
    0 ≤ nestedProb n lam₁ lam₂ v A x :=
  mul_nonneg (softmax_nonneg (fun y => v y / lam₂) _ x)
    (softmax_nonneg (fun i => inclusiveValue lam₂ v (nest n A i) / lam₁) _ (n x))

/-- Inside a nest the probabilities sum to the probability of the nest. -/
theorem sum_nestedProb_nest (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) : ∑ x ∈ nest n A i, nestedProb n lam₁ lam₂ v A x =
      softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (A.image n) i := by
  have h : ∀ x ∈ nest n A i, nestedProb n lam₁ lam₂ v A x =
      softmax (fun y => v y / lam₂) (nest n A i) x *
        softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (A.image n) i := by
    intro x hx
    rw [← (mem_nest.1 hx).2]
    rfl
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, sum_softmax _ (nest_nonempty hi), one_mul]

/-- **Nested logit** (Strzalecki, p. 35) as a stochastic choice function on all menus. -/
noncomputable def nestedLogit (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) : SCF X :=
  SCF.mk' (nestedProb n lam₁ lam₂ v) (fun A x _ => nestedProb_nonneg n lam₁ lam₂ v A x)
    fun A hA => by
      rw [← Finset.sum_fiberwise_of_maps_to (t := A.image n)
        (fun x hx => Finset.mem_image_of_mem n hx),
        ← sum_softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (hA.image n)]
      exact Finset.sum_congr rfl fun i hi => sum_nestedProb_nest n lam₁ lam₂ v hi

theorem nestedLogit_apply (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {x : X}
    (hx : x ∈ A) : (nestedLogit n lam₁ lam₂ v).P A x = nestedProb n lam₁ lam₂ v A x :=
  SCF.mk'_apply hx

/-- **The two stages of nested logit** (Strzalecki, p. 35): the nest `i` is chosen with probability
`e^{V(B_i)/lam₁} / ∑_l e^{V(B_l)/lam₁}`, and `x` is chosen from the nest `B_i` with conditional
probability `e^{v(x)/lam₂} / ∑_{y ∈ B_i} e^{v(y)/lam₂}`. -/
theorem claim_3_4_two_stages (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {i : I}
    (hi : i ∈ A.image n) :
    chosenFrom (nestedLogit n lam₁ lam₂ v) (nest n A i) A =
        Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁) /
          ∑ l ∈ A.image n, Real.exp (inclusiveValue lam₂ v (nest n A l) / lam₁) ∧
      ∀ x ∈ nest n A i, (nestedLogit n lam₁ lam₂ v).P A x /
          chosenFrom (nestedLogit n lam₁ lam₂ v) (nest n A i) A =
        Real.exp (v x / lam₂) / ∑ y ∈ nest n A i, Real.exp (v y / lam₂) := by
  have h1 : chosenFrom (nestedLogit n lam₁ lam₂ v) (nest n A i) A =
      softmax (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) (A.image n) i := by
    rw [← sum_nestedProb_nest n lam₁ lam₂ v hi]
    exact Finset.sum_congr rfl fun x hx => nestedLogit_apply n lam₁ lam₂ v (mem_nest.1 hx).1
  refine ⟨h1, fun x hx => ?_⟩
  have h2 := softmax_pos (fun j => inclusiveValue lam₂ v (nest n A j) / lam₁) hi
  rw [h1, nestedLogit_apply n lam₁ lam₂ v (mem_nest.1 hx).1, div_eq_iff h2.ne', nestedProb,
    (mem_nest.1 hx).2]
  rfl

/-- **The constant that is missing in the printed inclusive value is harmless** (Strzalecki, p. 35):
the expected utility of a nest is `V_{lam₂}(B_i) + lam₂ γ` (`proposition_3_6`), and a constant that
is added to the values of all nests does not change the probabilities. -/
theorem claim_3_4_constant (n : X → I) (lam₁ lam₂ c : ℝ) (v : X → ℝ) (A : Finset X) (i : I) :
    Real.exp ((inclusiveValue lam₂ v (nest n A i) + c) / lam₁) /
        ∑ l ∈ A.image n, Real.exp ((inclusiveValue lam₂ v (nest n A l) + c) / lam₁) =
      Real.exp (inclusiveValue lam₂ v (nest n A i) / lam₁) /
        ∑ l ∈ A.image n, Real.exp (inclusiveValue lam₂ v (nest n A l) / lam₁) := by
  simp only [add_div, Real.exp_add]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- **With equal noise parameters nested logit is logit.** -/
theorem claim_3_4_equal_noise (n : X → I) {lam : ℝ} (hlam : 0 < lam) (v : X → ℝ) :
    HasLogit lam v (nestedLogit n lam lam v) := by
  refine (equation_3_1 hlam v _).2 fun A x hx => ?_
  have h1 : nestedSum n lam lam v A = ∑ y ∈ A, Real.exp (v y / lam) := by
    simp only [nestedSum, div_self hlam.ne', Real.rpow_one, nestSum, nest]
    exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem n hx) _
  rw [nestedLogit_apply n lam lam v hx, nestedProb_eq n lam lam v hx, h1, div_self hlam.ne',
    sub_self, Real.rpow_zero, mul_one, softmax]

/-- **With only one nest nested logit is logit**, whatever `lam₁` is. -/
theorem claim_3_4_one_nest {n : X → I} (hn : ∀ x y, n x = n y) (lam₁ : ℝ) {lam₂ : ℝ}
    (h2 : 0 < lam₂) (v : X → ℝ) : HasLogit lam₂ v (nestedLogit n lam₁ lam₂ v) := by
  refine (equation_3_1 h2 v _).2 fun A x hx => ?_
  have h1 : A.image n = {n x} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem n hx, fun i hi => ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hi
    exact hn y x
  have h3 : nest n A (n x) = A := Finset.filter_true_of_mem fun y _ => hn y x
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb, h1, Finset.sum_singleton,
    div_self (Real.exp_pos _).ne', mul_one, h3, softmax]

/-! ### Shocks with the nested distribution -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint distribution function of the shocks on every finite set `A` is
`exp(-∑_i (∑_{x ∈ A ∩ B_i} e^{-ε(x)/lam₂})^{lam₂/lam₁})`, the nested case of the generalised extreme
value distribution (Strzalecki, pp. 36, 167-168, with `α₁ = 1/lam₁` and `α₂ = 1/lam₂`). -/
def IsNestedShock (P : Measure Ω) (ε : Ω → X → ℝ) (n : X → I) (lam₁ lam₂ : ℝ) : Prop :=
  ∀ (A : Finset X) (e : X → ℝ), P.real {ω | ∀ x ∈ A, ε ω x ≤ e x} =
    Real.exp (-nestedSum n lam₁ lam₂ (fun x => -e x) A)

/-- Subtracting a number `m` from all utilities. -/
theorem nestedSum_sub (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) (v : X → ℝ)
    (A : Finset X) (m : ℝ) : nestedSum n lam₁ lam₂ (fun x => v x - m) A =
      nestedSum n lam₁ lam₂ v A * Real.exp (-(m / lam₁)) := by
  rw [nestedSum, nestedSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 : nestSum n lam₂ (fun x => v x - m) A i =
      nestSum n lam₂ v A i * Real.exp (-(m / lam₂)) := by
    rw [nestSum, nestSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h3, Real.mul_rpow (nestSum_pos n lam₂ v hi).le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  field_simp

/-- The distribution function of the highest utility under nested shocks. -/
theorem IsNestedShock.real_max_le {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (h2 : 0 < lam₂) (v : X → ℝ) (A : Menu X) (m : ℝ) :
    P.real {ω | A.1.sup' A.2 (fun x => v x + ε ω x) ≤ m} =
      Real.exp (-(nestedSum n lam₁ lam₂ v A.1 * Real.exp (-(m / lam₁)))) := by
  have h1 : {ω | A.1.sup' A.2 (fun x => v x + ε ω x) ≤ m} = {ω | ∀ x ∈ A.1, ε ω x ≤ m - v x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff]
    refine forall₂_congr fun x _ => ?_
    constructor <;> intro h <;> linarith
  rw [h1, h, ← nestedSum_sub n h2]
  simp only [neg_sub]

/-- The derivative of `∑_i S_i^{lam₂/lam₁}` in the utility of `x`. -/
theorem nestedSum_hasDerivAt (n : X → I) (lam₁ lam₂ : ℝ) (v : X → ℝ) {A : Finset X} {x : X}
    (hx : x ∈ A) : HasDerivAt (fun s => nestedSum n lam₁ lam₂ (shiftAt v x s) A)
      (Real.exp (v x / lam₂) / lam₂ * (lam₂ / lam₁) *
        nestSum n lam₂ v A (n x) ^ (lam₂ / lam₁ - 1)) 0 := by
  classical
  have h1 : ∀ i, HasDerivAt (fun s => nestSum n lam₂ (shiftAt v x s) A i)
      (if i = n x then Real.exp (v x / lam₂) / lam₂ else 0) 0 := by
    intro i
    have h2 : ∀ y ∈ nest n A i, HasDerivAt (fun s => Real.exp (shiftAt v x s y / lam₂))
        (if y = x then Real.exp (v x / lam₂) / lam₂ else 0) 0 := by
      intro y _
      by_cases h : y = x
      · subst h
        rw [ite_eq_left rfl]
        simp only [shiftAt_self]
        have h3 := (((hasDerivAt_id (0 : ℝ)).const_add (v y)).div_const lam₂).exp
        simpa [div_eq_mul_inv] using h3
      · rw [ite_eq_right h]
        simp only [shiftAt_of_ne v h]
        exact hasDerivAt_const _ _
    have h3 := HasDerivAt.fun_sum h2
    rw [Finset.sum_ite_eq'] at h3
    have h4 : x ∈ nest n A i ↔ i = n x := by
      rw [mem_nest]
      exact ⟨fun h => h.2.symm, fun h => ⟨hx, h.symm⟩⟩
    simp only [h4] at h3
    exact h3
  have h2 : ∀ i ∈ A.image n, HasDerivAt
      (fun s => nestSum n lam₂ (shiftAt v x s) A i ^ (lam₂ / lam₁))
      (if i = n x then Real.exp (v x / lam₂) / lam₂ * (lam₂ / lam₁) *
        nestSum n lam₂ v A (n x) ^ (lam₂ / lam₁ - 1) else 0) 0 := by
    intro i hi
    have h3 := (h1 i).rpow_const (p := lam₂ / lam₁)
      (Or.inl (nestSum_pos n lam₂ (shiftAt v x 0) hi).ne')
    rw [shiftAt_zero] at h3
    by_cases h : i = n x
    · subst h
      simpa only [ite_true] using h3
    · simpa only [ite_eq_right h, zero_mul] using h3
  have h3 := HasDerivAt.fun_sum h2
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_image_of_mem n hx)] at h3
  exact h3

/-- **Shocks with the nested distribution generate the nested logit probabilities**, for every
utility `v`. -/
theorem IsNestedShock.choice {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (h1 : 0 < lam₁) (h2 : 0 < lam₂) {v : X → ℝ} {ρ : SCF X}
    (hρ : RURep P (fun ω x => v x + ε ω x) ρ) : ρ = nestedLogit n lam₁ lam₂ v := by
  refine SCF.ext_of_mem fun A x hx => ?_
  have hA : A.Nonempty := ⟨x, hx⟩
  have hK := fun s => nestedSum_pos n lam₁ lam₂ (shiftAt v x s) hA
  have h3 := choice_eq_deriv_log hρ ⟨A, hA⟩ hx h1 hK fun s m =>
    h.real_max_le h2 (shiftAt v x s) ⟨A, hA⟩ m
  have h4 := ((nestedSum_hasDerivAt n lam₁ lam₂ v hx).log (hK 0).ne').const_mul lam₁
  rw [h3.unique h4, nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx,
    shiftAt_zero]
  field_simp

/-- **The social surplus of nested logit** is `lam₁ (log ∑_i (∑_{x ∈ B_i} e^{v(x)/lam₂})^{lam₂/lam₁}
+ γ)`. -/
theorem claim_3_4_surplus {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → X → ℝ} {n : X → I}
    {lam₁ lam₂ : ℝ} (h : IsNestedShock P ε n lam₁ lam₂) (hε : ∀ x, Measurable fun ω => ε ω x)
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (v : X → ℝ) (A : Menu X) :
    socialSurplus P (fun ω x => v x + ε ω x) A =
      lam₁ * (Real.log (nestedSum n lam₁ lam₂ v A.1) + Real.eulerMascheroniConstant) :=
  (expectation_of_cdf (measurable_menuMax (fun x => (hε x).const_add (v x)) A) h1
    (nestedSum_pos n lam₁ lam₂ v A.2) (h.real_max_le h2 v A)).2

/-! ### Construction of the shocks -/

/-- The integral of a product of functions of finitely many independent coordinates. -/
theorem integral_infinitePi_prod {ι : Type*} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (J : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    ∫ w, ∏ i ∈ J, f i (w i) ∂(Measure.infinitePi fun _ : ι => μ) = ∏ i ∈ J, ∫ t, f i t ∂μ := by
  have h1 : (fun w : ι → ℝ => ∏ i ∈ J, f i (w i)) =
      fun w => (fun y : J → ℝ => ∏ i : J, f i (y i)) (J.restrict w) := by
    funext w
    exact (Finset.prod_coe_sort J fun i => f i (w i)).symm
  have h2 : Measurable fun y : J → ℝ => ∏ i : J, f i (y i) :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [h1, integral_restrict_infinitePi (μ := fun _ : ι => μ) h2.aestronglyMeasurable,
    integral_fintype_prod_eq_prod (fun (i : J) t => f i t)]
  exact Finset.prod_coe_sort J fun i => ∫ t, f i t ∂μ

/-- The shocks `lam₂ (log W_{n(x)} + g(x))`. -/
noncomputable def nestedShock (n : X → I) (lam₂ : ℝ) (s : (I → ℝ) × (X → ℝ)) (x : X) : ℝ :=
  lam₂ * Real.log (s.1 (n x)) + lam₂ * s.2 x

omit [DecidableEq I] in
theorem measurable_nestedShock (n : X → I) (lam₂ : ℝ) : Measurable (nestedShock n lam₂) := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold nestedShock
  fun_prop

/-- **The joint distribution function of the shocks**, if `W_i` has Laplace transform `e^{-s^θ}`
with `θ = lam₂ / lam₁`. -/
theorem nestedShock_isNestedShock (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hpos : ∀ᵐ w ∂μ, 0 < w) (hL : ∀ s : ℝ, 0 ≤ s →
      ∫ w, Real.exp (-(s * w)) ∂μ = Real.exp (-(s ^ (lam₂ / lam₁)))) :
    IsNestedShock ((Measure.infinitePi fun _ : I => μ).prod (gumbelNoise X)) (nestedShock n lam₂) n
      lam₁ lam₂ := by
  have := isProbabilityMeasure_gumbelNoise X
  have hG := isIIDGumbel_gumbelNoise X
  intro A e
  let S : Set ((I → ℝ) × (X → ℝ)) := {s | ∀ x ∈ A, nestedShock n lam₂ s x ≤ e x}
  have hS : MeasurableSet S := by
    have h3 : S = ⋂ x ∈ A, {s | nestedShock n lam₂ s x ≤ e x} := by
      ext s
      simp [S]
    rw [h3]
    exact Finset.measurableSet_biInter A fun x _ =>
      measurableSet_le (measurable_pi_iff.1 (measurable_nestedShock n lam₂) x) measurable_const
  have hae : ∀ᵐ w ∂(Measure.infinitePi fun _ : I => μ), ∀ i ∈ A.image n, 0 < w i := by
    refine (eventually_all_finset _).2 fun i _ => ?_
    have h3 : (Measure.infinitePi fun _ : I => μ).map (fun w => w i) = μ :=
      Measure.infinitePi_map_eval (fun _ : I => μ) i
    rw [← h3] at hpos
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hpos
  have hsec : ∀ w : I → ℝ, (∀ i ∈ A.image n, 0 < w i) →
      (gumbelNoise X).real (Prod.mk w ⁻¹' S) =
        ∏ i ∈ A.image n, Real.exp (-(nestSum n lam₂ (fun x => -e x) A i * w i)) := by
    intro w hw
    have h3 : Prod.mk w ⁻¹' S =
        ⋂ x ∈ A, (fun g : X → ℝ => g x) ⁻¹' Set.Iic (e x / lam₂ - Real.log (w (n x))) := by
      ext g
      simp only [S, nestedShock, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Iic]
      refine forall₂_congr fun x _ => ?_
      rw [le_sub_iff_add_le, le_div_iff₀' h2, mul_add, add_comm]
    rw [h3, measureReal_def, hG.1.measure_inter_preimage_eq_mul A fun _ _ => measurableSet_Iic,
      ENNReal.toReal_prod, ← Finset.prod_fiberwise_of_maps_to (t := A.image n)
        (fun x hx => Finset.mem_image_of_mem n hx)]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [nestSum, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x hx => ?_
    refine (hG.2 x _).trans ?_
    rw [(mem_nest.1 hx).2, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (hw i hi), mul_comm,
      neg_div]
  change (Measure.prod _ _).real S = _
  rw [← integral_indicator_one hS, integral_prod _ ((integrable_const 1).indicator hS)]
  have h4 : ∀ᵐ w ∂(Measure.infinitePi fun _ : I => μ),
      ∫ g, S.indicator (1 : (I → ℝ) × (X → ℝ) → ℝ) (w, g) ∂gumbelNoise X =
        ∏ i ∈ A.image n, Real.exp (-(nestSum n lam₂ (fun x => -e x) A i * w i)) := by
    filter_upwards [hae] with w hw
    rw [← hsec w hw]
    exact integral_indicator_one (measurable_prodMk_left hS)
  rw [integral_congr_ae h4, integral_infinitePi_prod (A.image n)
    (fun i t => Real.exp (-(nestSum n lam₂ (fun x => -e x) A i * t))) fun i => by fun_prop,
    nestedSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi => hL _ (nestSum_pos n lam₂ _ hi).le

omit [DecidableEq I] in
/-- The constructed shocks are smooth. -/
theorem nestedShock_isSmooth (n : X → I) {lam₂ : ℝ} (h2 : 0 < lam₂) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsSmooth
      ((Measure.infinitePi fun _ : I => μ).prod (gumbelNoise X)) (nestedShock n lam₂) := by
  have := isProbabilityMeasure_gumbelNoise X
  have hG := (isIIDGumbel_gumbelNoise X).isSmooth (fun x => measurable_pi_apply x) h2.ne'
  intro A
  have hm : Measurable fun (s : (I → ℝ) × (X → ℝ)) (x : A) => nestedShock n lam₂ s x :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.1 (measurable_nestedShock n lam₂) x
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hm hN, Measure.measure_prod_null (hm hN)]
  refine Eventually.of_forall fun w => ?_
  let c : A → ℝ := fun x => lam₂ * Real.log (w (n x))
  have h3 : volume ((fun t : A → ℝ => c + t) ⁻¹' N) = 0 := by rwa [measure_preimage_add]
  have h4 := hG A h3
  rw [Measure.map_apply (by fun_prop) ((measurable_const_add c) hN)] at h4
  exact h4

/-- **Nested logit is an additive random utility model with correlated shocks** (Strzalecki, p. 35,
footnote 5, and p. 36), for `0 < lam₂ ≤ lam₁` and every set `X`: there are smooth shocks with the
nested extreme value distribution, and for every utility `v` the additive random utility `v + ε`
represents nested logit with utility `v`. -/
theorem claim_3_5_nested_shocks (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) (h : lam₂ ≤ lam₁) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      IsNestedShock P ε n lam₁ lam₂ ∧ ∀ v, ARURep P v ε (nestedLogit n lam₁ lam₂ v) := by
  have h1 : 0 < lam₁ := h2.trans_le h
  obtain ⟨μ, hμ, hpos, hL⟩ := exists_stable (div_pos h2 h1) ((div_le_one h1).2 h)
  have := isProbabilityMeasure_gumbelNoise X
  let P₀ := (Measure.infinitePi fun _ : I => μ).prod (gumbelNoise X)
  have hm := measurable_nestedShock n lam₂
  have h3 := nestedShock_isNestedShock n h2 hpos hL
  have h4 := nestedShock_isSmooth n h2 μ
  have hP : IsProbabilityMeasure (P₀.map (nestedShock n lam₂)) := inferInstance
  have h5 : IsNestedShock (P₀.map (nestedShock n lam₂)) (fun e : X → ℝ => e) n lam₁ lam₂ := by
    intro A e
    rw [← h3 A e]
    have hS : MeasurableSet {f : X → ℝ | ∀ x ∈ A, f x ≤ e x} := by
      have h6 : {f : X → ℝ | ∀ x ∈ A, f x ≤ e x} = ⋂ x ∈ A, {f | f x ≤ e x} := by
        ext f
        simp
      rw [h6]
      exact Finset.measurableSet_biInter A fun x _ =>
        measurableSet_le (measurable_pi_apply x) measurable_const
    exact map_measureReal_apply hm hS
  have h6 : IsSmooth (P₀.map (nestedShock n lam₂)) fun e : X → ℝ => e := by
    intro A
    rw [Measure.map_map (by fun_prop) hm]
    exact h4 A
  refine ⟨X → ℝ, inferInstance, P₀.map (nestedShock n lam₂), fun e => e, h5, fun v => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_aruRep _ measurable_id' h6 v
  exact h5.choice h1 h2 hρ.ru ▸ hρ

/-- **Nested logit is a random utility model** if `lam₁ ≥ lam₂` (Strzalecki, p. 35, footnote 5). -/
theorem claim_3_4_nested_hasRU (n : X → I) {lam₁ lam₂ : ℝ} (h2 : 0 < lam₂) (h : lam₂ ≤ lam₁)
    (v : X → ℝ) : HasARU (nestedLogit n lam₁ lam₂ v) ∧ HasRU (nestedLogit n lam₁ lam₂ v) := by
  obtain ⟨Ω, m, P, ε, -, hρ⟩ := claim_3_5_nested_shocks n h2 h
  have h3 : HasARU (nestedLogit n lam₁ lam₂ v) := ⟨Ω, m, P, v, ε, hρ v⟩
  exact ⟨h3, h3.hasRU⟩

end Strzalecki.LogitMixtures
