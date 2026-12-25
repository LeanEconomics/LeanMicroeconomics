/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiLogitMixtures.NestedLogit

/-!
# The function `H` of nested logit

Strzalecki, *Stochastic Choice Theory*, Appendix A.3.1 (pp. 167-168): logit and nested logit as
generalised extreme value models, with

`H(t) = ∑_i (∑_{x ∈ B_i} t_x^{α₂})^{α₁/α₂}`.

* `H` is homogeneous of degree `α₁` and tends to infinity with each coordinate.
* All mixed partial derivatives are computed (`mixedPartial_nestedH`). The book demands that the
  mixed partial derivative in `k` distinct variables is positive for odd `k` and negative for even
  `k`. For `α₁ ≤ α₂` this holds with weak inequalities (`claim_A_3_1_signs`). It is false with the
  strict ones: for logit all mixed derivatives with `k ≥ 2` are zero, and for nested logit those in
  variables of different nests (`claim_A_3_1_signs_printed_false`).
* For `α₁ ≤ α₂` there are shocks with this distribution, and they generate nested logit
  (`claim_A_3_1_nested`).
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} [Fintype X] {I : Type*} [DecidableEq I]

/-- The sum `∑_{x ∈ B_i} t_x^{α₂}` over a nest. -/
noncomputable def powerSum (n : X → I) (α₂ : ℝ) (t : X → ℝ) (i : I) : ℝ :=
  ∑ x ∈ nest n Finset.univ i, t x ^ α₂

/-- The function `H(t) = ∑_i (∑_{x ∈ B_i} t_x^{α₂})^{α₁/α₂}` (Strzalecki, p. 168). -/
noncomputable def nestedH (n : X → I) (α₁ α₂ : ℝ) (t : X → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.image n, powerSum n α₂ t i ^ (α₁ / α₂)

theorem powerSum_pos (n : X → I) (α₂ : ℝ) {t : X → ℝ} (ht : ∀ x, 0 < t x) {i : I}
    (hi : i ∈ Finset.univ.image n) : 0 < powerSum n α₂ t i :=
  Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (ht x) _) (nest_nonempty hi)

/-- **Logit is the case `α₁ = α₂ = α`** (Strzalecki, p. 168): `H(t) = ∑ t_x^α`. -/
theorem claim_A_3_1_logit (n : X → I) {α : ℝ} (hα : α ≠ 0) (t : X → ℝ) :
    nestedH n α α t = ∑ x, t x ^ α := by
  simp only [nestedH, div_self hα, Real.rpow_one, powerSum, nest]
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem n (Finset.mem_univ x)) _

/-- **`H` is homogeneous of degree `α₁`.** -/
theorem claim_A_3_1_homogeneous (n : X → I) (α₁ : ℝ) {α₂ : ℝ} (h2 : α₂ ≠ 0) :
    IsHomogeneousOn (nestedH n α₁ α₂) α₁ := by
  intro c hc t ht
  rw [nestedH, nestedH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 : powerSum n α₂ (fun x => c * t x) i = c ^ α₂ * powerSum n α₂ t i := by
    rw [powerSum, powerSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Real.mul_rpow hc.le (ht x).le
  rw [h3, Real.mul_rpow (Real.rpow_nonneg hc.le _) (powerSum_pos n α₂ ht hi).le,
    ← Real.rpow_mul hc.le, mul_div_cancel₀ _ h2]

/-- **`H` tends to infinity with every coordinate**, for fixed positive values of the others. -/
theorem claim_A_3_1_coercive [DecidableEq X] (n : X → I) {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h2 : 0 < α₂)
    {t : X → ℝ} (ht : ∀ x, 0 < t x) (x : X) :
    Tendsto (fun s => nestedH n α₁ α₂ (Function.update t x s)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop h1)
  filter_upwards [eventually_gt_atTop 0] with s hs
  have hu : ∀ y, 0 < Function.update t x s y := fun y => by
    by_cases h : y = x
    · subst h
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact ht y
  have hi := Finset.mem_image_of_mem n (Finset.mem_univ x)
  have h3 : s ^ α₂ ≤ powerSum n α₂ (Function.update t x s) (n x) := by
    have h4 := Finset.single_le_sum (f := fun y => Function.update t x s y ^ α₂)
      (fun y _ => (Real.rpow_pos_of_pos (hu y) α₂).le)
      (show x ∈ nest n Finset.univ (n x) from mem_nest.2 ⟨Finset.mem_univ x, rfl⟩)
    simp only [Function.update_self] at h4
    exact h4
  have h5 : s ^ α₁ ≤ powerSum n α₂ (Function.update t x s) (n x) ^ (α₁ / α₂) := by
    have h6 := Real.rpow_le_rpow (Real.rpow_nonneg hs.le _) h3 (div_pos h1 h2).le
    rwa [← Real.rpow_mul hs.le, mul_div_cancel₀ _ h2.ne'] at h6
  exact h5.trans (Finset.single_le_sum
    (f := fun i => powerSum n α₂ (Function.update t x s) i ^ (α₁ / α₂))
    (fun i hi => (Real.rpow_pos_of_pos (powerSum_pos n α₂ hu hi) _).le) hi)

/-! ### The mixed partial derivatives -/

/-- The mixed partial derivative of `H` in the variables of the list `l`. -/
noncomputable def mixedPartial [DecidableEq X] (H : (X → ℝ) → ℝ) : List X → (X → ℝ) → ℝ
  | [], t => H t
  | x :: l, t => deriv (fun a => mixedPartial H l (Function.update t x a)) (t x)

/-- The product `θ (θ - 1) ⋯ (θ - k + 1)`. -/
noncomputable def fallingProd (θ : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (θ - j)

/-- The factor of the variable `x` in the nest `i`: `α₂ t_x^{α₂ - 1}` if `x ∈ B_i`, else zero. -/
noncomputable def nestFactor (n : X → I) (α₂ : ℝ) (t : X → ℝ) (i : I) (x : X) : ℝ :=
  if n x = i then α₂ * t x ^ (α₂ - 1) else 0

/-- The derivative of the sum over a nest in the variable `x`. -/
theorem powerSum_hasDerivAt [DecidableEq X] (n : X → I) (α₂ : ℝ) {t : X → ℝ} (ht : ∀ x, 0 < t x)
    (i : I) (x : X) : HasDerivAt (fun a => powerSum n α₂ (Function.update t x a) i)
      (nestFactor n α₂ t i x) (t x) := by
  have h2 : ∀ y ∈ nest n Finset.univ i, HasDerivAt (fun a => Function.update t x a y ^ α₂)
      (if y = x then α₂ * t x ^ (α₂ - 1) else 0) (t x) := by
    intro y _
    by_cases h : y = x
    · subst h
      rw [ite_eq_left rfl]
      simp only [Function.update_self]
      exact Real.hasDerivAt_rpow_const (Or.inl (ht y).ne')
    · rw [ite_eq_right h]
      simp only [Function.update_of_ne h]
      exact hasDerivAt_const _ _
  have h3 := HasDerivAt.fun_sum h2
  rw [Finset.sum_ite_eq'] at h3
  have h4 : x ∈ nest n Finset.univ i ↔ n x = i := by
    rw [mem_nest]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  simp only [h4] at h3
  exact h3

/-- **All mixed partial derivatives of `H`** on the positive orthant: for distinct variables
`x_1, …, x_k` and `θ = α₁/α₂` the derivative is
`∑_i θ (θ - 1) ⋯ (θ - k + 1) (∏_j α₂ t_{x_j}^{α₂ - 1} 1[x_j ∈ B_i]) S_i^{θ - k}`. -/
theorem mixedPartial_nestedH [DecidableEq X] (n : X → I) (α₁ α₂ : ℝ) :
    ∀ l : List X, l.Nodup → ∀ t : X → ℝ, (∀ x, 0 < t x) → mixedPartial (nestedH n α₁ α₂) l t =
      ∑ i ∈ Finset.univ.image n, fallingProd (α₁ / α₂) l.length *
        (l.map (nestFactor n α₂ t i)).prod * powerSum n α₂ t i ^ (α₁ / α₂ - l.length)
  | [], _, t, _ => by simp [mixedPartial, nestedH, fallingProd]
  | x :: l, hl, t, ht => by
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
    have hev : (fun a => mixedPartial (nestedH n α₁ α₂) l (Function.update t x a)) =ᶠ[𝓝 (t x)]
        fun a => ∑ i ∈ Finset.univ.image n, fallingProd (α₁ / α₂) l.length *
          (l.map (nestFactor n α₂ t i)).prod *
            powerSum n α₂ (Function.update t x a) i ^ (α₁ / α₂ - l.length) := by
      filter_upwards [lt_mem_nhds (ht x)] with a ha
      rw [mixedPartial_nestedH n α₁ α₂ l hl _ fun y => ?_]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : l.map (nestFactor n α₂ (Function.update t x a) i) =
            l.map (nestFactor n α₂ t i) := List.map_congr_left fun y hy => by
          have hne : y ≠ x := fun h => hx (h ▸ hy)
          simp only [nestFactor, Function.update_of_ne hne]
        rw [h1]
      · by_cases h : y = x
        · subst h
          rwa [Function.update_self]
        · rw [Function.update_of_ne h]
          exact ht y
    rw [mixedPartial, hev.deriv_eq]
    refine (HasDerivAt.fun_sum fun i hi => ?_).deriv
    have hS := powerSum_pos n α₂ ht hi
    have h1 := (powerSum_hasDerivAt n α₂ ht i x).rpow_const (p := α₁ / α₂ - l.length)
      (Or.inl (by rw [Function.update_eq_self]; exact hS.ne'))
    rw [Function.update_eq_self] at h1
    refine (h1.const_mul (fallingProd (α₁ / α₂) l.length *
      (l.map (nestFactor n α₂ t i)).prod)).congr_deriv ?_
    rw [List.length_cons, List.map_cons, List.prod_cons, fallingProd, fallingProd,
      Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← sub_sub]
    ring

theorem fallingProd_sign {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ k : ℕ, 0 ≤ (-1) ^ k * fallingProd θ (k + 1)
  | 0 => by simpa [fallingProd] using h0
  | k + 1 => by
    have h2 := fallingProd_sign h0 h1 k
    have h3 : fallingProd θ (k + 1 + 1) = fallingProd θ (k + 1) * (θ - ((k + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_succ _ _
    have h4 : 0 ≤ ((k + 1 : ℕ) : ℝ) - θ := by
      rw [Nat.cast_add, Nat.cast_one]
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have h5 := mul_nonneg h2 h4
    rw [h3, pow_succ]
    linarith

/-- **The signs of the mixed partial derivatives, corrected** (Strzalecki, p. 167): for
`0 < α₁ ≤ α₂` the mixed partial derivative of `H` in `k + 1` distinct variables is nonnegative if
`k + 1` is odd and nonpositive if `k + 1` is even. -/
theorem claim_A_3_1_signs [DecidableEq X] (n : X → I) {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ ≤ α₂)
    {l : List X} (hl : l.Nodup) {k : ℕ} (hk : l.length = k + 1) {t : X → ℝ} (ht : ∀ x, 0 < t x) :
    0 ≤ (-1) ^ k * mixedPartial (nestedH n α₁ α₂) l t := by
  have h2 := h1.trans_le h12
  rw [mixedPartial_nestedH n α₁ α₂ l hl t ht, Finset.mul_sum, hk]
  refine Finset.sum_nonneg fun i hi => ?_
  have h3 := fallingProd_sign (div_pos h1 h2).le ((div_le_one h2).2 h12) k
  have h4 : 0 ≤ (l.map (nestFactor n α₂ t i)).prod := by
    refine List.prod_nonneg fun a ha => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    rw [nestFactor]
    split_ifs
    · exact mul_nonneg h2.le (Real.rpow_nonneg (ht x).le _)
    · exact le_rfl
  have h5 := Real.rpow_nonneg (powerSum_pos n α₂ ht hi).le (α₁ / α₂ - ((k + 1 : ℕ) : ℝ))
  rw [← mul_assoc, ← mul_assoc]
  exact mul_nonneg (mul_nonneg h3 h4) h5

/-- **For variables in different nests the mixed partial derivatives are zero.** -/
theorem claim_A_3_1_cross_nests [DecidableEq X] (n : X → I) (α₁ α₂ : ℝ) {l : List X}
    (hl : l.Nodup) {x y : X} (hx : x ∈ l) (hy : y ∈ l) (hxy : n x ≠ n y) {t : X → ℝ}
    (ht : ∀ x, 0 < t x) : mixedPartial (nestedH n α₁ α₂) l t = 0 := by
  rw [mixedPartial_nestedH n α₁ α₂ l hl t ht]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : (l.map (nestFactor n α₂ t i)).prod = 0 := by
    refine List.prod_eq_zero ?_
    by_cases h : n x = i
    · exact List.mem_map.2 ⟨y, hy, ite_eq_right fun h' => hxy (h.trans h'.symm)⟩
    · exact List.mem_map.2 ⟨x, hx, ite_eq_right h⟩
  rw [h1, mul_zero, zero_mul]

/-- **For logit all mixed partial derivatives in at least two variables are zero.** -/
theorem claim_A_3_1_logit_partials [DecidableEq X] {α : ℝ} (hα : α ≠ 0) {l : List X}
    (hl : l.Nodup) (h2 : 2 ≤ l.length) {t : X → ℝ} (ht : ∀ x, 0 < t x) :
    mixedPartial (fun t : X → ℝ => ∑ x, t x ^ α) l t = 0 := by
  have h1 : (fun t : X → ℝ => ∑ x, t x ^ α) = nestedH (fun _ : X => (0 : Fin 1)) α α :=
    funext fun t => (claim_A_3_1_logit _ hα t).symm
  rw [h1, mixedPartial_nestedH _ α α l hl t ht]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h3 : fallingProd (α / α) l.length = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 h2) (by rw [div_self hα, Nat.cast_one, sub_self])
  rw [h3, zero_mul, zero_mul]

/-- **The sign condition is false as printed** (Strzalecki, pp. 167-168): "negative for even `k`"
excludes logit, `H(t) = ∑ t_x^α`, and nested logit with at least two nests. -/
theorem claim_A_3_1_signs_printed_false :
    (∀ α : ℝ, 0 < α → ¬ mixedPartial (fun t : Fin 2 → ℝ => ∑ x, t x ^ α) [0, 1] 1 < 0) ∧
      ∀ α₁ α₂ : ℝ, ¬ mixedPartial (nestedH (![0, 0, 1] : Fin 3 → Fin 2) α₁ α₂) [0, 2] 1 < 0 := by
  refine ⟨fun α hα => ?_, fun α₁ α₂ => ?_⟩
  · exact (claim_A_3_1_logit_partials (X := Fin 2) (l := [0, 1]) (t := 1) hα.ne' (by decide) le_rfl
      fun _ => one_pos).not_lt
  · exact (claim_A_3_1_cross_nests (![0, 0, 1] : Fin 3 → Fin 2) α₁ α₂ (l := [0, 2]) (x := 0)
      (y := 2) (t := 1) (by decide) (by decide) (by decide) (by decide) fun _ => one_pos).not_lt

/-- **For `α₁ > α₂` the sign condition fails, even with weak inequalities**, if a nest has two
elements: the mixed derivative in two variables of one nest is positive. -/
theorem claim_A_3_1_reversed [DecidableEq X] (n : X → I) {α₁ α₂ : ℝ} (h2 : 0 < α₂) (h12 : α₂ < α₁)
    {x y : X} (hxy : x ≠ y) (hn : n x = n y) {t : X → ℝ} (ht : ∀ x, 0 < t x) :
    0 < mixedPartial (nestedH n α₁ α₂) [x, y] t := by
  have hθ : 1 < α₁ / α₂ := (one_lt_div h2).2 h12
  have hc : 0 < fallingProd (α₁ / α₂) 2 := by
    rw [fallingProd, Finset.prod_range_succ, Finset.prod_range_one, Nat.cast_zero, Nat.cast_one,
      sub_zero]
    exact mul_pos (one_pos.trans hθ) (sub_pos.2 hθ)
  have hf : ∀ w, 0 < α₂ * t w ^ (α₂ - 1) := fun w => mul_pos h2 (Real.rpow_pos_of_pos (ht w) _)
  rw [mixedPartial_nestedH n α₁ α₂ [x, y] (by simp [hxy]) t ht]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons,
    List.length_nil, zero_add]
  have hnn : ∀ i w, 0 ≤ nestFactor n α₂ t i w := fun i w => by
    rw [nestFactor]
    split_ifs
    · exact (hf w).le
    · exact le_rfl
  refine Finset.sum_pos' (fun i hi => ?_) ⟨n x, Finset.mem_image_of_mem n (Finset.mem_univ x), ?_⟩
  · exact mul_nonneg (mul_nonneg hc.le (mul_nonneg (hnn i x) (hnn i y)))
      (Real.rpow_nonneg (powerSum_pos n α₂ ht hi).le _)
  · have hi := Finset.mem_image_of_mem n (Finset.mem_univ x)
    refine mul_pos (mul_pos hc (mul_pos ?_ ?_)) (Real.rpow_pos_of_pos (powerSum_pos n α₂ ht hi) _)
    · rw [nestFactor, ite_eq_left rfl]
      exact hf x
    · rw [nestFactor, ite_eq_left hn.symm]
      exact hf y

/-! ### Nested logit as a generalised extreme value model -/

/-- Shocks with the nested distribution have the generalised extreme value distribution generated by
`H`, with `α₁ = 1/lam₁` and `α₂ = 1/lam₂`. -/
theorem IsNestedShock.isGEV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → X → ℝ}
    {n : X → I} {α₁ α₂ : ℝ} (h : IsNestedShock P ε n α₁⁻¹ α₂⁻¹) :
    IsGEV P ε (nestedH n α₁ α₂) := by
  intro e
  have h1 := h Finset.univ e
  simp only [Finset.mem_univ, true_imp_iff] at h1
  rw [h1, nestedSum, nestedH]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : nestSum n α₂⁻¹ (fun x => -e x) Finset.univ i =
      powerSum n α₂ (fun x => Real.exp (-e x)) i := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.exp_mul, div_inv_eq_mul]
  rw [h2, inv_div_inv]

/-- **Nested logit is a generalised extreme value model** (Strzalecki, pp. 36 and 168), for
`0 < α₁ ≤ α₂` (the book has `α₁ < α₂`; equality is logit): there are smooth shocks whose
distribution function is `exp(-H(e^{-ε}))`, and with every utility `v` they generate nested logit
with the noise parameters `1/α₁` and `1/α₂`, a random utility model. -/
theorem claim_A_3_1_nested (n : X → I) {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ ≤ α₂) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → X → ℝ),
      IsGEV P ε (nestedH n α₁ α₂) ∧ ∀ v, ARURep P v ε (nestedLogit n α₁⁻¹ α₂⁻¹ v) := by
  obtain ⟨Ω, m, P, ε, h, hρ⟩ := claim_3_5_nested_shocks n (inv_pos.2 (h1.trans_le h12))
    (inv_anti₀ h1 h12)
  exact ⟨Ω, m, P, ε, h.isGEV, hρ⟩

/-- **The printed consumer surplus `log H(e^v)` is false** (Strzalecki, p. 168), even without the
constant `γ`: for one alternative with `v = 0` the shocks with `H(t) = t^α` have the surplus
`γ / α`, and `log H(1) = 0`. -/
theorem claim_A_3_1_surplus_printed_false {α : ℝ} (hα : 0 < α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin 1 → ℝ),
      IsProbabilityMeasure P ∧ IsGEV P ε (nestedH id α α) ∧
        socialSurplus P (fun ω x => 0 + ε ω x) ⟨Finset.univ, Finset.univ_nonempty⟩ ≠
          Real.log (nestedH id α α fun _ : Fin 1 => Real.exp 0) := by
  obtain ⟨Ω, m, P, ε, hG, hρ⟩ := claim_A_3_1_nested (id : Fin 1 → Fin 1) hα le_rfl
  have := (hρ 0).ru.isProb
  refine ⟨Ω, m, P, ε, this, hG, ?_⟩
  have hε := fun x => measurable_pi_iff.1 (hρ 0).measurable x
  rw [claim_A_3_1_surplus hε hα hG (claim_A_3_1_homogeneous id α hα.ne') fun _ => 0,
    claim_A_3_1_logit id hα.ne', Real.exp_zero, Fin.sum_univ_one, Real.one_rpow, Real.log_one,
    zero_add]
  exact (div_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant]) hα).ne'

end Strzalecki.LogitMixtures
