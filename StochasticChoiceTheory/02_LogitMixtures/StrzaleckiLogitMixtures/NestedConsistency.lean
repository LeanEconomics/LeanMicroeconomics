/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import StrzaleckiLogitMixtures.MixedLogit
import StrzaleckiLogitMixtures.NestedLogit
import StrzaleckiRandomUtility.SmallSets

/-!
# Nested logit: consistency with random utility, correlation, the buses

Strzalecki, *Stochastic Choice Theory*, Section 3.4 (p. 35).

* **Footnote 5**, "nested logit is consistent with RU iff `lam₁ ≥ lam₂`". True if it is read as a
  statement about all utilities `v` and if some nest has two elements and there is another nest
  (`footnote_5`). For a fixed `v` the condition is not necessary: with `v = 0` and nests of size two
  and one, `lam₁ = 1` and `lam₂ = 2` give a random utility model (`footnote_5_printed_false`).
* The shocks of nested logit are independent across the nests and positively correlated within a
  nest if `lam₂ < lam₁`.
* The bus example: with `v = 0` the train has the share `1 / (1 + 2^{lam₂/lam₁})`, which tends to
  `1/2` as `lam₂ → 0`.
-/

namespace Strzalecki.LogitMixtures

open MeasureTheory ProbabilityTheory Filter Topology Strzalecki.RandomUtility

universe u

variable {X : Type u} {I : Type*} [DecidableEq I]

/-! ### Menus with two and three alternatives -/

theorem nestSum_two_of_three [DecidableEq X] {n : X → I} {x y z : X} (h : n x = n y)
    (hz : n z ≠ n x) (hxy : x ≠ y) (lam₂ : ℝ) (v : X → ℝ) :
    ({x, y, z} : Finset X).image n = {n x, n z} ∧
      nestSum n lam₂ v {x, y, z} (n x) = Real.exp (v x / lam₂) + Real.exp (v y / lam₂) ∧
      nestSum n lam₂ v {x, y, z} (n z) = Real.exp (v z / lam₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, ← h,
      Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
  · have h1 : nest n {x, y, z} (n x) = {x, y} := by
      simp [nest, Finset.filter_insert, Finset.filter_singleton, ← h, hz]
    rw [nestSum, h1, Finset.sum_pair hxy]
  · have h1 : nest n {x, y, z} (n z) = {z} := by
      simp [nest, Finset.filter_insert, Finset.filter_singleton, ← h, hz.symm]
    rw [nestSum, h1, Finset.sum_singleton]

/-- The probability of `x` from `{x, y, z}` if `x` and `y` are in one nest and `z` is in another. -/
theorem nestedLogit_three [DecidableEq X] {n : X → I} {x y z : X} (h : n x = n y)
    (hz : n z ≠ n x) (hxy : x ≠ y) (lam₁ lam₂ : ℝ) (v : X → ℝ) :
    (nestedLogit n lam₁ lam₂ v).P {x, y, z} x = Real.exp (v x / lam₂) *
      (Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) ^ (lam₂ / lam₁ - 1) /
        ((Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) ^ (lam₂ / lam₁) +
          Real.exp (v z / lam₂) ^ (lam₂ / lam₁)) := by
  obtain ⟨h1, h2, h3⟩ := nestSum_two_of_three h hz hxy lam₂ v
  have hx := Finset.mem_insert_self x {y, z}
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx, nestedSum, h1,
    Finset.sum_pair hz.symm, h2, h3]

/-- The probability of `z` from `{x, y, z}` if `x` and `y` are in one nest and `z` is in another. -/
theorem nestedLogit_three_other [DecidableEq X] {n : X → I} {x y z : X} (h : n x = n y)
    (hz : n z ≠ n x) (hxy : x ≠ y) (lam₁ lam₂ : ℝ) (v : X → ℝ) :
    (nestedLogit n lam₁ lam₂ v).P {x, y, z} z = Real.exp (v z / lam₂) ^ (lam₂ / lam₁) /
        ((Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) ^ (lam₂ / lam₁) +
          Real.exp (v z / lam₂) ^ (lam₂ / lam₁)) := by
  obtain ⟨h1, h2, h3⟩ := nestSum_two_of_three h hz hxy lam₂ v
  have hx : z ∈ ({x, y, z} : Finset X) := by simp
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx, nestedSum, h1,
    Finset.sum_pair hz.symm, h2, h3, Real.rpow_sub_one (Real.exp_pos _).ne',
    mul_div_cancel₀ _ (Real.exp_pos _).ne']

/-- The probability of `x` from `{x, z}` if `x` and `z` are in different nests. -/
theorem nestedLogit_pair [DecidableEq X] {n : X → I} {x z : X} (hz : n z ≠ n x) (lam₁ lam₂ : ℝ)
    (v : X → ℝ) : (nestedLogit n lam₁ lam₂ v).P {x, z} x =
      Real.exp (v x / lam₂) ^ (lam₂ / lam₁) /
        (Real.exp (v x / lam₂) ^ (lam₂ / lam₁) + Real.exp (v z / lam₂) ^ (lam₂ / lam₁)) := by
  have hx := Finset.mem_insert_self x {z}
  have h1 : ({x, z} : Finset X).image n = {n x, n z} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have h2 : nest n {x, z} (n x) = {x} := by
    simp [nest, Finset.filter_insert, Finset.filter_singleton, hz]
  have h3 : nest n {x, z} (n z) = {z} := by
    simp [nest, Finset.filter_insert, Finset.filter_singleton, hz.symm]
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb_eq n lam₁ lam₂ v hx, nestedSum, h1,
    Finset.sum_pair hz.symm, nestSum, nestSum, h2, h3, Finset.sum_singleton, Finset.sum_singleton,
    Real.rpow_sub_one (Real.exp_pos _).ne', mul_div_cancel₀ _ (Real.exp_pos _).ne']

/-- Inside one nest the choice from a pair is logit with noise parameter `lam₂`. -/
theorem nestedLogit_same [DecidableEq X] {n : X → I} {x y : X} (h : n x = n y) (hxy : x ≠ y)
    (lam₁ lam₂ : ℝ) (v : X → ℝ) : (nestedLogit n lam₁ lam₂ v).P {x, y} x =
      Real.exp (v x / lam₂) / (Real.exp (v x / lam₂) + Real.exp (v y / lam₂)) := by
  have hx := Finset.mem_insert_self x {y}
  have h1 : ({x, y} : Finset X).image n = {n x} := by
    rw [Finset.image_insert, Finset.image_singleton, ← h, Finset.pair_eq_singleton]
  have h2 : nest n {x, y} (n x) = {x, y} := by
    simp [nest, Finset.filter_insert, Finset.filter_singleton, ← h]
  rw [nestedLogit_apply n lam₁ lam₂ v hx, nestedProb, h1, Finset.sum_singleton,
    div_self (Real.exp_pos _).ne', mul_one, h2, Finset.sum_pair hxy]

/-! ### Footnote 5 -/

/-- **Footnote 5** (Strzalecki, p. 35; McFadden): suppose that `x` and `y` are in the same nest and
`z` is in another one. The nested logit model with the noise parameters `lam₁` and `lam₂` is
consistent with random utility for every utility function `v` iff `lam₁ ≥ lam₂`. The direction from
right to left needs no assumption on the nests (`claim_3_4_nested_hasRU`). -/
theorem footnote_5 {n : X → I} {x y z : X} (hxy : x ≠ y) (h : n x = n y) (hz : n z ≠ n x)
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    (∀ v, HasRU (nestedLogit n lam₁ lam₂ v)) ↔ lam₂ ≤ lam₁ := by
  classical
  refine ⟨fun hv => ?_, fun hle v => (claim_3_4_nested_hasRU n h2 hle v).2⟩
  by_contra hlt
  have hθ : 1 < lam₂ / lam₁ := (one_lt_div h1).2 (not_le.1 hlt)
  let q : ℝ := 2 ^ (lam₂ / lam₁ - 1)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (sub_pos.2 hθ)
  have hq' : (2 : ℝ) ^ (lam₂ / lam₁) = 2 * q := by
    change _ = 2 * (2 : ℝ) ^ (lam₂ / lam₁ - 1)
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  let R : ℝ := 2 * q / (q - 1)
  have hR : 0 < R := div_pos (by linarith) (by linarith)
  have hRq : R * (q - 1) = 2 * q := div_mul_cancel₀ _ (sub_pos.2 hq).ne'
  have hzx : z ≠ x := fun he => hz (congrArg n he)
  have hzy : z ≠ y := fun he => hz ((congrArg n he).trans h.symm)
  let v : X → ℝ := fun w => if w = z then lam₁ * Real.log R else 0
  have vx : v x = 0 := ite_eq_right hzx.symm
  have vy : v y = 0 := ite_eq_right hzy.symm
  have vz : v z = lam₁ * Real.log R := ite_eq_left rfl
  have hreg := proposition_2_2 (hv v) {x, z} {x, y, z}
    (Finset.insert_subset_insert x (Finset.subset_insert y {z})) x (Finset.mem_insert_self x {z})
  have ez : Real.exp (v z / lam₂) ^ (lam₂ / lam₁) = R := by
    rw [vz, ← Real.exp_mul]
    have : lam₁ * Real.log R / lam₂ * (lam₂ / lam₁) = Real.log R := by field_simp
    rw [this, Real.exp_log hR]
  rw [nestedLogit_three h hz hxy, nestedLogit_pair hz, ez, vx, vy, zero_div, Real.exp_zero,
    Real.one_rpow, one_add_one_eq_two, hq', one_mul] at hreg
  change q / (2 * q + R) ≤ 1 / (1 + R) at hreg
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at hreg
  nlinarith

/-- The numbers of elements of `A` in the nests `{0, 1}` and `{2}`. -/
def nestCount (A : Finset (Fin 3)) (i : Fin 2) : ℕ :=
  (A.filter fun x => (![0, 0, 1] : Fin 3 → Fin 2) x = i).card

/-- **Footnote 5 is false for a single utility function** (Strzalecki, p. 35): with the nests
`{0, 1}` and `{2}` and `v = 0`, the nested logit model with `lam₁ = 1 < 2 = lam₂` has a random
utility representation. -/
theorem footnote_5_printed_false :
    HasRU (nestedLogit (![0, 0, 1] : Fin 3 → Fin 2) 1 2 fun _ => 0) := by
  let n : Fin 3 → Fin 2 := ![0, 0, 1]
  have hS : ∀ A i, nestSum n 2 (fun _ => 0) A i = nestCount A i := fun A i => by
    simp only [nestSum, zero_div, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hD : ∀ A, nestedSum n 1 2 (fun _ => 0) A =
      ((∑ i ∈ A.image n, nestCount A i ^ 2 : ℕ) : ℝ) := fun A => by
    simp only [nestedSum, hS, div_one, Nat.cast_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun i _ => Real.rpow_natCast _ 2
  have hP : ∀ A x, x ∈ A → (nestedLogit n 1 2 fun _ => 0).P A x =
      (nestCount A (n x) : ℝ) / ((∑ i ∈ A.image n, nestCount A i ^ 2 : ℕ) : ℝ) := fun A x hx => by
    rw [nestedLogit_apply n 1 2 _ hx, nestedProb_eq n 1 2 _ hx, hS, hD, zero_div, Real.exp_zero,
      one_mul, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  refine (claim_2_2_three (by simp) _).2 fun A B hAB x hx => ?_
  have hpos : ∀ A : Finset (Fin 3), x ∈ A →
      (0 : ℝ) < ((∑ i ∈ A.image n, nestCount A i ^ 2 : ℕ) : ℝ) := fun A hx =>
    hD A ▸ nestedSum_pos n 1 2 (fun _ => 0) ⟨x, hx⟩
  rw [hP A x hx, hP B x (hAB hx), div_le_div_iff₀ (hpos B (hAB hx)) (hpos A hx)]
  have key : ∀ A B : Finset (Fin 3), A ⊆ B → ∀ x ∈ A,
      nestCount B ((![0, 0, 1] : Fin 3 → Fin 2) x) *
          ∑ i ∈ A.image (![0, 0, 1] : Fin 3 → Fin 2), nestCount A i ^ 2 ≤
        nestCount A ((![0, 0, 1] : Fin 3 → Fin 2) x) *
          ∑ i ∈ B.image (![0, 0, 1] : Fin 3 → Fin 2), nestCount B i ^ 2 := by
    decide +kernel
  exact_mod_cast key A B hAB x hx

/-! ### Correlation of the shocks -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The shocks are independent across nests** (Strzalecki, p. 35): the joint distribution function
on a menu is the product of the distribution functions on its nests. -/
theorem claim_3_4_independent_across {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (A : Finset X) (e : X → ℝ) :
    P.real {ω | ∀ x ∈ A, ε ω x ≤ e x} =
      ∏ i ∈ A.image n, P.real {ω | ∀ x ∈ nest n A i, ε ω x ≤ e x} := by
  rw [h A e, nestedSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h1 : (nest n A i).image n = {i} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨(nest_nonempty hi).image n, fun j hj => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    exact (mem_nest.1 hx).2
  have h2 : nest n (nest n A i) i = nest n A i :=
    Finset.filter_true_of_mem fun x hx => (mem_nest.1 hx).2
  rw [h (nest n A i) e, nestedSum, h1, Finset.sum_singleton, nestSum, nestSum, h2]

/-- Strict subadditivity of `t ↦ t^θ` for `θ < 1`. -/
theorem add_rpow_lt {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ : θ < 1) :
    (p + q) ^ θ < p ^ θ + q ^ θ := by
  have h1 : (p + q) ^ (θ - 1) < p ^ (θ - 1) :=
    Real.rpow_lt_rpow_of_neg hp (by linarith) (by linarith)
  have h2 : (p + q) ^ (θ - 1) < q ^ (θ - 1) :=
    Real.rpow_lt_rpow_of_neg hq (by linarith) (by linarith)
  have h3 : ∀ {r : ℝ}, 0 < r → r ^ θ = r * r ^ (θ - 1) := fun hr => by
    rw [Real.rpow_sub_one hr.ne', mul_div_cancel₀ _ hr.ne']
  rw [h3 (add_pos hp hq), h3 hp, h3 hq, add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left h1 hp) (mul_lt_mul_of_pos_left h2 hq)

/-- **The shocks are positively correlated within a nest** (Strzalecki, p. 35), if
`0 < lam₂ < lam₁`: for all `a` and `b` the event `ε(x) ≤ a, ε(y) ≤ b` has a higher probability than
under independence. -/
theorem claim_3_4_correlated_within {P : Measure Ω} {ε : Ω → X → ℝ} {n : X → I} {lam₁ lam₂ : ℝ}
    (h : IsNestedShock P ε n lam₁ lam₂) (h2 : 0 < lam₂) (h12 : lam₂ < lam₁) {x y : X}
    (hxy : x ≠ y) (hn : n x = n y) (a b : ℝ) :
    P.real {ω | ε ω x ≤ a} * P.real {ω | ε ω y ≤ b} < P.real {ω | ε ω x ≤ a ∧ ε ω y ≤ b} := by
  classical
  let e : X → ℝ := fun w => if w = x then a else b
  have ex : e x = a := ite_eq_left rfl
  have ey : e y = b := ite_eq_right hxy.symm
  have hone : ∀ w, P.real {ω | ε ω w ≤ e w} =
      Real.exp (-Real.exp (-e w / lam₂) ^ (lam₂ / lam₁)) := fun w => by
    have h1 := h {w} e
    have h3 : nest n {w} (n w) = {w} := by simp [nest, Finset.filter_singleton]
    simpa only [Finset.mem_singleton, forall_eq, nestedSum, Finset.image_singleton,
      Finset.sum_singleton, nestSum, h3] using h1
  have htwo : P.real {ω | ε ω x ≤ e x ∧ ε ω y ≤ e y} =
      Real.exp (-(Real.exp (-e x / lam₂) + Real.exp (-e y / lam₂)) ^ (lam₂ / lam₁)) := by
    have h1 := h {x, y} e
    have h3 : nest n {x, y} (n x) = {x, y} := by
      simp [nest, Finset.filter_insert, Finset.filter_singleton, ← hn]
    have h4 : ({x, y} : Finset X).image n = {n x} := by
      rw [Finset.image_insert, Finset.image_singleton, ← hn, Finset.pair_eq_singleton]
    simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, nestedSum, h4,
      Finset.sum_singleton, nestSum, h3, Finset.sum_pair hxy] using h1
  rw [← ex, ← ey, hone, hone, htwo, ← Real.exp_add]
  refine Real.exp_lt_exp.2 ?_
  have h5 := add_rpow_lt (Real.exp_pos (-e x / lam₂)) (Real.exp_pos (-e y / lam₂))
    ((div_lt_one (h2.trans h12)).2 h12)
  linarith

/-! ### The bus example -/

/-- **The bus example with nested logit** (Strzalecki, p. 35): with `v = 0`, the train `0` in its
own nest and the two buses `1`, `2` in the other nest, all choices from pairs are fifty-fifty, and
the train has the share `1 / (1 + 2^{lam₂/lam₁})` when all three alternatives are available. -/
theorem claim_3_4_buses (lam₁ lam₂ : ℝ) :
    let ρ := nestedLogit (![1, 0, 0] : Fin 3 → Fin 2) lam₁ lam₂ fun _ => 0
    ρ.P {0, 1} 0 = 1 / 2 ∧ ρ.P {0, 2} 0 = 1 / 2 ∧ ρ.P {1, 2} 1 = 1 / 2 ∧
      ρ.P {0, 1, 2} 0 = 1 / (1 + 2 ^ (lam₂ / lam₁)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nestedLogit_pair (by decide), zero_div, Real.exp_zero, Real.one_rpow]
    norm_num
  · rw [nestedLogit_pair (by decide), zero_div, Real.exp_zero, Real.one_rpow]
    norm_num
  · rw [nestedLogit_same (by decide) (by decide), zero_div, Real.exp_zero]
    norm_num
  · rw [show ({0, 1, 2} : Finset (Fin 3)) = {1, 2, 0} by decide,
      nestedLogit_three_other (by decide) (by decide) (by decide), zero_div, Real.exp_zero,
      Real.one_rpow, one_add_one_eq_two, add_comm]

/-- **The share of the train tends to `1/2` as the noise inside the nest vanishes.** -/
theorem claim_3_4_buses_limit (lam₁ : ℝ) :
    Tendsto (fun lam₂ => (nestedLogit (![1, 0, 0] : Fin 3 → Fin 2) lam₁ lam₂ fun _ => 0).P
      {0, 1, 2} 0) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  simp only [(claim_3_4_buses lam₁ _).2.2.2]
  have h : Continuous fun lam₂ : ℝ => 1 / (1 + (2 : ℝ) ^ (lam₂ / lam₁)) := by
    refine continuous_const.div (continuous_const.add ((Real.continuous_const_rpow two_ne_zero).comp
      (continuous_id.div_const lam₁))) fun t => ?_
    have := Real.rpow_pos_of_pos two_pos (t / lam₁)
    positivity
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [zero_div, Real.rpow_zero, one_add_one_eq_two] at h1
  exact h1

/-- **Nested logit need not be an i.i.d. model** (Strzalecki, Figure 3.2, p. 36): with
`lam₁ ≠ lam₂` the model of the bus example is not an i.i.d. additive random utility model, hence
not logit. -/
theorem claim_3_4_not_iid {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h : lam₂ ≠ lam₁) :
    ¬ HasIIDARU (nestedLogit (![1, 0, 0] : Fin 3 → Fin 2) lam₁ lam₂ fun _ => 0) := fun hi => by
  obtain ⟨h01, h02, -, h3⟩ := claim_3_4_buses lam₁ lam₂
  have h4 := (example_3_11 hi (t := 0) (bb := 1) (rb := 2) (by decide) (by decide) (by decide)
    h01 h02).2.2
  rw [h3] at h4
  have h5 := Real.rpow_pos_of_pos two_pos (lam₂ / lam₁)
  rw [div_eq_div_iff (by linarith) (by norm_num)] at h4
  have h6 : (2 : ℝ) ^ (lam₂ / lam₁) = 2 ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  have h7 := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h6
  exact h ((div_eq_one_iff_eq h1.ne').1 h7)

end Strzalecki.LogitMixtures
