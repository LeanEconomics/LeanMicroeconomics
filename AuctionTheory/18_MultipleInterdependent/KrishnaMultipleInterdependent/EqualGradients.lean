/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import KrishnaMultipleInterdependent.GradientCondition

/-!
# Equal gradients are not necessary for efficiency

Krishna, *Auction Theory*, §18.2.1, pp. 262-263. As printed, Proposition 18.3 says that an efficient
direct mechanism with truth-telling as an ex post equilibrium exists only if the gradients of `v^i`
and `v^j` with respect to `x^i` are *equal* wherever `v^i` and `v^j` are equal and maximal.

* `proposition_18_3_printed_false`: two buyers with two-dimensional signals in the unit square and
  the values `v^1 = s_1 + s_2 / 2`, `v^2 = s_1 / 2 + s_2`, where `s_i` is the mean of the two
  signals of buyer `i`. An efficient direct mechanism exists, but at every tie the gradients with
  respect to `x^1` are `(1/2, 1/2)` and `(1/4, 1/4)`.
* `claim_18_three_way_tie`: if three buyers tie, the gradients need not even be parallel. So the
  corrected proposition cannot be extended to such ties.
* `equation_18_4_printed_false`: the strict inequality in (18.4) is not necessary either; with pure
  common values it fails, although always giving the object to buyer 1 is efficient.
* `claim_18_equal_gradients_strict`: the two printed conditions, equal gradients and the strict
  inequality (18.4), exclude each other.
-/

namespace Krishna.MultipleInterdependent

open Krishna.Foundations Krishna.MechanismDesign Krishna.EnglishEfficiency
open Krishna.InterdependentMechanisms

/-- The unit square `[0, 1]²` of signals for every buyer. -/
abbrev unitSquare {ι : Type*} (_ : ι) : Set (Fin 2 → ℝ) := Set.Icc 0 1

/-- The profile in which every signal is `1/2`. -/
noncomputable def centre {ι : Type*} (i : ι) : unitSquare i :=
  ⟨fun _ => 1 / 2, fun _ => by simp, fun _ => by simp; norm_num⟩

/-- The centre is an interior signal. -/
theorem centre_interior {ι : Type*} (i : ι) :
    unitSquare i ∈ nhds ((centre i : unitSquare i) : Fin 2 → ℝ) := by
  have h : Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) ∈
      nhds ((centre i : unitSquare i) : Fin 2 → ℝ) :=
    set_pi_mem_nhds Set.finite_univ fun _ _ => Icc_mem_nhds (by simp [centre]) (by
      simp only [centre]; norm_num)
  rwa [Set.pi_univ_Icc] at h

/-- The gradient of an affine function `z ↦ a · z + c`. -/
theorem hasSignalGradient_affine {L : ℕ} (a x : Fin L → ℝ) (c : ℝ) :
    HasSignalGradient (fun z => a ⬝ᵥ z + c) a x := by
  have h := ((gradientForm a).hasFDerivAt (x := x)).add_const c
  have he : (fun z => a ⬝ᵥ z + c) = fun z => gradientForm a z + c :=
    funext fun z => by rw [gradientForm_apply]
  rw [he]
  exact h

/-- The mean of the two signals of a buyer. -/
noncomputable def meanSignal (z : Fin 2 → ℝ) : ℝ := (z 0 + z 1) / 2

/-- The values `v^1 = s_1 + s_2 / 2` and `v^2 = s_1 / 2 + s_2`, where `s_i` is the mean of the
signals `x_1^i` and `x_2^i`. -/
noncomputable def meanValue (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) : ℝ :=
  if i = 0 then meanSignal (x 0) + 1 / 2 * meanSignal (x 1)
  else 1 / 2 * meanSignal (x 0) + meanSignal (x 1)

/-- The mean of two signals in `[0, 1]` as a signal of the one-dimensional model. -/
noncomputable def meanStatistic (i : Fin 2) (z : unitSquare i) :
    SignalOf (symmetricLinear (1 / 2) (by norm_num)) i :=
  ⟨meanSignal z, by
    have h0 := z.2.1 0
    have h1 := z.2.1 1
    have h2 := z.2.2 0
    have h3 := z.2.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h2 h3
    constructor
    · unfold meanSignal; linarith
    · change meanSignal z ≤ 1
      unfold meanSignal; linarith⟩

/-- **Proposition 18.3, as printed, is false** (Krishna, pp. 262-263). In the example there are two
buyers with two-dimensional signals in the unit square, and all signals have a positive effect on
all values. There is a direct mechanism in which truth-telling is an efficient ex post equilibrium.
At the interior signals `x` the two values are equal, but the gradients with respect to the signal
of buyer 1 are different: `(1/2, 1/2)` for `v^1` and `(1/4, 1/4)` for `v^2`. -/
theorem proposition_18_3_printed_false :
    ∃ (v : Fin 2 → (∀ j : Fin 2, unitSquare j) → ℝ) (Γ : Mechanism fun j : Fin 2 => unitSquare j),
      IsExPostEq Γ v (truthful _) ∧ EfficientRule v Γ.alloc ∧
      ∃ x : ∀ j : Fin 2, unitSquare j, (∀ j, unitSquare j ∈ nhds (x j : Fin 2 → ℝ)) ∧
        v 0 x = v 1 x ∧ OwnGradient (v 0) 0 x (fun _ => 1 / 2) ∧
          OwnGradient (v 1) 0 x (fun _ => 1 / 4) := by
  obtain ⟨h1, h2⟩ := claim_18_statistic
    (symmetricLinear_singleCrossing (1 / 2) (by norm_num) (by norm_num))
    (X := fun j : Fin 2 => unitSquare j) meanStatistic
  have hv : (fun (i : Fin 2) (x : ∀ j : Fin 2, unitSquare j) =>
      valueOf (symmetricLinear (1 / 2) (by norm_num)) i (playAt meanStatistic x)) = meanValue := by
    funext i x
    fin_cases i
    · exact (symmetricLinear_v (1 / 2) _ _).1
    · exact (symmetricLinear_v (1 / 2) _ _).2
  rw [hv] at h1 h2
  refine ⟨meanValue, _, h1, h2, fun j => centre j, fun j => centre_interior j, ?_, ?_, ?_⟩
  · simp only [meanValue, meanSignal, centre, one_ne_zero, ↓reduceIte]; ring
  · refine ⟨fun z => (fun _ => 1 / 2) ⬝ᵥ z + 1 / 4, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp only [meanValue, meanSignal, centre, dotProduct, Fin.sum_univ_two, ↓reduceIte,
      Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    ring
  · refine ⟨fun z => (fun _ => 1 / 4) ⬝ᵥ z + 1 / 2, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp only [meanValue, meanSignal, centre, dotProduct, Fin.sum_univ_two, ↓reduceIte,
      Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    ring

/-! ### Ties of three buyers -/

/-- Three buyers whose values depend on the signals of buyer 1 only: `v^1 = (x_1^1 + x_2^1)/2`,
`v^2 = x_1^1` and `v^3 = x_2^1`. -/
noncomputable def middleValue (i : Fin 3) (x : ∀ j : Fin 3, unitSquare j) : ℝ :=
  if i = 0 then meanSignal (x 0) else if i = 1 then (x 0 : Fin 2 → ℝ) 0 else (x 0 : Fin 2 → ℝ) 1

open Classical in
/-- The object goes to buyer 2 if `x_1^1 ≥ x_2^1` and to buyer 3 otherwise, for free. -/
noncomputable def middleMechanism : Mechanism fun j : Fin 3 => unitSquare j where
  alloc r i := if i = (if (r 0 : Fin 2 → ℝ) 1 ≤ (r 0 : Fin 2 → ℝ) 0 then 1 else 2) then 1 else 0
  pay _ _ := 0

/-- **Three-way ties** (Krishna, pp. 262-263). In this example truth-telling is an efficient ex post
equilibrium, and at the interior signals `x` the values of all three buyers are equal. But the
gradients with respect to the signal of buyer 1 are `(1/2, 1/2)` for `v^1`, `(1, 0)` for `v^2` and
`(0, 1)` for `v^3`. The first two are linearly independent. Buyer 1 is never the only buyer with the
highest value, so no signal needs to make him win. -/
theorem claim_18_three_way_tie :
    IsExPostEq middleMechanism middleValue (truthful _) ∧
      EfficientRule middleValue middleMechanism.alloc ∧
      (∀ i, middleValue i (fun j => centre j) = 1 / 2) ∧
      OwnGradient (middleValue 0) 0 (fun j => centre j) (fun _ => 1 / 2) ∧
        OwnGradient (middleValue 1) 0 (fun j => centre j) ![1, 0] ∧
        OwnGradient (middleValue 2) 0 (fun j => centre j) ![0, 1] ∧
        LinearIndependent ℝ ![(fun _ => 1 / 2 : Fin 2 → ℝ), ![1, 0]] := by
  refine ⟨fun x i b => ?_, fun x => ⟨⟨fun i => ?_, ?_⟩, fun i hi k => ?_⟩, fun i => ?_, ?_, ?_,
    ?_, ?_⟩
  · -- buyer 1 never wins, and the reports of the others are ignored
    rw [playAt_truthful]
    simp only [outcomePayoff, middleMechanism, sub_zero]
    by_cases hi : i = 0
    · subst hi
      have h : ∀ p : Prop, ∀ [Decidable p], ¬ ((0 : Fin 3) = if p then 1 else 2) := by
        intro p _
        split_ifs <;> decide
      simp only [h, ↓reduceIte, zero_mul, le_refl]
    · rw [Function.update_of_ne (Ne.symm hi)]
  · simp only [middleMechanism]; split_ifs <;> norm_num
  · simp [middleMechanism]
  · have hi' : i = if (x 0 : Fin 2 → ℝ) 1 ≤ (x 0 : Fin 2 → ℝ) 0 then 1 else 2 := by
      by_contra hne
      simp [middleMechanism, hne] at hi
    by_cases h : (x 0 : Fin 2 → ℝ) 1 ≤ (x 0 : Fin 2 → ℝ) 0
    · simp only [h, ↓reduceIte] at hi'
      subst hi'
      fin_cases k <;> simp [middleValue, meanSignal] <;> linarith
    · simp only [h, ↓reduceIte] at hi'
      subst hi'
      fin_cases k <;> simp [middleValue, meanSignal] <;> linarith
  · fin_cases i <;> simp [middleValue, meanSignal, centre]
  · refine ⟨fun z => (fun _ => 1 / 2) ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [middleValue, meanSignal, dotProduct, Fin.sum_univ_two]
    ring
  · refine ⟨fun z => ![1, 0] ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [middleValue, dotProduct, Fin.sum_univ_two]
  · refine ⟨fun z => ![0, 1] ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [middleValue, dotProduct, Fin.sum_univ_two]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, Pi.zero_apply] at h0 h1
    constructor <;> linarith

/-! ### The strict inequality (18.4) -/

/-- **(18.4), as printed, is false** (Krishna, p. 263): "monotonicity now requires that for any such
`t_i`, `∇v^i · t_i > ∇v^j · t_i`". In the example the two buyers have the pure common value
`meanSignal (x 0)`. Buyer 1 always gets the object for free, which is efficient and an ex post
equilibrium. In the direction `t = (1, 1)` both values increase at the same rate. Only the weak
inequality is necessary, see `equation_18_4`. -/
theorem equation_18_4_printed_false :
    ∃ (v : Fin 2 → (∀ j : Fin 2, unitSquare j) → ℝ) (Γ : Mechanism fun j : Fin 2 => unitSquare j),
      IsExPostEq Γ v (truthful _) ∧ EfficientRule v Γ.alloc ∧
      ∃ x : ∀ j : Fin 2, unitSquare j, (∀ j, unitSquare j ∈ nhds (x j : Fin 2 → ℝ)) ∧
        v 0 x = v 1 x ∧ ∃ a b t : Fin 2 → ℝ, OwnGradient (v 0) 0 x a ∧ OwnGradient (v 1) 0 x b ∧
          0 < a ⬝ᵥ t ∧ ¬ b ⬝ᵥ t < a ⬝ᵥ t := by
  have hg : OwnGradient (fun x : ∀ j : Fin 2, unitSquare j => meanSignal (x 0)) 0
      (fun j => centre j) (fun _ => 1 / 2) := by
    refine ⟨fun z => (fun _ => 1 / 2) ⬝ᵥ z + 0, fun z => ?_, hasSignalGradient_affine _ _ _⟩
    simp [meanSignal, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨fun _ x => meanSignal (x 0), ⟨fun _ i => if i = 0 then 1 else 0, fun _ _ => 0⟩,
    fun x i b => le_rfl, fun x => ⟨⟨fun i => ?_, by simp⟩, fun i _ k => le_rfl⟩, fun j => centre j,
    fun j => centre_interior j, rfl, _, _, fun _ => 1, hg, hg, ?_, lt_irrefl _⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp [dotProduct]

/-- **p. 263** (Krishna): the conclusion of Proposition 18.3 and the condition (18.4) that is said
to be equivalent to it contradict each other. If the gradients are equal and not zero, the strict
inequality (18.4) fails in some direction in which the own value increases. -/
theorem claim_18_equal_gradients_strict {L : ℕ} {a b : Fin L → ℝ} (h : a = b) (ha : a ≠ 0) :
    ∃ t, 0 < a ⬝ᵥ t ∧ ¬ b ⬝ᵥ t < a ⬝ᵥ t := by
  subst h
  by_contra hn
  push Not at hn
  rcases (gradient_strict_iff a a).1 hn with h1 | ⟨c, hc, h1⟩
  · exact ha h1
  · obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (funext hn)
    have h2 := congrFun h1 l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (1 - c) * a l = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact hl h4

end Krishna.MultipleInterdependent
