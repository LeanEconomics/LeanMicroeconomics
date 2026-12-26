/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Matrix.Mul
import KrishnaFoundations.Basic

/-!
# Two values of one multidimensional signal

Krishna, *Auction Theory*, §18.2.1, pp. 262-263: the calculus behind Proposition 18.3. A signal is a
vector in `ℝ^L`; the signals of the other buyers are fixed.

* `HasSignalGradient f a x`: the function `f` of the signal is differentiable at `x`, and `a` is the
  vector of its partial derivatives.
* `exists_direction`: unless `a = 0` or `b = c a` with `c ≤ 1`, there is a direction in which both
  functions increase, and the one with the gradient `b` faster.
* `gradient_weak_iff`, `gradient_strict_iff`: the weak and the strict form of (18.4), required for
  all directions, in terms of the gradients.
* `exists_reversal`: Figure 18.3. If the values of all rivals who tie with buyer `i` increase faster
  in some direction in which `i`'s value increases, then there are signals `y` and `z` near `x`
  such that `i` has the only highest value at `y` and not a highest value at `z`, but `i`'s value is
  higher at `z`.
-/

namespace Krishna.MultipleInterdependent

variable {L : ℕ}

/-- The linear form `t ↦ a · t`. -/
noncomputable def gradientForm (a : Fin L → ℝ) : (Fin L → ℝ) →L[ℝ] ℝ :=
  ∑ l, a l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ) l

theorem gradientForm_apply (a t : Fin L → ℝ) : gradientForm a t = a ⬝ᵥ t := by
  simp [gradientForm, dotProduct]

/-- `f` is differentiable at `x`, and `a` is its gradient, the vector of the partial derivatives. -/
def HasSignalGradient (f : (Fin L → ℝ) → ℝ) (a x : Fin L → ℝ) : Prop :=
  HasFDerivAt f (gradientForm a) x

/-- The components of the gradient are the partial derivatives. -/
theorem HasSignalGradient.partial_deriv {f : (Fin L → ℝ) → ℝ} {a x : Fin L → ℝ}
    (h : HasSignalGradient f a x) (l : Fin L) :
    HasDerivAt (fun s => f (Function.update x l s)) (a l) (x l) := by
  have h1 := hasDerivAt_update x l (x l)
  have h2 : HasFDerivAt f (gradientForm a) (Function.update x l (x l)) := by
    rwa [Function.update_eq_self]
  have h3 := h2.comp_hasDerivAt (x l) h1
  have h4 : gradientForm a (Pi.single l 1) = a l := by
    rw [gradientForm_apply, dotProduct_single_one]
  rwa [h4] at h3

/-! ### Directions -/

/-- If `a ≠ 0` and `b` is not a multiple `c a` with `c ≤ 1`, there is a direction `t` with
`0 < a · t < b · t`. -/
theorem exists_direction {a b : Fin L → ℝ} (h0 : a ≠ 0) (h : ∀ c : ℝ, c ≤ 1 → b ≠ c • a) :
    ∃ t : Fin L → ℝ, 0 < a ⬝ᵥ t ∧ a ⬝ᵥ t < b ⬝ᵥ t := by
  -- a direction with `a · t₀ = 1`
  have hpos : 0 < a ⬝ᵥ a := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)) fun h1 => h0 ?_
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (a i)).1 h1.symm i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this
  obtain ⟨t₀, h1⟩ : ∃ t₀ : Fin L → ℝ, a ⬝ᵥ t₀ = 1 :=
    ⟨(a ⬝ᵥ a)⁻¹ • a, by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩
  set c := b ⬝ᵥ t₀ with hc
  by_cases hpar : b = c • a
  · refine ⟨t₀, by rw [h1]; exact one_pos, ?_⟩
    rw [h1]
    by_contra hle
    exact h c (not_lt.1 hle) hpar
  · -- a direction orthogonal to `a` but not to `b`
    obtain ⟨l, hl⟩ : ∃ l, b l ≠ (c • a) l := by
      by_contra hn
      push Not at hn
      exact hpar (funext hn)
    set n : Fin L → ℝ := Pi.single l 1 - a l • t₀ with hn
    have hna : a ⬝ᵥ n = 0 := by
      rw [hn, dotProduct_sub, dotProduct_single_one, dotProduct_smul, h1]; simp
    have hnb : b ⬝ᵥ n ≠ 0 := by
      rw [hn, dotProduct_sub, dotProduct_single_one, dotProduct_smul, ← hc, sub_ne_zero]
      simpa [mul_comm] using hl
    refine ⟨t₀ + ((2 - c) / (b ⬝ᵥ n)) • n, ?_, ?_⟩
    · rw [dotProduct_add, dotProduct_smul, hna, h1]; simp
    · rw [dotProduct_add, dotProduct_smul, hna, h1, dotProduct_add, dotProduct_smul, ← hc,
        smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hnb]
      norm_num

/-- **The weak form of (18.4)** (Krishna, p. 263): `a · t ≥ b · t` for all directions `t` with
`a · t > 0` if and only if `a = 0` or `b = c a` with `c ≤ 1`. -/
theorem gradient_weak_iff (a b : Fin L → ℝ) :
    (∀ t, 0 < a ⬝ᵥ t → b ⬝ᵥ t ≤ a ⬝ᵥ t) ↔ a = 0 ∨ ∃ c : ℝ, c ≤ 1 ∧ b = c • a := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨t, h1, h2⟩ := exists_direction hn.1 hn.2
    exact absurd (h t h1) (not_le.2 h2)
  · rintro (rfl | ⟨c, hc, rfl⟩) t ht
    · simp at ht
    · rw [smul_dotProduct, smul_eq_mul]
      nlinarith

/-- **The strict form of (18.4)** (Krishna, p. 263): `a · t > b · t` for all directions `t` with
`a · t > 0` if and only if `a = 0` or `b = c a` with `c < 1`. -/
theorem gradient_strict_iff (a b : Fin L → ℝ) :
    (∀ t, 0 < a ⬝ᵥ t → b ⬝ᵥ t < a ⬝ᵥ t) ↔ a = 0 ∨ ∃ c : ℝ, c < 1 ∧ b = c • a := by
  constructor
  · intro h
    rcases (gradient_weak_iff a b).1 fun t ht => (h t ht).le with h0 | ⟨c, hc, hb⟩
    · exact Or.inl h0
    · by_cases ha : a = 0
      · exact Or.inl ha
      · refine Or.inr ⟨c, lt_of_le_of_ne hc fun h1 => ?_, hb⟩
        have hpos : 0 < a ⬝ᵥ a := by
          refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)) fun h2 =>
            ha ?_
          funext i
          exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
            fun i _ => mul_self_nonneg (a i)).1 h2.symm i (Finset.mem_univ i))
        have := h a hpos
        rw [hb, h1, one_smul] at this
        exact lt_irrefl _ this
  · rintro (rfl | ⟨c, hc, rfl⟩) t ht
    · simp at ht
    · rw [smul_dotProduct, smul_eq_mul]
      nlinarith

/-! ### Signals near a tie -/

/-- A function increases in a direction in which its gradient is positive, and decreases in the
opposite direction. -/
theorem HasSignalGradient.increases {f : (Fin L → ℝ) → ℝ} {a x : Fin L → ℝ}
    (h : HasSignalGradient f a x) {t : Fin L → ℝ} (ht : 0 < a ⬝ᵥ t) :
    ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0), f x < f (x + e • t) ∧ f (x - e • t) < f x := by
  have h1 : HasDerivAt (fun e : ℝ => x + e • t) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add x
  have h2 : HasDerivAt (fun e : ℝ => f (x + e • t)) (a ⬝ᵥ t) 0 := by
    have h3 : HasFDerivAt f (gradientForm a) (x + (0 : ℝ) • t) := by
      rw [zero_smul, add_zero]
      exact h
    have := h3.comp_hasDerivAt 0 h1
    rwa [gradientForm_apply] at this
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually_const_lt ht
  rw [eventually_nhdsWithin_iff] at h3
  have h4 : ∀ᶠ e : ℝ in nhds 0, -e ∈ ({0}ᶜ : Set ℝ) →
      0 < slope (fun e : ℝ => f (x + e • t)) 0 (-e) := by
    have hneg : Filter.Tendsto (fun e : ℝ => -e) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact hneg.eventually h3
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h3, h4] with e he he' hpos
  have hpos : 0 < e := hpos
  constructor
  · have := he hpos.ne'
    rw [slope_def_field] at this
    simp only [zero_smul, add_zero, sub_zero] at this
    have h5 := (div_pos_iff_of_pos_right hpos).1 this
    linarith
  · have := he' (neg_ne_zero.2 hpos.ne')
    rw [slope_def_field] at this
    simp only [zero_smul, add_zero, sub_zero, neg_smul, ← sub_eq_add_neg] at this
    rcases div_pos_iff.1 this with h5 | h5 <;> linarith

/-- **Figure 18.3** (Krishna, p. 262), for any number of rivals. `f` is the value of buyer `i` as a
function of the own signal, and `g k` are the values of the others. At `x` some of them, those in
`T`, tie with `i`; the others are lower and continuous. If in the direction `t` the value of `i`
increases, and those of all `k ∈ T` increase faster, then every neighbourhood `D` of `x` contains
signals `y` and `z` such that `i` has the only highest value at `y`, does not have a highest value
at `z`, and yet values the object more at `z`. -/
theorem exists_reversal {κ : Type*} [Finite κ] {f : (Fin L → ℝ) → ℝ} {g : κ → (Fin L → ℝ) → ℝ}
    {a x : Fin L → ℝ} {b : κ → Fin L → ℝ} {T : Set κ} (hT : T.Nonempty)
    (hf : HasSignalGradient f a x) (hg : ∀ k ∈ T, HasSignalGradient (g k) (b k) x ∧ g k x = f x)
    (hlow : ∀ k, k ∉ T → ContinuousAt (g k) x ∧ g k x < f x) {t : Fin L → ℝ}
    (ht : 0 < a ⬝ᵥ t) (ht' : ∀ k ∈ T, a ⬝ᵥ t < b k ⬝ᵥ t) {D : Set (Fin L → ℝ)}
    (hD : D ∈ nhds x) :
    ∃ y ∈ D, ∃ z ∈ D, (∀ k, g k y < f y) ∧ (∃ k, f z < g k z) ∧ f y < f z := by
  have hline : Filter.Tendsto (fun e : ℝ => x + e • t) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun e : ℝ => x + e • t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hline' : Filter.Tendsto (fun e : ℝ => x - e • t) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun e : ℝ => x - e • t := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hall : ∀ k, ∀ᶠ e : ℝ in nhdsWithin 0 (Set.Ioi 0),
      g k (x - e • t) < f (x - e • t) ∧ (k ∈ T → f (x + e • t) < g k (x + e • t)) := by
    intro k
    by_cases hk : k ∈ T
    · have hd : HasSignalGradient (fun w => g k w - f w) (b k - a) x := by
        refine ((hg k hk).1.fun_sub hf).congr_fderiv ?_
        ext w
        simp [gradientForm_apply, sub_dotProduct]
      have h1 := hd.increases (t := t) (by rw [sub_dotProduct]; exact sub_pos.2 (ht' k hk))
      filter_upwards [h1] with e he
      rw [(hg k hk).2, sub_self] at he
      exact ⟨sub_neg.1 he.2, fun _ => sub_pos.1 he.1⟩
    · have h1 := (hlow k hk).1.eventually_lt hf.continuousAt (hlow k hk).2
      filter_upwards [hline'.eventually h1] with e he
      exact ⟨he, fun h => absurd h hk⟩
  obtain ⟨e, h1, h2, h3, h4⟩ := ((hf.increases ht).and ((hline.eventually hD).and
    ((hline'.eventually hD).and (Filter.eventually_all.2 hall)))).exists
  obtain ⟨k, hk⟩ := hT
  exact ⟨x - e • t, h3, x + e • t, h2, fun k => (h4 k).1, ⟨k, (h4 k).2 hk⟩, h1.2.trans h1.1⟩

end Krishna.MultipleInterdependent
