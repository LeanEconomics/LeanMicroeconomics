/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Shut-down with a continuum of two-dimensional types

Laffont and Martimort, Section 3.3.3 (p. 107). Types `θ = (θ₁, θ₂)` lie in a square `[lo, hi]²` and
their distribution has a bounded density: `μ A ≤ B · volume A`. The agent's utility is
`t - θ₁ q₁ - θ₂ q₂` and the principal's payoff `V(q₁, q₂) - t`.

* `ScreenTwo`: incentive compatible, individually rational mechanisms with nonnegative outputs.
* `cutTransfer`, `cutOutput`: all transfers are lowered by `e` and the types whose rent was below
  `e` are shut down.
* `claim_3_exclusion`: if the least efficient type `(hi, hi)` produces a positive amount of both
  goods, then for every small `e > 0` the modified mechanism is feasible and strictly better.
* `claim_3_exclusion_not_optimal`: so no such mechanism is optimal.

This is the argument of the book, with the loss bounded by a multiple of `e²` and the gain equal to
`e` up to terms of the order `e³`. The hypothesis on the least efficient type is needed for the
order `e²`: only then is the set of excluded types contained in a rectangle with both sides of order
`e`. The book concludes that shut-down of a set of types with positive measure is always optimal;
what the argument proves is that a mechanism in which the least efficient type produces both goods
is never optimal.
-/

namespace Incentives.ParticipationConstraints

open MeasureTheory

/-- The rent of a type under a mechanism `(t, q₁, q₂)`. -/
def rentTwo (t q₁ q₂ : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : ℝ := t θ - (θ.1 * q₁ θ + θ.2 * q₂ θ)

/-- The square of types. -/
def square (lo hi : ℝ) : Set (ℝ × ℝ) := Set.Icc lo hi ×ˢ Set.Icc lo hi

variable (μ : Measure (ℝ × ℝ)) (V : ℝ → ℝ → ℝ) (lo hi : ℝ) in
/-- **Section 3.3.3** (Laffont-Martimort, p. 107). Feasible mechanisms: measurable, nonnegative
outputs, incentive compatible and individually rational on the square, with an integrable payoff for
the principal. -/
structure ScreenTwo (t q₁ q₂ : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable t ∧ Measurable q₁ ∧ Measurable q₂
  nonneg : ∀ θ, 0 ≤ q₁ θ ∧ 0 ≤ q₂ θ
  ic : ∀ θ ∈ square lo hi, ∀ s ∈ square lo hi, t s - (θ.1 * q₁ s + θ.2 * q₂ s) ≤ rentTwo t q₁ q₂ θ
  ir : ∀ θ ∈ square lo hi, 0 ≤ rentTwo t q₁ q₂ θ
  integrable : Integrable (fun θ => V (q₁ θ) (q₂ θ) - t θ) μ

/-- Outputs after types with a rent below `e` have been shut down. -/
noncomputable def cutOutput (e : ℝ) (t q₁ q₂ q : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Set.indicator {θ | e ≤ rentTwo t q₁ q₂ θ} q

/-- Transfers lowered by `e`, and zero for the types that are shut down. -/
noncomputable def cutTransfer (e : ℝ) (t q₁ q₂ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Set.indicator {θ | e ≤ rentTwo t q₁ q₂ θ} fun θ => t θ - e

/-- **Shut-down of some types is profitable** (Laffont-Martimort, p. 107). Let the types be
distributed on the square with a density bounded by `B`, let no production have value 0, and let the
social surplus be bounded by `K`. If a feasible mechanism has positive outputs of both goods for the
least efficient type `(hi, hi)`, then for every sufficiently small `e > 0` lowering all transfers by
`e` and shutting down the types with a rent below `e` is feasible and strictly raises the
principal's expected payoff. -/
theorem claim_3_exclusion {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {V : ℝ → ℝ → ℝ}
    {lo hi B K : ℝ} (hlh : lo < hi) (hμ : ∀ᵐ θ ∂μ, θ ∈ square lo hi) (hB : 0 ≤ B)
    (hd : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal B * volume A) (hV : V 0 0 = 0)
    (hK : ∀ x y, 0 ≤ x → 0 ≤ y → V x y - lo * (x + y) ≤ K) {t q₁ q₂ : ℝ × ℝ → ℝ}
    (h : ScreenTwo μ V lo hi t q₁ q₂) (h1 : 0 < q₁ (hi, hi)) (h2 : 0 < q₂ (hi, hi)) :
    ∃ e₀, 0 < e₀ ∧ ∀ e, 0 < e → e < e₀ →
      ScreenTwo μ V lo hi (cutTransfer e t q₁ q₂) (cutOutput e t q₁ q₂ q₁)
        (cutOutput e t q₁ q₂ q₂) ∧
      ∫ θ, (V (q₁ θ) (q₂ θ) - t θ) ∂μ < ∫ θ, (V (cutOutput e t q₁ q₂ q₁ θ)
        (cutOutput e t q₁ q₂ q₂ θ) - cutTransfer e t q₁ q₂ θ) ∂μ := by
  classical
  set a := q₁ (hi, hi)
  set b := q₂ (hi, hi)
  have hK0 : 0 ≤ K := by have := hK 0 0 le_rfl le_rfl; rw [hV] at this; linarith
  have hab := mul_pos h1 h2
  have hden : 0 < (K + 1) * B + 1 := by positivity
  refine ⟨min 1 (a * b / ((K + 1) * B + 1)), lt_min one_pos (div_pos hab hden), fun e he hlt => ?_⟩
  have he1 : e < 1 := hlt.trans_le (min_le_left _ _)
  have he2 : e * ((K + 1) * B + 1) < a * b :=
    (lt_div_iff₀ hden).1 (hlt.trans_le (min_le_right _ _))
  have htop : (hi, hi) ∈ square lo hi := ⟨⟨hlh.le, le_rfl⟩, hlh.le, le_rfl⟩
  have hUm : Measurable (rentTwo t q₁ q₂) := by
    unfold rentTwo
    exact h.meas.1.sub ((measurable_fst.mul h.meas.2.1).add (measurable_snd.mul h.meas.2.2))
  have hE : MeasurableSet {θ | e ≤ rentTwo t q₁ q₂ θ} := measurableSet_le measurable_const hUm
  have cin : ∀ θ q, e ≤ rentTwo t q₁ q₂ θ → cutOutput e t q₁ q₂ q θ = q θ := fun θ q hθ =>
    Set.indicator_of_mem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ q
  have cout : ∀ θ q, ¬ e ≤ rentTwo t q₁ q₂ θ → cutOutput e t q₁ q₂ q θ = 0 := fun θ q hθ =>
    Set.indicator_of_notMem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ q
  have tin : ∀ θ, e ≤ rentTwo t q₁ q₂ θ → cutTransfer e t q₁ q₂ θ = t θ - e := fun θ hθ =>
    Set.indicator_of_mem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ _
  have tout : ∀ θ, ¬ e ≤ rentTwo t q₁ q₂ θ → cutTransfer e t q₁ q₂ θ = 0 := fun θ hθ =>
    Set.indicator_of_notMem (s := {θ | e ≤ rentTwo t q₁ q₂ θ}) hθ _
  have hnew : (fun θ => V (cutOutput e t q₁ q₂ q₁ θ) (cutOutput e t q₁ q₂ q₂ θ) -
      cutTransfer e t q₁ q₂ θ) = Set.indicator {θ | e ≤ rentTwo t q₁ q₂ θ}
        fun θ => V (q₁ θ) (q₂ θ) - t θ + e := by
    funext θ
    by_cases hθ : e ≤ rentTwo t q₁ q₂ θ
    · rw [cin _ _ hθ, cin _ _ hθ, tin _ hθ, Set.indicator_of_mem (by exact hθ)]; ring
    · rw [cout _ _ hθ, cout _ _ hθ, tout _ hθ, Set.indicator_of_notMem (by exact hθ), hV, sub_zero]
  have hint : Integrable (fun θ => V (cutOutput e t q₁ q₂ q₁ θ) (cutOutput e t q₁ q₂ q₂ θ) -
      cutTransfer e t q₁ q₂ θ) μ := by
    rw [hnew]; exact (h.integrable.add (integrable_const e)).indicator hE
  have rentnew : ∀ θ, rentTwo (cutTransfer e t q₁ q₂) (cutOutput e t q₁ q₂ q₁)
      (cutOutput e t q₁ q₂ q₂) θ = max 0 (rentTwo t q₁ q₂ θ - e) := by
    intro θ
    by_cases hθ : e ≤ rentTwo t q₁ q₂ θ
    · rw [max_eq_right (sub_nonneg.2 hθ)]
      change cutTransfer e t q₁ q₂ θ - _ = t θ - _ - e
      rw [cin _ _ hθ, cin _ _ hθ, tin _ hθ]; ring
    · rw [max_eq_left (by linarith)]
      change cutTransfer e t q₁ q₂ θ - _ = 0
      rw [cout _ _ hθ, cout _ _ hθ, tout _ hθ]; ring
  refine ⟨⟨⟨(h.meas.1.sub_const e).indicator hE, h.meas.2.1.indicator hE,
    h.meas.2.2.indicator hE⟩, fun θ => ?_, fun θ hθ s hs => ?_, fun θ _ => ?_, hint⟩, ?_⟩
  · exact ⟨Set.indicator_nonneg (fun θ _ => (h.nonneg θ).1) θ,
      Set.indicator_nonneg (fun θ _ => (h.nonneg θ).2) θ⟩
  · rw [rentnew]
    by_cases hs' : e ≤ rentTwo t q₁ q₂ s
    · rw [cin _ _ hs', cin _ _ hs', tin _ hs']
      have := h.ic θ hθ s hs
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [cout _ _ hs', cout _ _ hs', tout _ hs']
      exact le_trans (by linarith) (le_max_left _ _)
  · rw [rentnew]; exact le_max_left _ _
  · -- the excluded types lie in a small rectangle
    set R : Set (ℝ × ℝ) := Set.Icc (hi - e / a) hi ×ˢ Set.Icc (hi - e / b) hi with hR
    have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hRv : μ.real R ≤ B * (e / a * (e / b)) := by
      have hvol : volume R = ENNReal.ofReal (e / a * (e / b)) := by
        rw [hR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          sub_sub_cancel, sub_sub_cancel, ENNReal.ofReal_mul (by positivity)]
      have := hd R hRm
      rw [hvol, ← ENNReal.ofReal_mul hB] at this
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
    have hin : ∀ θ ∈ square lo hi, ¬ e ≤ rentTwo t q₁ q₂ θ → θ ∈ R := by
      rintro ⟨x, y⟩ hθ hlt'
      obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hθ
      have k1 := h.ic (x, y) ⟨⟨x1, x2⟩, y1, y2⟩ (hi, hi) htop
      have k2 := h.ir (hi, hi) htop
      unfold rentTwo at k2
      simp only at k1 k2 x1 x2 y1 y2
      have n1 := mul_nonneg (sub_nonneg.2 x2) h1.le
      have n2 := mul_nonneg (sub_nonneg.2 y2) h2.le
      change t (hi, hi) - (x * a + y * b) ≤ _ at k1
      change 0 ≤ t (hi, hi) - (hi * a + hi * b) at k2
      have m1 : (hi - x) * a ≤ e := by linarith
      have m2 : (hi - y) * b ≤ e := by linarith
      have m3 := (le_div_iff₀ h1).2 m1
      have m4 := (le_div_iff₀ h2).2 m2
      exact ⟨⟨by simp only; linarith, x2⟩, ⟨by simp only; linarith, y2⟩⟩
    have hpt : ∀ᵐ θ ∂μ, e - R.indicator (fun _ => K + e) θ ≤
        (V (cutOutput e t q₁ q₂ q₁ θ) (cutOutput e t q₁ q₂ q₂ θ) - cutTransfer e t q₁ q₂ θ) -
          (V (q₁ θ) (q₂ θ) - t θ) := by
      filter_upwards [hμ] with θ hθ
      have hKe : 0 ≤ K + e := by linarith
      by_cases hc : e ≤ rentTwo t q₁ q₂ θ
      · rw [cin _ _ hc, cin _ _ hc, tin _ hc]
        have : 0 ≤ R.indicator (fun _ => K + e) θ := Set.indicator_nonneg (fun _ _ => hKe) θ
        linarith
      · rw [cout _ _ hc, cout _ _ hc, tout _ hc, Set.indicator_of_mem (hin θ hθ hc), hV]
        obtain ⟨n1, n2⟩ := h.nonneg θ
        have k1 := h.ir θ hθ
        have k2 := hK _ _ n1 n2
        unfold rentTwo at k1
        have k3 := mul_le_mul_of_nonneg_right hθ.1.1 n1
        have k4 := mul_le_mul_of_nonneg_right hθ.2.1 n2
        linarith
    have hI := integral_mono_ae (((integrable_const e).sub
      ((integrable_const (K + e)).indicator hRm))) (hint.sub h.integrable) hpt
    simp only [Pi.sub_apply] at hI
    rw [integral_sub (integrable_const e) ((integrable_const (K + e)).indicator hRm),
      integral_sub hint h.integrable, integral_const, integral_indicator_const _ hRm] at hI
    simp only [probReal_univ, smul_eq_mul, one_mul] at hI
    have hfin : μ.real R * (K + e) < e := by
      have s1 : μ.real R * (K + e) ≤ B * (e / a * (e / b)) * (K + 1) :=
        mul_le_mul hRv (by linarith) (by linarith) (by positivity)
      have s2 : B * (e / a * (e / b)) * (K + 1) = e * (e * ((K + 1) * B) / (a * b)) := by
        field_simp
      have s3 : e * ((K + 1) * B) / (a * b) < 1 := by
        rw [div_lt_one hab]; linarith
      rw [s2] at s1
      exact s1.trans_lt (by simpa using mul_lt_mul_of_pos_left s3 he)
    linarith

/-- **"The shut-down of a subset of types is always optimal"** (Laffont-Martimort, p. 107), precise
form: a mechanism in which the least efficient type produces positive amounts of both goods is not
optimal among the feasible mechanisms. -/
theorem claim_3_exclusion_not_optimal {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {V : ℝ → ℝ → ℝ} {lo hi B K : ℝ} (hlh : lo < hi)
    (hμ : ∀ᵐ θ ∂μ, θ ∈ square lo hi) (hB : 0 ≤ B)
    (hd : ∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal B * volume A) (hV : V 0 0 = 0)
    (hK : ∀ x y, 0 ≤ x → 0 ≤ y → V x y - lo * (x + y) ≤ K) {t q₁ q₂ : ℝ × ℝ → ℝ}
    (h : ScreenTwo μ V lo hi t q₁ q₂)
    (hopt : ∀ t' q₁' q₂', ScreenTwo μ V lo hi t' q₁' q₂' →
      ∫ θ, (V (q₁' θ) (q₂' θ) - t' θ) ∂μ ≤ ∫ θ, (V (q₁ θ) (q₂ θ) - t θ) ∂μ) :
    q₁ (hi, hi) = 0 ∨ q₂ (hi, hi) = 0 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨n1, n2⟩ := h.nonneg (hi, hi)
  obtain ⟨e₀, he₀, H⟩ := claim_3_exclusion hlh hμ hB hd hV hK h
    (lt_of_le_of_ne n1 (Ne.symm hc.1)) (lt_of_le_of_ne n2 (Ne.symm hc.2))
  obtain ⟨h1, h2⟩ := H (e₀ / 2) (half_pos he₀) (half_lt_self he₀)
  exact absurd (hopt _ _ _ h1) (not_le.2 h2)

/-- Instance: types uniform on `[1, 2]²`, `V(q₁, q₂) = 100 q₁/(1 + q₁) + 100 q₂/(1 + q₂)`, and the
contract `q₁ = q₂ = 1`, `t = 4` for all types. All hypotheses of `claim_3_exclusion` hold, and the
principal's payoff is positive, so the gain from exclusion is not due to a loss-making mechanism. -/
theorem claim_3_exclusion_instance : ∃ (μ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure μ),
    let V : ℝ → ℝ → ℝ := fun x y => 100 * x / (1 + x) + 100 * y / (1 + y)
    (∀ᵐ θ ∂μ, θ ∈ square 1 2) ∧
    (∀ A, MeasurableSet A → μ A ≤ ENNReal.ofReal 1 * volume A) ∧ V 0 0 = 0 ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → V x y - 1 * (x + y) ≤ 200) ∧
    ScreenTwo μ V 1 2 (fun _ => 4) (fun _ => 1) (fun _ => 1) ∧
    0 < ∫ _ : ℝ × ℝ, (V 1 1 - 4) ∂μ := by
  have hsq : MeasurableSet (square 1 2) := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume (square 1 2) = 1 := by
    unfold square
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have hp : IsProbabilityMeasure (volume.restrict (square 1 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, hv]⟩
  have hbd : ∀ x : ℝ, 0 ≤ x → 100 * x / (1 + x) ≤ 100 := fun x hx => by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨volume.restrict (square 1 2), hp, ae_restrict_mem hsq, fun A _ => ?_, by norm_num,
    fun x y hx hy => ?_, ⟨⟨measurable_const, measurable_const, measurable_const⟩,
      fun _ => ⟨zero_le_one, zero_le_one⟩, fun θ _ s _ => ?_, fun θ hθ => ?_,
      integrable_const _⟩, ?_⟩
  · rw [ENNReal.ofReal_one, one_mul]; exact Measure.restrict_apply_le _ _
  · have := hbd x hx
    have := hbd y hy
    simp only; linarith
  · exact le_rfl
  · unfold rentTwo
    have := hθ.1.2
    have := hθ.2.2
    simp only; linarith
  · rw [integral_const, probReal_univ]; norm_num

end Incentives.ParticipationConstraints
