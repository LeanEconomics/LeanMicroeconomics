/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The expected-externality mechanism (footnote 29)

Tirole, *The Theory of the Firm*, §1.3, footnote 29, p. 24 (Arrow 1979; d'Aspremont and
Gérard-Varet 1979).

The buyer's value `v` and the supplier's cost `c` are independent, with distributions `μ_v` and
`μ_c` (Tirole: densities `f` on `[v̲, v̄]` and `g` on `[c̲, c̄]`; any probability measures with
integrable values are allowed here). The parties announce `ṽ`, `c̃` to a third party; trade occurs
iff `ṽ ≥ c̃`, and the buyer pays the supplier
`p(ṽ, c̃) = ∫_{c̲}^{ṽ} w g(w) dw - ∫_{v̲}^{c̃} b f(b) db + constant`,
unconditionally on trade. Truth-telling is a Bayesian equilibrium (`footnote_29_buyer`,
`footnote_29_seller`), so the mechanism is efficient (`footnote_29_efficient`), and it is
budget-balanced by construction.

For general measures the two integrals are `A(ṽ) = E_c[c 1{c ≤ ṽ}]` and `B(c̃) = E_v[v 1{v < c̃}]`
(the strict inequality matters only for atoms). The payoffs are interim expected payoffs; the
expectation `E_c B(c)` (resp. `E_v A(v)`) of the term of the payment that does not depend on a
party's own announcement enters as a constant `EB` (resp. `EA`).
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- `A(ṽ) = ∫_{c̲}^{ṽ} w g(w) dw = E_c[c 1{c ≤ ṽ}]`. -/
noncomputable def agvA (μc : Measure ℝ) (vt : ℝ) : ℝ := ∫ c, (if c ≤ vt then c else 0) ∂μc

/-- `B(c̃) = ∫_{v̲}^{c̃} b f(b) db = E_v[v 1{v < c̃}]`. -/
noncomputable def agvB (μv : Measure ℝ) (ct : ℝ) : ℝ := ∫ v, (if v < ct then v else 0) ∂μv

/-- The buyer's interim expected payoff when his value is `v`, he announces `ṽ` and the supplier
reports truthfully: `v P(c ≤ ṽ) - E_c p(ṽ, c) = v P(c ≤ ṽ) - A(ṽ) + E_c B(c) - k`. -/
noncomputable def agvBuyer (μc : Measure ℝ) (EB k v vt : ℝ) : ℝ :=
  v * (∫ c, (if c ≤ vt then (1 : ℝ) else 0) ∂μc) - (agvA μc vt - EB + k)

/-- The supplier's interim expected payoff when his cost is `c`, he announces `c̃` and the buyer
reports truthfully: `E_v p(v, c̃) - c P(v ≥ c̃) = E_v A(v) - B(c̃) + k - c P(v ≥ c̃)`. -/
noncomputable def agvSeller (μv : Measure ℝ) (EA k c ct : ℝ) : ℝ :=
  EA - agvB μv ct + k - c * ∫ v, (if ct ≤ v then (1 : ℝ) else 0) ∂μv

/-- **Footnote 29** (Tirole, p. 24): truth-telling is optimal for the buyer. For every value `v`
and announcement `ṽ`, `agvBuyer v ṽ ≤ agvBuyer v v`: the buyer's payoff, up to a constant, is
`E_c[(v - c) 1{c ≤ ṽ}]`, which is maximized by trading exactly when `c ≤ v`. -/
theorem footnote_29_buyer {μc : Measure ℝ} [IsProbabilityMeasure μc]
    (hc : Integrable (fun c : ℝ => c) μc) (EB k v vt : ℝ) :
    agvBuyer μc EB k v vt ≤ agvBuyer μc EB k v v := by
  have hint1 : ∀ t : ℝ, Integrable (fun c : ℝ => if c ≤ t then (1 : ℝ) else 0) μc := by
    intro t
    refine (integrable_const (1 : ℝ)).mono ?_ (Filter.Eventually.of_forall fun c => ?_)
    · exact (Measurable.ite measurableSet_Iic measurable_const
        measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hint2 : ∀ t : ℝ, Integrable (fun c : ℝ => if c ≤ t then c else 0) μc := by
    intro t
    refine hc.mono ?_ (Filter.Eventually.of_forall fun c => ?_)
    · exact (Measurable.ite measurableSet_Iic measurable_id measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have key : ∀ t, agvBuyer μc EB k v t =
      (∫ c, (if c ≤ t then v - c else 0) ∂μc) + EB - k := by
    intro t
    have : (fun c : ℝ => if c ≤ t then v - c else 0) =
        fun c => v * (if c ≤ t then (1 : ℝ) else 0) - (if c ≤ t then c else 0) := by
      funext c; split_ifs <;> ring
    unfold agvBuyer agvA
    rw [this, integral_sub ((hint1 t).const_mul v) (hint2 t), integral_const_mul]
    ring
  rw [key, key]
  have hi : ∀ t, Integrable (fun c : ℝ => if c ≤ t then v - c else 0) μc := by
    intro t
    have : (fun c : ℝ => if c ≤ t then v - c else 0) =
        fun c => v * (if c ≤ t then (1 : ℝ) else 0) - (if c ≤ t then c else 0) := by
      funext c; split_ifs <;> ring
    rw [this]; exact ((hint1 t).const_mul v).sub (hint2 t)
  have : (∫ c, (if c ≤ vt then v - c else 0) ∂μc) ≤ ∫ c, (if c ≤ v then v - c else 0) ∂μc := by
    refine integral_mono (hi vt) (hi v) fun c => ?_
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith [not_le.mp h2]
    · linarith
    · exact le_rfl
  linarith

/-- **Footnote 29** (Tirole, p. 24): truth-telling is optimal for the supplier. For every cost `c`
and announcement `c̃`, `agvSeller c c̃ ≤ agvSeller c c`: up to a constant his payoff is
`-E_v[v 1{v < c̃} + c 1{v ≥ c̃}]`, and `v 1{v < c̃} + c 1{v ≥ c̃} ≥ min(v, c)`, with equality
for `c̃ = c`. -/
theorem footnote_29_seller {μv : Measure ℝ} [IsProbabilityMeasure μv]
    (hv : Integrable (fun v : ℝ => v) μv) (EA k c ct : ℝ) :
    agvSeller μv EA k c ct ≤ agvSeller μv EA k c c := by
  have hint1 : ∀ t : ℝ, Integrable (fun v : ℝ => if t ≤ v then (1 : ℝ) else 0) μv := by
    intro t
    refine (integrable_const (1 : ℝ)).mono ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Measurable.ite measurableSet_Ici measurable_const
        measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have hint2 : ∀ t : ℝ, Integrable (fun v : ℝ => if v < t then v else 0) μv := by
    intro t
    refine hv.mono ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Measurable.ite measurableSet_Iio measurable_id measurable_const).aestronglyMeasurable
    · split_ifs <;> simp
  have key : ∀ t, agvSeller μv EA k c t =
      EA + k - ∫ v, (if v < t then v else c) ∂μv := by
    intro t
    unfold agvSeller agvB
    have hsplit : (fun v : ℝ => if v < t then v else c) =
        fun v => (if v < t then v else 0) + c * (if t ≤ v then (1 : ℝ) else 0) := by
      funext v
      by_cases h : v < t
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hsplit, integral_add (hint2 t) ((hint1 t).const_mul c), integral_const_mul]
    ring
  rw [key, key]
  have hi : ∀ t, Integrable (fun v : ℝ => if v < t then v else c) μv := by
    intro t
    have hsplit : (fun v : ℝ => if v < t then v else c) =
        fun v => (if v < t then v else 0) + c * (if t ≤ v then (1 : ℝ) else 0) := by
      funext v
      by_cases h : v < t
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hsplit]; exact (hint2 t).add ((hint1 t).const_mul c)
  have : (∫ v, (if v < c then v else c) ∂μv) ≤ ∫ v, (if v < ct then v else c) ∂μv := by
    refine integral_mono (hi c) (hi ct) fun v => ?_
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith [not_lt.mp h2]
    · linarith [not_lt.mp h1]
    · exact le_rfl
  linarith

/-- **Footnote 29** (Tirole, p. 24): "it is efficient if the parties tell the truth": with
truthful announcements trade occurs iff `v ≥ c`, which yields every pair of types the efficient
surplus `max(v - c, 0)`; and the transfers balance (the buyer's payment is the supplier's
receipt). -/
theorem footnote_29_efficient (μc μv : Measure ℝ) (k v c : ℝ) :
    (if c ≤ v then v - c else 0) = max (v - c) 0 ∧
      (agvA μc v - agvB μv c + k) - (agvA μc v - agvB μv c + k) = 0 := by
  refine ⟨?_, sub_self _⟩
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith [not_le.mp h])).symm

end TIO.TheoryOfTheFirm
