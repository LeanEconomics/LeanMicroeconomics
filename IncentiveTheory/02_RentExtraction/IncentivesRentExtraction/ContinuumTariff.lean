/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ContinuumOptimal

/-!
# Implementation by a nonlinear tariff

Laffont and Martimort, Appendix 2.1, last part (p. 89), (2.150), (2.151), and footnote 32. An
incentive compatible mechanism `(q, t)` with a continuum of types is replaced by a tariff `T(q)`,
from which the agent chooses an output.

`ψ` is a right inverse of the output schedule: `ψ(x)` is a type in `[lo, hi]` with `q(ψ(x)) = x`,
for every output `x` that some type produces. If `q` is strictly decreasing it is the inverse
function `θSB(q)` of the book.

* `equation_2_150_151`: the tariff (2.151) pays every type the transfer of the mechanism, also when
  `q` has flats, and every type finds his own output optimal among the outputs offered.
* `claim_2_tariff_choice`: the choice is unique when `q` is strictly decreasing.
* `claim_2_tariff_deriv`: `T'(q) = ψ(q)`, the marginal cost of the type that chooses `q`.
* `footnote_2_32`: a tariff is not differentiable at an output chosen by two types.
* `claim_2_tariff_secondBest`, `uniform_tariff`: the optimal mechanism, and a closed form.
-/

namespace Incentives.RentExtraction

/-- **(2.150), (2.151)** (Laffont-Martimort, p. 89). Let `(q, t)` be incentive compatible with
`U(hi) = 0`, let `ψ` be a right inverse of `q`, and let `T(x) = ∫_ψ(x)^hi q(τ) dτ + ψ(x) x`. Then
`T(q(θ)) = t(θ)` for every type, and `q(θ)` maximises `T(x) - θ x` over all outputs `x` offered. -/
theorem equation_2_150_151 {q t ψ : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hU : t hi - hi * q hi = 0)
    (hψ : ∀ x ∈ q '' Set.Icc lo hi, ψ x ∈ Set.Icc lo hi ∧ q (ψ x) = x) :
    let T := fun x => (∫ s in ψ x..hi, q s) + ψ x * x
    (∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ) ∧
      ∀ θ ∈ Set.Icc lo hi, ∀ x ∈ q '' Set.Icc lo hi, T x - θ * x ≤ T (q θ) - θ * q θ := by
  intro T
  have hT : ∀ x ∈ q '' Set.Icc lo hi, T x = t (ψ x) := fun x hx => by
    obtain ⟨h1, h2⟩ := hψ x hx
    have h3 := (typeIC_iff.1 h).2 _ h1
    rw [hU, zero_add, h2] at h3
    simp only [T]; linarith
  have hTq : ∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ := fun θ hθ => by
    obtain ⟨h1, h2⟩ := hψ _ (Set.mem_image_of_mem q hθ)
    rw [hT _ (Set.mem_image_of_mem q hθ)]
    have a1 := h θ hθ _ h1
    have a2 := h _ h1 θ hθ
    rw [h2] at a1 a2
    linarith
  refine ⟨hTq, fun θ hθ x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hψ x hx
  have a1 := h θ hθ _ h1
  rw [h2] at a1
  rw [hTq θ hθ, hT x hx]
  exact a1

/-- **p. 89** (Laffont-Martimort): "the agent confronted with this nonlinear transfer chooses the
same allocation". When `q` is strictly decreasing, `q(θ)` is the only best choice of type `θ`, for
any tariff `T` that pays the transfers of the mechanism. -/
theorem claim_2_tariff_choice {q t T : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hq : StrictAntiOn q (Set.Icc lo hi)) (hT : ∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ) {θ x : ℝ}
    (hθ : θ ∈ Set.Icc lo hi) (hx : x ∈ q '' Set.Icc lo hi) (hne : x ≠ q θ) :
    T x - θ * x < T (q θ) - θ * q θ := by
  obtain ⟨θ', hθ', rfl⟩ := hx
  rw [hT θ hθ, hT θ' hθ']
  exact typeIC_strict h hq hθ hθ' fun he => hne (by rw [he])

/-- The inverse of a strictly decreasing output schedule is continuous on the set of outputs, even
if the schedule jumps. -/
theorem inverse_continuousOn {q ψ : ℝ → ℝ} {lo hi : ℝ} (hq : StrictAntiOn q (Set.Icc lo hi))
    (hψ : ∀ x ∈ q '' Set.Icc lo hi, ψ x ∈ Set.Icc lo hi ∧ q (ψ x) = x) :
    ContinuousOn ψ (q '' Set.Icc lo hi) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hψ x hx
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a lo with hal | hal
    · filter_upwards [self_mem_nhdsWithin] with y hy using hal.trans_le (hψ y hy).1.1
    · have haI : a ∈ Set.Icc lo hi := ⟨hal, ha.le.trans h1.2⟩
      have hxa : x < q a := by rw [← h2]; exact hq haI h1 ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxa)]
        with y hy hya
      obtain ⟨h3, h4⟩ := hψ y hy
      rw [← h4] at hya
      exact (hq.lt_iff_gt h3 haI).1 hya
  · intro a ha
    rcases lt_or_ge hi a with hal | hal
    · filter_upwards [self_mem_nhdsWithin] with y hy using (hψ y hy).1.2.trans_lt hal
    · have haI : a ∈ Set.Icc lo hi := ⟨h1.1.trans ha.le, hal⟩
      have hxa : q a < x := by rw [← h2]; exact hq h1 haI ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxa)]
        with y hy hya
      obtain ⟨h3, h4⟩ := hψ y hy
      rw [← h4] at hya
      exact (hq.lt_iff_gt haI h3).1 hya

/-- **p. 89** (Laffont-Martimort): the first-order condition of the agent facing the tariff. The
marginal transfer at the output `x` is the marginal cost `ψ(x)` of the type that chooses `x`:
`T'(x) = ψ(x)` (derivative within the set of outputs offered). -/
theorem claim_2_tariff_deriv {q t T ψ : ℝ → ℝ} {lo hi : ℝ} (h : TypeIC q t lo hi)
    (hq : StrictAntiOn q (Set.Icc lo hi)) (hT : ∀ θ ∈ Set.Icc lo hi, T (q θ) = t θ)
    (hψ : ∀ x ∈ q '' Set.Icc lo hi, ψ x ∈ Set.Icc lo hi ∧ q (ψ x) = x) {x : ℝ}
    (hx : x ∈ q '' Set.Icc lo hi) : HasDerivWithinAt T (ψ x) (q '' Set.Icc lo hi) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 (inverse_continuousOn hq hψ x hx) c hc
  obtain ⟨hx1, hx2⟩ := hψ x hx
  have hTψ : ∀ y ∈ q '' Set.Icc lo hi, T y = t (ψ y) := fun y hy => by
    rw [← hT _ (hψ y hy).1, (hψ y hy).2]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hyb
  obtain ⟨hy1, hy2⟩ := hψ y hy
  have h2 := h1 hy hyb
  rw [Real.dist_eq] at h2
  have a1 := h _ hx1 _ hy1
  have a2 := h _ hy1 _ hx1
  rw [hx2, hy2, ← hTψ x hx, ← hTψ y hy] at a1 a2
  have e1 : T y - T x - (y - x) • ψ x ≤ 0 := by rw [smul_eq_mul]; linarith
  have e2 : (ψ y - ψ x) * (y - x) ≤ T y - T x - (y - x) • ψ x := by rw [smul_eq_mul]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos e1]
  calc _ ≤ -((ψ y - ψ x) * (y - x)) := neg_le_neg e2
    _ ≤ |(ψ y - ψ x) * (y - x)| := neg_le_abs _
    _ = |ψ y - ψ x| * |y - x| := abs_mul _ _
    _ ≤ c * |y - x| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)

/-- **Footnote 32** (Laffont-Martimort, p. 89). A flat of `q` is associated with a
non-differentiability of the tariff: if two different types choose the same output `x > 0` from a
tariff defined on all outputs `y ≥ 0`, the tariff has a kink at `x`. -/
theorem footnote_2_32 {T : ℝ → ℝ} {θ θ' x : ℝ} (hx : 0 < x) (hne : θ ≠ θ')
    (h : ∀ y, 0 ≤ y → T y - θ * y ≤ T x - θ * x)
    (h' : ∀ y, 0 ≤ y → T y - θ' * y ≤ T x - θ' * x) : ¬ DifferentiableAt ℝ T x := by
  intro hd
  have key : ∀ c : ℝ, (∀ y, 0 ≤ y → T y - c * y ≤ T x - c * x) → deriv T x = c := fun c hc => by
    have h1 : HasDerivAt (fun y => T y - c * y) (deriv T x - c * 1) x :=
      hd.hasDerivAt.sub ((hasDerivAt_id x).const_mul c)
    have h2 : IsLocalMax (fun y => T y - c * y) x :=
      Filter.mem_of_superset (Ici_mem_nhds hx) fun y hy => hc y hy
    linarith [h2.hasDerivAt_eq_zero h1]
  exact hne ((key θ h).symm.trans (key θ' h'))

/-- **p. 89** (Laffont-Martimort) for the optimal mechanism. Under the monotone hazard rate property
and the Inada condition `qSB` is strictly decreasing on the whole type set, so a tariff exists that
pays the second-best transfers, from which every type has `qSB(θ)` as his only best choice, and
whose slope at `qSB(θ)` is `θ`. -/
theorem claim_2_tariff_secondBest {S S' : ℝ → ℝ} (hS : SurplusFn S S')
    {D : MWG.MechanismDesign.TypeDensity} (hb : ∃ b, 0 < b ∧ S' b < D.lo) (hM : MonotoneHazard D)
    (hI : Inada S') :
    StrictAntiOn (sbOutput S D) (Set.Icc D.lo D.hi) ∧ ∃ T : ℝ → ℝ, ∀ θ ∈ Set.Icc D.lo D.hi,
      T (sbOutput S D θ) = (sbMechanism S D).2 θ ∧
      (∀ x ∈ sbOutput S D '' Set.Icc D.lo D.hi, x ≠ sbOutput S D θ →
        T x - θ * x < T (sbOutput S D θ) - θ * sbOutput S D θ) ∧
      HasDerivWithinAt T θ (sbOutput S D '' Set.Icc D.lo D.hi) (sbOutput S D θ) := by
  have hanti : StrictAntiOn (sbOutput S D) (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    (claim_2_no_bunching hS hb hM).2 x hx y hy hxy ((equation_2_143 hS hb hx).2 hI)
  obtain ⟨⟨-, hIC, -⟩, hU⟩ := sbMechanism_feasible hS hb hM
  set ψ := Function.invFunOn (sbOutput S D) (Set.Icc D.lo D.hi) with hψd
  have hψ : ∀ x ∈ sbOutput S D '' Set.Icc D.lo D.hi, ψ x ∈ Set.Icc D.lo D.hi ∧
      sbOutput S D (ψ x) = x := fun x hx =>
    ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  obtain ⟨hT, -⟩ := equation_2_150_151 hIC hU hψ
  refine ⟨hanti, fun x => (∫ s in ψ x..D.hi, sbOutput S D s) + ψ x * x, fun θ hθ =>
    ⟨hT θ hθ, fun x hx hne => ?_, ?_⟩⟩
  · exact claim_2_tariff_choice (T := fun x => (∫ s in ψ x..D.hi, sbOutput S D s) + ψ x * x)
      hIC hanti hT hθ hx hne
  have hmem := Set.mem_image_of_mem (sbOutput S D) hθ
  have h1 := claim_2_tariff_deriv
    (T := fun x => (∫ s in ψ x..D.hi, sbOutput S D s) + ψ x * x) hIC hanti hT hψ hmem
  rwa [hanti.injOn (hψ _ hmem).1 hθ (hψ _ hmem).2] at h1

/-- **A closed form of (2.151)** for `S(q) = 2√q` and types uniform on `[1, 2]`: the tariff
`T(q) = √q + q/2 - 1/6`. Every type `θ` has `qSB(θ) = 1/(2θ - 1)²` as his only best choice among all
`x ≥ 0`, his rent is `(1/(2θ - 1) - 1/3)/2`, and the least efficient type gets no rent. -/
theorem uniform_tariff {θ : ℝ} (hθ : θ ∈ Set.Icc (1 : ℝ) 2) :
    let T := fun x : ℝ => √x + x / 2 - 1 / 6
    (∀ x, 0 ≤ x → x ≠ 1 / (2 * θ - 1) ^ 2 →
      T x - θ * x < T (1 / (2 * θ - 1) ^ 2) - θ * (1 / (2 * θ - 1) ^ 2)) ∧
    T (1 / (2 * θ - 1) ^ 2) - θ * (1 / (2 * θ - 1) ^ 2) = (1 / (2 * θ - 1) - 1 / 3) / 2 ∧
    0 ≤ (1 / (2 * θ - 1) - 1 / 3) / 2 ∧ (θ = 2 → (1 / (2 * θ - 1) - 1 / 3) / 2 = 0) := by
  intro T
  have hc : 0 < 2 * θ - 1 := by linarith [hθ.1]
  set c := 2 * θ - 1 with hcd
  have hθc : θ = (c + 1) / 2 := by rw [hcd]; ring
  have hs : √(1 / c ^ 2) = 1 / c := by
    rw [show 1 / c ^ 2 = (1 / c) ^ 2 by rw [div_pow, one_pow], Real.sqrt_sq (one_div_pos.2 hc).le]
  have e : T (1 / c ^ 2) - θ * (1 / c ^ 2) = (1 / c - 1 / 3) / 2 := by
    simp only [T]; rw [hs, hθc]; field_simp; ring
  refine ⟨fun x hx hne => ?_, e, ?_, fun h => by rw [hcd, h]; norm_num⟩
  · rw [e]
    have h1 := Real.sq_sqrt hx
    have h2 : √x ≠ 1 / c := fun he => hne (by rw [← h1, he, div_pow, one_pow])
    have h3 : 0 < (√x - 1 / c) ^ 2 := by
      have := sub_ne_zero.2 h2; positivity
    have h4 : T x - θ * x = (1 / c - 1 / 3) / 2 - c / 2 * (√x - 1 / c) ^ 2 := by
      simp only [T]
      rw [hθc]
      generalize √x = s at h1
      rw [← h1]; field_simp; ring
    rw [h4]
    nlinarith [mul_pos hc h3]
  · have : 1 / 3 ≤ 1 / c := one_div_le_one_div_of_le hc (by rw [hcd]; linarith [hθ.2])
    linarith

end Incentives.RentExtraction
