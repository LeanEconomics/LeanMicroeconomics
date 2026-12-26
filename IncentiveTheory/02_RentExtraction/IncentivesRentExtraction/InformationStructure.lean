/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ShutDown
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Ex ante signals and the distribution of types

Laffont and Martimort, Sections 2.15.2 and 2.15.3 (pp. 76-78), (2.88)-(2.95).

* `equation_2_88_89`, `equation_2_90_91`: posterior beliefs after a nonverifiable ex ante signal and
  the resulting outputs; `claim_2_signal_distortion`, `claim_2_signal_shutdown`,
  `claim_2_signal_no_shutdown`, `claim_2_signal_valuable`.
* `valueS`: the value `V(ν)` of (2.92); `equation_2_93`: its derivative, by the envelope argument,
  without differentiating the output; `claim_2_value_strictMono`.
* `equation_2_94_95`: derivative of the ex ante rent; `claim_2_rent_small`: it is positive for small
  `Δθ`; `claim_2_rent_large_printed_false`: the claim that it is negative for large `Δθ` is false in
  general; `claim_2_rent_sqrt` gives the exact condition for `S(q) = 2√q`.
-/

namespace Incentives.RentExtraction

/-- A function with a subgradient that is continuous at a point is differentiable there. -/
theorem hasDerivAt_of_subgradient {f g : ℝ → ℝ} {X : Set ℝ} {x : ℝ} (hX : X ∈ nhds x)
    (h : ∀ y ∈ X, ∀ z ∈ X, f y + g y * (z - y) ≤ f z) (hg : ContinuousAt g x) :
    HasDerivAt f (g x) x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.tendsto_nhds.1 hg c hc, hX] with e he heX
  rw [Real.dist_eq] at he
  have a := h x (mem_of_mem_nhds hX) e heX
  have b := h e heX x (mem_of_mem_nhds hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg (by linarith)]
  calc f e - f x - (e - x) * g x ≤ (g e - g x) * (e - x) := by linarith
    _ ≤ |g e - g x| * |e - x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ c * |e - x| := mul_le_mul_of_nonneg_right he.le (abs_nonneg _)

/-- The output as a function of the marginal cost has the derivative `1/S''(q)`. -/
theorem SurplusFn.output_hasDerivAt {S S' : ℝ → ℝ} (h : SurplusFn S S') {c s2 : ℝ}
    (hb : ∃ b, 0 < b ∧ S' b < c) (hq : 0 < output S c) (hs : HasDerivAt S' s2 (output S c))
    (hne : s2 ≠ 0) : HasDerivAt (output S) s2⁻¹ c := by
  obtain ⟨b, hb0, hbc⟩ := hb
  have hspec : ∀ᶠ y in nhds c, OutputMax (fun x => S x - y * x) (output S y) :=
    (lt_mem_nhds hbc).mono fun y hy => h.output_spec ⟨b, hb0, hy⟩
  have hcont : Filter.Tendsto (output S) (nhds c) (nhds (output S c)) :=
    h.output_tendsto (c := fun y => y) Filter.tendsto_id hspec (h.output_spec ⟨b, hb0, hbc⟩)
  refine HasDerivAt.of_local_left_inverse hcont hs hne ?_
  filter_upwards [hspec, hcont.eventually (lt_mem_nhds hq)] with y hy hy0
  exact (h.output_iff_foc hy0).1 hy

/-- The posterior probability of the efficient type after the signal `σ1`, (2.88). -/
noncomputable def posterior1 (ν m1 m2 : ℝ) : ℝ := ν * m1 / (ν * m1 + (1 - ν) * (1 - m2))

/-- The posterior probability of the efficient type after the signal `σ2`, (2.89). -/
noncomputable def posterior2 (ν m1 m2 : ℝ) : ℝ := ν * (1 - m1) / (ν * (1 - m1) + (1 - ν) * m2)

/-- **(2.88), (2.89)** (Laffont-Martimort, p. 76). With `Pr(σ1 | θL) = m1` and
`Pr(σ2 | θH) = m2`: the posteriors satisfy Bayes' rule `Pr(θL | σ) Pr(σ) = Pr(θL, σ)`, lie in
`(0, 1)`, average to the prior, and their odds are the prior odds times the likelihood ratios. -/
theorem equation_2_88_89 {ν m1 m2 : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (a0 : 0 < m1) (a1 : m1 < 1)
    (b0 : 0 < m2) (b1 : m2 < 1) :
    (posterior1 ν m1 m2 * (ν * m1 + (1 - ν) * (1 - m2)) = ν * m1 ∧
      posterior2 ν m1 m2 * (ν * (1 - m1) + (1 - ν) * m2) = ν * (1 - m1)) ∧
    ((0 < posterior1 ν m1 m2 ∧ posterior1 ν m1 m2 < 1) ∧
      0 < posterior2 ν m1 m2 ∧ posterior2 ν m1 m2 < 1) ∧
    posterior1 ν m1 m2 / (1 - posterior1 ν m1 m2) = ν * m1 / ((1 - ν) * (1 - m2)) ∧
    posterior2 ν m1 m2 / (1 - posterior2 ν m1 m2) = ν * (1 - m1) / ((1 - ν) * m2) := by
  have hν := sub_pos.2 h1
  have ha := sub_pos.2 a1
  have hb := sub_pos.2 b1
  have p1 := mul_pos h0 a0
  have p2 := mul_pos hν hb
  have p3 := mul_pos h0 ha
  have p4 := mul_pos hν b0
  have d1 := add_pos p1 p2
  have d2 := add_pos p3 p4
  have e1 : 1 - posterior1 ν m1 m2 = (1 - ν) * (1 - m2) / (ν * m1 + (1 - ν) * (1 - m2)) := by
    unfold posterior1; field_simp; ring
  have e2 : 1 - posterior2 ν m1 m2 = (1 - ν) * m2 / (ν * (1 - m1) + (1 - ν) * m2) := by
    unfold posterior2; field_simp; ring
  refine ⟨⟨div_mul_cancel₀ _ d1.ne', div_mul_cancel₀ _ d2.ne'⟩,
    ⟨⟨div_pos p1 d1, ?_⟩, div_pos p3 d2, ?_⟩, ?_, ?_⟩
  · exact (div_lt_one d1).2 (by linarith)
  · exact (div_lt_one d2).2 (by linarith)
  · rw [e1, posterior1, div_div_div_cancel_right₀ d1.ne']
  · rw [e2, posterior2, div_div_div_cancel_right₀ d2.ne']

namespace BasicModel

variable (M : BasicModel)

/-- The second-best output `q̄SB(ν)` as a function of the probability of the efficient type. -/
noncomputable def qS (ν : ℝ) : ℝ := output M.S (M.θH + ν / (1 - ν) * M.Δθ)

/-- **(2.92)** (Laffont-Martimort, p. 77): the principal's optimal expected payoff `V(ν)`. -/
noncomputable def valueS (ν : ℝ) : ℝ :=
  ν * (M.S M.qL - M.θL * M.qL - M.Δθ * M.qS ν) + (1 - ν) * (M.S (M.qS ν) - M.θH * M.qS ν)

theorem qS_eq {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : (M.withν ν h0 h1).qSB = M.qS ν := rfl

theorem qS_self : M.qS M.ν = M.qSB := rfl

/-- `valueS ν` is the payoff of the optimal menu of the model with probability `ν`. -/
theorem valueS_eq {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    (M.withν ν h0 h1).payoff (M.withν ν h0 h1).sbMenu = M.valueS ν := by
  change ν * (M.S M.qL - (M.θL * M.qL + M.Δθ * M.qS ν)) +
    (1 - ν) * (M.S (M.qS ν) - M.θH * M.qS ν) = _
  unfold valueS; ring

theorem qS_cost_le {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : M.θL ≤ M.θH + ν / (1 - ν) * M.Δθ := by
  have := mul_nonneg (div_nonneg h0.le (sub_pos.2 h1).le) M.Δθ_pos.le
  linarith [M.θ_lt]

theorem qS_spec {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    OutputMax (fun x => M.S x - (M.θH + ν / (1 - ν) * M.Δθ) * x) (M.qS ν) :=
  M.surplus.output_spec (M.attain_of_le (M.qS_cost_le h0 h1))

variable {M}

theorem odds_lt {ν n : ℝ} (hn : ν < n) (h1 : n < 1) :
    M.θH + ν / (1 - ν) * M.Δθ < M.θH + n / (1 - n) * M.Δθ := by
  have : ν / (1 - ν) < n / (1 - n) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  linarith [mul_lt_mul_of_pos_right this M.Δθ_pos]

/-- **p. 77** (Laffont-Martimort). The inefficient type's output, and with it the efficient type's
rent `Δθ qS(ν)`, decreases with `ν`, strictly while positive. -/
theorem claim_2_qS_anti {ν n : ℝ} (h0 : 0 < ν) (hn : ν < n) (h1 : n < 1) :
    M.qS n ≤ M.qS ν ∧ (0 < M.qS ν → M.qS n < M.qS ν ∧ M.Δθ * M.qS n < M.Δθ * M.qS ν) := by
  have a := M.qS_spec h0 (hn.trans h1)
  have b := M.qS_spec (h0.trans hn) h1
  refine ⟨M.surplus.output_anti (odds_lt hn h1).le a b, fun h => ?_⟩
  have := M.surplus.output_strictAnti (odds_lt hn h1) a b h
  exact ⟨this, mul_lt_mul_of_pos_left this M.Δθ_pos⟩

/-- The value `V(ν)` is the maximum over `q ≥ 0` of a function affine in `ν`. -/
theorem valueS_ge {ν q : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hq : 0 ≤ q) :
    ν * (M.S M.qL - M.θL * M.qL - M.Δθ * q) + (1 - ν) * (M.S q - M.θH * q) ≤ M.valueS ν ∧
      (q ≠ M.qS ν → ν * (M.S M.qL - M.θL * M.qL - M.Δθ * q) + (1 - ν) * (M.S q - M.θH * q) <
        M.valueS ν) := by
  have hν := sub_pos.2 h1
  have e : ∀ x, ν * (M.S M.qL - M.θL * M.qL - M.Δθ * x) + (1 - ν) * (M.S x - M.θH * x) =
      ν * (M.S M.qL - M.θL * M.qL) + (1 - ν) * (M.S x - (M.θH + ν / (1 - ν) * M.Δθ) * x) :=
    fun x => by field_simp; ring
  unfold valueS
  rw [e, e]
  refine ⟨?_, fun hne => ?_⟩
  · have := mul_le_mul_of_nonneg_left ((M.qS_spec h0 h1).2 q hq) hν.le
    simp only at this; linarith
  · have := mul_lt_mul_of_pos_left ((M.surplus.net _).max_strict (M.qS_spec h0 h1) hq hne) hν
    linarith

/-- **(2.90), (2.91)** (Laffont-Martimort, p. 76). The outputs of the inefficient type after each
signal, when positive. -/
theorem equation_2_90_91 {m1 m2 : ℝ} (a0 : 0 < m1) (a1 : m1 < 1) (b0 : 0 < m2) (b1 : m2 < 1) :
    (0 < M.qS (posterior1 M.ν m1 m2) → M.S' (M.qS (posterior1 M.ν m1 m2)) =
      M.θH + M.ν * m1 / ((1 - M.ν) * (1 - m2)) * M.Δθ) ∧
    (0 < M.qS (posterior2 M.ν m1 m2) → M.S' (M.qS (posterior2 M.ν m1 m2)) =
      M.θH + M.ν * (1 - m1) / ((1 - M.ν) * m2) * M.Δθ) := by
  obtain ⟨-, ⟨⟨p1, p2⟩, p3, p4⟩, o1, o2⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [(M.surplus.output_iff_foc h).1 (M.qS_spec p1 p2), o1]
  · rw [(M.surplus.output_iff_foc h).1 (M.qS_spec p3 p4), o2]

/-- **p. 77** (Laffont-Martimort). If the signal is informative with `σ1` good news (`m1 + m2 > 1`),
the inefficient type's output falls after `σ1` and rises after `σ2`, compared with the case without
signal; strictly when the output without signal is positive. -/
theorem claim_2_signal_distortion {m1 m2 : ℝ} (a1 : m1 < 1) (b1 : m2 < 1) (h : 1 < m1 + m2) :
    posterior2 M.ν m1 m2 < M.ν ∧ M.ν < posterior1 M.ν m1 m2 ∧
      M.qS (posterior1 M.ν m1 m2) ≤ M.qSB ∧ M.qSB ≤ M.qS (posterior2 M.ν m1 m2) ∧
      (0 < M.qSB → M.qS (posterior1 M.ν m1 m2) < M.qSB ∧
        M.qSB < M.qS (posterior2 M.ν m1 m2)) := by
  have a0 : 0 < m1 := by linarith
  have b0 : 0 < m2 := by linarith
  obtain ⟨-, ⟨⟨p1, p2⟩, p3, p4⟩, -, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  have hν := M.one_sub_ν_pos
  have hk := mul_pos (mul_pos M.ν_pos hν) (sub_pos.2 h)
  have q2 : posterior2 M.ν m1 m2 < M.ν := by
    rw [posterior2, div_lt_iff₀ (add_pos (mul_pos M.ν_pos (sub_pos.2 a1)) (mul_pos hν b0))]
    linarith
  have q1 : M.ν < posterior1 M.ν m1 m2 := by
    rw [posterior1, lt_div_iff₀ (add_pos (mul_pos M.ν_pos a0) (mul_pos hν (sub_pos.2 b1)))]
    linarith
  obtain ⟨c1, c2⟩ := claim_2_qS_anti (M := M) M.ν_pos q1 p2
  obtain ⟨d1, d2⟩ := claim_2_qS_anti (M := M) p3 q2 M.ν_lt
  refine ⟨q2, q1, c1, d1, fun h0 => ⟨(c2 h0).1, (d2 (lt_of_lt_of_le h0 d1)).1⟩⟩

/-- **p. 77** (Laffont-Martimort): "if `μ2` is large enough, the principal shuts down the
inefficient firm after having observed `σ1`". This holds when the marginal surplus is bounded, `S' ≤
K`. -/
theorem claim_2_signal_shutdown {K : ℝ} (hK : ∀ q, 0 < q → M.S' q ≤ K) {m1 : ℝ} (a0 : 0 < m1)
    (a1 : m1 < 1) : ∃ m0 < 1, ∀ m2, 0 < m2 → m0 < m2 → m2 < 1 →
      M.qS (posterior1 M.ν m1 m2) = 0 := by
  have hν := M.one_sub_ν_pos
  have hc : 0 < M.ν * m1 * M.Δθ := mul_pos (mul_pos M.ν_pos a0) M.Δθ_pos
  set L := |K - M.θH| + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨1 - M.ν * m1 * M.Δθ / ((1 - M.ν) * L), ?_, fun m2 b0 hm b1 => ?_⟩
  · have := div_pos hc (mul_pos hν hL0); linarith
  obtain ⟨-, ⟨⟨p1, p2⟩, -⟩, o1, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  refine ((M.surplus.net _).max_zero_iff (M.qS_spec p1 p2)).2 fun a ha => ?_
  rw [o1]
  have hb := sub_pos.2 b1
  have h1 : (1 - m2) * ((1 - M.ν) * L) < M.ν * m1 * M.Δθ := by
    rw [← lt_div_iff₀ (mul_pos hν hL0)]; linarith
  have h2 : L ≤ M.ν * m1 / ((1 - M.ν) * (1 - m2)) * M.Δθ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hν hb)]; linarith
  linarith [hK a ha, le_abs_self (K - M.θH)]

/-- **p. 77** (Laffont-Martimort), qualification: under the Inada condition, which the book assumes
elsewhere, the inefficient type is never shut down after `σ1`, however large `μ2 < 1` is. -/
theorem claim_2_signal_no_shutdown (hI : Inada M.S') {m1 m2 : ℝ} (a0 : 0 < m1) (a1 : m1 < 1)
    (b0 : 0 < m2) (b1 : m2 < 1) : 0 < M.qS (posterior1 M.ν m1 m2) := by
  obtain ⟨-, ⟨⟨p1, p2⟩, -⟩, -, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  exact (M.surplus.output_pos_iff (M.qS_spec p1 p2)).2 (hI.exists_gt _)

/-- **p. 77** (Laffont-Martimort): "the principal benefits from improvements in the information
structure". The expected value with an ex ante signal is at least the value without it, and strictly
larger if the signal is informative and `qSB > 0`. -/
theorem claim_2_signal_valuable {m1 m2 : ℝ} (a0 : 0 < m1) (a1 : m1 < 1) (b0 : 0 < m2)
    (b1 : m2 < 1) :
    M.valueS M.ν ≤ (M.ν * m1 + (1 - M.ν) * (1 - m2)) * M.valueS (posterior1 M.ν m1 m2) +
        (M.ν * (1 - m1) + (1 - M.ν) * m2) * M.valueS (posterior2 M.ν m1 m2) ∧
      (1 < m1 + m2 → 0 < M.qSB → M.valueS M.ν <
        (M.ν * m1 + (1 - M.ν) * (1 - m2)) * M.valueS (posterior1 M.ν m1 m2) +
        (M.ν * (1 - m1) + (1 - M.ν) * m2) * M.valueS (posterior2 M.ν m1 m2)) := by
  obtain ⟨⟨e1, e2⟩, ⟨⟨p1, p2⟩, p3, p4⟩, -, -⟩ := equation_2_88_89 M.ν_pos M.ν_lt a0 a1 b0 b1
  have hν := M.one_sub_ν_pos
  have w1 : 0 < M.ν * m1 + (1 - M.ν) * (1 - m2) :=
    add_pos (mul_pos M.ν_pos a0) (mul_pos hν (sub_pos.2 b1))
  have w2 : 0 < M.ν * (1 - m1) + (1 - M.ν) * m2 :=
    add_pos (mul_pos M.ν_pos (sub_pos.2 a1)) (mul_pos hν b0)
  obtain ⟨c1, c2⟩ := valueS_ge (M := M) p1 p2 M.qSB_nonneg
  obtain ⟨d1, -⟩ := valueS_ge (M := M) p3 p4 M.qSB_nonneg
  set n1 := posterior1 M.ν m1 m2
  set n2 := posterior2 M.ν m1 m2
  set w := M.ν * m1 + (1 - M.ν) * (1 - m2) with hw
  set z := M.ν * (1 - m1) + (1 - M.ν) * m2 with hz
  have hV : M.valueS M.ν = w * (n1 * (M.S M.qL - M.θL * M.qL - M.Δθ * M.qSB) +
      (1 - n1) * (M.S M.qSB - M.θH * M.qSB)) + z * (n2 * (M.S M.qL - M.θL * M.qL -
        M.Δθ * M.qSB) + (1 - n2) * (M.S M.qSB - M.θH * M.qSB)) := by
    rw [valueS, qS_self]
    have hwz : w + z = 1 := by rw [hw, hz]; ring
    set X := M.S M.qL - M.θL * M.qL - M.Δθ * M.qSB
    set Y := M.S M.qSB - M.θH * M.qSB
    have h3 : n1 * w + n2 * z = M.ν := by rw [e1, e2]; ring
    linear_combination (Y - X) * h3 - Y * hwz
  have f1 := mul_le_mul_of_nonneg_left c1 w1.le
  have f2 := mul_le_mul_of_nonneg_left d1 w2.le
  refine ⟨by linarith, fun h h0 => ?_⟩
  have g := (claim_2_signal_distortion (M := M) a1 b1 h).2.2.2.2 h0
  have := mul_lt_mul_of_pos_left (c2 g.1.ne') w1
  linarith

theorem qS_continuousAt {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) : ContinuousAt M.qS ν := by
  have hc : ContinuousAt (fun n : ℝ => M.θH + n / (1 - n) * M.Δθ) ν := by
    have : ContinuousAt (fun n : ℝ => n / (1 - n)) ν :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne'
    exact continuousAt_const.add (this.mul continuousAt_const)
  refine M.surplus.output_tendsto hc ?_ (M.qS_spec h0 h1)
  filter_upwards [Ioo_mem_nhds h0 h1] with n hn using M.qS_spec hn.1 hn.2

/-- **(2.93)** (Laffont-Martimort, p. 77): the envelope theorem for `V(ν)`, for all `ν ∈ (0, 1)`,
including corners and without differentiability of the output. The two printed expressions agree,
and the derivative is strictly positive when `qL > 0`. -/
theorem equation_2_93 {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    HasDerivAt M.valueS ((M.S M.qL - M.θL * M.qL - M.Δθ * M.qS ν) -
        (M.S (M.qS ν) - M.θH * M.qS ν)) ν ∧
      (M.S M.qL - M.θL * M.qL - M.Δθ * M.qS ν) - (M.S (M.qS ν) - M.θH * M.qS ν) =
        (M.S M.qL - M.θL * M.qL) - (M.S (M.qS ν) - M.θL * M.qS ν) ∧
      (0 < M.qL → 0 < (M.S M.qL - M.θL * M.qL) - (M.S (M.qS ν) - M.θL * M.qS ν)) := by
  refine ⟨?_, by unfold Δθ; ring, fun hL => ?_⟩
  · refine hasDerivAt_of_subgradient (g := fun n => (M.S M.qL - M.θL * M.qL - M.Δθ * M.qS n) -
      (M.S (M.qS n) - M.θH * M.qS n)) (Ioo_mem_nhds h0 h1) (fun y hy z hz => ?_) ?_
    · have := (valueS_ge (M := M) hz.1 hz.2 (M.qS_spec hy.1 hy.2).1).1
      simp only [valueS] at this ⊢
      linarith
    · have hq := qS_continuousAt (M := M) h0 h1
      have hS : ContinuousAt (fun n => M.S (M.qS n)) ν := by
        have h2 := M.surplus.cont (M.qS ν) (M.qS_spec h0 h1).1
        refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq, ?_⟩)
        filter_upwards [Ioo_mem_nhds h0 h1] with n hn using (M.qS_spec hn.1 hn.2).1
      exact (continuousAt_const.sub (hq.const_mul _)).sub (hS.sub (hq.const_mul _))
  · have hlt : M.qS ν < M.qL := M.surplus.output_strictAnti (by
      have := mul_nonneg (div_nonneg h0.le (sub_pos.2 h1).le) M.Δθ_pos.le
      linarith [M.θ_lt]) M.qL_spec (M.qS_spec h0 h1) hL
    exact sub_pos.2 ((M.surplus.net M.θL).max_strict M.qL_spec (M.qS_spec h0 h1).1 hlt.ne)

/-- **p. 77** (Laffont-Martimort). The principal's expected payoff is strictly higher with a more
favourable distribution. -/
theorem claim_2_value_strictMono (hL : 0 < M.qL) : StrictMonoOn M.valueS (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun x hx => (equation_2_93 hx.1 hx.2).1.continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  obtain ⟨a, b, c⟩ := equation_2_93 (M := M) hx.1 hx.2
  rw [a.deriv, b]; exact c hL

/-- **(2.94), (2.95)** (Laffont-Martimort, pp. 77-78). If `S'` has the derivative `s < 0` at the
positive output `qS(ν)`, then the ex ante rent `U(ν) = ν Δθ qS(ν)` has the derivative
`Δθ qS(ν) + ν Δθ²/((1 - ν)² s)`; the second term is negative. -/
theorem equation_2_94_95 {ν s : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (hq : 0 < M.qS ν)
    (hs : HasDerivAt M.S' s (M.qS ν)) (hs0 : s < 0) :
    HasDerivAt M.qS (M.Δθ / ((1 - ν) ^ 2 * s)) ν ∧
      HasDerivAt (fun n => n * (M.Δθ * M.qS n))
        (M.Δθ * M.qS ν + ν * M.Δθ ^ 2 / ((1 - ν) ^ 2 * s)) ν ∧
      0 < M.Δθ * M.qS ν ∧ ν * M.Δθ ^ 2 / ((1 - ν) ^ 2 * s) < 0 := by
  have hν := (sub_pos.2 h1).ne'
  have hc : HasDerivAt (fun n : ℝ => M.θH + n / (1 - n) * M.Δθ) (M.Δθ / (1 - ν) ^ 2) ν := by
    have a : HasDerivAt (fun n : ℝ => n / (1 - n)) ((1 * (1 - ν) - ν * -1) / (1 - ν) ^ 2) ν :=
      (hasDerivAt_id ν).div ((hasDerivAt_id ν).const_sub 1) hν
    convert (a.mul_const M.Δθ).const_add M.θH using 1
    ring
  have ho := M.surplus.output_hasDerivAt (M.attain_of_le (M.qS_cost_le h0 h1)) hq hs hs0.ne
  have hd : HasDerivAt M.qS (M.Δθ / ((1 - ν) ^ 2 * s)) ν := by
    have e : s⁻¹ * (M.Δθ / (1 - ν) ^ 2) = M.Δθ / ((1 - ν) ^ 2 * s) := by field_simp
    rw [← e]; exact ho.comp ν hc
  refine ⟨hd, ?_, mul_pos M.Δθ_pos hq, ?_⟩
  · have e : 1 * (M.Δθ * M.qS ν) + ν * (M.Δθ * (M.Δθ / ((1 - ν) ^ 2 * s))) =
        M.Δθ * M.qS ν + ν * M.Δθ ^ 2 / ((1 - ν) ^ 2 * s) := by ring
    rw [← e]; exact (hasDerivAt_id ν).mul (hd.const_mul M.Δθ)
  · exact div_neg_of_pos_of_neg (mul_pos h0 (pow_pos M.Δθ_pos 2))
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 h1) 2) hs0)

/-- **p. 78** (Laffont-Martimort). For `Δθ` small enough the ex ante rent increases with `ν`: the
right-hand side of (2.95) is positive for all `θH` close enough to `θL`. `S2` is the second
derivative of the surplus. -/
theorem claim_2_rent_small {S2 : ℝ → ℝ} (hL : 0 < M.qL) (hc : ContinuousAt S2 M.qL)
    (hs : S2 M.qL < 0) {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    ∃ δ > 0, ∀ θ, M.θL < θ → θ - M.θL < δ →
      0 < (θ - M.θL) * output M.S (θ + ν / (1 - ν) * (θ - M.θL)) +
        ν * (θ - M.θL) ^ 2 /
          ((1 - ν) ^ 2 * S2 (output M.S (θ + ν / (1 - ν) * (θ - M.θL)))) := by
  have hν := sub_pos.2 h1
  have hodds := div_nonneg h0.le hν.le
  set c : ℝ → ℝ := fun D => M.θL + D + ν / (1 - ν) * D with hcdef
  have hcc : Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds M.θL) := by
    have : Continuous c := by fun_prop
    have h2 := this.tendsto 0
    simp only [hcdef, add_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hq : Filter.Tendsto (fun D => output M.S (c D)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds M.qL) := by
    refine M.surplus.output_tendsto hcc ?_ M.qL_spec
    filter_upwards [self_mem_nhdsWithin] with D hD
    refine M.surplus.output_spec (M.attain_of_le ?_)
    have hD' : 0 < D := hD
    have := mul_nonneg hodds hD'.le
    simp only [hcdef]; linarith
  have hlim : Filter.Tendsto (fun D => output M.S (c D) +
      ν * D / ((1 - ν) ^ 2 * S2 (output M.S (c D)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M.qL + ν * 0 / ((1 - ν) ^ 2 * S2 M.qL))) := by
    refine hq.add (Filter.Tendsto.div ?_ ((hc.tendsto.comp hq).const_mul _) ?_)
    · exact ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    · exact mul_ne_zero (pow_ne_zero 2 hν.ne') hs.ne
  rw [mul_zero, zero_div, add_zero] at hlim
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1
    (hlim.eventually (lt_mem_nhds hL))
  refine ⟨δ, hδ, fun θ h2 h3 => ?_⟩
  have h4 := hsub ⟨sub_pos.2 h2, h3⟩
  simp only [hcdef, Set.mem_ofPred_eq, add_sub_cancel] at h4
  have := mul_pos (sub_pos.2 h2) h4
  convert this using 1
  ring

/-- **p. 78** (Laffont-Martimort): if a more favourable distribution leads to shut-down, the ex ante
rent falls (to zero). -/
theorem claim_2_rent_shutdown {ν n : ℝ} (h0 : 0 < ν) (hq : 0 < M.qS ν) (hn : M.qS n = 0) :
    n * (M.Δθ * M.qS n) < ν * (M.Δθ * M.qS ν) := by
  rw [hn, mul_zero, mul_zero]; exact mul_pos h0 (mul_pos M.Δθ_pos hq)

end BasicModel

/-- **pp. 77-78** (Laffont-Martimort): the ex ante rent for `S(q) = 2√q`. With efficient cost `θL`
and spread `D`, its derivative in `ν` is negative iff `θL (1 - ν)² < (3 ν - 1) D`. -/
theorem claim_2_rent_sqrt {θL D ν : ℝ} (hθ : 0 < θL) (hD : 0 < D) (h0 : 0 < ν) (h1 : ν < 1) :
    HasDerivAt (fun n => n * (D * output (fun q => 2 * √q) (θL + D + n / (1 - n) * D)))
        (D * (1 - ν) * (θL * (1 - ν) ^ 2 + (1 - 3 * ν) * D) / (θL * (1 - ν) + D) ^ 3) ν ∧
      (D * (1 - ν) * (θL * (1 - ν) ^ 2 + (1 - 3 * ν) * D) / (θL * (1 - ν) + D) ^ 3 < 0 ↔
        θL * (1 - ν) ^ 2 < (3 * ν - 1) * D) := by
  have hν := sub_pos.2 h1
  have hE : 0 < θL * (1 - ν) + D := add_pos (mul_pos hθ hν) hD
  constructor
  · have hev : (fun n => n * (D * output (fun q => 2 * √q) (θL + D + n / (1 - n) * D))) =ᶠ[nhds ν]
        fun n => D * (n * (1 - n) ^ 2) / (θL * (1 - n) + D) ^ 2 := by
      filter_upwards [Ioo_mem_nhds h0 h1] with n hn
      have hn1 := sub_pos.2 hn.2
      have hE' : 0 < θL * (1 - n) + D := add_pos (mul_pos hθ hn1) hD
      have hc : θL + D + n / (1 - n) * D = (θL * (1 - n) + D) / (1 - n) := by field_simp; ring
      rw [hc, sqrtSurplus.1.output_eq_of_foc (sqrtSurplus_output (div_pos hE' hn1)).1
        (sqrtSurplus_output (div_pos hE' hn1)).2]
      field_simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have d1 : HasDerivAt (fun n : ℝ => 1 - n) (-1) ν := by
      simpa using (hasDerivAt_id ν).const_sub 1
    have d2 : HasDerivAt (fun n : ℝ => D * (n * (1 - n) ^ 2))
        (D * (1 * (1 - ν) ^ 2 + ν * (2 * (1 - ν) * -1))) ν := by
      have := (hasDerivAt_id ν).mul (d1.pow 2)
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
      exact this.const_mul D
    have d3 : HasDerivAt (fun n : ℝ => (θL * (1 - n) + D) ^ 2)
        (2 * (θL * (1 - ν) + D) * (θL * -1)) ν := by
      have := ((d1.const_mul θL).add_const D).pow 2
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
      exact this
    convert d2.div d3 (pow_pos hE 2).ne' using 1
    field_simp; ring
  · rw [div_lt_iff₀ (pow_pos hE 3), zero_mul]
    have hp := mul_pos hD hν
    constructor
    · intro h
      by_contra hc
      have := mul_nonneg hp.le (show 0 ≤ θL * (1 - ν) ^ 2 + (1 - 3 * ν) * D by linarith)
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hp (by linarith)

/-- **p. 78** (Laffont-Martimort), "it decreases when `Δθ` is rather large", as printed, is false in
general: for `S(q) = 2√q` and every `ν ≤ 1/3`, the ex ante rent increases with `ν` at every
`Δθ > 0`. For `ν = 1/2` the claim holds: the rent decreases iff `Δθ > θL/2`. -/
theorem claim_2_rent_large_printed_false {θL ν : ℝ} (hθ : 0 < θL) (h0 : 0 < ν) (h1 : ν ≤ 1 / 3) :
    (∀ D, 0 < D → 0 < deriv (fun n => n * (D * output (fun q => 2 * √q)
      (θL + D + n / (1 - n) * D))) ν) ∧
    ∀ D, 0 < D → (deriv (fun n => n * (D * output (fun q => 2 * √q)
      (θL + D + n / (1 - n) * D))) (1 / 2) < 0 ↔ θL / 2 < D) := by
  constructor
  · intro D hD
    have hν : 0 < 1 - ν := by linarith
    rw [(claim_2_rent_sqrt hθ hD h0 (by linarith)).1.deriv]
    have h2 : 0 ≤ (1 - 3 * ν) * D := mul_nonneg (by linarith) hD.le
    positivity
  · intro D hD
    obtain ⟨a, b⟩ := claim_2_rent_sqrt hθ hD (ν := 1 / 2) (by norm_num) (by norm_num)
    rw [a.deriv, b]
    constructor <;> intro h <;> linarith

end Incentives.RentExtraction
