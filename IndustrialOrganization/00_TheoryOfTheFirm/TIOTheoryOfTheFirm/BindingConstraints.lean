/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOTheoryOfTheFirm.IncentiveProblem
import MWGPrincipalAgent.ExampleHA

/-!
# Example 1: "both constraints are binding" fails for general concave `u`

Tirole, *The Theory of the Firm*, §2.1, Example 1, pp. 36-37 and 39.

"It is easily seen that, in the maximization of the shareholders' profits with respect to
equations 3 and 4, both constraints are binding" (p. 37). Under the book's hypotheses (`u`
increasing and concave with `lim_{w → -∞} u'(w) = +∞`, `Φ > 0`, `0 < y < x < 1`) this is false.

* `ex1u`: the utility `u(w) = w + 3 min(0, 1 - e^{-w})` (linear for `w ≥ 0`, `w + 3 - 3e^{-w}` for
  `w ≤ 0`): continuous, strictly increasing, concave, with `u'(w) = 1 + 3e^{-w} → +∞` as
  `w → -∞` (`ex1u_book_hypotheses`).
* `claim_2_1_d_false`: with `x = 3/4`, `y = 1/4`, `Φ = 2`, `w₀ = 0`, the wages `w₁ = 2`, `w₂ = 6`
  minimize the expected wage bill subject to (3) and (4) (indeed subject to (3) alone), and the
  participation constraint (4) is slack: the manager gets `3 > u(w₀) = 0`. Lowering `w₁` pushes
  `w₁ - Φ` into the steep region of `u`, where it hurts the working manager more than the
  shirking one, so the argument of p. 39 ("reduce `w₁` a bit; this would not impair incentives")
  fails.
* `claim_2_1_d_false_ic`: with the same `u` and `w₀ = 10`, the wages `w₁ = 6`, `w₂ = 14` are
  optimal and the incentive constraint (3) is slack (`u` is linear where these wages lie: the
  book's "concave" must be strict for (3) to bind).

The corrected statements: `claim_2_1_d` (constant absolute risk aversion: both constraints bind)
and `claim_2_1_d_ic` (for every continuous, strictly increasing, strictly concave `u` the
incentive constraint (3) binds; instance `claim_2_1_d_ic_instance`).
-/

namespace TIO.TheoryOfTheFirm

open Filter

/-- The utility of the counterexample: `u(w) = w + 3 min(0, 1 - e^{-w})`. -/
noncomputable def ex1u (w : ℝ) : ℝ := w + 3 * min 0 (1 - Real.exp (-w))

theorem ex1u_of_nonneg {w : ℝ} (hw : 0 ≤ w) : ex1u w = w := by
  have : 0 ≤ 1 - Real.exp (-w) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hw)
    linarith
  simp [ex1u, min_eq_left this]

theorem ex1u_of_nonpos {w : ℝ} (hw : w ≤ 0) : ex1u w = w + 3 - 3 * Real.exp (-w) := by
  have : 1 - Real.exp (-w) ≤ 0 := by
    have := Real.one_le_exp_iff.2 (neg_nonneg.2 hw)
    linarith
  rw [ex1u, min_eq_right this]
  ring

/-- `u(w) ≤ w`. -/
theorem ex1u_le (w : ℝ) : ex1u w ≤ w := by
  have : min 0 (1 - Real.exp (-w)) ≤ 0 := min_le_left _ _
  unfold ex1u
  linarith

/-- The slope of `u` is at least `1`: `t - s ≤ u(t) - u(s)` for `s ≤ t`. -/
theorem ex1u_sub_ge {s t : ℝ} (hst : s ≤ t) : t - s ≤ ex1u t - ex1u s := by
  have h : min 0 (1 - Real.exp (-s)) ≤ min 0 (1 - Real.exp (-t)) := by
    refine min_le_min le_rfl ?_
    have := Real.exp_le_exp.2 (neg_le_neg hst)
    linarith
  unfold ex1u
  linarith

theorem ex1u_strictMono : StrictMono ex1u := fun s t hst => by
  have := ex1u_sub_ge hst.le
  linarith

theorem ex1u_concave : ConcaveOn ℝ Set.univ ex1u := by
  have h1 : ConcaveOn ℝ Set.univ fun w : ℝ => -Real.exp (-w) + 1 :=
    MWG.PrincipalAgent.exA_strictConcave.concaveOn.add_const 1
  have h2 : ConcaveOn ℝ Set.univ ((fun _ : ℝ => (0 : ℝ)) ⊓ fun w : ℝ => -Real.exp (-w) + 1) :=
    (concaveOn_const 0 convex_univ).inf h1
  have h3 := (concaveOn_id (𝕜 := ℝ) convex_univ).add (h2.smul (show (0 : ℝ) ≤ 3 by norm_num))
  convert h3 using 1
  funext w
  simp only [ex1u, Pi.add_apply, id, Pi.inf_apply, smul_eq_mul]
  rw [show 1 - Real.exp (-w) = -Real.exp (-w) + 1 by ring]

/-- For `w < 0`, `u'(w) = 1 + 3e^{-w}`. -/
theorem ex1u_hasDerivAt {w : ℝ} (hw : w < 0) :
    HasDerivAt ex1u (1 + 3 * Real.exp (-w)) w := by
  have hd : HasDerivAt (fun w => w + 3 - 3 * Real.exp (-w)) (1 + 3 * Real.exp (-w)) w := by
    have := (((hasDerivAt_id w).add_const 3).sub
      (((hasDerivAt_neg w).exp).const_mul 3))
    convert this using 1
    · funext z
      simp only [Pi.sub_apply, id]
    · ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hw] with z hz
  exact ex1u_of_nonpos (le_of_lt hz)

/-- The hypotheses of Example 1 (Tirole, p. 36) hold for `ex1u`: `u` is continuous, strictly
increasing and concave, and `lim_{w → -∞} u'(w) = +∞`. -/
theorem ex1u_book_hypotheses :
    Continuous ex1u ∧ StrictMono ex1u ∧ ConcaveOn ℝ Set.univ ex1u ∧
      Tendsto (deriv ex1u) atBot atTop := by
  refine ⟨?_, ex1u_strictMono, ex1u_concave, ?_⟩
  · unfold ex1u
    fun_prop
  · have heq : (fun w => 1 + 3 * Real.exp (-w)) =ᶠ[atBot] deriv ex1u := by
      filter_upwards [eventually_lt_atBot 0] with w hw
      exact (ex1u_hasDerivAt hw).deriv.symm
    refine Tendsto.congr' heq ?_
    refine tendsto_atTop_add_const_left _ 1 ?_
    exact (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop
      (by norm_num)

/-- The key inequality of the counterexample: `9u(a + 2) - 3u(a) + 2a ≥ 18` for every `a`. -/
theorem ex1u_key (a : ℝ) : 18 ≤ 9 * ex1u (a + 2) - 3 * ex1u a + 2 * a := by
  rcases le_or_gt 0 a with ha | ha
  · rw [ex1u_of_nonneg ha, ex1u_of_nonneg (by linarith)]
    linarith
  rcases le_or_gt (-2) a with ha2 | ha2
  · rw [ex1u_of_nonneg (by linarith), ex1u_of_nonpos ha.le]
    have := Real.add_one_le_exp (-a)
    linarith
  · rw [ex1u_of_nonpos (by linarith), ex1u_of_nonpos ha.le]
    have hE := Real.add_one_le_exp (-(a + 2))
    have he1 := Real.add_one_le_exp 1
    have hsplit : Real.exp (-a) = Real.exp 1 * Real.exp 1 * Real.exp (-(a + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have hE0 := Real.exp_pos (-(a + 2))
    have he2 : 4 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    rw [hsplit]
    nlinarith

/-- In the counterexample, every wage pair satisfying the incentive constraint (3) costs at least
`5`: `x v₂ + (1 - x) v₁ ≥ 5` for `x = 3/4`, `y = 1/4`, `Φ = 2`. -/
theorem ex1u_cost_bound {v₁ v₂ : ℝ} (hIC : Ex1IC ex1u (3 / 4) (1 / 4) 2 v₁ v₂) :
    5 ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁ := by
  unfold Ex1IC at hIC
  have h1 := ex1u_sub_ge (show v₂ - 2 ≤ v₂ by linarith)
  have h2 := ex1u_le (v₂ - 2)
  have h3 := ex1u_key (v₁ - 2)
  rw [show v₁ - 2 + 2 = v₁ by ring] at h3
  nlinarith

/-- **Claim** (Tirole, §2.1, Example 1, p. 37), counterexample. "Both constraints are binding"
is false for a general increasing concave `u` with `lim_{w → -∞} u'(w) = +∞`. With
`u = ex1u`, `x = 3/4`, `y = 1/4`, `Φ = 2` and `w₀ = 0`: the wages `w₁ = 2`, `w₂ = 6` satisfy
(3) and (4), minimize the expected wage bill `x w₂ + (1 - x) w₁` over all wages satisfying (3)
and (4), and leave the participation constraint (4) slack (`u(w₀) = 0 < 3`); (3) binds. -/
theorem claim_2_1_d_false :
    Ex1IC ex1u (3 / 4) (1 / 4) 2 2 6 ∧ Ex1PC ex1u (3 / 4) 2 0 2 6 ∧
      (∀ v₁ v₂, Ex1IC ex1u (3 / 4) (1 / 4) 2 v₁ v₂ → Ex1PC ex1u (3 / 4) 2 0 v₁ v₂ →
        3 / 4 * 6 + (1 - 3 / 4) * 2 ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁) ∧
      ex1u 0 < 3 / 4 * ex1u (6 - 2) + (1 - 3 / 4) * ex1u (2 - 2) ∧
      1 / 4 * ex1u 6 + (1 - 1 / 4) * ex1u 2 =
        3 / 4 * ex1u (6 - 2) + (1 - 3 / 4) * ex1u (2 - 2) := by
  have e0 : ex1u 0 = 0 := ex1u_of_nonneg le_rfl
  have e2 : ex1u 2 = 2 := ex1u_of_nonneg (by norm_num)
  have e4 : ex1u 4 = 4 := ex1u_of_nonneg (by norm_num)
  have e6 : ex1u 6 = 6 := ex1u_of_nonneg (by norm_num)
  have s1 : (6 : ℝ) - 2 = 4 := by norm_num
  have s2 : (2 : ℝ) - 2 = 0 := by norm_num
  refine ⟨?_, ?_, fun v₁ v₂ hIC _ => ?_, ?_, ?_⟩
  · unfold Ex1IC; rw [s1, s2, e0, e4, e2, e6]; norm_num
  · unfold Ex1PC; rw [s1, s2, e0, e4]; norm_num
  · have := ex1u_cost_bound hIC
    linarith
  · rw [s1, s2, e0, e4]; norm_num
  · rw [s1, s2, e0, e4, e2, e6]; norm_num

/-- **Claim** (Tirole, §2.1, Example 1, p. 37), second counterexample: with merely concave `u` the
incentive constraint need not bind either. With `u = ex1u`, `x = 3/4`, `y = 1/4`, `Φ = 2` and
`w₀ = 10`, the wages `w₁ = 6`, `w₂ = 14` minimize the expected wage bill subject to (3) and (4),
(4) binds, and (3) holds strictly. -/
theorem claim_2_1_d_false_ic :
    Ex1IC ex1u (3 / 4) (1 / 4) 2 6 14 ∧ Ex1PC ex1u (3 / 4) 2 10 6 14 ∧
      (∀ v₁ v₂, Ex1IC ex1u (3 / 4) (1 / 4) 2 v₁ v₂ → Ex1PC ex1u (3 / 4) 2 10 v₁ v₂ →
        3 / 4 * 14 + (1 - 3 / 4) * 6 ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁) ∧
      1 / 4 * ex1u 14 + (1 - 1 / 4) * ex1u 6 <
        3 / 4 * ex1u (14 - 2) + (1 - 3 / 4) * ex1u (6 - 2) := by
  have e4 : ex1u 4 = 4 := ex1u_of_nonneg (by norm_num)
  have e6 : ex1u 6 = 6 := ex1u_of_nonneg (by norm_num)
  have e10 : ex1u 10 = 10 := ex1u_of_nonneg (by norm_num)
  have e12 : ex1u 12 = 12 := ex1u_of_nonneg (by norm_num)
  have e14 : ex1u 14 = 14 := ex1u_of_nonneg (by norm_num)
  have s1 : (14 : ℝ) - 2 = 12 := by norm_num
  have s2 : (6 : ℝ) - 2 = 4 := by norm_num
  refine ⟨?_, ?_, fun v₁ v₂ _ hPC => ?_, ?_⟩
  · unfold Ex1IC; rw [s1, s2, e4, e6, e12, e14]; norm_num
  · unfold Ex1PC; rw [s1, s2, e4, e10, e12]; norm_num
  · unfold Ex1PC at hPC
    rw [e10] at hPC
    have := ex1u_le (v₂ - 2)
    have := ex1u_le (v₁ - 2)
    nlinarith
  · rw [s1, s2, e4, e6, e12, e14]; norm_num

/-- **Claim** (Tirole, §2.1, Example 1, p. 37), the part that holds in general: for a continuous,
strictly increasing and strictly concave `u` (with `0 < y < x < 1`, `Φ > 0`), the incentive
constraint (3) binds at every wage pair minimizing the expected wage bill subject to (3) and (4).
If (3) were slack, moving both wages towards the expected wage and lowering them slightly would
keep (4) (strict Jensen), keep (3) (continuity) and lower the bill. -/
theorem claim_2_1_d_ic {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    (hsc : StrictConcaveOn ℝ Set.univ u) {x y Φ w₀ w₁ w₂ : ℝ} (hy : 0 < y) (hxy : y < x)
    (hx1 : x < 1) (hΦ : 0 < Φ) (hIC : Ex1IC u x y Φ w₁ w₂) (hPC : Ex1PC u x Φ w₀ w₁ w₂)
    (hopt : ∀ v₁ v₂, Ex1IC u x y Φ v₁ v₂ → Ex1PC u x Φ w₀ v₁ v₂ →
      x * w₂ + (1 - x) * w₁ ≤ x * v₂ + (1 - x) * v₁) :
    y * u w₂ + (1 - y) * u w₁ = x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) := by
  have hx0 : 0 < x := hy.trans hxy
  unfold Ex1IC at hIC hopt
  unfold Ex1PC at hPC hopt
  refine le_antisymm hIC (not_lt.1 fun hslack => ?_)
  -- the wages differ
  have hne : w₁ - Φ ≠ w₂ - Φ := by
    intro h
    have h12 : w₁ = w₂ := by linarith
    rw [h12] at hslack
    have := hmono (show w₂ - Φ < w₂ by linarith)
    nlinarith
  set m := x * w₂ + (1 - x) * w₁ with hm
  set W₀ := x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) with hW₀
  -- strict Jensen: `u(m - Φ) > W₀`
  have hJ : W₀ < u (m - Φ) := by
    have := hsc.2 (Set.mem_univ (w₂ - Φ)) (Set.mem_univ (w₁ - Φ)) (Ne.symm hne) hx0
      (by linarith : 0 < 1 - x) (by ring)
    simp only [smul_eq_mul] at this
    rw [show x * (w₂ - Φ) + (1 - x) * (w₁ - Φ) = m - Φ by rw [hm]; ring] at this
    exact this
  -- a cut `κ > 0` keeping `u(m - Φ - κ) > W₀`
  obtain ⟨κ, hκ, hκu⟩ : ∃ κ > 0, W₀ < u (m - Φ - κ) := by
    have hev : ∀ᶠ t in nhds (m - Φ), W₀ < u t :=
      (hcont.tendsto (m - Φ)).eventually (lt_mem_nhds hJ)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, by positivity, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- the perturbed wages `zᵢ(s) = (1 - s) wᵢ + s (m - κ)`
  set z : ℝ → ℝ × ℝ := fun s => ((1 - s) * w₁ + s * (m - κ), (1 - s) * w₂ + s * (m - κ))
    with hz
  set G : ℝ → ℝ := fun s => x * u ((z s).2 - Φ) + (1 - x) * u ((z s).1 - Φ) -
    (y * u (z s).2 + (1 - y) * u (z s).1) with hG
  have hGc : Continuous G := by
    simp only [hG, hz]
    fun_prop
  have hG0 : 0 < G 0 := by
    simp only [hG, hz]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith
  have hev : ∀ᶠ s in nhdsWithin 0 (Set.Ioo 0 1), 0 < G s :=
    nhdsWithin_le_nhds ((hGc.tendsto 0).eventually (lt_mem_nhds hG0))
  have hne' : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨s, hGs, hs⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨hs0, hs1⟩ := hs
  -- participation still holds
  have hconc := hsc.concaveOn
  have hmix : ∀ a : ℝ, (1 - s) * u (a - Φ) + s * u (m - Φ - κ) ≤
      u ((1 - s) * a + s * (m - κ) - Φ) := by
    intro a
    have := hconc.2 (Set.mem_univ (a - Φ)) (Set.mem_univ (m - Φ - κ)) (by linarith : 0 ≤ 1 - s)
      hs0.le (by ring)
    simp only [smul_eq_mul] at this
    rw [show (1 - s) * (a - Φ) + s * (m - Φ - κ) = (1 - s) * a + s * (m - κ) - Φ by ring] at this
    exact this
  have hP : Ex1PC u x Φ w₀ (z s).1 (z s).2 := by
    unfold Ex1PC
    simp only [hz]
    have h1 := hmix w₁
    have h2 := hmix w₂
    have : W₀ ≤ x * u ((1 - s) * w₂ + s * (m - κ) - Φ) +
        (1 - x) * u ((1 - s) * w₁ + s * (m - κ) - Φ) := by
      nlinarith
    linarith
  have hI : Ex1IC u x y Φ (z s).1 (z s).2 := by
    unfold Ex1IC
    simp only [hG] at hGs
    linarith
  have := hopt _ _ hI hP
  simp only [hz] at this
  nlinarith

/-- An instance of the hypotheses of `claim_2_1_d_ic`: CARA utility `u(w) = -e^{-w}` with the
optimal wages of `claim_2_1_d_instance`. -/
theorem claim_2_1_d_ic_instance :
    Continuous (cara 1) ∧ StrictMono (cara 1) ∧ StrictConcaveOn ℝ Set.univ (cara 1) ∧
      Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) (-Real.log (5 / 4)) (Real.log 4) ∧
      Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 (-Real.log (5 / 4)) (Real.log 4) ∧
      ∀ v₁ v₂, Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) v₁ v₂ →
        Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 v₁ v₂ →
        3 / 4 * Real.log 4 + (1 - 3 / 4) * -Real.log (5 / 4) ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁ := by
  have heq : cara 1 = fun w => -Real.exp (-w) := by
    funext w; simp [cara]
  refine ⟨?_, cara_strictMono one_pos, ?_, claim_2_1_d_instance⟩
  · rw [heq]; fun_prop
  · rw [heq]; exact MWG.PrincipalAgent.exA_strictConcave

end TIO.TheoryOfTheFirm
