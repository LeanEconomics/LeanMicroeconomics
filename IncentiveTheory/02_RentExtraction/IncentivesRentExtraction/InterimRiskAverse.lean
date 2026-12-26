/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ExAnte

/-!
# A risk-averse principal with ex post participation constraints

Laffont and Martimort, Section 2.12.2, p. 69, (2.75).

The principal has utility `v(S(q) - t)`; the agent learns his type before contracting, so the
constraints are (2.20)-(2.23).

* `raObjective`: the reduced objective `ν v(S(qL) - θL qL - Δθ q) + (1 - ν) v(S(q) - θH q)`.
* `claim_2_interim_riskAverse_iff`: a menu is optimal among all incentive feasible menus iff the
  efficient type produces `qL`, the inefficient type's output maximises `raObjective`, and the rents
  are `Δθ qi` and `0`; `claim_2_interim_riskAverse_existsUnique`.
* `equation_2_75`: the first-order condition, `qi < qH`, the comparison of the payoffs in the two
  states, and the distortion smaller than under risk neutrality;
  `claim_2_interim_output_larger`: the output exceeds the risk-neutral `qSB`.
-/

namespace Incentives.RentExtraction

namespace BasicModel

variable (M : BasicModel)

/-- The principal's expected utility from a menu. -/
def raPayoff (v : ℝ → ℝ) (m : Menu ℝ) : ℝ :=
  M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti)

/-- The reduced objective in the inefficient type's output. -/
noncomputable def raObjective (v : ℝ → ℝ) (q : ℝ) : ℝ :=
  M.ν * v (M.S M.qL - M.θL * M.qL - M.Δθ * q) + (1 - M.ν) * v (M.S q - M.θH * q)

variable {M}

theorem raObjective_continuousOn {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    ContinuousOn (M.raObjective v) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun q => M.S q - M.θH * q) (Set.Ici 0) := (M.surplus.net M.θH).cont
  exact ((hv.continuous.comp (by fun_prop)).continuousOn.const_smul M.ν).add
    ((hv.continuous.comp_continuousOn h1).const_smul (1 - M.ν))

/-- The reduced objective is strictly concave. -/
theorem raObjective_strictConcaveOn {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    StrictConcaveOn ℝ (Set.Ici 0) (M.raObjective v) := by
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab => ?_⟩
  have h1 := (M.surplus.net M.θH).strictConcaveOn.2 hx hy hne ha hb hab
  have h2 := hv.strictConcaveOn.concaveOn.2 (Set.mem_univ (M.S x - M.θH * x))
    (Set.mem_univ (M.S y - M.θH * y)) ha.le hb.le hab
  have h3 := hv.strictConcaveOn.concaveOn.2
    (Set.mem_univ (M.S M.qL - M.θL * M.qL - M.Δθ * x))
    (Set.mem_univ (M.S M.qL - M.θL * M.qL - M.Δθ * y)) ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2 h3 ⊢
  have h4 := h2.trans_lt (hv.strictMono h1)
  have e : a * (M.S M.qL - M.θL * M.qL - M.Δθ * x) + b * (M.S M.qL - M.θL * M.qL - M.Δθ * y) =
      M.S M.qL - M.θL * M.qL - M.Δθ * (a * x + b * y) := by
    linear_combination (M.S M.qL - M.θL * M.qL) * hab
  rw [e] at h3
  unfold raObjective
  have h5 := mul_le_mul_of_nonneg_left h3 M.ν_pos.le
  have h6 := mul_lt_mul_of_pos_left h4 M.one_sub_ν_pos
  nlinarith

theorem raObjective_deriv {v v' : ℝ → ℝ} (hv : UtilityFn v v') {q : ℝ} (hq : 0 < q) :
    HasDerivAt (M.raObjective v)
      (M.ν * (v' (M.S M.qL - M.θL * M.qL - M.Δθ * q) * -M.Δθ) +
        (1 - M.ν) * (v' (M.S q - M.θH * q) * (M.S' q - M.θH))) q := by
  have h1 : HasDerivAt (fun q => M.S M.qL - M.θL * M.qL - M.Δθ * q) (-M.Δθ) q := by
    simpa using ((hasDerivAt_id q).const_mul M.Δθ).const_sub (M.S M.qL - M.θL * M.qL)
  exact (((hv.deriv _).comp q h1).const_mul M.ν).add
    (((hv.deriv _).comp q ((M.surplus.net M.θH).deriv q hq)).const_mul (1 - M.ν))

/-- The reduced objective strictly decreases beyond the first-best output `qH`. -/
theorem raObjective_lt_of_gt {v v' : ℝ → ℝ} (hv : UtilityFn v v') {q : ℝ} (hq : M.qH < q) :
    M.raObjective v q < M.raObjective v M.qH := by
  have h1 := hv.strictMono ((M.surplus.net M.θH).max_strict M.qH_spec
    (M.qH_nonneg.trans hq.le) hq.ne')
  have h2 : v (M.S M.qL - M.θL * M.qL - M.Δθ * q) <
      v (M.S M.qL - M.θL * M.qL - M.Δθ * M.qH) :=
    hv.strictMono (by linarith [mul_lt_mul_of_pos_left hq M.Δθ_pos])
  have h3 := mul_lt_mul_of_pos_left h1 M.one_sub_ν_pos
  have h4 := mul_lt_mul_of_pos_left h2 M.ν_pos
  unfold raObjective; linarith

theorem raObjective_max_le {v v' : ℝ → ℝ} (hv : UtilityFn v v') {q : ℝ}
    (hm : OutputMax (M.raObjective v) q) : q ≤ M.qH := by
  by_contra hc
  exact absurd (hm.2 _ M.qH_nonneg) (not_le.2 (raObjective_lt_of_gt hv (not_le.1 hc)))

theorem raObjective_exists_max {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    ∃ q, OutputMax (M.raObjective v) q := by
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 M.qH_nonneg)
    ((raObjective_continuousOn (M := M) hv).mono fun y hy => hy.1)
  refine ⟨q, hq.1, fun x hx => ?_⟩
  rcases le_or_gt x M.qH with h | h
  · exact hmax ⟨hx, h⟩
  · exact (raObjective_lt_of_gt hv h).le.trans (hmax ⟨M.qH_nonneg, le_rfl⟩)

theorem raObjective_max_unique {v v' : ℝ → ℝ} (hv : UtilityFn v v') {x y : ℝ}
    (hx : OutputMax (M.raObjective v) x) (hy : OutputMax (M.raObjective v) y) : x = y := by
  by_contra hne
  have hm := (raObjective_strictConcaveOn (M := M) hv).2 (Set.mem_Ici.2 hx.1) (Set.mem_Ici.2 hy.1)
    hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  have h1 := hx.2 (1 / 2 * x + 1 / 2 * y) (by linarith [hx.1, hy.1])
  have h2 := hy.2 x hx.1
  linarith

/-- **p. 69** (Laffont-Martimort), complete form. With a risk-averse principal and ex post
participation constraints, a menu is optimal among all incentive feasible menus iff `qe = qL`, `qi`
maximises the reduced objective, and (2.20), (2.23) bind: `te = θL qL + Δθ qi`, `ti = θH qi`. -/
theorem claim_2_interim_riskAverse_iff {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ} :
    IsBest M.IncentiveFeasible (M.raPayoff v) m ↔ OutputMax (M.raObjective v) m.qi ∧
      m.qe = M.qL ∧ m.te = M.θL * M.qL + M.Δθ * m.qi ∧ m.ti = M.θH * m.qi := by
  have hub : ∀ m, M.IncentiveFeasible m → m.te - M.θL * m.qe ≥ M.Δθ * m.qi ∧
      m.ti - M.θH * m.qi ≥ 0 := fun m hf =>
    ⟨(equation_2_18.2 hf).1, (definition_2_2.1 hf).2.2.2⟩
  have hle : ∀ m, M.IncentiveFeasible m → M.raPayoff v m ≤ M.raObjective v m.qi := by
    intro m hf
    obtain ⟨h1, h2⟩ := hub m hf
    have h3 := M.qL_spec.2 m.qe hf.1.1
    simp only at h3
    have a := mul_le_mul_of_nonneg_left (hv.strictMono.monotone (show M.S m.qe - m.te ≤
      M.S M.qL - M.θL * M.qL - M.Δθ * m.qi by linarith)) M.ν_pos.le
    have b := mul_le_mul_of_nonneg_left (hv.strictMono.monotone (show M.S m.qi - m.ti ≤
      M.S m.qi - M.θH * m.qi by linarith)) M.one_sub_ν_pos.le
    unfold raPayoff raObjective; linarith
  have hcand : ∀ q, 0 ≤ q → q ≤ M.qH →
      M.IncentiveFeasible ⟨M.θL * M.qL + M.Δθ * q, M.qL, M.θH * q, q⟩ ∧
      M.raPayoff v ⟨M.θL * M.qL + M.Δθ * q, M.qL, M.θH * q, q⟩ = M.raObjective v q := by
    intro q h0 h1
    have a := mul_nonneg M.Δθ_pos.le h0
    have b := mul_le_mul_of_nonneg_left (h1.trans claim_2_firstBest_order.1) M.Δθ_pos.le
    refine ⟨definition_2_2.2 ⟨⟨M.qL_nonneg, h0⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [Δθ]; linarith
    · simp only [Δθ] at b ⊢; linarith
    · simp only; linarith
    · simp only; linarith
    · simp only [raPayoff, raObjective]
      rw [show M.S M.qL - (M.θL * M.qL + M.Δθ * q) = M.S M.qL - M.θL * M.qL - M.Δθ * q by ring]
  constructor
  · rintro ⟨hf, hmax⟩
    obtain ⟨p, hp⟩ := raObjective_exists_max (M := M) hv
    obtain ⟨c1, c2⟩ := hcand p hp.1 (raObjective_max_le hv hp)
    have d1 := hmax _ c1
    rw [c2] at d1
    have d2 := hle m hf
    have hqi : OutputMax (M.raObjective v) m.qi :=
      ⟨hf.1.2, fun x hx => (hp.2 x hx).trans (d1.trans d2)⟩
    have heq : M.raPayoff v m = M.raObjective v m.qi := le_antisymm d2 ((hp.2 _ hf.1.2).trans d1)
    obtain ⟨h1, h2⟩ := hub m hf
    have h3 := M.qL_spec.2 m.qe hf.1.1
    simp only at h3
    have a : M.S m.qe - m.te ≤ M.S M.qL - M.θL * M.qL - M.Δθ * m.qi := by linarith
    have b : M.S m.qi - m.ti ≤ M.S m.qi - M.θH * m.qi := by linarith
    have a' := mul_le_mul_of_nonneg_left (hv.strictMono.monotone a) M.ν_pos.le
    have b' := mul_le_mul_of_nonneg_left (hv.strictMono.monotone b) M.one_sub_ν_pos.le
    unfold raPayoff raObjective at heq
    have a2 : M.S m.qe - m.te = M.S M.qL - M.θL * M.qL - M.Δθ * m.qi := by
      refine le_antisymm a (not_lt.1 fun hc => ?_)
      linarith [mul_lt_mul_of_pos_left (hv.strictMono hc) M.ν_pos]
    have b2 : M.S m.qi - m.ti = M.S m.qi - M.θH * m.qi := by
      refine le_antisymm b (not_lt.1 fun hc => ?_)
      linarith [mul_lt_mul_of_pos_left (hv.strictMono hc) M.one_sub_ν_pos]
    have hqe : m.qe = M.qL := by
      by_contra hne
      have := (M.surplus.net M.θL).max_strict M.qL_spec hf.1.1 hne
      linarith
    exact ⟨hqi, hqe, by rw [hqe] at a2; linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨c1, c2⟩ := hcand m.qi h1.1 (raObjective_max_le hv h1)
    obtain ⟨te, qe, ti, qi⟩ := m
    simp only at h1 h2 h3 h4 c1 c2
    subst h2; subst h3; subst h4
    exact ⟨c1, fun m' hm' => by rw [c2]; exact (hle m' hm').trans (h1.2 _ hm'.1.2)⟩

/-- Existence and uniqueness of the optimal menu of a risk-averse principal. -/
theorem claim_2_interim_riskAverse_existsUnique {v v' : ℝ → ℝ} (hv : UtilityFn v v') :
    ∃! m, IsBest M.IncentiveFeasible (M.raPayoff v) m := by
  obtain ⟨p, hp⟩ := raObjective_exists_max (M := M) hv
  refine ⟨⟨M.θL * M.qL + M.Δθ * p, M.qL, M.θH * p, p⟩,
    (claim_2_interim_riskAverse_iff hv).2 ⟨hp, rfl, rfl, rfl⟩, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := (claim_2_interim_riskAverse_iff hv).1 hm
  have := raObjective_max_unique hv h1 hp
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only at this h2 h3 h4
  subst this; subst h2; subst h3; subst h4; rfl

/-- **p. 69** (Laffont-Martimort): for `0 ≤ q < qL` the principal's payoff `S(q) - θH q` in the bad
state is smaller than his payoff `S(qL) - θL qL - Δθ q` in the good state. -/
theorem claim_2_payoff_states {q : ℝ} (h0 : 0 ≤ q) (h : q ≠ M.qL) :
    M.S q - M.θH * q < M.S M.qL - M.θL * M.qL - M.Δθ * q := by
  have := (M.surplus.net M.θL).max_strict M.qL_spec h0 h
  simp only [Δθ] at this ⊢; linarith

/-- **(2.75)** (Laffont-Martimort, p. 69). At an optimal menu of a risk-averse principal with
`qi > 0`: no distortion for the efficient type, `qi < qH`, and
`S'(qi) = θH + ν v'(Ve)/((1 - ν) v'(Vi)) Δθ`, where `Ve > Vi` are the payoffs in the good and the
bad state. The distortion on the right is strictly between zero and its risk-neutral value
`ν/(1 - ν) Δθ`. -/
theorem equation_2_75 {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ}
    (hm : IsBest M.IncentiveFeasible (M.raPayoff v) m) (hpos : 0 < m.qi) :
    let Ve := M.S M.qL - M.θL * M.qL - M.Δθ * m.qi
    let Vi := M.S m.qi - M.θH * m.qi
    m.qe = M.qL ∧ m.qi < M.qH ∧ Vi < Ve ∧
      M.S' m.qi = M.θH + M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ ∧
      0 < M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ ∧
      M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ < M.ν / (1 - M.ν) * M.Δθ := by
  intro Ve Vi
  obtain ⟨h1, h2, -, -⟩ := (claim_2_interim_riskAverse_iff hv).1 hm
  have hν := M.one_sub_ν_pos
  have hvi := hv.pos Vi
  have hve := hv.pos Ve
  have hle := raObjective_max_le hv h1
  have hH : 0 < M.qH := hpos.trans_le hle
  have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Ici_mem_nhds hpos)
    fun y hy => h1.2 y hy) (raObjective_deriv hv hpos)
  change M.ν * (v' Ve * -M.Δθ) + (1 - M.ν) * (v' Vi * (M.S' m.qi - M.θH)) = 0 at hfoc
  have hS : M.S' m.qi = M.θH + M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ := by
    field_simp; linarith
  have hpos2 : 0 < M.ν * v' Ve / ((1 - M.ν) * v' Vi) * M.Δθ :=
    mul_pos (div_pos (mul_pos M.ν_pos hve) (mul_pos hν hvi)) M.Δθ_pos
  have hlt : m.qi < M.qH := (M.surplus.net M.θH).lt_max_of_deriv_pos M.qH_spec hpos (by linarith)
  have hV : Vi < Ve := claim_2_payoff_states hpos.le (hlt.trans (qH_lt_qL hH)).ne
  refine ⟨h2, hlt, hV, hS, hpos2, mul_lt_mul_of_pos_right ?_ M.Δθ_pos⟩
  rw [div_lt_div_iff₀ (mul_pos hν hvi) hν]
  have := mul_lt_mul_of_pos_left (hv.anti hV) (mul_pos M.ν_pos hν)
  linarith

/-- **p. 69** (Laffont-Martimort). A risk-averse principal asks for strictly more output from the
inefficient type than a risk-neutral one: `qSB < qi`, whenever `qSB > 0`. In particular
`qi > 0`. -/
theorem claim_2_interim_output_larger {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ}
    (hm : IsBest M.IncentiveFeasible (M.raPayoff v) m) (h : 0 < M.qSB) : M.qSB < m.qi := by
  obtain ⟨h1, -, -, -⟩ := (claim_2_interim_riskAverse_iff hv).1 hm
  have hL : M.qSB < M.qL := qSB_lt_qL.2 (h.trans_le qSB_lt_qL.1)
  -- the derivative of the reduced objective is positive on `(0, qSB]`
  have hder : ∀ q, 0 < q → q ≤ M.qSB → 0 < M.ν * (v' (M.S M.qL - M.θL * M.qL - M.Δθ * q) * -M.Δθ) +
      (1 - M.ν) * (v' (M.S q - M.θH * q) * (M.S' q - M.θH)) := by
    intro q h0 hq
    have hS : M.ν / (1 - M.ν) * M.Δθ ≤ M.S' q - M.θH := by
      have e := equation_2_28 h
      rcases hq.lt_or_eq with hlt | rfl
      · linarith [M.surplus.anti h0 h hlt]
      · linarith
    have hv1 := hv.anti (claim_2_payoff_states h0.le (hq.trans_lt hL).ne)
    have hS' : M.ν * M.Δθ ≤ (1 - M.ν) * (M.S' q - M.θH) := by
      have := mul_le_mul_of_nonneg_left hS M.one_sub_ν_pos.le
      have e : (1 - M.ν) * (M.ν / (1 - M.ν) * M.Δθ) = M.ν * M.Δθ := by
        have := M.one_sub_ν_pos.ne'
        field_simp
      linarith
    have a := mul_le_mul_of_nonneg_left hS' (hv.pos (M.S q - M.θH * q)).le
    have b := mul_lt_mul_of_pos_right hv1 (mul_pos M.ν_pos M.Δθ_pos)
    nlinarith
  have hmono : StrictMonoOn (M.raObjective v) (Set.Icc 0 M.qSB) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((raObjective_continuousOn hv).mono fun y hy => hy.1) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(raObjective_deriv hv hx.1).deriv]
    exact hder x hx.1 hx.2.le
  rcases lt_trichotomy m.qi M.qSB with hc | hc | hc
  · exact absurd (h1.2 _ h.le) (not_le.2 (hmono ⟨h1.1, hc.le⟩ ⟨h.le, le_rfl⟩ hc))
  · have h1' := h1
    rw [hc] at h1'
    have hfoc := IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset (Ici_mem_nhds h)
      fun y hy => h1'.2 y hy) (raObjective_deriv hv h)
    exact absurd hfoc (hder _ h le_rfl).ne'
  · exact hc

end BasicModel

end Incentives.RentExtraction
