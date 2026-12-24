/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesLimitsExtensions.LinearMenu

/-!
# The menu of tangents (Proposition 9.6)

Laffont and Martimort, pp. 347-350.

* `LinearMenuModel.tangent_below`: when `θ c'(q^SB(θ))` is nonincreasing in `θ`, the schedule of
  payments lies above all its tangents; `LinearMenuModel.claim_9_schedule_convex`: it is convex.
* `LinearMenuModel.claim_9_tangent_menu`: then every type prefers his own tangent and the output
  `q^SB(θ)` to every other tangent with **every** output `q ≥ 0`. The book checks the Hessian at one
  point, which gives a local maximum only.
* `LinearMenuModel.proposition_9_6`: the assumptions of the proposition imply all this.
* `equation_9_47`, `equation_9_48`, `equation_9_49`: the derivatives, pointwise.
* `equation_9_51_52`, `equation_9_53`, `equation_9_53_printed_false`: the first-order conditions and
  the corrected Hessian.
* `claim_9_noise`: noise in the observation of output does not matter.
* `linearMenuExample`: a concrete instance.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction MeasureTheory

namespace LinearMenuModel

variable {M : LinearMenuModel}

/-- The slope `θ c'(q^SB(θ))` of the schedule at the output of the type `θ`, (9.46). -/
noncomputable def slope (M : LinearMenuModel) (θ : ℝ) : ℝ := θ * M.c' (M.qSB θ)

/-- The tangent (9.50) at the output of the type `θ₀`. -/
noncomputable def tangent (M : LinearMenuModel) (θ0 q : ℝ) : ℝ :=
  M.tSB θ0 + M.slope θ0 * (q - M.qSB θ0)

/-- The hypotheses of this file: monotone hazard rate, continuous density, positive outputs, and a
nonincreasing slope `θ c'(q^SB(θ))`, which is the convexity of the schedule. -/
structure ConvexCase (M : LinearMenuModel) : Prop where
  hazard : MonotoneHazard M.D
  dens_cont : ContinuousOn M.D.dens (Set.Icc M.D.lo M.D.hi)
  interior : M.Interior
  slope_anti : AntitoneOn M.slope (Set.Icc M.D.lo M.D.hi)

/-- The incentive constraint of the optimal mechanism. -/
theorem sb_incentive (hM : MonotoneHazard M.D) {θ θ' : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi)
    (hθ' : θ' ∈ Set.Icc M.D.lo M.D.hi) :
    M.tSB θ' - θ * M.c (M.qSB θ') ≤ M.tSB θ - θ * M.c (M.qSB θ) :=
  (claim_9_second_best hM).1.2.1 θ hθ θ' hθ'

/-- Between the outputs of two types the average slope of the schedule is the slope at the output of
some type in between. -/
theorem schedule_mean_value (h : M.ConvexCase) {a b : ℝ} (ha : a ∈ Set.Icc M.D.lo M.D.hi)
    (hb : b ∈ Set.Icc M.D.lo M.D.hi) (hab : a < b) : ∃ s, a < s ∧ s < b ∧
      M.tSB a - M.tSB b = M.slope s * (M.qSB a - M.qSB b) := by
  obtain ⟨-, -, hanti, hcont⟩ := schedule_facts h.hazard h.interior
  have hQ := hcont h.dens_cont
  obtain ⟨T, hT⟩ := claim_9_tariff h.hazard h.interior
  have hsub : Set.Icc a b ⊆ Set.Icc M.D.lo M.D.hi := fun x hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hq := hanti ha hb hab
  have himg : ∀ y ∈ Set.Icc (M.qSB b) (M.qSB a), ∃ s ∈ Set.Icc a b, M.qSB s = y := fun y hy =>
    intermediate_value_Icc' hab.le (hQ.mono hsub) hy
  have hsub2 : Set.Icc (M.qSB b) (M.qSB a) ⊆ M.qSB '' Set.Icc M.D.lo M.D.hi := fun y hy => by
    obtain ⟨s, hs, e⟩ := himg y hy
    exact ⟨s, hsub hs, e⟩
  have hc : ContinuousOn T (Set.Icc (M.qSB b) (M.qSB a)) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := himg y hy
    exact ((hT s (hsub hs)).2.2.continuousWithinAt).mono hsub2
  -- the derivative as a function of the output
  classical
  set d : ℝ → ℝ := fun y => if h : ∃ s ∈ Set.Icc a b, M.qSB s = y then M.slope h.choose else 0
    with hd
  have hder : ∀ y ∈ Set.Ioo (M.qSB b) (M.qSB a), HasDerivAt T (d y) y := by
    intro y hy
    have hex := himg y ⟨hy.1.le, hy.2.le⟩
    have h1 := hex.choose_spec
    have h2 := (hT _ (hsub h1.1)).2.2
    rw [h1.2] at h2
    have h3 : d y = hex.choose * M.c' y := by
      simp only [hd]
      split_ifs
      rw [slope, h1.2]
    rw [h3]
    exact h2.hasDerivAt (Filter.mem_of_superset (Icc_mem_nhds hy.1 hy.2) hsub2)
  obtain ⟨y, hy, hyd⟩ := exists_hasDerivAt_eq_slope T d hq hc hder
  have hex := himg y ⟨hy.1.le, hy.2.le⟩
  have h1 := hex.choose_spec
  have h3 : d y = M.slope hex.choose := by
    simp only [hd]
    split_ifs
    rfl
  refine ⟨hex.choose, lt_of_le_of_ne h1.1.1 fun e => ?_, lt_of_le_of_ne h1.1.2 fun e => ?_, ?_⟩
  · rw [← e] at h1; linarith [h1.2, hy.2]
  · rw [e] at h1; linarith [h1.2, hy.1]
  · rw [h3, (hT b hb).1, (hT a ha).1, eq_div_iff (by linarith)] at hyd
    exact hyd.symm

/-- **The schedule lies above its tangents** at the outputs of all types. -/
theorem tangent_below (h : M.ConvexCase) {θ θ0 : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi)
    (hθ0 : θ0 ∈ Set.Icc M.D.lo M.D.hi) : M.tangent θ0 (M.qSB θ) ≤ M.tSB θ := by
  obtain ⟨-, -, hanti, -⟩ := schedule_facts h.hazard h.interior
  unfold tangent
  rcases lt_trichotomy θ θ0 with hlt | rfl | hlt
  · obtain ⟨s, h1, h2, h3⟩ := schedule_mean_value h hθ hθ0 hlt
    have h4 := h.slope_anti ⟨hθ.1.trans h1.le, h2.le.trans hθ0.2⟩ hθ0 h2.le
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.2 (hanti hθ hθ0 hlt)).le
    linarith
  · simp
  · obtain ⟨s, h1, h2, h3⟩ := schedule_mean_value h hθ0 hθ hlt
    have h4 := h.slope_anti hθ0 ⟨hθ0.1.trans h1.le, h2.le.trans hθ.2⟩ h1.le
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_pos.2 (hanti hθ0 hθ hlt)).le
    linarith

/-- **The schedule is convex** (Laffont-Martimort, Proposition 9.6 and Figure 9.5, pp. 348-349): any
function that pays `t^SB(θ)` for the output `q^SB(θ)` of every type is convex on the interval of the
second-best outputs. -/
theorem claim_9_schedule_convex (h : M.ConvexCase) {T : ℝ → ℝ}
    (hT : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, T (M.qSB θ) = M.tSB θ) :
    M.qSB '' Set.Icc M.D.lo M.D.hi = Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo) ∧
      ConvexOn ℝ (Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo)) T := by
  obtain ⟨-, -, hanti, hcont⟩ := schedule_facts h.hazard h.interior
  have hle := M.D.lo_lt_hi.le
  have himg : M.qSB '' Set.Icc M.D.lo M.D.hi = Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo) := by
    refine Set.Subset.antisymm ?_ (intermediate_value_Icc' hle (hcont h.dens_cont))
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hanti.antitoneOn hθ (Set.right_mem_Icc.2 hle) hθ.2,
      hanti.antitoneOn (Set.left_mem_Icc.2 hle) hθ hθ.1⟩
  refine ⟨himg, convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := convex_Icc (M.qSB M.D.hi) (M.qSB M.D.lo) hx hy ha hb hab
  rw [← himg] at hx hy hz
  obtain ⟨θx, hθx, rfl⟩ := hx
  obtain ⟨θy, hθy, rfl⟩ := hy
  obtain ⟨θz, hθz, hzq⟩ := hz
  rw [← hzq, hT _ hθz, hT _ hθx, hT _ hθy]
  have h1 := mul_le_mul_of_nonneg_left (tangent_below h hθx hθz) ha
  have h2 := mul_le_mul_of_nonneg_left (tangent_below h hθy hθz) hb
  simp only [smul_eq_mul] at hzq ⊢
  unfold tangent at h1 h2
  rw [hzq] at h1 h2
  have e : a * (M.tSB θz + M.slope θz * (M.qSB θx - (a * M.qSB θx + b * M.qSB θy))) +
      b * (M.tSB θz + M.slope θz * (M.qSB θy - (a * M.qSB θx + b * M.qSB θy))) = M.tSB θz := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  linarith

/-- **The menu of tangents implements the second best** (Laffont-Martimort, pp. 347-349), global
statement. Facing all tangents `T(·, q₀)` and choosing any output `q ≥ 0`, the type `θ` gets at most
his second-best rent; he gets it with his own tangent and the output `q^SB(θ)`; and whenever he gets
it, his output is `q^SB(θ)` and the slope of the chosen tangent is `θ c'(q^SB(θ))`. -/
theorem claim_9_tangent_menu (h : M.ConvexCase) {θ θ0 q : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi)
    (hθ0 : θ0 ∈ Set.Icc M.D.lo M.D.hi) (hq : 0 ≤ q) :
    M.tangent θ0 q - θ * M.c q ≤ M.tSB θ - θ * M.c (M.qSB θ) ∧
      M.tangent θ (M.qSB θ) - θ * M.c (M.qSB θ) = M.tSB θ - θ * M.c (M.qSB θ) ∧
      (M.tangent θ0 q - θ * M.c q = M.tSB θ - θ * M.c (M.qSB θ) →
        q = M.qSB θ ∧ M.slope θ0 = M.slope θ) := by
  obtain ⟨hpos, -, hanti, hcont⟩ := schedule_facts h.hazard h.interior
  have hQ := hcont h.dens_cont
  have hθpos : 0 < θ := M.lo_pos.trans_le hθ.1
  have hθ0pos : 0 < θ0 := M.lo_pos.trans_le hθ0.1
  have hC := M.linear_sub_cost (M.slope θ0) hθpos
  have hq1 := (hpos θ hθ).2
  have hq2 := (hpos θ0 hθ0).2
  -- the agent's best output on the tangent lies between the two second-best outputs
  obtain ⟨a, b, hab, haI, hbI, hθa, h0b, e1, e2⟩ : ∃ a b, a ≤ b ∧ a ∈ Set.Icc M.D.lo M.D.hi ∧
      b ∈ Set.Icc M.D.lo M.D.hi ∧ (θ = a ∨ θ = b) ∧ (θ0 = a ∨ θ0 = b) ∧
      0 ≤ M.slope θ0 - θ * M.c' (M.qSB b) ∧ M.slope θ0 - θ * M.c' (M.qSB a) ≤ 0 := by
    rcases le_total θ θ0 with hle | hle
    · refine ⟨θ, θ0, hle, hθ, hθ0, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_right hle (M.c_pos _ hq2).le
        unfold slope
        linarith
      · have := h.slope_anti hθ hθ0 hle
        change M.slope θ0 - M.slope θ ≤ 0
        linarith
    · refine ⟨θ0, θ, hle, hθ0, hθ, Or.inr rfl, Or.inl rfl, ?_, ?_⟩
      · have := h.slope_anti hθ0 hθ hle
        change 0 ≤ M.slope θ0 - M.slope θ
        linarith
      · have := mul_le_mul_of_nonneg_right hle (M.c_pos _ hq2).le
        unfold slope
        linarith
  have hsub : Set.Icc a b ⊆ Set.Icc M.D.lo M.D.hi := fun x hx =>
    ⟨haI.1.trans hx.1, hx.2.trans hbI.2⟩
  have hqab : M.qSB b ≤ M.qSB a := hanti.antitoneOn haI hbI hab
  have hqb := (hpos b hbI).2
  have hqa := (hpos a haI).2
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hqab)
    (hC.cont.mono fun x hx => Set.mem_Ici.2 (hqb.le.trans hx.1))
  have hyM : OutputMax (fun q => M.slope θ0 * q - θ * M.c q) y := by
    refine ⟨hqb.le.trans hy.1, fun x hx => ?_⟩
    rcases le_total x (M.qSB b) with h1 | h1
    · have h2 := hC.le_tangent hqb hx
      have h3 := mul_nonneg e1 (sub_nonneg.2 h1)
      have h4 := hymax (Set.left_mem_Icc.2 hqab)
      simp only [Set.mem_ofPred_eq] at h2 h4 ⊢
      linarith
    · rcases le_total x (M.qSB a) with h5 | h5
      · exact hymax ⟨h1, h5⟩
      · have h2 := hC.le_tangent hqa hx
        have h3 := mul_nonneg (neg_nonneg.2 e2) (sub_nonneg.2 h5)
        have h4 := hymax (Set.right_mem_Icc.2 hqab)
        simp only [Set.mem_ofPred_eq] at h2 h4 ⊢
        linarith
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc' hab (hQ.mono hsub) hy
  have hsI := hsub hs
  have k1 := tangent_below h hsI hθ0
  have k2 := sb_incentive h.hazard hθ hsI
  have k3 := hyM.2 q hq
  rw [← hsy] at k3 hyM
  simp only at k3
  have hself : M.tangent θ (M.qSB θ) = M.tSB θ := by simp [tangent]
  unfold tangent at k1 ⊢
  refine ⟨by linarith, by simp, fun heq => ?_⟩
  -- equality forces the second-best output
  have hsθ : s = θ := by
    by_contra hne
    obtain ⟨T, hT⟩ := claim_9_tariff h.hazard h.interior
    have h1 := (hT θ hθ).2.1 s hsI hne
    rw [(hT s hsI).1, (hT θ hθ).1] at h1
    linarith
  rw [hsθ] at hyM k3 k1
  have h2 : q = M.qSB θ := by
    by_contra hne
    have := hC.max_strict hyM hq hne
    linarith
  have h3 := hC.foc_of_max hq1 hyM
  refine ⟨h2, ?_⟩
  change M.slope θ0 = θ * M.c' (M.qSB θ)
  linarith

/-- **Proposition 9.6** (Laffont-Martimort, p. 349). Let the surplus be linear, `S'' = 0`, let
`F(θ)/(θ f(θ))` be nondecreasing and the density continuous, and let all types produce. Then the
hypotheses `ConvexCase` hold: the monotone hazard rate property follows, the schedule is convex, and
the menu of its tangents implements the second-best allocation as the best choice of each type among
all tangents and all outputs. -/
theorem proposition_9_6 {k : ℝ} (hS : ∀ q, 0 < q → M.S' q = k)
    (hF : MonotoneOn (fun θ => M.D.cdf θ / (θ * M.D.dens θ)) (Set.Icc M.D.lo M.D.hi))
    (hc : ContinuousOn M.D.dens (Set.Icc M.D.lo M.D.hi)) (hI : M.Interior) :
    M.ConvexCase ∧
      (∀ T : ℝ → ℝ, (∀ θ ∈ Set.Icc M.D.lo M.D.hi, T (M.qSB θ) = M.tSB θ) →
        ConvexOn ℝ (Set.Icc (M.qSB M.D.hi) (M.qSB M.D.lo)) T) ∧
      ∀ θ ∈ Set.Icc M.D.lo M.D.hi, ∀ θ0 ∈ Set.Icc M.D.lo M.D.hi, ∀ q, 0 ≤ q →
        M.tangent θ0 q - θ * M.c q ≤ M.tangent θ (M.qSB θ) - θ * M.c (M.qSB θ) ∧
          (M.tangent θ0 q - θ * M.c q = M.tangent θ (M.qSB θ) - θ * M.c (M.qSB θ) →
            q = M.qSB θ) := by
  have hk : 0 < k := by
    have := M.S_pos 1 one_pos
    rwa [hS 1 one_pos] at this
  have hpos : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 < θ := fun θ hθ => M.lo_pos.trans_le hθ.1
  have hnn : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ M.D.cdf θ / (θ * M.D.dens θ) := by
    intro θ hθ
    have h1 := hF (Set.left_mem_Icc.2 M.D.lo_lt_hi.le) hθ hθ.1
    simp only at h1
    rwa [(cdf_ends M.D).1, zero_div] at h1
  have e : ∀ θ ∈ Set.Icc M.D.lo M.D.hi,
      M.D.cdf θ / M.D.dens θ = θ * (M.D.cdf θ / (θ * M.D.dens θ)) := by
    intro θ hθ
    have := (hpos θ hθ).ne'
    rw [mul_div_assoc', mul_div_mul_left _ _ this]
  have hM : MonotoneHazard M.D := by
    intro x hx y hy hxy
    simp only
    rw [e x hx, e y hy]
    exact mul_le_mul hxy (hF hx hy hxy) (hnn x hx) (hpos y hy).le
  obtain ⟨hq, -, -, -⟩ := schedule_facts hM hI
  have hslope : ∀ θ ∈ Set.Icc M.D.lo M.D.hi,
      M.slope θ = k / (1 + M.D.cdf θ / (θ * M.D.dens θ)) := by
    intro θ hθ
    have h1 := equation_9_43 hθ (hq θ hθ).2
    rw [hS _ (hq θ hθ).2, e θ hθ] at h1
    have h2 : 0 < 1 + M.D.cdf θ / (θ * M.D.dens θ) := by linarith [hnn θ hθ]
    rw [slope, eq_div_iff h2.ne', h1]
    ring
  have hcase : M.ConvexCase := by
    refine ⟨hM, hc, hI, fun x hx y hy hxy => ?_⟩
    rw [hslope x hx, hslope y hy]
    exact div_le_div_of_nonneg_left hk.le (by linarith [hnn x hx])
      (by linarith [hF hx hy hxy])
  refine ⟨hcase, fun T hT => (claim_9_schedule_convex hcase hT).2, fun θ hθ θ0 hθ0 q hq0 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := claim_9_tangent_menu hcase hθ hθ0 hq0
  rw [h2]
  exact ⟨h1, fun h4 => (h3 h4).1⟩

end LinearMenuModel

/-! ### Second derivatives of the schedule -/

/-- **(9.47)** (Laffont-Martimort, p. 348). Let the output schedule `Q` have the derivative `dq ≠ 0`
at `θ`, with a local inverse `ψ` that is continuous at `Q(θ)`, let `c'` have the derivative `c2`
there, and let `T'` satisfy (9.46), `T'(q) = ψ(q) c'(q)`, near `Q(θ)`. Then `T''(Q(θ)) = c'/q̇ + θ
c''`. -/
theorem equation_9_47 {Q ψ c' T' : ℝ → ℝ} {θ dq c2 : ℝ} (hQ : HasDerivAt Q dq θ) (hdq : dq ≠ 0)
    (hψ : ContinuousAt ψ (Q θ)) (hψθ : ψ (Q θ) = θ) (hinv : ∀ᶠ q in nhds (Q θ), Q (ψ q) = q)
    (hc : HasDerivAt c' c2 (Q θ)) (hT : ∀ᶠ q in nhds (Q θ), T' q = ψ q * c' q) :
    HasDerivAt T' (c' (Q θ) / dq + θ * c2) (Q θ) := by
  have h1 : HasDerivAt ψ dq⁻¹ (Q θ) :=
    HasDerivAt.of_local_left_inverse hψ (by rwa [hψθ]) hdq hinv
  refine ((h1.mul hc).congr_of_eventuallyEq hT).congr_deriv ?_
  rw [hψθ, div_eq_mul_inv]
  ring

/-- **(9.48)** (Laffont-Martimort, p. 348), from (9.43): if `S'(Q(x)) = (x + H(x)) c'(Q(x))` near
`θ`, where `H = F/f`, then `q̇/c' = (1 + H') / (S'' - c'' S'/c')`. -/
theorem equation_9_48 {Q S' c' H : ℝ → ℝ} {θ dq s2 c2 h1 : ℝ} (hQ : HasDerivAt Q dq θ)
    (hS : HasDerivAt S' s2 (Q θ)) (hc : HasDerivAt c' c2 (Q θ)) (hH : HasDerivAt H h1 θ)
    (hfoc : ∀ᶠ x in nhds θ, S' (Q x) = (x + H x) * c' (Q x)) (hc0 : c' (Q θ) ≠ 0)
    (hne : s2 - c2 * S' (Q θ) / c' (Q θ) ≠ 0) :
    dq / c' (Q θ) = (1 + h1) / (s2 - c2 * S' (Q θ) / c' (Q θ)) := by
  have d1 := hS.comp θ hQ
  have d2 := ((hasDerivAt_id' θ).add hH).mul (hc.comp θ hQ)
  have d3 := (d1.congr_of_eventuallyEq (hfoc.mono fun x hx => hx.symm)).unique d2
  have hfoc0 := hfoc.self_of_nhds
  rw [div_eq_div_iff hc0 hne]
  have e : c2 * S' (Q θ) / c' (Q θ) = (θ + H θ) * c2 := by
    rw [hfoc0]; field_simp
  simp only [Function.comp_apply, Pi.add_apply] at d3
  rw [e]
  linarith

/-- **(9.49)** (Laffont-Martimort, p. 349), from (9.47) and (9.48): with `H = F/f`,
`T'' = c''/(1 + H') (θ H' - H + S''/c'')`. In particular, when `S'' = 0` and `c'' > 0`, `T'' > 0`
iff `θ H' > H`, the condition that `F/(θ f)` has a positive derivative. -/
theorem equation_9_49 {θ dq s1 s2 c1 c2 H h1 : ℝ} (hc1 : c1 ≠ 0) (hc2 : 0 < c2)
    (hh : 0 < 1 + h1) (hfoc : s1 = (θ + H) * c1)
    (h48 : dq / c1 = (1 + h1) / (s2 - c2 * s1 / c1)) :
    c1 / dq + θ * c2 = c2 / (1 + h1) * (θ * h1 - H + s2 / c2) ∧
      (s2 = 0 → (0 < c1 / dq + θ * c2 ↔ H < θ * h1)) := by
  have e : c2 * s1 / c1 = (θ + H) * c2 := by rw [hfoc]; field_simp
  rw [e] at h48
  have h2 : c1 / dq = (s2 - (θ + H) * c2) / (1 + h1) := by
    have := congrArg Inv.inv h48
    rwa [inv_div, inv_div] at this
  have h3 : c1 / dq + θ * c2 = c2 / (1 + h1) * (θ * h1 - H + s2 / c2) := by
    rw [h2]; field_simp; ring
  refine ⟨h3, fun hs => ?_⟩
  rw [h3, hs, zero_div, add_zero, mul_pos_iff_of_pos_left (div_pos hc2 hh)]
  constructor <;> intro h <;> linarith

/-- **(9.51)-(9.52)** (Laffont-Martimort, p. 349). The derivatives of the agent's objective
`T(q₀) + T'(q₀)(q - q₀) - θ c(q)` with respect to `q` and to `q₀`. -/
theorem equation_9_51_52 {T T' c : ℝ → ℝ} {θ q q0 T2 c1 : ℝ} (hT : HasDerivAt T (T' q0) q0)
    (hT' : HasDerivAt T' T2 q0) (hc : HasDerivAt c c1 q) :
    HasDerivAt (fun q => T q0 + T' q0 * (q - q0) - θ * c q) (T' q0 - θ * c1) q ∧
      HasDerivAt (fun q0 => T q0 + T' q0 * (q - q0) - θ * c q) (T2 * (q - q0)) q0 := by
  constructor
  · have h := (((hasDerivAt_id' q).sub_const q0).const_mul (T' q0)).const_add (T q0)
    exact (h.sub (hc.const_mul θ)).congr_deriv (by ring)
  · have h := hT.add (hT'.mul ((hasDerivAt_id' q0).const_sub q))
    exact (h.sub_const (θ * c q)).congr_deriv (by ring)

/-- **(9.53), corrected** (Laffont-Martimort, p. 349). At `q = q₀` the second derivatives of the
agent's objective are `-θ c''`, `T''` and `-T''`: the lower right entry of the Hessian is `-T''`,
not `T''`. The corrected matrix is negative definite iff `T'' > 0` and `θ c'' > T''`. -/
theorem equation_9_53 {T' T2 c' : ℝ → ℝ} {θ q c2 : ℝ} (hT' : HasDerivAt T' (T2 q) q)
    (hT2 : ContinuousAt T2 q) (hc : HasDerivAt c' c2 q) :
    HasDerivAt (fun x => T' q - θ * c' x) (-(θ * c2)) q ∧
      HasDerivAt (fun q0 => T' q0 - θ * c' q) (T2 q) q ∧
      HasDerivAt (fun x => T2 q * (x - q)) (T2 q) q ∧
      HasDerivAt (fun q0 => T2 q0 * (q - q0)) (-T2 q) q ∧
      ((∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
        -(θ * c2) * u ^ 2 + 2 * T2 q * (u * v) + -T2 q * v ^ 2 < 0) ↔
          0 < T2 q ∧ T2 q < θ * c2) := by
  refine ⟨?_, hT'.sub_const _, ?_, ?_, ?_⟩
  · simpa using (hc.const_mul θ).const_sub (T' q)
  · simpa using ((hasDerivAt_id' q).sub_const q).const_mul (T2 q)
  · rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Filter.Tendsto (fun x => -T2 x) (nhdsWithin q {q}ᶜ) (nhds (-T2 q)) :=
      hT2.neg.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x - q ≠ 0 := sub_ne_zero.2 hx
    rw [slope_def_field]
    field_simp
    ring
  · constructor
    · intro h
      have h1 := h 0 1 (Or.inr one_ne_zero)
      have h2 := h 1 1 (Or.inl one_ne_zero)
      constructor <;> linarith
    · rintro ⟨h1, h2⟩ u v huv
      have e : -(θ * c2) * u ^ 2 + 2 * T2 q * (u * v) + -T2 q * v ^ 2 =
          -((θ * c2 - T2 q) * u ^ 2 + T2 q * (u - v) ^ 2) := by ring
      rw [e, neg_lt_zero]
      by_cases hu : u = 0
      · have hv : v ≠ 0 := huv.resolve_left fun h => h hu
        rw [hu]
        have := mul_pos h1 (sq_pos_of_ne_zero hv)
        nlinarith
      · have := mul_pos (sub_pos.2 h2) (sq_pos_of_ne_zero hu)
        have := mul_nonneg h1.le (sq_nonneg (u - v))
        linarith

/-- **The Hessian as printed in (9.53) is never negative definite** when `T'' > 0`
(Laffont-Martimort, p. 349), whatever `θ c''`. -/
theorem equation_9_53_printed_false {A B : ℝ} (hB : 0 < B) :
    ¬ ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → -A * u ^ 2 + 2 * B * (u * v) + B * v ^ 2 < 0 := by
  intro h
  have := h 0 1 (Or.inr one_ne_zero)
  linarith

/-- The remaining condition `θ c'' > T''` for (9.53) follows from (9.47), since `q̇ < 0`
(Laffont-Martimort, p. 349). -/
theorem claim_9_hessian_condition {θ dq c1 c2 : ℝ} (hc1 : 0 < c1) (hdq : dq < 0) :
    c1 / dq + θ * c2 < θ * c2 := by
  linarith [div_neg_of_pos_of_neg hc1 hdq]

/-- **Remark, noise** (Laffont-Martimort, p. 350): if payments depend on `q + ε`, where `ε` has mean
zero, the expected payment from a linear contract is the payment without noise. So the agent's
choice problem, and hence the implemented allocation, does not change. -/
theorem claim_9_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε : Ω → ℝ} (hε : Integrable ε μ) (h0 : ∫ ω, ε ω ∂μ = 0) (M : LinearMenuModel) (θ0 q : ℝ) :
    ∫ ω, M.tangent θ0 (q + ε ω) ∂μ = M.tangent θ0 q := by
  have e : ∀ ω, M.tangent θ0 (q + ε ω) = M.tangent θ0 q + M.slope θ0 * ε ω := by
    intro ω
    simp only [LinearMenuModel.tangent]
    ring
  simp only [e]
  rw [integral_add (integrable_const _) (hε.const_mul _), integral_const_mul, h0]
  simp

/-- An instance of the model: `S(q) = q`, `c(q) = q²/2`, types uniform on `[1, 2]`. -/
noncomputable def linearMenuExample : LinearMenuModel where
  S := fun q => q
  S' := fun _ => 1
  c := fun q => q ^ 2 / 2
  c' := fun q => q
  D := MWG.MechanismDesign.uniformDensity 1 2 one_lt_two
  S_zero := rfl
  S_cont := continuousOn_id
  S_deriv := fun q _ => hasDerivAt_id' q
  S_pos := fun _ _ => one_pos
  S_anti := fun _ _ _ _ _ => le_rfl
  c_zero := by norm_num
  c_cont := by fun_prop
  c_deriv := fun q _ => ((hasDerivAt_pow 2 q).div_const 2).congr_deriv (by norm_num)
  c_pos := fun _ h => h
  c_mono := fun _ _ _ _ h => h
  lo_pos := one_pos
  attain := ⟨2, two_pos, by change (1 : ℝ) < 1 * 2; norm_num⟩

/-- The example satisfies all hypotheses of Proposition 9.6; its second-best output is
`q^SB(θ) = 1/(2θ - 1)`. -/
theorem linearMenuExample_facts : (∀ q, 0 < q → linearMenuExample.S' q = 1) ∧
    MonotoneOn (fun θ => linearMenuExample.D.cdf θ / (θ * linearMenuExample.D.dens θ))
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) ∧
    ContinuousOn linearMenuExample.D.dens
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) ∧
    linearMenuExample.Interior ∧ linearMenuExample.ConvexCase ∧
    ∀ θ ∈ Set.Icc (1 : ℝ) 2, linearMenuExample.qSB θ = 1 / (2 * θ - 1) := by
  have hdens : ∀ θ ∈ Set.Icc (1 : ℝ) 2, linearMenuExample.D.dens θ = 1 := fun θ hθ => by
    change (Set.Icc (1 : ℝ) 2).indicator (fun _ => ((2 : ℝ) - 1)⁻¹) θ = 1
    rw [Set.indicator_of_mem hθ]; norm_num
  have hv : ∀ θ ∈ Set.Icc (1 : ℝ) 2, virtualCost linearMenuExample.D θ = 2 * θ - 1 :=
    fun θ hθ => (uniform_continuum.2.2 θ hθ).1
  have hcdf : ∀ θ ∈ Set.Icc (1 : ℝ) 2, linearMenuExample.D.cdf θ = θ - 1 := fun θ hθ => by
    have := hv θ hθ
    rw [virtualCost, hdens θ hθ, div_one] at this
    linarith
  have h1 : ∀ q, 0 < q → linearMenuExample.S' q = 1 := fun _ _ => rfl
  have h2 : MonotoneOn (fun θ => linearMenuExample.D.cdf θ / (θ * linearMenuExample.D.dens θ))
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Icc (1 : ℝ) 2 := hx
    have hy' : y ∈ Set.Icc (1 : ℝ) 2 := hy
    have hx0 : 0 < x := one_pos.trans_le hx'.1
    have hy0 : 0 < y := one_pos.trans_le hy'.1
    simp only
    rw [hcdf x hx', hcdf y hy', hdens x hx', hdens y hy', mul_one, mul_one,
      div_le_div_iff₀ hx0 hy0]
    linarith
  have h3 : ContinuousOn linearMenuExample.D.dens
      (Set.Icc linearMenuExample.D.lo linearMenuExample.D.hi) :=
    continuousOn_const.congr (f := fun _ => (1 : ℝ)) fun θ hθ => hdens θ hθ
  have h4 : linearMenuExample.Interior := by
    refine ⟨1 / 4, by norm_num, ?_⟩
    have : virtualCost linearMenuExample.D linearMenuExample.D.hi = 2 * 2 - 1 :=
      hv 2 ⟨by norm_num, le_rfl⟩
    rw [this]
    change (2 * 2 - 1 : ℝ) * (1 / 4) < 1
    norm_num
  have h5 := (LinearMenuModel.proposition_9_6 h1 h2 h3 h4).1
  refine ⟨h1, h2, h3, h4, h5, fun θ hθ => ?_⟩
  have h6 := ((LinearMenuModel.schedule_facts h5.hazard h4).1 θ hθ).2
  have h7 := LinearMenuModel.equation_9_43 (M := linearMenuExample) hθ h6
  rw [hcdf θ hθ, hdens θ hθ, div_one] at h7
  have h8 : (1 : ℝ) = (θ + (θ - 1)) * linearMenuExample.qSB θ := h7
  rw [eq_div_iff (by linarith [hθ.1])]
  linarith

end Incentives.LimitsExtensions
