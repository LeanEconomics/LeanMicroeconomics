/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.ContinuumTariff

/-!
# Menus of linear contracts under adverse selection: the second best (Section 9.6.1)

Laffont and Martimort, pp. 346-347. Types are continuously distributed on `[θ̲, θ̄]`, and the cost
of output is `θ c(q)` with `c` convex.

* `LinearMenuModel`: the model. The effort `x = c(q)` turns it into the model of Appendix 2.1 with
  the surplus function `S ∘ c⁻¹` (`effortSurplus`).
* `LinearMenuModel.claim_9_second_best`: the optimal mechanism among all mechanisms.
* `LinearMenuModel.equation_9_43`, `LinearMenuModel.equation_9_44`: its output and rent.
* `LinearMenuModel.claim_9_tariff`: the nonlinear schedule, (9.45) and (9.46).
* `LinearMenuModel.schedule_facts`: with a continuous density the schedule of outputs is continuous,
  positive and strictly decreasing.
-/

namespace Incentives.LimitsExtensions

open Incentives.RentExtraction MeasureTheory

/-- **The model of Section 9.6.1** (Laffont-Martimort, p. 346). The surplus `S` is concave, possibly
linear, and `c` is strictly convex. `attain` ensures that the most efficient type's first best
exists. -/
structure LinearMenuModel where
  /-- The surplus. -/
  S : ℝ → ℝ
  /-- The marginal surplus. -/
  S' : ℝ → ℝ
  /-- The cost function; the cost of the type `θ` is `θ c(q)`. -/
  c : ℝ → ℝ
  /-- The marginal cost function. -/
  c' : ℝ → ℝ
  /-- The distribution of types. -/
  D : MWG.MechanismDesign.TypeDensity
  S_zero : S 0 = 0
  S_cont : ContinuousOn S (Set.Ici 0)
  S_deriv : ∀ q, 0 < q → HasDerivAt S (S' q) q
  S_pos : ∀ q, 0 < q → 0 < S' q
  S_anti : AntitoneOn S' (Set.Ioi 0)
  c_zero : c 0 = 0
  c_cont : ContinuousOn c (Set.Ici 0)
  c_deriv : ∀ q, 0 < q → HasDerivAt c (c' q) q
  c_pos : ∀ q, 0 < q → 0 < c' q
  c_mono : StrictMonoOn c' (Set.Ioi 0)
  lo_pos : 0 < D.lo
  attain : ∃ b, 0 < b ∧ S' b < D.lo * c' b

namespace LinearMenuModel

variable (M : LinearMenuModel)

theorem c_strictMonoOn : StrictMonoOn M.c (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) M.c_cont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(M.c_deriv x hx).deriv]
  exact M.c_pos x hx

theorem c_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ M.c q := by
  have := M.c_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hq) hq
  rwa [M.c_zero] at this

/-- Minus the cost belongs to the class of concave functions of Chapter 2, also after adding a
linear term and scaling. -/
theorem linear_sub_cost (m : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ConcaveFn (fun q => m * q - θ * M.c q) (fun q => m - θ * M.c' q) where
  cont := (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul M.c_cont)
  deriv q hq := by
    have h := ((hasDerivAt_id' q).const_mul m).sub ((M.c_deriv q hq).const_mul θ)
    rw [mul_one] at h
    exact h
  anti x hx y hy hxy := by
    have := mul_lt_mul_of_pos_left (M.c_mono hx hy hxy) hθ
    simp only
    linarith

/-- Every nonnegative effort is the cost of some output. -/
theorem c_surj {x : ℝ} (hx : 0 ≤ x) : ∃ q, 0 ≤ q ∧ M.c q = x := by
  have h1 := M.c_pos 1 one_pos
  set b := 1 + x / M.c' 1 with hb
  have hb0 : 0 ≤ b := by positivity
  have h2 := (M.linear_sub_cost 0 one_pos).le_tangent one_pos hb0
  have h3 : M.c' 1 * (b - 1) = x := by rw [hb]; field_simp; ring
  have h4 := M.c_nonneg zero_le_one
  obtain ⟨q, hq, hqx⟩ := intermediate_value_Icc hb0 (M.c_cont.mono fun y hy => Set.mem_Ici.2 hy.1)
    (show x ∈ Set.Icc (M.c 0) (M.c b) from ⟨by rw [M.c_zero]; exact hx, by linarith⟩)
  exact ⟨q, hq.1, hqx⟩

/-- The output that costs the effort `x`. -/
noncomputable def costInv (x : ℝ) : ℝ :=
  open Classical in if h : ∃ q, 0 ≤ q ∧ M.c q = x then h.choose else 0

theorem costInv_spec {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.costInv x ∧ M.c (M.costInv x) = x := by
  have h := M.c_surj hx
  unfold costInv
  split_ifs
  exact h.choose_spec

theorem costInv_c {q : ℝ} (hq : 0 ≤ q) : M.costInv (M.c q) = q := by
  have h := M.costInv_spec (M.c_nonneg hq)
  exact M.c_strictMonoOn.injOn (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 hq) h.2

theorem costInv_strictMonoOn : StrictMonoOn M.costInv (Set.Ici 0) := by
  intro x hx y hy hxy
  have h1 := M.costInv_spec (Set.mem_Ici.1 hx)
  have h2 := M.costInv_spec (Set.mem_Ici.1 hy)
  refine (M.c_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 h1.1) (Set.mem_Ici.2 h2.1)).1 ?_
  rwa [h1.2, h2.2]

theorem costInv_zero : M.costInv 0 = 0 := by
  have := M.costInv_c le_rfl
  rwa [M.c_zero] at this

theorem costInv_pos {x : ℝ} (hx : 0 < x) : 0 < M.costInv x := by
  have := M.costInv_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx.le) hx
  rwa [M.costInv_zero] at this

theorem costInv_image : M.costInv '' Set.Ici 0 = Set.Ici 0 := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (M.costInv_spec hx).1
  · intro hq
    exact ⟨M.c q, M.c_nonneg hq, M.costInv_c hq⟩

theorem costInv_continuousOn : ContinuousOn M.costInv (Set.Ici 0) := by
  intro x hx
  rcases (Set.mem_Ici.1 hx).eq_or_lt with h | h
  · rw [← h]
    refine continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin
      M.costInv_strictMonoOn.monotoneOn self_mem_nhdsWithin ?_
    rw [M.costInv_image, M.costInv_zero]
    exact self_mem_nhdsWithin
  · refine (continuousAt_of_monotoneOn_of_image_mem_nhds M.costInv_strictMonoOn.monotoneOn
      (Ici_mem_nhds h) ?_).continuousWithinAt
    rw [M.costInv_image]
    exact Ici_mem_nhds (M.costInv_pos h)

theorem costInv_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt M.costInv (M.c' (M.costInv x))⁻¹ x := by
  have hp := M.costInv_pos hx
  refine HasDerivAt.of_local_left_inverse
    (M.costInv_continuousOn.continuousAt (Ici_mem_nhds hx)) (M.c_deriv _ hp)
    (M.c_pos _ hp).ne' ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (M.costInv_spec hy.le).2

/-- The surplus as a function of the effort `x = c(q)`. -/
noncomputable def effortSurplus (x : ℝ) : ℝ := M.S (M.costInv x)

/-- The marginal surplus of effort, `S'(q)/c'(q)`. -/
noncomputable def effortMarginal (x : ℝ) : ℝ := M.S' (M.costInv x) / M.c' (M.costInv x)

/-- In terms of effort the model satisfies the standing assumptions of Chapter 2. -/
theorem effortSurplus_fn : SurplusFn M.effortSurplus M.effortMarginal where
  zero := by rw [effortSurplus, M.costInv_zero, M.S_zero]
  cont := M.S_cont.comp M.costInv_continuousOn fun _ hx => Set.mem_Ici.2 (M.costInv_spec hx).1
  deriv x hx := by
    have h := (M.S_deriv _ (M.costInv_pos hx)).comp x (M.costInv_deriv hx)
    exact h.congr_deriv (by rw [effortMarginal, div_eq_mul_inv])
  pos x hx := div_pos (M.S_pos _ (M.costInv_pos hx)) (M.c_pos _ (M.costInv_pos hx))
  anti x hx y hy hxy := by
    have hx' := M.costInv_pos (Set.mem_Ioi.1 hx)
    have hy' := M.costInv_pos (Set.mem_Ioi.1 hy)
    have hlt := M.costInv_strictMonoOn (Set.mem_Ici.2 (Set.mem_Ioi.1 hx).le)
      (Set.mem_Ici.2 (Set.mem_Ioi.1 hy).le) hxy
    have h1 := M.S_anti (Set.mem_Ioi.2 hx') (Set.mem_Ioi.2 hy') hlt.le
    have h2 := M.c_mono (Set.mem_Ioi.2 hx') (Set.mem_Ioi.2 hy') hlt
    simp only [effortMarginal]
    exact div_lt_div₀' h1 h2 (M.S_pos _ hx') (M.c_pos _ hx')

theorem effort_attain : ∃ b, 0 < b ∧ M.effortMarginal b < M.D.lo := by
  obtain ⟨b, hb, h⟩ := M.attain
  have hc : 0 < M.c b := by
    have := M.c_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hb.le) hb
    rwa [M.c_zero] at this
  refine ⟨M.c b, hc, ?_⟩
  rw [effortMarginal, M.costInv_c hb.le, div_lt_iff₀ (M.c_pos b hb)]
  exact h

/-- The second-best effort. -/
noncomputable def effort (θ : ℝ) : ℝ := sbOutput M.effortSurplus M.D θ

/-- The second-best output `q^SB(θ)`. -/
noncomputable def qSB (θ : ℝ) : ℝ := M.costInv (M.effort θ)

/-- The transfer `t^SB(θ)`. -/
noncomputable def tSB (θ : ℝ) : ℝ := (sbMechanism M.effortSurplus M.D).2 θ

/-- Feasible mechanisms `(q, t)`: nonnegative outputs, all incentive constraints and all
participation constraints. -/
def Feasible (m : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ m.1 θ) ∧
    (∀ θ ∈ Set.Icc M.D.lo M.D.hi, ∀ θ' ∈ Set.Icc M.D.lo M.D.hi,
      m.2 θ' - θ * M.c (m.1 θ') ≤ m.2 θ - θ * M.c (m.1 θ)) ∧
    ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ m.2 θ - θ * M.c (m.1 θ)

variable {M}

theorem effort_spec {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) :
    OutputMax (fun x => M.effortSurplus x - virtualCost M.D θ * x) (M.effort θ) :=
  sbOutput_spec M.effortSurplus_fn M.effort_attain hθ

theorem qSB_facts {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) :
    0 ≤ M.qSB θ ∧ M.c (M.qSB θ) = M.effort θ := M.costInv_spec (effort_spec hθ).1

/-- **The second best** (Laffont-Martimort, p. 346). Under the monotone hazard rate property
`(q^SB, t^SB)` is optimal among all mechanisms that satisfy the incentive and participation
constraints of all types. -/
theorem claim_9_second_best (hM : MonotoneHazard M.D) :
    IsBest M.Feasible (screenPayoff M.S M.D) (M.qSB, M.tSB) := by
  have hle := M.D.lo_lt_hi.le
  have hS := M.effortSurplus_fn
  have h := (claim_2_continuum_optimal_iff hS M.effort_attain hM).1
  have hpay : ∀ m : (ℝ → ℝ) × (ℝ → ℝ), (∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 ≤ m.1 θ) →
      screenPayoff M.S M.D m = screenPayoff M.effortSurplus M.D (fun θ => M.c (m.1 θ), m.2) := by
    intro m hm
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    simp only [effortSurplus, M.costInv_c (hm θ hθ)]
  have hfeas : ∀ m : (ℝ → ℝ) × (ℝ → ℝ), M.Feasible m →
      ScreenFeasible M.D (fun θ => M.c (m.1 θ), m.2) := fun m hm =>
    ⟨fun θ hθ => M.c_nonneg (hm.1 θ hθ), hm.2.1, hm.2.2⟩
  have hf := h.1
  have e : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, (sbMechanism M.effortSurplus M.D).1 θ = M.c (M.qSB θ) :=
    fun θ hθ => (qSB_facts hθ).2.symm
  refine ⟨⟨fun θ hθ => (qSB_facts hθ).1, fun θ hθ θ' hθ' => ?_, fun θ hθ => ?_⟩,
    fun m hm => ?_⟩
  · have := hf.2.1 θ hθ θ' hθ'
    rw [e θ hθ, e θ' hθ'] at this
    exact this
  · have := hf.2.2 θ hθ
    rw [e θ hθ] at this
    exact this
  · rw [hpay m hm.1, hpay _ fun θ hθ => (qSB_facts hθ).1]
    refine (h.2 _ (hfeas m hm)).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le hle] at hθ
    simp only [tSB]
    rw [← e θ hθ]

/-- **(9.43)** (Laffont-Martimort, p. 346). A positive second-best output satisfies
`S'(q) = (θ + F(θ)/f(θ)) c'(q)`. -/
theorem equation_9_43 {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) (hq : 0 < M.qSB θ) :
    M.S' (M.qSB θ) = (θ + M.D.cdf θ / M.D.dens θ) * M.c' (M.qSB θ) := by
  have hx : 0 < M.effort θ := by
    rcases (effort_spec hθ).1.eq_or_lt with e | e
    · rw [qSB, ← e, M.costInv_zero] at hq
      exact absurd hq (lt_irrefl _)
    · exact e
  have h := (M.effortSurplus_fn.output_iff_foc hx).1 (effort_spec hθ)
  rwa [effortMarginal, div_eq_iff (M.c_pos _ (M.costInv_pos hx)).ne'] at h

/-- **(9.44)** (Laffont-Martimort, p. 347). The rent of the type `θ` is `∫_θ^θ̄ c(q^SB(x)) dx`. -/
theorem equation_9_44 (hM : MonotoneHazard M.D) {θ : ℝ} (hθ : θ ∈ Set.Icc M.D.lo M.D.hi) :
    M.tSB θ - θ * M.c (M.qSB θ) = ∫ x in θ..M.D.hi, M.c (M.qSB x) := by
  have h := (equation_2_144 M.effortSurplus_fn M.effort_attain hM hθ).1
  have e1 : (sbMechanism M.effortSurplus M.D).1 θ = M.c (M.qSB θ) := (qSB_facts hθ).2.symm
  rw [e1] at h
  rw [tSB, h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ.2] at hx
  exact (qSB_facts ⟨hθ.1.trans hx.1, hx.2⟩).2.symm

/-- The least efficient type's output is positive: `S'` exceeds the virtual marginal cost somewhere.
It is implied by the Inada condition. -/
def Interior (M : LinearMenuModel) : Prop :=
  ∃ a, 0 < a ∧ virtualCost M.D M.D.hi * M.c' a < M.S' a

/-- Under the monotone hazard rate property and `Interior`, all outputs are positive and output is
strictly decreasing in the type (Laffont-Martimort, p. 347, "invertible"). If the density is
continuous, output is continuous. -/
theorem schedule_facts (hM : MonotoneHazard M.D) (hI : M.Interior) :
    (∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 < M.effort θ ∧ 0 < M.qSB θ) ∧
      StrictAntiOn M.effort (Set.Icc M.D.lo M.D.hi) ∧
      StrictAntiOn M.qSB (Set.Icc M.D.lo M.D.hi) ∧
      (ContinuousOn M.D.dens (Set.Icc M.D.lo M.D.hi) →
        ContinuousOn M.qSB (Set.Icc M.D.lo M.D.hi)) := by
  have hS := M.effortSurplus_fn
  have hhi : M.D.hi ∈ Set.Icc M.D.lo M.D.hi := Set.right_mem_Icc.2 M.D.lo_lt_hi.le
  obtain ⟨n1, n2⟩ := claim_2_no_bunching hS M.effort_attain hM
  have h1 : 0 < M.effort M.D.hi := by
    refine (hS.output_pos_iff (effort_spec hhi)).2 ?_
    obtain ⟨a, ha, h⟩ := hI
    have hc : 0 < M.c a := by
      have := M.c_strictMonoOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha.le) ha
      rwa [M.c_zero] at this
    refine ⟨M.c a, hc, ?_⟩
    rw [effortMarginal, M.costInv_c ha.le, lt_div_iff₀ (M.c_pos a ha)]
    exact h
  have h2 : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, 0 < M.effort θ := fun θ hθ =>
    h1.trans_le (n1 hθ hhi hθ.2)
  have h3 : StrictAntiOn M.effort (Set.Icc M.D.lo M.D.hi) := fun x hx y hy hxy =>
    n2 x hx y hy hxy (h2 x hx)
  refine ⟨fun θ hθ => ⟨h2 θ hθ, M.costInv_pos (h2 θ hθ)⟩, h3, fun x hx y hy hxy =>
    M.costInv_strictMonoOn (Set.mem_Ici.2 (h2 y hy).le) (Set.mem_Ici.2 (h2 x hx).le)
      (h3 hx hy hxy), fun hc => ?_⟩
  exact M.costInv_continuousOn.comp (sbOutput_continuousOn hS M.effort_attain hc)
    fun θ hθ => Set.mem_Ici.2 (h2 θ hθ).le

/-- **The nonlinear schedule, (9.45)-(9.46)** (Laffont-Martimort, p. 347). There is a schedule `T`
of payments with `T(q^SB(θ)) = t^SB(θ)`. From it each type `θ` has `q^SB(θ)` as his only best output
among those offered, and the marginal payment is `T'(q^SB(θ)) = θ c'(q^SB(θ))`, the first-order
condition of his choice. -/
theorem claim_9_tariff (hM : MonotoneHazard M.D) (hI : M.Interior) : ∃ T : ℝ → ℝ,
    ∀ θ ∈ Set.Icc M.D.lo M.D.hi, T (M.qSB θ) = M.tSB θ ∧
      (∀ θ' ∈ Set.Icc M.D.lo M.D.hi, θ' ≠ θ →
        T (M.qSB θ') - θ * M.c (M.qSB θ') < T (M.qSB θ) - θ * M.c (M.qSB θ)) ∧
      HasDerivWithinAt T (θ * M.c' (M.qSB θ)) (M.qSB '' Set.Icc M.D.lo M.D.hi) (M.qSB θ) := by
  classical
  obtain ⟨hpos, hanti, -, -⟩ := schedule_facts hM hI
  have hIC := (sbMechanism_feasible M.effortSurplus_fn M.effort_attain hM).1.2.1
  have hinj := hanti.injOn
  set ψ : ℝ → ℝ := fun x => if h : ∃ θ ∈ Set.Icc M.D.lo M.D.hi, M.effort θ = x then h.choose
    else M.D.lo with hψ
  have hψs : ∀ x ∈ M.effort '' Set.Icc M.D.lo M.D.hi,
      ψ x ∈ Set.Icc M.D.lo M.D.hi ∧ M.effort (ψ x) = x := by
    intro x hx
    have h : ∃ θ ∈ Set.Icc M.D.lo M.D.hi, M.effort θ = x := hx
    simp only [hψ]
    split_ifs
    exact h.choose_spec
  have hψe : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, ψ (M.effort θ) = θ := fun θ hθ =>
    hinj (hψs _ ⟨θ, hθ, rfl⟩).1 hθ (hψs _ ⟨θ, hθ, rfl⟩).2
  have hT : ∀ θ ∈ Set.Icc M.D.lo M.D.hi, (fun x => M.tSB (ψ x)) (M.effort θ) = M.tSB θ :=
    fun θ hθ => by simp only [hψe θ hθ]
  refine ⟨fun q => M.tSB (ψ (M.c q)), fun θ hθ => ⟨?_, fun θ' hθ' hne => ?_, ?_⟩⟩
  · simp only [(qSB_facts hθ).2]; exact hT θ hθ
  · simp only [(qSB_facts hθ).2, (qSB_facts hθ').2]
    exact claim_2_tariff_choice (T := fun x => M.tSB (ψ x)) hIC hanti hT hθ ⟨θ', hθ', rfl⟩
      fun h => hne (hinj hθ' hθ h)
  · have h1 := claim_2_tariff_deriv (T := fun x => M.tSB (ψ x)) hIC hanti hT hψs
      (x := M.effort θ) ⟨θ, hθ, rfl⟩
    have hθe := hψe θ hθ
    have h2 := (M.c_deriv _ (hpos θ hθ).2).hasDerivWithinAt
      (s := M.qSB '' Set.Icc M.D.lo M.D.hi)
    rw [hθe, ← (qSB_facts hθ).2] at h1
    refine h1.comp (M.qSB θ) h2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (qSB_facts hx).2.symm⟩

end LinearMenuModel

end Incentives.LimitsExtensions
