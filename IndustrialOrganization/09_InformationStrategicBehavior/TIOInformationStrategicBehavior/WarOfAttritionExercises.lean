/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.WarOfAttritionSelection

/-!
# Exercises 9.2-9.3: incomplete-information wars of attrition

Tirole, Exercises 9.2 and 9.3 (p. 384), Answers and Hints (pp. 384-385), footnote 67.

* **Exercise 9.2 (Riley 1980).** The expected payoff `v(1 − S(T)) − ∫₀ᵀ S` (`rileyPayoff`,
  `rileyNever`) and its derivative (`rileyPayoff_hasDerivAt`); (i) the first-order condition
  is the printed system `V_jV_i'g(V_i) = 1 − G(V_i)` (`exercise_9_2_i`); (ii) for
  `G(v) = 1 − e^{−v}`, `V₁ = K√t`, `V₂ = (2/K)√t` solve it (`exercise_9_2_ii`) and form an
  equilibrium for every `K > 0`, with global optimality over all dates and never dropping out
  (`exercise_9_2_ii_eqm`, via `riley_best_response`, `rileyExpS`, `rileyPhi`); the printed
  `K = 0` fails (`exercise_9_2_ii_K_zero`).
* **Exercise 9.3 (Kreps-Wilson 1982).** Footnote 67's Bayes limit (`footnote_9_67`); the hazard
  equation `q̇ = q/(a(1 − t))` (`exercise_9_3_i_hazard`); (i) `q_t = k p_t^{b/a}`
  (`exercise_9_3_i`), `k = 1` (`exercise_9_3_i_k`), explicit paths and the common-date
  characterisation (`exercise_9_3_i_path`); (ii) an atom at date 0 is needed off the curve
  (`exercise_9_3_ii_atom`), its size and the posterior jump (`exercise_9_3_ii`, `kwBayes`), and
  the weak types' payoffs with comparative statics in `a`, `b`, `p`, `q`
  (`kwWeak2Payoff`, `exercise_9_3_ii_payoff`).

Departures: the printed `K ∈ [0, +∞)` is corrected to `K > 0`; the atom at date 0 is needed only
when `q₀ ≠ p₀^{b/a}`; the "intuitive arguments" are formalised as first-order conditions of the
explicit expected payoffs.
-/

namespace TIO.InformationStrategicBehavior

/-! ### Exercise 9.2: Riley's war of attrition -/

/-- **Exercise 9.2** (Tirole, p. 384; Riley 1980), the expected payoff of an animal with
valuation `v` that drops out at date `T` (if the rival is still there): it wins the prize with
the probability `1 − S(T)` that the rival has left before `T`, and pays the expected time
`E[min(T, T_j)] = ∫₀ᵀ S(τ)dτ` (`S(τ) = Prob[T_j ≥ τ]`), so the payoff is
`v(1 − S(T)) − ∫₀ᵀ S(τ)dτ` (winner `v − t`, loser `−t`). -/
noncomputable def rileyPayoff (R : SelSurvival) (v T : ℝ) : ℝ :=
  v * (1 - R.S T) - ∫ τ in (0 : ℝ)..T, R.S τ

/-- The payoff of never dropping out when `S(t) → S∞`: `v(1 − S∞) − ∫₀^∞ S(τ)dτ`. -/
noncomputable def rileyNever (R : SelSurvival) (v sinf : ℝ) : ℝ :=
  v * (1 - sinf) - ∫ τ in Set.Ioi (0 : ℝ), R.S τ

/-- The marginal value of waiting in Riley's war of attrition: `−vS'(T) − S(T)`. -/
theorem rileyPayoff_hasDerivAt (R : SelSurvival) (v : ℝ) {T S' : ℝ}
    (hS : HasDerivAt R.S S' T) : HasDerivAt (rileyPayoff R v) (-v * S' - R.S T) T := by
  have hI : HasDerivAt (fun t => ∫ τ in (0 : ℝ)..t, R.S τ) (R.S T) T :=
    intervalIntegral.integral_hasDerivAt_right R.anti.intervalIntegrable
      R.anti.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt
  have h := ((hS.const_sub 1).const_mul v).sub hI
  exact h.congr_deriv (by ring)

/-- **Exercise 9.2(i)** (Tirole, p. 384; Answer p. 385). If, for `t > 0`, the rival `j` is
still in at `t` iff its valuation is at least `V_j(t)` (`S(t) = 1 − G(V_j(t))`), and dropping
out at `T > 0` is locally optimal for the valuation `v = V_i(T)`, then
`V_i(T)V_j'(T)g(V_j(T)) = 1 − G(V_j(T))`: the cost `dt` of waiting equals the prize times the
conditional probability `g(V_j)V_j'dt/(1 − G(V_j))` that the rival gives up. With the roles of
`i` and `j` exchanged this is the printed system `V_j(t)V_i'(t)g(V_i(t)) = 1 − G(V_i(t))`. -/
theorem exercise_9_2_i (R : SelSurvival) {G Vi Vj : ℝ → ℝ} {g Vj' T : ℝ} (hT : 0 < T)
    (hSG : ∀ s, 0 < s → R.S s = 1 - G (Vj s)) (hG : HasDerivAt G g (Vj T))
    (hV : HasDerivAt Vj Vj' T) (hmax : IsLocalMax (rileyPayoff R (Vi T)) T) :
    Vi T * Vj' * g = 1 - G (Vj T) := by
  have hS : HasDerivAt R.S (-(g * Vj')) T := by
    refine ((hG.comp T hV).const_sub 1).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hT] with s hs
    exact hSG s hs
  have h0 := hmax.hasDerivAt_eq_zero (rileyPayoff_hasDerivAt R (Vi T) hS)
  rw [hSG T hT] at h0
  linarith

/-- The survival function `S(t) = e^{−c√t}` of the rival's drop-out date when its valuation is
exponential, `G(v) = 1 − e^{−v}`, and it drops out at `t` when its valuation is `c√t`
(`√t = 0` for `t ≤ 0`, so `S(t) = 1` there). -/
noncomputable def rileyExpS {c : ℝ} (hc : 0 ≤ c) : SelSurvival where
  S t := Real.exp (-c * Real.sqrt t)
  anti a b hab := by
    change Real.exp (-c * Real.sqrt b) ≤ Real.exp (-c * Real.sqrt a)
    have := Real.sqrt_le_sqrt hab
    exact Real.exp_le_exp.mpr (by nlinarith)
  nonneg t := (Real.exp_pos _).le
  le_one t := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg t])
  zero := by simp

/-- The antiderivative `Φ(τ) = −(2/c)(√τ + 1/c)e^{−c√τ}` of `e^{−c√τ}`. -/
noncomputable def rileyPhi (c τ : ℝ) : ℝ :=
  -(2 / c) * (Real.sqrt τ + 1 / c) * Real.exp (-c * Real.sqrt τ)

theorem rileyPhi_hasDerivAt {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    HasDerivAt (rileyPhi c) (Real.exp (-c * Real.sqrt τ)) τ := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h1 := Real.hasDerivAt_sqrt hτ.ne'
  have h := ((h1.add_const (1 / c)).const_mul (-(2 / c))).mul ((h1.const_mul (-c)).exp)
  unfold rileyPhi
  convert h using 1
  field_simp
  ring

theorem rileyPhi_continuous (c : ℝ) : Continuous (rileyPhi c) := by
  unfold rileyPhi
  fun_prop

theorem rileyPhi_tendsto {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (rileyPhi c) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun τ => c * Real.sqrt τ) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hc
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp hsq
  have h3 := ((h1.const_mul (-(2 / c) / c)).add (h2.const_mul (-(2 / c) * (1 / c))))
  simp only [mul_zero, add_zero] at h3
  refine h3.congr (fun τ => ?_)
  unfold rileyPhi
  simp only [Function.comp_apply, pow_one]
  field_simp
  ring_nf

theorem rileyExpS_integral {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in (0 : ℝ)..T, (rileyExpS hc.le).S τ = rileyPhi c T - rileyPhi c 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (rileyPhi_continuous c).continuousOn
    (fun _ hτ => rileyPhi_hasDerivAt hc hτ.1)
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable
      _ _)

theorem rileyExpS_integral_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ τ in Set.Ioi (0 : ℝ), (rileyExpS hc.le).S τ = 2 / c ^ 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (rileyPhi_continuous c).continuousWithinAt (fun τ hτ => rileyPhi_hasDerivAt hc hτ)
    (fun τ _ => (Real.exp_pos _).le) (rileyPhi_tendsto hc)
  refine h.trans ?_
  unfold rileyPhi
  simp only [Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
  field_simp
  ring

/-- Best response against `S(t) = e^{−c√t}`: the animal with valuation `v ≥ 0` drops out at
`T* = (vc/2)²`; this beats every other date `T ≥ 0` and never dropping out (which yields
`v − 2/c²`, the prize surely but at the expected time cost `E[T_j] = 2/c²`). -/
theorem riley_best_response {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 ≤ v) :
    (∀ T, 0 ≤ T → rileyPayoff (rileyExpS hc.le) v T ≤
      rileyPayoff (rileyExpS hc.le) v ((v * c / 2) ^ 2)) ∧
    rileyNever (rileyExpS hc.le) v 0 < rileyPayoff (rileyExpS hc.le) v ((v * c / 2) ^ 2) := by
  set R := rileyExpS hc.le
  set Ts := (v * c / 2) ^ 2 with hTs
  have hsqTs : Real.sqrt Ts = v * c / 2 := Real.sqrt_sq (by positivity)
  set E := rileyPayoff R v
  have hS : ∀ t, 0 < t → HasDerivAt R.S
      (Real.exp (-c * Real.sqrt t) * (-c * (1 / (2 * Real.sqrt t)))) t :=
    fun t ht => ((Real.hasDerivAt_sqrt ht.ne').const_mul (-c)).exp
  have hD : ∀ t, 0 < t → HasDerivAt E
      (Real.exp (-c * Real.sqrt t) * ((v * c - 2 * Real.sqrt t) / (2 * Real.sqrt t))) t := by
    intro t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    refine (rileyPayoff_hasDerivAt R v (hS t ht)).congr_deriv ?_
    change -v * (Real.exp (-c * Real.sqrt t) * (-c * (1 / (2 * Real.sqrt t)))) -
      Real.exp (-c * Real.sqrt t) = _
    field_simp
  have hIcont : Continuous (fun T => ∫ τ in (0 : ℝ)..T, R.S τ) :=
    intervalIntegral.continuous_primitive
      (fun a b => (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable a b) 0
  have hcont : Continuous E := by
    have : Continuous (fun T => v * (1 - Real.exp (-c * Real.sqrt T))) := by fun_prop
    exact this.sub hIcont
  have hmono : MonotoneOn E (Set.Icc 0 Ts) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Ts) hcont.continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hD t ht.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hD t ht.1).deriv]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
      have : Real.sqrt t ≤ v * c / 2 := by
        rw [← hsqTs]
        exact Real.sqrt_le_sqrt ht.2.le
      exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (by linarith))
  have hanti : AntitoneOn E (Set.Ici Ts) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici Ts) hcont.continuousOn
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      have : 0 < t := lt_of_le_of_lt (by positivity) ht
      exact (hD t this).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have h0 : 0 < t := lt_of_le_of_lt (by positivity) ht
      rw [(hD t h0).deriv]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr h0
      have : v * c / 2 ≤ Real.sqrt t := by
        rw [← hsqTs]
        exact Real.sqrt_le_sqrt (le_of_lt ht)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  refine ⟨fun T hT => ?_, ?_⟩
  · rcases le_total T Ts with h | h
    · exact hmono ⟨hT, h⟩ ⟨by positivity, le_rfl⟩ h
    · exact hanti (Set.mem_Ici.mpr le_rfl) (show T ∈ Set.Ici Ts from h) h
  · change v * (1 - 0) - ∫ τ in Set.Ioi (0 : ℝ), R.S τ <
      v * (1 - R.S Ts) - ∫ τ in (0 : ℝ)..Ts, R.S τ
    rw [rileyExpS_integral_Ioi hc, rileyExpS_integral hc (by positivity)]
    change v * (1 - 0) - 2 / c ^ 2 < v * (1 - Real.exp (-c * Real.sqrt Ts)) -
      (rileyPhi c Ts - rileyPhi c 0)
    unfold rileyPhi
    rw [hsqTs]
    simp only [Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
    have he := Real.exp_pos (-c * (v * c / 2))
    have key : v * (1 - Real.exp (-c * (v * c / 2))) -
        (-(2 / c) * (v * c / 2 + 1 / c) * Real.exp (-c * (v * c / 2)) - -(2 / c) * (1 / c)) =
        v - 2 / c ^ 2 + 2 / c ^ 2 * Real.exp (-c * (v * c / 2)) := by
      field_simp
      ring
    rw [key]
    have : 0 < 2 / c ^ 2 * Real.exp (-c * (v * c / 2)) := by positivity
    linarith

/-- **Exercise 9.2(ii)** (Tirole, p. 384; Answer p. 385), the differential equations. For
`G(v) = 1 − e^{−v}` the hazard is `g/(1 − G) = 1`, and for every `K > 0` the exit functions
`V₁(t) = K√t`, `V₂(t) = (2/K)√t` solve the system `V_j V_i' g(V_i) = 1 − G(V_i)`, i.e.
`V₂V₁' = 1` and `V₁V₂' = 1`, at every `t > 0`. -/
theorem exercise_9_2_ii {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => K * Real.sqrt s) (K / (2 * Real.sqrt t)) t ∧
    HasDerivAt (fun s => 2 / K * Real.sqrt s) (1 / (K * Real.sqrt t)) t ∧
    2 / K * Real.sqrt t * (K / (2 * Real.sqrt t)) * Real.exp (-(K * Real.sqrt t)) =
      1 - (1 - Real.exp (-(K * Real.sqrt t))) ∧
    K * Real.sqrt t * (1 / (K * Real.sqrt t)) * Real.exp (-(2 / K * Real.sqrt t)) =
      1 - (1 - Real.exp (-(2 / K * Real.sqrt t))) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := Real.hasDerivAt_sqrt ht.ne'
  refine ⟨(h1.const_mul K).congr_deriv (by field_simp),
    (h1.const_mul (2 / K)).congr_deriv (by field_simp), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- **Exercise 9.2(ii)** (Tirole, p. 384), the continuum of equilibria: for every `K > 0` the
profile `V₁(t) = K√t`, `V₂(t) = (2/K)√t` is an equilibrium. Animal 1 with valuation `v ≥ 0`
faces the survival function `Prob[v₂ ≥ V₂(t)] = e^{−(2/K)√t}` and best-responds (over all dates
and never dropping out) by `T* = (v/K)²`, which is the date with `V₁(T*) = v`; animal 2 faces
`e^{−K√t}` and best-responds by `T* = (vK/2)²`, with `V₂(T*) = v`. -/
theorem exercise_9_2_ii_eqm {K : ℝ} (hK : 0 < K) :
    (∀ v, 0 ≤ v → (v * (2 / K) / 2) ^ 2 = (v / K) ^ 2 ∧ K * Real.sqrt ((v / K) ^ 2) = v ∧
      (∀ T, 0 ≤ T → rileyPayoff (rileyExpS (div_pos two_pos hK).le) v T ≤
        rileyPayoff (rileyExpS (div_pos two_pos hK).le) v ((v / K) ^ 2)) ∧
      rileyNever (rileyExpS (div_pos two_pos hK).le) v 0 <
        rileyPayoff (rileyExpS (div_pos two_pos hK).le) v ((v / K) ^ 2)) ∧
    (∀ v, 0 ≤ v → 2 / K * Real.sqrt ((v * K / 2) ^ 2) = v ∧
      (∀ T, 0 ≤ T → rileyPayoff (rileyExpS hK.le) v T ≤
        rileyPayoff (rileyExpS hK.le) v ((v * K / 2) ^ 2)) ∧
      rileyNever (rileyExpS hK.le) v 0 < rileyPayoff (rileyExpS hK.le) v ((v * K / 2) ^ 2)) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have he : (v * (2 / K) / 2) ^ 2 = (v / K) ^ 2 := by field_simp
    have hb := riley_best_response (div_pos two_pos hK) hv
    rw [he] at hb
    refine ⟨he, ?_, hb.1, hb.2⟩
    rw [Real.sqrt_sq (div_nonneg hv hK.le)]
    field_simp
  · have hb := riley_best_response hK hv
    refine ⟨?_, hb.1, hb.2⟩
    rw [Real.sqrt_sq (by positivity)]
    field_simp

/-- **Exercise 9.2(ii)** (Tirole, p. 384), correction: the printed range `K ∈ [0, +∞)` must be
`K ∈ (0, +∞)`. At `K = 0`, `V₂(t) = (2/K)√t` is undefined (it is `0` with Lean's `2/0 = 0`),
and the system `V₂V₁'g(V₁) = 1 − G(V₁)` fails (`0 ≠ 1` at `t = 1`). -/
theorem exercise_9_2_ii_K_zero :
    ¬ (2 / (0 : ℝ) * Real.sqrt 1 * (0 / (2 * Real.sqrt 1)) * Real.exp (-(0 * Real.sqrt 1)) =
      1 - (1 - Real.exp (-(0 * Real.sqrt 1)))) := by
  simp

/-! ### Exercise 9.3: the Kreps-Wilson war of attrition -/

/-- **Footnote 67** (Tirole, p. 385): Bayes' rule in discrete time,
`q(t + dt) = q(t)/(q(t) + [1 − q(t)](1 − ρ_t dt))` (no concession observed while the weak type
concedes at rate `ρ_t`), has derivative `q(1 − q)ρ` in `dt` at `dt = 0`; hence
`q̇_t = q_t(1 − q_t)ρ_t`. -/
theorem footnote_9_67 (q ρ : ℝ) :
    HasDerivAt (fun h => q / (q + (1 - q) * (1 - ρ * h))) (q * (1 - q) * ρ) 0 := by
  have hD : HasDerivAt (fun h => q + (1 - q) * (1 - ρ * h)) ((1 - q) * -ρ) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).const_mul ρ).const_sub 1).const_mul (1 - q)).const_add q
    convert this using 1
    ring
  have h := (hasDerivAt_const (0 : ℝ) q).div hD (by simp)
  convert h using 1
  simp only [mul_zero, sub_zero, zero_mul, zero_sub]
  ring

/-- **Exercise 9.3(i)** (Tirole, p. 384; Answer p. 385), the hazard equation: weak player 1's
indifference `1 = [(1 − q_t)ρ_t][a(1 − t)]` (cost of fighting `dt` equals the probability
`(1 − q_t)ρ_t dt` that player 2 concedes times the gain `a(1 − t)`) and Bayes' rule
`q̇_t = q_t(1 − q_t)ρ_t` give `q̇_t = q_t/(a(1 − t))`. -/
theorem exercise_9_3_i_hazard {a t q ρ : ℝ} (ha : a ≠ 0) (ht : t < 1)
    (hind : 1 = (1 - q) * ρ * (a * (1 - t))) : q * (1 - q) * ρ = q / (a * (1 - t)) := by
  have h1 : (1 : ℝ) - t ≠ 0 := by linarith
  have h : (1 - q) * ρ = 1 / (a * (1 - t)) := by
    field_simp
    linarith
  calc q * (1 - q) * ρ = q * ((1 - q) * ρ) := by ring
    _ = q / (a * (1 - t)) := by rw [h]; ring

/-- **Exercise 9.3(i)** (Tirole, p. 384; Answer p. 385): if the posteriors solve
`q̇ = q/(a(1 − t))` and `ṗ = p/(b(1 − t))` on `[0, t₁]` (`t₁ < 1`), then
`q̇/q = (b/a)ṗ/p`, so `q_t = k p_t^{b/a}` with `k = q₀/p₀^{b/a}`. -/
theorem exercise_9_3_i {a b t₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht₁ : t₁ < 1) (ht₀ : 0 ≤ t₁)
    {p q : ℝ → ℝ} (hp : ∀ t ∈ Set.Icc 0 t₁, 0 < p t) (hq : ∀ t ∈ Set.Icc 0 t₁, 0 < q t)
    (hp' : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt p (p t / (b * (1 - t))) t)
    (hq' : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt q (q t / (a * (1 - t))) t) :
    ∀ t ∈ Set.Icc 0 t₁, q t = q 0 / p 0 ^ (b / a) * p t ^ (b / a) := by
  set ψ := fun t => Real.log (q t) - b / a * Real.log (p t)
  have hψ : ∀ t ∈ Set.Icc 0 t₁, HasDerivAt ψ 0 t := by
    intro t ht
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have := ((hq' t ht).log (hq t ht).ne').sub (((hp' t ht).log (hp t ht).ne').const_mul (b / a))
    convert this using 1
    have := (hq t ht).ne'
    have := (hp t ht).ne'
    field_simp
    ring
  have hcont : ContinuousOn ψ (Set.Icc 0 t₁) := fun t ht =>
    (hψ t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn ψ (Set.Icc 0 t₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hcont
      (fun t ht => (hψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hψ t (interior_subset ht)).deriv])
  have hn : AntitoneOn ψ (Set.Icc 0 t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hcont
      (fun t ht => (hψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hψ t (interior_subset ht)).deriv])
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 t₁ := ⟨le_rfl, ht₀⟩
  have heq : ψ t = ψ 0 := le_antisymm (hn h0 ht ht.1) (hm h0 ht ht.1)
  simp only [ψ] at heq
  rw [Real.rpow_def_of_pos (hp 0 h0), Real.rpow_def_of_pos (hp t ht),
    ← Real.exp_log (hq t ht), ← Real.exp_log (hq 0 h0), ← Real.exp_sub, ← Real.exp_add]
  congr 1
  linarith

/-- **Exercise 9.3(i)** (Tirole, p. 385), `k = 1`: on `q = k p^{b/a}`, if both posteriors reach
`1` at a common date then `k = 1`, so `q = p^{b/a}`. They must: once a player is known to be
strong (posterior `1`), the rival's weak type concedes immediately, since conceding at `t`
(payoff `−t`) beats conceding later at any `s > t` (payoff `−s`, it never wins). -/
theorem exercise_9_3_i_k {a b k pbar qbar : ℝ} (hcurve : qbar = k * pbar ^ (b / a))
    (hp : pbar = 1) (hq : qbar = 1) : k = 1 ∧ ∀ t s : ℝ, t < s → -s < -t := by
  rw [hp, hq, Real.one_rpow, mul_one] at hcurve
  exact ⟨hcurve.symm, fun t s h => by linarith⟩

/-- **Exercise 9.3(i)** (Tirole, p. 385), the explicit posterior path: `p_t = p₀(1 − t)^{−1/b}`
solves `ṗ = p/(b(1 − t))` on `t < 1` and reaches `1` at `t_p = 1 − p₀^b < 1`; similarly `q`
reaches `1` at `1 − q₀^a`. Both reach certainty at the same date iff `q₀ = p₀^{b/a}`, i.e. iff
the initial beliefs lie on the curve (`k = 1`). -/
theorem exercise_9_3_i_path {a b p₀ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p₀)
    (hq₀ : 0 < q₀) :
    (∀ t, t < 1 → HasDerivAt (fun s => p₀ * (1 - s) ^ (-1 / b))
      (p₀ * (1 - t) ^ (-1 / b) / (b * (1 - t))) t) ∧
    p₀ * (1 - (1 - p₀ ^ b)) ^ (-1 / b) = 1 ∧
    (1 - q₀ ^ a = 1 - p₀ ^ b ↔ q₀ = p₀ ^ (b / a)) := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) - t ≠ 0 := by linarith
    have hpos : 0 < 1 - t := by linarith
    have h := ((((hasDerivAt_id' t).const_sub 1).rpow_const (p := -1 / b)
      (Or.inl h1))).const_mul p₀
    convert h using 1
    rw [Real.rpow_sub_one h1]
    field_simp
  · rw [sub_sub_cancel, ← Real.rpow_mul hp₀.le]
    have : b * (-1 / b) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
    field_simp
  · constructor
    · intro h
      have h1 : q₀ ^ a = p₀ ^ b := by linarith
      calc q₀ = (q₀ ^ a) ^ (1 / a) := by
            rw [← Real.rpow_mul hq₀.le, mul_one_div_cancel ha.ne', Real.rpow_one]
        _ = p₀ ^ (b / a) := by rw [h1, ← Real.rpow_mul hp₀.le]; ring_nf
    · intro h
      rw [h, ← Real.rpow_mul hp₀.le, div_mul_cancel₀ _ ha.ne']

/-- Posterior that a player is strong after its weak type concedes with probability `m` and no
concession is observed: `p/(p + (1 − p)(1 − m))`. -/
noncomputable def kwBayes (p m : ℝ) : ℝ := p / (p + (1 - p) * (1 - m))

theorem kwBayes_zero (p : ℝ) : kwBayes p 0 = p := by
  unfold kwBayes
  simp

/-- **Exercise 9.3(ii)** (Tirole, p. 384; Answer p. 385), necessity of an atom: if the initial
beliefs are off the curve (`q₀ ≠ p₀^{b/a}`) while the posteriors right after date 0, obtained
from date-0 concession probabilities `m₁`, `m₂`, are on it, then some weak type concedes with
positive probability at date 0. (When `q₀ = p₀^{b/a}`, a non-generic case, no atom is needed:
the printed claim implicitly assumes beliefs off the curve.) -/
theorem exercise_9_3_ii_atom {a b p₀ q₀ m₁ m₂ : ℝ} (hoff : q₀ ≠ p₀ ^ (b / a))
    (hcurve : kwBayes q₀ m₂ = kwBayes p₀ m₁ ^ (b / a)) : m₁ ≠ 0 ∨ m₂ ≠ 0 := by
  by_contra h
  push Not at h
  rw [h.1, h.2, kwBayes_zero, kwBayes_zero] at hcurve
  exact hoff hcurve

/-- **Exercise 9.3(ii)** (Tirole, p. 384; Answer p. 385), the atom. If `q₀ > p₀^{b/a}`
(`0 < p₀, q₀ < 1`), weak player 1 concedes at date 0 with probability
`m = 1 − p₀(1 − p')/(p'(1 − p₀)) ∈ (0, 1)`, `p' = q₀^{a/b}`; the posterior jumps to
`p' ∈ (p₀, 1)`, which lies on the curve (`p'^{b/a} = q₀`), and the probability that player 1
concedes at date 0 is `(1 − p₀)m = 1 − p₀/p'` (symmetrically if `q₀ < p₀^{b/a}`). -/
theorem exercise_9_3_ii {a b p₀ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p₀)
    (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (hreg : p₀ ^ (b / a) < q₀) :
    p₀ < q₀ ^ (a / b) ∧ q₀ ^ (a / b) < 1 ∧
    0 < 1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀)) ∧
    1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀)) < 1 ∧
    kwBayes p₀ (1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀))) = q₀ ^ (a / b) ∧
    (q₀ ^ (a / b)) ^ (b / a) = q₀ ∧
    (1 - p₀) * (1 - p₀ * (1 - q₀ ^ (a / b)) / (q₀ ^ (a / b) * (1 - p₀))) =
      1 - p₀ / q₀ ^ (a / b) := by
  have hab : a / b * (b / a) = 1 := by field_simp
  have hba : b / a * (a / b) = 1 := by field_simp
  set p' := q₀ ^ (a / b) with hp'
  have hp'pos : 0 < p' := Real.rpow_pos_of_pos hq₀ _
  have hp1 : p₀ < 1 := by
    by_contra h
    push Not at h
    have : 1 ≤ p₀ ^ (b / a) := Real.one_le_rpow h (by positivity)
    linarith
  have hlt : p₀ < p' := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hp₀.le _) hreg (div_pos ha hb)
    rwa [← Real.rpow_mul hp₀.le, hba, Real.rpow_one] at h
  have hlt1 : p' < 1 := Real.rpow_lt_one hq₀.le hq₁ (div_pos ha hb)
  have h1p : 0 < 1 - p₀ := by linarith
  have hratio_pos : 0 < p₀ * (1 - p') / (p' * (1 - p₀)) :=
    div_pos (mul_pos hp₀ (by linarith)) (mul_pos hp'pos h1p)
  have hratio_lt : p₀ * (1 - p') / (p' * (1 - p₀)) < 1 := by
    rw [div_lt_one (mul_pos hp'pos h1p)]
    nlinarith
  refine ⟨hlt, hlt1, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1m : (1 - p₀) * (1 - (1 - p₀ * (1 - p') / (p' * (1 - p₀)))) =
        p₀ * (1 - p') / p' := by
      field_simp
      ring
    have hden : p₀ + p₀ * (1 - p') / p' = p₀ / p' := by
      field_simp
      ring
    unfold kwBayes
    rw [h1m, hden]
    field_simp
  · rw [hp', ← Real.rpow_mul hq₀.le, hab, Real.rpow_one]
  · field_simp
    ring

/-- The equilibrium payoff of weak player 2 when weak player 1 concedes at date 0
(`q₀ > p₀^{b/a}`): `b·Prob[player 1 concedes at 0] = b(1 − p₀ q₀^{−a/b})` (afterwards weak
player 2 is indifferent, so conceding at `0⁺` is optimal and earns `0`). Weak player 1 is
indifferent between conceding at once and fighting, so its payoff is `0`. -/
noncomputable def kwWeak2Payoff (a b p₀ q₀ : ℝ) : ℝ := b * (1 - p₀ * q₀ ^ (-a / b))

/-- **Exercise 9.3(ii)** (Tirole, p. 384), the payoffs (the Answer does not give them). With
`q₀ > p₀^{b/a}`, weak player 2's payoff `b(1 − p₀ q₀^{−a/b})` equals `b` times the probability
`1 − p₀/q₀^{a/b}` of player 1's concession at date 0 and is positive. Comparative statics:
it falls with `p₀` and with `a`, and rises with `q₀` and with `b` (weak player 1 gets `0`
whatever the parameters). -/
theorem exercise_9_3_ii_payoff {a b p₀ q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hp₀ : 0 < p₀)
    (hq₀ : 0 < q₀) (hq₁ : q₀ < 1) (hreg : p₀ ^ (b / a) < q₀) :
    kwWeak2Payoff a b p₀ q₀ = b * (1 - p₀ / q₀ ^ (a / b)) ∧ 0 < kwWeak2Payoff a b p₀ q₀ ∧
    (∀ p₁, p₀ < p₁ → kwWeak2Payoff a b p₁ q₀ < kwWeak2Payoff a b p₀ q₀) ∧
    (∀ q₁, q₀ < q₁ → kwWeak2Payoff a b p₀ q₀ < kwWeak2Payoff a b p₀ q₁) ∧
    (∀ a₁, a < a₁ → kwWeak2Payoff a₁ b p₀ q₀ < kwWeak2Payoff a b p₀ q₀) ∧
    (∀ b₁, b < b₁ → kwWeak2Payoff a b p₀ q₀ < kwWeak2Payoff a b₁ p₀ q₀) := by
  have heq : kwWeak2Payoff a b p₀ q₀ = b * (1 - p₀ / q₀ ^ (a / b)) := by
    unfold kwWeak2Payoff
    rw [neg_div, Real.rpow_neg hq₀.le]
    ring
  obtain ⟨hlt, -, -, -, -, -, -⟩ := exercise_9_3_ii ha hb hp₀ hq₀ hq₁ hreg
  have hpos' : 0 < q₀ ^ (a / b) := Real.rpow_pos_of_pos hq₀ _
  have hX : 0 < 1 - p₀ * q₀ ^ (-a / b) := by
    rw [neg_div, Real.rpow_neg hq₀.le, ← div_eq_mul_inv, sub_pos, div_lt_one hpos']
    exact hlt
  refine ⟨heq, mul_pos hb hX, fun p₁ hp => ?_, fun q₁ hq => ?_, fun a₁ ha₁ => ?_,
    fun b₁ hb₁ => ?_⟩
  · unfold kwWeak2Payoff
    have := Real.rpow_pos_of_pos hq₀ (-a / b)
    nlinarith [mul_pos (mul_pos hb (sub_pos.mpr hp)) this]
  · unfold kwWeak2Payoff
    have h := Real.rpow_lt_rpow_of_neg hq₀ hq (div_neg_of_neg_of_pos (neg_neg_of_pos ha) hb)
    nlinarith [mul_pos (mul_pos hb hp₀) (sub_pos.mpr h)]
  · unfold kwWeak2Payoff
    have h : q₀ ^ (-a / b) < q₀ ^ (-a₁ / b) :=
      Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ (div_lt_div_of_pos_right (by linarith) hb)
    nlinarith [mul_pos (mul_pos hb hp₀) (sub_pos.mpr h)]
  · unfold kwWeak2Payoff
    have hb1 : 0 < b₁ := by linarith
    have h : q₀ ^ (-a / b₁) < q₀ ^ (-a / b) := by
      refine Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ ?_
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left ha hb hb₁
    have h2 : 1 - p₀ * q₀ ^ (-a / b) < 1 - p₀ * q₀ ^ (-a / b₁) := by
      nlinarith [mul_lt_mul_of_pos_left h hp₀]
    nlinarith [mul_lt_mul_of_pos_right hb₁ hX, mul_lt_mul_of_pos_left h2 hb1]

end TIO.InformationStrategicBehavior
