/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOInformationStrategicBehavior.WarOfAttritionExercises

/-!
# Exercise 9.2(ii): how Riley's war of attrition differs from §9.9's

Tirole, Exercise 9.2(ii), p. 384 ("How does this differ from the war of attrition of the
section?") and Answer 9.2(ii), p. 385: the exponential case has `g/(1 − G) = 1`, so the system
becomes `V_jV_i' = 1`; economically the industry is a natural monopoly with probability one
(`G_i(Πᵈ) = 0`: every type eventually leaves); technically a boundary condition at infinity is
lost.

Both systems have the form `L₁' = α(L₂)`, `L₂' = β(L₁)` for the rivals' integrated exit hazards
`L_j = −log S_j`. In §9.9, (9.19) says the rival's hazard is `r(F_i − Πᵈ)/(Πᵐ − F_i)`, and
`S_i = G_i ∘ F_i`. In Exercise 9.2 it is `L_j = V_j` with `α(x) = β(x) = 1/x`. Such a system has
the conserved quantity `A(L₂) − B(L₁)` (`A' = α`, `B' = β`).

* **The boundary condition at infinity pins the conserved quantity** (`woa_orbit_pinned`). If
  `G_j(Πᵈ) > 0`, `L_j(t) → −log G_j(Πᵈ) < ∞`, and then the conserved quantity equals its
  endpoint value. So all equilibria reaching the same endpoint lie on one orbit
  (`woa_orbit_same`).
* **Without it, there is a continuum.**
  - In Exercise 9.2, `L₁ = K√t` and `L₂ = (2/K)√t` solve the system for every `K > 0`
    (`exercise_9_2_ii_orbit`). They are equilibria (`exercise_9_2_ii_eqm`). Their conserved
    quantity `log(2/K²)` takes a different value for each `K`, and `L_j → ∞`: the rival surely
    leaves, `S_j → 0 = G(0)`.
  - The same happens in the section's own model when `G_i(Πᵈ) = 0`
    (`exercise_9_2_ii_section_continuum`). For fixed cost distributions `selAsymG M k s`, every
    `λ > 0` gives an equilibrium with exit functions `F_λ`, `F_{k/λ}`. Distinct `λ` give distinct
    equilibria, and the survival functions tend to `0`.
* `exercise_9_2_ii_difference` states the two cases side by side.

Existence and uniqueness of the equilibrium of §9.9 itself (Fudenberg-Tirole) remains OPEN
(claim_9_9_l). What is proved here is the precise role of the boundary condition: it removes the
free constant that indexes the Riley family.
-/

namespace TIO.InformationStrategicBehavior

open Filter Topology

/-- The conserved quantity of `L₁' = α(L₂)`, `L₂' = β(L₁)` is constant on `(0, ∞)`. -/
theorem woa_orbit_const {α β A B L₁ L₂ : ℝ → ℝ}
    (hL1 : ∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t)
    (hL2 : ∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t)
    (hA : ∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t))
    (hB : ∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    A (L₂ t) - B (L₁ t) = A (L₂ s) - B (L₁ s) := by
  have hQ : ∀ u, 0 < u → HasDerivAt (fun u => A (L₂ u) - B (L₁ u)) 0 u := by
    intro u hu
    have h1 := (hA u hu).comp u (hL2 u hu)
    have h2 := (hB u hu).comp u (hL1 u hu)
    have := h1.sub h2
    rw [show α (L₂ u) * β (L₁ u) - β (L₁ u) * α (L₂ u) = 0 by ring] at this
    exact this
  have key : ∀ x y, 0 < x → x < y →
      A (L₂ y) - B (L₁ y) = A (L₂ x) - B (L₁ x) := by
    intro x y hx hxy
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun u => A (L₂ u) - B (L₁ u))
      (fun _ => (0 : ℝ)) hxy
      (fun u hu => (hQ u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hQ u (lt_trans hx hu.1))
    have hne : y - x ≠ 0 := by linarith
    have := hc'.symm
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h hne
  rcases lt_trichotomy s t with h | h | h
  · exact key s t hs h
  · rw [h]
  · exact (key t s ht h).symm

/-- **Answer 9.2(ii)** (Tirole, p. 385), the role of the boundary condition at infinity. If the
integrated hazards have finite limits `U₁`, `U₂` (in §9.9, `U_j = −log G_j(Πᵈ)`, finite iff
`G_j(Πᵈ) > 0`), the conserved quantity `A(L₂) − B(L₁)` equals its endpoint value
`A(U₂) − B(U₁)` at every date. -/
theorem woa_orbit_pinned {α β A B L₁ L₂ : ℝ → ℝ} {U₁ U₂ : ℝ}
    (hL1 : ∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t)
    (hL2 : ∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t)
    (hA : ∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t))
    (hB : ∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t))
    (lim1 : Tendsto L₁ atTop (𝓝 U₁)) (lim2 : Tendsto L₂ atTop (𝓝 U₂))
    (cA : ContinuousAt A U₂) (cB : ContinuousAt B U₁) {t : ℝ} (ht : 0 < t) :
    A (L₂ t) - B (L₁ t) = A U₂ - B U₁ := by
  have hlim : Tendsto (fun u => A (L₂ u) - B (L₁ u)) atTop (𝓝 (A U₂ - B U₁)) :=
    (cA.tendsto.comp lim2).sub (cB.tendsto.comp lim1)
  have hev : (fun u => A (L₂ u) - B (L₁ u)) =ᶠ[atTop] fun _ => A (L₂ t) - B (L₁ t) := by
    filter_upwards [eventually_gt_atTop 0] with u hu
    exact woa_orbit_const hL1 hL2 hA hB ht hu
  have h2 : Tendsto (fun u => A (L₂ u) - B (L₁ u)) atTop (𝓝 (A (L₂ t) - B (L₁ t))) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique h2 hlim

/-- Two solutions of the same system with the same finite endpoint lie on the same orbit: their
conserved quantities agree at every date. -/
theorem woa_orbit_same {α β A B L₁ L₂ M₁ M₂ : ℝ → ℝ} {U₁ U₂ : ℝ}
    (hL1 : ∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t)
    (hL2 : ∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t)
    (hA : ∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t))
    (hB : ∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t))
    (hM1 : ∀ t, 0 < t → HasDerivAt M₁ (α (M₂ t)) t)
    (hM2 : ∀ t, 0 < t → HasDerivAt M₂ (β (M₁ t)) t)
    (hA' : ∀ t, 0 < t → HasDerivAt A (α (M₂ t)) (M₂ t))
    (hB' : ∀ t, 0 < t → HasDerivAt B (β (M₁ t)) (M₁ t))
    (lim1 : Tendsto L₁ atTop (𝓝 U₁)) (lim2 : Tendsto L₂ atTop (𝓝 U₂))
    (lim1' : Tendsto M₁ atTop (𝓝 U₁)) (lim2' : Tendsto M₂ atTop (𝓝 U₂))
    (cA : ContinuousAt A U₂) (cB : ContinuousAt B U₁) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    A (L₂ t) - B (L₁ t) = A (M₂ s) - B (M₁ s) := by
  rw [woa_orbit_pinned hL1 hL2 hA hB lim1 lim2 cA cB ht,
    woa_orbit_pinned hM1 hM2 hA' hB' lim1' lim2' cA cB hs]

/-- `s e^{−c√t} → 0` as `t → ∞` for `c > 0`: the rival surely leaves. -/
theorem woa_exp_sqrt_tendsto {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun t => s * Real.exp (-c * Real.sqrt t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => c * Real.sqrt t) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hc
  have h2 : Tendsto (fun t => Real.exp (-(c * Real.sqrt t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have := h2.const_mul s
  simp only [mul_zero] at this
  refine this.congr (fun t => ?_)
  ring_nf

/-- **Exercise 9.2(ii)** in the form of the system: for every `K > 0`, `L₁ = K√t` and
`L₂ = (2/K)√t` solve `L₁' = 1/L₂`, `L₂' = 1/L₁` on `(0, ∞)` (the `V_jV_i' = 1` of Answer 9.2(ii)).
The conserved quantity `log L₂ − log L₁` equals `log(2/K²)`, which is different for different
`K`. Both `L_j → ∞` (no finite endpoint), and the survival functions `e^{−L_j}` tend to `0`. -/
theorem exercise_9_2_ii_orbit {K : ℝ} (hK : 0 < K) :
    (∀ t, 0 < t → HasDerivAt (fun s => K * Real.sqrt s) (1 / (2 / K * Real.sqrt t)) t ∧
      HasDerivAt (fun s => 2 / K * Real.sqrt s) (1 / (K * Real.sqrt t)) t) ∧
    (∀ t, 0 < t → Real.log (2 / K * Real.sqrt t) - Real.log (K * Real.sqrt t) =
      Real.log (2 / K ^ 2)) ∧
    Tendsto (fun t => K * Real.sqrt t) atTop atTop ∧
    Tendsto (fun t => 2 / K * Real.sqrt t) atTop atTop ∧
    Tendsto (fun t => Real.exp (-(K * Real.sqrt t))) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.exp (-(2 / K * Real.sqrt t))) atTop (𝓝 0) := by
  have hK2 : 0 < 2 / K := div_pos two_pos hK
  refine ⟨fun t ht => ?_, fun t ht => ?_, Real.tendsto_sqrt_atTop.const_mul_atTop hK,
    Real.tendsto_sqrt_atTop.const_mul_atTop hK2,
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hK),
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hK2)⟩
  · obtain ⟨h1, h2, -, -⟩ := exercise_9_2_ii hK ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    refine ⟨h1.congr_deriv (by field_simp), h2⟩
  · have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp

/-- The conserved quantities `log(2/K²)` of the Riley family are pairwise distinct. -/
theorem exercise_9_2_ii_orbit_injective {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h : Real.log (2 / K ^ 2) = Real.log (2 / K' ^ 2)) : K = K' := by
  have e := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h
  have : K ^ 2 = K' ^ 2 := by
    field_simp at e
    linarith
  nlinarith [sq_nonneg (K - K'), sq_nonneg (K + K')]

/-- **Exercise 9.2(ii)**, the section's own model with `G_i(Πᵈ) = 0`: a continuum of equilibria
for the same cost distributions. Fix `k > 0` and `s₁, s₂ ∈ (0, 1]`, and give firm `i` the cost
distribution `selAsymG M k sᵢ` (no mass below `Πᵈ`). Then for every `λ > 0` the exit functions
`F_λ` (firm 1) and `F_{k/λ}` (firm 2) form an equilibrium (`claim_9_9_o_asym` with `c₁ = λ`,
`c₂ = k/λ`). Different `λ` give different exit functions, and the survival functions tend to `0`
(the boundary condition at infinity is lost). -/
theorem exercise_9_2_ii_section_continuum (M : SelModel) {k s₁ s₂ : ℝ} (hk : 0 < k)
    (hs₁ : 0 < s₁) (hs₁' : s₁ ≤ 1) (hs₂ : 0 < s₂) (hs₂' : s₂ ≤ 1) :
    (∀ l (hl : 0 < l),
      (∀ t, 0 < t → selInstS (M.r / (k / l)) s₁ t = selAsymG M k s₁ (selAsymF M l t)) ∧
      (∀ t, 0 < t → selInstS (M.r / l) s₂ t = selAsymG M k s₂ (selAsymF M (k / l) t)) ∧
      (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M l f ∧ selAsymF M l (selAsymT M l f) = f ∧
        SelIsBest M (selInst (div_nonneg M.r_pos.le hl.le) hs₂.le hs₂') f
          ((selAsymT M l f : ℝ) : WithTop ℝ)) ∧
      (∀ f, M.pd < f → f < M.pm → 0 < selAsymT M (k / l) f ∧
        selAsymF M (k / l) (selAsymT M (k / l) f) = f ∧
        SelIsBest M (selInst (div_nonneg M.r_pos.le (div_pos hk hl).le) hs₁.le hs₁') f
          ((selAsymT M (k / l) f : ℝ) : WithTop ℝ)) ∧
      Tendsto (selInstS (M.r / (k / l)) s₁) atTop (𝓝 0) ∧
      Tendsto (selInstS (M.r / l) s₂) atTop (𝓝 0)) ∧
    ∀ l l', 0 < l → 0 < l' → l ≠ l' → selAsymF M l 1 ≠ selAsymF M l' 1 := by
  refine ⟨fun l hl => ?_, fun l l' hl hl' hne => ?_⟩
  · have hkl : 0 < k / l := div_pos hk hl
    obtain ⟨h1, h2, h3, h4⟩ := claim_9_9_o_asym M hl hkl hs₁ hs₁' hs₂ hs₂'
    have e : l * (k / l) = k := by field_simp
    rw [e] at h1 h2
    have lim : ∀ {c : ℝ}, 0 < c → ∀ s₀ : ℝ, Tendsto (selInstS c s₀) atTop (𝓝 0) := by
      intro c hc s₀
      have := woa_exp_sqrt_tendsto (c := 2 * c) (by linarith) s₀
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [selInstS, not_le.mpr ht, ↓reduceIte]
      ring_nf
    exact ⟨h1, h2, h3, h4, lim (div_pos M.r_pos hkl) s₁, lim (div_pos M.r_pos hl) s₂⟩
  · intro h
    unfold selAsymF at h
    simp only [Real.sqrt_one, mul_one] at h
    have hD : 0 < M.pm - M.pd := by linarith [M.pd_lt_pm]
    have h' : (M.pm - M.pd) / (1 + l) = (M.pm - M.pd) / (1 + l') := by linarith
    rw [div_eq_div_iff (by linarith) (by linarith)] at h'
    exact hne (by nlinarith)

/-- **Exercise 9.2(ii)** (Tirole, p. 384; Answer p. 385): how Riley's war of attrition differs from
the section's, side by side.

(i) **With the boundary condition at infinity** (§9.9, `G_j(Πᵈ) > 0`, so the integrated hazards
have finite limits): every solution of the system has its conserved quantity fixed by the
endpoint, so the free constant is pinned.

(ii) **Without it** (Exercise 9.2, natural monopoly with probability one, `G(0) = 0`): for every
`K > 0` the profile `V₁ = K√t`, `V₂ = (2/K)√t` is an equilibrium. It solves the system with the
conserved quantity `log(2/K²)`, distinct `K` give distinct conserved quantities, and both
integrated hazards diverge (survival tends to `0`). -/
theorem exercise_9_2_ii_difference :
    (∀ {α β A B L₁ L₂ : ℝ → ℝ} {U₁ U₂ : ℝ},
      (∀ t, 0 < t → HasDerivAt L₁ (α (L₂ t)) t) → (∀ t, 0 < t → HasDerivAt L₂ (β (L₁ t)) t) →
      (∀ t, 0 < t → HasDerivAt A (α (L₂ t)) (L₂ t)) →
      (∀ t, 0 < t → HasDerivAt B (β (L₁ t)) (L₁ t)) →
      Tendsto L₁ atTop (𝓝 U₁) → Tendsto L₂ atTop (𝓝 U₂) → ContinuousAt A U₂ →
      ContinuousAt B U₁ → ∀ t, 0 < t → A (L₂ t) - B (L₁ t) = A U₂ - B U₁) ∧
    (∀ K (hK : 0 < K),
      (∀ v, 0 ≤ v → ∀ T, 0 ≤ T → rileyPayoff (rileyExpS (div_pos two_pos hK).le) v T ≤
        rileyPayoff (rileyExpS (div_pos two_pos hK).le) v ((v / K) ^ 2)) ∧
      (∀ v, 0 ≤ v → ∀ T, 0 ≤ T → rileyPayoff (rileyExpS hK.le) v T ≤
        rileyPayoff (rileyExpS hK.le) v ((v * K / 2) ^ 2)) ∧
      (∀ t, 0 < t → Real.log (2 / K * Real.sqrt t) - Real.log (K * Real.sqrt t) =
        Real.log (2 / K ^ 2)) ∧
      Tendsto (fun t => K * Real.sqrt t) atTop atTop ∧
      Tendsto (fun t => 2 / K * Real.sqrt t) atTop atTop) ∧
    (∀ K K', 0 < K → 0 < K' → Real.log (2 / K ^ 2) = Real.log (2 / K' ^ 2) → K = K') :=
  ⟨fun h1 h2 h3 h4 l1 l2 c1 c2 _ ht => woa_orbit_pinned h1 h2 h3 h4 l1 l2 c1 c2 ht,
    fun _ hK => ⟨fun v hv => ((exercise_9_2_ii_eqm hK).1 v hv).2.2.1,
      fun v hv => ((exercise_9_2_ii_eqm hK).2 v hv).2.1,
      (exercise_9_2_ii_orbit hK).2.1, (exercise_9_2_ii_orbit hK).2.2.1,
      (exercise_9_2_ii_orbit hK).2.2.2.1⟩,
    fun _ _ hK hK' h => exercise_9_2_ii_orbit_injective hK hK' h⟩

end TIO.InformationStrategicBehavior
