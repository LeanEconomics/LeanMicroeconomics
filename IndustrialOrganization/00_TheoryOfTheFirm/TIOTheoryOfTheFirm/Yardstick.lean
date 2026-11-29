/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGPrincipalAgent.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Yardstick competition and Exercise 2 (sole versus dual sourcing)

Tirole, *The Theory of the Firm*, §2.2, pp. 41-42, with footnote 78, and Exercise 2
(pp. 41-42, answer pp. 55-56).

* Yardstick competition in Example 1 with perfectly correlated technologies: `claim_2_2_a`
  (both managers working is an equilibrium of the game the contract induces, at the
  full-information wage `w₀ + Φ`), `footnote_78` (both shirking is also an equilibrium).
* Exercise 2: a project costs `C = β - e`, `β ∈ [β̲, β̄]`; the manager has utility
  `u(w) - Φ(e)`, `u = -∞` below the subsistence wage `w̄` and `ū + λ(w - w̄)` above it, with
  `λ ≤ Φ'`, and he is infinitely risk averse over `β` (max-min). `U₀ = ū - Φ(e*)`.
  `exercise_2_i` (full information: `w = w̄`, `e = e*`, cost `w̄ + Eβ - e*`), `exercise_2_ii`
  (asymmetric information: the cost-target contract is optimal, cost `w̄ + β̄ - e*`), and
  `exercise_2_iii` (two managers: the yardstick contract attains the full-information cost
  `2w̄ + Eβ - e*`; dual sourcing is preferred iff `w̄ ≤ β̄ - Eβ`).

Effort is real-valued (the mimicking efforts of the answer can be negative); `Φ` is strictly
convex (`Φ'' > 0`).
-/

namespace TIO.TheoryOfTheFirm

open MeasureTheory

/-- **Claim** (Tirole, §2.2, p. 41). Yardstick competition in Example 1 with perfectly correlated
technologies. The contract pays `w₀ + Φ` to a manager whose profit is at least the other's, and a
punishment wage `P` to a manager whose profit is lower. If the other manager works, working gives
`u(w₀)` (profits are always equal), while shirking gives the full-information wage without effort
when profits coincide (probability `1 - (x - y)`) and `P` when the other's profit is higher
(probability `x - y`). If `P` is low enough ("heavily fined"), both managers working is an
equilibrium, and each receives the full-information wage `w₀ + Φ`; with `u` unbounded below such a
`P` exists. -/
theorem claim_2_2_a {u : ℝ → ℝ} {x y Φ w₀ : ℝ} (hxy : y < x) :
    (∀ P, (1 - (x - y)) * u (w₀ + Φ) + (x - y) * u P ≤ u w₀ →
        (1 - (x - y)) * u (w₀ + Φ) + (x - y) * u P ≤ u (w₀ + Φ - Φ)) ∧
      ((∀ m, ∃ P, u P < m) →
        ∃ P, (1 - (x - y)) * u (w₀ + Φ) + (x - y) * u P ≤ u w₀) := by
  refine ⟨fun P h => by rwa [add_sub_cancel_right], fun hunb => ?_⟩
  obtain ⟨P, hP⟩ := hunb ((u w₀ - (1 - (x - y)) * u (w₀ + Φ)) / (x - y))
  refine ⟨P, ?_⟩
  have hd : 0 < x - y := by linarith
  rw [lt_div_iff₀ hd] at hP
  linarith

/-- **Footnote 78** (Tirole, p. 41). "With our formulation, both not working is also an
equilibrium": if the other manager shirks, shirking yields `u(w₀ + Φ)` (profits always equal),
whereas working yields the high profit or the same profit, hence the wage `w₀ + Φ` minus the effort
cost, `u(w₀) < u(w₀ + Φ)`. -/
theorem footnote_78 {u : ℝ → ℝ} (hmono : StrictMono u) {Φ w₀ : ℝ} (hΦ : 0 < Φ) :
    u (w₀ + Φ - Φ) < u (w₀ + Φ) := by
  rw [add_sub_cancel_right]; exact hmono (by linarith)

/-- The cost bound behind Exercise 2: a wage `w ≥ w̄` and an effort `e` that give the manager at
least `U₀ = ū - Φ(e*)` (with `λ ≤ Φ'(e*)`, `Φ` convex) satisfy `w - e ≥ w̄ - e*`. -/
theorem ex2s_pointwise {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hconv : ConvexOn ℝ Set.univ Φ) {lam wbar ubar estar : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ dΦ estar) {w e : ℝ} (hw : wbar ≤ w)
    (hIR : ubar - Φ estar ≤ ubar + lam * (w - wbar) - Φ e) : wbar - estar ≤ w - e := by
  rcases le_or_gt estar e with he | he
  · have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex hconv (Set.mem_univ estar)
      (Set.mem_univ e) (hΦ estar).hasDerivWithinAt
    have : lam * (e - estar) ≤ dΦ estar * (e - estar) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    have : lam * (e - estar) ≤ lam * (w - wbar) := by linarith
    have := le_of_mul_le_mul_left this hlam
    linarith
  · linarith

/-- **Exercise 2(i)** (Tirole, pp. 41-42, 55). With full information (`β` and/or `e` observable),
the principal chooses a state-contingent wage `w(β) ≥ w̄` and effort `e(β)` giving the manager at
least `U₀` in every state. Every such arrangement has expected cost
`E[w(β) + β - e(β)] ≥ w̄ + Eβ - e*`, attained by `w = w̄`, `e = e*` for all `β` (this needs only
`λ ≤ Φ'(e*)`). The distribution `μ` of `β` is any probability measure on `[β̲, β̄]`. -/
theorem exercise_2_i {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hconv : ConvexOn ℝ Set.univ Φ) {lam wbar ubar estar βl βh : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ dΦ estar) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ β ∂μ, β ∈ Set.Icc βl βh) (hβ : Integrable (fun β : ℝ => β) μ)
    {w e : ℝ → ℝ}
    (hw : ∀ β ∈ Set.Icc βl βh, wbar ≤ w β)
    (hIR : ∀ β ∈ Set.Icc βl βh, ubar - Φ estar ≤ ubar + lam * (w β - wbar) - Φ (e β))
    (hint : Integrable (fun β => w β + β - e β) μ) :
    wbar + (∫ β, β ∂μ) - estar ≤ ∫ β, (w β + β - e β) ∂μ ∧
      ∫ β, (wbar + β - estar) ∂μ = wbar + (∫ β, β ∂μ) - estar ∧
      ubar - Φ estar ≤ ubar + lam * (wbar - wbar) - Φ estar := by
  have hconst : ∫ β, (wbar + β - estar) ∂μ = wbar + (∫ β, β ∂μ) - estar := by
    have e : (fun β => wbar + β - estar) = fun β => (wbar - estar) + β := by
      funext β; ring
    rw [e, integral_add (integrable_const _) hβ, integral_const, probReal_univ, one_smul]
    ring
  refine ⟨?_, hconst, by simp⟩
  rw [← hconst]
  refine integral_mono_ae (((integrable_const _).add hβ).sub (integrable_const _)) hint ?_
  filter_upwards [hsupp] with β hb
  have := ex2s_pointwise hΦ hconv hlam hle (hw β hb) (hIR β hb)
  linarith

/-- Strict convexity on four points: if `p₁ < p₂ < p₄` and `p₁ + p₄ = p₂ + p₃`, then
`Φ(p₂) + Φ(p₃) < Φ(p₁) + Φ(p₄)`. -/
theorem ex2s_four {Φ : ℝ → ℝ} (hsc : StrictConvexOn ℝ Set.univ Φ) {p₁ p₂ p₃ p₄ : ℝ}
    (h12 : p₁ < p₂) (h24 : p₂ < p₄)
    (hsum : p₁ + p₄ = p₂ + p₃) : Φ p₂ + Φ p₃ < Φ p₁ + Φ p₄ := by
  have hd : 0 < p₄ - p₁ := by linarith
  set t := (p₄ - p₂) / (p₄ - p₁) with ht
  have ht0 : 0 < t := div_pos (by linarith) hd
  have ht1 : t < 1 := by rw [div_lt_one hd]; linarith
  have hp2 : t * p₁ + (1 - t) * p₄ = p₂ := by
    rw [ht]; field_simp; ring
  have hp3 : (1 - t) * p₁ + t * p₄ = p₃ := by
    have : (1 - t) * p₁ + t * p₄ = p₁ + p₄ - (t * p₁ + (1 - t) * p₄) := by ring
    rw [this, hp2]; linarith
  have a1 := hsc.2 (Set.mem_univ p₁) (Set.mem_univ p₄) (by linarith : p₁ ≠ p₄) ht0
    (by linarith : (0 : ℝ) < 1 - t) (by ring)
  have a2 := hsc.2 (Set.mem_univ p₁) (Set.mem_univ p₄) (by linarith : p₁ ≠ p₄)
    (by linarith : (0 : ℝ) < 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at a1 a2
  rw [hp2] at a1
  rw [hp3] at a2
  linarith

/-- The manager's best response in Exercise 2(ii): in state `β` the effort `e(β)` reaches a cost
with wage at least `w̄` (finite utility) and maximizes `λ w(β - e) - Φ(e)` among such efforts. -/
def Ex2sBestResponse (Φ w : ℝ → ℝ) (lam wbar β eβ : ℝ) : Prop :=
  wbar ≤ w (β - eβ) ∧ ∀ e', wbar ≤ w (β - e') → lam * w (β - e') - Φ e' ≤ lam * w (β - eβ) - Φ eβ

/-- **Exercise 2(ii)** (Tirole, p. 42, answer pp. 55-56). Under asymmetric information the wage
depends on the realized cost `C` only. Let the effort rule `e(·)` be the manager's best response in
every state `β ∈ [β̲, β̄]` and satisfy his (max-min) participation constraint
`min_β [ū + λ(w(C(β)) - w̄) - Φ(e(β))] ≥ U₀`. Then the principal's cost `w(C(β)) + C(β)` is at least
its value in the worst state `β̄`, which is at least `w̄ + β̄ - e*`; hence the expected cost is at
least `w̄ + β̄ - e*`. The contract `w = w̄` if `C ≤ β̄ - e*`, `w < w̄` otherwise, attains it: the
manager's best response is `e(β) = β - β̄ + e*`, he gets at least `U₀`, and the cost is
`w̄ + β̄ - e*` in every state. -/
theorem exercise_2_ii {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hsc : StrictConvexOn ℝ Set.univ Φ) {lam wbar ubar estar βl βh : ℝ} (hlam : 0 < lam)
    (hle : ∀ e, lam ≤ dΦ e) (hβlh : βl ≤ βh) :
    (∀ (w e : ℝ → ℝ), (∀ β ∈ Set.Icc βl βh, Ex2sBestResponse Φ w lam wbar β (e β)) →
        (∀ β ∈ Set.Icc βl βh, ubar - Φ estar ≤ ubar + lam * (w (β - e β) - wbar) - Φ (e β)) →
        ∀ β ∈ Set.Icc βl βh, wbar + βh - estar ≤ w (βh - e βh) + (βh - e βh) ∧
          w (βh - e βh) + (βh - e βh) ≤ w (β - e β) + (β - e β)) ∧
      (let wt : ℝ → ℝ := fun C => if C ≤ βh - estar then wbar else wbar - 1
       ∀ β ∈ Set.Icc βl βh, Ex2sBestResponse Φ wt lam wbar β (β - βh + estar) ∧
         ubar - Φ estar ≤ ubar + lam * (wt (β - (β - βh + estar)) - wbar) -
           Φ (β - βh + estar) ∧
         wt (β - (β - βh + estar)) + (β - (β - βh + estar)) = wbar + βh - estar) := by
  have hconv := hsc.convexOn
  -- `Φ` is increasing
  have hdpos : ∀ e, 0 < dΦ e := fun e => hlam.trans_le (hle e)
  have hmono : StrictMono Φ := strictMono_of_hasDerivAt_pos hΦ hdpos
  constructor
  · intro w e hBR hIR β hβ
    have hβh : βh ∈ Set.Icc βl βh := ⟨hβlh, le_rfl⟩
    obtain ⟨hwβ, hBRβ⟩ := hBR β hβ
    obtain ⟨hwh, hBRh⟩ := hBR βh hβh
    set a := βh - e βh with ha
    set c := β - e β with hc
    refine ⟨?_, ?_⟩
    · have := ex2s_pointwise hΦ hconv hlam (hle estar) hwh (hIR βh hβh)
      linarith
    -- single crossing: `C(β) ≤ C(β̄)`
    have hca : c ≤ a := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hβlt : β < βh := by
        rcases hβ.2.lt_or_eq with h | h
        · exact h
        · exfalso; subst h; linarith
      have i1 := hBRβ (β - a) (by rw [show β - (β - a) = a by ring]; exact hwh)
      have i2 := hBRh (βh - c) (by rw [show βh - (βh - c) = c by ring]; exact hwβ)
      rw [show β - (β - a) = a by ring] at i1
      rw [show βh - (βh - c) = c by ring] at i2
      have e1 : e β = β - c := by rw [hc]; ring
      have e2 : e βh = βh - a := by rw [ha]; ring
      rw [e1] at i1
      rw [e2] at i2
      have := ex2s_four hsc (p₁ := β - c) (p₂ := β - a) (p₃ := βh - c) (p₄ := βh - a)
        (by linarith) (by linarith) (by ring)
      linarith
    -- mimicking `C(β̄)` in state `β`
    have i1 := hBRβ (β - a) (by rw [show β - (β - a) = a by ring]; exact hwh)
    rw [show β - (β - a) = a by ring] at i1
    have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex hconv (Set.mem_univ (β - a))
      (Set.mem_univ (e β)) (hΦ (β - a)).hasDerivWithinAt
    have hge : 0 ≤ e β - (β - a) := by rw [hc] at hca; linarith
    have : lam * (e β - (β - a)) ≤ dΦ (β - a) * (e β - (β - a)) :=
      mul_le_mul_of_nonneg_right (hle _) hge
    have hfin : lam * (e β - (β - a)) ≤ lam * (w c - w a) := by linarith
    have := le_of_mul_le_mul_left hfin hlam
    have e1 : e β = β - c := by rw [hc]; ring
    rw [e1] at this
    linarith
  · intro wt β hβ
    have hC : β - (β - βh + estar) = βh - estar := by ring
    refine ⟨⟨?_, fun e' he' => ?_⟩, ?_, ?_⟩
    · simp only [wt, hC, le_refl, ↓reduceIte]
    · simp only [wt] at he' ⊢
      rw [hC]
      simp only [le_refl, ↓reduceIte]
      split_ifs at he' ⊢ with h
      · have : β - βh + estar ≤ e' := by linarith
        have := hmono.monotone this
        linarith
      · linarith
    · simp only [wt, hC, le_refl, ↓reduceIte, sub_self, mul_zero, add_zero]
      have := hmono.monotone (show β - βh + estar ≤ estar by linarith [hβ.2])
      linarith
    · simp only [wt, hC, le_refl, ↓reduceIte]
      ring

/-- **Exercise 2(iii)** (Tirole, p. 42, answer p. 56). Two managers face the same `β`; the
principal's gross cost is `min(C₁, C₂)` with `Cᵢ = β - eᵢ`. Under the yardstick contract
`w(Cᵢ, Cⱼ) = w̄` if `Cᵢ = Cⱼ`, `< w̄` (here `w̄ - 1`) if `Cᵢ > Cⱼ`, and
`w̄ + Φ'(e*)(Cⱼ - Cᵢ)/λ` if `Cᵢ < Cⱼ`:
(a) if the other manager exerts `e*`, effort `e*` is a best response (it maximizes
`ū + λ(w - w̄) - Φ(e)` over the efforts with `w ≥ w̄`) and yields exactly `U₀`;
(b) in every state the principal's cost is `2w̄ + β - e*`;
(c) no arrangement (even with full information) giving both managers `w ≥ w̄` and at least `U₀`
costs less in any state;
(d) dual sourcing (cost `2w̄ + Eβ - e*`) is preferred to sole sourcing (`w̄ + β̄ - e*`) iff
`w̄ ≤ β̄ - Eβ`. -/
theorem exercise_2_iii {Φ dΦ : ℝ → ℝ} (hΦ : ∀ e, HasDerivAt Φ (dΦ e) e)
    (hconv : ConvexOn ℝ Set.univ Φ) {lam wbar ubar estar : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ dΦ estar) :
    let wy : ℝ → ℝ → ℝ := fun Ci Cj =>
      if Ci = Cj then wbar else if Cj < Ci then wbar - 1 else wbar + dΦ estar * (Cj - Ci) / lam
    (∀ β e, wbar ≤ wy (β - e) (β - estar) →
        ubar + lam * (wy (β - e) (β - estar) - wbar) - Φ e ≤
          ubar + lam * (wy (β - estar) (β - estar) - wbar) - Φ estar) ∧
      (∀ β, ubar + lam * (wy (β - estar) (β - estar) - wbar) - Φ estar = ubar - Φ estar) ∧
      (∀ β, wy (β - estar) (β - estar) + wy (β - estar) (β - estar) +
        min (β - estar) (β - estar) = 2 * wbar + β - estar) ∧
      (∀ β w₁ w₂ e₁ e₂, wbar ≤ w₁ → wbar ≤ w₂ →
        ubar - Φ estar ≤ ubar + lam * (w₁ - wbar) - Φ e₁ →
        ubar - Φ estar ≤ ubar + lam * (w₂ - wbar) - Φ e₂ →
        2 * wbar + β - estar ≤ w₁ + w₂ + min (β - e₁) (β - e₂)) ∧
      (∀ Eβ βh : ℝ, 2 * wbar + Eβ - estar ≤ wbar + βh - estar ↔ wbar ≤ βh - Eβ) := by
  intro wy
  refine ⟨fun β e hw => ?_, fun β => by simp [wy], fun β => by simp [wy]; ring,
    fun β w₁ w₂ e₁ e₂ h1 h2 hi1 hi2 => ?_, fun Eβ βh => by constructor <;> intro h <;> linarith⟩
  · simp only [wy, ↓reduceIte] at hw ⊢
    split_ifs at hw ⊢ with h₁ h₂
    · have : e = estar := by linarith
      rw [this]
    · linarith
    · -- `e > e*`: the reward is linear in `e - e*`, and `Φ` lies above its tangent
      have hgt : estar < e := by
        have hne : e ≠ estar := fun h => h₁ (by rw [h])
        have : estar ≤ e := by linarith [not_lt.mp h₂]
        exact lt_of_le_of_ne this (Ne.symm hne)
      have ht := MWG.PrincipalAgent.tpa_tangent_ge_convex hconv (Set.mem_univ estar)
        (Set.mem_univ e) (hΦ estar).hasDerivWithinAt
      have e1 : lam * (wbar + dΦ estar * (β - estar - (β - e)) / lam - wbar) =
          dΦ estar * (e - estar) := by field_simp; ring
      rw [e1]
      linarith
  · have p1 := ex2s_pointwise hΦ hconv hlam hle h1 hi1
    have p2 := ex2s_pointwise hΦ hconv hlam hle h2 hi2
    rcases le_total e₁ e₂ with h | h
    · rw [min_eq_right (by linarith)]; linarith
    · rw [min_eq_left (by linarith)]; linarith

end TIO.TheoryOfTheFirm
