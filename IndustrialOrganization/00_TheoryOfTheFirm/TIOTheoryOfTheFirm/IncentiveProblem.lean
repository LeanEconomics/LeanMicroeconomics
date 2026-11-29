/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The basic incentive problem: optimal risk sharing and Example 1

Tirole, *The Theory of the Firm*, §2.1, pp. 35-39, with footnotes 64-66 and 69-72.

* `claim_2_1_a`: optimal risk sharing with a finite number of profit levels: at an efficient
  contract the strictly risk-averse party is fully insured (`u'(wᵢ) = 1/λ` forces a constant
  wage; we prove directly that any non-constant contract is dominated).
* Example 1 (two profit levels `Π₁ < Π₂`, two efforts; the manager's utility is `u(w - Φ)` when he
  works and `u(w)` when he shirks): `claim_2_1_b` (observable effort: optimal insurance, the wage
  bills `w₀` and `w₀ + Φ`), `eq_2` (high effort is optimal iff `(x - y)(Π₂ - Π₁) > Φ`),
  `footnote_65` (the incentive constraint (3) forces `w₂ > w₁`), `footnote_66` (Figure 3: under
  (4') the expected wage bill exceeds `w₀ + Φ`; weakly for concave `u`, strictly for strictly
  concave `u`), `claim_2_1_c` (the full-information wage induces low effort under
  unobservability).
* `claim_2_1_d` (CARA utility): both constraints (3) and (4) bind at an optimum, the corrected
  version of "it is easily seen that both constraints are binding" (see docs/corrections.md).
* `claim_2_1_e`: an instance in which (2) holds but the shareholders prefer low effort when effort
  is unobservable.
* `claim_2_1_f`: observable but unverifiable performance with many agents: committing to pay `w₂`
  to a fixed number of agents makes the total bill independent of the principal's reports.
* `claim_2_1_g`, `claim_2_1_h`: limited punishment `wᵢ ≥ w₀`: the participation constraint is
  slack (managerial rent); with CARA utility the optimal contract is `w₁ = w₀` with (3) binding.
-/

namespace TIO.TheoryOfTheFirm

/-- **Claim** (Tirole, §2.1, p. 36). Optimal risk sharing. Let profit take the values `Πᵢ` with
probabilities `pᵢ > 0`, the shareholders be risk neutral, and the manager's utility `u` be
continuous, strictly increasing and strictly concave (fn. 64). If the wages `wᵢ` maximize
`∑ pᵢ (Πᵢ - wᵢ)` subject to `∑ pᵢ u(wᵢ) ≥ U₀`, then the manager is fully insured: all `wᵢ` are
equal (the first-order condition `u'(wᵢ) = 1/λ`). -/
theorem claim_2_1_a {n : ℕ} {prob prof : Fin n → ℝ} (hp : ∀ i, 0 < prob i)
    (hp1 : ∑ i, prob i = 1) {u : ℝ → ℝ} (hcont : Continuous u) (hmono : StrictMono u)
    (hconc : StrictConcaveOn ℝ Set.univ u) {U₀ : ℝ} {w : Fin n → ℝ}
    (hw : U₀ ≤ ∑ i, prob i * u (w i))
    (hopt : ∀ w' : Fin n → ℝ, U₀ ≤ ∑ i, prob i * u (w' i) →
      ∑ i, prob i * (prof i - w' i) ≤ ∑ i, prob i * (prof i - w i)) :
    ∀ i j, w i = w j := by
  by_contra hne
  push Not at hne
  obtain ⟨j, k, hjk⟩ := hne
  set m := ∑ i, prob i * w i with hm
  set U := ∑ i, prob i * u (w i) with hU
  have hjensen : U < u m := by
    have := (hconc.lt_map_sum_iff_of_pos (t := Finset.univ) (w := prob) (p := w)
      (fun i _ => hp i) hp1 (fun i _ => Set.mem_univ _)).2
      ⟨j, Finset.mem_univ _, k, Finset.mem_univ _, hjk⟩
    simpa [smul_eq_mul] using this
  -- the minimum wage gives utility below `U`
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ w ⟨j, Finset.mem_univ _⟩
  have hlow : u (w i₀) ≤ U := by
    calc u (w i₀) = ∑ i, prob i * u (w i₀) := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ U := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hmono.monotone (hi₀ i (Finset.mem_univ _))) (hp i).le
  have hle : w i₀ ≤ m := by
    by_contra h
    exact absurd (hmono (not_le.mp h)) (not_lt.mpr (hlow.trans hjensen.le))
  obtain ⟨c, hc, huc⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlow, hjensen.le⟩
  have hcm : c < m := lt_of_le_of_ne hc.2 (fun h => by rw [h] at huc; linarith)
  have hfeas : U₀ ≤ ∑ i, prob i * u ((fun _ => c) i) := by
    simp only
    rw [← Finset.sum_mul, hp1, one_mul, huc]
    exact hw
  have := hopt (fun _ => c) hfeas
  have e1 : ∑ i, prob i * (prof i - (fun _ => c) i) = ∑ i, prob i * prof i - c := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  have e2 : ∑ i, prob i * (prof i - w i) = ∑ i, prob i * prof i - m := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm]
  rw [e1, e2] at this
  linarith

/-- The manager's incentive constraint (3) of Example 1 (Tirole, p. 37): working (`Π₂` with
probability `x`, disutility `Φ` in money) is preferred to shirking (`Π₂` with probability `y`). -/
def Ex1IC (u : ℝ → ℝ) (x y Φ w₁ w₂ : ℝ) : Prop :=
  y * u w₂ + (1 - y) * u w₁ ≤ x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ)

/-- The participation constraint (4) of Example 1 (Tirole, p. 37). -/
def Ex1PC (u : ℝ → ℝ) (x Φ w₀ w₁ w₂ : ℝ) : Prop :=
  u w₀ ≤ x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ)

/-- **Claim** (Tirole, §2.1, p. 37). With observable effort the contract calls for full insurance.
For any wages satisfying the participation constraint at effort level "work",
`x u(w₂ - Φ) + (1 - x) u(w₁ - Φ) ≥ u(w₀)`, the expected wage is at least `w₀ + Φ` (attained by
`w₁ = w₂ = w₀ + Φ`); at "shirk", `y u(w₂) + (1 - y) u(w₁) ≥ u(w₀)` forces an expected wage at
least `w₀` (attained by `w₁ = w₂ = w₀`). Here `u` is strictly increasing and concave. -/
theorem claim_2_1_b {u : ℝ → ℝ} (hmono : StrictMono u) (hconc : ConcaveOn ℝ Set.univ u)
    {x Φ w₀ w₁ w₂ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (u w₀ ≤ x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) → w₀ + Φ ≤ x * w₂ + (1 - x) * w₁) ∧
      (u w₀ ≤ x * u w₂ + (1 - x) * u w₁ → w₀ ≤ x * w₂ + (1 - x) * w₁) := by
  have jensen : ∀ a b : ℝ, x * u a + (1 - x) * u b ≤ u (x * a + (1 - x) * b) := fun a b =>
    hconc.2 (Set.mem_univ a) (Set.mem_univ b) hx0 (by linarith) (by ring)
  constructor
  · intro h
    have := jensen (w₂ - Φ) (w₁ - Φ)
    have h2 := hmono.le_iff_le.1 (h.trans this)
    linarith
  · intro h
    exact hmono.le_iff_le.1 (h.trans (jensen w₂ w₁))

/-- **Equation (2)** (Tirole, §2.1, p. 37). With observable effort, demanding high effort (profit
`xΠ₂ + (1 - x)Π₁ - (w₀ + Φ)`) is strictly better than demanding low effort (profit
`yΠ₂ + (1 - y)Π₁ - w₀`) if and only if `(x - y)(Π₂ - Π₁) > Φ`. -/
theorem eq_2 (x y P₁ P₂ Φ w₀ : ℝ) :
    y * P₂ + (1 - y) * P₁ - w₀ < x * P₂ + (1 - x) * P₁ - (w₀ + Φ) ↔ Φ < (x - y) * (P₂ - P₁) := by
  constructor <;> intro h <;> linarith

/-- **Footnote 65** (Tirole, p. 37). Equation (3) implies `w₂ > w₁`: if `w₂ ≤ w₁`, the left side
of (3) is below `x u(w₂) + (1 - x) u(w₁)` (`Φ > 0`, `u` strictly increasing), which is at most the
right side since `x > y`. -/
theorem footnote_65 {u : ℝ → ℝ} (hmono : StrictMono u) {x y Φ w₁ w₂ : ℝ} (hxy : y < x)
    (hx1 : x < 1) (hx0 : 0 < x) (hΦ : 0 < Φ) (hIC : Ex1IC u x y Φ w₁ w₂) : w₁ < w₂ := by
  by_contra h
  replace h := not_lt.mp h
  have a1 : u (w₂ - Φ) < u w₂ := hmono (by linarith)
  have a2 : u (w₁ - Φ) < u w₁ := hmono (by linarith)
  have a3 : u w₂ ≤ u w₁ := hmono.monotone h
  unfold Ex1IC at hIC
  nlinarith

/-- **Footnote 66 and Figure 3** (Tirole, p. 37). Under (4') the expected wage bill
`x w₂ + (1 - x) w₁` is at least `w₀ + Φ` for concave `u`, and strictly exceeds it if `u` is
strictly concave and `w₁ ≠ w₂` (which (3) guarantees, `footnote_65`). Tirole states the strict
inequality under concavity alone (docs/corrections.md). -/
theorem footnote_66 {u : ℝ → ℝ} (hmono : StrictMono u) {x Φ w₀ w₁ w₂ : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (h4 : x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) = u w₀) :
    (ConcaveOn ℝ Set.univ u → w₀ + Φ ≤ x * w₂ + (1 - x) * w₁) ∧
      (StrictConcaveOn ℝ Set.univ u → w₁ ≠ w₂ → w₀ + Φ < x * w₂ + (1 - x) * w₁) := by
  constructor
  · intro hconc
    exact (claim_2_1_b hmono hconc hx0.le hx1.le).1 h4.ge
  · intro hsc hne
    have := hsc.2 (Set.mem_univ (w₂ - Φ)) (Set.mem_univ (w₁ - Φ)) (by
      intro h; apply hne; linarith) hx0 (by linarith : (0 : ℝ) < 1 - x) (by ring)
    simp only [smul_eq_mul] at this
    rw [h4] at this
    have := hmono.lt_iff_lt.1 this
    linarith

/-- **Claim** (Tirole, §2.1, p. 37). Under unobservability the full-information wage for low effort,
`w₁ = w₂ = w₀`, still induces low effort (the manager strictly prefers shirking, `Φ > 0`) and
satisfies his participation constraint: the shareholders do not suffer from unobservability when
they want low effort. -/
theorem claim_2_1_c {u : ℝ → ℝ} (hmono : StrictMono u) {x Φ w₀ : ℝ} (hΦ : 0 < Φ) :
    x * u (w₀ - Φ) + (1 - x) * u (w₀ - Φ) < u w₀ := by
  have := hmono (show w₀ - Φ < w₀ by linarith)
  linarith

/-- Constant absolute risk aversion: `u(w) = -e^{-rw}`. -/
noncomputable def cara (r w : ℝ) : ℝ := -Real.exp (-(r * w))

/-- Under CARA, `u(w - k) = e^{rk} u(w)`. -/
theorem cara_sub (r w k : ℝ) : cara r (w - k) = Real.exp (r * k) * cara r w := by
  unfold cara
  rw [mul_neg, ← Real.exp_add]
  congr 2
  ring

/-- CARA utility is strictly increasing for `r > 0`. -/
theorem cara_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (cara r) := by
  intro a b hab
  unfold cara
  have : Real.exp (-(r * b)) < Real.exp (-(r * a)) :=
    Real.exp_lt_exp.2 (by nlinarith)
  linarith

/-- CARA utility is negative. -/
theorem cara_neg (r w : ℝ) : cara r w < 0 := by
  unfold cara; linarith [Real.exp_pos (-(r * w))]

/-- The inverse of CARA utility: `cara r (caraInv r V) = V` for `V < 0`. -/
noncomputable def caraInv (r V : ℝ) : ℝ := -Real.log (-V) / r

theorem cara_caraInv {r V : ℝ} (hr : 0 < r) (hV : V < 0) : cara r (caraInv r V) = V := by
  unfold cara caraInv
  rw [show -(r * (-Real.log (-V) / r)) = Real.log (-V) by field_simp, Real.exp_log (by linarith)]
  ring

theorem caraInv_cara {r : ℝ} (hr : 0 < r) (w : ℝ) : caraInv r (cara r w) = w := by
  unfold cara caraInv
  rw [neg_neg, Real.log_exp]
  field_simp

/-- **Claim** (Tirole, §2.1, p. 37), corrected. "Both constraints are binding": proved for
constant absolute risk aversion `u(w) = -e^{-rw}`, `r > 0`. If the wages `(w₁, w₂)` minimize the
expected wage bill `x w₂ + (1 - x) w₁` subject to (3) and (4) (with `0 < y < x < 1`, `Φ > 0`),
then (3) and (4) hold with equality. The participation constraint binds because lowering both
wages by the same amount preserves (3) exactly under CARA; the incentive constraint binds because
moving the utility levels `u(wᵢ - Φ)` towards their mean preserves (4) and lowers the bill
(Jensen). -/
theorem claim_2_1_d {r x y Φ w₀ w₁ w₂ : ℝ} (hr : 0 < r) (hy : 0 < y) (hxy : y < x) (hx1 : x < 1)
    (hΦ : 0 < Φ) (hIC : Ex1IC (cara r) x y Φ w₁ w₂) (hPC : Ex1PC (cara r) x Φ w₀ w₁ w₂)
    (hopt : ∀ v₁ v₂, Ex1IC (cara r) x y Φ v₁ v₂ → Ex1PC (cara r) x Φ w₀ v₁ v₂ →
      x * w₂ + (1 - x) * w₁ ≤ x * v₂ + (1 - x) * v₁) :
    x * cara r (w₂ - Φ) + (1 - x) * cara r (w₁ - Φ) = cara r w₀ ∧
      y * cara r w₂ + (1 - y) * cara r w₁ = x * cara r (w₂ - Φ) + (1 - x) * cara r (w₁ - Φ) := by
  have hx0 : 0 < x := hy.trans hxy
  unfold Ex1IC at hIC hopt
  unfold Ex1PC at hPC hopt
  set A := Real.exp (r * Φ) with hA
  have hA1 : 1 < A := by
    have := Real.add_one_le_exp (r * Φ)
    have : 0 < r * Φ := by positivity
    linarith
  -- utility levels `Vᵢ = u(wᵢ - Φ)`; `u(wᵢ) = Vᵢ / A`
  set V₁ := cara r (w₁ - Φ) with hV₁
  set V₂ := cara r (w₂ - Φ) with hV₂
  have hu₁ : cara r w₁ = V₁ / A := by
    rw [hV₁, cara_sub, ← hA]; field_simp
  have hu₂ : cara r w₂ = V₂ / A := by
    rw [hV₂, cara_sub, ← hA]; field_simp
  have hV₁n : V₁ < 0 := cara_neg _ _
  have hV₂n : V₂ < 0 := cara_neg _ _
  set L := x * V₂ + (1 - x) * V₁ with hL
  have hLn : L < 0 := by nlinarith
  rw [hu₁, hu₂] at hIC
  refine ⟨?_, ?_⟩
  · -- participation binds: shift both wages down by `δ = log(u(w₀)/L)/r`
    by_contra hne
    have hlt : cara r w₀ < L := lt_of_le_of_ne hPC (Ne.symm hne)
    have hu0 : cara r w₀ < 0 := cara_neg _ _
    have hq : 1 < cara r w₀ / L := by rw [one_lt_div_of_neg hLn]; exact hlt
    set δ := Real.log (cara r w₀ / L) / r with hδ
    have hδpos : 0 < δ := div_pos (Real.log_pos hq) hr
    have hexp : Real.exp (r * δ) = cara r w₀ / L := by
      rw [hδ, mul_div_cancel₀ _ hr.ne', Real.exp_log (by linarith)]
    have hshift : ∀ w, cara r (w - δ) = (cara r w₀ / L) * cara r w := by
      intro w; rw [cara_sub, hexp]
    have hshiftΦ : ∀ w, cara r (w - δ - Φ) = (cara r w₀ / L) * cara r (w - Φ) := by
      intro w; rw [show w - δ - Φ = (w - Φ) - δ by ring, hshift]
    have hk : 0 < cara r w₀ / L := by linarith
    have := hopt (w₁ - δ) (w₂ - δ) (by
        rw [hshift, hshift, hshiftΦ, hshiftΦ, hu₁, hu₂]
        nlinarith [mul_le_mul_of_nonneg_left hIC hk.le]) (by
        rw [hshiftΦ, hshiftΦ]
        have : cara r w₀ / L * L = cara r w₀ := div_mul_cancel₀ _ hLn.ne
        nlinarith)
    linarith
  · -- incentive constraint binds: contract the utility levels towards their mean
    by_contra hne
    rw [hu₁, hu₂] at hne
    have hslack : y * (V₂ / A) + (1 - y) * (V₁ / A) < L := lt_of_le_of_ne hIC hne
    have hw : w₁ < w₂ := footnote_65 (cara_strictMono hr) hxy hx1 hx0 hΦ (by
      unfold Ex1IC; rw [hu₁, hu₂]; exact hIC)
    have hVne : V₁ ≠ V₂ := by
      intro h
      have := (cara_strictMono hr).injective h
      linarith
    -- `g(t) = L - [(1 - t) Y + t L]/A`, affine, with `g(0) > 0` and `g(1) < 0`
    set Y := y * V₂ + (1 - y) * V₁ with hY
    have hg0 : 0 < L - Y / A := by
      have : Y / A = y * (V₂ / A) + (1 - y) * (V₁ / A) := by rw [hY]; field_simp
      linarith
    have hg1 : L - L / A < 0 := by
      have : L / A > L := by rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; nlinarith
      linarith
    set t := (L - Y / A) / ((L - Y / A) - (L - L / A)) with ht
    have hden : 0 < (L - Y / A) - (L - L / A) := by linarith
    have ht0 : 0 < t := div_pos hg0 hden
    have ht1 : t < 1 := by rw [div_lt_one hden]; linarith
    have hgt : L - ((1 - t) * Y + t * L) / A = 0 := by
      have : L - ((1 - t) * Y + t * L) / A = (1 - t) * (L - Y / A) + t * (L - L / A) := by
        field_simp; ring
      have h' : t * ((L - Y / A) - (L - L / A)) = L - Y / A := div_mul_cancel₀ _ hden.ne'
      rw [this]
      linear_combination (-1 : ℝ) * h'
    -- the new utility levels and wages
    set V₁' := (1 - t) * V₁ + t * L with hV₁'
    set V₂' := (1 - t) * V₂ + t * L with hV₂'
    have hV₁'n : V₁' < 0 := by nlinarith
    have hV₂'n : V₂' < 0 := by nlinarith
    have hmean : x * V₂' + (1 - x) * V₁' = L := by rw [hV₁', hV₂', hL]; ring
    have hmeanY : y * V₂' + (1 - y) * V₁' = (1 - t) * Y + t * L := by
      rw [hV₁', hV₂', hY]; ring
    set v₁ := caraInv r V₁' + Φ
    set v₂ := caraInv r V₂' + Φ
    have hc₁ : cara r (v₁ - Φ) = V₁' := by simp only [v₁, add_sub_cancel_right];
                                           exact cara_caraInv hr hV₁'n
    have hc₂ : cara r (v₂ - Φ) = V₂' := by simp only [v₂, add_sub_cancel_right];
                                           exact cara_caraInv hr hV₂'n
    have hc₁' : cara r v₁ = V₁' / A := by
      rw [← hc₁, cara_sub, ← hA]; field_simp
    have hc₂' : cara r v₂ = V₂' / A := by
      rw [← hc₂, cara_sub, ← hA]; field_simp
    have hfeasIC : y * cara r v₂ + (1 - y) * cara r v₁ ≤
        x * cara r (v₂ - Φ) + (1 - x) * cara r (v₁ - Φ) := by
      rw [hc₁, hc₂, hc₁', hc₂', hmean]
      have : y * (V₂' / A) + (1 - y) * (V₁' / A) = ((1 - t) * Y + t * L) / A := by
        rw [← hmeanY]; field_simp
      linarith
    have hfeasPC : cara r w₀ ≤ x * cara r (v₂ - Φ) + (1 - x) * cara r (v₁ - Φ) := by
      rw [hc₁, hc₂, hmean]; exact hPC
    have hle := hopt v₁ v₂ hfeasIC hfeasPC
    -- but the new bill is strictly lower (concavity of `log`)
    have hw₁ : w₁ = caraInv r V₁ + Φ := by rw [hV₁, caraInv_cara hr]; ring
    have hw₂ : w₂ = caraInv r V₂ + Φ := by rw [hV₂, caraInv_cara hr]; ring
    have hconc := strictConcaveOn_log_Ioi
    have hpos : ∀ V, V < 0 → (-V) ∈ Set.Ioi (0 : ℝ) := fun V hV => by
      simp only [Set.mem_Ioi]; linarith
    -- weak concavity for the moved levels, strict Jensen for the mean
    have k₁ : (1 - t) * Real.log (-V₁) + t * Real.log (-L) ≤ Real.log (-V₁') := by
      have := hconc.concaveOn.2 (hpos V₁ hV₁n) (hpos L hLn) (show (0 : ℝ) ≤ 1 - t by linarith)
        ht0.le (show (1 - t) + t = 1 by ring)
      simp only [smul_eq_mul] at this
      rw [hV₁']
      convert this using 2; ring
    have k₂ : (1 - t) * Real.log (-V₂) + t * Real.log (-L) ≤ Real.log (-V₂') := by
      have := hconc.concaveOn.2 (hpos V₂ hV₂n) (hpos L hLn) (show (0 : ℝ) ≤ 1 - t by linarith)
        ht0.le (show (1 - t) + t = 1 by ring)
      simp only [smul_eq_mul] at this
      rw [hV₂']
      convert this using 2; ring
    have k₃ : x * Real.log (-V₂) + (1 - x) * Real.log (-V₁) < Real.log (-L) := by
      have := hconc.2 (hpos V₂ hV₂n) (hpos V₁ hV₁n) (by intro h; apply hVne; linarith) hx0
        (by linarith : (0 : ℝ) < 1 - x) (show x + (1 - x) = 1 by ring)
      simp only [smul_eq_mul] at this
      rw [hL]
      convert this using 2; ring
    have hbill : x * v₂ + (1 - x) * v₁ < x * w₂ + (1 - x) * w₁ := by
      have m₁ := mul_le_mul_of_nonneg_left k₁ (show (0 : ℝ) ≤ 1 - x by linarith)
      have m₂ := mul_le_mul_of_nonneg_left k₂ hx0.le
      have m₃ := mul_lt_mul_of_pos_left k₃ ht0
      have key : x * Real.log (-V₂) + (1 - x) * Real.log (-V₁) <
          x * Real.log (-V₂') + (1 - x) * Real.log (-V₁') := by
        linarith
      have hdiv : (x * Real.log (-V₂) + (1 - x) * Real.log (-V₁)) / r <
          (x * Real.log (-V₂') + (1 - x) * Real.log (-V₁')) / r :=
        div_lt_div_of_pos_right key hr
      have ev : x * v₂ + (1 - x) * v₁ =
          Φ - (x * Real.log (-V₂') + (1 - x) * Real.log (-V₁')) / r := by
        simp only [v₁, v₂, caraInv]; ring
      have ew : x * w₂ + (1 - x) * w₁ =
          Φ - (x * Real.log (-V₂) + (1 - x) * Real.log (-V₁)) / r := by
        rw [hw₁, hw₂]; simp only [caraInv]; ring
      rw [ev, ew]
      linarith
    linarith

/-- In the CARA instance of `claim_2_1_e` (`u(w) = -e^{-w}`, `Φ = log 2`, `x = 3/4`, `y = 1/4`,
`w₀ = 0`), every wage pair satisfying (3) and (4) has `3w₂ + w₁ ≥ log(256/5)`. -/
theorem ex1_cara_bound {w₁ w₂ : ℝ} (hIC : Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) w₁ w₂)
    (hPC : Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 w₁ w₂) : Real.log (256 / 5) ≤ 3 * w₂ + w₁ := by
  have hsub : ∀ w, cara 1 (w - Real.log 2) = 2 * cara 1 w := by
    intro w; rw [cara_sub, one_mul, Real.exp_log (by norm_num)]
  unfold Ex1IC at hIC
  unfold Ex1PC at hPC
  rw [hsub, hsub] at hIC hPC
  set a := Real.exp (-w₂) with ha
  set b := Real.exp (-w₁) with hb
  have hca : cara 1 w₂ = -a := by simp [cara, ha]
  have hcb : cara 1 w₁ = -b := by simp [cara, hb]
  have hc0 : cara 1 0 = -1 := by simp [cara]
  rw [hca, hcb] at hIC hPC
  rw [hc0] at hPC
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hIC' : 5 * a ≤ b := by linarith
  have hPC' : 3 * a + b ≤ 2 := by linarith
  have ha4 : a ≤ 1 / 4 := by linarith
  have hpoly : a ^ 3 * b ≤ 5 / 256 := by
    have h1 : a ^ 3 * b ≤ a ^ 3 * (2 - 3 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : a ^ 3 * (2 - 3 * a) ≤ 5 / 256 := by
      have hfac : 5 / 256 - a ^ 3 * (2 - 3 * a) =
          (1 / 4 - a) * (5 / 64 + 5 / 16 * a + 5 / 4 * a ^ 2 - 3 * a ^ 3) := by ring
      have hq : 0 < 5 / 64 + 5 / 16 * a + 5 / 4 * a ^ 2 - 3 * a ^ 3 := by
        have : a ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ ha0.le ha4 3
        nlinarith [sq_nonneg a]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 4 - a by linarith) hq.le]
    linarith
  have hlog : Real.log (a ^ 3 * b) ≤ Real.log (5 / 256) :=
    Real.log_le_log (by positivity) hpoly
  have hsplit : Real.log (a ^ 3 * b) = -(3 * w₂) - w₁ := by
    rw [Real.log_mul (by positivity) hb0.ne', Real.log_pow, ha, hb, Real.log_exp, Real.log_exp]
    push_cast; ring
  have hinv : Real.log (256 / 5) = -Real.log (5 / 256) := by
    rw [← Real.log_inv]; norm_num
  rw [hsplit] at hlog
  linarith

/-- **Claim** (Tirole, §2.1, pp. 37-38). "The shareholders may be happier with the low effort under
unobservability even if equation 2 is satisfied." Instance: `u(w) = -e^{-w}`, `Φ = log 2`,
`x = 3/4`, `y = 1/4`, `w₀ = 0`, `Π₁ = 0`, `Π₂ = 3/2`. Equation (2) holds, `(x - y)(Π₂ - Π₁) =
3/4 > log 2`; the full-information wage `w₀` induces low effort and satisfies participation; but
every wage pair satisfying (3) and (4) gives the shareholders strictly less than low effort does. -/
theorem claim_2_1_e :
    Real.log 2 < (3 / 4 - 1 / 4) * (3 / 2 - 0) ∧
      1 / 4 * cara 1 0 + (1 - 1 / 4) * cara 1 0 >
        3 / 4 * cara 1 (0 - Real.log 2) + (1 - 3 / 4) * cara 1 (0 - Real.log 2) ∧
      ∀ w₁ w₂, Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) w₁ w₂ →
        Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 w₁ w₂ →
        3 / 4 * (3 / 2 - w₂) + (1 - 3 / 4) * (0 - w₁) < 1 / 4 * (3 / 2) + (1 - 1 / 4) * 0 - 0 := by
  have hl2 : Real.log 2 < 3 / 4 := by
    have := Real.log_two_lt_d9; linarith
  have hsub : ∀ w, cara 1 (w - Real.log 2) = 2 * cara 1 w := by
    intro w; rw [cara_sub, one_mul, Real.exp_log (by norm_num)]
  refine ⟨by linarith, ?_, fun w₁ w₂ hIC hPC => ?_⟩
  · rw [hsub]
    have := cara_neg 1 0
    linarith
  have hb := ex1_cara_bound hIC hPC
  have he3 : Real.exp 3 < 256 / 5 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := pow_lt_pow_left₀ he h0.le (by norm_num)
      _ < 256 / 5 := by norm_num
  have h3 : 3 < Real.log (256 / 5) := by
    have := Real.log_lt_log (Real.exp_pos 3) he3
    rwa [Real.log_exp] at this
  linarith

/-- **Instance** of `claim_2_1_d` (Tirole, §2.1, p. 37). In the CARA example of `claim_2_1_e` the
wages `w₁ = -log(5/4)`, `w₂ = log 4` satisfy (3) and (4) with equality and minimize the expected
wage bill among all wage pairs satisfying (3) and (4). -/
theorem claim_2_1_d_instance :
    Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) (-Real.log (5 / 4)) (Real.log 4) ∧
      Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 (-Real.log (5 / 4)) (Real.log 4) ∧
      ∀ v₁ v₂, Ex1IC (cara 1) (3 / 4) (1 / 4) (Real.log 2) v₁ v₂ →
        Ex1PC (cara 1) (3 / 4) (Real.log 2) 0 v₁ v₂ →
        3 / 4 * Real.log 4 + (1 - 3 / 4) * -Real.log (5 / 4) ≤ 3 / 4 * v₂ + (1 - 3 / 4) * v₁ := by
  have hsub : ∀ w, cara 1 (w - Real.log 2) = 2 * cara 1 w := by
    intro w; rw [cara_sub, one_mul, Real.exp_log (by norm_num)]
  have h4 : cara 1 (Real.log 4) = -(1 / 4) := by
    simp only [cara, one_mul]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h54 : cara 1 (-Real.log (5 / 4)) = -(5 / 4) := by
    simp only [cara, one_mul, neg_neg]; rw [Real.exp_log (by norm_num)]
  have hc0 : cara 1 0 = -1 := by simp [cara]
  refine ⟨?_, ?_, fun v₁ v₂ hIC hPC => ?_⟩
  · unfold Ex1IC; rw [hsub, hsub, h4, h54]; norm_num
  · unfold Ex1PC; rw [hsub, hsub, h4, h54, hc0]; norm_num
  · have := ex1_cara_bound hIC hPC
    have hval : 3 * Real.log 4 + -Real.log (5 / 4) = Real.log (256 / 5) := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_inv, ← Real.log_mul (by positivity)
        (by norm_num)]
      norm_num
    linarith

/-- **Claim** (Tirole, §2.1, pp. 38-39). Observable but unverifiable performance with many agents:
under the commitment "I will pay `w₂` to `k` of my `N` agents and `w₁` to the rest", the total
wage bill `k w₂ + (N - k) w₁` does not depend on which agents the principal announces as most
productive, so he has no incentive to misrepresent performances. (With a single agent and
`w₁ < w₂`, by contrast, he gains `w₂ - w₁ > 0` by reporting low profit.) -/
theorem claim_2_1_f {N k : ℕ} (w₁ w₂ : ℝ) (s : Fin N → Bool)
    (hs : (Finset.univ.filter fun i => s i = true).card = k) (hk : k ≤ N) :
    ∑ i, (if s i = true then w₂ else w₁) = k * w₂ + (N - k : ℕ) * w₁ := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hs, nsmul_eq_mul, nsmul_eq_mul]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin N => s i = true)
  simp only [Finset.card_univ, Fintype.card_fin, hs] at this
  rw [show (Finset.univ.filter fun i => ¬ s i = true).card = N - k by omega]

/-- **Claim** (Tirole, §2.1, p. 39). Limited punishment, `wᵢ ≥ w₀`: since (3) forces `w₂ > w₁ ≥ w₀`
and the manager can always choose not to work, his expected utility is at least
`y u(w₂) + (1 - y) u(w₁) > u(w₀)`: the participation constraint is not binding and the manager
enjoys a rent. -/
theorem claim_2_1_g {u : ℝ → ℝ} (hmono : StrictMono u) {x y Φ w₀ w₁ w₂ : ℝ} (hy : 0 < y)
    (hxy : y < x) (hx1 : x < 1) (hΦ : 0 < Φ) (hIC : Ex1IC u x y Φ w₁ w₂) (hw₁ : w₀ ≤ w₁) :
    u w₀ < y * u w₂ + (1 - y) * u w₁ ∧ u w₀ < x * u (w₂ - Φ) + (1 - x) * u (w₁ - Φ) := by
  have h12 := footnote_65 hmono hxy hx1 (hy.trans hxy) hΦ hIC
  have a1 : u w₀ < u w₂ := hmono (by linarith)
  have a2 : u w₀ ≤ u w₁ := hmono.monotone hw₁
  have : u w₀ < y * u w₂ + (1 - y) * u w₁ := by nlinarith
  exact ⟨this, this.trans_le hIC⟩

/-- **Claim** (Tirole, §2.1, p. 39), with CARA utility `u(w) = -e^{-rw}`: under limited punishment
`wᵢ ≥ w₀`, write `A = e^{rΦ}`, `a = Ax - y` and `b = (1 - y) - (1 - x)A`. If `b ≤ 0` no wage pair
satisfies (3). If `b > 0`, (3) is `w₂ - w₁ ≥ D = log(a/b)/r > 0`, and the unique cost-minimizing
contract is `w₁ = w₀`, `w₂ = w₀ + D`: "`w₁` is equal to `w₀`, and `w₂` is then given by
equation 3'". -/
theorem claim_2_1_h {r x y Φ w₀ : ℝ} (hr : 0 < r) (hy : 0 < y) (hxy : y < x) (hx1 : x < 1)
    (hΦ : 0 < Φ) :
    let A := Real.exp (r * Φ)
    let a := A * x - y
    let b := (1 - y) - (1 - x) * A
    let D := Real.log (a / b) / r
    (b ≤ 0 → ∀ w₁ w₂, ¬ Ex1IC (cara r) x y Φ w₁ w₂) ∧
      (0 < b → 0 < D ∧ Ex1IC (cara r) x y Φ w₀ (w₀ + D) ∧
        (∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ → w₀ ≤ w₁ →
          x * (w₀ + D) + (1 - x) * w₀ ≤ x * w₂ + (1 - x) * w₁) ∧
        (∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ → w₀ ≤ w₁ →
          x * w₂ + (1 - x) * w₁ = x * (w₀ + D) + (1 - x) * w₀ → w₁ = w₀ ∧ w₂ = w₀ + D)) := by
  intro A a b D
  have hA1 : 1 < A := by
    have := Real.add_one_le_exp (r * Φ)
    have : 0 < r * Φ := by positivity
    linarith
  have hx0 : 0 < x := hy.trans hxy
  have ha : 0 < a := by simp only [a]; nlinarith
  have hab : a - b = A - 1 := by simp only [a, b]; ring
  -- (3) in exponential form: `a e^{-r w₂} ≤ b e^{-r w₁}`
  have hIC : ∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ ↔
      a * Real.exp (-(r * w₂)) ≤ b * Real.exp (-(r * w₁)) := by
    intro w₁ w₂
    unfold Ex1IC
    rw [cara_sub, cara_sub]
    simp only [cara, a, b, A]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun hb w₁ w₂ h => ?_, fun hb => ?_⟩
  · have := (hIC w₁ w₂).1 h
    have : 0 < a * Real.exp (-(r * w₂)) := mul_pos ha (Real.exp_pos _)
    have : b * Real.exp (-(r * w₁)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (Real.exp_pos _).le
    linarith
  have hratio : 1 < a / b := by rw [one_lt_div hb]; linarith
  have hD : 0 < D := div_pos (Real.log_pos hratio) hr
  -- (3) is `w₂ - w₁ ≥ D`
  have hIC' : ∀ w₁ w₂, Ex1IC (cara r) x y Φ w₁ w₂ ↔ D ≤ w₂ - w₁ := by
    intro w₁ w₂
    rw [hIC]
    have hab' : 0 < a / b := by linarith
    rw [show a * Real.exp (-(r * w₂)) ≤ b * Real.exp (-(r * w₁)) ↔
        a / b ≤ Real.exp (r * (w₂ - w₁)) by
      rw [div_le_iff₀ hb, show r * (w₂ - w₁) = -(r * w₁) - -(r * w₂) by ring, Real.exp_sub,
        div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
      constructor <;> intro h <;> linarith]
    rw [← Real.log_le_iff_le_exp hab', div_le_iff₀ hr]
    constructor <;> intro h <;> linarith
  refine ⟨hD, (hIC' _ _).2 (by linarith), fun w₁ w₂ h hw => ?_, fun w₁ w₂ h hw heq => ?_⟩
  · have := (hIC' w₁ w₂).1 h
    nlinarith
  · have := (hIC' w₁ w₂).1 h
    have h1 : w₁ = w₀ := by nlinarith
    refine ⟨h1, ?_⟩
    subst h1
    nlinarith

end TIO.TheoryOfTheFirm
