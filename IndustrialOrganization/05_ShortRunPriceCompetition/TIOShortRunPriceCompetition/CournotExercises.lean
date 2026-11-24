/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOShortRunPriceCompetition.CournotOligopoly

/-!
# Exercises 5.3-5.5: mergers, input prices and multimarket contact under Cournot competition

Tirole, *The Theory of Industrial Organization*, §5.4, p. 221 (Exercises 5.3, 5.4, 5.5), with the
Answers and Hints on p. 235.

* `exercise_5_3_i`-`exercise_5_3_iii`: three identical firms with demand `1 − Q` and zero cost
  (MWG's Exercise 12.C.7 via `eq_5_11`); a two-firm merger lowers the merging firms' profit
  (`1/9 < 2 · 1/16`), a three-firm merger (monopoly, MWG's Example 12.B.1) raises it.
  `exercise_5_3_iv`: a precise instance of the verbal part (iv), differentiated Bertrand
  competition with demands `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4` (strategic complements): the two-firm merger
  is profitable, the merged firm and the outsider raise their prices.
* `exercise_5_4_i`, `exercise_5_4_ii`: firm 1's equilibrium profit `(1 − r)²/9` does not depend on
  the wage `w` on the interior range, with the envelope decomposition `q₁(−∂q₂/∂w − 1) = 0`.
* `exercise_5_5_i`, `exercise_5_5_ii`, `exercise_5_5_ii_corner`, `exercise_5_5_iii`: the
  multimarket firm. For `1/4 ≤ a ≤ 2` the unique equilibrium is `q₁ = (2 − a)/7`,
  `x₁ = (8a − 2)/21`, `q₂ = (5 + a)/21`; for `a ≤ 1/4` it is `(1/4, 0, 1/4)`. Firm 1's equilibrium
  profit is not differentiable at `a = 1/4`: its left derivative is `0` and its right
  derivative is `−1/84 = −q₁/21 < 0` (envelope theorem), so a small increase of `a` above `1/4`
  hurts firm 1 (on `(1/4, 71/228)`).

Departure: in Exercise 5.5(iii) "a small increase in `a` hurts firm 1" is proved for the right
derivative and for all `a ∈ (1/4, 71/228)`; the two-sided derivative at `1/4` does not exist.
-/

namespace TIO.ShortRunPriceCompetition

open MWG.MarketPower Filter Topology

/-- One-dimensional Kuhn-Tucker conditions from a quadratic deviation bound: if
`t g − k t² ≤ 0` for every `t ≥ −z` (with `k > 0`, `z ≥ 0`), then `g ≤ 0` and `z = 0 ∨ g = 0`. -/
theorem cx_kkt {g k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z)
    (h : ∀ t, -z ≤ t → t * g - k * t ^ 2 ≤ 0) : g ≤ 0 ∧ (z = 0 ∨ g = 0) := by
  have hg : g ≤ 0 := by
    by_contra hc
    have hc : 0 < g := not_le.1 hc
    have ht : 0 < g / (2 * k) := by positivity
    have e : k * (g / (2 * k)) ^ 2 = g / 2 * (g / (2 * k)) := by field_simp
    have := h (g / (2 * k)) (by linarith)
    rw [e] at this
    nlinarith [mul_pos ht hc]
  refine ⟨hg, ?_⟩
  rcases hz.lt_or_eq with hz | hz
  · right
    by_contra hne
    have hgl : g < 0 := lt_of_le_of_ne hg hne
    set s := min z (-g / (2 * k)) with hs
    have hs0 : 0 < s := lt_min hz (by apply div_pos <;> linarith)
    have hs1 : s ≤ z := min_le_left _ _
    have hs2 : s ≤ -g / (2 * k) := min_le_right _ _
    have e : k * (-g / (2 * k)) = -g / 2 := by field_simp
    have hks : k * s ≤ -g / 2 := (mul_le_mul_of_nonneg_left hs2 hk.le).trans e.le
    have := h (-s) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hks hs0.le, mul_neg_of_pos_of_neg hs0 hgl]
  · exact Or.inl hz.symm

/-! ### Exercise 5.3 -/

/-- **Exercise 5.3(i)** (Tirole, p. 221; answer p. 235). Three identical firms, demand
`P(Q) = 1 − Q`, zero marginal cost: the unique Cournot equilibrium is `qᵢ = 1/4`, with price
`1/4` and profit `Πⁱ = 1/16`. -/
theorem exercise_5_3_i :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 3 => (1 : ℝ) / 4) ∧
      (∀ q, IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) q →
        q = fun _ : Fin 3 => (1 : ℝ) / 4) ∧
      1 - ∑ _j : Fin 3, (1 : ℝ) / 4 = 1 / 4 ∧
      ∀ i, cournotGenProfit (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 3 => (1 : ℝ) / 4) i =
        1 / 16 := by
  have h := eq_5_11 (ι := Fin 3) (c := 0) (by norm_num)
  have hp := eq_5_13 (ι := Fin 3) 0
  have e : (1 - 0) / ((Fintype.card (Fin 3) : ℝ) + 1) = 1 / 4 := by norm_num
  rw [e] at h hp
  refine ⟨h.1, h.2, by norm_num, fun i => ?_⟩
  rw [hp i]
  norm_num

/-- **Exercise 5.3(ii)** (Tirole, p. 221; answer p. 235). If two of the three firms merge, the
industry is a duopoly whose unique equilibrium is `qᵢ = 1/3` with profit `1/9` per firm; the
merged firm earns `1/9 < 2 · 1/16`, less than the two merging firms earned before. -/
theorem exercise_5_3_ii :
    IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) ∧
      (∀ q, IsCournotGenNE (fun Q => 1 - Q) (fun _ z => 0 * z) q →
        q = fun _ : Fin 2 => (1 : ℝ) / 3) ∧
      cournotGenProfit (fun Q => 1 - Q) (fun _ z => 0 * z) (fun _ : Fin 2 => (1 : ℝ) / 3) 0 =
        1 / 9 ∧ (1 : ℝ) / 9 < 2 * (1 / 16) := by
  have h := eq_5_11 (ι := Fin 2) (c := 0) (by norm_num)
  have hp := eq_5_13 (ι := Fin 2) 0 0
  have e : (1 - 0) / ((Fintype.card (Fin 2) : ℝ) + 1) = 1 / 3 := by norm_num
  rw [e] at h hp
  refine ⟨h.1, h.2, by rw [hp]; norm_num, by norm_num⟩

/-- **Exercise 5.3(iii)** (Tirole, p. 221; answer p. 235). If all three firms merge, the monopoly
optimum (MWG's `example_12_B_1`) is the unique `qᵐ = 1/2`, with profit `1/4`, which exceeds the
three firms' Cournot profits `3 · 1/16`: this merger is profitable. -/
theorem exercise_5_3_iii :
    IsMonopolyOptimum (fun q => 1 - 1 * q) (fun q => 0 * q) (1 / 2) ∧
      (∀ q, IsMonopolyOptimum (fun q => 1 - 1 * q) (fun q => 0 * q) q → q = 1 / 2) ∧
      monopolyProfit (fun q => 1 - 1 * q) (fun q => 0 * q) (1 / 2) = 1 / 4 ∧
      3 * ((1 : ℝ) / 16) < 1 / 4 := by
  obtain ⟨-, h1, h2, -, -⟩ := example_12_B_1 (a := 1) (b := 1) (c := 0) one_pos one_pos
  have e : ((1 : ℝ) - 0) / (2 * 1) = 1 / 2 := by norm_num
  rw [e] at h1 h2
  exact ⟨h1, h2, by simp only [monopolyProfit]; norm_num, by norm_num⟩

/-- Differentiated demand for Exercise 5.3(iv): `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4`. -/
noncomputable def cxDemand (pi pj pk : ℝ) : ℝ := 1 - pi + (pj + pk) / 4

/-- Three independent price-setting firms (zero cost): a Nash equilibrium in prices. -/
def IsCx3Eqm (p₁ p₂ p₃ : ℝ) : Prop :=
  (∀ x, x * cxDemand x p₂ p₃ ≤ p₁ * cxDemand p₁ p₂ p₃) ∧
    (∀ x, x * cxDemand x p₁ p₃ ≤ p₂ * cxDemand p₂ p₁ p₃) ∧
    ∀ x, x * cxDemand x p₁ p₂ ≤ p₃ * cxDemand p₃ p₁ p₂

/-- The merged firm's profit, selling products 1 and 2 at prices `a = (a₁, a₂)`. -/
noncomputable def cxMerged (a : ℝ × ℝ) (p₃ : ℝ) : ℝ :=
  a.1 * cxDemand a.1 a.2 p₃ + a.2 * cxDemand a.2 a.1 p₃

/-- The outsider's profit. -/
noncomputable def cxOutsider (p₃ : ℝ) (a : ℝ × ℝ) : ℝ := p₃ * cxDemand p₃ a.1 a.2

/-- A concave quadratic is maximised only at its vertex. -/
theorem cx_vertex {a k : ℝ} (h : ∀ x, -x ^ 2 + k * x ≤ -a ^ 2 + k * a) : a = k / 2 := by
  have := h (k / 2)
  have hsq : (a - k / 2) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  linarith

/-- **Exercise 5.3(iv)** (Tirole, p. 221; answer p. 235), a precise instance of the verbal
question. With differentiated products, zero costs and demands `Dᵢ = 1 − pᵢ + (pⱼ + pₖ)/4`
(prices are strategic complements: each best response `(1 + (pⱼ + pₖ)/4)/2` increases in the
rivals' prices), the unique pre-merger equilibrium is `pᵢ = 2/3` with profits `4/9`. After firms
1 and 2 merge, the unique equilibrium (`IsNashPair` of the merged firm and the outsider) is
`p₁ = p₂ = 18/23`, `p₃ = 16/23`: all prices rise, and the merger is profitable,
`2 · (18/23)(27/46) > 2 · 4/9`. -/
theorem exercise_5_3_iv :
    (IsCx3Eqm (2 / 3) (2 / 3) (2 / 3) ∧
      (∀ p₁ p₂ p₃, IsCx3Eqm p₁ p₂ p₃ → p₁ = 2 / 3 ∧ p₂ = 2 / 3 ∧ p₃ = 2 / 3) ∧
      (2 / 3 : ℝ) * cxDemand (2 / 3) (2 / 3) (2 / 3) = 4 / 9) ∧
    (IsNashPair cxMerged cxOutsider (18 / 23, 18 / 23) (16 / 23) ∧
      (∀ a p₃, IsNashPair cxMerged cxOutsider a p₃ → a = (18 / 23, 18 / 23) ∧ p₃ = 16 / 23) ∧
      cxMerged (18 / 23, 18 / 23) (16 / 23) = 2 * ((18 / 23) * (27 / 46))) ∧
    2 * (4 / 9 : ℝ) < 2 * ((18 / 23) * (27 / 46)) ∧ (2 / 3 : ℝ) < 18 / 23 ∧
      (2 / 3 : ℝ) < 16 / 23 := by
  refine ⟨⟨⟨fun x => ?_, fun x => ?_, fun x => ?_⟩, fun p₁ p₂ p₃ h => ?_, by
    simp only [cxDemand]; norm_num⟩, ⟨⟨fun b => ?_, fun x => ?_⟩, fun a p₃ h => ?_, by
    simp only [cxMerged, cxDemand]; norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · simp only [cxDemand]; nlinarith [sq_nonneg (x - 2 / 3)]
  · simp only [cxDemand]; nlinarith [sq_nonneg (x - 2 / 3)]
  · simp only [cxDemand]; nlinarith [sq_nonneg (x - 2 / 3)]
  · obtain ⟨h1, h2, h3⟩ := h
    have e1 := cx_vertex (a := p₁) (k := 1 + (p₂ + p₃) / 4) fun x => by
      have := h1 x; simp only [cxDemand] at this; nlinarith
    have e2 := cx_vertex (a := p₂) (k := 1 + (p₁ + p₃) / 4) fun x => by
      have := h2 x; simp only [cxDemand] at this; nlinarith
    have e3 := cx_vertex (a := p₃) (k := 1 + (p₁ + p₂) / 4) fun x => by
      have := h3 x; simp only [cxDemand] at this; nlinarith
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp only [cxMerged, cxDemand]
    nlinarith [sq_nonneg (b.1 + b.2 - 36 / 23), sq_nonneg (b.1 - b.2)]
  · simp only [cxOutsider, cxDemand]; nlinarith [sq_nonneg (x - 16 / 23)]
  · obtain ⟨h1, h2⟩ := h
    have e1 := cx_vertex (a := a.1) (k := 1 + a.2 / 2 + p₃ / 4) fun x => by
      have := h1 (x, a.2); simp only [cxMerged, cxDemand] at this; nlinarith
    have e2 := cx_vertex (a := a.2) (k := 1 + a.1 / 2 + p₃ / 4) fun x => by
      have := h1 (a.1, x); simp only [cxMerged, cxDemand] at this; nlinarith
    have e3 := cx_vertex (a := p₃) (k := 1 + (a.1 + a.2) / 4) fun x => by
      have := h2 x; simp only [cxOutsider, cxDemand] at this; nlinarith
    refine ⟨Prod.ext (by simp only; linarith) (by simp only; linarith), by linarith⟩

/-! ### Exercise 5.4 -/

/-- **Exercise 5.4(i)** (Tirole, p. 221; answer p. 235). Firm 1 uses one unit of labour and one
of raw material per unit of output (`c₁ = w + r`), firm 2 two units of labour and one of raw
material (`c₂ = 2w + r`); demand `p = 1 − q₁ − q₂`. If `1 − r > 0` and `1 − r − 3w > 0`, the
unique Cournot equilibrium is `q₁ = (1 − r)/3`, `q₂ = (1 − r − 3w)/3` (from `claim_5_4_j`). -/
theorem exercise_5_4_i {w r : ℝ} (h1 : 0 < 1 - r) (h2 : 0 < 1 - r - 3 * w) :
    IsCourEqm (fun Q => 1 - Q) (fun z => (w + r) * z) (fun z => (2 * w + r) * z)
        ((1 - r) / 3) ((1 - r - 3 * w) / 3) ∧
      ∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => (w + r) * z) (fun z => (2 * w + r) * z)
        q₁ q₂ → q₁ = (1 - r) / 3 ∧ q₂ = (1 - r - 3 * w) / 3 := by
  have hj := claim_5_4_j (c₁ := w + r) (c₂ := 2 * w + r) (by linarith) (by linarith)
  have e1 : (1 - 2 * (w + r) + (2 * w + r)) / 3 = (1 - r) / 3 := by ring
  have e2 : (1 - 2 * (2 * w + r) + (w + r)) / 3 = (1 - r - 3 * w) / 3 := by ring
  rw [e1, e2] at hj
  exact ⟨hj.1, hj.2.1⟩

/-- **Exercise 5.4(ii)** (Tirole, p. 221; answer p. 235). On the interior range firm 1's
equilibrium profit is `(1 − r)²/9`, independent of the wage `w`: its derivative in `w` is `0`.
The envelope theorem: with `Π¹ = max_{q₁} q₁[1 − q₁ − q₂(w) − (r + w)]`, the first-order term
vanishes (`1 − 2q₁ − q₂ − r − w = 0`), `∂q₂/∂w = −1`, and `∂Π¹/∂w = q₁(−∂q₂/∂w − 1) = 0`: the
direct cost effect is exactly offset by the weakening of the labour-intensive rival. -/
theorem exercise_5_4_ii {r : ℝ} (w : ℝ) (h1 : 0 < 1 - r) (h2 : 0 < 1 - r - 3 * w) :
    courProfit (fun Q => 1 - Q) (fun z => (w + r) * z) ((1 - r) / 3) ((1 - r - 3 * w) / 3) =
        (1 - r) ^ 2 / 9 ∧
      HasDerivAt (fun v => courProfit (fun Q => 1 - Q) (fun z => (v + r) * z) ((1 - r) / 3)
        ((1 - r - 3 * v) / 3)) 0 w ∧
      1 - 2 * ((1 - r) / 3) - (1 - r - 3 * w) / 3 - (r + w) = 0 ∧
      HasDerivAt (fun v => (1 - r - 3 * v) / 3) (-1) w ∧
      (1 - r) / 3 * (-(-1) - 1) = 0 := by
  have _ := h1
  have _ := h2
  have hc : ∀ v, courProfit (fun Q => 1 - Q) (fun z => (v + r) * z) ((1 - r) / 3)
      ((1 - r - 3 * v) / 3) = (1 - r) ^ 2 / 9 := fun v => by simp only [courProfit]; ring
  refine ⟨hc w, ?_, by ring, ?_, by ring⟩
  · simp only [hc]; exact hasDerivAt_const w _
  · have := (((hasDerivAt_id w).const_mul 3).const_sub (1 - r)).div_const 3
    exact this.congr_deriv (by norm_num)

/-! ### Exercise 5.5 -/

/-- **Exercise 5.5(i)** (Tirole, p. 221; answer p. 235). Two firms with cost `q²/2` and demand
`p = 1 − (q₁ + q₂)`: the unique Cournot equilibrium is `q₁ = q₂ = 1/4`, each profit is `3/32`,
and the marginal cost there is `1/4`. -/
theorem exercise_5_5_i :
    IsCourEqm (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (fun z => z ^ 2 / 2) (1 / 4) (1 / 4) ∧
      (∀ q₁ q₂, IsCourEqm (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (fun z => z ^ 2 / 2) q₁ q₂ →
        q₁ = 1 / 4 ∧ q₂ = 1 / 4) ∧
      courProfit (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (1 / 4) (1 / 4) = 3 / 32 ∧
      HasDerivAt (fun z : ℝ => z ^ 2 / 2) (1 / 4) (1 / 4) := by
  refine ⟨⟨⟨by norm_num, fun y _ => ?_⟩, ⟨by norm_num, fun y _ => ?_⟩⟩, fun q₁ q₂ h => ?_,
    by simp only [courProfit]; norm_num, ?_⟩
  · simp only [courProfit]; nlinarith [sq_nonneg (y - 1 / 4)]
  · simp only [courProfit]; nlinarith [sq_nonneg (y - 1 / 4)]
  · have k1 := cx_kkt (k := 3 / 2) (g := 1 - 3 * q₁ - q₂) (z := q₁) (by norm_num) h.1.1
      fun t ht => by
        have := h.1.2 (q₁ + t) (by linarith); simp only [courProfit] at this; nlinarith
    have k2 := cx_kkt (k := 3 / 2) (g := 1 - 3 * q₂ - q₁) (z := q₂) (by norm_num) h.2.1
      fun t ht => by
        have := h.2.2 (q₂ + t) (by linarith); simp only [courProfit] at this; nlinarith
    rcases k1 with ⟨a1, b1 | b1⟩ <;> rcases k2 with ⟨a2, b2 | b2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  · have := (hasDerivAt_pow 2 (1 / 4 : ℝ)).div_const 2
    exact this.congr_deriv (by norm_num)

/-- Firm 1's profit in Exercise 5.5(ii): `q₁(1 − q₁ − q₂) + x₁(a − x₁) − (q₁ + x₁)²/2`. -/
noncomputable def cxMM1 (a q₁ x₁ q₂ : ℝ) : ℝ :=
  q₁ * (1 - q₁ - q₂) + x₁ * (a - x₁) - (q₁ + x₁) ^ 2 / 2

/-- Firm 2's profit in Exercise 5.5(ii): `q₂(1 − q₁ − q₂) − q₂²/2`. -/
noncomputable def cxMM2 (q₂ q₁ : ℝ) : ℝ := q₂ * (1 - q₁ - q₂) - q₂ ^ 2 / 2

/-- The simultaneous-move game of Exercise 5.5(ii): firm 1 chooses `(q₁, x₁) ≥ 0`, firm 2
chooses `q₂ ≥ 0`; a Nash equilibrium. -/
def IsCxMMEqm (a q₁ x₁ q₂ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ x₁ ∧ 0 ≤ q₂ ∧ (∀ q x, 0 ≤ q → 0 ≤ x → cxMM1 a q x q₂ ≤ cxMM1 a q₁ x₁ q₂) ∧
    ∀ y, 0 ≤ y → cxMM2 y q₁ ≤ cxMM2 q₂ q₁

/-- Firm 2's profit is the exact Cournot form with cost `q²/2`. -/
theorem cxMM2_eq (q₂ q₁ : ℝ) :
    cxMM2 q₂ q₁ = courProfit (fun Q => 1 - Q) (fun z => z ^ 2 / 2) q₂ q₁ := by
  simp only [cxMM2, courProfit]; ring

/-- The Kuhn-Tucker conditions of every equilibrium of Exercise 5.5(ii). -/
theorem cx_mm_kkt {a q₁ x₁ q₂ : ℝ} (h : IsCxMMEqm a q₁ x₁ q₂) :
    (1 - 3 * q₁ - q₂ - x₁ ≤ 0 ∧ (q₁ = 0 ∨ 1 - 3 * q₁ - q₂ - x₁ = 0)) ∧
      (a - 3 * x₁ - q₁ ≤ 0 ∧ (x₁ = 0 ∨ a - 3 * x₁ - q₁ = 0)) ∧
      (1 - q₁ - 3 * q₂ ≤ 0 ∧ (q₂ = 0 ∨ 1 - q₁ - 3 * q₂ = 0)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨cx_kkt (k := 3 / 2) (by norm_num) h1 fun t ht => ?_,
    cx_kkt (k := 3 / 2) (by norm_num) h2 fun t ht => ?_,
    cx_kkt (k := 3 / 2) (by norm_num) h3 fun t ht => ?_⟩
  · have := h4 (q₁ + t) x₁ (by linarith) h2; simp only [cxMM1] at this; nlinarith
  · have := h4 q₁ (x₁ + t) h1 (by linarith); simp only [cxMM1] at this; nlinarith
  · have := h5 (q₂ + t) (by linarith); simp only [cxMM2] at this; nlinarith

/-- **Exercise 5.5(ii)** (Tirole, p. 221; answer p. 235). Firm 1 also sells `x₁` on a second
market with demand `p = a − x₁`, its cost becoming `(q₁ + x₁)²/2`. On the relevant range
`1/4 ≤ a ≤ 2` (where `x₁ ≥ 0` and `q₁ ≥ 0`) the unique equilibrium is `q₁ = (2 − a)/7`,
`x₁ = (8a − 2)/21`, `q₂ = (5 + a)/21`. -/
theorem exercise_5_5_ii {a : ℝ} (ha : 1 / 4 ≤ a) (ha' : a ≤ 2) :
    IsCxMMEqm a ((2 - a) / 7) ((8 * a - 2) / 21) ((5 + a) / 21) ∧
      ∀ q₁ x₁ q₂, IsCxMMEqm a q₁ x₁ q₂ →
        q₁ = (2 - a) / 7 ∧ x₁ = (8 * a - 2) / 21 ∧ q₂ = (5 + a) / 21 := by
  refine ⟨⟨by linarith, by linarith, by linarith, fun q x _ _ => ?_, fun y _ => ?_⟩,
    fun q₁ x₁ q₂ h => ?_⟩
  · simp only [cxMM1]
    nlinarith [sq_nonneg (q - (2 - a) / 7 + (x - (8 * a - 2) / 21)),
      sq_nonneg (q - (2 - a) / 7), sq_nonneg (x - (8 * a - 2) / 21)]
  · simp only [cxMM2]; nlinarith [sq_nonneg (y - (5 + a) / 21)]
  · have hn := h
    obtain ⟨h1, h2, h3, -, -⟩ := hn
    obtain ⟨⟨a1, b1 | b1⟩, ⟨a2, b2 | b2⟩, ⟨a3, b3 | b3⟩⟩ := cx_mm_kkt h <;>
      exact ⟨by linarith, by linarith, by linarith⟩

/-- **Exercise 5.5(ii), below the relevant range** (Tirole, p. 221). For `a ≤ 1/4` firm 1 does
not sell on the second market: the unique equilibrium is `q₁ = 1/4`, `x₁ = 0`, `q₂ = 1/4`, the
equilibrium of Exercise 5.5(i). -/
theorem exercise_5_5_ii_corner {a : ℝ} (ha : a ≤ 1 / 4) :
    IsCxMMEqm a (1 / 4) 0 (1 / 4) ∧
      ∀ q₁ x₁ q₂, IsCxMMEqm a q₁ x₁ q₂ → q₁ = 1 / 4 ∧ x₁ = 0 ∧ q₂ = 1 / 4 := by
  refine ⟨⟨by norm_num, le_rfl, by norm_num, fun q x _ hx => ?_, fun y _ => ?_⟩,
    fun q₁ x₁ q₂ h => ?_⟩
  · simp only [cxMM1]
    nlinarith [sq_nonneg (q - 1 / 4 + x), sq_nonneg (q - 1 / 4), sq_nonneg x,
      mul_nonneg hx (by linarith : (0 : ℝ) ≤ 1 / 4 - a)]
  · simp only [cxMM2]; nlinarith [sq_nonneg (y - 1 / 4)]
  · have hn := h
    obtain ⟨h1, h2, h3, -, -⟩ := hn
    obtain ⟨⟨a1, b1 | b1⟩, ⟨a2, b2 | b2⟩, ⟨a3, b3 | b3⟩⟩ := cx_mm_kkt h <;>
      exact ⟨by linarith, by linarith, by linarith⟩

/-- Firm 1's equilibrium profit in Exercise 5.5 as a function of `a` (for `a ≤ 2`): the profit at
the unique equilibrium of `exercise_5_5_ii` (`a ≥ 1/4`) and `exercise_5_5_ii_corner`
(`a ≤ 1/4`), written with `ā = max a (1/4)`. -/
noncomputable def cxValue (a : ℝ) : ℝ :=
  cxMM1 a ((2 - max a (1 / 4)) / 7) ((8 * max a (1 / 4) - 2) / 21) ((5 + max a (1 / 4)) / 21)

/-- For `a ≥ 1/4`, `V(a) = (171a² − 96a + 96)/882`. -/
theorem cxValue_of_ge {a : ℝ} (ha : 1 / 4 ≤ a) :
    cxValue a = (171 * a ^ 2 - 96 * a + 96) / 882 := by
  simp only [cxValue, cxMM1, max_eq_left ha]; ring

/-- For `a ≤ 1/4`, `V(a) = 3/32`. -/
theorem cxValue_of_le {a : ℝ} (ha : a ≤ 1 / 4) : cxValue a = 3 / 32 := by
  simp only [cxValue, cxMM1, max_eq_right ha]; ring

/-- **Exercise 5.5(iii)** (Tirole, p. 221; answer p. 235). Firm 1's equilibrium profit `V(a)`
(`cxValue`) is `3/32` for `a ≤ 1/4` and `(171a² − 96a + 96)/882` for `1/4 ≤ a ≤ 2`. At
`a = 1/4` its left derivative is `0` and its right derivative is `−1/84`, so `V` is not
differentiable there; a small increase of `a` above `1/4` hurts firm 1: `V(a) < V(1/4) = 3/32`
(the profit firm 1 would earn by committing to stay out of market 2) for `1/4 < a < 71/228`.
The envelope theorem: for `1/4 < a < 2`, `V'(a) = x₁ − q₁ ∂q₂/∂a = (8a − 2)/21 − ((2 − a)/7)/21`
with `∂q₂/∂a = 1/21`; at `a = 1/4`, `x₁ = 0` and the right derivative is `−q₁/21 < 0`. -/
theorem exercise_5_5_iii :
    HasDerivWithinAt cxValue (-1 / 84) (Set.Ici (1 / 4)) (1 / 4) ∧
      HasDerivWithinAt cxValue 0 (Set.Iic (1 / 4)) (1 / 4) ∧
      ¬ DifferentiableAt ℝ cxValue (1 / 4) ∧
      (∀ a, 1 / 4 < a → a < 71 / 228 → cxValue a < cxValue (1 / 4)) ∧
      cxValue (1 / 4) = courProfit (fun Q => 1 - Q) (fun z => z ^ 2 / 2) (1 / 4) (1 / 4) ∧
      (∀ a, 1 / 4 < a → a < 2 →
        HasDerivAt cxValue ((8 * a - 2) / 21 - (2 - a) / 7 * (1 / 21)) a ∧
        HasDerivAt (fun b : ℝ => (5 + b) / 21) (1 / 21) a) ∧
      -1 / 84 = (8 * (1 / 4) - 2) / 21 - (2 - 1 / 4) / 7 * (1 / 21) ∧ (-1 / 84 : ℝ) < 0 := by
  have hpoly : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (171 * a ^ 2 - 96 * a + 96) / 882)
      ((342 * a - 96) / 882) a := fun a => by
    have := ((((hasDerivAt_pow 2 a).const_mul 171).sub
      ((hasDerivAt_id a).const_mul 96)).add_const 96).div_const 882
    exact this.congr_deriv (by simp; ring)
  have hR : HasDerivWithinAt cxValue (-1 / 84) (Set.Ici (1 / 4)) (1 / 4) := by
    have := (hpoly (1 / 4)).hasDerivWithinAt (s := Set.Ici (1 / 4))
    refine (this.congr (fun a ha => cxValue_of_ge ha) (cxValue_of_ge le_rfl)).congr_deriv ?_
    norm_num
  have hL : HasDerivWithinAt cxValue 0 (Set.Iic (1 / 4)) (1 / 4) :=
    (hasDerivWithinAt_const (1 / 4 : ℝ) (Set.Iic (1 / 4)) (3 / 32 : ℝ)).congr
      (fun a ha => cxValue_of_le ha) (cxValue_of_le le_rfl)
  refine ⟨hR, hL, fun hd => ?_, fun a ha1 ha2 => ?_, ?_, fun a ha1 _ => ⟨?_, ?_⟩, by norm_num,
    by norm_num⟩
  · have e1 := (uniqueDiffWithinAt_Ici (1 / 4 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hR
    have e2 := (uniqueDiffWithinAt_Iic (1 / 4 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hL
    rw [e1] at e2
    norm_num at e2
  · rw [cxValue_of_ge ha1.le, cxValue_of_ge le_rfl]
    nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 ha2)]
  · rw [cxValue_of_le le_rfl]; simp only [courProfit]; norm_num
  · have hev : cxValue =ᶠ[𝓝 a] fun a : ℝ => (171 * a ^ 2 - 96 * a + 96) / 882 := by
      filter_upwards [Ioi_mem_nhds ha1] with b hb
      exact cxValue_of_ge (le_of_lt hb)
    exact ((hpoly a).congr_of_eventuallyEq hev).congr_deriv (by ring)
  · have := ((hasDerivAt_id a).const_add 5).div_const 21
    exact this.congr_deriv (by norm_num)

end TIO.ShortRunPriceCompetition
