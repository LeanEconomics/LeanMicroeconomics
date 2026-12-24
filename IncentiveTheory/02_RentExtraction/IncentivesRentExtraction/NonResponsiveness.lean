/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OutputChoice
import IncentivesRentExtraction.TwoTypeProgram

/-!
# Common values and non-responsiveness

Laffont and Martimort, Section 2.11.2 (pp. 61-63), (2.51)-(2.55), Figure 2.7, and the remark on
ex ante contracting on p. 65.

The principal's surplus `S(q, θ)` depends on the type, costs are linear, and `S_qθ > 1`, used in
the form `Sq(q, θH) - Sq(q, θL) > θH - θL` (`CommonModel.Steep`; `steep_of_partial` derives it from
the partial derivative).

* `claim_2_firstBest_reversed`: the first-best outputs satisfy `qs < qbs` and are not
  implementable.
* `pooled_pair_max`: if two strictly concave functions `A`, `B` have maximisers `a < b`, then
  `A(x) + B(y)` subject to `y ≤ x` is maximised on the diagonal, at the maximiser of `A + B`.
* `claim_2_nonresponsive_optimal`: complete solution among all incentive feasible menus. With `q2`
  the solution of (2.51): if `qs < q2` the unique optimum is the pooling contract
  `(θH qp, qp)`, where `qp` maximises `ν S(·, θL) + (1 - ν) S(·, θH) - θH q`; if `q2 ≤ qs` it is the
  separating menu.
* `claim_2_small_ν`: the first case occurs iff `ν/(1 - ν) Δθ < Sq(qs, θH) - θH`, in particular for
  all small `ν`. For large `ν` screening is optimal even under non-responsiveness.
* `equation_2_54`, `equation_2_54_lt`, `claim_2_pool_position`: when pooling is optimal,
  `qs < qp < q2` and `qp < qbs`; the point `E` of Figure 2.7 lies to the right of `D`.
* `claim_2_exAnte_nonresponsive`: with ex ante contracting and risk neutrality the first best is
  still not attained.
-/

namespace Incentives.RentExtraction

/-- **Section 2.11.2** (Laffont-Martimort, p. 61). Linear costs and a surplus `S(q, θ)` that depends
on the type, with positive and strictly decreasing marginal value `Sq(·, θ)` for both types. -/
structure CommonModel where
  S : ℝ → ℝ → ℝ
  Sq : ℝ → ℝ → ℝ
  θL : ℝ
  θH : ℝ
  ν : ℝ
  surplusL : SurplusFn (fun q => S q θL) (fun q => Sq q θL)
  surplusH : SurplusFn (fun q => S q θH) (fun q => Sq q θH)
  θ_lt : θL < θH
  ν_pos : 0 < ν
  ν_lt : ν < 1

/-- **Pooling lemma.** Let `A`, `B` have strictly decreasing derivatives and maximisers `a < b` over
`q ≥ 0`. For `0 ≤ y ≤ x` there is a common output `z` with `A(x) + B(y) ≤ A(z) + B(z)`, strictly if
`y < x`. -/
theorem pooled_improve {A A' B B' : ℝ → ℝ} (hA : ConcaveFn A A') (hB : ConcaveFn B B') {a b x y : ℝ}
    (ha : OutputMax A a) (hb : OutputMax B b) (hab : a < b) (hy : 0 ≤ y) (hyx : y ≤ x) :
    ∃ z, 0 ≤ z ∧ A x + B y ≤ A z + B z ∧ (y < x → A x + B y < A z + B z) := by
  rcases hyx.eq_or_lt with rfl | hlt
  · exact ⟨y, hy, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  rcases le_or_gt x a with hxa | hxa
  · have := hB.lt_of_lt_max hb hy hlt (hxa.trans hab.le)
    exact ⟨x, hy.trans hyx, by linarith, fun _ => by linarith⟩
  · rcases le_or_gt a y with hay | hay
    · have := hA.lt_of_max_lt ha hay hlt
      exact ⟨y, hy, by linarith, fun _ => by linarith⟩
    · have h1 := hB.lt_of_lt_max hb hy hay hab.le
      have h2 := ha.2 x (hy.trans hyx)
      exact ⟨a, ha.1, by linarith, fun _ => by linarith⟩

/-- **Pooling lemma.** With maximisers `a < b` of `A` and `B`, the pairs that maximise `A(x) + B(y)`
subject to `0 ≤ y ≤ x` are exactly the diagonal pairs `(p, p)` with `p` the maximiser of
`A + B`. -/
theorem pooled_pair_max {A A' B B' : ℝ → ℝ} (hA : ConcaveFn A A') (hB : ConcaveFn B B')
    {a b p : ℝ} (ha : OutputMax A a) (hb : OutputMax B b) (hab : a < b)
    (hp : OutputMax (fun q => A q + B q) p) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    A x + B y ≤ A p + B p ∧ (A x + B y = A p + B p ↔ x = p ∧ y = p) := by
  obtain ⟨z, hz, hle, hlt⟩ := pooled_improve hA hB ha hb hab hy hyx
  have hzp := hp.2 z hz
  simp only at hzp
  refine ⟨hle.trans hzp, fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hxy : y = x := by
    by_contra hne
    linarith [hlt (lt_of_le_of_ne hyx hne)]
  subst hxy
  have := (hA.add_anti hB.cont hB.deriv hB.anti.antitoneOn).max_unique
    (x := y) (y := p) ⟨hy, fun q hq => (hp.2 q hq).trans h.ge⟩ hp
  exact ⟨this, this⟩

namespace CommonModel

variable (M : CommonModel)

/-- `Δθ = θH - θL`. -/
def Δθ : ℝ := M.θH - M.θL

/-- `S_qθ > 1` in the form used: the marginal value rises by more than the marginal cost. -/
def Steep : Prop := ∀ q, 0 < q → M.θH - M.θL < M.Sq q M.θH - M.Sq q M.θL

/-- The social surplus with the efficient type. -/
def WL (q : ℝ) : ℝ := M.S q M.θL - M.θL * q

/-- The social surplus with the inefficient type. -/
def WH (q : ℝ) : ℝ := M.S q M.θH - M.θH * q

/-- The virtual surplus `S(q, θH) - (θH + ν/(1 - ν) Δθ) q`, whose first-order condition is
(2.51). -/
noncomputable def WV (q : ℝ) : ℝ := M.S q M.θH - (M.θH + M.ν / (1 - M.ν) * M.Δθ) * q

/-- The objective of the best pooling contract, `ν S(q, θL) + (1 - ν) S(q, θH) - θH q`. -/
def WP (q : ℝ) : ℝ := M.ν * M.S q M.θL + (1 - M.ν) * M.S q M.θH - M.θH * q

/-- Incentive feasible menus with outputs `q ≥ 0`. -/
def IncentiveFeasible (m : Menu ℝ) : Prop :=
  m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exPost 0 0)

/-- The principal's expected payoff `ν (S(qe, θL) - te) + (1 - ν)(S(qi, θH) - ti)`. -/
def payoff (m : Menu ℝ) : ℝ := m.payoff (fun q => M.S q M.θL) (fun q => M.S q M.θH) M.ν

/-- Optimality among all incentive feasible menus. -/
def Optimal (m : Menu ℝ) : Prop := IsBest M.IncentiveFeasible M.payoff m

theorem Δθ_pos : 0 < M.Δθ := sub_pos.2 M.θ_lt
theorem one_sub_ν_pos : 0 < 1 - M.ν := sub_pos.2 M.ν_lt

theorem WL_concaveFn : ConcaveFn M.WL (fun q => M.Sq q M.θL - M.θL) := M.surplusL.net _

theorem WH_concaveFn : ConcaveFn M.WH (fun q => M.Sq q M.θH - M.θH) := M.surplusH.net _

theorem WV_concaveFn :
    ConcaveFn M.WV (fun q => M.Sq q M.θH - (M.θH + M.ν / (1 - M.ν) * M.Δθ)) := M.surplusH.net _

/-- The pooling objective is `ν WL + (1 - ν) WV`. -/
theorem WP_eq (q : ℝ) : M.WP q = M.ν * M.WL q + (1 - M.ν) * M.WV q := by
  have := M.one_sub_ν_pos.ne'
  unfold WP WL WV Δθ
  field_simp; ring

theorem WP_concaveFn :
    ConcaveFn M.WP (fun q => M.ν * M.Sq q M.θL + (1 - M.ν) * M.Sq q M.θH - M.θH) := by
  have h := ((M.surplusL.concaveFn.const_mul M.ν_pos).add_anti
    (M.surplusH.concaveFn.const_mul M.one_sub_ν_pos).cont
    (M.surplusH.concaveFn.const_mul M.one_sub_ν_pos).deriv
    (M.surplusH.concaveFn.const_mul M.one_sub_ν_pos).anti.antitoneOn).sub_linear M.θH
  exact h

variable {M}

/-- `S_qθ > 1` implies `Steep`, by the mean value theorem in `θ`. -/
theorem steep_of_partial {Sqθ : ℝ → ℝ → ℝ}
    (hd : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, HasDerivAt (fun t => M.Sq q t) (Sqθ q θ) θ)
    (h1 : ∀ q, 0 < q → ∀ θ ∈ Set.Icc M.θL M.θH, 1 < Sqθ q θ) : M.Steep := by
  intro q hq
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun t => M.Sq q t) (Sqθ q) M.θ_lt
    (fun θ hθ => (hd q hq θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => hd q hq θ ⟨hθ.1.le, hθ.2.le⟩)
  have := h1 q hq c ⟨hc.1.le, hc.2.le⟩
  rw [hce, lt_div_iff₀ (sub_pos.2 M.θ_lt)] at this
  linarith

/-- **p. 61** (Laffont-Martimort). Under `S_qθ > 1` the first-best outputs satisfy `qs < qbs`, so
they violate the monotonicity condition (2.15): no incentive compatible menu has these outputs. -/
theorem claim_2_firstBest_reversed (hs : M.Steep) {qs qbs : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) :
    qs < qbs ∧ ¬ ∃ te ti,
      Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ⟨te, qs, ti, qbs⟩ := by
  have hf := M.WL_concaveFn.foc_of_max h0 h1
  have hlt : qs < qbs := M.WH_concaveFn.lt_max_of_deriv_pos h2 h0 (by linarith [hs qs h0])
  refine ⟨hlt, ?_⟩
  rintro ⟨te, ti, a1, a2⟩
  simp only at a1 a2
  nlinarith [M.θ_lt]

/-- **p. 62** (Laffont-Martimort). The contract `C` with output `qs` that makes the efficient type
indifferent with the inefficient first-best contract `A* = (θH qbs, qbs)` is strictly preferred to
`A*` by the inefficient type, when `qs < qbs`. -/
theorem claim_2_contract_C {qs qbs tC : ℝ} (hlt : qs < qbs)
    (hC : tC - M.θL * qs = M.θH * qbs - M.θL * qbs) :
    M.θH * qbs - M.θH * qbs < tC - M.θH * qs := by nlinarith [M.θ_lt]

/-- **p. 62** (Laffont-Martimort). Distorting the inefficient type's output down to `qs`, the
pooling allocation `D = (θH qs, qs)` is incentive feasible. -/
theorem claim_2_contract_D {qs : ℝ} (hq : 0 ≤ qs) :
    M.IncentiveFeasible ⟨M.θH * qs, qs, M.θH * qs, qs⟩ := by
  have := mul_nonneg M.Δθ_pos.le hq
  refine ⟨⟨hq, hq⟩, ⟨le_rfl, le_rfl⟩, ?_, ?_⟩ <;> simp only [Δθ] at this ⊢ <;> linarith

/-- **(2.52)-(2.55)** (Laffont-Martimort, pp. 62-63). The best pooling contract: among pairs
`(t, q)` with `q ≥ 0` accepted by both types, the payoff `ν S(q, θL) + (1 - ν) S(q, θH) - t` is
maximal exactly at `(θH qp, qp)` with `qp` the maximiser of the pooling objective. -/
theorem equation_2_55 {qp : ℝ} (hp : OutputMax M.WP qp) {t q : ℝ} :
    IsBest (fun c : ℝ × ℝ => 0 ≤ c.2 ∧ 0 ≤ c.1 - M.θL * c.2 ∧ 0 ≤ c.1 - M.θH * c.2)
      (fun c => M.ν * M.S c.2 M.θL + (1 - M.ν) * M.S c.2 M.θH - c.1) (t, q) ↔
        t = M.θH * qp ∧ q = qp := by
  have hfe : ∀ q, 0 ≤ q → 0 ≤ M.θH * q - M.θL * q := fun q hq => by
    have := mul_nonneg M.Δθ_pos.le hq
    unfold Δθ at this; linarith
  have hub : ∀ t q, 0 ≤ q → 0 ≤ t - M.θH * q →
      M.ν * M.S q M.θL + (1 - M.ν) * M.S q M.θH - t ≤ M.WP q := fun t q _ h => by
    unfold WP; linarith
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, hmax⟩
    have h1 := hmax (M.θH * qp, qp) ⟨hp.1, hfe _ hp.1, by simp⟩
    have h2 := hp.2 q a1
    simp only [WP] at a1 a2 a3 h1 h2
    have hq : q = qp := M.WP_concaveFn.max_unique
      ⟨a1, fun x hx => (hp.2 x hx).trans (by simp only [WP]; linarith)⟩ hp
    subst hq
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨hp.1, hfe _ hp.1, by simp⟩, fun c hc => ?_⟩
    have h1 := hub c.1 c.2 hc.1 hc.2.2
    have h2 := hp.2 c.2 hc.1
    simp only [WP] at h1 h2 ⊢
    linarith

/-- **Section 2.11.2** (Laffont-Martimort, pp. 61-63), complete solution. Let `qs` be the efficient
first-best output, `q2` the maximiser of the virtual surplus (the solution of (2.51) when positive),
and `qp` the best pooling output. If `qs < q2`, the unique optimal menu is the pooling contract
`(θH qp, qp)`: the principal makes no use of the agent's information. If `q2 ≤ qs`, the unique
optimal menu is the separating one with outputs `qs`, `q2`. -/
theorem claim_2_nonresponsive_optimal {qs q2 qp : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WV q2) (hp : OutputMax M.WP qp) :
    (qs < q2 → ∀ m, M.Optimal m ↔ m = ⟨M.θH * qp, qp, M.θH * qp, qp⟩) ∧
      (q2 ≤ qs → ∀ m, M.Optimal m ↔ m = ⟨M.θL * qs + M.Δθ * q2, qs, M.θH * q2, q2⟩) := by
  set P := Menu.program (Set.Ici 0) (fun q => M.S q M.θL) (fun q => M.S q M.θH)
    (fun q => M.θL * q) (fun q => M.θH * q) M.ν with hP
  have hΦ : ∀ q, P.Φ q = M.Δθ * q := fun q => by simp only [hP, Menu.program, Δθ]; ring
  have hv : ∀ q, P.virtual q = (1 - M.ν) * M.WV q := fun q => by
    have := M.one_sub_ν_pos.ne'
    simp only [Program.virtual, Program.virtualWith, hP, Menu.program, WV, Δθ]
    field_simp; ring
  have hmono : ∀ x y, M.Δθ * y ≤ M.Δθ * x ↔ y ≤ x := fun _ _ =>
    mul_le_mul_iff_right₀ M.Δθ_pos
  have key : ∀ m, M.Optimal m ↔ (0 ≤ m.qe ∧ 0 ≤ m.qi ∧ m.qi ≤ m.qe ∧
      ∀ x y, 0 ≤ x → 0 ≤ y → y ≤ x → M.ν * M.WL x + (1 - M.ν) * M.WV y ≤
        M.ν * M.WL m.qe + (1 - M.ν) * M.WV m.qi) ∧
      m.te = M.θL * m.qe + M.Δθ * m.qi ∧ m.ti = M.θH * m.qi := by
    intro m
    have h := Program.optimal_common_iff (P := P) (ue := 0) (ui := 0) M.ν_pos M.ν_lt
      (fun q hq => by rw [hΦ, zero_add]; exact mul_nonneg M.Δθ_pos.le hq)
      (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q))
    have h' : M.Optimal m ↔ _ := Menu.isOptimal_iff (Set.Ici 0) (fun q => M.S q M.θL)
      (fun q => M.S q M.θH) (fun q => M.θL * q) (fun q => M.θH * q) M.ν (exPost 0 0) m
    rw [h', h]
    simp only [Program.PairMax, hv, hΦ, hmono, Menu.toRent]
    constructor
    · rintro ⟨⟨⟨a1, a2, a3⟩, a4⟩, a5, a6⟩
      exact ⟨⟨a1, a2, a3, fun x y hx hy hxy => a4 x hx y hy hxy⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
      exact ⟨⟨⟨a1, a2, a3⟩, fun x hx y hy hxy => a4 x y hx hy hxy⟩, by linarith, by linarith⟩
  have hA := M.WL_concaveFn.const_mul M.ν_pos
  have hB := M.WV_concaveFn.const_mul M.one_sub_ν_pos
  have ha := (outputMax_const_mul_iff M.ν_pos).2 h1
  have hb := (outputMax_const_mul_iff M.one_sub_ν_pos).2 h2
  constructor
  · intro hlt m
    have hp' : OutputMax (fun q => M.ν * M.WL q + (1 - M.ν) * M.WV q) qp := by
      rwa [← funext M.WP_eq]
    rw [key]
    constructor
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩
      obtain ⟨b1, b2⟩ := pooled_pair_max hA hB ha hb hlt hp' a2 a3
      obtain ⟨e1, e2⟩ := b2.1 (le_antisymm b1 (a4 qp qp hp.1 hp.1 le_rfl))
      obtain ⟨te, qe, ti, qi⟩ := m
      simp only at e1 e2 a5 a6
      subst e1; subst e2
      rw [a5, a6]; unfold Δθ
      congr 1; ring
    · rintro rfl
      refine ⟨⟨hp.1, hp.1, le_rfl, fun x y _ hy hxy =>
        (pooled_pair_max hA hB ha hb hlt hp' hy hxy).1⟩, ?_, rfl⟩
      simp only [Δθ]; ring
  · intro hle m
    rw [key]
    constructor
    · rintro ⟨⟨a1, a2, -, a4⟩, a5, a6⟩
      have b := a4 qs q2 h1.1 h2.1 hle
      have b1 := ha.2 m.qe a1
      have b2 := hb.2 m.qi a2
      have e1 := hA.max_unique ⟨a1, fun x hx => (ha.2 x hx).trans (by linarith)⟩ ha
      have e2 := hB.max_unique ⟨a2, fun x hx => (hb.2 x hx).trans (by linarith)⟩ hb
      obtain ⟨te, qe, ti, qi⟩ := m
      simp only at e1 e2 a5 a6
      subst e1; subst e2; rw [a5, a6]
    · rintro rfl
      exact ⟨⟨h1.1, h2.1, hle, fun x y hx hy _ => add_le_add (ha.2 x hx) (hb.2 y hy)⟩, rfl, rfl⟩

/-- **(2.51)** (Laffont-Martimort, p. 61): the first-order condition for `q2`. -/
theorem equation_2_51 {q2 : ℝ} (h2 : OutputMax M.WV q2) (h0 : 0 < q2) :
    M.Sq q2 M.θH = M.θH + M.ν / (1 - M.ν) * M.Δθ :=
  sub_eq_zero.1 (M.WV_concaveFn.foc_of_max h0 h2)

/-- **p. 61** (Laffont-Martimort): when pooling is forced. `qs < q2`, so that screening is not
optimal, iff `ν/(1 - ν) Δθ < Sq(qs, θH) - θH`. The right-hand side is positive under
`S_qθ > 1`, so this holds for all small `ν`; it fails for `ν` close to one. -/
theorem claim_2_small_ν (hs : M.Steep) {qs q2 : ℝ} (h1 : OutputMax M.WL qs) (h0 : 0 < qs)
    (h2 : OutputMax M.WV q2) :
    (qs < q2 ↔ M.ν / (1 - M.ν) * M.Δθ < M.Sq qs M.θH - M.θH) ∧ 0 < M.Sq qs M.θH - M.θH ∧
      ∃ ν0, 0 < ν0 ∧ ν0 < 1 ∧
        ∀ ν, 0 < ν → (ν < ν0 ↔ ν < 1 ∧ ν / (1 - ν) * M.Δθ < M.Sq qs M.θH - M.θH) := by
  have hf := M.WL_concaveFn.foc_of_max h0 h1
  have hr : 0 < M.Sq qs M.θH - M.θH := by linarith [hs qs h0]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hr, ?_⟩
  · have := M.WV_concaveFn.deriv_pos_of_lt h2 h0 h
    linarith
  · exact M.WV_concaveFn.lt_max_of_deriv_pos h2 h0 (by linarith)
  · set r := M.Sq qs M.θH - M.θH
    have hD := M.Δθ_pos
    refine ⟨r / (M.Δθ + r), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      fun ν hν => ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    constructor
    · intro h
      have h1' : ν < 1 := by
        by_contra hc
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) hr.le, mul_pos hν hD]
      refine ⟨h1', ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 h1')]
      nlinarith
    · rintro ⟨h1', h⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 h1')] at h
      nlinarith

/-- **(2.54)** (Laffont-Martimort, p. 63). At a positive best pooling output the average marginal
value equals the inefficient type's marginal cost. -/
theorem equation_2_54 {qp : ℝ} (hp : OutputMax M.WP qp) (h0 : 0 < qp) :
    M.ν * M.Sq qp M.θL + (1 - M.ν) * M.Sq qp M.θH = M.θH :=
  sub_eq_zero.1 (M.WP_concaveFn.foc_of_max h0 hp)

/-- **p. 63** (Laffont-Martimort). `qp < qbs`; it is enough that the marginal value increases with
the type (`S_qθ > 0`). -/
theorem equation_2_54_lt (hs : ∀ q, 0 < q → M.Sq q M.θL < M.Sq q M.θH) {qp qbs : ℝ}
    (hp : OutputMax M.WP qp) (h2 : OutputMax M.WH qbs) (h0 : 0 < qbs) : qp < qbs := by
  have hf := M.WH_concaveFn.foc_of_max h0 h2
  refine M.WP_concaveFn.max_lt_of_deriv_neg hp h0 ?_
  have := mul_lt_mul_of_pos_left (hs qbs h0) M.ν_pos
  nlinarith

/-- **p. 63, Figure 2.7** (Laffont-Martimort): position of the pooling point `E` (output `qp`)
relative to `D` (output `qs`). When pooling is optimal (`qs < q2`), `E` lies strictly to the right
of `D`, and `qs < qp < q2`. `E` lies to the left of `D` only when `q2 < qs`, that is, when the
separating menu is optimal. -/
theorem claim_2_pool_position {qs q2 qp : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WV q2) (hp : OutputMax M.WP qp) (h0 : 0 < qs) :
    (qs < q2 → qs < qp ∧ qp < q2) ∧ (0 < q2 → q2 < qs → q2 < qp ∧ qp < qs) := by
  have hd : ∀ q, M.ν * M.Sq q M.θL + (1 - M.ν) * M.Sq q M.θH - M.θH =
      M.ν * (M.Sq q M.θL - M.θL) +
        (1 - M.ν) * (M.Sq q M.θH - (M.θH + M.ν / (1 - M.ν) * M.Δθ)) := fun q => by
    have := M.one_sub_ν_pos.ne'
    unfold Δθ; field_simp; ring
  have f1 := M.WL_concaveFn.foc_of_max h0 h1
  constructor
  · intro h
    have h20 := h0.trans h
    have f2 := M.WV_concaveFn.foc_of_max h20 h2
    constructor
    · refine M.WP_concaveFn.lt_max_of_deriv_pos hp h0 ?_
      rw [hd, f1, mul_zero, zero_add]
      exact mul_pos M.one_sub_ν_pos (M.WV_concaveFn.deriv_pos_of_lt h2 h0 h)
    · refine M.WP_concaveFn.max_lt_of_deriv_neg hp h20 ?_
      rw [hd, f2, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg M.ν_pos (M.WL_concaveFn.deriv_neg_of_gt h1 h)
  · intro h20 h
    have f2 := M.WV_concaveFn.foc_of_max h20 h2
    constructor
    · refine M.WP_concaveFn.lt_max_of_deriv_pos hp h20 ?_
      rw [hd, f2, mul_zero, add_zero]
      exact mul_pos M.ν_pos (M.WL_concaveFn.deriv_pos_of_lt h1 h20 h)
    · refine M.WP_concaveFn.max_lt_of_deriv_neg hp h0 ?_
      rw [hd, f1, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg M.one_sub_ν_pos (M.WV_concaveFn.deriv_neg_of_gt h2 h)

/-- **p. 65 and footnote 18** (Laffont-Martimort). Non-responsiveness creates an inefficiency even
with ex ante contracting and a risk-neutral agent: every incentive compatible contract that
satisfies the ex ante participation constraint (2.60) gives the principal strictly less than the
first-best expected surplus. -/
theorem claim_2_exAnte_nonresponsive (hs : M.Steep) {qs qbs : ℝ} (h1 : OutputMax M.WL qs)
    (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) {m : Menu ℝ}
    (hm : m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) (exAnte M.ν 0)) :
    M.payoff m < M.ν * M.WL qs + (1 - M.ν) * M.WH qbs := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hm
  have hlt := (claim_2_firstBest_reversed hs h1 h2 h0).1
  have hmon : m.qi ≤ m.qe := by
    simp only at a3 a4
    by_contra hc
    nlinarith [M.θ_lt, not_le.1 hc]
  have hle : M.payoff m ≤ M.ν * M.WL m.qe + (1 - M.ν) * M.WH m.qi := by
    simp only [exAnte] at a5
    simp only [payoff, Menu.payoff, WL, WH]
    linarith
  have b1 := mul_le_mul_of_nonneg_left (h1.2 _ a1) M.ν_pos.le
  have b2 := mul_le_mul_of_nonneg_left (h2.2 _ a2) M.one_sub_ν_pos.le
  rcases eq_or_ne m.qe qs with he | he
  · have hne : m.qi ≠ qbs := by rw [← he] at hlt; exact (hmon.trans_lt hlt).ne
    have := mul_lt_mul_of_pos_left (M.WH_concaveFn.max_strict h2 a2 hne) M.one_sub_ν_pos
    linarith
  · have := mul_lt_mul_of_pos_left (M.WL_concaveFn.max_strict h1 a1 he) M.ν_pos
    linarith

end CommonModel

/-- Instance: `S(q, θ) = 2√q + (2θ - 7/2) q` with costs 2 and 3, so `S_qθ = 2 > 1`. -/
noncomputable def commonExample (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) : CommonModel := by
  have hS : ∀ k : ℝ, 0 ≤ k → SurplusFn (fun q => 2 * √q + k * q) (fun q => 1 / √q + k) := by
    intro k hk
    have hb := sqrtSurplus.1.concaveFn.add_anti (V := fun q => k * q) (V' := fun _ => k)
      (by fun_prop) (fun q _ => by simpa using (hasDerivAt_id q).const_mul k)
      (fun _ _ _ _ _ => le_rfl)
    exact ⟨by simp, hb.cont, hb.deriv,
      fun q hq => add_pos_of_pos_of_nonneg (sqrtSurplus.1.pos q hq) hk, hb.anti⟩
  exact ⟨fun q θ => 2 * √q + (2 * θ - 7 / 2) * q, fun q θ => 1 / √q + (2 * θ - 7 / 2), 2, 3, ν,
    hS _ (by norm_num), hS _ (by norm_num), by norm_num, h0, h1⟩

/-- The instance satisfies `S_qθ > 1`; its first-best outputs are `4/9 < 4`; so the hypotheses of
this module are met. For `ν < 1/2` pooling is optimal. -/
theorem commonExample_spec {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    (commonExample ν h0 h1).Steep ∧ OutputMax (commonExample ν h0 h1).WL (4 / 9) ∧
      OutputMax (commonExample ν h0 h1).WH 4 ∧
      (∃ q2, OutputMax (commonExample ν h0 h1).WV q2) ∧
      ∃ qp, OutputMax (commonExample ν h0 h1).WP qp := by
  have s1 : √(4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s3 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun q _ => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [commonExample]; norm_num
  · refine (CommonModel.WL_concaveFn _).max_of_foc (by norm_num) ?_
    simp only [commonExample]; rw [s1]; norm_num
  · refine (CommonModel.WH_concaveFn _).max_of_foc (by norm_num) ?_
    simp only [commonExample]; rw [s2]; norm_num
  · refine (CommonModel.WV_concaveFn _).exists_max ⟨16, by norm_num, ?_⟩
    have := div_pos h0 (sub_pos.2 h1)
    simp only [commonExample, CommonModel.Δθ]; rw [s3]; norm_num; linarith
  · refine (CommonModel.WP_concaveFn _).exists_max ⟨16, by norm_num, ?_⟩
    simp only [commonExample]; rw [s3]; nlinarith

end Incentives.RentExtraction
