/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesRentExtraction.OptimalContract
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Ex ante contracting: risk neutrality, and a risk-averse principal

Laffont and Martimort, Section 2.12.1 (pp. 64-66) and the ex ante part of "A Risk Averse
Principal" (pp. 68-69): (2.60)-(2.63), (2.69)-(2.74), Proposition 2.5.

* `UtilityFn v v'`: `v` differentiable with `v' > 0`, `v'` strictly decreasing, `v(0) = 0`; it is
  strictly increasing and strictly concave, and lies below its tangents. Instance: `caraUtility`.
* `claim_2_exAnte_optimal_iff`: with a risk-neutral agent the optimal menus are exactly the
  incentive compatible ones with first-best outputs and zero expected rent; `equation_2_61`,
  `equation_2_62_63` give two of them.
* `Program.optimal_riskAverse_iff`, `proposition_2_5`: with a risk-averse principal the first best
  is still attained, and the rents (2.71), (2.72) are then the only optimal ones.
-/

namespace Incentives.RentExtraction

/-- A von Neumann-Morgenstern utility function of the book: `v(0) = 0`, `v' > 0`, and `v'` strictly
decreasing (implied by `v'' < 0`). -/
structure UtilityFn (v v' : ℝ → ℝ) : Prop where
  zero : v 0 = 0
  deriv : ∀ x, HasDerivAt v (v' x) x
  pos : ∀ x, 0 < v' x
  anti : StrictAnti v'

namespace UtilityFn

variable {v v' : ℝ → ℝ}

theorem strictMono (h : UtilityFn v v') : StrictMono v := strictMono_of_hasDerivAt_pos h.deriv h.pos

theorem continuous (h : UtilityFn v v') : Continuous v :=
  continuous_iff_continuousAt.2 fun x => (h.deriv x).continuousAt

theorem strictConcaveOn (h : UtilityFn v v') : StrictConcaveOn ℝ Set.univ v := by
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ h.continuous.continuousOn ?_
  intro x _ y _ hxy
  rw [(h.deriv x).deriv, (h.deriv y).deriv]
  exact h.anti hxy

/-- `v` lies strictly below its tangents. -/
theorem lt_tangent (h : UtilityFn v v') {q x : ℝ} (hne : x ≠ q) : v x < v q + v' q * (x - q) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope v v' hlt h.continuous.continuousOn
      fun y _ => h.deriv y
    have := h.anti hc.2
    rw [hce, lt_div_iff₀ (by linarith)] at this
    linarith
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope v v' hgt h.continuous.continuousOn
      fun y _ => h.deriv y
    have := h.anti hc.1
    rw [hce, div_lt_iff₀ (by linarith)] at this
    linarith

theorem le_tangent (h : UtilityFn v v') (q x : ℝ) : v x ≤ v q + v' q * (x - q) := by
  rcases eq_or_ne x q with rfl | hne
  · simp
  · exact (h.lt_tangent hne).le

/-- Jensen's inequality for two outcomes. -/
theorem jensen (h : UtilityFn v v') {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) (x y : ℝ) :
    ν * v x + (1 - ν) * v y ≤ v (ν * x + (1 - ν) * y) ∧
      (x ≠ y → ν * v x + (1 - ν) * v y < v (ν * x + (1 - ν) * y)) := by
  have hs : x ≠ y → ν * v x + (1 - ν) * v y < v (ν * x + (1 - ν) * y) := fun hne => by
    have := h.strictConcaveOn.2 (Set.mem_univ x) (Set.mem_univ y) hne h0 (sub_pos.2 h1)
      (by ring)
    simpa only [smul_eq_mul] using this
  refine ⟨?_, hs⟩
  rcases eq_or_ne x y with rfl | hne
  · exact le_of_eq (by rw [show ν * x + (1 - ν) * x = x by ring]; ring)
  · exact (hs hne).le

end UtilityFn

/-- The constant absolute risk aversion utility `u(x) = (1 - exp(-r x))/r`, `r > 0` (p. 67). -/
theorem caraUtility {r : ℝ} (hr : 0 < r) :
    UtilityFn (fun x => (1 - Real.exp (-r * x)) / r) (fun x => Real.exp (-r * x)) := by
  refine ⟨by simp, fun x => ?_, fun x => Real.exp_pos _, fun x y hxy => ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => -r * x) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    convert (h1.exp.const_sub 1).div_const r using 1
    field_simp
  · exact Real.exp_lt_exp.2 (by nlinarith)

namespace Program

variable {Q : Type*} {P : Program Q}

/-- The expected utility of a principal with utility function `v` over the gains `S(q) - t`. -/
def payoffV (P : Program Q) (v : ℝ → ℝ) (K : RentContract Q) : ℝ :=
  P.ν * v (P.We K.qe - K.Ue) + (1 - P.ν) * v (P.Wi K.qi - K.Ui)

/-- **Risk-averse principal, ex ante contracting**, general form of Proposition 2.5. Let `Φ` be the
surplus difference between the types (private values, `k = 1`) and let `a`, `b` be first-best
outputs. Then a contract maximises the principal's expected utility among all incentive feasible
contracts satisfying (2.60) iff both outputs are first-best and the rents are
`Ue = (1 - ν)(We(a) - Wi(b))`, `Ui = -ν (We(a) - Wi(b))`. -/
theorem optimal_riskAverse_iff (h0 : 0 < P.ν) (h1 : P.ν < 1) (hpv : P.PrivateValues 1)
    {v v' : ℝ → ℝ} (hv : UtilityFn v v') {a b : Q} (ha : P.ArgMax P.We a) (hb : P.ArgMax P.Wi b)
    {K : RentContract Q} :
    IsBest (P.Feasible (exAnte P.ν 0)) (P.payoffV v) K ↔
      P.ArgMax P.We K.qe ∧ P.ArgMax P.Wi K.qi ∧ K.Ue = (1 - P.ν) * (P.We a - P.Wi b) ∧
        K.Ui = -P.ν * (P.We a - P.Wi b) := by
  have hν := sub_pos.2 h1
  set FB := P.ν * P.We a + (1 - P.ν) * P.Wi b with hFB
  have hfeas : ∀ x y, P.ArgMax P.We x → P.ArgMax P.Wi y → P.Feasible (exAnte P.ν 0)
      ⟨(1 - P.ν) * (P.We a - P.Wi b), x, -P.ν * (P.We a - P.Wi b), y⟩ := by
    intro x y hx hy
    have e1 : P.We x = P.We a := le_antisymm (ha.2 x hx.1) (hx.2 a ha.1)
    have e2 : P.Wi y = P.Wi b := le_antisymm (hb.2 y hy.1) (hy.2 b hb.1)
    have a1 := hx.2 y hy.1
    have a2 := hy.2 x hx.1
    rw [hpv.2 y hy.1, one_mul] at a1
    have a3 := hpv.2 x hx.1
    refine ⟨⟨hx.1, hy.1⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only; linarith
    · simp only; linarith
    · simp only [exAnte]; linarith
  have hval : ∀ x y, P.ArgMax P.We x → P.ArgMax P.Wi y →
      P.payoffV v ⟨(1 - P.ν) * (P.We a - P.Wi b), x, -P.ν * (P.We a - P.Wi b), y⟩ = v FB := by
    intro x y hx hy
    have e1 : P.We x = P.We a := le_antisymm (ha.2 x hx.1) (hx.2 a ha.1)
    have e2 : P.Wi y = P.Wi b := le_antisymm (hb.2 y hy.1) (hy.2 b hb.1)
    simp only [payoffV]
    rw [e1, e2, show P.We a - (1 - P.ν) * (P.We a - P.Wi b) = FB by rw [hFB]; ring,
      show P.Wi b - -P.ν * (P.We a - P.Wi b) = FB by rw [hFB]; ring]
    ring
  have hmean : ∀ K', P.Feasible (exAnte P.ν 0) K' →
      P.ν * (P.We K'.qe - K'.Ue) + (1 - P.ν) * (P.Wi K'.qi - K'.Ui) ≤ FB := by
    intro K' hK'
    have b1 := mul_le_mul_of_nonneg_left (ha.2 _ hK'.1.1) h0.le
    have b2 := mul_le_mul_of_nonneg_left (hb.2 _ hK'.1.2) hν.le
    have b3 := hK'.2.2
    simp only [exAnte] at b3
    rw [hFB]; linarith
  constructor
  · rintro ⟨hf, hmax⟩
    have h2 := hmax _ (hfeas a b ha hb)
    rw [hval a b ha hb] at h2
    obtain ⟨j1, j2⟩ := hv.jensen h0 h1 (P.We K.qe - K.Ue) (P.Wi K.qi - K.Ui)
    have h3 := hmean K hf
    have h4 := hv.strictMono.monotone h3
    have heq : P.We K.qe - K.Ue = P.Wi K.qi - K.Ui := by
      by_contra hne
      have := j2 hne
      unfold payoffV at h2; linarith
    have hFB' : P.ν * (P.We K.qe - K.Ue) + (1 - P.ν) * (P.Wi K.qi - K.Ui) = FB := by
      refine le_antisymm h3 ?_
      by_contra hc
      have := hv.strictMono (not_le.1 hc)
      unfold payoffV at h2; linarith
    have b1 := mul_nonneg h0.le (sub_nonneg.2 (ha.2 _ hf.1.1))
    have b2 := mul_nonneg hν.le (sub_nonneg.2 (hb.2 _ hf.1.2))
    have b3 := hf.2.2
    simp only [exAnte] at b3
    have c1 : P.ν * (P.We a - P.We K.qe) = 0 := by linarith
    have c2 : (1 - P.ν) * (P.Wi b - P.Wi K.qi) = 0 := by linarith
    have d1 := (mul_eq_zero.1 c1).resolve_left h0.ne'
    have d2 := (mul_eq_zero.1 c2).resolve_left hν.ne'
    have d3 : P.ν * K.Ue + (1 - P.ν) * K.Ui = 0 := by linarith
    refine ⟨⟨hf.1.1, fun x hx => (ha.2 x hx).trans (by linarith)⟩,
      ⟨hf.1.2, fun x hx => (hb.2 x hx).trans (by linarith)⟩, ?_, ?_⟩
    · have d4 : K.Ue - K.Ui = P.We a - P.Wi b := by linarith
      rw [← d4]; linear_combination d3
    · have d4 : K.Ue - K.Ui = P.We a - P.Wi b := by linarith
      rw [← d4]; linear_combination d3
  · rintro ⟨h2, h3, h4, h5⟩
    obtain ⟨Ue, x, Ui, y⟩ := K
    simp only at h2 h3 h4 h5
    subst h4; subst h5
    refine ⟨hfeas x y h2 h3, fun K' hK' => ?_⟩
    rw [hval x y h2 h3]
    exact ((hv.jensen h0 h1 _ _).1).trans (hv.strictMono.monotone (hmean K' hK'))

end Program

namespace BasicModel

variable (M : BasicModel)

/-- Menus that are incentive compatible and satisfy an ex ante participation condition `A` on the
two rents. -/
def ExAnteFeasible (A : ℝ → ℝ → Prop) (m : Menu ℝ) : Prop :=
  m.Feasible (Set.Ici 0) (fun q => M.θL * q) (fun q => M.θH * q) A

/-- The first-best expected surplus. -/
noncomputable def firstBestValue : ℝ :=
  M.ν * (M.S M.qL - M.θL * M.qL) + (1 - M.ν) * (M.S M.qH - M.θH * M.qH)

variable {M}

/-- **Section 2.12.1** (Laffont-Martimort, pp. 64-65), complete form. If the contract is signed ex
ante and the agent is risk neutral, the optimal menus are exactly the incentive compatible menus
with the first-best outputs `(qL, qH)` and zero expected rent; they give the principal the
first-best expected surplus. -/
theorem claim_2_exAnte_optimal_iff {m : Menu ℝ} :
    (IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ↔ m.qe = M.qL ∧ m.qi = M.qH ∧
      m.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ∧
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) = 0) ∧
      (IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m → M.payoff m = M.firstBestValue) := by
  have h := Program.optimal_exAnte_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues one_pos
    (u0 := 0) (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q))
  have h' : IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ↔ _ :=
    Menu.isOptimal_iff (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν
      (exAnte M.ν 0) m
  have key : IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff m ↔ m.qe = M.qL ∧ m.qi = M.qH ∧
      m.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q) ∧
        M.ν * (m.te - M.θL * m.qe) + (1 - M.ν) * (m.ti - M.θH * m.qi) = 0 := by
    rw [h']
    refine h.trans ?_
    rw [prog_We_max_iff, prog_Wi_max_iff,
      Menu.incentiveCompatible_iff (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν]
    rfl
  refine ⟨key, fun hm => ?_⟩
  obtain ⟨e1, e2, -, e3⟩ := key.1 hm
  rw [equation_2_19, e3, e1, e2, sub_zero]; rfl

/-- **(2.61)** (Laffont-Martimort, p. 65). The rents `(1 - ν) Δθ qH` and `-ν Δθ qH` with the
first-best outputs form an optimal ex ante contract; when `qH > 0` the agent gains if efficient
and loses if inefficient. -/
theorem equation_2_61 :
    IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff
      ⟨(1 - M.ν) * (M.Δθ * M.qH) + M.θL * M.qL, M.qL,
        -(M.ν * (M.Δθ * M.qH)) + M.θH * M.qH, M.qH⟩ ∧
      (0 < M.qH → 0 < (1 - M.ν) * (M.Δθ * M.qH) ∧ -(M.ν * (M.Δθ * M.qH)) < 0) := by
  have hmul := mul_le_mul_of_nonneg_left (claim_2_firstBest_order (M := M)).1 M.Δθ_pos.le
  refine ⟨claim_2_exAnte_optimal_iff.1.2 ⟨rfl, rfl, ⟨?_, ?_⟩, by ring⟩, fun h => ?_⟩
  · simp only [Δθ]; linarith
  · simp only [Δθ] at hmul ⊢; linarith
  · have := mul_pos M.Δθ_pos h
    exact ⟨mul_pos M.one_sub_ν_pos this, neg_neg_of_pos (mul_pos M.ν_pos this)⟩

/-- **(2.62), (2.63) and p. 65** (Laffont-Martimort). Selling the firm: with transfers
`te = S(qL) - T`, `ti = S(qH) - T` both incentive constraints are strict (when `qH > 0`), and with
`T` equal to the first-best expected surplus the ex ante participation constraint binds and the menu
is optimal. -/
theorem equation_2_62_63 (h : 0 < M.qH) (T : ℝ) :
    ((M.S M.qL - T) - M.θL * M.qL > (M.S M.qH - T) - M.θL * M.qH ∧
      (M.S M.qH - T) - M.θH * M.qH > (M.S M.qL - T) - M.θH * M.qL) ∧
      (T = M.firstBestValue → IsBest (M.ExAnteFeasible (exAnte M.ν 0)) M.payoff
        ⟨M.S M.qL - T, M.qL, M.S M.qH - T, M.qH⟩) := by
  have hne := qH_lt_qL h
  have h1 := (M.surplus.net M.θL).max_strict M.qL_spec M.qH_nonneg hne.ne
  have h2 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hne.ne'
  refine ⟨⟨by linarith, by linarith⟩, fun hT => ?_⟩
  refine claim_2_exAnte_optimal_iff.1.2 ⟨rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · simp only; linarith
  · simp only; linarith
  · simp only; rw [hT, firstBestValue]; ring

/-- **(2.69)-(2.72)** (Laffont-Martimort, p. 68). The system "the principal is fully insured and the
expected rent is zero" has exactly one solution in the rents. -/
theorem equation_2_71_72 {Ue Ui : ℝ} :
    (M.S M.qL - M.θL * M.qL - Ue = M.S M.qH - M.θH * M.qH - Ui ∧
      M.ν * Ue + (1 - M.ν) * Ui = 0) ↔
    Ue = (1 - M.ν) * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)) ∧
      Ui = -M.ν * (M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination h2 - (1 - M.ν) * h1
    · linear_combination h2 + M.ν * h1
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- **(2.73), (2.74)** (Laffont-Martimort, p. 68). The first-best rents satisfy both incentive
constraints, strictly when `qH > 0`: `Δθ qH < Ue - Ui < Δθ qL`. -/
theorem equation_2_73_74 (h : 0 < M.qH) :
    let D := M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)
    (1 - M.ν) * D - -M.ν * D = D ∧ D > M.Δθ * M.qH ∧ -M.ν * D - (1 - M.ν) * D > -(M.Δθ * M.qL) := by
  intro D
  have hne := qH_lt_qL h
  have h1 := (M.surplus.net M.θL).max_strict M.qL_spec M.qH_nonneg hne.ne
  have h2 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hne.ne'
  refine ⟨by ring, ?_, ?_⟩
  · simp only [D, Δθ]; linarith
  · rw [show -M.ν * D - (1 - M.ν) * D = -D by ring]
    simp only [D, Δθ]; linarith

/-- **Proposition 2.5** (Laffont-Martimort, p. 69). If the principal is risk averse, with utility
`v(S(q) - t)`, and contracts ex ante with a risk-neutral agent, then there is exactly one optimal
incentive feasible menu. It has the first-best outputs, the rents (2.71), (2.72), and gives the
principal the sure payoff equal to the first-best expected surplus; its transfers are those of the
sale of the firm, `te = S(qL) - T`, `ti = S(qH) - T`, `T = firstBestValue`. -/
theorem proposition_2_5 {v v' : ℝ → ℝ} (hv : UtilityFn v v') {m : Menu ℝ} :
    IsBest (M.ExAnteFeasible (exAnte M.ν 0))
      (fun m => M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti)) m ↔
      m = ⟨M.S M.qL - M.firstBestValue, M.qL, M.S M.qH - M.firstBestValue, M.qH⟩ := by
  have h := Program.optimal_riskAverse_iff (P := M.prog) M.ν_pos M.ν_lt M.prog_privateValues hv
    (M.prog_We_max_iff.2 rfl) (M.prog_Wi_max_iff.2 rfl)
    (K := m.toRent (fun q => M.θL * q) (fun q => M.θH * q))
  have hpay : ∀ m : Menu ℝ, M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti) =
      M.prog.payoffV v (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) := fun m => by
    simp only [Program.payoffV, prog, Menu.program, Menu.toRent]
    congr 3 <;> ring
  have hiff : IsBest (M.ExAnteFeasible (exAnte M.ν 0))
      (fun m => M.ν * v (M.S m.qe - m.te) + (1 - M.ν) * v (M.S m.qi - m.ti)) m ↔
      IsBest (M.prog.Feasible (exAnte M.ν 0)) (M.prog.payoffV v)
        (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) := by
    have hfe : ∀ m, M.ExAnteFeasible (exAnte M.ν 0) m ↔ M.prog.Feasible (exAnte M.ν 0)
        (m.toRent (fun q => M.θL * q) (fun q => M.θH * q)) := fun m =>
      Menu.feasible_iff (Set.Ici 0) M.S M.S (fun q => M.θL * q) (fun q => M.θH * q) M.ν _ m
    refine and_congr (hfe m) ⟨fun h K hK => ?_, fun h m' hm' => ?_⟩
    · have := h (Menu.ofRent (fun q => M.θL * q) (fun q => M.θH * q) K)
        ((hfe _).2 (by rw [Menu.toRent_ofRent]; exact hK))
      simp only [hpay, Menu.toRent_ofRent] at this
      exact this
    · simp only [hpay]
      exact h _ ((hfe m').1 hm')
  refine hiff.trans (h.trans ?_)
  rw [prog_We_max_iff, prog_Wi_max_iff]
  obtain ⟨te, qe, ti, qi⟩ := m
  simp only [Menu.toRent, prog, Menu.program, Menu.mk.injEq, firstBestValue]
  constructor
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨by linear_combination h1, rfl, by linear_combination h2, rfl⟩
  · rintro ⟨h1, rfl, h2, rfl⟩
    exact ⟨rfl, rfl, by linear_combination h1, by linear_combination h2⟩

/-- **p. 69** (Laffont-Martimort). The rents (2.71), (2.72) are those obtained by selling the firm
at the price `T` equal to the first-best expected surplus, and the principal is then fully insured.
-/
theorem claim_2_residual_claimant_rents :
    let D := M.S M.qL - M.θL * M.qL - (M.S M.qH - M.θH * M.qH)
    (M.S M.qL - M.firstBestValue) - M.θL * M.qL = (1 - M.ν) * D ∧
      (M.S M.qH - M.firstBestValue) - M.θH * M.qH = -M.ν * D ∧
      M.S M.qL - (M.S M.qL - M.firstBestValue) = M.S M.qH - (M.S M.qH - M.firstBestValue) := by
  intro D
  simp only [D, firstBestValue]
  exact ⟨by ring, by ring, by ring⟩

end BasicModel

end Incentives.RentExtraction
