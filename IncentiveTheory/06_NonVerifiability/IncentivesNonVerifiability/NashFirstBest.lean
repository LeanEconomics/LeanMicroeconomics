/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.Mechanisms
import IncentivesNonVerifiability.ExPostBargaining
import IncentivesRentExtraction.NonResponsiveness

/-!
# Nash implementation of the first best

Laffont and Martimort, Section 6.4 (pp. 239-244): Figure 6.4, (6.11)-(6.16), Proposition 6.2 and
Figure 6.6.

There are two states, indexed by `Bool`: `true` is `θL` and `false` is `θH`, as in Chapter 2.
Allocations are pairs `(q, t)`. A direct mechanism is a box with four cells (Figure 6.5): `aL`, `aH`
on the diagonal, `h1` if the agent reports `θH` and the principal `θL`, and `h2` if the agent
reports `θL` and the principal `θH`.

* `BoxConditions` is the list (6.11)-(6.16) for arbitrary utilities. It makes the truth a strictly
  dominant strategy for the agent in both states, so the truthful equilibrium is unique
  (`BoxConditions.unique`), also in mixed strategies (`BoxConditions.unique_mixed`), and remains so
  if the utilities are transformed by increasing functions (`BoxConditions.transform`), that is, for
  risk-averse parties.
* `box_exists_iff`: for quasi-linear utilities, exactly when punishments `h1`, `h2` with
  (6.11)-(6.16) exist.
* `claim_6_figure_6_4`: all equilibria of the mechanism with no trade off the diagonal.
* `proposition_6_2`: the analytic proof that replaces Figure 6.6. The punishments have positive
  outputs and nonnegative transfers. `claim_6_E_nonempty_iff`, `claim_6_D_subset`,
  `claim_6_D_above`: the claims read off the figure.
* `proposition_6_2_general`, `proposition_6_2_reverse`: the same for `S(q, θ)`, `C(q, θ)` under the
  Spence-Mirrlees condition or its reverse, in particular under non-responsiveness
  (`proposition_6_2_nonresponsive`).
-/

namespace Incentives.NonVerifiability

open Incentives.RentExtraction

variable {A : Type*}

/-- The allocation rule with value `aL` in state `θL` and `aH` in state `θH`. -/
def twoStateRule (aL aH : A) : Bool → A
  | true => aL
  | false => aH

/-- The mechanism of Figure 6.5 (Laffont-Martimort, p. 241); the first argument is the agent's
report. -/
def boxMech (aL aH h1 h2 : A) : TwoPartyDirect Bool A
  | true, true => aL
  | true, false => h2
  | false, true => h1
  | false, false => aH

/-- **(6.11)-(6.16)** (Laffont-Martimort, pp. 241-242), for arbitrary utilities. -/
structure BoxConditions (E : Env Bool A) (aL aH h1 h2 : A) : Prop where
  eq11 : E.V true h2 < E.V true aL
  eq12 : E.U true h1 < E.U true aL
  eq13 : E.V false h1 < E.V false aH
  eq14 : E.U false h2 < E.U false aH
  eq15 : E.U true aH < E.U true h2
  eq16 : E.U false aL < E.U false h1

/-- Utilities `v(V)`, `u(U)`: the parties evaluate their gains by von Neumann-Morgenstern functions.
-/
def Env.transform {Θ : Type*} (E : Env Θ A) (v u : ℝ → ℝ) : Env Θ A where
  V θ a := v (E.V θ a)
  U θ a := u (E.U θ a)

namespace BoxConditions

variable {E : Env Bool A} {aL aH h1 h2 : A}

theorem transform (h : BoxConditions E aL aH h1 h2) {v u : ℝ → ℝ} (hv : StrictMono v)
    (hu : StrictMono u) : BoxConditions (E.transform v u) aL aH h1 h2 :=
  ⟨hv h.eq11, hu h.eq12, hv h.eq13, hu h.eq14, hu h.eq15, hu h.eq16⟩

/-- Under (6.12), (6.14)-(6.16) the truth is strictly dominant for the agent in each state. -/
theorem dominant (h : BoxConditions E aL aH h1 h2) (θ : Bool) :
    ∀ ma, ma ≠ θ → ∀ mp, E.U θ (boxMech aL aH h1 h2 ma mp) < E.U θ (boxMech aL aH h1 h2 θ mp) := by
  intro ma hne mp
  cases θ <;> cases ma <;> cases mp <;> first
    | exact absurd rfl hne
    | exact h.eq12
    | exact h.eq14
    | exact h.eq15
    | exact h.eq16

/-- Under (6.11), (6.13) the truth is the principal's only best reply to the truth. -/
theorem bestReply (h : BoxConditions E aL aH h1 h2) (θ : Bool) :
    ∀ mp, mp ≠ θ → E.V θ (boxMech aL aH h1 h2 θ mp) < E.V θ (boxMech aL aH h1 h2 θ θ) := by
  intro mp hne
  cases θ <;> cases mp <;> first
    | exact absurd rfl hne
    | exact h.eq11
    | exact h.eq13

theorem nash_iff (h : BoxConditions E aL aH h1 h2) {θ ma mp : Bool} :
    IsNash E (boxMech aL aH h1 h2) θ ma mp ↔ ma = θ ∧ mp = θ :=
  dominant_unique_nash (h.dominant θ) (h.bestReply θ)

/-- **p. 242** (Laffont-Martimort). If (6.11)-(6.16) hold, the box is a truthful direct mechanism
that uniquely implements the rule `(aL, aH)`. In particular the two reports never differ in
equilibrium, a case the book does not mention. -/
theorem unique (h : BoxConditions E aL aH h1 h2) :
    ImplementsDirect E (boxMech aL aH h1 h2) (twoStateRule aL aH) ∧
      UniquelyImplements E (boxMech aL aH h1 h2) (twoStateRule aL aH) := by
  have hd : ∀ θ, boxMech aL aH h1 h2 θ θ = twoStateRule aL aH θ := fun θ => by cases θ <;> rfl
  exact ⟨⟨fun θ => h.nash_iff.2 ⟨rfl, rfl⟩, hd⟩,
    fun θ => ⟨θ, θ, h.nash_iff.2 ⟨rfl, rfl⟩, hd θ, fun _ _ hN => h.nash_iff.1 hN⟩⟩

/-- Under (6.11)-(6.16) the truthful equilibrium is also the only one in mixed strategies. -/
theorem unique_mixed (h : BoxConditions E aL aH h1 h2) (θ : Bool) {σa σp : Bool → ℝ} :
    IsMixedNash E (boxMech aL aH h1 h2) θ σa σp ↔ σa = Pi.single θ 1 ∧ σp = Pi.single θ 1 :=
  dominant_unique_mixedNash (h.dominant θ) (h.bestReply θ)

end BoxConditions

/-- **(6.15)** (Laffont-Martimort, p. 242), "the only way to break the possible equilibrium". If the
principal's utility does not depend on the state and (6.13) holds, then `(θH, θH)` fails to be an
equilibrium in state `θL` iff (6.15) holds. -/
theorem equation_6_15_iff {E : Env Bool A} {aL aH h1 h2 : A} (hV : E.V true = E.V false)
    (h13 : E.V false h1 < E.V false aH) :
    ¬ IsNash E (boxMech aL aH h1 h2) true false false ↔ E.U true aH < E.U true h2 := by
  constructor
  · intro h
    by_contra hc
    refine h ⟨fun mp => ?_, fun ma => ?_⟩
    · rw [hV]
      cases mp
      · exact le_rfl
      · exact h13.le
    · cases ma
      · exact le_rfl
      · exact not_lt.1 hc
  · intro h hN
    exact absurd (hN.2 true) (not_le.2 h)

/-- **(6.16)** (Laffont-Martimort, p. 242). Likewise, given (6.11), `(θL, θL)` fails to be an
equilibrium in state `θH` iff (6.16) holds. -/
theorem equation_6_16_iff {E : Env Bool A} {aL aH h1 h2 : A} (hV : E.V true = E.V false)
    (h11 : E.V true h2 < E.V true aL) :
    ¬ IsNash E (boxMech aL aH h1 h2) false true true ↔ E.U false aL < E.U false h1 := by
  constructor
  · intro h
    by_contra hc
    refine h ⟨fun mp => ?_, fun ma => ?_⟩
    · rw [← hV]
      cases mp
      · exact h11.le
      · exact le_rfl
    · cases ma
      · exact not_lt.1 hc
      · exact le_rfl
  · intro h hN
    exact absurd (hN.2 false) (not_le.2 h)

/-- **Existence of the punishments, general form.** For utilities `S(q, θ) - t`, `t - C(q, θ)`, any
allocations `aL`, `aH` and any set `Q` of possible outputs, punishments with (6.11)-(6.16) exist iff
there are two outputs with the properties below. The first inequality of each pair says on which
side of the equilibrium output the punishment lies when preferences satisfy single crossing. -/
theorem box_exists_iff {S C : ℝ → Bool → ℝ} {Q : Set ℝ} {aL aH : ℝ × ℝ} :
    (∃ h1 h2 : ℝ × ℝ, h1.1 ∈ Q ∧ h2.1 ∈ Q ∧ BoxConditions (quasi S C) aL aH h1 h2) ↔
      (∃ q ∈ Q, C q false - C q true < C aL.1 false - C aL.1 true ∧
        S q false - C q true < (S aH.1 false - aH.2) + (aL.2 - C aL.1 true)) ∧
      ∃ q ∈ Q, C aH.1 false - C aH.1 true < C q false - C q true ∧
        S q true - C q false < (S aL.1 true - aL.2) + (aH.2 - C aH.1 false) := by
  constructor
  · rintro ⟨h1, h2, hq1, hq2, h⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h
    simp only [quasi] at e1 e2 e3 e4 e5 e6
    exact ⟨⟨h1.1, hq1, by linarith, by linarith⟩, h2.1, hq2, by linarith, by linarith⟩
  · rintro ⟨⟨q1, hq1, a1, a2⟩, q2, hq2, b1, b2⟩
    obtain ⟨t1, c1, c2⟩ := exists_between (show max (C q1 false + aL.2 - C aL.1 false)
      (S q1 false - (S aH.1 false - aH.2)) < C q1 true + (aL.2 - C aL.1 true) from
        max_lt (by linarith) (by linarith))
    obtain ⟨t2, d1, d2⟩ := exists_between (show max (C q2 true + aH.2 - C aH.1 true)
      (S q2 true - (S aL.1 true - aL.2)) < C q2 false + (aH.2 - C aH.1 false) from
        max_lt (by linarith) (by linarith))
    obtain ⟨c3, c4⟩ := max_lt_iff.1 c1
    obtain ⟨d3, d4⟩ := max_lt_iff.1 d1
    refine ⟨(q1, t1), (q2, t2), hq1, hq2, ?_⟩
    constructor <;> simp only [quasi] <;> linarith

/-! ### The basic model -/

/-- The marginal cost in state `b`: `θL` for `true`, `θH` for `false`. -/
def costOf (M : BasicModel) : Bool → ℝ
  | true => M.θL
  | false => M.θH

/-- The utilities `V = S(q) - t`, `U = t - θ q` of the standard model (p. 239). -/
def basicEnv (M : BasicModel) : Env Bool (ℝ × ℝ) :=
  quasi (fun q _ => M.S q) fun q b => costOf M b * q

/-- The first-best allocation rule `a*(θ) = (q*(θ), θ q*(θ))` (p. 239). -/
noncomputable def firstBestRule (M : BasicModel) : Bool → ℝ × ℝ :=
  twoStateRule (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH)

variable {M : BasicModel}

theorem bestSurplus_low : bestSurplus M M.θL = M.S M.qL - M.θL * M.qL := rfl

theorem bestSurplus_high : bestSurplus M M.θH = M.S M.qH - M.θH * M.qH := rfl

theorem bestSurplus_high_pos (hH : 0 < M.qH) : 0 < M.S M.qH - M.θH * M.qH :=
  BasicModel.equation_2_6.2 hH

theorem bestSurplus_lt (hH : 0 < M.qH) : M.S M.qH - M.θH * M.qH < M.S M.qL - M.θL * M.qL := by
  have := (BasicModel.claim_2_W_order (M := M) 0).2.1 hH
  linarith

/-- **p. 239** (Laffont-Martimort). The first best is Nash implementable: for any set of states and
any quasi-linear utilities with `S(0, θ) ≤ 0 ≤ C(0, θ)`, every rule that gives both parties
nonnegative utility, in particular the first best, is implemented by the mechanism that enforces no
trade whenever the reports differ. -/
theorem claim_6_noTrade_implements {Θ : Type*} [DecidableEq Θ] {S C : ℝ → Θ → ℝ}
    (hS : ∀ θ, S 0 θ ≤ 0) (hC : ∀ θ, 0 ≤ C 0 θ) {a : Θ → ℝ × ℝ}
    (hV : ∀ θ, 0 ≤ (quasi S C).V θ (a θ)) (hU : ∀ θ, 0 ≤ (quasi S C).U θ (a θ)) :
    ImplementsDirect (quasi S C) (fun θa θp => if θa = θp then a θa else (0, 0)) a := by
  refine ⟨fun θ => ⟨fun θ' => ?_, fun θ' => ?_⟩, fun θ => by simp⟩
  · by_cases h : θ = θ'
    · subst h; exact le_rfl
    · simp only [h, ↓reduceIte]
      refine le_trans ?_ (hV θ)
      simpa [quasi] using hS θ
  · by_cases h : θ' = θ
    · subst h; exact le_rfl
    · simp only [h, ↓reduceIte]
      refine le_trans ?_ (hU θ)
      simpa [quasi] using hC θ

/-- The mechanism of Figure 6.4 (p. 239): the first-best allocations on the diagonal, no trade if
the reports differ. -/
noncomputable def noTradeMech (M : BasicModel) : TwoPartyDirect Bool (ℝ × ℝ) :=
  boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) (0, 0) (0, 0)

/-- **Figure 6.4 and p. 240** (Laffont-Martimort). The mechanism with no trade off the diagonal,
when trade is valuable in both states. In state `θL` it has exactly two equilibria, the truthful one
and `(θH, θH)`; in state `θH` only the truthful one. -/
theorem claim_6_figure_6_4 (hH : 0 < M.qH) {ma mp : Bool} :
    (IsNash (basicEnv M) (noTradeMech M) true ma mp ↔ ma = mp) ∧
      (IsNash (basicEnv M) (noTradeMech M) false ma mp ↔ ma = false ∧ mp = false) := by
  have h1 := bestSurplus_high_pos hH
  have h2 := bestSurplus_lt hH
  have h3 := mul_lt_mul_of_pos_right M.θ_lt hH
  have h4 := mul_lt_mul_of_pos_right M.θ_lt (hH.trans (BasicModel.qH_lt_qL hH))
  have h0 := M.surplus.zero
  constructor <;> cases ma <;> cases mp <;>
    simp only [IsNash, Bool.forall_bool, basicEnv, quasi, boxMech, noTradeMech, costOf, h0] <;>
    refine ⟨fun ⟨⟨a, b⟩, c, d⟩ => ?_, fun h => ?_⟩ <;>
    first
      | trivial
      | exact ⟨rfl, rfl⟩
      | exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      | (exfalso; linarith)

/-- **p. 240** (Laffont-Martimort). In state `θL` the two equilibria of Figure 6.4 are not Pareto
ranked: the agent prefers the non-truthful one, by `Δθ qH > 0`, and the principal the truthful one.
-/
theorem claim_6_not_pareto_ranked (hH : 0 < M.qH) :
    (basicEnv M).U true (M.qL, M.θL * M.qL) = 0 ∧
      (basicEnv M).U true (M.qH, M.θH * M.qH) = M.Δθ * M.qH ∧ 0 < M.Δθ * M.qH ∧
      0 < (basicEnv M).V true (M.qH, M.θH * M.qH) ∧
      (basicEnv M).V true (M.qH, M.θH * M.qH) < (basicEnv M).V true (M.qL, M.θL * M.qL) := by
  refine ⟨?_, ?_, mul_pos M.Δθ_pos hH, bestSurplus_high_pos hH, bestSurplus_lt hH⟩
  · simp [basicEnv, quasi, costOf]
  · simp only [basicEnv, quasi, costOf, BasicModel.Δθ]; ring

/-! ### Figure 6.6 -/

/-- The region `C` of Figure 6.6: punishments `(q, t)`, `q ≥ 0`, with (6.12) and (6.16). -/
def regionC (M : BasicModel) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.2 - M.θL * x.1 < 0 ∧ M.θL * M.qL - M.θH * M.qL < x.2 - M.θH * x.1}

/-- The region `E` of Figure 6.6: the points of `C` with (6.13). -/
def regionE (M : BasicModel) : Set (ℝ × ℝ) :=
  {x | x ∈ regionC M ∧ M.S x.1 - x.2 < M.S M.qH - M.θH * M.qH}

/-- The region `D` of Figure 6.6: punishments `(q, t)`, `q ≥ 0`, with (6.14) and (6.15). -/
def regionD (M : BasicModel) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ x.2 - M.θH * x.1 < 0 ∧ M.θH * M.qH - M.θL * M.qH < x.2 - M.θL * x.1}

/-- **p. 243** (Laffont-Martimort). All of `D`, not only in the case drawn, satisfies the
principal's constraint (6.11); outputs in `D` exceed `qH`. -/
theorem claim_6_D_subset {x : ℝ × ℝ} (hx : x ∈ regionD M) :
    M.S x.1 - x.2 < M.S M.qL - M.θL * M.qL ∧ M.qH < x.1 := by
  obtain ⟨h0, h1, h2⟩ := hx
  have h3 := M.qL_spec.2 x.1 h0
  have h4 := mul_nonneg M.Δθ_pos.le M.qH_nonneg
  simp only at h3
  unfold BasicModel.Δθ at h4
  refine ⟨by linarith, ?_⟩
  by_contra hc
  nlinarith [M.θ_lt, not_lt.1 hc]

/-- Outputs in `C`, hence in `E`, are below `qL`. -/
theorem claim_6_C_output {x : ℝ × ℝ} (hx : x ∈ regionC M) : x.1 < M.qL := by
  obtain ⟨-, h1, h2⟩ := hx
  by_contra hc
  nlinarith [M.θ_lt, not_lt.1 hc]

/-- **p. 243** (Laffont-Martimort). Some points of `D` lie strictly above the principal's
indifference curve through `B* = (θH qH, qH)`; they then lie above the one through `A*`. -/
theorem claim_6_D_above (hH : 0 < M.qH) :
    ∃ x ∈ regionD M, M.S x.1 - x.2 < M.S M.qH - M.θH * M.qH ∧
      M.S x.1 - x.2 < M.S M.qL - M.θL * M.qL := by
  have hlt := BasicModel.qH_lt_qL hH
  have h1 := (M.surplus.net M.θH).max_strict M.qH_spec M.qL_nonneg hlt.ne'
  have h2 := mul_lt_mul_of_pos_left hlt M.Δθ_pos
  unfold BasicModel.Δθ at h2
  obtain ⟨t, a1, a2⟩ := exists_between (show max (M.θL * M.qL + (M.θH * M.qH - M.θL * M.qH))
    (M.S M.qL - (M.S M.qH - M.θH * M.qH)) < M.θH * M.qL from
      max_lt (by linarith) (by linarith))
  obtain ⟨a3, a4⟩ := max_lt_iff.1 a1
  have hx : (M.qL, t) ∈ regionD M :=
    ⟨M.qL_nonneg, by simp only; linarith, by simp only; linarith⟩
  exact ⟨_, hx, by simp only; linarith, (claim_6_D_subset hx).1⟩

/-- The set `E` contains a point with positive output and nonnegative transfer. -/
theorem regionE_exists (hH : 0 < M.qH) : ∃ x ∈ regionE M, 0 < x.1 ∧ 0 ≤ x.2 := by
  have hL := hH.trans (BasicModel.qH_lt_qL hH)
  have hW := bestSurplus_high_pos hH
  have hc : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), M.S q < M.S M.qH - M.θH * M.qH := by
    have h1 := (M.surplus.cont 0 (Set.mem_Ici.2 le_rfl)).mono_left
      (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
    rw [M.surplus.zero] at h1
    exact h1.eventually (gt_mem_nhds hW)
  have hb : ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0), q < M.qL :=
    nhdsWithin_le_nhds (gt_mem_nhds hL)
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((hc.and hb).and self_mem_nhdsWithin).exists
  have h3 : 0 < q := h3
  have h4 := mul_pos M.θL_pos h3
  have h5 := mul_lt_mul_of_pos_left h2 M.Δθ_pos
  unfold BasicModel.Δθ at h5
  obtain ⟨t, a1, a2⟩ := exists_between (show max (max 0 (M.θH * q + (M.θL * M.qL - M.θH * M.qL)))
    (M.S q - (M.S M.qH - M.θH * M.qH)) < M.θL * q from
      max_lt (max_lt h4 (by linarith)) (by linarith))
  obtain ⟨a3, a4⟩ := max_lt_iff.1 a1
  obtain ⟨a5, a6⟩ := max_lt_iff.1 a3
  exact ⟨(q, t), ⟨⟨h3.le, by simp only; linarith, by simp only; linarith⟩, by simp only; linarith⟩,
    h3, a5.le⟩

/-- **p. 243** (Laffont-Martimort). The set `E` of punishments with (6.12), (6.13), (6.16) is
nonempty iff trade is valuable in state `θH`. So this assumption cannot be dropped from the
construction. -/
theorem claim_6_E_nonempty_iff : (regionE M).Nonempty ↔ 0 < M.qH := by
  refine ⟨?_, fun h => (regionE_exists h).imp fun _ h => h.1⟩
  rintro ⟨x, hx, h1⟩
  have hlt := claim_6_C_output hx
  obtain ⟨h0, h2, h3⟩ := hx
  have h4 : 0 ≤ M.S x.1 - M.θL * x.1 := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, M.surplus.zero]; simp
    · have a1 := M.surplus.sub_deriv_mul_pos h
      have a2 := M.surplus.anti h (h.trans hlt) hlt
      rw [(BasicModel.equation_2_4 (h.trans hlt)).1 rfl] at a2
      nlinarith
  refine M.qH_nonneg.lt_of_ne fun h => ?_
  rw [← h, M.surplus.zero] at h1
  linarith

/-- The punishments of Figure 6.6: `h1 ∈ E` and `h2 ∈ D` are exactly what (6.11)-(6.16) ask for. -/
theorem box_basic_iff {h1 h2 : ℝ × ℝ} (hq1 : 0 ≤ h1.1) (hq2 : 0 ≤ h2.1) :
    BoxConditions (basicEnv M) (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2 ↔
      h1 ∈ regionE M ∧ h2 ∈ regionD M := by
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    simp only [basicEnv, quasi, costOf] at e1 e2 e3 e4 e5 e6
    exact ⟨⟨⟨hq1, by linarith, by linarith⟩, by linarith⟩, hq2, by linarith, by linarith⟩
  · rintro ⟨⟨⟨-, a1, a2⟩, a3⟩, hD⟩
    have b1 := (claim_6_D_subset hD).1
    obtain ⟨-, b2, b3⟩ := hD
    constructor <;> simp only [basicEnv, quasi, costOf] <;> linarith

/-- **Proposition 6.2** (Laffont-Martimort, p. 242). In the standard model with valuable trade in
both states (`qH > 0`) there is a truthful direct revelation mechanism that uniquely implements the
first-best allocation rule in Nash equilibrium. The off-equilibrium allocations `h1`, `h2` satisfy
(6.11)-(6.16), and they can be chosen with positive outputs and nonnegative transfers. -/
theorem proposition_6_2 (hH : 0 < M.qH) :
    ∃ h1 h2 : ℝ × ℝ, (0 < h1.1 ∧ 0 ≤ h1.2) ∧ (0 < h2.1 ∧ 0 ≤ h2.2) ∧
      BoxConditions (basicEnv M) (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2 ∧
      ImplementsDirect (basicEnv M) (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2)
        (firstBestRule M) ∧
      UniquelyImplements (basicEnv M) (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2)
        (firstBestRule M) := by
  obtain ⟨h1, hE, hq1, ht1⟩ := regionE_exists hH
  obtain ⟨h2, hD, -, -⟩ := claim_6_D_above hH
  have hq2 := hH.trans (claim_6_D_subset hD).2
  have hB := (box_basic_iff hq1.le hq2.le).2 ⟨hE, hD⟩
  refine ⟨h1, h2, ⟨hq1, ht1⟩, ⟨hq2, ?_⟩, hB, hB.unique.1, hB.unique.2⟩
  have a1 := mul_pos M.θL_pos hq2
  have a2 := mul_pos M.Δθ_pos hH
  have a3 := hD.2.2
  unfold BasicModel.Δθ at a2
  linarith

/-- **Proposition 6.2** (Laffont-Martimort, p. 242) with mixed strategies and risk aversion. The
mechanism of Proposition 6.2 has no other equilibrium even in mixed strategies, for all strictly
increasing utility functions `v`, `u` of the two parties over their gains. -/
theorem proposition_6_2_mixed (hH : 0 < M.qH) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧ ∀ v u : ℝ → ℝ, StrictMono v → StrictMono u →
      ∀ θ (σa σp : Bool → ℝ), IsMixedNash ((basicEnv M).transform v u)
        (boxMech (M.qL, M.θL * M.qL) (M.qH, M.θH * M.qH) h1 h2) θ σa σp ↔
          σa = Pi.single θ 1 ∧ σp = Pi.single θ 1 := by
  obtain ⟨h1, h2, ⟨a1, -⟩, ⟨a2, -⟩, hB, -⟩ := proposition_6_2 hH
  exact ⟨h1, h2, a1.le, a2.le, fun v u hv hu θ σa σp => (hB.transform hv hu).unique_mixed θ⟩

/-- An instance of Proposition 6.2: `S(q) = 2√q` and marginal costs 1 and 2. -/
theorem proposition_6_2_instance {ν : ℝ} (h0 : 0 < ν) (h1 : ν < 1) :
    0 < (BasicModel.sqrtModel ν h0 h1).qH := by
  have h2 := sqrtSurplus_output (c := 2) (by norm_num)
  have := (BasicModel.equation_2_5 (M := BasicModel.sqrtModel ν h0 h1) h2.1).2 h2.2
  exact this ▸ h2.1

/-! ### General utilities -/

/-- **Proposition 6.2 for general utilities** `V = S(q, θ) - t`, `U = t - C(q, θ)`, under the
Spence-Mirrlees condition: `C(q, θH) - C(q, θL)` is strictly increasing in `q ≥ 0`. Let `qL > 0` and
`qH` be first-best outputs, `C(0, θ) = 0 = S(0, θH)`, and let the first-best surplus in state `θH`
be positive. Then punishments with (6.11)-(6.16) exist. The surplus may depend on the state in any
way. -/
theorem proposition_6_2_general {S C : ℝ → Bool → ℝ} {qL qH : ℝ} (hC : ∀ b, C 0 b = 0)
    (hS : S 0 false = 0) (hSM : StrictMonoOn (fun q => C q false - C q true) (Set.Ici 0))
    (hL : OutputMax (fun q => S q true - C q true) qL)
    (hH : OutputMax (fun q => S q false - C q false) qH) (hL0 : 0 < qL)
    (hW : 0 < S qH false - C qH false) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧
      BoxConditions (quasi S C) (qL, C qL true) (qH, C qH false) h1 h2 := by
  refine (box_exists_iff (Q := Set.Ici 0)).2 ⟨⟨0, Set.mem_Ici.2 le_rfl, ?_, ?_⟩, qH + 1,
    Set.mem_Ici.2 (by linarith [hH.1]), ?_, ?_⟩
  · exact hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hL.1) hL0
  · simp only [hC, hS]
    linarith
  · exact hSM (Set.mem_Ici.2 hH.1) (Set.mem_Ici.2 (by linarith [hH.1])) (by linarith)
  · have h1 := hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith [hH.1] : (0 : ℝ) ≤ qH + 1))
      (by linarith [hH.1])
    have h2 := hL.2 (qH + 1) (by linarith [hH.1])
    simp only [hC] at h1 h2 ⊢
    linarith

/-- **Proposition 6.2 under the reverse Spence-Mirrlees condition**: `C(q, θH) - C(q, θL)` strictly
decreasing. The two punishments change sides: `h1` has more output than `qL`, and `h2` less than
`qH`. -/
theorem proposition_6_2_reverse {S C : ℝ → Bool → ℝ} {qL qH : ℝ} (hC : ∀ b, C 0 b = 0)
    (hS : S 0 true = 0) (hSM : StrictAntiOn (fun q => C q false - C q true) (Set.Ici 0))
    (hL : OutputMax (fun q => S q true - C q true) qL)
    (hH : OutputMax (fun q => S q false - C q false) qH) (hH0 : 0 < qH)
    (hW : 0 < S qL true - C qL true) :
    ∃ h1 h2 : ℝ × ℝ, 0 ≤ h1.1 ∧ 0 ≤ h2.1 ∧
      BoxConditions (quasi S C) (qL, C qL true) (qH, C qH false) h1 h2 := by
  refine (box_exists_iff (Q := Set.Ici 0)).2 ⟨⟨qL + 1, Set.mem_Ici.2 (by linarith [hL.1]), ?_, ?_⟩,
    0, Set.mem_Ici.2 le_rfl, ?_, ?_⟩
  · exact hSM (Set.mem_Ici.2 hL.1) (Set.mem_Ici.2 (by linarith [hL.1])) (by linarith)
  · have h1 := hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith [hL.1] : (0 : ℝ) ≤ qL + 1))
      (by linarith [hL.1])
    have h2 := hH.2 (qL + 1) (by linarith [hL.1])
    simp only [hC] at h1 h2 ⊢
    linarith
  · exact hSM (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hH.1) hH0
  · simp only [hC, hS]
    linarith

/-- The utilities of the common value model of Section 2.11.2: `V = S(q, θ) - t`, `U = t - θ q`. -/
def commonEnv (M : CommonModel) : Env Bool (ℝ × ℝ) :=
  quasi (fun q b => M.S q (bif b then M.θL else M.θH)) fun q b => (bif b then M.θL else M.θH) * q

/-- **pp. 232, 236** (Laffont-Martimort). Nash implementation attains the first best also under
non-responsiveness, where no incentive compatible contract does: with first-best outputs `qs`,
`qbs`, some box uniquely implements the first-best rule. -/
theorem proposition_6_2_nonresponsive {M : CommonModel} (hs : M.Steep) {qs qbs : ℝ}
    (h1 : OutputMax M.WL qs) (h2 : OutputMax M.WH qbs) (h0 : 0 < qs) :
    (¬ ∃ te ti, Menu.IncentiveCompatible (fun q => M.θL * q) (fun q => M.θH * q)
      ⟨te, qs, ti, qbs⟩) ∧
      ∃ x1 x2 : ℝ × ℝ, 0 ≤ x1.1 ∧ 0 ≤ x2.1 ∧
        UniquelyImplements (commonEnv M) (boxMech (qs, M.θL * qs) (qbs, M.θH * qbs) x1 x2)
          (twoStateRule (qs, M.θL * qs) (qbs, M.θH * qbs)) := by
  obtain ⟨hlt, hn⟩ := CommonModel.claim_2_firstBest_reversed hs h1 h2 h0
  refine ⟨hn, ?_⟩
  have hW : 0 < M.WH qbs := by
    have := M.WH_concaveFn.max_strict h2 le_rfl (h0.trans hlt).ne
    simpa [CommonModel.WH, M.surplusH.zero] using this
  obtain ⟨x1, x2, a1, a2, hB⟩ := proposition_6_2_general
    (S := fun q b => M.S q (bif b then M.θL else M.θH))
    (C := fun q b => (bif b then M.θL else M.θH) * q) (fun b => by simp)
    (by simpa using M.surplusH.zero)
    (fun x _ y _ hxy => by simp only [Bool.cond_true, Bool.cond_false]; nlinarith [M.θ_lt])
    h1 h2 h0 hW
  exact ⟨x1, x2, a1, a2, by simpa [commonEnv] using hB.unique.2⟩

end Incentives.NonVerifiability
