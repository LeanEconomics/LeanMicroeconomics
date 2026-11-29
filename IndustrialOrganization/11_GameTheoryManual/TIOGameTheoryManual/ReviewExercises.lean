/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.PerfectBayesianTwo
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Review Exercise 39: increasing and decreasing stakes

Tirole, Review Exercise 39 [11]*** (pp. 470-471): the stakes of a repeated relationship with
asymmetric information, after Sobel (1985), and a two-market chain store.

* **Increasing stakes** (`LendModel`). A lender pays `C(A)` (with `C(0) = 0`, `C'(0) = 0`,
  `C'(A) > 0` for `A > 0`, `C'' > 0`) for an investment yielding `A`; the borrower defaults
  (keeps `A`) or reimburses. An honest borrower (prior `x₁`) always reimburses; a dishonest one
  maximises his payoff. `A*` and `A**` solve `C'(A*) = 1`, `C'(A**) = x₁`.
  * (i) `A*` is the unique maximiser of `A − C(A)` (the efficient loan, the lender's optimum
    against a surely honest borrower), `A**` the unique maximiser of `x₁A − C(A)` (the one-shot
    loan, the dishonest type surely defaulting), `0 < A** < A*` (`review_exercise_39_i`); in the
    one-period game the loan is `A**` (`review_exercise_39_i_oneshot`).
  * (ii) After any first loan `A₁ ≥ 0` (`LoanCont`, the continuation PBE), the second loan is
    `0` after a default and `min(max(A₁/δ, A**), A*)` after reimbursement
    (`review_exercise_39_ii`); the hint's three regions (`review_exercise_39_ii_low`,
    `review_exercise_39_ii_high`, `review_exercise_39_ii_mid`); continuation equilibria exist
    (`review_exercise_39_ii_exists`).
* **Correction**: "`A₂ = A₁/δ` if the first loan was reimbursed" holds exactly when
  `δA** ≤ A₁ ≤ δA*` (`review_exercise_39_ii_iff`), and it fails on the equilibrium path: with
  `C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10` every PBE (`LoanPBE`) has `A₁ = 1/2`, `A₂ = 1 ≠ A₁/δ`
  after reimbursement, and a PBE exists (`review_exercise_39_ii_false`).
* **Decreasing stakes** (`CSChain`): the chain store of Exercise 11.12 (payoffs `csGain`,
  `figure_11_12`) with one entrant, two periods and two markets, the big one with payoffs doubled.
  Last-period market play (`CSLast`) is Exercise 11.12's one-market stage scaled
  (`csLast_bridge`). (iii) For `0 < x₁ < 1/2` the entrant enters the big market first in every
  PBE, then enters the small market exactly when the incumbent acquiesced
  (`review_exercise_39_iii`); a PBE exists (`review_exercise_39_iii_exists`); entrant values
  `3 − 5x₁` (big first), `3 − 8x₁` (small first), `2(1 − 2x₁)` (wait)
  (`review_exercise_39_iii_values`).
* **Departure**: at `x₁ = 0` (allowed by the printed `x₁ < 1/2`) entering the small market first
  is also an equilibrium (`review_exercise_39_iii_zero`).
Modelling choices (see the corrections file): `C` is differentiable on all of `ℝ`; the belief
after a default is `0` (only the dishonest type defaults); in the chain store each market's
Figure 11.12 game is played once, in the period the entrant chooses it, and the belief after
acquiescence is `0`; the lender's first loan is chosen in pure strategies.
-/

namespace TIO.GameTheoryManual

/-! ### Increasing stakes: the lending model -/

/-- **Review Exercise 39, increasing stakes** (Tirole, pp. 470-471). The cost `C` of a loan
yielding `A`, with derivatives `C'`, `C''`; `C(0) = 0`, `C'(0) = 0`, `C'(A) > 0` for `A > 0`,
`C'' > 0`; the prior `x₁ ∈ (0, 1)` that the borrower is honest; the discount factor
`δ ∈ (0, 1)`; and `A*`, `A**` with `C'(A*) = 1`, `C'(A**) = x₁`. -/
structure LendModel where
  /-- Cost of a loan yielding `A`. -/
  C : ℝ → ℝ
  /-- Derivative of `C`. -/
  C' : ℝ → ℝ
  /-- Second derivative of `C`. -/
  C'' : ℝ → ℝ
  /-- Prior probability that the borrower is honest. -/
  x₁ : ℝ
  /-- Discount factor. -/
  δ : ℝ
  /-- `A*`, with `C'(A*) = 1`. -/
  Astar : ℝ
  /-- `A**`, with `C'(A**) = x₁`. -/
  Astar2 : ℝ
  C_zero : C 0 = 0
  C'_zero : C' 0 = 0
  hasDeriv : ∀ A, HasDerivAt C (C' A) A
  hasDeriv' : ∀ A, HasDerivAt C' (C'' A) A
  C'_pos : ∀ A, 0 < A → 0 < C' A
  C''_pos : ∀ A, 0 ≤ A → 0 < C'' A
  x₁_pos : 0 < x₁
  x₁_lt : x₁ < 1
  δ_pos : 0 < δ
  δ_lt : δ < 1
  Astar_nonneg : 0 ≤ Astar
  Astar2_nonneg : 0 ≤ Astar2
  C'_Astar : C' Astar = 1
  C'_Astar2 : C' Astar2 = x₁

/-- `C'` is strictly increasing on `[0, ∞)` (from `C'' > 0`). -/
theorem lend_C'_lt (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : M.C' a < M.C' b := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope M.C' M.C'' hab
    (fun t _ => (M.hasDeriv' t).continuousAt.continuousWithinAt) (fun t _ => M.hasDeriv' t)
  have hpos : 0 < M.C'' c := M.C''_pos c (by linarith [hc.1])
  have hba : 0 < b - a := by linarith
  have h2 : M.C' b - M.C' a = M.C'' c * (b - a) := by rw [hc']; field_simp
  nlinarith [mul_pos hpos hba]

theorem lend_C'_le_iff (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    M.C' a ≤ M.C' b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    exact absurd h (not_le.mpr (lend_C'_lt M hb (lt_of_not_ge hlt)))
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (lend_C'_lt M ha h).le

theorem lend_C'_inj (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : M.C' a = M.C' b) : a = b :=
  le_antisymm ((lend_C'_le_iff M ha hb).mp h.le) ((lend_C'_le_iff M hb ha).mp h.ge)

/-- The strict tangent-line inequality for `C` on `[0, ∞)`. -/
theorem lend_tangent (M : LendModel) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    M.C b + M.C' b * (a - b) < M.C a := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope M.C M.C' h
      (fun t _ => (M.hasDeriv t).continuousAt.continuousWithinAt) (fun t _ => M.hasDeriv t)
    have hlt : M.C' c < M.C' b := lend_C'_lt M (by linarith [hc.1]) hc.2
    have hba : 0 < b - a := by linarith
    have h2 : M.C b - M.C a = M.C' c * (b - a) := by rw [hc']; field_simp
    nlinarith [mul_lt_mul_of_pos_right hlt hba]
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope M.C M.C' h
      (fun t _ => (M.hasDeriv t).continuousAt.continuousWithinAt) (fun t _ => M.hasDeriv t)
    have hlt : M.C' b < M.C' c := lend_C'_lt M hb hc.1
    have hab : 0 < a - b := by linarith
    have h2 : M.C a - M.C b = M.C' c * (a - b) := by rw [hc']; field_simp
    nlinarith [mul_lt_mul_of_pos_right hlt hab]

/-- If `C'(b) = s` with `b ≥ 0`, then `b` is the unique maximiser of `sA − C(A)` on `A ≥ 0`. -/
theorem lend_argmax (M : LendModel) {s b : ℝ} (hb : 0 ≤ b) (hs : M.C' b = s) {a : ℝ}
    (ha : 0 ≤ a) (hne : a ≠ b) : s * a - M.C a < s * b - M.C b := by
  have := lend_tangent M ha hb hne
  rw [hs] at this
  linarith

theorem lend_argmax_le (M : LendModel) {s b : ℝ} (hb : 0 ≤ b) (hs : M.C' b = s) {a : ℝ}
    (ha : 0 ≤ a) : s * a - M.C a ≤ s * b - M.C b := by
  rcases eq_or_ne a b with h | h
  · rw [h]
  · exact (lend_argmax M hb hs ha h).le

theorem lend_Astar2_pos (M : LendModel) : 0 < M.Astar2 := by
  rcases M.Astar2_nonneg.eq_or_lt with h | h
  · have := M.C'_Astar2
    rw [← h, M.C'_zero] at this
    linarith [M.x₁_pos]
  · exact h

theorem lend_Astar2_lt (M : LendModel) : M.Astar2 < M.Astar := by
  by_contra h
  have h1 := (lend_C'_le_iff M M.Astar_nonneg M.Astar2_nonneg).mpr (not_lt.mp h)
  rw [M.C'_Astar, M.C'_Astar2] at h1
  linarith [M.x₁_lt]

/-- **Review Exercise 39 (i)** (Tirole, p. 471). Interpretation of `A*` and `A**`: `A*` is the
unique maximiser of `A − C(A)` over loans `A ≥ 0` (the efficient loan, and the lender's optimum
against a borrower who surely reimburses); `A**` is the unique maximiser of `x₁A − C(A)` (the
lender's optimum when only the honest type reimburses, as in a single period); and
`0 < A** < A*`. -/
theorem review_exercise_39_i (M : LendModel) :
    (∀ a, 0 ≤ a → a ≠ M.Astar → a - M.C a < M.Astar - M.C M.Astar) ∧
    (∀ a, 0 ≤ a → a ≠ M.Astar2 → M.x₁ * a - M.C a < M.x₁ * M.Astar2 - M.C M.Astar2) ∧
    0 < M.Astar2 ∧ M.Astar2 < M.Astar := by
  refine ⟨fun a ha hne => ?_, fun a ha hne => lend_argmax M M.Astar2_nonneg M.C'_Astar2 ha hne,
    lend_Astar2_pos M, lend_Astar2_lt M⟩
  have := lend_argmax M M.Astar_nonneg M.C'_Astar ha hne
  linarith

/-- **Review Exercise 39, last period** (Tirole, p. 471). Equilibrium of a final period with
posterior `p` that the borrower is honest: the loan `A ≥ 0`; the dishonest type's reimbursement
probability `σ a` after each loan `a`, positive only if reimbursing (payoff `0`) is at least as
good as defaulting (payoff `a`; defaulting is always optimal for `a ≥ 0`); the loan maximises
the lender's expected payoff `(p + (1 − p)σ(a))a − C(a)` against every deviation. -/
structure LastLoan (M : LendModel) (p : ℝ) where
  /-- The loan. -/
  A : ℝ
  /-- The dishonest type's reimbursement probability after each loan. -/
  σ : ℝ → ℝ
  A_nonneg : 0 ≤ A
  σ_mem : ∀ a, σ a ∈ Set.Icc (0 : ℝ) 1
  dishOpt : ∀ a, 0 ≤ a → 0 < σ a → a ≤ 0
  lendOpt : ∀ a, 0 ≤ a →
    (p + (1 - p) * σ a) * a - M.C a ≤ (p + (1 - p) * σ A) * A - M.C A

/-- The dishonest borrower's payoff in a last period. -/
def LastLoan.payB {M : LendModel} {p : ℝ} (L : LastLoan M p) : ℝ := (1 - L.σ L.A) * L.A

/-- The lender's expected payoff in a last period. -/
def LastLoan.payL {M : LendModel} {p : ℝ} (L : LastLoan M p) : ℝ :=
  (p + (1 - p) * L.σ L.A) * L.A - M.C L.A

theorem lastLoan_σ {M : LendModel} {p : ℝ} (L : LastLoan M p) {a : ℝ} (ha : 0 < a) :
    L.σ a = 0 := by
  rcases (L.σ_mem a).1.eq_or_lt with h | h
  · exact h.symm
  · linarith [L.dishOpt a ha.le h]

theorem lastLoan_obj {M : LendModel} {p : ℝ} (L : LastLoan M p) {a : ℝ} (ha : 0 ≤ a) :
    (p + (1 - p) * L.σ a) * a - M.C a = p * a - M.C a := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [lastLoan_σ L h]; ring

theorem lastLoan_max {M : LendModel} {p : ℝ} (L : LastLoan M p) {a : ℝ} (ha : 0 ≤ a) :
    p * a - M.C a ≤ p * L.A - M.C L.A := by
  rw [← lastLoan_obj L ha, ← lastLoan_obj L L.A_nonneg]
  exact L.lendOpt a ha

/-- In a last period the loan is the solution `b` of `C'(b) = p`. -/
theorem lastLoan_eq {M : LendModel} {p : ℝ} (L : LastLoan M p) {b : ℝ} (hb : 0 ≤ b)
    (hC : M.C' b = p) : L.A = b := by
  by_contra hne
  have h1 := lend_argmax M hb hC L.A_nonneg hne
  have h2 := lastLoan_max L hb
  linarith

theorem lastLoan_payB {M : LendModel} {p : ℝ} (L : LastLoan M p) : L.payB = L.A := by
  unfold LastLoan.payB
  rcases L.A_nonneg.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [lastLoan_σ L h]; ring

theorem lastLoan_payL {M : LendModel} {p : ℝ} (L : LastLoan M p) :
    L.payL = p * L.A - M.C L.A := lastLoan_obj L L.A_nonneg

/-- A last-period equilibrium with loan `b` when `C'(b) = p`: the dishonest type always
defaults. -/
def lastLoanOf (M : LendModel) {p b : ℝ} (hb : 0 ≤ b) (hC : M.C' b = p) : LastLoan M p where
  A := b
  σ := fun _ => 0
  A_nonneg := hb
  σ_mem := fun _ => ⟨le_rfl, zero_le_one⟩
  dishOpt := fun _ _ h => absurd h (lt_irrefl 0)
  lendOpt := fun a ha => by
    have := lend_argmax_le M hb hC ha
    simp only [mul_zero, add_zero]
    exact this

/-- **Review Exercise 39 (i)** (Tirole, p. 471): `A**` is the one-shot loan. In every
equilibrium of a single period with prior `x₁` the dishonest type defaults on every positive
loan and the loan is `A**`; such an equilibrium exists. -/
theorem review_exercise_39_i_oneshot (M : LendModel) :
    (∀ L : LastLoan M M.x₁, L.A = M.Astar2 ∧ ∀ a, 0 < a → L.σ a = 0) ∧
    Nonempty (LastLoan M M.x₁) :=
  ⟨fun L => ⟨lastLoan_eq L M.Astar2_nonneg M.C'_Astar2, fun _ ha => lastLoan_σ L ha⟩,
    ⟨lastLoanOf M M.Astar2_nonneg M.C'_Astar2⟩⟩

/-- Every posterior `p ∈ [x₁, 1]` is `C'(b)` for some `b ∈ [A**, A*]`. -/
theorem lend_exists_C' (M : LendModel) {p : ℝ} (hp : p ∈ Set.Icc M.x₁ 1) :
    ∃ b ∈ Set.Icc M.Astar2 M.Astar, M.C' b = p := by
  have hcont : ContinuousOn M.C' (Set.Icc M.Astar2 M.Astar) :=
    fun t _ => (M.hasDeriv' t).continuousAt.continuousWithinAt
  have := intermediate_value_Icc (lend_Astar2_lt M).le hcont
  rw [M.C'_Astar, M.C'_Astar2] at this
  exact this hp

/-- **Review Exercise 39 (ii), continuation after the first loan** (Tirole, p. 471). After a
first loan `A₁`: the dishonest type's reimbursement probability `ρ`, the posterior `x₂` after
reimbursement (Bayes' rule; the honest type always reimburses), last-period equilibria `R`
after reimbursement (posterior `x₂`) and `D` after a default (posterior `0`: only the
dishonest type defaults), and optimality of `ρ`: reimbursing gives `δ` times the second-period
payoff after reimbursement, defaulting gives `A₁` plus `δ` times that after a default. -/
structure LoanCont (M : LendModel) (A₁ : ℝ) where
  /-- The dishonest type's probability of reimbursing the first loan. -/
  ρ : ℝ
  /-- Posterior that the borrower is honest after reimbursement. -/
  x₂ : ℝ
  /-- Second period after reimbursement. -/
  R : LastLoan M x₂
  /-- Second period after a default. -/
  D : LastLoan M 0
  ρ_mem : ρ ∈ Set.Icc (0 : ℝ) 1
  bayes : x₂ * (M.x₁ + (1 - M.x₁) * ρ) = M.x₁
  reimbOpt : 0 < ρ → A₁ + M.δ * D.payB ≤ M.δ * R.payB
  defOpt : ρ < 1 → M.δ * R.payB ≤ A₁ + M.δ * D.payB

/-- The facts behind Review Exercise 39 (ii): after a default the loan is `0`; after
reimbursement the posterior is in `[x₁, 1]` (`> x₁` unless `ρ = 1`, `< 1` unless `ρ = 0`) and
the loan `A₂ ∈ [A**, A*]` solves `C'(A₂) = x₂`; the dishonest type's second-period payoffs are
`0` and `A₂`. -/
theorem loanCont_spec {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) :
    k.D.A = 0 ∧ k.D.payB = 0 ∧ k.R.payB = k.R.A ∧ M.C' k.R.A = k.x₂ ∧
    k.R.A ∈ Set.Icc M.Astar2 M.Astar ∧ k.x₂ ∈ Set.Icc M.x₁ 1 ∧
    (k.ρ < 1 → M.x₁ < k.x₂) ∧ (0 < k.ρ → k.x₂ < 1) := by
  have hD : k.D.A = 0 := lastLoan_eq k.D le_rfl M.C'_zero
  have hx1 := M.x₁_pos
  have hx1' := M.x₁_lt
  have hρ := k.ρ_mem
  set d := M.x₁ + (1 - M.x₁) * k.ρ with hd
  have hdpos : 0 < d := by nlinarith [hρ.1]
  have hdle : d ≤ 1 := by nlinarith [hρ.2]
  have hx₂ : k.x₂ = M.x₁ / d := eq_div_of_mul_eq hdpos.ne' k.bayes
  have hlo : M.x₁ ≤ k.x₂ := by
    rw [hx₂, le_div_iff₀ hdpos]; nlinarith
  have hhi : k.x₂ ≤ 1 := by
    rw [hx₂, div_le_one hdpos]; nlinarith [hρ.1]
  obtain ⟨b, hb, hCb⟩ := lend_exists_C' M ⟨hlo, hhi⟩
  have hRA : k.R.A = b := lastLoan_eq k.R (le_trans M.Astar2_nonneg hb.1) hCb
  refine ⟨hD, ?_, lastLoan_payB k.R, by rw [hRA, hCb], by rw [hRA]; exact hb, ⟨hlo, hhi⟩,
    fun h => ?_, fun h => ?_⟩
  · rw [lastLoan_payB, hD]
  · have : d < 1 := by nlinarith
    rw [hx₂, lt_div_iff₀ hdpos]; nlinarith
  · have : M.x₁ < d := by nlinarith
    rw [hx₂, div_lt_one hdpos]; exact this

/-- **Review Exercise 39 (ii), hint** (Tirole, p. 471): for `A₁ ≤ δA**` the first loan is always
reimbursed (`ρ = 1`) and the second loan after reimbursement is `A**`. -/
theorem review_exercise_39_ii_low {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁)
    (h : A₁ ≤ M.δ * M.Astar2) : k.ρ = 1 ∧ k.R.A = M.Astar2 := by
  obtain ⟨_, hDp, hRp, hC, hRA, _, hlt, _⟩ := loanCont_spec k
  have hρ1 : k.ρ = 1 := by
    by_contra hne
    have hρ : k.ρ < 1 := lt_of_le_of_ne k.ρ_mem.2 hne
    have hx := hlt hρ
    have hgt : M.Astar2 < k.R.A := by
      by_contra hle
      have := (lend_C'_le_iff M (le_trans M.Astar2_nonneg hRA.1) M.Astar2_nonneg).mpr
        (not_lt.mp hle)
      rw [hC, M.C'_Astar2] at this
      linarith
    have := k.defOpt hρ
    rw [hDp, hRp] at this
    nlinarith [M.δ_pos]
  refine ⟨hρ1, ?_⟩
  have hx : k.x₂ = M.x₁ := by have := k.bayes; rw [hρ1] at this; linarith
  exact lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1) M.Astar2_nonneg
    (by rw [hC, hx, M.C'_Astar2])

/-- **Review Exercise 39 (ii), hint** (Tirole, p. 471): for `A₁ ≥ δA*` the dishonest type
does not reimburse (`ρ = 0`), the posterior after reimbursement is `1` and the second loan is
`A*`. -/
theorem review_exercise_39_ii_high {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁)
    (h : M.δ * M.Astar ≤ A₁) : k.ρ = 0 ∧ k.x₂ = 1 ∧ k.R.A = M.Astar := by
  obtain ⟨_, hDp, hRp, hC, hRA, _, _, hgt⟩ := loanCont_spec k
  have hρ0 : k.ρ = 0 := by
    by_contra hne
    have hρ : 0 < k.ρ := lt_of_le_of_ne k.ρ_mem.1 (Ne.symm hne)
    have hx := hgt hρ
    have hlt : k.R.A < M.Astar := by
      by_contra hle
      have := (lend_C'_le_iff M M.Astar_nonneg (le_trans M.Astar2_nonneg hRA.1)).mpr
        (not_lt.mp hle)
      rw [hC, M.C'_Astar] at this
      linarith
    have := k.reimbOpt hρ
    rw [hDp, hRp] at this
    nlinarith [M.δ_pos]
  have hx : k.x₂ = 1 := by
    have := k.bayes; rw [hρ0] at this
    have := M.x₁_pos
    nlinarith
  refine ⟨hρ0, hx, ?_⟩
  exact lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1) M.Astar_nonneg
    (by rw [hC, hx, M.C'_Astar])

/-- **Review Exercise 39 (ii), hint** (Tirole, p. 471): for `δA** < A₁ < δA*` the dishonest
type randomises (`0 < ρ < 1`), the second loan after reimbursement is `A₁/δ` and the posterior
is `x₂ = C'(A₁/δ)`. -/
theorem review_exercise_39_ii_mid {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁)
    (h1 : M.δ * M.Astar2 < A₁) (h2 : A₁ < M.δ * M.Astar) :
    0 < k.ρ ∧ k.ρ < 1 ∧ k.R.A = A₁ / M.δ ∧ k.x₂ = M.C' (A₁ / M.δ) := by
  obtain ⟨_, hDp, hRp, hC, hRA, hx₂, hlt, hgt⟩ := loanCont_spec k
  have hδ := M.δ_pos
  have hρ0 : 0 < k.ρ := by
    by_contra hle
    have h0 : k.ρ = 0 := le_antisymm (not_lt.mp hle) k.ρ_mem.1
    have hx : k.x₂ = 1 := by
      have := k.bayes; rw [h0] at this
      have := M.x₁_pos
      nlinarith
    have hR : k.R.A = M.Astar := lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1)
      M.Astar_nonneg (by rw [hC, hx, M.C'_Astar])
    have := k.defOpt (by rw [h0]; norm_num)
    rw [hDp, hRp, hR] at this
    linarith
  have hρ1 : k.ρ < 1 := by
    by_contra hle
    have h0 : k.ρ = 1 := le_antisymm k.ρ_mem.2 (not_lt.mp hle)
    have hx : k.x₂ = M.x₁ := by have := k.bayes; rw [h0] at this; linarith
    have hR : k.R.A = M.Astar2 := lend_C'_inj M (le_trans M.Astar2_nonneg hRA.1)
      M.Astar2_nonneg (by rw [hC, hx, M.C'_Astar2])
    have := k.reimbOpt hρ0
    rw [hDp, hRp, hR] at this
    linarith
  have e1 := k.reimbOpt hρ0
  have e2 := k.defOpt hρ1
  rw [hDp, hRp] at e1 e2
  have hR : k.R.A = A₁ / M.δ := by
    rw [eq_div_iff hδ.ne']; linarith
  exact ⟨hρ0, hρ1, hR, by rw [← hR, hC]⟩

/-- **Review Exercise 39 (ii)** (Tirole, p. 471), corrected. After any first loan `A₁ ≥ 0`, in
every continuation equilibrium the second loan is `0` after a default and
`min(max(A₁/δ, A**), A*)` after reimbursement (it equals `A₁/δ` only when
`δA** ≤ A₁ ≤ δA*`, `review_exercise_39_ii_iff`). -/
theorem review_exercise_39_ii {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) :
    k.D.A = 0 ∧ k.R.A = min (max (A₁ / M.δ) M.Astar2) M.Astar := by
  have hδ := M.δ_pos
  have hlt := lend_Astar2_lt M
  refine ⟨(loanCont_spec k).1, ?_⟩
  have ht : A₁ = M.δ * (A₁ / M.δ) := by field_simp
  rcases le_or_gt A₁ (M.δ * M.Astar2) with h | h
  · rw [(review_exercise_39_ii_low k h).2]
    have : A₁ / M.δ ≤ M.Astar2 := by rw [div_le_iff₀ hδ]; linarith
    rw [max_eq_right this, min_eq_left hlt.le]
  rcases le_or_gt (M.δ * M.Astar) A₁ with h' | h'
  · rw [(review_exercise_39_ii_high k h').2.2]
    have : M.Astar ≤ A₁ / M.δ := by rw [le_div_iff₀ hδ]; linarith
    rw [max_eq_left (by linarith), min_eq_right this]
  · rw [(review_exercise_39_ii_mid k h h').2.2.1]
    have a1 : M.Astar2 ≤ A₁ / M.δ := by rw [le_div_iff₀ hδ]; linarith
    have a2 : A₁ / M.δ ≤ M.Astar := by rw [div_le_iff₀ hδ]; linarith
    rw [max_eq_left a1, min_eq_left a2]

/-- **Review Exercise 39 (ii)** (Tirole, p. 471): the printed "`A₂ = A₁/δ` if the first loan was
reimbursed" holds exactly for `δA** ≤ A₁ ≤ δA*`. -/
theorem review_exercise_39_ii_iff {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) :
    k.R.A = A₁ / M.δ ↔ M.δ * M.Astar2 ≤ A₁ ∧ A₁ ≤ M.δ * M.Astar := by
  have hδ := M.δ_pos
  have hlt := lend_Astar2_lt M
  rw [(review_exercise_39_ii k).2]
  constructor
  · intro h
    have h1 : M.Astar2 ≤ A₁ / M.δ := by
      rw [← h]; exact le_min (le_max_right _ _) hlt.le
    have h2 : A₁ / M.δ ≤ M.Astar := by rw [← h]; exact min_le_right _ _
    rw [le_div_iff₀ hδ] at h1
    rw [div_le_iff₀ hδ] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have a1 : M.Astar2 ≤ A₁ / M.δ := by rw [le_div_iff₀ hδ]; linarith
    have a2 : A₁ / M.δ ≤ M.Astar := by rw [div_le_iff₀ hδ]; linarith
    rw [max_eq_left a1, min_eq_left a2]

/-- **Review Exercise 39 (ii)** (Tirole, p. 471): a continuation equilibrium exists after every
first loan `A₁ ≥ 0`: second loan `A₂ = min(max(A₁/δ, A**), A*)` after reimbursement, posterior
`x₂ = C'(A₂)`, and `ρ` from Bayes' rule. -/
theorem review_exercise_39_ii_exists (M : LendModel) (A₁ : ℝ) :
    Nonempty (LoanCont M A₁) := by
  have hδ := M.δ_pos
  have hlt := lend_Astar2_lt M
  have hx1 := M.x₁_pos
  have hx1' := M.x₁_lt
  set t := A₁ / M.δ with ht
  have htA : A₁ = M.δ * t := by rw [ht]; field_simp
  set A₂ := min (max t M.Astar2) M.Astar with hA₂
  have hA₂lo : M.Astar2 ≤ A₂ := le_min (le_max_right _ _) hlt.le
  have hA₂hi : A₂ ≤ M.Astar := min_le_right _ _
  have hA₂0 : 0 ≤ A₂ := le_trans M.Astar2_nonneg hA₂lo
  set x₂ := M.C' A₂ with hx₂
  have hxlo : M.x₁ ≤ x₂ := by
    rw [← M.C'_Astar2]; exact (lend_C'_le_iff M M.Astar2_nonneg hA₂0).mpr hA₂lo
  have hxhi : x₂ ≤ 1 := by
    rw [← M.C'_Astar]; exact (lend_C'_le_iff M hA₂0 M.Astar_nonneg).mpr hA₂hi
  have hx2pos : 0 < x₂ := lt_of_lt_of_le hx1 hxlo
  have hden : 0 < x₂ * (1 - M.x₁) := mul_pos hx2pos (by linarith)
  set ρ := M.x₁ * (1 - x₂) / (x₂ * (1 - M.x₁)) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hx1.le (by linarith)) hden.le
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hden]; nlinarith
  let R : LastLoan M x₂ := lastLoanOf M hA₂0 rfl
  let D : LastLoan M 0 := lastLoanOf M le_rfl M.C'_zero
  have hRp : R.payB = A₂ := lastLoan_payB R
  have hDp : D.payB = 0 := lastLoan_payB D
  refine ⟨⟨ρ, x₂, R, D, ⟨hρ0, hρ1⟩, ?_, fun h => ?_, fun h => ?_⟩⟩
  · have h1x : (1 - M.x₁) ≠ 0 := (by linarith : (0 : ℝ) < 1 - M.x₁).ne'
    have h2x : x₂ ≠ 0 := hx2pos.ne'
    rw [hρ]; field_simp; ring
  · rw [hRp, hDp]
    have hx : x₂ < 1 := by
      by_contra hle
      have : x₂ = 1 := le_antisymm hxhi (not_lt.mp hle)
      rw [hρ, this] at h; simp at h
    have hAlt : A₂ < M.Astar := by
      by_contra hle
      have := (lend_C'_le_iff M M.Astar_nonneg hA₂0).mpr (not_lt.mp hle)
      rw [M.C'_Astar] at this; linarith
    have hm : A₂ = max t M.Astar2 := by
      rw [hA₂] at hAlt ⊢
      exact min_eq_left (le_of_lt (min_lt_iff.mp hAlt |>.resolve_right (lt_irrefl _)))
    have : t ≤ A₂ := by rw [hm]; exact le_max_left _ _
    nlinarith
  · rw [hRp, hDp]
    have hx : M.x₁ < x₂ := by
      by_contra hle
      have he : x₂ = M.x₁ := le_antisymm (not_lt.mp hle) hxlo
      have : ρ = 1 := by
        rw [hρ, he, div_self (mul_pos hx1 (by linarith)).ne']
      linarith
    have hAgt : M.Astar2 < A₂ := by
      by_contra hle
      have := (lend_C'_le_iff M hA₂0 M.Astar2_nonneg).mpr (not_lt.mp hle)
      rw [M.C'_Astar2] at this; linarith
    have hm : M.Astar2 < max t M.Astar2 := lt_of_lt_of_le hAgt (min_le_left _ _)
    have htm : max t M.Astar2 = t :=
      max_eq_left (le_of_lt ((lt_max_iff.mp hm).resolve_right (lt_irrefl _)))
    have : A₂ ≤ t := by rw [hA₂, htm]; exact min_le_left _ _
    nlinarith

/-- The lender's expected two-period payoff from first loan `A₁` followed by the continuation
equilibrium `k`. -/
def LoanCont.lenderVal {M : LendModel} {A₁ : ℝ} (k : LoanCont M A₁) : ℝ :=
  (M.x₁ + (1 - M.x₁) * k.ρ) * A₁ - M.C A₁ +
    M.δ * ((M.x₁ + (1 - M.x₁) * k.ρ) * k.R.payL + (1 - M.x₁) * (1 - k.ρ) * k.D.payL)

/-- **Review Exercise 39 (ii), the whole game** (Tirole, p. 471). A perfect Bayesian
equilibrium: the first loan `A₁ ≥ 0`, a continuation equilibrium after every first loan, and
optimality of `A₁` against every deviation. -/
structure LoanPBE (M : LendModel) where
  /-- The first loan. -/
  A₁ : ℝ
  A₁_nonneg : 0 ≤ A₁
  /-- Continuation equilibrium after every first loan. -/
  cont : ∀ a : ℝ, 0 ≤ a → LoanCont M a
  lendOpt : ∀ a (ha : 0 ≤ a), (cont a ha).lenderVal ≤ (cont A₁ A₁_nonneg).lenderVal

/-- The example `C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10`: `A* = 1`, `A** = 1/2`. -/
noncomputable def lendExample : LendModel where
  C := fun A => A ^ 2 / 2
  C' := fun A => A
  C'' := fun _ => 1
  x₁ := 1 / 2
  δ := 1 / 10
  Astar := 1
  Astar2 := 1 / 2
  C_zero := by norm_num
  C'_zero := rfl
  hasDeriv := fun A => ((hasDerivAt_pow 2 A).div_const 2).congr_deriv (by norm_num)
  hasDeriv' := fun A => hasDerivAt_id' A
  C'_pos := fun _ h => h
  C''_pos := fun _ _ => one_pos
  x₁_pos := by norm_num
  x₁_lt := by norm_num
  δ_pos := by norm_num
  δ_lt := by norm_num
  Astar_nonneg := zero_le_one
  Astar2_nonneg := by norm_num
  C'_Astar := rfl
  C'_Astar2 := rfl

/-- In `lendExample`, the lender's payoff from a first loan `a` is at most `3/20`, with equality
only at `a = 1/2`. -/
theorem lendExample_val {a : ℝ} (ha : 0 ≤ a) (k : LoanCont lendExample a) :
    k.lenderVal ≤ 3 / 20 ∧ (k.lenderVal = 3 / 20 → a = 1 / 2) := by
  obtain ⟨hD, _, _, hC, hRA, hx₂, _, _⟩ := loanCont_spec k
  have hRL : k.R.payL = k.x₂ * k.R.A - k.R.A ^ 2 / 2 := lastLoan_payL k.R
  have hDL : k.D.payL = 0 := by
    rw [lastLoan_payL, hD]; change (0 : ℝ) * 0 - 0 ^ 2 / 2 = 0; norm_num
  have hρ := k.ρ_mem
  have hval : k.lenderVal = (1 / 2 + (1 - 1 / 2) * k.ρ) * a - a ^ 2 / 2 +
      1 / 10 * ((1 / 2 + (1 - 1 / 2) * k.ρ) * k.R.payL + (1 - 1 / 2) * (1 - k.ρ) * 0) := by
    rw [← hDL]; rfl
  rcases le_or_gt (1 / 10) a with h | h
  · have hh := review_exercise_39_ii_high k (by change (1 : ℝ) / 10 * 1 ≤ a; linarith)
    have e1 : k.R.payL = 1 / 2 := by
      rw [hRL, hh.2.2, hh.2.1]; change (1 : ℝ) * 1 - 1 ^ 2 / 2 = 1 / 2; norm_num
    rw [hval, e1, hh.1]
    constructor
    · nlinarith [sq_nonneg (a - 1 / 2)]
    · intro he
      have : (a - 1 / 2) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
  · have hR0 : 0 ≤ k.R.A := le_trans lendExample.Astar2_nonneg hRA.1
    have hpay : k.R.payL ≤ 1 / 2 := by
      rw [hRL]; nlinarith [sq_nonneg (k.R.A - 1), hx₂.2]
    have hP0 : 0 ≤ 1 / 2 + (1 - 1 / 2) * k.ρ := by nlinarith [hρ.1]
    have hP1 : 1 / 2 + (1 - 1 / 2) * k.ρ ≤ 1 := by nlinarith [hρ.2]
    have hPR : (1 / 2 + (1 - 1 / 2) * k.ρ) * k.R.payL ≤ 1 / 2 := by
      nlinarith [mul_nonneg hP0 (by linarith : (0 : ℝ) ≤ 1 / 2 - k.R.payL)]
    have hPa : (1 / 2 + (1 - 1 / 2) * k.ρ) * a ≤ a := by nlinarith
    have hlt : k.lenderVal < 3 / 20 := by
      rw [hval]; nlinarith [sq_nonneg a]
    exact ⟨hlt.le, fun he => absurd he hlt.ne⟩

/-- **Review Exercise 39 (ii)**: the printed claim fails on the equilibrium path (Tirole,
p. 471). In `lendExample` (`C(A) = A²/2`, `x₁ = 1/2`, `δ = 1/10`) a PBE exists, and in every
PBE the first loan is `A₁ = 1/2 > δA*`, reimbursed with probability `1/2` (by the honest type
only), and the second loan after reimbursement is `A* = 1 ≠ A₁/δ = 5`. -/
theorem review_exercise_39_ii_false :
    Nonempty (LoanPBE lendExample) ∧ ∀ E : LoanPBE lendExample,
      E.A₁ = 1 / 2 ∧ (E.cont E.A₁ E.A₁_nonneg).ρ = 0 ∧ (E.cont E.A₁ E.A₁_nonneg).R.A = 1 ∧
      (E.cont E.A₁ E.A₁_nonneg).R.A ≠ E.A₁ / lendExample.δ := by
  have hcont : ∀ a : ℝ, 0 ≤ a → LoanCont lendExample a :=
    fun a _ => Classical.choice (review_exercise_39_ii_exists lendExample a)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hval : ∀ k : LoanCont lendExample (1 / 2), k.lenderVal = 3 / 20 := by
    intro k
    have hh := review_exercise_39_ii_high k (by change (1 : ℝ) / 10 * 1 ≤ 1 / 2; norm_num)
    obtain ⟨hD, _⟩ := loanCont_spec k
    have hRL : k.R.payL = k.x₂ * k.R.A - k.R.A ^ 2 / 2 := lastLoan_payL k.R
    have hDL : k.D.payL = 0 := by
      rw [lastLoan_payL, hD]; change (0 : ℝ) * 0 - 0 ^ 2 / 2 = 0; norm_num
    have e1 : k.R.payL = 1 / 2 := by
      rw [hRL, hh.2.2, hh.2.1]; change (1 : ℝ) * 1 - 1 ^ 2 / 2 = 1 / 2; norm_num
    unfold LoanCont.lenderVal
    rw [e1, hDL, hh.1]
    change (1 / 2 + (1 - 1 / 2) * 0) * (1 / 2) - (1 / 2) ^ 2 / 2 +
      1 / 10 * ((1 / 2 + (1 - 1 / 2) * 0) * (1 / 2) + (1 - 1 / 2) * (1 - 0) * 0)
        = (3 : ℝ) / 20
    norm_num
  refine ⟨⟨⟨1 / 2, hhalf, hcont, fun a ha => ?_⟩⟩, fun E => ?_⟩
  · rw [hval]; exact (lendExample_val ha _).1
  · have hge := E.lendOpt (1 / 2) hhalf
    rw [hval] at hge
    have hle := (lendExample_val E.A₁_nonneg (E.cont E.A₁ E.A₁_nonneg)).1
    have hA : E.A₁ = 1 / 2 :=
      (lendExample_val E.A₁_nonneg (E.cont E.A₁ E.A₁_nonneg)).2 (le_antisymm hle hge)
    have hh := review_exercise_39_ii_high (E.cont E.A₁ E.A₁_nonneg)
      (by rw [hA]; change (1 : ℝ) / 10 * 1 ≤ 1 / 2; norm_num)
    refine ⟨hA, hh.1, hh.2.2, ?_⟩
    rw [hh.2.2, hA]
    change (1 : ℝ) ≠ 1 / 2 / (1 / 10)
    norm_num

/-- **Review Exercise 39 (ii)** (Tirole, p. 471): a counterexample to the printed claim in a
subgame: in `lendExample`, after the first loan `A₁ = 0 ≤ δA**` the second loan after
reimbursement is `A** = 1/2`, not `A₁/δ = 0`. -/
theorem review_exercise_39_ii_false_subgame :
    Nonempty (LoanCont lendExample 0) ∧
      ∀ k : LoanCont lendExample 0, k.R.A = 1 / 2 ∧ k.R.A ≠ 0 / lendExample.δ := by
  refine ⟨review_exercise_39_ii_exists lendExample 0, fun k => ?_⟩
  have h := (review_exercise_39_ii_low k (by change (0 : ℝ) ≤ 1 / 10 * (1 / 2); norm_num)).2
  refine ⟨h, ?_⟩
  rw [h, zero_div]; exact (lend_Astar2_pos lendExample).ne'

/-! ### Decreasing stakes: the two-market chain store -/

theorem csGain_zero (p : ℝ) : csGain p 0 = 1 - 2 * p := by unfold csGain; ring

/-- **Review Exercise 39, decreasing stakes, last period** (Tirole, p. 471). The Figure 11.12
game in a market of scale `m` (all payoffs multiplied by `m`) in the last period, posterior
`p` that the incumbent always preys: entry probability `e`, the sane incumbent's predation
probability `y`, the entrant's optimality (gain `m·csGain p y`) and the sane incumbent's
(predation `−m`, acquiescence `0`). -/
structure CSLast (m p : ℝ) where
  /-- Entry probability. -/
  e : ℝ
  /-- The sane incumbent's predation probability. -/
  y : ℝ
  he : e ∈ Set.Icc (0 : ℝ) 1
  hy : y ∈ Set.Icc (0 : ℝ) 1
  entPos : 0 < e → 0 ≤ m * csGain p y
  entLt : e < 1 → m * csGain p y ≤ 0
  softPos : 0 < y → 0 ≤ -m
  softLt : y < 1 → -m ≤ 0

/-- The sane incumbent's payoff in the market (`3m/4` if no entry). -/
noncomputable def CSLast.softVal {m p : ℝ} (s : CSLast m p) : ℝ :=
  s.e * (s.y * (-m)) + (1 - s.e) * (3 / 4 * m)

/-- The entrant's expected payoff in the market. -/
def CSLast.entVal {m p : ℝ} (s : CSLast m p) : ℝ := s.e * (m * csGain p s.y)

theorem csLast_y {m p : ℝ} (hm : 0 < m) (s : CSLast m p) : s.y = 0 := by
  by_contra h
  have := s.softPos (lt_of_le_of_ne s.hy.1 (Ne.symm h))
  linarith

theorem csLast_e_one {m p : ℝ} (hm : 0 < m) (hp : p < 1 / 2) (s : CSLast m p) : s.e = 1 := by
  by_contra h
  have := s.entLt (lt_of_le_of_ne s.he.2 h)
  rw [csLast_y hm s, csGain_zero] at this
  nlinarith

theorem csLast_e_zero {m p : ℝ} (hm : 0 < m) (hp : 1 / 2 < p) (s : CSLast m p) : s.e = 0 := by
  by_contra h
  have := s.entPos (lt_of_le_of_ne s.he.1 (Ne.symm h))
  rw [csLast_y hm s, csGain_zero] at this
  nlinarith

theorem csLast_softVal {m p : ℝ} (hm : 0 < m) (s : CSLast m p) :
    s.softVal = (1 - s.e) * (3 / 4 * m) := by
  rw [CSLast.softVal, csLast_y hm s]; ring

/-- In the last period the entrant gets `m·max(0, 1 − 2p)`. -/
theorem csLast_entVal {m p : ℝ} (hm : 0 < m) (s : CSLast m p) :
    s.entVal = m * max 0 (1 - 2 * p) := by
  rw [CSLast.entVal, csLast_y hm s, csGain_zero]
  rcases lt_trichotomy (1 - 2 * p) 0 with h | h | h
  · rw [csLast_e_zero hm (by linarith) s, max_eq_left h.le]; ring
  · rw [h]; simp
  · rw [csLast_e_one hm (by linarith) s, max_eq_right h.le]; ring

/-- **Exercise 11.12 reused** (Tirole, pp. 440, 471): the sane incumbent's equilibrium payoffs in
a last market of scale `m > 0` are `m` times those of Exercise 11.12's one-market stage,
`csVals 1 p`. -/
theorem csLast_bridge {m p v : ℝ} (hm : 0 < m) :
    (∃ s : CSLast m p, s.softVal = v) ↔ ∃ w ∈ csVals 1 p, v = m * w := by
  constructor
  · rintro ⟨s, rfl⟩
    have hy := csLast_y hm s
    have hg : 0 < s.e → 0 ≤ csGain p 0 := fun h => by
      have := s.entPos h; rw [hy] at this; exact nonneg_of_mul_nonneg_right
        (by linarith) hm
    have hg' : s.e < 1 → csGain p 0 ≤ 0 := fun h => by
      have := s.entLt h; rw [hy] at this; exact nonpos_of_mul_nonpos_right this hm
    refine ⟨(1 - s.e) * (3 / 4), mem_csVals_of s.e 0 1 0 0 0 s.he (by norm_num) (by norm_num)
      (by ring) rfl rfl rfl hg hg' (fun h => absurd h (lt_irrefl 0)) (fun _ => by norm_num)
      (by ring), ?_⟩
    rw [csLast_softVal hm]; ring
  · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
    have hP : t.wP = 0 := Set.mem_singleton_iff.mp t.memP
    have hA : t.wA = 0 := Set.mem_singleton_iff.mp t.memA
    have hO : t.wO = 0 := Set.mem_singleton_iff.mp t.memO
    have hy : t.y = 0 := by
      by_contra h
      have := t.softPos (lt_of_le_of_ne t.hy.1 (Ne.symm h))
      rw [hP, hA] at this; linarith
    refine ⟨⟨t.e, t.y, t.he, t.hy, fun h => mul_nonneg hm.le (t.entPos h),
      fun h => mul_nonpos_of_nonneg_of_nonpos hm.le (t.entLt h),
      fun h => absurd h (by rw [hy]; exact lt_irrefl 0), fun _ => by linarith⟩, ?_⟩
    simp only [CSLast.softVal, CSStage.value, hP, hA, hO, hy]
    ring

/-- A last-market equilibrium in which the sane incumbent acquiesces and the entrant enters
with probability `e`. -/
def csLastOf (m p e : ℝ) (hm : 0 < m) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (h1 : 0 < e → 0 ≤ 1 - 2 * p) (h2 : e < 1 → 1 - 2 * p ≤ 0) : CSLast m p where
  e := e
  y := 0
  he := he
  hy := ⟨le_rfl, zero_le_one⟩
  entPos := fun h => by rw [csGain_zero]; exact mul_nonneg hm.le (h1 h)
  entLt := fun h => by rw [csGain_zero]; exact mul_nonpos_of_nonneg_of_nonpos hm.le (h2 h)
  softPos := fun h => absurd h (lt_irrefl 0)
  softLt := fun _ => by linarith

/-- **Review Exercise 39, decreasing stakes, first period** (Tirole, p. 471). The entrant has
entered a market of scale `m` in period 1; the other market (scale `m'`) is played in period 2.
The sane incumbent preys with probability `y`; the posterior after predation is `q` (Bayes);
after acquiescence it is `0`; the period-2 plays `sP`, `sA` are last-market equilibria; the
sane incumbent compares `−m` plus its period-2 payoff after predation with `0` plus that after
acquiescence. -/
structure CSFirst (m m' x : ℝ) where
  /-- The sane incumbent's predation probability. -/
  y : ℝ
  /-- Posterior after predation. -/
  q : ℝ
  hy : y ∈ Set.Icc (0 : ℝ) 1
  hq : q ∈ Set.Icc (0 : ℝ) 1
  bayes : q * (x + (1 - x) * y) = x
  /-- Period 2 after predation. -/
  sP : CSLast m' q
  /-- Period 2 after acquiescence. -/
  sA : CSLast m' 0
  softPos : 0 < y → sA.softVal ≤ -m + sP.softVal
  softLt : y < 1 → -m + sP.softVal ≤ sA.softVal

/-- The entrant's total expected payoff when it enters the market of scale `m` first. -/
def CSFirst.entVal {m m' x : ℝ} (s : CSFirst m m' x) : ℝ :=
  m * csGain x s.y + (x + (1 - x) * s.y) * s.sP.entVal + (1 - x) * (1 - s.y) * s.sA.entVal

/-- **Review Exercise 39 (iii), big market first** (Tirole, p. 471). The sane incumbent
acquiesces in the big market (preying costs `2` and protects at most `3/4`), the entrant then
enters the small market for sure after acquiescence and (if `x > 0`) stays out after
predation; its total payoff is `3 − 5x`. -/
theorem csFirst_big {x : ℝ} (s : CSFirst 2 1 x) :
    s.y = 0 ∧ s.sA.e = 1 ∧ (0 < x → s.q = 1 ∧ s.sP.e = 0) ∧ s.entVal = 3 - 5 * x := by
  have hAe : s.sA.e = 1 := csLast_e_one one_pos (by norm_num) s.sA
  have hAv : s.sA.softVal = 0 := by rw [csLast_softVal one_pos, hAe]; ring
  have hPv : s.sP.softVal ≤ 3 / 4 := by
    rw [csLast_softVal one_pos]; nlinarith [s.sP.he.1]
  have hy : s.y = 0 := by
    by_contra h
    have := s.softPos (lt_of_le_of_ne s.hy.1 (Ne.symm h))
    linarith
  have hq : x ≠ 0 → s.q = 1 := fun hx => by
    have := s.bayes; rw [hy] at this
    have h2 : (s.q - 1) * x = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h hx
  have hPe : x ≠ 0 → s.sP.e = 0 := fun hx =>
    csLast_e_zero one_pos (by rw [hq hx]; norm_num) s.sP
  refine ⟨hy, hAe, fun hx => ⟨hq hx.ne', hPe hx.ne'⟩, ?_⟩
  have hAent : s.sA.entVal = 1 := by rw [csLast_entVal one_pos]; norm_num
  have hPent : x * s.sP.entVal = 0 := by
    rcases eq_or_ne x 0 with h | h
    · subst h; exact zero_mul _
    · rw [csLast_entVal one_pos, hq h]; norm_num
  rw [CSFirst.entVal, hy, csGain_zero, hAent]
  linarith

/-- **Review Exercise 39 (iii), small market first** (Tirole, p. 471). For `0 < x < 1/2` the sane
incumbent preys with probability `x/(1 − x)` in the small market to raise the posterior to
`1/2`, the entrant then enters the big market with probability `1/3`, and the entrant's total
payoff is `3 − 8x`. -/
theorem csFirst_small {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) (s : CSFirst 1 2 x) :
    s.q = 1 / 2 ∧ s.y = x / (1 - x) ∧ s.sP.e = 1 / 3 ∧ s.entVal = 3 - 8 * x := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hAe : s.sA.e = 1 := csLast_e_one h2 (by norm_num) s.sA
  have hAv : s.sA.softVal = 0 := by rw [csLast_softVal h2, hAe]; ring
  have hPv : s.sP.softVal = (1 - s.sP.e) * (3 / 2) := by rw [csLast_softVal h2]; ring
  have hy0 : 0 < s.y := by
    by_contra h
    have hy : s.y = 0 := le_antisymm (not_lt.mp h) s.hy.1
    have hq : s.q = 1 := by
      have := s.bayes; rw [hy] at this
      have h3 : (s.q - 1) * x = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    have he := csLast_e_zero h2 (by rw [hq]; norm_num) s.sP
    have := s.softLt (by rw [hy]; norm_num)
    rw [hAv, hPv, he] at this; linarith
  have hy1 : s.y < 1 := by
    by_contra h
    have hy : s.y = 1 := le_antisymm s.hy.2 (not_lt.mp h)
    have hq : s.q = x := by have := s.bayes; rw [hy] at this; linarith
    have he := csLast_e_one h2 (by rw [hq]; exact hx) s.sP
    have := s.softPos (by rw [hy]; norm_num)
    rw [hAv, hPv, he] at this; linarith
  have a1 := s.softPos hy0
  have a2 := s.softLt hy1
  rw [hAv, hPv] at a1 a2
  have he : s.sP.e = 1 / 3 := by linarith
  have hyP := csLast_y h2 s.sP
  have g1 := s.sP.entPos (by rw [he]; norm_num)
  have g2 := s.sP.entLt (by rw [he]; norm_num)
  rw [hyP, csGain_zero] at g1 g2
  have hq : s.q = 1 / 2 := by linarith
  have hP : x + (1 - x) * s.y = 2 * x := by
    have := s.bayes; rw [hq] at this; linarith
  have hyv : s.y = x / (1 - x) := by
    rw [eq_div_iff (by linarith)]; linarith
  refine ⟨hq, hyv, he, ?_⟩
  have hAent : s.sA.entVal = 2 := by rw [csLast_entVal h2]; norm_num
  have hPent : s.sP.entVal = 0 := by rw [csLast_entVal h2, hq]; norm_num
  rw [CSFirst.entVal, hAent, hPent]
  unfold csGain
  linear_combination (-4) * hP

/-- **Review Exercise 39, decreasing stakes** (Tirole, p. 471). A perfect Bayesian equilibrium
of the two-period, two-market chain store with prior `x` that the incumbent always preys: in
period 1 the entrant enters the big market (probability `pB`), the small one (`pS`) or neither
(`pO`); `big`, `small` are the continuation equilibria after entering the big / small market;
after staying out, in period 2 the entrant picks the big market with probability `r`
(`outB`, `outS` the play there); each choice is optimal given the continuation payoffs. -/
structure CSChain (x : ℝ) where
  /-- Probability of entering the big market in period 1. -/
  pB : ℝ
  /-- Probability of entering the small market in period 1. -/
  pS : ℝ
  /-- Probability of entering no market in period 1. -/
  pO : ℝ
  /-- After staying out, probability of choosing the big market in period 2. -/
  r : ℝ
  pB_nonneg : 0 ≤ pB
  pS_nonneg : 0 ≤ pS
  pO_nonneg : 0 ≤ pO
  sum_one : pB + pS + pO = 1
  hr : r ∈ Set.Icc (0 : ℝ) 1
  /-- Big market first. -/
  big : CSFirst 2 1 x
  /-- Small market first. -/
  small : CSFirst 1 2 x
  /-- Big market in period 2 after staying out. -/
  outB : CSLast 2 x
  /-- Small market in period 2 after staying out. -/
  outS : CSLast 1 x
  rPos : 0 < r → outS.entVal ≤ outB.entVal
  rLt : r < 1 → outB.entVal ≤ outS.entVal
  optB : 0 < pB → small.entVal ≤ big.entVal ∧
    r * outB.entVal + (1 - r) * outS.entVal ≤ big.entVal
  optS : 0 < pS → big.entVal ≤ small.entVal ∧
    r * outB.entVal + (1 - r) * outS.entVal ≤ small.entVal
  optO : 0 < pO → big.entVal ≤ r * outB.entVal + (1 - r) * outS.entVal ∧
    small.entVal ≤ r * outB.entVal + (1 - r) * outS.entVal

/-- **Review Exercise 39 (iii)** (Tirole, p. 471): the entrant's continuation values for
`0 < x < 1/2`: big market first `3 − 5x`, small market first `3 − 8x`, staying out (then the
big market) `2(1 − 2x)`. -/
theorem review_exercise_39_iii_values {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) (E : CSChain x) :
    E.big.entVal = 3 - 5 * x ∧ E.small.entVal = 3 - 8 * x ∧ E.r = 1 ∧
      E.r * E.outB.entVal + (1 - E.r) * E.outS.entVal = 2 * (1 - 2 * x) := by
  have hB : E.outB.entVal = 2 * (1 - 2 * x) := by
    rw [csLast_entVal (by norm_num), max_eq_right (by linarith)]
  have hS : E.outS.entVal = 1 - 2 * x := by
    rw [csLast_entVal one_pos, max_eq_right (by linarith)]; ring
  have hr : E.r = 1 := by
    by_contra h
    have := E.rLt (lt_of_le_of_ne E.hr.2 h)
    rw [hB, hS] at this; linarith
  refine ⟨(csFirst_big E.big).2.2.2, (csFirst_small hx0 hx E.small).2.2.2, hr, ?_⟩
  rw [hr, hB]; ring

/-- **Review Exercise 39 (iii)** (Tirole, p. 471). With `0 < x₁ < 1/2`, in every PBE the entrant
enters the big market in the first period (`pB = 1`); the sane incumbent acquiesces there; in
the second period the entrant enters the small market for sure after acquiescence and stays
out after predation (which reveals the incumbent that always preys). -/
theorem review_exercise_39_iii {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) (E : CSChain x) :
    E.pB = 1 ∧ E.big.y = 0 ∧ E.big.sA.e = 1 ∧ E.big.sP.e = 0 := by
  obtain ⟨hb, hs, _, ho⟩ := review_exercise_39_iii_values hx0 hx E
  have hS : E.pS = 0 := by
    by_contra h
    have := (E.optS (lt_of_le_of_ne E.pS_nonneg (Ne.symm h))).1
    rw [hb, hs] at this; linarith
  have hO : E.pO = 0 := by
    by_contra h
    have := (E.optO (lt_of_le_of_ne E.pO_nonneg (Ne.symm h))).1
    rw [hb, ho] at this; linarith
  obtain ⟨hy, hA, hP, _⟩ := csFirst_big E.big
  refine ⟨by linarith [E.sum_one], hy, hA, (hP hx0).2⟩

/-- **Review Exercise 39 (iii)** (Tirole, p. 471): for `0 < x < 1/2` a PBE exists (big market
first; small-market-first continuation with predation probability `x/(1 − x)` and big-market
entry probability `1/3`). -/
theorem review_exercise_39_iii_exists {x : ℝ} (hx0 : 0 < x) (hx : x < 1 / 2) :
    Nonempty (CSChain x) := by
  have hx1 : 0 < 1 - x := by linarith
  let bP : CSLast 1 1 := csLastOf 1 1 0 one_pos ⟨le_rfl, zero_le_one⟩
    (fun h => absurd h (lt_irrefl 0)) (fun _ => by norm_num)
  let bA : CSLast 1 0 := csLastOf 1 0 1 one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hbP : bP.softVal = 3 / 4 := by
    change 0 * (0 * (-1)) + (1 - 0) * (3 / 4 * 1) = (3 : ℝ) / 4; norm_num
  have hbA : bA.softVal = 0 := by
    change 1 * (0 * (-1)) + (1 - 1) * (3 / 4 * 1) = (0 : ℝ); norm_num
  let big : CSFirst 2 1 x := ⟨0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by ring, bP, bA,
    fun h => absurd h (lt_irrefl 0), fun _ => by rw [hbP, hbA]; norm_num⟩
  let sP : CSLast 2 (1 / 2) := csLastOf 2 (1 / 2) (1 / 3) (by norm_num) ⟨by norm_num, by norm_num⟩
    (fun _ => by norm_num) (fun _ => by norm_num)
  let sA : CSLast 2 0 := csLastOf 2 0 1 (by norm_num) ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hsP : sP.softVal = 1 := by
    change 1 / 3 * (0 * (-2)) + (1 - 1 / 3) * (3 / 4 * 2) = (1 : ℝ); norm_num
  have hsA : sA.softVal = 0 := by
    change 1 * (0 * (-2)) + (1 - 1) * (3 / 4 * 2) = (0 : ℝ); norm_num
  have hyv : x / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx0.le hx1.le, by rw [div_le_one hx1]; linarith⟩
  let small : CSFirst 1 2 x := ⟨x / (1 - x), 1 / 2, hyv, ⟨by norm_num, by norm_num⟩,
    by field_simp; ring, sP, sA,
    fun _ => by rw [hsP, hsA]; norm_num, fun _ => by rw [hsP, hsA]; norm_num⟩
  let oB : CSLast 2 x := csLastOf 2 x 1 (by norm_num) ⟨zero_le_one, le_rfl⟩
    (fun _ => by linarith) (fun h => absurd h (lt_irrefl 1))
  let oS : CSLast 1 x := csLastOf 1 x 1 one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => by linarith) (fun h => absurd h (lt_irrefl 1))
  have hb : big.entVal = 3 - 5 * x := (csFirst_big big).2.2.2
  have hs : small.entVal = 3 - 8 * x := (csFirst_small hx0 hx small).2.2.2
  have hoB : oB.entVal = 2 * (1 - 2 * x) := by
    rw [csLast_entVal (by norm_num), max_eq_right (by linarith)]
  have hoS : oS.entVal = 1 - 2 * x := by
    rw [csLast_entVal one_pos, max_eq_right (by linarith)]; ring
  exact ⟨⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, by norm_num, ⟨zero_le_one, le_rfl⟩,
    big, small, oB, oS, fun _ => by rw [hoB, hoS]; linarith,
    fun h => absurd h (lt_irrefl 1),
    fun _ => ⟨by rw [hb, hs]; linarith, by rw [hb, hoB, hoS]; linarith⟩,
    fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩⟩

/-- **Review Exercise 39 (iii)**, the boundary `x₁ = 0` (Tirole, p. 471): the printed condition
`x₁ < 1/2` allows `x₁ = 0`, where both orders give the entrant `3`, and a PBE exists in which
the entrant enters the small market first. -/
theorem review_exercise_39_iii_zero : ∃ E : CSChain 0, E.pS = 1 := by
  let bP : CSLast 1 1 := csLastOf 1 1 0 one_pos ⟨le_rfl, zero_le_one⟩
    (fun h => absurd h (lt_irrefl 0)) (fun _ => by norm_num)
  let bA : CSLast 1 0 := csLastOf 1 0 1 one_pos ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hbP : bP.softVal = 3 / 4 := by
    change 0 * (0 * (-1)) + (1 - 0) * (3 / 4 * 1) = (3 : ℝ) / 4; norm_num
  have hbA : bA.softVal = 0 := by
    change 1 * (0 * (-1)) + (1 - 1) * (3 / 4 * 1) = (0 : ℝ); norm_num
  let big : CSFirst 2 1 0 := ⟨0, 1, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by ring, bP, bA,
    fun h => absurd h (lt_irrefl 0), fun _ => by rw [hbP, hbA]; norm_num⟩
  let sP : CSLast 2 0 := csLastOf 2 0 1 (by norm_num) ⟨zero_le_one, le_rfl⟩
    (fun _ => by norm_num) (fun h => absurd h (lt_irrefl 1))
  have hsP : sP.softVal = 0 := by
    change 1 * (0 * (-2)) + (1 - 1) * (3 / 4 * 2) = (0 : ℝ); norm_num
  let small : CSFirst 1 2 0 := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by ring,
    sP, sP, fun h => absurd h (lt_irrefl 0), fun _ => by rw [hsP]; norm_num⟩
  let oB : CSLast 2 0 := sP
  let oS : CSLast 1 0 := bA
  have hb : big.entVal = 3 := by rw [(csFirst_big big).2.2.2]; norm_num
  have hs : small.entVal = 3 := by
    change 1 * csGain 0 0 + (0 + (1 - 0) * 0) * sP.entVal + (1 - 0) * (1 - 0) * sP.entVal = 3
    rw [csLast_entVal (by norm_num), csGain_zero]; norm_num
  have hoB : oB.entVal = 2 := by
    change sP.entVal = 2
    rw [csLast_entVal (by norm_num)]; norm_num
  have hoS : oS.entVal = 1 := by
    change bA.entVal = 1
    rw [csLast_entVal one_pos]; norm_num
  exact ⟨⟨0, 1, 0, 1, le_rfl, zero_le_one, le_rfl, by norm_num, ⟨zero_le_one, le_rfl⟩,
    big, small, oB, oS, fun _ => by rw [hoB, hoS]; norm_num,
    fun h => absurd h (lt_irrefl 1),
    fun h => absurd h (lt_irrefl 0),
    fun _ => ⟨by rw [hb, hs], by rw [hs, hoB, hoS]; norm_num⟩,
    fun h => absurd h (lt_irrefl 0)⟩, rfl⟩

end TIO.GameTheoryManual
