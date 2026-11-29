/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOMonopoly.Pricing
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recycling

Tirole, §1.5.1, pp. 79-80.

A monopolist produces primary aluminium at unit cost `c`; a competitive industry recycles the
fraction `x(p)` of last period's total output when the price is `p`. The period-`t` profit is
`πₜ = [P(qₜ) − c](qₜ − xₜqₜ₋₁)` with `q₀ = 0`, and the monopolist maximises `∑ₜ δᵗπₜ`.

* `claim_1_5_1_a`: if marginal recycling cost `C'` is strictly increasing, the recycled fraction
  `x(p)` defined by `p = C'(x(p))` is strictly increasing.
* `recycling_deviation`: two paths differing only at one date differ in discounted profit by the
  two affected terms; so an optimal path is optimal against one-date deviations.
* `eq_1_7`: in an optimal stationary state, `(p − c)(1 − δx − x'P'q) = −P'(1 − x)q` (1.7), the
  "exercise for the reader" of p. 80.
* `claim_1_5_1_b`, `claim_1_5_1_c`: then `p > c`, and the Lerner index
  `(p − c)/p = (1/ε)(1 − x)/(1 − δx − x'P'q)` is below `1/ε`.
-/

namespace TIO.Monopoly

open Set

/-- **Claim** (Tirole, §1.5.1, p. 79). With a strictly increasing marginal recycling cost `C'`,
the competitive recycled fraction `x(p)`, defined by `p = C'(x(p))`, is a strictly increasing
function of the price. -/
theorem claim_1_5_1_a {C' x : ℝ → ℝ} (hC' : StrictMono C') (hx : ∀ p, C' (x p) = p) :
    StrictMono x := by
  intro p p' hpp'
  by_contra h
  push Not at h
  have := hC'.monotone h
  rw [hx, hx] at this
  linarith

/-- The recycling-period profit `[P(q) − c](q − x(P(q)) q₋)`, with `q₋` last period's output. -/
def recyclingProfit (P x : ℝ → ℝ) (c qprev q : ℝ) : ℝ := (P q - c) * (q - x (P q) * qprev)

/-- The discounted profit stream of a path `q` (with `q 0 = 0`): the term for date `n + 1` is
`δ^{n+1} π(qₙ, qₙ₊₁)`. -/
def recyclingTerm (P x : ℝ → ℝ) (c δ : ℝ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  δ ^ (n + 1) * recyclingProfit P x c (q n) (q (n + 1))

/-- The present discounted value `Π = ∑_{t ≥ 1} δᵗπₜ` (Tirole, p. 80). -/
noncomputable def recyclingValue (P x : ℝ → ℝ) (c δ : ℝ) (q : ℕ → ℝ) : ℝ :=
  ∑' n, recyclingTerm P x c δ q n

/-- A path is optimal: it starts from `q₀ = 0`, its profit stream is summable, and no other such
path does better. -/
def IsOptimalRecyclingPath (P x : ℝ → ℝ) (c δ : ℝ) (q : ℕ → ℝ) : Prop :=
  q 0 = 0 ∧ Summable (recyclingTerm P x c δ q) ∧
    ∀ q' : ℕ → ℝ, q' 0 = 0 → Summable (recyclingTerm P x c δ q') →
      recyclingValue P x c δ q' ≤ recyclingValue P x c δ q

/-- Changing the output at a single date `m + 1` changes the discounted profit by the two
affected terms. -/
theorem recycling_deviation {P x : ℝ → ℝ} {c δ : ℝ} {q : ℕ → ℝ} (m : ℕ) (y : ℝ)
    (hs : Summable (recyclingTerm P x c δ q)) :
    Summable (recyclingTerm P x c δ (Function.update q (m + 1) y)) ∧
      recyclingValue P x c δ (Function.update q (m + 1) y) - recyclingValue P x c δ q =
        δ ^ (m + 1) * (recyclingProfit P x c (q m) y - recyclingProfit P x c (q m) (q (m + 1))) +
        δ ^ (m + 2) * (recyclingProfit P x c y (q (m + 2)) -
          recyclingProfit P x c (q (m + 1)) (q (m + 2))) := by
  set q' := Function.update q (m + 1) y
  set d : ℕ → ℝ := fun n => recyclingTerm P x c δ q' n - recyclingTerm P x c δ q n with hd
  have hzero : ∀ n ∉ ({m, m + 1} : Finset ℕ), d n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp only [hd, recyclingTerm, q']
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    ring
  have hds : Summable d := summable_of_ne_finset_zero hzero
  have hs' : Summable (recyclingTerm P x c δ q') := by
    have := hds.add hs
    refine this.congr (fun n => ?_)
    simp [hd]
  refine ⟨hs', ?_⟩
  unfold recyclingValue
  rw [← hs'.tsum_sub hs, tsum_eq_sum hzero, Finset.sum_pair (by omega)]
  simp only [hd, recyclingTerm, q', Function.update_self,
    Function.update_of_ne (show m ≠ m + 1 by omega),
    Function.update_of_ne (show m + 2 ≠ m + 1 by omega)]
  ring

/-- An optimal path is optimal against a deviation at any single date `m + 1`:
`π(qₘ, y) + δπ(y, qₘ₊₂) ≤ π(qₘ, qₘ₊₁) + δπ(qₘ₊₁, qₘ₊₂)` (for `δ > 0`). -/
theorem recycling_one_date {P x : ℝ → ℝ} {c δ : ℝ} {q : ℕ → ℝ} (hδ : 0 < δ)
    (hq : IsOptimalRecyclingPath P x c δ q) (m : ℕ) (y : ℝ) :
    recyclingProfit P x c (q m) y + δ * recyclingProfit P x c y (q (m + 2)) ≤
      recyclingProfit P x c (q m) (q (m + 1)) +
        δ * recyclingProfit P x c (q (m + 1)) (q (m + 2)) := by
  obtain ⟨hs', heq⟩ := recycling_deviation (P := P) (x := x) (c := c) m y hq.2.1
  have h0 : Function.update q (m + 1) y 0 = 0 := by
    rw [Function.update_of_ne (by omega)]; exact hq.1
  have hle := hq.2.2 _ h0 hs'
  have hpos : 0 < δ ^ (m + 1) := pow_pos hδ _
  have : δ ^ (m + 1) * ((recyclingProfit P x c (q m) y + δ * recyclingProfit P x c y (q (m + 2)))
      - (recyclingProfit P x c (q m) (q (m + 1)) +
        δ * recyclingProfit P x c (q (m + 1)) (q (m + 2)))) ≤ 0 := by
    have e : δ ^ (m + 2) = δ ^ (m + 1) * δ := pow_succ δ (m + 1)
    rw [e] at heq
    nlinarith
  have := (mul_nonpos_iff.1 this)
  rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-- The stationary path with output `q̄` from date 1 on. -/
def stationaryPath (qbar : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else qbar

/-- An instance of `IsOptimalRecyclingPath`: without recycling (`x ≡ 0`), demand `P(q) = 1 − q`
and zero cost, the stationary path at the static monopoly output `1/2` is optimal
(`0 ≤ δ < 1`). -/
theorem isOptimalRecyclingPath_instance {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    IsOptimalRecyclingPath (fun q => 1 - q) (fun _ => 0) 0 δ (stationaryPath (1 / 2)) := by
  have hgeo : Summable (fun n : ℕ => δ ^ (n + 1) * (1 / 4 : ℝ)) := by
    have := (summable_geometric_of_lt_one hδ0 hδ).mul_left (δ * (1 / 4))
    refine this.congr (fun n => ?_)
    ring
  have hterm : ∀ n, recyclingTerm (fun q => 1 - q) (fun _ => 0) 0 δ (stationaryPath (1 / 2)) n =
      δ ^ (n + 1) * (1 / 4) := by
    intro n
    simp only [recyclingTerm, recyclingProfit, stationaryPath, show n + 1 ≠ 0 by omega,
      ↓reduceIte]
    ring
  have hs : Summable (recyclingTerm (fun q => 1 - q) (fun _ => 0) 0 δ (stationaryPath (1 / 2))) :=
    hgeo.congr (fun n => (hterm n).symm)
  refine ⟨by simp [stationaryPath], hs, fun q' _ hs' => ?_⟩
  unfold recyclingValue
  apply hs'.tsum_le_tsum _ hs
  intro n
  rw [hterm n]
  simp only [recyclingTerm, recyclingProfit, zero_mul, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ0 _)
  nlinarith [sq_nonneg (q' (n + 1) - 1 / 2)]

/-- **Equation (1.7)** (Tirole, §1.5.1, p. 80; left as an exercise for the reader). If the
stationary path `q̄ > 0` is optimal, with `P` differentiable at `q̄` (`P'`), `x` differentiable
at `p = P(q̄)` (`x'`) and `δ > 0`, then
`(p − c)(1 − δx − x'P'q̄) = −P'(1 − x)q̄`. -/
theorem eq_1_7 {P x : ℝ → ℝ} {c δ qbar P' x' : ℝ} (hδ : 0 < δ)
    (hq : IsOptimalRecyclingPath P x c δ (stationaryPath qbar))
    (hP : HasDerivAt P P' qbar) (hx : HasDerivAt x x' (P qbar)) :
    (P qbar - c) * (1 - δ * x (P qbar) - x' * P' * qbar) = -P' * (1 - x (P qbar)) * qbar := by
  have hone := recycling_one_date hδ hq 1
  simp only [stationaryPath, one_ne_zero, ↓reduceIte, show (1 : ℕ) + 1 ≠ 0 by omega,
    show (1 : ℕ) + 2 ≠ 0 by omega] at hone
  set f : ℝ → ℝ := fun y => recyclingProfit P x c qbar y + δ * recyclingProfit P x c y qbar
    with hf
  have hmax : IsLocalMax f qbar := Filter.Eventually.of_forall (fun y => hone y)
  have hxP : HasDerivAt (fun y => x (P y)) (x' * P') qbar := hx.comp qbar hP
  have d1 : HasDerivAt (fun y => recyclingProfit P x c qbar y)
      (P' * (qbar - x (P qbar) * qbar) + (P qbar - c) * (1 - x' * P' * qbar)) qbar := by
    have h := (hP.sub_const c).mul ((hasDerivAt_id qbar).sub (hxP.mul_const qbar))
    unfold recyclingProfit
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply, id]
  have d2 : HasDerivAt (fun y => recyclingProfit P x c y qbar) ((P qbar - c) * (-x (P qbar)))
      qbar := by
    have h := ((hasDerivAt_id qbar).const_mul (x (P qbar))).const_sub qbar
    have h2 := h.const_mul (P qbar - c)
    unfold recyclingProfit
    refine h2.congr_deriv ?_
    ring
  have h0 := hmax.hasDerivAt_eq_zero (d1.add (d2.const_mul δ))
  linarith

/-- **Claim** (Tirole, §1.5.1, p. 80). Since `x' > 0` and `P' < 0`, (1.7) implies `p > c` (for
`0 ≤ x < 1`, `δ < 1`, `q̄ > 0`). -/
theorem claim_1_5_1_b {p c δ xv x' P' q : ℝ} (hx' : 0 < x') (hP' : P' < 0) (hx0 : 0 ≤ xv)
    (hx1 : xv < 1) (hδ : δ < 1) (hq : 0 < q)
    (h17 : (p - c) * (1 - δ * xv - x' * P' * q) = -P' * (1 - xv) * q) :
    0 < 1 - δ * xv - x' * P' * q ∧ c < p := by
  have hden : 0 < 1 - δ * xv - x' * P' * q := by
    have : x' * P' * q < 0 := by
      have := mul_neg_of_pos_of_neg hx' hP'
      exact mul_neg_of_neg_of_pos this hq
    nlinarith
  refine ⟨hden, ?_⟩
  have hrhs : 0 < -P' * (1 - xv) * q := by
    have : 0 < -P' * (1 - xv) := mul_pos (by linarith) (by linarith)
    exact mul_pos this hq
  rw [← h17] at hrhs
  by_contra hle
  push Not at hle
  nlinarith

/-- **Claim** (Tirole, §1.5.1, p. 80). With `ε = −P/(P'q)`, (1.7) can be rewritten as
`(p − c)/p = (1/ε)(1 − x)/(1 − δx − x'P'q)`, and the Lerner index is lower than `1/ε`, the one
chosen by a monopolist in an industry without recycling. -/
theorem claim_1_5_1_c {p c δ xv x' P' q : ℝ} (hp : 0 < p) (hx' : 0 < x') (hP' : P' < 0)
    (hx0 : 0 ≤ xv) (hx1 : xv < 1) (hδ : δ < 1) (hq : 0 < q)
    (h17 : (p - c) * (1 - δ * xv - x' * P' * q) = -P' * (1 - xv) * q) :
    (p - c) / p = 1 / (-p / (P' * q)) * ((1 - xv) / (1 - δ * xv - x' * P' * q)) ∧
      (p - c) / p < 1 / (-p / (P' * q)) := by
  obtain ⟨hden, _⟩ := claim_1_5_1_b hx' hP' hx0 hx1 hδ hq h17
  have hPq : P' * q ≠ 0 := (mul_neg_of_neg_of_pos hP' hq).ne
  have heq : (p - c) / p = 1 / (-p / (P' * q)) * ((1 - xv) / (1 - δ * xv - x' * P' * q)) := by
    have hpc : p - c = -P' * (1 - xv) * q / (1 - δ * xv - x' * P' * q) := by
      rw [eq_div_iff hden.ne']; exact h17
    rw [hpc]
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hinv : 0 < 1 / (-p / (P' * q)) := by
    rw [one_div_pos]
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hP' hq)
  have hratio : (1 - xv) / (1 - δ * xv - x' * P' * q) < 1 := by
    rw [div_lt_one hden]
    have : x' * P' * q < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx' hP') hq
    nlinarith
  calc 1 / (-p / (P' * q)) * ((1 - xv) / (1 - δ * xv - x' * P' * q))
      < 1 / (-p / (P' * q)) * 1 := mul_lt_mul_of_pos_left hratio hinv
    _ = 1 / (-p / (P' * q)) := mul_one _

end TIO.Monopoly
