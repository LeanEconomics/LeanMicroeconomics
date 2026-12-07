/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.Examples

/-!
# Refinements of sequential equilibrium: Example 244.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.4, pp. 243-244 (the
introduction of §12.4, Example 244.1 and Figure 244.1).

The game of Figure 244.1 has the game form `triForm` of project 11 (`ORSequentialEquilibrium`,
Figures 219.1-227.1): player 1 (`0`) chooses `L = 0` (ending the game with payoffs `(2, 2)`),
`M = 1` or `R = 2`; player 2 (`1`), at the information set `{M, R}`, chooses `ℓ = 0` or `r = 1`.
The payoffs (`w244`) are `(M, ℓ) ↦ (1, 3)`, `(M, r) ↦ (0, 0)`, `(R, ℓ) ↦ (0, 0)`,
`(R, r) ↦ (5, 1)`. Sequential equilibria are those of project 11 (`IsSeqEquilibrium`,
Definition 225.1), characterised for this game form by `tri_isSeqEquilibrium_iff`.

* `example_244_1_a`: `((R, r), µ(M) = 0)` is a sequential equilibrium, and every sequential
  equilibrium in which player 1 chooses `R` has `µ(M) = 0`.
* `example_244_1_b`: `((L, ℓ), µ(M) = α)` is a sequential equilibrium iff `α ≥ 1/4`; in
  particular with `α = 1/4` (`example_244_1_b_quarter`).
* `claim_12_4_c` (the caption of Figure 244.1): in every sequential equilibrium with outcome
  `L` (player 1 chooses `L` for sure, player 2 may mix) player 2's belief gives `M` probability
  at least `1/4`, so positive probability.
* `example_244_1_c`: `M` is strictly dominated by `L` for player 1 (whatever player 2 does).
* `example_244_1_d`: the belief `µ(M) = 0` forced by the domination argument supports only the
  sequential equilibrium `(R, r)`; no sequential equilibrium has outcome `L` and a belief
  excluding `M`.

The verbal parts of §12.4 (`claim_12_4_a`, `claim_12_4_b`: what refinements are) and the Notes
(`claim_12_4_f`, p. 254: attributions) have no formal content.

## Departures

* "In which player 2 believes ... that with high probability player 1 chose `M`": the
  equilibrium beliefs are exactly `µ(M) ≥ 1/4` (`example_244_1_b`); `µ(M) = 1/4` is not a "high"
  probability (`example_244_1_b_quarter`). See docs/corrections.md.
-/

namespace OR.PerfectBayesian

open OR.ImperfectInformation OR.PerfectInformation OR.SequentialEquilibrium

/-- The payoffs of Figure 244.1 (O&R, p. 244): `L` gives `(2, 2)`; `(M, ℓ)` `(1, 3)`, `(M, r)`
`(0, 0)`, `(R, ℓ)` `(0, 0)`, `(R, r)` `(5, 1)` (`L = 0`, `M = 1`, `R = 2`; `ℓ = 0`, `r = 1`). -/
def w244 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 2
  | [1, 0] => fun i => if i = 0 then 1 else 3
  | [2, 1] => fun i => if i = 0 then 5 else 1
  | _ => fun _ => 0

/-- The profile `(R, r)`. -/
noncomputable abbrev triRr : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 2) (triDirac 1)

/-- The profile `(L, ℓ)`. -/
noncomputable abbrev triLl : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 0) (triDirac 0)

/-- **Example 244.1** (O&R, p. 244), first sentence. The game of Figure 244.1 has a sequential
equilibrium with the outcome `(R, r)`: the profile `(R, r)` with the belief `µ(M) = 0`. Every
sequential equilibrium in which player 1 chooses `R` has `µ(M) = 0` (Bayes' rule). -/
theorem example_244_1_a :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triRr (triBel 0) ∧
      ∀ β μ, IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ →
        β 0 triS0 2 = 1 → μ 1 triS1 [1] = 0 := by
  refine ⟨(tri_isSeqEquilibrium_iff w244 _ _).mpr ⟨tri_isAssessment_prof (triDirac_nonneg 2)
    (triDirac_sum 2) (triDirac_nonneg 1) (by simp [triDirac]) (by simp [triDirac]) le_rfl
    zero_le_one, ⟨fun a => ?_, fun x hx => ?_⟩, fun _ => ?_⟩, fun β μ h h2 => ?_⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w244]
  · fin_cases x
    · norm_num [triV2, triProf, triDirac, triBel, w244]
    · norm_num [triV2, triProf, triDirac, triBel, w244]
    · exact absurd rfl hx
  · norm_num [triProf, triDirac, triBel]
  · obtain ⟨hA, -, hc⟩ := (tri_isSeqEquilibrium_iff w244 β μ).mp h
    have hs := tri_beh0_sum (hA.1 0)
    have h0 := (hA.1 0 triS0).1 0
    have h1 := (hA.1 0 triS0).1 1
    have hM : β 0 triS0 1 = 0 := by linarith
    have := hc (by linarith)
    rw [hM, h2, zero_add, mul_one] at this
    exact this

/-- **Example 244.1** (O&R, p. 244), second sentence, sharp form. For every belief `µ(M) = α`,
`α ∈ [0, 1]`, the assessment `((L, ℓ), µ)` is a sequential equilibrium iff `α ≥ 1/4`
(player 2 prefers `ℓ` iff `3α ≥ 1 - α`; his information set is not reached, so every belief
is consistent). -/
theorem example_244_1_b {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triLl (triBel α) ↔ 1 / 4 ≤ α := by
  have hA : IsAssessment triForm tri_finite triLl (triBel α) :=
    tri_isAssessment_prof (triDirac_nonneg 0) (triDirac_sum 0) (triDirac_nonneg 0)
      (by simp [triDirac]) (by simp [triDirac]) hα0 hα1
  rw [tri_isSeqEquilibrium_iff]
  constructor
  · rintro ⟨-, ⟨-, h⟩, -⟩
    have := h 1 (by decide)
    norm_num [triV2, triProf, triDirac, triBel, w244] at this
    linarith
  · intro h
    refine ⟨hA, ⟨fun a => ?_, fun x hx => ?_⟩, fun hpos => ?_⟩
    · rw [tri_behavPayoff]
      fin_cases a <;> norm_num [triV1, triProf, triDirac, w244]
    · fin_cases x
      · norm_num [triV2, triProf, triDirac, triBel, w244]
      · norm_num [triV2, triProf, triDirac, triBel, w244]
        linarith
      · exact absurd rfl hx
    · norm_num [triProf, triDirac] at hpos

/-- **Example 244.1** (O&R, p. 244): the sequential equilibrium with outcome `(L, ℓ)` exists,
and it already exists with the belief `µ(M) = 1/4` (not a "high" probability, cf.
docs/corrections.md); with `µ(M) < 1/4` it does not. -/
theorem example_244_1_b_quarter :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triLl (triBel (1 / 4)) ∧
      ∀ α, 0 ≤ α → α < 1 / 4 →
        ¬ IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) triLl (triBel α) :=
  ⟨(example_244_1_b (by norm_num) (by norm_num)).mpr le_rfl, fun _ h0 h1 h =>
    absurd ((example_244_1_b h0 (by linarith)).mp h) (not_le.mpr h1)⟩

/-- **Claim** (O&R, §12.4, caption of Figure 244.1). In every sequential equilibrium of the game
of Figure 244.1 with the outcome `L` (player 1 chooses `L` with probability one; player 2 may
randomise), player 2's belief assigns probability at least `1/4`, hence positive probability,
to player 1's having chosen `M`. (Player 1 needs `β₂(ℓ) ≥ 3/5` to prefer `L` to `R`, and player 2
uses `ℓ` with positive probability only if `3µ(M) ≥ 1 - µ(M)`.) -/
theorem claim_12_4_c {β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ}
    {μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ}
    (h : IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ)
    (hL : β 0 triS0 0 = 1) : 1 / 4 ≤ μ 1 triS1 [1] ∧ 0 < μ 1 triS1 [1] := by
  obtain ⟨hA, ⟨h1, h2⟩, -⟩ := (tri_isSeqEquilibrium_iff w244 β μ).mp h
  have hs0 := tri_beh0_sum (hA.1 0)
  have hb1 := (hA.1 0 triS0).1 1
  have hb2 := (hA.1 0 triS0).1 2
  have hM : β 0 triS0 1 = 0 := by linarith
  have hR : β 0 triS0 2 = 0 := by linarith
  have hs1 := tri_beh1_sum (hA.1 1)
  have hq0 := (hA.1 1 triS1).1 0
  have hq1 := (hA.1 1 triS1).1 1
  have hbs := tri_beliefs_sum (hA.2)
  have hR1 := h1 2
  rw [tri_behavPayoff, hL, hM, hR] at hR1
  norm_num [triV1, w244] at hR1
  have hr := h2 1 (by decide)
  norm_num [triV2, w244] at hr
  have hq : 3 / 5 ≤ β 1 triS1 0 := by linarith
  have key : 1 / 4 ≤ μ 1 triS1 [1] := by
    by_contra hc
    replace hc := not_le.mp hc
    have : β 1 triS1 0 * (μ 1 triS1 [1] * 3) + β 1 triS1 1 * μ 1 triS1 [2] < μ 1 triS1 [2] := by
      nlinarith
    linarith
  exact ⟨key, by linarith⟩

/-- **Example 244.1** (O&R, p. 244): "the action `M` for player 1 is strictly dominated by `L`":
whatever (behavioral) strategy player 2 uses, `M` gives player 1 at most `1 < 2`. -/
theorem example_244_1_c (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (hβ : triForm.IsBehavioral 1 (β 1)) : triV1 w244 β 1 < triV1 w244 β 0 := by
  have hs := tri_beh1_sum hβ
  have h1 := (hβ triS1).1 1
  norm_num [triV1, w244]
  linarith

/-- **Example 244.1** (O&R, p. 244), last sentence. If player 2 concludes that player 1 did
not choose `M` (`µ(M) = 0`), the only sequential equilibrium is `(R, r)`: player 2 must choose
`r` and player 1 then chooses `R`. Hence the argument excludes every belief that supports
`(L, ℓ)` (indeed every sequential equilibrium with outcome `L`). -/
theorem example_244_1_d :
    (∀ β μ, IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ →
      μ 1 triS1 [1] = 0 → β 1 triS1 1 = 1 ∧ β 0 triS0 2 = 1) ∧
    ¬ ∃ β μ, IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w244) β μ ∧
      β 0 triS0 0 = 1 ∧ μ 1 triS1 [1] = 0 := by
  refine ⟨fun β μ h hμ => ?_, fun ⟨β, μ, h, hL, hμ⟩ => ?_⟩
  · obtain ⟨hA, ⟨h1, h2⟩, -⟩ := (tri_isSeqEquilibrium_iff w244 β μ).mp h
    have hs1 := tri_beh1_sum (hA.1 1)
    have hq0 := (hA.1 1 triS1).1 0
    have hq1 := (hA.1 1 triS1).1 1
    have hbs := tri_beliefs_sum (hA.2)
    have hr := h2 1 (by decide)
    norm_num [triV2, w244, hμ] at hr
    have hm2 : μ 1 triS1 [2] = 1 := by linarith
    rw [hm2] at hr
    have hq : β 1 triS1 1 = 1 := by linarith
    refine ⟨hq, ?_⟩
    have hs0 := tri_beh0_sum (hA.1 0)
    have hb0 := (hA.1 0 triS0).1 0
    have hb1 := (hA.1 0 triS0).1 1
    have hR1 := h1 2
    rw [tri_behavPayoff] at hR1
    norm_num [triV1, w244, hq, show β 1 triS1 0 = 0 by linarith] at hR1
    linarith
  · have := (claim_12_4_c h hL).2
    linarith

end OR.PerfectBayesian
