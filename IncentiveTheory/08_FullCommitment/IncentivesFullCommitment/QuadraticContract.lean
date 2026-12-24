/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesFullCommitment.Reneging
import IncentivesMoralHazard.Quadratic

/-!
# The quadratic example with two periods

Laffont and Martimort, (8.37)-(8.42) (p. 307), (8.50) and Proposition 8.4 (pp. 308-310), for
`h(u) = u + r u² / 2` on its increasing range `u ≥ -1/r`.

* `equation_8_37_8_42`: the optimal full-commitment contract in closed form, optimal among all
  long-term contracts and unique.
* `claim_8_renege_formulas`: the optimal renegation-proof contract of p. 309, likewise.
* `proposition_8_4`: the comparison of the two.

The proofs write the cost difference with any feasible contract as a sum of squares plus the slacks
of the constraints weighted by nonnegative multipliers.
-/

namespace Incentives.FullCommitment

open Incentives.MoralHazard Incentives.MoralHazardConstraints

variable (B : Binary) (δ : ℝ)

/-- The part `ψ / (Δπ (1 + δ))` of the static reward that is paid in each period. -/
noncomputable def smoothed : ℝ := B.psi / (B.dp * (1 + δ))

/-- **The levels (8.37)-(8.42)** (Laffont-Martimort, p. 307) of the full-commitment contract. -/
noncomputable def commitLevels : Long :=
  ⟨⟨B.psi + (1 - B.p1) * smoothed B δ, B.psi - B.p1 * smoothed B δ⟩,
    ⟨B.psi + (1 - B.p1) * smoothed B δ + (1 - B.p1) * (B.psi / B.dp),
      B.psi + (1 - B.p1) * smoothed B δ - B.p1 * (B.psi / B.dp)⟩,
    ⟨B.psi - B.p1 * smoothed B δ + (1 - B.p1) * (B.psi / B.dp),
      B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)⟩⟩

/-- **The levels of p. 309** (Laffont-Martimort) of the renegation-proof contract. -/
noncomputable def renegeLevels : Long :=
  ⟨⟨B.psi + (1 - B.p1) * smoothed B δ, B.psi - B.p1 * (B.psi / B.dp)⟩,
    ⟨B.psi + (1 - B.p1) * smoothed B δ + (1 - B.p1) * (B.psi / B.dp),
      B.psi + (1 - B.p1) * smoothed B δ - B.p1 * (B.psi / B.dp)⟩,
    ⟨B.psi + (1 - B.p1) * (B.psi / B.dp), B.psi - B.p1 * (B.psi / B.dp)⟩⟩

/-- The weighted squared distance of two long-term contracts. -/
def sqDist (w v : Long) : ℝ :=
  pdv B δ .high ⟨⟨(w.one.hi - v.one.hi) ^ 2, (w.one.lo - v.one.lo) ^ 2⟩,
    ⟨(w.hi.hi - v.hi.hi) ^ 2, (w.hi.lo - v.hi.lo) ^ 2⟩,
    ⟨(w.lo.hi - v.lo.hi) ^ 2, (w.lo.lo - v.lo.lo) ^ 2⟩⟩

variable {B δ} {r : ℝ}

theorem smoothed_spec (hδ : 0 < δ) : 0 < smoothed B δ ∧
    B.psi / B.dp = (1 + δ) * smoothed B δ ∧ smoothed B δ < B.psi / B.dp := by
  have hd := B.dp_pos
  have h0 : 0 < smoothed B δ := div_pos B.psi_pos (mul_pos hd (by linarith))
  have h1 : B.psi / B.dp = (1 + δ) * smoothed B δ := by unfold smoothed; field_simp
  refine ⟨h0, h1, ?_⟩
  rw [h1]; linarith [mul_pos hδ h0]

theorem sqDist_spec (hδ : 0 < δ) (w v : Long) :
    0 ≤ sqDist B δ w v ∧ (sqDist B δ w v ≤ 0 → w = v) := by
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have e : sqDist B δ w v = B.p1 * (w.one.hi - v.one.hi) ^ 2 +
      (1 - B.p1) * (w.one.lo - v.one.lo) ^ 2 +
      (δ * B.p1 * B.p1 * (w.hi.hi - v.hi.hi) ^ 2 +
        δ * B.p1 * (1 - B.p1) * (w.hi.lo - v.hi.lo) ^ 2) +
      (δ * (1 - B.p1) * B.p1 * (w.lo.hi - v.lo.hi) ^ 2 +
        δ * (1 - B.p1) * (1 - B.p1) * (w.lo.lo - v.lo.lo) ^ 2) := by
    simp only [sqDist, pdv, Plan.high, Binary.prob, ↓reduceIte, Pair.mean]; ring
  have k1 := mul_nonneg hp.le (sq_nonneg (w.one.hi - v.one.hi))
  have k2 := mul_nonneg hq.le (sq_nonneg (w.one.lo - v.one.lo))
  have k3 := mul_nonneg (mul_pos (mul_pos hδ hp) hp).le (sq_nonneg (w.hi.hi - v.hi.hi))
  have k4 := mul_nonneg (mul_pos (mul_pos hδ hp) hq).le (sq_nonneg (w.hi.lo - v.hi.lo))
  have k5 := mul_nonneg (mul_pos (mul_pos hδ hq) hp).le (sq_nonneg (w.lo.hi - v.lo.hi))
  have k6 := mul_nonneg (mul_pos (mul_pos hδ hq) hq).le (sq_nonneg (w.lo.lo - v.lo.lo))
  rw [e]
  refine ⟨by linarith, fun h => ?_⟩
  have z : ∀ {a x y : ℝ}, 0 < a → a * (x - y) ^ 2 ≤ 0 → x = y := fun ha hx =>
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (le_of_mul_le_mul_left (by linarith) ha) (sq_nonneg _)))
  ext
  · exact z hp (by linarith)
  · exact z hq (by linarith)
  · exact z (mul_pos (mul_pos hδ hp) hp) (by linarith)
  · exact z (mul_pos (mul_pos hδ hp) hq) (by linarith)
  · exact z (mul_pos (mul_pos hδ hq) hp) (by linarith)
  · exact z (mul_pos (mul_pos hδ hq) hq) (by linarith)

/-- The cost of any contract against the levels (8.37)-(8.42): squares plus weighted slacks. -/
theorem commit_cost_identity (hr : 0 < r) (hδ : 0 < δ) (w : Long) :
    pdv B δ .high (w.map (quadUtility r hr).h) -
        pdv B δ .high ((commitLevels B δ).map (quadUtility r hr).h) =
      r / 2 * sqDist B δ w (commitLevels B δ) +
      (1 + r * B.psi) * (B.p1 * (w.one.hi + δ * promise B w.hi) +
        (1 - B.p1) * (w.one.lo + δ * promise B w.lo) - B.psi) +
      B.p1 * (1 - B.p1) * r * smoothed B δ * ((w.one.hi + δ * promise B w.hi) -
        (w.one.lo + δ * promise B w.lo) - B.psi / B.dp) +
      δ * B.p1 * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.hi.hi - w.hi.lo - B.psi / B.dp) +
      δ * (1 - B.p1) * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.lo.hi - w.lo.lo - B.psi / B.dp) := by
  simp only [sqDist, commitLevels, (smoothed_spec (B := B) hδ).2.1, quadUtility, pdv, Plan.high,
    Binary.prob, ↓reduceIte, Pair.mean, Long.map, Pair.map, promise]
  ring

/-- The cost of any contract against the renegation-proof levels of p. 309. -/
theorem renege_cost_identity (hr : 0 < r) (hδ : 0 < δ) (w : Long) :
    pdv B δ .high (w.map (quadUtility r hr).h) -
        pdv B δ .high ((renegeLevels B δ).map (quadUtility r hr).h) =
      r / 2 * sqDist B δ w (renegeLevels B δ) +
      (1 + r * B.psi - r * (B.p1 * (1 - B.p1) * (B.psi / B.dp - smoothed B δ))) *
        (B.p1 * (w.one.hi + δ * promise B w.hi) +
          (1 - B.p1) * (w.one.lo + δ * promise B w.lo) - B.psi) +
      B.p1 * (1 - B.p1) * r * ((1 - B.p1) * smoothed B δ + B.p1 * (B.psi / B.dp)) *
        ((w.one.hi + δ * promise B w.hi) - (w.one.lo + δ * promise B w.lo) - B.psi / B.dp) +
      δ * B.p1 * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.hi.hi - w.hi.lo - B.psi / B.dp) +
      δ * (1 - B.p1) * (B.p1 * (1 - B.p1) * r * (B.psi / B.dp)) *
        (w.lo.hi - w.lo.lo - B.psi / B.dp) +
      δ * ((1 - B.p1) * r * B.p1 * (B.psi / B.dp)) * promise B w.lo := by
  simp only [sqDist, renegeLevels, (smoothed_spec (B := B) hδ).2.1, quadUtility, pdv, Plan.high,
    Binary.prob, ↓reduceIte, Pair.mean, Long.map, Pair.map, promise]
  ring

theorem commit_promises (hδ : 0 < δ) :
    promise B (commitLevels B δ).hi = (1 - B.p1) * smoothed B δ ∧
      promise B (commitLevels B δ).lo = -(B.p1 * smoothed B δ) ∧
      promise B (renegeLevels B δ).hi = (1 - B.p1) * smoothed B δ ∧
      promise B (renegeLevels B δ).lo = 0 := by
  simp only [commitLevels, renegeLevels, (smoothed_spec (B := B) hδ).2.1, promise, Pair.mean]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The levels (8.37)-(8.42) are feasible iff they lie in the range of the utility function, that is
iff the lowest of them does. -/
theorem commit_feasible (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)) :
    LevelFeasible B (quadUtility r hr) δ 0 (commitLevels B δ) := by
  obtain ⟨h0, h1, -⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have a1 := mul_pos hp h0
  have a2 := mul_pos hq h0
  have a3 := mul_pos hp B.spread_pos
  have a4 := mul_pos hq B.spread_pos
  obtain ⟨e1, e2, -, -⟩ := commit_promises (B := B) hδ
  rw [levelFeasible_iff hδ, e1, e2]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [commitLevels, quadUtility, Set.mem_Ici]
  any_goals linarith

theorem renege_feasible (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * (B.psi / B.dp)) :
    RenegeFeasible B (quadUtility r hr) δ (renegeLevels B δ) := by
  obtain ⟨h0, h1, -⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have a1 := mul_pos hp h0
  have a2 := mul_pos hq h0
  have a3 := mul_pos hp B.spread_pos
  have a4 := mul_pos hq B.spread_pos
  obtain ⟨-, -, e1, e2⟩ := commit_promises (B := B) hδ
  unfold RenegeFeasible
  rw [levelFeasible_iff hδ, e1, e2]
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ?_, ?_⟩, a2.le, le_rfl⟩ <;>
    simp only [renegeLevels, quadUtility, Set.mem_Ici]
  any_goals linarith
  · exact le_of_eq (by rw [h1]; ring)
  · exact le_of_eq (by rw [h1]; ring)

/-- **(8.37)-(8.42)** (Laffont-Martimort, p. 307). For quadratic `h` with all levels in its
increasing range, the levels (8.37)-(8.42) are the unique optimum of the full problem (P) in
utility levels. The hypothesis `-1/r ≤ u̲₂(q̲)` is implicit in the book. -/
theorem commit_isLevelMin (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)) {w : Long} :
    IsLevelMin B (quadUtility r hr) δ 0 w ↔ w = commitLevels B δ := by
  obtain ⟨h0, -, -⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hf := commit_feasible hr hδ hrange
  have key : ∀ v, LevelFeasible B (quadUtility r hr) δ 0 v →
      r / 2 * sqDist B δ v (commitLevels B δ) ≤ pdv B δ .high (v.map (quadUtility r hr).h) -
        pdv B δ .high ((commitLevels B δ).map (quadUtility r hr).h) := by
    intro v hv
    obtain ⟨-, ⟨c1, c2⟩, c3, c4⟩ := (levelFeasible_iff hδ).1 hv
    rw [commit_cost_identity hr hδ]
    have m0 : 0 < 1 + r * B.psi := add_pos one_pos (mul_pos hr B.psi_pos)
    have m2 := mul_pos (mul_pos (mul_pos hp hq) hr) B.spread_pos
    have k1 := mul_nonneg m0.le (sub_nonneg.2 ((zero_add B.psi).symm.trans_le c4))
    have k2 := mul_nonneg (mul_pos (mul_pos (mul_pos hp hq) hr) h0).le (sub_nonneg.2 c3)
    have k3 := mul_nonneg (mul_pos (mul_pos hδ hp) m2).le (sub_nonneg.2 c1)
    have k4 := mul_nonneg (mul_pos (mul_pos hδ hq) m2).le (sub_nonneg.2 c2)
    linarith
  constructor
  · intro hw
    have h1 := key w hw.1
    have h2 := hw.2 _ hf
    refine (sqDist_spec (B := B) hδ w _).2 (le_of_mul_le_mul_left ?_ (half_pos hr))
    linarith
  · rintro rfl
    refine ⟨hf, fun v hv => ?_⟩
    have := key v hv
    have := mul_nonneg (half_pos hr).le (sqDist_spec (B := B) hδ v (commitLevels B δ)).1
    linarith

/-- **The renegation-proof contract of p. 309** (Laffont-Martimort), in utility levels: the unique
optimum under (8.17), (8.18), (8.43) and participation. -/
theorem renege_isMin (hr : 0 < r) (hδ : 0 < δ)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * (B.psi / B.dp)) {w : Long} :
    IsRenegeMin B (quadUtility r hr) δ w ↔ w = renegeLevels B δ := by
  obtain ⟨h0, -, hlt⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have hq := sub_pos.2 B.p1_lt_one
  have hf := renege_feasible hr hδ hrange
  have m0 : 0 < 1 + r * B.psi - r * (B.p1 * (1 - B.p1) * (B.psi / B.dp - smoothed B δ)) := by
    have k1 := mul_le_mul_of_nonneg_left hrange hr.le
    rw [mul_neg, mul_one_div_cancel hr.ne'] at k1
    have k2 := mul_pos hr (mul_pos (mul_pos hp hq) h0)
    have k3 := mul_pos hr (mul_pos (mul_pos hp hp) B.spread_pos)
    linarith
  have key : ∀ v, RenegeFeasible B (quadUtility r hr) δ v →
      r / 2 * sqDist B δ v (renegeLevels B δ) ≤ pdv B δ .high (v.map (quadUtility r hr).h) -
        pdv B δ .high ((renegeLevels B δ).map (quadUtility r hr).h) := by
    rintro v ⟨hv, -, c5⟩
    obtain ⟨-, ⟨c1, c2⟩, c3, c4⟩ := (levelFeasible_iff hδ).1 hv
    rw [renege_cost_identity hr hδ]
    have m1 := mul_pos (mul_pos (mul_pos hp hq) hr)
      (add_pos (mul_pos hq h0) (mul_pos hp B.spread_pos))
    have m2 := mul_pos (mul_pos (mul_pos hp hq) hr) B.spread_pos
    have k1 := mul_nonneg m0.le (sub_nonneg.2 ((zero_add B.psi).symm.trans_le c4))
    have k2 := mul_nonneg m1.le (sub_nonneg.2 c3)
    have k3 := mul_nonneg (mul_pos (mul_pos hδ hp) m2).le (sub_nonneg.2 c1)
    have k4 := mul_nonneg (mul_pos (mul_pos hδ hq) m2).le (sub_nonneg.2 c2)
    have k5 := mul_nonneg (mul_pos hδ (mul_pos (mul_pos (mul_pos hq hr) hp) B.spread_pos)).le c5
    linarith
  constructor
  · intro hw
    have h1 := key w hw.1
    have h2 := hw.2 _ hf
    refine (sqDist_spec (B := B) hδ w _).2 (le_of_mul_le_mul_left ?_ (half_pos hr))
    linarith
  · rintro rfl
    refine ⟨hf, fun v hv => ?_⟩
    have := key v hv
    have := mul_nonneg (half_pos hr).le (sqDist_spec (B := B) hδ v (renegeLevels B δ)).1
    linarith

/-- **(8.37)-(8.42)** (Laffont-Martimort, p. 307), for contracts in transfers: `c` is optimal among
all long-term contracts iff its utilities are those printed, and such a contract exists. -/
theorem equation_8_37_8_42 (hr : 0 < r) (hδ : 0 < δ) (S : Pair)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp)) :
    IsOptimal B (quadUtility r hr) δ 0 S ((commitLevels B δ).map (quadUtility r hr).h) ∧
      ∀ c, IsOptimal B (quadUtility r hr) δ 0 S c ↔ c.InSet (quadUtility r hr).transfers ∧
        c.map (quadUtility r hr).u = commitLevels B δ := by
  have h := (commit_isLevelMin (B := B) hr hδ hrange (w := commitLevels B δ)).2 rfl
  refine ⟨(isOptimal_map_h h.1.1).2 h, fun c => ⟨fun hc => ⟨hc.1.1, ?_⟩, fun hc => ?_⟩⟩
  · exact (commit_isLevelMin hr hδ hrange).1 ((isOptimal_iff_level hc.1.1).1 hc)
  · rw [isOptimal_iff_level hc.1, hc.2]; exact h

/-- **The solution of p. 309 and (8.50)** (Laffont-Martimort): `c` is optimal among all contracts
that keep an agent who may leave iff its utilities are those printed, and such a contract exists.
After a first success the utility of period 1 is the expected utility of period 2. -/
theorem claim_8_renege_formulas (hr : 0 < r) (hδ : 0 < δ) (S : Pair)
    (hrange : -(1 / r) ≤ B.psi - B.p1 * (B.psi / B.dp)) :
    IsExitOptimal B (quadUtility r hr) δ S ((renegeLevels B δ).map (quadUtility r hr).h) ∧
      (∀ c, IsExitOptimal B (quadUtility r hr) δ S c ↔ c.InSet (quadUtility r hr).transfers ∧
        c.map (quadUtility r hr).u = renegeLevels B δ) ∧
      (renegeLevels B δ).one.hi = promise B (renegeLevels B δ).hi + B.psi ∧
      (renegeLevels B δ).one.hi = (renegeLevels B δ).hi.mean B.p1 := by
  have h := (renege_isMin (B := B) hr hδ hrange (w := renegeLevels B δ)).2 rfl
  have hL : (renegeLevels B δ).InSet (quadUtility r hr).levels := h.1.1.1
  refine ⟨(isExitOptimal_iff hδ hL.map_h).2 (by rwa [Long.map_u_map_h hL]),
    fun c => ⟨fun hc => ⟨hc.1.1, ?_⟩, fun hc => ?_⟩, ?_, ?_⟩
  · exact (renege_isMin hr hδ hrange).1 ((isExitOptimal_iff hδ hc.1.1).1 hc)
  · rw [isExitOptimal_iff hδ hc.1, hc.2]; exact h
  · rw [(commit_promises hδ).2.2.1]; simp only [renegeLevels]; ring
  · simp only [renegeLevels, Pair.mean]; ring

/-- **Proposition 8.4** (Laffont-Martimort, p. 310). Let `h` be quadratic, `cD` optimal among all
long-term contracts and `cR` optimal among those that keep an agent who may leave in period 2. Both
give the same utilities in period 1 after a high output and in period 2 after a high first output.
After a low first output the renegation-proof contract gives less in period 1 and more in period 2,
and the full-commitment contract violates (8.43). The hypothesis puts all levels in the increasing
range of `h`. -/
theorem proposition_8_4 (hr : 0 < r) (hδ : 0 < δ) {S : Pair} {cD cR : Long}
    (hrange : -(1 / r) ≤ B.psi - B.p1 * smoothed B δ - B.p1 * (B.psi / B.dp))
    (hD : IsOptimal B (quadUtility r hr) δ 0 S cD)
    (hR : IsExitOptimal B (quadUtility r hr) δ S cR) :
    let uD := cD.map (quadUtility r hr).u
    let uR := cR.map (quadUtility r hr).u
    (uR.one.hi = uD.one.hi ∧ uR.hi = uD.hi) ∧
      uR.one.lo < uD.one.lo ∧ uD.lo.hi < uR.lo.hi ∧ uD.lo.lo < uR.lo.lo ∧
      promise B uR.lo = 0 ∧ promise B uD.lo = -(B.p1 * B.psi / (B.dp * (1 + δ))) ∧
      promise B uD.lo < 0 := by
  intro uD uR
  obtain ⟨h0, -, hlt⟩ := smoothed_spec (B := B) hδ
  have hp := B.p1_pos
  have a1 := mul_pos hp h0
  have a2 := mul_lt_mul_of_pos_left hlt hp
  have e1 : uD = commitLevels B δ := (((equation_8_37_8_42 hr hδ S hrange).2 cD).1 hD).2
  have e2 : uR = renegeLevels B δ :=
    (((claim_8_renege_formulas hr hδ S (by linarith)).2.1 cR).1 hR).2
  obtain ⟨-, p1, -, p2⟩ := commit_promises (B := B) hδ
  rw [e1, e2, p1, p2]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, rfl, ?_, by linarith⟩
  · simp only [commitLevels, renegeLevels]; linarith
  · simp only [commitLevels, renegeLevels]; linarith
  · simp only [commitLevels, renegeLevels]; linarith
  · unfold smoothed; ring

/-- The marginal cost of the quadratic agent is `h'(v) = 1 + r v`: it is convex, so the results of
`Reneging` for convex marginal costs apply to it. -/
theorem quad_marginalCost (hr : 0 < r) {v : ℝ} (hv : v ∈ (quadUtility r hr).levels) :
    marginalCost (quadUtility r hr) (fun x => 1 / Real.sqrt (1 + 2 * r * x)) v = 1 + r * v := by
  have h1 := mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hv) hr.le
  rw [mul_neg, mul_one_div_cancel hr.ne'] at h1
  have e : 1 + 2 * r * (v + r * v ^ 2 / 2) = (1 + r * v) ^ 2 := by ring
  simp only [marginalCost, quadUtility, one_div_one_div]
  rw [e, Real.sqrt_sq (by linarith)]

theorem quad_marginalCost_convex (hr : 0 < r) :
    ConvexOn ℝ (interior (quadUtility r hr).levels)
      (marginalCost (quadUtility r hr) fun x => 1 / Real.sqrt (1 + 2 * r * x)) := by
  have hc : Convex ℝ (interior (quadUtility r hr).levels) :=
    (quadUtility r hr).levels_convex.interior
  refine ⟨hc, fun x hx y hy a b ha hb hab => ?_⟩
  rw [quad_marginalCost hr (interior_subset hx), quad_marginalCost hr (interior_subset hy),
    quad_marginalCost hr (interior_subset (hc hx hy ha hb hab))]
  refine le_of_eq ?_
  simp only [smul_eq_mul]
  linear_combination -hab

/-- The hypotheses of Proposition 8.4 hold for a concrete technology: with `π₀ = 1/4`, `π₁ = 3/4`,
`ψ = 1`, `r = 1/4` and `δ = 1/2` both optimal contracts exist. -/
theorem proposition_8_4_instance (S : Pair) : ∃ B : Binary, ∃ cD cR,
    IsOptimal B (quadUtility (1 / 4) (by norm_num)) (1 / 2) 0 S cD ∧
      IsExitOptimal B (quadUtility (1 / 4) (by norm_num)) (1 / 2) S cR ∧
      -(1 / (1 / 4 : ℝ)) ≤ B.psi - B.p1 * smoothed B (1 / 2) - B.p1 * (B.psi / B.dp) := by
  let B : Binary := ⟨1 / 4, 3 / 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h : -(1 / (1 / 4 : ℝ)) ≤ B.psi - B.p1 * smoothed B (1 / 2) - B.p1 * (B.psi / B.dp) := by
    simp only [B, smoothed, Binary.dp]; norm_num
  have h' : -(1 / (1 / 4 : ℝ)) ≤ B.psi - B.p1 * (B.psi / B.dp) := by
    simp only [B, Binary.dp]; norm_num
  exact ⟨B, _, _, (equation_8_37_8_42 _ (by norm_num) S h).1,
    (claim_8_renege_formulas _ (by norm_num) S h').1, h⟩

end Incentives.FullCommitment
