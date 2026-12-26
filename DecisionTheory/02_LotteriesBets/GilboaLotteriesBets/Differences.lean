/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaLotteriesBets.SegmentFacts

/-!
# The ranking of two lotteries depends only on their difference

Gilboa, pp. 122-123. By independence, `P` and `Q` are ranked in the same way as `R` and `S`
whenever `P - Q` and `R - S` are positive multiples of the same vector. The geometric proof
reads this as "indifference curves are parallel", the separation proof as "R is at least as good
as S if and only if `R - S` lies in the set `A`".
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty Convexity

variable {X : Type*} {r : SimpleLottery X → SimpleLottery X → Prop}

/-- Proportional differences give the same ranking. -/
theorem differences_rank (hi : Independence r) {P Q R S : SimpleLottery X} {l m : ℝ}
    (hl : 0 < l) (hm : 0 < m)
    (h : ∀ x, l * (P.weights x - Q.weights x) = m * (R.weights x - S.weights x)) :
    r P Q ↔ r R S := by
  have hlm : 0 < l + m := add_pos hl hm
  let t : Weight := ⟨l / (l + m), (div_pos hl hlm).le, (div_le_one hlm).mpr (by linarith)⟩
  have h0 : 0 < t.val := div_pos hl hlm
  have h1 : t.val < 1 := (div_lt_one hlm).mpr (by linarith)
  have he : Mix t P S = Mix t Q R := by
    apply StdSimplex.ext
    ext x
    rw [lottery_mix_weight, lottery_mix_weight]
    change l / (l + m) * _ + (1 - l / (l + m)) * _ = l / (l + m) * _ + (1 - l / (l + m)) * _
    have h2 := h x
    field_simp
    linarith
  rw [hi P Q S t h0 h1, he]
  exact (segment_independence_left hi R S Q t h0 h1).symm

/-- **Parallel translation** (Gilboa, p. 122). If `P` and `Q` are indifferent and
`S = R + (Q - P)` is a lottery, then `R` and `S` are indifferent. This holds on every set of
outcomes. -/
theorem claim_9_3_2_parallel (hi : Independence r) {P Q R S : SimpleLottery X}
    (hPQ : Indifferent r P Q)
    (hS : ∀ x, S.weights x = R.weights x + (Q.weights x - P.weights x)) : Indifferent r R S :=
  ⟨(differences_rank hi one_pos one_pos fun x => by rw [hS x]; ring).mp hPQ.1,
    (differences_rank hi one_pos one_pos fun x => by rw [hS x]; ring).mp hPQ.2⟩

/-- The two midpoints in the book's argument are the same lottery (Gilboa, p. 122). -/
theorem claim_9_3_2_midpoints_identical {P Q R S : SimpleLottery X}
    (hS : ∀ x, S.weights x = R.weights x + (Q.weights x - P.weights x)) (a : Weight)
    (ha : a.val = 1 / 2) : Mix a R Q = Mix a S P := by
  apply StdSimplex.ext
  ext x
  rw [lottery_mix_weight, lottery_mix_weight, hS x, ha]
  ring

end Gilboa.LotteriesBets
