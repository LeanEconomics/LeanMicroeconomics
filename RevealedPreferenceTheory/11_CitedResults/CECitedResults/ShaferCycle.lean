/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CECitedResults.ShaferShares

/-!
# Demand with a small twist in the expenditure shares: a long cycle

Chambers and Echenique, *Revealed Preference Theory*, §3.4, p. 55. However small the twist `ε > 0`,
the demand function `shaferDemand` violates GARP (`shaferDemand_not_garp`).

The cycle is explicit. While the price of the good `c` is constant the shares are constant, and
the log prices of `a` and `b` can be moved in any direction that raises the price index with these
shares, in many small steps, each of which is a strict comparison (`shafer_horizontal`). For the
prices `1` and `2` of the good `c` the shares differ, so there are two such moves whose sum lowers
the log prices of `a` and `b` by `4`. This pays for the two single steps that change the price of
`c` from `1` to `2` and back.
-/

namespace CE.CitedResults

open CE.Foundations CE.RationalDemand CE.DemandProduction Relation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Prices `exp x`, `exp y`, `z` of the goods `a`, `b`, `c` and price `1` of all other goods. -/
noncomputable def loopPrice (a b c : ι) (x y z : ℝ) (i : ι) : ℝ :=
  if i = a then Real.exp x else if i = b then Real.exp y else if i = c then z else 1

omit [Fintype ι] in
theorem loopPrice_pos (a b c : ι) (x y : ℝ) {z : ℝ} (hz : 0 < z) (i : ι) :
    0 < loopPrice a b c x y z i := by
  unfold loopPrice
  split_ifs
  · exact Real.exp_pos x
  · exact Real.exp_pos y
  · exact hz
  · exact one_pos

/-- The comparison of two demands along the loop. -/
theorem loop_step {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {x y z x' y' z' : ℝ} (hz : 0 < z)
    (h : (1 + ε * (z' / (1 + z'))) * Real.exp (x - x') +
      (1 - ε * (z' / (1 + z'))) * Real.exp (y - y') + z / z' < 3) :
    (incomeDemandData _ (shaferDemand_isIncomeDemand h0 h1 a b c)).StrictlyRevealed
      (shaferDemand ε a b c (loopPrice a b c x y z) 1)
      (shaferDemand ε a b c (loopPrice a b c x' y' z') 1) := by
  have hd := shaferDemand_isIncomeDemand h0 h1 a b c
  have hp := loopPrice_pos a b c x y hz
  refine ⟨⟨⟨loopPrice a b c x y z, 1⟩, hp, one_pos⟩, rfl, ?_⟩
  change loopPrice a b c x y z ⬝ᵥ _ < loopPrice a b c x y z ⬝ᵥ
    shaferDemand ε a b c (loopPrice a b c x y z) 1
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have ea : ∀ x y z : ℝ, loopPrice a b c x y z a = Real.exp x := fun x y z => by simp [loopPrice]
  have eb : ∀ x y z : ℝ, loopPrice a b c x y z b = Real.exp y := fun x y z => by
    simp [loopPrice, hab.symm]
  have ec : ∀ x y z : ℝ, loopPrice a b c x y z c = z := fun x y z => by
    simp [loopPrice, hac.symm, hbc.symm]
  rw [hd.budget _ 1 hp one_pos, shaferDemand_dot, div_mul_eq_mul_div, one_mul, div_lt_one hN,
    ← sub_neg]
  have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, ea, ea, eb, eb, ec, ec, ← Real.exp_sub, ← Real.exp_sub]
    simp only [shaferSign, ↓reduceIte, hab, hab.symm, hac.symm, hbc.symm]
    linarith
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [shaferSign, loopPrice, hi.1, hi.2.1, hi.2.2]

/-- A direction that raises the weighted sum of the logarithms raises, in small steps, also the
weighted sum of the inverse prices. -/
theorem loop_small_steps {α β X Y : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α * X + β * Y) :
    ∃ N : ℕ, 0 < N ∧ α * Real.exp (-(X / N)) + β * Real.exp (-(Y / N)) < α + β := by
  obtain ⟨G, hG⟩ : ∃ G, G = α * X + β * Y := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = α * X ^ 2 + β * Y ^ 2 := ⟨_, rfl⟩
  rw [← hG] at h
  have hK0 : 0 ≤ K := hK ▸ by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (|X| + |Y| + K / G)
  have hX := abs_nonneg X
  have hY := abs_nonneg Y
  have hKG : 0 ≤ K / G := by positivity
  have hN0 : (0 : ℝ) < N := by linarith
  have hexp : ∀ Z : ℝ, |Z| ≤ N → Real.exp (-(Z / N)) ≤ 1 - Z / N + (Z / N) ^ 2 := by
    intro Z hZ
    have h1 : |-(Z / N)| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hN0, div_le_one hN0]
      exact hZ
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2
    rw [neg_sq] at h2
    linarith
  refine ⟨N, by exact_mod_cast hN0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hexp X (by linarith)) hα
  have h2 := mul_le_mul_of_nonneg_left (hexp Y (by linarith)) hβ
  have h3 : α * (1 - X / N + (X / N) ^ 2) + β * (1 - Y / N + (Y / N) ^ 2) =
      α + β - (G * N - K) / N ^ 2 := by
    rw [hG, hK]
    field_simp
    ring
  have h4 : K < G * N := by
    have h5 : K / G < N := by linarith
    rw [div_lt_iff₀ h] at h5
    linarith
  have h5 : 0 < (G * N - K) / (N : ℝ) ^ 2 := div_pos (by linarith) (by positivity)
  linarith

/-- With a constant price of `c`, a move of the log prices of `a` and `b` that raises the price
index is a chain of comparisons. -/
theorem shafer_horizontal {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (x y : ℝ) {z X Y : ℝ} (hz : 0 < z)
    (h : 0 < (1 + ε * (z / (1 + z))) * X + (1 - ε * (z / (1 + z))) * Y) :
    ReflTransGen (incomeDemandData _ (shaferDemand_isIncomeDemand h0 h1 a b c)).Revealed
      (shaferDemand ε a b c (loopPrice a b c x y z) 1)
      (shaferDemand ε a b c (loopPrice a b c (x + X) (y + Y) z) 1) := by
  obtain ⟨h2, h3⟩ := shaferRatio_mem hz one_pos
  have h4 : ε * (z / (1 + z)) ≤ 1 := by nlinarith
  have h5 : 0 ≤ ε * (z / (1 + z)) := by positivity
  obtain ⟨N, hN, hlt⟩ := loop_small_steps (by linarith) (by linarith) h
  have key : ∀ k : ℕ,
      ReflTransGen (incomeDemandData _ (shaferDemand_isIncomeDemand h0 h1 a b c)).Revealed
        (shaferDemand ε a b c (loopPrice a b c x y z) 1)
        (shaferDemand ε a b c (loopPrice a b c (x + k * (X / N)) (y + k * (Y / N)) z) 1) := by
    intro k
    induction k with
    | zero => simpa using ReflTransGen.refl
    | succ k ih =>
      refine ih.tail ?_
      obtain ⟨l, hl, h6⟩ := loop_step h0 h1 hab hac hbc (x := x + k * (X / N))
        (y := y + k * (Y / N)) (x' := x + (k + 1 : ℕ) * (X / N))
        (y' := y + (k + 1 : ℕ) * (Y / N)) hz (by
          have e1 : x + k * (X / N) - (x + (k + 1 : ℕ) * (X / N)) = -(X / N) := by
            push_cast; ring
          have e2 : y + k * (Y / N) - (y + (k + 1 : ℕ) * (Y / N)) = -(Y / N) := by
            push_cast; ring
          rw [e1, e2, div_self hz.ne']
          linarith)
      exact ⟨l, hl, h6.le⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h7 := key N
  rwa [mul_div_cancel₀ X hN', mul_div_cancel₀ Y hN'] at h7

/-- **The demand function violates GARP for every `0 < ε ≤ 1`.** -/
theorem shaferDemand_not_garp {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (incomeDemandData _ (shaferDemand_isIncomeDemand h0.le h1 a b c)).GARP := by
  intro hG
  obtain ⟨K, hK⟩ : ∃ K, K = 36 / ε := ⟨_, rfl⟩
  have hKε : ε * K = 36 := by rw [hK]; field_simp
  have he : Real.exp (-2) < 1 / 2 := by
    have h2 := Real.add_one_le_exp 2
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  -- move at the price one of `c`, then raise that price to two
  have s1 := shafer_horizontal h0.le h1 hab hac hbc 0 0 (z := 1) (X := 19 - K) (Y := 19 + K)
    one_pos (by norm_num; linarith)
  have s2 := loop_step h0.le h1 hab hac hbc (x := 0 + (19 - K)) (y := 0 + (19 + K)) (z := 1)
    (x' := 21 - K) (y' := 21 + K) (z' := 2) one_pos (by
      rw [show 0 + (19 - K) - (21 - K) = -2 by ring, show 0 + (19 + K) - (21 + K) = -2 by ring]
      linarith)
  -- move at the price two of `c`, then lower that price to one
  have s3 := shafer_horizontal h0.le h1 hab hac hbc (21 - K) (21 + K) (z := 2) (X := K - 23)
    (Y := -K - 23) two_pos (by norm_num; linarith)
  have s4 := loop_step h0.le h1 hab hac hbc (x := 21 - K + (K - 23)) (y := 21 + K + (-K - 23))
    (z := 2) (x' := 0) (y' := 0) (z' := 1) two_pos (by
      rw [show 21 - K + (K - 23) - 0 = -2 by ring, show 21 + K + (-K - 23) - 0 = -2 by ring]
      linarith)
  obtain ⟨l, hl, hs2⟩ := s2
  exact hG _ _ ((s1.tail ⟨l, hl, hs2.le⟩).trans s3) s4

end CE.CitedResults
