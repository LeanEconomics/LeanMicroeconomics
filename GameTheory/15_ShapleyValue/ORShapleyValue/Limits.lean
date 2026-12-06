/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.Examples
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of the Shapley value (O&R, §14.4.2, pp. 294–295)

* **Example 294.4** (the market of Example 260.1, project 13's `indivGame B L`, replicated `k`
  times). (a) A seller's marginal contribution to a set (in particular to her predecessors in an
  ordering) is `1` iff it contains more buyers than sellers, else `0`
  (`example_294_4_a_seller`, `example_294_4_a`; buyers symmetrically). (b) For `ℓ < b`, the
  Shapley value of every seller of the `k`-fold replica tends to `1` and that of every buyer to
  `0` (`example_294_4_b`, `example_294_4_b_buyer`, and as `Filter.Tendsto` for a concrete
  replicated market on `ℕ`, `example_294_4_b_tendsto`). The proof is the book's heuristic made
  exact: `1 − φᵢ` is the probability that a uniformly random sample (of uniformly random size)
  from the other players has at least as many sellers as buyers (`lim_one_sub_shapley_seller`);
  the first and second moments of the hypergeometric count (`lim_sum_card_inter`,
  `lim_sum_card_inter_sq`) give a Chebyshev bound (`lim_chebyshev`), whence
  `1 − φᵢ ≤ M/|N| + 1/(4Mδ²)` for every `M ≥ 2` (`example_294_4_b_bound`).
  The book's "fraction of buyers … close to `b/ℓ > 1`" means the RATIO of buyers to sellers
  (the fraction is `b/(b + ℓ) > ½`); see docs/corrections.md. Part (c) (Aumann 1975) is cited.
* **Exercise 295.4** (`n = t + 2` parties: two with `1/3` of the seats, `t` with `1/(3t)` each).
  "Majority" is unspecified; we take strict majority, as project 14's `wmGame` with quota
  `½ + 1/(6t)` (`parlGame_v_eq_one_iff`), and record that for `n = 4` a coalition can hold exactly
  half of the seats (`exercise_295_4_tie`). Exact values: `φ = (h + 1)/(2(2h + 1))` for `t = 2h`
  and `(h + 2)/(2(2h + 3))` for `t = 2h + 1` (`exercise_295_4_even`, `exercise_295_4_odd`, from
  `exercise_295_4_formula`); (a) `φ → ¼` for both large parties (`exercise_295_4_a`,
  `exercise_295_4_a_one`); (b) merged, each of the three parties gets `1/3`
  (`exercise_295_4_b_merged`), while unmerged the small parties together get `1 − 2φ₀`, which is
  `> 1/3` for `t ≥ 3` (`exercise_295_4_b`), `= 1/3` for `t = 1, 2` (`exercise_295_4_b_small`), and
  tends to `½` (`exercise_295_4_b_limit`): merging is not desirable for them.
-/

namespace OR.ShapleyValue

universe u

open OR.Core OR.StableSetsNucleolus

variable {U : Type u} [DecidableEq U]

/-! ### Sampling without replacement: first and second moments -/

/-- `|S ∩ A|` as a sum of indicators. -/
theorem lim_card_inter_eq_sum (S A : Finset U) :
    ((S ∩ A).card : ℝ) = ∑ x ∈ A, if x ∈ S then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- The number of `s`-subsets of `Ω` containing a given `x ∈ Ω` is `C(|Ω| − 1, s − 1)`. -/
theorem lim_card_powersetCard_mem {Ω : Finset U} {x : U} (hx : x ∈ Ω) {s : ℕ} (hs : 1 ≤ s) :
    ((Ω.powersetCard s).filter (fun S => x ∈ S)).card = (Ω.card - 1).choose (s - 1) := by
  have h := Finset.card_filter_powersetCard_subset {x} Ω s (Finset.singleton_subset_iff.2 hx)
    (by simpa using hs)
  simp only [Finset.singleton_subset_iff, Finset.card_singleton] at h
  exact h

/-- The number of `s`-subsets of `Ω` containing two given distinct `x, y ∈ Ω` is
`C(|Ω| − 2, s − 2)`. -/
theorem lim_card_powersetCard_mem_two {Ω : Finset U} {x y : U} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : x ≠ y) {s : ℕ} (hs : 2 ≤ s) :
    ((Ω.powersetCard s).filter (fun S => x ∈ S ∧ y ∈ S)).card =
      (Ω.card - 2).choose (s - 2) := by
  have hsub : ({x, y} : Finset U) ⊆ Ω := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.1 hz]; exact hy
  have hc : ({x, y} : Finset U).card = 2 := Finset.card_pair hxy
  have h := Finset.card_filter_powersetCard_subset {x, y} Ω s hsub (by omega)
  rw [hc] at h
  rw [← h]
  congr 1
  refine Finset.filter_congr fun S _ => ?_
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- First moment: `∑_{S ⊆ Ω, |S| = s} |S ∩ A| = |A| C(|Ω| − 1, s − 1)` for `A ⊆ Ω`, `s ≥ 1`. -/
theorem lim_sum_card_inter {Ω A : Finset U} (hA : A ⊆ Ω) {s : ℕ} (hs : 1 ≤ s) :
    ∑ S ∈ Ω.powersetCard s, ((S ∩ A).card : ℝ) =
      A.card * ((Ω.card - 1).choose (s - 1) : ℝ) := by
  simp_rw [lim_card_inter_eq_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x hx => (show (∑ S ∈ Ω.powersetCard s,
      if x ∈ S then (1 : ℝ) else 0) = ((Ω.card - 1).choose (s - 1) : ℝ) by
    rw [Finset.sum_boole, lim_card_powersetCard_mem (hA hx) hs])]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Second moment: `∑_{S ⊆ Ω, |S| = s} |S ∩ A|² = |A| C(|Ω| − 1, s − 1) +
|A|(|A| − 1) C(|Ω| − 2, s − 2)` for `A ⊆ Ω`, `s ≥ 2`. -/
theorem lim_sum_card_inter_sq {Ω A : Finset U} (hA : A ⊆ Ω) {s : ℕ} (hs : 2 ≤ s) :
    ∑ S ∈ Ω.powersetCard s, ((S ∩ A).card : ℝ) ^ 2 =
      A.card * ((Ω.card - 1).choose (s - 1) : ℝ) +
        A.card * ((A.card : ℝ) - 1) * ((Ω.card - 2).choose (s - 2) : ℝ) := by
  have hsq : ∀ S : Finset U, ((S ∩ A).card : ℝ) ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0 := by
    intro S
    rw [sq, lim_card_inter_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ A, ∑ S ∈ Ω.powersetCard s, ∑ y ∈ A,
      (if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) =
        ((Ω.card - 1).choose (s - 1) : ℝ) +
          ((A.card : ℝ) - 1) * ((Ω.card - 2).choose (s - 2) : ℝ) := by
    intro x hx
    rw [Finset.sum_comm, ← Finset.add_sum_erase A _ hx]
    have h1 : ∑ S ∈ Ω.powersetCard s, (if x ∈ S ∧ x ∈ S then (1 : ℝ) else 0) =
        ((Ω.card - 1).choose (s - 1) : ℝ) := by
      simp_rw [and_self]
      rw [Finset.sum_boole, lim_card_powersetCard_mem (hA hx) (by omega)]
    have h2 : ∀ y ∈ A.erase x, ∑ S ∈ Ω.powersetCard s,
        (if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) = ((Ω.card - 2).choose (s - 2) : ℝ) := by
      intro y hy
      rw [Finset.sum_boole, lim_card_powersetCard_mem_two (hA hx)
        (hA (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm hs]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩), Nat.cast_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The variance bound behind `lim_chebyshev`, in plain real variables: with
`C₁ = C s/M₂`, `C₂ = C₁ (s − 1)/M₁`, `M₂ = M₁ + 1`, `p = a/M₂` and `0 ≤ a ≤ M₂`,
`a C₁ + a(a − 1) C₂ − 2 s p a C₁ + (s p)² C ≤ C s/4`. -/
theorem lim_var_bound {C s a M1 M2 : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s) (hM1 : 0 < M1)
    (hM2 : M2 = M1 + 1) (ha0 : 0 ≤ a) (ham : a ≤ M2) :
    a * (C * s / M2) + a * (a - 1) * (C * s / M2 * (s - 1) / M1) -
        2 * (s * (a / M2)) * (a * (C * s / M2)) + (s * (a / M2)) ^ 2 * C ≤ C * s / 4 := by
  have hM2p : 0 < M2 := by rw [hM2]; linarith
  set p := a / M2 with hp
  set q := a * (a - 1) / (M2 * M1) with hq
  have hpq : q ≤ p ^ 2 := by
    rw [hq, hp, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : a * (a - 1) * M2 ^ 2 - a ^ 2 * (M2 * M1) = a * M2 * (a - M2) := by
      rw [hM2]; ring
    nlinarith [mul_nonneg (mul_nonneg ha0 hM2p.le) (sub_nonneg.2 ham)]
  have hCs : 0 ≤ C * s := by positivity
  have hpp : p - p ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  calc a * (C * s / M2) + a * (a - 1) * (C * s / M2 * (s - 1) / M1) -
        2 * (s * p) * (a * (C * s / M2)) + (s * p) ^ 2 * C
        = C * s * (p + (s - 1) * q - s * p ^ 2) := by
          rw [hp, hq]; field_simp; ring
    _ ≤ C * s * (p + (s - 1) * p ^ 2 - s * p ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hCs
          nlinarith [mul_le_mul_of_nonneg_left hpq (by linarith : (0 : ℝ) ≤ s - 1)]
    _ = C * s * (p - p ^ 2) := by ring
    _ ≤ C * s * (1 / 4) := mul_le_mul_of_nonneg_left hpp hCs
    _ = C * s / 4 := by ring

/-- **Chebyshev's inequality** for sampling without replacement: if `A ⊆ Ω`, `|A|/|Ω| ≥ ½ + δ`
with `δ > 0`, then the number of `s`-subsets `S` of `Ω` (`2 ≤ s ≤ |Ω|`) with `2|S ∩ A| ≤ s`
times `(sδ)²` is at most `C(|Ω|, s) · s/4` (the variance of the hypergeometric count is at most
`s p (1 − p) ≤ s/4`). -/
theorem lim_chebyshev {Ω A : Finset U} (hA : A ⊆ Ω) {s : ℕ} (hs : 2 ≤ s) (hsm : s ≤ Ω.card)
    {δ : ℝ} (hδ : 0 < δ) (hδp : δ ≤ (A.card : ℝ) / Ω.card - 1 / 2) :
    (((Ω.powersetCard s).filter (fun S => 2 * (S ∩ A).card ≤ s)).card : ℝ) * (s * δ) ^ 2 ≤
      (Ω.card.choose s : ℝ) * s / 4 := by
  have h1 := lim_sum_card_inter hA (by omega : 1 ≤ s)
  have h2 := lim_sum_card_inter_sq hA hs
  have ham : A.card ≤ Ω.card := Finset.card_le_card hA
  obtain ⟨m, hm⟩ : ∃ m, Ω.card = m + 2 := ⟨Ω.card - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  rw [hm] at h1 h2 hδp ham hsm ⊢
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
    show t + 2 - 1 = t + 1 by omega] at h1 h2
  set C : ℝ := (((m + 2).choose (t + 2) : ℕ) : ℝ) with hC
  set C1 : ℝ := (((m + 1).choose (t + 1) : ℕ) : ℝ) with hC1
  set C2 : ℝ := ((m.choose t : ℕ) : ℝ) with hC2
  set a : ℝ := (A.card : ℝ) with ha
  have e1 : ((m : ℝ) + 2) * C1 = C * ((t : ℝ) + 2) := by
    have := Nat.add_one_mul_choose_eq (m + 1) (t + 1)
    rw [hC, hC1]
    exact_mod_cast this
  have e2 : ((m : ℝ) + 1) * C2 = C1 * ((t : ℝ) + 1) := by
    have := Nat.add_one_mul_choose_eq m t
    rw [hC1, hC2]
    exact_mod_cast this
  have hC0 : 0 ≤ C := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hamR : a ≤ (m : ℝ) + 2 := by rw [ha]; exact_mod_cast ham
  have ha0 : 0 ≤ a := by positivity
  set p : ℝ := a / ((m : ℝ) + 2) with hp
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hδp
  have hsR : ((t + 2 : ℕ) : ℝ) = (t : ℝ) + 2 := by push_cast; ring
  rw [hsR]
  set s : ℝ := (t : ℝ) + 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  -- bad samples are far from the mean `s p`
  have hbad : ∀ S ∈ ((Ω.powersetCard (t + 2)).filter (fun S => 2 * (S ∩ A).card ≤ t + 2)),
      (s * δ) ^ 2 ≤ (((S ∩ A).card : ℝ) - s * p) ^ 2 := by
    intro S hS
    have h2' : (2 : ℝ) * (S ∩ A).card ≤ s := by
      have := (Finset.mem_filter.1 hS).2
      rw [hsdef]
      exact_mod_cast this
    have hsδ : 0 ≤ s * δ := by positivity
    have hle : s * δ ≤ s * p - (S ∩ A).card := by nlinarith
    nlinarith
  have hsum := Finset.sum_le_sum hbad
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsub : ∑ S ∈ (Ω.powersetCard (t + 2)).filter (fun S => 2 * (S ∩ A).card ≤ t + 2),
      (((S ∩ A).card : ℝ) - s * p) ^ 2 ≤
        ∑ S ∈ Ω.powersetCard (t + 2), (((S ∩ A).card : ℝ) - s * p) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  have hpt : ∀ S : Finset U, (((S ∩ A).card : ℝ) - s * p) ^ 2 =
      ((S ∩ A).card : ℝ) ^ 2 - 2 * (s * p) * ((S ∩ A).card : ℝ) + (s * p) ^ 2 :=
    fun S => by ring
  have hexp : ∑ S ∈ Ω.powersetCard (t + 2), (((S ∩ A).card : ℝ) - s * p) ^ 2 =
      (a * C1 + a * (a - 1) * C2) - 2 * (s * p) * (a * C1) + (s * p) ^ 2 * C := by
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powersetCard, hm, nsmul_eq_mul, h1, h2]
    ring
  -- the variance is at most `C s / 4`
  have hq : a * (a - 1) * ((m : ℝ) + 2) ^ 2 ≤ a ^ 2 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
    nlinarith [mul_nonneg ha0 hmR.le]
  have hC1' : C1 = C * s / ((m : ℝ) + 2) := by
    rw [hsdef]; field_simp; linarith
  have hC2' : C2 = C1 * (s - 1) / ((m : ℝ) + 1) := by
    rw [hsdef]; field_simp; linarith
  have hvar : (a * C1 + a * (a - 1) * C2) - 2 * (s * p) * (a * C1) + (s * p) ^ 2 * C ≤
      C * s / 4 := by
    rw [hC2', hC1', hp]
    exact lim_var_bound hC0 (by rw [hsdef]; linarith) hm1 (by ring) ha0 hamR
  rw [hexp] at hsub
  linarith

/-! ### Example 294.4: a replicated market -/

/-- For `S ⊆ B ∪ L` with `B`, `L` disjoint, `|S ∩ B| + |S ∩ L| = |S|`. -/
theorem lim_card_inter_add {B L : Finset U} (hBL : Disjoint B L) {S : Finset U}
    (hS : S ⊆ B ∪ L) : (S ∩ B).card + (S ∩ L).card = S.card := by
  rw [← Finset.card_union_of_disjoint (hBL.mono Finset.inter_subset_right
    Finset.inter_subset_right), ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hS]

/-- **Example 294.4(a)** (O&R, p. 295), for sets. In the market of Example 260.1, the marginal
contribution of a seller `i` to a set `S ∌ i` is `1` if `S` contains more buyers than sellers,
and `0` otherwise. -/
theorem example_294_4_a_seller {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L)
    {S : Finset U} (hiS : i ∉ S) :
    margContrib (indivGame B L) S i = if (S ∩ L).card < (S ∩ B).card then 1 else 0 := by
  have hiB : i ∉ B := Finset.disjoint_right.1 hBL hi
  have h1 : insert i S ∩ B = S ∩ B := Finset.insert_inter_of_notMem hiB
  have h2 : (insert i S ∩ L).card = (S ∩ L).card + 1 := by
    rw [Finset.insert_inter_of_mem hi,
      Finset.card_insert_of_notMem fun h => hiS (Finset.mem_inter.1 h).1]
  simp only [margContrib, indivGame, h1, h2]
  split_ifs with h
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    push_cast
    ring
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    simp

/-- **Example 294.4** (O&R, p. 295), for buyers: the marginal contribution of a buyer `j` to a
set `S ∌ j` is `1` if `S` contains more sellers than buyers, and `0` otherwise. -/
theorem example_294_4_a_buyer {B L : Finset U} (hBL : Disjoint B L) {j : U} (hj : j ∈ B)
    {S : Finset U} (hjS : j ∉ S) :
    margContrib (indivGame B L) S j = if (S ∩ B).card < (S ∩ L).card then 1 else 0 := by
  have hjL : j ∉ L := Finset.disjoint_left.1 hBL hj
  have h1 : insert j S ∩ L = S ∩ L := Finset.insert_inter_of_notMem hjL
  have h2 : (insert j S ∩ B).card = (S ∩ B).card + 1 := by
    rw [Finset.insert_inter_of_mem hj,
      Finset.card_insert_of_notMem fun h => hjS (Finset.mem_inter.1 h).1]
  simp only [margContrib, indivGame, h1, h2]
  split_ifs with h
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    ring
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    simp

/-- **Example 294.4(a)** (O&R, p. 295). In every ordering, a seller's marginal contribution is
`1` exactly when her predecessors include more buyers than sellers, and `0` otherwise. -/
theorem example_294_4_a {B L : Finset U} (hBL : Disjoint B L)
    (R : Ordering (indivGame B L).N) (i : (indivGame B L).N) (hi : (i : U) ∈ L) :
    margContrib (indivGame B L) (predecessors R i) i =
      if (predecessors R i ∩ L).card < (predecessors R i ∩ B).card then 1 else 0 :=
  example_294_4_a_seller hBL hi (notMem_predecessors R i)

/-- The weights of the subset formula, times `C(m, k)`, are `1/(m + 1)`: every number `k` of
predecessors is equally likely. -/
theorem lim_choose_mul_weight {m k : ℕ} (hk : k ≤ m) :
    (m.choose k : ℝ) * ((k.factorial : ℝ) * ((m + 1 - k - 1).factorial : ℝ) /
      ((m + 1).factorial : ℝ)) = 1 / ((m : ℝ) + 1) := by
  have hc : ((m.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
      m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have he : m + 1 - k - 1 = m - k := by omega
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [he, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination hc

/-- The weights of the subset formula add up to `1`. -/
theorem lim_sum_weights {N : Finset U} {i : U} (hi : i ∈ N) :
    ∑ S ∈ (N.erase i).powerset, ((S.card.factorial : ℝ) *
      ((N.card - S.card - 1).factorial : ℝ) / (N.card.factorial : ℝ)) = 1 := by
  rw [Finset.sum_powerset_apply_card (f := fun k => (k.factorial : ℝ) *
    ((N.card - k - 1).factorial : ℝ) / (N.card.factorial : ℝ))]
  have hN : N.card = (N.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [hN]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [nsmul_eq_mul, lim_choose_mul_weight (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Example 294.4** (O&R, p. 295). `1 − φᵢ` for a seller `i` is the probability that her
predecessors contain at least as many sellers as buyers: with `Ω = N ∖ {i}`,
`1 − φᵢ = ∑_k w_k · #{S ⊆ Ω : |S| = k, 2|S ∩ B| ≤ k}`, `w_k = k!(|N| − k − 1)!/|N|!`. -/
theorem lim_one_sub_shapley_seller {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L) :
    1 - shapley (indivGame B L) i =
      ∑ k ∈ Finset.range (((B ∪ L).erase i).card + 1),
        ((k.factorial : ℝ) * (((B ∪ L).card - k - 1).factorial : ℝ) /
          ((B ∪ L).card.factorial : ℝ)) *
          ((((B ∪ L).erase i).powersetCard k).filter
            (fun S => 2 * (S ∩ B).card ≤ k)).card := by
  have hiN : i ∈ (indivGame B L).N := Finset.mem_union_right _ hi
  rw [shapley_eq_sum_subsets _ hiN, ← lim_sum_weights hiN, ← Finset.sum_sub_distrib]
  change ∑ S ∈ ((B ∪ L).erase i).powerset, _ = _
  rw [Finset.sum_powerset]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSΩ, hSk⟩ := Finset.mem_powersetCard.1 hS
  have hiS : i ∉ S := fun h => Finset.notMem_erase i _ (hSΩ h)
  have hadd := lim_card_inter_add hBL (hSΩ.trans (Finset.erase_subset _ _))
  have hNc : (indivGame B L).N = B ∪ L := rfl
  rw [example_294_4_a_seller hBL hi hiS, hSk, hNc]
  split_ifs with h1 h2 h2 <;> first | omega | simp

/-- **Example 294.4** (O&R, p. 295). A seller's Shapley value is at most `1`. -/
theorem lim_shapley_seller_le_one {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L) :
    shapley (indivGame B L) i ≤ 1 := by
  have h := lim_one_sub_shapley_seller hBL hi
  have : 0 ≤ 1 - shapley (indivGame B L) i := by
    rw [h]
    exact Finset.sum_nonneg fun k _ => by positivity
  linarith

/-- **Example 294.4(b)** (O&R, p. 295), quantitative form. For a seller `i` in the market with
buyers `B` and sellers `L` (`N = B ∪ L`), any integer `M ≥ 2` and any `δ > 0` with
`|B|/(|N| − 1) ≥ ½ + δ`: `1 − φᵢ ≤ M/|N| + 1/(4 M δ²)`. -/
theorem example_294_4_b_bound {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L)
    {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ : 0 < δ)
    (hδp : δ ≤ (B.card : ℝ) / (((B ∪ L).card : ℝ) - 1) - 1 / 2) :
    1 - shapley (indivGame B L) i ≤ M / (B ∪ L).card + 1 / (4 * M * δ ^ 2) := by
  have hiN : i ∈ B ∪ L := Finset.mem_union_right _ hi
  have hiB : i ∉ B := Finset.disjoint_right.1 hBL hi
  set Ω := (B ∪ L).erase i with hΩ
  set m := Ω.card with hm
  have hN : (B ∪ L).card = m + 1 := (Finset.card_erase_add_one hiN).symm
  have hBΩ : B ⊆ Ω := fun x hx => Finset.mem_erase.2
    ⟨fun e => hiB (e ▸ hx), Finset.mem_union_left _ hx⟩
  have hδ' : δ ≤ (B.card : ℝ) / m - 1 / 2 := by
    rw [hN] at hδp
    push_cast at hδp
    simpa using hδp
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [lim_one_sub_shapley_seller hBL hi, hN]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((k.factorial : ℝ) * ((m + 1 - k - 1).factorial : ℝ) / ((m + 1).factorial : ℝ)) *
        (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
      1 / ((m : ℝ) + 1) * (if k < M then 1 else 0) +
        1 / ((m : ℝ) + 1) * (1 / (4 * M * δ ^ 2)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hw := lim_choose_mul_weight hkm
    set w : ℝ := (k.factorial : ℝ) * ((m + 1 - k - 1).factorial : ℝ) / ((m + 1).factorial : ℝ)
      with hwdef
    have hw0 : 0 ≤ w := by positivity
    have hcard : (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
        (m.choose k : ℝ) := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun S => 2 * (S ∩ B).card ≤ k) (Ω.powersetCard k))
      rw [Finset.card_powersetCard] at this
      exact_mod_cast this
    have hpos : 0 ≤ 1 / ((m : ℝ) + 1) * (1 / (4 * M * δ ^ 2)) := by positivity
    split_ifs with hkM
    · have := mul_le_mul_of_nonneg_left hcard hw0
      rw [mul_comm w (m.choose k : ℝ), hw] at this
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hcheb := lim_chebyshev hBΩ hk2 hkm hδ hδ'
      have hkR : (M : ℝ) ≤ k := by exact_mod_cast (not_lt.1 hkM)
      have hkpos : (0 : ℝ) < k := by linarith
      have hbound : (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
          (m.choose k : ℝ) * (1 / (4 * M * δ ^ 2)) := by
        have hsq : (0 : ℝ) < (k * δ) ^ 2 := by positivity
        have h1 : (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
            (m.choose k : ℝ) * k / 4 / (k * δ) ^ 2 := by
          rw [le_div_iff₀ hsq]
          exact hcheb
        have hC : (0 : ℝ) ≤ m.choose k := by positivity
        calc _ ≤ _ := h1
          _ = (m.choose k : ℝ) * (1 / (4 * k * δ ^ 2)) := by field_simp
          _ ≤ (m.choose k : ℝ) * (1 / (4 * M * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
              (by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hkR)])) hC
      have := mul_le_mul_of_nonneg_left hbound hw0
      rw [← mul_assoc, mul_comm w (m.choose k : ℝ), hw] at this
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_boole]
  have hcnt : (((Finset.range (m + 1)).filter (fun k => k < M)).card : ℝ) ≤ M := by
    have : (Finset.range (m + 1)).filter (fun k => k < M) ⊆ Finset.range M := fun k hk =>
      Finset.mem_range.2 (Finset.mem_filter.1 hk).2
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact_mod_cast this
  push_cast
  have e : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * (1 / (4 * M * δ ^ 2))) =
      1 / (4 * M * δ ^ 2) := by field_simp
  rw [e]
  have : 1 / ((m : ℝ) + 1) * (((Finset.range (m + 1)).filter (fun k => k < M)).card : ℝ) ≤
      M / ((m : ℝ) + 1) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hcnt hm1.le
  linarith

/-- **Example 294.4(b)** (O&R, p. 295), the core estimate: in the `k`-fold replication of a
market with `b` buyers and `ℓ < b` sellers, `1 − φᵢ < ε` for every seller `i` once `k` is large
(`δ = (b − ℓ)/(2(b + ℓ))`, `M > 1/(2εδ²)`, `k > 2M/ε`). -/
theorem lim_market_eventually {b ℓ : ℕ} (hlb : ℓ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ B L : Finset U, Disjoint B L → B.card = k * b → L.card = k * ℓ →
      ∀ i ∈ L, 1 - shapley (indivGame B L) i < ε := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbl : (ℓ : ℝ) < b := by exact_mod_cast hlb
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  set δ : ℝ := (b - ℓ) / (2 * (b + ℓ)) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; apply div_pos <;> linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (2 * ε * δ ^ 2))
  have hMR : ((M0 + 2 : ℕ) : ℝ) = (M0 : ℝ) + 2 := by push_cast; ring
  have hM2 : 1 / (4 * ((M0 + 2 : ℕ) : ℝ) * δ ^ 2) < ε / 2 := by
    rw [hMR, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1 / (2 * ε * δ ^ 2) < (M0 : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * ((M0 + 2 : ℕ) : ℝ) / ε)
  refine ⟨K0 + 1, fun k hk B L hBL hB hL i hi => ?_⟩
  have hkR : (K0 : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hLpos : 0 < L.card := Finset.card_pos.2 ⟨i, hi⟩
  have hℓ1 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · rw [h, mul_zero] at hL; omega
    · exact h
  have hℓ1R : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hN : (B ∪ L).card = k * b + k * ℓ := by
    rw [Finset.card_union_of_disjoint hBL, hB, hL]
  have hNR : ((B ∪ L).card : ℝ) = k * (b + ℓ) := by rw [hN]; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by linarith [(Nat.cast_nonneg K0 : (0 : ℝ) ≤ K0)]
  have hδp : δ ≤ (B.card : ℝ) / (((B ∪ L).card : ℝ) - 1) - 1 / 2 := by
    rw [hNR, hB]
    push_cast
    have hpos : (0 : ℝ) < k * (b + ℓ) - 1 := by nlinarith
    have h1 : (b : ℝ) / (b + ℓ) ≤ k * b / (k * (b + ℓ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    have h2 : δ = b / (b + ℓ) - 1 / 2 := by
      rw [hδdef]; field_simp; ring
    linarith
  have hbound := example_294_4_b_bound hBL hi (by omega : 2 ≤ M0 + 2) hδ hδp
  have hMN : (((M0 + 2 : ℕ) : ℝ)) / (B ∪ L).card < ε / 2 := by
    rw [hNR, div_lt_iff₀ (by positivity)]
    have h1 : 2 * ((M0 + 2 : ℕ) : ℝ) / ε < k := by linarith
    rw [div_lt_iff₀ hε] at h1
    have h2 : (k : ℝ) ≤ k * (b + ℓ) := by nlinarith
    nlinarith
  linarith

/-- **Example 294.4(b)** (O&R, p. 295). In the `k`-fold replication of the market of
Example 260.1 with `b` buyers and `ℓ < b` sellers (any disjoint `B`, `L` with `|B| = kb`,
`|L| = kℓ`), the Shapley value of every seller converges to `1` as `k → ∞`. -/
theorem example_294_4_b {b ℓ : ℕ} (hlb : ℓ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ B L : Finset U, Disjoint B L → B.card = k * b → L.card = k * ℓ →
      ∀ i ∈ L, |shapley (indivGame B L) i - 1| < ε := by
  obtain ⟨K, hK⟩ := lim_market_eventually (U := U) hlb hε
  refine ⟨K, fun k hk B L hBL hB hL i hi => ?_⟩
  have h1 := hK k hk B L hBL hB hL i hi
  have h2 := lim_shapley_seller_le_one hBL hi
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Two buyers are interchangeable in the market game. -/
theorem lim_buyers_interchangeable {B L : Finset U} (hBL : Disjoint B L) {j j' : U}
    (hj : j ∈ B) (hj' : j' ∈ B) : IsInterchangeable (indivGame B L) j j' := by
  intro S hS
  have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_of_mem_erase (hS h))
  have hj'S : j' ∉ S := fun h => Finset.notMem_erase j' _ (hS h)
  rw [example_294_4_a_buyer hBL hj hjS, example_294_4_a_buyer hBL hj' hj'S]

/-- A buyer's Shapley value is nonnegative (her marginal contributions are `0` or `1`). -/
theorem lim_shapley_buyer_nonneg {B L : Finset U} (hBL : Disjoint B L) {j : U} (hj : j ∈ B) :
    0 ≤ shapley (indivGame B L) j := by
  rw [shapley_eq_sum_subsets _ (Finset.mem_union_left _ hj)]
  refine Finset.sum_nonneg fun S hS => ?_
  have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.1 hS h)
  rw [example_294_4_a_buyer hBL hj hjS]
  positivity

/-- **Example 294.4(b)** (O&R, p. 295), for buyers: in the `k`-fold replication the Shapley value
of every buyer converges to `0` (buyers are interchangeable and the total payoff is `kℓ`). -/
theorem example_294_4_b_buyer {b ℓ : ℕ} (hlb : ℓ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ B L : Finset U, Disjoint B L → B.card = k * b → L.card = k * ℓ →
      ∀ j ∈ B, |shapley (indivGame B L) j| < ε := by
  obtain ⟨K, hK⟩ := lim_market_eventually (U := U) hlb hε
  refine ⟨K, fun k hk B L hBL hB hL j hj => ?_⟩
  set G := indivGame B L with hG
  have h0 := lim_shapley_buyer_nonneg hBL hj
  rw [abs_of_nonneg h0]
  have heff := shapley_efficient G
  have hGN : G.N = B ∪ L := rfl
  have hv : G.v (B ∪ L) = L.card := by
    rw [hG]
    simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    have hBpos : 0 < B.card := Finset.card_pos.2 ⟨j, hj⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, zero_mul] at hB; omega
      · exact h
    have : L.card ≤ B.card := by rw [hB, hL]; exact Nat.mul_le_mul_left k hlb.le
    rw [min_eq_right this]
  rw [hGN, Finset.sum_union hBL, hv] at heff
  have hBsum : ∑ x ∈ B, shapley G x = B.card * shapley G j := by
    rw [Finset.sum_congr rfl fun x hx => shapley_eq_of_interchangeable G
      ⟨x, Finset.mem_union_left _ hx⟩ ⟨j, Finset.mem_union_left _ hj⟩
      (lim_buyers_interchangeable hBL hx hj), Finset.sum_const, nsmul_eq_mul]
  have hLsum : ∑ x ∈ L, (1 - shapley G x) ≤ ∑ _x ∈ L, ε :=
    Finset.sum_le_sum fun x hx => (hK k hk B L hBL hB hL x hx).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at hLsum
  have hBpos : 0 < B.card := Finset.card_pos.2 ⟨j, hj⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hB; omega
    · exact h
  have hLB : L.card < B.card := by rw [hB, hL]; exact Nat.mul_lt_mul_of_pos_left hlb hk
  have hLBR : (L.card : ℝ) < B.card := by exact_mod_cast hLB
  have hBR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hsol : (B.card : ℝ) * shapley G j ≤ L.card * ε := by linarith
  have hlt : (B.card : ℝ) * shapley G j < B.card * ε :=
    lt_of_le_of_lt hsol (mul_lt_mul_of_pos_right hLBR hε)
  exact lt_of_mul_lt_mul_left hlt hBR.le

/-- The buyers `{0, …, kb − 1}` of the concrete `k`-fold replicated market on `ℕ`. -/
def marketBuyers (b k : ℕ) : Finset ℕ :=
  Finset.range (k * b)

/-- The sellers `{kb, …, kb + kℓ − 1}` of the concrete `k`-fold replicated market on `ℕ`. -/
def marketSellers (b ℓ k : ℕ) : Finset ℕ :=
  Finset.Ico (k * b) (k * b + k * ℓ)

/-- The concrete buyers and sellers are disjoint, with `kb` and `kℓ` members. -/
theorem market_facts (b ℓ k : ℕ) :
    Disjoint (marketBuyers b k) (marketSellers b ℓ k) ∧ (marketBuyers b k).card = k * b ∧
      (marketSellers b ℓ k).card = k * ℓ := by
  refine ⟨Finset.disjoint_left.2 fun x hx hx' => ?_, Finset.card_range _, ?_⟩
  · simp only [marketBuyers, marketSellers, Finset.mem_range, Finset.mem_Ico] at hx hx'
    omega
  · rw [marketSellers, Nat.card_Ico]
    omega

/-- **Example 294.4(b)** (O&R, p. 295), as a limit, for the concrete replicated market on `ℕ`
with `b` buyers and `1 ≤ ℓ < b` sellers per replica: the Shapley value of seller `kb` tends to
`1` and that of buyer `0` tends to `0` as `k → ∞`. -/
theorem example_294_4_b_tendsto {b ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlb : ℓ < b) :
    Filter.Tendsto (fun k => shapley (indivGame (marketBuyers b k) (marketSellers b ℓ k)) (k * b))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun k => shapley (indivGame (marketBuyers b k) (marketSellers b ℓ k)) 0)
      Filter.atTop (nhds 0) := by
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := example_294_4_b (U := ℕ) hlb hε
    refine ⟨max K 1, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := market_facts b ℓ k
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hi : k * b ∈ marketSellers b ℓ k := by
      simp only [marketSellers, Finset.mem_Ico, le_refl, true_and]
      have : 1 ≤ k * ℓ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      omega
    rw [Real.dist_eq]
    exact hK k (le_of_max_le_left hk) _ _ h1 h2 h3 _ hi
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := example_294_4_b_buyer (U := ℕ) hlb hε
    refine ⟨max K 1, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := market_facts b ℓ k
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hj : 0 ∈ marketBuyers b k := by
      simp only [marketBuyers, Finset.mem_range]
      exact Nat.mul_pos (by omega) (by omega)
    rw [Real.dist_eq, sub_zero]
    exact hK k (le_of_max_le_left hk) _ _ h1 h2 h3 _ hj

/-! ### Exercise 295.4: two large parties and many small ones -/

/-- **Exercise 295.4** (O&R, p. 295). Seat shares with `n = t + 2` parties: parties `0` and `1`
have `1/3` of the seats each, the other `t` parties share the remaining `1/3` equally. -/
noncomputable def parlWeight (t : ℕ) (i : Fin (t + 2)) : ℝ :=
  if i = 0 ∨ i = 1 then 1 / 3 else 1 / (3 * t)

/-- **Exercise 295.4** (O&R, p. 295). The parliament as a weighted majority game (project 14's
`wmGame`) with quota `½ + 1/(6t)`, half a small party's seats above one half: a coalition wins
iff it has a strict majority of the seats (`parlGame_v_eq_one_iff`). -/
noncomputable def parlGame (t : ℕ) : TUGame (Fin (t + 2)) :=
  wmGame Finset.univ (parlWeight t) (1 / 2 + 1 / (6 * t))

/-- The `t` small parties `2, …, t + 1`. -/
def parlSmall (t : ℕ) : Finset (Fin (t + 2)) :=
  (Finset.univ.erase 0).erase 1

/-- There are `t` small parties. -/
theorem parlSmall_card (t : ℕ) : (parlSmall t).card = t := by
  rw [parlSmall, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- `0` is not a small party. -/
theorem zero_notMem_parlSmall (t : ℕ) : (0 : Fin (t + 2)) ∉ parlSmall t := fun h =>
  Finset.notMem_erase 0 _ (Finset.mem_of_mem_erase h)

/-- `1` is not a small party. -/
theorem one_notMem_parlSmall (t : ℕ) : (1 : Fin (t + 2)) ∉ parlSmall t :=
  Finset.notMem_erase 1 _

/-- A small party has `1/(3t)` of the seats. -/
theorem parlWeight_small {t : ℕ} {i : Fin (t + 2)} (hi : i ∈ parlSmall t) :
    parlWeight t i = 1 / (3 * t) := by
  have h0 : i ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  have h1 : i ≠ 1 := Finset.ne_of_mem_erase hi
  simp only [parlWeight, h0, h1, or_self, ↓reduceIte]

/-- The large parties have `1/3` of the seats each. -/
theorem parlWeight_large (t : ℕ) : parlWeight t 0 = 1 / 3 ∧ parlWeight t 1 = 1 / 3 := by
  simp [parlWeight]

/-- The seats of a set of small parties. -/
theorem parl_sum_small {t : ℕ} {S : Finset (Fin (t + 2))} (hS : S ⊆ parlSmall t) :
    ∑ i ∈ S, parlWeight t i = S.card * (1 / (3 * t)) := by
  rw [Finset.sum_congr rfl fun i hi => parlWeight_small (hS hi), Finset.sum_const, nsmul_eq_mul]

/-- The quota condition for a coalition with `L` large and `j` small parties:
`½ + 1/(6t) ≤ L/3 + j/(3t)` iff `3t + 1 ≤ 2Lt + 2j`. -/
theorem parl_quota_iff {t : ℕ} (ht : 1 ≤ t) (L j : ℕ) :
    (1 / 2 + 1 / (6 * t) ≤ (L : ℝ) * (1 / 3) + j * (1 / (3 * t))) ↔
      3 * t + 1 ≤ 2 * L * t + 2 * j := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have key : (L : ℝ) * (1 / 3) + j * (1 / (3 * t)) - (1 / 2 + 1 / (6 * t)) =
      (((2 * L * t + 2 * j : ℕ) : ℝ) - ((3 * t + 1 : ℕ) : ℝ)) / (6 * t) := by
    push_cast
    field_simp
    ring
  rw [← sub_nonneg, key, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  exact Nat.cast_le

/-- Strict majority for a coalition with `L` large and `j` small parties:
`½ < L/3 + j/(3t)` iff `3t < 2Lt + 2j`. -/
theorem parl_strict_iff {t : ℕ} (ht : 1 ≤ t) (L j : ℕ) :
    (1 / 2 < (L : ℝ) * (1 / 3) + j * (1 / (3 * t))) ↔ 3 * t < 2 * L * t + 2 * j := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have key : (L : ℝ) * (1 / 3) + j * (1 / (3 * t)) - 1 / 2 =
      (((2 * L * t + 2 * j : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) / (6 * t) := by
    push_cast
    field_simp
    ring
  rw [← sub_pos, key, lt_div_iff₀ (by positivity), zero_mul, sub_pos]
  exact Nat.cast_lt

/-- The seats of a coalition: `|S ∩ {0, 1}|/3 + |S ∖ {0, 1}|/(3t)`. -/
theorem parl_sum (t : ℕ) (S : Finset (Fin (t + 2))) :
    ∑ i ∈ S, parlWeight t i = ((S.filter fun i => i = 0 ∨ i = 1).card : ℝ) * (1 / 3) +
      ((S.filter fun i => ¬(i = 0 ∨ i = 1)).card : ℝ) * (1 / (3 * t)) := by
  simp only [parlWeight]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- **Exercise 295.4** (O&R, p. 295), the modelling choice: in `parlGame t` (`t ≥ 1`) a
coalition wins iff it holds a strict majority of the seats. -/
theorem parlGame_v_eq_one_iff {t : ℕ} (ht : 1 ≤ t) (S : Finset (Fin (t + 2))) :
    (parlGame t).v S = 1 ↔ 1 / 2 < ∑ i ∈ S, parlWeight t i := by
  rw [parlGame, wm_v_eq_one_iff, parl_sum, parl_quota_iff ht, parl_strict_iff ht]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨?_, by omega⟩
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp at h

/-- **Exercise 295.4** (O&R, p. 295), the imprecision of "majority": for `n = 4` the coalition of a
large party and a small party holds exactly half of the seats, so the weak quota `w(S) ≥ ½` and
strict majority differ. -/
theorem exercise_295_4_tie :
    ∑ i ∈ ({0, 2} : Finset (Fin (2 + 2))), parlWeight 2 i = 1 / 2 := by
  rw [Finset.sum_pair (by decide)]
  simp [parlWeight]
  norm_num

/-- The marginal contribution of party `0` to a set `S` of `j` small parties is `1` iff
`t < 2j`. -/
theorem parl_margContrib_small {t : ℕ} (ht : 1 ≤ t) {S : Finset (Fin (t + 2))}
    (hS : S ⊆ parlSmall t) :
    margContrib (parlGame t) S 0 = if t < 2 * S.card then 1 else 0 := by
  have h0S : (0 : Fin (t + 2)) ∉ S := fun h => zero_notMem_parlSmall t (hS h)
  have hj : S.card ≤ t := (Finset.card_le_card hS).trans (parlSmall_card t).le
  have hsum0 : ∑ i ∈ insert 0 S, parlWeight t i =
      ((1 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [Finset.sum_insert h0S, parl_sum_small hS, (parlWeight_large t).1]
    push_cast
    ring
  have hsum : ∑ i ∈ S, parlWeight t i = ((0 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [parl_sum_small hS]
    push_cast
    ring
  have hA := parl_quota_iff ht 1 S.card
  have hB := parl_quota_iff ht 0 S.card
  have v1 : (parlGame t).v (insert 0 S) = if t < 2 * S.card then 1 else 0 := by
    rw [parlGame, wm_v, hsum0]
    split_ifs with h1 h2
    · rfl
    · exact absurd (by have := hA.1 h1.2; omega : t < 2 * S.card) h2
    · exact absurd ⟨Finset.insert_nonempty _ _, hA.2 (by omega)⟩ h1
    · rfl
  have v0 : (parlGame t).v S = 0 := by
    rw [parlGame, wm_v, hsum]
    split_ifs with h1
    · exfalso
      have := hB.1 h1.2
      omega
    · rfl
  rw [margContrib, v1, v0, sub_zero]

/-- The marginal contribution of party `0` to party `1` together with a set `S` of `j` small
parties is `1` iff `2j ≤ t`. -/
theorem parl_margContrib_large {t : ℕ} (ht : 1 ≤ t) {S : Finset (Fin (t + 2))}
    (hS : S ⊆ parlSmall t) :
    margContrib (parlGame t) (insert 1 S) 0 = if 2 * S.card ≤ t then 1 else 0 := by
  have h0S : (0 : Fin (t + 2)) ∉ S := fun h => zero_notMem_parlSmall t (hS h)
  have h1S : (1 : Fin (t + 2)) ∉ S := fun h => one_notMem_parlSmall t (hS h)
  have h01 : (0 : Fin (t + 2)) ∉ insert 1 S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨zero_ne_one, h0S⟩
  have hsum1 : ∑ i ∈ insert 1 S, parlWeight t i =
      ((1 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [Finset.sum_insert h1S, parl_sum_small hS, (parlWeight_large t).2]
    push_cast
    ring
  have hsum2 : ∑ i ∈ insert 0 (insert 1 S), parlWeight t i =
      ((2 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [Finset.sum_insert h01, hsum1, (parlWeight_large t).1]
    push_cast
    ring
  have hA := parl_quota_iff ht 1 S.card
  have hC := parl_quota_iff ht 2 S.card
  have v1 : (parlGame t).v (insert 1 S) = if t < 2 * S.card then 1 else 0 := by
    rw [parlGame, wm_v, hsum1]
    split_ifs with h1 h2
    · rfl
    · exact absurd (by have := hA.1 h1.2; omega : t < 2 * S.card) h2
    · exact absurd ⟨Finset.insert_nonempty _ _, hA.2 (by omega)⟩ h1
    · rfl
  have v2 : (parlGame t).v (insert 0 (insert 1 S)) = 1 := by
    rw [parlGame, wm_v, hsum2]
    split_ifs with h1
    · rfl
    · exact absurd ⟨Finset.insert_nonempty _ _, hC.2 (by nlinarith)⟩ h1
  rw [margContrib, v1, v2]
  split_ifs <;> first | omega | norm_num

omit [DecidableEq U] in
/-- A sum over the subsets of `X` of a function of their size. -/
theorem lim_sum_powerset_card {X : Finset U} (f : Finset U → ℝ) (F : ℕ → ℝ)
    (h : ∀ S ⊆ X, f S = F S.card) :
    ∑ S ∈ X.powerset, f S = ∑ k ∈ Finset.range (X.card + 1), (X.card.choose k : ℝ) * F k := by
  rw [Finset.sum_congr rfl fun S hS => h S (Finset.mem_powerset.1 hS),
    Finset.sum_powerset_apply_card]
  simp only [nsmul_eq_mul]

/-- **Exercise 295.4(a)** (O&R, p. 295), exact formula. For `t ≥ 1` small parties,
`φ₀ = (1/((t + 1)(t + 2))) ∑_{j=0}^{t} g(j)` with `g(j) = j + 1` if `2j ≤ t` (party `0` is pivotal
after party `1` and `j` small parties) and `g(j) = t + 1 − j` if `2j > t` (pivotal after `j` small
parties alone). -/
theorem exercise_295_4_formula {t : ℕ} (ht : 1 ≤ t) :
    shapley (parlGame t) 0 = (∑ j ∈ Finset.range (t + 1),
      if 2 * j ≤ t then (j : ℝ) + 1 else (t : ℝ) + 1 - j) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  have hN : (parlGame t).N = Finset.univ := rfl
  have hE : (parlGame t).N.erase 0 = insert 1 (parlSmall t) := by
    rw [hN, parlSmall, Finset.insert_erase (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩)]
  have hNc : (parlGame t).N.card = t + 2 := by rw [hN, Finset.card_univ, Fintype.card_fin]
  rw [shapley_eq_sum_subsets _ (Finset.mem_univ 0), hE,
    Finset.sum_powerset_insert (one_notMem_parlSmall t), hNc]
  have e1 : ∑ S ∈ (parlSmall t).powerset, (S.card.factorial : ℝ) *
      ((t + 2 - S.card - 1).factorial : ℝ) / ((t + 2).factorial : ℝ) *
        margContrib (parlGame t) S 0 =
      ∑ k ∈ Finset.range ((parlSmall t).card + 1), ((parlSmall t).card.choose k : ℝ) *
        ((k.factorial : ℝ) * ((t + 2 - k - 1).factorial : ℝ) / ((t + 2).factorial : ℝ) *
          (if t < 2 * k then 1 else 0)) :=
    lim_sum_powerset_card _ _ fun S hS => by rw [parl_margContrib_small ht hS]
  have e2 : ∑ S ∈ (parlSmall t).powerset, ((insert 1 S).card.factorial : ℝ) *
      ((t + 2 - (insert 1 S).card - 1).factorial : ℝ) / ((t + 2).factorial : ℝ) *
        margContrib (parlGame t) (insert 1 S) 0 =
      ∑ k ∈ Finset.range ((parlSmall t).card + 1), ((parlSmall t).card.choose k : ℝ) *
        (((k + 1).factorial : ℝ) * ((t + 2 - (k + 1) - 1).factorial : ℝ) /
          ((t + 2).factorial : ℝ) * (if 2 * k ≤ t then 1 else 0)) :=
    lim_sum_powerset_card _ _ fun S hS => by
      rw [parl_margContrib_large ht hS,
        Finset.card_insert_of_notMem fun h => one_notMem_parlSmall t (hS h)]
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.sum_div, parlSmall_card]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨d, rfl⟩ : ∃ d, t = k + d := ⟨t - k, by
    have := Finset.mem_range.1 hk; omega⟩
  have hc : (((k + d).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (d.factorial : ℝ) =
      ((k + d).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k d)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hf : ((k + d).factorial : ℝ) ≠ 0 := by positivity
  have hC0 : (((k + d).choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right k d)).ne'
  rw [show k + d + 2 - k - 1 = d + 1 by omega, show k + d + 2 - (k + 1) - 1 = d by omega,
    show k + d + 2 = (k + d + 1) + 1 by ring, Nat.factorial_succ (k + d + 1),
    Nat.factorial_succ (k + d), Nat.factorial_succ d, Nat.factorial_succ k]
  by_cases h : 2 * k ≤ k + d
  · have h' : ¬ k + d < 2 * k := by omega
    simp only [h, h', ↓reduceIte, mul_zero, mul_one, zero_add]
    push_cast at hc ⊢
    rw [← hc]
    field_simp
    ring
  · have h' : k + d < 2 * k := by omega
    simp only [h, h', ↓reduceIte, mul_zero, mul_one, add_zero]
    push_cast at hc ⊢
    rw [← hc]
    field_simp
    ring

/-- `∑_{j<n} (j + 1) = n(n + 1)/2`. -/
theorem lim_sum_range_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `∑_{j<n} (n − j) = n(n + 1)/2`. -/
theorem lim_sum_range_rev (n : ℕ) :
    ∑ j ∈ Finset.range n, ((n : ℝ) - j) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rw [Finset.sum_congr rfl fun (j : ℕ) _ => (show (n : ℝ) + 1 - j = ((n : ℝ) - j) + 1 by ring),
      Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- **Exercise 295.4(a)** (O&R, p. 295), even `t = 2h` (an even number `n = 2h + 2` of parties):
`φ₀ = (h + 1)/(2(2h + 1)) = n/(4(n − 1))`. -/
theorem exercise_295_4_even {h : ℕ} (hh : 1 ≤ h) :
    shapley (parlGame (2 * h)) 0 = ((h : ℝ) + 1) / (2 * (2 * h + 1)) := by
  rw [exercise_295_4_formula (by omega : 1 ≤ 2 * h), show 2 * h + 1 = (h + 1) + h by ring,
    Finset.sum_range_add]
  have s1 : ∑ j ∈ Finset.range (h + 1),
      (if 2 * j ≤ 2 * h then (j : ℝ) + 1 else ((2 * h : ℕ) : ℝ) + 1 - j) =
        ∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      simp only [show 2 * j ≤ 2 * h by omega, ↓reduceIte]
  have s2 : ∑ x ∈ Finset.range h,
      (if 2 * (h + 1 + x) ≤ 2 * h then ((h + 1 + x : ℕ) : ℝ) + 1
        else ((2 * h : ℕ) : ℝ) + 1 - ((h + 1 + x : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range h, ((h : ℝ) - x) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [show ¬ 2 * (h + 1 + x) ≤ 2 * h by omega, ↓reduceIte]
      push_cast
      ring
  rw [s1, s2, lim_sum_range_succ, lim_sum_range_rev]
  push_cast
  field_simp
  ring

/-- **Exercise 295.4(a)** (O&R, p. 295), odd `t = 2h + 1` (an odd number `n = 2h + 3` of
parties): `φ₀ = (h + 2)/(2(2h + 3)) = (n + 1)/(4n)`. -/
theorem exercise_295_4_odd (h : ℕ) :
    shapley (parlGame (2 * h + 1)) 0 = ((h : ℝ) + 2) / (2 * (2 * h + 3)) := by
  rw [exercise_295_4_formula (by omega : 1 ≤ 2 * h + 1),
    show 2 * h + 1 + 1 = (h + 1) + (h + 1) by ring, Finset.sum_range_add]
  have s1 : ∑ j ∈ Finset.range (h + 1),
      (if 2 * j ≤ 2 * h + 1 then (j : ℝ) + 1 else ((2 * h + 1 : ℕ) : ℝ) + 1 - j) =
        ∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      simp only [show 2 * j ≤ 2 * h + 1 by omega, ↓reduceIte]
  have s2 : ∑ x ∈ Finset.range (h + 1),
      (if 2 * (h + 1 + x) ≤ 2 * h + 1 then ((h + 1 + x : ℕ) : ℝ) + 1
        else ((2 * h + 1 : ℕ) : ℝ) + 1 - ((h + 1 + x : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range (h + 1), (((h + 1 : ℕ) : ℝ) - x) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [show ¬ 2 * (h + 1 + x) ≤ 2 * h + 1 by omega, ↓reduceIte]
      push_cast
      ring
  rw [s1, s2, lim_sum_range_succ, lim_sum_range_rev]
  push_cast
  field_simp
  ring

/-- **Exercise 295.4(a)** (O&R, p. 295), estimate: for every `t ≥ 1`,
`¼ < φ₀ ≤ ¼ + 1/(4(t + 1))`. -/
theorem exercise_295_4_a_bound {t : ℕ} (ht : 1 ≤ t) :
    1 / 4 < shapley (parlGame t) 0 ∧
      shapley (parlGame t) 0 ≤ 1 / 4 + 1 / 4 * (1 / ((t : ℝ) + 1)) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [exercise_295_4_even (by omega : 1 ≤ h)]
    have hR : (0 : ℝ) ≤ h := by positivity
    push_cast
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
  · rw [exercise_295_4_odd h]
    have hR : (0 : ℝ) ≤ h := by positivity
    push_cast
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith

/-- **Exercise 295.4(a)** (O&R, p. 295). As the number of small parties `t = n − 2` tends to
infinity, the Shapley value of the large party `0` tends to `1/4`. -/
theorem exercise_295_4_a :
    Filter.Tendsto (fun t => shapley (parlGame t) 0) Filter.atTop (nhds (1 / 4)) := by
  have hup : Filter.Tendsto (fun t : ℕ => 1 / 4 + 1 / 4 * (1 / ((t : ℝ) + 1))) Filter.atTop
      (nhds (1 / 4)) := by
    have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)).const_add
      (1 / 4)
    rw [mul_zero, add_zero] at h0
    exact h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (exercise_295_4_a_bound ht).1.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (exercise_295_4_a_bound ht).2

/-- The two large parties are interchangeable. -/
theorem parl_shapley_one_eq (t : ℕ) : shapley (parlGame t) 1 = shapley (parlGame t) 0 :=
  shapley_eq_of_interchangeable (parlGame t) ⟨1, Finset.mem_univ _⟩ ⟨0, Finset.mem_univ _⟩
    (wmGame_interchangeable _ _ _ (by rw [(parlWeight_large t).1, (parlWeight_large t).2]))

/-- **Exercise 295.4(a)** (O&R, p. 295), for the other large party `1`. -/
theorem exercise_295_4_a_one :
    Filter.Tendsto (fun t => shapley (parlGame t) 1) Filter.atTop (nhds (1 / 4)) := by
  simpa only [parl_shapley_one_eq] using exercise_295_4_a

/-- The small parties together get `1 − 2φ₀`. -/
theorem parl_sum_small_shapley {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ parlSmall t, shapley (parlGame t) i = 1 - 2 * shapley (parlGame t) 0 := by
  have heff := shapley_efficient (parlGame t)
  have hN : (parlGame t).N = insert 0 (insert 1 (parlSmall t)) := by
    rw [parlSmall, Finset.insert_erase (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩),
      Finset.insert_erase (Finset.mem_univ _)]
    rfl
  have h01 : (0 : Fin (t + 2)) ∉ insert 1 (parlSmall t) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨zero_ne_one, zero_notMem_parlSmall t⟩
  have hv : (parlGame t).v (parlGame t).N = 1 := by
    rw [parlGame_v_eq_one_iff ht, hN, Finset.sum_insert h01,
      Finset.sum_insert (one_notMem_parlSmall t), parl_sum_small le_rfl, parlSmall_card,
      (parlWeight_large t).1, (parlWeight_large t).2]
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    field_simp
    norm_num
  rw [hv, hN, Finset.sum_insert h01, Finset.sum_insert (one_notMem_parlSmall t),
    parl_shapley_one_eq] at heff
  linarith

/-- **Exercise 295.4(b)** (O&R, p. 295), the merged parliament: if the small parties form one
party, the three parties have `1/3` of the seats each (this is `parlGame 1`), and each gets
Shapley value `1/3`. -/
theorem exercise_295_4_b_merged (i : Fin (1 + 2)) : shapley (parlGame 1) i = 1 / 3 := by
  have h0 : shapley (parlGame 1) 0 = 1 / 3 := by
    have h : shapley (parlGame 1) 0 = (((0 : ℕ) : ℝ) + 2) / (2 * (2 * ((0 : ℕ) : ℝ) + 3)) :=
      exercise_295_4_odd 0
    rw [h]
    norm_num
  have hs := parl_sum_small_shapley (t := 1) le_rfl
  have hsmall : parlSmall 1 = {2} := by decide
  rw [hsmall, Finset.sum_singleton, h0] at hs
  have h1 := parl_shapley_one_eq 1
  rw [h0] at h1
  fin_cases i
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk]
    rw [show (2 : Fin (1 + 2)) = 2 from rfl, hs]
    norm_num

/-- **Exercise 295.4(b)** (O&R, p. 295). With `t ≥ 3` small parties (`n ≥ 5`), merging into one
party is NOT desirable for the small parties according to the Shapley value: their total payoff
`1 − 2φ₀` exceeds the `1/3` the united party would get. -/
theorem exercise_295_4_b {t : ℕ} (ht : 3 ≤ t) :
    shapley (parlGame 1) 2 < ∑ i ∈ parlSmall t, shapley (parlGame t) i := by
  rw [exercise_295_4_b_merged, parl_sum_small_shapley (by omega)]
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [exercise_295_4_even (by omega : 1 ≤ h)]
    have hR : (2 : ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [exercise_295_4_odd h]
    have hR : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- **Exercise 295.4(b)** (O&R, p. 295), the small cases: with `t = 1` or `t = 2` small parties
(`n = 3, 4`) the small parties are indifferent: their total is exactly `1/3`. -/
theorem exercise_295_4_b_small :
    ∑ i ∈ parlSmall 1, shapley (parlGame 1) i = shapley (parlGame 1) 2 ∧
      ∑ i ∈ parlSmall 2, shapley (parlGame 2) i = shapley (parlGame 1) 2 := by
  have h1 : shapley (parlGame 1) 0 = (((0 : ℕ) : ℝ) + 2) / (2 * (2 * ((0 : ℕ) : ℝ) + 3)) :=
    exercise_295_4_odd 0
  have h2 : shapley (parlGame 2) 0 = (((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 1)) :=
    exercise_295_4_even le_rfl
  rw [exercise_295_4_b_merged, parl_sum_small_shapley le_rfl,
    parl_sum_small_shapley (by norm_num : 1 ≤ 2), h1, h2]
  norm_num

/-- **Exercise 295.4(b)** (O&R, p. 295), limit form: the small parties' total Shapley value tends
to `1 − 2 · ¼ = ½ > ⅓`. -/
theorem exercise_295_4_b_limit :
    Filter.Tendsto (fun t => ∑ i ∈ parlSmall t, shapley (parlGame t) i) Filter.atTop
      (nhds (1 / 2)) := by
  have h : Filter.Tendsto (fun t => 1 - 2 * shapley (parlGame t) 0) Filter.atTop
      (nhds (1 - 2 * (1 / 4))) :=
    (exercise_295_4_a.const_mul 2).const_sub 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  exact (parl_sum_small_shapley ht).symm

end OR.ShapleyValue
