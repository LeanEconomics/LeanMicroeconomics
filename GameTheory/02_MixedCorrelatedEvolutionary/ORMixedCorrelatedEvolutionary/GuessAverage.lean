/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.CorrelatedEquilibrium

/-!
# Guess the average (Exercise 35.1)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.1.2, Exercise 35.1 (p. 35).

Each of `n` people announces a number in `{1, …, K}`; a prize of `1` is split equally among the
people whose number is closest to `2/3` of the average number. We index the players by `Fin n`
and the announcements by `Fin K` (the action `k` announces `k + 1`, `gtaNum`). Multiplying all
distances by `3n`, player `j`'s distance is `gtaDev s j = |3n·aⱼ - 2 Σₖ aₖ|`
(`gtaDev_eq_dist`), the winners are `gtaWinners s` and the payoff is `gtaPayoff`; the game is
`gtaGame n K`.

* **Exercise 35.1.** For `n ≥ 2` and `K ≥ 1` the game has a unique mixed strategy Nash
  equilibrium, and it is pure: every player announces `1` (`exercise_35_1`,
  `exercise_35_1_unique`, `exercise_35_1_isMixedNE`, `exercise_35_1_pure`).
* **The proof.** (a) Against any profile of the others, a player who copies a suitable other
  player is among the winners (`gta_copy_wins`), so in equilibrium every player has a deviation
  with positive payoff, hence every support action has positive payoff. (b) If `M ≥ 2` is the
  largest announcement in any support, held by player `i`, then announcing `M - 1` instead is
  weakly better against every profile in which nobody exceeds `M`, and strictly better whenever
  `M` wins: the highest announcement never wins alone, and after lowering it `i` wins alone
  (`gta_lower_gains`). With (a) this contradicts Lemma 33.2. Existence is Proposition 33.1.
* **Corrections.** The book's "n people" needs `n ≥ 2`: with one player every mixed strategy is
  an equilibrium (`exercise_35_1_one_player`, `exercise_35_1_printed_false`); and `K ≥ 1`
  (with `K = 0` there is no strategy, `exercise_35_1_K_zero`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

variable {n K : ℕ}

/-! ### The game -/

/-- The number `k + 1 ∈ {1, …, K}` announced by player `j` in the profile `s`. -/
def gtaNum (s : Fin n → Fin K) (j : Fin n) : ℤ := ((s j : ℕ) : ℤ) + 1

/-- The sum `Σⱼ aⱼ` of the announced numbers. -/
def gtaTot (s : Fin n → Fin K) : ℤ := ∑ j, gtaNum s j

/-- `3n` times the distance between player `j`'s number and `2/3` of the average:
`|3n·aⱼ - 2 Σₖ aₖ|`. -/
def gtaDev (s : Fin n → Fin K) (j : Fin n) : ℤ := |3 * (n : ℤ) * gtaNum s j - 2 * gtaTot s|

/-- The people whose number is closest to `2/3` of the average. -/
def gtaWinners (s : Fin n → Fin K) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∀ k, gtaDev s j ≤ gtaDev s k

/-- The prize of `1` split equally among the winners. -/
noncomputable def gtaPayoff (i : Fin n) (s : Fin n → Fin K) : ℝ :=
  if i ∈ gtaWinners s then 1 / ((gtaWinners s).card : ℝ) else 0

/-- **Exercise 35.1** (O&R, p. 35). The strategic game *Guess the average*: `n` players, actions
`{1, …, K}` (as `Fin K`), payoffs `gtaPayoff`. -/
noncomputable def gtaGame (n K : ℕ) : NormalForm (Fin n) fun _ => Fin K :=
  ⟨fun i s => gtaPayoff i s⟩

/-- `gtaDev` is `3n` times the distance between `aⱼ` and `2/3` of the average `(Σₖ aₖ)/n`. -/
theorem gtaDev_eq_dist (hn : 0 < n) (s : Fin n → Fin K) (j : Fin n) :
    (gtaDev s j : ℝ) =
      3 * n * |((s j : ℕ) + 1 : ℝ) - 2 / 3 * ((∑ k, ((s k : ℕ) + 1 : ℝ)) / n)| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) ≤ 3 * n := by positivity
  rw [← abs_of_nonneg h3, ← abs_mul, gtaDev, gtaTot, gtaNum]
  push_cast
  congr 1
  simp only [gtaNum]
  push_cast
  field_simp

/-- A player wins iff her distance is minimal. -/
theorem mem_gtaWinners (s : Fin n → Fin K) (j : Fin n) :
    j ∈ gtaWinners s ↔ ∀ k, gtaDev s j ≤ gtaDev s k := by
  simp [gtaWinners]

/-- The payoffs are nonnegative. -/
theorem gtaPayoff_nonneg (i : Fin n) (s : Fin n → Fin K) : 0 ≤ gtaPayoff i s := by
  unfold gtaPayoff
  split_ifs
  · positivity
  · exact le_rfl

/-- A player has a positive payoff iff she is among the winners. -/
theorem gtaPayoff_pos_iff (i : Fin n) (s : Fin n → Fin K) :
    0 < gtaPayoff i s ↔ i ∈ gtaWinners s := by
  unfold gtaPayoff
  split_ifs with h
  · have : 0 < (gtaWinners s).card := Finset.card_pos.mpr ⟨i, h⟩
    simp only [h, iff_true]
    positivity
  · simp [h]

/-- A winner who shares the prize with another winner gets at most `1/2`. -/
theorem gtaPayoff_le_half {i j : Fin n} {s : Fin n → Fin K} (hi : i ∈ gtaWinners s)
    (hj : j ∈ gtaWinners s) (hij : j ≠ i) : gtaPayoff i s ≤ 1 / 2 := by
  have hc : 1 < (gtaWinners s).card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij.symm⟩
  have hc' : (2 : ℝ) ≤ (gtaWinners s).card := by exact_mod_cast hc
  simp only [gtaPayoff, hi, ↓reduceIte]
  exact one_div_le_one_div_of_le (by norm_num) hc'

/-- A player who is strictly closer than everybody else wins the whole prize. -/
theorem gtaPayoff_eq_one {i : Fin n} {s : Fin n → Fin K}
    (h : ∀ j, j ≠ i → gtaDev s i < gtaDev s j) : gtaPayoff i s = 1 := by
  have hi : i ∈ gtaWinners s := by
    rw [mem_gtaWinners]
    intro k
    by_cases hk : k = i
    · rw [hk]
    · exact (h k hk).le
  have hW : gtaWinners s = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun x hx => ?_⟩
    by_contra hxi
    exact absurd ((mem_gtaWinners s x).mp hx i) (not_le.mpr (h x hxi))
  simp [gtaPayoff, hW]

/-! ### Sums over the other players -/

/-- `Σⱼ aⱼ = aᵢ + Σ_{j ≠ i} aⱼ`. -/
theorem gtaTot_eq (s : Fin n → Fin K) (i : Fin n) :
    gtaTot s = gtaNum s i + ∑ j ∈ Finset.univ.erase i, gtaNum s j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm

/-- Replacing player `i`'s action does not change the others' numbers. -/
theorem gtaNum_update_of_ne (s : Fin n → Fin K) {i j : Fin n} (b : Fin K) (h : j ≠ i) :
    gtaNum (update s i b) j = gtaNum s j := by
  simp [gtaNum, update_of_ne h]

/-- The others' total after a unilateral change by player `i`. -/
theorem gtaTot_update (s : Fin n → Fin K) (i : Fin n) (b : Fin K) :
    gtaTot (update s i b) = ((b : ℕ) : ℤ) + 1 + ∑ j ∈ Finset.univ.erase i, gtaNum s j := by
  rw [gtaTot_eq _ i]
  congr 1
  · simp [gtaNum]
  · exact Finset.sum_congr rfl fun j hj => gtaNum_update_of_ne s b (Finset.ne_of_mem_erase hj)

/-! ### Copying a suitable player wins -/

/-- Against any profile of the others (`n ≥ 2`), player `i` is among the winners if she copies
the number of the other player `k` whose number is closest to the fixed point
`2 Σ_{j ≠ i} aⱼ / (3n - 2)`. -/
theorem gta_copy_wins (hn : 2 ≤ n) (s : Fin n → Fin K) (i : Fin n) :
    ∃ k, k ≠ i ∧ i ∈ gtaWinners (update s i (s k)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ Finset.univ.erase i, gtaNum s j := ⟨_, rfl⟩
  set p : Fin n → ℤ := fun j => (3 * (n : ℤ) - 2) * gtaNum s j - 2 * T with hp
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun j => |p j|) hne
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  refine ⟨k, hki, (mem_gtaWinners _ _).mpr fun j => ?_⟩
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have htot : gtaTot (update s i (s k)) = gtaNum s k + T := by
    rw [gtaTot_update, hT]
    rfl
  have hdi : gtaDev (update s i (s k)) i = |p k| := by
    rw [gtaDev, htot]
    simp only [gtaNum, update_self, hp]
    congr 1
    ring
  by_cases hji : j = i
  · rw [hji]
  · have hdj : gtaDev (update s i (s k)) j = |3 * (n : ℤ) * gtaNum s j - 2 * gtaNum s k - 2 * T|
        := by
      rw [gtaDev, htot, gtaNum_update_of_ne s _ hji]
      congr 1
      ring
    rw [hdi, hdj]
    have hpj : |p k| ≤ |p j| := hmin j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hX : (3 * (n : ℤ) - 2) * (3 * n * gtaNum s j - 2 * gtaNum s k - 2 * T) =
        3 * n * p j - 2 * p k := by
      simp only [hp]
      ring
    have hpos : (0 : ℤ) < 3 * n - 2 := by omega
    have h1 : 3 * (n : ℤ) * |p j| - 2 * |p k| ≤ |3 * n * p j - 2 * p k| := by
      have := abs_sub_abs_le_abs_sub (3 * (n : ℤ) * p j) (2 * p k)
      rwa [abs_mul (3 * (n : ℤ)) (p j), abs_mul 2 (p k), abs_of_nonneg (by omega : (0 : ℤ) ≤ 3 * n),
        abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at this
    have h2 : (3 * (n : ℤ) - 2) * |3 * n * gtaNum s j - 2 * gtaNum s k - 2 * T| =
        |3 * n * p j - 2 * p k| := by
      rw [← hX, abs_mul, abs_of_pos hpos]
    have h3 : 3 * (n : ℤ) * |p k| ≤ 3 * n * |p j| :=
      mul_le_mul_of_nonneg_left hpj (by positivity)
    have h4 : (3 * (n : ℤ) - 2) * |p k| ≤
        (3 * n - 2) * |3 * n * gtaNum s j - 2 * gtaNum s k - 2 * T| := by
      rw [h2]
      linarith
    exact le_of_mul_le_mul_left h4 hpos

/-! ### Lowering the highest number -/

/-- If player `i` announces `m ≥ 2` (the action `m`, with `m' + 1 = m`) and nobody announces more,
then announcing `m - 1` (the action `m'`) is weakly better, and strictly better whenever `i` wins
at `m`: the highest number never wins alone, and after lowering it `i` wins alone. -/
theorem gta_lower_gains (hn : 2 ≤ n) (s : Fin n → Fin K) (i : Fin n) (m' : Fin K)
    (hm : (s i : ℕ) = (m' : ℕ) + 1) (hmax : ∀ j, (s j : ℕ) ≤ s i) :
    gtaPayoff i s ≤ gtaPayoff i (update s i m') ∧
      (0 < gtaPayoff i s → gtaPayoff i s < gtaPayoff i (update s i m')) := by
  by_cases hiW : i ∈ gtaWinners s
  · -- notation: `M = aᵢ`, `S = Σ aⱼ`, `E = 3nM - 2S`
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    obtain ⟨M, hM⟩ : ∃ M, M = gtaNum s i := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ Finset.univ.erase i, gtaNum s j := ⟨_, rfl⟩
    have hS : gtaTot s = M + T := by rw [gtaTot_eq s i, hM, hT]
    have hM2 : 2 ≤ M := by simp only [hM, gtaNum, hm]; push_cast; omega
    have hle : ∀ j, gtaNum s j ≤ M := fun j => by
      simp only [hM, gtaNum]
      exact_mod_cast Nat.add_le_add_right (hmax j) 1
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcard' : ((Finset.univ.erase i).card : ℤ) = n - 1 := by
      rw [hcard]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    have hTle : T ≤ (n - 1) * M := by
      calc T ≤ ∑ _j ∈ Finset.univ.erase i, M := hT ▸ Finset.sum_le_sum fun j _ => hle j
        _ = (n - 1) * M := by rw [Finset.sum_const, nsmul_eq_mul, hcard']
    have hT0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun j _ => by simp only [gtaNum]; positivity
    have hE : 2 * (n : ℤ) ≤ 3 * n * M - 2 * (M + T) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ n) (by linarith : (0 : ℤ) ≤ M - 2)]
    have hwin := (mem_gtaWinners s i).mp hiW
    have hdevi : gtaDev s i = 3 * n * M - 2 * (M + T) := by
      rw [gtaDev, hS, ← hM, abs_of_nonneg (by nlinarith)]
    -- every other player is either tied at `M` or at least as far below the target
    have hcase : ∀ j, j ≠ i → gtaNum s j = M ∨
        3 * (n : ℤ) * gtaNum s j - 2 * (M + T) ≤ -(3 * n * M - 2 * (M + T)) := by
      intro j _
      have h1 := hwin j
      rw [hdevi, gtaDev, hS] at h1
      have hxle : 3 * (n : ℤ) * gtaNum s j ≤ 3 * n * M :=
        mul_le_mul_of_nonneg_left (hle j) (by positivity)
      rcases abs_cases (3 * (n : ℤ) * gtaNum s j - 2 * (M + T)) with ⟨h3, -⟩ | ⟨h3, -⟩
      · left
        have h4 : 3 * (n : ℤ) * gtaNum s j = 3 * n * M := by linarith
        exact mul_left_cancel₀ (by omega : (3 * n : ℤ) ≠ 0) h4
      · right
        linarith
    -- after lowering to `M - 1`, `i` is strictly closer than everybody else
    have hone : gtaPayoff i (update s i m') = 1 := by
      refine gtaPayoff_eq_one fun j hji => ?_
      have htot : gtaTot (update s i m') = M - 1 + T := by
        rw [gtaTot_update, ← hT, hM]
        simp only [gtaNum, hm]
        push_cast
        ring
      have hdi : gtaDev (update s i m') i = |3 * n * M - 2 * (M + T) - 3 * n + 2| := by
        rw [gtaDev, htot]
        simp only [gtaNum, update_self]
        congr 1
        rw [hM]
        simp only [gtaNum, hm]
        push_cast
        ring
      have hdj : gtaDev (update s i m') j = |3 * n * gtaNum s j - 2 * (M + T) + 2| := by
        rw [gtaDev, htot, gtaNum_update_of_ne s _ hji]
        congr 1
        ring
      rw [hdi, hdj]
      rcases hcase j hji with h | h
      · rw [h]
        rcases abs_cases (3 * (n : ℤ) * M - 2 * (M + T) - 3 * n + 2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (3 * (n : ℤ) * M - 2 * (M + T) + 2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        linarith
      · rcases abs_cases (3 * (n : ℤ) * M - 2 * (M + T) - 3 * n + 2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (3 * (n : ℤ) * gtaNum s j - 2 * (M + T) + 2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        linarith
    -- the highest number does not win alone
    have htie : ∃ j, j ≠ i ∧ gtaNum s j = M := by
      by_contra hno
      push Not at hno
      have hlow : ∀ j ∈ Finset.univ.erase i,
          3 * (n : ℤ) * gtaNum s j - 2 * (M + T) ≤ -(3 * n * M - 2 * (M + T)) := by
        intro j hj
        exact (hcase j (Finset.ne_of_mem_erase hj)).resolve_left (hno j
          (Finset.ne_of_mem_erase hj))
      have hsum := Finset.sum_le_sum hlow
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hT, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, hcard'] at hsum
      have hT1 : (n : ℤ) - 1 ≤ T := by
        calc (n : ℤ) - 1 = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard', mul_one]
          _ ≤ T := hT ▸ Finset.sum_le_sum fun j _ => by simp only [gtaNum]; omega
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2) (by linarith : 0 ≤ (n - 1) * M - T),
        mul_pos (by linarith : (0 : ℤ) < n - 1) (by linarith : (0 : ℤ) < M + T)]
    obtain ⟨j, hji, hjM⟩ := htie
    have hjW : j ∈ gtaWinners s := by
      rw [mem_gtaWinners]
      intro k
      have : gtaDev s j = gtaDev s i := by rw [gtaDev, gtaDev, hjM, hM]
      rw [this]
      exact hwin k
    have hhalf := gtaPayoff_le_half hiW hjW hji
    rw [hone]
    exact ⟨by linarith, fun _ => by linarith⟩
  · have h0 : gtaPayoff i s = 0 := by simp [gtaPayoff, hiW]
    rw [h0]
    exact ⟨gtaPayoff_nonneg _ _, fun h => absurd h (lt_irrefl 0)⟩

/-! ### Exercise 35.1 -/

/-- The probability `Πⱼ αⱼ(sⱼ)` of the pure profile `s` under the mixed profile `α`. -/
def gtaWeight (α : MixedProfile fun _ : Fin n => Fin K) (s : Fin n → Fin K) : ℝ :=
  ∏ j, (α j).1 (s j)

/-- Expected payoff of a pure deviation in `gtaGame`:
`Uᵢ(α₋ᵢ, e(b)) = Σ_s (Πⱼ αⱼ(sⱼ)) uᵢ(s₋ᵢ, b)`. -/
theorem gta_deviation_eq (α : MixedProfile fun _ : Fin n => Fin K) (i : Fin n) (b : Fin K) :
    expectedPayoff (gtaGame n K) (update α i (degenerate b)) i =
      ∑ s : Fin n → Fin K, gtaWeight α s * gtaPayoff i (update s i b) :=
  expectedPayoff_update_degenerate_eq_sum (gtaGame n K) α i b

/-- **Exercise 35.1** (O&R, p. 35), uniqueness: for `n ≥ 2`, every mixed strategy Nash
equilibrium of Guess the average is the pure profile in which every player announces `1`. -/
theorem exercise_35_1_unique (hn : 2 ≤ n) (hK : 0 < K) (α : MixedProfile fun _ : Fin n => Fin K)
    (hα : IsMixedNE (gtaGame n K) α) : α = fun _ => degenerate ⟨0, hK⟩ := by
  have hsupp := (lemma_33_2_pure _ α).mp hα
  have hw0 : ∀ s, 0 ≤ gtaWeight α s := fun s => Finset.prod_nonneg fun j _ => (α j).2.1 _
  -- a profile with positive probability
  obtain ⟨s₀, hs₀⟩ : ∃ s, 0 < gtaWeight α s := by
    by_contra hno
    push Not at hno
    have h1 : ∑ s, gtaWeight α s = 1 := (NormalForm.sum_prod_mixed fun j => (α j).2).2
    have h2 : ∑ s, gtaWeight α s ≤ 0 := Finset.sum_nonpos fun s _ => hno s
    linarith
  -- (a) every player has a pure strategy with positive expected payoff
  have hposdev : ∀ i, ∃ b, 0 < expectedPayoff (gtaGame n K) (update α i (degenerate b)) i := by
    intro i
    obtain ⟨k, -, hk⟩ := gta_copy_wins hn s₀ i
    refine ⟨s₀ k, ?_⟩
    rw [gta_deviation_eq]
    have hterm : 0 < gtaWeight α s₀ * gtaPayoff i (update s₀ i (s₀ k)) :=
      mul_pos hs₀ ((gtaPayoff_pos_iff _ _).mpr hk)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun s =>
      gtaWeight α s * gtaPayoff i (update s i (s₀ k)))
      (fun s _ => mul_nonneg (hw0 s) (gtaPayoff_nonneg _ _)) (Finset.mem_univ s₀))
  -- (b) the largest number in any support
  set P := Finset.univ.filter fun p : Fin n × Fin K => 0 < (α p.1).1 p.2 with hP
  have hPne : P.Nonempty := by
    obtain ⟨a, ha⟩ := mixedSupport_nonempty (α ⟨0, by omega⟩).2
    exact ⟨(⟨0, by omega⟩, a), by simpa [hP] using ha⟩
  obtain ⟨⟨i, m⟩, hmP, hmax⟩ := P.exists_max_image (fun p => (p.2 : ℕ)) hPne
  have hmpos : 0 < (α i).1 m := by simpa [hP] using hmP
  have hmax' : ∀ j a, 0 < (α j).1 a → (a : ℕ) ≤ m := fun j a h =>
    hmax (j, a) (by simpa [hP] using h)
  have hm0 : (m : ℕ) = 0 := by
    by_contra hm0
    obtain ⟨m', hm'⟩ : ∃ m' : Fin K, (m' : ℕ) + 1 = m :=
      ⟨⟨(m : ℕ) - 1, by have := m.isLt; omega⟩, by simp only; omega⟩
    have hlt : expectedPayoff (gtaGame n K) (update α i (degenerate m)) i <
        expectedPayoff (gtaGame n K) (update α i (degenerate m')) i := by
      rw [gta_deviation_eq, gta_deviation_eq]
      -- the profiles with positive probability have all numbers at most `m`
      have hgain : ∀ s, 0 < gtaWeight α s →
          gtaPayoff i (update s i m) ≤ gtaPayoff i (update s i m') ∧
          (0 < gtaPayoff i (update s i m) →
            gtaPayoff i (update s i m) < gtaPayoff i (update s i m')) := by
        intro s hs
        have hpos : ∀ j, 0 < (α j).1 (s j) := by
          intro j
          rcases ((α j).2.1 (s j)).eq_or_lt with h | h
          · exfalso
            have : gtaWeight α s = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h.symm
            linarith
          · exact h
        have h := gta_lower_gains hn (update s i m) i m' (by rw [update_self]; omega) (fun j => by
          by_cases hji : j = i
          · rw [hji]
          · rw [update_of_ne hji, update_self]
            exact hmax' j (s j) (hpos j))
        rwa [update_idem] at h
      have hle : ∀ s ∈ Finset.univ, gtaWeight α s * gtaPayoff i (update s i m) ≤
          gtaWeight α s * gtaPayoff i (update s i m') := by
        intro s _
        rcases (hw0 s).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hgain s h).1 h.le
      -- some profile with positive probability gives `m` a positive payoff
      obtain ⟨b, hb⟩ := hposdev i
      have hmb := hsupp i m hmpos b
      rw [gta_deviation_eq, gta_deviation_eq] at hmb
      rw [gta_deviation_eq] at hb
      obtain ⟨s₁, -, hs₁⟩ : ∃ s ∈ Finset.univ, 0 < gtaWeight α s * gtaPayoff i (update s i m) := by
        by_contra hno
        push Not at hno
        have := Finset.sum_nonpos hno
        linarith
      have hws₁ : 0 < gtaWeight α s₁ := by
        by_contra h
        have h' : gtaWeight α s₁ = 0 := le_antisymm (not_lt.mp h) (hw0 s₁)
        rw [h', zero_mul] at hs₁
        exact lt_irrefl 0 hs₁
      have hpay : 0 < gtaPayoff i (update s₁ i m) := by
        by_contra h
        have h' : gtaPayoff i (update s₁ i m) = 0 :=
          le_antisymm (not_lt.mp h) (gtaPayoff_nonneg _ _)
        rw [h', mul_zero] at hs₁
        exact lt_irrefl 0 hs₁
      exact Finset.sum_lt_sum hle ⟨s₁, Finset.mem_univ _,
        mul_lt_mul_of_pos_left ((hgain s₁ hws₁).2 hpay) hws₁⟩
    exact absurd (hsupp i m hmpos m') (not_le.mpr hlt)
  -- (c) every support is `{1}`
  funext j
  refine Subtype.ext (funext fun a => ?_)
  have hzero : ∀ c : Fin K, c ≠ ⟨0, hK⟩ → (α j).1 c = 0 := by
    intro c hc
    rcases ((α j).2.1 c).eq_or_lt with h | h
    · exact h.symm
    · exfalso
      have := hmax' j c h
      exact hc (Fin.ext (show (c : ℕ) = 0 by omega))
  simp only [degenerate_val, pureMixed]
  split_ifs with ha
  · rw [ha]
    have hsum := (α j).2.2
    rw [Finset.sum_eq_single ⟨0, hK⟩ (fun c _ hc => hzero c hc) (by simp)] at hsum
    exact hsum
  · exact hzero a ha

/-- **Exercise 35.1** (O&R, p. 35), existence: for `n ≥ 2` and `K ≥ 1` the profile in which every
player announces `1` is a mixed strategy Nash equilibrium (from Proposition 33.1 and
uniqueness). -/
theorem exercise_35_1_isMixedNE (hn : 2 ≤ n) (hK : 0 < K) :
    IsMixedNE (gtaGame n K) fun _ => degenerate ⟨0, hK⟩ := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨α, hα⟩ := proposition_33_1 (gtaGame n K)
  rwa [exercise_35_1_unique hn hK α hα] at hα

/-- **Exercise 35.1** (O&R, p. 35). Guess the average with `n ≥ 2` players and `K ≥ 1` has a
unique mixed strategy Nash equilibrium; it is pure, every player announcing the number `1`. -/
theorem exercise_35_1 (hn : 2 ≤ n) (hK : 0 < K) :
    (∃! α, IsMixedNE (gtaGame n K) α) ∧
      ∀ α, IsMixedNE (gtaGame n K) α →
        ∃ a : Fin n → Fin K, α = (fun j => degenerate (a j)) ∧ ∀ j, gtaNum a j = 1 :=
  ⟨⟨_, exercise_35_1_isMixedNE hn hK, fun α hα => exercise_35_1_unique hn hK α hα⟩,
    fun α hα => ⟨fun _ => ⟨0, hK⟩, exercise_35_1_unique hn hK α hα, fun _ => by simp [gtaNum]⟩⟩

/-- **Exercise 35.1** (O&R, p. 35), pure strategies: the unique Nash equilibrium is the profile
in which every player announces `1`. -/
theorem exercise_35_1_pure (hn : 2 ≤ n) (hK : 0 < K) (a : Fin n → Fin K) :
    (StrategicGame.ofPayoff (gtaGame n K)).IsNashEquilibrium a ↔ a = fun _ => ⟨0, hK⟩ := by
  rw [claim_3_1_e]
  refine ⟨fun h => ?_, fun h => by subst h; exact exercise_35_1_isMixedNE hn hK⟩
  have := exercise_35_1_unique hn hK _ h
  exact funext fun j => degenerate_injective (congrFun this j)

/-! ### One player, and no actions -/

/-- With a single player every mixed strategy is a mixed strategy Nash equilibrium: she always
wins the whole prize. -/
theorem exercise_35_1_one_player (α : MixedProfile fun _ : Fin 1 => Fin K) :
    IsMixedNE (gtaGame 1 K) α := by
  have hpay : ∀ i (s : Fin 1 → Fin K), gtaPayoff i s = 1 := by
    intro i s
    refine gtaPayoff_eq_one fun j hj => absurd (Subsingleton.elim j i) hj
  have hU : ∀ β : MixedProfile fun _ : Fin 1 => Fin K, ∀ i,
      expectedPayoff (gtaGame 1 K) β i = 1 := by
    intro β i
    rw [(claim_3_1_b (gtaGame 1 K) β i).2.2.1]
    simp only [gtaGame, hpay, mul_one]
    exact (claim_3_1_b (gtaGame 1 K) β i).2.1
  rw [isMixedNE_iff_update]
  intro i β
  rw [hU, hU]

/-- **Exercise 35.1** (O&R, p. 35), as printed for all `n`: false for `n = 1` (and `K = 2`), where
both `e(1)` and `e(2)` are mixed strategy Nash equilibria. -/
theorem exercise_35_1_printed_false :
    ¬∀ n K : ℕ, 0 < K → ∃! α, IsMixedNE (gtaGame n K) α := by
  intro h
  obtain ⟨α, -, hα⟩ := h 1 2 (by norm_num)
  have h0 := hα _ (exercise_35_1_one_player fun _ => degenerate (0 : Fin 2))
  have h1 := hα _ (exercise_35_1_one_player fun _ => degenerate (1 : Fin 2))
  have := congrFun (h0.trans h1.symm) 0
  exact absurd (degenerate_injective this) (by decide)

/-- With `K = 0` (and at least one player) there is no mixed strategy Nash equilibrium. -/
theorem exercise_35_1_K_zero (hn : 0 < n) : ¬∃ α, IsMixedNE (gtaGame n 0) α :=
  proposition_33_1_empty _ ⟨⟨0, hn⟩, inferInstanceAs (IsEmpty (Fin 0))⟩

end OR.MixedCorrelatedEvolutionary
