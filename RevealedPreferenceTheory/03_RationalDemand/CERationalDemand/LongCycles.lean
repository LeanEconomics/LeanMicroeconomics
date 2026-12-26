/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CERationalDemand.WeakRationalization
import Mathlib.Data.Nat.ModEq

/-!
# Three or more goods: GARP cannot be checked by short cycles

Chambers and Echenique, *Revealed Preference Theory*, Remark 3.5, p. 39. For every `k ≥ 3` there are
`k` observations of three goods with a cycle of length `k` of the revealed preference pair and no
shorter one; so the data are not weakly rationalizable, and WARP (no cycles of length two) and
every axiom that only looks at cycles of length less than `k` hold.

The book places the bundles at the vertices of a regular polygon in the simplex and obtains prices
by separation. Here the bundles are `(t, t², k² - t - t²)`, `t = 0, …, k - 1`, on a convex curve in
the plane where the coordinates sum to `k²`, and the prices are explicit. For any finite set of at
least three goods, the remaining goods are not consumed and have price one.
-/

namespace CE.RationalDemand

open CE.Foundations Relation

/-- The bundles on the parabola. -/
def parabolaBundle (k t : ℕ) : Fin 3 → ℝ := ![(t : ℝ), (t : ℝ) ^ 2, (k : ℝ) ^ 2 - t - (t : ℝ) ^ 2]

/-- The prices: `(t - j)(t - j - 3/2)` at the bundle `t`, for `j < k - 1`, and
`(k - 1 - t)(t - 1/2)` for `j = k - 1`, up to a constant; `2k + 2` times the vector `(1, 1, 1)`
makes them positive. -/
noncomputable def parabolaPrice (k j : ℕ) : Fin 3 → ℝ :=
  if j + 1 = k then ![(k : ℝ) - 1 / 2 + (2 * k + 2), -1 + (2 * k + 2), 2 * k + 2]
  else ![-(2 * j + 3 / 2) + (2 * k + 2), 1 + (2 * k + 2), 2 * k + 2]

theorem parabolaBundle_nonneg {k t : ℕ} (ht : t < k) : 0 ≤ parabolaBundle k t := by
  have h1 : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 - t - (t : ℝ) ^ 2 := by nlinarith
  intro i
  fin_cases i
  · exact h0
  · exact sq_nonneg (t : ℝ)
  · exact h2

theorem parabolaPrice_pos {k j : ℕ} (hj : j < k) (i : Fin 3) : 0 < parabolaPrice k j i := by
  have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold parabolaPrice
  split_ifs
  · fin_cases i <;> simp <;> linarith
  · fin_cases i <;> simp <;> linarith

/-- The expenditure differences are values of quadratic functions. -/
theorem parabola_excess (k j t : ℕ) :
    parabolaPrice k j ⬝ᵥ parabolaBundle k t - parabolaPrice k j ⬝ᵥ parabolaBundle k j =
      if j + 1 = k then ((k : ℝ) - 1 - t) * (t - 1 / 2)
      else ((t : ℝ) - j) * (t - j - 3 / 2) := by
  unfold parabolaPrice parabolaBundle
  split_ifs with h
  · have h : (k : ℝ) = j + 1 := by exact_mod_cast h.symm
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [h]
    ring
  · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- The comparisons among the `k` observations: `j` is revealed preferred to `t` iff `t = j` or `t`
is the next observation around the cycle, and only in the second case strictly. -/
theorem parabola_compare {k j t : ℕ} (hk : 3 ≤ k) (hj : j < k) (ht : t < k) :
    (parabolaPrice k j ⬝ᵥ parabolaBundle k t ≤ parabolaPrice k j ⬝ᵥ parabolaBundle k j ↔
      t = j ∨ t = (j + 1) % k) ∧
    (parabolaPrice k j ⬝ᵥ parabolaBundle k t < parabolaPrice k j ⬝ᵥ parabolaBundle k j ↔
      t = (j + 1) % k) := by
  rw [← sub_nonpos, ← sub_neg (b := parabolaPrice k j ⬝ᵥ parabolaBundle k j), parabola_excess]
  by_cases h : j + 1 = k
  · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have ht' : (t : ℝ) + 1 ≤ k := by exact_mod_cast ht
    simp only [h, ↓reduceIte, Nat.mod_self]
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · have : ((k : ℝ) - 1 - (0 : ℕ)) * ((0 : ℕ) - 1 / 2) < 0 := by
        push_cast
        nlinarith
      exact ⟨iff_of_true this.le (Or.inr rfl), iff_of_true this rfl⟩
    · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast h0
      have h2 : 0 ≤ ((k : ℝ) - 1 - t) * (t - 1 / 2) :=
        mul_nonneg (by linarith) (by linarith)
      refine ⟨⟨fun h3 => Or.inl ?_, ?_⟩, iff_of_false h2.not_gt h0.ne'⟩
      · have h4 : (k : ℝ) - 1 - t = 0 :=
          (mul_eq_zero.1 (le_antisymm h3 h2)).resolve_right (by linarith)
        have h5 : (k : ℝ) = (t + 1 : ℕ) := by push_cast; linarith
        have : k = t + 1 := by exact_mod_cast h5
        lia
      · rintro (rfl | h3)
        · have h4 : (k : ℝ) = t + 1 := by exact_mod_cast h.symm
          rw [h4]
          simp
        · exact absurd h3 h0.ne'
  · have hlt : j + 1 < k := by lia
    simp only [h, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    rcases lt_trichotomy t j with h1 | rfl | h1
    · have h2 : (t : ℝ) + 1 ≤ j := by exact_mod_cast h1
      have h3 : 0 < ((t : ℝ) - j) * (t - j - 3 / 2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨iff_of_false h3.not_ge (by lia), iff_of_false h3.not_gt (by lia)⟩
    · simp
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h1) with h2 | h2
      · have h3 : (j : ℝ) + 2 ≤ t := by exact_mod_cast h2
        have h4 : 0 < ((t : ℝ) - j) * (t - j - 3 / 2) := mul_pos (by linarith) (by linarith)
        exact ⟨iff_of_false h4.not_ge (by lia), iff_of_false h4.not_gt (by lia)⟩
      · have h2 : t = j + 1 := h2.symm
        subst h2
        have h4 : (((j + 1 : ℕ) : ℝ) - j) * ((j + 1 : ℕ) - j - 3 / 2) < 0 := by
          push_cast
          linarith
        exact ⟨iff_of_true h4.le (Or.inr rfl), iff_of_true h4 rfl⟩

variable {ι : Type*} [Fintype ι]

theorem dotProduct_extend {e : Fin 3 → ι} (he : Function.Injective e) (p x : Fin 3 → ℝ) :
    Function.extend e p 1 ⬝ᵥ Function.extend e x 0 = p ⬝ᵥ x := by
  refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun i => ?_).symm
  · have h0 : Function.extend e x 0 i = 0 := Function.extend_apply' _ _ _ hi
    rw [h0, mul_zero]
  · rw [he.extend_apply, he.extend_apply]

omit [Fintype ι] in
/-- The dataset of Remark 3.5 with `k` observations; the three goods in the range of `e` are used,
the other goods have price `1` and are not consumed. -/
noncomputable def longCycleData (k : ℕ) {e : Fin 3 → ι} (he : Function.Injective e) :
    Dataset (Fin k) {x : ι → ℝ | 0 ≤ x} where
  x j := Function.extend e (parabolaBundle k j) 0
  p j := Function.extend e (parabolaPrice k j) 1
  mem j i := by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply]
      exact parabolaBundle_nonneg j.2 a
    · rw [Function.extend_apply' _ _ _ hi]
  price_pos j i := by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [he.extend_apply]
      exact parabolaPrice_pos j.2 a
    · rw [Function.extend_apply' _ _ _ hi]
      exact one_pos

variable {k : ℕ} {e : Fin 3 → ι} (he : Function.Injective e)

omit [Fintype ι] in
theorem longCycleData_injective : Function.Injective (longCycleData k he).x := by
  intro i j hij
  have := congrFun hij (e 0)
  simp only [longCycleData, he.extend_apply, parabolaBundle, Matrix.cons_val_zero,
    Nat.cast_inj] at this
  exact Fin.ext this

theorem longCycleData_compare (hk : 3 ≤ k) (i j : Fin k) :
    ((longCycleData k he).Revealed ((longCycleData k he).x i) ((longCycleData k he).x j) ↔
      (j : ℕ) = i ∨ (j : ℕ) = (i + 1) % k) ∧
    ((longCycleData k he).StrictlyRevealed ((longCycleData k he).x i) ((longCycleData k he).x j) ↔
      (j : ℕ) = (i + 1) % k) := by
  have hc := parabola_compare hk i.2 j.2
  constructor
  · rw [← hc.1]
    constructor
    · rintro ⟨l, hl, h⟩
      obtain rfl := longCycleData_injective he hl
      simpa only [longCycleData, dotProduct_extend he] using h
    · exact fun h => ⟨i, rfl, by simpa only [longCycleData, dotProduct_extend he] using h⟩
  · rw [← hc.2]
    constructor
    · rintro ⟨l, hl, h⟩
      obtain rfl := longCycleData_injective he hl
      simpa only [longCycleData, dotProduct_extend he] using h
    · exact fun h => ⟨i, rfl, by simpa only [longCycleData, dotProduct_extend he] using h⟩

/-- The `k` observations form a cycle of length `k`. -/
theorem longCycleData_cycle (hk : 3 ≤ k) :
    IsCycle (longCycleData k he).Revealed (longCycleData k he).StrictlyRevealed k
      fun n => (longCycleData k he).x ⟨n % k, Nat.mod_lt n (by lia)⟩ := by
  refine ⟨by lia, fun i hi => ?_, ?_⟩
  · refine ((longCycleData_compare he hk _ _).1).2 (Or.inr ?_)
    simp
  · refine ((longCycleData_compare he hk _ _).2).2 ?_
    simp [Nat.sub_add_cancel (show 1 ≤ k by lia)]

/-- No cycle of the revealed preference pair is shorter than `k`: every comparison advances by at
most one place around the circle of `k` observations. -/
theorem longCycleData_no_short (hk : 3 ≤ k) {L : ℕ} {x : ℕ → ι → ℝ}
    (h : IsCycle (longCycleData k he).Revealed (longCycleData k he).StrictlyRevealed L x) :
    k ≤ L := by
  obtain ⟨hL, hR, hP⟩ := h
  have hobs : ∀ n < L, ∃ i, x n = (longCycleData k he).x i := by
    intro n hn
    by_cases h1 : n + 1 < L
    · obtain ⟨i, hi, -⟩ := hR n h1
      exact ⟨i, hi⟩
    · obtain ⟨i, hi, -⟩ := hP
      exact ⟨i, by rwa [show n = L - 1 by lia]⟩
  obtain ⟨i₀, hi₀⟩ := hobs 0 (by lia)
  have key : ∀ n < L, ∃ s ≤ n, ∀ i, x n = (longCycleData k he).x i → (i : ℕ) = (i₀ + s) % k := by
    intro n
    induction n with
    | zero =>
      refine fun _ => ⟨0, le_rfl, fun i hi => ?_⟩
      rw [longCycleData_injective he (hi.symm.trans hi₀), add_zero, Nat.mod_eq_of_lt i₀.2]
    | succ n ih =>
      intro hn
      obtain ⟨s, hs, h⟩ := ih (by lia)
      obtain ⟨i, hi⟩ := hobs n (by lia)
      obtain ⟨j, hj⟩ := hobs (n + 1) hn
      have hij := hR n hn
      rw [hi, hj, (longCycleData_compare he hk i j).1, h i hi] at hij
      have huniq : ∀ i', x (n + 1) = (longCycleData k he).x i' → i' = j := fun i' hi' =>
        longCycleData_injective he (hi'.symm.trans hj)
      rcases hij with hij | hij
      · exact ⟨s, by lia, fun i' hi' => by rw [huniq i' hi', hij]⟩
      · exact ⟨s + 1, by lia, fun i' hi' => by rw [huniq i' hi', hij, Nat.mod_add_mod, add_assoc]⟩
  obtain ⟨s, hs, h⟩ := key (L - 1) (by lia)
  obtain ⟨i, hi⟩ := hobs (L - 1) (by lia)
  rw [hi, hi₀, (longCycleData_compare he hk i i₀).2, h i hi, Nat.mod_add_mod, add_assoc] at hP
  have h1 : (i₀ : ℕ) + 0 ≡ i₀ + (s + 1) [MOD k] := by
    rw [Nat.ModEq, add_zero, ← hP, Nat.mod_eq_of_lt i₀.2]
  have h2 : 0 ≡ s + 1 [MOD k] := Nat.ModEq.add_left_cancel' _ h1
  have := Nat.le_of_dvd (by lia) ((Nat.modEq_zero_iff_dvd).1 h2.symm)
  lia

/-- **Remark 3.5** (Chambers-Echenique, p. 39). Let there be at least three goods. For every `k ≥ 3`
there are `k` observations on the nonnegative orthant whose revealed preference pair has a cycle of
length `k` but none of length less than `k`; the data satisfy WARP, violate GARP, and are not weakly
rationalizable by a monotonic, nor by a locally nonsatiated, preference. -/
theorem remark_3_5 (hι : 3 ≤ Fintype.card ι) (hk : 3 ≤ k) :
    ∃ D : Dataset (Fin k) {x : ι → ℝ | 0 ≤ x},
      (∃ x, IsCycle D.Revealed D.StrictlyRevealed k x) ∧
      (∀ L < k, ¬ ∃ x, IsCycle D.Revealed D.StrictlyRevealed L x) ∧ D.WARP ∧ ¬ D.GARP ∧
      (¬ ∃ R, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R) ∧
      ¬ ∃ R, IsPreference R ∧ LocallyNonsatiated R ∧ D.WeaklyRationalizes R := by
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hι)
  have : Nonempty ι := ⟨f 0⟩
  have hc := longCycleData_cycle (k := k) f.injective hk
  have hG : ¬ (longCycleData k f.injective).GARP := fun h =>
    claim_1_3_acyclic_iff_no_cycle.1 h ⟨k, _, hc⟩
  have hno : ∀ L < k, ¬ ∃ x, IsCycle (longCycleData k f.injective).Revealed
      (longCycleData k f.injective).StrictlyRevealed L x :=
    fun L hL ⟨x, hx⟩ => hL.not_ge (longCycleData_no_short f.injective hk hx)
  refine ⟨longCycleData k f.injective, ⟨_, hc⟩, hno, ?_, hG, ?_, ?_⟩
  · rw [Dataset.claim_3_1_warp_iff]
    rintro ⟨x, y, hxy, hyx⟩
    refine hno 2 (by lia) ⟨fun n => if n = 0 then x else y, by lia, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by lia
      simpa using hxy
    · simpa using hyx
  · rwa [theorem_3_1 (isConsumptionSpace_nonneg ι)]
  · exact fun ⟨R, hR, hl, h⟩ => hG (Dataset.garp_of_locallyNonsatiated hR hl h)

/-- WARP is not sufficient for rationalization by a monotonic preference (announced on p. 36): three
observations of three goods. -/
theorem claim_3_1_warp_not_sufficient : ∃ D : Dataset (Fin 3) {x : Fin 3 → ℝ | 0 ≤ x},
    D.WARP ∧ ¬ ∃ R, IsPreference R ∧ MonotonicPref R ∧ D.WeaklyRationalizes R := by
  obtain ⟨D, -, -, h1, -, h2, -⟩ := remark_3_5 (ι := Fin 3) (k := 3) (by simp) le_rfl
  exact ⟨D, h1, h2⟩

end CE.RationalDemand
