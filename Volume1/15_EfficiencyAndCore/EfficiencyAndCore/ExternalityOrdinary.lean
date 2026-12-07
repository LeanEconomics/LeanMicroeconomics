/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ExternalityFrontier
import EfficiencyAndCore.QuasiOnlyExample
import EfficiencyAndCore.DifferentialPrerequisites
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ordinary competitive equilibrium with the literal externality

Kreps I, Problem 15.11(b), p. 385. Each consumer takes the other's bundle as fixed.
The external utility term therefore cancels in own-consumption comparisons.
-/

namespace Kreps.EfficiencyAndCore.ExternalityExample

open Kreps.EfficiencyAndCore.GeneralEquilibrium Kreps.EfficiencyAndCore.ConsumerChoice

/-- Own logarithmic utility strictly increases when either coordinate increases. -/
theorem own_increase {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2)
    (i : Fin 2) {c : ℝ} (hc : 0 < c) : ownUtility x < ownUtility (x + Pi.single i c) := by
  have hl := Real.log_lt_log (show 0 < x i + 1 by linarith [hx i])
    (show x i + 1 < x i + c + 1 by linarith)
  fin_cases i <;> simpa [ownUtility] using hl

/-- Both own-consumption preferences are locally insatiable even at the boundary. -/
theorem own_lns : LocallyInsatiableOn (nonnegOrthant 2) ownUtility := by
  apply locallyInsatiable_of_coordinate 0
  intro x hx c hc
  exact own_increase hx 0 hc

/-- Every ordinary equilibrium price is strictly positive. -/
theorem ordinary_prices_positive {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    ∀ i, 0 < p i := by
  intro i
  by_contra hn
  have hp : p i ≤ 0 := le_of_not_gt hn
  have hx : x 0 ∈ nonnegOrthant 2 := he.consumption_mem 0
  have hy : x 0 + Pi.single i 1 ∈ economy.consumption 0 := by
    intro j
    exact add_nonneg (hx j) (by by_cases hj : j = i <;> simp [hj])
  have hb : p ⬝ᵥ (x 0 + Pi.single i 1) ≤ wealth economy p Empty.elim 0 := by
    simp only [dotProduct_add, dotProduct_single, mul_one]
    linarith [he.budget 0]
  exact (not_lt_of_ge (he.consumer_optimal 0 _ hy hb)) (own_increase hx i zero_lt_one)

/-- At any ordinary equilibrium both consumers spend all their endowment wealth. -/
theorem ordinary_budget_eq {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    ∀ h, p 0 * x h 0 + p 1 * x h 1 = if h = 0 then 4 * p 0 else 4 * p 1 := by
  intro h
  have hh := proposition_14_4b (h := h) he own_lns
  fin_cases h <;> simpa [economy, wealth, dotProduct, Fin.sum_univ_two, mul_comm] using hh

/-- Positive prices and exhausted budgets imply exact physical clearing in both goods. -/
theorem ordinary_clearing_eq {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    ∀ i, x 0 i + x 1 i = 4 := by
  have hp := ordinary_prices_positive he
  have h0 := ordinary_budget_eq he 0
  have h1 := ordinary_budget_eq he 1
  have hc0 := he.clearing 0
  have hc1 := he.clearing 1
  norm_num [economy, Fin.sum_univ_two] at h0 h1 hc0 hc1
  intro i
  fin_cases i
  · change x 0 0 + x 1 0 = 4
    have hz : p 0 * (4 - (x 0 0 + x 1 0)) = 0 := by
      nlinarith [mul_nonneg (hp 0).le (show 0 ≤ 4 - (x 0 0 + x 1 0) by linarith),
        mul_nonneg (hp 1).le (show 0 ≤ 4 - (x 0 1 + x 1 1) by linarith)]
    have hh := (mul_eq_zero.mp hz).resolve_left (hp 0).ne'
    linarith
  · change x 0 1 + x 1 1 = 4
    have hz : p 1 * (4 - (x 0 1 + x 1 1)) = 0 := by
      nlinarith [mul_nonneg (hp 0).le (show 0 ≤ 4 - (x 0 0 + x 1 0) by linarith),
        mul_nonneg (hp 1).le (show 0 ≤ 4 - (x 0 1 + x 1 1) by linarith)]
    have hh := (mul_eq_zero.mp hz).resolve_left (hp 1).ne'
    linarith

/-- A positive scalar derivative produces a strict gain at all sufficiently small positive steps. -/
theorem positive_derivative_gain {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) (hp : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, 0 < t → t < a → f 0 < f t := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < slope f 0 t :=
    ((hs.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).eventually
      (lt_mem_nhds hp))
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨a, ha, fun t ht hta => ?_⟩
  have hh := hsub ⟨ht, hta⟩
  change 0 < slope f 0 t at hh
  simp only [slope_def_field, sub_zero] at hh
  have := (div_pos_iff_of_pos_right ht).mp hh
  linarith

/-- A consumer with positive wealth buys strictly less of the strictly more expensive good.
The proof uses a feasible small trade, including possible zero consumption of the cheaper good. -/
theorem expensive_good_less {p x : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hx : x ∈ nonnegOrthant 2) (hw : 0 < p ⬝ᵥ x)
    (ho : ∀ y ∈ nonnegOrthant 2, p ⬝ᵥ y ≤ p ⬝ᵥ x → ownUtility y ≤ ownUtility x)
    (hprice : p 1 < p 0) : x 0 < x 1 := by
  by_contra hn
  have horder : x 1 ≤ x 0 := le_of_not_gt hn
  have hx0 : 0 < x 0 := by
    by_contra hnn
    have he0 : x 0 = 0 := le_antisymm (le_of_not_gt hnn) (hx 0)
    have he1 : x 1 = 0 := le_antisymm (he0 ▸ horder) (hx 1)
    simp [dotProduct, Fin.sum_univ_two, he0, he1] at hw
  let f : ℝ → ℝ := fun t => Real.log (x 0 - p 1 * t + 1) +
    Real.log (x 1 + p 0 * t + 1)
  have hd : HasDerivAt f (-p 1 / (x 0 + 1) + p 0 / (x 1 + 1)) 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).const_mul (p 1)).const_sub (x 0)).add_const 1
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (p 0)).const_add (x 1)).add_const 1
    convert! (h0.log (by simp only [id_eq, mul_zero, sub_zero]; linarith [hx 0])).add
      (h1.log (by simp only [id_eq, mul_zero, add_zero]; linarith [hx 1])) using 1
    simp
  have hdpos : 0 < -p 1 / (x 0 + 1) + p 0 / (x 1 + 1) := by
    have h0 : 0 < x 0 + 1 := by linarith
    have h1 : 0 < x 1 + 1 := by linarith [hx 1]
    have hdiv : p 1 / (x 0 + 1) < p 0 / (x 1 + 1) := by
      rw [div_lt_div_iff₀ h0 h1]
      nlinarith [hp 1, mul_nonneg (hp 0).le (sub_nonneg.mpr horder)]
    rw [neg_div]
    linarith
  obtain ⟨a, ha, hgain⟩ := positive_derivative_gain hd hdpos
  let t := min a (x 0 / p 1) / 2
  have ht : 0 < t := half_pos (lt_min ha (div_pos hx0 (hp 1)))
  have hta : t < a := (half_lt_self (lt_min ha (div_pos hx0 (hp 1)))).trans_le
    (min_le_left _ _)
  have htx : t < x 0 / p 1 := (half_lt_self (lt_min ha (div_pos hx0 (hp 1)))).trans_le
    (min_le_right _ _)
  have hym : ![x 0 - p 1 * t, x 1 + p 0 * t] ∈ nonnegOrthant 2 := by
    intro i
    have htt := (lt_div_iff₀ (hp 1)).mp htx
    fin_cases i <;> simp <;> nlinarith [hx 1, mul_pos (hp 0) ht]
  have hyb : p ⬝ᵥ ![x 0 - p 1 * t, x 1 + p 0 * t] ≤ p ⬝ᵥ x := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hh := ho _ hym hyb
  have hg := hgain t ht hta
  simp [ownUtility, f] at hh hg
  linarith

/-- The same demand comparison after interchanging the commodity labels. -/
theorem expensive_good_less_swapped {p x : Fin 2 → ℝ} (hp : ∀ i, 0 < p i)
    (hx : x ∈ nonnegOrthant 2) (hw : 0 < p ⬝ᵥ x)
    (ho : ∀ y ∈ nonnegOrthant 2, p ⬝ᵥ y ≤ p ⬝ᵥ x → ownUtility y ≤ ownUtility x)
    (hprice : p 0 < p 1) : x 1 < x 0 := by
  apply expensive_good_less (p := ![p 1, p 0]) (x := ![x 1, x 0])
  · intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact hp _
  · intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact hx _
  · simpa [dotProduct, Fin.sum_univ_two, add_comm] using hw
  · intro y hy hb
    have hym : ![y 1, y 0] ∈ nonnegOrthant 2 := by
      intro i; fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> exact hy _
    have hhb : p ⬝ᵥ ![y 1, y 0] ≤ p ⬝ᵥ x := by
      simpa [dotProduct, Fin.sum_univ_two, add_comm] using hb
    simpa [ownUtility, add_comm] using ho _ hym hhb
  · exact hprice

/-- Market clearing forces the two ordinary commodity prices to coincide. -/
theorem ordinary_prices_equal {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    p 0 = p 1 := by
  have hp := ordinary_prices_positive he
  have hwealth : ∀ h, 0 < p ⬝ᵥ x h := by
    intro h
    have hh := ordinary_budget_eq he h
    fin_cases h
    · simp only [dotProduct, Fin.sum_univ_two]
      change 0 < p 0 * x 0 0 + p 1 * x 0 1
      norm_num at hh
      rw [hh]
      exact mul_pos (by norm_num) (hp _)
    · simp only [dotProduct, Fin.sum_univ_two]
      change 0 < p 0 * x 1 0 + p 1 * x 1 1
      norm_num at hh
      rw [hh]
      exact mul_pos (by norm_num) (hp _)
  have ho : ∀ h y, y ∈ nonnegOrthant 2 → p ⬝ᵥ y ≤ p ⬝ᵥ x h →
      ownUtility y ≤ ownUtility (x h) := by
    intro h y hy hb
    exact he.consumer_optimal h y hy (hb.trans (he.budget h))
  have hc := ordinary_clearing_eq he
  rcases lt_trichotomy (p 0) (p 1) with hl | heq | hr
  · have h0 := expensive_good_less_swapped hp (he.consumption_mem 0) (hwealth 0) (ho 0) hl
    have h1 := expensive_good_less_swapped hp (he.consumption_mem 1) (hwealth 1) (ho 1) hl
    linarith [hc 0, hc 1]
  · exact heq
  · have h0 := expensive_good_less hp (he.consumption_mem 0) (hwealth 0) (ho 0) hr
    have h1 := expensive_good_less hp (he.consumption_mem 1) (hwealth 1) (ho 1) hr
    linarith [hc 0, hc 1]

/-- Equal prices and a four-unit budget make the balanced bundle optimal. -/
theorem balanced_max {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) (hb : x 0 + x 1 ≤ 4) :
    ownUtility x ≤ ownUtility ![2, 2] := by
  have hh := weighted_log_support (I := Fin 2) (fun _ => 1) (fun _ => 3)
    (fun i => x i + 1) (by intro i; norm_num) (by intro i; norm_num)
    (by intro i; linarith [hx i]) (by simp only [Fin.sum_univ_two]; linarith)
  norm_num [ownUtility, Fin.sum_univ_two] at hh ⊢
  linarith

/-- Every other affordable bundle gives strictly lower own utility at equal prices. -/
theorem balanced_strict {x : Fin 2 → ℝ} (hx : x ∈ nonnegOrthant 2) (hb : x 0 + x 1 ≤ 4)
    (hne : ∃ i, x i ≠ 2) : ownUtility x < ownUtility ![2, 2] := by
  obtain ⟨i, hi⟩ := hne
  have hh := weighted_log_support_strict (I := Fin 2) (fun _ => 1) (fun _ => 3)
    (fun i => x i + 1) (by intro j; norm_num) (by intro j; norm_num)
    (by intro j; linarith [hx j]) (by simp only [Fin.sum_univ_two]; linarith)
    ⟨i, zero_lt_one, by intro he; apply hi; linarith⟩
  norm_num [ownUtility, Fin.sum_univ_two] at hh ⊢
  linarith

/-- The unique ordinary allocation gives each consumer two units of each commodity. -/
theorem ordinary_allocation {p x} (he : WalrasianEquilibrium economy p x Empty.elim) :
    x = splitAllocation 2 2 := by
  have hp := ordinary_prices_positive he
  have hpeq := ordinary_prices_equal he
  have heach : ∀ h i, x h i = 2 := by
    intro h i
    have hb := ordinary_budget_eq he h
    rw [hpeq] at hb
    have hsum : x h 0 + x h 1 = 4 := by
      split_ifs at hb <;> nlinarith [hp 1]
    have hcandidate : p ⬝ᵥ ![2, 2] ≤ wealth economy p Empty.elim h := by
      have hb' := he.budget h
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hb' ⊢
      rw [hpeq] at hb' ⊢
      have hh := congrArg (fun v : ℝ => p 1 * v) hsum
      nlinarith
    have hmax := he.consumer_optimal h ![2, 2] (by intro j; fin_cases j <;> norm_num)
      hcandidate
    by_contra hn
    exact (not_lt_of_ge hmax) (balanced_strict (he.consumption_mem h) hsum.le ⟨i, hn⟩)
  funext h i
  fin_cases h <;> fin_cases i <;> norm_num [splitAllocation, heach]

/-- The balanced allocation and any common strictly positive price are an ordinary equilibrium. -/
theorem ordinary_equilibrium {c : ℝ} (hc : 0 < c) :
    WalrasianEquilibrium economy ![c, c] (splitAllocation 2 2) Empty.elim := by
  refine ⟨?_, ?_, ?_, (fun f => nomatch f), (fun f => nomatch f), ?_⟩
  · intro h i; fin_cases h <;> fin_cases i <;> norm_num [economy, splitAllocation]
  · intro h; fin_cases h <;>
      simp [economy, wealth, dotProduct, Fin.sum_univ_two, splitAllocation] <;> ring_nf <;>
      exact le_rfl
  · intro h y hy hb
    have hsum : y 0 + y 1 ≤ 4 := by
      fin_cases h <;> simp [economy, wealth, dotProduct, Fin.sum_univ_two] at hb <;> nlinarith
    have hh := balanced_max hy hsum
    fin_cases h <;> simpa [economy, splitAllocation, show (4 : ℝ) - 2 = 2 by norm_num] using hh
  · intro i; fin_cases i <;> norm_num [economy, splitAllocation, Fin.sum_univ_two]

/-- **Problem 15.11(b):** all ordinary equilibria, with the full price-scale freedom. -/
theorem problem_15_11b_equilibria (p : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) :
    WalrasianEquilibrium economy p x Empty.elim ↔
      ∃ c : ℝ, 0 < c ∧ p = ![c, c] ∧ x = splitAllocation 2 2 := by
  constructor
  · intro he
    refine ⟨p 0, ordinary_prices_positive he 0, ?_, ordinary_allocation he⟩
    funext i
    fin_cases i <;> simp [ordinary_prices_equal he]
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ordinary_equilibrium hc

/-- **Problem 15.11(b):** the ordinary equilibrium fails Pareto efficiency. -/
theorem problem_15_11b_inefficient : ¬ Efficient (splitAllocation 2 2) := by
  intro he
  obtain ⟨A, B, hA, hB, hAB, heq⟩ := (problem_15_11a _).mp he
  have ha := congrFun (congrFun heq 0) 0
  have hb := congrFun (congrFun heq 0) 1
  change 2 = logPlanner (A + B / 2) B at ha
  change 2 = logPlanner A B at hb
  have h0 := logPlanner_support hA hB hAB (s := 0) (by norm_num)
  have h1 := logPlanner_support hA hB hAB (s := 4) (by norm_num)
  have h2 := logPlanner_support (show 0 ≤ A + B / 2 by positivity) hB
    (show 0 < A + B / 2 + B by linarith) (s := 0) (by norm_num)
  have h3 := logPlanner_support (show 0 ≤ A + B / 2 by positivity) hB
    (show 0 < A + B / 2 + B by linarith) (s := 4) (by norm_num)
  rw [← hb] at h0 h1
  rw [← ha] at h2 h3
  norm_num at h0 h1 h2 h3
  linarith

end Kreps.EfficiencyAndCore.ExternalityExample
