/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEDemandProduction.PartialProduction
import Mathlib.Analysis.Real.Cardinality

/-!
# Unobserved factors and infinite datasets

Chambers and Echenique, *Revealed Preference Theory*, Remark 6.8 (p. 90) says that each of the
results of §6.2 could be proved with infinite datasets. For Theorems 6.4, 6.6, 6.7, 6.9 and
Corollaries 6.5 and 6.12 this is true, and those results are stated for any number of observations
where they are proved. This module settles the other two results.

* The condition of Theorem 6.10, for matrices with finitely many nonzero entries, is necessary for
  any number of observations, but not sufficient for countably many.
* Corollary 6.11 holds for countably many observations and fails for uncountably many.
-/

namespace CE.DemandProduction

open CE.Foundations

namespace PartialData

/-- The condition of Theorem 6.10 on a finite set of observations. -/
def BalancedOn {κ μ ν : Type*} [Fintype μ] (P : PartialData κ μ ν) (s : Finset κ) : Prop :=
  ∀ Λ : κ → κ → ℝ, (∀ j k, 0 ≤ Λ j k) →
    (∀ k ∈ s, ∑ j ∈ s, Λ j k • P.q k = ∑ j ∈ s, Λ k j • P.q j) →
    ∑ j ∈ s, ∑ k ∈ s, Λ j k * (P.p k ⬝ᵥ (P.y j - P.y k)) ≤ 0

/-- **Remark 6.8 for Theorem 6.10**, the true half: for any number of observations the condition of
the theorem is necessary for every finite set of them. -/
theorem remark_6_8_theorem_6_10_necessary {κ μ ν : Type*} [Fintype μ] [Fintype ν]
    (P : PartialData κ μ ν) (h : P.Rationalizable) (s : Finset κ) : P.BalancedOn s := by
  obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
  exact fun Λ hΛ hb => P.balance_of_solution s (fun j _ k _ => hx j k) hΛ hb

/-- **Remark 6.8 is false for Theorem 6.10**: countably many observations that satisfy the condition
on every finite set but are not rationalizable. Observations `0` and `1` have output `0` and prices
`(2, 1)` and `(1, 2)` of two unobserved goods; observation `n ≥ 2` has output `n` and prices
`(3, 3)`. The first `n` observations need an unobserved quantity of order `n`. -/
theorem remark_6_8_theorem_6_10_printed_false : ∃ P : PartialData ℕ (Fin 1) (Fin 2),
    (∀ s, P.BalancedOn s) ∧ ¬ P.Rationalizable := by
  let Y : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then 0 else n
  let Q : ℕ → Fin 2 → ℝ := fun n => if n = 0 then ![2, 1] else if n = 1 then ![1, 2] else ![3, 3]
  let P : PartialData ℕ (Fin 1) (Fin 2) :=
    { y := fun n _ => Y n, p := fun _ _ => 1, q := Q, p_pos := fun _ _ => one_pos
      q_pos := fun n i => by
        simp only [Q]
        split_ifs <;> fin_cases i <;> norm_num }
  have hdot : ∀ j k, P.p k ⬝ᵥ (P.y j - P.y k) = Y j - Y k := fun j k => by simp [P, dotProduct]
  refine ⟨P, fun s Λ hΛ hb => ?_, fun h => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ n ∈ s, (n : ℝ) ≤ T :=
      ⟨∑ n ∈ s, (n : ℝ), fun n hn =>
        Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)) (fun n _ => Nat.cast_nonneg n) hn⟩
    let x : ℕ → Fin 2 → ℝ := fun n =>
      if n = 0 then ![|T|, -|T|] else if n = 1 then ![-|T|, |T|] else ![-(n : ℝ) / 6, -(n : ℝ) / 6]
    refine P.balance_of_solution s (x := x) (fun j hj k hk => ?_) hΛ hb
    have hj' := (hT j hj).trans (le_abs_self T)
    have hk' := (hT k hk).trans (le_abs_self T)
    have h0 := abs_nonneg T
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hdot]
    simp only [P, Q, Y, x, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    split_ifs <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  · obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 h
    obtain ⟨n, hn⟩ := exists_nat_gt (P.q 1 ⬝ᵥ (x 1 - x 0))
    have h1 := hx (n + 2) 0
    have h2 := hx (n + 2) 1
    have h3 := hx 0 (n + 2)
    rw [hdot] at h1 h2 h3
    simp only [P, Q, Y, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false, one_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.cast_add,
      Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 hn
    linarith

/-! ### Corollary 6.11 for countable datasets -/

/-- A sequence chosen one term after the other: term `n` depends on the earlier terms. -/
noncomputable def chooseSeq {E : Type*} [Zero E] (G : ℕ → (ℕ → E) → E) (n : ℕ) : E :=
  G n fun m => if _ : m < n then chooseSeq G m else 0
termination_by n

/-- Finitely many lower bounds are met by a large multiple of positive numbers. -/
theorem exists_large_multiple {κ : Type*} (J : Finset κ) (a b : κ → ℝ) (hb : ∀ j ∈ J, 0 < b j) :
    ∃ T : ℝ, ∀ j ∈ J, a j ≤ T * b j := by
  refine ⟨∑ j ∈ J, |a j| / b j, fun j hj => ?_⟩
  have h := Finset.single_le_sum (f := fun j => |a j| / b j)
    (fun i hi => div_nonneg (abs_nonneg _) (hb i hi).le) hj
  calc a j ≤ |a j| := le_abs_self _
    _ = |a j| / b j * b j := (div_mul_cancel₀ _ (hb j hj).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h (hb j hj).le

/-- One step of the construction: with conically independent prices the inequalities between an
observation `k` and finitely many others can be solved for `x k`, whatever the other quantities. -/
theorem exists_next {κ μ ν : Type*} [Fintype μ] [Fintype ν] (P : PartialData κ μ ν)
    (h : ConicallyIndependent P.q) (k : κ) (J : Finset κ) (hk : k ∉ J) (x : κ → ν → ℝ) :
    ∃ z : ν → ℝ, ∀ j ∈ J, P.p k ⬝ᵥ (P.y j - P.y k) ≤ P.q k ⬝ᵥ (z - x j) ∧
      P.p j ⬝ᵥ (P.y k - P.y j) ≤ P.q j ⬝ᵥ (x j - z) := by
  obtain ⟨d, h1, h2⟩ : ∃ d : ν → ℝ, 0 < P.q k ⬝ᵥ d ∧ ∀ j ∈ J, P.q j ⬝ᵥ d ≤ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨η, hη, hb⟩ := (farkas_rows (fun j : J => P.q j) (P.q k)).1 fun θ hθ => by
      by_contra hlt
      obtain ⟨j, hj, hpos⟩ := hn (-θ) (by rw [dotProduct_neg]; linarith)
      rw [dotProduct_neg] at hpos
      linarith [hθ ⟨j, hj⟩]
    refine h k ?_
    have : P.q k = ∑ j : J, η j • P.q j := by
      funext i
      rw [hb i]
      simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨η j, hη j⟩ : {r : ℝ // 0 ≤ r})
      (Submodule.subset_span ⟨j, fun he => hk (he ▸ j.2), rfl⟩)
  have hν : Nonempty ν := by
    by_contra hν
    rw [not_nonempty_iff] at hν
    simp [dotProduct] at h1
  have hone : ∀ j, 0 < P.q j ⬝ᵥ fun _ => (1 : ℝ) := fun j =>
    Finset.sum_pos (fun i _ => mul_pos (P.q_pos j i) one_pos) Finset.univ_nonempty
  obtain ⟨T, hT⟩ := exists_large_multiple J
    (fun j => P.p j ⬝ᵥ (P.y k - P.y j) - P.q j ⬝ᵥ x j) (fun j => P.q j ⬝ᵥ fun _ => (1 : ℝ))
    fun j _ => hone j
  obtain ⟨R, hR⟩ := exists_large_multiple J
    (fun j => P.p k ⬝ᵥ (P.y j - P.y k) + P.q k ⬝ᵥ x j + T * (P.q k ⬝ᵥ fun _ => (1 : ℝ)))
    (fun _ => P.q k ⬝ᵥ d) fun _ _ => h1
  refine ⟨max R 0 • d - T • fun _ => 1, fun j hj => ⟨?_, ?_⟩⟩
  · have e1 := hR j hj
    have e2 := mul_le_mul_of_nonneg_right (le_max_left R 0) h1.le
    rw [dotProduct_sub (P.q k), dotProduct_sub (P.q k), dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    linarith
  · have e1 := hT j hj
    have e2 := mul_nonpos_of_nonneg_of_nonpos (le_max_right R 0) (h2 j hj)
    rw [dotProduct_sub (P.q j), dotProduct_sub (P.q j), dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    linarith

/-- **Remark 6.8 for Corollary 6.11**, the true part: with conically independent prices of the
unobserved goods, countably many observations are rationalizable. The unobserved quantities are
chosen one observation after the other. -/
theorem remark_6_8_corollary_6_11_countable {κ μ ν : Type*} [Countable κ] [Fintype μ] [Fintype ν]
    (P : PartialData κ μ ν) (h : ConicallyIndependent P.q) : P.Rationalizable := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  have hfin : ∀ n, {j | f j < n}.Finite := fun n =>
    Set.Finite.preimage hf.injOn (Set.finite_lt_nat n)
  choose z hz using fun k x => P.exists_next h k (hfin (f k)).toFinset (by simp) x
  let G : ℕ → (ℕ → ν → ℝ) → ν → ℝ := fun n prev =>
    if hn : ∃ k, f k = n then z hn.choose fun j => prev (f j) else 0
  let x : κ → ν → ℝ := fun k => chooseSeq G (f k)
  have hx : ∀ k, x k = z k fun j => if f j < f k then x j else 0 := fun k => by
    have hn : ∃ l, f l = f k := ⟨k, rfl⟩
    have hc : hn.choose = k := hf hn.choose_spec
    simp only [x]
    rw [chooseSeq]
    simp only [G, hn, ↓reduceDIte, hc, dite_eq_ite]
  rw [rationalizable_iff_solution]
  refine ⟨x, fun j k => ?_⟩
  rcases lt_trichotomy (f j) (f k) with hjk | hjk | hjk
  · have := (hz k (fun j => if f j < f k then x j else 0) j (by simpa using hjk)).1
    rwa [← hx k, ite_eq_left_of_eq_true _ _ (eq_true hjk)] at this
  · rw [hf hjk]
    simp
  · have := (hz j (fun k => if f k < f j then x k else 0) k (by simpa using hjk)).2
    rwa [← hx j, ite_eq_left_of_eq_true _ _ (eq_true hjk)] at this

/-! ### Uncountable datasets -/

/-- Two sequences that agree before `n` have Cantor sums that differ by `c ^ n` times the
difference of the sums of the tails. -/
theorem cantor_sub {c : ℝ} (h1 : 0 ≤ c) (h2 : c < 1) (n : ℕ) : ∀ f g : ℕ → Bool,
    (∀ k < n, f k = g k) → Cardinal.cantorFunction c f - Cardinal.cantorFunction c g =
      c ^ n * (Cardinal.cantorFunction c (fun k => f (k + n)) -
        Cardinal.cantorFunction c fun k => g (k + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro f g h
    rw [Cardinal.cantorFunction_succ f h1 h2, Cardinal.cantorFunction_succ g h1 h2,
      h 0 (Nat.succ_pos n)]
    have := ih (fun k => f (k + 1)) (fun k => g (k + 1)) fun k hk => h (k + 1) (by lia)
    simp only [add_assoc, add_sub_add_left_eq_sub] at this ⊢
    rw [← mul_sub, this, pow_succ, add_comm n 1]
    ring

theorem cantor_bounds {c : ℝ} (h1 : 0 ≤ c) (h2 : c < 1) (f : ℕ → Bool) :
    0 ≤ Cardinal.cantorFunction c f ∧ Cardinal.cantorFunction c f ≤ (1 - c)⁻¹ := by
  refine ⟨tsum_nonneg fun n => Cardinal.cantorFunctionAux_nonneg h1, ?_⟩
  refine (Cardinal.cantorFunction_le h1 h2 (g := fun _ => true) fun _ _ => rfl).trans (le_of_eq ?_)
  rw [Cardinal.cantorFunction, ← tsum_geometric_of_lt_one h1 h2]
  exact tsum_congr fun n => Cardinal.cantorFunctionAux_true rfl

/-- With ratio `1 / 3`, sequences that first differ at `n` have sums at distance at least
`(1 / 3) ^ n / 2`. -/
theorem cantor_gap {n : ℕ} {f g : ℕ → Bool} (h : ∀ k < n, f k = g k) (hn : f n ≠ g n) :
    (1 / 3 : ℝ) ^ n / 2 ≤
      |Cardinal.cantorFunction (1 / 3) f - Cardinal.cantorFunction (1 / 3) g| := by
  have key : ∀ f g : ℕ → Bool, f n = true → g n = false →
      1 / 2 ≤ Cardinal.cantorFunction (1 / 3) (fun k => f (k + n)) -
        Cardinal.cantorFunction (1 / 3) fun k => g (k + n) := fun f g hf hg => by
    rw [Cardinal.cantorFunction_succ (fun k => f (k + n)) (by norm_num) (by norm_num),
      Cardinal.cantorFunction_succ (fun k => g (k + n)) (by norm_num) (by norm_num)]
    simp only [zero_add, hf, hg, Bool.cond_true, Bool.cond_false]
    have b1 := (cantor_bounds (c := 1 / 3) (by norm_num) (by norm_num)
      fun k => f (k + 1 + n)).1
    have b2 := (cantor_bounds (c := 1 / 3) (by norm_num) (by norm_num)
      fun k => g (k + 1 + n)).2
    norm_num at b1 b2 ⊢
    linarith
  rw [cantor_sub (by norm_num) (by norm_num) n f g h, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 3) ^ n), div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases hf : f n <;> cases hg : g n
  · exact absurd (hf.trans hg.symm) hn
  · rw [abs_sub_comm]
    exact (key g f hg hf).trans (le_abs_self _)
  · exact (key f g hf hg).trans (le_abs_self _)
  · exact absurd (hf.trans hg.symm) hn

/-- With ratio `1 / 27`, sequences that agree before `n` have sums at distance at most
`2 * (1 / 27) ^ n`. -/
theorem cantor_close {n : ℕ} {f g : ℕ → Bool} (h : ∀ k < n, f k = g k) :
    |Cardinal.cantorFunction (1 / 27) f - Cardinal.cantorFunction (1 / 27) g| ≤
      2 * (1 / 27 : ℝ) ^ n := by
  rw [cantor_sub (by norm_num) (by norm_num) n f g h, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 27) ^ n), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨a1, a2⟩ := cantor_bounds (c := 1 / 27) (by norm_num) (by norm_num) fun k => f (k + n)
  obtain ⟨b1, b2⟩ := cantor_bounds (c := 1 / 27) (by norm_num) (by norm_num) fun k => g (k + n)
  norm_num at a2 b2
  rw [abs_le]
  constructor <;> linarith

/-- **Remark 6.8 is false for Corollary 6.11 with uncountably many observations.** The observations
are the sequences `b` of zeros and ones. One observed good has price `1 + s b` and output `- s b`,
for the Cantor sum `s` of ratio `1 / 3`. Three unobserved goods have prices `(1, h, h ^ 2)`, for
`h = 1 +` the Cantor sum of ratio `1 / 27`. Unobserved quantities that rationalize the data would
be bounded on an infinite set of sequences. Two of these sequences agree up to a late date, and then
the difference of the unobserved prices is too small to make up for the observed goods. -/
theorem remark_6_8_corollary_6_11_printed_false :
    ∃ P : PartialData (ℕ → Bool) (Fin 1) (Fin 3), ConicallyIndependent P.q ∧
      ¬ P.Rationalizable := by
  let a : (ℕ → Bool) → ℝ := Cardinal.cantorFunction (1 / 3)
  let h : (ℕ → Bool) → ℝ := fun b => 1 + Cardinal.cantorFunction (1 / 27) b
  have ha : ∀ b, 0 ≤ a b := fun b => (cantor_bounds (by norm_num) (by norm_num) b).1
  have hh : ∀ b, 1 ≤ h b ∧ h b ≤ 3 := fun b => by
    obtain ⟨h1, h2⟩ := cantor_bounds (c := 1 / 27) (by norm_num) (by norm_num) b
    norm_num at h2
    simp only [h]
    constructor <;> linarith
  let P : PartialData (ℕ → Bool) (Fin 1) (Fin 3) :=
    { y := fun b _ => -a b, p := fun b _ => 1 + a b, q := fun b => ![1, h b, h b ^ 2]
      p_pos := fun b _ => by linarith [ha b]
      q_pos := fun b i => by
        have := (hh b).1
        fin_cases i
        · exact one_pos
        · change 0 < h b
          linarith
        · change 0 < h b ^ 2
          positivity }
  refine ⟨P, conicallyIndependent_parabola fun b b' hb => ?_, fun hr => ?_⟩
  · exact Cardinal.cantorFunction_injective (c := 1 / 27) (by norm_num) (by norm_num)
      (add_left_cancel hb)
  obtain ⟨x, hx⟩ := P.rationalizable_iff_solution.1 hr
  have hm : ∀ b, ∃ m : ℕ, |x b 1| ≤ m ∧ |x b 2| ≤ m := fun b => by
    obtain ⟨m, hm⟩ := exists_nat_ge (max |x b 1| |x b 2|)
    exact ⟨m, (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  obtain ⟨m, hinf⟩ : ∃ m : ℕ, {b | |x b 1| ≤ m ∧ |x b 2| ≤ m}.Infinite := by
    by_contra hn
    push Not at hn
    have hc : (Set.univ : Set (ℕ → Bool)).Countable := by
      refine (Set.countable_iUnion fun m => (hn m).countable).mono fun b _ => ?_
      obtain ⟨m, hm⟩ := hm b
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    have := Set.countable_univ_iff.1 hc
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := he fun n => !(e n n)
    have := congrFun hn n
    simp at this
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (112 * (m : ℝ)) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨b, hb, b', hb', hne, hag⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun b : ℕ → Bool => fun k : Fin n => b k) (t := Set.univ) (fun _ _ => Set.mem_univ _)
    Set.finite_univ
  have hex : ∃ k, b k ≠ b' k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  set N := Nat.find hex with hN
  have hN1 : b N ≠ b' N := Nat.find_spec hex
  have hN2 : ∀ k < N, b k = b' k := fun k hk => not_not.1 (Nat.find_min hex hk)
  have hnN : n ≤ N := by
    by_contra hlt
    exact hN1 (congrFun hag ⟨N, not_le.1 hlt⟩)
  have g1 := cantor_gap hN2 hN1
  have g2 := cantor_close hN2
  have c1 := hx b b'
  have c2 := hx b' b
  simp only [P, dotProduct, Fin.sum_univ_one, Fin.sum_univ_three, Pi.sub_apply,
    Matrix.cons_val] at c1 c2
  have e1 : (a b - a b') ^ 2 ≤ (h b - h b') * (x b 1 - x b' 1) +
      (h b - h b') * ((h b + h b') * (x b 2 - x b' 2)) := by nlinarith
  have e2 : |h b - h b'| ≤ 2 * (1 / 27 : ℝ) ^ N := by simpa [h] using g2
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have e3 : |x b 1 - x b' 1| ≤ 2 * m := (abs_sub _ _).trans (by linarith [hb.1, hb'.1])
  have e4 : |x b 2 - x b' 2| ≤ 2 * m := (abs_sub _ _).trans (by linarith [hb.2, hb'.2])
  have e5 : |(h b + h b') * (x b 2 - x b' 2)| ≤ 6 * (2 * m) := by
    rw [abs_mul]
    refine mul_le_mul ?_ e4 (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (by linarith [(hh b).1, (hh b').1])]
    linarith [(hh b).2, (hh b').2]
  have e6 : (a b - a b') ^ 2 ≤ 2 * (1 / 27 : ℝ) ^ N * (14 * m) := by
    calc (a b - a b') ^ 2 ≤ (h b - h b') * ((x b 1 - x b' 1) +
          (h b + h b') * (x b 2 - x b' 2)) := by linarith
      _ ≤ |h b - h b'| * |(x b 1 - x b' 1) + (h b + h b') * (x b 2 - x b' 2)| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ _ := mul_le_mul e2 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  have e7 : ((1 / 3 : ℝ) ^ N / 2) ^ 2 ≤ (a b - a b') ^ 2 := by
    rw [← sq_abs (a b - a b')]
    exact pow_le_pow_left₀ (by positivity) g1 2
  have e8 : (3 : ℝ) ^ n ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) hnN
  have e9 : (1 / 27 : ℝ) ^ N = (1 / 3 : ℝ) ^ N * ((1 / 3 : ℝ) ^ N * (1 / 3 : ℝ) ^ N) := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have e10 : (1 / 3 : ℝ) ^ N * 3 ^ N = 1 := by
    rw [← mul_pow]
    norm_num
  have hu : (0 : ℝ) < (1 / 3) ^ N := by positivity
  set u := (1 / 3 : ℝ) ^ N
  rw [e9] at e6
  have e11 : u ^ 2 ≤ u ^ 2 * (u * (112 * m)) := by nlinarith
  have e12 : 1 ≤ u * (112 * m) := by
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.1 hlt) (pow_pos hu 2)
    linarith
  have e13 : u * (112 * m) < u * 3 ^ N := mul_lt_mul_of_pos_left (hn.trans_le e8) hu
  linarith

end PartialData

end CE.DemandProduction
