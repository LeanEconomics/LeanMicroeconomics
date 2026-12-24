/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.ExpectedCountable
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases

/-!
# Theorem 7.9 as printed is false

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). With three prizes:

* lexicographic expected utility (first the probability of prize `0`, then that of prize `1`) is
  monotone, linear, extreme and mixture continuous, but no countably additive regular probability
  measure rationalizes it (`theorem_7_9_printed_false`). It is rationalized by the finitely
  additive probability carried by the utility vectors `(1, ε, 0)` with `ε` infinitely small;
* mixture continuity must include the end points of `[0, 1]`: if continuity is asked only on the
  open interval `(0, 1)`, there is a system with the other three properties that no finitely
  additive probability rationalizes (`theorem_7_9_open_interval_false`).
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

open Classical in
/-- The two-valued finitely additive probability carried by the vectors `p + ε q` for infinitely
small `ε > 0`: lexicographic expected utility, first `p`, then `q`. -/
noncomputable def lexProb (p q : Y → ℝ) (S : Set (Y → ℝ)) : ℝ :=
  if ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S then 1 else 0

theorem eventually_affine (a b : ℝ) :
    (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), a + ε * b ≤ 0) ∨
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a + ε * b := by
  have hc : Filter.Tendsto (fun ε : ℝ => a + ε * b) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have h1 : Continuous fun ε : ℝ => a + ε * b := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inl ((hc.eventually_lt_const h).mono fun ε h => h.le)
  · subst h
    rcases le_or_gt b 0 with hb | hb
    · refine Or.inl (hpos.mono fun ε h => ?_)
      rw [zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos h.le hb
    · refine Or.inr (hpos.mono fun ε h => ?_)
      rw [zero_add]
      exact mul_pos h hb
  · exact Or.inr (hc.eventually_const_lt h)

theorem lex_dot (p q : Y → ℝ) (ε : ℝ) (x y : Lottery Y) :
    (p + ε • q) ⬝ᵥ y.1 - (p + ε • q) ⬝ᵥ x.1 =
      (p ⬝ᵥ y.1 - p ⬝ᵥ x.1) + ε * (q ⬝ᵥ y.1 - q ⬝ᵥ x.1) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Every set of the algebra contains, or misses, all vectors `p + ε q` with `ε` small. -/
theorem lex_decided (p q : Y → ℝ) {S : Set (Y → ℝ)} (hS : S ∈ optAlgebra Y) :
    (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S) ∨
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∉ S := by
  induction hS using MeasureTheory.generateSetAlgebra_induction with
  | base S hS =>
    obtain ⟨A, x, hx, rfl⟩ := hS
    by_cases h : ∀ y ∈ A, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (p ⬝ᵥ y.1 - p ⬝ᵥ x.1) + ε * (q ⬝ᵥ y.1 - q ⬝ᵥ x.1) ≤ 0
    · left
      refine ((Filter.eventually_all_finset A).2 h).mono fun ε hε y hy => ?_
      have := hε y hy
      rw [← lex_dot] at this
      linarith
    · right
      simp only [not_forall] at h
      obtain ⟨y, hy, hn⟩ := h
      refine ((eventually_affine _ _).resolve_left hn).mono fun ε hε hmem => ?_
      rw [← lex_dot] at hε
      linarith [hmem y hy]
  | empty => exact Or.inr (Filter.Eventually.of_forall fun _ h => h)
  | compl S _ ih =>
    rcases ih with h | h
    · exact Or.inr (h.mono fun ε h h' => h' h)
    · exact Or.inl h
  | union S T _ _ ihS ihT =>
    rcases ihS with h | h
    · exact Or.inl (h.mono fun ε h => Or.inl h)
    rcases ihT with h' | h'
    · exact Or.inl (h'.mono fun ε h => Or.inr h)
    · exact Or.inr ((h.and h').mono fun ε h hST => hST.elim h.1 h.2)

omit [Fintype Y] in
theorem lexProb_eq_one {p q : Y → ℝ} {S : Set (Y → ℝ)}
    (h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S) : lexProb p q S = 1 := by
  simp only [lexProb, h, ↓reduceIte]

omit [Fintype Y] in
theorem lexProb_eq_zero {p q : Y → ℝ} {S : Set (Y → ℝ)}
    (h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∉ S) : lexProb p q S = 0 := by
  have hn : ¬ ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), p + ε • q ∈ S := fun h' => by
    obtain ⟨ε, h1, h2⟩ := (h.and h').exists
    exact h1 h2
  simp only [lexProb, hn, ↓reduceIte]

theorem isFinAddProb_lexProb (p q : Y → ℝ) : IsFinAddProb (optAlgebra Y) (lexProb p q) := by
  refine ⟨fun S _ => ?_, lexProb_eq_one (Filter.Eventually.of_forall fun _ => Set.mem_univ _),
    fun S hS T hT hd => ?_⟩
  · unfold lexProb
    split_ifs <;> norm_num
  · rcases lex_decided p q hS with h1 | h1
    · rw [lexProb_eq_one h1, lexProb_eq_one (h1.mono fun ε h => Or.inl h),
        lexProb_eq_zero (h1.mono fun ε h h' => Set.disjoint_left.1 hd h h'), add_zero]
    · rcases lex_decided p q hT with h2 | h2
      · rw [lexProb_eq_zero h1, lexProb_eq_one h2, lexProb_eq_one (h2.mono fun ε h => Or.inr h),
          zero_add]
      · rw [lexProb_eq_zero h1, lexProb_eq_zero h2,
          lexProb_eq_zero ((h1.and h2).mono fun ε h hST => hST.elim h.1 h.2), add_zero]

/-- If `p` and `q` together separate the lotteries, ties have probability zero. -/
theorem lexProb_uniqueMax {p q : Y → ℝ}
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y)
    (A : Finset (Lottery Y)) (hA : A.Nonempty) : lexProb p q (uniqueMax A) = 1 := by
  refine lexProb_eq_one ?_
  have h : ∀ x ∈ A, ∀ y ∈ A, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), x ≠ y →
      (p + ε • q) ⬝ᵥ x.1 ≠ (p + ε • q) ⬝ᵥ y.1 := by
    intro x _ y _
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun ε h => (h hxy).elim
    rcases eventually_affine (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) with h1 | h1
    · rcases eventually_affine (p ⬝ᵥ y.1 - p ⬝ᵥ x.1) (q ⬝ᵥ y.1 - q ⬝ᵥ x.1) with h2 | h2
      · exfalso
        have h3 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
            (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) = 0 :=
          (h1.and h2).mono fun ε h => by linarith [h.1, h.2]
        have hc : Continuous fun ε : ℝ =>
            (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) := by fun_prop
        have h4 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have h5 := tendsto_nhds_unique h4
          ((tendsto_const_nhds (x := (0 : ℝ))).congr' (h3.mono fun ε h => h.symm))
        simp only [zero_mul, add_zero] at h5
        have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
        obtain ⟨ε, h6, h7⟩ := (h3.and hpos).exists
        rw [h5, zero_add] at h6
        rcases mul_eq_zero.1 h6 with h8 | h8
        · exact h7.ne' h8
        · exact hxy (hpq x y (by linarith) (by linarith))
      · refine h2.mono fun ε h _ he => ?_
        rw [← lex_dot] at h
        linarith
    · refine h1.mono fun ε h _ he => ?_
      rw [← lex_dot] at h
      linarith
  have h2 := (Filter.eventually_all_finset A).2 fun x hx =>
    (Filter.eventually_all_finset A).2 fun y hy => h x hx y hy
  exact h2.mono fun ε h => mem_uniqueMax_of_ne hA h

/-- The system of choice probabilities of lexicographic expected utility. -/
noncomputable def lexRule (p q : Y → ℝ)
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y) :
    ChoiceProbabilities (Lottery Y) :=
  ofProb (lexProb p q) (isFinAddProb_lexProb p q) (lexProb_uniqueMax hpq)

theorem lexRule_rationalizes {p q : Y → ℝ}
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y) :
    FinAddRationalizes (lexRule p q hpq) (lexProb p q) :=
  ofProb_rationalizes _ _

/-- From a pair of lotteries the lexicographically better one is chosen. -/
theorem lexRule_pair {p q : Y → ℝ}
    (hpq : ∀ x y : Lottery Y, p ⬝ᵥ x.1 = p ⬝ᵥ y.1 → q ⬝ᵥ x.1 = q ⬝ᵥ y.1 → x = y)
    {A : Finset (Lottery Y)} {x y : Lottery Y} (hx : x ∈ A) (hy : y ∈ A)
    (h : p ⬝ᵥ y.1 < p ⬝ᵥ x.1 ∨ p ⬝ᵥ y.1 = p ⬝ᵥ x.1 ∧ q ⬝ᵥ y.1 < q ⬝ᵥ x.1) :
    (lexRule p q hpq).P A y = 0 := by
  rw [(lexRule_rationalizes hpq).eq A y hy]
  refine lexProb_eq_zero ?_
  have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) := by
    rcases h with h | ⟨h, h'⟩
    · refine (eventually_affine _ _).resolve_left fun h2 => ?_
      have hc : Continuous fun ε : ℝ =>
          (p ⬝ᵥ x.1 - p ⬝ᵥ y.1) + ε * (q ⬝ᵥ x.1 - q ⬝ᵥ y.1) := by fun_prop
      have h4 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h5 := le_of_tendsto h4 h2
      simp only [zero_mul, add_zero] at h5
      linarith
    · have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
      refine hpos.mono fun ε hε => ?_
      rw [h, sub_self, zero_add]
      exact mul_pos hε (sub_pos.2 h')
  refine h1.mono fun ε hε hmem => ?_
  rw [← lex_dot] at hε
  linarith [hmem x hx]

/-! ### Three prizes -/

/-- The unit vector of prize `i` among three prizes. -/
def prizeVec (i : Fin 3) : Fin 3 → ℝ := fun j => if j = i then 1 else 0

theorem prizeVec_dot (i : Fin 3) (x : Fin 3 → ℝ) : prizeVec i ⬝ᵥ x = x i := by
  simp [prizeVec, dotProduct]

theorem lottery_ext_three {x y : Lottery (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) :
    x = y := by
  have hx := x.2.2
  have hy := y.2.2
  rw [Fin.sum_univ_three] at hx hy
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · change x.1 2 = y.1 2
    linarith

/-- Lexicographic expected utility with three prizes: first the probability of prize `0`, then the
probability of prize `1`. -/
noncomputable def lexThree : ChoiceProbabilities (Lottery (Fin 3)) :=
  lexRule (prizeVec 0) (prizeVec 1) fun x y h0 h1 => by
    rw [prizeVec_dot, prizeVec_dot] at h0 h1
    exact lottery_ext_three h0 h1

/-- The lottery `(1/3 + a, 1/3 + b, 1/3 - a - b)`. -/
noncomputable def triLottery (a b : ℝ) (ha : |a| ≤ 1 / 6) (hb : |b| ≤ 1 / 6) :
    Lottery (Fin 3) :=
  ⟨![1 / 3 + a, 1 / 3 + b, 1 / 3 - a - b], by
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    intro i
    fin_cases i
    · change 0 ≤ 1 / 3 + a
      linarith
    · change 0 ≤ 1 / 3 + b
      linarith
    · change 0 ≤ 1 / 3 - a - b
      linarith, by
    rw [Fin.sum_univ_three]
    change 1 / 3 + a + (1 / 3 + b) + (1 / 3 - a - b) = 1
    ring⟩

theorem triLottery_dot (u : Fin 3 → ℝ) (a b : ℝ) (ha : |a| ≤ 1 / 6) (hb : |b| ≤ 1 / 6) :
    u ⬝ᵥ (triLottery a b ha hb).1 =
      (u 0 + u 1 + u 2) / 3 + a * (u 0 - u 2) + b * (u 1 - u 2) := by
  rw [dotProduct, Fin.sum_univ_three]
  change u 0 * (1 / 3 + a) + u 1 * (1 / 3 + b) + u 2 * (1 / 3 - a - b) = _
  ring

/-- Lexicographic expected utility on three prizes has the four properties of Theorem 7.9. -/
theorem lexThree_axioms : lexThree.Regular ∧ LinearRule lexThree ∧ ExtremeRule lexThree ∧
    MixtureContinuous lexThree :=
  (theorem_7_9 lexThree).1 ⟨_, lexRule_rationalizes _⟩

/-- No countably additive regular probability measure rationalizes lexicographic expected utility:
the utility vector would satisfy `u 1 > u 2` and `u 0 - u 2 ≥ k (u 1 - u 2)` for all `k`. -/
theorem lexThree_not_countably : ¬ CountablyRationalizable lexThree := by
  classical
  rintro ⟨μ, hμ⟩
  have h6 : |(1 / 6 : ℝ)| ≤ 1 / 6 := by
    rw [abs_of_pos (by norm_num)]
  have h0 : |(0 : ℝ)| ≤ 1 / 6 := by rw [abs_zero]; norm_num
  let z : Lottery (Fin 3) := triLottery 0 0 h0 h0
  let v : Lottery (Fin 3) := triLottery 0 (1 / 6) h0 h6
  have hk : ∀ k : ℕ, |(1 / (6 * ((k : ℝ) + 1)))| ≤ 1 / 6 := by
    intro k
    rw [abs_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h6' : |(-(1 / 6) : ℝ)| ≤ 1 / 6 := by rw [abs_neg]; exact h6
  let w : ℕ → Lottery (Fin 3) := fun k => triLottery (1 / (6 * ((k : ℝ) + 1))) (-(1 / 6)) (hk k) h6'
  have hnull : ∀ A : Finset (Lottery (Fin 3)), ∀ x ∈ A, lexThree.P A x = 0 →
      μ (optSet A x) = 0 := by
    intro A x hx h
    rw [hμ.eq A x hx, ENNReal.toReal_eq_zero_iff] at h
    refine h.resolve_right fun htop => ?_
    have := MeasureTheory.measure_mono (μ := μ) (Set.subset_univ (optSet A x))
    rw [htop, hμ.prob] at this
    exact absurd this (by simp)
  have h1 : μ (optSet {v, z} z) = 0 := by
    refine hnull _ _ (by simp) (lexRule_pair _ (x := v) (by simp) (by simp) (Or.inr ⟨?_, ?_⟩))
    · rw [triLottery_dot, triLottery_dot]
      simp [prizeVec]
    · rw [triLottery_dot, triLottery_dot]
      simp [prizeVec]
  have h2 : ∀ k, μ (optSet {w k, z} z) = 0 := by
    intro k
    refine hnull _ _ (by simp) (lexRule_pair _ (x := w k) (by simp) (by simp) (Or.inl ?_))
    rw [triLottery_dot, triLottery_dot]
    have : (0 : ℝ) < 1 / (6 * ((k : ℝ) + 1)) := by positivity
    simp only [prizeVec]
    norm_num
    positivity
  have h3 : μ (optSet {v, z} z ∪ ⋃ k, optSet {w k, z} z) = 0 :=
    MeasureTheory.measure_union_null h1 (MeasureTheory.measure_iUnion_null h2)
  have h4 : (optSet {v, z} z ∪ ⋃ k, optSet {w k, z} z) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun u => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, optSet, Set.mem_ofPred_eq,
      Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, le_refl, and_true,
      not_le] at hn
    obtain ⟨h5, h7⟩ := hn
    rw [triLottery_dot, triLottery_dot] at h5
    have h8 : 0 < u 1 - u 2 := by linarith
    obtain ⟨k, hk'⟩ := exists_nat_gt ((u 0 - u 2) / (u 1 - u 2))
    rw [div_lt_iff₀ h8] at hk'
    have h9 := h7 k
    rw [triLottery_dot, triLottery_dot] at h9
    have hpos : (0 : ℝ) < 6 * ((k : ℝ) + 1) := by positivity
    have h10 : 0 < (u 0 - u 2) - ((k : ℝ) + 1) * (u 1 - u 2) := by
      have h11 : 1 / (6 * ((k : ℝ) + 1)) * (u 0 - u 2) - 1 / 6 * (u 1 - u 2) =
          ((u 0 - u 2) - ((k : ℝ) + 1) * (u 1 - u 2)) / (6 * ((k : ℝ) + 1)) := by
        field_simp
      have h12 : 0 < 1 / (6 * ((k : ℝ) + 1)) * (u 0 - u 2) - 1 / 6 * (u 1 - u 2) := by linarith
      rw [h11] at h12
      exact (div_pos_iff_of_pos_right hpos).1 h12
    nlinarith
  rw [h4, hμ.prob] at h3
  exact one_ne_zero h3

/-- **Theorem 7.9 as printed is false** (Chambers-Echenique, p. 110), because the book asks for a
probability measure on the σ-algebra generated by the sets `N(A, x)`: with three prizes there is a
monotone, linear, extreme and mixture continuous system of choice probabilities that no countably
additive regular probability measure rationalizes. -/
theorem theorem_7_9_printed_false : ∃ C : ChoiceProbabilities (Lottery (Fin 3)),
    C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧ MixtureContinuous C ∧
      ¬ CountablyRationalizable C :=
  ⟨lexThree, lexThree_axioms.1, lexThree_axioms.2.1, lexThree_axioms.2.2.1, lexThree_axioms.2.2.2,
    lexThree_not_countably⟩

/-! ### Mixture continuity on the open interval is not enough -/

/-- All elements of `A` give the same probability to prize `0`. -/
def Vertical (A : Finset (Lottery (Fin 3))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x.1 0 = y.1 0

theorem lexSep (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (x y : Lottery (Fin 3))
    (h0 : (s • prizeVec 0) ⬝ᵥ x.1 = (s • prizeVec 0) ⬝ᵥ y.1)
    (h1 : (t • prizeVec 1) ⬝ᵥ x.1 = (t • prizeVec 1) ⬝ᵥ y.1) : x = y := by
  simp only [smul_dotProduct, prizeVec_dot, smul_eq_mul] at h0 h1
  exact lottery_ext_three (mul_left_cancel₀ hs h0) (mul_left_cancel₀ ht h1)

/-- Lexicographic rules: first `s` times the probability of prize `0`, then `t` times the
probability of prize `1`. -/
noncomputable def signRule (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    ChoiceProbabilities (Lottery (Fin 3)) :=
  lexRule (s • prizeVec 0) (t • prizeVec 1) (lexSep s t hs ht)

theorem signRule_axioms (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (signRule s t hs ht).Regular ∧ LinearRule (signRule s t hs ht) ∧
      ExtremeRule (signRule s t hs ht) ∧ MixtureContinuous (signRule s t hs ht) :=
  (theorem_7_9 _).1 ⟨_, lexRule_rationalizes _⟩

theorem signRule_zero {s t : ℝ} {hs : s ≠ 0} {ht : t ≠ 0} {A : Finset (Lottery (Fin 3))}
    {x y : Lottery (Fin 3)} (hx : x ∈ A) (hy : y ∈ A)
    (h : s * y.1 0 < s * x.1 0 ∨ s * y.1 0 = s * x.1 0 ∧ t * y.1 1 < t * x.1 1) :
    (signRule s t hs ht).P A y = 0 := by
  refine lexRule_pair _ hx hy ?_
  simpa only [smul_dotProduct, prizeVec_dot, smul_eq_mul] using h

theorem prob_le_one {X : Type*} (C : ChoiceProbabilities X) {A : Finset X} {x : X} (hx : x ∈ A) :
    C.P A x ≤ 1 := by
  rw [← C.sum_eq_one A ⟨x, hx⟩]
  exact Finset.single_le_sum (fun y _ => C.nonneg A y) hx

/-- First the largest probability of prize `0`, then the largest probability of prize `1`. -/
noncomputable def ruleUp : ChoiceProbabilities (Lottery (Fin 3)) :=
  signRule 1 1 one_ne_zero one_ne_zero

/-- First the smallest probability of prize `0`, then the largest probability of prize `1`. -/
noncomputable def ruleUp' : ChoiceProbabilities (Lottery (Fin 3)) :=
  signRule (-1) 1 (by norm_num) one_ne_zero

/-- First the largest probability of prize `0`, then the smallest probability of prize `1`. -/
noncomputable def ruleDown : ChoiceProbabilities (Lottery (Fin 3)) :=
  signRule 1 (-1) one_ne_zero (by norm_num)

open Classical in
/-- Toss a fair coin between two lexicographic rules: from sets on which the probability of prize
`0` is constant, choose the best or the worst element for prize `1`; from other sets, choose the
largest or the smallest probability of prize `0`, with ties broken in favour of prize `1`. -/
noncomputable def coinRule : ChoiceProbabilities (Lottery (Fin 3)) where
  P A x := if Vertical A then (ruleUp.P A x + ruleDown.P A x) / 2
    else (ruleUp.P A x + ruleUp'.P A x) / 2
  nonneg A x := by
    have h1 := ruleUp.nonneg A x
    have h2 := ruleUp'.nonneg A x
    have h3 := ruleDown.nonneg A x
    split_ifs <;> linarith
  eq_zero A x hx := by
    rw [ruleUp.eq_zero A x hx, ruleUp'.eq_zero A x hx, ruleDown.eq_zero A x hx]
    simp
  sum_eq_one A hA := by
    split_ifs
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ruleUp.sum_eq_one A hA,
        ruleDown.sum_eq_one A hA]
      norm_num
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ruleUp.sum_eq_one A hA,
        ruleUp'.sum_eq_one A hA]
      norm_num

theorem coinRule_regular : coinRule.Regular := by
  classical
  have r1 := (signRule_axioms 1 1 one_ne_zero one_ne_zero).1
  have r2 := (signRule_axioms (-1) 1 (by norm_num) one_ne_zero).1
  have r3 := (signRule_axioms 1 (-1) one_ne_zero (by norm_num)).1
  intro A B hAB x hx
  have h1 : ruleUp.P B x ≤ ruleUp.P A x := r1 A B hAB x hx
  have h2 : ruleUp'.P B x ≤ ruleUp'.P A x := r2 A B hAB x hx
  have h3 : ruleDown.P B x ≤ ruleDown.P A x := r3 A B hAB x hx
  simp only [coinRule]
  by_cases hB : Vertical B
  · have hA : Vertical A := fun a ha b hb => hB a (hAB ha) b (hAB hb)
    simp only [hA, hB, ↓reduceIte]
    linarith
  by_cases hA : Vertical A
  · simp only [hA, hB, ↓reduceIte]
    -- not both of `ruleUp`, `ruleUp'` can choose `x` from `B`
    have h4 : ruleUp.P B x = 0 ∨ ruleUp'.P B x = 0 := by
      by_contra hn
      push Not at hn
      refine hB fun a ha b hb => ?_
      have key : ∀ y ∈ B, y.1 0 = x.1 0 := by
        intro y hy
        refine le_antisymm ?_ ?_
        · by_contra hlt
          push Not at hlt
          exact hn.1 (signRule_zero hy (hAB hx) (Or.inl (by linarith)))
        · by_contra hlt
          push Not at hlt
          exact hn.2 (signRule_zero hy (hAB hx) (Or.inl (by linarith)))
      rw [key a ha, key b hb]
    by_cases htop : ∃ y ∈ A, x.1 1 < y.1 1
    · obtain ⟨y, hy, hlt⟩ := htop
      have e := hA x hx y hy
      have h5 : ruleUp.P B x = 0 :=
        signRule_zero (hAB hy) (hAB hx) (Or.inr ⟨by rw [e], by linarith⟩)
      have h6 : ruleUp'.P B x = 0 :=
        signRule_zero (hAB hy) (hAB hx) (Or.inr ⟨by rw [e], by linarith⟩)
      linarith [ruleUp.nonneg A x, ruleDown.nonneg A x]
    · push Not at htop
      have h5 : ruleUp.P A x = 1 := by
        rw [← ruleUp.sum_eq_one A ⟨x, hx⟩]
        refine (Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_).symm
        refine signRule_zero hx hy (Or.inr ⟨by rw [hA y hy x hx], ?_⟩)
        have := lt_of_le_of_ne (htop y hy) fun e => hne (lottery_ext_three (hA y hy x hx) e)
        linarith
      have h7 : ruleUp.P B x ≤ 1 := prob_le_one _ (hAB hx)
      have h8 : ruleUp'.P B x ≤ 1 := prob_le_one _ (hAB hx)
      rcases h4 with h4 | h4 <;> linarith [ruleDown.nonneg A x]
  · simp only [hA, hB, ↓reduceIte]
    linarith

theorem coinRule_linear : LinearRule coinRule := by
  classical
  have r1 := (signRule_axioms 1 1 one_ne_zero one_ne_zero).2.1
  have r2 := (signRule_axioms (-1) 1 (by norm_num) one_ne_zero).2.1
  have r3 := (signRule_axioms 1 (-1) one_ne_zero (by norm_num)).2.1
  intro t h0 h1 A x hx y
  have e1 : ruleUp.P _ _ = ruleUp.P A x := r1 t h0 h1 A x hx y
  have e2 : ruleUp'.P _ _ = ruleUp'.P A x := r2 t h0 h1 A x hx y
  have e3 : ruleDown.P _ _ = ruleDown.P A x := r3 t h0 h1 A x hx y
  have hV : Vertical (mixSet t A {y}) ↔ Vertical A := by
    constructor
    · intro h a ha b hb
      have := h _ (mix_mem_mixSet t ha (Finset.mem_singleton_self y)) _
        (mix_mem_mixSet t hb (Finset.mem_singleton_self y))
      rw [mix_apply, mix_apply] at this
      exact mul_left_cancel₀ h0.ne' (by linarith)
    · intro h a ha b hb
      obtain ⟨a', ha', _, hy, rfl⟩ := mem_mixSet.1 ha
      obtain ⟨b', hb', _, hy', rfl⟩ := mem_mixSet.1 hb
      rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hy', mix_apply, mix_apply,
        h a' ha' b' hb']
  simp only [coinRule, hV, e1, e2, e3]

theorem coinRule_extreme : ExtremeRule coinRule := by
  classical
  have r1 := (signRule_axioms 1 1 one_ne_zero one_ne_zero).2.2.1
  have r2 := (signRule_axioms (-1) 1 (by norm_num) one_ne_zero).2.2.1
  have r3 := (signRule_axioms 1 (-1) one_ne_zero (by norm_num)).2.2.1
  refine extremeRule_of_eq_zero fun A x hx h => ?_
  have e1 : ruleUp.P A x = 0 := r1.eq_zero hx h
  have e2 : ruleUp'.P A x = 0 := r2.eq_zero hx h
  have e3 : ruleDown.P A x = 0 := r3.eq_zero hx h
  simp [coinRule, e1, e2, e3]

theorem coinRule_not_rationalizable : ¬ FinAddRationalizable coinRule := by
  classical
  intro hC
  obtain ⟨hm, hl, he, hc⟩ := (theorem_7_9 _).1 hC
  have h6 : |(1 / 6 : ℝ)| ≤ 1 / 6 := by
    rw [abs_of_pos (by norm_num)]
  have h0 : |(0 : ℝ)| ≤ 1 / 6 := by rw [abs_zero]; norm_num
  let z : Lottery (Fin 3) := triLottery 0 0 h0 h0
  let v : Lottery (Fin 3) := triLottery 0 (1 / 6) h0 h6
  let r : Lottery (Fin 3) := triLottery (1 / 6) 0 h6 h0
  have z0 : z.1 0 = 1 / 3 + 0 := rfl
  have z1 : z.1 1 = 1 / 3 + 0 := rfl
  have v0 : v.1 0 = 1 / 3 + 0 := rfl
  have v1 : v.1 1 = 1 / 3 + 1 / 6 := rfl
  have r0 : r.1 0 = 1 / 3 + 1 / 6 := rfl
  have hzA : z ∈ ({z, v} : Finset (Lottery (Fin 3))) := by simp
  have hvA : v ∈ ({z, v} : Finset (Lottery (Fin 3))) := by simp
  have hzv : v ≠ z := fun e => by
    have : v.1 1 = z.1 1 := by rw [e]
    rw [v1, z1] at this
    norm_num at this
  have hV : Vertical {z, v} := by
    have key : ∀ x ∈ ({z, v} : Finset (Lottery (Fin 3))), x.1 0 = 1 / 3 + 0 := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact z0
      · rw [Finset.mem_singleton.1 hx]
        exact v0
    exact fun x hx y hy => by rw [key x hx, key y hy]
  -- from the vertical pair the worse element has probability one half
  have h1 : coinRule.P {z, v} z = 1 / 2 := by
    have e1 : ruleUp.P {z, v} z = 0 :=
      signRule_zero hvA hzA (Or.inr ⟨by rw [z0, v0], by rw [z1, v1]; norm_num⟩)
    have e2 : ruleDown.P {z, v} v = 0 :=
      signRule_zero hzA hvA (Or.inr ⟨by rw [z0, v0], by rw [z1, v1]; norm_num⟩)
    have e3 := ruleDown.sum_eq_one {z, v} ⟨z, hzA⟩
    rw [Finset.sum_pair hzv.symm, e2, add_zero] at e3
    simp [coinRule, hV, e1, e3]
  -- after a small perturbation it has probability zero
  have h2 := sum_mix_half hm hl he hc hzA (B := {z, r}) ⟨z, by simp⟩
  have hnV : ¬ Vertical (mixSet half {z, v} {z, r}) := by
    intro h
    have := h _ (mix_mem_mixSet half hzA (by simp : z ∈ ({z, r} : Finset _))) _
      (mix_mem_mixSet half hzA (by simp : r ∈ ({z, r} : Finset _)))
    rw [mix_apply, mix_apply, z0, r0] at this
    norm_num [half] at this
  have h3 : ∀ b ∈ ({z, r} : Finset (Lottery (Fin 3))),
      coinRule.P (mixSet half {z, v} {z, r}) (mix half z b) = 0 := by
    intro b hb
    have e0 : (mix half z b).1 0 = (mix half v b).1 0 := by rw [mix_apply, mix_apply, z0, v0]
    have e1 : (mix half z b).1 1 < (mix half v b).1 1 := by
      rw [mix_apply, mix_apply, z1, v1]
      norm_num [half]
    have hz := mix_mem_mixSet half hzA hb
    have hv := mix_mem_mixSet half hvA hb
    have e2 : ruleUp.P (mixSet half {z, v} {z, r}) (mix half z b) = 0 :=
      signRule_zero hv hz (Or.inr ⟨by rw [e0], by linarith⟩)
    have e3 : ruleUp'.P (mixSet half {z, v} {z, r}) (mix half z b) = 0 :=
      signRule_zero hv hz (Or.inr ⟨by rw [e0], by linarith⟩)
    simp [coinRule, hnV, e2, e3]
  rw [Finset.sum_eq_zero h3, h1] at h2
  norm_num at h2

/-- **Mixture continuity must be read on the closed interval `[0, 1]`** (p. 110). With three prizes
there is a system that is monotone, linear and extreme, and for which `P_{λA + (1 - λ)A'}` is weakly
continuous in `λ` on the open interval `(0, 1)`, but that is not rationalized by any regular
probability, not even a finitely additive one. -/
theorem theorem_7_9_open_interval_false : ∃ C : ChoiceProbabilities (Lottery (Fin 3)),
    C.Regular ∧ LinearRule C ∧ ExtremeRule C ∧
      (∀ A B : Finset (Lottery (Fin 3)), ∀ f : Lottery (Fin 3) → ℝ, Continuous f →
        ContinuousOn (fun t : unitInterval => expect C (mixSet t A B) f) (Set.Ioo 0 1)) ∧
      ¬ MixtureContinuous C ∧ ¬ FinAddRationalizable C := by
  have hn := coinRule_not_rationalizable
  refine ⟨coinRule, coinRule_regular, coinRule_linear, coinRule_extreme, fun A B f hf =>
    claim_7_3_open_interval_automatic coinRule_regular coinRule_linear coinRule_extreme A B hf,
    fun hc => hn ((theorem_7_9 _).2 ⟨coinRule_regular, coinRule_linear, coinRule_extreme, hc⟩), hn⟩

end CE.StochasticChoice
