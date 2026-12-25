/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoiceUnderUncertainty.SimpleLottery
import GilboaLotteriesBets.Bets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.GroupTheory.Perm.Fin

/-!
# Additivity, elicitation of probabilities, and the roulette wheel

Gilboa, pp. 129 and 132-133. Two equally likely states: additivity forces risk neutrality, while
indifference between the two unit bets does not. The probabilities can be read off simple
comparisons. If a bet pays in slots of an objective roulette wheel, expected utility satisfies
the additivity axiom.
-/

namespace Gilboa.LotteriesBets

open Kreps.ChoiceUnderUncertainty

/-- **The example for D3** (Gilboa, p. 129). With two states, additivity and the indifference
between `(1, -1)` and `(-1, 1)` imply that `(2, -2)` is indifferent to `(0, 0)`. -/
theorem claim_10_2_additivity_example {r : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop} (h3 : Additivity r)
    (h : Indifferent r ![1, -1] ![-1, 1]) : Indifferent r ![2, -2] ![0, 0] := by
  have h1 : (![1, -1] : Fin 2 → ℝ) + ![1, -1] = ![2, -2] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  have h2 : (![-1, 1] : Fin 2 → ℝ) + ![1, -1] = ![0, 0] := by
    ext i
    fin_cases i <;> simp
  have h4 := (h3 ![1, -1] ![-1, 1] ![1, -1]).mp h.1
  have h5 := (h3 ![-1, 1] ![1, -1] ![1, -1]).mp h.2
  rw [h1, h2] at h4 h5
  exact ⟨h4, h5⟩

/-- Preference over bets on `n` states by expected utility with probabilities `p`. -/
def ExpectedUtilityBets {n : ℕ} (p : Fin n → ℝ) (u : ℝ → ℝ) (x y : Fin n → ℝ) : Prop :=
  ∑ i, p i * u (y i) ≤ ∑ i, p i * u (x i)

/-- **The indifference is compatible with every attitude to risk** (Gilboa, p. 129). An expected
utility maximizer with `u 1 ≠ u (-1)` is indifferent between `(1, -1)` and `(-1, 1)` if and only if
the two states are equally likely. -/
theorem claim_10_2_equally_likely {p : Fin 2 → ℝ} {u : ℝ → ℝ} (hu : u 1 ≠ u (-1)) :
    Indifferent (ExpectedUtilityBets p u) ![1, -1] ![-1, 1] ↔ p 0 = p 1 := by
  simp only [Indifferent, ExpectedUtilityBets, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (p 0 - p 1) * (u 1 - u (-1)) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · linarith
    · exact absurd (by linarith) hu
  · intro h
    rw [h]
    constructor <;> linarith

/-- For equally likely states the indifference holds for every utility function. -/
theorem claim_10_2_any_utility (u : ℝ → ℝ) (q : ℝ) :
    Indifferent (ExpectedUtilityBets (fun _ : Fin 2 => q) u) ![1, -1] ![-1, 1] := by
  simp only [Indifferent, ExpectedUtilityBets, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> linarith

/-- **Risk aversion violates additivity** (Gilboa, pp. 129 and 132). With two equally likely states
and a strictly concave utility, `(0, 0)` is strictly better than `(2, -2)`, so D3 fails. Hence
the theory can be refuted. -/
theorem claim_10_2_risk_averse_violates {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ Set.univ u) :
    Rational (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) ∧
      Strict (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) ![0, 0] ![2, -2] ∧
      ¬ Additivity (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) := by
  have h1 : Strict (ExpectedUtilityBets (fun _ : Fin 2 => 1 / 2) u) ![0, 0] ![2, -2] := by
    have h2 := hu.2 (Set.mem_univ 2) (Set.mem_univ (-2)) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    norm_num at h2
    simp only [Strict, ExpectedUtilityBets, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · linarith
    · intro h3
      linarith
  exact ⟨⟨fun x y => le_total _ _, fun x y z h2 h3 => h3.trans h2⟩, h1,
    fun h3 => h1.2 (claim_10_2_additivity_example h3 (claim_10_2_any_utility u _)).1⟩

/-- A strictly concave utility exists, so the previous statement is not empty. -/
theorem claim_10_2_risk_averse_instance : StrictConcaveOn ℝ Set.univ fun x : ℝ => -x ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  have h : 0 < a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (by positivity [sub_ne_zero.mpr hxy])
  nlinarith

/-- A sum of bets each at least as good as `y` is at least as good as the multiple of `y`. -/
theorem bets_sum_rank {V ι : Type*} [AddCommGroup V] {r : V → V → Prop} (h1 : Rational r)
    (h3 : Additivity r) (F : Finset ι) (x y : ι → V) (h : ∀ i, r (x i) (y i)) :
    r (∑ i ∈ F, x i) (∑ i ∈ F, y i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact complete_refl h1.1 _
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h4 := (h3 _ _ (∑ i ∈ F, x i)).mp (h a)
    have h5 := (h3 _ _ (y a)).mp ih
    rw [add_comm _ (y a), add_comm _ (y a)] at h5
    exact h1.2 _ _ _ h4 h5

/-- A positive multiple of a bet is at least as good as zero only if the bet is. -/
theorem bets_nsmul_cancel {V : Type*} [AddCommGroup V] {r : V → V → Prop} (h1 : Rational r)
    (h3 : Additivity r) {m : ℕ} (hm : 0 < m) {x : V} (h : r (m • x) 0) : r x 0 := by
  by_contra hn
  have h0 : r 0 x := (h1.1 x 0).resolve_left hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h4 : r 0 (k • x) := by
    have h5 := bets_sum_rank h1 h3 (Finset.range k) (fun _ => (0 : V)) (fun _ => x) fun _ => h0
    simpa using h5
  have h6 := (h3 0 (k • x) x).mp h4
  rw [zero_add, ← succ_nsmul] at h6
  exact hn (h1.2 _ _ _ h6 h)

/-- **Symmetry and additivity give the expectation** (Gilboa, p. 129). If a bet on `n + 1` states is
indifferent to every rearrangement of its payoffs over the states, then D1 and D3 make it
indifferent to the sure payment of its average. -/
theorem claim_10_2_symmetric_expectation {n : ℕ}
    {r : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Prop} (h1 : Rational r) (h3 : Additivity r)
    (x : Fin (n + 1) → ℝ) (h : ∀ e : Equiv.Perm (Fin (n + 1)), Indifferent r x (x ∘ e)) :
    Indifferent r x fun _ => (∑ i, x i) / (n + 1) := by
  let c : Fin (n + 1) → ℝ := fun _ => (∑ i, x i) / (n + 1)
  let rot (k : Fin (n + 1)) : Fin (n + 1) → ℝ := x ∘ Equiv.addRight k
  have hsum : ∑ k, rot k = (n + 1) • c := by
    ext i
    rw [Finset.sum_apply]
    change ∑ k, x (i + k) = _
    rw [Fintype.sum_equiv (Equiv.addLeft i) (fun k => x (i + k)) x fun _ => rfl]
    simp only [c, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hx : ∑ _k : Fin (n + 1), x = (n + 1) • x := by simp
  have h4 := bets_sum_rank h1 h3 Finset.univ (fun _ => x) rot fun k => (h _).1
  have h5 := bets_sum_rank h1 h3 Finset.univ rot (fun _ => x) fun k => (h _).2
  rw [hsum, hx] at h4 h5
  constructor
  · rw [claim_10_3_reduction h3] at h4 ⊢
    rw [← smul_sub] at h4
    exact bets_nsmul_cancel h1 h3 n.succ_pos h4
  · rw [claim_10_3_reduction h3] at h5 ⊢
    rw [← smul_sub] at h5
    exact bets_nsmul_cancel h1 h3 n.succ_pos h5

variable {n : ℕ} {r : (Fin n → ℝ) → (Fin n → ℝ) → Prop} {p : Fin n → ℝ}

/-- **Eliciting odds** (Gilboa, pp. 132-133). If the bet that pays `a` in state `i` and costs one
unit in state `j` is indifferent to the zero bet, then `p j = a * p i`. -/
theorem claim_10_4_odds (hp : ∀ x y, r x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) {i j : Fin n}
    (a : ℝ) (h : Indifferent r (a • Pi.single i 1 - Pi.single j 1) 0) : p j = a * p i := by
  have h1 : BetValue p (a • Pi.single i 1 - Pi.single j 1) = BetValue p 0 :=
    le_antisymm ((hp _ _).mp h.2) ((hp _ _).mp h.1)
  rw [map_sub, map_smul, bets_value_single, bets_value_single, map_zero, smul_eq_mul] at h1
  linarith

/-- **Every bet has one certainty equivalent**, its expected payoff. -/
theorem claim_10_4_certainty_equivalent (h0 : p ∈ ProbVector n)
    (hp : ∀ x y, r x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) (x : Fin n → ℝ) (b : ℝ) :
    Indifferent r x (fun _ => b) ↔ b = ∑ i, p i * x i := by
  have h1 : ∑ i, p i * b = b := by rw [← Finset.sum_mul, h0.2, one_mul]
  rw [Indifferent, hp, hp, h1]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- **Eliciting a probability** (Gilboa, pp. 132-133). The certainty equivalent of the bet that pays
one unit in state `i` is `p i`. -/
theorem claim_10_4_elicit_probability (h0 : p ∈ ProbVector n)
    (hp : ∀ x y, r x y ↔ ∑ i, p i * x i ≥ ∑ i, p i * y i) (i : Fin n) (b : ℝ) :
    Indifferent r (Pi.single i 1) (fun _ => b) ↔ b = p i := by
  rw [claim_10_4_certainty_equivalent h0 hp]
  have h1 := bets_value_single p i
  change ∑ j, p j * (Pi.single i 1 : Fin n → ℝ) j = p i at h1
  rw [h1]

/-- The lottery that wins (outcome `true`) with probability `k / 37`: the bettor holds `k` slots of
a fair roulette wheel (Gilboa, p. 133). -/
noncomputable def RouletteLottery (k : Fin 38) : SimpleLottery Bool :=
  Mix ⟨(k : ℝ) / 37, by positivity, by
    rw [div_le_one (by norm_num)]
    exact_mod_cast Nat.le_of_lt_succ k.isLt⟩ (PureLottery true) (PureLottery false)

/-- The subjective expected utility of a bet that pays in slots of the wheel. -/
noncomputable def RouletteValue (p : Fin n → ℝ) (u : Bool → ℝ) (x : Fin n → Fin 38) : ℝ :=
  ∑ i, p i * ExpectedUtility u (RouletteLottery (x i))

/-- The expected utility of a bet in slots is affine in the expected number of slots. -/
theorem claim_10_4_roulette_affine (h0 : p ∈ ProbVector n) (u : Bool → ℝ)
    (x : Fin n → Fin 38) : RouletteValue p u x =
      u false + (u true - u false) / 37 * ∑ i, p i * ((x i : ℕ) : ℝ) := by
  have h1 (i : Fin n) : p i * ExpectedUtility u (RouletteLottery (x i)) =
      p i * u false + (u true - u false) / 37 * (p i * ((x i : ℕ) : ℝ)) := by
    rw [RouletteLottery, expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
    ring
  rw [RouletteValue, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
    ← Finset.sum_mul, h0.2, one_mul, ← Finset.mul_sum]

/-- **The defence of additivity by objective probabilities** (Gilboa, p. 133). If bets pay in slots
of a fair roulette wheel, an expected utility maximizer satisfies additivity: adding the same
slots to two bets does not change their ranking, as long as the wheel has enough slots. -/
theorem claim_10_4_roulette_additive (h0 : p ∈ ProbVector n) (u : Bool → ℝ)
    (x y z x' y' : Fin n → Fin 38) (hx : ∀ i, (x' i : ℕ) = x i + z i)
    (hy : ∀ i, (y' i : ℕ) = y i + z i) :
    RouletteValue p u x ≥ RouletteValue p u y ↔ RouletteValue p u x' ≥ RouletteValue p u y' := by
  simp only [claim_10_4_roulette_affine h0]
  have h1 (a b c : Fin n → Fin 38) (h : ∀ i, (a i : ℕ) = b i + c i) :
      ∑ i, p i * ((a i : ℕ) : ℝ) = ∑ i, p i * ((b i : ℕ) : ℝ) + ∑ i, p i * ((c i : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]
    push_cast
    ring
  rw [h1 x' x z hx, h1 y' y z hy]
  constructor <;> intro h <;> linarith

end Gilboa.LotteriesBets
