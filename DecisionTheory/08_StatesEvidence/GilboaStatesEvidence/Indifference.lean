/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaStatesEvidence.FinitePrior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic

/-!
# The principle of indifference on finite partitions

Gilboa, pp. 23-28. The principle assigns probability `1 / n` to each of `n` outcomes. The outcomes
are cells of a partition of the states, so the probability of an event depends on the partition.
This module proves

* the two examples of p. 23 (two tosses of a coin, rain tomorrow);
* that varying the partition gives an event every rational probability strictly between 0 and 1 and
  no other number, once the event and its complement are infinite;
* that symmetry under relabelling forces the uniform probability (Section 4.2.1), with the case of
  a proposition and its negation;
* that the half turn is the only rotation other than the identity that is its own inverse (p. 28).
-/

namespace Gilboa.StatesEvidence

/-- The principle of indifference assigns the number `q` to the event `A` under some partition: the
states are divided into `n` nonempty cells by the map `c`, the event is the union of the cells in
`J`, and each cell gets probability `1 / n`. -/
def AssignedByIndifference {Ω : Type*} (A : Set Ω) (q : ℝ) : Prop :=
  ∃ (n : ℕ) (c : Ω → Fin n) (J : Finset (Fin n)),
    0 < n ∧ Function.Surjective c ∧ A = c ⁻¹' J ∧ q = (J.card : ℝ) / n

/-- The uniform prior on a nonempty finite set of outcomes. -/
noncomputable def uniformPrior (S : Type*) [Fintype S] [Nonempty S] : Prior S where
  weight _ := 1 / Fintype.card S
  weight_nonneg _ := by positivity
  weight_sum := by simp

/-- **The principle of indifference** (Gilboa, p. 23). If all `n` outcomes have the same
probability, that probability is `1 / n`. -/
theorem claim_4_indifference {S : Type*} [Fintype S] (P : Prior S)
    (h : ∀ s t, P.weight s = P.weight t) (s : S) : P.weight s = 1 / Fintype.card S := by
  have hsum := P.weight_sum
  rw [Finset.sum_congr rfl fun t _ ↦ h t s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hne : (Fintype.card S : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hsum
  field_simp
  linarith

/-- The probability of an event under the uniform prior is its share of the outcomes. -/
theorem uniformPrior_prob {S : Type*} [Fintype S] [Nonempty S] (A : S → Prop)
    [DecidablePred A] :
    (uniformPrior S).prob A = ((Finset.univ.filter A).card : ℝ) / Fintype.card S := by
  simp [Prior.prob, uniformPrior, div_eq_mul_inv]

/-- **Two tosses** (Gilboa, p. 23). With the two cells "two heads" and "not two heads", indifference
gives probability one half to two heads. -/
theorem claim_4_two_heads_half :
    AssignedByIndifference {ω : Bool × Bool | ω = (true, true)} (1 / 2) := by
  refine ⟨2, fun ω ↦ if ω = (true, true) then 0 else 1, {0}, by norm_num, ?_, ?_, by simp⟩
  · decide
  · ext ω
    by_cases h : ω = (true, true) <;> simp [h]

/-- **Two tosses, continued** (Gilboa, p. 23). The same argument gives one half to every one of the
four outcomes; but no probability does this, since the four numbers would add up to two. -/
theorem claim_4_same_argument_for_each_outcome :
    (∀ a : Bool × Bool, AssignedByIndifference {ω : Bool × Bool | ω = a} (1 / 2)) ∧
      ¬ ∃ P : Prior (Bool × Bool), ∀ a, P.weight a = 1 / 2 := by
  constructor
  · intro a
    refine ⟨2, fun ω ↦ if ω = a then 0 else 1, {0}, by norm_num, ?_, ?_, by simp⟩
    · revert a
      decide
    · ext ω
      by_cases h : ω = a <;> simp [h]
  · rintro ⟨P, hP⟩
    have h := P.weight_sum
    simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h
    norm_num at h

/-- **Two tosses, resolved** (Gilboa, p. 23). In the structure with four equally likely outcomes,
two heads have probability one quarter, and the other three outcomes together are three times as
likely. -/
theorem claim_4_three_outcomes_more_likely_than_one :
    (uniformPrior (Bool × Bool)).prob (fun ω ↦ ω = (true, true)) = 1 / 4 ∧
      (uniformPrior (Bool × Bool)).prob (fun ω ↦ ω ≠ (true, true)) = 3 / 4 := by
  constructor
  · rw [uniformPrior_prob, show (Finset.univ.filter fun ω : Bool × Bool ↦
      ω = (true, true)).card = 1 by decide]
    simp only [Fintype.card_prod, Fintype.card_bool]
    norm_num
  · rw [uniformPrior_prob, show (Finset.univ.filter fun ω : Bool × Bool ↦
      ω ≠ (true, true)).card = 3 by decide]
    simp only [Fintype.card_prod, Fintype.card_bool]
    norm_num

/-- **Rain tomorrow** (Gilboa, p. 23). With weather `0` (rain), `1` (snow) and `2` (no
precipitation), rain has probability one half if the cells are "rain" and "no rain", and one third
if all three are distinguished. -/
theorem claim_4_rain :
    AssignedByIndifference {ω : Fin 3 | ω = 0} (1 / 2) ∧
      AssignedByIndifference {ω : Fin 3 | ω = 0} (1 / 3) := by
  constructor
  · refine ⟨2, fun ω ↦ if ω = 0 then 0 else 1, {0}, by norm_num, by decide, ?_, by simp⟩
    ext ω
    by_cases h : ω = 0 <;> simp [h]
  · exact ⟨3, id, {0}, by norm_num, Function.surjective_id, by ext; simp, by simp⟩

/-- If an event has at least `k` states and its complement at least `m`, with `k` and `m` positive,
then some partition gives the event probability `k / (k + m)`. -/
theorem indifference_of_embeddings {Ω : Type*} (A : Set Ω) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (e : Fin k ↪ A) (f : Fin m ↪ (Aᶜ : Set Ω)) :
    AssignedByIndifference A ((k : ℝ) / (k + m)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨k + m, fun ω ↦ if h : ω ∈ A then Fin.castAdd m (Function.invFun e ⟨ω, h⟩)
    else Fin.natAdd k (Function.invFun f ⟨ω, h⟩), Finset.univ.filter (fun i ↦ (i : ℕ) < k),
    by omega, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · refine ⟨e j, ?_⟩
      simp [Function.leftInverse_invFun e.injective j]
    · refine ⟨f j, ?_⟩
      have hj : (f j : Ω) ∉ A := (f j).2
      simp [hj, Function.leftInverse_invFun f.injective j]
  · ext ω
    by_cases h : ω ∈ A <;> simp [h]
  · have hcard : (Finset.univ.filter (fun i : Fin (k + m) ↦ (i : ℕ) < k)).card = k := by
      rw [show (Finset.univ.filter (fun i : Fin (k + m) ↦ (i : ℕ) < k)) =
        Finset.univ.map (Fin.castAddEmb m) from ?_]
      · simp
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨i, h⟩, rfl⟩, by rintro ⟨j, rfl⟩; simp⟩
    rw [hcard]
    push_cast
    rfl

/-- **Practically any probability** (Gilboa, p. 23), exactly. If an event and its complement are
both infinite, the numbers that indifference assigns to the event under the various finite
partitions are the rational numbers strictly between `0` and `1`. -/
theorem claim_4_any_rational_probability {Ω : Type*} (A : Set Ω) (hA : A.Infinite)
    (hA' : Aᶜ.Infinite) (q : ℝ) :
    AssignedByIndifference A q ↔ ∃ r : ℚ, 0 < r ∧ r < 1 ∧ q = r := by
  constructor
  · rintro ⟨n, c, J, hn, hc, hAJ, rfl⟩
    refine ⟨(J.card : ℚ) / n, ?_, ?_, by push_cast; rfl⟩
    · obtain ⟨a, ha⟩ := hA.nonempty
      rw [hAJ] at ha
      have : 0 < J.card := Finset.card_pos.2 ⟨c a, ha⟩
      positivity
    · obtain ⟨a, ha⟩ := hA'.nonempty
      have hJ : J.card < n := by
        have h : c a ∉ J := fun h ↦ ha (by rw [hAJ]; exact h)
        simpa using Finset.card_lt_univ_of_notMem h
      rw [div_lt_one (by positivity)]
      exact_mod_cast hJ
  · rintro ⟨r, h0, h1, rfl⟩
    have := hA.to_subtype
    have := hA'.to_subtype
    have hnum : 0 < r.num := Rat.num_pos.2 h0
    have hlt : r.num < r.den := by
      have h2 : (r.num : ℚ) / (r.den : ℚ) < 1 := by rwa [Rat.num_div_den]
      rw [div_lt_one (by exact_mod_cast r.den_pos)] at h2
      exact_mod_cast h2
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r.num = k := ⟨r.num.toNat, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, r.den = k + m := ⟨r.den - k, by omega⟩
    have h := indifference_of_embeddings A (k := k) (m := m) (by omega) (by omega)
      ((Fin.valEmbedding).trans (Infinite.natEmbedding A))
      ((Fin.valEmbedding).trans (Infinite.natEmbedding (Aᶜ : Set Ω)))
    have hr : (r : ℝ) = (k : ℝ) / (k + m) := by
      have h2 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
      rw [h2, hk, hm]
      push_cast
      rfl
    rwa [hr]

/-- **Practically any desired probability** (Gilboa, p. 23). For an event that is infinite with an
infinite complement, every number in `[0, 1]` is approximated as closely as desired. -/
theorem claim_4_practically_any_probability {Ω : Type*} (A : Set Ω) (hA : A.Infinite)
    (hA' : Aᶜ.Infinite) {t ε : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ q, AssignedByIndifference A q ∧ |q - t| < ε := by
  obtain ⟨h0, h1⟩ := ht
  have hlt : max 0 (t - ε) < min 1 (t + ε) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  simp only [max_lt_iff, lt_min_iff] at hr1 hr2
  refine ⟨r, (claim_4_any_rational_probability A hA hA' r).2
    ⟨r, by exact_mod_cast hr1.1, by exact_mod_cast hr2.1, rfl⟩, ?_⟩
  rw [abs_lt]
  constructor <;> linarith [hr1.2, hr2.2]

/-- **Limits of the claim** (Gilboa, p. 23). Indifference on a finite partition never gives an
irrational probability, so "any desired probability" can only mean "arbitrarily close to". -/
theorem claim_4_never_irrational {Ω : Type*} (A : Set Ω) {q : ℝ}
    (h : AssignedByIndifference A q) : ∃ r : ℚ, q = r := by
  obtain ⟨n, c, J, -, -, -, rfl⟩ := h
  exact ⟨(J.card : ℚ) / n, by push_cast; rfl⟩

/-- **Symmetry** (Gilboa, p. 27). If any outcome can be carried to any other by a relabelling that
leaves the probability unchanged, then each outcome has probability `1 / n`. -/
theorem claim_4_2_1_symmetry {S : Type*} [Fintype S] (P : Prior S)
    (h : ∀ s t, ∃ σ : Equiv.Perm S, σ s = t ∧ ∀ u, P.weight (σ u) = P.weight u) (s : S) :
    P.weight s = 1 / Fintype.card S := by
  refine claim_4_indifference P (fun s t ↦ ?_) s
  obtain ⟨σ, rfl, hσ⟩ := h s t
  exact (hσ s).symm

/-- **The Martian's probability of war** (Gilboa, p. 28). In a universe with one proposition and its
negation, a probability unchanged by negation gives each of them one half. -/
theorem claim_4_2_1_negation (P : Prior Bool) (h : ∀ b, P.weight (!b) = P.weight b) (b : Bool) :
    P.weight b = 1 / 2 := by
  have hs := P.weight_sum
  have h1 := h true
  simp only [Fintype.sum_bool, Bool.not_true] at hs h1
  cases b <;> linarith

/-- **The half turn** (Gilboa, p. 28). Among the rotations of the plane, the rotation by 180 degrees
is the only one that is its own inverse without being the identity. -/
theorem claim_4_2_1_half_turn (θ : Real.Angle) :
    (θ = -θ ∧ θ ≠ 0) ↔ θ = (Real.pi : Real.Angle) := by
  rw [Real.Angle.eq_neg_self_iff]
  constructor
  · rintro ⟨h | h, h0⟩
    · exact absurd h h0
    · exact h
  · rintro rfl
    exact ⟨Or.inr rfl, Real.Angle.pi_ne_zero⟩

end Gilboa.StatesEvidence
