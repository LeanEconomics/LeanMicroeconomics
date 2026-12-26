import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Variance
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.PFun
import Mathlib.Data.Set.Finite.List
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Priors on a finite state space

Several examples of Chapters 4, 6 and 12 have finitely many states. A `Prior` is a probability on a
finite set given by its weights; `prob` is the probability of an event, and `condProb` is Bayes'
rule. The facts proved here are the ones the examples use, including the statement of
Section 12.1.2 that updating never turns a zero probability into a positive one.
-/

namespace Gilboa.StatesEvidence

/-- A probability on a finite set of states, given by the weight of each state. -/
structure Prior (S : Type*) [Fintype S] where
  weight : S → ℝ
  weight_nonneg : ∀ s, 0 ≤ weight s
  weight_sum : ∑ s, weight s = 1

namespace Prior

variable {S : Type*} [Fintype S]

/-- The probability of an event: the sum of the weights of its states. -/
def prob (P : Prior S) (A : S → Prop) [DecidablePred A] : ℝ := ∑ s with A s, P.weight s

/-- The probability of `A` given `B` (Bayes' rule); it is `0` when `B` has probability zero. -/
noncomputable def condProb (P : Prior S) (A B : S → Prop) [DecidablePred A] [DecidablePred B] :
    ℝ := P.prob (fun s ↦ A s ∧ B s) / P.prob B

/-- The expected value of a payoff that depends on the state. -/
def expect (P : Prior S) (u : S → ℝ) : ℝ := ∑ s, P.weight s * u s

theorem prior_prob_eq_sum_ite (P : Prior S) (A : S → Prop) [DecidablePred A] :
    P.prob A = ∑ s, if A s then P.weight s else 0 := by
  rw [prob, Finset.sum_filter]

theorem prior_prob_nonneg (P : Prior S) (A : S → Prop) [DecidablePred A] : 0 ≤ P.prob A :=
  Finset.sum_nonneg fun s _ ↦ P.weight_nonneg s

theorem prior_prob_mono (P : Prior S) {A B : S → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ s, A s → B s) : P.prob A ≤ P.prob B := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ P.weight_nonneg s
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact h s hs

theorem prior_prob_true (P : Prior S) : P.prob (fun _ ↦ True) = 1 := by
  simp [prob, P.weight_sum]

theorem prior_prob_le_one (P : Prior S) (A : S → Prop) [DecidablePred A] : P.prob A ≤ 1 :=
  (P.prior_prob_mono fun _ _ ↦ trivial).trans_eq P.prior_prob_true

theorem prior_prob_congr (P : Prior S) {A B : S → Prop} [DecidablePred A] [DecidablePred B]
    (h : ∀ s, A s ↔ B s) : P.prob A = P.prob B :=
  le_antisymm (P.prior_prob_mono fun s ↦ (h s).1) (P.prior_prob_mono fun s ↦ (h s).2)

/-- Splitting an event by a second one. -/
theorem prior_prob_split (P : Prior S) (A B : S → Prop) [DecidablePred A] [DecidablePred B] :
    P.prob A = P.prob (fun s ↦ A s ∧ B s) + P.prob (fun s ↦ A s ∧ ¬ B s) := by
  simp only [prior_prob_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hA : A s <;> by_cases hB : B s <;> simp [hA, hB]

theorem prior_prob_not (P : Prior S) (A : S → Prop) [DecidablePred A] :
    P.prob (fun s ↦ ¬ A s) = 1 - P.prob A := by
  have h := P.prior_prob_split (fun _ ↦ True) A
  rw [P.prior_prob_true, P.prior_prob_congr (B := A) (by simp),
    P.prior_prob_congr (A := fun s ↦ True ∧ ¬ A s) (B := fun s ↦ ¬ A s) (by simp)] at h
  linarith

theorem prior_condProb_nonneg (P : Prior S) (A B : S → Prop) [DecidablePred A]
    [DecidablePred B] : 0 ≤ P.condProb A B :=
  div_nonneg (P.prior_prob_nonneg _) (P.prior_prob_nonneg _)

/-- **No learning from a zero prior** (Gilboa, p. 163). An event of prior probability zero has
posterior probability zero, whatever is observed. -/
theorem claim_12_1_2_zero_stays_zero (P : Prior S) (A B : S → Prop) [DecidablePred A]
    [DecidablePred B] (hA : P.prob A = 0) : P.condProb A B = 0 := by
  have h : P.prob (fun s ↦ A s ∧ B s) = 0 :=
    le_antisymm ((P.prior_prob_mono fun s hs ↦ hs.1).trans_eq hA) (P.prior_prob_nonneg _)
  rw [condProb, h, zero_div]

end Prior

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Indifference and changes of variable

Gilboa, p. 25. Knowing nothing about `X` in `[0, 1]` is knowing nothing about `X ^ α`, but at most
one of these variables can be uniform. This module proves that claim for all exponents, the general
fact behind it (the only increasing change of variable that keeps the uniform law is the identity),
and the three answers of Bertrand's paradox (footnote 8). The book names the paradox without stating
the question; the usual one is used: how likely is a random chord of the unit circle to be longer
than the side `√3` of the inscribed equilateral triangle?
-/

namespace Gilboa.StatesEvidence

open MeasureTheory

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev uniformUnit : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem uniformUnit_Iic {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnit (Set.Iic t) = ENNReal.ofReal t := by
  rw [uniformUnit, Measure.restrict_apply measurableSet_Iic,
    show Set.Iic t ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) t from ?_]
  · simp
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans ht.2⟩

/-- **Only the identity keeps the uniform law** (behind Gilboa, p. 25). If `X` is uniform on
`[0, 1]` and `g` is a strictly increasing map of `[0, 1]` into itself such that `g X` is uniform
too, then `g x = x` on `[0, 1]`. -/
theorem claim_4_1_2_increasing_change {g : ℝ → ℝ} (hg : Measurable g)
    (hmono : StrictMonoOn g (Set.Icc 0 1)) (hmaps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1))
    (hunif : uniformUnit.map g = uniformUnit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : g x = x := by
  have h1 : uniformUnit.map g (Set.Iic (g x)) = ENNReal.ofReal x := by
    rw [Measure.map_apply hg measurableSet_Iic, ← uniformUnit_Iic hx, uniformUnit,
      Measure.restrict_apply (hg measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact and_congr_left fun hy ↦ hmono.le_iff_le hy hx
  rw [hunif, uniformUnit_Iic (hmaps hx)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (hmaps hx).1 hx.1).1 h1

/-- **The variables `X ^ α` are functions of one another** (Gilboa, p. 25): on `[0, 1]`, the
variable `X ^ β` is recovered from `X ^ α` by a power, and conversely. -/
theorem claim_4_1_2_one_to_one {α β x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    x ^ β = (x ^ α) ^ (β / α) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp

/-- **At most one of the variables `X ^ α` is uniform** (Gilboa, p. 25). For a random variable `X`
with values in `[0, 1]` and exponents `α, β > 0`, if `X ^ α` and `X ^ β` are both uniform on
`[0, 1]` then `α = β`. -/
theorem claim_4_1_2_at_most_one_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hX01 : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (h1 : μ.map (fun ω ↦ X ω ^ α) = uniformUnit)
    (h2 : μ.map (fun ω ↦ X ω ^ β) = uniformUnit) : α = β := by
  have hpos : 0 < β / α := div_pos hβ hα
  have hg : Measurable fun x : ℝ ↦ x ^ (β / α) := measurable_id.pow_const _
  have h3 : uniformUnit.map (fun x : ℝ ↦ x ^ (β / α)) = uniformUnit := by
    rw [← h1, Measure.map_map hg (hX.pow_const _)]
    conv_rhs => rw [h1, ← h2]
    congr 1
    funext ω
    exact (claim_4_1_2_one_to_one hα (hX01 ω).1).symm
  have hhalf : ((1 : ℝ) / 2) ^ (β / α) = 1 / 2 := by
    refine claim_4_1_2_increasing_change hg ?_ ?_ h3 (by norm_num)
    · exact fun x hx y _ hxy ↦ Real.rpow_lt_rpow hx.1 hxy hpos
    · exact fun x hx ↦ ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hpos.le⟩
  have h4 : β / α = 1 := by
    refine (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).1 ?_
    rw [hhalf, Real.rpow_one]
  rw [div_eq_one_iff_eq hα.ne'] at h4
  exact h4.symm

/-- **`X` and `X²`** (Gilboa, p. 25): they are not both uniform on `[0, 1]`. -/
theorem claim_4_1_2_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) (hX01 : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ¬ (μ.map X = uniformUnit ∧ μ.map (fun ω ↦ X ω ^ 2) = uniformUnit) := by
  rintro ⟨h1, h2⟩
  have := claim_4_1_2_at_most_one_uniform hX hX01 (α := 1) (β := 2) (by norm_num) (by norm_num)
    (by simpa using h1) (by simpa using h2)
  norm_num at this

/-- **The law of `X²`** when `X` is uniform (Gilboa, p. 25): it puts probability `√t` on
`[0, t]`. -/
theorem claim_4_1_2_square_law {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    uniformUnit.map (fun x ↦ x ^ 2) (Set.Iic t) = ENNReal.ofReal √t := by
  have hs : √t ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.2 ht.2⟩
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, ← uniformUnit_Iic hs, uniformUnit,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.restrict_apply measurableSet_Iic]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
  exact and_congr_left fun hy ↦ (Real.le_sqrt hy.1 ht.1).symm

/-- **Each of them can be the uniform one** (Gilboa, p. 25). For every `α > 0` there is a random
variable in `[0, 1]` whose power `X ^ α` is uniform, so the choice of `α` is arbitrary. -/
theorem claim_4_1_2_each_can_be_uniform {α : ℝ} (hα : 0 < α) :
    ∃ X : Set.Icc (0 : ℝ) 1 → ℝ, Measurable X ∧ (∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (Measure.comap Subtype.val (volume : Measure ℝ)).map (fun ω ↦ X ω ^ α) = uniformUnit := by
  refine ⟨fun ω ↦ (ω : ℝ) ^ α⁻¹, measurable_subtype_coe.pow_const _, fun ω ↦
    ⟨Real.rpow_nonneg ω.2.1 _, Real.rpow_le_one ω.2.1 ω.2.2 (by positivity)⟩, ?_⟩
  have h : (fun ω : Set.Icc (0 : ℝ) 1 ↦ ((ω : ℝ) ^ α⁻¹) ^ α) = Subtype.val := by
    funext ω
    exact Real.rpow_inv_rpow ω.2.1 hα.ne'
  rw [h]
  exact map_comap_subtype_coe measurableSet_Icc _

/-- **Bertrand's paradox, random end points** (Gilboa, footnote 8, p. 25). With one end point fixed
and the angle to the other uniform on `[0, 2π]`, the chord is longer than `√3` with probability
`1 / 3`. -/
theorem claim_4_bertrand_endpoints :
    volume.real {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
        √3 < ‖Complex.exp (Complex.I * θ) - 1‖} /
      volume.real (Set.Icc 0 (2 * Real.pi)) = 1 / 3 := by
  have hpi := Real.pi_pos
  have hset : {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧
      √3 < ‖Complex.exp (Complex.I * θ) - 1‖} =
        Set.Ioo (2 * Real.pi / 3) (4 * Real.pi / 3) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
    have key : ∀ x ∈ Set.Icc 0 (Real.pi / 2), (√3 / 2 < Real.sin x ↔ Real.pi / 3 < x) := by
      intro x hx
      rw [← Real.sin_pi_div_three]
      exact Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩
        ⟨by linarith [hx.1], hx.2⟩
    have hnorm : 0 ≤ θ → θ ≤ 2 * Real.pi →
        ‖Complex.exp (Complex.I * θ) - 1‖ = 2 * Real.sin (θ / 2) := by
      intro h1 h2
      rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hnorm h1 h2] at h3
      rcases le_total θ Real.pi with h | h
      · have := (key (θ / 2) ⟨by linarith, by linarith⟩).1 (by linarith)
        constructor <;> linarith
      · have := (key (Real.pi - θ / 2) ⟨by linarith, by linarith⟩).1
          (by rw [Real.sin_pi_sub]; linarith)
        constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ θ := by linarith
      have h4 : θ ≤ 2 * Real.pi := by linarith
      refine ⟨⟨h3, h4⟩, ?_⟩
      rw [hnorm h3 h4]
      rcases le_total θ Real.pi with h | h
      · have := (key (θ / 2) ⟨by linarith, by linarith⟩).2 (by linarith)
        linarith
      · have := (key (Real.pi - θ / 2) ⟨by linarith, by linarith⟩).2 (by linarith)
        rw [Real.sin_pi_sub] at this
        linarith
  rw [hset, Real.volume_real_Ioo, Real.volume_real_Icc, max_eq_left (by linarith),
    max_eq_left (by linarith)]
  field_simp
  ring

/-- The chord of the unit circle at distance `d` from the centre is longer than `√3` exactly when
`d < 1 / 2`. -/
theorem bertrand_chord_iff {d : ℝ} (hd : 0 ≤ d) : √3 < 2 * √(1 - d ^ 2) ↔ d < 1 / 2 := by
  have h2 : (2 : ℝ) = √4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : √3 < 2 * √(1 - d ^ 2) ↔ (3 : ℝ) < 4 * (1 - d ^ 2) := by
    rw [h2, ← Real.sqrt_mul (by norm_num), Real.sqrt_lt_sqrt_iff (by norm_num)]
  rw [h3]
  constructor <;> intro h <;> nlinarith

/-- **Bertrand's paradox, random distance** (Gilboa, footnote 8, p. 25). With the distance of the
chord from the centre uniform on `[0, 1]`, the chord is longer than `√3` with probability
`1 / 2`. -/
theorem claim_4_bertrand_distance :
    volume.real {d : ℝ | d ∈ Set.Icc 0 1 ∧ √3 < 2 * √(1 - d ^ 2)} /
      volume.real (Set.Icc (0 : ℝ) 1) = 1 / 2 := by
  have hset : {d : ℝ | d ∈ Set.Icc 0 1 ∧ √3 < 2 * √(1 - d ^ 2)} = Set.Ico 0 (1 / 2) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, (bertrand_chord_iff h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, (bertrand_chord_iff h1).2 h2⟩
  rw [hset, Real.volume_real_Ico, Real.volume_real_Icc]
  norm_num

/-- **Bertrand's paradox, random midpoint** (Gilboa, footnote 8, p. 25). With the midpoint of the
chord uniform on the unit disc, the chord is longer than `√3` with probability `1 / 4`. -/
theorem claim_4_bertrand_midpoint :
    volume.real {z : ℂ | ‖z‖ < 1 ∧ √3 < 2 * √(1 - ‖z‖ ^ 2)} /
      volume.real {z : ℂ | ‖z‖ < 1} = 1 / 4 := by
  have h1 : {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 := by
    ext z
    simp
  have h2 : {z : ℂ | ‖z‖ < 1 ∧ √3 < 2 * √(1 - ‖z‖ ^ 2)} = Metric.ball 0 (1 / 2) := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    rw [bertrand_chord_iff (norm_nonneg z)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
  rw [h1, h2, measureReal_def, measureReal_def, Complex.volume_ball, Complex.volume_ball]
  have hpi := Real.pi_pos
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  field_simp
  norm_num

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The canonical state space and the unit interval

Gilboa, pp. 24-26. A state of the world is a sequence of truth values, a point of `ℕ → Bool`. Read
as a binary expansion it is a point of `[0, 1]`. This module proves

* that there are at most a continuum of states (p. 24);
* that the only failure of injectivity is the pair of expansions of a binary rational, so it affects
  countably many points, and that the map into the Cantor set is a bijection (p. 24);
* that the sets `A_p` of numbers with a limit frequency `p` of ones are disjoint for different `p`,
  except that `A_0` and `A_1` meet (p. 26, corrected).
-/

namespace Gilboa.StatesEvidence

open Filter Topology

/-- The real number `1` or `0` recorded by a truth value. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

/-- The point of `[0, 1]` whose binary expansion is the sequence `ω`. -/
noncomputable def binaryValue (ω : ℕ → Bool) : ℝ :=
  Real.ofDigits (fun i ↦ if ω i then (1 : Fin 2) else 0)

/-- The value of the first `n` binary digits of `ω`. -/
noncomputable def prefixValue (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹

/-- The sequence `ω` with its first `n` terms removed. -/
def dropFirst (ω : ℕ → Bool) (n : ℕ) : ℕ → Bool := fun i ↦ ω (i + n)

theorem bitReal_nonneg (b : Bool) : 0 ≤ bitReal b := by cases b <;> simp [bitReal]

theorem bitReal_le_one (b : Bool) : bitReal b ≤ 1 := by cases b <;> simp [bitReal]

theorem binaryValue_term (ω : ℕ → Bool) (i : ℕ) :
    Real.ofDigitsTerm (fun i ↦ if ω i then (1 : Fin 2) else 0) i =
      bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹ := by
  cases h : ω i <;> simp [Real.ofDigitsTerm, bitReal, h]

/-- `binaryValue` is the sum `∑ xᵢ / 2ⁱ` of the book (with positions counted from zero). -/
theorem binaryValue_eq_tsum (ω : ℕ → Bool) :
    binaryValue ω = ∑' i, bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹ := by
  rw [binaryValue, Real.ofDigits]
  exact tsum_congr (binaryValue_term ω)

theorem binaryValue_summable (ω : ℕ → Bool) :
    Summable fun i ↦ bitReal (ω i) * ((2 : ℝ) ^ (i + 1))⁻¹ :=
  (Real.summable_ofDigitsTerm (digits := fun i ↦ if ω i then (1 : Fin 2) else 0)).congr
    (binaryValue_term ω)

theorem binaryValue_nonneg (ω : ℕ → Bool) : 0 ≤ binaryValue ω := Real.ofDigits_nonneg _

theorem binaryValue_le_one (ω : ℕ → Bool) : binaryValue ω ≤ 1 := Real.ofDigits_le_one _

theorem binaryValue_mem (ω : ℕ → Bool) : binaryValue ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryValue_nonneg ω, binaryValue_le_one ω⟩

theorem continuous_binaryValue : Continuous binaryValue := by
  refine Real.continuous_ofDigits.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : Fin 2) else 0)).comp
    (continuous_apply i)

theorem binaryValue_split (ω : ℕ → Bool) (n : ℕ) :
    binaryValue ω = prefixValue ω n + ((2 : ℝ) ^ n)⁻¹ * binaryValue (dropFirst ω n) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i ↦ if ω i then (1 : Fin 2) else 0) n
  rw [Finset.sum_congr rfl fun i _ ↦ binaryValue_term ω i] at h
  simp only [Nat.cast_ofNat] at h
  exact h

theorem binaryValue_true : binaryValue (fun _ ↦ true) = 1 := by
  have h := Real.ofDigits_const_last_eq_one' (b := 2) (by norm_num)
  simpa [binaryValue] using h

theorem binaryValue_eq_zero_iff (ω : ℕ → Bool) : binaryValue ω = 0 ↔ ∀ i, ω i = false := by
  rw [binaryValue_eq_tsum, ← (binaryValue_summable ω).hasSum_iff,
    hasSum_zero_iff_of_nonneg fun i ↦ mul_nonneg (bitReal_nonneg _) (by positivity), funext_iff]
  refine forall_congr' fun i ↦ ?_
  cases ω i <;> simp [bitReal]

theorem binaryValue_not (ω : ℕ → Bool) :
    binaryValue ω + binaryValue (fun i ↦ !ω i) = 1 := by
  rw [← binaryValue_true, binaryValue_eq_tsum, binaryValue_eq_tsum, binaryValue_eq_tsum,
    ← (binaryValue_summable ω).tsum_add (binaryValue_summable _)]
  refine tsum_congr fun i ↦ ?_
  cases ω i <;> simp [bitReal]

theorem binaryValue_eq_one_iff (ω : ℕ → Bool) : binaryValue ω = 1 ↔ ∀ i, ω i = true := by
  have h := binaryValue_not ω
  have h0 := binaryValue_eq_zero_iff (fun i ↦ !ω i)
  simp only [Bool.not_eq_false'] at h0
  rw [← h0]
  constructor <;> intro _ <;> linarith

/-- If two sequences agree before position `n`, differ there, and have the same value, then the one
with a `1` at `n` continues with zeros only and the other with ones only. -/
theorem binaryValue_eq_at_first_difference {ω η : ℕ → Bool} {n : ℕ} (hlt : ∀ i < n, ω i = η i)
    (hω : ω n = true) (hη : η n = false) (h : binaryValue ω = binaryValue η) :
    (∀ i, n < i → ω i = false) ∧ ∀ i, n < i → η i = true := by
  have hp : prefixValue ω n = prefixValue η n :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.1 hi)]
  rw [binaryValue_split ω (n + 1), binaryValue_split η (n + 1), prefixValue, prefixValue,
    Finset.sum_range_succ, Finset.sum_range_succ, ← prefixValue, ← prefixValue, hp, hω, hη] at h
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have h1 : 1 + binaryValue (dropFirst ω (n + 1)) = binaryValue (dropFirst η (n + 1)) := by
    refine mul_left_cancel₀ hpos.ne' ?_
    simp only [bitReal, ite_true, Bool.false_eq_true, ite_false] at h
    linarith
  have hω0 := binaryValue_nonneg (dropFirst ω (n + 1))
  have hη1 := binaryValue_le_one (dropFirst η (n + 1))
  have h2 := (binaryValue_eq_zero_iff _).1 (show binaryValue (dropFirst ω (n + 1)) = 0 by linarith)
  have h3 := (binaryValue_eq_one_iff _).1 (show binaryValue (dropFirst η (n + 1)) = 1 by linarith)
  constructor
  · intro i hi
    have := h2 (i - (n + 1))
    rwa [dropFirst, Nat.sub_add_cancel hi] at this
  · intro i hi
    have := h3 (i - (n + 1))
    rwa [dropFirst, Nat.sub_add_cancel hi] at this

/-- **Two expansions** (Gilboa, p. 24). Two different sequences with the same value agree up to some
position `n`, where one has `1` followed by zeros and the other `0` followed by ones. -/
theorem claim_4_1_1_two_expansions {ω η : ℕ → Bool} (hne : ω ≠ η)
    (h : binaryValue ω = binaryValue η) :
    ∃ n, (∀ i < n, ω i = η i) ∧
      ((ω n = true ∧ η n = false ∧ (∀ i, n < i → ω i = false) ∧ ∀ i, n < i → η i = true) ∨
        (η n = true ∧ ω n = false ∧ (∀ i, n < i → η i = false) ∧ ∀ i, n < i → ω i = true)) := by
  classical
  have hex : ∃ n, ω n ≠ η n := Function.ne_iff.1 hne
  refine ⟨Nat.find hex, fun i hi ↦ not_not.1 (Nat.find_min hex hi), ?_⟩
  have hlt : ∀ i < Nat.find hex, ω i = η i := fun i hi ↦ not_not.1 (Nat.find_min hex hi)
  have hn := Nat.find_spec hex
  cases h1 : ω (Nat.find hex) <;> cases h2 : η (Nat.find hex)
  · exact absurd (h1.trans h2.symm) hn
  · right
    obtain ⟨h3, h4⟩ := binaryValue_eq_at_first_difference (fun i hi ↦ (hlt i hi).symm) h2 h1 h.symm
    exact ⟨rfl, rfl, h3, h4⟩
  · left
    obtain ⟨h3, h4⟩ := binaryValue_eq_at_first_difference hlt h1 h2 h
    exact ⟨rfl, rfl, h3, h4⟩
  · exact absurd (h1.trans h2.symm) hn

/-- **One half has two expansions** (Gilboa, p. 24): `0.0111... = 0.1000... = 1 / 2`. -/
theorem claim_4_1_1_one_half :
    binaryValue (fun i ↦ decide (i = 0)) = 1 / 2 ∧
      binaryValue (fun i ↦ decide (i ≠ 0)) = 1 / 2 := by
  have h1 : binaryValue (fun i ↦ decide (i = 0)) = 1 / 2 := by
    rw [binaryValue_split _ 1, (binaryValue_eq_zero_iff _).2 (by simp [dropFirst])]
    simp [prefixValue, bitReal]
  refine ⟨h1, ?_⟩
  have h := binaryValue_not (fun i ↦ decide (i = 0))
  rw [h1] at h
  simp only [← decide_not] at h
  linarith

/-- The sequences that are constant from some position on. -/
def eventuallyConstant : Set (ℕ → Bool) := {ω | ∃ n b, ∀ i, n ≤ i → ω i = b}

theorem eventuallyConstant_countable : eventuallyConstant.Countable := by
  let f : (List Bool × Bool) → ℕ → Bool := fun p i ↦ p.1.getD i p.2
  refine (Set.countable_range f).mono ?_
  rintro ω ⟨n, b, h⟩
  refine ⟨((List.range n).map ω, b), funext fun i ↦ ?_⟩
  by_cases hi : i < n
  · simp [f, List.getD, hi]
  · simp [f, List.getD, hi, h i (not_lt.1 hi)]

/-- **Countably many glitches** (Gilboa, p. 24). The binary value is injective off the countable set
of eventually constant sequences: a sequence that shares its value is eventually constant. -/
theorem claim_4_1_1_injective_off_countable :
    eventuallyConstant.Countable ∧
      ∀ ω η, ω ∉ eventuallyConstant → binaryValue ω = binaryValue η → ω = η := by
  refine ⟨eventuallyConstant_countable, fun ω η hω h ↦ ?_⟩
  by_contra hne
  obtain ⟨n, -, h | h⟩ := claim_4_1_1_two_expansions hne h
  · exact hω ⟨n + 1, false, fun i hi ↦ h.2.2.1 i hi⟩
  · exact hω ⟨n + 1, true, fun i hi ↦ h.2.2.2 i hi⟩

/-- **Every point of the interval is reached** (Gilboa, p. 24): each number in `[0, 1]` has a binary
expansion. -/
theorem claim_4_1_1_range : Set.range binaryValue = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 binaryValue_mem) fun x hx ↦ ?_
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hx
  refine ⟨fun i ↦ decide (d i = 1), ?_⟩
  rw [← hd, binaryValue]
  congr 1
  funext i
  have h : ∀ a : Fin 2, (if decide (a = 1) = true then (1 : Fin 2) else 0) = a := by decide
  exact h (d i)

/-- **The Cantor set** (Gilboa, p. 24). Replacing ones by twos and reading the result in base three
is a bijection from the sequences onto the Cantor set, so no two states are confused. -/
theorem claim_4_1_1_cantor :
    Function.Injective (fun ω : ℕ → Bool ↦ Real.ofDigits (fun i ↦ cond (ω i) (2 : Fin 3) 0)) ∧
      Set.range (fun ω : ℕ → Bool ↦ Real.ofDigits (fun i ↦ cond (ω i) (2 : Fin 3) 0)) =
        cantorSet := by
  constructor
  · intro ω η h
    exact cantorSetEquivNatToBool.symm.injective (Subtype.ext h)
  · ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ofDigits_bool_to_fin_three_mem_cantorSet ω
    · intro hx
      refine ⟨cantorSetEquivNatToBool ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)

/-- **At most a continuum of states** (Gilboa, p. 24). The logically consistent assignments of truth
values to countably many propositions, whatever consistency means, are at most a continuum; if every
assignment is consistent there are exactly a continuum. -/
theorem claim_4_1_1_continuum :
    (∀ consistent : Set (ℕ → Bool), Cardinal.mk consistent ≤ Cardinal.continuum) ∧
      Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  have h : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  exact ⟨fun consistent ↦ (Cardinal.mk_set_le consistent).trans_eq h, h⟩

/-- The sequence `ω` has limit frequency `p` of ones. -/
def HasFrequency (ω : ℕ → Bool) (p : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, bitReal (ω i)) / n) atTop (𝓝 p)

/-- The set `A_p` of the numbers in `[0, 1]` that have a binary expansion with limit frequency `p`
of ones (Gilboa, p. 26). -/
def frequencySet (p : ℝ) : Set ℝ := {x | ∃ ω, HasFrequency ω p ∧ binaryValue ω = x}

theorem HasFrequency.unique {ω : ℕ → Bool} {p q : ℝ} (hp : HasFrequency ω p)
    (hq : HasFrequency ω q) : p = q := tendsto_nhds_unique hp hq

/-- Changing finitely many terms does not change the limit frequency. -/
theorem HasFrequency.congr_of_eventually {ω η : ℕ → Bool} {p : ℝ} (hω : HasFrequency ω p) {n : ℕ}
    (h : ∀ i, n ≤ i → ω i = η i) : HasFrequency η p := by
  have hdiff : ∀ m, n ≤ m → ∑ i ∈ Finset.range m, bitReal (η i) =
      ∑ i ∈ Finset.range m, bitReal (ω i) +
        (∑ i ∈ Finset.range n, bitReal (η i) - ∑ i ∈ Finset.range n, bitReal (ω i)) := by
    intro m hm
    have h1 : ∑ i ∈ Finset.Ico n m, bitReal (η i) = ∑ i ∈ Finset.Ico n m, bitReal (ω i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_Ico.1 hi).1]
    rw [← Finset.sum_range_add_sum_Ico _ hm, ← Finset.sum_range_add_sum_Ico _ hm, h1]
    ring
  have h0 := hω.add ((tendsto_const_nhds (x := ∑ i ∈ Finset.range n, bitReal (η i) -
    ∑ i ∈ Finset.range n, bitReal (ω i))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [hdiff m hm, add_div]

theorem hasFrequency_const (b : Bool) : HasFrequency (fun _ ↦ b) (bitReal b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp [this]

theorem hasFrequency_of_eventually_const {ω : ℕ → Bool} {n : ℕ} {b : Bool}
    (h : ∀ i, n < i → ω i = b) : HasFrequency ω (bitReal b) :=
  (hasFrequency_const b).congr_of_eventually (n := n + 1) fun i hi ↦ (h i hi).symm

/-- On sequences the sets are disjoint for all `p ≠ q` (Gilboa, p. 26). -/
theorem claim_4_1_2_disjoint_sequences {p q : ℝ} (hpq : p ≠ q) :
    Disjoint {ω | HasFrequency ω p} {ω | HasFrequency ω q} :=
  Set.disjoint_left.2 fun _ hp hq ↦ hpq (hp.unique hq)

/-- **Disjoint frequency sets** (Gilboa, p. 26), corrected. As subsets of `[0, 1]` the sets `A_p`
and `A_q` with `p ≠ q` are disjoint unless `p` and `q` are `0` and `1`. -/
theorem claim_4_1_2_disjoint {p q : ℝ} (hpq : p ≠ q) (h : ¬ (p = 0 ∧ q = 1))
    (h' : ¬ (p = 1 ∧ q = 0)) : Disjoint (frequencySet p) (frequencySet q) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨ω, hω, rfl⟩ ⟨η, hη, hηω⟩
  have hne : ω ≠ η := by
    rintro rfl
    exact hpq (hω.unique hη)
  obtain ⟨n, -, hc | hc⟩ := claim_4_1_1_two_expansions hne hηω.symm
  · refine h ⟨?_, ?_⟩
    · simpa [bitReal] using hω.unique (hasFrequency_of_eventually_const hc.2.2.1)
    · simpa [bitReal] using hη.unique (hasFrequency_of_eventually_const hc.2.2.2)
  · refine h' ⟨?_, ?_⟩
    · simpa [bitReal] using hω.unique (hasFrequency_of_eventually_const hc.2.2.2)
    · simpa [bitReal] using hη.unique (hasFrequency_of_eventually_const hc.2.2.1)

/-- **What `A_0` and `A_1` share** (Gilboa, p. 26). Their intersection consists of the numbers with
two binary expansions. -/
theorem claim_4_1_2_zero_inter_one :
    frequencySet 0 ∩ frequencySet 1 =
      {x | ∃ ω η, ω ≠ η ∧ binaryValue ω = x ∧ binaryValue η = x} := by
  ext x
  constructor
  · rintro ⟨⟨ω, hω, h1⟩, η, hη, h2⟩
    refine ⟨ω, η, ?_, h1, h2⟩
    rintro rfl
    exact zero_ne_one (hω.unique hη)
  · rintro ⟨ω, η, hne, rfl, h⟩
    obtain ⟨n, -, hc | hc⟩ := claim_4_1_1_two_expansions hne h.symm
    · exact ⟨⟨ω, hasFrequency_of_eventually_const hc.2.2.1, rfl⟩,
        η, hasFrequency_of_eventually_const hc.2.2.2, h⟩
    · exact ⟨⟨η, hasFrequency_of_eventually_const hc.2.2.1, h⟩,
        ω, hasFrequency_of_eventually_const hc.2.2.2, rfl⟩

/-- **The printed claim is false at the end points** (Gilboa, p. 26). `A_p ∩ A_q = ∅` fails for
`p = 0` and `q = 1`: the number one half is in both sets. -/
theorem claim_4_1_2_disjoint_printed_false :
    ¬ ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1, p ≠ q →
      frequencySet p ∩ frequencySet q = ∅ := by
  intro h
  have h0 := h 0 (by simp) 1 (by simp) zero_ne_one
  rw [claim_4_1_2_zero_inter_one] at h0
  have : (1 / 2 : ℝ) ∈ {x | ∃ ω η, ω ≠ η ∧ binaryValue ω = x ∧ binaryValue η = x} := by
    refine ⟨_, _, ?_, claim_4_1_1_one_half.1, claim_4_1_1_one_half.2⟩
    intro h1
    simpa using congrFun h1 0
  rw [h0] at this
  exact this

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Coin-tossing measures on the unit interval

Gilboa, pp. 25-26. Independent tosses of a coin with parameter `p` give a measure on sequences and,
through binary expansions, a measure `λ_p` on `[0, 1]`. This module proves

* the probability of every finite pattern, and of the corresponding dyadic interval, with the
  numbers printed for `p = .5` and `p = .3`;
* that every single sequence has probability zero when `0 < p < 1`;
* that `λ_p` is Lebesgue measure for `p = .5`;
* that `λ_p (A_p) = 1` and `λ_p (A_q) = 0` for `q ≠ p`, for all `p` and `q` in `[0, 1]`, so the
  measures are mutually singular and no evidence can move a believer in `p` towards `q`.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory ProbabilityTheory

/-- The law of an infinite sequence of independent tosses, each `true` with probability `p`. -/
noncomputable abbrev coinMeasure (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false p

/-- The measure `λ_p` that the tosses induce on `[0, 1]` (Gilboa, p. 25). -/
noncomputable def coinValueMeasure (p : unitInterval) : Measure ℝ :=
  (coinMeasure p).map binaryValue

/-- The probability of a single result: `p` for `true` and `1 - p` for `false`. -/
def coinWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The sequences that agree with `w` in the first `n` places. -/
def cylinderOf (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) := {ω | ∀ i < n, ω i = w i}

theorem coinWeight_nonneg (p : unitInterval) (b : Bool) : 0 ≤ coinWeight p b := by
  cases b
  · simpa [coinWeight] using p.2.2
  · simpa [coinWeight] using p.2.1

theorem bernoulli_real_singleton (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = coinWeight p b := by
  cases b <;> simp [coinWeight]

theorem measurable_binaryValue : Measurable binaryValue := continuous_binaryValue.measurable

theorem coinValueMeasure_isProbability (p : unitInterval) :
    IsProbabilityMeasure (coinValueMeasure p) :=
  (Measure.isProbabilityMeasure_map_iff measurable_binaryValue.aemeasurable).2 inferInstance

theorem cylinderOf_eq_pi (w : ℕ → Bool) (n : ℕ) :
    cylinderOf w n = Set.pi (Finset.range n) fun i ↦ {w i} := by
  ext ω
  simp [cylinderOf]

theorem measurableSet_cylinderOf (w : ℕ → Bool) (n : ℕ) : MeasurableSet (cylinderOf w n) := by
  rw [cylinderOf_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton _

/-- **The probability of a finite pattern** (Gilboa, p. 25): the product of the probabilities of its
results. -/
theorem claim_4_1_2_cylinder (p : unitInterval) (w : ℕ → Bool) (n : ℕ) :
    (coinMeasure p).real (cylinderOf w n) = ∏ i ∈ Finset.range n, coinWeight p (w i) := by
  rw [cylinderOf_eq_pi, measureReal_def,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ bernoulli_real_singleton p (w i)

/-- **Every single sequence has probability zero** (Gilboa, p. 25), for `0 < p < 1`. -/
theorem claim_4_1_2_singleton (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1)
    (w : ℕ → Bool) : coinMeasure p {w} = 0 := by
  have hle : ∀ n : ℕ, (coinMeasure p).real {w} ≤ (max (p : ℝ) (1 - p)) ^ n := by
    intro n
    calc (coinMeasure p).real {w} ≤ (coinMeasure p).real (cylinderOf w n) := by
          refine measureReal_mono ?_
          rintro _ rfl i _
          rfl
      _ = ∏ i ∈ Finset.range n, coinWeight p (w i) := claim_4_1_2_cylinder p w n
      _ ≤ ∏ _i ∈ Finset.range n, max (p : ℝ) (1 - p) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ coinWeight_nonneg p _) fun i _ ↦ ?_
          cases w i <;> simp [coinWeight]
      _ = _ := by simp
  have hlim : Tendsto (fun n : ℕ ↦ (max (p : ℝ) (1 - p)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left h0.le)
      (max_lt h1 (by linarith))
  have h : (coinMeasure p).real {w} = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h

/-- The states at the ends of the interval are not covered: for `p = 1` the sequence of ones has
probability one (Gilboa, p. 25, where `p` is in the open interval). -/
theorem claim_4_1_2_singleton_at_one : coinMeasure 1 {fun _ ↦ true} = 1 := by
  simp [coinMeasure]

theorem coinMeasure_eventuallyConstant (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    coinMeasure p eventuallyConstant = 0 := by
  have h := (measure_biUnion_null_iff (μ := coinMeasure p) (s := fun w : ℕ → Bool ↦ {w})
    eventuallyConstant_countable).2 fun w _ ↦ claim_4_1_2_singleton p h0 h1 w
  simpa using h

/-- The first `n` digits of `ω` read as a whole number. -/
def prefixNat (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * prefixNat ω n + (if ω n then 1 else 0)

theorem prefixValue_eq (ω : ℕ → Bool) (n : ℕ) :
    prefixValue ω n = prefixNat ω n / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [prefixValue, prefixNat]
  | succ n ih =>
    rw [prefixValue, Finset.sum_range_succ, ← prefixValue, ih, prefixNat]
    cases ω n <;> simp [bitReal, pow_succ] <;> field_simp

theorem prefixNat_injective {ω η : ℕ → Bool} {n : ℕ} (h : prefixNat ω n = prefixNat η n) :
    ∀ i < n, ω i = η i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [prefixNat] at h
    have hb : ω n = η n := by
      cases h1 : ω n <;> cases h2 : η n <;> simp [h1, h2] at h ⊢ <;> omega
    rw [hb] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih (by omega) i hi
    · exact hb

theorem prefixNat_congr {ω η : ℕ → Bool} {n : ℕ} (h : ∀ i < n, ω i = η i) :
    prefixNat ω n = prefixNat η n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixNat]
    rw [ih fun i hi ↦ h i (by omega), h n (by omega)]

theorem prefixNat_surjective (n : ℕ) : ∀ k < 2 ^ n, ∃ w : ℕ → Bool, prefixNat w n = k := by
  induction n with
  | zero => intro k hk; exact ⟨fun _ ↦ true, by simp [prefixNat] at hk ⊢; omega⟩
  | succ n ih =>
    intro k hk
    obtain ⟨w, hw⟩ := ih (k / 2) (by rw [pow_succ] at hk; omega)
    refine ⟨fun i ↦ if i < n then w i else decide (k % 2 = 1), ?_⟩
    simp only [prefixNat]
    rw [prefixNat_congr (η := w) fun i hi ↦ by simp [hi], hw]
    simp only [lt_irrefl, ite_false, decide_eq_true_eq]
    split_ifs <;> omega

/-- Off the eventually constant sequences, a dyadic interval corresponds to a finite pattern. -/
theorem binaryValue_mem_dyadic_iff {ω : ℕ → Bool} (hω : ω ∉ eventuallyConstant) (w : ℕ → Bool)
    (n : ℕ) : binaryValue ω ∈ Set.Ico (prefixValue w n) (prefixValue w n + ((2 : ℝ) ^ n)⁻¹) ↔
      ω ∈ cylinderOf w n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hr0 := binaryValue_nonneg (dropFirst ω n)
  have hr1 : binaryValue (dropFirst ω n) < 1 := by
    refine lt_of_le_of_ne (binaryValue_le_one _) fun h ↦ hω ⟨n, true, fun i hi ↦ ?_⟩
    have := (binaryValue_eq_one_iff _).1 h (i - n)
    rwa [dropFirst, Nat.sub_add_cancel hi] at this
  rw [binaryValue_split ω n, prefixValue_eq, prefixValue_eq, ← div_eq_inv_mul, inv_eq_one_div,
    ← add_div, ← add_div, Set.mem_Ico, div_le_div_iff_of_pos_right hpos,
    div_lt_div_iff_of_pos_right hpos]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (prefixNat w n : ℝ) < prefixNat ω n + 1 := by linarith
    have h4 : (prefixNat ω n : ℝ) < prefixNat w n + 1 := by linarith
    refine prefixNat_injective ?_
    have h5 : prefixNat w n < prefixNat ω n + 1 := by exact_mod_cast h3
    have h6 : prefixNat ω n < prefixNat w n + 1 := by exact_mod_cast h4
    omega
  · intro h
    rw [prefixNat_congr (η := w) h]
    constructor <;> linarith

/-- **The probability of a dyadic interval** (Gilboa, pp. 25-26, "and so forth"). For `0 < p < 1`,
the numbers whose expansion starts with a given pattern have the probability of the pattern. -/
theorem claim_4_1_2_dyadic (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1)
    (w : ℕ → Bool) (n : ℕ) :
    (coinValueMeasure p).real
      (Set.Ico (prefixValue w n) (prefixValue w n + ((2 : ℝ) ^ n)⁻¹)) =
        ∏ i ∈ Finset.range n, coinWeight p (w i) := by
  rw [← claim_4_1_2_cylinder, coinValueMeasure, map_measureReal_apply measurable_binaryValue
    measurableSet_Ico]
  refine measureReal_congr ?_
  have hae : ∀ᵐ ω ∂coinMeasure p, ω ∉ eventuallyConstant :=
    measure_eq_zero_iff_ae_notMem.1 (coinMeasure_eventuallyConstant p h0 h1)
  filter_upwards [hae] with ω hω
  exact propext (binaryValue_mem_dyadic_iff hω w n)

/-- **The two intervals of the book** (Gilboa, pp. 25-26). For `0 < p < 1`, `[0, 0.5)` has
probability `1 - p` and `[0.25, 0.5)` has probability `(1 - p) p`. -/
theorem claim_4_1_2_two_intervals (p : unitInterval) (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    (coinValueMeasure p).real (Set.Ico 0 0.5) = 1 - p ∧
      (coinValueMeasure p).real (Set.Ico 0.25 0.5) = (1 - p) * p := by
  constructor
  · have h := claim_4_1_2_dyadic p h0 h1 (fun _ ↦ false) 1
    simp only [prefixValue, bitReal, coinWeight, Finset.sum_range_one, Finset.prod_range_one] at h
    norm_num at h ⊢
    exact h
  · have h := claim_4_1_2_dyadic p h0 h1 (fun i ↦ decide (i = 1)) 2
    simp only [prefixValue, bitReal, coinWeight, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.prod_range_succ, Finset.prod_range_zero] at h
    norm_num at h ⊢
    exact h

/-- **The numbers for `p = .3`** (Gilboa, p. 26): `λ_.3 [0, 0.5) = 0.7` and
`λ_.3 [0.25, 0.5) = .21`. -/
theorem claim_4_1_2_three_tenths (p : unitInterval) (hp : (p : ℝ) = 0.3) :
    (coinValueMeasure p).real (Set.Ico 0 0.5) = 0.7 ∧
      (coinValueMeasure p).real (Set.Ico 0.25 0.5) = 0.21 := by
  have h := claim_4_1_2_two_intervals p (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  rw [h.1, h.2, hp]
  constructor <;> norm_num

theorem coinValueMeasure_half_initial (p : unitInterval) (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    ∀ k : ℕ, k ≤ 2 ^ n → (coinValueMeasure p).real (Set.Ico 0 ((k : ℝ) / 2 ^ n)) = k / 2 ^ n := by
  have := coinValueMeasure_isProbability p
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    obtain ⟨w, hw⟩ := prefixNat_surjective n k (by omega)
    have hd := claim_4_1_2_dyadic p (by rw [hp]; norm_num) (by rw [hp]; norm_num) w n
    have hhalf : ∀ b, coinWeight p b = 1 / 2 := by
      intro b
      cases b <;> simp only [coinWeight, hp] <;> norm_num
    simp only [hhalf, Finset.prod_const, Finset.card_range] at hd
    rw [prefixValue_eq, hw, inv_eq_one_div, ← add_div] at hd
    have hunion : Set.Ico (0 : ℝ) (((k + 1 : ℕ) : ℝ) / 2 ^ n) =
        Set.Ico (0 : ℝ) ((k : ℝ) / 2 ^ n) ∪
          Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n) := by
      rw [Set.Ico_union_Ico_eq_Ico (by positivity) (by gcongr; linarith)]
      push_cast
      rfl
    rw [hunion, measureReal_union (Set.Ico_disjoint_Ico_same) measurableSet_Ico, ih (by omega),
      hd, one_div_pow]
    push_cast
    ring

/-- **The fair coin gives Lebesgue measure** (Gilboa, p. 25). For `p = .5` the induced measure on
`[0, 1]` is the uniform one. -/
theorem claim_4_1_2_lebesgue (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    coinValueMeasure p = volume.restrict (Set.Icc 0 1) := by
  have := coinValueMeasure_isProbability p
  have hvol : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hsupp : ∀ s : Set ℝ, MeasurableSet s → Disjoint s (Set.Icc 0 1) →
      (coinValueMeasure p).real s = 0 := by
    intro s hs hd
    rw [coinValueMeasure, map_measureReal_apply measurable_binaryValue hs]
    rw [show binaryValue ⁻¹' s = ∅ from Set.eq_empty_of_forall_notMem fun ω h ↦
      Set.disjoint_left.1 hd h (binaryValue_mem ω)]
    simp
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def, measureReal_restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · rw [hsupp _ measurableSet_Iic]
    · rw [show Set.Iic a ∩ Set.Icc 0 1 = ∅ from Set.eq_empty_of_forall_notMem fun x hx ↦
        absurd (hx.2.1.trans hx.1) (not_le.2 ha)]
      simp
    · exact Set.disjoint_left.2 fun x hx hx' ↦ absurd (hx'.1.trans hx) (not_le.2 ha)
  rcases le_or_gt 1 a with ha1 | ha1
  · have h1 : (coinValueMeasure p).real (Set.Iic a)ᶜ = 0 := by
      refine hsupp _ measurableSet_Iic.compl (Set.disjoint_left.2 fun x hx hx' ↦ ?_)
      exact hx (hx'.2.trans ha1)
    rw [measureReal_compl measurableSet_Iic] at h1
    rw [show Set.Iic a ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) 1 from
      Set.inter_eq_right.2 fun x hx ↦ hx.2.trans ha1]
    simp only [probReal_univ] at h1
    simp only [Real.volume_real_Icc]
    norm_num
    linarith
  rw [show Set.Iic a ∩ Set.Icc 0 1 = Set.Icc (0 : ℝ) a by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans ha1.le⟩]
  rw [Real.volume_real_Icc, sub_zero, max_eq_left ha]
  have hbound : ∀ n : ℕ, |(coinValueMeasure p).real (Set.Iic a) - a| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set k := ⌊a * 2 ^ n⌋₊ with hk
    have hk1 : (k : ℝ) ≤ a * 2 ^ n := Nat.floor_le (by positivity)
    have hk2 : a * 2 ^ n < k + 1 := Nat.lt_floor_add_one _
    have hk3 : k < 2 ^ n := by
      have h : (k : ℝ) < (2 : ℝ) ^ n := hk1.trans_lt (by nlinarith)
      exact_mod_cast h
    have hlow : (k : ℝ) / 2 ^ n ≤ (coinValueMeasure p).real (Set.Iic a) := by
      rw [← coinValueMeasure_half_initial p hp n k hk3.le]
      refine measureReal_mono fun x hx ↦ ?_
      exact hx.2.le.trans ((div_le_iff₀ hpos).2 hk1)
    have hup : (coinValueMeasure p).real (Set.Iic a) ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
      rw [← coinValueMeasure_half_initial p hp n (k + 1) hk3]
      have hneg := hsupp (Set.Iio 0) measurableSet_Iio
        (Set.disjoint_left.2 fun x hx hx' ↦ absurd hx (not_lt.2 hx'.1))
      calc (coinValueMeasure p).real (Set.Iic a)
          ≤ (coinValueMeasure p).real (Set.Iio 0 ∪ Set.Ico 0 (((k + 1 : ℕ) : ℝ) / 2 ^ n)) := by
            refine measureReal_mono fun x hx ↦ ?_
            rcases lt_or_ge x 0 with h | h
            · exact Or.inl h
            · refine Or.inr ⟨h, lt_of_le_of_lt hx ((lt_div_iff₀ hpos).2 ?_)⟩
              push_cast
              exact hk2
        _ ≤ _ := (measureReal_union_le _ _).trans_eq (by rw [hneg, zero_add])
    have h1 : a - 1 / 2 ^ n ≤ (k : ℝ) / 2 ^ n := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
      exact hk2.le
    have h2 : ((k + 1 : ℕ) : ℝ) / 2 ^ n ≤ a + 1 / 2 ^ n := by
      push_cast
      rw [add_div]
      gcongr
      exact (div_le_iff₀ hpos).2 hk1
    rw [one_div_pow, abs_le]
    constructor <;> linarith
  have h0 : |(coinValueMeasure p).real (Set.Iic a) - a| ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hbound
  linarith [abs_nonpos_iff.1 h0]

/-- **The law of large numbers for the coin** (Gilboa, p. 26). In the process governed by `p`, the
limit frequency of ones exists and equals `p` with probability one. -/
theorem claim_4_1_2_law_of_large_numbers (p : unitInterval) :
    ∀ᵐ ω ∂coinMeasure p, HasFrequency ω p := by
  have hbit : Measurable bitReal := measurable_of_countable _
  have hmp : ∀ i, MeasurePreserving (Function.eval i) (coinMeasure p)
      (bernoulliMeasure true false p) := fun i ↦ measurePreserving_eval_infinitePi _ i
  have hint : ∀ i, Integrable (fun ω : ℕ → Bool ↦ bitReal (ω i)) (coinMeasure p) := fun i ↦
    (hmp i).integrable_comp_of_integrable (integrable_bernoulliMeasure true false p bitReal)
  have hmean : ∫ ω, bitReal (ω 0) ∂coinMeasure p = p := by
    have h := integral_map (μ := coinMeasure p) (hmp 0).measurable.aemeasurable (f := bitReal)
      hbit.aestronglyMeasurable
    rw [(hmp 0).map_eq, integral_bernoulliMeasure] at h
    simpa [bitReal] using h.symm
  have h := strong_law_ae_real (μ := coinMeasure p) (fun i ω ↦ bitReal (ω i)) (hint 0) ?_ ?_
  · rw [hmean] at h
    exact h
  · intro i j hij
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false p)
      (X := fun _ ↦ bitReal) fun _ ↦ hbit).indepFun hij
  · intro i
    refine ⟨(hint i).aemeasurable, (hint 0).aemeasurable, ?_⟩
    have h1 : ∀ j, (coinMeasure p).map (fun ω ↦ bitReal (ω j)) =
        (bernoulliMeasure true false p).map bitReal := by
      intro j
      rw [← (hmp j).map_eq, Measure.map_map hbit (hmp j).measurable]
      rfl
    rw [h1, h1]

theorem measurableSet_hasFrequency (p : ℝ) : MeasurableSet {ω | HasFrequency ω p} := by
  have hbit : Measurable bitReal := measurable_of_countable _
  refine measurableSet_tendsto (𝓝 p) fun n ↦ ?_
  exact (Finset.measurable_sum _ fun i _ ↦ hbit.comp (measurable_pi_apply i)).div_const _

/-- The sets `A_p` are Borel subsets of the line. -/
theorem measurableSet_frequencySet (p : ℝ) : MeasurableSet (frequencySet p) := by
  have hE := eventuallyConstant_countable
  have hsplit : frequencySet p =
      binaryValue '' ({ω | HasFrequency ω p} \ eventuallyConstant) ∪
        binaryValue '' ({ω | HasFrequency ω p} ∩ eventuallyConstant) := by
    rw [← Set.image_union, Set.sdiff_union_inter]
    rfl
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · refine ((measurableSet_hasFrequency p).diff hE.measurableSet).image_of_measurable_injOn
      measurable_binaryValue fun ω hω η _ h ↦ ?_
    exact claim_4_1_1_injective_off_countable.2 ω η hω.2 h
  · exact ((hE.mono Set.inter_subset_right).image _).measurableSet

/-- **`λ_p` is concentrated on `A_p`** (Gilboa, p. 26), for every `p` in `[0, 1]`. -/
theorem claim_4_1_2_concentrated (p : unitInterval) :
    coinValueMeasure p (frequencySet p) = 1 := by
  have := coinValueMeasure_isProbability p
  refine le_antisymm prob_le_one ?_
  rw [coinValueMeasure, Measure.map_apply measurable_binaryValue (measurableSet_frequencySet p)]
  have h : coinMeasure p {ω | HasFrequency ω p} = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_hasFrequency p)).1
      (claim_4_1_2_law_of_large_numbers p)
  rw [← h]
  exact measure_mono fun ω hω ↦ ⟨ω, hω, rfl⟩

/-- **`λ_p (A_q) = 0` for `q ≠ p`** (Gilboa, p. 26). This holds for all `p` and `q`, the end points
included, although the sets `A_0` and `A_1` are not disjoint. -/
theorem claim_4_1_2_other_frequencies (p : unitInterval) {q : ℝ} (hq : q ≠ p) :
    coinValueMeasure p (frequencySet q) = 0 := by
  rw [coinValueMeasure, Measure.map_apply measurable_binaryValue (measurableSet_frequencySet q)]
  have hfreq : ∀ᵐ ω ∂coinMeasure p, HasFrequency ω p := claim_4_1_2_law_of_large_numbers p
  rcases eq_or_lt_of_le p.2.1 with h0 | h0
  · have hp : p = 0 := Subtype.ext h0.symm
    subst hp
    have hconst : ∀ᵐ ω ∂coinMeasure 0, ω = fun _ ↦ false := by
      simp [coinMeasure, ae_dirac_eq]
    refine measure_mono_null ?_ (hconst : coinMeasure 0 {ω | ¬ ω = fun _ ↦ false} = 0)
    rintro ω ⟨η, hη, hηω⟩ rfl
    rw [(binaryValue_eq_zero_iff _).2 fun _ ↦ rfl, binaryValue_eq_zero_iff] at hηω
    refine hq (hη.unique ?_)
    rw [show η = fun _ ↦ false from funext hηω]
    simpa [bitReal] using hasFrequency_const false
  rcases eq_or_lt_of_le p.2.2 with h1 | h1
  · have hp : p = 1 := Subtype.ext h1
    subst hp
    have hconst : ∀ᵐ ω ∂coinMeasure 1, ω = fun _ ↦ true := by
      simp [coinMeasure, ae_dirac_eq]
    refine measure_mono_null ?_ (hconst : coinMeasure 1 {ω | ¬ ω = fun _ ↦ true} = 0)
    rintro ω ⟨η, hη, hηω⟩ rfl
    rw [(binaryValue_eq_one_iff _).2 fun _ ↦ rfl, binaryValue_eq_one_iff] at hηω
    refine hq (hη.unique ?_)
    rw [show η = fun _ ↦ true from funext hηω]
    simpa [bitReal] using hasFrequency_const true
  · refine measure_mono_null (t := {ω | ¬ HasFrequency ω p} ∪ eventuallyConstant) ?_
      (measure_union_null hfreq (coinMeasure_eventuallyConstant p h0 h1))
    rintro ω ⟨η, hη, hηω⟩
    by_cases hω : ω ∈ eventuallyConstant
    · exact Or.inr hω
    · left
      intro hωp
      have := claim_4_1_1_injective_off_countable.2 ω η hω hηω.symm
      subst this
      exact hq (hη.unique hωp)

/-- **Mutually singular beliefs** (Gilboa, pp. 26-27). Coins with different parameters induce
mutually singular measures on `[0, 1]`: a continuum of pairwise incompatible conjectures. -/
theorem claim_4_1_2_mutually_singular {p q : unitInterval} (hpq : p ≠ q) :
    coinValueMeasure p ⟂ₘ coinValueMeasure q := by
  have := coinValueMeasure_isProbability q
  refine ⟨frequencySet q, measurableSet_frequencySet q, claim_4_1_2_other_frequencies p ?_, ?_⟩
  · exact fun h ↦ hpq (Subtype.ext h.symm)
  · exact (prob_compl_eq_zero_iff (measurableSet_frequencySet q)).2 (claim_4_1_2_concentrated q)

/-- A continuum of different candidates for "the natural probability on `[0, 1]`" (Gilboa,
p. 26). -/
theorem claim_4_1_2_continuum_of_measures :
    Function.Injective coinValueMeasure ∧
      Cardinal.mk (Set.range coinValueMeasure) = Cardinal.continuum := by
  have hinj : Function.Injective coinValueMeasure := by
    intro p q h
    by_contra hpq
    have h1 := claim_4_1_2_other_frequencies p (q := q) fun h ↦ hpq (Subtype.ext h.symm)
    rw [h, claim_4_1_2_concentrated q] at h1
    exact one_ne_zero h1
  refine ⟨hinj, ?_⟩
  rw [Cardinal.mk_range_eq _ hinj]
  exact Cardinal.mk_Icc_real zero_lt_one

/-- **The choice of a prior is irreversible** (Gilboa, p. 26). Whatever event `E` is observed, the
Bayesian update of `λ_p` gives probability zero to the numbers with limit frequency `q ≠ p`, though
that event has probability one under `λ_q`. -/
theorem claim_4_1_2_irreversible (p q : unitInterval) (hq : q ≠ p) (E : Set ℝ) :
    cond (coinValueMeasure p) E (frequencySet q) = 0 ∧
      coinValueMeasure q (frequencySet q) = 1 :=
  ⟨cond_absolutelyContinuous (claim_4_1_2_other_frequencies p fun h ↦ hq (Subtype.ext h)),
    claim_4_1_2_concentrated q⟩

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Smooth beliefs: the roulette wheel and the coin in the air

Gilboa, pp. 28-29. A wheel is split into `2 n` equal holes. This module proves

* that the odd holes have probability tending to one half when the position of the ball has a
  density with a bounded derivative, with the bound `K / (8 n)` on the error;
* that no smoothness is needed for the limit: every integrable density gives one half, so any two
  agents whose beliefs have densities agree in the limit;
* the version for the number of half turns of a coin: the two faces are nearly equally likely when
  the distribution of the number changes little from one number to the next. Mass on large numbers
  alone is not enough.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory

/-- The fair wheel (Gilboa, p. 29): among the numbers `1, ..., 36`, odd ones have probability
one half. -/
theorem claim_4_2_2_fair_wheel :
    (uniformPrior (Fin 36)).prob (fun i ↦ ((i : ℕ) + 1) % 2 = 1) = 1 / 2 := by
  rw [uniformPrior_prob, show (Finset.univ.filter fun i : Fin 36 ↦
    ((i : ℕ) + 1) % 2 = 1).card = 18 by decide, Fintype.card_fin]
  norm_num

/-- The probability of hole number `k + 1` when the wheel `[0, 1]` is split into `N` equal holes and
the position of the ball has density `f`. -/
noncomputable def holeProb (f : ℝ → ℝ) (N k : ℕ) : ℝ :=
  ∫ x in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), f x

/-- The probability of the odd-numbered holes `1, 3, ..., 2 n - 1` among `2 n` holes. -/
noncomputable def oddHoles (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, holeProb f (2 * n) (2 * k)

/-- The probability of the even-numbered holes `2, 4, ..., 2 n`. -/
noncomputable def evenHoles (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, holeProb f (2 * n) (2 * k + 1)

theorem sum_range_two_mul (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), a k =
      ∑ k ∈ Finset.range n, a (2 * k) + ∑ k ∈ Finset.range n, a (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem hole_subset {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    Set.uIcc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Set.uIcc 0 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.uIcc_of_le (by gcongr; exact Nat.le_succ k), Set.uIcc_of_le zero_le_one]
  refine Set.Icc_subset_Icc (by positivity) ?_
  rw [div_le_one hN']
  exact_mod_cast hk

theorem hole_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {N k : ℕ} (hN : 0 < N)
    (hk : k < N) : IntervalIntegrable f volume ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) :=
  hf.mono_set (hole_subset hN hk)

theorem holeProb_sum {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, holeProb f N k = ∫ x in (0 : ℝ)..1, f x := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / N) (n := N) fun k hk ↦ hole_integrable hf hN hk
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [holeProb, hN'] using h

theorem oddHoles_add_evenHoles {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {n : ℕ}
    (hn : 0 < n) : oddHoles f n + evenHoles f n = ∫ x in (0 : ℝ)..1, f x := by
  rw [← holeProb_sum hf (show 0 < 2 * n by omega), sum_range_two_mul]
  rfl

/-- If the density changes by at most `ε` over the width of a hole, the odd and the even holes have
probabilities that differ by at most `ε / 2`. -/
theorem holes_diff_le_of_oscillation {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hosc : ∀ x ∈ Set.Icc (0 : ℝ) 1, x + 1 / (2 * n) ∈ Set.Icc (0 : ℝ) 1 →
      |f x - f (x + 1 / (2 * n))| ≤ ε) : |oddHoles f n - evenHoles f n| ≤ ε / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ k ∈ Finset.range n,
      |holeProb f (2 * n) (2 * k) - holeProb f (2 * n) (2 * k + 1)| ≤ ε * (1 / (2 * n)) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.1 hk
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
    set a : ℝ := ((2 * k : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) with ha
    have hb : ((2 * k + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = a + 1 / (2 * n) := by
      rw [ha]
      push_cast
      field_simp
    have hc : ((2 * k + 1 + 1 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = a + 1 / (2 * n) + 1 / (2 * n) := by
      rw [ha]
      push_cast
      field_simp
    have ha0 : 0 ≤ a := by positivity
    have hc1 : a + 1 / (2 * n) + 1 / (2 * n) ≤ 1 := by
      rw [← hc, div_le_one (by positivity)]
      push_cast
      linarith
    have hw : (0 : ℝ) < 1 / (2 * n) := by positivity
    have hi1 := hole_integrable hf (show 0 < 2 * n by omega) (show 2 * k < 2 * n by omega)
    have hi2 := hole_integrable hf (show 0 < 2 * n by omega) (show 2 * k + 1 < 2 * n by omega)
    rw [holeProb, holeProb]
    rw [hb] at hi1 hi2 ⊢
    rw [hc] at hi2 ⊢
    rw [← intervalIntegral.integral_comp_add_right (fun x ↦ f x) (1 / (2 * (n : ℝ)))] at *
    have hi3 : IntervalIntegrable (fun x ↦ f (x + 1 / (2 * n))) volume a (a + 1 / (2 * n)) := by
      have h := hi2.comp_add_right (1 / (2 * (n : ℝ)))
      simpa using h
    rw [← intervalIntegral.integral_sub hi1 hi3]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1 / (2 * n))
      (f := fun x ↦ f x - f (x + 1 / (2 * n))) (C := ε) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact hosc x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hw] at h
  calc |oddHoles f n - evenHoles f n|
      = |∑ k ∈ Finset.range n, (holeProb f (2 * n) (2 * k) - holeProb f (2 * n) (2 * k + 1))| := by
        rw [Finset.sum_sub_distrib]
        rfl
    _ ≤ ∑ k ∈ Finset.range n, |holeProb f (2 * n) (2 * k) - holeProb f (2 * n) (2 * k + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε * (1 / (2 * n)) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- **A density with a bounded derivative** (Gilboa, p. 29). If the position of the ball has a
density on `[0, 1]` whose derivative is at most `K` in absolute value, the odd-numbered holes have
probability within `K / (8 n)` of one half when there are `2 n` holes. -/
theorem claim_4_2_2_bounded_derivative {f f' : ℝ → ℝ} {K : ℝ}
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ K) (hint : ∫ x in (0 : ℝ)..1, f x = 1) {n : ℕ}
    (hn : 0 < n) : |oddHoles f n - 1 / 2| ≤ K / (8 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : ContinuousOn f (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun x hx ↦ (hd x hx).continuousWithinAt
  have hf : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable
  have h := holes_diff_le_of_oscillation hf hn (ε := K * (1 / (2 * n))) fun x hx hx' ↦ by
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hK hx' hx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, show x - (x + 1 / (2 * (n : ℝ))) = -(1 / (2 * n)) by
      ring, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * n))] at h1
  have hsum := oddHoles_add_evenHoles hf hn
  rw [hint] at hsum
  have hK2 : K / (8 * n) = K * (1 / (2 * n)) / 2 / 2 := by
    field_simp
    norm_num
  rw [show oddHoles f n - 1 / 2 = (oddHoles f n - evenHoles f n) / 2 by linarith, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2), hK2]
  linarith

theorem holes_diff_le_integral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {n : ℕ}
    (hn : 0 < n) : |oddHoles f n - evenHoles f n| ≤ ∫ x in (0 : ℝ)..1, |f x| := by
  have hN : 0 < 2 * n := by omega
  have hhole : ∀ k, |holeProb f (2 * n) k| ≤ holeProb (fun x ↦ |f x|) (2 * n) k := fun k ↦
    intervalIntegral.abs_integral_le_integral_abs (by gcongr; exact Nat.le_succ k)
  calc |oddHoles f n - evenHoles f n| ≤ |oddHoles f n| + |evenHoles f n| := abs_sub _ _
    _ ≤ ∑ k ∈ Finset.range n, |holeProb f (2 * n) (2 * k)| +
          ∑ k ∈ Finset.range n, |holeProb f (2 * n) (2 * k + 1)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k ∈ Finset.range (2 * n), |holeProb f (2 * n) k| :=
        (sum_range_two_mul (fun k ↦ |holeProb f (2 * n) k|) n).symm
    _ ≤ ∑ k ∈ Finset.range (2 * n), holeProb (fun x ↦ |f x|) (2 * n) k :=
        Finset.sum_le_sum fun k _ ↦ hhole k
    _ = _ := holeProb_sum hf.abs hN

theorem holes_diff_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) {n : ℕ} (hn : 0 < n) :
    oddHoles f n - evenHoles f n =
      (oddHoles (fun x ↦ f x - g x) n - evenHoles (fun x ↦ f x - g x) n) +
        (oddHoles g n - evenHoles g n) := by
  have h : ∀ k < 2 * n, holeProb (fun x ↦ f x - g x) (2 * n) k =
      holeProb f (2 * n) k - holeProb g (2 * n) k := fun k hk ↦
    intervalIntegral.integral_sub (hole_integrable hf (by omega) hk)
      (hole_integrable hg (by omega) hk)
  have h1 : oddHoles (fun x ↦ f x - g x) n = oddHoles f n - oddHoles g n := by
    rw [oddHoles, oddHoles, oddHoles, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ h _ (by have := Finset.mem_range.1 hk; omega)
  have h2 : evenHoles (fun x ↦ f x - g x) n = evenHoles f n - evenHoles g n := by
    rw [evenHoles, evenHoles, evenHoles, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ h _ (by have := Finset.mem_range.1 hk; omega)
  rw [h1, h2]
  ring

/-- **Smaller and smaller holes** (Gilboa, p. 29). For every integrable density on `[0, 1]`, smooth
or not, the probability of the odd-numbered holes tends to one half as the wheel is split into more
and more holes. -/
theorem claim_4_2_2_odd_holes_tendsto {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hint : ∫ x in (0 : ℝ)..1, f x = 1) :
    Tendsto (fun n : ℕ ↦ oddHoles f n) atTop (𝓝 (1 / 2)) := by
  have hdiff : Tendsto (fun n : ℕ ↦ oddHoles f n - evenHoles f n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hf' : Integrable f (volume.restrict (Set.Ioc 0 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf
    obtain ⟨g, -, hg1, hgc, -⟩ := hf'.exists_hasCompactSupport_integral_sub_le
      (show 0 < ε / 2 by positivity)
    have hg : IntervalIntegrable g volume 0 1 := hgc.intervalIntegrable 0 1
    have hfg : ∫ x in (0 : ℝ)..1, |f x - g x| ≤ ε / 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact hg1
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc (0 : ℝ) 1) hgc.continuousOn
    rw [Metric.uniformContinuousOn_iff_le] at huc
    obtain ⟨δ, hδ, hosc⟩ := huc (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    refine ⟨M + 1, fun n hn ↦ ?_⟩
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hw : 1 / (2 * (n : ℝ)) ≤ δ := by
      have h1 : (M : ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
      have h2 : 1 / δ < 2 * n := by linarith
      rw [div_lt_iff₀ hδ] at h2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1 := holes_diff_le_of_oscillation hg hn0 (ε := ε / 2) fun x hx hx' ↦ by
      have := hosc x hx _ hx' (by
        rw [Real.dist_eq, show x - (x + 1 / (2 * (n : ℝ))) = -(1 / (2 * n)) by ring, abs_neg,
          abs_of_pos (by positivity)]
        exact hw)
      rwa [Real.dist_eq] at this
    have h2 := (holes_diff_le_integral (hf.sub hg) hn0).trans hfg
    rw [Real.dist_eq, sub_zero, holes_diff_sub hf hg hn0]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 / 2 := add_le_add h2 h1
      _ < ε := by linarith
  have h := (hdiff.add_const 1).div_const 2
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := oddHoles_add_evenHoles hf hn
  rw [hint] at this
  linarith

/-- **Agreement of different beliefs** (Gilboa, p. 29). Two agents with any two integrable densities
on the wheel assign to the odd-numbered holes probabilities whose difference tends to zero. -/
theorem claim_4_2_2_agents_agree {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (hf1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hg1 : ∫ x in (0 : ℝ)..1, g x = 1) :
    Tendsto (fun n : ℕ ↦ oddHoles f n - oddHoles g n) atTop (𝓝 0) := by
  simpa using (claim_4_2_2_odd_holes_tendsto hf hf1).sub (claim_4_2_2_odd_holes_tendsto hg hg1)

/-- **The coin in the air** (Gilboa, p. 29). Let `a k` be the probability of `k` half turns. The
probability of an even number is within half the total variation of `a` of one half, so a
distribution that changes little from one number to the next makes both faces nearly equally
likely. -/
theorem claim_4_2_2_rotations {a : ℕ → ℝ} (ha : HasSum a 1) :
    |∑' k, a (2 * k) - 1 / 2| ≤ (∑' k, |a (k + 1) - a k|) / 2 := by
  have hv : Summable fun k ↦ |a (k + 1) - a k| :=
    (((summable_nat_add_iff 1).2 ha.summable).sub ha.summable).abs
  have he : Summable fun k ↦ a (2 * k) :=
    ha.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k ↦ a (2 * k + 1) :=
    ha.summable.comp_injective fun i j h ↦ by
      have h' : 2 * i + 1 = 2 * j + 1 := h
      omega
  have hsum : ∑' k, a (2 * k) + ∑' k, a (2 * k + 1) = 1 := by
    rw [tsum_even_add_odd he ho, ha.tsum_eq]
  have hv2 : Summable fun k ↦ |a (2 * k + 1) - a (2 * k)| :=
    hv.comp_injective (i := fun k ↦ 2 * k) (mul_right_injective₀ two_ne_zero)
  have hle : |∑' k, a (2 * k + 1) - ∑' k, a (2 * k)| ≤ ∑' k, |a (k + 1) - a k| := by
    rw [← ho.tsum_sub he]
    calc |∑' k, (a (2 * k + 1) - a (2 * k))| ≤ ∑' k, |a (2 * k + 1) - a (2 * k)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
            (f := fun k ↦ a (2 * k + 1) - a (2 * k)) (by simpa only [Real.norm_eq_abs] using hv2)
      _ ≤ _ := hv2.tsum_le_tsum_of_inj (fun k ↦ 2 * k) (mul_right_injective₀ two_ne_zero)
            (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) hv
  rw [show ∑' k, a (2 * k) - 1 / 2 = -(∑' k, a (2 * k + 1) - ∑' k, a (2 * k)) / 2 by linarith,
    abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

/-- **Smoothness is needed** (Gilboa, p. 29). A distribution can put all its mass on numbers of
turns beyond any bound and still make one face certain. -/
theorem claim_4_2_2_large_numbers_not_enough (M : ℕ) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ HasSum a 1 ∧ (∀ k < M, a k = 0) ∧ ∑' k, a (2 * k) = 1 := by
  refine ⟨fun k ↦ if k = 2 * M then 1 else 0, fun k ↦ by positivity, hasSum_ite_eq _ _,
    fun k hk ↦ ?_, ?_⟩
  · simp only [ite_eq_right_iff]
    omega
  · rw [tsum_eq_single M fun k hk ↦ by simp [hk]]
    simp

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Relative frequencies

Gilboa, Sections 5.1, 5.2.1 and 5.3 (pp. 31-34, 51-55). This module states the laws of large numbers
and the central limit theorem that the text relies on, for averages and for the relative frequency
of an event; gives a bound on the distance between frequency and probability; and proves two
warnings of the text: a coin that settles on heads after `N` tosses cannot be told from a fair coin
by any procedure that uses the first `N` tosses only, and the frequency found in a database depends
on the part of the database that is considered relevant.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **The strong law of large numbers** (Gilboa, p. 31). The averages of independent and identically
distributed integrable random variables converge to the expectation with probability one. -/
theorem claim_5_1_strong_law (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hint (fun _ _ hij ↦ hindep.indepFun hij) hident

/-- **The weak law of large numbers** (Gilboa, pp. 31-32). For every `ε > 0` the probability that
the average is at least `ε` away from the expectation tends to zero. -/
theorem claim_5_1_weak_law (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / n - ∫ ω, X 0 ω ∂μ|}) atTop
      (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) μ := by
    intro n
    exact ((Finset.aemeasurable_fun_sum _ fun i _ ↦
      (hident i).aemeasurable_fst).div_const _).aestronglyMeasurable
  have h := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae hmeas
    (claim_5_1_strong_law X hint hindep hident)) ε hε
  simpa only [Real.dist_eq] using h

/-- The relative frequency of the events `A 0, ..., A (n - 1)` in the state `ω`: the average of
their indicators. -/
noncomputable def relativeFrequency (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) / n

theorem indicator_law {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {p : ℝ}
    (hp : ∀ i, μ.real (A i) = p) (i : ℕ) :
    IdentDistrib ((A i).indicator fun _ ↦ (1 : ℝ)) ((A 0).indicator fun _ ↦ (1 : ℝ)) μ μ := by
  classical
  refine ⟨(measurable_const.indicator (hA i)).aemeasurable,
    (measurable_const.indicator (hA 0)).aemeasurable, ?_⟩
  have heq : ∀ i, μ (A i) = ENNReal.ofReal p := fun i ↦ by
    rw [← hp i, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hc : ∀ i, μ (A i)ᶜ = 1 - ENNReal.ofReal p := fun i ↦ by
    rw [measure_compl (hA i) (measure_ne_top _ _), measure_univ, heq]
  ext s hs
  rw [Measure.map_apply (measurable_const.indicator (hA i)) hs,
    Measure.map_apply (measurable_const.indicator (hA 0)) hs,
    Set.indicator_const_preimage_eq_union, Set.indicator_const_preimage_eq_union]
  split_ifs <;> simp [heq, hc]

/-- **Frequencies converge to the probability** (Gilboa, pp. 31-32). For independent events with the
same probability `p`, the relative frequency of occurrence converges to `p` with probability one. -/
theorem claim_5_1_relative_frequency {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hindep : iIndepSet A μ) {p : ℝ} (hp : ∀ i, μ.real (A i) = p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ relativeFrequency A n ω) atTop (𝓝 p) := by
  have h := claim_5_1_strong_law (μ := μ) (fun i ↦ (A i).indicator fun _ ↦ (1 : ℝ))
    ((integrable_const 1).indicator (hA 0)) hindep.iIndepFun_indicator (indicator_law hA hp)
  rw [integral_indicator_const _ (hA 0), hp 0, smul_eq_mul, mul_one] at h
  exact h

/-- **The expected number of thefts** (Gilboa, p. 32). Among `n` events of probability `p` each, the
expected number that occur is `n p`, independent or not. -/
theorem claim_5_1_expected_count {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {p : ℝ}
    (hp : ∀ i, μ.real (A i) = p) (n : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = n * p := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_const 1).indicator (hA i)]
  simp [integral_indicator_const _ (hA _), hp]

/-- **Out of 10,000 cars** (Gilboa, p. 32): with probability `1%` each, one expects `100` thefts. -/
theorem claim_5_1_ten_thousand_cars {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hp : ∀ i, μ.real (A i) = 1 / 100) :
    ∫ ω, ∑ i ∈ Finset.range 10000, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = 100 := by
  rw [claim_5_1_expected_count hA hp]
  norm_num

/-- **The distribution of the average** (Gilboa, p. 32). By the central limit theorem, `√n` times
the error of the average converges in distribution to a normal variable with mean zero and the
variance of a single observation. -/
theorem claim_5_1_central_limit {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] (X : ℕ → Ω → ℝ) (hX : MemLp (X 0) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (variance (X 0) μ).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ ω, X 0 ω ∂μ)) atTop Y
      (fun _ ↦ μ) μ' := by
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident
  have heq : (fun (n : ℕ) ω ↦ √n * ((∑ i ∈ Finset.range n, X i ω) / n - ∫ ω, X 0 ω ∂μ)) =
      fun (n : ℕ) ω ↦ (√n)⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * ∫ ω, X 0 ω ∂μ) := by
    funext n ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 hn'
      have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
      field_simp
      rw [pow_two, hsq]
  rw [heq]
  exact h

/-- **How close is the frequency?** (Gilboa, p. 32). Without knowing `p`, the probability that the
frequency in `n` independent observations is off by `ε` or more is at most `1 / (4 n ε²)`. -/
theorem claim_5_1_error_bound {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hindep : iIndepSet A μ) {p : ℝ} (hp : ∀ i, μ.real (A i) = p) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) : μ.real {ω | ε ≤ |relativeFrequency A n ω - p|} ≤ 1 / (4 * n * ε ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let X : ℕ → Ω → ℝ := fun i ↦ (A i).indicator fun _ ↦ (1 : ℝ)
  have hXm : ∀ i, Measurable (X i) := fun i ↦ measurable_const.indicator (hA i)
  have hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ae_of_all _ fun ω ↦ by
    by_cases h : ω ∈ A i <;> simp [X, h]
  have hXL : ∀ i, MemLp (X i) 2 μ := fun i ↦
    memLp_of_bounded (hXb i) (hXm i).aestronglyMeasurable 2
  have hvar : variance (∑ i ∈ Finset.range n, X i) μ ≤ n / 4 := by
    rw [IndepFun.variance_sum (fun i _ ↦ hXL i) fun i _ j _ hij ↦
      hindep.iIndepFun_indicator.indepFun hij]
    calc ∑ i ∈ Finset.range n, variance (X i) μ ≤ ∑ _i ∈ Finset.range n, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (variance_le_sq_of_bounded (hXb i)
            (hXm i).aemeasurable).trans_eq (by norm_num)
      _ = n / 4 := by simp [div_eq_mul_inv]
  have hmean : ∫ ω, (∑ i ∈ Finset.range n, X i) ω ∂μ = n * p := by
    simpa [X] using claim_5_1_expected_count hA hp n
  have h := meas_ge_le_variance_div_sq (memLp_finsetSum' (Finset.range n) fun i _ ↦ hXL i)
    (show 0 < n * ε by positivity)
  rw [hmean] at h
  have hset : {ω | ε ≤ |relativeFrequency A n ω - p|} =
      {ω | n * ε ≤ |(∑ i ∈ Finset.range n, X i) ω - n * p|} := by
    ext ω
    have : (∑ i ∈ Finset.range n, X i) ω - n * p = n * (relativeFrequency A n ω - p) := by
      rw [relativeFrequency, Finset.sum_apply]
      field_simp
      rfl
    simp only [Set.mem_ofPred_eq, this, abs_mul, abs_of_pos hn', mul_le_mul_iff_right₀ hn']
  rw [hset, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))]
  calc variance (∑ i ∈ Finset.range n, X i) μ / (n * ε) ^ 2 ≤ n / 4 / (n * ε) ^ 2 := by gcongr
    _ = 1 / (4 * n * ε ^ 2) := by
      field_simp

/-- The sequence of tosses that agrees with `ω` for the first `N` tosses and is heads (`true`) in
each and every later toss (Gilboa, p. 33). -/
def settleAfter (N : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i ↦ if i < N then ω i else true

/-- The law of a coin that is tossed fairly `N` times and then always comes up heads. -/
noncomputable def settlingCoin (p : unitInterval) (N : ℕ) : Measure (ℕ → Bool) :=
  (coinMeasure p).map (settleAfter N)

theorem measurable_settleAfter (N : ℕ) : Measurable (settleAfter N) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i < N
  · simpa [settleAfter, h] using measurable_pi_apply i
  · simp [settleAfter, h]

/-- **No procedure based on the past gives a warning** (Gilboa, p. 33). Any statistic of the first
`N` tosses has the same distribution under the coin that settles on heads after `N` tosses as under
the coin that keeps its behaviour. The book has `N = 1,000,000` and a fair coin. -/
theorem claim_5_2_1_no_warning {α : Type*} (p : unitInterval) (N : ℕ) (T : (Fin N → Bool) → α)
    (s : Set α) : settlingCoin p N {ω | T (fun i ↦ ω i) ∈ s} =
      coinMeasure p {ω | T (fun i ↦ ω i) ∈ s} := by
  have hm : Measurable fun (ω : ℕ → Bool) (i : Fin N) ↦ ω i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hs : MeasurableSet {ω : ℕ → Bool | T (fun i : Fin N ↦ ω i) ∈ s} :=
    hm (Set.toFinite (T ⁻¹' s)).measurableSet
  rw [settlingCoin, Measure.map_apply (measurable_settleAfter N) hs]
  congr 1
  ext ω
  simp [settleAfter]

/-- **The behaviour does change** (Gilboa, p. 33). The coin that settles on heads has limit
frequency one with probability one, whereas the coin that does not settle has limit frequency `p`
(one half in the book). -/
theorem claim_5_2_1_coin_changes (p : unitInterval) (N : ℕ) :
    (∀ᵐ ω ∂settlingCoin p N, HasFrequency ω 1) ∧ ∀ᵐ ω ∂coinMeasure p, HasFrequency ω p := by
  refine ⟨?_, claim_4_1_2_law_of_large_numbers p⟩
  rw [settlingCoin, ae_map_iff (measurable_settleAfter N).aemeasurable
    (measurableSet_hasFrequency 1)]
  refine ae_of_all _ fun ω ↦ ?_
  have h := (hasFrequency_const true).congr_of_eventually (η := settleAfter N ω) (n := N)
    fun i hi ↦ by simp [settleAfter, not_lt.2 hi]
  simpa [bitReal] using h

/-- The frequency of success among the records in a part `D` of a database. -/
noncomputable def databaseFrequency {ι : Type*} (D : Finset ι) (win : ι → Prop)
    [DecidablePred win] : ℝ := ((D.filter win).card : ℝ) / D.card

/-- **The choice of the relevant database matters** (Gilboa, pp. 52-54). In this set of ten patients
the survival rate is one half overall, four fifths among those of my gender, and zero among those of
my gender and age. -/
theorem claim_5_3_reference_class :
    ∃ (all gender genderAndAge : Finset (Fin 10)) (survived : Fin 10 → Bool),
      genderAndAge ⊆ gender ∧ gender ⊆ all ∧ genderAndAge.Nonempty ∧
        databaseFrequency all (fun i ↦ survived i = true) = 1 / 2 ∧
        databaseFrequency gender (fun i ↦ survived i = true) = 4 / 5 ∧
        databaseFrequency genderAndAge (fun i ↦ survived i = true) = 0 := by
  refine ⟨Finset.univ, {0, 1, 2, 3, 9}, {9}, fun i ↦ decide ((i : ℕ) < 5), by decide, by decide,
    by decide, ?_, ?_, ?_⟩
  · rw [databaseFrequency, show ((Finset.univ : Finset (Fin 10)).filter fun i : Fin 10 ↦
      decide ((i : ℕ) < 5) = true).card = 5 by decide]
    norm_num
  · rw [databaseFrequency, show (({0, 1, 2, 3, 9} : Finset (Fin 10)).filter fun i : Fin 10 ↦
      decide ((i : ℕ) < 5) = true).card = 4 by decide,
      show ({0, 1, 2, 3, 9} : Finset (Fin 10)).card = 5 by decide]
    norm_num
  · rw [databaseFrequency, show (({9} : Finset (Fin 10)).filter fun i : Fin 10 ↦
      decide ((i : ℕ) < 5) = true).card = 0 by decide]
    norm_num

/-- **Identical patients** (Gilboa, pp. 53-54). If no record has exactly my characteristics, asking
for records identical to mine leaves an empty database. -/
theorem claim_5_3_identical_patients {ι C : Type*} [DecidableEq C] (D : Finset ι) (x : ι → C)
    (me : C) (h : ∀ i ∈ D, x i ≠ me) : D.filter (fun i ↦ x i = me) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun i hi ↦ h i hi

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Complexity relative to a language

Gilboa, Section 5.2.3 (pp. 36-40). A language interprets programs, which are finite sequences of
bits, as descriptions of theories. The complexity of a theory is the length of its shortest
description, `⊤` if it has none. This module contains what holds for all languages:

* only finitely many theories have complexity below a given bound, and some string of each length
  has no shorter description (a "random" string in the sense of p. 37);
* the compiler argument of p. 40, for a language that can join a program to its input at a cost that
  does not depend on the input;
* if two languages differ by at most `c`, a theory that is simpler by more than `2 c` in one is
  simpler in the other.
-/

namespace Gilboa.StatesEvidence

/-- A language for theories: a program is a finite sequence of bits, and it describes at most one
theory. -/
abbrev DescriptionLanguage (Θ : Type*) := List Bool →. Θ

variable {Θ : Type*}

/-- The Kolmogorov complexity of a theory in a language: the length of a shortest program that
describes it, and `⊤` if no program does (Gilboa, p. 37). -/
noncomputable def complexity (l : DescriptionLanguage Θ) (θ : Θ) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : θ ∈ l p), (p.length : ℕ∞)

theorem complexity_le_length {l : DescriptionLanguage Θ} {θ : Θ} {p : List Bool} (h : θ ∈ l p) :
    complexity l θ ≤ p.length := iInf₂_le p h

theorem le_complexity {l : DescriptionLanguage Θ} {θ : Θ} {a : ℕ∞}
    (h : ∀ p, θ ∈ l p → a ≤ p.length) : a ≤ complexity l θ := le_iInf₂ h

/-- **A smallest machine exists** (Gilboa, p. 37). A theory that has a description has a shortest
one, whose length is the complexity. -/
theorem claim_5_2_3_shortest_program {l : DescriptionLanguage Θ} {θ : Θ} (h : ∃ p, θ ∈ l p) :
    ∃ p, θ ∈ l p ∧ complexity l θ = p.length := by
  classical
  have hex : ∃ n p, θ ∈ l p ∧ p.length = n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.length, p, hp, rfl⟩
  obtain ⟨p, hp, hn⟩ := Nat.find_spec hex
  refine ⟨p, hp, le_antisymm (complexity_le_length hp) (le_complexity fun q hq ↦ ?_)⟩
  rw [hn]
  exact_mod_cast Nat.find_min' hex ⟨q, hq, rfl⟩

theorem complexity_eq_top_iff {l : DescriptionLanguage Θ} {θ : Θ} :
    complexity l θ = ⊤ ↔ ∀ p, θ ∉ l p := by
  constructor
  · intro h p hp
    have := complexity_le_length hp
    rw [h] at this
    exact ENat.natCast_ne_top _ (top_le_iff.1 this)
  · intro h
    exact top_le_iff.1 (le_complexity fun p hp ↦ absurd hp (h p))

theorem exists_program_of_complexity_le {l : DescriptionLanguage Θ} {θ : Θ} {n : ℕ}
    (h : complexity l θ ≤ n) : ∃ p, θ ∈ l p ∧ p.length ≤ n := by
  have hex : ∃ p, θ ∈ l p := by
    by_contra hne
    push Not at hne
    rw [complexity_eq_top_iff.2 hne] at h
    exact ENat.natCast_ne_top _ (top_le_iff.1 h)
  obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
  rw [hl] at h
  exact ⟨p, hp, by exact_mod_cast h⟩

/-- **Few theories are simple** (behind Gilboa, p. 37). In any language only finitely many theories
have complexity at most `n`. -/
theorem claim_5_2_3_finitely_many_simple (l : DescriptionLanguage Θ) (n : ℕ) :
    {θ | complexity l θ ≤ n}.Finite := by
  have hfin : {p : List Bool | p.length ≤ n}.Finite := List.finite_length_le Bool n
  have hsub : {θ | complexity l θ ≤ n} ⊆ ⋃ p ∈ {p : List Bool | p.length ≤ n}, {θ | θ ∈ l p} := by
    intro θ hθ
    obtain ⟨p, hp, hl⟩ := exists_program_of_complexity_le hθ
    exact Set.mem_biUnion hl hp
  refine (hfin.biUnion fun p _ ↦ ?_).subset hsub
  exact Set.Subsingleton.finite fun θ hθ η hη ↦ Part.mem_unique hθ hη

/-- Complexity is unbounded along any sequence of different theories. -/
theorem complexity_eventually_gt (l : DescriptionLanguage Θ) {θ : ℕ → Θ}
    (hθ : Function.Injective θ) (n : ℕ) : ∃ N, ∀ m ≥ N, (n : ℕ∞) < complexity l (θ m) := by
  have hfin := (claim_5_2_3_finitely_many_simple l n).preimage hθ.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun m hm ↦ ?_⟩
  by_contra h
  have : m ≤ N := hN (not_lt.1 h)
  omega

/-- A list shorter than `n`, followed by a `true` and then by `false` up to length `n`. -/
def padProgram (n : ℕ) (p : List Bool) : List Bool :=
  p ++ true :: List.replicate (n - 1 - p.length) false

theorem padProgram_injective (n : ℕ) : ∀ p q : List Bool, padProgram n p = padProgram n q → p = q
  | [], [], _ => rfl
  | [], b :: q, h => by
    simp only [padProgram, List.nil_append, List.cons_append, List.cons.injEq] at h
    have : true ∈ List.replicate (n - 1 - ([] : List Bool).length) false := by
      rw [h.2]
      simp
    simp [List.mem_replicate] at this
  | a :: p, [], h => by
    simp only [padProgram, List.nil_append, List.cons_append, List.cons.injEq] at h
    have : true ∈ List.replicate (n - 1 - ([] : List Bool).length) false := by
      rw [← h.2]
      simp
    simp [List.mem_replicate] at this
  | a :: p, b :: q, h => by
    simp only [padProgram, List.cons_append, List.cons.injEq, List.length_cons] at h
    have hrec := padProgram_injective (n - 1) p q (by
      simp only [padProgram]
      rw [show n - 1 - 1 - p.length = n - 1 - (p.length + 1) by omega,
        show n - 1 - 1 - q.length = n - 1 - (q.length + 1) by omega]
      exact h.2)
    rw [h.1, hrec]

/-- **Strings without a pattern** (Gilboa, pp. 37-38). In any language, for every length `n` there
is a string of that length whose shortest description has at least `n` bits. -/
theorem claim_5_2_3_random_strings_exist (l : DescriptionLanguage (List Bool)) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ complexity l x := by
  classical
  by_contra hcon
  push Not at hcon
  have hprog : ∀ x : List.Vector Bool n, ∃ p, x.1 ∈ l p ∧ p.length < n := by
    intro x
    have h := hcon x.1 x.2
    have hex : ∃ p, x.1 ∈ l p := by
      by_contra hne
      push Not at hne
      rw [complexity_eq_top_iff.2 hne] at h
      exact not_top_lt h
    obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
    rw [hl] at h
    exact ⟨p, hp, by exact_mod_cast h⟩
  choose q hq hlen using hprog
  let f : List.Vector Bool n → List.Vector Bool n := fun x ↦ ⟨padProgram n (q x), by
    have := hlen x
    simp only [padProgram, List.length_append, List.length_cons, List.length_replicate]
    omega⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : q x = q y := padProgram_injective n _ _ (congrArg Subtype.val hxy)
    refine Subtype.ext (Part.mem_unique (hq x) ?_)
    rw [h1]
    exact hq y
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf
    ⟨List.replicate n false, List.length_replicate⟩
  have h2 : padProgram n (q x) = List.replicate n false := congrArg Subtype.val hx
  have h3 : true ∈ List.replicate n false := by
    rw [← h2]
    simp [padProgram]
  simp [List.mem_replicate] at h3

/-- A programming language in which a program can describe a theory or transform an input, and in
which a program `c` can be joined to an input `p`: whatever theory is described by the output of `c`
on `p` has a description of length at most `|p|` plus a cost that depends on `c` alone. -/
structure ProgrammingLanguage (Θ : Type*) where
  describe : DescriptionLanguage Θ
  run : List Bool → List Bool →. List Bool
  joinCost : List Bool → ℕ
  join : ∀ c p q θ, q ∈ run c p → θ ∈ describe q →
    ∃ r : List Bool, r.length ≤ p.length + joinCost c ∧ θ ∈ describe r

/-- `c` is a compiler from the language `l`, written in the language `l'`: given a program of `l`
that describes a theory, it returns a program of `l'` that describes the same theory. -/
def IsCompiler (l : DescriptionLanguage Θ) (l' : ProgrammingLanguage Θ) (c : List Bool) : Prop :=
  ∀ p θ, θ ∈ l p → ∃ q ∈ l'.run c p, θ ∈ l'.describe q

/-- **The compiler argument** (Gilboa, p. 40), with its implicit hypothesis. If `c` is a compiler
from `l` written in `l'`, the complexity of a theory in `l'` exceeds its complexity in `l` by at
most the cost of joining `c` to a program, whatever the theory. -/
theorem claim_5_2_3_compiler (l : DescriptionLanguage Θ) (l' : ProgrammingLanguage Θ)
    {c : List Bool} (hc : IsCompiler l l' c) (θ : Θ) :
    complexity l'.describe θ ≤ complexity l θ + l'.joinCost c := by
  by_cases hex : ∃ p, θ ∈ l p
  · obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
    obtain ⟨q, hq, hθ⟩ := hc p θ hp
    obtain ⟨r, hr, hθr⟩ := l'.join c p q θ hq hθ
    rw [hl]
    refine (complexity_le_length hθr).trans ?_
    exact_mod_cast hr
  · push Not at hex
    rw [complexity_eq_top_iff.2 hex, top_add]
    exact le_top

/-- The complexities in the two languages differ by at most `c`, for every theory. -/
def ComplexityWithin (l l' : DescriptionLanguage Θ) (c : ℕ) : Prop :=
  ∀ θ, complexity l θ ≤ complexity l' θ + c ∧ complexity l' θ ≤ complexity l θ + c

/-- **Two languages with compilers both ways** (Gilboa, p. 40). Their complexities differ by at most
the larger of the two costs, uniformly over all theories. -/
theorem claim_5_2_3_two_compilers (l l' : ProgrammingLanguage Θ) {c c' : List Bool}
    (hc : IsCompiler l.describe l' c) (hc' : IsCompiler l'.describe l c') :
    ComplexityWithin l.describe l'.describe (max (l'.joinCost c) (l.joinCost c')) := by
  intro θ
  constructor
  · refine (claim_5_2_3_compiler _ l hc' θ).trans ?_
    gcongr
    exact le_max_right _ _
  · refine (claim_5_2_3_compiler _ l' hc θ).trans ?_
    gcongr
    exact le_max_left _ _

/-- **Sufficiently simpler is simpler in both languages** (Gilboa, p. 40). If the complexities in
the two languages differ by at most `c` and `θ` is simpler than `η` by more than `2 c` in the first,
then `θ` is simpler than `η` in the second. -/
theorem claim_5_2_3_sufficiently_simpler {l l' : DescriptionLanguage Θ} {c : ℕ}
    (h : ComplexityWithin l l' c) {θ η : Θ}
    (hlt : complexity l θ + 2 * c < complexity l η) : complexity l' θ < complexity l' η := by
  have h1 : complexity l θ + c + c < complexity l' η + c := by
    calc complexity l θ + c + c = complexity l θ + 2 * c := by rw [add_assoc, two_mul]
      _ < complexity l η := hlt
      _ ≤ complexity l' η + c := (h η).1
  exact (h θ).2.trans_lt (lt_of_add_lt_add_right h1)

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A universal language and the dependence of complexity on the language

Gilboa, Section 5.2.3 (pp. 37-40), for languages whose interpreter is an algorithm (a partial
recursive function, equivalently a Turing machine). This module proves

* a concrete universal language, and the invariance theorem: it is at most a constant worse than
  any other algorithmic language, so any two universal languages differ by at most a constant;
* the order of quantifiers of p. 40: for any finite list of theories there is a universal language
  in which the list is ordered by increasing complexity, so any two theories can be ranked either
  way;
* that the compiler argument fails as printed: two algorithmic languages can translate into each
  other by algorithms and still have complexities whose difference is unbounded;
* upper bounds (a string is described by itself; a computable pattern has a short description
  however long it is continued) and, as an addition, that complexity is not computable.
-/

namespace Gilboa.StatesEvidence

open Nat.Partrec (Code)

variable {ι σ Θ : Type*} [Primcodable ι] [Primcodable σ] [Primcodable Θ]

/-- The universal interpreter. A program is a block of `n` ones, a zero, and a text `p`; it applies
the `n`-th partial recursive function to the text `p` and the input `x`. -/
def universalEval (ι σ : Type*) [Primcodable ι] [Primcodable σ] (w : List Bool) (x : ι) : Part σ :=
  (Code.eval (Denumerable.ofNat Code (w.takeWhile id).length)
    (Encodable.encode ((w.dropWhile id).tail, x))).bind
      fun m ↦ (Encodable.decode (α := σ) m : Part σ)

theorem universalEval_partrec : Partrec₂ (universalEval ι σ) := by
  have h1 : Computable fun a : List Bool × ι ↦
      Denumerable.ofNat Code (a.1.takeWhile id).length :=
    (Computable.ofNat Code).comp
      ((Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)).to_comp.comp Computable.fst)
  have h2 : Computable fun a : List Bool × ι ↦
      Encodable.encode ((a.1.dropWhile id).tail, a.2) :=
    Computable.encode.comp
      (((Primrec.list_tail.comp (Primrec.list_dropWhile Primrec.id)).to_comp.comp
        Computable.fst).pair Computable.snd)
  have h3 : Partrec₂ fun (_ : List Bool × ι) (m : ℕ) ↦
      (Encodable.decode (α := σ) m : Part σ) :=
    (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  exact (Code.eval_part.comp h1 h2).bind h3

/-- The prefix that makes the universal interpreter run the function with code number `n`. -/
def codePrefix (n : ℕ) (p : List Bool) : List Bool := List.replicate n true ++ false :: p

theorem codePrefix_length (n : ℕ) (p : List Bool) :
    (codePrefix n p).length = p.length + (n + 1) := by
  simp [codePrefix]
  omega

theorem codePrefix_takeWhile (n : ℕ) (p : List Bool) :
    ((codePrefix n p).takeWhile id).length = n := by
  induction n with
  | zero => simp [codePrefix]
  | succ n ih =>
    simp [codePrefix, List.replicate_succ]

theorem codePrefix_dropWhile (n : ℕ) (p : List Bool) :
    ((codePrefix n p).dropWhile id).tail = p := by
  induction n with
  | zero => simp [codePrefix]
  | succ n ih =>
    simp [codePrefix, List.replicate_succ]

/-- **Every algorithm has a number** (behind Gilboa, p. 40): the universal interpreter reproduces
any algorithmic interpreter `g`, at the cost of a fixed prefix. -/
theorem universalEval_simulates {g : List Bool → ι →. σ} (hg : Partrec₂ g) :
    ∃ n, ∀ p x, universalEval ι σ (codePrefix n p) x = g p x := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hg
  refine ⟨Encodable.encode c, fun p x ↦ ?_⟩
  rw [universalEval, codePrefix_takeWhile, codePrefix_dropWhile, Denumerable.ofNat_encode, hc]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.bind_map]
  simp

/-- The universal language for theories that can be coded by numbers. -/
def universalLanguage (Θ : Type*) [Primcodable Θ] : DescriptionLanguage Θ :=
  fun w ↦ universalEval Unit Θ w ()

theorem universalLanguage_partrec : Partrec (universalLanguage Θ) :=
  universalEval_partrec.comp Computable.id (Computable.const ())

/-- A language is universal if its interpreter is an algorithm and every other algorithmic language
is at most a constant better. -/
def IsUniversalLanguage (l : DescriptionLanguage Θ) : Prop :=
  Partrec l ∧ ∀ f : DescriptionLanguage Θ, Partrec f →
    ∃ c : ℕ, ∀ θ, complexity l θ ≤ complexity f θ + c

omit [Primcodable Θ] in
theorem complexity_le_add_of_translate {l l' : DescriptionLanguage Θ} {c : ℕ}
    (t : List Bool → List Bool) (hlen : ∀ p, (t p).length ≤ p.length + c)
    (h : ∀ p θ, θ ∈ l p → θ ∈ l' (t p)) (θ : Θ) :
    complexity l' θ ≤ complexity l θ + c := by
  by_cases hex : ∃ p, θ ∈ l p
  · obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
    rw [hl]
    refine (complexity_le_length (h p θ hp)).trans ?_
    exact_mod_cast hlen p
  · push Not at hex
    rw [complexity_eq_top_iff.2 hex, top_add]
    exact le_top

/-- **The invariance theorem** (Gilboa, p. 40, in the form that holds for algorithmic languages).
For every algorithmic language there is a constant `c` such that no theory is more than `c` more
complex in the universal language. -/
theorem claim_5_2_3_invariance : IsUniversalLanguage (universalLanguage Θ) := by
  refine ⟨universalLanguage_partrec, fun f hf ↦ ?_⟩
  obtain ⟨n, hn⟩ := universalEval_simulates (ι := Unit) (g := fun p _ ↦ f p)
    (hf.comp Computable.fst).to₂
  refine ⟨n + 1, complexity_le_add_of_translate (codePrefix n)
    (fun p ↦ (codePrefix_length n p).le) fun p θ hθ ↦ ?_⟩
  rw [universalLanguage, hn]
  exact hθ

/-- **Two universal languages differ by a constant** (Gilboa, p. 40): there is one `c` for all
theories. -/
theorem claim_5_2_3_universal_languages_agree {l l' : DescriptionLanguage Θ}
    (hl : IsUniversalLanguage l) (hl' : IsUniversalLanguage l') :
    ∃ c, ComplexityWithin l l' c := by
  obtain ⟨c, hc⟩ := hl.2 l' hl'.1
  obtain ⟨c', hc'⟩ := hl'.2 l hl.1
  refine ⟨max c c', fun θ ↦ ⟨(hc θ).trans ?_, (hc' θ).trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- The language `l` with a table of short names added: a program of length `j` smaller than the
length of the table names its `j`-th entry; longer programs are read by `l` after a prefix. -/
def tableLanguage (L : List Θ) (l : DescriptionLanguage Θ) : DescriptionLanguage Θ :=
  fun w ↦ (L[w.length]?).elim (l (w.drop L.length)) Part.some

theorem tableLanguage_partrec (L : List Θ) {l : DescriptionLanguage Θ} (hl : Partrec l) :
    Partrec (tableLanguage L l) := by
  have h1 : Computable fun w : List Bool ↦ L[w.length]? :=
    ((Primrec.list_getElem?₁ L).comp Primrec.list_length).to_comp
  have h2 : Partrec fun w : List Bool ↦ l (w.drop L.length) :=
    hl.comp ((Primrec.list_drop.comp (Primrec.const L.length) Primrec.id).to_comp)
  have h3 := Partrec.sumCasesOn_left (f := fun w : List Bool ↦
      (L[w.length]?).elim (Sum.inl ()) (Sum.inr : Θ → Unit ⊕ Θ))
    (g := fun w _ ↦ l (w.drop L.length)) (h := fun _ θ ↦ θ) ?_ (h2.comp Computable.fst).to₂
    Computable.snd.to₂
  · refine h3.of_eq fun w ↦ ?_
    simp only [tableLanguage]
    cases L[w.length]? <;> rfl
  · refine (Computable.option_casesOn h1 (Computable.const (Sum.inl ()))
      (Computable.sumInr.comp Computable.snd).to₂).of_eq fun w ↦ ?_
    cases L[w.length]? <;> rfl

theorem tableLanguage_universal (L : List Θ) {l : DescriptionLanguage Θ}
    (hl : IsUniversalLanguage l) : IsUniversalLanguage (tableLanguage L l) := by
  refine ⟨tableLanguage_partrec L hl.1, fun f hf ↦ ?_⟩
  obtain ⟨c, hc⟩ := hl.2 f hf
  refine ⟨c + L.length, fun θ ↦ ?_⟩
  have h := complexity_le_add_of_translate (l := l) (l' := tableLanguage L l) (c := L.length)
    (fun p ↦ List.replicate L.length false ++ p) (fun p ↦ by simp [add_comm])
    (fun p θ hθ ↦ by simpa [tableLanguage] using hθ) θ
  refine h.trans ?_
  push_cast
  rw [← add_assoc]
  gcongr
  exact hc θ

omit [Primcodable Θ] in
theorem tableLanguage_complexity {L : List Θ} (hL : L.Nodup) (l : DescriptionLanguage Θ) (j : ℕ)
    (hj : j < L.length) : complexity (tableLanguage L l) L[j] = j := by
  refine le_antisymm ?_ (le_complexity fun w hw ↦ ?_)
  · have h : L[j] ∈ tableLanguage L l (List.replicate j false) := by
      simp [tableLanguage, hj]
    simpa using complexity_le_length h
  · by_cases hlt : w.length < L.length
    · simp only [tableLanguage, List.getElem?_eq_getElem hlt, Option.elim_some,
        Part.mem_some_iff] at hw
      have := (hL.getElem_inj_iff).1 hw
      exact_mod_cast this.le
    · exact_mod_cast hj.le.trans (not_lt.1 hlt)

/-- **Any finite ranking can be produced by the choice of language** (Gilboa, p. 40, for any finite
number of theories). For a list of different theories there is a universal language in which their
complexities increase strictly along the list. -/
theorem claim_5_2_3_any_order (L : List Θ) (hL : L.Nodup) :
    ∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧
      ∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
        complexity l L[i] < complexity l L[j] := by
  refine ⟨tableLanguage L (universalLanguage Θ),
    tableLanguage_universal L claim_5_2_3_invariance, fun i j hi hj hij ↦ ?_⟩
  rw [tableLanguage_complexity hL _ i hi, tableLanguage_complexity hL _ j hj]
  exact_mod_cast hij

/-- **The order of quantifiers** (Gilboa, p. 40). Given two different theories there is a universal
language in which the first is simpler, and another in which the second is simpler. -/
theorem claim_5_2_3_either_simpler {θ η : Θ} (h : θ ≠ η) :
    (∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧ complexity l θ < complexity l η) ∧
      ∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧ complexity l η < complexity l θ := by
  have key : ∀ θ η : Θ, θ ≠ η →
      ∃ l : DescriptionLanguage Θ, IsUniversalLanguage l ∧ complexity l θ < complexity l η := by
    intro θ η h
    obtain ⟨l, hl, ho⟩ := claim_5_2_3_any_order [θ, η] (by simpa using h)
    exact ⟨l, hl, ho 0 1 (by simp) (by simp) (by simp)⟩
  exact ⟨key θ η h, key η θ h.symm⟩

/-- The universal language as a programming language in the sense of the compiler argument
(Gilboa, p. 40): a program can be run on an input, and joined to it at a cost that depends on the
program only. -/
theorem claim_5_2_3_universal_programming_language (Θ : Type*) [Primcodable Θ] :
    ∃ l : ProgrammingLanguage Θ, l.describe = universalLanguage Θ ∧
      l.run = universalEval (List Bool) (List Bool) := by
  have h : ∀ c : List Bool, ∃ k : ℕ, ∀ p q θ, q ∈ universalEval (List Bool) (List Bool) c p →
      θ ∈ universalLanguage Θ q →
        ∃ r : List Bool, r.length ≤ p.length + k ∧ θ ∈ universalLanguage Θ r := by
    intro c
    have hf : Partrec fun p : List Bool ↦
        (universalEval (List Bool) (List Bool) c p).bind (universalLanguage Θ) :=
      (universalEval_partrec.comp (Computable.const c) Computable.id).bind
        (universalLanguage_partrec.comp Computable.snd).to₂
    obtain ⟨n, hn⟩ := universalEval_simulates (ι := Unit) (hf.comp Computable.fst).to₂
    refine ⟨n + 1, fun p q θ hq hθ ↦ ⟨codePrefix n p, (codePrefix_length n p).le, ?_⟩⟩
    rw [universalLanguage, hn]
    exact Part.mem_bind hq hθ
  choose k hk using h
  exact ⟨⟨universalLanguage Θ, universalEval (List Bool) (List Bool), k, hk⟩, rfl, rfl⟩

/-- A language with long-winded programs: it ignores the first half of the program. -/
def longWinded (l : DescriptionLanguage Θ) : DescriptionLanguage Θ :=
  fun w ↦ l (w.drop (w.length / 2))

omit [Primcodable Θ] in
theorem longWinded_complexity {l : DescriptionLanguage Θ} {θ : Θ} {n : ℕ}
    (h : (n : ℕ∞) < complexity l θ) : ((2 * n : ℕ) : ℕ∞) < complexity (longWinded l) θ := by
  have hle : ((2 * n + 1 : ℕ) : ℕ∞) ≤ complexity (longWinded l) θ := by
    refine le_complexity fun w hw ↦ ?_
    have h1 := h.trans_le (complexity_le_length hw)
    have h2 : n < (w.drop (w.length / 2)).length := by exact_mod_cast h1
    rw [List.length_drop] at h2
    exact_mod_cast (by omega : 2 * n + 1 ≤ w.length)
  refine lt_of_lt_of_le ?_ hle
  exact_mod_cast Nat.lt_succ_self _

/-- **The compiler argument fails as printed** (Gilboa, p. 40). There are two algorithmic languages
for strings, each with a computable translation of its programs into equivalent programs of the
other, for which no constant bounds the difference of the complexities. What is missing is that
a program can be joined to a compiler at a cost that does not depend on the program. -/
theorem claim_5_2_3_compiler_printed_false :
    ∃ l l' : DescriptionLanguage (List Bool), Partrec l ∧ Partrec l' ∧
      (∃ t : List Bool → List Bool, Computable t ∧ ∀ p, l' (t p) = l p) ∧
      (∃ t : List Bool → List Bool, Computable t ∧ ∀ p, l (t p) = l' p) ∧
      ¬ ∃ c : ℕ, ∀ θ, complexity l' θ ≤ complexity l θ + c := by
  have hhalf : Computable fun w : List Bool ↦ w.drop (w.length / 2) :=
    (Primrec.list_drop.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
      Primrec.id).to_comp
  refine ⟨Part.some, longWinded Part.some, Partrec.some, Partrec.some.comp hhalf,
    ⟨fun p ↦ p ++ p, Computable.list_append.comp Computable.id Computable.id, fun p ↦ ?_⟩,
    ⟨_, hhalf, fun p ↦ rfl⟩, ?_⟩
  · have h : (p ++ p).length / 2 = p.length := by
      rw [List.length_append]
      omega
    change Part.some ((p ++ p).drop ((p ++ p).length / 2)) = Part.some p
    rw [h, List.drop_left]
  · rintro ⟨c, hc⟩
    have hid : ∀ x : List Bool, complexity Part.some x = x.length := by
      intro x
      refine le_antisymm (complexity_le_length (Part.mem_some x)) (le_complexity fun w hw ↦ ?_)
      rw [Part.mem_some_iff.1 hw]
    have h1 := hc (List.replicate (c + 2) false)
    have h2 := longWinded_complexity (l := Part.some) (θ := List.replicate (c + 2) false)
      (n := c + 1) (by rw [hid, List.length_replicate]; exact_mod_cast Nat.lt_succ_self _)
    rw [hid, List.length_replicate] at h1
    have h3 : 2 * (c + 1) < c + 2 + c := by exact_mod_cast h2.trans_le h1
    omega

/-- **The silly machine** (Gilboa, p. 37). A string can always be described by writing it out: its
complexity in a universal language is at most its length plus a constant. -/
theorem claim_5_2_3_write_it_out {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) : ∃ c : ℕ, ∀ x, complexity l x ≤ x.length + c := by
  obtain ⟨c, hc⟩ := hl.2 Part.some Partrec.some
  refine ⟨c, fun x ↦ (hc x).trans ?_⟩
  gcongr
  exact complexity_le_length (Part.mem_some x)

/-- The number written in binary, last digit first, by a string. -/
def binaryNumber (w : List Bool) : ℕ := w.foldr (fun b a ↦ 2 * a + cond b 1 0) 0

theorem binaryNumber_primrec : Primrec binaryNumber :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))).to₂

theorem binaryNumber_surjective (n : ℕ) :
    ∃ w, binaryNumber w = n ∧ w.length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · exact ⟨[], rfl, by simp⟩
      · exact ⟨[true], rfl, by simp⟩
    · obtain ⟨w, hw, hl⟩ := ih (n / 2) (by omega)
      refine ⟨decide (n % 2 = 1) :: w, ?_, ?_⟩
      · have : binaryNumber (decide (n % 2 = 1) :: w) =
            2 * binaryNumber w + cond (decide (n % 2 = 1)) 1 0 := rfl
        rw [this, hw]
        rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega
      · rw [Nat.log_of_one_lt_of_le (by norm_num) h, List.length_cons]
        omega

/-- The first `n` terms of a sequence of bits, as a string. -/
def sequencePrefix (s : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map s

theorem sequencePrefix_computable {s : ℕ → Bool} (hs : Computable s) :
    Computable (sequencePrefix s) := by
  have h : Computable fun n : ℕ ↦
      (Nat.rec [] (fun k r ↦ r ++ [s k]) n : List Bool) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hs.comp (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [sequencePrefix, List.range_succ, List.map_append] at ih ⊢; rw [ih]; rfl

/-- A computable family of strings indexed by numbers has logarithmic complexity. -/
theorem complexity_computable_family {l : DescriptionLanguage Θ} (hl : IsUniversalLanguage l)
    {f : ℕ →. Θ} (hf : Partrec f) :
    ∃ c : ℕ, ∀ n, ∀ θ ∈ f n, complexity l θ ≤ (Nat.log 2 n + c : ℕ) := by
  obtain ⟨c, hc⟩ := hl.2 (fun w ↦ f (binaryNumber w)) (hf.comp binaryNumber_primrec.to_comp)
  refine ⟨1 + c, fun n θ hθ ↦ (hc θ).trans ?_⟩
  obtain ⟨w, rfl, hw⟩ := binaryNumber_surjective n
  calc _ ≤ (w.length : ℕ∞) + c := by
        gcongr
        exact complexity_le_length (l := fun w ↦ f (binaryNumber w)) hθ
    _ ≤ _ := by exact_mod_cast (by omega : w.length + c ≤ Nat.log 2 (binaryNumber w) + (1 + c))

/-- **Any algorithmic pattern has a short description** (Gilboa, p. 38). For a computable sequence
of bits, the string of its first `n` terms has complexity at most `log₂ n` plus a constant, however
far the sequence is continued. -/
theorem claim_5_2_3_patterns_are_simple {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) {s : ℕ → Bool} (hs : Computable s) :
    ∃ c : ℕ, ∀ n, complexity l (sequencePrefix s n) ≤ (Nat.log 2 n + c : ℕ) := by
  obtain ⟨c, hc⟩ := complexity_computable_family hl
    (f := fun n ↦ Part.some (sequencePrefix s n)) (sequencePrefix_computable hs).partrec
  exact ⟨c, fun n ↦ hc n _ (Part.mem_some _)⟩

/-- The language for infinite sequences given by an interpreter: a program describes the sequence
`f` if it computes `f n` from every `n`. -/
def sequenceLanguage (g : List Bool → ℕ →. Bool) : DescriptionLanguage (ℕ → Bool) :=
  fun w ↦ ⟨∀ n, (g w n).Dom, fun h n ↦ (g w n).get (h n)⟩

theorem mem_sequenceLanguage {g : List Bool → ℕ →. Bool} {w : List Bool} {f : ℕ → Bool} :
    f ∈ sequenceLanguage g w ↔ ∀ n, f n ∈ g w n := by
  constructor
  · rintro ⟨h, rfl⟩ n
    exact Part.get_mem (h n)
  · intro h
    exact ⟨fun n ↦ Part.dom_iff_mem.2 ⟨_, h n⟩, funext fun n ↦ Part.get_eq_of_mem (h n) _⟩

/-- **Theories about an infinite sequence** (Gilboa, pp. 38, 40). Every computable infinite sequence
has a finite program in the universal language for sequences, and no algorithmic language is more
than a constant better. -/
theorem claim_5_2_3_infinite_sequences :
    (∀ f : ℕ → Bool, Computable f → complexity (sequenceLanguage (universalEval ℕ Bool)) f ≠ ⊤) ∧
      ∀ g : List Bool → ℕ →. Bool, Partrec₂ g → ∃ c : ℕ, ∀ f,
        complexity (sequenceLanguage (universalEval ℕ Bool)) f ≤
          complexity (sequenceLanguage g) f + c := by
  have h2 : ∀ g : List Bool → ℕ →. Bool, Partrec₂ g → ∃ c : ℕ, ∀ f,
      complexity (sequenceLanguage (universalEval ℕ Bool)) f ≤
        complexity (sequenceLanguage g) f + c := by
    intro g hg
    obtain ⟨n, hn⟩ := universalEval_simulates hg
    refine ⟨n + 1, fun f ↦ ?_⟩
    by_cases hex : ∃ p, f ∈ sequenceLanguage g p
    · obtain ⟨p, hp, hl⟩ := claim_5_2_3_shortest_program hex
      rw [hl]
      have h : f ∈ sequenceLanguage (universalEval ℕ Bool) (codePrefix n p) := by
        refine mem_sequenceLanguage.2 fun k ↦ ?_
        rw [hn]
        exact mem_sequenceLanguage.1 hp k
      refine (complexity_le_length h).trans ?_
      rw [codePrefix_length]
      exact_mod_cast le_rfl
    · push Not at hex
      rw [complexity_eq_top_iff.2 hex, top_add]
      exact le_top
  refine ⟨fun f hf htop ↦ ?_, h2⟩
  obtain ⟨c, hc⟩ := h2 (fun _ n ↦ Part.some (f n)) (hf.comp Computable.snd).partrec.to₂
  have h3 : complexity (sequenceLanguage fun _ n ↦ Part.some (f n)) f ≤ 0 := by
    have : f ∈ sequenceLanguage (fun _ n ↦ Part.some (f n)) [] :=
      mem_sequenceLanguage.2 fun n ↦ Part.mem_some _
    simpa using complexity_le_length this
  have h4 := (hc f).trans (add_le_add_left h3 (c : ℕ∞))
  rw [htop, zero_add] at h4
  exact ENat.natCast_ne_top _ (top_le_iff.1 h4)

/-- **Complexity is not computable** (an addition to Gilboa, pp. 37-40). For no universal language
is there an algorithm that returns the complexity of every string. -/
theorem claim_5_2_3_not_computable {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) :
    ¬ ∃ k : List Bool → ℕ, Computable k ∧ ∀ x, complexity l x = k x := by
  rintro ⟨k, hk, hkl⟩
  let test : ℕ → ℕ → Bool := fun m i ↦
    ((Encodable.decode (α := List Bool) i).map fun x ↦ decide (m ≤ k x)).getD false
  have htest : Computable₂ test := by
    refine Computable.option_getD ?_ (Computable.const false)
    refine Computable.option_map (Computable.decode.comp Computable.snd) ?_
    exact (Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp Computable.fst)
      (hk.comp Computable.snd)).to₂
  let f : ℕ →. List Bool := fun m ↦
    (Nat.rfind fun i ↦ Part.some (test m i)).bind fun i ↦
      (Encodable.decode (α := List Bool) i : Part (List Bool))
  have hf : Partrec f := by
    refine Partrec.bind (Partrec.rfind htest.partrec₂) ?_
    exact (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  have hfm : ∀ m, ∃ x ∈ f m, m ≤ k x := by
    intro m
    obtain ⟨x, -, hx⟩ := claim_5_2_3_random_strings_exist l m
    rw [hkl] at hx
    have hx' : m ≤ k x := by exact_mod_cast hx
    have htx : test m (Encodable.encode x) = true := by simp [test, hx']
    obtain ⟨i, hi, -⟩ := Nat.rfind_min' (p := test m) htx
    have hti : test m i = true := by simpa using Nat.rfind_spec hi
    cases hd : Encodable.decode (α := List Bool) i with
    | none => simp [test, hd] at hti
    | some y =>
      refine ⟨y, Part.mem_bind hi (by simp [hd]), ?_⟩
      simpa [test, hd] using hti
  obtain ⟨c, hc⟩ := complexity_computable_family hl hf
  obtain ⟨x, hx, hle⟩ := hfm (2 ^ (c + 1))
  have h1 := hc _ x hx
  rw [hkl, Nat.log_pow (by norm_num)] at h1
  have h2 : k x ≤ c + 1 + c := by exact_mod_cast h1
  have h3 : c < 2 ^ c := Nat.lt_two_pow_self
  rw [pow_succ] at hle
  omega

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Patterns, finite automata and programs

Gilboa, pp. 37-38 and 42. The text compares the sequences `000...`, `010101...`,
`01001100011100001111...` and the sequence that marks the prime numbers. This module proves that the
sequences generated by a finite automaton are exactly the eventually periodic ones, that the third
sequence is not of this kind, and that all four are described by short programs.
-/

namespace Gilboa.StatesEvidence

/-- A sequence of bits is generated by a finite automaton: there are finitely many states, each
state writes a digit and passes to a next state (Gilboa, footnote 14, p. 37, without input). -/
def GeneratedByAutomaton (s : ℕ → Bool) : Prop :=
  ∃ (N : ℕ) (step : Fin N → Fin N) (start : Fin N) (out : Fin N → Bool),
    ∀ n, s n = out (step^[n] start)

/-- The sequence repeats itself with period `q` from the position `N` on. -/
def EventuallyPeriodic (s : ℕ → Bool) : Prop := ∃ N q, 0 < q ∧ ∀ n, N ≤ n → s (n + q) = s n

/-- **What finite automata can generate** (behind Gilboa, p. 37): exactly the eventually periodic
sequences. -/
theorem claim_5_2_3_automaton_iff_periodic (s : ℕ → Bool) :
    GeneratedByAutomaton s ↔ EventuallyPeriodic s := by
  constructor
  · rintro ⟨N, step, start, out, h⟩
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ step^[n] start
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    refine ⟨i, j - i, by omega, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h, h, show i + m + (j - i) = m + j by omega, add_comm i m, Function.iterate_add_apply,
      Function.iterate_add_apply]
    exact congrArg (fun x ↦ out (step^[m] x)) hij.symm
  · rintro ⟨N, q, hq, h⟩
    let step : Fin (N + q) → Fin (N + q) := fun x ↦
      if hx : (x : ℕ) + 1 < N + q then ⟨x + 1, hx⟩ else ⟨N, by omega⟩
    have hper : ∀ k m, N ≤ k → s (k + m * q) = s k := by
      intro k m hk
      induction m with
      | zero => simp
      | succ m ih => rw [show k + (m + 1) * q = k + m * q + q by ring, h _ (by omega), ih]
    refine ⟨N + q, step, ⟨0, by omega⟩, fun x ↦ s x, fun n ↦ ?_⟩
    have key : ∃ m, n = (step^[n] ⟨0, by omega⟩ : Fin (N + q)) + m * q ∧
        (0 < m → N ≤ (step^[n] ⟨0, by omega⟩ : Fin (N + q))) := by
      induction n with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ n ih =>
        obtain ⟨m, hm, hN⟩ := ih
        rw [Function.iterate_succ_apply']
        set x := step^[n] ⟨0, by omega⟩ with hxdef
        by_cases hx : (x : ℕ) + 1 < N + q
        · refine ⟨m, ?_, fun hm0 ↦ ?_⟩
          · simp only [step, hx, dite_true]
            omega
          · have := hN hm0
            simp only [step, hx, dite_true]
            omega
        · have hx2 := x.2
          refine ⟨m + 1, ?_, fun _ ↦ ?_⟩
          · simp only [step, hx, dite_false]
            rw [add_mul, one_mul]
            omega
          · simp only [step, hx, dite_false]
            exact le_rfl
    obtain ⟨m, hm, hN⟩ := key
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [zero_mul, add_zero] at hm
      exact congrArg s hm
    · conv_lhs => rw [hm]
      exact hper _ m (hN hm0)

/-- The sequence `010101...`. -/
def alternating (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The sequence `01 0011 000111 ...`: for each `k ≥ 1` in turn, `k` zeros and then `k` ones. The
ones of the `k`-th round are in the positions from `k²` to `k² + k - 1`, counted from zero. -/
def growingBlocks (n : ℕ) : Bool := decide (∃ k < n + 1, k * k ≤ n ∧ n < k * k + k)

/-- The sequence with a one in entry `i` exactly when `i` is prime, for `i = 1, 2, ...`. -/
def primeSequence (n : ℕ) : Bool := decide (Nat.Prime (n + 1))

/-- **The sequences printed in the text** (Gilboa, pp. 37-38): `010101`, `01001100011100001111` and
`0110101000101000101000`. -/
theorem claim_5_2_3_printed_prefixes :
    sequencePrefix alternating 6 = [false, true, false, true, false, true] ∧
      sequencePrefix growingBlocks 20 = [false, true, false, false, true, true, false, false,
        false, true, true, true, false, false, false, false, true, true, true, true] ∧
      sequencePrefix primeSequence 22 = [false, true, true, false, true, false, true, false,
        false, false, true, false, true, false, false, false, true, false, true, false, false,
        false] := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [sequencePrefix, primeSequence, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil]
  norm_num

/-- **A simple pattern** (Gilboa, p. 37): `000...` and `010101...` are generated by finite
automata. -/
theorem claim_5_2_3_simple_patterns_automata :
    GeneratedByAutomaton (fun _ ↦ false) ∧ GeneratedByAutomaton alternating := by
  constructor
  · exact (claim_5_2_3_automaton_iff_periodic _).2 ⟨0, 1, one_pos, fun _ _ ↦ rfl⟩
  · refine (claim_5_2_3_automaton_iff_periodic _).2 ⟨0, 2, two_pos, fun n _ ↦ ?_⟩
    simp [alternating]

/-- **A pattern beyond finite automata** (Gilboa, p. 37): no finite automaton generates
`01001100011100001111...`. -/
theorem claim_5_2_3_blocks_not_automaton : ¬ GeneratedByAutomaton growingBlocks := by
  rw [claim_5_2_3_automaton_iff_periodic]
  rintro ⟨N, q, hq, h⟩
  have h1 := h ((N + q) * (N + q) + (N + q) - 1) (by
    have := Nat.le_mul_self (N + q)
    omega)
  set k := N + q with hk
  have hk0 : 0 < k := by omega
  have htrue : growingBlocks (k * k + k - 1) = true := by
    simp only [growingBlocks, decide_eq_true_eq]
    refine ⟨k, ?_, by omega, by omega⟩
    have := Nat.le_mul_self k
    omega
  have hfalse : growingBlocks (k * k + k - 1 + q) = false := by
    simp only [growingBlocks, decide_eq_false_iff_not]
    rintro ⟨j, -, hj1, hj2⟩
    rcases Nat.lt_or_ge k j with hj | hj
    · have : (k + 1) * (k + 1) ≤ j * j := Nat.mul_self_le_mul_self hj
      have h3 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
      omega
    · have : j * j ≤ k * k := Nat.mul_self_le_mul_self hj
      omega
  rw [htrue, hfalse] at h1
  exact Bool.false_ne_true h1

theorem alternating_computable : Computable alternating :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 1)).to_comp

theorem growingBlocks_computable : Computable growingBlocks := by
  have hsq : Primrec fun p : ℕ × ℕ ↦ p.1 * p.1 := Primrec.nat_mul.comp Primrec.fst Primrec.fst
  have hR : PrimrecRel fun k n : ℕ ↦ k * k ≤ n ∧ n < k * k + k :=
    (Primrec.nat_le.comp hsq Primrec.snd).and
      (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_add.comp hsq Primrec.fst))
  have h := hR.exists_lt.comp Primrec.succ Primrec.id
  exact h.decide.to_comp.of_eq fun n ↦ by simp [growingBlocks]

theorem primeSequence_computable : Computable primeSequence := by
  have hR : PrimrecRel fun m n : ℕ ↦ m < 2 ∨ ¬ n % m = 0 :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.const 2)).or
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not
  have h : PrimrecPred fun n : ℕ ↦ 2 ≤ n + 1 ∧ ∀ m < n + 1, m < 2 ∨ ¬ (n + 1) % m = 0 :=
    (Primrec.nat_le.comp (Primrec.const 2) Primrec.succ).and
      (hR.forall_lt.comp Primrec.succ Primrec.succ)
  refine h.decide.to_comp.of_eq fun n ↦ ?_
  simp only [primeSequence, decide_eq_decide, Nat.prime_def_lt']
  refine and_congr_right fun _ ↦ forall_congr' fun m ↦ ?_
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h1 h2 h3
    exact (h1 h3).resolve_left (by omega)
  · intro h1 h2
    by_cases h3 : m < 2
    · exact Or.inl h3
    · exact Or.inr (h1 (by omega) h2)

/-- **Short programs** (Gilboa, p. 38). For `000...`, `010101...`, `010011000111...` and the
sequence of primes, the first `n` terms have complexity at most `log₂ n` plus a constant in every
universal language, and the infinite sequences themselves have finite programs. -/
theorem claim_5_2_3_short_programs {l : DescriptionLanguage (List Bool)}
    (hl : IsUniversalLanguage l) :
    ∀ s ∈ ({fun _ ↦ false, alternating, growingBlocks, primeSequence} : Set (ℕ → Bool)),
      (∃ c : ℕ, ∀ n, complexity l (sequencePrefix s n) ≤ (Nat.log 2 n + c : ℕ)) ∧
        complexity (sequenceLanguage (universalEval ℕ Bool)) s ≠ ⊤ := by
  have key : ∀ s : ℕ → Bool, Computable s →
      (∃ c : ℕ, ∀ n, complexity l (sequencePrefix s n) ≤ (Nat.log 2 n + c : ℕ)) ∧
        complexity (sequenceLanguage (universalEval ℕ Bool)) s ≠ ⊤ := fun s hs ↦
    ⟨claim_5_2_3_patterns_are_simple hl hs, claim_5_2_3_infinite_sequences.1 s hs⟩
  rintro s (rfl | rfl | rfl | rfl)
  · exact key _ (Computable.const false)
  · exact key _ alternating_computable
  · exact key _ growingBlocks_computable
  · exact key _ primeSequence_computable

/-- **Two natural continuations of `01`** (Gilboa, p. 42): `0111...` and `0101...` both start with
`01`, both are generated by finite automata, and they differ. -/
theorem claim_5_2_4_two_continuations :
    ∃ s t : ℕ → Bool, sequencePrefix s 2 = [false, true] ∧ sequencePrefix t 2 = [false, true] ∧
      GeneratedByAutomaton s ∧ GeneratedByAutomaton t ∧ s ≠ t := by
  refine ⟨fun n ↦ decide (n ≠ 0), alternating, by decide, by decide, ?_,
    claim_5_2_3_simple_patterns_automata.2, ?_⟩
  · refine (claim_5_2_3_automaton_iff_periodic _).2 ⟨1, 1, one_pos, fun n hn ↦ ?_⟩
    have : n ≠ 0 := by omega
    simp [this]
  · intro h
    simpa [alternating] using congrFun h 2

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Grue and bleen

Gilboa, Sections 5.2.2 and 5.2.4 (pp. 34-36, 40-47). A theory is a function from periods to
`{0, 1}`. Green is constantly one and blue constantly zero; grue is green up to `T` and blue
afterwards, and bleen the reverse. This module proves

* that data up to `T` fit a continuum of theories, some of which disagree with a given one in every
  later period;
* formulas (5) and (6), and the symmetry that makes them equally complex when only functions have
  names;
* that names for the two values, even as variables, break the symmetry;
* that in every fixed language grue is more complex than green once `T` is large (footnote 19),
  while for each `T` there is a universal language in which grue is the simpler of the two.
-/

namespace Gilboa.StatesEvidence

/-- The theory "green whenever tested" (Gilboa, (1)). -/
def green : ℕ → Bool := fun _ ↦ true

/-- The theory "blue whenever tested" (Gilboa, (3)). -/
def blue : ℕ → Bool := fun _ ↦ false

/-- The theory "grue whenever tested" (Gilboa, (2)). -/
def grue (T : ℕ) : ℕ → Bool := fun i ↦ if i ≤ T then true else false

/-- The theory "bleen whenever tested" (Gilboa, (4)). -/
def bleen (T : ℕ) : ℕ → Bool := fun i ↦ if i ≤ T then false else true

/-- The theory that follows `f` up to period `T` and `g` afterwards. -/
def spliceAt {α : Type*} (T : ℕ) (f g : ℕ → α) : ℕ → α := fun i ↦ if i ≤ T then f i else g i

/-- Goodman's change of vocabulary: exchange the two colours after period `T`. -/
def recolour (T : ℕ) (f : ℕ → Bool) : ℕ → Bool := fun i ↦ if i ≤ T then f i else !f i

/-- **No logical justification of induction** (Gilboa, pp. 33, 41, problem (i)). Whatever has been
observed up to `T`, and whatever theory `f` fits it, there is a course of events with the same past
in which `f` is wrong in every later period. -/
theorem claim_5_2_4_no_justification (T : ℕ) (x f : ℕ → Bool) (hf : ∀ i ≤ T, f i = x i) :
    ∃ y : ℕ → Bool, (∀ i ≤ T, y i = x i) ∧ ∀ i, T < i → y i ≠ f i := by
  refine ⟨recolour T f, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [recolour, hi, hf i hi]
  · simp [recolour, not_le.2 hi]

/-- **Many ways to generalize** (Gilboa, p. 41, problem (ii)): the theories that fit the
observations up to `T` form a continuum. -/
theorem claim_5_2_4_continuum_of_theories (T : ℕ) (x : ℕ → Bool) :
    Cardinal.mk {f : ℕ → Bool | ∀ i ≤ T, f i = x i} = Cardinal.continuum := by
  have h : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq h) ?_
  rw [← h]
  refine Cardinal.mk_le_of_injective (f := fun g : ℕ → Bool ↦
    (⟨fun i ↦ if i ≤ T then x i else g (i - (T + 1)), fun i hi ↦ by simp [hi]⟩ :
      {f : ℕ → Bool | ∀ i ≤ T, f i = x i})) fun g g' hg ↦ funext fun n ↦ ?_
  have h1 := congrFun (congrArg Subtype.val hg) (n + (T + 1))
  have h2 : ¬ n + (T + 1) ≤ T := by omega
  simpa [h2] using h1

/-- **Green and grue fit the same data** (Gilboa, p. 35): they agree up to `T` and disagree in every
later period. -/
theorem claim_5_2_2_same_data (T i : ℕ) :
    (i ≤ T → grue T i = green i ∧ bleen T i = blue i) ∧
      (T < i → grue T i ≠ green i ∧ bleen T i ≠ blue i) := by
  constructor
  · intro h
    simp [grue, green, bleen, blue, h]
  · intro h
    simp [grue, green, bleen, blue, not_le.2 h]

/-- **Formula (5)** (Gilboa, p. 44): grue and bleen in terms of green and blue. -/
theorem formula_5 (T : ℕ) :
    grue T = spliceAt T green blue ∧ bleen T = spliceAt T blue green := ⟨rfl, rfl⟩

/-- **Formula (6)** (Gilboa, p. 44): green and blue in terms of grue and bleen. -/
theorem formula_6 (T : ℕ) :
    green = spliceAt T (grue T) (bleen T) ∧ blue = spliceAt T (bleen T) (grue T) := by
  constructor <;> funext i <;> by_cases h : i ≤ T <;> simp [green, blue, grue, bleen, spliceAt, h]

/-- **The change of vocabulary** (Gilboa, p. 44). Exchanging the colours after `T` is its own
inverse, takes green to grue and blue to bleen, and respects definitions by cases at `T`. So it
turns formula (5) into formula (6). -/
theorem claim_5_2_4_symmetry (T : ℕ) :
    (∀ f, recolour T (recolour T f) = f) ∧ recolour T green = grue T ∧
      recolour T blue = bleen T ∧
      ∀ f g, recolour T (spliceAt T f g) = spliceAt T (recolour T f) (recolour T g) := by
  refine ⟨fun f ↦ ?_, ?_, ?_, fun f g ↦ ?_⟩ <;> funext i <;> by_cases h : i ≤ T <;>
    simp [recolour, green, grue, blue, bleen, spliceAt, h]

/-- **Formulas (5) and (6) are equally complex** (Gilboa, p. 44). Take a language whose programs may
use two names for functions, and whose interpretation commutes with the change of vocabulary. Then
grue is as complex in terms of green and blue as green is in terms of grue and bleen, and green in
terms of green and blue is as complex as grue in terms of grue and bleen. -/
theorem claim_5_2_4_equally_complex (T : ℕ)
    (l : (Bool → ℕ → Bool) → DescriptionLanguage (ℕ → Bool))
    (hl : ∀ names p f, f ∈ l names p → recolour T f ∈ l (fun b ↦ recolour T (names b)) p) :
    complexity (l fun b ↦ cond b green blue) (grue T) =
        complexity (l fun b ↦ cond b (grue T) (bleen T)) green ∧
      complexity (l fun b ↦ cond b green blue) green =
        complexity (l fun b ↦ cond b (grue T) (bleen T)) (grue T) := by
  obtain ⟨hinv, hg, hb, -⟩ := claim_5_2_4_symmetry T
  have hg' : recolour T (grue T) = green := by rw [← hg, hinv]
  have hb' : recolour T (bleen T) = blue := by rw [← hb, hinv]
  have h1 : (fun b ↦ recolour T (cond b green blue)) = fun b ↦ cond b (grue T) (bleen T) := by
    funext b
    cases b <;> simp [hg, hb]
  have h2 : (fun b ↦ recolour T (cond b (grue T) (bleen T))) = fun b ↦ cond b green blue := by
    funext b
    cases b <;> simp [hg', hb']
  have key : ∀ f, complexity (l fun b ↦ cond b green blue) f =
      complexity (l fun b ↦ cond b (grue T) (bleen T)) (recolour T f) := by
    intro f
    refine le_antisymm (le_complexity fun p hp ↦ ?_) (le_complexity fun p hp ↦ ?_)
    · have := hl _ _ _ hp
      rw [h2, hinv] at this
      exact complexity_le_length this
    · have := hl _ _ _ hp
      rw [h1] at this
      exact complexity_le_length this
  constructor
  · rw [key, hg']
  · rw [key, hg]

/-- A small language with names for two functions only: the program `[b]` is the function named `b`,
and `[b, c]` is "`b` up to `T` and `c` afterwards". -/
def twoNameLanguage (T : ℕ) (names : Bool → ℕ → Bool) : DescriptionLanguage (ℕ → Bool)
  | [b] => Part.some (names b)
  | [b, c] => Part.some (spliceAt T (names b) (names c))
  | _ => Part.none

/-- The small language satisfies the hypothesis of `claim_5_2_4_equally_complex`. -/
theorem twoNameLanguage_equivariant (T : ℕ) (names : Bool → ℕ → Bool) (p : List Bool)
    (f : ℕ → Bool) (hf : f ∈ twoNameLanguage T names p) :
    recolour T f ∈ twoNameLanguage T (fun b ↦ recolour T (names b)) p := by
  match p, hf with
  | [b], hf =>
    rw [Part.mem_some_iff.1 hf]
    exact Part.mem_some _
  | [b, c], hf =>
    rw [Part.mem_some_iff.1 hf, (claim_5_2_4_symmetry T).2.2.2]
    exact Part.mem_some _

theorem twoNameLanguage_complexity (T : ℕ) {f g : ℕ → Bool} (hne : spliceAt T f g ≠ f)
    (hne' : spliceAt T f g ≠ g) :
    complexity (twoNameLanguage T fun b ↦ cond b f g) f = 1 ∧
      complexity (twoNameLanguage T fun b ↦ cond b f g) (spliceAt T f g) = 2 := by
  constructor
  · refine le_antisymm (complexity_le_length (p := [true]) (Part.mem_some _)) ?_
    refine le_complexity fun p hp ↦ ?_
    match p, hp with
    | b :: p, _ => simp
  · refine le_antisymm (complexity_le_length (p := [true, false]) (Part.mem_some _)) ?_
    refine le_complexity fun p hp ↦ ?_
    match p, hp with
    | [true], hp => exact absurd (Part.mem_some_iff.1 hp) hne
    | [false], hp => exact absurd (Part.mem_some_iff.1 hp) hne'
    | b :: c :: p, _ =>
      simp only [List.length_cons]
      exact_mod_cast (by omega : 2 ≤ p.length + 1 + 1)

/-- **The choice of primitives decides** (Gilboa, pp. 35, 43-44). In the small language with names
for green and blue, green is simpler than grue; with names for grue and bleen, grue is simpler than
green, by the same numbers. -/
theorem claim_5_2_2_primitives (T : ℕ) :
    (complexity (twoNameLanguage T fun b ↦ cond b green blue) green = 1 ∧
      complexity (twoNameLanguage T fun b ↦ cond b green blue) (grue T) = 2) ∧
      complexity (twoNameLanguage T fun b ↦ cond b (grue T) (bleen T)) (grue T) = 1 ∧
      complexity (twoNameLanguage T fun b ↦ cond b (grue T) (bleen T)) green = 2 := by
  have h := twoNameLanguage_complexity T (f := green) (g := blue)
    (fun h ↦ by simpa [spliceAt, green, blue] using congrFun h (T + 1))
    (fun h ↦ by simpa [spliceAt, green, blue] using congrFun h 0)
  have h' := claim_5_2_4_equally_complex T (twoNameLanguage T) (twoNameLanguage_equivariant T)
  exact ⟨h, by rw [← h'.2]; exact h.1, by rw [← h'.1]; exact h.2⟩

/-- **Values defined by variables** (Gilboa, p. 45). If a language contains grue and may refer to
its first value, it has names for both values: with `x = f(1)` and `y = 1 - f(1)`, green is
constantly `x`, and grue is `x` up to `T` and `y` afterwards. The same holds if it contains green
instead. -/
theorem claim_5_2_4_values_by_variables {T : ℕ} (hT : 1 ≤ T) :
    ((grue T 1 = true ∧ (!grue T 1) = false) ∧ (green = fun _ ↦ grue T 1) ∧
      grue T = spliceAt T (fun _ ↦ grue T 1) fun _ ↦ !grue T 1) ∧
      ((green = fun _ ↦ green 1) ∧ grue T = spliceAt T (fun _ ↦ green 1) fun _ ↦ !green 1) := by
  have h : grue T 1 = true := by simp [grue, hT]
  refine ⟨⟨by simp [h], ?_, ?_⟩, rfl, rfl⟩
  · rw [h]
    rfl
  · rw [h]
    rfl

theorem grue_injective : Function.Injective grue := by
  intro S T h
  by_contra hne
  wlog hlt : S < T generalizing S T
  · exact this h.symm (Ne.symm hne) (by omega)
  have := congrFun h T
  simp [grue, not_le.2 hlt] at this

/-- **Grue is more complex than green for large `T`** (Gilboa, footnote 19, p. 43). In every
language that can describe green at all there is a `T₀` such that grue is more complex than green
for every `T ≥ T₀`. The language is fixed before `T`. -/
theorem claim_5_2_4_grue_more_complex (l : DescriptionLanguage (ℕ → Bool))
    (hgreen : complexity l green ≠ ⊤) :
    ∃ T₀, ∀ T ≥ T₀, complexity l green < complexity l (grue T) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hgreen
  obtain ⟨N, hN⟩ := complexity_eventually_gt l grue_injective n
  refine ⟨N, fun T hT ↦ ?_⟩
  rw [← hn]
  exact hN T hT

/-- Footnote 19 (Gilboa, p. 43) for the universal language for sequences, in which green has a
finite description. -/
theorem claim_5_2_4_grue_more_complex_universal :
    ∃ T₀, ∀ T ≥ T₀, complexity (sequenceLanguage (universalEval ℕ Bool)) green <
      complexity (sequenceLanguage (universalEval ℕ Bool)) (grue T) :=
  claim_5_2_4_grue_more_complex _
    (claim_5_2_3_infinite_sequences.1 _ (Computable.const true))

/-- **For a given `T` a language can favour grue** (Gilboa, pp. 35, 40, 45). For every `T` there is
an algorithmic language for sequences that is at most a constant worse than any other, and in
which grue is simpler than green. -/
theorem claim_5_2_4_language_favouring_grue (T : ℕ) :
    ∃ g : List Bool → ℕ →. Bool, Partrec₂ g ∧
      (∀ g' : List Bool → ℕ →. Bool, Partrec₂ g' → ∃ c : ℕ, ∀ f,
        complexity (sequenceLanguage g) f ≤ complexity (sequenceLanguage g') f + c) ∧
      complexity (sequenceLanguage g) (grue T) < complexity (sequenceLanguage g) green := by
  let g : List Bool → ℕ →. Bool := fun w n ↦
    Nat.casesOn w.length (Part.some (decide (n ≤ T))) fun _ ↦ universalEval ℕ Bool w.tail n
  have hg : Partrec₂ g := by
    have h1 : Computable fun a : List Bool × ℕ ↦ a.1.length :=
      (Primrec.list_length.comp Primrec.fst).to_comp
    have h2 : Computable fun a : List Bool × ℕ ↦ decide (a.2 ≤ T) :=
      (Primrec.nat_le.decide.comp Primrec.snd (Primrec.const T)).to_comp
    have h3 : Partrec₂ fun (a : List Bool × ℕ) (_ : ℕ) ↦ universalEval ℕ Bool a.1.tail a.2 :=
      (universalEval_partrec.comp ((Primrec.list_tail.comp Primrec.fst).to_comp.comp
        Computable.fst) (Computable.snd.comp Computable.fst)).to₂
    exact Partrec.nat_casesOn_right h1 h2 h3
  have hgrue : grue T ∈ sequenceLanguage g [] := by
    refine mem_sequenceLanguage.2 fun n ↦ ?_
    simp only [g, List.length_nil, grue]
    by_cases h : n ≤ T <;> simp [h]
  refine ⟨g, hg, fun g' hg' ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := claim_5_2_3_infinite_sequences.2 g' hg'
    refine ⟨c + 1, fun f ↦ ?_⟩
    have h := complexity_le_add_of_translate (l := sequenceLanguage (universalEval ℕ Bool))
      (l' := sequenceLanguage g) (c := 1) (fun p ↦ false :: p) (fun p ↦ by simp)
      (fun p f hf ↦ mem_sequenceLanguage.2 fun n ↦ by
        simpa [g] using mem_sequenceLanguage.1 hf n) f
    refine h.trans ?_
    push_cast
    rw [← add_assoc]
    gcongr
    exact hc f
  · have h0 : complexity (sequenceLanguage g) (grue T) ≤ 0 := by
      simpa using complexity_le_length hgrue
    refine lt_of_le_of_lt h0 ?_
    have h1 : (1 : ℕ∞) ≤ complexity (sequenceLanguage g) green := by
      refine le_complexity fun p hp ↦ ?_
      match p, hp with
      | [], hp =>
        have := Part.mem_unique hp hgrue
        have h2 := congrFun this (T + 1)
        simp [green, grue] at h2
      | b :: p, _ => simp
    exact lt_of_lt_of_le zero_lt_one h1

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why prefer simple theories?

Gilboa, Section 5.2.5 (pp. 49-51). Two arguments are made precise.

* An organism predicts the next term of a sequence of bits. If nature is random, all rules succeed
  with probability one half; if nature is simple (constant), the rule that continues the pattern
  succeeds for sure. So a preference for simplicity weakly dominates.
* Over-fitting (footnote 22): `n + 1` observations are explained perfectly by a constant and `n`
  randomly drawn variables, with probability one, whatever the variable to be explained is.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory

/-- The prior that is certain of the state `s`. -/
def certainPrior {S : Type*} [Fintype S] [DecidableEq S] (s : S) : Prior S where
  weight t := if t = s then 1 else 0
  weight_nonneg t := by positivity
  weight_sum := by simp

theorem certainPrior_prob {S : Type*} [Fintype S] [DecidableEq S] (s : S) (A : S → Prop)
    [DecidablePred A] : (certainPrior s).prob A = if A s then 1 else 0 := by
  rw [Prior.prior_prob_eq_sum_ite, Finset.sum_eq_single s]
  · simp [certainPrior]
  · intro t _ ht
    simp [certainPrior, ht]
  · simp

/-- The law of `n` past bits and the next one in an environment: `some b` is a simple nature that
always produces `b`, and `none` is a completely random nature. -/
noncomputable def environment (n : ℕ) : Option Bool → Prior ((Fin n → Bool) × Bool)
  | some b => certainPrior (fun _ ↦ b, b)
  | none => uniformPrior _

/-- The probability that the prediction rule `r` predicts the next bit correctly. -/
noncomputable def successProb {n : ℕ} (r : (Fin n → Bool) → Bool) (e : Option Bool) : ℝ :=
  (environment n e).prob fun h ↦ r h.1 = h.2

/-- A rule that prefers simplicity: after a constant past it predicts the same bit again. -/
def PrefersSimplicity {n : ℕ} (r : (Fin n → Bool) → Bool) : Prop := ∀ b, r (fun _ ↦ b) = b

/-- Such rules exist as soon as there is some past: repeating the first bit is one. -/
theorem prefersSimplicity_exists (n : ℕ) :
    ∃ r : (Fin (n + 1) → Bool) → Bool, PrefersSimplicity r := ⟨fun x ↦ x 0, fun _ ↦ rfl⟩

/-- **A random nature rewards no rule** (Gilboa, p. 50): every prediction rule is right with
probability one half. -/
theorem claim_5_2_5_random_nature {n : ℕ} (r : (Fin n → Bool) → Bool) :
    successProb r none = 1 / 2 := by
  have hcard : (Finset.univ.filter fun h : (Fin n → Bool) × Bool ↦ r h.1 = h.2).card =
      Fintype.card (Fin n → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij' (fun h _ ↦ h.1) (fun x _ ↦ (x, r x)) ?_ ?_ ?_ ?_
    · simp
    · simp
    · rintro ⟨x, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp [h]
    · simp
  have hpos : (0 : ℝ) < Fintype.card (Fin n → Bool) := by exact_mod_cast Fintype.card_pos
  rw [successProb, environment, uniformPrior_prob, hcard, Fintype.card_prod, Fintype.card_bool]
  push_cast
  field_simp

/-- **No bias given the past** (Gilboa, p. 50 and footnote 21). Under a random nature, whatever the
past `x`, for example `000`, the next bit is `0` or `1` with conditional probability one half. -/
theorem claim_5_2_5_random_given_past {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    (environment n none).condProb (fun h ↦ h.2 = b) (fun h ↦ h.1 = x) = 1 / 2 := by
  have h1 : (Finset.univ.filter fun h : (Fin n → Bool) × Bool ↦ h.2 = b ∧ h.1 = x).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨(x, b), by ext ⟨y, c⟩; simp [and_comm]⟩
  have h2 : (Finset.univ.filter fun h : (Fin n → Bool) × Bool ↦ h.1 = x).card = 2 := by
    rw [Finset.card_eq_two]
    refine ⟨(x, true), (x, false), by simp, ?_⟩
    ext ⟨y, c⟩
    cases c <;> simp
  have hpos : (0 : ℝ) < Fintype.card ((Fin n → Bool) × Bool) := by exact_mod_cast Fintype.card_pos
  rw [Prior.condProb, environment, uniformPrior_prob, uniformPrior_prob, h1, h2]
  push_cast
  field_simp

/-- **A random pattern is likely to be complex** (Gilboa, footnote 21, p. 50). In any language, if a
sequence of `n` bits is drawn at random, the probability that its complexity is at most `m` is at
most `2 ^ (m + 1) / 2 ^ n`: for `m = n - 11` it is below one in a thousand. -/
theorem claim_5_2_5_random_is_complex (l : DescriptionLanguage (List Bool)) (n m : ℕ)
    [DecidablePred fun x : Fin n → Bool ↦ complexity l (List.ofFn x) ≤ m] :
    (uniformPrior (Fin n → Bool)).prob (fun x ↦ complexity l (List.ofFn x) ≤ m) ≤
      2 ^ (m + 1) / 2 ^ n := by
  have hex : ∀ x : {x : Fin n → Bool // complexity l (List.ofFn x) ≤ m},
      ∃ p, List.ofFn x.1 ∈ l p ∧ p.length ≤ m := fun x ↦ exists_program_of_complexity_le x.2
  choose p hp hlen using hex
  let g : {x : Fin n → Bool // complexity l (List.ofFn x) ≤ m} → List.Vector Bool (m + 1) :=
    fun x ↦ ⟨padProgram (m + 1) (p x), by
      have := hlen x
      simp only [padProgram, List.length_append, List.length_cons, List.length_replicate]
      omega⟩
  have hg : Function.Injective g := by
    intro x y h
    have h1 := padProgram_injective (m + 1) _ _ (congrArg Subtype.val h)
    have h2 := hp x
    rw [h1] at h2
    exact Subtype.ext (List.ofFn_injective (Part.mem_unique h2 (hp y)))
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_subtype, card_vector, Fintype.card_bool] at hcard
  rw [uniformPrior_prob, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast hcard

/-- **A simple nature rewards simplicity** (Gilboa, p. 50): against a constant sequence, a rule is
right for sure if it continues the pattern and wrong for sure if it does not. -/
theorem claim_5_2_5_simple_nature {n : ℕ} (r : (Fin n → Bool) → Bool) (b : Bool) :
    successProb r (some b) = if r (fun _ ↦ b) = b then 1 else 0 := by
  rw [successProb, environment, certainPrior_prob]

/-- **Preference for simplicity weakly dominates** (Gilboa, p. 50). A rule that prefers simplicity
is at least as good as any other rule in every environment, and strictly better in some environment
than a rule that does not prefer simplicity. -/
theorem claim_5_2_5_weak_dominance {n : ℕ} {r r' : (Fin n → Bool) → Bool}
    (hr : PrefersSimplicity r) :
    (∀ e, successProb r' e ≤ successProb r e) ∧
      (¬ PrefersSimplicity r' → ∃ e, successProb r' e < successProb r e) := by
  constructor
  · rintro (_ | b)
    · rw [claim_5_2_5_random_nature, claim_5_2_5_random_nature]
    · rw [claim_5_2_5_simple_nature, claim_5_2_5_simple_nature, hr b]
      split_ifs <;> simp_all
  · intro h
    simp only [PrefersSimplicity, not_forall] at h
    obtain ⟨b, hb⟩ := h
    refine ⟨some b, ?_⟩
    rw [claim_5_2_5_simple_nature, claim_5_2_5_simple_nature, hr b]
    simp [hb]

/-- A nonzero polynomial in `m` independent draws from laws without atoms is nonzero almost
surely. -/
theorem overfit_polynomial_ae (m : ℕ) (μ : Fin m → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] (p : MvPolynomial (Fin m) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, MvPolynomial.eval x p ≠ 0 := by
  induction m with
  | zero =>
    refine Filter.Eventually.of_forall fun x hx ↦ hp ?_
    rw [MvPolynomial.eq_C_of_isEmpty p] at hx ⊢
    rw [MvPolynomial.eval_C] at hx
    rw [hx, map_zero]
  | succ m ih =>
    obtain ⟨j, hj⟩ := MvPolynomial.nonempty_support_finSuccEquiv hp
    have hrest := ih (fun i ↦ μ i.succ) _ (Polynomial.mem_support_iff.1 hj)
    have hm : MeasurableSet {w : ℝ × (Fin m → ℝ) |
        MvPolynomial.eval (Fin.cons w.1 w.2) p ≠ 0} := by
      refine (measurableSet_eq_fun ?_ measurable_const).compl
      refine p.continuous_eval.measurable.comp (Measurable.of_eval fun i ↦ ?_)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    have hiter : ∀ᵐ y ∂Measure.pi fun i : Fin m ↦ μ i.succ,
        ∀ᵐ z ∂μ 0, MvPolynomial.eval (Fin.cons z y) p ≠ 0 := by
      filter_upwards [hrest] with y hy
      have hmap : Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv ℝ m p) ≠ 0 := by
        intro hz
        exact hy (by simpa using congrArg (fun q : Polynomial ℝ ↦ q.coeff j) hz)
      simp only [MvPolynomial.eval_eq_eval_mv_eval']
      exact (Polynomial.finite_setOfPred_isRoot hmap).countable.ae_notMem (μ 0)
    have hprod := (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 hiter)
    have hback := (measurePreserving_piFinSuccAbove μ 0).quasiMeasurePreserving.ae hprod
    simpa [MeasurableEquiv.piFinSuccAbove] using hback

/-- The table of explanatory variables with a first column of ones: row `i` holds the constant and
the values `x (i, 0), ..., x (i, n - 1)` of the `n` variables in observation `i`. -/
def regressorMatrix {R : Type*} [One R] {n : ℕ} (x : Fin (n + 1) × Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ (Fin.cons 1 (fun k ↦ x (i, k)) : Fin (n + 1) → R) j

/-- **Over-fitting** (Gilboa, footnote 22, p. 51). Take `n + 1` observations and `n` explanatory
variables whose values are drawn independently from laws without atoms. With probability one, every
variable `y` is a constant plus a linear combination of them in all the observations: a perfect fit,
even if the variables have nothing to do with `y`. -/
theorem claim_5_2_5_overfitting {n : ℕ} (μ : Fin (n + 1) × Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, ∀ y : Fin (n + 1) → ℝ, ∃ (a : ℝ) (b : Fin n → ℝ),
      ∀ i, y i = a + ∑ j, b j * x (i, j) := by
  classical
  let p : MvPolynomial (Fin (n + 1) × Fin n) ℝ := (regressorMatrix MvPolynomial.X).det
  have heval : ∀ x, MvPolynomial.eval x p = (regressorMatrix x).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [regressorMatrix]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := heval fun ij ↦ if ij.1 = ij.2.succ then 1 else 0
    rw [h0, map_zero, Matrix.det_of_isLowerTriangular] at h1
    · refine one_ne_zero (h1.trans (Finset.prod_eq_one fun i _ ↦ ?_)).symm
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [regressorMatrix]
    · intro i j hij
      have hij' : i < j := hij
      revert hij'
      refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero i)) (fun k h ↦ ?_) j
      simp [regressorMatrix, h.ne]
  let e := Fintype.equivFin (Fin (n + 1) × Fin n)
  have hr : MvPolynomial.rename e p ≠ 0 := fun h ↦
    hp ((MvPolynomial.renameEquiv ℝ e).injective (by simpa using h))
  have h := overfit_polynomial_ae _ (fun j ↦ μ (e.symm j)) _ hr
  have ht := (measurePreserving_piCongrLeft μ e.symm).symm.quasiMeasurePreserving.ae h
  filter_upwards [ht] with x hx y
  have hdet : (regressorMatrix x).det ≠ 0 := by
    rw [← heval]
    simpa [MvPolynomial.eval_rename, Function.comp_def, MeasurableEquiv.piCongrLeft] using hx
  have hu : IsUnit (regressorMatrix x).det := isUnit_iff_ne_zero.2 hdet
  let c := (regressorMatrix x)⁻¹.mulVec y
  have hc : (regressorMatrix x).mulVec c = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  refine ⟨c 0, fun j ↦ c j.succ, fun i ↦ ?_⟩
  have hi := congrFun hc i
  rw [← hi, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [regressorMatrix, mul_comm]

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subjective probability: Linda and Pascal's wager

Gilboa, Sections 6.1 and 6.2 (pp. 56-60). The first part proves the comparisons that any
probability forces on the descriptions of Linda. The second part treats the decision matrix of
Pascal's wager with payoffs in the extended real line: the expected payoffs, the case without cost,
the version for a set of priors, and two of the objections mentioned in the text.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory

/-- **Linda** (Gilboa, p. 57). Whatever the subjective probability, "bank teller and active in a
feminist movement" (h) is at most as likely as "bank teller" (f) and as "active in a feminist
movement" (c). -/
theorem claim_6_1_linda {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (teller feminist : Set Ω) :
    P (teller ∩ feminist) ≤ P teller ∧ P (teller ∩ feminist) ≤ P feminist :=
  ⟨measure_mono Set.inter_subset_left, measure_mono Set.inter_subset_right⟩

/-- **When is the conjunction strictly less likely?** (Gilboa, p. 57). Exactly when the person gives
positive probability to a bank teller who is not active in a feminist movement. -/
theorem claim_6_1_linda_strict {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (teller : Set Ω) {feminist : Set Ω} (hf : MeasurableSet feminist) :
    P.real (teller ∩ feminist) < P.real teller ↔ 0 < P.real (teller \ feminist) := by
  have h := measureReal_inter_add_sdiff (μ := P) (s := teller) hf
  constructor <;> intro _ <;> linarith

/-- **The other reading of (f)** (Gilboa, p. 58). If (f) is read as "a bank teller who is not active
in a feminist movement", probability does not rank it against (h): either may be more likely. -/
theorem claim_6_1_linda_other_reading :
    (∃ P : Prior (Bool × Bool), P.prob (fun s ↦ s.1 = true ∧ s.2 = false) <
        P.prob (fun s ↦ s.1 = true ∧ s.2 = true)) ∧
      ∃ P : Prior (Bool × Bool), P.prob (fun s ↦ s.1 = true ∧ s.2 = true) <
        P.prob (fun s ↦ s.1 = true ∧ s.2 = false) := by
  constructor
  · refine ⟨⟨fun s ↦ if s = (true, true) then 1 else 0, fun s ↦ by positivity, by simp⟩, ?_⟩
    simp [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type]
  · refine ⟨⟨fun s ↦ if s = (true, false) then 1 else 0, fun s ↦ by positivity, by simp⟩, ?_⟩
    simp [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type]

/-- **More details, less probability** (Gilboa, footnote 26, p. 57). Adding statements to a story
can only lower the probability that the whole story is true. -/
theorem claim_6_1_more_details {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ι → Set Ω)
    {story longer : Set ι} (h : story ⊆ longer) :
    P (⋂ i ∈ longer, A i) ≤ P (⋂ i ∈ story, A i) :=
  measure_mono (Set.biInter_subset_biInter_left h)

/-- The decision matrix of the wager (Gilboa, p. 58): the first argument says whether one believes,
the second whether God exists. -/
noncomputable def pascalPayoff (c : ℝ) : Bool → Bool → EReal
  | true, true => ⊤
  | true, false => ((-c : ℝ) : EReal)
  | false, true => ⊥
  | false, false => ((0 : ℝ) : EReal)

/-- The expected payoff of an act that pays `u` if God exists and `v` if not, when the probability
that God exists is `ε`. Payoffs may be infinite. -/
noncomputable def wagerValue (ε : ℝ) (u v : EReal) : EReal :=
  (ε : EReal) * u + ((1 - ε : ℝ) : EReal) * v

theorem wagerValue_top {ε : ℝ} (hε : 0 < ε) (v : ℝ) : wagerValue ε ⊤ v = ⊤ := by
  rw [wagerValue, EReal.coe_mul_top_of_pos hε, ← EReal.coe_mul]
  exact EReal.top_add_coe _

theorem wagerValue_coe (ε u v : ℝ) :
    wagerValue ε u v = ((ε * u + (1 - ε) * v : ℝ) : EReal) := by
  rw [wagerValue]
  push_cast
  rfl

/-- **Pascal's wager** (Gilboa, p. 58). With payoffs `∞, -c` for believing and `-∞, 0` for not
believing, any probability `ε > 0` that God exists makes the expected payoff of believing `∞` and
that of not believing `-∞`. -/
theorem claim_6_2_wager (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    wagerValue ε (pascalPayoff c true true) (pascalPayoff c true false) = ⊤ ∧
      wagerValue ε (pascalPayoff c false true) (pascalPayoff c false false) = ⊥ ∧
      wagerValue ε (pascalPayoff c false true) (pascalPayoff c false false) <
        wagerValue ε (pascalPayoff c true true) (pascalPayoff c true false) := by
  simp only [pascalPayoff]
  have h : wagerValue ε ⊥ ((0 : ℝ) : EReal) = ⊥ := by
    rw [wagerValue, EReal.coe_mul_bot_of_pos hε, EReal.bot_add]
  rw [wagerValue_top hε, h]
  exact ⟨rfl, rfl, bot_lt_top⟩

/-- **The infinite punishment is not needed** (Gilboa, footnote 27, p. 58). Believing is still
strictly better if not believing gives any finite payoff `r` when God exists. -/
theorem claim_6_2_no_punishment_needed (c r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    wagerValue ε r ((0 : ℝ) : EReal) < wagerValue ε ⊤ ((-c : ℝ) : EReal) := by
  rw [wagerValue_top hε, wagerValue_coe]
  exact EReal.coe_lt_top _

/-- **Nothing to lose** (Gilboa, p. 59). Without a cost of believing (`c = 0`), believing is weakly
dominant: at least as good in both states, and better if God exists. With a positive cost it is not
dominant, and the argument needs expected payoffs. -/
theorem claim_6_2_weakly_dominant :
    ((∀ s, pascalPayoff 0 false s ≤ pascalPayoff 0 true s) ∧
      ∃ s, pascalPayoff 0 false s < pascalPayoff 0 true s) ∧
      ∀ c : ℝ, 0 < c → ¬ ∀ s, pascalPayoff c false s ≤ pascalPayoff c true s := by
  refine ⟨⟨fun s ↦ ?_, true, bot_lt_top⟩, fun c hc h ↦ ?_⟩
  · cases s <;> simp [pascalPayoff]
  · have h1 := h false
    simp only [pascalPayoff, EReal.coe_le_coe_iff] at h1
    linarith

/-- **A set of priors** (Gilboa, pp. 59-60). If the probability is only known to lie in the interval
`(0, δ)` with `δ ≤ 1`, believing is better for every probability in it. This is so whether the
interval is for the probability that God exists or, as printed, that God does not exist. -/
theorem claim_6_2_set_of_priors (c : ℝ) {δ : ℝ} (hδ : δ ≤ 1) :
    ∀ ε ∈ Set.Ioo 0 δ,
      wagerValue ε ⊥ ((0 : ℝ) : EReal) < wagerValue ε ⊤ ((-c : ℝ) : EReal) ∧
        wagerValue (1 - ε) ⊥ ((0 : ℝ) : EReal) < wagerValue (1 - ε) ⊤ ((-c : ℝ) : EReal) :=
  fun _ hε ↦ ⟨(claim_6_2_wager c hε.1).2.2,
    (claim_6_2_wager c (by linarith [hε.2])).2.2⟩

/-- **A positive probability is needed** (Gilboa, p. 58). For someone certain that God does not
exist and with a cost `c > 0` of believing, not believing is better. -/
theorem claim_6_2_zero_probability {c : ℝ} (hc : 0 < c) :
    wagerValue 0 ⊤ ((-c : ℝ) : EReal) < wagerValue 0 ⊥ ((0 : ℝ) : EReal) := by
  simp only [wagerValue, EReal.coe_zero, zero_mul, zero_add, sub_zero, EReal.coe_one, one_mul]
  exact_mod_cast (by linarith : -c < 0)

/-- **What the infinite payoff does** (Gilboa, pp. 58-59). With a finite reward `R` for believing
and payoff zero for not believing, believing is better if and only if `ε R > (1 - ε) c`. So for each
`ε > 0` a large enough reward suffices, but no finite reward works for all `ε > 0`. -/
theorem claim_6_2_finite_reward {c : ℝ} (hc : 0 < c) :
    (∀ ε R : ℝ, wagerValue ε ((0 : ℝ) : EReal) ((0 : ℝ) : EReal) <
        wagerValue ε R ((-c : ℝ) : EReal) ↔ (1 - ε) * c < ε * R) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀, ∀ R > R₀, (1 - ε) * c < ε * R) ∧
      ∀ R : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * R < (1 - ε) * c := by
  refine ⟨fun ε R ↦ ?_, fun ε hε ↦ ⟨(1 - ε) * c / ε, fun R hR ↦ ?_⟩, fun R ↦ ?_⟩
  · rw [wagerValue_coe, wagerValue_coe, EReal.coe_lt_coe_iff]
    constructor <;> intro _ <;> linarith
  · have := (div_lt_iff₀ hε).1 hR
    linarith
  · have hpos : 0 < |R| + 2 * c := by positivity
    refine ⟨c / (|R| + 2 * c), by positivity, ?_, ?_⟩
    · rw [div_lt_one hpos]
      linarith [abs_nonneg R]
    · have h1 : c / (|R| + 2 * c) * R ≤ c / (|R| + 2 * c) * |R| := by
        gcongr
        exact le_abs_self R
      have h2 : c / (|R| + 2 * c) * |R| + 2 * c * (c / (|R| + 2 * c)) = c := by
        field_simp
      have h3 : 0 < c * (c / (|R| + 2 * c)) := by positivity
      linarith

/-- **The objection of rival gods** (Gilboa, p. 60). Suppose that one god rewards believers and
another rewards non-believers, with positive probabilities `ε` and `ε'`. Neither act is better in
both states, and with finite payoffs otherwise both have infinite expected payoff, so the argument
no longer favours believing. -/
theorem claim_6_2_rival_gods {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (c : ℝ) :
    (¬ ((⊤ : EReal) ≤ ((0 : ℝ) : EReal)) ∧ ¬ ((⊤ : EReal) ≤ ((-c : ℝ) : EReal))) ∧
      (ε : EReal) * ⊤ + (ε' : EReal) * ((-c : ℝ) : EReal) +
          ((1 - ε - ε' : ℝ) : EReal) * ((-c : ℝ) : EReal) =
        (ε : EReal) * ((0 : ℝ) : EReal) + (ε' : EReal) * ⊤ +
          ((1 - ε - ε' : ℝ) : EReal) * ((0 : ℝ) : EReal) := by
  refine ⟨⟨not_le.2 (EReal.coe_lt_top _), not_le.2 (EReal.coe_lt_top _)⟩, ?_⟩
  rw [EReal.coe_mul_top_of_pos hε, EReal.coe_mul_top_of_pos hε']
  simp only [← EReal.coe_mul, EReal.top_add_coe, EReal.coe_add_top]

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Bayesian model of a coin with an unknown parameter

Gilboa, Section 6.3.1 (pp. 61-62). A prior on the parameter `p` in `[0, 1]` and independent tosses
given `p` determine one joint probability for the parameter and the observations. This module
proves existence and uniqueness of the joint probability, both conditional distributions, and
that the beta distributions are a conjugate family (footnote 31).
-/

namespace Gilboa.StatesEvidence

open MeasureTheory ProbabilityTheory

theorem measurable_coinMeasure : Measurable coinMeasure := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i ↦ ht i (Set.mem_univ i)
  have h : (fun p ↦ coinMeasure p ((s : Set ℕ).pi t)) =
      fun p ↦ ∏ i ∈ s, bernoulliMeasure true false p (t i) := by
    funext p
    exact Measure.infinitePi_pi _ fun i _ ↦ ht' i
  rw [h]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  simp only [bernoulliMeasure, Measure.add_apply, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  refine (Measurable.mul_const ?_ _).add (Measurable.mul_const ?_ _)
  · exact (by fun_prop : Measurable fun p : unitInterval ↦
      unitInterval.toNNReal p).coe_nnreal_ennreal
  · exact (by fun_prop : Measurable fun p : unitInterval ↦
      unitInterval.toNNReal (unitInterval.symm p)).coe_nnreal_ennreal

/-- The law of the observations given the parameter `p`. -/
noncomputable def coinKernel : Kernel unitInterval (ℕ → Bool) :=
  ⟨coinMeasure, measurable_coinMeasure⟩

theorem coinKernel_apply (p : unitInterval) : coinKernel p = coinMeasure p := rfl

theorem coinKernel_isMarkov : IsMarkovKernel coinKernel :=
  ⟨fun p ↦ by rw [coinKernel_apply]; infer_instance⟩

/-- The joint probability of the parameter and the observations for the prior `ν`. -/
noncomputable def bayesModel (ν : Measure unitInterval) : Measure (unitInterval × (ℕ → Bool)) :=
  ν ⊗ₘ coinKernel

theorem bayesModel_isProbability (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (bayesModel ν) := by
  have := coinKernel_isMarkov
  rw [bayesModel]
  infer_instance

theorem bayesModel_prod (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    bayesModel ν (B ×ˢ E) = ∫⁻ p in B, coinMeasure p E ∂ν := by
  have := coinKernel_isMarkov
  exact Measure.compProd_apply_prod hB hE

theorem bayesModel_real_prod (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) {E : Set (ℕ → Bool)} (hE : MeasurableSet E) :
    (bayesModel ν).real (B ×ˢ E) = ∫ p in B, (coinMeasure p).real E ∂ν := by
  rw [measureReal_def, bayesModel_prod ν hB hE]
  exact (integral_toReal ((Measure.measurable_coe hE).comp measurable_coinMeasure).aemeasurable
    (Filter.Eventually.of_forall fun p ↦ measure_lt_top _ _)).symm

/-- **One joint probability** (Gilboa, p. 62). For a prior `ν` on `[0, 1]` there is exactly one
probability on parameters and observations such that the parameter has law `ν` and, conditional on
`p`, the observations are independent with probability `p` of success. -/
theorem claim_6_3_1_unique_joint (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ∃! l : Measure (unitInterval × (ℕ → Bool)),
      ∃ _ : IsProbabilityMeasure l, l.fst = ν ∧ ∀ᵐ p ∂ν, l.condKernel p = coinMeasure p := by
  have := coinKernel_isMarkov
  have hP := bayesModel_isProbability ν
  have hfst : (bayesModel ν).fst = ν := Measure.fst_compProd ν coinKernel
  refine ⟨bayesModel ν, ⟨hP, hfst, ?_⟩, ?_⟩
  · have h := eq_condKernel_of_measure_eq_compProd (ρ := bayesModel ν) coinKernel
      (by rw [hfst]; rfl)
    rw [hfst] at h
    filter_upwards [h] with p hp
    rw [← hp, coinKernel_apply]
  · rintro l ⟨hl, h1, h2⟩
    have h3 := l.disintegrate l.condKernel
    rw [h1] at h3
    rw [← h3, bayesModel]
    exact Measure.compProd_congr h2

/-- **The joint probability of the parameter and a sample** (Gilboa, pp. 61-62): the integral over
the prior of the product of the probabilities of the results. -/
theorem claim_6_3_1_joint_formula (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) (w : ℕ → Bool) (n : ℕ) :
    (bayesModel ν).real (B ×ˢ cylinderOf w n) =
      ∫ p in B, ∏ i ∈ Finset.range n, coinWeight p (w i) ∂ν := by
  rw [bayesModel_real_prod ν hB (measurableSet_cylinderOf w n)]
  simp only [claim_4_1_2_cylinder]

/-- The event that the first `n` observations are those of `w`. -/
def sampleEvent (w : ℕ → Bool) (n : ℕ) : Set (unitInterval × (ℕ → Bool)) :=
  Set.univ ×ˢ cylinderOf w n

theorem measurableSet_sampleEvent (w : ℕ → Bool) (n : ℕ) : MeasurableSet (sampleEvent w n) :=
  MeasurableSet.univ.prod (measurableSet_cylinderOf w n)

/-- The posterior belief about the parameter after the sample `w 0, ..., w (n - 1)`. -/
noncomputable def posterior (ν : Measure unitInterval) (w : ℕ → Bool) (n : ℕ) :
    Measure unitInterval :=
  (cond (bayesModel ν) (sampleEvent w n)).fst

theorem posterior_apply (ν : Measure unitInterval) (w : ℕ → Bool) (n : ℕ)
    {B : Set unitInterval} (hB : MeasurableSet B) :
    posterior ν w n B = (bayesModel ν (sampleEvent w n))⁻¹ *
      bayesModel ν (B ×ˢ cylinderOf w n) := by
  rw [posterior, Measure.fst_apply hB, cond_apply (measurableSet_sampleEvent w n)]
  congr 2
  ext x
  simp [sampleEvent, and_comm]

/-- **Bayesian updating of the parameter** (Gilboa, p. 62). The posterior probability of `B` is the
integral of the likelihood over `B`, divided by its integral over all parameters. -/
theorem claim_6_3_1_posterior (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {B : Set unitInterval} (hB : MeasurableSet B) (w : ℕ → Bool) (n : ℕ) :
    (posterior ν w n).real B =
      (∫ p in B, ∏ i ∈ Finset.range n, coinWeight p (w i) ∂ν) /
        ∫ p, ∏ i ∈ Finset.range n, coinWeight p (w i) ∂ν := by
  rw [measureReal_def, posterior_apply ν w n hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, claim_6_3_1_joint_formula ν hB, sampleEvent,
    claim_6_3_1_joint_formula ν MeasurableSet.univ, Measure.restrict_univ, div_eq_inv_mul]

/-- The number of successes among the first `n` terms of `w`. -/
def successes (w : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter fun i ↦ w i = true).card

/-- The number of failures among the first `n` terms of `w`. -/
def failures (w : ℕ → Bool) (n : ℕ) : ℕ := ((Finset.range n).filter fun i ↦ ¬ w i = true).card

/-- The likelihood depends on the sample only through the numbers of successes and failures. -/
theorem likelihood_eq (p : ℝ) (w : ℕ → Bool) (n : ℕ) :
    ∏ i ∈ Finset.range n, coinWeight p (w i) = p ^ successes w n * (1 - p) ^ failures w n := by
  simp only [coinWeight, Finset.prod_ite, Finset.prod_const, successes, failures]

/-- The beta distribution as a prior on `[0, 1]`. -/
noncomputable def betaPrior (a b : ℝ) : Measure unitInterval :=
  (betaMeasure a b).comap Subtype.val

theorem betaPrior_apply (a b : ℝ) {B : Set unitInterval} (hB : MeasurableSet B) :
    betaPrior a b B = ∫⁻ x in Subtype.val '' B, betaPDF a b x := by
  rw [betaPrior, Measure.comap_apply _ Subtype.val_injective
    (fun s hs ↦ measurableSet_Icc.subtype_image hs) _ hB, betaMeasure,
    withDensity_apply _ (measurableSet_Icc.subtype_image hB)]

theorem betaPrior_isProbability {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaPrior a b) := by
  constructor
  rw [betaPrior_apply a b MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype,
    ← lintegral_betaPDF_eq_one ha hb]
  refine setLIntegral_eq_of_support_subset fun x hx ↦ ?_
  by_contra h
  refine hx ?_
  rcases lt_or_ge x 0 with h0 | h0
  · exact betaPDF_eq_zero_of_nonpos h0.le
  · exact betaPDF_eq_zero_of_one_le (not_lt.1 fun h1 ↦ h ⟨h0, h1.le⟩)

theorem betaPDF_mul_likelihood {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ) (x : ℝ) :
    betaPDF a b x * ENNReal.ofReal (x ^ k * (1 - x) ^ m) =
      ENNReal.ofReal (beta (a + k) (b + m) / beta a b) * betaPDF (a + k) (b + m) x := by
  have h1 := beta_pos ha hb
  have h2 : 0 < beta (a + k) (b + m) := beta_pos (by positivity) (by positivity)
  rw [betaPDF, betaPDF, ← ENNReal.ofReal_mul (div_pos h2 h1).le]
  by_cases hx : 0 < x ∧ x < 1
  · have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hx0 := hx.1
    rw [← ENNReal.ofReal_mul (betaPDFReal_pos hx.1 hx.2 ha hb).le]
    congr 1
    simp only [betaPDFReal, hx, and_self, ite_true]
    rw [show a + k - 1 = a - 1 + k by ring, show b + m - 1 = b - 1 + m by ring,
      Real.rpow_add hx0, Real.rpow_add hx1, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
  · simp [betaPDFReal, hx]

/-- **The beta distributions are a conjugate family** (Gilboa, footnote 31, p. 62). If the prior is
the beta distribution with parameters `a` and `b`, the posterior after a sample with `k` successes
and `m` failures is the beta distribution with parameters `a + k` and `b + m`. -/
theorem claim_6_3_1_beta_conjugate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℕ → Bool) (n : ℕ) :
    posterior (betaPrior a b) w n = betaPrior (a + successes w n) (b + failures w n) := by
  have hP := betaPrior_isProbability ha hb
  have hQ : IsProbabilityMeasure (betaPrior (a + successes w n) (b + failures w n)) :=
    betaPrior_isProbability (by positivity) (by positivity)
  set c : ENNReal := ENNReal.ofReal (beta (a + successes w n) (b + failures w n) / beta a b)
    with hc
  have hcpos : 0 < beta (a + successes w n) (b + failures w n) / beta a b :=
    div_pos (beta_pos (by positivity) (by positivity)) (beta_pos ha hb)
  have key : ∀ B : Set unitInterval, MeasurableSet B →
      bayesModel (betaPrior a b) (B ×ˢ cylinderOf w n) =
        c * betaPrior (a + successes w n) (b + failures w n) B := by
    intro B hB
    have hB' : MeasurableSet (Subtype.val '' B : Set ℝ) := measurableSet_Icc.subtype_image hB
    have hL : Measurable fun x : ℝ ↦
        ENNReal.ofReal (x ^ successes w n * (1 - x) ^ failures w n) := by fun_prop
    have hd : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
    have hd' : Measurable (betaPDF (a + successes w n) (b + failures w n)) :=
      (measurable_betaPDFReal _ _).ennreal_ofReal
    have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [bayesModel_prod _ hB (measurableSet_cylinderOf w n), betaPrior_apply _ _ hB,
      ← lintegral_const_mul _ hd']
    have h1 : ∀ p : unitInterval, coinMeasure p (cylinderOf w n) =
        ENNReal.ofReal ((p : ℝ) ^ successes w n * (1 - p) ^ failures w n) := by
      intro p
      rw [← likelihood_eq, ← claim_4_1_2_cylinder, ofReal_measureReal]
    simp only [h1]
    have h2 : (betaPrior a b).restrict B =
        ((betaMeasure a b).restrict (Subtype.val '' B)).comap Subtype.val := by
      rw [betaPrior, hemb.restrict_comap]
    have hsub : (Subtype.val '' B : Set ℝ) ⊆ Set.range (Subtype.val : unitInterval → ℝ) :=
      Set.image_subset_range _ _
    rw [h2, ← hemb.lintegral_map (fun x : ℝ ↦
      ENNReal.ofReal (x ^ successes w n * (1 - x) ^ failures w n)), hemb.map_comap,
      Measure.restrict_restrict' hB', Set.inter_eq_right.2 hsub, betaMeasure,
      restrict_withDensity hB', lintegral_withDensity_eq_lintegral_mul _ hd hL]
    refine lintegral_congr fun x ↦ ?_
    exact betaPDF_mul_likelihood ha hb _ _ x
  have huniv := key Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one] at huniv
  ext B hB
  rw [posterior_apply _ _ _ hB, key B hB, sampleEvent, huniv, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hcpos).ne' ENNReal.ofReal_ne_top, one_mul]

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Conditional independence and the gambler's fallacy

Gilboa, Sections 6.3.1 and 6.3.2 (pp. 61-63). Given the parameter the tosses are independent; when
the parameter is not known they are not. This module proves

* that two tosses are uncorrelated only when the prior is concentrated in one point;
* that the average of the tosses converges to the parameter, and so not to any fixed number unless
  the prior is concentrated in one point;
* that nothing is learnt from past tosses of a known coin, whereas for an unknown coin every red
  makes a further red more likely: the wheel "would be biased toward red, not black";
* that mistakes are diluted, not corrected: after `n` reds of a fair wheel the expected excess of
  reds stays `n`, and the frequency of reds still converges to one half.
-/

namespace Gilboa.StatesEvidence

open Filter Topology MeasureTheory ProbabilityTheory

/-- The `n`-th moment of the prior. -/
noncomputable def priorMoment (ν : Measure unitInterval) (n : ℕ) : ℝ := ∫ p, (p : ℝ) ^ n ∂ν

theorem integrable_unitInterval (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {f : unitInterval → ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun p ↦ hC p (Set.mem_univ p))

/-- Conditional probabilities as real numbers. -/
theorem cond_real_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) :
    (cond P s).real t = (P.real s)⁻¹ * P.real (s ∩ t) := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-- The probability of `n` successes in the first `n` tosses is the `n`-th moment of the prior. -/
theorem all_successes_prob (ν : Measure unitInterval) [IsProbabilityMeasure ν] (n : ℕ) :
    (bayesModel ν).real (sampleEvent (fun _ ↦ true) n) = priorMoment ν n := by
  rw [sampleEvent, claim_6_3_1_joint_formula ν MeasurableSet.univ, Measure.restrict_univ]
  simp [coinWeight, priorMoment]

/-- The event that toss `i` is a success, in the joint model. -/
def successEvent (i : ℕ) : Set (unitInterval × (ℕ → Bool)) := Set.univ ×ˢ {ω | ω i = true}

theorem measurableSet_toss (i : ℕ) (b : Bool) : MeasurableSet {ω : ℕ → Bool | ω i = b} :=
  (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) i) (measurableSet_singleton b)

theorem measurableSet_successEvent (i : ℕ) : MeasurableSet (successEvent i) :=
  MeasurableSet.univ.prod (measurableSet_toss i true)

theorem coinMeasure_two_tosses (p : unitInterval) {i j : ℕ} (hij : i ≠ j) :
    (coinMeasure p).real ({ω | ω i = true} ∩ {ω | ω j = true}) = (p : ℝ) ^ 2 := by
  have h : ({ω | ω i = true} ∩ {ω | ω j = true} : Set (ℕ → Bool)) =
      Set.pi (({i, j} : Finset ℕ) : Set ℕ) fun _ ↦ {true} := by
    ext ω
    simp
  rw [h, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod, Finset.prod_pair hij, ← measureReal_def, bernoulli_real_singleton]
  simp [coinWeight, sq]

theorem coinMeasure_toss (p : unitInterval) (i : ℕ) (b : Bool) :
    (coinMeasure p).real {ω | ω i = b} = coinWeight p b := by
  have h : ({ω | ω i = b} : Set (ℕ → Bool)) =
      Set.pi (({i} : Finset ℕ) : Set ℕ) fun _ ↦ {b} := by
    ext ω
    simp
  rw [h, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
    ENNReal.toReal_prod, Finset.prod_singleton, ← measureReal_def, bernoulli_real_singleton]

/-- **Independent only given the parameter** (Gilboa, pp. 62-63). In the joint model the covariance
of two tosses is the variance of the prior. -/
theorem claim_6_3_2_covariance (ν : Measure unitInterval) [IsProbabilityMeasure ν] {i j : ℕ}
    (hij : i ≠ j) :
    (bayesModel ν).real (successEvent i ∩ successEvent j) -
        (bayesModel ν).real (successEvent i) * (bayesModel ν).real (successEvent j) =
      variance (fun p : unitInterval ↦ (p : ℝ)) ν := by
  have h1 : ∀ i, (bayesModel ν).real (successEvent i) = ∫ p, (p : ℝ) ∂ν := by
    intro i
    rw [successEvent, bayesModel_real_prod ν MeasurableSet.univ (measurableSet_toss i true),
      Measure.restrict_univ]
    simp [coinMeasure_toss, coinWeight]
  have h2 : (bayesModel ν).real (successEvent i ∩ successEvent j) = ∫ p, (p : ℝ) ^ 2 ∂ν := by
    rw [successEvent, successEvent, ← Set.prod_inter, bayesModel_real_prod ν MeasurableSet.univ
      ((measurableSet_toss i true).inter (measurableSet_toss j true)), Measure.restrict_univ]
    simp only [coinMeasure_two_tosses _ hij]
  rw [h1, h1, h2, variance_eq_sub (memLp_two_iff_integrable_sq
    continuous_subtype_val.aestronglyMeasurable |>.2
      (integrable_unitInterval ν (continuous_subtype_val.pow 2)))]
  simp [sq]

/-- **When are the tosses independent?** (Gilboa, p. 63). Two tosses are independent events in the
joint model exactly when the prior is concentrated in one point, that is, when `p` is known. -/
theorem claim_6_3_2_independent_iff_known (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    {i j : ℕ} (hij : i ≠ j) :
    (bayesModel ν).real (successEvent i ∩ successEvent j) =
        (bayesModel ν).real (successEvent i) * (bayesModel ν).real (successEvent j) ↔
      ∃ q : unitInterval, ν = Measure.dirac q := by
  have hL : MemLp (fun p : unitInterval ↦ (p : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq continuous_subtype_val.aestronglyMeasurable).2
      (integrable_unitInterval ν (continuous_subtype_val.pow 2))
  rw [← sub_eq_zero, claim_6_3_2_covariance ν hij]
  constructor
  · intro h0
    have h := ae_eq_integral_of_variance_eq_zero hL h0
    obtain ⟨q, hq⟩ := h.exists
    refine ⟨q, ?_⟩
    have h1 : ∀ᵐ p ∂ν, p = q := by
      filter_upwards [h] with p hp
      exact Subtype.ext (hp.trans hq.symm)
    calc ν = ν.map id := Measure.map_id.symm
      _ = ν.map fun _ ↦ q := Measure.map_congr h1
      _ = Measure.dirac q := by simp
  · rintro ⟨q, rfl⟩
    rw [variance_eq_sub hL]
    simp

/-- **The average converges to the unknown parameter** (Gilboa, p. 61): almost surely in the joint
model the frequency of successes has the limit `p`. -/
theorem claim_6_3_1_average_converges_to_parameter (ν : Measure unitInterval)
    [IsProbabilityMeasure ν] : ∀ᵐ x ∂bayesModel ν, HasFrequency x.2 x.1 := by
  have := coinKernel_isMarkov
  have hbit : Measurable bitReal := measurable_of_countable _
  have hm : MeasurableSet {x : unitInterval × (ℕ → Bool) | HasFrequency x.2 x.1} := by
    have h := measurableSet_tendsto_fun (l := atTop)
      (f := fun (n : ℕ) (x : unitInterval × (ℕ → Bool)) ↦
        (∑ i ∈ Finset.range n, bitReal (x.2 i)) / n) (g := fun x ↦ (x.1 : ℝ))
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦
        hbit.comp ((measurable_pi_apply i).comp measurable_snd)).div_const _)
      (measurable_subtype_coe.comp measurable_fst)
    exact h
  rw [bayesModel, Measure.ae_compProd_iff hm]
  exact Eventually.of_forall fun p ↦ claim_4_1_2_law_of_large_numbers p

/-- **The law of large numbers does not apply when `p` is unknown** (Gilboa, p. 62). The probability
that the frequency of successes converges to the number `q` is the prior probability of `q`. So the
frequency converges almost surely to one number only if the prior is concentrated there. -/
theorem claim_6_3_2_no_constant_limit (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (q : unitInterval) :
    bayesModel ν {x | HasFrequency x.2 q} = ν {q} := by
  have hfst : (bayesModel ν).fst = ν := by
    have := coinKernel_isMarkov
    exact Measure.fst_compProd ν coinKernel
  have h : ({x | HasFrequency x.2 q} : Set (unitInterval × (ℕ → Bool))) =ᵐ[bayesModel ν]
      Prod.fst ⁻¹' {q} := by
    filter_upwards [claim_6_3_1_average_converges_to_parameter ν] with x hx
    refine propext ⟨fun h1 ↦ Subtype.ext (hx.unique h1), fun h1 ↦ ?_⟩
    have h2 : x.1 = q := h1
    exact h2 ▸ hx
  rw [measure_congr h, ← Measure.fst_apply (measurableSet_singleton q), hfst]

/-- **Nothing to learn about a known coin** (Gilboa, p. 63). If `p` is known, the probability of a
success in any later toss is `p` whatever the first `n` results were. -/
theorem claim_6_3_2_known_coin (p : unitInterval) (w : ℕ → Bool) {n j : ℕ} (hj : n ≤ j)
    (hw : (coinMeasure p).real (cylinderOf w n) ≠ 0) :
    (cond (coinMeasure p) (cylinderOf w n)).real {ω | ω j = true} = p := by
  classical
  have hinter : cylinderOf w n ∩ {ω | ω j = true} =
      Set.pi ((insert j (Finset.range n) : Finset ℕ) : Set ℕ)
        fun i ↦ {if i = j then true else w i} := by
    ext ω
    simp only [cylinderOf, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_range, Set.insert_pi, Set.mem_pi, Set.mem_Iio, Set.mem_singleton_iff, ite_true]
    rw [and_comm]
    refine and_congr Iff.rfl (forall₂_congr fun i hi ↦ ?_)
    rw [ite_eq_right (by omega)]
  have h1 : (coinMeasure p).real (cylinderOf w n ∩ {ω | ω j = true}) =
      p * (coinMeasure p).real (cylinderOf w n) := by
    rw [hinter, measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _,
      ENNReal.toReal_prod, Finset.prod_insert (by simp; omega), ← measureReal_def,
      bernoulli_real_singleton, claim_4_1_2_cylinder]
    congr 1
    · simp [coinWeight]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← measureReal_def, bernoulli_real_singleton,
        ite_eq_right (by have := Finset.mem_range.1 hi; omega)]
  rw [cond_real_eq _ (measurableSet_cylinderOf w n), h1]
  field_simp

/-- The probability of a success in toss `n + 1` after `n` successes in the first `n` tosses. -/
noncomputable def successAfterRun (ν : Measure unitInterval) (n : ℕ) : ℝ :=
  (cond (bayesModel ν) (sampleEvent (fun _ ↦ true) n)).real (successEvent n)

theorem successAfterRun_eq (ν : Measure unitInterval) [IsProbabilityMeasure ν] (n : ℕ) :
    successAfterRun ν n = priorMoment ν (n + 1) / priorMoment ν n := by
  have h : sampleEvent (fun _ ↦ true) n ∩ successEvent n = sampleEvent (fun _ ↦ true) (n + 1) := by
    rw [sampleEvent, successEvent, ← Set.prod_inter, sampleEvent]
    congr 1
    ext ω
    simp only [cylinderOf, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · exact fun h ↦ ⟨fun i hi ↦ h i (by omega), h n (by omega)⟩
  rw [successAfterRun, cond_real_eq _ (measurableSet_sampleEvent _ n), h, all_successes_prob,
    all_successes_prob, div_eq_inv_mul]

/-- The inequality between moments behind learning from a run. -/
theorem priorMoment_logConvex (ν : Measure unitInterval) [IsProbabilityMeasure ν] (n : ℕ)
    (hn : 0 < priorMoment ν n) :
    priorMoment ν (n + 1) ^ 2 ≤ priorMoment ν n * priorMoment ν (n + 2) := by
  set a := priorMoment ν n
  set b := priorMoment ν (n + 1)
  have hi : ∀ k : ℕ, Integrable (fun p : unitInterval ↦ (p : ℝ) ^ k) ν := fun k ↦
    integrable_unitInterval ν (continuous_subtype_val.pow k)
  have h0 : 0 ≤ ∫ p : unitInterval, (p : ℝ) ^ n * (p * a - b) ^ 2 ∂ν :=
    integral_nonneg fun p ↦ mul_nonneg (pow_nonneg p.2.1 n) (sq_nonneg _)
  have h1 : ∫ p : unitInterval, (p : ℝ) ^ n * (p * a - b) ^ 2 ∂ν =
      a ^ 2 * priorMoment ν (n + 2) - 2 * a * b * b + b ^ 2 * a := by
    have h2 : (fun p : unitInterval ↦ (p : ℝ) ^ n * (p * a - b) ^ 2) = fun p : unitInterval ↦
        a ^ 2 * (p : ℝ) ^ (n + 2) - 2 * a * b * (p : ℝ) ^ (n + 1) + b ^ 2 * (p : ℝ) ^ n := by
      funext p
      ring
    have h3 : Integrable (fun p : unitInterval ↦
        a ^ 2 * (p : ℝ) ^ (n + 2) - 2 * a * b * (p : ℝ) ^ (n + 1)) ν :=
      ((hi _).const_mul _).sub ((hi _).const_mul _)
    rw [h2, integral_add h3 ((hi _).const_mul _),
      integral_sub ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul]
    rfl
  rw [h1] at h0
  nlinarith

theorem priorMoment_pos {ν : Measure unitInterval} [IsProbabilityMeasure ν] (hν : ν ≠ .dirac 0)
    (n : ℕ) : 0 < priorMoment ν n := by
  refine lt_of_le_of_ne (integral_nonneg fun p ↦ pow_nonneg p.2.1 n) fun h ↦ hν ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun p : unitInterval ↦ pow_nonneg p.2.1 n)
    (integrable_unitInterval ν (continuous_subtype_val.pow n))).1 h.symm
  have h2 : ∀ᵐ p ∂ν, p = 0 := by
    filter_upwards [h1] with p hp
    exact Subtype.ext (eq_zero_of_pow_eq_zero hp)
  calc ν = ν.map id := Measure.map_id.symm
    _ = ν.map fun _ ↦ 0 := Measure.map_congr h2
    _ = Measure.dirac 0 := by simp

/-- **A run of reds makes red more likely** (Gilboa, p. 63). When the wheel may be biased, the
probability of a further red never falls as the run of reds grows, so it is at least the prior
probability of red. Black is never "due". The only prior excluded is certainty that red is
impossible, under which there is no such run. -/
theorem claim_6_3_2_run_raises_probability {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    (hν : ν ≠ .dirac 0) :
    Monotone (successAfterRun ν) ∧ successAfterRun ν 0 = ∫ p, (p : ℝ) ∂ν ∧
      ∀ n, ∫ p, (p : ℝ) ∂ν ≤ successAfterRun ν n := by
  have hmono : Monotone (successAfterRun ν) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [successAfterRun_eq, successAfterRun_eq, div_le_div_iff₀ (priorMoment_pos hν _)
      (priorMoment_pos hν _), ← sq, mul_comm]
    exact priorMoment_logConvex ν n (priorMoment_pos hν n)
  have h0 : successAfterRun ν 0 = ∫ p, (p : ℝ) ∂ν := by
    rw [successAfterRun_eq]
    simp [priorMoment]
  exact ⟨hmono, h0, fun n ↦ h0 ▸ hmono (Nat.zero_le n)⟩

/-- **Strict learning** (Gilboa, p. 63). If the parameter is not known for sure, a run of at least
one red makes the next red strictly more likely than it was before the observations. -/
theorem claim_6_3_2_strict_learning {ν : Measure unitInterval} [IsProbabilityMeasure ν]
    (hν : ∀ q, ν ≠ .dirac q) {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, (p : ℝ) ∂ν < successAfterRun ν n := by
  have h1 := claim_6_3_2_run_raises_probability (hν 0)
  refine lt_of_lt_of_le ?_ (h1.1 hn)
  have hL : MemLp (fun p : unitInterval ↦ (p : ℝ)) 2 ν :=
    (memLp_two_iff_integrable_sq continuous_subtype_val.aestronglyMeasurable).2
      (integrable_unitInterval ν (continuous_subtype_val.pow 2))
  have hvar : 0 < variance (fun p : unitInterval ↦ (p : ℝ)) ν := by
    refine lt_of_le_of_ne (variance_nonneg _ _) fun h ↦ ?_
    have h2 := (claim_6_3_2_independent_iff_known ν (i := 0) (j := 1) (by simp)).1
      (sub_eq_zero.1 ((claim_6_3_2_covariance ν (by simp)).trans h.symm))
    obtain ⟨q, hq⟩ := h2
    exact hν q hq
  rw [variance_eq_sub hL] at hvar
  rw [successAfterRun_eq, lt_div_iff₀ (priorMoment_pos (hν 0) 1)]
  simp only [priorMoment, pow_one, Nat.reduceAdd]
  simp only [Pi.pow_apply] at hvar
  linarith

/-- The excess of successes over failures in the first `n` tosses. -/
noncomputable def excess (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (2 * bitReal (ω i) - 1)

/-- **Mistakes are not corrected; they are diluted** (Gilboa, p. 63). After `n` reds of a fair
wheel, the expected excess of reds over blacks after `m` more rounds is still `n`, and nevertheless
the frequency of reds converges to one half almost surely. -/
theorem claim_6_3_2_diluted_not_corrected (p : unitInterval) (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    (∀ m, ∫ ω, excess ω (n + m) ∂cond (coinMeasure p) (cylinderOf (fun _ ↦ true) n) = n) ∧
      ∀ᵐ ω ∂cond (coinMeasure p) (cylinderOf (fun _ ↦ true) n), HasFrequency ω (1 / 2) := by
  have hbit : Measurable bitReal := measurable_of_countable _
  set C := cylinderOf (fun _ ↦ true) n with hC
  have hCpos : (coinMeasure p).real C ≠ 0 := by
    rw [hC, claim_4_1_2_cylinder]
    simp [coinWeight, hp]
  have hC0 : coinMeasure p C ≠ 0 := fun h ↦ hCpos (by simp [measureReal_def, h])
  have hP := cond_isProbabilityMeasure hC0
  constructor
  · intro m
    have hint : ∀ i, Integrable (fun ω : ℕ → Bool ↦ bitReal (ω i)) (cond (coinMeasure p) C) := by
      intro i
      refine Integrable.of_bound (hbit.comp (measurable_pi_apply i)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      cases ω i <;> simp [bitReal]
    have hval : ∀ i, ∫ ω, bitReal (ω i) ∂cond (coinMeasure p) C =
        (cond (coinMeasure p) C).real {ω | ω i = true} := by
      intro i
      rw [← integral_indicator_one (measurableSet_toss i true)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      cases h : ω i <;> simp [bitReal, Set.indicator, h]
    have hearly : ∀ i < n, (cond (coinMeasure p) C).real {ω | ω i = true} = 1 := by
      intro i hi
      have h1 : C ∩ {ω | ω i = true} = C := Set.inter_eq_left.2 fun ω hω ↦ hω i hi
      rw [cond_real_eq _ (measurableSet_cylinderOf _ n), h1, inv_mul_cancel₀ hCpos]
    simp only [excess]
    have hterm' : ∀ i, Integrable (fun ω : ℕ → Bool ↦ 2 * bitReal (ω i) - 1)
        (cond (coinMeasure p) C) := fun i ↦ ((hint i).const_mul 2).sub (integrable_const 1)
    rw [integral_finsetSum _ fun i _ ↦ hterm' i]
    have hterm : ∀ i, ∫ ω, (2 * bitReal (ω i) - 1) ∂cond (coinMeasure p) C =
        2 * (cond (coinMeasure p) C).real {ω | ω i = true} - 1 := by
      intro i
      rw [integral_sub ((hint i).const_mul 2) (integrable_const 1), integral_const_mul, hval]
      simp
    simp only [hterm]
    rw [Finset.sum_range_add, Finset.sum_congr rfl fun i hi ↦ by
      rw [hearly i (Finset.mem_range.1 hi)], Finset.sum_congr (s₁ := Finset.range m) rfl
      fun i _ ↦ by rw [claim_6_3_2_known_coin p _ (Nat.le_add_right n i) hCpos, hp]]
    norm_num
  · have h := claim_4_1_2_law_of_large_numbers p
    rw [hp] at h
    exact cond_absolutelyContinuous.ae_le h

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Confidence is not probability

Gilboa, Section 6.3.4 (pp. 66-67). For one observation of a normal variable with variance one:

* the interval `[X - 1, X + 1]` covers the mean with the same probability for every mean, and this
  probability is between .6824 and .6828;
* once the interval is a fixed set, the event that it contains the mean has probability zero or one
  for every value of the mean;
* a Bayesian who sees `X = 3` may give `[2, 4]` any posterior probability in `[0, 1]`.

The last theorems prove that the laws of the `t` and `F` statistics do not depend on the unknown
parameters.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory ProbabilityTheory

/-- **Coverage does not depend on the mean** (Gilboa, (7), p. 66). -/
theorem claim_6_3_4_uniform_coverage (m : ℝ) :
    (gaussianReal m 1).real {x | m ∈ Set.Icc (x - 1) (x + 1)} =
      (gaussianReal 0 1).real (Set.Icc (-1) 1) := by
  have h := gaussianReal_map_add_const (μ := 0) (v := 1) m
  rw [zero_add] at h
  have hs : ({x | m ∈ Set.Icc (x - 1) (x + 1)} : Set ℝ) = Set.Icc (m - 1) (m + 1) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hs, ← h, map_measureReal_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem normal_primitive (c x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 336 + x ^ 9 / 3456 +
      c * (x ^ 11 / 35200))
      (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 + (x ^ 2 / 2) ^ 4 / 24 +
        c * ((x ^ 2 / 2) ^ 5 / 100)) x := by
  have h := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
    ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
    ((hasDerivAt_pow 9 x).div_const 3456)).add (((hasDerivAt_pow 11 x).div_const 35200).const_mul c)
  convert! h using 1
  norm_num
  ring

theorem normal_exp_bounds {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 +
      (x ^ 2 / 2) ^ 4 / 24)| ≤ (x ^ 2 / 2) ^ 5 / 100 := by
  have h0 : 0 ≤ x ^ 2 / 2 := by positivity
  have h1 : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have h := Real.exp_bound (x := -(x ^ 2 / 2)) (by rwa [abs_neg, abs_of_nonneg h0])
    (n := 5) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2 <;> ring

theorem normal_integral_eq (c : ℝ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 - (x ^ 2 / 2) ^ 3 / 6 +
      (x ^ 2 / 2) ^ 4 / 24 + c * ((x ^ 2 / 2) ^ 5 / 100)) =
        2 * (1 - 1 / 6 + 1 / 40 - 1 / 336 + 1 / 3456 + c / 35200) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ normal_primitive c x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **The confidence level** (Gilboa, (7), p. 66). The printed 68% is a rounded value: the
probability is between .6824 and .6828. -/
theorem claim_6_3_4_confidence_level :
    0.6824 < (gaussianReal 0 1).real (Set.Icc (-1) 1) ∧
      (gaussianReal 0 1).real (Set.Icc (-1) 1) < 0.6828 := by
  have h1 : (gaussianReal 0 1).real (Set.Icc (-1) 1) =
      (√(2 * Real.pi))⁻¹ * ∫ x in (-1 : ℝ)..1, Real.exp (-(x ^ 2 / 2)) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
        gaussianPDFReal_nonneg _ _ _), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
  have hc : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ 1 - x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2 -
      (x ^ 2 / 2) ^ 3 / 6 + (x ^ 2 / 2) ^ 4 / 24 + c * ((x ^ 2 / 2) ^ 5 / 100)) volume (-1) 1 :=
    fun c ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have he : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hlow := intervalIntegral.integral_mono_on (by norm_num) (hc (-1)) he fun x hx ↦ by
    have := (abs_le.1 (normal_exp_bounds hx)).1
    linarith
  have hhigh := intervalIntegral.integral_mono_on (by norm_num) he (hc 1) fun x hx ↦ by
    have := (abs_le.1 (normal_exp_bounds hx)).2
    linarith
  rw [normal_integral_eq] at hlow hhigh
  set I := ∫ x in (-1 : ℝ)..1, Real.exp (-(x ^ 2 / 2))
  have hs1 : 2.50658 < √(2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d4])
  have hs2 : √(2 * Real.pi) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hs0 : 0 < √(2 * Real.pi) := by linarith
  rw [h1, inv_mul_eq_div, lt_div_iff₀ hs0, div_lt_iff₀ hs0]
  constructor <;> linarith

/-- **After the sample there is nothing random left** (Gilboa, (8), pp. 66-67). In the classical
model the statement `m ∈ [2, 4]` does not depend on the state, so for every mean `m` its
probability is one or zero, and not the confidence level. -/
theorem claim_6_3_4_realized_interval (m : ℝ) :
    (gaussianReal m 1).real {_x | m ∈ Set.Icc (2 : ℝ) 4} =
        (if m ∈ Set.Icc (2 : ℝ) 4 then 1 else 0) ∧
      (gaussianReal m 1).real {_x | m ∈ Set.Icc (2 : ℝ) 4} ≠
        (gaussianReal m 1).real {x | m ∈ Set.Icc (x - 1) (x + 1)} := by
  have h : (gaussianReal m 1).real {_x | m ∈ Set.Icc (2 : ℝ) 4} =
      (if m ∈ Set.Icc (2 : ℝ) 4 then 1 else 0) := by
    by_cases hm : m ∈ Set.Icc (2 : ℝ) 4
    · simp only [hm, ite_true, Set.ofPred_true, probReal_univ]
    · simp only [hm, ite_false, Set.ofPred_false, measureReal_empty]
  refine ⟨h, ?_⟩
  rw [h, claim_6_3_4_uniform_coverage]
  have h2 := claim_6_3_4_confidence_level
  split_ifs
  · linarith [h2.2]
  · linarith [h2.1]

/-- **The roll of a die** (Gilboa, (9), p. 67). The event `Y = 3` has probability 1/6, but putting
an observed value in the place of `Y` gives `3 = 3`, of probability one, or `2 = 3`, of
probability zero. The die shows `s + 1` in state `s`. -/
theorem claim_6_3_4_die :
    (uniformPrior (Fin 6)).prob (fun s ↦ (s : ℕ) + 1 = 3) = 1 / 6 ∧
      (uniformPrior (Fin 6)).prob (fun _ ↦ 3 = 3) = 1 ∧
      (uniformPrior (Fin 6)).prob (fun _ ↦ 2 = 3) = 0 := by
  rw [uniformPrior_prob, uniformPrior_prob, uniformPrior_prob,
    show (Finset.univ.filter fun s : Fin 6 ↦ (s : ℕ) + 1 = 3).card = 1 by decide]
  simp

/-- The posterior probability that the mean is in `A`, after the observation `x`, for a prior on
finitely many values `m i` of the mean (Bayes' rule with normal densities). -/
noncomputable def normalPosterior {ι : Type*} [Fintype ι] (P : Prior ι) (m : ι → ℝ) (x : ℝ)
    (A : Set ℝ) [DecidablePred (· ∈ A)] : ℝ :=
  (∑ i, if m i ∈ A then P.weight i * gaussianPDFReal (m i) 1 x else 0) /
    ∑ i, P.weight i * gaussianPDFReal (m i) 1 x

/-- **The posterior depends on the prior** (Gilboa, pp. 66-67). After `X = 3`, the posterior
probability of the interval `[2, 4]` can be any number `r` in `[0, 1]`, depending on the prior. -/
theorem claim_6_3_4_any_posterior [DecidablePred (· ∈ Set.Icc (2 : ℝ) 4)] {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ P : Prior Bool, normalPosterior P (fun b ↦ cond b 3 5) 3 (Set.Icc 2 4) = r := by
  set f := gaussianPDFReal 3 1 3
  set g := gaussianPDFReal 5 1 3
  have hf : 0 < f := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hg : 0 < g := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hd : 0 < r * g + (1 - r) * f := by
    rcases h0.eq_or_lt with rfl | h
    · simpa using hf
    · have : 0 ≤ (1 - r) * f := mul_nonneg (by linarith) hf.le
      have : 0 < r * g := mul_pos h hg
      linarith
  refine ⟨⟨fun b ↦ cond b (r * g / (r * g + (1 - r) * f)) ((1 - r) * f / (r * g + (1 - r) * f)),
    fun b ↦ ?_, ?_⟩, ?_⟩
  · cases b
    · exact div_nonneg (mul_nonneg (by linarith) hf.le) hd.le
    · exact div_nonneg (mul_nonneg h0 hg.le) hd.le
  · simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [← add_div, div_self hd.ne']
  · have h3 : (3 : ℝ) ∈ Set.Icc (2 : ℝ) 4 := by norm_num
    have h5 : (5 : ℝ) ∉ Set.Icc (2 : ℝ) 4 := by norm_num
    simp only [normalPosterior, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, h3, h5, ite_true,
      ite_false, add_zero]
    change _ * f / (_ * f + _ * g) = r
    have hfg : f * g ≠ 0 := (mul_pos hf hg).ne'
    field_simp
    ring

/-- The law of `n` independent normal variables with mean `m` and standard deviation `s`. -/
noncomputable def normalSample (n : ℕ) (m : ℝ) (s : NNReal) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal m (s ^ 2)

/-- The average of a sample. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The sample variance, with divisor `n - 1`. -/
noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, (x i - sampleMean x) ^ 2) / (n - 1)

/-- The `t` statistic for the mean `m`. -/
noncomputable def tStatistic {n : ℕ} (m : ℝ) (x : Fin n → ℝ) : ℝ :=
  (sampleMean x - m) / (√(sampleVariance x) / √n)

theorem normalSample_eq_map (n : ℕ) (m : ℝ) (s : NNReal) :
    normalSample n m s = (normalSample n 0 1).map fun z i ↦ m + s * z i := by
  have h : ∀ _ : Fin n, (gaussianReal 0 (1 ^ 2)).map (fun z ↦ m + s * z) =
      gaussianReal m (s ^ 2) := by
    intro _
    have h1 : (fun z : ℝ ↦ m + s * z) = (fun y ↦ m + y) ∘ fun z ↦ (s : ℝ) * z := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext
      simp
  have hprob : ∀ _ : Fin n, IsProbabilityMeasure
      ((gaussianReal 0 (1 ^ 2)).map fun z ↦ m + s * z) := fun i ↦ by
    rw [h i]
    infer_instance
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal 0 (1 ^ 2))
    (f := fun _ z ↦ m + s * z) fun _ ↦ by fun_prop
  rw [normalSample, normalSample, h2]
  exact congrArg Measure.pi (funext fun i ↦ (h i).symm)

theorem sampleMean_affine {n : ℕ} (hn : 0 < n) (m s : ℝ) (z : Fin n → ℝ) :
    sampleMean (fun i ↦ m + s * z i) = m + s * sampleMean z := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sampleMean, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sampleVariance_affine {n : ℕ} (hn : 0 < n) (m s : ℝ) (z : Fin n → ℝ) :
    sampleVariance (fun i ↦ m + s * z i) = s ^ 2 * sampleVariance z := by
  simp only [sampleVariance, sampleMean_affine hn, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem measurable_sampleMean {n : ℕ} : Measurable (sampleMean (n := n)) := by
  unfold sampleMean
  fun_prop

theorem measurable_sampleVariance {n : ℕ} : Measurable (sampleVariance (n := n)) := by
  have h := measurable_sampleMean (n := n)
  unfold sampleVariance
  fun_prop

/-- **The `t` distribution is free of the unknown parameters** (Gilboa, p. 67). For a normal sample
with any mean `m` and any standard deviation `s > 0`, the `t` statistic has the law that it has for
standard normal variables. -/
theorem claim_6_3_4_t_statistic {n : ℕ} (hn : 0 < n) (m : ℝ) {s : NNReal} (hs : 0 < s) :
    (normalSample n m s).map (tStatistic m) = (normalSample n 0 1).map (tStatistic 0) := by
  have hmeas : ∀ m : ℝ, Measurable (tStatistic (n := n) m) := fun m ↦ by
    have h1 := measurable_sampleMean (n := n)
    have h2 := measurable_sampleVariance (n := n)
    unfold tStatistic
    fun_prop
  rw [normalSample_eq_map, Measure.map_map (hmeas m) (by fun_prop)]
  congr 1
  funext z
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [Function.comp_apply, tStatistic, sampleMean_affine hn, sampleVariance_affine hn,
    Real.sqrt_mul (sq_nonneg (s : ℝ)), Real.sqrt_sq hs'.le]
  rw [add_sub_cancel_left, sub_zero, mul_div_assoc (s : ℝ) (√_), mul_div_mul_left _ _ hs'.ne']

/-- **The `F` distribution is free of the unknown parameters** (Gilboa, p. 67). For two independent
normal samples with any means and a common standard deviation `s > 0`, the ratio of the sample
variances has the law that it has for standard normal variables. -/
theorem claim_6_3_4_F_statistic {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (m m' : ℝ) {s : NNReal}
    (hs : 0 < s) :
    ((normalSample n m s).prod (normalSample k m' s)).map
        (fun x ↦ sampleVariance x.1 / sampleVariance x.2) =
      ((normalSample n 0 1).prod (normalSample k 0 1)).map
        fun x ↦ sampleVariance x.1 / sampleVariance x.2 := by
  have hP : ∀ (n : ℕ) (m : ℝ) (s : NNReal), IsProbabilityMeasure (normalSample n m s) :=
    fun n m s ↦ by
      unfold normalSample
      infer_instance
  have h1 := measurable_sampleVariance (n := n)
  have h2 := measurable_sampleVariance (n := k)
  rw [normalSample_eq_map n m s, normalSample_eq_map k m' s,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have hs' : (s : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sampleVariance_affine hn,
    sampleVariance_affine hk]
  exact mul_div_mul_left _ _ hs'

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A confidence interval that knows better

Gilboa, Section 6.3.5 (pp. 68-69), the example of DeGroot. Two independent draws come from the
uniform law on an interval of length one with unknown midpoint `t`, and the interval between them
is used as a confidence interval for `t`. This module proves that

* the confidence level is one half for every `t`, and each of the two ways to miss has probability
  one quarter;
* if the draws are more than one half apart, the interval contains `t` for sure;
* given that the draws are at most `d ≤ 1/2` apart, the probability of a hit is `d / (2 - d)`, which
  is 1/1999 for `d = .001`.
-/

namespace Gilboa.StatesEvidence

open MeasureTheory ProbabilityTheory

/-- The uniform law on the interval of length one with midpoint `t`. -/
noncomputable def unitWindow (t : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc (t - 1 / 2) (t + 1 / 2))

/-- The law of two independent draws. -/
noncomputable def twoDraws (t : ℝ) : Measure (ℝ × ℝ) := (unitWindow t).prod (unitWindow t)

theorem unitWindow_prod_real (t : ℝ) (A B : Set ℝ) :
    (twoDraws t).real (A ×ˢ B) = (unitWindow t).real A * (unitWindow t).real B := by
  unfold twoDraws unitWindow
  exact measureReal_prod_prod A B

theorem unitWindow_isProbability (t : ℝ) : IsProbabilityMeasure (unitWindow t) := by
  constructor
  rw [unitWindow, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem twoDraws_isProbability (t : ℝ) : IsProbabilityMeasure (twoDraws t) := by
  have := unitWindow_isProbability t
  rw [twoDraws]
  infer_instance

/-- The event that the interval between the two draws contains `t`. -/
def hitEvent (t : ℝ) : Set (ℝ × ℝ) := {x | t ∈ Set.Icc (min x.1 x.2) (max x.1 x.2)}

/-- The event that the two draws are at most `d` apart. -/
def closeEvent (d : ℝ) : Set (ℝ × ℝ) := {x | |x.1 - x.2| ≤ d}

theorem measurableSet_hitEvent (t : ℝ) : MeasurableSet (hitEvent t) :=
  (measurableSet_le (measurable_fst.min measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.max measurable_snd))

theorem measurableSet_closeEvent (d : ℝ) : MeasurableSet (closeEvent d) :=
  measurableSet_le (by fun_prop) measurable_const

theorem unitWindow_real (t : ℝ) {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : a ≤ b)
    (h : A ∩ Set.Icc (t - 1 / 2) (t + 1 / 2) = Set.Ico a b ∨
      A ∩ Set.Icc (t - 1 / 2) (t + 1 / 2) = Set.Ioc a b) : (unitWindow t).real A = b - a := by
  rw [unitWindow, measureReal_restrict_apply hA]
  rcases h with h | h <;> rw [h, measureReal_def]
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  · rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- **The two ways to miss** (Gilboa, p. 68). The interval misses `t` exactly when both draws are
below `t` or both are above it, and each of these events has probability .25. -/
theorem claim_6_3_5_misses (t : ℝ) :
    (hitEvent t)ᶜ = Set.Iio t ×ˢ Set.Iio t ∪ Set.Ioi t ×ˢ Set.Ioi t ∧
      (twoDraws t).real (Set.Iio t ×ˢ Set.Iio t) = 0.25 ∧
      (twoDraws t).real (Set.Ioi t ×ˢ Set.Ioi t) = 0.25 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [hitEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Icc, min_le_iff,
      le_max_iff, Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_or,
      not_le]
    exact or_comm
  · rw [unitWindow_prod_real, unitWindow_real t measurableSet_Iio
      (a := t - 1 / 2) (b := t) (by linarith) (Or.inl ?_)]
    · norm_num
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩
  · rw [unitWindow_prod_real, unitWindow_real t measurableSet_Ioi
      (a := t) (b := t + 1 / 2) (by linarith) (Or.inr ?_)]
    · norm_num
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith, h2⟩

/-- **The confidence level is 50%** (Gilboa, p. 68), whatever `t` is. -/
theorem claim_6_3_5_confidence_level (t : ℝ) : (twoDraws t).real (hitEvent t) = 0.5 := by
  have := twoDraws_isProbability t
  obtain ⟨h1, h2, h3⟩ := claim_6_3_5_misses t
  have h4 := probReal_compl_eq_one_sub (μ := twoDraws t) (measurableSet_hitEvent t)
  rw [h1, measureReal_union ?_ (measurableSet_Ioi.prod measurableSet_Ioi), h2, h3] at h4
  · norm_num at h4 ⊢
    linarith
  · refine Set.disjoint_left.2 fun x hx hy ↦ ?_
    exact lt_asymm (Set.mem_Iio.1 hx.1) (Set.mem_Ioi.1 hy.1)

theorem twoDraws_support (t : ℝ) :
    ∀ᵐ x ∂twoDraws t, x.1 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) ∧
      x.2 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) := by
  rw [twoDraws, unitWindow, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
  exact hx

/-- **What the sample tells** (Gilboa, p. 68). If both draws are possible for `t` and the interval
misses `t`, the draws are less than one half apart. So draws further apart, like `0` and `0.6`,
reveal that `t` is in the interval; in this case `t` is in `[0.1, 0.5]`. -/
theorem claim_6_3_5_far_apart (t : ℝ) :
    (∀ x : ℝ × ℝ, x.1 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) → x.2 ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) →
      x ∉ hitEvent t → |x.1 - x.2| < 1 / 2) ∧
      ((0 : ℝ) ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) → (0.6 : ℝ) ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) →
        t ∈ Set.Icc 0.1 0.5 ∧ (0, 0.6) ∈ hitEvent t) := by
  constructor
  · intro x h1 h2 h3
    rw [← Set.mem_compl_iff, (claim_6_3_5_misses t).1] at h3
    rw [abs_lt]
    rcases h3 with h3 | h3
    · have h4 := Set.mem_Iio.1 h3.1
      have h5 := Set.mem_Iio.1 h3.2
      constructor <;> linarith [h1.1, h2.1]
    · have h4 := Set.mem_Ioi.1 h3.1
      have h5 := Set.mem_Ioi.1 h3.2
      constructor <;> linarith [h1.2, h2.2]
  · intro h1 h2
    have h3 : 0.1 ≤ t := by
      have := h2.2
      norm_num at this ⊢
      linarith
    have h4 : t ≤ 0.5 := by
      have := h1.1
      norm_num at this ⊢
      linarith
    refine ⟨⟨h3, h4⟩, ?_⟩
    rw [hitEvent, Set.mem_ofPred_eq, min_eq_left (by norm_num), max_eq_right (by norm_num)]
    constructor
    · norm_num at h3 ⊢
      linarith
    · norm_num at h4 ⊢
      linarith

/-- The triangle of pairs with `a ≤ x`, `y ≤ b` and `x + d ≤ y`. -/
theorem triangle_upper (a b d : ℝ) (h : a + d ≤ b) :
    volume.real {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} = (b - a - d) ^ 2 / 2 := by
  have hm : MeasurableSet {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt (measurable_fst.add_const d) measurable_snd))
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2}) =
      (Set.Icc a (b - d)).indicator (fun x ↦ ENNReal.ofReal (b - d - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc a (b - d)
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} =
          Set.Ioc (x + d) b := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hx.1, h.2, h.1⟩⟩
      rw [this, Real.volume_Ioc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | a ≤ x.1 ∧ x.2 ≤ b ∧ x.1 + d < x.2} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by linarith⟩
      rw [this, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (Continuous.integrableOn_Icc (by fun_prop))
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by simpa using hx.2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg (b - d - a)])]
  ring

/-- The triangle of pairs with `x ≤ t ≤ y` and `y ≤ x + d`. -/
theorem triangle_corner (t d : ℝ) (h : 0 ≤ d) :
    volume.real {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} = d ^ 2 / 2 := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} :=
    (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const d)))
  have hs : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d}) =
      (Set.Icc (t - d) t).indicator (fun x ↦ ENNReal.ofReal (x + d - t)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (t - d) t
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} =
          Set.Icc t (x + d) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx.2, h⟩⟩
      rw [this, Real.volume_Icc]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨by linarith, h1⟩
      rw [this, measure_empty]
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [hs]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (Continuous.integrableOn_Icc (by fun_prop))
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      have := hx.1
      simp only [Pi.zero_apply]
      linarith),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  rw [ENNReal.toReal_ofReal (by nlinarith [sq_nonneg d])]
  ring

theorem volume_real_swap {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    volume.real (Prod.swap ⁻¹' A) = volume.real A := by
  have h : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact h.measureReal_preimage hA.nullMeasurableSet

theorem twoDraws_real (t : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    (twoDraws t).real A = volume.real
      (A ∩ Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2)) := by
  rw [twoDraws, unitWindow, Measure.prod_restrict, measureReal_restrict_apply hA]
  rfl

theorem window_finite (t : ℝ) :
    volume (Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2)) ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

/-- The probability that the draws are at most `d` apart. -/
theorem twoDraws_close (t : ℝ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    (twoDraws t).real (closeEvent d) = d * (2 - d) := by
  have := twoDraws_isProbability t
  set U : Set (ℝ × ℝ) := {x | t - 1 / 2 ≤ x.1 ∧ x.2 ≤ t + 1 / 2 ∧ x.1 + d < x.2} with hU
  have hUm : MeasurableSet U :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt (measurable_fst.add_const d) measurable_snd))
  have hUv : volume.real U = (1 - d) ^ 2 / 2 := by
    rw [hU, triangle_upper _ _ _ (by linarith)]
    ring
  have hc : (twoDraws t).real (closeEvent d)ᶜ = (1 - d) ^ 2 := by
    rw [twoDraws_real t _ (measurableSet_closeEvent d).compl]
    have hset : (closeEvent d)ᶜ ∩
        Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2) =
          U ∪ Prod.swap ⁻¹' U := by
      ext x
      simp only [closeEvent, U, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        lt_abs, Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_preimage, Prod.fst_swap,
        Prod.snd_swap]
      constructor
      · rintro ⟨h | h, ⟨h2, h3⟩, h4, h5⟩
        · exact Or.inr ⟨h4, h3, by linarith⟩
        · exact Or.inl ⟨h2, h5, by linarith⟩
      · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
        · exact ⟨Or.inr (by linarith), ⟨h2, by linarith⟩, by linarith, h3⟩
        · exact ⟨Or.inl (by linarith), ⟨by linarith, h3⟩, h2, by linarith⟩
    have hfin : volume (U ∪ Prod.swap ⁻¹' U) ≠ ⊤ :=
      ne_top_of_le_ne_top (window_finite t) (measure_mono (hset ▸ Set.inter_subset_right))
    rw [hset, measureReal_union ?_ (measurable_swap hUm)
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left))
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right)),
      volume_real_swap hUm, hUv]
    · ring
    · refine Set.disjoint_left.2 fun x hx hy ↦ ?_
      have h2 := hx.2.2
      have h3 := hy.2.2
      simp only [Prod.fst_swap, Prod.snd_swap] at h3
      linarith
  have h := probReal_compl_eq_one_sub (μ := twoDraws t) (measurableSet_closeEvent d)
  rw [hc] at h
  linarith

/-- The probability that the draws are at most `d` apart and the interval between them contains
`t`. -/
theorem twoDraws_close_hit (t : ℝ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 2) :
    (twoDraws t).real (closeEvent d ∩ hitEvent t) = d ^ 2 := by
  set T : Set (ℝ × ℝ) := {x | x.1 ≤ t ∧ t ≤ x.2 ∧ x.2 ≤ x.1 + d} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const d)))
  rw [twoDraws_real t _ ((measurableSet_closeEvent d).inter (measurableSet_hitEvent t))]
  have hset : closeEvent d ∩ hitEvent t ∩
      Set.Icc (t - 1 / 2) (t + 1 / 2) ×ˢ Set.Icc (t - 1 / 2) (t + 1 / 2) =
        T ∪ Prod.swap ⁻¹' T := by
    ext x
    simp only [closeEvent, hitEvent, T, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le,
      Set.mem_prod, Set.mem_Icc, Set.mem_union, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap,
      min_le_iff, le_max_iff]
    constructor
    · rintro ⟨⟨⟨h2, h3⟩, h4 | h4, h5 | h5⟩, -⟩
      · rcases le_total t x.2 with h6 | h6
        · exact Or.inl ⟨h4, h6, by linarith⟩
        · exact Or.inr ⟨h6, h5, by linarith⟩
      · exact Or.inl ⟨h4, h5, by linarith⟩
      · exact Or.inr ⟨h4, h5, by linarith⟩
      · rcases le_total t x.1 with h6 | h6
        · exact Or.inr ⟨h4, h6, by linarith⟩
        · exact Or.inl ⟨h6, h5, by linarith⟩
    · rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩)
      · exact ⟨⟨⟨by linarith, by linarith⟩, Or.inl h2, Or.inr h3⟩,
          ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · exact ⟨⟨⟨by linarith, by linarith⟩, Or.inr h2, Or.inl h3⟩,
          ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hfin : volume (T ∪ Prod.swap ⁻¹' T) ≠ ⊤ :=
    ne_top_of_le_ne_top (window_finite t) (measure_mono (hset ▸ Set.inter_subset_right))
  have hpoint : volume.real (T ∩ Prod.swap ⁻¹' T) = 0 := by
    have h2 : T ∩ Prod.swap ⁻¹' T ⊆ {(t, t)} := by
      rintro x ⟨hx, hy⟩
      exact Prod.ext (le_antisymm hx.1 hy.2.1) (le_antisymm hy.1 hx.2.1)
    have h3 : volume ({(t, t)} : Set (ℝ × ℝ)) = 0 := by
      rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod]
      simp
    rw [measureReal_def, measure_mono_null h2 h3, ENNReal.toReal_zero]
  have h := measureReal_union_add_inter (μ := volume) (s := T) (measurable_swap hTm)
    (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left))
    (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right))
  rw [hpoint, volume_real_swap hTm, hT, triangle_corner t d h0, ← hT] at h
  rw [hset]
  linarith

theorem draws_cond_real {A B : Set (ℝ × ℝ)} (t : ℝ) (hA : MeasurableSet A) :
    (cond (twoDraws t) A).real B = (twoDraws t).real (A ∩ B) / (twoDraws t).real A := by
  rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- **Hits for sure** (Gilboa, p. 68). Given that the draws are more than one half apart, an event
of probability one quarter, the interval contains `t` with probability one. -/
theorem claim_6_3_5_certain_hit (t : ℝ) :
    (twoDraws t).real (closeEvent (1 / 2))ᶜ = 0.25 ∧
      (cond (twoDraws t) (closeEvent (1 / 2))ᶜ).real (hitEvent t) = 1 := by
  have := twoDraws_isProbability t
  have h1 : (twoDraws t).real (closeEvent (1 / 2))ᶜ = 0.25 := by
    rw [probReal_compl_eq_one_sub (measurableSet_closeEvent _),
      twoDraws_close t (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h1, ?_⟩
  have h2 : ((closeEvent (1 / 2))ᶜ ∩ hitEvent t : Set (ℝ × ℝ)) =ᵐ[twoDraws t]
      (closeEvent (1 / 2))ᶜ := by
    filter_upwards [twoDraws_support t] with x hx
    refine propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    by_contra h3
    exact h (le_of_lt ((claim_6_3_5_far_apart t).1 x hx.1 hx.2 h3))
  rw [draws_cond_real t (measurableSet_closeEvent _).compl, measureReal_congr h2, h1]
  norm_num

/-- **Lucky hits** (Gilboa, pp. 68-69). Given that the draws are at most `d ≤ 1/2` apart, the
probability that the interval contains `t` is `d / (2 - d)`; for `d = 0.001` it is 1/1999. -/
theorem claim_6_3_5_close_draws (t : ℝ) :
    (∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
      (cond (twoDraws t) (closeEvent d)).real (hitEvent t) = d / (2 - d)) ∧
      (cond (twoDraws t) (closeEvent 0.001)).real (hitEvent t) = 1 / 1999 := by
  have h : ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
      (cond (twoDraws t) (closeEvent d)).real (hitEvent t) = d / (2 - d) := by
    intro d h0 h1
    rw [draws_cond_real t (measurableSet_closeEvent d), twoDraws_close_hit t h0.le h1,
      twoDraws_close t h0.le (by linarith), sq, mul_div_mul_left _ _ h0.ne']
  refine ⟨h, ?_⟩
  rw [h 0.001 (by norm_num) (by norm_num)]
  norm_num

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hypothesis tests and Bayesian beliefs

Gilboa, Section 6.3.6 (pp. 69-72), as far as it has mathematical content. A test of level `a` is a
rejection region whose probability under the null hypothesis is at most `a`. The module gives
evidence that rejects neither hypothesis, whichever is taken as the default; shows that a prior of
zero or one is never moved by evidence; and shows that the same evidence is compatible with a very
high posterior probability of guilt, the gap between an official declaration and a belief.
-/

namespace Gilboa.StatesEvidence

/-- The joint law of guilt (`true` is guilty) and the evidence, for the prior probability `g` of
guilt and the laws `P₁`, `P₀` of the evidence for guilty and innocent defendants. -/
def trialPrior {E : Type*} [Fintype E] (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) (P₁ P₀ : Prior E) :
    Prior (Bool × E) where
  weight s := bif s.1 then g * P₁.weight s.2 else (1 - g) * P₀.weight s.2
  weight_nonneg s := by
    rcases s with ⟨_ | _, e⟩
    · exact mul_nonneg (by linarith) (P₀.weight_nonneg e)
    · exact mul_nonneg h0 (P₁.weight_nonneg e)
  weight_sum := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← Finset.mul_sum,
      P₁.weight_sum, P₀.weight_sum]
    ring

/-- The posterior probability of guilt after the evidence `e`. -/
noncomputable def posteriorGuilt {E : Type*} [Fintype E] [DecidableEq E] (g : ℝ) (h0 : 0 ≤ g)
    (h1 : g ≤ 1) (P₁ P₀ : Prior E) (e : E) : ℝ :=
  (trialPrior g h0 h1 P₁ P₀).condProb (fun s ↦ s.1 = true) (fun s ↦ s.2 = e)

/-- **Bayes' rule in court** (Gilboa, p. 70). -/
theorem claim_6_3_6_posterior {E : Type*} [Fintype E] [DecidableEq E] {g : ℝ} (h0 : 0 ≤ g)
    (h1 : g ≤ 1) (P₁ P₀ : Prior E) (e : E) :
    posteriorGuilt g h0 h1 P₁ P₀ e =
      g * P₁.weight e / (g * P₁.weight e + (1 - g) * P₀.weight e) := by
  simp [posteriorGuilt, Prior.condProb, Prior.prior_prob_eq_sum_ite, trialPrior,
    Fintype.sum_prod_type]

/-- **A closed mind** (Gilboa, p. 70). If the prior probability of guilt is one, it stays one after
any evidence of positive probability, and if it is zero, it stays zero. -/
theorem claim_6_3_6_closed_mind {E : Type*} [Fintype E] [DecidableEq E] (P₁ P₀ : Prior E)
    (e : E) :
    (0 < P₁.weight e → posteriorGuilt 1 zero_le_one le_rfl P₁ P₀ e = 1) ∧
      posteriorGuilt 0 le_rfl zero_le_one P₁ P₀ e = 0 := by
  rw [claim_6_3_6_posterior, claim_6_3_6_posterior]
  constructor
  · intro h
    simp [h.ne']
  · simp

/-- The laws of three pieces of evidence in the example: number 0 is typical of innocence, number 2
of guilt, and number 1 is as likely under both. -/
noncomputable def innocentEvidence : Prior (Fin 3) where
  weight := ![0.89, 0.1, 0.01]
  weight_nonneg i := by fin_cases i <;> norm_num
  weight_sum := by norm_num [Fin.sum_univ_three]

/-- The law of the evidence for a guilty defendant. -/
noncomputable def guiltyEvidence : Prior (Fin 3) where
  weight := ![0.01, 0.1, 0.89]
  weight_nonneg i := by fin_cases i <;> norm_num
  weight_sum := by norm_num [Fin.sum_univ_three]

/-- A region of probability at most `a` contains no outcome of larger probability. -/
theorem not_mem_of_level {E : Type*} [Fintype E] (P : Prior E) {a : ℝ} {e : E}
    (he : a < P.weight e) (R : E → Prop) [DecidablePred R] (hR : P.prob R ≤ a) : ¬ R e := by
  intro h
  have h1 : P.weight e ≤ P.prob R := by
    rw [Prior.prob]
    exact Finset.single_le_sum (fun s _ ↦ P.weight_nonneg s) (by simp [h])
  linarith

/-- **Neither hypothesis can be rejected** (Gilboa, p. 70). In the example, tests at the 5% level
can reject innocence (after evidence 2) and can reject guilt (after evidence 0); but after
evidence 1 no test at this level rejects innocence, and with the roles exchanged none rejects
guilt. -/
theorem claim_6_3_6_neither_rejected :
    (innocentEvidence.prob (fun e ↦ e = 2) ≤ 0.05 ∧ guiltyEvidence.prob (fun e ↦ e = 0) ≤ 0.05) ∧
      (∀ (R : Fin 3 → Prop) [DecidablePred R], innocentEvidence.prob R ≤ 0.05 → ¬ R 1) ∧
      ∀ (R : Fin 3 → Prop) [DecidablePred R], guiltyEvidence.prob R ≤ 0.05 → ¬ R 1 := by
  refine ⟨⟨?_, ?_⟩, fun R _ hR ↦ ?_, fun R _ hR ↦ ?_⟩
  · simp [Prior.prior_prob_eq_sum_ite, innocentEvidence]
    norm_num
  · simp [Prior.prior_prob_eq_sum_ite, guiltyEvidence]
    norm_num
  · exact not_mem_of_level _ (by norm_num [innocentEvidence]) R hR
  · exact not_mem_of_level _ (by norm_num [guiltyEvidence]) R hR

/-- **Two questions with two answers** (Gilboa, pp. 70-71). After the inconclusive evidence, the
posterior probability of guilt equals the prior probability. So a person with other information,
with a prior of 99%, is still 99% sure of guilt, although no test at the 5% level establishes
it. -/
theorem claim_6_3_6_belief_and_declaration :
    (∀ (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1),
      posteriorGuilt g h0 h1 guiltyEvidence innocentEvidence 1 = g) ∧
      ∀ (R : Fin 3 → Prop) [DecidablePred R], innocentEvidence.prob R ≤ 0.05 → ¬ R 1 := by
  refine ⟨fun g h0 h1 ↦ ?_, claim_6_3_6_neither_rejected.2.1⟩
  rw [claim_6_3_6_posterior]
  simp only [guiltyEvidence, innocentEvidence, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Newcomb's paradox and states as functions

Gilboa, Section 12.1 (pp. 162-166). An act is `true` for Greedy (both boxes) and `false` for Modest
(the opaque box only). In the first model the state says whether the opaque box contains the
million; in the second a state is a function from acts to outcomes. This module proves dominance in
the first model and its failure in the second, what the observations say about the states, the
condition on beliefs under which Modest is better, and the counts and the explosion of
cardinalities of Section 12.1.3.
-/

namespace Gilboa.StatesEvidence

/-- The money received by act `a` when `m` says whether the million is in the opaque box. -/
def boxMoney (a m : Bool) : ℝ := (if m then 1000000 else 0) + if a then 1000 else 0

/-- A state as a function from acts to outcomes: `s a` says whether the million is found by `a`. -/
abbrev CausalState := Bool → Bool

/-- The payoff of act `a` in the causal state `s`. -/
def causalMoney (a : Bool) (s : CausalState) : ℝ := boxMoney a (s a)

/-- The state named `(g, m)` in the text: `g` for the greedy and `m` for the modest. -/
def stateOf (g m : Bool) : CausalState := fun a ↦ bif a then g else m

/-- **The first matrix** (Gilboa, p. 163), and in it Greedy dominates Modest: it pays 1000 more in
each state. -/
theorem claim_12_1_1_dominance :
    (boxMoney true true = 1001000 ∧ boxMoney true false = 1000 ∧
      boxMoney false true = 1000000 ∧ boxMoney false false = 0) ∧
      ∀ m, boxMoney false m < boxMoney true m := by
  refine ⟨by norm_num [boxMoney], fun m ↦ ?_⟩
  cases m <;> norm_num [boxMoney]

/-- **The second matrix** (Gilboa, p. 164): the payoffs in the states `(1,1)`, `(1,0)`, `(0,1)` and
`(0,0)`. -/
theorem claim_12_1_2_matrix :
    (causalMoney true (stateOf true true) = 1001000 ∧
      causalMoney true (stateOf true false) = 1001000 ∧
      causalMoney true (stateOf false true) = 1000 ∧
      causalMoney true (stateOf false false) = 1000) ∧
      causalMoney false (stateOf true true) = 1000000 ∧
      causalMoney false (stateOf true false) = 0 ∧
      causalMoney false (stateOf false true) = 1000000 ∧
      causalMoney false (stateOf false false) = 0 := by
  norm_num [causalMoney, boxMoney, stateOf]

theorem causalState_cases (s : CausalState) : s = stateOf (s true) (s false) := by
  funext a
  cases a <;> rfl

/-- **No dominance** (Gilboa, p. 165). In the second matrix Modest is better in the state `(0, 1)`,
and only there. -/
theorem claim_12_1_2_no_dominance (s : CausalState) :
    causalMoney true s < causalMoney false s ↔ s = stateOf false true := by
  constructor
  · intro h
    rw [causalState_cases s] at h ⊢
    cases hg : s true <;> cases hm : s false <;> rw [hg, hm] at h <;>
      first
        | rfl
        | (exfalso; norm_num [causalMoney, boxMoney, stateOf] at h)
  · rintro rfl
    norm_num [causalMoney, boxMoney, stateOf]

/-- **The states of the first model** (Gilboa, p. 164): they are the causal states in which the
content of the box does not depend on the act, `(1, 1)` and `(0, 0)`. -/
theorem claim_12_1_2_first_model (s : CausalState) :
    s true = s false ↔ s = stateOf true true ∨ s = stateOf false false := by
  revert s
  decide

/-- **How many states** (Gilboa, p. 164): with two acts and four outcomes there are `4² = 16`
states, and with two outcomes there are four. -/
theorem claim_12_1_2_number_of_states :
    Fintype.card (Bool → Fin 4) = 4 ^ 2 ∧ Fintype.card (Bool → Fin 4) = 16 ∧
      Fintype.card CausalState = 4 := by
  simp

/-- An observed player: the act, and whether the player found the million. The regularity of
p. 162 is that the greedy find nothing and the modest the million. -/
def FitsRegularity (d : List (Bool × Bool)) : Prop := ∀ x ∈ d, x.2 = !x.1

/-- **One state fits the observations** (Gilboa, p. 165). If the state is selected once and for all
and both acts were observed, always with the regularity, then `(0, 1)` is the only state consistent
with the data. -/
theorem claim_12_1_2_only_consistent_state {d : List (Bool × Bool)} (hd : FitsRegularity d)
    (hboth : ∀ a, ∃ x ∈ d, x.1 = a) (s : CausalState) :
    (∀ x ∈ d, s x.1 = x.2) ↔ s = stateOf false true := by
  constructor
  · intro h
    funext a
    obtain ⟨x, hx, rfl⟩ := hboth a
    rw [h x hx, hd x hx]
    cases x.1 <;> rfl
  · rintro rfl x hx
    rw [hd x hx]
    cases x.1 <;> rfl

/-- **Updating on the observations** (Gilboa, p. 165). Every prior that gives the state `(0, 1)`
positive probability gives it probability one after such data. -/
theorem claim_12_1_2_posterior_one {d : List (Bool × Bool)} (hd : FitsRegularity d)
    (hboth : ∀ a, ∃ x ∈ d, x.1 = a) (P : Prior CausalState)
    (hP : 0 < P.weight (stateOf false true)) :
    P.condProb (fun s ↦ s = stateOf false true) (fun s ↦ ∀ x ∈ d, s x.1 = x.2) = 1 := by
  have h1 : P.prob (fun s ↦ ∀ x ∈ d, s x.1 = x.2) = P.weight (stateOf false true) := by
    rw [P.prior_prob_congr (B := fun s ↦ s = stateOf false true)
      (claim_12_1_2_only_consistent_state hd hboth), Prior.prior_prob_eq_sum_ite]
    simp
  have h2 : P.prob (fun s ↦ s = stateOf false true ∧ ∀ x ∈ d, s x.1 = x.2) =
      P.weight (stateOf false true) := by
    rw [← h1]
    exact P.prior_prob_congr fun s ↦
      ⟨fun h ↦ h.2, fun h ↦ ⟨(claim_12_1_2_only_consistent_state hd hboth s).1 h, h⟩⟩
  rw [Prior.condProb, h1, h2, div_self hP.ne']

/-- The likelihood of the data when the state is drawn afresh for each player from `P`. -/
noncomputable def dataLikelihood (P : Prior CausalState) (d : List (Bool × Bool)) : ℝ :=
  (d.map fun x ↦ P.prob fun s ↦ s x.1 = x.2).prod

theorem prob_eq_one_iff_weight {S : Type*} [Fintype S] (P : Prior S) (s : S) :
    P.weight s = 1 ↔ ∀ t, t ≠ s → P.weight t = 0 := by
  classical
  have h := P.weight_sum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h
  constructor
  · intro h1 t ht
    have h2 : ∑ x ∈ Finset.univ.erase s, P.weight x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ P.weight_nonneg x).1 h2 t (by simp [ht])
  · intro h1
    rw [Finset.sum_eq_zero fun x hx ↦ h1 x (Finset.ne_of_mem_erase hx)] at h
    linarith

/-- **The likelihood of the state `(0, 1)`** (Gilboa, p. 165). If the state is drawn independently
for each player, the data have likelihood at most one, and likelihood one only for the distribution
that gives `(0, 1)` probability one. -/
theorem claim_12_1_2_maximum_likelihood {d : List (Bool × Bool)} (hd : FitsRegularity d)
    (hboth : ∀ a, ∃ x ∈ d, x.1 = a) (P : Prior CausalState) :
    dataLikelihood P d ≤ 1 ∧
      (dataLikelihood P d = 1 ↔ P.weight (stateOf false true) = 1) := by
  have hle : ∀ d : List (Bool × Bool), 0 ≤ dataLikelihood P d ∧ dataLikelihood P d ≤ 1 := by
    intro d
    induction d with
    | nil => simp [dataLikelihood]
    | cons x d ih =>
      simp only [dataLikelihood, List.map_cons, List.prod_cons] at ih ⊢
      exact ⟨mul_nonneg (P.prior_prob_nonneg _) ih.1,
        (mul_le_of_le_one_left ih.1 (P.prior_prob_le_one _)).trans ih.2⟩
  have hone : ∀ d : List (Bool × Bool), dataLikelihood P d = 1 →
      ∀ x ∈ d, P.prob (fun s ↦ s x.1 = x.2) = 1 := by
    intro d
    induction d with
    | nil => simp
    | cons x d ih =>
      intro h y hy
      have h1 := hle d
      have h2 := P.prior_prob_le_one fun s ↦ s x.1 = x.2
      have h3 := P.prior_prob_nonneg fun s ↦ s x.1 = x.2
      simp only [dataLikelihood, List.map_cons, List.prod_cons] at h h1 ih
      have h4 : P.prob (fun s ↦ s x.1 = x.2) = 1 := by nlinarith
      rw [h4, one_mul] at h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h4
      · exact ih h y hy
  refine ⟨(hle d).2, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (prob_eq_one_iff_weight P _).2 fun t ht ↦ ?_
    have h1 : ∃ a, t a ≠ stateOf false true a := by
      by_contra h2
      push Not at h2
      exact ht (funext h2)
    obtain ⟨a, ha⟩ := h1
    obtain ⟨x, hx, rfl⟩ := hboth a
    have h2 := P.prior_prob_not fun s ↦ s x.1 = x.2
    rw [hone d h x hx, sub_self, Prior.prob] at h2
    refine (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ P.weight_nonneg x).1 h2 t ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hd x hx]
    intro h3
    refine ha (h3.trans ?_)
    cases x.1 <;> rfl
  · have h0 := (prob_eq_one_iff_weight P _).1 h
    refine List.prod_eq_one fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine le_antisymm (P.prior_prob_le_one _) ?_
    rw [← h, Prior.prob]
    refine Finset.single_le_sum (fun s _ ↦ P.weight_nonneg s) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hd x hx]
    cases x.1 <;> rfl

/-- The advantage of Modest over Greedy in expected payoff. -/
def modestAdvantage (P : Prior CausalState) : ℝ :=
  P.expect (causalMoney false) - P.expect (causalMoney true)

theorem sum_causalState (f : CausalState → ℝ) :
    ∑ s, f s = f (stateOf true true) + f (stateOf true false) + f (stateOf false true) +
      f (stateOf false false) := by
  have h : (Finset.univ : Finset CausalState) =
      {stateOf true true, stateOf true false, stateOf false true, stateOf false false} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **When modesty pays** (Gilboa, p. 165). For a decision maker who maximizes expected money,
Modest is better exactly when the probability of `(0, 1)` exceeds that of `(1, 0)` by more than
1/1000. In particular it is worse whenever the act has no influence on the box. -/
theorem claim_12_1_2_when_modest (P : Prior CausalState) :
    (0 < modestAdvantage P ↔
      1 / 1000 < P.weight (stateOf false true) - P.weight (stateOf true false)) ∧
      ((∀ s, 0 < P.weight s → s true = s false) → modestAdvantage P = -1000) := by
  have h : modestAdvantage P = 1000000 *
      (P.weight (stateOf false true) - P.weight (stateOf true false)) - 1000 := by
    have h1 := P.weight_sum
    obtain ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ := claim_12_1_2_matrix
    rw [sum_causalState] at h1
    simp only [modestAdvantage, Prior.expect, sum_causalState, a1, a2, a3, a4, b1, b2, b3, b4]
    linear_combination (-1000) * h1
  rw [h]
  refine ⟨by constructor <;> intro _ <;> linarith, fun h1 ↦ ?_⟩
  have h2 : ∀ s : CausalState, s true ≠ s false → P.weight s = 0 := fun s hs ↦
    le_antisymm (not_lt.1 fun h3 ↦ hs (h1 s h3)) (P.weight_nonneg s)
  rw [h2 _ (by decide), h2 _ (by decide)]
  norm_num

/-- The mixture of two priors. -/
def mixPrior {S : Type*} [Fintype S] (P Q : Prior S) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Prior S where
  weight s := (1 - t) * P.weight s + t * Q.weight s
  weight_nonneg s := add_nonneg (mul_nonneg (by linarith) (P.weight_nonneg s))
    (mul_nonneg h0 (Q.weight_nonneg s))
  weight_sum := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.weight_sum, Q.weight_sum]
    ring

/-- **One comparison does not determine the probability** (Gilboa, p. 165). The probabilities on
the four states form a set of dimension three (their differences are the vectors with sum zero),
and for every probability under which Modest is better there is another one under which it is
better as well. -/
theorem claim_12_1_3_not_unique :
    Module.finrank ℝ (LinearMap.ker (∑ s : CausalState, LinearMap.proj (R := ℝ)
      (φ := fun _ : CausalState ↦ ℝ) s)) = 3 ∧
      ∀ P : Prior CausalState, 0 < modestAdvantage P →
        ∃ Q : Prior CausalState, Q.weight ≠ P.weight ∧ 0 < modestAdvantage Q := by
  constructor
  · set f : (CausalState → ℝ) →ₗ[ℝ] ℝ := ∑ s : CausalState, LinearMap.proj s with hf
    have hsurj : Function.Surjective f := by
      intro r
      refine ⟨Pi.single (stateOf true true) r, ?_⟩
      simp [hf]
    have h := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, claim_12_1_2_number_of_states.2.2] at h
    omega
  · intro P hP
    rw [(claim_12_1_2_when_modest P).1] at hP
    have hle : P.weight (stateOf false true) ≤ 1 := by
      rw [← P.weight_sum]
      exact Finset.single_le_sum (fun s _ ↦ P.weight_nonneg s) (Finset.mem_univ _)
    have hnn := P.weight_nonneg (stateOf true false)
    set D := P.weight (stateOf false true) - P.weight (stateOf true false) with hD
    refine ⟨mixPrior P (uniformPrior CausalState) ((D - 1 / 1000) / 2) (by linarith)
      (by linarith), fun h ↦ ?_, ?_⟩
    · have h1 := congrFun h (stateOf false true)
      have h2 := congrFun h (stateOf true false)
      simp only [mixPrior, uniformPrior] at h1 h2
      have h3 : (D - 1 / 1000) / 2 * D = 0 := by
        rw [hD] at h1 h2 ⊢
        linear_combination h2 - h1
      rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
    · rw [(claim_12_1_2_when_modest _).1]
      simp only [mixPrior, uniformPrior]
      nlinarith

/-- **Conceivable acts** (Gilboa, pp. 165-166). With two acts and two outcomes there are 16
functions from states to outcomes, hence 120 comparisons, of which one is between the two actual
acts. -/
theorem claim_12_1_3_conceivable_acts :
    Fintype.card (CausalState → Bool) = 16 ∧ Nat.choose 16 2 = 120 ∧
      Nat.choose (Fintype.card Bool) 2 = 1 := by
  refine ⟨by simp, by decide, by decide⟩

/-- An actual act as a function from states to outcomes. -/
def actualAct {A X : Type*} (a : A) : (A → X) → X := fun s ↦ s a

/-- **The explosion of the model** (Gilboa, p. 166). If there are at least two outcomes, then for
any set of acts, finite or infinite, different acts remain different as functions on the states
`X^A`; there are more states than acts and more conceivable acts than states. So adding the
conceivable acts to the acts never ends. -/
theorem claim_12_1_3_explosion {A X : Type} [Nontrivial X] :
    Function.Injective (actualAct (A := A) (X := X)) ∧
      Cardinal.mk A < Cardinal.mk (A → X) ∧ Cardinal.mk (A → X) < Cardinal.mk ((A → X) → X) := by
  have key : ∀ B : Type, Cardinal.mk B < Cardinal.mk (B → X) := by
    intro B
    rw [← Cardinal.power_def]
    exact Cardinal.cantor' _ (Cardinal.one_lt_iff_nontrivial.2 inferInstance)
  refine ⟨fun a b h ↦ ?_, key A, key _⟩
  classical
  by_contra hab
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h1 := congrFun h fun c ↦ if c = a then x else y
  simp only [actualAct, ite_true, Ne.symm hab, ite_false] at h1
  exact hxy h1

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Hempel's paradox of confirmation

Gilboa, Section 12.2 (pp. 166-172). Each of finitely many objects is a raven or not and black or
not, and a state describes all of them. The module proves that the rule and its contrapositive are
the same event, computes the effect of an observation on the probability of the rule and says when
it is an increase, treats the red herring, repeated tests and the ornithologist, computes Good's
variation with the printed table and a version in which the rule is not vacuous, and gives an
example against Hempel's axiom.
-/

namespace Gilboa.StatesEvidence

/-- The status of an object: the first entry says whether it is a raven, the second whether it is
black. -/
abbrev ObjectStatus := Bool × Bool

/-- The event `C_i` that object `i` is not a counterexample: it is not a raven that is not black
(Gilboa, p. 167). -/
abbrev confirmsRule {A : Type*} (i : A) (s : A → ObjectStatus) : Prop := s i ≠ (true, false)

/-- The event `C` that all ravens are black (Gilboa, p. 168). -/
abbrev ravenRule {A : Type*} (s : A → ObjectStatus) : Prop := ∀ i, confirmsRule i s

/-- **Two formulations of one event** (Gilboa, pp. 166-168). The rule `C` holds in a state exactly
when all ravens are black, and exactly when all that is not black is not a raven. -/
theorem claim_12_2_2_contrapositive {A : Type*} (s : A → ObjectStatus) :
    (ravenRule s ↔ ∀ i, (s i).1 = true → (s i).2 = true) ∧
      (ravenRule s ↔ ∀ i, ¬ (s i).2 = true → ¬ (s i).1 = true) := by
  constructor <;>
  · refine forall_congr' fun i ↦ ?_
    unfold confirmsRule
    generalize s i = x
    revert x
    decide

theorem condProb_of_imp {S : Type*} [Fintype S] (P : Prior S) (C D : S → Prop) [DecidablePred C]
    [DecidablePred D] (h : ∀ s, C s → D s) : P.condProb C D = P.prob C / P.prob D := by
  rw [Prior.condProb, P.prior_prob_congr (B := C) fun s ↦ ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, h s h1⟩⟩]

/-- An implication of a theory, when observed, cannot lower the probability of the theory, and
raises it exactly when the theory has positive probability and the observation was not certain. -/
theorem claim_12_2_3_consequence {S : Type*} [Fintype S] (P : Prior S) (C D : S → Prop)
    [DecidablePred C] [DecidablePred D] (h : ∀ s, C s → D s) :
    P.prob C ≤ P.condProb C D ∧
      (P.prob C < P.condProb C D ↔ 0 < P.prob C ∧ P.prob D < 1) := by
  rw [condProb_of_imp P C D h]
  have hCD : P.prob C ≤ P.prob D := P.prior_prob_mono h
  have hC := P.prior_prob_nonneg C
  have hD := P.prior_prob_le_one D
  rcases hC.eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have hD0 : 0 < P.prob D := lt_of_lt_of_le h0 hCD
    refine ⟨(le_div_iff₀ hD0).2 (by nlinarith), ?_⟩
    rw [lt_div_iff₀ hD0]
    constructor
    · intro h1
      exact ⟨h0, by nlinarith⟩
    · rintro ⟨-, h1⟩
      nlinarith

/-- **What a confirming observation does** (Gilboa, p. 168). Observing that object `i` is not a
counterexample gives the rule the probability `P(C) / P(C_i)`, which is at least `P(C)`. It is
strictly larger if and only if `P(C_i) < 1` and the rule had positive probability before. -/
theorem claim_12_2_3_confirmation {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) :
    P.condProb ravenRule (confirmsRule i) = P.prob ravenRule / P.prob (confirmsRule i) ∧
      P.prob ravenRule ≤ P.condProb ravenRule (confirmsRule i) ∧
      (P.prob ravenRule < P.condProb ravenRule (confirmsRule i) ↔
        0 < P.prob ravenRule ∧ P.prob (confirmsRule i) < 1) :=
  ⟨condProb_of_imp P _ _ fun _ h ↦ h i, claim_12_2_3_consequence P _ _ fun _ h ↦ h i⟩

/-- **A counterexample refutes the rule** (Gilboa, p. 166). -/
theorem claim_12_2_1_refutation {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) :
    P.condProb ravenRule (fun s ↦ ¬ confirmsRule i s) = 0 := by
  have h : P.prob (fun s ↦ ravenRule s ∧ ¬ confirmsRule i s) = 0 := by
    rw [P.prior_prob_congr (B := fun _ ↦ ¬ True) fun s ↦ by
      simpa using fun h : ravenRule s ↦ h i, P.prior_prob_not, P.prior_prob_true, sub_self]
  rw [Prior.condProb, h, zero_div]

/-- **More ravens tested, stronger belief** (Gilboa, p. 166). The probability of the rule given that
the objects in a set are not counterexamples increases with the set. -/
theorem claim_12_2_1_more_tests {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) {T U : Finset A} (hTU : T ⊆ U) :
    P.condProb ravenRule (fun s ↦ ∀ i ∈ T, confirmsRule i s) ≤
      P.condProb ravenRule (fun s ↦ ∀ i ∈ U, confirmsRule i s) := by
  rw [condProb_of_imp P _ _ fun s h i _ ↦ h i, condProb_of_imp P _ _ fun s h i _ ↦ h i]
  have h1 : P.prob ravenRule ≤ P.prob fun s ↦ ∀ i ∈ U, confirmsRule i s :=
    P.prior_prob_mono fun s h i _ ↦ h i
  have h2 : (P.prob fun s ↦ ∀ i ∈ U, confirmsRule i s) ≤
      P.prob fun s ↦ ∀ i ∈ T, confirmsRule i s :=
    P.prior_prob_mono fun s h i hi ↦ h i (hTU hi)
  rcases (P.prior_prob_nonneg ravenRule).eq_or_lt with h0 | h0
  · rw [← h0, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left h0.le (lt_of_lt_of_le h0 h1) h2

/-- **The red herring** (Gilboa, pp. 168-169). If object `i` is known not to be a raven, then it is
known not to be a counterexample, and observing this leaves the probability of the rule as it
was. -/
theorem claim_12_2_4_red_herring {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) (h : P.prob (fun s ↦ (s i).1 = true) = 0) :
    P.prob (confirmsRule i) = 1 ∧
      P.condProb ravenRule (confirmsRule i) = P.prob ravenRule := by
  have h1 : P.prob (confirmsRule i) = 1 := by
    have h2 := P.prior_prob_not (confirmsRule i)
    have h3 : P.prob (fun s ↦ ¬ confirmsRule i s) ≤ P.prob (fun s ↦ (s i).1 = true) :=
      P.prior_prob_mono fun s hs ↦ by
        have h4 : s i = (true, false) := not_not.1 hs
        rw [h4]
    have h5 := P.prior_prob_nonneg fun s ↦ ¬ confirmsRule i s
    linarith
  refine ⟨h1, ?_⟩
  rw [(claim_12_2_3_confirmation P i).1, h1, div_one]

/-- The belief after learning the event `B`. -/
noncomputable def updatedPrior {S : Type*} [Fintype S] (P : Prior S) (B : S → Prop)
    [DecidablePred B] (hB : 0 < P.prob B) : Prior S where
  weight s := (if B s then P.weight s else 0) / P.prob B
  weight_nonneg s := by
    refine div_nonneg ?_ hB.le
    split_ifs
    · exact P.weight_nonneg s
    · exact le_rfl
  weight_sum := by
    rw [← Finset.sum_div, ← P.prior_prob_eq_sum_ite, div_self hB.ne']

theorem updatedPrior_prob {S : Type*} [Fintype S] (P : Prior S) (B : S → Prop)
    [DecidablePred B] (hB : 0 < P.prob B) (D : S → Prop) [DecidablePred D] :
    (updatedPrior P B hB).prob D = P.condProb D B := by
  rw [Prior.condProb, Prior.prior_prob_eq_sum_ite, Prior.prior_prob_eq_sum_ite, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h1 : D s <;> by_cases h2 : B s <;> simp [updatedPrior, h1, h2]

/-- **Testing the same raven again** (Gilboa, p. 169). After observing `C_i`, the event `C_i` has
probability one, and observing it again does not change the probability of the rule. -/
theorem claim_12_2_4_same_raven_again {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) (h : 0 < P.prob (confirmsRule i)) :
    (updatedPrior P (confirmsRule i) h).prob (confirmsRule i) = 1 ∧
      (updatedPrior P (confirmsRule i) h).condProb ravenRule (confirmsRule i) =
        (updatedPrior P (confirmsRule i) h).prob ravenRule := by
  have h1 : (updatedPrior P (confirmsRule i) h).prob (confirmsRule i) = 1 := by
    rw [updatedPrior_prob, condProb_of_imp P _ _ fun _ h ↦ h, div_self h.ne']
  refine ⟨h1, ?_⟩
  rw [(claim_12_2_3_confirmation _ i).1, h1, div_one]

/-- **The ornithologist** (Gilboa, p. 169). Take an object known not to be black. Learning that it
is not a raven raises the probability of the rule if and only if the rule was possible and the
object might have been a raven. So testing the contrapositive is not the problem. -/
theorem claim_12_2_4_ornithologist {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prior (A → ObjectStatus)) (i : A) (h : 0 < P.prob fun s ↦ (s i).2 = false) :
    (updatedPrior P (fun s ↦ (s i).2 = false) h).prob ravenRule <
        (updatedPrior P (fun s ↦ (s i).2 = false) h).condProb ravenRule (confirmsRule i) ↔
      0 < P.prob (fun s ↦ ravenRule s ∧ (s i).2 = false) ∧
        0 < P.prob (fun s ↦ s i = (true, false)) := by
  rw [(claim_12_2_3_confirmation _ i).2.2, updatedPrior_prob, updatedPrior_prob, Prior.condProb,
    Prior.condProb, div_lt_one h, div_pos_iff_of_pos_right h]
  refine and_congr Iff.rfl ?_
  have h1 := P.prior_prob_split (fun s ↦ (s i).2 = false) (confirmsRule i)
  rw [P.prior_prob_congr (A := fun s ↦ (s i).2 = false ∧ confirmsRule i s)
    (B := fun s ↦ confirmsRule i s ∧ (s i).2 = false) fun s ↦ and_comm,
    P.prior_prob_congr (A := fun s ↦ (s i).2 = false ∧ ¬ confirmsRule i s)
    (B := fun s ↦ s i = (true, false)) fun s ↦ by
      unfold confirmsRule
      generalize s i = x
      revert x
      decide] at h1
  constructor <;> intro _ <;> linarith

/-- The prior of the point `f i` when `i` is drawn from `P`. -/
def imagePrior {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] (P : Prior I) (f : I → S) :
    Prior S where
  weight s := P.prob fun i ↦ f i = s
  weight_nonneg s := P.prior_prob_nonneg _
  weight_sum := by
    simp only [Prior.prior_prob_eq_sum_ite]
    rw [Finset.sum_comm]
    simp [P.weight_sum]

theorem imagePrior_prob {I S : Type*} [Fintype I] [Fintype S] [DecidableEq S] (P : Prior I)
    (f : I → S) (D : S → Prop) [DecidablePred D] :
    (imagePrior P f).prob D = P.prob fun i ↦ D (f i) := by
  rw [Prior.prior_prob_eq_sum_ite, Prior.prior_prob_eq_sum_ite]
  simp only [imagePrior, Prior.prior_prob_eq_sum_ite]
  calc ∑ s, (if D s then ∑ i, (if f i = s then P.weight i else 0) else 0) =
      ∑ s, ∑ i, if f i = s then (if D (f i) then P.weight i else 0) else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases h : D s
        · simp only [h, ite_true]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : f i = s
          · subst h1
            simp [h]
          · simp [h1]
        · simp only [h, ite_false]
          refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
          by_cases h1 : f i = s
          · subst h1
            simp [h]
          · simp [h1]
    _ = _ := by
        rw [Finset.sum_comm]
        simp

/-- Good's prior (Gilboa, p. 170). The states of positive probability are: (black raven, red raven)
and (red raven, black raven), each with probability 1/4, and two red herrings, with probability
1/2. -/
noncomputable def goodPrior : Prior (Fin 2 → ObjectStatus) :=
  imagePrior
    (⟨![1 / 4, 1 / 4, 1 / 2], fun i ↦ by fin_cases i <;> norm_num, by
      norm_num [Fin.sum_univ_three]⟩ : Prior (Fin 3))
    ![![(true, true), (true, false)], ![(true, false), (true, true)],
      ![(false, false), (false, false)]]

theorem goodPrior_prob (D : (Fin 2 → ObjectStatus) → Prop) [DecidablePred D] :
    goodPrior.prob D = (if D ![(true, true), (true, false)] then 1 / 4 else 0) +
      (if D ![(true, false), (true, true)] then 1 / 4 else 0) +
      if D ![(false, false), (false, false)] then 1 / 2 else 0 := by
  rw [goodPrior, imagePrior_prob, Prior.prior_prob_eq_sum_ite, Fin.sum_univ_three]
  rfl

/-- **Good's table** (Gilboa, p. 170): there are 16 states, and the three entries that are not blank
are 0.25, 0.25 and 0.50. -/
theorem claim_12_2_5_table :
    Fintype.card (Fin 2 → ObjectStatus) = 16 ∧
      goodPrior.weight ![(true, true), (true, false)] = 0.25 ∧
      goodPrior.weight ![(true, false), (true, true)] = 0.25 ∧
      goodPrior.weight ![(false, false), (false, false)] = 0.5 := by
  have h : ∀ s, goodPrior.weight s = goodPrior.prob fun t ↦ t = s := by
    intro s
    rw [Prior.prior_prob_eq_sum_ite]
    simp
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> rw [h, goodPrior_prob] <;>
    simp (decide := true) only [ite_true, ite_false] <;> norm_num

/-- **Good's variation** (Gilboa, pp. 170-171). The rule has prior probability 1/2; given only that
object 1 does not contradict it, the probability is 2/3; given that object 1 is a black raven, it
is 0; and it is already 0 given that object 1 is a raven. -/
theorem claim_12_2_5_good :
    goodPrior.prob ravenRule = 1 / 2 ∧
      goodPrior.condProb ravenRule (confirmsRule 0) = 2 / 3 ∧
      goodPrior.condProb ravenRule (fun s ↦ s 0 = (true, true)) = 0 ∧
      goodPrior.condProb ravenRule (fun s ↦ (s 0).1 = true) = 0 := by
  have h1 : ¬ ravenRule ![((true, true) : ObjectStatus), (true, false)] := by decide
  have h2 : ¬ ravenRule ![((true, false) : ObjectStatus), (true, true)] := by decide
  have h3 : ravenRule ![((false, false) : ObjectStatus), (false, false)] := by decide
  have h4 : confirmsRule 0 ![((true, true) : ObjectStatus), (true, false)] := by decide
  have h5 : ¬ confirmsRule 0 ![((true, false) : ObjectStatus), (true, true)] := by decide
  have h6 : confirmsRule 0 ![((false, false) : ObjectStatus), (false, false)] := by decide
  simp only [Prior.condProb, goodPrior_prob, h1, h2, h5]
  norm_num

/-- A version of Good's example with three objects (Gilboa, footnote 91, p. 170): with probability
1/2 one object is a black raven and two are red herrings, and with probability 1/2 two are black
ravens and one is a red raven; the position of the single object is random. -/
noncomputable def goodPriorThree : Prior (Fin 3 → ObjectStatus) :=
  imagePrior
    (⟨fun _ ↦ 1 / 6, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_succ]⟩ : Prior (Fin 6))
    ![![(true, true), (false, false), (false, false)],
      ![(false, false), (true, true), (false, false)],
      ![(false, false), (false, false), (true, true)],
      ![(true, false), (true, true), (true, true)],
      ![(true, true), (true, false), (true, true)],
      ![(true, true), (true, true), (true, false)]]

theorem goodPriorThree_prob (D : (Fin 3 → ObjectStatus) → Prop) [DecidablePred D] :
    goodPriorThree.prob D =
      (if D ![(true, true), (false, false), (false, false)] then 1 / 6 else 0) +
        (if D ![(false, false), (true, true), (false, false)] then 1 / 6 else 0) +
        (if D ![(false, false), (false, false), (true, true)] then 1 / 6 else 0) +
        (if D ![(true, false), (true, true), (true, true)] then 1 / 6 else 0) +
        (if D ![(true, true), (true, false), (true, true)] then 1 / 6 else 0) +
        if D ![(true, true), (true, true), (true, false)] then 1 / 6 else 0 := by
  rw [goodPriorThree, imagePrior_prob, Prior.prior_prob_eq_sum_ite, Fin.sum_univ_six]
  rfl

/-- **The rule need not be vacuous** (Gilboa, footnote 91, p. 170). In this version there is a
raven in every state of positive probability. The rule has prior probability 1/2, it has 3/5 given
that object 1 is not a counterexample, and only 1/3 given that object 1 is a black raven. -/
theorem claim_12_2_5_not_vacuous :
    goodPriorThree.prob (fun s ↦ ∃ i, (s i).1 = true) = 1 ∧
      goodPriorThree.prob ravenRule = 1 / 2 ∧
      goodPriorThree.condProb ravenRule (confirmsRule 0) = 3 / 5 ∧
      goodPriorThree.condProb ravenRule (fun s ↦ s 0 = (true, true)) = 1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prior.condProb, goodPriorThree_prob] <;>
    simp (decide := true) only [ite_true, ite_false] <;> norm_num

/-- **Hempel's axiom fails for Bayesian updating** (Gilboa, pp. 171-172). There are a prior and
events `A ⊆ B` and `C` such that `C` raises the probability of `A` and lowers that of `B`. The
reason is the one in the text: `C` lowers the probability of `B \ A` by more than it raises that of
`A`. -/
theorem claim_12_2_6_hempel_axiom_fails :
    ∃ (P : Prior (Fin 3)) (A B C : Fin 3 → Prop) (_ : DecidablePred A) (_ : DecidablePred B)
      (_ : DecidablePred C), (∀ s, A s → B s) ∧ P.prob A < P.condProb A C ∧
        P.condProb B C < P.prob B ∧
        P.condProb (fun s ↦ B s ∧ ¬ A s) C < P.prob fun s ↦ B s ∧ ¬ A s := by
  refine ⟨⟨![1 / 4, 1 / 2, 1 / 4], fun i ↦ by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_three]⟩, fun s ↦ s = 0, fun s ↦ s ≠ 2, fun s ↦ s ≠ 1, inferInstance,
    inferInstance, inferInstance, by decide, ?_, ?_, ?_⟩ <;>
  simp only [Prior.condProb, Prior.prior_prob_eq_sum_ite, Fin.sum_univ_three] <;>
  simp (decide := true) only [ite_true, ite_false, Matrix.cons_val] <;> norm_num

/-- **The decomposition behind the example** (Gilboa, p. 172). For `A ⊆ B` the change in the
probability of `B` is the sum of the changes for `A` and for `B \ A`. -/
theorem claim_12_2_6_decomposition {S : Type*} [Fintype S] (P : Prior S) (A B C : S → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] (h : ∀ s, A s → B s) :
    P.condProb B C - P.prob B = (P.condProb A C - P.prob A) +
      (P.condProb (fun s ↦ B s ∧ ¬ A s) C - P.prob fun s ↦ B s ∧ ¬ A s) := by
  have h1 := P.prior_prob_split B A
  have h2 := P.prior_prob_split (fun s ↦ B s ∧ C s) A
  rw [P.prior_prob_congr (A := fun s ↦ B s ∧ A s) (B := A) fun s ↦
    ⟨fun h3 ↦ h3.2, fun h3 ↦ ⟨h s h3, h3⟩⟩] at h1
  rw [P.prior_prob_congr (A := fun s ↦ (B s ∧ C s) ∧ A s) (B := fun s ↦ A s ∧ C s) fun s ↦
    ⟨fun h3 ↦ ⟨h3.2, h3.1.2⟩, fun h3 ↦ ⟨⟨h s h3.1, h3.2⟩, h3.1⟩⟩,
    P.prior_prob_congr (A := fun s ↦ (B s ∧ C s) ∧ ¬ A s) (B := fun s ↦ (B s ∧ ¬ A s) ∧ C s)
    fun s ↦ and_right_comm] at h2
  simp only [Prior.condProb]
  rw [h1, h2]
  ring

end Gilboa.StatesEvidence

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The three doors of Monty Hall

Gilboa, Section 12.3 (pp. 172-175). The contestant names door A and the moderator opens another door
that does not hide the prize. The states are pairs (where the prize is, which door is opened), with
`0, 1, 2` for A, B, C. The module proves the table and all the probabilities of the text, for every
probability with which the moderator uses his only freedom; treats any number of doors and any rule
of the moderator, with the likelihoods for 100 doors; and gives the value of the game in
footnote 92.
-/

namespace Gilboa.StatesEvidence

/-- **The wrong model** (Gilboa, p. 173). With the three equally likely states that say where the
prize is, crossing out B leaves A and C with probability 1/2 each. -/
theorem claim_12_3_wrong_model :
    (uniformPrior (Fin 3)).condProb (fun d ↦ d = 0) (fun d ↦ d ≠ 1) = 1 / 2 ∧
      (uniformPrior (Fin 3)).condProb (fun d ↦ d = 2) (fun d ↦ d ≠ 1) = 1 / 2 := by
  simp only [Prior.condProb, uniformPrior_prob,
    show (Finset.univ.filter fun d : Fin 3 ↦ d = 0 ∧ d ≠ 1).card = 1 by decide,
    show (Finset.univ.filter fun d : Fin 3 ↦ d = 2 ∧ d ≠ 1).card = 1 by decide,
    show (Finset.univ.filter fun d : Fin 3 ↦ d ≠ 1).card = 2 by decide]
  norm_num

/-- The matrix of p. 175: `x` is the probability that the prize is behind A and B is opened. The
first index is the prize, the second the opened door. -/
noncomputable def montyMatrix (x : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, x, 1 / 3 - x], ![0, 0, 1 / 3], ![0, 1 / 3, 0]]

/-- The probability on the nine states. -/
noncomputable def montyPrior (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) : Prior (Fin 3 × Fin 3) where
  weight s := montyMatrix x s.1 s.2
  weight_nonneg s := by
    rcases s with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [montyMatrix] <;> linarith
  weight_sum := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, montyMatrix, Matrix.cons_val]
    ring

theorem montyPrior_prob {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) (D : Fin 3 × Fin 3 → Prop)
    [DecidablePred D] :
    (montyPrior x h0 h1).prob D = (if D (0, 1) then x else 0) +
      (if D (0, 2) then 1 / 3 - x else 0) + (if D (1, 2) then 1 / 3 else 0) +
      if D (2, 1) then 1 / 3 else 0 := by
  rw [Prior.prior_prob_eq_sum_ite]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, montyPrior, montyMatrix, Matrix.cons_val,
    ite_self]
  ring

/-- **The marginals of the matrix** (Gilboa, pp. 174-175): 1/3 for each place of the prize, and
`0`, `1/3 + x` and `2/3 - x` for the opened doors. -/
theorem claim_12_3_marginals {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    (∀ d, (montyPrior x h0 h1).prob (fun s ↦ s.1 = d) = 1 / 3) ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.2 = 0) = 0 ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.2 = 1) = 1 / 3 + x ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.2 = 2) = 2 / 3 - x := by
  refine ⟨fun d ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases d <;> rw [montyPrior_prob] <;> simp
  all_goals rw [montyPrior_prob]
  · simp
  · simp
    ring
  · simp
    ring

/-- **The only freedom** (Gilboa, p. 174). Every probability on the nine states with equally likely
places of the prize, in which the moderator opens neither the door of the prize nor the door
named, is given by the matrix for some `x` in `[0, 1/3]`. -/
theorem claim_12_3_only_freedom (P : Prior (Fin 3 × Fin 3))
    (hprize : ∀ d, P.prob (fun s ↦ s.1 = d) = 1 / 3)
    (hrule : ∀ d e, e = 0 ∨ e = d → P.weight (d, e) = 0) :
    ∃ x, 0 ≤ x ∧ x ≤ 1 / 3 ∧ ∀ s, P.weight s = montyMatrix x s.1 s.2 := by
  have hrow : ∀ d, P.weight (d, 0) + P.weight (d, 1) + P.weight (d, 2) = 1 / 3 := by
    intro d
    rw [← hprize d, Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type,
      Finset.sum_eq_single d (fun b _ hb ↦ by simp [hb]) (by simp), Fin.sum_univ_three]
    simp
  have h00 := hrule 0 0 (Or.inl rfl)
  have h10 := hrule 1 0 (Or.inl rfl)
  have h20 := hrule 2 0 (Or.inl rfl)
  have h11 := hrule 1 1 (Or.inr rfl)
  have h22 := hrule 2 2 (Or.inr rfl)
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have hn := P.weight_nonneg (0, 2)
  refine ⟨P.weight (0, 1), P.weight_nonneg _, by linarith, fun s ↦ ?_⟩
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [montyMatrix] <;> linarith

/-- **Conditioning in the right model** (Gilboa, pp. 174-175). "The prize is not behind B" still
gives A and C probability 1/2. "B was opened" gives A probability `x / (1/3 + x)` and C probability
`(1/3) / (1/3 + x)`; "C was opened" gives B probability `(1/3) / (2/3 - x)`. -/
theorem claim_12_3_conditional {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    ((montyPrior x h0 h1).condProb (fun s ↦ s.1 = 0) (fun s ↦ s.1 ≠ 1) = 1 / 2 ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.1 ≠ 1) = 1 / 2) ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 0) (fun s ↦ s.2 = 1) = x / (1 / 3 + x) ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) =
        1 / 3 / (1 / 3 + x) ∧
      (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2) =
        1 / 3 / (2 / 3 - x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [Prior.condProb, montyPrior_prob] <;>
    simp (decide := true) only [ite_true, ite_false]
  · norm_num
  · norm_num
  · congr 1 <;> ring
  · congr 1 <;> ring
  · congr 1 <;> ring

/-- **The random moderator** (Gilboa, p. 174): `x = 1/6`. The matrix has the entries 1/6 and 1/3,
the doors B and C are opened with probability 1/2 each, and given that B is opened the prize is
behind A with probability 1/3 and behind C with probability 2/3. -/
theorem claim_12_3_random_moderator :
    montyMatrix (1 / 6) = ![![0, 1 / 6, 1 / 6], ![0, 0, 1 / 3], ![0, 1 / 3, 0]] ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).prob (fun s ↦ s.2 = 1) = 1 / 2 ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).prob (fun s ↦ s.2 = 2) = 1 / 2 ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).condProb (fun s ↦ s.1 = 0)
        (fun s ↦ s.2 = 1) = 1 / 3 ∧
      (montyPrior (1 / 6) (by norm_num) (by norm_num)).condProb (fun s ↦ s.1 = 2)
        (fun s ↦ s.2 = 1) = 2 / 3 := by
  have h0 : (0 : ℝ) ≤ 1 / 6 := by norm_num
  have h1 : (1 / 6 : ℝ) ≤ 1 / 3 := by norm_num
  have hm := claim_12_3_marginals h0 h1
  have hc := claim_12_3_conditional h0 h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [montyMatrix]
    norm_num
  · rw [hm.2.2.1]
    norm_num
  · rw [hm.2.2.2]
    norm_num
  · rw [hc.2.1]
    norm_num
  · rw [hc.2.2.1]
    norm_num

/-- The door that is neither A nor the opened door `e`, for `e` equal to B or C. -/
def otherDoor (e : Fin 3) : Fin 3 := if e = 1 then 2 else 1

/-- **Switching** (Gilboa, pp. 172, 174-175). Whatever the rule of the moderator, the strategy
"switch" wins with probability 2/3 and "do not switch" with probability 1/3. After either door is
opened, switching wins with conditional probability at least 1/2, and more than 1/2 if the
moderator opens each of B and C with positive probability when the prize is behind A. -/
theorem claim_12_3_switching {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    (montyPrior x h0 h1).prob (fun s ↦ s.1 = otherDoor s.2) = 2 / 3 ∧
      (montyPrior x h0 h1).prob (fun s ↦ s.1 = 0) = 1 / 3 ∧
      (1 / 2 ≤ (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) ∧
        1 / 2 ≤ (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2)) ∧
      (0 < x → x < 1 / 3 →
        1 / 2 < (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) ∧
          1 / 2 < (montyPrior x h0 h1).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2)) := by
  rw [(claim_12_3_conditional h0 h1).2.2.1, (claim_12_3_conditional h0 h1).2.2.2]
  have h2 : 0 < 1 / 3 + x := by linarith
  have h3 : 0 < 2 / 3 - x := by linarith
  refine ⟨?_, (claim_12_3_marginals h0 h1).1 0, ⟨?_, ?_⟩, fun h4 h5 ↦ ⟨?_, ?_⟩⟩
  · rw [montyPrior_prob]
    simp (decide := true) only [ite_true, ite_false]
    norm_num
  · rw [le_div_iff₀ h2]
    linarith
  · rw [le_div_iff₀ h3]
    linarith
  · rw [lt_div_iff₀ h2]
    linarith
  · rw [lt_div_iff₀ h3]
    linarith

/-- **The extreme rule** (Gilboa, p. 175): `x = 1/3`. If B is opened, A and C are equally likely and
there is no reason to switch; if C is opened, the prize is behind B for sure. -/
theorem claim_12_3_extreme_rule :
    (montyPrior (1 / 3) (by norm_num) le_rfl).condProb (fun s ↦ s.1 = 0) (fun s ↦ s.2 = 1) =
        1 / 2 ∧
      (montyPrior (1 / 3) (by norm_num) le_rfl).condProb (fun s ↦ s.1 = 2) (fun s ↦ s.2 = 1) =
        1 / 2 ∧
      (montyPrior (1 / 3) (by norm_num) le_rfl).condProb (fun s ↦ s.1 = 1) (fun s ↦ s.2 = 2) =
        1 := by
  have h := claim_12_3_conditional (x := 1 / 3) (by norm_num) le_rfl
  refine ⟨h.2.1.trans ?_, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩ <;> norm_num

/-- **The displayed identity** (Gilboa, p. 175): the prior probability 2/3 of winning by switching
is the expected value of the conditional probabilities. -/
theorem claim_12_3_displayed_identity {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    2 / 3 = (1 / 3 + x) * (1 / 3 / (1 / 3 + x)) + (2 / 3 - x) * (1 / 3 / (2 / 3 - x)) := by
  have h2 : 1 / 3 + x ≠ 0 := by linarith
  have h3 : 2 / 3 - x ≠ 0 := by linarith
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h3]
  norm_num

/-- Any number of doors (Gilboa, p. 173). The contestant names `a`; the moderator leaves shut `a`
and one more door. The state is (the prize, the other door left shut): this is the door of the
prize unless the prize is behind `a`, in which case it is `j` with probability `r j`. -/
noncomputable def manyDoors {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] (a : D)
    (r : Prior D) : Prior (D × D) where
  weight s := (if s.1 = a then r.weight s.2 else if s.2 = s.1 then 1 else 0) / Fintype.card D
  weight_nonneg s := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    split_ifs
    · exact r.weight_nonneg _
    · exact zero_le_one
    · exact le_rfl
  weight_sum := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    have h : ∀ k, ∑ j, (if k = a then r.weight j else if j = k then (1 : ℝ) else 0) = 1 := by
      intro k
      by_cases hk : k = a
      · simp [hk, r.weight_sum]
      · simp [hk]
    simp [h]

/-- **Many doors, any rule** (Gilboa, p. 173). When the door `j` stays shut together with the named
door `a`, the likelihood of this is 1 if the prize is behind `j` and `r j` if it is behind `a`,
so the probability of `j` is `1 / (1 + r j)` and that of `a` is `r j / (1 + r j)`. Before the doors
are opened, switching wins with probability `1 - 1/n`. -/
theorem claim_12_3_many_doors {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {a : D}
    {r : Prior D} (hr : r.weight a = 0) :
    (∀ j, j ≠ a →
      (manyDoors a r).condProb (fun s ↦ s.2 = j) (fun s ↦ s.1 = j) = 1 ∧
      (manyDoors a r).condProb (fun s ↦ s.2 = j) (fun s ↦ s.1 = a) = r.weight j ∧
      (manyDoors a r).condProb (fun s ↦ s.1 = j) (fun s ↦ s.2 = j) = 1 / (1 + r.weight j) ∧
      (manyDoors a r).condProb (fun s ↦ s.1 = a) (fun s ↦ s.2 = j) =
        r.weight j / (1 + r.weight j)) ∧
      (manyDoors a r).prob (fun s ↦ s.1 = s.2) = 1 - 1 / Fintype.card D := by
  have hN : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hprize : ∀ k, (manyDoors a r).prob (fun s ↦ s.1 = k) = 1 / Fintype.card D := by
    intro k
    rw [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type,
      Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (by simp)]
    by_cases hk : k = a
    · simp [manyDoors, hk, ← Finset.sum_div, r.weight_sum]
    · simp [manyDoors, hk, ← Finset.sum_div]
  have hpoint : ∀ k j, (manyDoors a r).prob (fun s ↦ s.1 = k ∧ s.2 = j) =
      (manyDoors a r).weight (k, j) := by
    intro k j
    rw [Prior.prior_prob_eq_sum_ite, Finset.sum_eq_single (k, j)]
    · simp
    · rintro ⟨k', j'⟩ _ h
      exact ite_eq_right fun h1 ↦ h (Prod.ext h1.1 h1.2)
    · simp
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have h1 : (manyDoors a r).weight (j, j) = 1 / Fintype.card D := by simp [manyDoors, hj]
    have h2 : (manyDoors a r).weight (a, j) = r.weight j / Fintype.card D := by simp [manyDoors]
    have h3 : (manyDoors a r).prob (fun s ↦ s.2 = j) = (1 + r.weight j) / Fintype.card D := by
      rw [Prior.prior_prob_eq_sum_ite, Fintype.sum_prod_type]
      have h4 : ∀ k, ∑ j', (if j' = j then (manyDoors a r).weight (k, j') else 0) =
          (if k = a then r.weight j / Fintype.card D else 0) +
            if k = j then 1 / (Fintype.card D : ℝ) else 0 := by
        intro k
        rw [Finset.sum_ite_eq' Finset.univ j]
        by_cases hk : k = a
        · simp [manyDoors, hk, Ne.symm hj]
        · by_cases hk' : k = j
          · simp [manyDoors, hk', hj]
          · simp [manyDoors, hk, hk', Ne.symm hk']
      simp only [h4, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have h5 : 0 < 1 + r.weight j := by linarith [r.weight_nonneg j]
    have hswap : ∀ k, (manyDoors a r).prob (fun s ↦ s.2 = j ∧ s.1 = k) =
        (manyDoors a r).weight (k, j) := fun k ↦ by
      rw [← hpoint]
      exact Prior.prior_prob_congr _ fun s ↦ and_comm
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Prior.condProb]
    · rw [hswap, hprize, h1, div_self (one_div_ne_zero hN)]
    · rw [hswap, hprize, h2]
      field_simp
    · rw [hpoint, h1, h3]
      field_simp
    · rw [hpoint, h2, h3]
      field_simp
  · have h1 := (manyDoors a r).prior_prob_split (fun s ↦ s.1 = s.2) (fun s ↦ s.1 = a)
    have h2 := (manyDoors a r).prior_prob_not fun s ↦ s.1 = a
    have h3 : (manyDoors a r).prob (fun s ↦ s.1 = s.2 ∧ s.1 = a) = 0 := by
      rw [Prior.prior_prob_congr (B := fun s ↦ s.1 = a ∧ s.2 = a) _ fun s ↦
        ⟨fun h ↦ ⟨h.2, h.1 ▸ h.2⟩, fun h ↦ ⟨h.1.trans h.2.symm, h.1⟩⟩, hpoint]
      simp [manyDoors, hr]
    have h4 : (manyDoors a r).prob (fun s ↦ s.1 = s.2 ∧ ¬ s.1 = a) =
        (manyDoors a r).prob (fun s ↦ ¬ s.1 = a) := by
      rw [Prior.prior_prob_eq_sum_ite, Prior.prior_prob_eq_sum_ite]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h5 : s.1 = a
      · simp [h5]
      · by_cases h6 : s.1 = s.2
        · simp [h6]
        · simp [manyDoors, h5, h6, Ne.symm h6]
    rw [h1, h3, h4, h2, hprize, zero_add]

/-- The rule of a moderator who chooses at random among the doors other than `a`. -/
noncomputable def randomDoor {D : Type*} [Fintype D] [DecidableEq D] (a : D)
    (hD : 1 < Fintype.card D) : Prior D where
  weight j := if j = a then 0 else 1 / (Fintype.card D - 1)
  weight_nonneg j := by
    have : (1 : ℝ) < Fintype.card D := by exact_mod_cast hD
    split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one (by linarith)
  weight_sum := by
    have h : (1 : ℝ) < Fintype.card D := by exact_mod_cast hD
    have h1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun j : D ↦ ¬ j = a) = Finset.univ.erase a by ext j; simp,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Nat.cast_sub hD.le, Nat.cast_one]
    field_simp

/-- **One hundred doors** (Gilboa, p. 173). The contestant names door 17 and the doors 17 and 82 are
left shut by a moderator who chooses at random when he has a choice. The likelihood of this is 1
if the prize is behind 82 and 1/99 if it is behind 17, a ratio of 99. So the probability of 82 is
99/100. Doors are numbered from zero here, so door 17 is `16`. -/
theorem claim_12_3_hundred_doors :
    let P := manyDoors (16 : Fin 100) (randomDoor 16 (by simp))
    P.condProb (fun s ↦ s.2 = 81) (fun s ↦ s.1 = 81) = 1 ∧
      P.condProb (fun s ↦ s.2 = 81) (fun s ↦ s.1 = 16) = 1 / 99 ∧
      P.condProb (fun s ↦ s.1 = 81) (fun s ↦ s.2 = 81) = 99 / 100 ∧
      P.condProb (fun s ↦ s.1 = 16) (fun s ↦ s.2 = 81) = 1 / 100 := by
  have h := (claim_12_3_many_doors (a := (16 : Fin 100)) (r := randomDoor 16 (by simp))
    (by simp [randomDoor])).1 81 (by decide)
  have hw : (randomDoor (16 : Fin 100) (by simp)).weight 81 = 1 / 99 := by
    simp only [randomDoor, Fintype.card_fin]
    rw [ite_eq_right (by decide)]
    norm_num
  rw [hw] at h
  refine ⟨h.1, h.2.1, h.2.2.1.trans ?_, h.2.2.2.trans ?_⟩ <;> norm_num

/-- The probability that the contestant wins in the game of footnote 92 (Gilboa, p. 172). The first
guess is right with probability 1/3. The moderator opens an empty door with probability `p` if the
guess is right and `q` if it is wrong. The contestant switches with probability `y` if a door is
opened, and with probability `z`, to one of the two other doors at random, if none is opened. -/
noncomputable def montyGame (p q y z : ℝ) : ℝ :=
  1 / 3 * (p * (1 - y) + (1 - p) * (1 - z)) + 2 / 3 * (q * y + (1 - q) * (z / 2))

/-- **The value of the game is 1/3** (Gilboa, footnote 92, p. 172). A contestant who never switches
wins with probability 1/3 whatever the moderator does, and a moderator who never opens a door
keeps every contestant at 1/3. So this pair of strategies is a saddle point. -/
theorem claim_12_3_game_value :
    (∀ p q, montyGame p q 0 0 = 1 / 3) ∧ ∀ y z, montyGame 0 0 y z = 1 / 3 := by
  constructor <;> intro _ _ <;> simp only [montyGame] <;> ring

/-- **What the moderator gains by not having to open a door** (Gilboa, footnote 92, p. 172). If he
must open a door, switching wins with probability 2/3. If he opens one only when the first guess is
right, a contestant who switches only after a door is opened never wins. -/
theorem claim_12_3_game_other_strategies (z : ℝ) :
    montyGame 1 1 1 z = 2 / 3 ∧ montyGame 1 0 1 0 = 0 := by
  constructor <;> simp only [montyGame] <;> ring

end Gilboa.StatesEvidence

set_option linter.style.longLine false
#print axioms Gilboa.StatesEvidence.Prior
#print axioms Gilboa.StatesEvidence.Prior.mk
#print axioms Gilboa.StatesEvidence.Prior.weight
#print axioms Gilboa.StatesEvidence.Prior.weight_nonneg
#print axioms Gilboa.StatesEvidence.Prior.weight_sum
#print axioms Gilboa.StatesEvidence.Prior.prob
#print axioms Gilboa.StatesEvidence.Prior.condProb
#print axioms Gilboa.StatesEvidence.Prior.expect
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_eq_sum_ite
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_nonneg
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_mono
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_true
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_le_one
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_congr
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_split
#print axioms Gilboa.StatesEvidence.Prior.prior_prob_not
#print axioms Gilboa.StatesEvidence.Prior.prior_condProb_nonneg
#print axioms Gilboa.StatesEvidence.Prior.claim_12_1_2_zero_stays_zero
#print axioms Gilboa.StatesEvidence.AssignedByIndifference
#print axioms Gilboa.StatesEvidence.uniformPrior
#print axioms Gilboa.StatesEvidence.claim_4_indifference
#print axioms Gilboa.StatesEvidence.uniformPrior_prob
#print axioms Gilboa.StatesEvidence.claim_4_two_heads_half
#print axioms Gilboa.StatesEvidence.claim_4_same_argument_for_each_outcome
#print axioms Gilboa.StatesEvidence.claim_4_three_outcomes_more_likely_than_one
#print axioms Gilboa.StatesEvidence.claim_4_rain
#print axioms Gilboa.StatesEvidence.indifference_of_embeddings
#print axioms Gilboa.StatesEvidence.claim_4_any_rational_probability
#print axioms Gilboa.StatesEvidence.claim_4_practically_any_probability
#print axioms Gilboa.StatesEvidence.claim_4_never_irrational
#print axioms Gilboa.StatesEvidence.claim_4_2_1_symmetry
#print axioms Gilboa.StatesEvidence.claim_4_2_1_negation
#print axioms Gilboa.StatesEvidence.claim_4_2_1_half_turn
#print axioms Gilboa.StatesEvidence.uniformUnit
#print axioms Gilboa.StatesEvidence.uniformUnit_Iic
#print axioms Gilboa.StatesEvidence.claim_4_1_2_increasing_change
#print axioms Gilboa.StatesEvidence.claim_4_1_2_one_to_one
#print axioms Gilboa.StatesEvidence.claim_4_1_2_at_most_one_uniform
#print axioms Gilboa.StatesEvidence.claim_4_1_2_square
#print axioms Gilboa.StatesEvidence.claim_4_1_2_square_law
#print axioms Gilboa.StatesEvidence.claim_4_1_2_each_can_be_uniform
#print axioms Gilboa.StatesEvidence.claim_4_bertrand_endpoints
#print axioms Gilboa.StatesEvidence.bertrand_chord_iff
#print axioms Gilboa.StatesEvidence.claim_4_bertrand_distance
#print axioms Gilboa.StatesEvidence.claim_4_bertrand_midpoint
#print axioms Gilboa.StatesEvidence.bitReal
#print axioms Gilboa.StatesEvidence.binaryValue
#print axioms Gilboa.StatesEvidence.prefixValue
#print axioms Gilboa.StatesEvidence.dropFirst
#print axioms Gilboa.StatesEvidence.bitReal_nonneg
#print axioms Gilboa.StatesEvidence.bitReal_le_one
#print axioms Gilboa.StatesEvidence.binaryValue_term
#print axioms Gilboa.StatesEvidence.binaryValue_eq_tsum
#print axioms Gilboa.StatesEvidence.binaryValue_summable
#print axioms Gilboa.StatesEvidence.binaryValue_nonneg
#print axioms Gilboa.StatesEvidence.binaryValue_le_one
#print axioms Gilboa.StatesEvidence.binaryValue_mem
#print axioms Gilboa.StatesEvidence.continuous_binaryValue
#print axioms Gilboa.StatesEvidence.binaryValue_split
#print axioms Gilboa.StatesEvidence.binaryValue_true
#print axioms Gilboa.StatesEvidence.binaryValue_eq_zero_iff
#print axioms Gilboa.StatesEvidence.binaryValue_not
#print axioms Gilboa.StatesEvidence.binaryValue_eq_one_iff
#print axioms Gilboa.StatesEvidence.binaryValue_eq_at_first_difference
#print axioms Gilboa.StatesEvidence.claim_4_1_1_two_expansions
#print axioms Gilboa.StatesEvidence.claim_4_1_1_one_half
#print axioms Gilboa.StatesEvidence.eventuallyConstant
#print axioms Gilboa.StatesEvidence.eventuallyConstant_countable
#print axioms Gilboa.StatesEvidence.claim_4_1_1_injective_off_countable
#print axioms Gilboa.StatesEvidence.claim_4_1_1_range
#print axioms Gilboa.StatesEvidence.claim_4_1_1_cantor
#print axioms Gilboa.StatesEvidence.claim_4_1_1_continuum
#print axioms Gilboa.StatesEvidence.HasFrequency
#print axioms Gilboa.StatesEvidence.frequencySet
#print axioms Gilboa.StatesEvidence.HasFrequency.unique
#print axioms Gilboa.StatesEvidence.HasFrequency.congr_of_eventually
#print axioms Gilboa.StatesEvidence.hasFrequency_const
#print axioms Gilboa.StatesEvidence.hasFrequency_of_eventually_const
#print axioms Gilboa.StatesEvidence.claim_4_1_2_disjoint_sequences
#print axioms Gilboa.StatesEvidence.claim_4_1_2_disjoint
#print axioms Gilboa.StatesEvidence.claim_4_1_2_zero_inter_one
#print axioms Gilboa.StatesEvidence.claim_4_1_2_disjoint_printed_false
#print axioms Gilboa.StatesEvidence.coinMeasure
#print axioms Gilboa.StatesEvidence.coinValueMeasure
#print axioms Gilboa.StatesEvidence.coinWeight
#print axioms Gilboa.StatesEvidence.cylinderOf
#print axioms Gilboa.StatesEvidence.coinWeight_nonneg
#print axioms Gilboa.StatesEvidence.bernoulli_real_singleton
#print axioms Gilboa.StatesEvidence.measurable_binaryValue
#print axioms Gilboa.StatesEvidence.coinValueMeasure_isProbability
#print axioms Gilboa.StatesEvidence.cylinderOf_eq_pi
#print axioms Gilboa.StatesEvidence.measurableSet_cylinderOf
#print axioms Gilboa.StatesEvidence.claim_4_1_2_cylinder
#print axioms Gilboa.StatesEvidence.claim_4_1_2_singleton
#print axioms Gilboa.StatesEvidence.claim_4_1_2_singleton_at_one
#print axioms Gilboa.StatesEvidence.coinMeasure_eventuallyConstant
#print axioms Gilboa.StatesEvidence.prefixNat
#print axioms Gilboa.StatesEvidence.prefixValue_eq
#print axioms Gilboa.StatesEvidence.prefixNat_injective
#print axioms Gilboa.StatesEvidence.prefixNat_congr
#print axioms Gilboa.StatesEvidence.prefixNat_surjective
#print axioms Gilboa.StatesEvidence.binaryValue_mem_dyadic_iff
#print axioms Gilboa.StatesEvidence.claim_4_1_2_dyadic
#print axioms Gilboa.StatesEvidence.claim_4_1_2_two_intervals
#print axioms Gilboa.StatesEvidence.claim_4_1_2_three_tenths
#print axioms Gilboa.StatesEvidence.coinValueMeasure_half_initial
#print axioms Gilboa.StatesEvidence.claim_4_1_2_lebesgue
#print axioms Gilboa.StatesEvidence.claim_4_1_2_law_of_large_numbers
#print axioms Gilboa.StatesEvidence.measurableSet_hasFrequency
#print axioms Gilboa.StatesEvidence.measurableSet_frequencySet
#print axioms Gilboa.StatesEvidence.claim_4_1_2_concentrated
#print axioms Gilboa.StatesEvidence.claim_4_1_2_other_frequencies
#print axioms Gilboa.StatesEvidence.claim_4_1_2_mutually_singular
#print axioms Gilboa.StatesEvidence.claim_4_1_2_continuum_of_measures
#print axioms Gilboa.StatesEvidence.claim_4_1_2_irreversible
#print axioms Gilboa.StatesEvidence.claim_4_2_2_fair_wheel
#print axioms Gilboa.StatesEvidence.holeProb
#print axioms Gilboa.StatesEvidence.oddHoles
#print axioms Gilboa.StatesEvidence.evenHoles
#print axioms Gilboa.StatesEvidence.sum_range_two_mul
#print axioms Gilboa.StatesEvidence.hole_subset
#print axioms Gilboa.StatesEvidence.hole_integrable
#print axioms Gilboa.StatesEvidence.holeProb_sum
#print axioms Gilboa.StatesEvidence.oddHoles_add_evenHoles
#print axioms Gilboa.StatesEvidence.holes_diff_le_of_oscillation
#print axioms Gilboa.StatesEvidence.claim_4_2_2_bounded_derivative
#print axioms Gilboa.StatesEvidence.holes_diff_le_integral
#print axioms Gilboa.StatesEvidence.holes_diff_sub
#print axioms Gilboa.StatesEvidence.claim_4_2_2_odd_holes_tendsto
#print axioms Gilboa.StatesEvidence.claim_4_2_2_agents_agree
#print axioms Gilboa.StatesEvidence.claim_4_2_2_rotations
#print axioms Gilboa.StatesEvidence.claim_4_2_2_large_numbers_not_enough
#print axioms Gilboa.StatesEvidence.claim_5_1_strong_law
#print axioms Gilboa.StatesEvidence.claim_5_1_weak_law
#print axioms Gilboa.StatesEvidence.relativeFrequency
#print axioms Gilboa.StatesEvidence.indicator_law
#print axioms Gilboa.StatesEvidence.claim_5_1_relative_frequency
#print axioms Gilboa.StatesEvidence.claim_5_1_expected_count
#print axioms Gilboa.StatesEvidence.claim_5_1_ten_thousand_cars
#print axioms Gilboa.StatesEvidence.claim_5_1_central_limit
#print axioms Gilboa.StatesEvidence.claim_5_1_error_bound
#print axioms Gilboa.StatesEvidence.settleAfter
#print axioms Gilboa.StatesEvidence.settlingCoin
#print axioms Gilboa.StatesEvidence.measurable_settleAfter
#print axioms Gilboa.StatesEvidence.claim_5_2_1_no_warning
#print axioms Gilboa.StatesEvidence.claim_5_2_1_coin_changes
#print axioms Gilboa.StatesEvidence.databaseFrequency
#print axioms Gilboa.StatesEvidence.claim_5_3_reference_class
#print axioms Gilboa.StatesEvidence.claim_5_3_identical_patients
#print axioms Gilboa.StatesEvidence.DescriptionLanguage
#print axioms Gilboa.StatesEvidence.complexity
#print axioms Gilboa.StatesEvidence.complexity_le_length
#print axioms Gilboa.StatesEvidence.le_complexity
#print axioms Gilboa.StatesEvidence.claim_5_2_3_shortest_program
#print axioms Gilboa.StatesEvidence.complexity_eq_top_iff
#print axioms Gilboa.StatesEvidence.exists_program_of_complexity_le
#print axioms Gilboa.StatesEvidence.claim_5_2_3_finitely_many_simple
#print axioms Gilboa.StatesEvidence.complexity_eventually_gt
#print axioms Gilboa.StatesEvidence.padProgram
#print axioms Gilboa.StatesEvidence.padProgram_injective
#print axioms Gilboa.StatesEvidence.claim_5_2_3_random_strings_exist
#print axioms Gilboa.StatesEvidence.ProgrammingLanguage
#print axioms Gilboa.StatesEvidence.ProgrammingLanguage.mk
#print axioms Gilboa.StatesEvidence.ProgrammingLanguage.describe
#print axioms Gilboa.StatesEvidence.ProgrammingLanguage.run
#print axioms Gilboa.StatesEvidence.ProgrammingLanguage.joinCost
#print axioms Gilboa.StatesEvidence.ProgrammingLanguage.join
#print axioms Gilboa.StatesEvidence.IsCompiler
#print axioms Gilboa.StatesEvidence.claim_5_2_3_compiler
#print axioms Gilboa.StatesEvidence.ComplexityWithin
#print axioms Gilboa.StatesEvidence.claim_5_2_3_two_compilers
#print axioms Gilboa.StatesEvidence.claim_5_2_3_sufficiently_simpler
#print axioms Gilboa.StatesEvidence.universalEval
#print axioms Gilboa.StatesEvidence.universalEval_partrec
#print axioms Gilboa.StatesEvidence.codePrefix
#print axioms Gilboa.StatesEvidence.codePrefix_length
#print axioms Gilboa.StatesEvidence.codePrefix_takeWhile
#print axioms Gilboa.StatesEvidence.codePrefix_dropWhile
#print axioms Gilboa.StatesEvidence.universalEval_simulates
#print axioms Gilboa.StatesEvidence.universalLanguage
#print axioms Gilboa.StatesEvidence.universalLanguage_partrec
#print axioms Gilboa.StatesEvidence.IsUniversalLanguage
#print axioms Gilboa.StatesEvidence.complexity_le_add_of_translate
#print axioms Gilboa.StatesEvidence.claim_5_2_3_invariance
#print axioms Gilboa.StatesEvidence.claim_5_2_3_universal_languages_agree
#print axioms Gilboa.StatesEvidence.tableLanguage
#print axioms Gilboa.StatesEvidence.tableLanguage_partrec
#print axioms Gilboa.StatesEvidence.tableLanguage_universal
#print axioms Gilboa.StatesEvidence.tableLanguage_complexity
#print axioms Gilboa.StatesEvidence.claim_5_2_3_any_order
#print axioms Gilboa.StatesEvidence.claim_5_2_3_either_simpler
#print axioms Gilboa.StatesEvidence.claim_5_2_3_universal_programming_language
#print axioms Gilboa.StatesEvidence.longWinded
#print axioms Gilboa.StatesEvidence.longWinded_complexity
#print axioms Gilboa.StatesEvidence.claim_5_2_3_compiler_printed_false
#print axioms Gilboa.StatesEvidence.claim_5_2_3_write_it_out
#print axioms Gilboa.StatesEvidence.binaryNumber
#print axioms Gilboa.StatesEvidence.binaryNumber_primrec
#print axioms Gilboa.StatesEvidence.binaryNumber_surjective
#print axioms Gilboa.StatesEvidence.sequencePrefix
#print axioms Gilboa.StatesEvidence.sequencePrefix_computable
#print axioms Gilboa.StatesEvidence.complexity_computable_family
#print axioms Gilboa.StatesEvidence.claim_5_2_3_patterns_are_simple
#print axioms Gilboa.StatesEvidence.sequenceLanguage
#print axioms Gilboa.StatesEvidence.mem_sequenceLanguage
#print axioms Gilboa.StatesEvidence.claim_5_2_3_infinite_sequences
#print axioms Gilboa.StatesEvidence.claim_5_2_3_not_computable
#print axioms Gilboa.StatesEvidence.GeneratedByAutomaton
#print axioms Gilboa.StatesEvidence.EventuallyPeriodic
#print axioms Gilboa.StatesEvidence.claim_5_2_3_automaton_iff_periodic
#print axioms Gilboa.StatesEvidence.alternating
#print axioms Gilboa.StatesEvidence.growingBlocks
#print axioms Gilboa.StatesEvidence.primeSequence
#print axioms Gilboa.StatesEvidence.claim_5_2_3_printed_prefixes
#print axioms Gilboa.StatesEvidence.claim_5_2_3_simple_patterns_automata
#print axioms Gilboa.StatesEvidence.claim_5_2_3_blocks_not_automaton
#print axioms Gilboa.StatesEvidence.alternating_computable
#print axioms Gilboa.StatesEvidence.growingBlocks_computable
#print axioms Gilboa.StatesEvidence.primeSequence_computable
#print axioms Gilboa.StatesEvidence.claim_5_2_3_short_programs
#print axioms Gilboa.StatesEvidence.claim_5_2_4_two_continuations
#print axioms Gilboa.StatesEvidence.green
#print axioms Gilboa.StatesEvidence.blue
#print axioms Gilboa.StatesEvidence.grue
#print axioms Gilboa.StatesEvidence.bleen
#print axioms Gilboa.StatesEvidence.spliceAt
#print axioms Gilboa.StatesEvidence.recolour
#print axioms Gilboa.StatesEvidence.claim_5_2_4_no_justification
#print axioms Gilboa.StatesEvidence.claim_5_2_4_continuum_of_theories
#print axioms Gilboa.StatesEvidence.claim_5_2_2_same_data
#print axioms Gilboa.StatesEvidence.formula_5
#print axioms Gilboa.StatesEvidence.formula_6
#print axioms Gilboa.StatesEvidence.claim_5_2_4_symmetry
#print axioms Gilboa.StatesEvidence.claim_5_2_4_equally_complex
#print axioms Gilboa.StatesEvidence.twoNameLanguage
#print axioms Gilboa.StatesEvidence.twoNameLanguage_equivariant
#print axioms Gilboa.StatesEvidence.twoNameLanguage_complexity
#print axioms Gilboa.StatesEvidence.claim_5_2_2_primitives
#print axioms Gilboa.StatesEvidence.claim_5_2_4_values_by_variables
#print axioms Gilboa.StatesEvidence.grue_injective
#print axioms Gilboa.StatesEvidence.claim_5_2_4_grue_more_complex
#print axioms Gilboa.StatesEvidence.claim_5_2_4_grue_more_complex_universal
#print axioms Gilboa.StatesEvidence.claim_5_2_4_language_favouring_grue
#print axioms Gilboa.StatesEvidence.certainPrior
#print axioms Gilboa.StatesEvidence.certainPrior_prob
#print axioms Gilboa.StatesEvidence.environment
#print axioms Gilboa.StatesEvidence.successProb
#print axioms Gilboa.StatesEvidence.PrefersSimplicity
#print axioms Gilboa.StatesEvidence.prefersSimplicity_exists
#print axioms Gilboa.StatesEvidence.claim_5_2_5_random_nature
#print axioms Gilboa.StatesEvidence.claim_5_2_5_random_given_past
#print axioms Gilboa.StatesEvidence.claim_5_2_5_random_is_complex
#print axioms Gilboa.StatesEvidence.claim_5_2_5_simple_nature
#print axioms Gilboa.StatesEvidence.claim_5_2_5_weak_dominance
#print axioms Gilboa.StatesEvidence.overfit_polynomial_ae
#print axioms Gilboa.StatesEvidence.regressorMatrix
#print axioms Gilboa.StatesEvidence.claim_5_2_5_overfitting
#print axioms Gilboa.StatesEvidence.claim_6_1_linda
#print axioms Gilboa.StatesEvidence.claim_6_1_linda_strict
#print axioms Gilboa.StatesEvidence.claim_6_1_linda_other_reading
#print axioms Gilboa.StatesEvidence.claim_6_1_more_details
#print axioms Gilboa.StatesEvidence.pascalPayoff
#print axioms Gilboa.StatesEvidence.wagerValue
#print axioms Gilboa.StatesEvidence.wagerValue_top
#print axioms Gilboa.StatesEvidence.wagerValue_coe
#print axioms Gilboa.StatesEvidence.claim_6_2_wager
#print axioms Gilboa.StatesEvidence.claim_6_2_no_punishment_needed
#print axioms Gilboa.StatesEvidence.claim_6_2_weakly_dominant
#print axioms Gilboa.StatesEvidence.claim_6_2_set_of_priors
#print axioms Gilboa.StatesEvidence.claim_6_2_zero_probability
#print axioms Gilboa.StatesEvidence.claim_6_2_finite_reward
#print axioms Gilboa.StatesEvidence.claim_6_2_rival_gods
#print axioms Gilboa.StatesEvidence.measurable_coinMeasure
#print axioms Gilboa.StatesEvidence.coinKernel
#print axioms Gilboa.StatesEvidence.coinKernel_apply
#print axioms Gilboa.StatesEvidence.coinKernel_isMarkov
#print axioms Gilboa.StatesEvidence.bayesModel
#print axioms Gilboa.StatesEvidence.bayesModel_isProbability
#print axioms Gilboa.StatesEvidence.bayesModel_prod
#print axioms Gilboa.StatesEvidence.bayesModel_real_prod
#print axioms Gilboa.StatesEvidence.claim_6_3_1_unique_joint
#print axioms Gilboa.StatesEvidence.claim_6_3_1_joint_formula
#print axioms Gilboa.StatesEvidence.sampleEvent
#print axioms Gilboa.StatesEvidence.measurableSet_sampleEvent
#print axioms Gilboa.StatesEvidence.posterior
#print axioms Gilboa.StatesEvidence.posterior_apply
#print axioms Gilboa.StatesEvidence.claim_6_3_1_posterior
#print axioms Gilboa.StatesEvidence.successes
#print axioms Gilboa.StatesEvidence.failures
#print axioms Gilboa.StatesEvidence.likelihood_eq
#print axioms Gilboa.StatesEvidence.betaPrior
#print axioms Gilboa.StatesEvidence.betaPrior_apply
#print axioms Gilboa.StatesEvidence.betaPrior_isProbability
#print axioms Gilboa.StatesEvidence.betaPDF_mul_likelihood
#print axioms Gilboa.StatesEvidence.claim_6_3_1_beta_conjugate
#print axioms Gilboa.StatesEvidence.priorMoment
#print axioms Gilboa.StatesEvidence.integrable_unitInterval
#print axioms Gilboa.StatesEvidence.cond_real_eq
#print axioms Gilboa.StatesEvidence.all_successes_prob
#print axioms Gilboa.StatesEvidence.successEvent
#print axioms Gilboa.StatesEvidence.measurableSet_toss
#print axioms Gilboa.StatesEvidence.measurableSet_successEvent
#print axioms Gilboa.StatesEvidence.coinMeasure_two_tosses
#print axioms Gilboa.StatesEvidence.coinMeasure_toss
#print axioms Gilboa.StatesEvidence.claim_6_3_2_covariance
#print axioms Gilboa.StatesEvidence.claim_6_3_2_independent_iff_known
#print axioms Gilboa.StatesEvidence.claim_6_3_1_average_converges_to_parameter
#print axioms Gilboa.StatesEvidence.claim_6_3_2_no_constant_limit
#print axioms Gilboa.StatesEvidence.claim_6_3_2_known_coin
#print axioms Gilboa.StatesEvidence.successAfterRun
#print axioms Gilboa.StatesEvidence.successAfterRun_eq
#print axioms Gilboa.StatesEvidence.priorMoment_logConvex
#print axioms Gilboa.StatesEvidence.priorMoment_pos
#print axioms Gilboa.StatesEvidence.claim_6_3_2_run_raises_probability
#print axioms Gilboa.StatesEvidence.claim_6_3_2_strict_learning
#print axioms Gilboa.StatesEvidence.excess
#print axioms Gilboa.StatesEvidence.claim_6_3_2_diluted_not_corrected
#print axioms Gilboa.StatesEvidence.claim_6_3_4_uniform_coverage
#print axioms Gilboa.StatesEvidence.normal_primitive
#print axioms Gilboa.StatesEvidence.normal_exp_bounds
#print axioms Gilboa.StatesEvidence.normal_integral_eq
#print axioms Gilboa.StatesEvidence.claim_6_3_4_confidence_level
#print axioms Gilboa.StatesEvidence.claim_6_3_4_realized_interval
#print axioms Gilboa.StatesEvidence.claim_6_3_4_die
#print axioms Gilboa.StatesEvidence.normalPosterior
#print axioms Gilboa.StatesEvidence.claim_6_3_4_any_posterior
#print axioms Gilboa.StatesEvidence.normalSample
#print axioms Gilboa.StatesEvidence.sampleMean
#print axioms Gilboa.StatesEvidence.sampleVariance
#print axioms Gilboa.StatesEvidence.tStatistic
#print axioms Gilboa.StatesEvidence.normalSample_eq_map
#print axioms Gilboa.StatesEvidence.sampleMean_affine
#print axioms Gilboa.StatesEvidence.sampleVariance_affine
#print axioms Gilboa.StatesEvidence.measurable_sampleMean
#print axioms Gilboa.StatesEvidence.measurable_sampleVariance
#print axioms Gilboa.StatesEvidence.claim_6_3_4_t_statistic
#print axioms Gilboa.StatesEvidence.claim_6_3_4_F_statistic
#print axioms Gilboa.StatesEvidence.unitWindow
#print axioms Gilboa.StatesEvidence.twoDraws
#print axioms Gilboa.StatesEvidence.unitWindow_prod_real
#print axioms Gilboa.StatesEvidence.unitWindow_isProbability
#print axioms Gilboa.StatesEvidence.twoDraws_isProbability
#print axioms Gilboa.StatesEvidence.hitEvent
#print axioms Gilboa.StatesEvidence.closeEvent
#print axioms Gilboa.StatesEvidence.measurableSet_hitEvent
#print axioms Gilboa.StatesEvidence.measurableSet_closeEvent
#print axioms Gilboa.StatesEvidence.unitWindow_real
#print axioms Gilboa.StatesEvidence.claim_6_3_5_misses
#print axioms Gilboa.StatesEvidence.claim_6_3_5_confidence_level
#print axioms Gilboa.StatesEvidence.twoDraws_support
#print axioms Gilboa.StatesEvidence.claim_6_3_5_far_apart
#print axioms Gilboa.StatesEvidence.triangle_upper
#print axioms Gilboa.StatesEvidence.triangle_corner
#print axioms Gilboa.StatesEvidence.volume_real_swap
#print axioms Gilboa.StatesEvidence.twoDraws_real
#print axioms Gilboa.StatesEvidence.window_finite
#print axioms Gilboa.StatesEvidence.twoDraws_close
#print axioms Gilboa.StatesEvidence.twoDraws_close_hit
#print axioms Gilboa.StatesEvidence.draws_cond_real
#print axioms Gilboa.StatesEvidence.claim_6_3_5_certain_hit
#print axioms Gilboa.StatesEvidence.claim_6_3_5_close_draws
#print axioms Gilboa.StatesEvidence.trialPrior
#print axioms Gilboa.StatesEvidence.posteriorGuilt
#print axioms Gilboa.StatesEvidence.claim_6_3_6_posterior
#print axioms Gilboa.StatesEvidence.claim_6_3_6_closed_mind
#print axioms Gilboa.StatesEvidence.innocentEvidence
#print axioms Gilboa.StatesEvidence.guiltyEvidence
#print axioms Gilboa.StatesEvidence.not_mem_of_level
#print axioms Gilboa.StatesEvidence.claim_6_3_6_neither_rejected
#print axioms Gilboa.StatesEvidence.claim_6_3_6_belief_and_declaration
#print axioms Gilboa.StatesEvidence.boxMoney
#print axioms Gilboa.StatesEvidence.CausalState
#print axioms Gilboa.StatesEvidence.causalMoney
#print axioms Gilboa.StatesEvidence.stateOf
#print axioms Gilboa.StatesEvidence.claim_12_1_1_dominance
#print axioms Gilboa.StatesEvidence.claim_12_1_2_matrix
#print axioms Gilboa.StatesEvidence.causalState_cases
#print axioms Gilboa.StatesEvidence.claim_12_1_2_no_dominance
#print axioms Gilboa.StatesEvidence.claim_12_1_2_first_model
#print axioms Gilboa.StatesEvidence.claim_12_1_2_number_of_states
#print axioms Gilboa.StatesEvidence.FitsRegularity
#print axioms Gilboa.StatesEvidence.claim_12_1_2_only_consistent_state
#print axioms Gilboa.StatesEvidence.claim_12_1_2_posterior_one
#print axioms Gilboa.StatesEvidence.dataLikelihood
#print axioms Gilboa.StatesEvidence.prob_eq_one_iff_weight
#print axioms Gilboa.StatesEvidence.claim_12_1_2_maximum_likelihood
#print axioms Gilboa.StatesEvidence.modestAdvantage
#print axioms Gilboa.StatesEvidence.sum_causalState
#print axioms Gilboa.StatesEvidence.claim_12_1_2_when_modest
#print axioms Gilboa.StatesEvidence.mixPrior
#print axioms Gilboa.StatesEvidence.claim_12_1_3_not_unique
#print axioms Gilboa.StatesEvidence.claim_12_1_3_conceivable_acts
#print axioms Gilboa.StatesEvidence.actualAct
#print axioms Gilboa.StatesEvidence.claim_12_1_3_explosion
#print axioms Gilboa.StatesEvidence.ObjectStatus
#print axioms Gilboa.StatesEvidence.confirmsRule
#print axioms Gilboa.StatesEvidence.ravenRule
#print axioms Gilboa.StatesEvidence.claim_12_2_2_contrapositive
#print axioms Gilboa.StatesEvidence.condProb_of_imp
#print axioms Gilboa.StatesEvidence.claim_12_2_3_consequence
#print axioms Gilboa.StatesEvidence.claim_12_2_3_confirmation
#print axioms Gilboa.StatesEvidence.claim_12_2_1_refutation
#print axioms Gilboa.StatesEvidence.claim_12_2_1_more_tests
#print axioms Gilboa.StatesEvidence.claim_12_2_4_red_herring
#print axioms Gilboa.StatesEvidence.updatedPrior
#print axioms Gilboa.StatesEvidence.updatedPrior_prob
#print axioms Gilboa.StatesEvidence.claim_12_2_4_same_raven_again
#print axioms Gilboa.StatesEvidence.claim_12_2_4_ornithologist
#print axioms Gilboa.StatesEvidence.imagePrior
#print axioms Gilboa.StatesEvidence.imagePrior_prob
#print axioms Gilboa.StatesEvidence.goodPrior
#print axioms Gilboa.StatesEvidence.goodPrior_prob
#print axioms Gilboa.StatesEvidence.claim_12_2_5_table
#print axioms Gilboa.StatesEvidence.claim_12_2_5_good
#print axioms Gilboa.StatesEvidence.goodPriorThree
#print axioms Gilboa.StatesEvidence.goodPriorThree_prob
#print axioms Gilboa.StatesEvidence.claim_12_2_5_not_vacuous
#print axioms Gilboa.StatesEvidence.claim_12_2_6_hempel_axiom_fails
#print axioms Gilboa.StatesEvidence.claim_12_2_6_decomposition
#print axioms Gilboa.StatesEvidence.claim_12_3_wrong_model
#print axioms Gilboa.StatesEvidence.montyMatrix
#print axioms Gilboa.StatesEvidence.montyPrior
#print axioms Gilboa.StatesEvidence.montyPrior_prob
#print axioms Gilboa.StatesEvidence.claim_12_3_marginals
#print axioms Gilboa.StatesEvidence.claim_12_3_only_freedom
#print axioms Gilboa.StatesEvidence.claim_12_3_conditional
#print axioms Gilboa.StatesEvidence.claim_12_3_random_moderator
#print axioms Gilboa.StatesEvidence.otherDoor
#print axioms Gilboa.StatesEvidence.claim_12_3_switching
#print axioms Gilboa.StatesEvidence.claim_12_3_extreme_rule
#print axioms Gilboa.StatesEvidence.claim_12_3_displayed_identity
#print axioms Gilboa.StatesEvidence.manyDoors
#print axioms Gilboa.StatesEvidence.claim_12_3_many_doors
#print axioms Gilboa.StatesEvidence.randomDoor
#print axioms Gilboa.StatesEvidence.claim_12_3_hundred_doors
#print axioms Gilboa.StatesEvidence.montyGame
#print axioms Gilboa.StatesEvidence.claim_12_3_game_value
#print axioms Gilboa.StatesEvidence.claim_12_3_game_other_strategies
