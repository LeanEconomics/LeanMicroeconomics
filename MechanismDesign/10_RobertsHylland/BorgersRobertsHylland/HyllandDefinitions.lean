/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hylland's theorem: definitions, and the converse

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 195-196), in the
form of a direct mechanism.

Finitely many agents `i : I` report von Neumann-Morgenstern utility functions on a finite set `C`
of candidates. As in the book no agent is indifferent between two candidates, and every such
utility function is possible: a report is an element of `StrictUtility C`. A `DecisionScheme`
assigns a lottery over the candidates to every profile of reports.

* `HyllandDSIC`: no agent can raise the own expected utility by a false report.
* `HyllandPositiveUnanimity`, `HyllandNegativeUnanimity`: Definition 10.17 in the direct form.
* `IsRandomDictatorship`: Definition 10.18 in the direct form, for any number of agents.
* A random dictatorship has all three properties (`hylland_converse_dsic`,
  `hylland_converse_positive`, `hylland_converse_negative`).
-/

namespace Borgers.RobertsHylland

variable {I C : Type*}

/-- A von Neumann-Morgenstern utility function on the candidates that does not assign the same
value to two different candidates (Börgers, p. 195). -/
abbrev StrictUtility (C : Type*) := {u : C → ℝ // Function.Injective u}

/-- A lottery over the candidates: an element of the book's `Δ(C)`. -/
abbrev CandidateLottery (C : Type*) [Fintype C] := {p : C → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}

/-- A rule that assigns to every profile of reported utility functions a lottery over the
candidates: a reduced direct mechanism of the voting model of Section 10.11. -/
abbrev DecisionScheme (I C : Type*) [Fintype C] := (I → StrictUtility C) → CandidateLottery C

/-- The expected utility of the lottery `p`. -/
def lotteryUtility [Fintype C] (u p : C → ℝ) : ℝ := ∑ x, u x * p x

/-- The candidate `x` is most preferred. -/
def IsBestCandidate (u : C → ℝ) (x : C) : Prop := ∀ y, u y ≤ u x

/-- The candidate `x` is least preferred. -/
def IsWorstCandidate (u : C → ℝ) (x : C) : Prop := ∀ y, u x ≤ u y

/-- Dominant strategy incentive compatibility: whatever the reports of the others, the truth gives
at least the expected utility of any other report. -/
def HyllandDSIC [Fintype C] [DecidableEq I] (φ : DecisionScheme I C) : Prop :=
  ∀ (i : I) (u : I → StrictUtility C) (v : StrictUtility C),
    lotteryUtility (u i).1 (φ (Function.update u i v)).1 ≤ lotteryUtility (u i).1 (φ u).1

/-- **Definition 10.17 (i)** (Börgers, p. 196), direct form: a candidate that every agent ranks
first is chosen with probability one. -/
def HyllandPositiveUnanimity [Fintype C] (φ : DecisionScheme I C) : Prop :=
  ∀ (u : I → StrictUtility C) (x : C), (∀ i, IsBestCandidate (u i).1 x) → (φ u).1 x = 1

/-- **Definition 10.17 (ii)** (Börgers, p. 196), direct form: a candidate that every agent ranks
last is chosen with probability zero. -/
def HyllandNegativeUnanimity [Fintype C] (φ : DecisionScheme I C) : Prop :=
  ∀ (u : I → StrictUtility C) (x : C), (∀ i, IsWorstCandidate (u i).1 x) → (φ u).1 x = 0

open Classical in
/-- The probability with which `x` is chosen by the random dictatorship with weights `p`: the sum
of the weights of the agents whose best candidate is `x`; the right side of (10.11). -/
noncomputable def dictatorshipProb [Fintype I] (p : I → ℝ) (u : I → C → ℝ) (x : C) : ℝ :=
  ∑ i, if IsBestCandidate (u i) x then p i else 0

/-- **Definition 10.18** (Börgers, p. 196), direct form and any number of agents: there are fixed
weights such that the best candidate of agent `i` is chosen with probability `p i`. -/
def IsRandomDictatorship [Fintype I] [Fintype C] (φ : DecisionScheme I C) : Prop :=
  ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ (u : I → StrictUtility C) (x : C), (φ u).1 x = dictatorshipProb p (fun i => (u i).1) x

theorem lottery_nonneg [Fintype C] (p : CandidateLottery C) (x : C) : 0 ≤ p.1 x := p.2.1 x

theorem lottery_sum [Fintype C] (p : CandidateLottery C) : ∑ x, p.1 x = 1 := p.2.2

theorem lottery_le_one [Fintype C] (p : CandidateLottery C) (x : C) : p.1 x ≤ 1 :=
  (Finset.single_le_sum (fun y _ => lottery_nonneg p y) (Finset.mem_univ x)).trans
    (lottery_sum p).le

theorem lottery_eq_zero_of_eq_one [Fintype C] {p : CandidateLottery C} {x y : C} (h : p.1 x = 1)
    (hy : y ≠ x) : p.1 y = 0 := by
  classical
  have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {x, y}) (lottery_nonneg p)
  rw [Finset.sum_pair hy.symm, lottery_sum p] at h1
  linarith [lottery_nonneg p y]

theorem bestCandidate_unique {u : C → ℝ} (hu : Function.Injective u) {x y : C}
    (hx : IsBestCandidate u x) (hy : IsBestCandidate u y) : x = y :=
  hu (le_antisymm (hy x) (hx y))

theorem exists_bestCandidate [Finite C] [Nonempty C] (u : C → ℝ) : ∃ x, IsBestCandidate u x := by
  have := Fintype.ofFinite C
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩

theorem dictatorshipProb_nonneg [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (u : I → C → ℝ)
    (x : C) : 0 ≤ dictatorshipProb p u x := by
  classical
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hp i; exact le_rfl]

/-- The expected value of `v` under a random dictatorship: the weighted sum of the values at the
best candidates `t i`. -/
theorem dictatorshipProb_utility [Fintype I] [Fintype C] (p : I → ℝ) (u : I → StrictUtility C)
    {t : I → C} (ht : ∀ i, IsBestCandidate (u i).1 (t i)) (v : C → ℝ) :
    lotteryUtility v (dictatorshipProb p fun i => (u i).1) = ∑ i, p i * v (t i) := by
  classical
  unfold lotteryUtility dictatorshipProb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (t i)]
  · simp only [ht i, ↓reduceIte]
    ring
  · intro x _ hx
    have : ¬ IsBestCandidate (u i).1 x := fun h => hx (bestCandidate_unique (u i).2 h (ht i))
    simp only [this, ↓reduceIte, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem dictatorshipProb_sum [Fintype I] [Fintype C] [Nonempty C] {p : I → ℝ}
    (hp : ∑ i, p i = 1) (u : I → StrictUtility C) :
    ∑ x, dictatorshipProb p (fun i => (u i).1) x = 1 := by
  choose t ht using fun i => exists_bestCandidate (u i).1
  have h := dictatorshipProb_utility p u ht fun _ => 1
  simpa only [lotteryUtility, one_mul, mul_one, hp] using h

/-- The random dictatorship with weights `p`, as a decision scheme. -/
noncomputable def randomDictatorship [Fintype I] [Fintype C] [Nonempty C] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : DecisionScheme I C :=
  fun u => ⟨dictatorshipProb p fun i => (u i).1, dictatorshipProb_nonneg hp _,
    dictatorshipProb_sum hs u⟩

theorem randomDictatorship_isRandomDictatorship [Fintype I] [Fintype C] [Nonempty C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    IsRandomDictatorship (randomDictatorship (C := C) p hp hs) :=
  ⟨p, hp, hs, fun _ _ => rfl⟩

/-- A random dictatorship is dominant strategy incentive-compatible: a report changes only whether
the own best candidate gets the own weight. -/
theorem hylland_converse_dsic [Fintype I] [DecidableEq I] [Fintype C] {φ : DecisionScheme I C}
    (h : IsRandomDictatorship φ) : HyllandDSIC φ := by
  obtain ⟨p, hp, -, hφ⟩ := h
  intro i u v
  rcases isEmpty_or_nonempty C with hC | hC
  · simp [lotteryUtility]
  choose t ht using fun i => exists_bestCandidate (u i).1
  choose t' ht' using fun j => exists_bestCandidate (Function.update u i v j).1
  rw [funext (hφ u), funext (hφ _), dictatorshipProb_utility p u ht,
    dictatorshipProb_utility p _ ht']
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
  rcases eq_or_ne j i with rfl | hj
  · exact ht j _
  · have h1 := ht' j
    rw [Function.update_of_ne hj] at h1
    rw [bestCandidate_unique (u j).2 h1 (ht j)]

/-- A random dictatorship satisfies positive unanimity. -/
theorem hylland_converse_positive [Fintype I] [Fintype C] {φ : DecisionScheme I C}
    (h : IsRandomDictatorship φ) : HyllandPositiveUnanimity φ := by
  obtain ⟨p, -, hs, hφ⟩ := h
  intro u x hx
  simp only [hφ, dictatorshipProb, hx, ↓reduceIte, hs]

/-- A random dictatorship satisfies negative unanimity as soon as there are two candidates. -/
theorem hylland_converse_negative [Fintype I] [Fintype C] [Nontrivial C] {φ : DecisionScheme I C}
    (h : IsRandomDictatorship φ) : HyllandNegativeUnanimity φ := by
  obtain ⟨p, -, -, hφ⟩ := h
  intro u x hx
  obtain ⟨y, hy⟩ := exists_ne x
  have h1 : ∀ i, ¬ IsBestCandidate (u i).1 x := fun i hb =>
    hy ((u i).2 (le_antisymm (hb y) (hx i y)))
  simp only [hφ, dictatorshipProb, h1, ↓reduceIte, Finset.sum_const_zero]

/-- The weights of a random dictatorship are determined by the rule if there are two candidates. -/
theorem randomDictatorship_weights_unique [Fintype I]
    {p q : I → ℝ} {w w' : StrictUtility C} {a b : C} (ha : IsBestCandidate w.1 a)
    (hb : IsBestCandidate w'.1 b) (hab : a ≠ b)
    (h : ∀ (u : I → StrictUtility C) (x : C),
      dictatorshipProb p (fun i => (u i).1) x = dictatorshipProb q (fun i => (u i).1) x) :
    p = q := by
  classical
  funext i
  have h1 := h (fun j => if j = i then w else w') a
  have h2 : ∀ r : I → ℝ,
      dictatorshipProb r (fun j => (if j = i then w else w').1) a = r i := by
    intro r
    unfold dictatorshipProb
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, ha]
    · intro j _ hj
      have : ¬ IsBestCandidate w'.1 a := fun h' => hab (bestCandidate_unique w'.2 h' hb)
      simp only [hj, ↓reduceIte, this]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rwa [h2, h2] at h1

end Borgers.RobertsHylland
