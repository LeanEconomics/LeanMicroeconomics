import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.OrderIsoNat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TopkisConvexGames.GreedyAlgorithm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.Monotone.Monovary
import CEFoundations.Relations
import ChoiceUnderUncertainty.AlternativeRepresentation
import ChoiceUnderUncertainty.HorseLotteries
import Mathlib.Data.Fintype.Lattice
import ChoiceUnderUncertainty.SubjectiveLotteries
import ChoiceUnderUncertainty.AnscombeAumann
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import ChoiceUnderUncertainty.SimpleLottery
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneContinuity
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Capacities (non-additive probabilities)

Gilboa, *Theory of Decision under Uncertainty*, Section 16.1 (pp. 208-209).

The state space `S` is finite and every subset is an event, so a set function is
`v : Finset S → ℝ`. `IsCapacity v` collects the three properties of p. 208, and `IsAdditiveOn`
is additivity over disjoint events. A probability vector `p : S → ℝ` gives the additive set
function `probSet p`; these are exactly the additive capacities (`additive_capacity_iff`).
-/

namespace Gilboa.ChoquetUtility

variable {S : Type*}

/-- A **capacity**, or non-additive probability (Gilboa, p. 208): (i) `v ∅ = 0`; (ii) `A ⊆ B`
implies `v A ≤ v B`; (iii) `v S = 1`. -/
structure IsCapacity [Fintype S] (v : Finset S → ℝ) : Prop where
  empty : v ∅ = 0
  mono : ∀ A B : Finset S, A ⊆ B → v A ≤ v B
  univ : v Finset.univ = 1

/-- A set function is **additive** if `v (A ∪ B) = v A + v B` for all disjoint `A` and `B`
(Gilboa, p. 208). -/
def IsAdditiveSet [DecidableEq S] (v : Finset S → ℝ) : Prop :=
  ∀ A B : Finset S, Disjoint A B → v (A ∪ B) = v A + v B

/-- A **probability vector** on the finite state space: nonnegative weights with sum one. -/
structure IsProbVector [Fintype S] (p : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  total : ∑ s, p s = 1

/-- The additive set function of a vector of weights. -/
def probSet (p : S → ℝ) (A : Finset S) : ℝ := ∑ s ∈ A, p s

/-- The values of a capacity lie in `[0, 1]`. -/
theorem IsCapacity.mem_Icc [Fintype S] {v : Finset S → ℝ} (h : IsCapacity v) (A : Finset S) :
    v A ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.empty ▸ h.mono ∅ A (Finset.empty_subset A), h.univ ▸ h.mono A _ (Finset.subset_univ A)⟩

/-- A state space that carries a capacity is not empty. -/
theorem IsCapacity.nonempty [Fintype S] {v : Finset S → ℝ} (h : IsCapacity v) : Nonempty S := by
  by_contra hn
  have he : (Finset.univ : Finset S) = ∅ := Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 hn)
  have := h.univ
  rw [he, h.empty] at this
  exact zero_ne_one this

/-- The set function of a vector of weights is additive. -/
theorem probSet_additive [DecidableEq S] (p : S → ℝ) : IsAdditiveSet (probSet p) :=
  fun _ _ h => Finset.sum_union h

/-- The set function of a probability vector is a capacity. -/
theorem IsProbVector.isCapacity [Fintype S] {p : S → ℝ} (h : IsProbVector p) :
    IsCapacity (probSet p) :=
  ⟨rfl, fun _ _ hAB => Finset.sum_le_sum_of_subset_of_nonneg hAB fun s _ _ => h.nonneg s, h.total⟩

/-- An additive set function is the sum of its values at the single states. -/
theorem IsAdditiveSet.eq_probSet [DecidableEq S] {v : Finset S → ℝ} (h : IsAdditiveSet v) :
    v = probSet fun s => v {s} := by
  have h0 : v ∅ = 0 := by
    have := h ∅ ∅ (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at this
    linarith
  funext A
  induction A using Finset.induction_on with
  | empty => simpa [probSet] using h0
  | insert a A ha ih =>
    rw [Finset.insert_eq, h _ _ (Finset.disjoint_singleton_left.2 ha), ih, probSet, probSet,
      ← Finset.insert_eq, Finset.sum_insert ha]

/-- **The additive capacities are the probability measures** on the finite set `S`
(Gilboa, p. 208). -/
theorem additive_capacity_iff [Fintype S] [DecidableEq S] {v : Finset S → ℝ} :
    IsCapacity v ∧ IsAdditiveSet v ↔ ∃ p : S → ℝ, IsProbVector p ∧ v = probSet p := by
  constructor
  · rintro ⟨h, ha⟩
    have he := ha.eq_probSet
    exact ⟨_, ⟨fun s => (h.mem_Icc {s}).1, (congrFun he _).symm.trans h.univ⟩, he⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.isCapacity, probSet_additive p⟩

/-- The set function of a vector determines the vector. -/
theorem probSet_injective : Function.Injective (probSet (S := S)) := fun p q h =>
  funext fun s => by simpa [probSet] using congrFun h {s}

/-! ### The unknown coin -/

/-- The capacity of the unknown coin (Gilboa, p. 208): each side has `.4`, both together `1`. -/
noncomputable def coinCapacity (A : Finset (Fin 2)) : ℝ :=
  if A.card = 0 then 0 else if A.card = 1 then 2 / 5 else 1

/-- **The unknown coin** (Gilboa, p. 208): `v(H) = v(T) = .4` and `v(H ∪ T) = 1` define a
capacity that is not additive. -/
theorem claim_16_1_unknown_coin : IsCapacity coinCapacity ∧ coinCapacity {0} = 2 / 5 ∧
    coinCapacity {1} = 2 / 5 ∧ coinCapacity ({0} ∪ {1}) = 1 ∧ ¬ IsAdditiveSet coinCapacity := by
  have h0 : coinCapacity {0} = 2 / 5 := by simp [coinCapacity]
  have h1 : coinCapacity {1} = 2 / 5 := by simp [coinCapacity]
  have h2 : coinCapacity ({0} ∪ {1}) = 1 := by
    simp [coinCapacity]
  refine ⟨⟨by simp [coinCapacity], fun A B hAB => ?_, by simp [coinCapacity]⟩, h0, h1, h2,
    fun h => ?_⟩
  · have := Finset.card_le_card hAB
    unfold coinCapacity
    split_ifs <;> first | omega | norm_num
  · have := h {0} {1} (by decide)
    rw [h0, h1, h2] at this
    norm_num at this

/-- **Footnote 111** (Gilboa, p. 208): Choquet's continuity requirements hold trivially when `S`
is finite, because a monotone sequence of events is eventually constant. -/
theorem footnote_111 [Finite S] (v : Finset S → ℝ) (A : ℕ → Finset S)
    (hA : Monotone A ∨ Antitone A) : ∃ B : Finset S, ∃ N, ∀ n ≥ N, A n = B ∧ v (A n) = v B := by
  have := Fintype.ofFinite S
  have key : ∃ N, ∀ n ≥ N, A n = A N := by
    rcases hA with h | h
    · obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨A, h⟩
      exact ⟨N, fun n hn => (hN n hn).symm⟩
    · classical
      obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
        ⟨fun n => (A n)ᶜ, fun i j hij => Finset.compl_subset_compl.2 (h hij)⟩
      exact ⟨N, fun n hn => compl_injective (hN n hn).symm⟩
  obtain ⟨N, hN⟩ := key
  exact ⟨A N, N, fun n hn => ⟨hN n hn, by rw [hN n hn]⟩⟩

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Choquet integral on a finite state space

Gilboa, *Theory of Decision under Uncertainty*, Sections 16.2-16.3 (pp. 210-213).

`choquet v f` lists the states from high to low values of `f` and gives each state the increment
of `v` when it joins the states before it. These increments are the payoffs `greedy v π` of the
greedy algorithm for the game `v` (Topkis, *Supermodularity and Complementarity*, p. 210). By
`choquet_eq_greedy` any list with this property gives the same number. `choquet_eq_sum` computes
the integral from any weights that agree with `v` on the events `{f ≥ t}`; the formulas of the
book are deduced from it in `ChoquetFormulas`.

Properties: monotone, invariant to shifts, positively homogeneous, Lipschitz with constant one.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames MeasureTheory

variable {S : Type*} [Fintype S]

/-- The event `{f ≥ t}`. -/
noncomputable def upperLevel (f : S → ℝ) (t : ℝ) : Finset S := Finset.univ.filter fun s => t ≤ f s

theorem mem_upperLevel {f : S → ℝ} {t : ℝ} {s : S} : s ∈ upperLevel f t ↔ t ≤ f s := by
  simp [upperLevel]

/-- The permutation `π` lists the states from high to low values of `f`. -/
def IsDecreasingPerm (π : Fin (Fintype.card S) ≃ S) (f : S → ℝ) : Prop :=
  Antitone fun j => f (π j)

/-- Every function is decreasing along some permutation of the states. -/
theorem exists_decreasingPerm (f : S → ℝ) : ∃ π, IsDecreasingPerm π f := by
  obtain ⟨π, h⟩ := exists_perm_monotone fun s => -f s
  exact ⟨π, fun i j hij => neg_le_neg_iff.1 (h hij)⟩

/-- The **Choquet integral** `∫ f dv` (Gilboa, p. 212, in the form of p. 213): the states are
listed from high to low values of `f`, and the value at a state is weighted by the increment of
`v` when the state joins the states before it. -/
noncomputable def choquet (v : Finset S → ℝ) (f : S → ℝ) : ℝ :=
  ∑ s, greedy v (Classical.choose (exists_decreasingPerm f)) s * f s

/-! ### Computation from the events `{f ≥ t}` -/

omit [Fintype S] in
/-- A step function is integrable. -/
theorem step_intervalIntegrable (c w a b : ℝ) :
    IntervalIntegrable (fun t => if t ≤ c then w else 0) volume a b := by
  have h1 : Antitone fun t : ℝ => if t ≤ c then (1 : ℝ) else 0 := by
    intro x y hxy
    by_cases hy : y ≤ c
    · simp [hy, hxy.trans hy]
    · simp only [hy, ↓reduceIte]
      split_ifs <;> norm_num
  have h2 := (h1.intervalIntegrable (μ := volume) (a := a) (b := b)).const_mul w
  refine h2.congr fun t _ => ?_
  split_ifs <;> simp

omit [Fintype S] in
/-- The integral of a step that ends at `c`. -/
theorem integral_step {m M c w : ℝ} (hm : m ≤ c) (hM : c ≤ M) :
    ∫ t in m..M, (if t ≤ c then w else 0) = w * (c - m) := by
  have hi := step_intervalIntegrable c w
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi m c) (hi c M)]
  have e1 : ∫ t in m..c, (if t ≤ c then w else 0) = ∫ _ in m..c, w := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hm] at ht
    simp [ht.2]
  have e2 : ∫ t in c..M, (if t ≤ c then w else 0) = ∫ _ in c..M, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hM] at ht
    simp [not_le.2 ht.1]
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_zero, smul_eq_mul]
  ring

omit [Fintype S] in
/-- A weighted sum as the integral of the weights of the sets `{x ≥ t}`. -/
theorem sum_mul_eq_integral {J : Type*} [Fintype J] (w x : J → ℝ) {m M : ℝ}
    (hm : ∀ j, m ≤ x j) (hM : ∀ j, x j ≤ M) : ∑ j, w j * x j =
      m * ∑ j, w j + ∫ t in m..M, ∑ j ∈ upperLevel x t, w j := by
  have e : ∀ t, ∑ j ∈ upperLevel x t, w j = ∑ j, if t ≤ x j then w j else 0 := fun t =>
    Finset.sum_filter _ _
  simp only [e]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_step (hm j) (hM j)]
    ring
  · exact fun j _ => step_intervalIntegrable _ _ _ _

omit [Fintype S] in
/-- Finitely many functions on finite sets have common bounds. -/
theorem exists_bounds {J K : Type*} [Finite J] [Finite K] (x : J → ℝ) (y : K → ℝ) :
    ∃ m M : ℝ, m ≤ M ∧ (∀ j, m ≤ x j ∧ x j ≤ M) ∧ ∀ k, m ≤ y k ∧ y k ≤ M := by
  obtain ⟨a, ha⟩ := (Set.finite_range x).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range x).bddAbove
  obtain ⟨c, hc⟩ := (Set.finite_range y).bddBelow
  obtain ⟨d, hd⟩ := (Set.finite_range y).bddAbove
  refine ⟨min (min a c) 0, max (max b d) 0, (min_le_right _ _).trans (le_max_right _ _),
    fun j => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (ha ⟨j, rfl⟩)
  · exact (hb ⟨j, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hc ⟨k, rfl⟩)
  · exact (hd ⟨k, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Along a decreasing permutation the greedy weights agree with `v` on the events `{f ≥ t}`. -/
theorem greedy_upperLevel {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {π : Fin (Fintype.card S) ≃ S} (hπ : IsDecreasingPerm π f) (t : ℝ) :
    ∑ s ∈ upperLevel f t, greedy v π s = v (upperLevel f t) := by
  have h : ahead π (upperLevel f t).card = upperLevel f t := by
    refine ahead_eq_of_before fun a ha b hb => ?_
    by_contra hlt
    have h1 := hπ (not_lt.1 hlt)
    simp only [Equiv.apply_symm_apply] at h1
    exact hb (mem_upperLevel.2 ((mem_upperLevel.1 ha).trans h1))
  have h2 := greedy_sum_ahead v π (Finset.card_le_univ (upperLevel f t))
  rwa [h, h0, sub_zero] at h2

/-- Two weighted sums are equal if the weights agree on the sets of high values. -/
theorem sum_eq_of_upperLevel {J K : Type*} [Fintype J] [Fintype K] {w x : J → ℝ} {w' y : K → ℝ}
    (h : ∀ t, ∑ j ∈ upperLevel x t, w j = ∑ k ∈ upperLevel y t, w' k) :
    ∑ j, w j * x j = ∑ k, w' k * y k := by
  obtain ⟨m, M, -, hx, hy⟩ := exists_bounds x y
  have e1 : upperLevel x m = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun j => mem_upperLevel.2 (hx j).1
  have e2 : upperLevel y m = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun j => mem_upperLevel.2 (hy j).1
  have hu := h m
  rw [e1, e2] at hu
  rw [sum_mul_eq_integral w x (fun j => (hx j).1) fun j => (hx j).2,
    sum_mul_eq_integral w' y (fun j => (hy j).1) fun j => (hy j).2, hu]
  simp only [h]

/-- **The Choquet integral from any suitable weights.** If the weights `w` and values `x` on a
finite set `J` agree with `v` and `f` on all events `{f ≥ t}`, then `∫ f dv = ∑ j, w j * x j`. -/
theorem choquet_eq_sum {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} {J : Type*} [Fintype J]
    {w x : J → ℝ} (h : ∀ t, ∑ j ∈ upperLevel x t, w j = v (upperLevel f t)) :
    choquet v f = ∑ j, w j * x j :=
  sum_eq_of_upperLevel fun t => by
    rw [h, greedy_upperLevel h0 (Classical.choose_spec (exists_decreasingPerm f))]

/-- **The integral does not depend on the list of the states** (Gilboa, p. 213): every permutation
along which `f` is non-increasing gives the same number. -/
theorem choquet_eq_greedy {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {π : Fin (Fintype.card S) ≃ S} (hπ : IsDecreasingPerm π f) :
    choquet v f = ∑ s, greedy v π s * f s :=
  choquet_eq_sum h0 (greedy_upperLevel h0 hπ)

/-- The integral as an integral over levels between two bounds of `f`. -/
theorem choquet_eq_integral {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} {m M : ℝ}
    (hm : ∀ s, m ≤ f s) (hM : ∀ s, f s ≤ M) :
    choquet v f = m * v Finset.univ + ∫ t in m..M, v (upperLevel f t) := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  rw [choquet_eq_greedy h0 hπ, sum_mul_eq_integral _ _ hm hM, greedy_sum_univ, h0, sub_zero]
  simp only [greedy_upperLevel h0 hπ]

/-! ### Properties -/

/-- For a monotone set function `v(f ≥ t)` is a non-increasing function of `t`
(Gilboa, p. 212). -/
theorem claim_16_2_level_antitone {v : Finset S → ℝ} (hv : ∀ A B : Finset S, A ⊆ B → v A ≤ v B)
    (f : S → ℝ) : Antitone fun t => v (upperLevel f t) := fun _ _ h =>
  hv _ _ fun _ hs => mem_upperLevel.2 (h.trans (mem_upperLevel.1 hs))

/-- **The Choquet integral is monotone** in the integrand (Gilboa, pp. 211 and 212). -/
theorem claim_16_3_monotone {v : Finset S → ℝ} (h0 : v ∅ = 0)
    (hv : ∀ A B : Finset S, A ⊆ B → v A ≤ v B) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) :
    choquet v f ≤ choquet v g := by
  obtain ⟨m, M, hmM, hf, hg⟩ := exists_bounds f g
  rw [choquet_eq_integral h0 (fun s => (hf s).1) fun s => (hf s).2,
    choquet_eq_integral h0 (fun s => (hg s).1) fun s => (hg s).2, add_le_add_iff_left]
  refine intervalIntegral.integral_mono_on hmM
    (claim_16_2_level_antitone hv f).intervalIntegrable
    (claim_16_2_level_antitone hv g).intervalIntegrable fun t _ => hv _ _ fun s hs => ?_
  exact mem_upperLevel.2 ((mem_upperLevel.1 hs).trans (h s))

/-- **Shifts** (Gilboa, p. 212): `∫ (f + c) dv = ∫ f dv + c` for every `f` and every constant
`c`. Only `v ∅ = 0` and `v S = 1` are used. -/
theorem claim_16_2_shift {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1) (f : S → ℝ)
    (c : ℝ) : choquet v (fun s => f s + c) = choquet v f + c := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  have hπ' : IsDecreasingPerm π fun s => f s + c := fun i j hij =>
    add_le_add (hπ hij) le_rfl
  rw [choquet_eq_greedy h0 hπ, choquet_eq_greedy h0 hπ']
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, greedy_sum_univ, h0, h1, sub_zero, one_mul]

/-- **Multiplication by a nonnegative constant** (Gilboa, p. 212). -/
theorem claim_16_3_homogeneous {v : Finset S → ℝ} (h0 : v ∅ = 0) (f : S → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : choquet v (fun s => c * f s) = c * choquet v f := by
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  have hπ' : IsDecreasingPerm π fun s => c * f s := fun i j hij =>
    mul_le_mul_of_nonneg_left (hπ hij) hc
  rw [choquet_eq_greedy h0 hπ, choquet_eq_greedy h0 hπ', Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The integral of a constant. -/
theorem choquet_const {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1) (c : ℝ) :
    choquet v (fun _ => c) = c := by
  have hπ : IsDecreasingPerm (Fintype.equivFin S).symm fun _ : S => c := fun _ _ _ => le_rfl
  rw [choquet_eq_greedy h0 hπ, ← Finset.sum_mul, greedy_sum_univ, h0, h1, sub_zero, one_mul]

/-- The integral after an increasing affine transformation. -/
theorem choquet_affine {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1) (f : S → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : choquet v (fun s => a * f s + b) = a * choquet v f + b := by
  rw [claim_16_2_shift h0 h1 (fun s => a * f s) b, claim_16_3_homogeneous h0 f ha]

/-- The Choquet integral is Lipschitz with constant one in the supremum norm. -/
theorem choquet_lipschitz {v : Finset S → ℝ} (h : IsCapacity v) (f g : S → ℝ) {d : ℝ}
    (hd : ∀ s, |f s - g s| ≤ d) : |choquet v f - choquet v g| ≤ d := by
  have h1 := claim_16_3_monotone h.empty h.mono (f := f) (g := fun s => g s + d)
    fun s => by linarith [(abs_le.1 (hd s)).2]
  have h2 := claim_16_3_monotone h.empty h.mono (f := g) (g := fun s => f s + d)
    fun s => by linarith [(abs_le.1 (hd s)).1]
  rw [claim_16_2_shift h.empty h.univ] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The Choquet integral is continuous** in the integrand (Gilboa, p. 212). -/
theorem claim_16_3_continuous {v : Finset S → ℝ} (h : IsCapacity v) :
    Continuous (choquet v) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact choquet_lipschitz h f g fun s => by
    simpa [Real.dist_eq] using dist_le_pi_dist f g s

/-- The integral of the indicator function of an event is its capacity. -/
theorem choquet_indicator [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) (A : Finset S) :
    choquet v (fun s => if s ∈ A then 1 else 0) = v A := by
  have h := choquet_eq_sum (v := v) h0 (f := fun s => if s ∈ A then (1 : ℝ) else 0)
    (J := Bool) (w := fun b => if b then v A else v Finset.univ - v A)
    (x := fun b => if b then 1 else 0) fun t => by
      rcases le_or_gt t 0 with ht | ht
      · have e1 : upperLevel (fun b : Bool => if b then (1 : ℝ) else 0) t = Finset.univ :=
          Finset.eq_univ_iff_forall.2 fun b => mem_upperLevel.2 (by
            split_ifs <;> linarith)
        have e2 : upperLevel (fun s => if s ∈ A then (1 : ℝ) else 0) t = Finset.univ :=
          Finset.eq_univ_iff_forall.2 fun b => mem_upperLevel.2 (by
            split_ifs <;> linarith)
        rw [e1, e2]
        simp
      · rcases le_or_gt t 1 with ht1 | ht1
        · have e1 : upperLevel (fun b : Bool => if b then (1 : ℝ) else 0) t = {true} := by
            ext b
            cases b <;> simp [mem_upperLevel, ht, ht1]
          have e2 : upperLevel (fun s => if s ∈ A then (1 : ℝ) else 0) t = A := by
            ext s
            by_cases hs : s ∈ A <;> simp [mem_upperLevel, hs, ht, ht1]
          rw [e1, e2]
          simp
        · have e1 : upperLevel (fun b : Bool => if b then (1 : ℝ) else 0) t = ∅ := by
            ext b
            cases b <;> simp [mem_upperLevel, ht, ht1]
          have e2 : upperLevel (fun s => if s ∈ A then (1 : ℝ) else 0) t = ∅ := by
            ext s
            by_cases hs : s ∈ A <;> simp [mem_upperLevel, hs, ht, ht1]
          rw [e1, e2, h0]
          simp
  rw [h]
  simp

/-- The integral of the bet that pays `a` on the event `A` and `b ≤ a` elsewhere. -/
theorem choquet_bet [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1)
    (A : Finset S) {a b : ℝ} (hab : b ≤ a) :
    choquet v (fun s => if s ∈ A then a else b) = b + (a - b) * v A := by
  have e : (fun s => if s ∈ A then a else b) =
      fun s => (a - b) * (if s ∈ A then 1 else 0) + b := by
    funext s
    split_ifs <;> ring
  rw [e, choquet_affine h0 h1 _ (sub_nonneg.2 hab), choquet_indicator h0]
  ring

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Formulas for the Choquet integral

Gilboa, *Theory of Decision under Uncertainty*, Section 16.2 (pp. 211-213).

`IsRepresentation x E f` says that `f = (x₁, E₁; ...; xₘ, Eₘ)`: the events `E j` form a partition
(empty events are allowed) and `f = x j` on `E j`. The book's formula (23), its second form on
p. 213 and the formula with the integral of `v(f ≥ t)` are proved for every such representation
with `x₁ ≥ ... ≥ xₘ`. Formula (23) needs no sign condition on `f`; the definition by a shift for
functions with negative values therefore gives the same integral.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames MeasureTheory

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- `f = (x₁, E₁; ...; xₘ, Eₘ)` (Gilboa, p. 209): the events `E j` are disjoint and cover `S`, and
`f` takes the value `x j` on `E j`. -/
structure IsRepresentation {J : Type*} (x : J → ℝ) (E : J → Finset S) (f : S → ℝ) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (E i) (E j)
  cover : ∀ s, ∃ j, s ∈ E j
  value : ∀ j, ∀ s ∈ E j, f s = x j

/-- The union of the first `k` events of a list. -/
def firstEvents [DecidableEq S] {m : ℕ} (E : Fin m → Finset S) (k : ℕ) : Finset S :=
  (Finset.univ.filter fun i : Fin m => (i : ℕ) < k).biUnion E

omit [Fintype S] in
theorem mem_firstEvents [DecidableEq S] {m : ℕ} {E : Fin m → Finset S} {k : ℕ} {s : S} :
    s ∈ firstEvents E k ↔ ∃ i : Fin m, (i : ℕ) < k ∧ s ∈ E i := by
  simp [firstEvents]

omit [Fintype S] in
theorem firstEvents_zero [DecidableEq S] {m : ℕ} (E : Fin m → Finset S) :
    firstEvents E 0 = ∅ := by
  ext s
  simp [mem_firstEvents]

omit [Fintype S] in
theorem firstEvents_succ [DecidableEq S] {m : ℕ} (E : Fin m → Finset S) (j : Fin m) :
    firstEvents E (j + 1) = firstEvents E j ∪ E j := by
  ext s
  rw [Finset.mem_union, mem_firstEvents, mem_firstEvents]
  constructor
  · rintro ⟨i, hi, hs⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inl ⟨i, h, hs⟩
    · exact Or.inr (Fin.ext h ▸ hs)
  · rintro (⟨i, hi, hs⟩ | hs)
    · exact ⟨i, hi.trans (Nat.lt_succ_self _), hs⟩
    · exact ⟨j, Nat.lt_succ_self _, hs⟩

omit [Fintype S] in
/-- For a non-increasing list the values `≥ t` are the first ones. -/
theorem exists_initial_segment {m : ℕ} {x : Fin m → ℝ} (hx : Antitone x) (t : ℝ) :
    ∃ k ≤ m, ∀ j : Fin m, t ≤ x j ↔ (j : ℕ) < k := by
  classical
  by_cases h : ∃ n, ∃ hn : n < m, ¬ t ≤ x ⟨n, hn⟩
  · obtain ⟨hk, hk'⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hk.le, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · by_contra hlt
      exact hk' (hj.trans (hx (Fin.le_def.2 (not_lt.1 hlt))))
    · by_contra hn
      exact Nat.find_min h hj ⟨j.2, hn⟩
  · refine ⟨m, le_rfl, fun j => ⟨fun _ => j.2, fun _ => ?_⟩⟩
    by_contra hn
    exact h ⟨j, j.2, hn⟩

/-- The increments of `v` along the events of a representation agree with `v` on `{f ≥ t}`. -/
theorem increments_upperLevel [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {m : ℕ} {x : Fin m → ℝ} {E : Fin m → Finset S} (h : IsRepresentation x E f)
    (hx : Antitone x) (t : ℝ) :
    ∑ j ∈ upperLevel x t, (v (firstEvents E (j + 1)) - v (firstEvents E j)) =
      v (upperLevel f t) := by
  obtain ⟨k, hk, hj⟩ := exists_initial_segment hx t
  have e1 : firstEvents E k = upperLevel f t := by
    ext s
    rw [mem_firstEvents, mem_upperLevel]
    constructor
    · rintro ⟨i, hi, hs⟩
      rw [h.value i s hs]
      exact (hj i).2 hi
    · intro hs
      obtain ⟨i, hi⟩ := h.cover s
      exact ⟨i, (hj i).1 (h.value i s hi ▸ hs), hi⟩
  have e2 : ∑ j ∈ upperLevel x t, (v (firstEvents E (j + 1)) - v (firstEvents E j)) =
      ∑ j : Fin m, (fun i : ℕ => if i < k then
        v (firstEvents E (i + 1)) - v (firstEvents E i) else 0) j := by
    rw [upperLevel, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => if_congr (hj j) rfl rfl
  have e3 : (Finset.range m).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e2, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then
      v (firstEvents E (i + 1)) - v (firstEvents E i) else 0) m, ← Finset.sum_filter, e3,
    Finset.sum_range_sub (fun i => v (firstEvents E i)), firstEvents_zero, h0, e1, sub_zero]

/-- **The second form of (23)** (Gilboa, p. 213): `∫ f dv` is the sum of
`xⱼ [v(E₁ ∪ ... ∪ Eⱼ) - v(E₁ ∪ ... ∪ Eⱼ₋₁)]` for every representation with `x₁ ≥ ... ≥ xₘ`. -/
theorem claim_16_3_increments [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {m : ℕ} {x : Fin m → ℝ} {E : Fin m → Finset S} (h : IsRepresentation x E f)
    (hx : Antitone x) :
    choquet v f = ∑ j : Fin m, x j * (v (firstEvents E (j + 1)) - v (firstEvents E j)) := by
  rw [choquet_eq_sum h0 (increments_upperLevel h0 h hx)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The next value `xⱼ₊₁` of a list, with the convention `xₘ₊₁ = 0` (Gilboa, p. 212). -/
def nextValue {m : ℕ} (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  if h : (j : ℕ) + 1 < m then x ⟨j + 1, h⟩ else 0

omit [Fintype S] in
/-- Summation by parts for the two forms of (23). -/
theorem sum_by_parts {m : ℕ} (x : Fin m → ℝ) {W : ℕ → ℝ} (h0 : W 0 = 0) :
    ∑ j : Fin m, (x j - nextValue x j) * W (j + 1) = ∑ j : Fin m, x j * (W (j + 1) - W j) := by
  let a : ℕ → ℝ := fun n => if h : n < m then x ⟨n, h⟩ else 0
  have ha : ∀ j : Fin m, x j = a j := fun j => by simp [a]
  have hb : ∀ j : Fin m, nextValue x j = a (j + 1) := fun j => rfl
  have key : ∀ n, ∑ j ∈ Finset.range n, (a j - a (j + 1)) * W (j + 1) =
      ∑ j ∈ Finset.range n, a j * (W (j + 1) - W j) - a n * W n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hm : a m = 0 := by simp [a]
  have h1 := key m
  rw [hm, zero_mul, sub_zero, ← Fin.sum_univ_eq_sum_range (fun j => (a j - a (j + 1)) * W (j + 1)),
    ← Fin.sum_univ_eq_sum_range (fun j => a j * (W (j + 1) - W j))] at h1
  simp only [ha, hb]
  exact h1

/-- **Formula (23)** (Gilboa, p. 212): `∫ f dv = ∑ⱼ (xⱼ - xⱼ₊₁) v(E₁ ∪ ... ∪ Eⱼ)` with the
convention `xₘ₊₁ = 0`, for every representation of `f` with `x₁ ≥ ... ≥ xₘ`. The book states it
for `f ≥ 0`; no sign condition is needed. -/
theorem equation_23 [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {m : ℕ} {x : Fin m → ℝ} {E : Fin m → Finset S} (h : IsRepresentation x E f)
    (hx : Antitone x) :
    choquet v f = ∑ j : Fin m, (x j - nextValue x j) * v (firstEvents E (j + 1)) := by
  rw [claim_16_3_increments h0 h hx]
  exact (sum_by_parts x (W := fun k => v (firstEvents E k)) (by
    rw [firstEvents_zero, h0])).symm

/-- Every function has a representation with values in decreasing order and single states as
events (Gilboa, p. 213). -/
theorem exists_representation (f : S → ℝ) :
    ∃ (x : Fin (Fintype.card S) → ℝ) (E : Fin (Fintype.card S) → Finset S),
      IsRepresentation x E f ∧ Antitone x ∧ ∀ j, (E j).card = 1 := by
  classical
  obtain ⟨π, hπ⟩ := exists_decreasingPerm f
  refine ⟨fun j => f (π j), fun j => {π j}, ⟨fun i j hij => ?_, fun s => ⟨π.symm s, by simp⟩,
    fun j s hs => by rw [Finset.mem_singleton.1 hs]⟩, hπ, fun j => Finset.card_singleton _⟩
  exact Finset.disjoint_singleton.2 fun h => hij (π.injective h)

/-- **The integral of the decumulative capacity** (Gilboa, p. 212): for `f ≥ 0`,
`∫ f dv = ∫₀^∞ v(f ≥ t) dt`. -/
theorem claim_16_2_layer {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s) :
    choquet v f = ∫ t in Set.Ioi (0 : ℝ), v (upperLevel f t) := by
  obtain ⟨m, M, -, hb, -⟩ := exists_bounds f f
  have hM : ∀ s, f s ≤ max M 0 := fun s => (hb s).2.trans (le_max_left _ _)
  have e : ∫ t in Set.Ioi (0 : ℝ), v (upperLevel f t) =
      ∫ t in Set.Ioc (0 : ℝ) (max M 0), v (upperLevel f t) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun t ht => ?_
    have h1 : max M 0 < t := by
      by_contra hn
      exact ht.2 ⟨ht.1, not_lt.1 hn⟩
    have h2 : upperLevel f t = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun s hs =>
      not_lt.2 (mem_upperLevel.1 hs) ((hM s).trans_lt h1)
    rw [h2, h0]
  rw [e, choquet_eq_integral h0 hf hM, zero_mul, zero_add,
    intervalIntegral.integral_of_le (le_max_right _ _)]

/-- The function `v(f ≥ t)` is integrable on `(0, ∞)`, so the integral on the right of
`claim_16_2_layer` is not the default value (Gilboa, p. 212). -/
theorem claim_16_2_layer_integrable {v : Finset S → ℝ} (h0 : v ∅ = 0)
    (hv : ∀ A B : Finset S, A ⊆ B → v A ≤ v B) (f : S → ℝ) :
    IntegrableOn (fun t => v (upperLevel f t)) (Set.Ioi 0) := by
  obtain ⟨m, M, -, hb, -⟩ := exists_bounds f f
  have h1 := (claim_16_2_level_antitone hv f).intervalIntegrable (μ := volume) (a := 0)
    (b := max M 0)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)] at h1
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have h2 : max M 0 < t := by
    by_contra hn
    exact ht.2 ⟨ht.1, not_lt.1 hn⟩
  have h3 : upperLevel f t = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun s hs =>
    not_lt.2 (mem_upperLevel.1 hs) (((hb s).2.trans (le_max_left _ _)).trans_lt h2)
  simp only [h3, h0]

/-- **Functions with negative values** (Gilboa, p. 212): the book fixes the integral of `f ≥ 0`
and puts `∫ f dv = ∫ (f + c) dv - c` for some `c > 0` with `f + c ≥ 0`. For any choice of the
constants this is `choquet v`. -/
theorem claim_16_2_negative {v : Finset S → ℝ} (h0 : v ∅ = 0) (h1 : v Finset.univ = 1)
    (I : (S → ℝ) → ℝ) (hI : ∀ f : S → ℝ, (∀ s, 0 ≤ f s) → I f = choquet v f)
    (hs : ∀ f : S → ℝ, ∃ c > 0, (∀ s, 0 ≤ f s + c) ∧ I f = I (fun s => f s + c) - c) :
    I = choquet v := by
  funext f
  obtain ⟨c, -, hc, he⟩ := hs f
  rw [he, hI _ hc, claim_16_2_shift h0 h1]
  ring

/-! ### Additive set functions -/

/-- For an additive set function the Choquet integral is the expectation. -/
theorem choquet_probSet (p f : S → ℝ) : choquet (probSet p) f = ∑ s, p s * f s :=
  choquet_eq_sum rfl fun _ => rfl

omit [Fintype S] in
/-- The Riemann-style sum `R(f, v) = ∑ⱼ xⱼ v(Eⱼ)` of a representation (Gilboa, p. 209). -/
def riemannSum {J : Type*} [Fintype J] (v : Finset S → ℝ) (x : J → ℝ) (E : J → Finset S) : ℝ :=
  ∑ j, x j * v (E j)

/-- **Additive `v`** (Gilboa, p. 212): if `v` is additive, the Choquet integral is the
Riemann-style sum `∑ⱼ xⱼ v(Eⱼ)` of every representation of `f`, in any order. -/
theorem claim_16_2_additive [DecidableEq S] {v : Finset S → ℝ} (hv : IsAdditiveSet v)
    {f : S → ℝ} {J : Type*} [Fintype J] {x : J → ℝ} {E : J → Finset S}
    (h : IsRepresentation x E f) : choquet v f = riemannSum v x E := by
  classical
  rw [hv.eq_probSet, choquet_probSet, riemannSum]
  have hc : Finset.univ = Finset.univ.biUnion E := by
    ext s
    simpa using h.cover s
  rw [hc, Finset.sum_biUnion fun i _ j _ hij => h.disjoint i j hij]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [probSet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [h.value j s hs, mul_comm]

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Why the Riemann-style sum does not work

Gilboa, *Theory of Decision under Uncertainty*, Sections 16.1-16.2 (pp. 209-211).

With a non-additive `v` the sum `R(f, v) = ∑ xᵢ v(Eᵢ)` depends on the representation of `f`. If the
maximal events `{f = x}` are used (`riemannMax`), it is neither continuous nor monotone. The test
functions are those of the book: `bump A B e` is `1 + e` on `A`, `1` on `B` and `0` elsewhere.
Their Choquet integral has neither fault.
-/

namespace Gilboa.ChoquetUtility

open Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The Riemann-style sum over the maximal events on which `f` is constant (Gilboa, p. 210). -/
noncomputable def riemannMax (v : Finset S → ℝ) (f : S → ℝ) : ℝ :=
  ∑ t ∈ Finset.univ.image f, t * v (Finset.univ.filter fun s => f s = t)

omit [DecidableEq S] in
/-- With distinct values `xⱼ` the Riemann-style sum is the one over maximal events. -/
theorem riemannMax_eq {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ} {J : Type*} [Fintype J]
    {x : J → ℝ} {E : J → Finset S} (h : IsRepresentation x E f) (hx : Function.Injective x) :
    riemannMax v f = riemannSum v x E := by
  classical
  have hs : Finset.univ.image f ⊆ Finset.univ.image x := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj⟩ := h.cover s
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, (h.value j s hj).symm⟩
  rw [riemannMax, Finset.sum_subset hs fun t _ ht => ?_, Finset.sum_image fun i _ j _ hij => hx hij,
    riemannSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ext s
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hs⟩
      obtain ⟨i, hi⟩ := h.cover s
      rwa [← hx ((h.value i s hi).symm.trans hs)]
    · exact fun hs => ⟨Finset.mem_univ s, h.value j s hs⟩
  · have : (Finset.univ.filter fun s => f s = t) = ∅ := Finset.filter_eq_empty_iff.2 fun s _ hs =>
      ht (Finset.mem_image.2 ⟨s, Finset.mem_univ s, hs⟩)
    rw [this, h0, mul_zero]

/-- The function `f_ε = (1 + ε, A; 1, B; 0, (A ∪ B)ᶜ)` (Gilboa, p. 210). -/
def bump (A B : Finset S) (e : ℝ) (s : S) : ℝ := if s ∈ A then 1 + e else if s ∈ B then 1 else 0

/-- The events of the representation of `bump A B e`. -/
def bumpEvents (A B : Finset S) : Fin 3 → Finset S := ![A, B, (A ∪ B)ᶜ]

theorem bump_representation {A B : Finset S} (hAB : Disjoint A B) (e : ℝ) :
    IsRepresentation ![1 + e, 1, 0] (bumpEvents A B) (bump A B e) := by
  have h1 : ∀ s, s ∈ B → s ∉ A := fun s hB hA => Finset.disjoint_left.1 hAB hA hB
  have h2 : Disjoint A (A ∪ B)ᶜ :=
    disjoint_compl_right.mono_right (Finset.compl_subset_compl.2 Finset.subset_union_left)
  have h3 : Disjoint B (A ∪ B)ᶜ :=
    disjoint_compl_right.mono_right (Finset.compl_subset_compl.2 Finset.subset_union_right)
  refine ⟨fun i j hij => ?_, fun s => ?_, fun j s hs => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hAB | exact hAB.symm | exact h2 | exact h2.symm |
        exact h3 | exact h3.symm
  · by_cases hA : s ∈ A
    · exact ⟨0, hA⟩
    · by_cases hB : s ∈ B
      · exact ⟨1, hB⟩
      · exact ⟨2, by simp [bumpEvents, hA, hB]⟩
  · fin_cases j
    · have hs : s ∈ A := hs
      simp [bump, hs]
    · have hs : s ∈ B := hs
      simp [bump, hs, h1 s hs]
    · have hs : s ∈ (A ∪ B)ᶜ := hs
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hs
      simp [bump, hs.1, hs.2]

/-- The function `f₀` is the indicator function of `A ∪ B`, with the shorter representation
`(1, A ∪ B; 0, (A ∪ B)ᶜ)` (Gilboa, p. 209). -/
theorem bump_zero_representation (A B : Finset S) :
    IsRepresentation ![1, 0] ![A ∪ B, (A ∪ B)ᶜ] (bump A B 0) := by
  refine ⟨fun i j hij => ?_, fun s => ?_, fun j s hs => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact disjoint_compl_right | exact disjoint_compl_left
  · by_cases h : s ∈ A ∪ B
    · exact ⟨0, h⟩
    · exact ⟨1, Finset.mem_compl.2 h⟩
  · fin_cases j
    · have hs : s ∈ A ∪ B := hs
      rcases Finset.mem_union.1 hs with h | h <;> simp [bump, h]
    · have hs : s ∈ (A ∪ B)ᶜ := hs
      rw [Finset.mem_compl, Finset.mem_union, not_or] at hs
      simp [bump, hs.1, hs.2]

/-- **1. Ambiguity** (Gilboa, p. 209): for disjoint `A` and `B` the two representations of the same
function have the sums `v A + v B` and `v (A ∪ B)`; so they agree for all disjoint events only if
`v` is additive. -/
theorem claim_16_1_ambiguity (v : Finset S → ℝ) {A B : Finset S} (hAB : Disjoint A B) :
    IsRepresentation ![1, 1, 0] (bumpEvents A B) (bump A B 0) ∧
    IsRepresentation ![1, 0] ![A ∪ B, (A ∪ B)ᶜ] (bump A B 0) ∧
    riemannSum v ![1, 1, 0] (bumpEvents A B) = v A + v B ∧
    riemannSum v ![1, 0] ![A ∪ B, (A ∪ B)ᶜ] = v (A ∪ B) := by
  refine ⟨?_, bump_zero_representation A B, ?_, ?_⟩
  · simpa using bump_representation hAB 0
  · simp [riemannSum, Fin.sum_univ_three, bumpEvents]
  · simp [riemannSum, Fin.sum_univ_two]

/-- `R(f_ε, v) = (1 + ε) v(A) + v(B)` for small `ε ≠ 0` (Gilboa, p. 210). -/
theorem riemannMax_bump {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S} (hAB : Disjoint A B)
    {e : ℝ} (he : e ≠ 0) (he' : -1 < e) : riemannMax v (bump A B e) = (1 + e) * v A + v B := by
  have hx : Function.Injective ![1 + e, 1, 0] := by
    have h1 : (1 + e : ℝ) ≠ 0 := by linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by simp [he, h1, h1.symm])
  rw [riemannMax_eq h0 (bump_representation hAB e) hx]
  simp [riemannSum, Fin.sum_univ_three, bumpEvents]

/-- `R(f₀, v) = v(A ∪ B)` (Gilboa, p. 210). -/
theorem riemannMax_bump_zero {v : Finset S → ℝ} (h0 : v ∅ = 0) (A B : Finset S) :
    riemannMax v (bump A B 0) = v (A ∪ B) := by
  have hx : Function.Injective ![(1 : ℝ), 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [riemannMax_eq h0 (bump_zero_representation A B) hx]
  simp [riemannSum, Fin.sum_univ_two]

omit [Fintype S] in
/-- `f_ε → f₀` as `ε → 0` (Gilboa, p. 210). -/
theorem bump_continuous (A B : Finset S) : Continuous (bump A B) := by
  refine continuous_pi fun s => ?_
  unfold bump
  split_ifs <;> fun_prop

/-- **2. Discontinuity** (Gilboa, p. 210): `R(f_ε, v) → v(A) + v(B)` as `ε → 0`, while
`R(f₀, v) = v(A ∪ B)`. If the two differ, `R(·, v)` is not continuous. -/
theorem claim_16_1_discontinuity {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) :
    Tendsto (fun e => riemannMax v (bump A B e)) (𝓝[≠] 0) (𝓝 (v A + v B)) ∧
    riemannMax v (bump A B 0) = v (A ∪ B) ∧
    (v (A ∪ B) ≠ v A + v B → ¬ Continuous (riemannMax v)) := by
  have h1 : Tendsto (fun e => riemannMax v (bump A B e)) (𝓝[≠] 0) (𝓝 (v A + v B)) := by
    have h2 : Tendsto (fun e : ℝ => (1 + e) * v A + v B) (𝓝[≠] 0) (𝓝 (v A + v B)) := by
      have : Continuous fun e : ℝ => (1 + e) * v A + v B := by fun_prop
      have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h3
    refine h2.congr' ?_
    have h4 : ∀ᶠ e : ℝ in 𝓝[≠] 0, -1 < e :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [h4, self_mem_nhdsWithin] with e he he'
    exact (riemannMax_bump h0 hAB he' he).symm
  refine ⟨h1, riemannMax_bump_zero h0 A B, fun hne hc => hne ?_⟩
  have h5 := ((hc.comp (bump_continuous A B)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h6 := tendsto_nhds_unique h5 h1
  simpa [riemannMax_bump_zero h0] using h6

/-- **3. Violation of monotonicity** (Gilboa, p. 210): if `v(A ∪ B) > v(A) + v(B)`, then for all
small `ε > 0` the function `f_ε` dominates `f₀` but `R(f_ε, v) < R(f₀, v)`; if
`v(A ∪ B) < v(A) + v(B)`, the same happens in the other direction for `ε < 0` close to `0`. -/
theorem claim_16_1_monotonicity_violated {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) :
    (v A + v B < v (A ∪ B) → ∀ᶠ e in 𝓝[>] (0 : ℝ), (∀ s, bump A B 0 s ≤ bump A B e s) ∧
      riemannMax v (bump A B e) < riemannMax v (bump A B 0)) ∧
    (v (A ∪ B) < v A + v B → ∀ᶠ e in 𝓝[<] (0 : ℝ), (∀ s, bump A B e s ≤ bump A B 0 s) ∧
      riemannMax v (bump A B 0) < riemannMax v (bump A B e)) := by
  have h1 := (claim_16_1_discontinuity h0 hAB).1
  constructor
  · intro h
    have h2 := (h1.mono_left (nhdsWithin_mono 0 fun e (he : 0 < e) => he.ne')).eventually
      (gt_mem_nhds h)
    filter_upwards [h2, self_mem_nhdsWithin] with e he he'
    refine ⟨fun s => ?_, by rwa [riemannMax_bump_zero h0]⟩
    have : (0 : ℝ) < e := he'
    unfold bump
    split_ifs <;> linarith
  · intro h
    have h2 := (h1.mono_left (nhdsWithin_mono 0 fun e (he : e < 0) => he.ne)).eventually
      (lt_mem_nhds h)
    filter_upwards [h2, self_mem_nhdsWithin] with e he he'
    refine ⟨fun s => ?_, by rwa [riemannMax_bump_zero h0]⟩
    have : e < (0 : ℝ) := he'
    unfold bump
    split_ifs <;> linarith

/-- **The integral of `f_ε`** (Gilboa, p. 211): for `ε ≥ 0` the water fills
`1 · v(A ∪ B) + ε · v(A)`. -/
theorem claim_16_2_water {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S} (hAB : Disjoint A B)
    {e : ℝ} (he : 0 ≤ e) : choquet v (bump A B e) = 1 * v (A ∪ B) + e * v A := by
  have hx : Antitone ![1 + e, 1, 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have h1 : firstEvents (bumpEvents A B) 1 = A := by
    have := firstEvents_succ (bumpEvents A B) 0
    rw [Fin.val_zero, zero_add, firstEvents_zero, Finset.empty_union] at this
    exact this
  have h2 : firstEvents (bumpEvents A B) 2 = A ∪ B := by
    have := firstEvents_succ (bumpEvents A B) 1
    rw [Fin.val_one, h1] at this
    exact this
  rw [claim_16_3_increments h0 (bump_representation hAB e) hx, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, firstEvents_zero, h0, h1, h2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
  ring

/-- For `-1 ≤ ε ≤ 0` the integral of `f_ε` is `(1 + ε) v(A ∪ B) + (-ε) v(B)` (Gilboa, p. 211). -/
theorem claim_16_2_water_neg {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) {e : ℝ} (he : e ≤ 0) (he' : -1 ≤ e) :
    choquet v (bump A B e) = (1 + e) * v (A ∪ B) + -e * v B := by
  rcases eq_or_lt_of_le he' with rfl | h
  · have e1 : bump A B (-1) = fun s => if s ∈ B then (1 : ℝ) else 0 := by
      funext s
      unfold bump
      by_cases hA : s ∈ A
      · simp [hA, Finset.disjoint_left.1 hAB hA]
      · simp [hA]
    rw [e1, choquet_indicator h0]
    ring
  · have h3 : 0 < 1 + e := by linarith
    have h1 : (fun s => (1 + e) * bump B A (-e / (1 + e)) s) = bump A B e := by
      funext s
      unfold bump
      by_cases hA : s ∈ A
      · simp [hA, Finset.disjoint_left.1 hAB hA]
      · by_cases hB : s ∈ B
        · simp only [hA, hB, ↓reduceIte]
          field_simp
          ring
        · simp [hA, hB]
    rw [← h1, claim_16_3_homogeneous h0 _ h3.le,
      claim_16_2_water h0 hAB.symm (div_nonneg (by linarith) h3.le), Finset.union_comm]
    field_simp

/-- **The water level is continuous at `ε = 0`** (Gilboa, p. 211), without monotonicity of `v`. -/
theorem claim_16_2_water_continuous {v : Finset S → ℝ} (h0 : v ∅ = 0) {A B : Finset S}
    (hAB : Disjoint A B) :
    Tendsto (fun e => choquet v (bump A B e)) (𝓝 0) (𝓝 (choquet v (bump A B 0))) := by
  have hr : ∀ᶠ e : ℝ in 𝓝 0, |choquet v (bump A B e) - v (A ∪ B)| ≤
      |e| * (|v A| + |v B| + |v (A ∪ B)|) := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with e he
    rcases le_total 0 e with h | h
    · rw [claim_16_2_water h0 hAB h]
      have e1 : 1 * v (A ∪ B) + e * v A - v (A ∪ B) = e * v A := by ring
      rw [e1, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg e)
      linarith [abs_nonneg (v B), abs_nonneg (v (A ∪ B))]
    · rw [claim_16_2_water_neg h0 hAB h he.le]
      have e1 : (1 + e) * v (A ∪ B) + -e * v B - v (A ∪ B) = e * (v (A ∪ B) - v B) := by ring
      rw [e1, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg e)
      linarith [abs_nonneg (v A)]
  have hz : choquet v (bump A B 0) = v (A ∪ B) := by
    rw [claim_16_2_water h0 hAB le_rfl]
    ring
  rw [hz, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous fun e : ℝ => |e| * (|v A| + |v B| + |v (A ∪ B)|) := by fun_prop
  have h1 := hc.tendsto 0
  rw [abs_zero, zero_mul] at h1
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hr h1

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Comonotonic functions

Gilboa, *Theory of Decision under Uncertainty*, Section 16.3 (pp. 212-214).

For a permutation `π` of the states, `greedy v π` is the probability vector `p_π` of p. 213. It
integrates every function that is non-increasing along `π`, so the Choquet integral is additive on
the cone of these functions. Two functions lie in a common cone if and only if they are
comonotonic. On all functions the integral is additive only if `v` is.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames

variable {S : Type*}

/-- `f` and `g` are **comonotonic** (Gilboa, p. 214): there are no states `s`, `t` with
`f s > f t` and `g s < g t`. -/
def Comonotonic (f g : S → ℝ) : Prop := ¬ ∃ s t, f t < f s ∧ g s < g t

theorem comonotonic_iff {f g : S → ℝ} : Comonotonic f g ↔ ∀ s t, f t < f s → g t ≤ g s := by
  unfold Comonotonic
  push Not
  rfl

/-- The definition of the book is Mathlib's `Monovary`. -/
theorem comonotonic_iff_monovary {f g : S → ℝ} : Comonotonic f g ↔ Monovary g f := by
  rw [comonotonic_iff]
  exact ⟨fun h s t hst => h t s hst, fun h s t hst => h hst⟩

theorem Comonotonic.symm {f g : S → ℝ} (h : Comonotonic f g) : Comonotonic g f :=
  fun ⟨s, t, h1, h2⟩ => h ⟨t, s, h2, h1⟩

/-- A constant function is comonotonic with every function. -/
theorem comonotonic_const (c : ℝ) (g : S → ℝ) : Comonotonic (fun _ => c) g :=
  fun ⟨_, _, h, _⟩ => lt_irrefl _ h

theorem Comonotonic.affine {f g : S → ℝ} (h : Comonotonic f g) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Comonotonic (fun s => a * f s + b) g := by
  rw [comonotonic_iff] at h ⊢
  intro s t hst
  exact h s t (lt_of_mul_lt_mul_left (lt_of_add_lt_add_right hst) ha)

variable [Fintype S]

/-- **The criterion for a common permutation** (Gilboa, p. 214): there is a permutation of the
states along which `f` and `g` are both non-increasing if and only if `f` and `g` are
comonotonic. -/
theorem claim_16_3_common_perm {f g : S → ℝ} :
    (∃ π, IsDecreasingPerm π f ∧ IsDecreasingPerm π g) ↔ Comonotonic f g := by
  constructor
  · rintro ⟨π, hf, hg⟩ ⟨s, t, h1, h2⟩
    rcases le_total (π.symm s) (π.symm t) with h | h
    · have := hg h
      simp only [Equiv.apply_symm_apply] at this
      exact not_lt.2 this h2
    · have := hf h
      simp only [Equiv.apply_symm_apply] at this
      exact not_lt.2 this h1
  · intro h
    obtain ⟨π, hπ⟩ := exists_decreasingPerm fun s => f s + g s
    refine ⟨π, fun i j hij => ?_, fun i j hij => ?_⟩
    · by_contra hlt
      have h1 := comonotonic_iff.1 h _ _ (not_le.1 hlt)
      have h2 := hπ hij
      simp only at h2
      linarith [not_le.1 hlt]
    · by_contra hlt
      have h1 := comonotonic_iff.1 h.symm _ _ (not_le.1 hlt)
      have h2 := hπ hij
      simp only at h2
      linarith [not_le.1 hlt]

/-! ### The probability vector of a permutation -/

/-- **The vector `p_π`** (Gilboa, p. 213): for a capacity `v` and a permutation `π`, `greedy v π`
is a probability vector whose value on the first `j` states is `v` of the first `j` states. -/
theorem claim_16_3_perm_prob {v : Finset S → ℝ} (h : IsCapacity v)
    (π : Fin (Fintype.card S) ≃ S) : IsProbVector (greedy v π) ∧
      ∀ j ≤ Fintype.card S, probSet (greedy v π) (ahead π j) = v (ahead π j) := by
  refine ⟨⟨fun s => sub_nonneg.2 (h.mono _ _ (ahead_mono π (Nat.le_succ _))), ?_⟩, fun j hj => ?_⟩
  · rw [greedy_sum_univ, h.empty, h.univ, sub_zero]
  · rw [probSet, greedy_sum_ahead v π hj, h.empty, sub_zero]

/-- The condition of p. 213 determines the vector `p_π`. -/
theorem claim_16_3_perm_prob_unique {v : Finset S → ℝ} (π : Fin (Fintype.card S) ≃ S) {p : S → ℝ}
    (hp : ∀ j ≤ Fintype.card S, probSet p (ahead π j) = v (ahead π j)) : p = greedy v π := by
  classical
  funext s
  have h1 := hp _ (π.symm s).2
  have h2 := hp _ (π.symm s).2.le
  have h3 := ahead_succ π (π.symm s)
  have h4 := notMem_ahead π (π.symm s)
  rw [Equiv.apply_symm_apply] at h3 h4
  rw [greedy, ← h2, ← Nat.succ_eq_add_one, ← h1, Nat.succ_eq_add_one, h3, probSet, probSet,
    Finset.sum_insert h4]
  ring

/-- **The Choquet integral as an expectation** (Gilboa, p. 213): if `f` is non-increasing along
`π`, then `∫ f dv = ∫ f dp_π`. -/
theorem claim_16_3_expectation {v : Finset S → ℝ} (h0 : v ∅ = 0) {f : S → ℝ}
    {π : Fin (Fintype.card S) ≃ S} (hπ : IsDecreasingPerm π f) :
    choquet v f = choquet (probSet (greedy v π)) f := by
  rw [choquet_eq_greedy h0 hπ, choquet_probSet]

/-- The functions that are non-increasing along `π` form a convex cone that contains the constants
(Gilboa, p. 215). -/
theorem claim_16_4_cone (π : Fin (Fintype.card S) ≃ S) :
    (∀ c : ℝ, IsDecreasingPerm π fun _ => c) ∧
    (∀ f g, IsDecreasingPerm π f → IsDecreasingPerm π g →
      IsDecreasingPerm π fun s => f s + g s) ∧
    ∀ (c : ℝ) (f : S → ℝ), 0 ≤ c → IsDecreasingPerm π f → IsDecreasingPerm π fun s => c * f s :=
  ⟨fun _ _ _ _ => le_rfl, fun _ _ hf hg _ _ hij => add_le_add (hf hij) (hg hij),
    fun _ _ hc hf _ _ hij => mul_le_mul_of_nonneg_left (hf hij) hc⟩

/-- Any two functions of the cone of `π` are comonotonic (Gilboa, p. 215). -/
theorem claim_16_4_cone_comonotonic {π : Fin (Fintype.card S) ≃ S} {f g : S → ℝ}
    (hf : IsDecreasingPerm π f) (hg : IsDecreasingPerm π g) : Comonotonic f g :=
  claim_16_3_common_perm.1 ⟨π, hf, hg⟩

/-! ### Additivity -/

/-- **Comonotonic additivity** (Gilboa, p. 213): `∫ (f + g) dv = ∫ f dv + ∫ g dv` if `f` and `g`
are comonotonic. -/
theorem claim_16_3_comonotonic_additive {v : Finset S → ℝ} (h0 : v ∅ = 0) {f g : S → ℝ}
    (h : Comonotonic f g) : choquet v (fun s => f s + g s) = choquet v f + choquet v g := by
  obtain ⟨π, hf, hg⟩ := claim_16_3_common_perm.2 h
  rw [choquet_eq_greedy h0 hf, choquet_eq_greedy h0 hg,
    choquet_eq_greedy h0 ((claim_16_4_cone π).2.1 f g hf hg), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The Choquet integral is affine in mixtures of comonotonic functions. -/
theorem choquet_mix {v : Finset S → ℝ} (h0 : v ∅ = 0) {f g : S → ℝ} (h : Comonotonic f g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    choquet v (fun s => a * f s + b * g s) = a * choquet v f + b * choquet v g := by
  have h1 : Comonotonic (fun s => a * f s) fun s => b * g s := by
    have h2 := ((h.affine ha 0).symm.affine hb 0).symm
    simpa only [add_zero] using h2
  rw [claim_16_3_comonotonic_additive h0 h1, claim_16_3_homogeneous h0 f ha,
    claim_16_3_homogeneous h0 g hb]

/-- **Additivity for all functions** (Gilboa, pp. 212-213): the Choquet integral is additive for
all `f` and `g` if and only if `v` is additive. The indicator functions of disjoint events show
that the condition is necessary. -/
theorem claim_16_3_additive_iff [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) :
    (∀ f g : S → ℝ, choquet v (fun s => f s + g s) = choquet v f + choquet v g) ↔
      IsAdditiveSet v := by
  constructor
  · intro h A B hAB
    have h1 := h (fun s => if s ∈ A then 1 else 0) fun s => if s ∈ B then 1 else 0
    have h2 : (fun s => (if s ∈ A then (1 : ℝ) else 0) + if s ∈ B then 1 else 0) =
        fun s => if s ∈ A ∪ B then 1 else 0 := by
      funext s
      by_cases hA : s ∈ A
      · simp [hA, Finset.disjoint_left.1 hAB hA]
      · simp [hA]
    rwa [h2, choquet_indicator h0, choquet_indicator h0, choquet_indicator h0] at h1
  · intro h f g
    rw [h.eq_probSet, choquet_probSet, choquet_probSet, choquet_probSet,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- **The vector `p_π` depends on `f`** (Gilboa, p. 213): one vector `p` with
`∫ f dv = ∑ s, p s * f s` for every `f` exists if and only if `v` is additive. -/
theorem claim_16_3_perm_dependence [DecidableEq S] {v : Finset S → ℝ} (h0 : v ∅ = 0) :
    (∃ p : S → ℝ, ∀ f : S → ℝ, choquet v f = ∑ s, p s * f s) ↔ IsAdditiveSet v := by
  constructor
  · rintro ⟨p, hp⟩
    refine (claim_16_3_additive_iff h0).1 fun f g => ?_
    rw [hp, hp, hp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  · intro h
    exact ⟨_, fun f => by rw [h.eq_probSet, choquet_probSet]⟩

/-- The capacity of the unknown coin has no such vector, and its integral is not additive. -/
theorem claim_16_3_not_additive_instance :
    ¬ ∀ f g : Fin 2 → ℝ, choquet coinCapacity (fun s => f s + g s) =
      choquet coinCapacity f + choquet coinCapacity g := fun h =>
  claim_16_1_unknown_coin.2.2.2.2
    ((claim_16_3_additive_iff claim_16_1_unknown_coin.1.empty).1 h)

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Acts and axioms of Anscombe-Aumann and Schmeidler

Gilboa, *Theory of Decision under Uncertainty*, Chapter 15 (pp. 203-205) and Section 16.4
(pp. 214-215).

Lotteries are Kreps's `SimpleLottery X` (probabilities on `X` with finite support, `X` arbitrary),
acts are his `HorseLottery S X`, and `Mix a f g` is the act `a f + (1 - a) g`, formed state by
state (`mix_act_apply`). A preference is a relation `R` on acts, `R f g` being `f ≽ g`; its strict
and indifference parts are those of `CEFoundations`. The axioms AA1-AA5 and Comonotonic
Independence are separate definitions, collected in `AnscombeAumannAxioms` and `SchmeidlerAxioms`.

AA5 is printed as "there exist `f, g ∈ X` such that `f ≻ g`". `ActNontrivial` reads it with acts;
`OutcomeNontrivial` reads it with outcomes. Both readings give the same theorems (see
`theorem_7_outcomes` and `theorem_8_outcomes`).
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S X : Type*}

/-- An **act** (Gilboa, p. 203): a lottery over outcomes for every state. -/
abbrev Act (S X : Type*) := HorseLottery S X

/-- The constant act `f_P` of the lottery `P` (Gilboa, p. 204). -/
abbrev constAct (S : Type*) {X : Type*} (P : SimpleLottery X) : Act S X := fun _ => P

/-- The expected utility `E_{f(s)} u` of the act `f` in every state `s` (Gilboa, p. 204). -/
noncomputable def utilityOf (u : X → ℝ) (f : Act S X) : S → ℝ := fun s => ExpectedUtility u (f s)

/-- **AA1, Weak order** (Gilboa, p. 204): the preference is complete and transitive. -/
def ActWeakOrder (R : Act S X → Act S X → Prop) : Prop := IsPreference R

/-- **AA2, Continuity** (Gilboa, pp. 204-205): if `f ≻ g ≻ h`, there are `a, b ∈ (0, 1)` with
`a f + (1 - a) h ≻ g ≻ b f + (1 - b) h`. -/
def ActContinuity (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h, StrictPart R f g → StrictPart R g h → ∃ a b : Weight,
    (0 < a.val ∧ a.val < 1) ∧ (0 < b.val ∧ b.val < 1) ∧
    StrictPart R (Mix a f h) g ∧ StrictPart R g (Mix b f h)

/-- **AA3, Independence** (Gilboa, p. 205): for all acts and all `a ∈ (0, 1)`, `f ≽ g` if and only
if `a f + (1 - a) h ≽ a g + (1 - a) h`. -/
def ActIndependence (R : Act S X → Act S X → Prop) : Prop :=
  ∀ (f g h : Act S X) (a : Weight), 0 < a.val → a.val < 1 →
    (R f g ↔ R (Mix a f h) (Mix a g h))

/-- **AA4, Monotonicity** (Gilboa, p. 205): if `f(s) ≽ g(s)` for all states `s`, then `f ≽ g`.
Lotteries are compared as constant acts. -/
def ActMonotonicity (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g : Act S X, (∀ s, R (constAct S (f s)) (constAct S (g s))) → R f g

/-- **AA5, Non-triviality** (Gilboa, p. 205), read with acts: `f ≻ g` for some acts. -/
def ActNontrivial (R : Act S X → Act S X → Prop) : Prop := ∃ f g, StrictPart R f g

/-- AA5 read with outcomes, as printed (Gilboa, p. 205): some outcome is strictly better than
another one, outcomes being identified with constant acts that pay them for sure. -/
def OutcomeNontrivial (R : Act S X → Act S X → Prop) : Prop :=
  ∃ x y : X, StrictPart R (constAct S (PureLottery x)) (constAct S (PureLottery y))

/-- **Comonotonic acts** (Gilboa, p. 214): there are no states `s`, `t` with `f(s) ≻ f(t)` and
`g(s) ≺ g(t)`. -/
def ActComonotonic (R : Act S X → Act S X → Prop) (f g : Act S X) : Prop :=
  ¬ ∃ s t, StrictPart R (constAct S (f s)) (constAct S (f t)) ∧
    StrictPart R (constAct S (g t)) (constAct S (g s))

/-- **Comonotonic Independence** (Gilboa, p. 215): Independence for acts `f`, `g`, `h` that are
pairwise comonotonic. -/
def ComonotonicIndependence (R : Act S X → Act S X → Prop) : Prop :=
  ∀ f g h : Act S X, ActComonotonic R f g → ActComonotonic R f h → ActComonotonic R g h →
    ∀ a : Weight, 0 < a.val → a.val < 1 → (R f g ↔ R (Mix a f h) (Mix a g h))

/-- The axioms AA1-AA5 of Theorem 7 (Gilboa, pp. 204-205). -/
structure AnscombeAumannAxioms (R : Act S X → Act S X → Prop) : Prop where
  weakOrder : ActWeakOrder R
  continuity : ActContinuity R
  independence : ActIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R

/-- The axioms of Theorem 8 (Gilboa, p. 215): AA1, AA2, Comonotonic Independence, AA4, AA5. -/
structure SchmeidlerAxioms (R : Act S X → Act S X → Prop) : Prop where
  weakOrder : ActWeakOrder R
  continuity : ActContinuity R
  comonotonicIndependence : ComonotonicIndependence R
  monotonicity : ActMonotonicity R
  nontrivial : ActNontrivial R

variable {R : Act S X → Act S X → Prop}

/-- Independence implies Comonotonic Independence (Gilboa, p. 215). -/
theorem ActIndependence.comonotonic (h : ActIndependence R) : ComonotonicIndependence R :=
  fun f g k _ _ _ => h f g k

/-- The axioms of Theorem 7 imply those of Theorem 8. -/
theorem AnscombeAumannAxioms.schmeidler (h : AnscombeAumannAxioms R) : SchmeidlerAxioms R :=
  ⟨h.weakOrder, h.continuity, h.independence.comonotonic, h.monotonicity, h.nontrivial⟩

/-- Mixtures of constant acts are constant. -/
theorem mix_constAct (a : Weight) (P Q : SimpleLottery X) :
    Mix a (constAct S P) (constAct S Q) = constAct S (Mix a P Q) :=
  funext fun s => mix_act_apply a _ _ s

/-- Expected utility in every state is affine in mixtures of acts. -/
theorem utilityOf_mix (u : X → ℝ) (a : Weight) (f g : Act S X) :
    utilityOf u (Mix a f g) =
      fun s => a.val * utilityOf u f s + (1 - a.val) * utilityOf u g s := by
  funext s
  rw [utilityOf, mix_act_apply, expectedUtility_affine u a]
  rfl

theorem ActComonotonic.symm {f g : Act S X} (h : ActComonotonic R f g) : ActComonotonic R g f :=
  fun ⟨s, t, h1, h2⟩ => h ⟨t, s, h2, h1⟩

/-- **A constant act is comonotonic with any other act** (Gilboa, p. 215); in particular constant
acts are pairwise comonotonic. -/
theorem claim_16_4_const_comonotonic (R : Act S X → Act S X → Prop) (P : SimpleLottery X)
    (g : Act S X) : ActComonotonic R (constAct S P) g :=
  fun ⟨_, _, h, _⟩ => h.2 h.1

/-- **Constant acts satisfy the vNM axioms** (Gilboa, p. 215): under AA1, AA2 and Comonotonic
Independence there is a utility on outcomes whose expectation represents the preference between
constant acts. -/
theorem claim_16_4_constant_acts (h1 : ActWeakOrder R) (h2 : ActContinuity R)
    (h3 : ComonotonicIndependence R) : ∃ u : X → ℝ,
      Represents (ExpectedUtility u) fun P Q => R (constAct S P) (constAct S Q) := by
  have hr : Rational fun P Q : SimpleLottery X => R (constAct S P) (constAct S Q) :=
    ⟨fun P Q => h1.complete _ _, fun P Q T => h1.trans _ _ _⟩
  have key : ∀ (P Q T : SimpleLottery X) (a : Weight), 0 < a.val → a.val < 1 →
      (R (constAct S P) (constAct S Q) ↔ R (constAct S (Mix a P T)) (constAct S (Mix a Q T))) := by
    intro P Q T a h0 h1
    rw [← mix_constAct, ← mix_constAct]
    exact h3 _ _ _ (claim_16_4_const_comonotonic R P _) (claim_16_4_const_comonotonic R P _)
      (claim_16_4_const_comonotonic R Q _) a h0 h1
  have h4 := (proposition_5_11 hr).2 ⟨fun P Q hPQ a h0 h1 T =>
    ⟨(key P Q T a h0 h1).1 hPQ.1, fun hn => hPQ.2 ((key Q P T a h0 h1).2 hn)⟩,
    fun P Q T hPQ hQT => by
      obtain ⟨a, b, ha, hb, h5, h6⟩ := h2 (constAct S P) (constAct S Q) (constAct S T) hPQ hQT
      rw [mix_constAct] at h5 h6
      exact ⟨a, b, ha, hb, h5, h6⟩⟩
  exact proposition_5_3.1 ⟨hr, h4.1, h4.2⟩

/-- Comonotonicity of acts in terms of a utility that represents the ranking of constant acts. -/
theorem actComonotonic_iff {u : X → ℝ}
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    (f g : Act S X) : ActComonotonic R f g ↔
      ¬ ∃ s t, utilityOf u f t < utilityOf u f s ∧ utilityOf u g s < utilityOf u g t := by
  have h : ∀ P Q, StrictPart R (constAct S P) (constAct S Q) ↔
      ExpectedUtility u Q < ExpectedUtility u P := fun P Q => by
    rw [StrictPart, hu, hu, not_le]
    exact ⟨And.right, fun h => ⟨h.le, h⟩⟩
  simp only [ActComonotonic, h]
  rfl

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Certainty equivalents of acts

Gilboa, *Theory of Decision under Uncertainty*, Section 16.4 (pp. 215-216).

Suppose that a preference over acts satisfies AA1, AA2 and AA4, that some act is strictly better
than another one, and that expected utility represents the ranking of constant acts. Then every
act is indifferent to a constant act, and the utility of this constant act represents the whole
preference. Independence is not used, so the module applies to every theory in this set-up that
keeps these axioms.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S X : Type*} {R : Act S X → Act S X → Prop} {u : X → ℝ}

/-- With no states there is only one act, so nontriviality implies that there is a state. -/
theorem ActNontrivial.nonempty (h : ActNontrivial R) : Nonempty S := by
  obtain ⟨f, g, hfg⟩ := h
  by_contra hn
  have := not_nonempty_iff.1 hn
  have e : f = g := funext fun s => isEmptyElim s
  subst e
  exact hfg.2 hfg.1

/-- An act with weakly higher expected utility in every state is weakly better. -/
theorem weak_of_utility_le (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {f g : Act S X} (h : ∀ s, utilityOf u g s ≤ utilityOf u f s) : R f g :=
  h4 f g fun s => (hu _ _).2 (h s)

/-- **Every act has a certainty equivalent**: it is indifferent to a constant act. -/
theorem exists_certainty_equivalent [Finite S] [Nonempty S] (h1 : ActWeakOrder R)
    (h2 : ActContinuity R) (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    (f : Act S X) : ∃ P : SimpleLottery X, IndiffPart R f (constAct S P) := by
  have := Fintype.ofFinite S
  obtain ⟨sM, hM⟩ := Finite.exists_max (utilityOf u f)
  obtain ⟨sm, hm⟩ := Finite.exists_min (utilityOf u f)
  let P1 := f sM
  let P2 := f sm
  have h1f : R (constAct S P1) f := weak_of_utility_le h4 hu hM
  have hf2 : R f (constAct S P2) := weak_of_utility_le h4 hu hm
  by_cases hn1 : R f (constAct S P1)
  · exact ⟨P1, hn1, h1f⟩
  by_cases hn2 : R (constAct S P2) f
  · exact ⟨P2, hf2, hn2⟩
  have hlt : ExpectedUtility u P2 < ExpectedUtility u P1 := by
    by_contra hle
    exact hn1 (h1.trans _ _ _ hf2 ((hu _ _).2 (not_lt.1 hle)))
  have hd := sub_pos.2 hlt
  let A : Set ℝ := {x | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, R (constAct S (Mix ⟨x, hx⟩ P1 P2)) f}
  have hA1 : (1 : ℝ) ∈ A := by
    refine ⟨⟨zero_le_one, le_rfl⟩, h1.trans _ _ _ ((hu _ _).2 (le_of_eq ?_)) h1f⟩
    rw [expectedUtility_affine]
    simp
  have hbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  have ha0 : 0 ≤ sInf A := le_csInf ⟨1, hA1⟩ fun x hx => hx.1.1
  have ha1 : sInf A ≤ 1 := csInf_le hbdd hA1
  let a : Weight := ⟨sInf A, ha0, ha1⟩
  have hEU : ∀ b : Weight, ExpectedUtility u (Mix b P1 P2) =
      ExpectedUtility u P2 + b.val * (ExpectedUtility u P1 - ExpectedUtility u P2) := fun b => by
    rw [expectedUtility_affine]
    ring
  refine ⟨Mix a P1 P2, ?_, ?_⟩
  · -- otherwise the mixture is strictly better, and so is one with a smaller weight
    by_contra hn
    obtain ⟨b, -, hb, -, h5, -⟩ := h2 (constAct S (Mix a P1 P2)) f (constAct S P2)
      (h1.complete.strictPart_iff.2 hn) (h1.complete.strictPart_iff.2 hn2)
    rw [mix_constAct] at h5
    have hc : b.val * sInf A ∈ A := by
      refine ⟨⟨mul_nonneg b.2.1 ha0,
        (mul_le_mul b.2.2 ha1 ha0 zero_le_one).trans_eq (one_mul 1)⟩,
        h1.trans _ _ _ ((hu _ _).2 (le_of_eq ?_)) h5.1⟩
      rw [expectedUtility_affine u b, hEU, hEU]
      change _ = _ + b.val * sInf A * _
      ring
    have h6 := csInf_le hbdd hc
    have h7 : sInf A = 0 := by
      by_contra h0
      have : 0 < sInf A := lt_of_le_of_ne ha0 (Ne.symm h0)
      nlinarith [hb.2]
    refine hn (h1.trans _ _ _ hf2 ((hu _ _).2 (le_of_eq ?_)))
    rw [hEU]
    change _ + sInf A * _ = _
    rw [h7]
    ring
  · -- otherwise the mixture is strictly worse, and so is one with a larger weight
    by_contra hn
    obtain ⟨-, b, -, hb, -, h5⟩ := h2 (constAct S P1) f (constAct S (Mix a P1 P2))
      (h1.complete.strictPart_iff.2 hn1) (h1.complete.strictPart_iff.2 hn)
    rw [mix_constAct] at h5
    have h6 : b.val + (1 - b.val) * sInf A ≤ sInf A := by
      refine le_csInf ⟨1, hA1⟩ fun x hx => ?_
      obtain ⟨hx, hxf⟩ := hx
      have h7 := (hu _ _).1 (h1.trans _ _ _ hxf h5.1)
      rw [expectedUtility_affine u b, hEU, hEU] at h7
      change _ + (1 - b.val) * (_ + sInf A * _) ≤ _ + x * _ at h7
      by_contra hlt'
      have h8 := mul_lt_mul_of_pos_right (not_le.1 hlt') hd
      linarith
    have h7 : sInf A = 1 := by
      by_contra h0
      have : sInf A < 1 := lt_of_le_of_ne ha1 h0
      nlinarith [hb.1]
    refine hn (h1.trans _ _ _ ((hu _ _).2 (le_of_eq ?_)) h1f)
    rw [hEU]
    change _ = _ + sInf A * _
    rw [h7]
    ring

/-- **A utility functional on acts**: under AA1, AA2, AA4 and with expected utility `u` on constant
acts there is a functional on acts that represents the preference, extends expected utility from
constant acts and gives every act the utility of its certainty equivalent. -/
theorem exists_act_functional [Finite S] [Nonempty S] (h1 : ActWeakOrder R)
    (h2 : ActContinuity R) (h4 : ActMonotonicity R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    ∃ I : Act S X → ℝ, (∀ f g, R f g ↔ I g ≤ I f) ∧
      (∀ P, I (constAct S P) = ExpectedUtility u P) ∧
      ∀ f, ∃ P, IndiffPart R f (constAct S P) ∧ I f = ExpectedUtility u P := by
  choose c hc using exists_certainty_equivalent h1 h2 h4 hu
  refine ⟨fun f => ExpectedUtility u (c f), fun f g => ?_, fun P => ?_, fun f => ⟨c f, hc f, rfl⟩⟩
  · rw [← hu]
    exact ⟨fun h => h1.trans _ _ _ (hc f).2 (h1.trans _ _ _ h (hc g).1),
      fun h => h1.trans _ _ _ (hc f).1 (h1.trans _ _ _ h (hc g).2)⟩
  · exact le_antisymm ((hu _ _).1 (hc (constAct S P)).1) ((hu _ _).1 (hc (constAct S P)).2)

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Comonotonically affine functionals are Choquet integrals

The analytical core of Schmeidler's theorem (Gilboa, *Theory of Decision under Uncertainty*,
pp. 215-216; the book refers to Schmeidler, 1986). A functional on the functions `S → [0, 1]` that
vanishes at zero and is affine on mixtures of comonotonic functions is the Choquet integral for
the set function given by its values at indicator functions.

The proof replaces the pasting of the representations on the cones: a function `f` is the mixture,
with weight `m = min {f s | f s > 0}`, of the indicator function of `{f > 0}` and of a function
with a smaller support. The two are comonotonic, so induction on the support applies to every
function at once.
-/

namespace Gilboa.ChoquetUtility

variable {S : Type*} [Fintype S]

/-- **Schmeidler's representation of functionals** on `[0, 1]`-valued functions. -/
theorem choquet_of_comonotonic_affine [DecidableEq S] {J : (S → ℝ) → ℝ}
    (h0 : J (fun _ => 0) = 0)
    (hJ : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) → (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) →
      Comonotonic f g → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        J (fun s => a * f s + (1 - a) * g s) = a * J f + (1 - a) * J g)
    (f : S → ℝ) (hf : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1) :
    J f = choquet (fun A => J fun s => if s ∈ A then 1 else 0) f := by
  have hv : (fun A : Finset S => J fun s => if s ∈ A then 1 else 0) ∅ = 0 := by
    simpa using h0
  set v : Finset S → ℝ := fun A => J fun s => if s ∈ A then 1 else 0 with hvdef
  obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter fun s => 0 < f s).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    let A : Finset S := Finset.univ.filter fun s => 0 < f s
    have hA : ∀ s, s ∈ A ↔ 0 < f s := fun s => by simp [A]
    have hz : ∀ s, s ∉ A → f s = 0 := fun s hs =>
      le_antisymm (not_lt.1 fun h => hs ((hA s).2 h)) (hf s).1
    by_cases hne : A.Nonempty
    · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image A f hne
      have hm0 : 0 < f s0 := (hA s0).1 hs0
      by_cases hm1 : f s0 = 1
      · -- `f` is an indicator function
        have e : f = fun s => if s ∈ A then 1 else 0 := by
          funext s
          by_cases hs : s ∈ A
          · simp only [hs, ↓reduceIte]
            exact le_antisymm (hf s).2 (hm1 ▸ hmin s hs)
          · simp only [hs, ↓reduceIte]
            exact hz s hs
        rw [e, choquet_indicator hv]
      · have hm1' : f s0 < 1 := lt_of_le_of_ne (hf s0).2 hm1
        have hd : 0 < 1 - f s0 := sub_pos.2 hm1'
        let ind : S → ℝ := fun s => if s ∈ A then 1 else 0
        let g : S → ℝ := fun s => if s ∈ A then (f s - f s0) / (1 - f s0) else 0
        have hind : ∀ s, ind s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
          simp only [ind]
          split_ifs <;> simp
        have hg : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
          simp only [g]
          split_ifs with hs
          · exact ⟨div_nonneg (sub_nonneg.2 (hmin s hs)) hd.le,
              (div_le_one hd).2 (sub_le_sub_right (hf s).2 _)⟩
          · simp
        have hc : Comonotonic ind g := by
          rintro ⟨s, t, h1, h2⟩
          by_cases ht : t ∈ A
          · simp only [ind, ht, ↓reduceIte] at h1
            exact absurd h1 (not_lt.2 (hind s).2)
          · simp only [g, ht, ↓reduceIte] at h2
            exact absurd h2 (not_lt.2 (hg s).1)
        have e : f = fun s => f s0 * ind s + (1 - f s0) * g s := by
          funext s
          by_cases hs : s ∈ A
          · simp only [ind, g, hs, ↓reduceIte]
            field_simp
            ring
          · simp only [ind, g, hs, ↓reduceIte, mul_zero, add_zero]
            exact hz s hs
        have hcard : (Finset.univ.filter fun s => 0 < g s).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun s hs => ?_).2
            ⟨s0, hs0, ?_⟩)
          · by_contra hsA
            have h1 := (Finset.mem_filter.1 hs).2
            have h2 : s ∉ A := hsA
            simp [g, h2] at h1
          · simp [g]
        have h1 := ih _ hcard g hg rfl
        have h2 := choquet_mix (v := v) hv hc hm0.le hd.le
        rw [e, hJ ind g hind hg hc _ ⟨hm0, hm1'⟩, h2, h1, choquet_indicator hv]
    · have e : f = fun _ => 0 := funext fun s => hz s fun hs => hne ⟨s, hs⟩
      have h1 := claim_16_3_homogeneous (v := v) hv (fun _ => 0) (le_refl 0)
      simp only [zero_mul] at h1
      rw [e, h0, h1]

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Schmeidler's theorem: Choquet expected utility

Gilboa, *Theory of Decision under Uncertainty*, Theorem 8 (p. 215). `S` is finite and `X` is
arbitrary.

* `IsChoquetRep v u R`: `v` is a capacity, `u` is not constant, and `f ≽ g` if and only if the
  Choquet integral of `s ↦ E_{f(s)} u` is at least that of `s ↦ E_{g(s)} u`.
* `theorem_8`: the axioms hold if and only if there is such a representation.
* `theorem_8_unique`: the representations of `R` are exactly `(v, a u + b)` with `a > 0`.
* `theorem_8_outcomes`: AA5 may be read with outcomes, as it is printed.
* `claim_16_4_cone_representation`: on the acts whose utility is non-increasing along a
  permutation `π` the representation is an expected utility with the vector `p_π`.

The book sketches a proof. The proof here is complete: certainty equivalents give a functional on
acts that is affine for comonotonic acts, and `choquet_of_comonotonic_affine` identifies it.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations Topkis.ConvexGames

variable {S X : Type*} [Fintype S] {R : Act S X → Act S X → Prop}

/-- **Choquet expected utility** `∫ E_{f(s)} u dv` of an act (Gilboa, p. 215). -/
noncomputable def choquetValue (v : Finset S → ℝ) (u : X → ℝ) (f : Act S X) : ℝ :=
  choquet v (utilityOf u f)

/-- `(v, u)` is a **Choquet expected utility representation** of `R` (Gilboa, p. 215): `v` is a
non-additive probability, `u` is not constant, and `f ≽ g` iff `∫ E_f u dv ≥ ∫ E_g u dv`. -/
structure IsChoquetRep (v : Finset S → ℝ) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  capacity : IsCapacity v
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔ choquetValue v u g ≤ choquetValue v u f

variable {v : Finset S → ℝ} {u : X → ℝ}

theorem choquetValue_const (hv : IsCapacity v) (P : SimpleLottery X) :
    choquetValue v u (constAct S P) = ExpectedUtility u P := by
  have e : utilityOf u (constAct S P) = fun _ => ExpectedUtility u P := rfl
  rw [choquetValue, e, choquet_const hv.empty hv.univ]

/-- A positive affine transformation of the utility transforms Choquet expected utility. -/
theorem choquetValue_affine (hv : IsCapacity v) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (f : Act S X) :
    choquetValue v (fun x => a * u x + b) f = a * choquetValue v u f + b := by
  have e : utilityOf (fun x => a * u x + b) f = fun s => a * utilityOf u f s + b :=
    funext fun s => expectedUtility_affine_transform u a b (f s)
  rw [choquetValue, e, choquet_affine hv.empty hv.univ _ ha, choquetValue]

/-- The act that pays the outcome `x` on the event `A` and the outcome `y` elsewhere. -/
noncomputable def betAct [DecidableEq S] (x y : X) (A : Finset S) : Act S X :=
  fun s => if s ∈ A then PureLottery x else PureLottery y

omit [Fintype S] in
theorem utilityOf_betAct [DecidableEq S] (u : X → ℝ) (x y : X) (A : Finset S) :
    utilityOf u (betAct x y A) = fun s => if s ∈ A then u x else u y := by
  funext s
  rw [utilityOf, betAct]
  split_ifs <;> exact expectedUtility_pure _ _

theorem choquetValue_betAct [DecidableEq S] (hv : IsCapacity v) {x y : X} (hxy : u y ≤ u x)
    (A : Finset S) : choquetValue v u (betAct x y A) = u y + (u x - u y) * v A := by
  rw [choquetValue, utilityOf_betAct, choquet_bet hv.empty hv.univ A hxy]

/-! ### The axioms are necessary -/

theorem IsChoquetRep.const_iff (h : IsChoquetRep v u R) (P Q : SimpleLottery X) :
    R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P := by
  rw [h.represents, choquetValue_const h.capacity, choquetValue_const h.capacity]

theorem IsChoquetRep.strict_iff (h : IsChoquetRep v u R) (f g : Act S X) :
    StrictPart R f g ↔ choquetValue v u g < choquetValue v u f := by
  rw [StrictPart, h.represents, h.represents, not_le]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

/-- A utility that is not constant has a pair of outcomes in decreasing order. -/
theorem exists_better_outcome {u : X → ℝ} (h : ∃ x y, u x ≠ u y) : ∃ x y, u y < u x := by
  obtain ⟨x, y, hxy⟩ := h
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨y, x, h⟩
  · exact ⟨x, y, h⟩

theorem IsChoquetRep.weakOrder (h : IsChoquetRep v u R) : ActWeakOrder R :=
  ⟨fun f g => by rw [h.represents, h.represents]; exact le_total _ _, fun f g k h1 h2 => by
    rw [h.represents] at h1 h2 ⊢
    exact h2.trans h1⟩

theorem IsChoquetRep.monotonicity (h : IsChoquetRep v u R) : ActMonotonicity R := by
  intro f g hs
  rw [h.represents]
  exact claim_16_3_monotone h.capacity.empty h.capacity.mono fun s => (h.const_iff _ _).1 (hs s)

theorem IsChoquetRep.outcomeNontrivial (h : IsChoquetRep v u R) : OutcomeNontrivial R := by
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  refine ⟨x, y, (h.strict_iff _ _).2 ?_⟩
  rwa [choquetValue_const h.capacity, choquetValue_const h.capacity, expectedUtility_pure,
    expectedUtility_pure]

/-- Choquet expected utility is affine in mixtures of acts with comonotonic utilities. -/
theorem choquetValue_mix (hv : IsCapacity v) {f g : Act S X}
    (h : Comonotonic (utilityOf u f) (utilityOf u g)) (a : Weight) :
    choquetValue v u (Mix a f g) =
      a.val * choquetValue v u f + (1 - a.val) * choquetValue v u g := by
  rw [choquetValue, utilityOf_mix]
  exact choquet_mix hv.empty h a.2.1 (sub_nonneg.2 a.2.2)

theorem IsChoquetRep.comonotonic_iff (h : IsChoquetRep v u R) (f g : Act S X) :
    ActComonotonic R f g ↔ Comonotonic (utilityOf u f) (utilityOf u g) :=
  actComonotonic_iff h.const_iff f g

theorem IsChoquetRep.comonotonicIndependence (h : IsChoquetRep v u R) :
    ComonotonicIndependence R := by
  intro f g k _ hfk hgk a h0 _
  rw [h.represents, h.represents, choquetValue_mix h.capacity ((h.comonotonic_iff _ _).1 hfk),
    choquetValue_mix h.capacity ((h.comonotonic_iff _ _).1 hgk), add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

/-- A continuous function that is above `c` at `1` and below `c` at `0` is so at interior points
near them. -/
theorem exists_interior_weights {F : ℝ → ℝ} (hF : Continuous F) {c : ℝ} (h1 : c < F 1)
    (h0 : F 0 < c) : ∃ a b : Weight, (0 < a.val ∧ a.val < 1) ∧ (0 < b.val ∧ b.val < 1) ∧
      c < F a.val ∧ F b.val < c := by
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (hF.continuousAt.eventually (lt_mem_nhds h1))
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 (hF.continuousAt.eventually (gt_mem_nhds h0))
  have hd1 : 0 < min d 1 := lt_min hd one_pos
  have he1 : 0 < min e 1 := lt_min he one_pos
  have hd2 := min_le_right d 1
  have he2 := min_le_right e 1
  refine ⟨⟨1 - min d 1 / 2, by linarith, by linarith⟩, ⟨min e 1 / 2, by linarith, by linarith⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, hd' ?_, he' ?_⟩
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    linarith
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left d 1]
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left e 1]

theorem IsChoquetRep.continuity (h : IsChoquetRep v u R) : ActContinuity R := by
  intro f g k hfg hgk
  rw [h.strict_iff] at hfg hgk
  let F : ℝ → ℝ := fun x => choquet v fun s => x * utilityOf u f s + (1 - x) * utilityOf u k s
  have hF : Continuous F := (claim_16_3_continuous h.capacity).comp
    (continuous_pi fun s => by fun_prop)
  have hF1 : F 1 = choquetValue v u f := by
    simp only [F, choquetValue, one_mul, sub_self, zero_mul, add_zero]
  have hF0 : F 0 = choquetValue v u k := by
    simp only [F, choquetValue, zero_mul, sub_zero, one_mul, zero_add]
  have hFa : ∀ a : Weight, F a.val = choquetValue v u (Mix a f k) := fun a => by
    rw [choquetValue, utilityOf_mix]
  rw [← hF1] at hfg
  rw [← hF0] at hgk
  obtain ⟨a, b, ha, hb, h1, h2⟩ := exists_interior_weights hF hfg hgk
  rw [hFa] at h1 h2
  exact ⟨a, b, ha, hb, (h.strict_iff _ _).2 h1, (h.strict_iff _ _).2 h2⟩

/-- **Theorem 8, necessity of the axioms** (Gilboa, p. 215). -/
theorem IsChoquetRep.axioms (h : IsChoquetRep v u R) : SchmeidlerAxioms R := by
  obtain ⟨x, y, hxy⟩ := h.outcomeNontrivial
  exact ⟨h.weakOrder, h.continuity, h.comonotonicIndependence, h.monotonicity, _, _, hxy⟩

/-! ### The axioms are sufficient -/

omit [Fintype S] in
/-- The utility of a nontrivial preference is not constant. -/
theorem nonconstant_of_nontrivial (h : SchmeidlerAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P) :
    ∃ x y, u x ≠ u y := by
  by_contra hc
  push Not at hc
  obtain ⟨f, g, hfg⟩ := h.nontrivial
  refine hfg.2 (weak_of_utility_le h.monotonicity hu fun s => le_of_eq ?_)
  have key : ∀ P Q : SimpleLottery X, ExpectedUtility u P = ExpectedUtility u Q := by
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · intro P Q
      have : P = Q := by
        ext x
        exact isEmptyElim x
      rw [this]
    · have e : u = fun y => 0 * u y + u x := funext fun y => by rw [hc y x]; ring
      intro P Q
      rw [e, expectedUtility_affine_transform, expectedUtility_affine_transform]
      ring
  exact key _ _

/-- **Theorem 8, sufficiency of the axioms** (Gilboa, p. 215), for a given utility `u` of constant
acts with `u x = 1` and `u y = 0` for some outcomes. -/
theorem exists_capacity_of_normalized (h : SchmeidlerAxioms R)
    (hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔ ExpectedUtility u Q ≤ ExpectedUtility u P)
    {x y : X} (hx : u x = 1) (hy : u y = 0) : ∃ v : Finset S → ℝ, IsChoquetRep v u R := by
  classical
  have hS := h.nontrivial.nonempty
  obtain ⟨I, hI, hIc, hIe⟩ :=
    exists_act_functional h.weakOrder h.continuity h.monotonicity hu
  have hIeq : ∀ {f g : Act S X}, utilityOf u f = utilityOf u g → I f = I g := fun {f g} e =>
    le_antisymm ((hI _ _).1 (weak_of_utility_le h.monotonicity hu fun s => (congrFun e s).le))
      ((hI _ _).1 (weak_of_utility_le h.monotonicity hu fun s => (congrFun e s).ge))
  -- the functional is affine for comonotonic acts
  have hmix1 : ∀ (f k : Act S X) (P : SimpleLottery X), IndiffPart R f (constAct S P) →
      ActComonotonic R f k → ∀ a : Weight, 0 < a.val → a.val < 1 →
        I (Mix a f k) = I (Mix a (constAct S P) k) := by
    intro f k P hP hfk a h0 h1
    have c1 := claim_16_4_const_comonotonic R P f
    have c2 := claim_16_4_const_comonotonic R P k
    exact le_antisymm
      ((hI _ _).1 ((h.comonotonicIndependence _ _ k c1 c2 hfk a h0 h1).1 hP.2))
      ((hI _ _).1 ((h.comonotonicIndependence _ _ k c1.symm hfk c2 a h0 h1).1 hP.1))
  have hswap : ∀ (a : Weight) (f k : Act S X), Mix a f k = Mix (Complement a) k f := mix_swap
  have hIaff : ∀ f k : Act S X, ActComonotonic R f k → ∀ a : Weight, 0 < a.val → a.val < 1 →
      I (Mix a f k) = a.val * I f + (1 - a.val) * I k := by
    intro f k hfk a h0 h1
    obtain ⟨P, hP, hP'⟩ := hIe f
    obtain ⟨Q, hQ, hQ'⟩ := hIe k
    rw [hmix1 f k P hP hfk a h0 h1, hswap, hmix1 k (constAct S P) Q hQ
      (claim_16_4_const_comonotonic R P k).symm (Complement a) (sub_pos.2 h1)
      (sub_lt_self _ h0), ← hswap, mix_constAct, hIc, expectedUtility_affine, hP', hQ']
  -- the functional on functions with values in `[0, 1]`
  let G : (S → ℝ) → Act S X := fun f s =>
    Mix (Set.projIcc 0 1 zero_le_one (f s)) (PureLottery x) (PureLottery y)
  have hG : ∀ f : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) → utilityOf u (G f) = f := by
    intro f hf
    funext s
    simp only [utilityOf, G]
    rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure, hx, hy,
      Set.projIcc_of_mem _ (hf s)]
    ring
  let J : (S → ℝ) → ℝ := fun f => I (G f)
  have hJ0 : J (fun _ => 0) = 0 := by
    have e : utilityOf u (G fun _ => 0) = utilityOf u (constAct S (PureLottery y)) := by
      rw [hG _ fun _ => ⟨le_rfl, zero_le_one⟩]
      funext s
      exact (hy.symm.trans (expectedUtility_pure u y).symm)
    change I (G fun _ => 0) = 0
    rw [hIeq e, hIc, expectedUtility_pure, hy]
  have hJ1 : J (fun _ => 1) = 1 := by
    have e : utilityOf u (G fun _ => 1) = utilityOf u (constAct S (PureLottery x)) := by
      rw [hG _ fun _ => ⟨zero_le_one, le_rfl⟩]
      funext s
      exact (hx.symm.trans (expectedUtility_pure u x).symm)
    change I (G fun _ => 1) = 1
    rw [hIeq e, hIc, expectedUtility_pure, hx]
  have hJmono : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) → (∀ s, f s ≤ g s) → J f ≤ J g := by
    intro f g hf hg hfg
    refine (hI _ _).1 (weak_of_utility_le h.monotonicity hu fun s => ?_)
    rw [hG f hf, hG g hg]
    exact hfg s
  have hconv : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s, a * f s + (1 - a) * g s ∈ Set.Icc (0 : ℝ) 1 := by
    intro f g hf hg a ha s
    have h1 := sub_pos.2 ha.2
    constructor
    · exact add_nonneg (mul_nonneg ha.1.le (hf s).1) (mul_nonneg h1.le (hg s).1)
    · have h2 := mul_le_mul_of_nonneg_left (hf s).2 ha.1.le
      have h3 := mul_le_mul_of_nonneg_left (hg s).2 h1.le
      linarith
  have hJaff : ∀ f g : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s, g s ∈ Set.Icc (0 : ℝ) 1) → Comonotonic f g → ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        J (fun s => a * f s + (1 - a) * g s) = a * J f + (1 - a) * J g := by
    intro f g hf hg hc a ha
    have h1 : ActComonotonic R (G f) (G g) := by
      rw [actComonotonic_iff hu, hG f hf, hG g hg]
      exact hc
    have h2 := hIaff (G f) (G g) h1 ⟨a, ha.1.le, ha.2.le⟩ ha.1 ha.2
    rw [← h2]
    refine hIeq ?_
    rw [hG _ (hconv f g hf hg a ha), utilityOf_mix, hG f hf, hG g hg]
  let v : Finset S → ℝ := fun A => J fun s => if s ∈ A then 1 else 0
  have hind : ∀ (A : Finset S) (s : S), (if s ∈ A then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
    intro A s
    split_ifs <;> simp
  have hv : IsCapacity v := by
    refine ⟨by simpa [v] using hJ0, fun A B hAB => hJmono _ _ (hind A) (hind B) fun s => ?_,
      by simpa [v] using hJ1⟩
    by_cases hA : s ∈ A
    · simp [hA, hAB hA]
    · simp only [hA, ↓reduceIte]
      exact (hind B s).1
  have hJv : ∀ f : S → ℝ, (∀ s, f s ∈ Set.Icc (0 : ℝ) 1) → J f = choquet v f :=
    choquet_of_comonotonic_affine hJ0 hJaff
  -- general acts are shrunk towards the constant act with utility one half
  have hIv : ∀ f, I f = choquetValue v u f := by
    intro f
    obtain ⟨m, M, hmM, hb, -⟩ := exists_bounds (utilityOf u f) (utilityOf u f)
    let K : ℝ := |m| + |M| + 1
    have hK : 1 ≤ K := by
      have := abs_nonneg m
      have := abs_nonneg M
      simp only [K]
      linarith
    have hK0 : 0 < 2 * K := by linarith
    let e : ℝ := 1 / (2 * K)
    have he0 : 0 < e := one_div_pos.2 hK0
    have he1 : e < 1 := (div_lt_one hK0).2 (by linarith)
    have heK : e * (2 * K) = 1 := one_div_mul_cancel hK0.ne'
    let w : Weight := ⟨e, he0.le, he1.le⟩
    let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
    let C : SimpleLottery X := Mix half (PureLottery x) (PureLottery y)
    have hC : ExpectedUtility u C = 1 / 2 := by
      rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure, hx, hy]
      change 1 / 2 * 1 + _ * 0 = (1 / 2 : ℝ)
      ring
    have hr : ∀ s, e * utilityOf u f s + (1 - e) * (1 / 2) ∈ Set.Icc (0 : ℝ) 1 := by
      intro s
      have h1 : utilityOf u f s ≤ K := by
        simp only [K]
        linarith [(hb s).2, le_abs_self M, abs_nonneg m]
      have h2 : -(K - 1) ≤ utilityOf u f s := by
        simp only [K]
        linarith [(hb s).1, neg_abs_le m, abs_nonneg M]
      have h3 := mul_le_mul_of_nonneg_left h1 he0.le
      have h4 := mul_le_mul_of_nonneg_left h2 he0.le
      constructor <;> linarith
    have h1 := hIaff f (constAct S C) (claim_16_4_const_comonotonic R C f).symm w he0 he1
    have h2 : I (Mix w f (constAct S C)) =
        J fun s => e * utilityOf u f s + (1 - e) * (1 / 2) := by
      refine hIeq ?_
      rw [hG _ hr, utilityOf_mix]
      funext s
      change e * _ + (1 - e) * ExpectedUtility u C = _
      rw [hC]
    rw [h2, hJv _ hr, choquet_affine hv.empty hv.univ _ he0.le, hIc, hC] at h1
    exact (mul_left_cancel₀ he0.ne' (add_right_cancel h1)).symm
  exact ⟨v, hv, ⟨x, y, by rw [hx, hy]; exact one_ne_zero⟩, fun f g => by
    rw [hI, hIv, hIv]⟩

/-- **Theorem 8, Schmeidler** (Gilboa, p. 215): a preference over acts satisfies AA1, AA2,
Comonotonic Independence, AA4 and AA5 if and only if there are a capacity `v` on `S` and a
non-constant `u : X → ℝ` such that `f ≽ g` iff the Choquet integral of `E_{f(s)} u` is at least
the one of `E_{g(s)} u`. -/
theorem theorem_8 : SchmeidlerAxioms R ↔ ∃ (v : Finset S → ℝ) (u : X → ℝ), IsChoquetRep v u R := by
  refine ⟨fun h => ?_, fun ⟨v, u, h⟩ => h.axioms⟩
  obtain ⟨w, hw⟩ := claim_16_4_constant_acts h.weakOrder h.continuity h.comonotonicIndependence
  have hw' : ∀ P Q, R (constAct S P) (constAct S Q) ↔
      ExpectedUtility w Q ≤ ExpectedUtility w P := hw
  obtain ⟨x, y, hxy⟩ := exists_better_outcome (nonconstant_of_nontrivial h hw')
  have hd := sub_pos.2 hxy
  let u : X → ℝ := fun z => 1 / (w x - w y) * w z + -(w y / (w x - w y))
  have hu : ∀ P Q, R (constAct S P) (constAct S Q) ↔
      ExpectedUtility u Q ≤ ExpectedUtility u P := by
    intro P Q
    rw [hw', expectedUtility_affine_transform, expectedUtility_affine_transform,
      add_le_add_iff_right, mul_le_mul_iff_right₀ (one_div_pos.2 hd)]
  obtain ⟨v, hv⟩ := exists_capacity_of_normalized h hu (x := x) (y := y)
    (by simp only [u]; field_simp; ring) (by simp only [u]; field_simp; ring)
  exact ⟨v, u, hv⟩

/-! ### Uniqueness -/

/-- **Theorem 8, uniqueness** (Gilboa, p. 215): `v` is unique, and `u` is unique up to positive
affine transformations; every such transformation is again a representation. -/
theorem theorem_8_unique (h : IsChoquetRep v u R) (v' : Finset S → ℝ) (u' : X → ℝ) :
    IsChoquetRep v' u' R ↔ v' = v ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  classical
  constructor
  · intro h'
    obtain ⟨a, ha, b, hab⟩ := proposition_5_3_unique (X := X)
      (r := fun P Q => R (constAct S P) (constAct S Q)) (U := u) (V := u') h.const_iff h'.const_iff
    refine ⟨funext fun A => ?_, a, ha, b, hab⟩
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    have hd := sub_pos.2 hxy
    have hxy' : u' y < u' x := by
      rw [hab, hab, add_lt_add_iff_right]
      exact mul_lt_mul_of_pos_left hxy ha
    -- the bet on `A` is indifferent to the lottery that pays `x` with probability `v A`
    let P : SimpleLottery X := Mix ⟨v A, h.capacity.mem_Icc A⟩ (PureLottery x) (PureLottery y)
    have hP : ∀ w : X → ℝ, ExpectedUtility w P = w y + (w x - w y) * v A := fun w => by
      rw [expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
      change v A * w x + (1 - v A) * w y = _
      ring
    have e1 : choquetValue v u (betAct x y A) = choquetValue v u (constAct S P) := by
      rw [choquetValue_betAct h.capacity hxy.le, choquetValue_const h.capacity, hP]
    have e2 : choquetValue v' u' (betAct x y A) = choquetValue v' u' (constAct S P) :=
      le_antisymm ((h'.represents _ _).1 ((h.represents _ _).2 e1.le))
        ((h'.represents _ _).1 ((h.represents _ _).2 e1.ge))
    rw [choquetValue_betAct h'.capacity hxy'.le, choquetValue_const h'.capacity, hP] at e2
    exact mul_left_cancel₀ (sub_pos.2 hxy').ne' (add_left_cancel e2)
  · rintro ⟨rfl, a, ha, b, hab⟩
    obtain rfl : u' = fun x => a * u x + b := funext hab
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    refine ⟨h.capacity, ⟨x, y, (add_lt_add_left (mul_lt_mul_of_pos_left hxy ha) b).ne'⟩,
      fun f g => ?_⟩
    rw [h.represents, choquetValue_affine h.capacity ha.le, choquetValue_affine h.capacity ha.le,
      add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-! ### Variants and remarks -/

/-- **AA5 as printed** (Gilboa, p. 205): in Theorem 8 the non-triviality axiom may ask for two
outcomes instead of two acts. -/
theorem theorem_8_outcomes :
    (ActWeakOrder R ∧ ActContinuity R ∧ ComonotonicIndependence R ∧ ActMonotonicity R ∧
      OutcomeNontrivial R) ↔ ∃ (v : Finset S → ℝ) (u : X → ℝ), IsChoquetRep v u R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, x, y, h5⟩
    exact theorem_8.1 ⟨h1, h2, h3, h4, _, _, h5⟩
  · rintro ⟨v, u, h⟩
    exact ⟨h.weakOrder, h.continuity, h.comonotonicIndependence, h.monotonicity,
      h.outcomeNontrivial⟩

/-- **The representation on a cone** (Gilboa, p. 216): between acts whose utilities are
non-increasing along the same permutation `π`, the preference is expected utility with the
probability vector `p_π`; all these vectors come from the single capacity `v`. -/
theorem claim_16_4_cone_representation (h : IsChoquetRep v u R) (π : Fin (Fintype.card S) ≃ S) :
    IsProbVector (greedy v π) ∧
    (∀ j ≤ Fintype.card S, probSet (greedy v π) (ahead π j) = v (ahead π j)) ∧
    ∀ f g : Act S X, IsDecreasingPerm π (utilityOf u f) → IsDecreasingPerm π (utilityOf u g) →
      (R f g ↔ ∑ s, greedy v π s * utilityOf u g s ≤ ∑ s, greedy v π s * utilityOf u f s) := by
  refine ⟨(claim_16_3_perm_prob h.capacity π).1, (claim_16_3_perm_prob h.capacity π).2,
    fun f g hf hg => ?_⟩
  rw [h.represents, choquetValue, choquetValue, choquet_eq_greedy h.capacity.empty hf,
    choquet_eq_greedy h.capacity.empty hg]

/-- **An instance**: every capacity and every non-constant utility define a preference that
satisfies the axioms of Theorem 8. -/
theorem theorem_8_instance (hv : IsCapacity v) (hu : ∃ x y, u x ≠ u y) :
    IsChoquetRep v u (fun f g : Act S X => choquetValue v u g ≤ choquetValue v u f) ∧
    SchmeidlerAxioms (fun f g : Act S X => choquetValue v u g ≤ choquetValue v u f) := by
  have h : IsChoquetRep v u fun f g : Act S X => choquetValue v u g ≤ choquetValue v u f :=
    ⟨hv, hu, fun _ _ => Iff.rfl⟩
  exact ⟨h, h.axioms⟩

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Anscombe-Aumann theorem

Gilboa, *Theory of Decision under Uncertainty*, Chapter 15: Theorem 7 (p. 205) and the remark on
state-dependent utilities (p. 206). `S` is finite and `X` is arbitrary.

* `theorem_7`: AA1-AA5 hold iff `f ≽ g ↔ ∑ s, μ s E_{f(s)} u ≥ ∑ s, μ s E_{g(s)} u` for a
  probability vector `μ` and a non-constant `u`; `theorem_7_measure` is the same with a measure.
* `theorem_7_unique`: `μ` is unique and `u` is unique up to positive affine transformations.
* `theorem_7_outcomes`: AA5 may be read with outcomes, as printed.

The book gives no proof. Theorem 7 is deduced here from Theorem 8: Independence for all acts makes
the capacity additive. The value of an act is Kreps's `SubjectiveHorseValue`. His version
(*Microeconomic Foundations I*, Proposition 5.13) has axioms that exclude null states;
`kreps_axioms_iff` and `kreps_no_null_states` compare the two sets of axioms.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S X : Type*} [Fintype S] {R : Act S X → Act S X → Prop}

/-- `(μ, u)` is an **Anscombe-Aumann representation** of `R` (Gilboa, p. 205): `μ` is a probability
on `S`, `u` is not constant, and acts are ranked by `∑ s, μ s * E_{f(s)} u`. -/
structure IsAnscombeAumannRep (μ : S → ℝ) (u : X → ℝ) (R : Act S X → Act S X → Prop) : Prop where
  prob : IsProbVector μ
  nonconstant : ∃ x y, u x ≠ u y
  represents : ∀ f g, R f g ↔ SubjectiveHorseValue μ u g ≤ SubjectiveHorseValue μ u f

variable {μ : S → ℝ} {u : X → ℝ} {v : Finset S → ℝ}

/-- For an additive capacity Choquet expected utility is subjective expected utility. -/
theorem choquetValue_probSet (μ : S → ℝ) (u : X → ℝ) (f : Act S X) :
    choquetValue (probSet μ) u f = SubjectiveHorseValue μ u f :=
  choquet_probSet μ _

/-- Anscombe-Aumann representations are the Choquet representations with additive capacity. -/
theorem isAnscombeAumannRep_iff (hμ : IsProbVector μ) :
    IsAnscombeAumannRep μ u R ↔ IsChoquetRep (probSet μ) u R := by
  constructor
  · intro h
    exact ⟨hμ.isCapacity, h.nonconstant, fun f g => by
      rw [h.represents, choquetValue_probSet, choquetValue_probSet]⟩
  · intro h
    exact ⟨hμ, h.nonconstant, fun f g => by
      rw [h.represents, choquetValue_probSet, choquetValue_probSet]⟩

theorem IsAnscombeAumannRep.choquetRep (h : IsAnscombeAumannRep μ u R) :
    IsChoquetRep (probSet μ) u R := (isAnscombeAumannRep_iff h.prob).1 h

theorem IsAnscombeAumannRep.independence (h : IsAnscombeAumannRep μ u R) : ActIndependence R := by
  intro f g k a h0 _
  rw [h.represents, h.represents, subjectiveHorseValue_affine μ u a f k,
    subjectiveHorseValue_affine μ u a g k, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

/-- **Theorem 7, necessity of the axioms** (Gilboa, p. 205). -/
theorem IsAnscombeAumannRep.axioms (h : IsAnscombeAumannRep μ u R) : AnscombeAumannAxioms R :=
  ⟨h.choquetRep.weakOrder, h.choquetRep.continuity, h.independence, h.choquetRep.monotonicity,
    h.choquetRep.axioms.nontrivial⟩

/-- Under Independence Choquet expected utility is affine in mixtures of all acts. -/
theorem IsChoquetRep.mix_of_independence (h : IsChoquetRep v u R) (hi : ActIndependence R)
    (f g : Act S X) (a : Weight) (h0 : 0 < a.val) (h1 : a.val < 1) :
    choquetValue v u (Mix a f g) =
      a.val * choquetValue v u f + (1 - a.val) * choquetValue v u g := by
  have hS := h.capacity.nonempty
  obtain ⟨P, hP⟩ :=
    exists_certainty_equivalent h.weakOrder h.continuity h.monotonicity h.const_iff f
  have e1 : choquetValue v u f = choquetValue v u (constAct S P) :=
    le_antisymm ((h.represents _ _).1 hP.2) ((h.represents _ _).1 hP.1)
  have e2 : choquetValue v u (Mix a f g) = choquetValue v u (Mix a (constAct S P) g) :=
    le_antisymm ((h.represents _ _).1 ((hi _ _ g a h0 h1).1 hP.2))
      ((h.represents _ _).1 ((hi _ _ g a h0 h1).1 hP.1))
  rw [e2, e1]
  exact choquetValue_mix h.capacity (comonotonic_const (ExpectedUtility u P) (utilityOf u g)) a

/-- Under Independence the capacity of Theorem 8 is additive. -/
theorem IsChoquetRep.additive_of_independence [DecidableEq S] (h : IsChoquetRep v u R)
    (hi : ActIndependence R) : IsAdditiveSet v := by
  intro A B hAB
  obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
  let a : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : 0 < a.val := by norm_num [a]
  have h1 : a.val < 1 := by norm_num [a]
  have e : choquetValue v u (Mix a (betAct x y A) (betAct x y B)) =
      choquetValue v u (Mix a (betAct x y (A ∪ B)) (betAct x y ∅)) := by
    rw [choquetValue, choquetValue, utilityOf_mix, utilityOf_mix, utilityOf_betAct,
      utilityOf_betAct, utilityOf_betAct, utilityOf_betAct]
    congr 1
    funext s
    by_cases hA : s ∈ A
    · simp [hA, Finset.disjoint_left.1 hAB hA]
    · by_cases hB : s ∈ B
      · simp only [hA, hB, Finset.mem_union, or_true, Finset.notMem_empty, ↓reduceIte, a]
        ring
      · simp [hA, hB]
  rw [h.mix_of_independence hi _ _ a h0 h1, h.mix_of_independence hi _ _ a h0 h1,
    choquetValue_betAct h.capacity hxy.le, choquetValue_betAct h.capacity hxy.le,
    choquetValue_betAct h.capacity hxy.le, choquetValue_betAct h.capacity hxy.le,
    h.capacity.empty] at e
  have hd := sub_pos.2 hxy
  have e2 : (u x - u y) * v (A ∪ B) = (u x - u y) * (v A + v B) := by
    simp only [a] at e
    linarith
  exact mul_left_cancel₀ hd.ne' e2

/-- **Theorem 7, Anscombe and Aumann** (Gilboa, p. 205): a preference over acts satisfies AA1-AA5
if and only if there are a probability `μ` on `S` and a non-constant `u : X → ℝ` such that
`f ≽ g` iff the expectation of `E_{f(s)} u` under `μ` is at least the one of `E_{g(s)} u`. -/
theorem theorem_7 : AnscombeAumannAxioms R ↔
    ∃ (μ : S → ℝ) (u : X → ℝ), IsAnscombeAumannRep μ u R := by
  classical
  refine ⟨fun h => ?_, fun ⟨μ, u, h⟩ => h.axioms⟩
  obtain ⟨v, u, hv⟩ := theorem_8.1 h.schmeidler
  obtain ⟨μ, hμ, rfl⟩ :=
    additive_capacity_iff.1 ⟨hv.capacity, hv.additive_of_independence h.independence⟩
  exact ⟨μ, u, (isAnscombeAumannRep_iff hμ).2 hv⟩

/-- **Theorem 7, uniqueness** (Gilboa, p. 205): `μ` is unique, and `u` is unique up to positive
affine transformations; every such transformation is again a representation. -/
theorem theorem_7_unique (h : IsAnscombeAumannRep μ u R) (μ' : S → ℝ) (u' : X → ℝ) :
    IsAnscombeAumannRep μ' u' R ↔ μ' = μ ∧ ∃ a > 0, ∃ b : ℝ, ∀ x, u' x = a * u x + b := by
  constructor
  · intro h'
    obtain ⟨h1, h2⟩ := (theorem_8_unique h.choquetRep _ _).1 h'.choquetRep
    exact ⟨probSet_injective h1, h2⟩
  · rintro ⟨rfl, h2⟩
    exact (isAnscombeAumannRep_iff h.prob).2 ((theorem_8_unique h.choquetRep _ _).2 ⟨rfl, h2⟩)

/-- **AA5 as printed** (Gilboa, p. 205): in Theorem 7 the non-triviality axiom may ask for two
outcomes instead of two acts. -/
theorem theorem_7_outcomes :
    (ActWeakOrder R ∧ ActContinuity R ∧ ActIndependence R ∧ ActMonotonicity R ∧
      OutcomeNontrivial R) ↔ ∃ (μ : S → ℝ) (u : X → ℝ), IsAnscombeAumannRep μ u R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, x, y, h5⟩
    exact theorem_7.1 ⟨h1, h2, h3, h4, _, _, h5⟩
  · rintro ⟨μ, u, h⟩
    exact ⟨h.axioms.weakOrder, h.axioms.continuity, h.independence, h.axioms.monotonicity,
      h.choquetRep.outcomeNontrivial⟩

omit [Fintype S] in
/-- **Theorem 7 with a probability measure** (Gilboa, p. 205): the double integral
`∫ E_{f(s)} u dμ(s)` of the book, with every subset of `S` measurable. -/
theorem theorem_7_measure [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] :
    AnscombeAumannAxioms R ↔ ∃ (μ : MeasureTheory.Measure S) (u : X → ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧ (∃ x y, u x ≠ u y) ∧
      ∀ f g, R f g ↔ ∫ s, ExpectedUtility u (g s) ∂μ ≤ ∫ s, ExpectedUtility u (f s) ∂μ := by
  have := Fintype.ofFinite S
  rw [theorem_7]
  constructor
  · rintro ⟨p, u, h⟩
    have ht : ∑ s, ENNReal.ofReal (p s) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h.prob.nonneg s, h.prob.total,
        ENNReal.ofReal_one]
    let q : PMF S := PMF.ofFintype (fun s => ENNReal.ofReal (p s)) ht
    have hq : ∀ F : S → ℝ, ∫ s, F s ∂q.toMeasure = ∑ s, p s * F s := by
      intro F
      rw [PMF.integral_eq_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.prob.nonneg s), smul_eq_mul]
    refine ⟨q.toMeasure, u, PMF.toMeasure.isProbabilityMeasure q, h.nonconstant, fun f g => ?_⟩
    rw [hq, hq]
    exact h.represents f g
  · rintro ⟨μ, u, hμ, hu, h⟩
    have hq : ∀ F : S → ℝ, ∫ s, F s ∂μ = ∑ s, μ.real {s} * F s := by
      intro F
      rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
      rfl
    refine ⟨fun s => μ.real {s}, u, ⟨fun s => MeasureTheory.measureReal_nonneg, ?_⟩, hu,
      fun f g => ?_⟩
    · simp
    · rw [h, hq, hq]
      rfl

/-- **An instance**: every probability and every non-constant utility define a preference that
satisfies AA1-AA5. -/
theorem theorem_7_instance (hμ : IsProbVector μ) (hu : ∃ x y, u x ≠ u y) :
    AnscombeAumannAxioms fun f g : Act S X =>
      SubjectiveHorseValue μ u g ≤ SubjectiveHorseValue μ u f :=
  IsAnscombeAumannRep.axioms (μ := μ) (u := u) ⟨hμ, hu, fun _ _ => Iff.rfl⟩

/-- **Theorem 8 is more general than Theorem 7**: if the capacity of a Choquet representation is
not additive, Independence fails. -/
theorem independence_iff_additive [DecidableEq S] (h : IsChoquetRep v u R) :
    ActIndependence R ↔ IsAdditiveSet v := by
  refine ⟨h.additive_of_independence, fun ha => ?_⟩
  obtain ⟨μ, hμ, rfl⟩ := additive_capacity_iff.1 ⟨h.capacity, ha⟩
  exact ((isAnscombeAumannRep_iff hμ).2 h).independence

/-! ### Comparison with the axioms of Kreps -/

omit [Fintype S] in
/-- AA1-AA3 are equivalent to the mixture-space axioms of Kreps. -/
theorem kreps_axioms_iff :
    (ActWeakOrder R ∧ ActContinuity R ∧ ActIndependence R) ↔ MixtureAxioms R := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr : Rational R := ⟨h1.complete, h1.trans⟩
    have h4 := (proposition_5_11 hr).2 ⟨fun f g hfg a h0 h1 k =>
      ⟨(h3 f g k a h0 h1).1 hfg.1, fun hn => hfg.2 ((h3 g f k a h0 h1).2 hn)⟩, h2⟩
    exact ⟨hr, h4.1, h4.2⟩
  · intro h
    have h4 := (proposition_5_11 h.1).1 h.2
    refine ⟨⟨h.1.1, h.1.2⟩, h4.2, fun f g k a h0 _ => ?_⟩
    obtain ⟨U, hU, ha⟩ := proposition_5_4.1 h
    rw [hU, hU, ha, ha, add_le_add_iff_right]
    exact (mul_le_mul_iff_right₀ h0).symm

/-- A state has probability zero iff the outcome in it never matters. -/
theorem null_state_iff [DecidableEq S] (h : IsAnscombeAumannRep μ u R) (s : S) :
    μ s = 0 ↔ ∀ (f : Act S X) (P Q : SimpleLottery X),
      R (Function.update f s P) (Function.update f s Q) := by
  have key : ∀ (f : Act S X) (P Q : SimpleLottery X),
      R (Function.update f s P) (Function.update f s Q) ↔
        μ s * ExpectedUtility u Q ≤ μ s * ExpectedUtility u P := by
    intro f P Q
    have := stateAdditive_local_comparison (fun t P => μ t * ExpectedUtility u P) (r := R)
      h.represents s (Function.update f s P) (Function.update f s Q)
      fun t ht => by rw [Function.update_of_ne ht, Function.update_of_ne ht]
    simpa using this
  constructor
  · intro h0 f P Q
    rw [key, h0, zero_mul, zero_mul]
  · intro hn
    obtain ⟨x, y, hxy⟩ := exists_better_outcome h.nonconstant
    have h1 := (key _ _ _).1 (hn (constAct S (PureLottery x)) (PureLottery y) (PureLottery x))
    rw [expectedUtility_pure, expectedUtility_pure] at h1
    have h2 := h.prob.nonneg s
    by_contra hne
    exact not_lt.2 h1 (mul_lt_mul_of_pos_left hxy (lt_of_le_of_ne h2 (Ne.symm hne)))

/-- **The same ranking in all states** (Gilboa, p. 206): in every state of positive probability,
lotteries are ranked as constant acts are, whatever the act pays in the other states. -/
theorem claim_15_state_ranking [DecidableEq S] (h : IsAnscombeAumannRep μ u R) {s : S}
    (hs : μ s ≠ 0) (f : Act S X) (P Q : SimpleLottery X) :
    R (Function.update f s P) (Function.update f s Q) ↔ R (constAct S P) (constAct S Q) := by
  have h1 := stateAdditive_local_comparison (fun t P => μ t * ExpectedUtility u P) (r := R)
    h.represents s (Function.update f s P) (Function.update f s Q)
    fun t ht => by rw [Function.update_of_ne ht, Function.update_of_ne ht]
  simp only [Function.update_self] at h1
  rw [h1, h.choquetRep.const_iff]
  exact mul_le_mul_iff_right₀ (lt_of_le_of_ne (h.prob.nonneg s) (Ne.symm hs))

/-- Kreps's condition (f) of Proposition 5.13 is AA1-AA5 without null states. -/
theorem kreps_no_null_states (h : IsAnscombeAumannRep μ u R) :
    StateIndependentComparisons R ↔ ∀ s, 0 < μ s := by
  classical
  constructor
  · intro hi s
    refine lt_of_le_of_ne (h.prob.nonneg s) fun h0 => ?_
    obtain ⟨x, y, hxy⟩ := h.choquetRep.outcomeNontrivial
    have h1 := (null_state_iff h s).1 h0.symm (constAct S (PureLottery x)) (PureLottery y)
      (PureLottery x)
    have h2 := (hi s _ _ fun t ht => by
      rw [Function.update_of_ne ht, Function.update_of_ne ht]).2 h1
    simp only [Function.update_self] at h2
    exact hxy.2 h2
  · exact fun hp => subjectiveActValue_stateIndependent μ hp h.prob.total (ExpectedUtility u)
      h.represents

/-! ### State-dependent utilities -/

/-- **The utilities attached to the states** (Gilboa, p. 206): if `∑ s, E_{f(s)} (U s)` represents
a preference that satisfies AA1-AA5, then `U s x = a μ(s) u(x) + b s`. So the utility of one state
is the utility of any state of positive probability times the ratio of the probabilities, up to a
constant. -/
theorem claim_15_state_utilities (h : IsAnscombeAumannRep μ u R) {U : S → X → ℝ}
    (hU : ∀ f g, R f g ↔ HorseValue U g ≤ HorseValue U f) :
    (∃ a > 0, ∃ b : S → ℝ, ∀ s x, U s x = a * μ s * u x + b s) ∧
    ∀ s t, μ s ≠ 0 → ∃ c : ℝ, ∀ x, U t x = μ t / μ s * U s x + c := by
  have h1 : Represents (HorseValue fun s x => μ s * u x) R := by
    rw [← subjectiveHorseValue_eq_horseValue]
    exact h.represents
  obtain ⟨a, ha, -, b, -, hb, -⟩ := proposition_5_12_unique h1 hU
  have h2 : ∀ s x, U s x = a * μ s * u x + b s := fun s x => by rw [hb]; ring
  refine ⟨⟨a, ha, b, h2⟩, fun s t hs => ⟨b t - μ t / μ s * b s, fun x => ?_⟩⟩
  rw [h2, h2]
  field_simp
  ring

/-- **The remark of p. 206 needs states of positive probability**: the text says that the
utilities attached to the states are positive affine transformations of each other. In a state of
probability zero the utility is constant, so this is false there. -/
theorem claim_15_state_utilities_printed_false :
    ∃ (μ : Fin 2 → ℝ) (u : Bool → ℝ) (R : Act (Fin 2) Bool → Act (Fin 2) Bool → Prop)
      (U : Fin 2 → Bool → ℝ), IsAnscombeAumannRep μ u R ∧
      (∀ f g, R f g ↔ HorseValue U g ≤ HorseValue U f) ∧
      ¬ ∃ a > 0, ∃ b : ℝ, ∀ x, U 1 x = a * U 0 x + b := by
  let μ : Fin 2 → ℝ := ![1, 0]
  let u : Bool → ℝ := fun x => if x then 1 else 0
  refine ⟨μ, u, fun f g => SubjectiveHorseValue μ u g ≤ SubjectiveHorseValue μ u f,
    fun s x => μ s * u x, ⟨⟨fun s => ?_, ?_⟩, ⟨true, false, by simp [u]⟩, fun _ _ => Iff.rfl⟩,
    fun f g => ?_, ?_⟩
  · fin_cases s <;> simp [μ]
  · simp [μ, Fin.sum_univ_two]
  · rw [subjectiveHorseValue_eq_horseValue]
  · rintro ⟨a, ha, b, hab⟩
    have h1 := hab true
    have h2 := hab false
    simp only [μ, u, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, mul_one,
      Bool.false_eq_true, mul_zero] at h1 h2
    linarith

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Betting on events, and hedging

Gilboa, *Theory of Decision under Uncertainty*, Section 16.1 (p. 209) and Section 16.4 (p. 214).

* With two outcomes a preference is a ranking of events. A monotone ranking is represented by a
  capacity, which is only ordinal, and it may violate de Finetti's cancellation axiom.
* The unknown coin: a decision maker with the capacity `v(H) = v(T) = .4` prefers a bet on a coin
  with known probabilities to a bet on either side of the unknown coin.
* The example of p. 214: the acts `(0, 100)` and `(100, 0)` are indifferent, but mixing the first
  one with `(100, 0)` hedges, so Independence fails.
-/

namespace Gilboa.ChoquetUtility

open Kreps.ChoiceUnderUncertainty CE.Foundations

variable {S : Type*} [Fintype S]

/-! ### Rankings of events -/

/-- **A monotone ranking of events is represented by a capacity** (Gilboa, p. 209): the ranking is
complete and transitive, larger events are weakly better, and `S` is strictly better than `∅`. -/
theorem claim_16_1_event_ranking {Q : Finset S → Finset S → Prop} (hQ : IsPreference Q)
    (hm : ∀ A B : Finset S, A ⊆ B → Q B A) (hn : StrictPart Q Finset.univ ∅) :
    ∃ v : Finset S → ℝ, IsCapacity v ∧ ∀ A B, Q A B ↔ v B ≤ v A := by
  classical
  -- count the events that are weakly worse
  let w : Finset S → ℝ := fun A => ((Finset.univ.filter fun B => Q A B).card : ℝ)
  have hw1 : ∀ A B, Q A B → w B ≤ w A := fun A B h => by
    refine Nat.cast_le.2 (Finset.card_le_card fun C hC => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact hQ.trans _ _ _ h hC
  have hw2 : ∀ A B, ¬ Q A B → w A < w B := fun A B h => by
    have hBA := (hQ.complete A B).resolve_left h
    refine Nat.cast_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun C hC => ?_).2
      ⟨B, ?_, ?_⟩))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      exact hQ.trans _ _ _ hBA hC
    · simpa using hQ.refl B
    · simpa using h
  have hw : ∀ A B, Q A B ↔ w B ≤ w A := fun A B =>
    ⟨hw1 A B, fun h => by_contra fun hn => not_lt.2 h (hw2 A B hn)⟩
  have hd : 0 < w Finset.univ - w ∅ := sub_pos.2 (hw2 _ _ hn.2)
  refine ⟨fun A => (w A - w ∅) / (w Finset.univ - w ∅), ⟨by simp, fun A B hAB => ?_,
    div_self hd.ne'⟩, fun A B => ?_⟩
  · exact div_le_div_of_nonneg_right (sub_le_sub_right (hw1 _ _ (hm A B hAB)) _) hd.le
  · rw [hw, div_le_div_iff_of_pos_right hd, sub_le_sub_iff_right]

/-- **The representation is only ordinal** (Gilboa, p. 209): a strictly increasing transformation
that fixes `0` and `1` gives another capacity with the same ranking of events. -/
theorem claim_16_1_ordinal {v : Finset S → ℝ} (hv : IsCapacity v) {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Icc 0 1)) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    IsCapacity (fun A => g (v A)) ∧ ∀ A B, v B ≤ v A ↔ g (v B) ≤ g (v A) :=
  ⟨⟨by rw [hv.empty, h0], fun A B hAB =>
    hg.monotoneOn (hv.mem_Icc A) (hv.mem_Icc B) (hv.mono A B hAB), by rw [hv.univ, h1]⟩,
    fun A B => (hg.le_iff_le (hv.mem_Icc B) (hv.mem_Icc A)).symm⟩

/-- The representing capacity is not unique if some event has a value strictly between `0` and `1`
(Gilboa, p. 209). -/
theorem claim_16_1_not_unique {v : Finset S → ℝ} (hv : IsCapacity v) {A : Finset S}
    (h0 : 0 < v A) (h1 : v A < 1) :
    ∃ v' : Finset S → ℝ, IsCapacity v' ∧ (∀ B C, v C ≤ v B ↔ v' C ≤ v' B) ∧ v' ≠ v := by
  have hg : StrictMonoOn (fun x : ℝ => x ^ 2) (Set.Icc 0 1) := fun a ha b _ hab =>
    pow_lt_pow_left₀ hab ha.1 two_ne_zero
  obtain ⟨h2, h3⟩ := claim_16_1_ordinal hv hg (by norm_num) (by norm_num)
  refine ⟨_, h2, h3, fun h => ?_⟩
  have h4 : v A ^ 2 = v A := congrFun h A
  nlinarith

/-- De Finetti's **cancellation** axiom for a ranking of events (Gilboa, p. 209): a common disjoint
part of two events does not matter. -/
def EventCancellation [DecidableEq S] (Q : Finset S → Finset S → Prop) : Prop :=
  ∀ A B C : Finset S, Disjoint A C → Disjoint B C → (Q A B ↔ Q (A ∪ C) (B ∪ C))

omit [Fintype S] in
/-- A ranking represented by a probability satisfies cancellation. -/
theorem eventCancellation_probSet [DecidableEq S] (p : S → ℝ) :
    EventCancellation fun A B => probSet p B ≤ probSet p A := by
  intro A B C hA hB
  dsimp only
  rw [probSet_additive p A C hA, probSet_additive p B C hB, add_le_add_iff_right]

/-- Thirtieths of the capacity of an urn with balls of three colours, `0` having the known
probability `1/3`. -/
def urnWeight (A : Finset (Fin 3)) : ℕ :=
  if A = Finset.univ then 30 else if A = {1, 2} then 20 else
    if 0 ∈ A then (if A.card = 1 then 10 else 15) else 6 * A.card

/-- A capacity on three states with `v{0} = 1/3`, `v{1} = v{2} = 1/5`, `v{0, 1} = v{0, 2} = 1/2`
and `v{1, 2} = 2/3`. -/
noncomputable def urnCapacity (A : Finset (Fin 3)) : ℝ := (urnWeight A : ℝ) / 30

theorem urnCapacity_isCapacity : IsCapacity urnCapacity := by
  have h : ∀ A B : Finset (Fin 3), A ⊆ B → urnWeight A ≤ urnWeight B := by decide
  refine ⟨?_, fun A B hAB => ?_, ?_⟩
  · have : urnWeight ∅ = 0 := by decide
    rw [urnCapacity, this]
    norm_num
  · exact div_le_div_of_nonneg_right (Nat.cast_le.2 (h A B hAB)) (by norm_num)
  · have : urnWeight Finset.univ = 30 := by decide
    rw [urnCapacity, this]
    norm_num

theorem urnCapacity_lt_iff (A B : Finset (Fin 3)) :
    urnCapacity A < urnCapacity B ↔ urnWeight A < urnWeight B := by
  rw [urnCapacity, urnCapacity, div_lt_div_iff_of_pos_right (by norm_num), Nat.cast_lt]

/-- **The ranking of events may violate cancellation** (Gilboa, p. 209), although it is monotone:
for `urnCapacity` the event `{0}` is better than `{1}`, but `{1, 2}` is better than `{0, 2}`. -/
theorem claim_16_1_cancellation_fails :
    IsCapacity urnCapacity ∧ urnCapacity {1} < urnCapacity {0} ∧
    urnCapacity ({0} ∪ {2}) < urnCapacity ({1} ∪ {2}) ∧
    ¬ EventCancellation fun A B => urnCapacity B ≤ urnCapacity A := by
  have h1 : urnCapacity {1} < urnCapacity {0} := (urnCapacity_lt_iff _ _).2 (by decide)
  have h2 : urnCapacity ({0} ∪ {2}) < urnCapacity ({1} ∪ {2}) :=
    (urnCapacity_lt_iff _ _).2 (by decide)
  exact ⟨urnCapacity_isCapacity, h1, h2, fun h =>
    not_le.2 h2 ((h {0} {1} {2} (by decide) (by decide)).1 h1.le)⟩

/-! ### The unknown coin -/

/-- The utility of the examples: `100` for the outcome `true` and `0` for `false`. -/
def prizeUtility (x : Bool) : ℝ := if x then 100 else 0

/-- The bet on the side `s` of the coin: the prize if the state is `s`. -/
noncomputable def coinBet (s : Fin 2) : Act (Fin 2) Bool := betAct true false {s}

/-- The lottery that pays the prize with probability one half. -/
noncomputable def fairLottery : SimpleLottery Bool :=
  Mix ⟨1 / 2, by norm_num, by norm_num⟩ (PureLottery true) (PureLottery false)

theorem fairLottery_utility : ExpectedUtility prizeUtility fairLottery = 50 := by
  rw [fairLottery, expectedUtility_affine, expectedUtility_pure, expectedUtility_pure]
  norm_num [prizeUtility]

theorem coinBet_value (s : Fin 2) : choquetValue coinCapacity prizeUtility (coinBet s) = 40 := by
  have h := claim_16_1_unknown_coin
  rw [coinBet, choquetValue_betAct h.1 (by norm_num [prizeUtility])]
  have : coinCapacity {s} = 2 / 5 := by simp [coinCapacity]
  rw [this]
  norm_num [prizeUtility]

/-- **The known and the unknown coin** (Gilboa, pp. 208-209): with `v(H) = v(T) = .4` the bets on
the two sides of the unknown coin are indifferent, and a bet on a coin with known probabilities
`1/2` is strictly better than both. -/
theorem claim_16_1_known_coin (s : Fin 2) :
    choquetValue coinCapacity prizeUtility (coinBet 0) =
      choquetValue coinCapacity prizeUtility (coinBet 1) ∧
    choquetValue coinCapacity prizeUtility (coinBet s) <
      choquetValue coinCapacity prizeUtility (constAct (Fin 2) fairLottery) := by
  rw [coinBet_value, coinBet_value, coinBet_value, choquetValue_const claim_16_1_unknown_coin.1,
    fairLottery_utility]
  norm_num

/-! ### Hedging -/

/-- **Hedging** (Gilboa, p. 214): with two symmetric states of value `.4` the acts `f = (0, 100)`
and `g = (100, 0)` are indifferent and not comonotonic; `½ f + ½ g` pays `(50, 50)`, while
`½ g + ½ g = g`. The first is strictly better, so Independence fails for `h = g`. -/
theorem claim_16_4_hedging :
    let R : Act (Fin 2) Bool → Act (Fin 2) Bool → Prop := fun f g =>
      choquetValue coinCapacity prizeUtility g ≤ choquetValue coinCapacity prizeUtility f
    let half : Weight := ⟨1 / 2, by norm_num, by norm_num⟩
    utilityOf prizeUtility (coinBet 1) = ![0, 100] ∧
    utilityOf prizeUtility (coinBet 0) = ![100, 0] ∧
    IndiffPart R (coinBet 1) (coinBet 0) ∧ ¬ ActComonotonic R (coinBet 1) (coinBet 0) ∧
    utilityOf prizeUtility (Mix half (coinBet 1) (coinBet 0)) = ![50, 50] ∧
    Mix half (coinBet 0) (coinBet 0) = coinBet 0 ∧
    StrictPart R (Mix half (coinBet 1) (coinBet 0)) (Mix half (coinBet 0) (coinBet 0)) ∧
    ¬ ActIndependence R := by
  intro R half
  have hR : IsChoquetRep coinCapacity prizeUtility R :=
    ⟨claim_16_1_unknown_coin.1, ⟨true, false, by norm_num [prizeUtility]⟩, fun _ _ => Iff.rfl⟩
  have u1 : utilityOf prizeUtility (coinBet 1) = ![0, 100] := by
    rw [coinBet, utilityOf_betAct]
    funext s
    fin_cases s <;> simp [prizeUtility]
  have u0 : utilityOf prizeUtility (coinBet 0) = ![100, 0] := by
    rw [coinBet, utilityOf_betAct]
    funext s
    fin_cases s <;> simp [prizeUtility]
  have um : utilityOf prizeUtility (Mix half (coinBet 1) (coinBet 0)) = ![50, 50] := by
    rw [utilityOf_mix, u1, u0]
    funext s
    fin_cases s <;> norm_num [half]
  have hv : choquetValue coinCapacity prizeUtility (Mix half (coinBet 1) (coinBet 0)) = 50 := by
    have e : (![50, 50] : Fin 2 → ℝ) = fun _ => 50 := by
      funext s
      fin_cases s <;> rfl
    rw [choquetValue, um, e, choquet_const hR.capacity.empty hR.capacity.univ]
  have hs : StrictPart R (Mix half (coinBet 1) (coinBet 0)) (Mix half (coinBet 0) (coinBet 0)) := by
    rw [hR.strict_iff, hv, mix_self, coinBet_value]
    norm_num
  have hi : IndiffPart R (coinBet 1) (coinBet 0) := by
    constructor <;> rw [hR.represents, coinBet_value, coinBet_value]
  refine ⟨u1, u0, hi, ?_, um, mix_self _ _, hs, fun h => hs.2 ?_⟩
  · rw [hR.comonotonic_iff, u1, u0]
    exact fun h => h ⟨1, 0, by simp, by simp⟩
  · exact (h _ _ (coinBet 0) half (by norm_num [half]) (by norm_num [half])).1 hi.2

/-- **An instance for Theorem 8 that is not covered by Theorem 7**: the preference of the unknown
coin satisfies the axioms of Schmeidler but not those of Anscombe and Aumann. -/
theorem schmeidler_not_anscombeAumann :
    SchmeidlerAxioms (fun f g : Act (Fin 2) Bool =>
      choquetValue coinCapacity prizeUtility g ≤ choquetValue coinCapacity prizeUtility f) ∧
    ¬ AnscombeAumannAxioms (fun f g : Act (Fin 2) Bool =>
      choquetValue coinCapacity prizeUtility g ≤ choquetValue coinCapacity prizeUtility f) :=
  ⟨(theorem_8_instance claim_16_1_unknown_coin.1 ⟨true, false, by norm_num [prizeUtility]⟩).2,
    fun h => claim_16_4_hedging.2.2.2.2.2.2.2 h.independence⟩

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Distortion of single probabilities

Gilboa, *Theory of Decision under Uncertainty*, Section 17.3 (pp. 219-222), and the example
of Section 17.2 (pp. 218-219).

A distortion `f` turns a probability `p` into the weight `f p`, and formula (24) evaluates the
prospect `(x₁, p₁; ...; xₙ, pₙ)` by `∑ f(pᵢ) u(xᵢ)` (`distortedValue`).

* An additive distortion is the identity, so (24) is then expected utility.
* Otherwise (24) depends on how the prospect is written, and with edited prospects it violates
  continuity and monotonicity.
* Formula (24) with a function above the diagonal for small probabilities and below it for large
  ones is consistent with the certainty effect of footnote 117 and with Allais's paradox, which
  expected utility excludes.
-/

namespace Gilboa.ChoquetUtility

open Filter Topology Kreps.ChoiceUnderUncertainty

/-- **One pair of options in two descriptions** (Gilboa, pp. 218-219): in terms of final wealth,
gaining 500 or an even chance of 1,000 from 1,000, and losing 500 or an even chance of losing
1,000 from 2,000, are the same two lotteries. -/
theorem claim_17_2_same_options (half : Weight) (h : half.val = 1 / 2) :
    PureLottery (1000 + 500 : ℝ) = PureLottery (2000 - 500 : ℝ) ∧
    Mix half (PureLottery (1000 + 1000 : ℝ)) (PureLottery (1000 + 0)) =
      Mix half (PureLottery (2000 - 1000 : ℝ)) (PureLottery (2000 - 0)) := by
  have hc : Kreps.ChoiceUnderUncertainty.Complement half = half := Subtype.ext (by
    simp only [Kreps.ChoiceUnderUncertainty.Complement, h]
    norm_num)
  constructor
  · norm_num
  · rw [mix_swap, hc]
    norm_num

/-- A **probability distortion** (Gilboa, p. 220): non-decreasing on `[0, 1]`, with `f 0 = 0` and
`f 1 = 1`. Its values on `[0, 1]` lie in `[0, 1]`. -/
structure IsDistortion (f : ℝ → ℝ) : Prop where
  mono : MonotoneOn f (Set.Icc 0 1)
  zero : f 0 = 0
  one : f 1 = 1

theorem IsDistortion.mem_Icc {f : ℝ → ℝ} (h : IsDistortion f) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : f p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.zero ▸ h.mono ⟨le_rfl, zero_le_one⟩ hp hp.1, h.one ▸ h.mono hp ⟨zero_le_one, le_rfl⟩ hp.2⟩

/-- **Formula (24)** (Gilboa, p. 220): the value `∑ᵢ f(pᵢ) u(xᵢ)` of the prospect
`(x₁, p₁; ...; xₙ, pₙ)`. -/
def distortedValue {n : ℕ} (f u : ℝ → ℝ) (x p : Fin n → ℝ) : ℝ := ∑ i, f (p i) * u (x i)

/-- `f` is **additive** (Gilboa, p. 221): `f (p + q) = f p + f q` for probabilities with
`p + q ≤ 1`. -/
def IsAdditiveDistortion (f : ℝ → ℝ) : Prop :=
  ∀ p q, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → f (p + q) = f p + f q

/-- **Additive distortions are the identity** (Gilboa, p. 221): first `f (1/n) = 1/n`, then
`f (k/n) = k/n`, and by monotonicity `f p = p` for all `p ∈ [0, 1]`. -/
theorem claim_17_3_additive {f : ℝ → ℝ} (h : IsDistortion f) (ha : IsAdditiveDistortion f) :
    (∀ n : ℕ, 1 ≤ n → f (1 / n) = 1 / n) ∧
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → f (k / n) = k / n) ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, f p = p := by
  have h1 : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, k ≤ n → f (k / n) = k * f (1 / n) := by
    intro n hn k
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    induction k with
    | zero => simp [h.zero]
    | succ k ih =>
      intro hk
      have e : ((k + 1 : ℕ) : ℝ) / n = k / n + 1 / n := by
        push_cast
        ring
      rw [e, ha _ _ (by positivity) (by positivity) (by
        rw [← e, div_le_one hn0]
        exact Nat.cast_le.2 hk), ih (by omega)]
      push_cast
      ring
  have h2 : ∀ n : ℕ, 1 ≤ n → f (1 / n) = 1 / n := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h3 := h1 n hn n le_rfl
    rw [div_self hn0, h.one] at h3
    field_simp
    linarith
  have h3 : ∀ k n : ℕ, 1 ≤ n → k ≤ n → f (k / n) = k / n := fun k n hn hk => by
    rw [h1 n hn k hk, h2 n hn]
    ring
  have h4 : ∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 → f q = q := by
    intro q hq
    have hq0 : 0 ≤ q := by exact_mod_cast hq.1
    have hq1 : q ≤ 1 := by exact_mod_cast hq.2
    have e : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
      have h5 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)]
      rw [← Int.cast_natCast (q.num.toNat), h5]
      exact Rat.cast_def q
    rw [e]
    refine h3 _ _ q.den_pos ?_
    have h6 : (q : ℝ) ≤ 1 := hq.2
    rw [e, div_le_one (Nat.cast_pos.2 q.den_pos)] at h6
    exact_mod_cast h6
  refine ⟨h2, fun k n hk hkn => h3 k n (hk.trans hkn) hkn, fun p hp => ?_⟩
  have hfp := h.mem_Icc hp
  rcases lt_trichotomy (f p) p with hlt | heq | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hfp.1.trans hq1.le, hq2.le.trans hp.2⟩
    have := h.mono hq hp hq2.le
    rw [h4 q hq] at this
    exact absurd this (not_le.2 hq1)
  · exact heq
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.trans hq1.le, hq2.le.trans hfp.2⟩
    have := h.mono hp hq hq1.le
    rw [h4 q hq] at this
    exact absurd this (not_le.2 hq2)

/-- With an additive distortion (24) is expected utility (Gilboa, p. 221). -/
theorem claim_17_3_additive_expected {f : ℝ → ℝ} (h : IsDistortion f)
    (ha : IsAdditiveDistortion f) (u : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : distortedValue f u x p = ∑ i, p i * u (x i) :=
  Finset.sum_congr rfl fun i _ => by rw [(claim_17_3_additive h ha).2.2 _ (hp i)]

/-- **Two representations of one prospect** (Gilboa, p. 221): with `u 0 = 0` the prospect
`(a, p; a, q; 0, 1 - p - q)` has the value `[f p + f q] u a`, and `(a, p + q; 0, 1 - p - q)` has
the value `f (p + q) u a`. For `u a ≠ 0` they are equal only if `f (p + q) = f p + f q`. -/
theorem claim_17_3_representations (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : u 0 = 0) (a p q : ℝ) :
    distortedValue f u ![a, a, 0] ![p, q, 1 - p - q] = (f p + f q) * u a ∧
    distortedValue f u ![a, 0] ![p + q, 1 - p - q] = f (p + q) * u a ∧
    (u a ≠ 0 → (distortedValue f u ![a, a, 0] ![p, q, 1 - p - q] =
      distortedValue f u ![a, 0] ![p + q, 1 - p - q] ↔ f (p + q) = f p + f q)) := by
  have h1 : distortedValue f u ![a, a, 0] ![p, q, 1 - p - q] = (f p + f q) * u a := by
    simp [distortedValue, Fin.sum_univ_three, hu]
    ring
  have h2 : distortedValue f u ![a, 0] ![p + q, 1 - p - q] = f (p + q) * u a := by
    simp [distortedValue, Fin.sum_univ_two, hu]
  refine ⟨h1, h2, fun ha => ?_⟩
  rw [h1, h2, mul_left_inj' ha]
  exact eq_comm

/-- **Continuity and monotonicity fail** (Gilboa, p. 222). Let `u 0 = 0`, `u a > 0` and `u` be
continuous at `a`. The prospect `(a + ε, p; a, q; 0, 1 - p - q)` with `ε ≠ 0` needs no editing. As
`ε → 0` its value tends to `[f p + f q] u a`, and not to the value `f (p + q) u a` of the edited
prospect with `ε = 0`. If `f (p + q) > f p + f q`, then for small `ε > 0` the better prospect has
the lower value; if `f (p + q) < f p + f q`, then for small `ε < 0` the worse one has the higher
value. -/
theorem claim_17_3_discontinuity (f : ℝ → ℝ) {u : ℝ → ℝ} (hu : u 0 = 0) {a : ℝ} (ha : 0 < u a)
    (hc : ContinuousAt u a) (p q : ℝ) :
    Tendsto (fun e => distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q]) (𝓝 0)
      (𝓝 ((f p + f q) * u a)) ∧
    (f p + f q < f (p + q) → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q] <
        distortedValue f u ![a, 0] ![p + q, 1 - p - q]) ∧
    (f (p + q) < f p + f q → ∀ᶠ e in 𝓝[<] (0 : ℝ),
      distortedValue f u ![a, 0] ![p + q, 1 - p - q] <
        distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q]) := by
  have h1 : ∀ e, distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q] =
      f p * u (a + e) + f q * u a := fun e => by
    simp [distortedValue, Fin.sum_univ_three, hu]
  have h2 := (claim_17_3_representations f hu a p q).2.1
  have h3 : Tendsto (fun e => a + e) (𝓝 0) (𝓝 a) := by
    have : Continuous fun e : ℝ => a + e := by fun_prop
    simpa using this.tendsto 0
  have h4 : Tendsto (fun e => distortedValue f u ![a + e, a, 0] ![p, q, 1 - p - q]) (𝓝 0)
      (𝓝 ((f p + f q) * u a)) := by
    simp only [h1, add_mul]
    exact ((hc.tendsto.comp h3).const_mul (f p)).add tendsto_const_nhds
  refine ⟨h4, fun h => ?_, fun h => ?_⟩
  · rw [h2]
    exact nhdsWithin_le_nhds (h4.eventually (gt_mem_nhds (mul_lt_mul_of_pos_right h ha)))
  · rw [h2]
    exact nhdsWithin_le_nhds (h4.eventually (lt_mem_nhds (mul_lt_mul_of_pos_right h ha)))

/-- **Points of continuity** (Gilboa, p. 222): a non-decreasing `u` has at most countably many
points of discontinuity, so there are points of continuity above and arbitrarily close to any `a`,
and `u > 0` there if `u a > 0`. -/
theorem claim_17_3_continuity_points {u : ℝ → ℝ} (hu : Monotone u) :
    {x | ¬ ContinuousAt u x}.Countable ∧
    ∀ a b : ℝ, a < b → 0 < u a → ∃ x ∈ Set.Ioo a b, ContinuousAt u x ∧ 0 < u x := by
  have h1 := hu.countable_not_continuousAt
  refine ⟨h1, fun a b hab ha => ?_⟩
  by_contra hn
  push Not at hn
  have h2 : Set.Ioo a b ⊆ {x | ¬ ContinuousAt u x} := fun x hx hc =>
    not_lt.2 (hn x hx hc) (ha.trans_le (hu hx.1.le))
  exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab) (h1.mono h2)

/-! ### The certainty effect and Allais's paradox -/

/-- **The certainty effect violates expected utility** (Gilboa, p. 221, footnote 117): no numbers
`u 0`, `u 3000`, `u 4000` make 3,000 for sure better than 4,000 with probability `.8`, and 4,000
with probability `.2` better than 3,000 with probability `.25`. -/
theorem footnote_117_expected_utility (u : ℝ → ℝ) :
    ¬ (∑ i, ![0.8, 0.2] i * u (![4000, 0] i) < u 3000 ∧
      ∑ i, ![0.25, 0.75] i * u (![3000, 0] i) < ∑ i, ![0.2, 0.8] i * u (![4000, 0] i)) := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rintro ⟨h1, h2⟩
  norm_num at h1 h2
  linarith

/-- Allais's choices violate expected utility: 1 million for sure better than (5 million, `.1`;
1 million, `.89`; 0, `.01`), and (5 million, `.1`) better than (1 million, `.11`). -/
theorem claim_17_3_allais_expected_utility (u : ℝ → ℝ) :
    ¬ (∑ i, ![0.1, 0.89, 0.01] i * u (![5000000, 1000000, 0] i) < u 1000000 ∧
      ∑ i, ![0.11, 0.89] i * u (![1000000, 0] i) <
        ∑ i, ![0.1, 0.9] i * u (![5000000, 0] i)) := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rintro ⟨h1, h2⟩
  norm_num at h1 h2
  linarith

/-- A distortion that is above the diagonal for small probabilities and below it for large ones:
`1/20 + 3/4 p` for `0 < p < 1`. -/
noncomputable def inverseS (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if 1 ≤ p then 1 else 1 / 20 + 3 / 4 * p

/-- A utility with value `0` at `0`, `1` at `a` and `1.3` at `b`, linear between these points. -/
noncomputable def kinkedUtility (a b x : ℝ) : ℝ :=
  if x ≤ a then x / a else 1 + 3 / 10 * ((x - a) / (b - a))

theorem inverseS_isDistortion : IsDistortion inverseS := by
  refine ⟨fun p hp q hq hpq => ?_, by simp [inverseS], by norm_num [inverseS]⟩
  have h1 := hp.1
  have h2 := hq.2
  unfold inverseS
  split_ifs <;> linarith

/-- The shape of the distortion found in the data (Gilboa, p. 220): above the 45 degree line for
small probabilities, below it for large ones. -/
theorem inverseS_shape : (∀ p, 0 < p → p < 1 / 5 → p < inverseS p) ∧
    ∀ p, 1 / 5 < p → p < 1 → inverseS p < p := by
  constructor
  · intro p h0 h1
    simp only [inverseS, not_le.2 h0, not_le.2 (h1.trans (by norm_num : (1 / 5 : ℝ) < 1)),
      ↓reduceIte]
    linarith
  · intro p h0 h1
    simp only [inverseS, not_le.2 ((by norm_num : (0 : ℝ) < 1 / 5).trans h0), not_le.2 h1,
      ↓reduceIte]
    linarith

theorem kinkedUtility_monotone {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Monotone (kinkedUtility a b) := by
  intro x y hxy
  have hd := sub_pos.2 hab
  unfold kinkedUtility
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hxy ha.le
  · have h3 : x / a ≤ 1 := (div_le_one ha).2 h1
    have h4 : 0 ≤ (y - a) / (b - a) := div_nonneg (by linarith [not_le.1 h2]) hd.le
    linarith
  · exact absurd (hxy.trans h2) h1
  · have h3 : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    linarith

/-- **Formula (24) allows the certainty effect and Allais's paradox** (Gilboa, p. 221): the
distortion `inverseS`, which overweights small and underweights large probabilities, gives the
observed choices of both examples with a non-decreasing utility that vanishes at `0`. -/
theorem claim_17_3_explains : IsDistortion inverseS ∧
    (∃ u : ℝ → ℝ, Monotone u ∧ u 0 = 0 ∧
      distortedValue inverseS u ![4000, 0] ![0.8, 0.2] <
        distortedValue inverseS u ![3000] ![1] ∧
      distortedValue inverseS u ![3000, 0] ![0.25, 0.75] <
        distortedValue inverseS u ![4000, 0] ![0.2, 0.8]) ∧
    ∃ u : ℝ → ℝ, Monotone u ∧ u 0 = 0 ∧
      distortedValue inverseS u ![5000000, 1000000, 0] ![0.1, 0.89, 0.01] <
        distortedValue inverseS u ![1000000] ![1] ∧
      distortedValue inverseS u ![1000000, 0] ![0.11, 0.89] <
        distortedValue inverseS u ![5000000, 0] ![0.1, 0.9] := by
  refine ⟨inverseS_isDistortion, ⟨kinkedUtility 3000 4000,
    kinkedUtility_monotone (by norm_num) (by norm_num), by norm_num [kinkedUtility], ?_, ?_⟩,
    ⟨kinkedUtility 1000000 5000000, kinkedUtility_monotone (by norm_num) (by norm_num),
      by norm_num [kinkedUtility], ?_, ?_⟩⟩ <;>
  norm_num [distortedValue, Fin.sum_univ_two, Fin.sum_univ_three, inverseS, kinkedUtility]

end Gilboa.ChoquetUtility

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Rank-dependent utility

Gilboa, *Theory of Decision under Uncertainty*, Section 17.4 (pp. 222-224).

For a lottery `(x₁, p₁; ...; xₙ, pₙ)` with `x₁ ≥ ... ≥ xₙ`, rank-dependent utility applies the
distortion `f` to the decumulative probabilities `p₁ + ... + pᵢ` (`rankDependentValue`).

* The second form of `U` and `V` on p. 223 uses the convention `xₙ₊₁ = 0`. It needs `u 0 = 0`,
  which the text assumes on p. 221 but not here; otherwise the two sides differ by `u 0`.
* `V` is an expected utility with the probability vector `decisionWeight f p`, which depends on
  the outcomes only through their ranking.
* If `μ` is the underlying probability on a state space, `V` is the Choquet integral of `u` for the
  capacity `f ∘ μ`. Hence `V` does not depend on the representation of the lottery, and it is
  continuous and respects first order stochastic dominance.
* Some capacities are not of the form `f ∘ μ`.
-/

namespace Gilboa.ChoquetUtility

open Topkis.ConvexGames

/-- The decumulative probability `p₁ + ... + pₖ` (Gilboa, p. 223). -/
def cumulative {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin n => (i : ℕ) < k, p i

theorem cumulative_zero {n : ℕ} (p : Fin n → ℝ) : cumulative p 0 = 0 := by simp [cumulative]

theorem cumulative_top {n : ℕ} (p : Fin n → ℝ) : cumulative p n = ∑ i, p i := by
  simp [cumulative]

theorem cumulative_succ {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    cumulative p (i + 1) = cumulative p i + p i := by
  have e : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert i (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cumulative, e, Finset.sum_insert (by simp), add_comm]
  rfl

theorem cumulative_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) : Monotone (cumulative p) :=
  fun _ _ hkl => Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans_le hkl) fun i _ _ => hp i

theorem cumulative_mem_Icc {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVector p) (k : ℕ) :
    cumulative p k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun i _ => hp.nonneg i, hp.total ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hp.nonneg i⟩

/-- **Rank-dependent utility** (Gilboa, p. 223): `∑ᵢ f(p₁ + ... + pᵢ) [u(xᵢ) - u(xᵢ₊₁)]` with the
convention `xₙ₊₁ = 0`. The outcomes are listed in non-increasing order. -/
def rankDependentValue {n : ℕ} (f u : ℝ → ℝ) (x p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, f (cumulative p (i + 1)) * (u (x i) - u (nextValue x i))

/-- The weight `qᵢ = f(p₁ + ... + pᵢ) - f(p₁ + ... + pᵢ₋₁)` (Gilboa, p. 223). -/
def decisionWeight {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  f (cumulative p (i + 1)) - f (cumulative p i)

/-- **The second form of `V`** (Gilboa, p. 223): `V = ∑ᵢ [f(p₁ + ... + pᵢ) - f(p₁ + ... + pᵢ₋₁)]
u(xᵢ)`. The condition `u 0 = 0` is needed because of the convention `xₙ₊₁ = 0`. -/
theorem claim_17_4_weights {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : u 0 = 0) {n : ℕ}
    (x p : Fin n → ℝ) :
    rankDependentValue f u x p = ∑ i, decisionWeight f p i * u (x i) := by
  have h1 := sum_by_parts (fun i => u (x i)) (W := fun k => f (cumulative p k))
    (by rw [cumulative_zero, hf])
  have h2 : ∀ i, u (nextValue x i) = nextValue (fun i => u (x i)) i := fun i => by
    unfold nextValue
    split_ifs
    · rfl
    · exact hu
  rw [rankDependentValue]
  simp only [h2]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, h1]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Expected utility by decumulative probabilities** (Gilboa, p. 223):
`∑ᵢ pᵢ u(xᵢ) = ∑ᵢ (p₁ + ... + pᵢ) [u(xᵢ) - u(xᵢ₊₁)]` with `xₙ₊₁ = 0`, if `u 0 = 0`. -/
theorem claim_17_4_expected_utility {u : ℝ → ℝ} (hu : u 0 = 0) {n : ℕ} (x p : Fin n → ℝ) :
    ∑ i, p i * u (x i) =
      ∑ i : Fin n, cumulative p (i + 1) * (u (x i) - u (nextValue x i)) := by
  have h := claim_17_4_weights (f := id) rfl hu x p
  simp only [rankDependentValue, decisionWeight, id_eq, cumulative_succ, add_sub_cancel_left] at h
  simp only [cumulative_succ]
  exact h.symm

/-- Without `u 0 = 0` the two sides differ by `(∑ᵢ pᵢ) u 0`. -/
theorem claim_17_4_expected_utility_general (u : ℝ → ℝ) {n : ℕ} (x p : Fin n → ℝ) :
    ∑ i, p i * u (x i) =
      ∑ i : Fin n, cumulative p (i + 1) * (u (x i) - u (nextValue x i)) + (∑ i, p i) * u 0 := by
  have h := claim_17_4_expected_utility (u := fun y => u y - u 0) (sub_self _) x p
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h ⊢
  linarith

/-- **The formula of p. 223 is false without `u 0 = 0`**: for a sure outcome `1` and `u = 1` the
expected utility is `1`, but the sum over decumulative probabilities is `0`. The same example with
`f p = p` refutes the second form of `V`. -/
theorem claim_17_4_expected_utility_printed_false : ∃ (u : ℝ → ℝ) (x p : Fin 1 → ℝ),
    Monotone u ∧ IsProbVector p ∧ Antitone x ∧ (∀ i, 0 ≤ x i) ∧
    ∑ i, p i * u (x i) ≠
      ∑ i : Fin 1, cumulative p (i + 1) * (u (x i) - u (nextValue x i)) ∧
    rankDependentValue id u x p ≠ ∑ i, decisionWeight id p i * u (x i) := by
  have h1 : cumulative (fun _ : Fin 1 => (1 : ℝ)) 1 = 1 := by
    rw [cumulative_top]
    simp
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ _ => le_rfl, ⟨fun _ => zero_le_one, by simp⟩,
    fun _ _ _ => le_rfl, fun _ => zero_le_one, by simp, ?_⟩
  simp [rankDependentValue, decisionWeight, h1, cumulative_zero]

/-- **The weights are a probability vector** (Gilboa, p. 223). -/
theorem claim_17_4_weights_prob {f : ℝ → ℝ} (hf : IsDistortion f) {n : ℕ} {p : Fin n → ℝ}
    (hp : IsProbVector p) : IsProbVector (decisionWeight f p) := by
  refine ⟨fun i => sub_nonneg.2 (hf.mono (cumulative_mem_Icc hp _) (cumulative_mem_Icc hp _)
    (cumulative_mono hp.nonneg (Nat.le_succ _))), ?_⟩
  simp only [decisionWeight]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (cumulative p (i + 1)) - f (cumulative p i)) n,
    Finset.sum_range_sub (fun i => f (cumulative p i)), cumulative_top, cumulative_zero, hp.total,
    hf.one, hf.zero, sub_zero]

/-! ### Rank-dependent utility as a Choquet integral -/

variable {S : Type*} [Fintype S]

/-- The capacity `f ∘ μ` (Gilboa, p. 224). -/
def distortedSet (f : ℝ → ℝ) (μ : S → ℝ) (A : Finset S) : ℝ := f (probSet μ A)

theorem distortedSet_isCapacity {f : ℝ → ℝ} (hf : IsDistortion f) {μ : S → ℝ}
    (hμ : IsProbVector μ) : IsCapacity (distortedSet f μ) :=
  ⟨by rw [distortedSet, hμ.isCapacity.empty, hf.zero], fun A B hAB =>
    hf.mono (hμ.isCapacity.mem_Icc A) (hμ.isCapacity.mem_Icc B) (hμ.isCapacity.mono A B hAB),
    by rw [distortedSet, hμ.isCapacity.univ, hf.one]⟩

omit [Fintype S] in
/-- The probability of the first events is the decumulative probability. -/
theorem probSet_firstEvents [DecidableEq S] (μ : S → ℝ) {n : ℕ} {E : Fin n → Finset S}
    (hE : ∀ i j, i ≠ j → Disjoint (E i) (E j)) (k : ℕ) :
    probSet μ (firstEvents E k) = cumulative (fun i => probSet μ (E i)) k :=
  Finset.sum_biUnion fun i _ j _ hij => hE i j hij

/-- **Rank-dependent utility is Choquet expected utility** (Gilboa, p. 224): let `μ` be the
probability on the states and let the random variable `Y = (x₁, E₁; ...; xₙ, Eₙ)` have the
distribution `(x₁, p₁; ...; xₙ, pₙ)`, that is `pᵢ = μ(Eᵢ)`. For `v = f ∘ μ` and non-decreasing `u`
with `u 0 = 0`, `∫ u(Y) dv` is the rank-dependent utility defined by `f`. -/
theorem claim_17_4_choquet {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : Monotone u)
    (hu0 : u 0 = 0) (μ : S → ℝ) {Y : S → ℝ} {n : ℕ} {x : Fin n → ℝ} {E : Fin n → Finset S}
    (h : IsRepresentation x E Y) (hx : Antitone x) :
    choquet (distortedSet f μ) (fun s => u (Y s)) =
      rankDependentValue f u x fun i => probSet μ (E i) := by
  classical
  have h1 : IsRepresentation (fun i => u (x i)) E fun s => u (Y s) :=
    ⟨h.disjoint, h.cover, fun j s hs => by rw [h.value j s hs]⟩
  have h0 : distortedSet f μ ∅ = 0 := by simp [distortedSet, probSet, hf]
  rw [claim_16_3_increments h0 h1 fun i j hij => hu (hx hij), claim_17_4_weights hf hu0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [decisionWeight, distortedSet, distortedSet, probSet_firstEvents μ h.disjoint,
    probSet_firstEvents μ h.disjoint, mul_comm]

/-- Every lottery in decreasing order has the rank-dependent utility of a Choquet integral, on the
states `1, ..., n` with the probabilities `pᵢ` (Gilboa, p. 224). -/
theorem claim_17_4_choquet_canonical {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : Monotone u)
    (hu0 : u 0 = 0) {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x) (p : Fin n → ℝ) :
    choquet (distortedSet f p) (fun i => u (x i)) = rankDependentValue f u x p := by
  have h : IsRepresentation x (fun i => ({i} : Finset (Fin n))) x :=
    ⟨fun i j hij => Finset.disjoint_singleton.2 hij, fun i => ⟨i, Finset.mem_singleton_self i⟩,
      fun j s hs => by rw [Finset.mem_singleton.1 hs]⟩
  rw [claim_17_4_choquet hf hu hu0 p h hx]
  simp [probSet]

omit [Fintype S] in
/-- **No ambiguity** (Gilboa, pp. 221-224): two ways to write the same random variable, for
instance with equal outcomes merged or split, have the same rank-dependent utility. -/
theorem claim_17_4_representations [Finite S] {f u : ℝ → ℝ} (hf : f 0 = 0) (hu : Monotone u)
    (hu0 : u 0 = 0) (μ : S → ℝ) {Y : S → ℝ} {n m : ℕ} {x : Fin n → ℝ} {E : Fin n → Finset S}
    {y : Fin m → ℝ} {F : Fin m → Finset S} (h : IsRepresentation x E Y) (hx : Antitone x)
    (h' : IsRepresentation y F Y) (hy : Antitone y) :
    rankDependentValue f u x (fun i => probSet μ (E i)) =
      rankDependentValue f u y fun i => probSet μ (F i) := by
  have := Fintype.ofFinite S
  rw [← claim_17_4_choquet hf hu hu0 μ h hx, ← claim_17_4_choquet hf hu hu0 μ h' hy]

/-- The prospect of p. 221 in its two forms: both have the value `f (p + q) u(a)`. -/
theorem claim_17_4_merged {f u : ℝ → ℝ} (hf : f 0 = 0) (hu0 : u 0 = 0) (a p q : ℝ) :
    rankDependentValue f u ![a, a, 0] ![p, q, 1 - p - q] = f (p + q) * u a ∧
    rankDependentValue f u ![a, 0] ![p + q, 1 - p - q] = f (p + q) * u a := by
  constructor
  · rw [claim_17_4_weights hf hu0, Fin.sum_univ_three]
    have h0 : cumulative ![p, q, 1 - p - q] 1 = p := by
      have := cumulative_succ ![p, q, 1 - p - q] 0
      rw [Fin.val_zero, cumulative_zero, zero_add, zero_add] at this
      exact this
    have h1 : cumulative ![p, q, 1 - p - q] 2 = p + q := by
      have := cumulative_succ ![p, q, 1 - p - q] 1
      rw [Fin.val_one, h0] at this
      exact this
    simp only [decisionWeight, Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, h0, h1,
      cumulative_zero, hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hu0]
    ring
  · rw [claim_17_4_weights hf hu0, Fin.sum_univ_two]
    have h0 : cumulative ![p + q, 1 - p - q] 1 = p + q := by
      have := cumulative_succ ![p + q, 1 - p - q] 0
      rw [Fin.val_zero, cumulative_zero, zero_add, zero_add] at this
      exact this
    simp only [decisionWeight, Fin.val_zero, zero_add, h0, cumulative_zero, hf,
      Matrix.cons_val_zero, Matrix.cons_val_one, hu0]
    ring

/-- **Continuity** (Gilboa, p. 222): the rank-dependent utility of a random variable is continuous
in the outcomes, for a continuous utility. -/
theorem claim_17_4_continuous {f u : ℝ → ℝ} (hf : IsDistortion f) (hu : Continuous u) {μ : S → ℝ}
    (hμ : IsProbVector μ) :
    Continuous fun Y : S → ℝ => choquet (distortedSet f μ) fun s => u (Y s) :=
  (claim_16_3_continuous (distortedSet_isCapacity hf hμ)).comp
    (continuous_pi fun s => hu.comp (continuous_apply s))

/-- **First order stochastic dominance** (Gilboa, p. 222 and footnote 118): if `Y` gives at least
every level `t` with weakly higher probability than `Z`, then its rank-dependent utility is weakly
higher. The two random variables may live on different state spaces. -/
theorem claim_17_4_dominance {T : Type*} [Fintype T] {f u : ℝ → ℝ} (hf : IsDistortion f)
    (hu : Monotone u) {μ : S → ℝ} {ν : T → ℝ} (hμ : IsProbVector μ) (hν : IsProbVector ν)
    {Y : S → ℝ} {Z : T → ℝ} (h : ∀ t, probSet ν (upperLevel Z t) ≤ probSet μ (upperLevel Y t)) :
    choquet (distortedSet f ν) (fun s => u (Z s)) ≤
      choquet (distortedSet f μ) fun s => u (Y s) := by
  classical
  have cμ := distortedSet_isCapacity hf hμ
  have cν := distortedSet_isCapacity hf hν
  -- the events `{u(Y) ≥ t}` are events `{Y ≥ c}`
  have key : ∀ t, distortedSet f ν (upperLevel (fun s => u (Z s)) t) ≤
      distortedSet f μ (upperLevel (fun s => u (Y s)) t) := by
    intro t
    let V : Finset ℝ :=
      (Finset.univ.image Y ∪ Finset.univ.image Z).filter fun r => t ≤ u r
    by_cases hV : V.Nonempty
    · have hmin := V.min'_mem hV
      have e1 : upperLevel (fun s => u (Y s)) t = upperLevel Y (V.min' hV) := by
        ext s
        rw [mem_upperLevel, mem_upperLevel]
        exact ⟨fun hs => V.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ s)), hs⟩),
          fun hs => (Finset.mem_filter.1 hmin).2.trans (hu hs)⟩
      have e2 : upperLevel (fun s => u (Z s)) t = upperLevel Z (V.min' hV) := by
        ext s
        rw [mem_upperLevel, mem_upperLevel]
        exact ⟨fun hs => V.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ s)), hs⟩),
          fun hs => (Finset.mem_filter.1 hmin).2.trans (hu hs)⟩
      rw [e1, e2]
      exact hf.mono (hν.isCapacity.mem_Icc _) (hμ.isCapacity.mem_Icc _) (h _)
    · have e2 : upperLevel (fun s => u (Z s)) t = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun s hs => hV ⟨Z s, Finset.mem_filter.2
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)),
            (mem_upperLevel (f := fun s => u (Z s))).1 hs⟩⟩
      rw [e2, cν.empty]
      exact (cμ.mem_Icc _).1
  obtain ⟨m, M, hmM, hY, hZ⟩ := exists_bounds (fun s => u (Y s)) fun s => u (Z s)
  rw [choquet_eq_integral cν.empty (fun s => (hZ s).1) fun s => (hZ s).2,
    choquet_eq_integral cμ.empty (fun s => (hY s).1) fun s => (hY s).2, cν.univ, cμ.univ,
    add_le_add_iff_left]
  exact intervalIntegral.integral_mono_on hmM
    (claim_16_2_level_antitone cν.mono _).intervalIntegrable
    (claim_16_2_level_antitone cμ.mono _).intervalIntegrable fun t _ => key t

/-- **The weights depend on the outcomes only through their ranking** (Gilboa, p. 224): two random
variables that are ranked in the same way have a common probability vector `q` on the states. -/
theorem claim_17_4_rank_only {f u : ℝ → ℝ} (hf : IsDistortion f) (hu : Monotone u) {μ : S → ℝ}
    (hμ : IsProbVector μ) {Y Z : S → ℝ} (h : Comonotonic Y Z) :
    ∃ q : S → ℝ, IsProbVector q ∧
      choquet (distortedSet f μ) (fun s => u (Y s)) = ∑ s, q s * u (Y s) ∧
      choquet (distortedSet f μ) (fun s => u (Z s)) = ∑ s, q s * u (Z s) := by
  have hc := distortedSet_isCapacity hf hμ
  obtain ⟨π, hY, hZ⟩ := claim_16_3_common_perm.2 h
  exact ⟨greedy (distortedSet f μ) π, (claim_16_3_perm_prob hc π).1,
    choquet_eq_greedy hc.empty fun i j hij => hu (hY hij),
    choquet_eq_greedy hc.empty fun i j hij => hu (hZ hij)⟩

/-- **Different rankings give different weights** (Gilboa, p. 224): for `f p = p²` and two equally
likely states no vector `q` gives the rank-dependent utility of all random variables. -/
theorem claim_17_4_rank_dependence :
    IsDistortion (fun p => p ^ 2) ∧ IsProbVector (fun _ : Fin 2 => (1 / 2 : ℝ)) ∧
    ¬ ∃ q : Fin 2 → ℝ, ∀ Y : Fin 2 → ℝ,
      choquet (distortedSet (fun p => p ^ 2) fun _ => 1 / 2) Y = ∑ s, q s * Y s := by
  have h0 : distortedSet (fun p => p ^ 2) (fun _ : Fin 2 => (1 / 2 : ℝ)) ∅ = 0 := by
    simp [distortedSet, probSet]
  refine ⟨⟨fun a ha b _ hab => pow_le_pow_left₀ ha.1 hab 2, by norm_num, by norm_num⟩,
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, fun h => ?_⟩
  have h1 := (claim_16_3_perm_dependence h0).1 h {0} {1} (by decide)
  have h2 : (({0} : Finset (Fin 2)) ∪ {1}) = Finset.univ := by decide
  rw [h2] at h1
  norm_num [distortedSet, probSet, Fin.sum_univ_two] at h1

/-- **Rank-dependent utility is a special case** (Gilboa, p. 224): there is a capacity that is not
`f ∘ μ` for any probability `μ` and non-decreasing `f`; `urnCapacity` violates cancellation. -/
theorem claim_17_4_special_case : IsCapacity urnCapacity ∧
    ¬ ∃ (f : ℝ → ℝ) (μ : Fin 3 → ℝ), IsDistortion f ∧ IsProbVector μ ∧
      urnCapacity = distortedSet f μ := by
  obtain ⟨h, h1, h2, -⟩ := claim_16_1_cancellation_fails
  refine ⟨h, fun ⟨f, μ, hf, hμ, he⟩ => ?_⟩
  have hc := hμ.isCapacity
  rw [he] at h1 h2
  have h3 : probSet μ {1} < probSet μ {0} := by
    by_contra hn
    exact not_le.2 h1 (hf.mono (hc.mem_Icc _) (hc.mem_Icc _) (not_lt.1 hn))
  have h4 : probSet μ ({0} ∪ {2}) < probSet μ ({1} ∪ {2}) := by
    by_contra hn
    exact not_le.2 h2 (hf.mono (hc.mem_Icc _) (hc.mem_Icc _) (not_lt.1 hn))
  rw [probSet_additive μ _ _ (by decide), probSet_additive μ _ _ (by decide)] at h4
  linarith

end Gilboa.ChoquetUtility

set_option linter.style.longLine false
#print axioms Gilboa.ChoquetUtility.IsCapacity
#print axioms Gilboa.ChoquetUtility.IsCapacity.mk
#print axioms Gilboa.ChoquetUtility.IsCapacity.empty
#print axioms Gilboa.ChoquetUtility.IsCapacity.mono
#print axioms Gilboa.ChoquetUtility.IsCapacity.univ
#print axioms Gilboa.ChoquetUtility.IsAdditiveSet
#print axioms Gilboa.ChoquetUtility.IsProbVector
#print axioms Gilboa.ChoquetUtility.IsProbVector.mk
#print axioms Gilboa.ChoquetUtility.IsProbVector.nonneg
#print axioms Gilboa.ChoquetUtility.IsProbVector.total
#print axioms Gilboa.ChoquetUtility.probSet
#print axioms Gilboa.ChoquetUtility.IsCapacity.mem_Icc
#print axioms Gilboa.ChoquetUtility.IsCapacity.nonempty
#print axioms Gilboa.ChoquetUtility.probSet_additive
#print axioms Gilboa.ChoquetUtility.IsProbVector.isCapacity
#print axioms Gilboa.ChoquetUtility.IsAdditiveSet.eq_probSet
#print axioms Gilboa.ChoquetUtility.additive_capacity_iff
#print axioms Gilboa.ChoquetUtility.probSet_injective
#print axioms Gilboa.ChoquetUtility.coinCapacity
#print axioms Gilboa.ChoquetUtility.claim_16_1_unknown_coin
#print axioms Gilboa.ChoquetUtility.footnote_111
#print axioms Gilboa.ChoquetUtility.upperLevel
#print axioms Gilboa.ChoquetUtility.mem_upperLevel
#print axioms Gilboa.ChoquetUtility.IsDecreasingPerm
#print axioms Gilboa.ChoquetUtility.exists_decreasingPerm
#print axioms Gilboa.ChoquetUtility.choquet
#print axioms Gilboa.ChoquetUtility.step_intervalIntegrable
#print axioms Gilboa.ChoquetUtility.integral_step
#print axioms Gilboa.ChoquetUtility.sum_mul_eq_integral
#print axioms Gilboa.ChoquetUtility.exists_bounds
#print axioms Gilboa.ChoquetUtility.greedy_upperLevel
#print axioms Gilboa.ChoquetUtility.sum_eq_of_upperLevel
#print axioms Gilboa.ChoquetUtility.choquet_eq_sum
#print axioms Gilboa.ChoquetUtility.choquet_eq_greedy
#print axioms Gilboa.ChoquetUtility.choquet_eq_integral
#print axioms Gilboa.ChoquetUtility.claim_16_2_level_antitone
#print axioms Gilboa.ChoquetUtility.claim_16_3_monotone
#print axioms Gilboa.ChoquetUtility.claim_16_2_shift
#print axioms Gilboa.ChoquetUtility.claim_16_3_homogeneous
#print axioms Gilboa.ChoquetUtility.choquet_const
#print axioms Gilboa.ChoquetUtility.choquet_affine
#print axioms Gilboa.ChoquetUtility.choquet_lipschitz
#print axioms Gilboa.ChoquetUtility.claim_16_3_continuous
#print axioms Gilboa.ChoquetUtility.choquet_indicator
#print axioms Gilboa.ChoquetUtility.choquet_bet
#print axioms Gilboa.ChoquetUtility.IsRepresentation
#print axioms Gilboa.ChoquetUtility.IsRepresentation.mk
#print axioms Gilboa.ChoquetUtility.IsRepresentation.disjoint
#print axioms Gilboa.ChoquetUtility.IsRepresentation.cover
#print axioms Gilboa.ChoquetUtility.IsRepresentation.value
#print axioms Gilboa.ChoquetUtility.firstEvents
#print axioms Gilboa.ChoquetUtility.mem_firstEvents
#print axioms Gilboa.ChoquetUtility.firstEvents_zero
#print axioms Gilboa.ChoquetUtility.firstEvents_succ
#print axioms Gilboa.ChoquetUtility.exists_initial_segment
#print axioms Gilboa.ChoquetUtility.increments_upperLevel
#print axioms Gilboa.ChoquetUtility.claim_16_3_increments
#print axioms Gilboa.ChoquetUtility.nextValue
#print axioms Gilboa.ChoquetUtility.sum_by_parts
#print axioms Gilboa.ChoquetUtility.equation_23
#print axioms Gilboa.ChoquetUtility.exists_representation
#print axioms Gilboa.ChoquetUtility.claim_16_2_layer
#print axioms Gilboa.ChoquetUtility.claim_16_2_layer_integrable
#print axioms Gilboa.ChoquetUtility.claim_16_2_negative
#print axioms Gilboa.ChoquetUtility.choquet_probSet
#print axioms Gilboa.ChoquetUtility.riemannSum
#print axioms Gilboa.ChoquetUtility.claim_16_2_additive
#print axioms Gilboa.ChoquetUtility.riemannMax
#print axioms Gilboa.ChoquetUtility.riemannMax_eq
#print axioms Gilboa.ChoquetUtility.bump
#print axioms Gilboa.ChoquetUtility.bumpEvents
#print axioms Gilboa.ChoquetUtility.bump_representation
#print axioms Gilboa.ChoquetUtility.bump_zero_representation
#print axioms Gilboa.ChoquetUtility.claim_16_1_ambiguity
#print axioms Gilboa.ChoquetUtility.riemannMax_bump
#print axioms Gilboa.ChoquetUtility.riemannMax_bump_zero
#print axioms Gilboa.ChoquetUtility.bump_continuous
#print axioms Gilboa.ChoquetUtility.claim_16_1_discontinuity
#print axioms Gilboa.ChoquetUtility.claim_16_1_monotonicity_violated
#print axioms Gilboa.ChoquetUtility.claim_16_2_water
#print axioms Gilboa.ChoquetUtility.claim_16_2_water_neg
#print axioms Gilboa.ChoquetUtility.claim_16_2_water_continuous
#print axioms Gilboa.ChoquetUtility.Comonotonic
#print axioms Gilboa.ChoquetUtility.comonotonic_iff
#print axioms Gilboa.ChoquetUtility.comonotonic_iff_monovary
#print axioms Gilboa.ChoquetUtility.Comonotonic.symm
#print axioms Gilboa.ChoquetUtility.comonotonic_const
#print axioms Gilboa.ChoquetUtility.Comonotonic.affine
#print axioms Gilboa.ChoquetUtility.claim_16_3_common_perm
#print axioms Gilboa.ChoquetUtility.claim_16_3_perm_prob
#print axioms Gilboa.ChoquetUtility.claim_16_3_perm_prob_unique
#print axioms Gilboa.ChoquetUtility.claim_16_3_expectation
#print axioms Gilboa.ChoquetUtility.claim_16_4_cone
#print axioms Gilboa.ChoquetUtility.claim_16_4_cone_comonotonic
#print axioms Gilboa.ChoquetUtility.claim_16_3_comonotonic_additive
#print axioms Gilboa.ChoquetUtility.choquet_mix
#print axioms Gilboa.ChoquetUtility.claim_16_3_additive_iff
#print axioms Gilboa.ChoquetUtility.claim_16_3_perm_dependence
#print axioms Gilboa.ChoquetUtility.claim_16_3_not_additive_instance
#print axioms Gilboa.ChoquetUtility.Act
#print axioms Gilboa.ChoquetUtility.constAct
#print axioms Gilboa.ChoquetUtility.utilityOf
#print axioms Gilboa.ChoquetUtility.ActWeakOrder
#print axioms Gilboa.ChoquetUtility.ActContinuity
#print axioms Gilboa.ChoquetUtility.ActIndependence
#print axioms Gilboa.ChoquetUtility.ActMonotonicity
#print axioms Gilboa.ChoquetUtility.ActNontrivial
#print axioms Gilboa.ChoquetUtility.OutcomeNontrivial
#print axioms Gilboa.ChoquetUtility.ActComonotonic
#print axioms Gilboa.ChoquetUtility.ComonotonicIndependence
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.mk
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.weakOrder
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.continuity
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.independence
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.monotonicity
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.nontrivial
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms.mk
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms.weakOrder
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms.continuity
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms.comonotonicIndependence
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms.monotonicity
#print axioms Gilboa.ChoquetUtility.SchmeidlerAxioms.nontrivial
#print axioms Gilboa.ChoquetUtility.ActIndependence.comonotonic
#print axioms Gilboa.ChoquetUtility.AnscombeAumannAxioms.schmeidler
#print axioms Gilboa.ChoquetUtility.mix_constAct
#print axioms Gilboa.ChoquetUtility.utilityOf_mix
#print axioms Gilboa.ChoquetUtility.ActComonotonic.symm
#print axioms Gilboa.ChoquetUtility.claim_16_4_const_comonotonic
#print axioms Gilboa.ChoquetUtility.claim_16_4_constant_acts
#print axioms Gilboa.ChoquetUtility.actComonotonic_iff
#print axioms Gilboa.ChoquetUtility.ActNontrivial.nonempty
#print axioms Gilboa.ChoquetUtility.weak_of_utility_le
#print axioms Gilboa.ChoquetUtility.exists_certainty_equivalent
#print axioms Gilboa.ChoquetUtility.exists_act_functional
#print axioms Gilboa.ChoquetUtility.choquet_of_comonotonic_affine
#print axioms Gilboa.ChoquetUtility.choquetValue
#print axioms Gilboa.ChoquetUtility.IsChoquetRep
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.mk
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.capacity
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.nonconstant
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.represents
#print axioms Gilboa.ChoquetUtility.choquetValue_const
#print axioms Gilboa.ChoquetUtility.choquetValue_affine
#print axioms Gilboa.ChoquetUtility.betAct
#print axioms Gilboa.ChoquetUtility.utilityOf_betAct
#print axioms Gilboa.ChoquetUtility.choquetValue_betAct
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.const_iff
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.strict_iff
#print axioms Gilboa.ChoquetUtility.exists_better_outcome
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.weakOrder
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.monotonicity
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.outcomeNontrivial
#print axioms Gilboa.ChoquetUtility.choquetValue_mix
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.comonotonic_iff
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.comonotonicIndependence
#print axioms Gilboa.ChoquetUtility.exists_interior_weights
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.continuity
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.axioms
#print axioms Gilboa.ChoquetUtility.nonconstant_of_nontrivial
#print axioms Gilboa.ChoquetUtility.exists_capacity_of_normalized
#print axioms Gilboa.ChoquetUtility.theorem_8
#print axioms Gilboa.ChoquetUtility.theorem_8_unique
#print axioms Gilboa.ChoquetUtility.theorem_8_outcomes
#print axioms Gilboa.ChoquetUtility.claim_16_4_cone_representation
#print axioms Gilboa.ChoquetUtility.theorem_8_instance
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.mk
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.prob
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.nonconstant
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.represents
#print axioms Gilboa.ChoquetUtility.choquetValue_probSet
#print axioms Gilboa.ChoquetUtility.isAnscombeAumannRep_iff
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.choquetRep
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.independence
#print axioms Gilboa.ChoquetUtility.IsAnscombeAumannRep.axioms
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.mix_of_independence
#print axioms Gilboa.ChoquetUtility.IsChoquetRep.additive_of_independence
#print axioms Gilboa.ChoquetUtility.theorem_7
#print axioms Gilboa.ChoquetUtility.theorem_7_unique
#print axioms Gilboa.ChoquetUtility.theorem_7_outcomes
#print axioms Gilboa.ChoquetUtility.theorem_7_measure
#print axioms Gilboa.ChoquetUtility.theorem_7_instance
#print axioms Gilboa.ChoquetUtility.independence_iff_additive
#print axioms Gilboa.ChoquetUtility.kreps_axioms_iff
#print axioms Gilboa.ChoquetUtility.null_state_iff
#print axioms Gilboa.ChoquetUtility.claim_15_state_ranking
#print axioms Gilboa.ChoquetUtility.kreps_no_null_states
#print axioms Gilboa.ChoquetUtility.claim_15_state_utilities
#print axioms Gilboa.ChoquetUtility.claim_15_state_utilities_printed_false
#print axioms Gilboa.ChoquetUtility.claim_16_1_event_ranking
#print axioms Gilboa.ChoquetUtility.claim_16_1_ordinal
#print axioms Gilboa.ChoquetUtility.claim_16_1_not_unique
#print axioms Gilboa.ChoquetUtility.EventCancellation
#print axioms Gilboa.ChoquetUtility.eventCancellation_probSet
#print axioms Gilboa.ChoquetUtility.urnWeight
#print axioms Gilboa.ChoquetUtility.urnCapacity
#print axioms Gilboa.ChoquetUtility.urnCapacity_isCapacity
#print axioms Gilboa.ChoquetUtility.urnCapacity_lt_iff
#print axioms Gilboa.ChoquetUtility.claim_16_1_cancellation_fails
#print axioms Gilboa.ChoquetUtility.prizeUtility
#print axioms Gilboa.ChoquetUtility.coinBet
#print axioms Gilboa.ChoquetUtility.fairLottery
#print axioms Gilboa.ChoquetUtility.fairLottery_utility
#print axioms Gilboa.ChoquetUtility.coinBet_value
#print axioms Gilboa.ChoquetUtility.claim_16_1_known_coin
#print axioms Gilboa.ChoquetUtility.claim_16_4_hedging
#print axioms Gilboa.ChoquetUtility.schmeidler_not_anscombeAumann
#print axioms Gilboa.ChoquetUtility.claim_17_2_same_options
#print axioms Gilboa.ChoquetUtility.IsDistortion
#print axioms Gilboa.ChoquetUtility.IsDistortion.mk
#print axioms Gilboa.ChoquetUtility.IsDistortion.mono
#print axioms Gilboa.ChoquetUtility.IsDistortion.zero
#print axioms Gilboa.ChoquetUtility.IsDistortion.one
#print axioms Gilboa.ChoquetUtility.IsDistortion.mem_Icc
#print axioms Gilboa.ChoquetUtility.distortedValue
#print axioms Gilboa.ChoquetUtility.IsAdditiveDistortion
#print axioms Gilboa.ChoquetUtility.claim_17_3_additive
#print axioms Gilboa.ChoquetUtility.claim_17_3_additive_expected
#print axioms Gilboa.ChoquetUtility.claim_17_3_representations
#print axioms Gilboa.ChoquetUtility.claim_17_3_discontinuity
#print axioms Gilboa.ChoquetUtility.claim_17_3_continuity_points
#print axioms Gilboa.ChoquetUtility.footnote_117_expected_utility
#print axioms Gilboa.ChoquetUtility.claim_17_3_allais_expected_utility
#print axioms Gilboa.ChoquetUtility.inverseS
#print axioms Gilboa.ChoquetUtility.kinkedUtility
#print axioms Gilboa.ChoquetUtility.inverseS_isDistortion
#print axioms Gilboa.ChoquetUtility.inverseS_shape
#print axioms Gilboa.ChoquetUtility.kinkedUtility_monotone
#print axioms Gilboa.ChoquetUtility.claim_17_3_explains
#print axioms Gilboa.ChoquetUtility.cumulative
#print axioms Gilboa.ChoquetUtility.cumulative_zero
#print axioms Gilboa.ChoquetUtility.cumulative_top
#print axioms Gilboa.ChoquetUtility.cumulative_succ
#print axioms Gilboa.ChoquetUtility.cumulative_mono
#print axioms Gilboa.ChoquetUtility.cumulative_mem_Icc
#print axioms Gilboa.ChoquetUtility.rankDependentValue
#print axioms Gilboa.ChoquetUtility.decisionWeight
#print axioms Gilboa.ChoquetUtility.claim_17_4_weights
#print axioms Gilboa.ChoquetUtility.claim_17_4_expected_utility
#print axioms Gilboa.ChoquetUtility.claim_17_4_expected_utility_general
#print axioms Gilboa.ChoquetUtility.claim_17_4_expected_utility_printed_false
#print axioms Gilboa.ChoquetUtility.claim_17_4_weights_prob
#print axioms Gilboa.ChoquetUtility.distortedSet
#print axioms Gilboa.ChoquetUtility.distortedSet_isCapacity
#print axioms Gilboa.ChoquetUtility.probSet_firstEvents
#print axioms Gilboa.ChoquetUtility.claim_17_4_choquet
#print axioms Gilboa.ChoquetUtility.claim_17_4_choquet_canonical
#print axioms Gilboa.ChoquetUtility.claim_17_4_representations
#print axioms Gilboa.ChoquetUtility.claim_17_4_merged
#print axioms Gilboa.ChoquetUtility.claim_17_4_continuous
#print axioms Gilboa.ChoquetUtility.claim_17_4_dominance
#print axioms Gilboa.ChoquetUtility.claim_17_4_rank_only
#print axioms Gilboa.ChoquetUtility.claim_17_4_rank_dependence
#print axioms Gilboa.ChoquetUtility.claim_17_4_special_case
