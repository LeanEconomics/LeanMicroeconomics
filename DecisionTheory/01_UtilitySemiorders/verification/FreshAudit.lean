import ChoicePreferenceUtility.UtilityEquivalence
import ChoicePreferenceUtility.UtilityExamples
import ChoicePreferenceUtility.FiniteUtility
import ChoicePreferenceUtility.Lexicographic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Set.Card
import ChoicePreferenceUtility.PartialPreference
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Cantor's theorem: utility and countable separability

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), sections 7.1-7.2,
pp. 74-80. A binary relation is represented by a real-valued utility (equation (10)) exactly when
it is complete, transitive and separable in the sense of C3, and the utility is unique up to a
strictly increasing transformation of its values.

Representation, completeness and transitivity are those of
`Kreps.ChoicePreferenceUtility`. Axiom C3 is weaker than the separability condition used there:
the separating element need not be strictly better than the lower alternative, and nothing is
asked of pairs that meet the separating set. The utility is the book's formula (12), with the
separating set given as the range of a sequence, in which repetitions are allowed.

The book's proof that C3 is necessary chooses, for each rational number `q`, sequences whose
utilities approach the infimum of the utilities above `q` and the supremum of those below `q`.
An arbitrary choice of such sequences can fail (`claim_7_2_sequences_printed_false`); it works
once minimisers are added where they exist (`claim_7_2_sequences_corrected`).
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {r : X → X → Prop}

/-- The set `Z` separates the relation, as axiom C3 asks (Gilboa, p. 74): between two strictly
ranked alternatives outside `Z` there is a weakly intermediate element of `Z`. -/
def SeparatesC3 (r : X → X → Prop) (Z : Set X) : Prop :=
  ∀ x ∉ Z, ∀ y ∉ Z, Strict r x y → ∃ z ∈ Z, r x z ∧ r z y

/-- **Axiom C3** (Gilboa, p. 74): some countable set separates the relation. -/
def SeparableC3 (r : X → X → Prop) : Prop :=
  ∃ Z : Set X, Z.Countable ∧ SeparatesC3 r Z

/-- The separability condition of Kreps implies C3 with the same set. -/
theorem separatesC3_of_orderSeparating {Z : Set X} (h : OrderSeparating r Z) :
    SeparatesC3 r Z := fun x _ y _ hxy =>
  let ⟨z, hz, h1, h2⟩ := h x y hxy
  ⟨z, hz, h1, h2.1⟩

/-- The first sum in formula (12): the weights `1 / 2 ^ i` of the `z i` no better than `x`. The
book numbers the elements from one, hence the exponent `i + 1`. -/
noncomputable def cantorLower (r : X → X → Prop) (z : ℕ → X) (x : X) : ℝ :=
  ∑' i, {i | r x (z i)}.indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i

/-- The second sum in formula (12): the weights of the `z i` at least as good as `x`. -/
noncomputable def cantorUpper (r : X → X → Prop) (z : ℕ → X) (x : X) : ℝ :=
  ∑' i, {i | r (z i) x}.indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i

/-- **Formula (12)** (Gilboa, p. 79): the difference of the two weighted sums. -/
noncomputable def cantorUtility (r : X → X → Prop) (z : ℕ → X) (x : X) : ℝ :=
  cantorLower r z x - cantorUpper r z x

/-- The weights of formula (12) form a convergent series. -/
theorem cantor_summable : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) :=
  (summable_nat_add_iff 1).mpr summable_geometric_two

/-- Weighted sums over nested sets of indices are ordered. -/
theorem cantor_sum_mono {A B : Set ℕ} (h : A ⊆ B) :
    ∑' i, A.indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i ≤
      ∑' i, B.indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i :=
  Summable.tsum_le_tsum
    (fun i => Set.indicator_le_indicator_of_subset h (fun _ => by positivity) i)
    (cantor_summable.indicator _) (cantor_summable.indicator _)

/-- An additional index makes the weighted sum strictly larger. -/
theorem cantor_sum_strict {A B : Set ℕ} (h : A ⊆ B) {k : ℕ} (hA : k ∉ A) (hB : k ∈ B) :
    ∑' i, A.indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i <
      ∑' i, B.indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i := by
  refine Summable.tsum_lt_tsum (i := k)
    (fun i => Set.indicator_le_indicator_of_subset h (fun _ => by positivity) i) ?_
    (cantor_summable.indicator _) (cantor_summable.indicator _)
  rw [Set.indicator_of_notMem hA, Set.indicator_of_mem hB]
  positivity

/-- Both sums in formula (12) are real numbers between zero and one, so that the utility is a
real number for every alternative (Gilboa, p. 79). -/
theorem claim_7_2_formula_12_bounded (r : X → X → Prop) (z : ℕ → X) (x : X) :
    |cantorUtility r z x| ≤ 1 := by
  have hone : ∑' i, (Set.univ : Set ℕ).indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i = 1 := by
    simp only [Set.indicator_univ, pow_succ, tsum_mul_right, tsum_geometric_two]
    norm_num
  have hzero : ∑' i, (∅ : Set ℕ).indicator (fun i => (1 / 2 : ℝ) ^ (i + 1)) i = 0 := by simp
  have h1 := cantor_sum_mono (Set.subset_univ {i | r x (z i)})
  have h2 := cantor_sum_mono (Set.subset_univ {i | r (z i) x})
  have h3 := cantor_sum_mono (Set.empty_subset {i | r x (z i)})
  have h4 := cantor_sum_mono (Set.empty_subset {i | r (z i) x})
  rw [hone] at h1 h2
  rw [hzero] at h3 h4
  unfold cantorUtility cantorLower cantorUpper
  rw [abs_le]
  constructor <;> linarith

/-- Weak preference weakly increases formula (12). -/
theorem cantorUtility_mono (ht : TransitivePref r) (z : ℕ → X) {x y : X} (hxy : r x y) :
    cantorUtility r z y ≤ cantorUtility r z x := by
  have h1 := cantor_sum_mono (A := {i | r y (z i)}) (B := {i | r x (z i)})
    fun i hi => ht x y (z i) hxy hi
  have h2 := cantor_sum_mono (A := {i | r (z i) x}) (B := {i | r (z i) y})
    fun i hi => ht (z i) x y hi hxy
  unfold cantorUtility cantorLower cantorUpper
  linarith

/-- An element of the sequence weakly between two strictly ranked alternatives separates their
values of formula (12). Either alternative may itself be that element. -/
theorem cantorUtility_strict (ht : TransitivePref r) (z : ℕ → X) {x y : X}
    (hxy : Strict r x y) {k : ℕ} (h1 : r x (z k)) (h2 : r (z k) y) :
    cantorUtility r z y < cantorUtility r z x := by
  have hl : {i | r y (z i)} ⊆ {i | r x (z i)} := fun i hi => ht x y (z i) hxy.1 hi
  have hu : {i | r (z i) x} ⊆ {i | r (z i) y} := fun i hi => ht (z i) x y hi hxy.1
  unfold cantorUtility cantorLower cantorUpper
  by_cases hk : r (z k) x
  · have hy : ¬ r y (z k) := fun h => hxy.2 (ht y (z k) x h hk)
    linarith [cantor_sum_strict hl (k := k) hy h1, cantor_sum_mono hu]
  · linarith [cantor_sum_strict hu (k := k) hk h2, cantor_sum_mono hl]

/-- **Formula (12) represents the relation** (Gilboa, p. 79) when the range of the sequence
separates it in the sense of C3. -/
theorem claim_7_2_formula_12 (hc : Complete r) (ht : TransitivePref r) (z : ℕ → X)
    (hz : SeparatesC3 r (Set.range z)) : Represents (cantorUtility r z) r := by
  intro x y
  refine ⟨cantorUtility_mono ht z, fun h => ?_⟩
  by_contra hxy
  have hs : Strict r y x := ⟨(hc x y).resolve_left hxy, hxy⟩
  refine absurd h (not_le.mpr ?_)
  by_cases hy : y ∈ Set.range z
  · obtain ⟨k, rfl⟩ := hy
    exact cantorUtility_strict ht z hs (complete_refl hc _) hs.1
  by_cases hx : x ∈ Set.range z
  · obtain ⟨k, rfl⟩ := hx
    exact cantorUtility_strict ht z hs hs.1 (complete_refl hc _)
  obtain ⟨_, ⟨k, rfl⟩, h1, h2⟩ := hz y hy x hx hs
  exact cantorUtility_strict ht z hs h1 h2

/-- Sufficiency in Theorem 1: C1, C2 and C3 give a utility function. -/
theorem represents_of_axioms (hc : Complete r) (ht : TransitivePref r) (hs : SeparableC3 r) :
    ∃ u : X → ℝ, Represents u r := by
  obtain ⟨Z, hZ, hsep⟩ := hs
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, fun x y => ⟨fun _ => le_rfl, fun _ => ?_⟩⟩
    by_contra hxy
    obtain ⟨z, hz, _⟩ := hsep y (Set.notMem_empty y) x (Set.notMem_empty x)
      ⟨(hc x y).resolve_left hxy, hxy⟩
    exact hz
  · obtain ⟨z, rfl⟩ := hZ.exists_eq_range hne
    exact ⟨_, claim_7_2_formula_12 hc ht z hsep⟩

/-- When the utility takes every rational value, choosing one alternative at each rational gives
a countable separating set (Gilboa, p. 79). The book assumes the range is the whole line. -/
theorem claim_7_2_full_range {u : X → ℝ} (hu : Represents u r)
    {z : ℚ → X} (hz : ∀ q, u (z q) = q) : SeparatesC3 r (Set.range z) := by
  intro x _ y _ hxy
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((strict_iff_utility_lt hu x y).mp hxy)
  exact ⟨z q, ⟨q, rfl⟩, (hu _ _).mpr (by rw [hz]; exact h2.le),
    (hu _ _).mpr (by rw [hz]; exact h1.le)⟩

/-- The range of a utility can miss every rational number (Gilboa, p. 79): on the irrational
numbers the identity represents the usual order. -/
theorem claim_7_2_range_misses_rationals :
    ∃ (r : {t : ℝ // Irrational t} → {t : ℝ // Irrational t} → Prop)
      (u : {t : ℝ // Irrational t} → ℝ), Represents u r ∧ (∃ x y, Strict r x y) ∧
        Set.range u ∩ Set.range ((↑) : ℚ → ℝ) = ∅ := by
  refine ⟨fun x y => y.val ≤ x.val, Subtype.val, fun _ _ => Iff.rfl, ?_, ?_⟩
  · refine ⟨⟨√2 + 1, by simpa using irrational_sqrt_two.add_ratCast 1⟩,
      ⟨√2, irrational_sqrt_two⟩, ?_, ?_⟩ <;> dsimp <;> linarith
  · ext t
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨x, rfl⟩, q, hq⟩
    exact x.2 ⟨q, hq⟩

/-- The sequences chosen in the book's proof that C3 is necessary (Gilboa, p. 80). For every
rational `q` with alternatives above it, `z q` is a sequence of alternatives above `q` whose
utilities decrease to the infimum of the utilities above `q`; symmetrically for `w q` below. -/
structure BookSequences (u : X → ℝ) (z w : ℚ → ℕ → X) : Prop where
  upper_mem : ∀ q : ℚ, (∃ x, (q : ℝ) < u x) → ∀ k, (q : ℝ) < u (z q k)
  upper_anti : ∀ q : ℚ, (∃ x, (q : ℝ) < u x) → Antitone fun k => u (z q k)
  upper_tendsto : ∀ q : ℚ, (∃ x, (q : ℝ) < u x) →
    Filter.Tendsto (fun k => u (z q k)) Filter.atTop (nhds (sInf {t | ∃ x, u x = t ∧ q < t}))
  lower_mem : ∀ q : ℚ, (∃ x, u x < (q : ℝ)) → ∀ k, u (w q k) < (q : ℝ)
  lower_mono : ∀ q : ℚ, (∃ x, u x < (q : ℝ)) → Monotone fun k => u (w q k)
  lower_tendsto : ∀ q : ℚ, (∃ x, u x < (q : ℝ)) →
    Filter.Tendsto (fun k => u (w q k)) Filter.atTop (nhds (sSup {t | ∃ x, u x = t ∧ t < q}))

/-- Sequences as in the book exist for every utility on a nonempty set. -/
theorem claim_7_2_sequences_exist [Nonempty X] (u : X → ℝ) :
    ∃ z w : ℚ → ℕ → X, BookSequences u z w := by
  have hup : ∀ q : ℚ, ∃ z : ℕ → X, (∃ x, (q : ℝ) < u x) → (∀ k, (q : ℝ) < u (z k)) ∧
      Antitone (fun k => u (z k)) ∧ Filter.Tendsto (fun k => u (z k)) Filter.atTop
        (nhds (sInf {t | ∃ x, u x = t ∧ q < t})) := by
    intro q
    by_cases h : ∃ x, (q : ℝ) < u x
    · obtain ⟨x, hx⟩ := h
      obtain ⟨s, h1, h2, h3⟩ := exists_seq_tendsto_sInf
        (S := {t | ∃ x, u x = t ∧ (q : ℝ) < t}) ⟨u x, x, rfl, hx⟩
        ⟨q, fun t ht => ht.choose_spec.2.le⟩
      choose z hz hq using h3
      have he : (fun k => u (z k)) = s := funext hz
      exact ⟨z, fun _ => ⟨fun k => (hz k).symm ▸ hq k, he ▸ h1, he ▸ h2⟩⟩
    · exact ⟨fun _ => Classical.arbitrary X, fun h' => absurd h' h⟩
  have hlo : ∀ q : ℚ, ∃ z : ℕ → X, (∃ x, u x < (q : ℝ)) → (∀ k, u (z k) < (q : ℝ)) ∧
      Monotone (fun k => u (z k)) ∧ Filter.Tendsto (fun k => u (z k)) Filter.atTop
        (nhds (sSup {t | ∃ x, u x = t ∧ t < q})) := by
    intro q
    by_cases h : ∃ x, u x < (q : ℝ)
    · obtain ⟨x, hx⟩ := h
      obtain ⟨s, h1, h2, h3⟩ := exists_seq_tendsto_sSup
        (S := {t | ∃ x, u x = t ∧ t < (q : ℝ)}) ⟨u x, x, rfl, hx⟩
        ⟨q, fun t ht => ht.choose_spec.2.le⟩
      choose z hz hq using h3
      have he : (fun k => u (z k)) = s := funext hz
      exact ⟨z, fun _ => ⟨fun k => (hz k).symm ▸ hq k, he ▸ h1, he ▸ h2⟩⟩
    · exact ⟨fun _ => Classical.arbitrary X, fun h' => absurd h' h⟩
  choose z hz using hup
  choose w hw using hlo
  exact ⟨z, w, fun q h => (hz q h).1, fun q h => (hz q h).2.1, fun q h => (hz q h).2.2,
    fun q h => (hw q h).1, fun q h => (hw q h).2.1, fun q h => (hw q h).2.2⟩

/-- **The step on p. 80, corrected.** The book's sequences separate the relation once the set
also contains, for every rational `q`, a least preferred alternative above `q` whenever there is
one. The sequences from below are not needed. -/
theorem claim_7_2_sequences_corrected {u : X → ℝ} (hu : Represents u r) {z w : ℚ → ℕ → X}
    (h : BookSequences u z w) {Z : Set X} (hZ : ∀ q k, z q k ∈ Z)
    (hmin : ∀ (q : ℚ) (x : X), (q : ℝ) < u x → (∀ y, (q : ℝ) < u y → u x ≤ u y) →
      ∃ m ∈ Z, u m = u x) : SeparatesC3 r Z := by
  intro x _ y _ hxy
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((strict_iff_utility_lt hu x y).mp hxy)
  by_cases hx : ∀ y, (q : ℝ) < u y → u x ≤ u y
  · obtain ⟨m, hm, he⟩ := hmin q x h2 hx
    exact ⟨m, hm, (hu _ _).mpr he.le, (hu _ _).mpr (by rw [he]; exact (h1.trans h2).le)⟩
  · push Not at hx
    obtain ⟨t, hqt, htx⟩ := hx
    have hbdd : BddBelow {t | ∃ x, u x = t ∧ (q : ℝ) < t} :=
      ⟨q, fun t ht => ht.choose_spec.2.le⟩
    have hinf : sInf {t | ∃ x, u x = t ∧ (q : ℝ) < t} < u x :=
      (csInf_le hbdd ⟨t, rfl, hqt⟩).trans_lt htx
    obtain ⟨k, hk⟩ := ((h.upper_tendsto q ⟨x, h2⟩).eventually_lt_const hinf).exists
    exact ⟨z q k, hZ q k, (hu _ _).mpr hk.le,
      (hu _ _).mpr (h1.trans (h.upper_mem q ⟨x, h2⟩ k)).le⟩

/-- Necessity in Theorem 1, by the corrected argument: a represented relation satisfies C3. -/
theorem separable_of_represents {u : X → ℝ} (hu : Represents u r) : SeparableC3 r := by
  rcases isEmpty_or_nonempty X with he | hne
  · exact ⟨∅, Set.countable_empty, fun x => (he.false x).elim⟩
  obtain ⟨z, w, h⟩ := claim_7_2_sequences_exist u
  have hm : ∀ q : ℚ, ∃ m : X, ∀ x, (q : ℝ) < u x → (∀ y, (q : ℝ) < u y → u x ≤ u y) →
      u m = u x := by
    intro q
    by_cases hq : ∃ x, (q : ℝ) < u x ∧ ∀ y, (q : ℝ) < u y → u x ≤ u y
    · obtain ⟨m, h1, h2⟩ := hq
      exact ⟨m, fun x h3 h4 => le_antisymm (h2 x h3) (h4 m h1)⟩
    · exact ⟨Classical.arbitrary X, fun x h1 h2 => absurd ⟨x, h1, h2⟩ hq⟩
  choose m hm using hm
  refine ⟨Set.range (Function.uncurry z) ∪ Set.range m,
    (Set.countable_range _).union (Set.countable_range _),
    claim_7_2_sequences_corrected hu h (fun q k => Or.inl ⟨(q, k), rfl⟩) fun q x h1 h2 =>
      ⟨m q, Or.inr ⟨q, rfl⟩, hm q x h1 h2⟩⟩

/-- **Theorem 1** (Cantor; Gilboa, p. 77), existence. A binary relation is represented by a
real-valued function if and only if it satisfies C1 (completeness), C2 (transitivity) and C3
(separability). -/
theorem theorem_1 (r : X → X → Prop) :
    (∃ u : X → ℝ, Represents u r) ↔ Complete r ∧ TransitivePref r ∧ SeparableC3 r := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨fun x y => (le_total (u y) (u x)).imp (hu x y).mpr (hu y x).mpr,
      fun x y z hxy hyz => (hu x z).mpr (((hu y z).mp hyz).trans ((hu x y).mp hxy)),
      separable_of_represents hu⟩
  · rintro ⟨hc, ht, hs⟩
    exact represents_of_axioms hc ht hs

/-- **Theorem 1** (Gilboa, p. 77), uniqueness. Given one representation `u`, a function `v` is
another one if and only if it is a strictly increasing transformation of `u`, that is, a function
strictly increasing on the range of `u`. -/
theorem theorem_1_unique {u : X → ℝ} (hu : Represents u r) (v : X → ℝ) :
    Represents v r ↔ ∃ f : ℝ → ℝ, StrictMonoOn f (Set.range u) ∧ ∀ x, v x = f (u x) :=
  proposition_1_21 hu

/-- In the uniqueness part the transformation is increasing on the range of the utility only.
Two representations of one relation need not be related by any function that is increasing on
the whole real line, not even weakly. -/
theorem theorem_1_unique_range_needed :
    ∃ (r : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) → Prop) (u v : Set.Ici (0 : ℝ) → ℝ),
      Represents u r ∧ Represents v r ∧ ¬∃ f : ℝ → ℝ, Monotone f ∧ ∀ x, v x = f (u x) :=
  ⟨_, _, _, fractionUtility_represents, fun _ _ => Iff.rfl,
    fun ⟨f, hf, h⟩ => problem_1_14d_no_real_extension ⟨f, hf, fun x => (h x).symm⟩⟩

/-- The alternatives of the counterexample to the step on p. 80: the real numbers outside the
open interval from zero to one. -/
abbrev GapLine := {t : ℝ // t ≤ 0 ∨ 1 ≤ t}

/-- The sequence from above in the counterexample: it approaches one, or the rational itself,
without reaching one. -/
noncomputable def gapUpper (q : ℚ) (k : ℕ) : GapLine :=
  if h : (q : ℝ) < 0 then ⟨q * (1 - 1 / ((k : ℝ) + 2)), Or.inl (by
      have : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      nlinarith)⟩
  else ⟨max (q : ℝ) 1 + 1 / ((k : ℝ) + 1), Or.inr (by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith [le_max_right (q : ℝ) 1])⟩

/-- The sequence from below in the counterexample: it approaches zero, or the rational itself,
without reaching zero. -/
noncomputable def gapLower (q : ℚ) (k : ℕ) : GapLine :=
  if h : 1 < (q : ℝ) then ⟨1 + (q - 1) * (1 - 1 / ((k : ℝ) + 2)), Or.inr (by
      have : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr
        (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      nlinarith)⟩
  else ⟨min (q : ℝ) 0 - 1 / ((k : ℝ) + 1), Or.inl (by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith [min_le_right (q : ℝ) 0])⟩

/-- A sequence in a set of real numbers that tends to a lower bound of it tends to its
infimum. -/
theorem cantor_tendsto_sInf {S : Set ℝ} {s : ℕ → ℝ} {L : ℝ} (hs : ∀ k, s k ∈ S)
    (hL : ∀ t ∈ S, L ≤ t) (h : Filter.Tendsto s Filter.atTop (nhds L)) :
    Filter.Tendsto s Filter.atTop (nhds (sInf S)) := by
  have : sInf S = L := le_antisymm
    (ge_of_tendsto' h fun k => csInf_le ⟨L, fun t ht => hL t ht⟩ (hs k))
    (le_csInf ⟨s 0, hs 0⟩ hL)
  rwa [this]

/-- A sequence in a set of real numbers that tends to an upper bound of it tends to its
supremum. -/
theorem cantor_tendsto_sSup {S : Set ℝ} {s : ℕ → ℝ} {L : ℝ} (hs : ∀ k, s k ∈ S)
    (hL : ∀ t ∈ S, t ≤ L) (h : Filter.Tendsto s Filter.atTop (nhds L)) :
    Filter.Tendsto s Filter.atTop (nhds (sSup S)) := by
  have : sSup S = L := le_antisymm (csSup_le ⟨s 0, hs 0⟩ hL)
    (le_of_tendsto' h fun k => le_csSup ⟨L, fun t ht => hL t ht⟩ (hs k))
  rwa [this]

/-- The reciprocals of the integers from `m` on are antitone. -/
theorem cantor_recip_anti (m : ℕ) (hm : 0 < m) : Antitone fun k : ℕ => 1 / ((k : ℝ) + m) := by
  intro j k hjk
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The reciprocals of the integers from `m` on tend to zero. -/
theorem cantor_recip_tendsto (m : ℕ) :
    Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + m)) Filter.atTop (nhds 0) := by
  have h := (Filter.tendsto_add_atTop_iff_nat m).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [Nat.cast_add] using h

/-- The sequences of the counterexample satisfy all the requirements of the book's proof. -/
theorem gap_bookSequences : BookSequences (Subtype.val : GapLine → ℝ) gapUpper gapLower := by
  have hp1 : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hp2 : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) := fun k => by positivity
  have ha1 : Antitone fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    simpa using cantor_recip_anti 1 one_pos
  have ha2 : Antitone fun k : ℕ => 1 / ((k : ℝ) + 2) := by
    simpa using cantor_recip_anti 2 two_pos
  have ht1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa using cantor_recip_tendsto 1
  have ht2 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
    simpa using cantor_recip_tendsto 2
  have hu1 : ∀ q : ℚ, (q : ℝ) < 0 → ∀ k, (gapUpper q k).val = q * (1 - 1 / ((k : ℝ) + 2)) :=
    fun q h k => by simp only [gapUpper, h, ↓reduceDIte]
  have hu2 : ∀ q : ℚ, ¬ (q : ℝ) < 0 → ∀ k, (gapUpper q k).val = max (q : ℝ) 1 + 1 / ((k : ℝ) + 1) :=
    fun q h k => by simp only [gapUpper, h, ↓reduceDIte]
  have hl1 : ∀ q : ℚ, 1 < (q : ℝ) → ∀ k,
      (gapLower q k).val = 1 + (q - 1) * (1 - 1 / ((k : ℝ) + 2)) :=
    fun q h k => by simp only [gapLower, h, ↓reduceDIte]
  have hl2 : ∀ q : ℚ, ¬ 1 < (q : ℝ) → ∀ k, (gapLower q k).val = min (q : ℝ) 0 - 1 / ((k : ℝ) + 1) :=
    fun q h k => by simp only [gapLower, h, ↓reduceDIte]
  have hum : ∀ (q : ℚ) k, (q : ℝ) < (gapUpper q k).val := by
    intro q k
    by_cases h : (q : ℝ) < 0
    · rw [hu1 q h]
      nlinarith [hp2 k]
    · rw [hu2 q h]
      linarith [hp1 k, le_max_left (q : ℝ) 1]
  have hlm : ∀ (q : ℚ) k, (gapLower q k).val < (q : ℝ) := by
    intro q k
    by_cases h : 1 < (q : ℝ)
    · rw [hl1 q h]
      nlinarith [hp2 k]
    · rw [hl2 q h]
      linarith [hp1 k, min_le_left (q : ℝ) 0]
  refine ⟨fun q _ => hum q, fun q _ => ?_, fun q _ => ?_, fun q _ => hlm q, fun q _ => ?_,
    fun q _ => ?_⟩
  · intro j k hjk
    by_cases h : (q : ℝ) < 0
    · simp only [hu1 q h]
      nlinarith [ha2 hjk]
    · simp only [hu2 q h]
      linarith [ha1 hjk]
  · by_cases h : (q : ℝ) < 0
    · refine cantor_tendsto_sInf (L := q) (fun k => ⟨_, rfl, hum q k⟩)
        (fun t ht => ht.choose_spec.2.le) ?_
      simp only [hu1 q h]
      simpa using (ht2.const_sub 1).const_mul (q : ℝ)
    · refine cantor_tendsto_sInf (L := max (q : ℝ) 1) (fun k => ⟨_, rfl, hum q k⟩) ?_ ?_
      · rintro _ ⟨x, rfl, hx⟩
        exact max_le hx.le (x.2.resolve_left (by linarith))
      · simp only [hu2 q h]
        simpa using ht1.const_add (max (q : ℝ) 1)
  · intro j k hjk
    by_cases h : 1 < (q : ℝ)
    · simp only [hl1 q h]
      nlinarith [ha2 hjk]
    · simp only [hl2 q h]
      linarith [ha1 hjk]
  · by_cases h : 1 < (q : ℝ)
    · refine cantor_tendsto_sSup (L := q) (fun k => ⟨_, rfl, hlm q k⟩)
        (fun t ht => ht.choose_spec.2.le) ?_
      simp only [hl1 q h]
      simpa using ((ht2.const_sub 1).const_mul ((q : ℝ) - 1)).const_add 1
    · refine cantor_tendsto_sSup (L := min (q : ℝ) 0) (fun k => ⟨_, rfl, hlm q k⟩) ?_ ?_
      · rintro _ ⟨x, rfl, hx⟩
        exact le_min hx.le (x.2.resolve_right (by linarith))
      · simp only [hl2 q h]
        simpa using ht1.const_sub (min (q : ℝ) 0)

/-- **The step on p. 80 is not valid as printed.** There are a utility function and sequences
with all the properties the book asks for whose union does not separate the relation: the
sequences avoid the two endpoints of a gap in the range of the utility, and nothing in the union
lies weakly between these two alternatives. -/
theorem claim_7_2_sequences_printed_false :
    ∃ z w : ℚ → ℕ → GapLine, BookSequences (Subtype.val : GapLine → ℝ) z w ∧
      ¬ SeparatesC3 (UtilityPref (Subtype.val : GapLine → ℝ))
        (Set.range (Function.uncurry z) ∪ Set.range (Function.uncurry w)) := by
  refine ⟨gapUpper, gapLower, gap_bookSequences, fun h => ?_⟩
  have hu : ∀ q k, (gapUpper q k).val ≠ 0 ∧ (gapUpper q k).val ≠ 1 := by
    intro q k
    have h1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    by_cases hq : (q : ℝ) < 0
    · simp only [gapUpper, hq, ↓reduceDIte]
      constructor <;> nlinarith
    · simp only [gapUpper, hq, ↓reduceDIte]
      constructor <;> linarith [le_max_right (q : ℝ) 1]
  have hl : ∀ q k, (gapLower q k).val ≠ 0 ∧ (gapLower q k).val ≠ 1 := by
    intro q k
    have h1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    by_cases hq : 1 < (q : ℝ)
    · simp only [gapLower, hq, ↓reduceDIte]
      constructor <;> nlinarith
    · simp only [gapLower, hq, ↓reduceDIte]
      constructor <;> linarith [min_le_right (q : ℝ) 0]
  have hmem : ∀ t : GapLine, t.val = 0 ∨ t.val = 1 →
      t ∉ Set.range (Function.uncurry gapUpper) ∪ Set.range (Function.uncurry gapLower) := by
    rintro t ht (⟨⟨q, k⟩, rfl⟩ | ⟨⟨q, k⟩, rfl⟩)
    · exact ht.elim (hu q k).1 (hu q k).2
    · exact ht.elim (hl q k).1 (hl q k).2
  obtain ⟨t, ht, h1, h2⟩ := h ⟨1, Or.inr le_rfl⟩ (hmem _ (Or.inr rfl)) ⟨0, Or.inl le_rfl⟩
    (hmem _ (Or.inl rfl)) ⟨by norm_num [UtilityPref], by norm_num [UtilityPref]⟩
  refine hmem t ?_ ht
  dsimp [UtilityPref] at h1 h2
  exact t.2.imp (fun h => le_antisymm h h2) (fun h => le_antisymm h1 h)

end Gilboa.UtilitySemiorders

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Claims about utility and separability

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), sections 7.1-7.3,
pp. 74-92: the unnumbered claims around Theorem 1.

Separability is automatic on countable sets and fails for Debreu's lexicographic example; a
representable relation need not have a continuous utility; the problem reduces to the classes of
equivalent alternatives; the two proofs for finite sets, and why each breaks down on larger sets.
The last part treats two claims of the interpretative sections: concavity of an ordinal utility
has no meaning, and the analyst's argument on p. 90 needs more than the absence of cycles of
strict preference, unless no two alternatives are equivalent.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {r : X → X → Prop}

/-- Every relation on a countable set satisfies C3, with the whole set as separating set
(Gilboa, pp. 75-76). -/
theorem claim_7_1_countable_separable [Countable X] (r : X → X → Prop) :
    SeparatesC3 r Set.univ ∧ SeparableC3 r := by
  have h : SeparatesC3 r Set.univ := fun x hx => absurd (Set.mem_univ x) hx
  exact ⟨h, Set.univ, Set.to_countable _, h⟩

/-- No finite (or countable) set of observations refutes C3 (Gilboa, p. 76): the restriction of
any relation to such a set satisfies the axiom. -/
theorem claim_7_1_separability_not_refutable (r : X → X → Prop) (A : Set X)
    (hA : A.Countable) : SeparableC3 fun x y : A => r x y := by
  have := hA.to_subtype
  exact (claim_7_1_countable_separable _).2

/-- **Debreu's example** (Gilboa, pp. 76-77): the lexicographic order of the unit square violates
C3. The first coordinates of a countable set miss some number `t`, and no element of the set lies
between `(t, 1)` and `(t, 0)`. -/
theorem claim_7_1_debreu_not_separable : ¬ SeparableC3 LexicographicPreference := by
  rintro ⟨Z, hZ, h⟩
  have hunc : ¬ (Set.univ : Set UnitSegment).Countable := by
    intro hc
    have hset : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_univ_iff.mp hc
    have hbad := Cardinal.Real.Icc_countable_iff.mp hset
    norm_num at hbad
  obtain ⟨t, ht⟩ : ∃ t, t ∉ Prod.fst '' Z := by
    by_contra hall
    push Not at hall
    exact hunc ((hZ.image Prod.fst).mono fun t _ => hall t)
  let zero : UnitSegment := ⟨0, by constructor <;> norm_num⟩
  let one : UnitSegment := ⟨1, by constructor <;> norm_num⟩
  have hout : ∀ s, (t, s) ∉ Z := fun s hs => ht ⟨(t, s), hs, rfl⟩
  have hs : Strict LexicographicPreference (t, one) (t, zero) := by
    constructor
    · exact Or.inr ⟨rfl, by norm_num [zero, one]⟩
    · rintro (h | ⟨_, h⟩)
      · exact lt_irrefl _ h
      · norm_num [zero, one] at h
  obtain ⟨z, hz, h1, h2⟩ := h _ (hout one) _ (hout zero) hs
  refine ht ⟨z, hz, Subtype.ext ?_⟩
  rcases h1 with h1 | ⟨h1, _⟩
  · rcases h2 with h2 | ⟨h2, _⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact h2.symm
  · exact h1

/-- The lexicographic order therefore has no real-valued utility, by Theorem 1 and without any
topology (Gilboa, p. 76). -/
theorem claim_7_1_debreu_not_representable :
    ¬ ∃ u : UnitSegment × UnitSegment → ℝ, Represents u LexicographicPreference :=
  fun h => claim_7_1_debreu_not_separable ((theorem_1 _).mp h).2.2

/-- The lexicographic order is not continuous (Gilboa, p. 76): the set of bundles strictly better
than the centre of the square is not open in the usual topology. -/
theorem claim_7_1_debreu_not_open :
    ∃ y, ¬ IsOpen {x | Strict LexicographicPreference x y} := by
  let half : UnitSegment := ⟨1 / 2, by constructor <;> norm_num⟩
  let one : UnitSegment := ⟨1, by constructor <;> norm_num⟩
  refine ⟨(half, half), fun ho => ?_⟩
  let c : ℝ → UnitSegment × UnitSegment := fun t => (Set.projIcc 0 1 zero_le_one (1 / 2 - t), one)
  have hc : Continuous c :=
    (continuous_projIcc.comp (continuous_const.sub continuous_id)).prodMk continuous_const
  have hval : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → (c t).1.val = 1 / 2 - t := by
    intro t h1 h2
    simp only [c, Set.projIcc_of_mem zero_le_one (show 1 / 2 - t ∈ Set.Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩)]
  have h0 : (0 : ℝ) ∈ c ⁻¹' {x | Strict LexicographicPreference x (half, half)} := by
    have hv := hval 0 le_rfl (by norm_num)
    constructor
    · exact Or.inr ⟨by simp only [hv, half]; norm_num, by norm_num [c, half, one]⟩
    · rintro (h | ⟨_, h⟩)
      · simp only [hv, half] at h
        norm_num at h
      · norm_num [c, half, one] at h
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 h0
  have hm : 0 < min (e / 2) (1 / 2) := by positivity
  have hmem : min (e / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) e := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hm]
    linarith [min_le_left (e / 2) (1 / 2 : ℝ)]
  have hstrict := hball hmem
  have hv := hval _ hm.le (min_le_right _ _)
  rcases hstrict.1 with h | ⟨h, _⟩
  · simp only [hv, half] at h
    linarith
  · simp only [hv, half] at h
    linarith

/-- Theorem 1 does not give a continuous utility when the alternatives carry a topology
(Gilboa, p. 77): the relation on the real line with the two classes of negative and of
nonnegative numbers has a utility, but no continuous one. -/
theorem claim_7_1_no_continuity :
    ∃ r : ℝ → ℝ → Prop, (∃ u, Represents u r) ∧ ¬ ∃ u, Continuous u ∧ Represents u r := by
  refine ⟨UtilityPref fun x => if 0 ≤ x then 1 else 0, ⟨_, fun _ _ => Iff.rfl⟩, ?_⟩
  rintro ⟨u, hc, hu⟩
  have hlt : u (-1) < u 0 := (strict_iff_utility_lt hu 0 (-1)).mp
    ⟨by norm_num [UtilityPref], by norm_num [UtilityPref]⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc
    (c := (u (-1) + u 0) / 2) ⟨-1, by linarith⟩ ⟨0, by linarith⟩
  have hcls : u t = u (-1) ∨ u t = u 0 := by
    by_cases h : 0 ≤ t
    · right
      exact le_antisymm ((hu 0 t).mp (by simp [UtilityPref, h]))
        ((hu t 0).mp (by simp [UtilityPref, h]))
    · left
      exact le_antisymm ((hu (-1) t).mp (by norm_num [UtilityPref, h]))
        ((hu t (-1)).mp (by norm_num [UtilityPref, h]))
  rcases hcls with h | h <;> linarith

/-- The classes of equivalent alternatives of a complete and transitive relation
(Gilboa, p. 77). -/
def indifferenceSetoid (hr : Rational r) : Setoid X where
  r := Indifferent r
  iseqv := ⟨proposition_1_9d hr.1, proposition_1_9e, proposition_1_9f hr.2⟩

/-- The relation induced on the classes of equivalent alternatives. -/
def quotientPref (hr : Rational r) (a b : Quotient (indifferenceSetoid hr)) : Prop :=
  Quotient.liftOn₂ a b r fun _ _ _ _ hx hy => propext
    ⟨fun h => hr.2 _ _ _ (hr.2 _ _ _ hx.2 h) hy.1,
      fun h => hr.2 _ _ _ (hr.2 _ _ _ hx.1 h) hy.2⟩

/-- **The reduction on p. 77.** The relation induced on classes is complete, transitive and has
no two distinct equivalent elements, and it has a utility if and only if the original relation
has one. -/
theorem claim_7_2_quotient (hr : Rational r) :
    Rational (quotientPref hr) ∧ (∀ a b, Indifferent (quotientPref hr) a b → a = b) ∧
      ((∃ u : X → ℝ, Represents u r) ↔
        ∃ u : Quotient (indifferenceSetoid hr) → ℝ, Represents u (quotientPref hr)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩
    exact hr.1 x y
  · rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact hr.2 x y z
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound h
  · rintro ⟨u, hu⟩
    refine ⟨fun a => Quotient.liftOn a u fun x y h =>
      le_antisymm ((hu _ _).mp h.2) ((hu _ _).mp h.1), ?_⟩
    rintro ⟨x⟩ ⟨y⟩
    exact hu x y
  · rintro ⟨u, hu⟩
    exact ⟨fun x => u (Quotient.mk _ x), fun x y => hu (Quotient.mk _ x) (Quotient.mk _ y)⟩

/-- **The inductive step for finite sets** (Gilboa, pp. 77-78). If `u` represents the relation on
a finite set of alternatives, a value can be assigned to one more alternative without changing
the values already assigned. -/
theorem claim_7_2_extension (hr : Rational r) (A : Finset X) (u : X → ℝ)
    (hu : ∀ x ∈ A, ∀ y ∈ A, r x y ↔ u y ≤ u x) (a : X) (ha : a ∉ A) :
    ∃ v : X → ℝ, (∀ x ∈ A, v x = u x) ∧
      ∀ x, x = a ∨ x ∈ A → ∀ y, y = a ∨ y ∈ A → (r x y ↔ v y ≤ v x) := by
  classical
  have hval : ∃ t : ℝ, ∀ x ∈ A, (r x a ↔ t ≤ u x) ∧ (r a x ↔ u x ≤ t) := by
    by_cases h : ∃ b ∈ A, Indifferent r a b
    · obtain ⟨b, hb, h1, h2⟩ := h
      refine ⟨u b, fun x hx => ⟨?_, ?_⟩⟩
      · rw [← hu x hx b hb]
        exact ⟨fun h => hr.2 _ _ _ h h1, fun h => hr.2 _ _ _ h h2⟩
      · rw [← hu b hb x hx]
        exact ⟨fun h => hr.2 _ _ _ h2 h, fun h => hr.2 _ _ _ h1 h⟩
    · have hne : ∀ x ∈ A, r a x → ¬ r x a := fun x hx h1 h2 => h ⟨x, hx, h1, h2⟩
      obtain ⟨t, h1, h2⟩ := Finset.exists_between' ((A.filter fun x => r a x).image u)
        ((A.filter fun x => r x a).image u) (by
          intro s hs t ht
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_filter] at hx hy
          refine lt_of_not_ge fun hle => hne x hx.1 hx.2 ?_
          exact hr.2 _ _ _ ((hu x hx.1 y hy.1).mpr hle) hy.2)
      have h1' : ∀ x ∈ A, r a x → u x < t := fun x hx h =>
        h1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, h⟩))
      have h2' : ∀ x ∈ A, r x a → t < u x := fun x hx h =>
        h2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, h⟩))
      refine ⟨t, fun x hx => ⟨⟨fun h => (h2' x hx h).le, fun h => ?_⟩,
        ⟨fun h => (h1' x hx h).le, fun h => ?_⟩⟩⟩
      · exact (hr.1 x a).resolve_right fun h' => absurd (h1' x hx h') (not_lt.mpr h)
      · exact (hr.1 a x).resolve_right fun h' => absurd (h2' x hx h') (not_lt.mpr h)
  obtain ⟨t, ht⟩ := hval
  have hv : ∀ x ∈ A, Function.update u a t x = u x := fun x hx =>
    Function.update_of_ne (fun h : x = a => ha (h ▸ hx)) _ _
  refine ⟨Function.update u a t, hv, ?_⟩
  rintro x (rfl | hx) y (rfl | hy)
  · exact iff_of_true (complete_refl hr.1 _) le_rfl
  · rw [hv y hy, Function.update_self]
    exact (ht y hy).2
  · rw [hv x hx, Function.update_self]
    exact (ht x hx).1
  · rw [hv x hx, hv y hy]
    exact hu x hx y hy

/-- On a finite set completeness and transitivity suffice (Gilboa, p. 77), by induction with the
preceding extension step. -/
theorem claim_7_2_finite [Finite X] (hr : Rational r) : ∃ u : X → ℝ, Represents u r := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have h : ∀ A : Finset X, ∃ u : X → ℝ, ∀ x ∈ A, ∀ y ∈ A, r x y ↔ u y ≤ u x := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    | insert a A ha ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, _, hv⟩ := claim_7_2_extension hr A u hu a ha
      exact ⟨v, fun x hx y hy => hv x (Finset.mem_insert.mp hx) y (Finset.mem_insert.mp hy)⟩
  obtain ⟨u, hu⟩ := h Finset.univ
  exact ⟨u, fun x y => hu x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- On a countable set completeness and transitivity suffice as well (Gilboa, p. 78). The
recursion that assigns permanent values along an enumeration, as in the book, is
`Kreps.PreferenceProperties.problem_2_14d_exists`. -/
theorem claim_7_2_countable [Countable X] (hr : Rational r) : ∃ u : X → ℝ, Represents u r :=
  proposition_1_11 hr

/-- **Formula (11a)** (Gilboa, p. 78): on a finite set, the number of alternatives that `x` is at
least as good as is a utility. -/
theorem claim_7_2_formula_11a [Finite X] (hr : Rational r) :
    Represents (fun x => ({y | r x y}.ncard : ℝ)) r :=
  proposition_1_8 hr

/-- When the alternatives are listed in strictly increasing order, formula (11a) gives the
position in the list, `u (x i) = i` (Gilboa, p. 78). Positions are counted from one. -/
theorem claim_7_2_ranks {n : ℕ} (hr : Rational r) (x : Fin n → X)
    (hx : Function.Surjective x) (hinc : ∀ i j, i < j → Strict r (x j) (x i)) (i : Fin n) :
    {y | r (x i) y}.ncard = i.val + 1 := by
  have hinj : Function.Injective x := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd (h ▸ complete_refl hr.1 (x j)) (hinc i j hij).2
    · exact hij
    · exact absurd (h ▸ complete_refl hr.1 (x i)) (hinc j i hij).2
  have hset : {y | r (x i) y} = x '' (Finset.Iic i : Finset (Fin n)) := by
    ext y
    obtain ⟨j, rfl⟩ := hx y
    simp only [Set.mem_ofPred_eq, Finset.coe_Iic, Set.mem_image, Set.mem_Iic]
    constructor
    · intro h
      exact ⟨j, le_of_not_gt fun hij => (hinc i j hij).2 h, rfl⟩
    · rintro ⟨k, hk, he⟩
      rw [← he]
      rcases hk.lt_or_eq with h | rfl
      · exact (hinc k i h).1
      · exact complete_refl hr.1 _
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Fin.card_Iic]

/-- Formula (11a) fails on infinite sets even with infinity as a value (Gilboa, p. 78): on the
integers every alternative is at least as good as infinitely many others, so all counts are
infinite, while no two integers are equivalent. -/
theorem claim_7_2_count_infinite :
    (∀ x : ℤ, {y : ℤ | y ≤ x}.encard = ⊤) ∧
      ∀ x y : ℤ, x ≠ y → ¬ Indifferent (fun x y : ℤ => y ≤ x) x y :=
  ⟨fun x => Set.encard_eq_top (Set.Iic_infinite x), fun _ _ hne h => hne (le_antisymm h.2 h.1)⟩

/-- **The obstacle to transfinite induction** (Gilboa, p. 78). On the real line ordered as usual,
the values `0` at `-1` and `1 / n` at `1 / n` represent the order among these alternatives, but no
value can be assigned to the alternative `0` between them. -/
theorem claim_7_2_transfinite_obstacle :
    ∃ (A : Set ℝ) (u : ℝ → ℝ), (∀ x ∈ A, ∀ y ∈ A, y ≤ x ↔ u y ≤ u x) ∧ (0 : ℝ) ∉ A ∧
      ¬ ∃ t : ℝ, ∀ x ∈ A, (0 ≤ x ↔ t ≤ u x) ∧ (x ≤ 0 ↔ u x ≤ t) := by
  refine ⟨{-1} ∪ Set.range fun n : ℕ => 1 / ((n : ℝ) + 1), fun x => max x 0, ?_, ?_, ?_⟩
  · have hp : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    rintro _ (rfl | ⟨n, rfl⟩) _ (rfl | ⟨m, rfl⟩)
    · exact iff_of_true le_rfl le_rfl
    · have := hp m
      dsimp only
      rw [max_eq_left this.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
      constructor <;> intro h <;> linarith
    · have := hp n
      dsimp only
      rw [max_eq_left this.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
      constructor <;> intro h <;> linarith
    · dsimp only
      rw [max_eq_left (hp n).le, max_eq_left (hp m).le]
  · rintro (h | ⟨n, h⟩)
    · norm_num at h
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact this.ne' h
  · rintro ⟨t, ht⟩
    have h0 : 0 < t := by
      have h := (ht (-1) (Or.inl rfl)).1
      norm_num at h
      exact h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h := (ht _ (Or.inr ⟨n, rfl⟩)).1.mp hp.le
    dsimp only at h
    rw [max_eq_left hp.le] at h
    linarith

/-- **Concavity of an ordinal utility has no meaning** (Gilboa, p. 88): the same preferences over
amounts of money are represented by a strictly concave and by a strictly convex function. -/
theorem claim_7_3_concave_or_convex :
    ∃ (r : ℝ → ℝ → Prop) (u v : ℝ → ℝ), Represents u r ∧ Represents v r ∧
      StrictConcaveOn ℝ Set.univ u ∧ StrictConvexOn ℝ Set.univ v := by
  refine ⟨fun x y => y ≤ x, fun x => -Real.exp (-x), Real.exp, ?_, ?_, ?_, strictConvexOn_exp⟩
  · intro x y
    simp
  · intro x y
    simp
  · refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
      (fun h => hxy (neg_injective h)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have he : -(a * x + b * y) = a * -x + b * -y := by ring
    rw [he]
    linarith

/-- The analyst's argument on p. 90 when no two alternatives are equivalent: always choosing and
never cycling among three alternatives gives transitivity, hence, on a finite set, a utility. -/
theorem claim_7_3_no_cycles [Finite X] (hc : Complete r)
    (hanti : ∀ x y, r x y → r y x → x = y)
    (hcyc : ∀ x y z, Strict r x y → Strict r y z → ¬ Strict r z x) :
    TransitivePref r ∧ ∃ u : X → ℝ, Represents u r := by
  have ht : TransitivePref r := by
    intro x y z hxy hyz
    by_contra hxz
    have hzx := (hc x z).resolve_left hxz
    have h1 : ¬ r y x := fun h => hxz (hanti x y hxy h ▸ hyz)
    have h2 : ¬ r z y := fun h => hxz (hanti y z hyz h ▸ hxy)
    exact hcyc x y z ⟨hxy, h1⟩ ⟨hyz, h2⟩ ⟨hzx, hxz⟩
  exact ⟨ht, claim_7_2_finite ⟨hc, ht⟩⟩

/-- With equivalences the two conditions of p. 90 are not enough: a complete relation on three
alternatives without any cycle of strict preference may have no utility. Its indifference is not
transitive, which is the subject of section 7.4. -/
theorem claim_7_3_no_cycles_printed_false :
    ∃ r : Fin 3 → Fin 3 → Prop, Complete r ∧
      (∀ x, ¬ Relation.TransGen (Strict r) x x) ∧ ¬ ∃ u : Fin 3 → ℝ, Represents u r := by
  refine ⟨fun x y => ¬(x = 0 ∧ y = 2), by unfold Complete; decide, ?_, ?_⟩
  · have hstep : ∀ x y : Fin 3,
        Relation.TransGen (Strict fun x y : Fin 3 => ¬(x = 0 ∧ y = 2)) x y → x = 2 ∧ y = 0 := by
      intro x y h
      induction h with
      | single h => exact (not_not.mp h.2).symm
      | tail _ h ih =>
        have h2 := not_not.mp h.2
        exact absurd (ih.2.symm.trans h2.2) (by decide)
    intro x h
    have := hstep x x h
    exact absurd (this.1.symm.trans this.2) (by decide)
  · rintro ⟨u, hu⟩
    have h01 := (hu 0 1).mp (by decide)
    have h12 := (hu 1 2).mp (by decide)
    exact (hu 0 2).mpr (h12.trans h01) ⟨rfl, rfl⟩

end Gilboa.UtilitySemiorders

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Semi-orders and indirectly revealed preference

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1, pp. 96-98.
A strict preference `P` with the absence of preference `I` is a semi-order when it satisfies
Luce's axioms L1-L3. This file has the definitions, the necessity of the axioms for a
representation with a constant just noticeable difference, the relations among L2, L3 and L4,
the examples that separate the axioms, and the weak order `Q` revealed indirectly by `P`.

The relation `I` is `Kreps.ChoicePreferenceUtility.IndifferenceFromStrict P`, and the
concatenation of relations is Mathlib's `Relation.Comp`.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop}

/-- The absence of preference in either direction, `I = (P ∪ P⁻¹)ᶜ` (Gilboa, p. 96). -/
abbrev Indiff (P : X → X → Prop) : X → X → Prop := IndifferenceFromStrict P

/-- **Axiom L1** (Gilboa, p. 96): strict preference is irreflexive. -/
def AxiomL1 (P : X → X → Prop) : Prop := ∀ x, ¬ P x x

/-- **Axiom L2** (Gilboa, p. 97): `P I P ⊆ P`. -/
def AxiomL2 (P : X → X → Prop) : Prop :=
  ∀ x y, Relation.Comp (Relation.Comp P (Indiff P)) P x y → P x y

/-- **Axiom L3** (Gilboa, p. 97): `P P I ⊆ P`. -/
def AxiomL3 (P : X → X → Prop) : Prop :=
  ∀ x y, Relation.Comp (Relation.Comp P P) (Indiff P) x y → P x y

/-- **Condition L4** (Gilboa, p. 97): `I P P ⊆ P`. -/
def AxiomL4 (P : X → X → Prop) : Prop :=
  ∀ x y, Relation.Comp (Relation.Comp (Indiff P) P) P x y → P x y

/-- A **semi-order** (Gilboa, pp. 96-97): a relation satisfying L1, L2 and L3. -/
structure IsSemiorder (P : X → X → Prop) : Prop where
  l1 : AxiomL1 P
  l2 : AxiomL2 P
  l3 : AxiomL3 P

/-- An **interval relation** (Gilboa, p. 98): a relation satisfying L1 and L2. -/
structure IsIntervalOrder (P : X → X → Prop) : Prop where
  l1 : AxiomL1 P
  l2 : AxiomL2 P

/-- `u` represents `P` with the constant just noticeable difference `d`: strict preference means
that utility is larger by more than `d`. -/
def JndRepresents (u : X → ℝ) (d : ℝ) (P : X → X → Prop) : Prop :=
  ∀ x y, P x y ↔ d < u x - u y

/-- **Formula (13)** (Gilboa, p. 96): `u` L-represents `P`, that is, it represents `P` with the
just noticeable difference one. -/
def LRepresents (u : X → ℝ) (P : X → X → Prop) : Prop := ∀ x y, P x y ↔ 1 < u x - u y

/-- An L-representation is a representation with just noticeable difference one. -/
theorem lRepresents_iff_jnd (u : X → ℝ) (P : X → X → Prop) :
    LRepresents u P ↔ JndRepresents u 1 P := Iff.rfl

/-- An L-representation is the threshold model of Kreps, Problem 1.17. -/
theorem lRepresents_iff_threshold (u : X → ℝ) (P : X → X → Prop) :
    LRepresents u P ↔ ∀ x y, P x y ↔ ThresholdPreference u x y := by
  simp only [LRepresents, ThresholdPreference, lt_sub_iff_add_lt, add_comm]

/-- A positive just noticeable difference can be normalized to one (Gilboa, p. 98). -/
theorem claim_7_4_jnd_normalized {u : X → ℝ} {d : ℝ} (hd : 0 < d) :
    JndRepresents u d P ↔ LRepresents (fun x => u x / d) P := by
  have h : ∀ x y, 1 < u x / d - u y / d ↔ d < u x - u y := fun x y => by
    rw [← sub_div, one_lt_div hd]
  simp only [JndRepresents, LRepresents, h]

/-- L2 in terms of its four alternatives (Gilboa, p. 97). -/
theorem claim_7_4_L2_meaning (P : X → X → Prop) :
    AxiomL2 P ↔ ∀ x z w y, P x z → Indiff P z w → P w y → P x y :=
  ⟨fun h x z w y h1 h2 h3 => h x y ⟨w, ⟨z, h1, h2⟩, h3⟩,
    fun h x y ⟨w, ⟨z, h1, h2⟩, h3⟩ => h x z w y h1 h2 h3⟩

/-- L3 in terms of its four alternatives (Gilboa, p. 97). -/
theorem claim_7_4_L3_meaning (P : X → X → Prop) :
    AxiomL3 P ↔ ∀ x z w y, P x z → P z w → Indiff P w y → P x y :=
  ⟨fun h x z w y h1 h2 h3 => h x y ⟨w, ⟨z, h1, h2⟩, h3⟩,
    fun h x y ⟨w, ⟨z, h1, h2⟩, h3⟩ => h x z w y h1 h2 h3⟩

/-- L4 in terms of its four alternatives (Gilboa, p. 97). -/
theorem claim_7_4_L4_meaning (P : X → X → Prop) :
    AxiomL4 P ↔ ∀ x z w y, Indiff P x z → P z w → P w y → P x y :=
  ⟨fun h x z w y h1 h2 h3 => h x y ⟨w, ⟨z, h1, h2⟩, h3⟩,
    fun h x y ⟨w, ⟨z, h1, h2⟩, h3⟩ => h x z w y h1 h2 h3⟩

/-- `I` is reflexive when `P` is irreflexive (Gilboa, p. 97). -/
theorem claim_7_4_I_refl (h : AxiomL1 P) (x : X) : Indiff P x x := ⟨h x, h x⟩

/-- `I` is always symmetric. -/
theorem indiff_symm {x y : X} (h : Indiff P x y) : Indiff P y x := ⟨h.2, h.1⟩

/-- L2 implies transitivity of an irreflexive `P` (Gilboa, p. 97). -/
theorem claim_7_4_trans_of_L2 (h1 : AxiomL1 P) (h2 : AxiomL2 P) : TransitivePref P :=
  fun _ y _ hxy hyz => h2 _ _ ⟨y, ⟨y, hxy, claim_7_4_I_refl h1 y⟩, hyz⟩

/-- L3 implies transitivity of an irreflexive `P` (Gilboa, p. 97). -/
theorem claim_7_4_trans_of_L3 (h1 : AxiomL1 P) (h3 : AxiomL3 P) : TransitivePref P :=
  fun _ y z hxy hyz => h3 _ _ ⟨z, ⟨y, hxy, hyz⟩, claim_7_4_I_refl h1 z⟩

/-- L4 implies transitivity of an irreflexive `P`. -/
theorem trans_of_L4 (h1 : AxiomL1 P) (h4 : AxiomL4 P) : TransitivePref P :=
  fun x y _ hxy hyz => h4 _ _ ⟨y, ⟨x, claim_7_4_I_refl h1 x, hxy⟩, hyz⟩

/-- **L3 and L4 are equivalent** for every irreflexive relation. The book says that each follows
from the other together with L2 (Gilboa, pp. 97-98); L2 is not needed. -/
theorem claim_7_4_L3_iff_L4 (h1 : AxiomL1 P) : AxiomL3 P ↔ AxiomL4 P := by
  constructor
  · intro h3
    have ht := claim_7_4_trans_of_L3 h1 h3
    rintro x y ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
    by_contra hxy
    by_cases hyx : P y x
    · exact hxz.2 (ht _ _ _ hzw (ht _ _ _ hwy hyx))
    · exact hxz.2 (h3 _ _ ⟨y, ⟨w, hzw, hwy⟩, hyx, hxy⟩)
  · intro h4
    have ht := trans_of_L4 h1 h4
    rintro x y ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
    by_contra hxy
    by_cases hyx : P y x
    · exact hwy.2 (ht _ _ _ hyx (ht _ _ _ hxz hzw))
    · exact hwy.2 (h4 _ _ ⟨z, ⟨x, ⟨hyx, hxy⟩, hxz⟩, hzw⟩)

/-- The two implications as the book states them (Gilboa, pp. 97-98). -/
theorem claim_7_4_L4_redundant (h1 : AxiomL1 P) :
    (AxiomL2 P ∧ AxiomL3 P → AxiomL4 P) ∧ (AxiomL2 P ∧ AxiomL4 P → AxiomL3 P) :=
  ⟨fun h => (claim_7_4_L3_iff_L4 h1).mp h.2, fun h => (claim_7_4_L3_iff_L4 h1).mpr h.2⟩

/-- **Necessity of the axioms** (Gilboa, pp. 96-97), on any set: a relation represented with a
nonnegative constant just noticeable difference is a semi-order. -/
theorem semiorder_of_jnd {u : X → ℝ} {d : ℝ} (hd : 0 ≤ d) (hu : JndRepresents u d P) :
    IsSemiorder P := by
  have hI : ∀ {x y}, Indiff P x y → u x - u y ≤ d ∧ u y - u x ≤ d := fun h =>
    ⟨not_lt.mp fun h' => h.1 ((hu _ _).mpr h'), not_lt.mp fun h' => h.2 ((hu _ _).mpr h')⟩
  refine ⟨fun x h => ?_, ?_, ?_⟩
  · have := (hu x x).mp h
    linarith
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    have h1 := (hu _ _).mp h1
    have h3 := (hu _ _).mp h3
    exact (hu _ _).mpr (by linarith [(hI h2).2])
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    have h1 := (hu _ _).mp h1
    have h2 := (hu _ _).mp h2
    exact (hu _ _).mpr (by linarith [(hI h3).2])

/-- The axioms L1, L2 and L3 are necessary for an L-representation (Gilboa, pp. 96-97). The set
of alternatives need not be finite. -/
theorem claim_7_4_axioms_necessary {u : X → ℝ} (hu : LRepresents u P) :
    AxiomL1 P ∧ AxiomL2 P ∧ AxiomL3 P :=
  have h := semiorder_of_jnd zero_le_one hu
  ⟨h.l1, h.l2, h.l3⟩

/-- The threshold relation on the real line is a semi-order whose indifference is not transitive:
`0 I 1` and `1 I 2`, but `2 P 0`. -/
theorem claim_7_4_I_not_transitive :
    IsSemiorder (fun x y : ℝ => 1 < x - y) ∧
      ¬ TransitivePref (Indiff fun x y : ℝ => 1 < x - y) := by
  refine ⟨semiorder_of_jnd (u := id) zero_le_one fun _ _ => Iff.rfl, fun h => ?_⟩
  have := (h 0 1 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).2
  norm_num at this

/-- **Pareto domination** in the plane (Gilboa, p. 97) is transitive but satisfies neither L2 nor
L3. In Mathlib's product order `y < x` says that `x` is at least as large in both coordinates and
differs from `y`. -/
theorem claim_7_4_pareto :
    AxiomL1 (fun x y : ℝ × ℝ => y < x) ∧ TransitivePref (fun x y : ℝ × ℝ => y < x) ∧
      ¬ AxiomL2 (fun x y : ℝ × ℝ => y < x) ∧ ¬ AxiomL3 (fun x y : ℝ × ℝ => y < x) := by
  refine ⟨fun x => lt_irrefl x, fun _ _ _ h1 h2 => h2.trans h1, fun h => ?_, fun h => ?_⟩
  · have := h (1, 0) (-1, 4) ⟨(-1, 5), ⟨(0, 0), ?_, ?_, ?_⟩, ?_⟩
    all_goals norm_num [Prod.lt_iff] at *
  · have := h (2, 0) (-1, 5) ⟨(0, 0), ⟨(1, 0), ?_, ?_⟩, ?_, ?_⟩
    all_goals norm_num [Prod.lt_iff] at *

/-- The same holds when domination is strict in both coordinates. -/
theorem claim_7_4_pareto_strict :
    TransitivePref (fun x y : ℝ × ℝ => y.1 < x.1 ∧ y.2 < x.2) ∧
      ¬ AxiomL2 (fun x y : ℝ × ℝ => y.1 < x.1 ∧ y.2 < x.2) ∧
      ¬ AxiomL3 (fun x y : ℝ × ℝ => y.1 < x.1 ∧ y.2 < x.2) := by
  refine ⟨fun _ _ _ h1 h2 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩, fun h => ?_, fun h => ?_⟩
  · have := h (1, 1) (-2, 4) ⟨(-1, 5), ⟨(0, 0), ?_, ?_, ?_⟩, ?_⟩
    all_goals norm_num at *
  · have := h (2, 2) (-1, 5) ⟨(0, 0), ⟨(1, 1), ?_, ?_⟩, ?_, ?_⟩
    all_goals norm_num at *

/-- L2 does not follow from L1 and L3: two unrelated pairs. -/
theorem claim_7_4_L2_independent :
    AxiomL1 TwoPlusTwo ∧ AxiomL3 TwoPlusTwo ∧ ¬ AxiomL2 TwoPlusTwo := by
  rw [claim_7_4_L2_meaning, claim_7_4_L3_meaning]
  unfold AxiomL1 Indiff IndifferenceFromStrict TwoPlusTwo
  refine ⟨by decide, ?_, fun h => ?_⟩
  · rintro _ _ w y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (h | h) <;> exact absurd h.1 (by decide)
  exact absurd (h 0 1 2 3) (by decide)

/-- The chain `2 P 1 P 0` with a fourth alternative unrelated to it. -/
def ThreePlusOne (x y : Fin 4) : Prop := y < x ∧ x ≠ 3

/-- L3 does not follow from L1 and L2: dropping it gives a strictly larger family, the interval
relations (Gilboa, p. 98). -/
theorem claim_7_4_L3_independent :
    IsIntervalOrder ThreePlusOne ∧ ¬ AxiomL3 ThreePlusOne := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold AxiomL1 ThreePlusOne
    decide
  · rw [claim_7_4_L2_meaning]
    unfold Indiff IndifferenceFromStrict ThreePlusOne
    decide
  · rw [claim_7_4_L3_meaning]
    unfold Indiff IndifferenceFromStrict ThreePlusOne
    exact fun h => absurd (h 2 1 0 3) (by decide)

/-- Every semi-order is an interval relation. -/
theorem IsSemiorder.toIntervalOrder (h : IsSemiorder P) : IsIntervalOrder P := ⟨h.l1, h.l2⟩

/-- **Indirectly revealed preference**, `Q = P I ∪ I P` (Gilboa, p. 98). -/
def IndirectPref (P : X → X → Prop) (x y : X) : Prop :=
  Relation.Comp P (Indiff P) x y ∨ Relation.Comp (Indiff P) P x y

/-- `Q` in terms of a third alternative (Gilboa, p. 98). -/
theorem claim_7_4_Q_meaning (P : X → X → Prop) (x y : X) :
    IndirectPref P x y ↔ ∃ z, (P x z ∧ Indiff P z y) ∨ (Indiff P x z ∧ P z y) := by
  unfold IndirectPref Relation.Comp
  rw [exists_or]

/-- Direct preference is contained in indirect preference. -/
theorem indirectPref_of_pref (h1 : AxiomL1 P) {x y : X} (h : P x y) : IndirectPref P x y :=
  Or.inl ⟨y, h, claim_7_4_I_refl h1 y⟩

/-- For an irreflexive and transitive `P`, indirect preference holds exactly when some third
alternative is strictly below `x` but not `y`, or strictly above `y` but not `x`. -/
theorem indirectPref_iff_trace (h1 : AxiomL1 P) (ht : TransitivePref P) (x y : X) :
    IndirectPref P x y ↔ (∃ z, P x z ∧ ¬ P y z) ∨ ∃ z, P z y ∧ ¬ P z x := by
  constructor
  · rintro (⟨z, h, hI⟩ | ⟨z, hI, h⟩)
    · exact Or.inl ⟨z, h, hI.2⟩
    · exact Or.inr ⟨z, h, hI.2⟩
  · rintro (⟨z, h, hn⟩ | ⟨z, h, hn⟩)
    · by_cases hzy : P z y
      · exact indirectPref_of_pref h1 (ht _ _ _ h hzy)
      · exact Or.inl ⟨z, h, hzy, hn⟩
    · by_cases hxz : P x z
      · exact indirectPref_of_pref h1 (ht _ _ _ hxz h)
      · exact Or.inr ⟨z, ⟨hxz, hn⟩, h⟩

/-- The absence of a reversed indirect preference compares the alternatives below and above: this
is the weak order associated with a semi-order. -/
theorem not_indirectPref_iff (h1 : AxiomL1 P) (ht : TransitivePref P) (x y : X) :
    WeakFromStrict (IndirectPref P) x y ↔ (∀ z, P y z → P x z) ∧ ∀ z, P z x → P z y := by
  unfold WeakFromStrict
  rw [indirectPref_iff_trace h1 ht]
  push Not
  rfl

/-- The sets of alternatives below two given ones are nested in an interval relation. -/
theorem IsIntervalOrder.nested (h : IsIntervalOrder P) {x y a b : X} (hxa : P x a)
    (hya : ¬ P y a) (hyb : P y b) : P x b := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  by_cases hay : P a y
  · exact ht _ _ _ hxa (ht _ _ _ hay hyb)
  · exact h.l2 _ _ ⟨y, ⟨a, hxa, hay, hya⟩, hyb⟩

/-- Indirect preference is asymmetric for a semi-order. -/
theorem IsSemiorder.indirect_asymm (h : IsSemiorder P) : AsymmetricPref (IndirectPref P) := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  have hi := h.toIntervalOrder
  have key : ∀ {x y a b : X}, P x a → ¬ P y a → P b x → P b y := by
    intro x y a b hxa hya hbx
    by_cases hay : P a y
    · exact ht _ _ _ hbx (ht _ _ _ hxa hay)
    · exact h.l3 _ _ ⟨a, ⟨x, hbx, hxa⟩, hay, hya⟩
  have key' : ∀ {x y a b : X}, P b y → ¬ P b x → P a x → P a y := by
    intro x y a b hby hbx hax
    by_cases hay : P a y
    · exact hay
    · exact absurd (hi.nested hby hay hax) hbx
  intro x y hxy hyx
  rw [indirectPref_iff_trace h.l1 ht] at hxy hyx
  rcases hxy with ⟨a, hxa, hya⟩ | ⟨a, hay, hax⟩ <;> rcases hyx with ⟨b, hyb, hxb⟩ | ⟨b, hbx, hby⟩
  · exact hxb (hi.nested hxa hya hyb)
  · exact hby (key hxa hya hbx)
  · exact hax (key hyb hxb hay)
  · exact hby (key' hay hax hbx)

/-- **`Q` is the strict part of a weak order** when `P` is a semi-order (Gilboa, p. 98). The weak
order is the denial of the reversed `Q`; it is complete and transitive, its strict part is `Q`,
and its indifference is the absence of `Q` in both directions. The set need not be finite. -/
theorem claim_7_4_Q_weak_order (h : IsSemiorder P) :
    Rational (WeakFromStrict (IndirectPref P)) ∧
      Strict (WeakFromStrict (IndirectPref P)) = IndirectPref P ∧
      Indifferent (WeakFromStrict (IndirectPref P)) = Indiff (IndirectPref P) := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  refine proposition_1_10 h.indirect_asymm fun x y z hxy => ?_
  by_contra hno
  push Not at hno
  have h1 := (not_indirectPref_iff h.l1 ht y z).mp hno.1
  have h2 := (not_indirectPref_iff h.l1 ht z x).mp hno.2
  exact (not_indirectPref_iff h.l1 ht y x).mpr
    ⟨fun t hh => h1.1 t (h2.1 t hh), fun t hh => h2.2 t (h1.2 t hh)⟩ hxy

/-- Indirect preference can hold where direct preference is absent (Gilboa, p. 98): on the real
line with threshold one, `1 I 0`, but `1 P (-1/2)` and `(-1/2) I 0`, so that `1 Q 0`. -/
theorem claim_7_4_Q_example :
    Indiff (fun x y : ℝ => 1 < x - y) 1 0 ∧ IndirectPref (fun x y : ℝ => 1 < x - y) 1 0 :=
  ⟨⟨by norm_num, by norm_num⟩, Or.inl ⟨-1 / 2, by norm_num, by norm_num, by norm_num⟩⟩

/-- For an interval relation that is not a semi-order `Q` need not be asymmetric, so L3 cannot be
dropped from the claim on p. 98. -/
theorem claim_7_4_Q_needs_L3 :
    IsIntervalOrder ThreePlusOne ∧ IndirectPref ThreePlusOne 1 3 ∧
      IndirectPref ThreePlusOne 3 1 := by
  refine ⟨claim_7_4_L3_independent.1, Or.inl ⟨0, ?_, ?_⟩, Or.inr ⟨2, ?_, ?_⟩⟩ <;>
  · unfold ThreePlusOne
    try unfold Indiff IndifferenceFromStrict
    decide

end Gilboa.UtilitySemiorders

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Luce's theorem and interval relations

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1, pp. 97-99.
Theorem 2: on a finite set the semi-orders are exactly the relations represented by a utility with
the constant just noticeable difference one. The book gives no proof. The stronger statement of
comment 3 (p. 98), that the same utility also ranks the indirect preference `Q`, is proved here
directly: alternatives are added in increasing order of the weak order associated with `Q`, and
every new utility is placed strictly between the finitely many lower and upper bounds that the
earlier ones impose. No two utilities differ by exactly one at any stage.

The file also has the representation of interval relations on finite sets (comment 2) and the
obstacles on infinite sets (comment 4).
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop}

/-- Alternatives not separated by `Q` in either direction have the same strict comparisons. -/
theorem luce_same_trace (h : IsSemiorder P) {a b : X} (hab : ¬ IndirectPref P a b)
    (hba : ¬ IndirectPref P b a) (x : X) : (P a x ↔ P b x) ∧ (P x a ↔ P x b) := by
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  have h1 := (not_indirectPref_iff h.l1 ht b a).mp hab
  have h2 := (not_indirectPref_iff h.l1 ht a b).mp hba
  exact ⟨⟨h1.1 x, h2.1 x⟩, ⟨h2.2 x, h1.2 x⟩⟩

/-- The inductive construction for Theorem 2. On every finite set of alternatives there is a
utility that represents `P` with threshold one, never with a difference of exactly one, and that
also represents `Q`. The function `f` is a utility for the weak order associated with `Q`. -/
theorem luce_finset (h : IsSemiorder P) {f : X → ℝ}
    (hf : ∀ x y, IndirectPref P x y ↔ f y < f x) (s : Finset X) :
    ∃ u : X → ℝ, ∀ x ∈ s, ∀ y ∈ s, (P x y → u y + 1 < u x) ∧ (¬ P x y → u x < u y + 1) ∧
      (f y < f x → u y < u x) ∧ (f y = f x → u y = u x) := by
  classical
  have ht := claim_7_4_trans_of_L2 h.l1 h.l2
  have hup : ∀ {x y : X}, f y ≤ f x → (∀ z, P y z → P x z) ∧ ∀ z, P z x → P z y := fun hxy =>
    (not_indirectPref_iff h.l1 ht _ _).mp fun hq => absurd ((hf _ _).mp hq) (not_lt.mpr hxy)
  have hPf : ∀ {x y : X}, P x y → f y < f x := fun hxy =>
    (hf _ _).mp (indirectPref_of_pref h.l1 hxy)
  induction s using Finset.induction_on_max_value f with
  | empty => exact ⟨fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha hmax ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨t, h1, h2, h3, h4⟩ : ∃ t : ℝ, (∀ x ∈ s, P a x → u x + 1 < t) ∧
        (∀ x ∈ s, ¬ P a x → t < u x + 1) ∧ (∀ x ∈ s, f x < f a → u x < t) ∧
        ∀ x ∈ s, f x = f a → u x = t := by
      by_cases hb : ∃ b ∈ s, f b = f a
      · obtain ⟨b, hb, he⟩ := hb
        have hP : ∀ x, P a x ↔ P b x := fun x => ⟨(hup he.ge).1 x, (hup he.le).1 x⟩
        exact ⟨u b, fun x hx hax => (hu b hb x hx).1 ((hP x).mp hax),
          fun x hx hax => (hu b hb x hx).2.1 fun h' => hax ((hP x).mpr h'),
          fun x hx hlt => (hu b hb x hx).2.2.1 (he ▸ hlt),
          fun x hx heq => (hu b hb x hx).2.2.2 (heq.trans he.symm)⟩
      · push Not at hb
        obtain ⟨t, hlo, hhi⟩ := Finset.exists_between'
          (s.image u ∪ (s.filter fun x => P a x).image fun x => u x + 1)
          ((s.filter fun x => ¬ P a x).image fun x => u x + 1) (by
            intro p hp q hq
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_filter] at hy
            rcases Finset.mem_union.mp hp with hp | hp
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
              exact (hu x hx y hy.1).2.1 fun hxy => hy.2 ((hup (hmax x hx)).1 y hxy)
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
              rw [Finset.mem_filter] at hx
              have hlt : f x < f y := lt_of_not_ge fun hle => hy.2 ((hup hle).2 a hx.2)
              linarith [(hu y hy.1 x hx.1).2.2.1 hlt])
        exact ⟨t, fun x hx hax => hlo _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩, rfl⟩)),
          fun x hx hax => hhi _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hax⟩, rfl⟩),
          fun x hx _ => hlo _ (Finset.mem_union_left _ (Finset.mem_image_of_mem u hx)),
          fun x hx he => absurd he (hb x hx)⟩
    have hne : ∀ x ∈ s, x ≠ a := fun x hx he => ha (he ▸ hx)
    refine ⟨Function.update u a t, fun x hx y hy => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs <;>
      rcases Finset.mem_insert.mp hy with rfl | hys
    · exact ⟨fun hp => absurd hp (h.l1 _), fun _ => by linarith,
        fun hlt => absurd hlt (lt_irrefl _), fun _ => rfl⟩
    · rw [Function.update_self, Function.update_of_ne (hne y hys)]
      exact ⟨h1 y hys, h2 y hys, h3 y hys, h4 y hys⟩
    · rw [Function.update_self, Function.update_of_ne (hne x hxs)]
      have hle : u x ≤ t := (hmax x hxs).lt_or_eq.elim (fun h' => (h3 x hxs h').le)
        fun h' => (h4 x hxs h').le
      exact ⟨fun hp => absurd (hPf hp) (not_lt.mpr (hmax x hxs)), fun _ => by linarith,
        fun hlt => absurd hlt (not_lt.mpr (hmax x hxs)), fun he => (h4 x hxs he.symm).symm⟩
    · rw [Function.update_of_ne (hne x hxs), Function.update_of_ne (hne y hys)]
      exact hu x hxs y hys

/-- **Theorem 2 with indirect preference** (Gilboa, comment 3, pp. 98-99). A semi-order on a
finite set has an L-representation by a function that simultaneously represents `Q`. Moreover no
two utilities need differ by exactly the just noticeable difference. -/
theorem theorem_2_indirect [Finite X] (h : IsSemiorder P) :
    ∃ u : X → ℝ, (∀ x y, P x y ↔ 1 < u x - u y) ∧
      (∀ x y, IndirectPref P x y ↔ 0 < u x - u y) ∧ ∀ x y, u x - u y ≠ 1 := by
  classical
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨hr, hs, _⟩ := claim_7_4_Q_weak_order h
  obtain ⟨f, hf⟩ := claim_7_2_finite hr
  have hf' : ∀ x y, IndirectPref P x y ↔ f y < f x := fun x y => by
    rw [← strict_iff_utility_lt hf x y, hs]
  obtain ⟨u, hu⟩ := luce_finset h hf' Finset.univ
  have hu := fun x y => hu x (Finset.mem_univ x) y (Finset.mem_univ y)
  refine ⟨u, fun x y => ⟨fun hp => ?_, fun hlt => ?_⟩, fun x y => ⟨fun hq => ?_, fun hlt => ?_⟩,
    fun x y he => ?_⟩
  · linarith [(hu x y).1 hp]
  · by_contra hp
    linarith [(hu x y).2.1 hp]
  · linarith [(hu x y).2.2.1 ((hf' x y).mp hq)]
  · refine (hf' x y).mpr (lt_of_not_ge fun hle => ?_)
    rcases hle.lt_or_eq with h' | h'
    · linarith [(hu y x).2.2.1 h']
    · linarith [(hu y x).2.2.2 h']
  · by_cases hp : P x y
    · linarith [(hu x y).1 hp]
    · linarith [(hu x y).2.1 hp]

/-- **Theorem 2** (Luce; Gilboa, p. 97). On a finite set a relation is a semi-order if and only if
some real-valued function L-represents it. -/
theorem theorem_2 [Finite X] (P : X → X → Prop) :
    IsSemiorder P ↔ ∃ u : X → ℝ, LRepresents u P :=
  ⟨fun h => (theorem_2_indirect h).imp fun _ hu => hu.1,
    fun ⟨_, hu⟩ => semiorder_of_jnd zero_le_one hu⟩

/-- Every L-representation, on any set, respects indirect preference in one direction: `x Q y`
implies `u x > u y`. -/
theorem claim_7_4_Q_sound {u : X → ℝ} (hu : LRepresents u P) {x y : X}
    (h : IndirectPref P x y) : 0 < u x - u y := by
  rcases h with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · have h3 := (hu _ _).mp h1
    have h4 := not_lt.mp fun h' => h2.2 ((hu _ _).mpr h')
    linarith
  · have h3 := (hu _ _).mp h2
    have h4 := not_lt.mp fun h' => h1.2 ((hu _ _).mpr h')
    linarith

/-- The converse can fail, so the simultaneous representation of `Q` is a property of a suitable
choice of `u` and not of every L-representation. -/
theorem claim_7_4_Q_not_automatic :
    ∃ (P : Bool → Bool → Prop) (u : Bool → ℝ), LRepresents u P ∧
      ¬ ∀ x y, IndirectPref P x y ↔ 0 < u x - u y := by
  refine ⟨fun _ _ => False, fun b => if b then 1 / 2 else 0, ?_, fun h => ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num
  · have := (h true false).mpr (by norm_num)
    rcases this with ⟨_, h1, _⟩ | ⟨_, _, h1⟩ <;> exact h1

/-- `b` and `e` represent `P` by intervals `[b x, e x]`: strict preference means that the whole
interval of `x` lies above that of `y` (Gilboa, p. 98). -/
def IntervalRepresents (b e : X → ℝ) (P : X → X → Prop) : Prop :=
  (∀ x, b x ≤ e x) ∧ ∀ x y, P x y ↔ e y < b x

/-- The comparison of end points says that every point of the interval of `x` exceeds every point
of the interval of `y` (Gilboa, p. 98). -/
theorem claim_7_4_interval_meaning {b e : X → ℝ} (h : IntervalRepresents b e P) (x y : X) :
    P x y ↔ ∀ s ∈ Set.Icc (b x) (e x), ∀ t ∈ Set.Icc (b y) (e y), t < s := by
  rw [h.2]
  exact ⟨fun hlt s hs t ht => ht.2.trans_lt (hlt.trans_le hs.1),
    fun hall => hall _ ⟨le_rfl, h.1 x⟩ _ ⟨h.1 y, le_rfl⟩⟩

/-- A relation represented by intervals is an interval relation, on any set. -/
theorem intervalOrder_of_represents {b e : X → ℝ} (h : IntervalRepresents b e P) :
    IsIntervalOrder P := by
  refine ⟨fun x hx => absurd ((h.2 x x).mp hx) (not_lt.mpr (h.1 x)), ?_⟩
  rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
  have h1 := (h.2 _ _).mp h1
  have h3 := (h.2 _ _).mp h3
  have h2 := not_lt.mp fun h' => h2.2 ((h.2 _ _).mpr h')
  exact (h.2 _ _).mpr (h3.trans_le (h2.trans h1.le))

/-- **Fishburn's theorem** (Gilboa, comment 2, p. 98): on a finite set a relation is an interval
relation if and only if it is represented by intervals. -/
theorem claim_7_4_fishburn [Finite X] (P : X → X → Prop) :
    IsIntervalOrder P ↔ ∃ b e : X → ℝ, IntervalRepresents b e P := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => intervalOrder_of_represents h⟩
  let b : X → ℝ := fun x => ({y | P x y}.ncard : ℝ)
  have hmax : ∀ y, ∃ m, ¬ P m y ∧ ∀ z, ¬ P z y → b z ≤ b m := fun y =>
    Set.exists_max_image {z | ¬ P z y} b (Set.toFinite _) ⟨y, h.l1 y⟩
  choose m hm hb using hmax
  refine ⟨b, fun y => b (m y), fun y => hb y y (h.l1 y), fun x y => ⟨fun hp => ?_, fun hlt => ?_⟩⟩
  · have hss : {z | P (m y) z} ⊂ {z | P x z} :=
      ⟨fun z hz => h.nested hp (hm y) hz, fun hsub => hm y (hsub hp)⟩
    exact Nat.cast_lt.mpr (Set.ncard_lt_ncard hss)
  · by_contra hp
    exact absurd (hb y x hp) (not_le.mpr hlt)

/-- **Formula (14)** (Gilboa, p. 98): `u` represents `P` with a just noticeable difference that
varies with the lower alternative. -/
def VariableJndRepresents (u δ : X → ℝ) (P : X → X → Prop) : Prop :=
  (∀ x, 0 ≤ δ x) ∧ ∀ x y, P x y ↔ δ y < u x - u y

/-- Interval representations and formula (14) are equivalent (Gilboa, p. 98), by `u = b` and
`δ = e - b`; conversely `b = u` and `e = u + δ`. -/
theorem claim_7_4_formula_14 (P : X → X → Prop) :
    (∀ b e : X → ℝ, IntervalRepresents b e P → VariableJndRepresents b (fun x => e x - b x) P) ∧
      ∀ u δ : X → ℝ, VariableJndRepresents u δ P →
        IntervalRepresents u (fun x => u x + δ x) P := by
  refine ⟨fun b e h => ⟨fun x => sub_nonneg.mpr (h.1 x), fun x y => (h.2 x y).trans ?_⟩,
    fun u δ h => ⟨fun x => le_add_of_nonneg_right (h.1 x), fun x y => (h.2 x y).trans ?_⟩⟩
  · exact (sub_lt_sub_iff_right _).symm
  · constructor <;> intro h' <;> linarith

/-- On a finite set the interval relations are the relations with a variable just noticeable
difference, as the semi-orders are those with a constant one (Gilboa, p. 98). -/
theorem claim_7_4_variable_and_constant [Finite X] (P : X → X → Prop) :
    (IsIntervalOrder P ↔ ∃ u δ : X → ℝ, VariableJndRepresents u δ P) ∧
      (IsSemiorder P ↔ ∃ u : X → ℝ, VariableJndRepresents u (fun _ => 1) P) := by
  constructor
  · rw [claim_7_4_fishburn]
    exact ⟨fun ⟨b, e, h⟩ => ⟨_, _, (claim_7_4_formula_14 P).1 b e h⟩,
      fun ⟨u, δ, h⟩ => ⟨_, _, (claim_7_4_formula_14 P).2 u δ h⟩⟩
  · rw [theorem_2]
    exact ⟨fun ⟨u, h⟩ => ⟨u, fun _ => zero_le_one, h⟩, fun ⟨u, h⟩ => ⟨u, h.2⟩⟩

/-- The strict part of a weak order is a semi-order, its absence of preference is the original
indifference, and its indirect preference is the strict preference itself. -/
theorem semiorder_of_rational {r : X → X → Prop} (hr : Rational r) :
    IsSemiorder (Strict r) ∧ IndirectPref (Strict r) = Strict r := by
  have hI : ∀ {x y}, Indiff (Strict r) x y → r x y ∧ r y x := fun {x y} h => by
    have h1 := h.1
    have h2 := h.2
    rw [proposition_1_9a hr.1] at h1 h2
    exact ⟨not_not.mp h2, not_not.mp h1⟩
  refine ⟨⟨fun x h => h.2 h.1, ?_, ?_⟩, ?_⟩
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    exact strict_weak_trans hr.2 (strict_weak_trans hr.2 h1 (hI h2).1) h3.1
  · rintro x y ⟨w, ⟨z, h1, h2⟩, h3⟩
    exact strict_weak_trans hr.2 (strict_weak_trans hr.2 h1 h2.1) (hI h3).1
  · funext x y
    refine propext ⟨?_, fun h => indirectPref_of_pref (fun x h => h.2 h.1) h⟩
    rintro (⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
    · exact strict_weak_trans hr.2 h1 (hI h2).1
    · exact weak_strict_trans hr.2 (hI h1).1 h2

/-- **The first difficulty on infinite sets** (Gilboa, p. 99): without separability the indirect
preference of a semi-order need not have any numerical representation. The strict lexicographic
order of the unit square is an example. -/
theorem claim_7_4_first_difficulty :
    IsSemiorder (Strict LexicographicPreference) ∧
      ¬ ∃ u : UnitSegment × UnitSegment → ℝ,
        ∀ x y, IndirectPref (Strict LexicographicPreference) x y ↔ 0 < u x - u y := by
  obtain ⟨h1, h2⟩ := semiorder_of_rational lexicographic_rational
  refine ⟨h1, fun ⟨u, hu⟩ => claim_7_1_debreu_not_representable ⟨u, fun x y => ?_⟩⟩
  have h := hu y x
  rw [h2, proposition_1_9a lexicographic_rational.1, sub_pos] at h
  rw [← not_lt, ← h, not_not]

/-- An infinite sequence of strict preferences lowers an L-representation by more than one at
each step. -/
theorem lRepresents_chain {u : X → ℝ} (hu : LRepresents u P) {x : ℕ → X}
    (hx : ∀ n, P (x n) (x (n + 1))) (n : ℕ) : u (x n) ≤ u (x 0) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (hu _ _).mp (hx n)
    push_cast
    linarith

/-- **The second difficulty on infinite sets** (Gilboa, p. 99): an infinite sequence
`x 0 P x 1 P ...` whose members are all strictly preferred to one alternative excludes an
L-representation. -/
theorem claim_7_4_second_difficulty {x : ℕ → X} {y : X} (hx : ∀ n, P (x n) (x (n + 1)))
    (hy : ∀ n, P (x n) y) : ¬ ∃ u : X → ℝ, LRepresents u P := by
  rintro ⟨u, hu⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (u (x 0) - u y)
  linarith [lRepresents_chain hu hx n, (hu _ _).mp (hy n)]

/-- The second difficulty occurs on a countable set, where the first one is absent: for the natural
numbers with a last element, smaller numbers being better, the relation is a semi-order, its
indirect preference has a utility, and it has no L-representation. -/
theorem claim_7_4_second_difficulty_example :
    IsSemiorder (fun x y : WithTop ℕ => x < y) ∧
      (∃ u : WithTop ℕ → ℝ,
        ∀ x y, IndirectPref (fun x y : WithTop ℕ => x < y) x y ↔ 0 < u x - u y) ∧
      ¬ ∃ u : WithTop ℕ → ℝ, LRepresents u fun x y : WithTop ℕ => x < y := by
  have hr : Rational fun x y : WithTop ℕ => x ≤ y :=
    ⟨fun x y => le_total x y, fun _ _ _ => le_trans⟩
  have hs : (Strict fun x y : WithTop ℕ => x ≤ y) = fun x y => x < y := by
    funext x y
    exact propext lt_iff_le_not_ge.symm
  have h := semiorder_of_rational hr
  rw [hs] at h
  refine ⟨h.1, ?_, claim_7_4_second_difficulty (x := fun n : ℕ => (n : WithTop ℕ)) (y := ⊤)
    (fun n => WithTop.coe_lt_coe.mpr n.lt_succ_self) fun n => WithTop.coe_lt_top n⟩
  have : Countable (WithTop ℕ) := inferInstanceAs (Countable (Option ℕ))
  obtain ⟨u, hu⟩ := claim_7_2_countable hr
  refine ⟨u, fun x y => ?_⟩
  rw [h.2, sub_pos, ← strict_iff_utility_lt hu x y, hs]

end Gilboa.UtilitySemiorders

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Uniqueness of a utility with a just noticeable difference

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1,
pp. 99-101. Two utilities whose ranges are the whole real line and which represent the same
semi-order with a constant just noticeable difference agree on every whole number of steps, and
after a common normalization they differ everywhere by less than one step.

The book assumes in addition that both functions represent the indirect preference `Q`. With full
range this follows from the representation of `P` (`claim_7_4_Q_of_full_range`), so it is not
assumed. The results are proved for arbitrary positive just noticeable differences `d` and `d'`;
the book's statements are the case `d = d' = 1`.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop} {u v : X → ℝ} {d d' : ℝ}

/-- With full range, a larger utility is revealed by a third alternative. -/
theorem jnd_lt_iff (hu : JndRepresents u d P) (hs : Function.Surjective u) (x y : X) :
    0 < u x - u y ↔ ∃ z, P x z ∧ ¬ P y z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hs (u y - d)
    refine ⟨z, (hu _ _).mpr (by linarith), fun hp => ?_⟩
    linarith [(hu _ _).mp hp]
  · rintro ⟨z, h1, h2⟩
    have h1 := (hu _ _).mp h1
    have h2 := not_lt.mp fun h' => h2 ((hu _ _).mpr h')
    linarith

/-- With full range every L-representation also represents the indirect preference `Q`, so the
second hypothesis on p. 99 follows from the first. -/
theorem claim_7_4_Q_of_full_range (hu : LRepresents u P) (hs : Function.Surjective u) (x y : X) :
    IndirectPref P x y ↔ 0 < u x - u y := by
  have h := semiorder_of_jnd zero_le_one hu
  rw [indirectPref_iff_trace h.l1 (claim_7_4_trans_of_L2 h.l1 h.l2)]
  constructor
  · rintro (h' | ⟨z, h1, h2⟩)
    · exact (jnd_lt_iff hu hs x y).mpr h'
    · have h1 := (hu _ _).mp h1
      have h2 := not_lt.mp fun h' => h2 ((hu _ _).mpr h')
      linarith
  · exact fun h' => Or.inl ((jnd_lt_iff hu hs x y).mp h')

/-- With full range, a difference of exactly one step is revealed by the relation. -/
theorem jnd_eq_iff (hu : JndRepresents u d P) (hs : Function.Surjective u) (x y : X) :
    u x - u y = d ↔ ¬ P x y ∧ ∀ z, 0 < u z - u x → P z y := by
  constructor
  · intro h
    refine ⟨fun hp => ?_, fun z hz => (hu _ _).mpr (by linarith)⟩
    linarith [(hu _ _).mp hp]
  · rintro ⟨h1, h2⟩
    have h1 := not_lt.mp fun h' => h1 ((hu _ _).mpr h')
    refine h1.antisymm (not_lt.mp fun hlt => ?_)
    obtain ⟨z, hz⟩ := hs ((u x + u y + d) / 2)
    have := (hu _ _).mp (h2 z (by linarith))
    linarith

/-- Two representations of one relation, both with full range, rank all alternatives alike. -/
theorem jnd_same_order (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    0 < u x - u y ↔ 0 < v x - v y := by
  rw [jnd_lt_iff hu hsu, jnd_lt_iff hv hsv]

/-- **One step** (Gilboa, p. 99) for arbitrary just noticeable differences. -/
theorem jnd_same_step (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    u x - u y = d ↔ v x - v y = d' := by
  rw [jnd_eq_iff hu hsu, jnd_eq_iff hv hsv]
  simp only [jnd_same_order hu hv hsu hsv]

/-- The transformation between two representations: strictly increasing, onto, and carrying steps
of the first to steps of the second. The hypothesis `hφ` names the transformation, so that one
function can serve for several relations. -/
theorem jnd_transform_props (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {φ : ℝ → ℝ}
    (hφ : ∀ x, v x = φ (u x)) :
    StrictMono φ ∧ Function.Surjective φ ∧ ∀ t, φ (t + d) = φ t + d' := by
  refine ⟨fun s t hst => ?_, fun s => ?_, fun t => ?_⟩
  · obtain ⟨x, rfl⟩ := hsu s
    obtain ⟨y, rfl⟩ := hsu t
    rw [← hφ, ← hφ]
    exact sub_pos.mp ((jnd_same_order hu hv hsu hsv y x).mp (sub_pos.mpr hst))
  · obtain ⟨x, rfl⟩ := hsv s
    exact ⟨u x, (hφ x).symm⟩
  · obtain ⟨y, rfl⟩ := hsu t
    obtain ⟨x, hx⟩ := hsu (u y + d)
    rw [← hx, ← hφ, ← hφ]
    linarith [(jnd_same_step hu hv hsu hsv x y).mp (by linarith)]

/-- Two representations with full range are related by a function. -/
theorem jnd_exists_transform (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) :
    ∃ φ : ℝ → ℝ, ∀ x, v x = φ (u x) := by
  have hsu' := hsu
  choose g hg using hsu'
  refine ⟨fun t => v (g t), fun x => ?_⟩
  have h := hg (u x)
  have h1 := jnd_same_order hu hv hsu hsv x (g (u x))
  have h2 := jnd_same_order hu hv hsu hsv (g (u x)) x
  rw [h, sub_self] at h1 h2
  exact le_antisymm (sub_nonpos.mp (not_lt.mp fun h' => lt_irrefl _ (h1.mpr h')))
    (sub_nonpos.mp (not_lt.mp fun h' => lt_irrefl _ (h2.mpr h')))

/-- **The exact degree of uniqueness.** Let `u` represent `P` with step `d` and have full range.
Then `v` represents `P` with step `d'` and has full range if and only if `v = φ ∘ u` for a
strictly increasing function `φ` from the line onto itself with `φ (t + d) = φ t + d'`. -/
theorem claim_7_4_uniqueness_exact (hu : JndRepresents u d P) (hsu : Function.Surjective u)
    (v : X → ℝ) (d' : ℝ) :
    (JndRepresents v d' P ∧ Function.Surjective v) ↔
      ∃ φ : ℝ → ℝ, StrictMono φ ∧ Function.Surjective φ ∧ (∀ t, φ (t + d) = φ t + d') ∧
        ∀ x, v x = φ (u x) := by
  constructor
  · rintro ⟨hv, hsv⟩
    obtain ⟨φ, hφ⟩ := jnd_exists_transform hu hv hsu hsv
    obtain ⟨h1, h2, h3⟩ := jnd_transform_props hu hv hsu hsv hφ
    exact ⟨φ, h1, h2, h3, hφ⟩
  · rintro ⟨φ, h1, h2, h3, hφ⟩
    refine ⟨fun x y => ?_, fun s => ?_⟩
    · rw [hu x y, hφ, hφ, lt_sub_iff_add_lt', lt_sub_iff_add_lt', ← h3, h1.lt_iff_lt]
    · obtain ⟨t, rfl⟩ := h2 s
      obtain ⟨x, rfl⟩ := hsu t
      exact ⟨x, hφ x⟩

/-- The transformation carries every whole number of steps to the same number of steps. -/
theorem jnd_transform_int {φ : ℝ → ℝ} (h : ∀ t, φ (t + d) = φ t + d') (k : ℤ) (t : ℝ) :
    φ (t + k * d) = φ t + k * d' := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ n ih =>
    have h1 := h (t + n * d)
    have h2 := ih t
    push_cast at h2 ⊢
    rw [show t + (n + 1) * d = t + n * d + d by ring, h1, h2]
    ring
  | pred n ih =>
    have h1 := h (t + (-n - 1) * d)
    have h2 := ih t
    push_cast at h2 ⊢
    rw [show t + (-n - 1) * d + d = t + -n * d by ring, h2] at h1
    linarith

/-- Whole numbers of steps are the same for two representations with full range: equality,
exceeding and falling short of `k` steps are all preserved. -/
theorem jnd_same_int (hu : JndRepresents u d P) (hv : JndRepresents v d' P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (k : ℤ) (x y : X) :
    (u x - u y = k * d ↔ v x - v y = k * d') ∧ (k * d < u x - u y ↔ k * d' < v x - v y) ∧
      (u x - u y < k * d ↔ v x - v y < k * d') := by
  obtain ⟨φ, hφ⟩ := jnd_exists_transform hu hv hsu hsv
  obtain ⟨h1, _, h3⟩ := jnd_transform_props hu hv hsu hsv hφ
  have hk := jnd_transform_int h3 k (u y)
  rw [hφ x, hφ y]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', ← hk, h1.injective.eq_iff]
  · rw [lt_sub_iff_add_lt', lt_sub_iff_add_lt', ← hk, h1.lt_iff_lt]
  · rw [sub_lt_iff_lt_add', sub_lt_iff_lt_add', ← hk, h1.lt_iff_lt]

/-- **Differences of one** (Gilboa, p. 99): two L-representations with full range agree on which
differences are exactly one. -/
theorem claim_7_4_unique_one (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    u x - u y = 1 ↔ v x - v y = 1 :=
  jnd_same_step hu hv hsu hsv x y

/-- **Integer differences** (Gilboa, p. 100): the same for every integer. -/
theorem claim_7_4_unique_int (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (k : ℤ) (x y : X) :
    u x - u y = k ↔ v x - v y = k := by
  simpa using (jnd_same_int hu hv hsu hsv k x y).1

/-- **Differences between consecutive integers** (Gilboa, p. 100). -/
theorem claim_7_4_unique_between (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (k : ℤ) (x y : X) :
    (k < u x - u y ∧ u x - u y < k + 1) ↔ (k < v x - v y ∧ v x - v y < k + 1) := by
  have h1 := (jnd_same_int hu hv hsu hsv k x y).2.1
  have h2 := (jnd_same_int hu hv hsu hsv (k + 1) x y).2.2
  push_cast at h1 h2
  rw [mul_one] at h1 h2
  rw [h1, h2]

/-- The book's instance: a difference between three and four (Gilboa, p. 100). -/
theorem claim_7_4_three_four (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    (3 < u x - u y ∧ u x - u y < 4) ↔ (3 < v x - v y ∧ v x - v y < 4) := by
  have h := claim_7_4_unique_between hu hv hsu hsv 3 x y
  norm_num at h
  exact h

/-- Full range matters in the last claim: on two alternatives the same relation has an
L-representation with a difference between three and four and one with a difference of two. -/
theorem claim_7_4_three_four_needs_range :
    ∃ (P : Bool → Bool → Prop) (u v : Bool → ℝ), LRepresents u P ∧ LRepresents v P ∧
      (3 < u true - u false ∧ u true - u false < 4) ∧ v true - v false = 2 := by
  refine ⟨fun x y => x = true ∧ y = false, fun b => if b then 7 / 2 else 0,
    fun b => if b then 2 else 0, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num
  · intro x y
    cases x <;> cases y <;> norm_num
  · norm_num
  · norm_num

/-- Two representations with the same step `d` and full range measure every difference of utility
alike up to less than one step. -/
theorem jnd_unique_diff (hd : 0 < d) (hu : JndRepresents u d P) (hv : JndRepresents v d P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) (x y : X) :
    |(u x - u y) - (v x - v y)| < d := by
  have hk := fun k => jnd_same_int hu hv hsu hsv k x y
  have h1 : ⌊(u x - u y) / d⌋ * d ≤ u x - u y := (le_div_iff₀ hd).mp (Int.floor_le _)
  have h2 : u x - u y < (⌊(u x - u y) / d⌋ + 1) * d :=
    (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  have h3 : ⌊(u x - u y) / d⌋ * d ≤ v x - v y :=
    not_lt.mp fun h => absurd ((hk _).2.2.mpr h) (not_lt.mpr h1)
  have h4 := (hk (⌊(u x - u y) / d⌋ + 1)).2.2.mp (by push_cast; exact h2)
  push_cast at h4
  rw [abs_lt]
  constructor <;> linarith

/-- **The normalization on p. 99** loses no generality: subtracting the utility of one alternative
from both functions gives them the common value zero there and keeps all hypotheses. -/
theorem claim_7_4_normalization (hu : JndRepresents u d P) (hsu : Function.Surjective u)
    (x₀ : X) : JndRepresents (fun x => u x - u x₀) d P ∧
      Function.Surjective (fun x => u x - u x₀) ∧ u x₀ - u x₀ = 0 := by
  refine ⟨fun x y => by rw [hu x y, sub_sub_sub_cancel_right], fun s => ?_, sub_self _⟩
  obtain ⟨x, hx⟩ := hsu (s + u x₀)
  exact ⟨x, by linarith⟩

/-- **The bound on p. 100**: two L-representations with full range that agree at one alternative
differ everywhere by less than one. -/
theorem claim_7_4_unique_bound (hu : LRepresents u P) (hv : LRepresents v P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {x₀ : X} (h0 : u x₀ = v x₀)
    (x : X) : |u x - v x| < 1 := by
  have h := jnd_unique_diff one_pos hu hv hsu hsv x x₀
  rwa [h0, sub_sub_sub_cancel_right] at h

/-- **The bound on p. 101** for a just noticeable difference `d > 0`: the supremum of the
differences of two normalized representations is at most `d`. -/
theorem claim_7_4_sup_bound (hd : 0 < d) (hu : JndRepresents u d P) (hv : JndRepresents v d P)
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {x₀ : X} (h0 : u x₀ = v x₀) :
    (∀ x, |u x - v x| < d) ∧ ⨆ x, |u x - v x| ≤ d := by
  have h : ∀ x, |u x - v x| < d := fun x => by
    have h := jnd_unique_diff hd hu hv hsu hsv x x₀
    rwa [h0, sub_sub_sub_cancel_right] at h
  have : Nonempty X := ⟨x₀⟩
  exact ⟨h, ciSup_le fun x => (h x).le⟩

/-- **The case of a zero just noticeable difference** (Gilboa, p. 101): the utility is only
ordinal. Every strictly increasing transformation of a representation is one again, and two
normalized representations with full range can be arbitrarily far apart. -/
theorem claim_7_4_zero_jnd :
    (∀ (X : Type) (P : X → X → Prop) (u : X → ℝ) (φ : ℝ → ℝ), JndRepresents u 0 P →
      StrictMono φ → JndRepresents (fun x => φ (u x)) 0 P) ∧
    ∃ (P : ℝ → ℝ → Prop) (u v : ℝ → ℝ), JndRepresents u 0 P ∧ JndRepresents v 0 P ∧
      Function.Surjective u ∧ Function.Surjective v ∧ u 0 = 0 ∧ v 0 = 0 ∧
        ∀ B : ℝ, ∃ x, B < |u x - v x| := by
  refine ⟨fun X P u φ hu hφ x y => ?_, fun x y => y < x, fun x => x, fun x => 2 * x, ?_, ?_,
    fun s => ⟨s, rfl⟩, fun s => ⟨s / 2, by ring⟩, rfl, by simp, fun B => ⟨|B| + 1, ?_⟩⟩
  · rw [hu x y, sub_pos, sub_pos, hφ.lt_iff_lt]
  · intro x y
    exact sub_pos.symm
  · intro x y
    constructor <;> intro h <;> linarith
  · rw [show |B| + 1 - 2 * (|B| + 1) = -(|B| + 1) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith [le_abs_self B]

/-- Repeating a function on the unit interval with a shift by one at each integer. -/
noncomputable def periodicExtension (ψ : ℝ → ℝ) (t : ℝ) : ℝ := ⌊t⌋ + ψ (Int.fract t)

/-- The periodic extension of an increasing continuous function of the unit interval onto itself
is strictly increasing, onto, commutes with the shift, and extends the given function. -/
theorem periodicExtension_props {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ (Set.Icc 0 1))
    (hc : ContinuousOn ψ (Set.Icc 0 1)) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) :
    StrictMono (periodicExtension ψ) ∧ Function.Surjective (periodicExtension ψ) ∧
      (∀ t, periodicExtension ψ (t + 1) = periodicExtension ψ t + 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, periodicExtension ψ t = ψ t := by
  have hmem : ∀ t : ℝ, Int.fract t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hlo : ∀ t : ℝ, 0 ≤ ψ (Int.fract t) := fun t => by
    rw [← h0]
    exact hm.monotoneOn ⟨le_rfl, zero_le_one⟩ (hmem t) (Int.fract_nonneg t)
  have hhi : ∀ t : ℝ, ψ (Int.fract t) < 1 := fun t => by
    rw [← h1]
    exact hm (hmem t) ⟨zero_le_one, le_rfl⟩ (Int.fract_lt_one t)
  refine ⟨fun s t hst => ?_, fun s => ?_, fun t => ?_, fun t ht => ?_⟩
  · unfold periodicExtension
    rcases (Int.floor_mono hst.le).lt_or_eq with h | h
    · have h' : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
      linarith [hhi s, hlo t]
    · rw [h]
      have hf : Int.fract s < Int.fract t := by
        unfold Int.fract
        rw [h]
        linarith
      linarith [hm (hmem s) (hmem t) hf]
  · obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc zero_le_one hc
      (show Int.fract s ∈ Set.Icc (ψ 0) (ψ 1) by rw [h0, h1]; exact hmem s)
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => by
      rw [h, h1] at hrs
      exact absurd hrs (Int.fract_lt_one s).ne'
    refine ⟨⌊s⌋ + r, ?_⟩
    unfold periodicExtension
    rw [Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hr.1, hr1⟩,
      Int.fract_eq_self.mpr ⟨hr.1, hr1⟩, hrs, add_zero]
    exact Int.floor_add_fract s
  · unfold periodicExtension
    rw [Int.floor_add_one, Int.fract_add_one]
    push_cast
    ring
  · unfold periodicExtension
    rcases ht.2.lt_or_eq with h | rfl
    · rw [Int.floor_eq_zero_iff.mpr ⟨ht.1, h⟩, Int.fract_eq_self.mpr ⟨ht.1, h⟩]
      simp
    · simp [h0, h1]

/-- **Freedom within one step** (Gilboa, p. 99). An L-representation with full range can be changed
on the alternatives with utility between zero and one by any increasing continuous function of
the unit interval onto itself: some other L-representation with full range has these values, and
it is normalized where the first one is. -/
theorem claim_7_4_free_on_unit (hu : LRepresents u P) (hsu : Function.Surjective u) {ψ : ℝ → ℝ}
    (hm : StrictMonoOn ψ (Set.Icc 0 1)) (hc : ContinuousOn ψ (Set.Icc 0 1)) (h0 : ψ 0 = 0)
    (h1 : ψ 1 = 1) : ∃ v : X → ℝ, LRepresents v P ∧ Function.Surjective v ∧
      ∀ x, u x ∈ Set.Icc (0 : ℝ) 1 → v x = ψ (u x) := by
  obtain ⟨h2, h3, h4, h5⟩ := periodicExtension_props hm hc h0 h1
  have h := (claim_7_4_uniqueness_exact hu hsu (fun x => periodicExtension ψ (u x)) 1).mpr
    ⟨_, h2, h3, h4, fun _ => rfl⟩
  exact ⟨_, h.1, h.2, fun x hx => h5 _ hx⟩

/-- A single just noticeable difference therefore does not determine the utility: two normalized
L-representations with full range of one semi-order can differ. -/
theorem claim_7_4_one_jnd_not_unique :
    ∃ (P : ℝ → ℝ → Prop) (u v : ℝ → ℝ), LRepresents u P ∧ LRepresents v P ∧
      Function.Surjective u ∧ Function.Surjective v ∧ u 0 = 0 ∧ v 0 = 0 ∧ u ≠ v := by
  have hu : LRepresents (fun x : ℝ => x) (fun x y => 1 < x - y) := fun _ _ => Iff.rfl
  have hs : Function.Surjective fun x : ℝ => x := fun s => ⟨s, rfl⟩
  obtain ⟨v, h1, h2, h3⟩ := claim_7_4_free_on_unit hu hs (ψ := fun t => t ^ 2)
    (fun s hs t _ hst => pow_lt_pow_left₀ hst hs.1 two_ne_zero) (by fun_prop) (by norm_num)
    (by norm_num)
  refine ⟨_, _, v, hu, h1, hs, h2, rfl, ?_, fun he => ?_⟩
  · rw [h3 0 ⟨le_rfl, zero_le_one⟩]
    norm_num
  · have := h3 (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [← congrFun he (1 / 2)] at this
    norm_num at this

/-- `n` successive strict preferences lead from `x` down to `y`. -/
def PrefSteps (P : X → X → Prop) : ℕ → X → X → Prop
  | 0 => fun x y => x = y
  | n + 1 => Relation.Comp P (PrefSteps P n)

/-- Under any L-representation, `n + 1` successive strict preferences add up to a difference of
utility above `n + 1`. -/
theorem prefSteps_lt (hu : LRepresents u P) (n : ℕ) :
    ∀ x y, PrefSteps P (n + 1) x y → (n : ℝ) + 1 < u x - u y := by
  induction n with
  | zero =>
    rintro x y ⟨z, h, rfl⟩
    simpa using (hu _ _).mp h
  | succ n ih =>
    rintro x y ⟨z, h, h'⟩
    have h1 := (hu _ _).mp h
    have h2 := ih z y h'
    push_cast
    linarith

/-- **Counting steps** (Gilboa, pp. 100-101). If the utility takes every value between those of
`y` and `x`, then `n + 1` successive strict preferences lead from `x` to `y` exactly when the
difference of utility exceeds `n + 1`. The left side uses only the relation. -/
theorem claim_7_4_count_steps (hu : LRepresents u P) (n : ℕ) :
    ∀ x y, (∀ t, u y ≤ t → t ≤ u x → ∃ z, u z = t) →
      (PrefSteps P (n + 1) x y ↔ (n : ℝ) + 1 < u x - u y) := by
  induction n with
  | zero =>
    intro x y _
    refine ⟨prefSteps_lt hu 0 x y, fun h => ⟨y, (hu _ _).mpr (by simpa using h), rfl⟩⟩
  | succ n ih =>
    intro x y hr
    refine ⟨prefSteps_lt hu (n + 1) x y, fun h => ?_⟩
    push_cast at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨z, hz⟩ := hr ((u x - 1 + (u y + n + 1)) / 2) (by linarith) (by linarith)
    refine ⟨z, (hu _ _).mpr (by linarith), (ih z y fun t h1 h2 => ?_).mpr (by linarith)⟩
    exact hr t h1 (by linarith)

end Gilboa.UtilitySemiorders

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Utility from a family of just noticeable differences

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1,
pp. 100-101. Varying the probability threshold gives a family of semi-orders, represented by one
utility with different just noticeable differences. If these become arbitrarily small, the
utility is determined.

The book says that two such utilities are identical. This holds, up to an additive constant, when
the two representations use the same just noticeable differences. When the differences are part of
the representation, `u` and `2 u` represent the same family with thresholds `δ` and `2 δ`, and the
utility is unique up to positive affine transformations. Full range is assumed, as on p. 99.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X ι : Type*} {u v : X → ℝ}

/-- A continuous function that commutes with each of a set of shifts generating a dense group of
the line is affine. -/
theorem affine_of_dense_shifts {φ : ℝ → ℝ} (hc : Continuous φ) {d d' : ι → ℝ}
    (h : ∀ i t, φ (t + d i) = φ t + d' i)
    (hd : Dense (AddSubgroup.closure (Set.range d) : Set ℝ)) (t : ℝ) :
    φ t = (φ 1 - φ 0) * t + φ 0 := by
  let H : AddSubgroup ℝ :=
    { carrier := {s | ∀ t, φ (t + s) = φ t + (φ s - φ 0)}
      zero_mem' := fun t => by simp
      add_mem' := fun {a b} ha hb t => by
        have h1 := hb (t + a)
        have h2 := ha t
        have h3 := hb a
        rw [← add_assoc, h1, h2, h3]
        ring
      neg_mem' := fun {a} ha t => by
        have h1 := ha (t + -a)
        have h2 := ha (-a)
        rw [neg_add_cancel_right] at h1
        rw [neg_add_cancel] at h2
        linarith }
  have hle : AddSubgroup.closure (Set.range d) ≤ H := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩ t
    have h0 := h i 0
    rw [zero_add] at h0
    rw [h i t, h0]
    ring
  have hclosed : IsClosed (H : Set ℝ) := by
    have he : (H : Set ℝ) = ⋂ t, {s | φ (t + s) = φ t + (φ s - φ 0)} := by
      ext s
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [he]
    exact isClosed_iInter fun t => isClosed_eq (by fun_prop) (by fun_prop)
  have hall : ∀ s, s ∈ H := fun s =>
    hclosed.closure_subset_iff.mpr (show (AddSubgroup.closure (Set.range d) : Set ℝ) ⊆ H from hle)
      (hd s)
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => φ s - φ 0) fun a b => by
    rw [hall b a]
    ring
  have hg : Continuous g := hc.sub continuous_const
  have hlin := map_real_smul g hg t 1
  have h1 : φ (t • 1) - φ 0 = t • (φ 1 - φ 0) := hlin
  rw [smul_eq_mul, smul_eq_mul, mul_one] at h1
  linarith

/-- **Cardinal uniqueness from many semi-orders**, general form. Let `u` and `v` have full range
and represent the relations `P i` with just noticeable differences `d i` and `d' i`. If the numbers
`d i` generate a dense group, for instance because they are arbitrarily small, then `v` is a
positive affine transformation of `u`, and the differences are rescaled by the same factor. -/
theorem family_unique_of_dense [Nonempty ι] {P : ι → X → X → Prop} {d d' : ι → ℝ}
    (hu : ∀ i, JndRepresents u (d i) (P i)) (hv : ∀ i, JndRepresents v (d' i) (P i))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v)
    (hd : Dense (AddSubgroup.closure (Set.range d) : Set ℝ)) :
    ∃ a > 0, ∃ b, (∀ x, v x = a * u x + b) ∧ ∀ i, d' i = a * d i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨φ, hφ⟩ := jnd_exists_transform (hu i₀) (hv i₀) hsu hsv
  have hp := fun i => jnd_transform_props (hu i) (hv i) hsu hsv hφ
  have hmono := (hp i₀).1
  have hc := hmono.monotone.continuous_of_surjective (hp i₀).2.1
  have haff := affine_of_dense_shifts hc (fun i => (hp i).2.2) hd
  refine ⟨φ 1 - φ 0, sub_pos.mpr (hmono one_pos), φ 0, fun x => ?_, fun i => ?_⟩
  · rw [hφ x, haff (u x)]
  · have h := (hp i).2.2 0
    rw [zero_add, haff (d i)] at h
    linarith

/-- Positive numbers tending to zero as the probability falls to one half generate a dense
group. -/
theorem family_dense {δ : ℝ → ℝ} (hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p)
    (hlim : Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0)) :
    Dense (AddSubgroup.closure
      (Set.range fun p : Set.Ioo (1 / 2 : ℝ) 1 => δ p) : Set ℝ) := by
  refine AddSubgroup.dense_of_not_isolated_zero _ fun ε hε => ?_
  have h1 := hlim.eventually_lt_const hε
  have h2 : ∀ᶠ p in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), p ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨p, hp1, hp2⟩ := (h1.and h2).exists
  exact ⟨δ p, AddSubgroup.subset_closure ⟨⟨p, hp2⟩, rfl⟩, hpos p hp2, hp1⟩

/-- **Uniqueness with a family of semi-orders, corrected** (Gilboa, p. 100). Two utilities with
full range represent the same semi-orders `P p`, for probabilities `p` between one half and one,
with positive just noticeable differences `δ p` and `δ' p`. If `δ p` tends to zero as `p` falls to
one half, then `v = a u + b` and `δ' p = a δ p` for some `a > 0` and `b`. The second family of
differences is not assumed to tend to zero or to be positive. -/
theorem claim_7_4_family_unique {P : ℝ → X → X → Prop} {δ δ' : ℝ → ℝ}
    (hu : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents u (δ p) (P p))
    (hv : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents v (δ' p) (P p))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v)
    (hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p)
    (hlim : Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0)) :
    ∃ a > 0, ∃ b, (∀ x, v x = a * u x + b) ∧ ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, δ' p = a * δ p := by
  have : Nonempty (Set.Ioo (1 / 2 : ℝ) 1) := ⟨⟨3 / 4, by norm_num, by norm_num⟩⟩
  obtain ⟨a, ha, b, h1, h2⟩ := family_unique_of_dense
    (P := fun p : Set.Ioo (1 / 2 : ℝ) 1 => P p) (d := fun p => δ p) (d' := fun p => δ' p)
    (fun p => hu p p.2) (fun p => hv p p.2) hsu hsv (family_dense hpos hlim)
  exact ⟨a, ha, b, h1, fun p hp => h2 ⟨p, hp⟩⟩

/-- Conversely every positive affine transformation represents the same family with the rescaled
just noticeable differences, so the preceding statement is exact. -/
theorem claim_7_4_family_affine {P : ι → X → X → Prop} {d : ι → ℝ}
    (hu : ∀ i, JndRepresents u (d i) (P i)) {a : ℝ} (ha : 0 < a) (b : ℝ) (i : ι) :
    JndRepresents (fun x => a * u x + b) (a * d i) (P i) := by
  intro x y
  rw [hu i x y, add_sub_add_right_eq_sub, ← mul_sub, mul_lt_mul_iff_right₀ ha]

/-- **The statement on p. 100 with common thresholds.** When both utilities use the same just
noticeable differences, tending to zero, they differ by a constant; normalized at one common
alternative they are identical. -/
theorem claim_7_4_family_identical {P : ℝ → X → X → Prop} {δ : ℝ → ℝ}
    (hu : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents u (δ p) (P p))
    (hv : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, JndRepresents v (δ p) (P p))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v)
    (hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p)
    (hlim : Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0)) :
    (∃ b, ∀ x, v x = u x + b) ∧ ∀ x₀, u x₀ = v x₀ → u = v := by
  have hp : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨a, _, b, h1, h2⟩ := claim_7_4_family_unique hu hv hsu hsv hpos hlim
  have ha : a = 1 := by
    have h3 := h2 _ hp
    have h4 := hpos _ hp
    exact (mul_right_cancel₀ h4.ne' (h3.symm.trans (one_mul _).symm))
  rw [ha] at h1
  simp only [one_mul] at h1
  refine ⟨⟨b, h1⟩, fun x₀ h0 => funext fun x => ?_⟩
  have h3 := h1 x₀
  rw [h1 x]
  linarith

/-- With common thresholds the freedom shrinks with the just noticeable differences: two
normalized utilities differ by less than every one of them (Gilboa, pp. 100-101). -/
theorem claim_7_4_family_bound {P : ι → X → X → Prop} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hu : ∀ i, JndRepresents u (d i) (P i)) (hv : ∀ i, JndRepresents v (d i) (P i))
    (hsu : Function.Surjective u) (hsv : Function.Surjective v) {x₀ : X} (h0 : u x₀ = v x₀)
    (i : ι) (x : X) : |u x - v x| < d i :=
  (claim_7_4_sup_bound (hd i) (hu i) (hv i) hsu hsv h0).1 x

/-- **The statement on p. 100 is false as printed** when the just noticeable differences belong to
the representation. The same family of semi-orders on the line, with the same indirect
preference, is represented by `u x = x` with differences `p - 1 / 2` and by `v x = 2 x` with
differences `2 p - 1`. Both tend to zero, both utilities have full range and vanish at zero, and
they are not equal. -/
theorem claim_7_4_family_printed_false :
    ∃ (P : ℝ → ℝ → ℝ → Prop) (Q : ℝ → ℝ → Prop) (u v δ δ' : ℝ → ℝ),
      (∀ p > 1 / 2, IsSemiorder (P p) ∧ IndirectPref (P p) = Q ∧ 0 < δ p ∧ 0 < δ' p ∧
        JndRepresents u (δ p) (P p) ∧ JndRepresents v (δ' p) (P p)) ∧
      (∀ x y, Q x y ↔ 0 < u x - u y) ∧ (∀ x y, Q x y ↔ 0 < v x - v y) ∧
      Function.Surjective u ∧ Function.Surjective v ∧
      Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) ∧
      Filter.Tendsto δ' (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) ∧
      u 0 = 0 ∧ v 0 = 0 ∧ u ≠ v := by
  have hs : Function.Surjective fun x : ℝ => x := fun s => ⟨s, rfl⟩
  refine ⟨fun p x y => p - 1 / 2 < x - y, fun x y => 0 < x - y, fun x => x, fun x => 2 * x,
    fun p => p - 1 / 2, fun p => 2 * (p - 1 / 2), fun p hp => ?_, fun _ _ => Iff.rfl, ?_, hs,
    fun s => ⟨s / 2, by ring⟩, ?_, ?_, rfl, by norm_num, fun h => ?_⟩
  · have hd : 0 < p - 1 / 2 := sub_pos.mpr hp
    have hu : JndRepresents (fun x : ℝ => x) (p - 1 / 2) fun x y => p - 1 / 2 < x - y :=
      fun _ _ => Iff.rfl
    refine ⟨semiorder_of_jnd hd.le hu, ?_, hd, by positivity, hu, fun x y => ?_⟩
    · funext x y
      have hL := (claim_7_4_jnd_normalized hd).mp hu
      have hsL : Function.Surjective fun x : ℝ => x / (p - 1 / 2) := fun s =>
        ⟨s * (p - 1 / 2), mul_div_cancel_right₀ s hd.ne'⟩
      refine propext ((claim_7_4_Q_of_full_range hL hsL x y).trans ?_)
      rw [← sub_div]
      exact div_pos_iff_of_pos_right hd
    · constructor <;> intro h <;> linarith
  · intro x y
    constructor <;> intro h <;> linarith
  · refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h : Continuous fun p : ℝ => p - 1 / 2 := by fun_prop
    simpa using h.tendsto (1 / 2)
  · refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h : Continuous fun p : ℝ => 2 * (p - 1 / 2) := by fun_prop
    simpa using h.tendsto (1 / 2)
  · have := congrFun h 1
    norm_num at this

/-- **Families of semi-orders from choice probabilities** (Gilboa, pp. 95 and 100): one set of
assumptions under which they are represented by one utility. Let `x` be identified as better than
`y` with probability `F (u x - u y)`, where `F` is strictly increasing, equal to one
half at zero, and has all probabilities strictly between zero and one as values. Then "identified
with probability more than `p`" is represented by `u` with a just noticeable difference `δ p > 0`
that tends to zero as `p` falls to one half. "With probability at least `p`" gives the weak
inequality in place of the strict one of formula (13). -/
theorem claim_7_4_fechner_family {F : ℝ → ℝ} (hF : StrictMono F)
    (h0 : F 0 = 1 / 2) (hr : Set.range F = Set.Ioo 0 1) (u : X → ℝ) :
    ∃ δ : ℝ → ℝ, (∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p ∧
        JndRepresents u (δ p) (fun x y => p < F (u x - u y)) ∧
        ∀ x y, p ≤ F (u x - u y) ↔ δ p ≤ u x - u y) ∧
      Filter.Tendsto δ (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds 0) := by
  have hex : ∀ p : ℝ, ∃ t, p ∈ Set.Ioo (1 / 2 : ℝ) 1 → F t = p := fun p => by
    by_cases hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1
    · have : p ∈ Set.range F := by
        rw [hr]
        exact ⟨by linarith [hp.1], hp.2⟩
      obtain ⟨t, ht⟩ := this
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose δ hδ using hex
  have hpos : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, 0 < δ p := fun p hp => by
    rw [← hF.lt_iff_lt, hδ p hp, h0]
    exact hp.1
  refine ⟨δ, fun p hp => ⟨hpos p hp, fun x y => ?_, fun x y => ?_⟩, ?_⟩
  · rw [← hF.lt_iff_lt (a := δ p), hδ p hp]
  · rw [← hF.le_iff_le (a := δ p), hδ p hp]
  · have hIoo : ∀ᶠ p in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), p ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt : (1 / 2 : ℝ) < F ε := h0 ▸ hF hε
    have h2 : ∀ᶠ p in nhdsWithin (1 / 2 : ℝ) (Set.Ioi (1 / 2)), p < F ε :=
      nhdsWithin_le_nhds (gt_mem_nhds hlt)
    filter_upwards [hIoo, h2] with p hp hpF
    rw [Real.dist_0_eq_abs, abs_of_pos (hpos p hp), ← hF.lt_iff_lt, hδ p hp]
    exact hpF

/-- The assumptions of the preceding theorem hold for the logistic function. -/
theorem claim_7_4_fechner_logistic :
    StrictMono Real.sigmoid ∧ Real.sigmoid 0 = 1 / 2 ∧ Set.range Real.sigmoid = Set.Ioo 0 1 :=
  ⟨Real.sigmoid_strictMono, by rw [Real.sigmoid_zero]; norm_num, Real.range_sigmoid⟩

end Gilboa.UtilitySemiorders

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Psychophysics: Weber's law, intransitive indifference and marginal utility

Gilboa, *Theory of Decision under Uncertainty* (draft of 22 July 2008), section 7.4.1, pp. 93-96
and 101-102. Weber's law with the example of the two rods; the relation of discernible difference
that it defines on positive stimuli, a semi-order L-represented by a logarithm; Luce's example of
the cups of coffee; relations of proximity that are not transitive; counting just noticeable
differences under decreasing marginal utility; Bernoulli's logarithm.
-/

namespace Gilboa.UtilitySemiorders

open Kreps.ChoicePreferenceUtility

variable {X : Type*} {P : X → X → Prop}

/-- **Weber's law** (Gilboa, p. 94): the just noticeable difference `Δ S` is the proportion `k` of
the initial stimulus `S`, for every positive stimulus. -/
def WeberLaw (Δ : ℝ → ℝ) (k : ℝ) : Prop := ∀ S > 0, Δ S / S = k

/-- The example of the rods (Gilboa, p. 94): if 1.1 feet is the minimal length discerned from one
foot, the constant is 0.1 and the minimal length discerned from two feet is 2.2 feet. -/
theorem claim_7_4_rods {Δ : ℝ → ℝ} {k : ℝ} (h : WeberLaw Δ k) (h1 : 1 + Δ 1 = 11 / 10) :
    k = 1 / 10 ∧ 2 + Δ 2 = 22 / 10 := by
  have h2 := h 1 one_pos
  have h3 := h 2 two_pos
  rw [div_one] at h2
  have hk : k = 1 / 10 := by linarith
  rw [div_eq_iff two_ne_zero] at h3
  exact ⟨hk, by rw [h3, hk]; norm_num⟩

/-- **Weber's law gives a semi-order with a constant step on a logarithmic scale** (Gilboa,
pp. 94-96). On positive stimuli, let `x P y` mean that `x` exceeds `y` by more than the just
noticeable difference at `y`. Then `P` is a semi-order, L-represented by
`u x = log x / log (1 + k)`, and one just noticeable difference raises `u` by exactly one. -/
theorem claim_7_4_weber_semiorder {Δ : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (h : WeberLaw Δ k) :
    IsSemiorder (fun x y : Set.Ioi (0 : ℝ) => Δ y < x.val - y.val) ∧
      LRepresents (fun x : Set.Ioi (0 : ℝ) => Real.log x / Real.log (1 + k))
        (fun x y : Set.Ioi (0 : ℝ) => Δ y < x.val - y.val) ∧
      ∀ S > 0, Real.log (S + Δ S) / Real.log (1 + k) - Real.log S / Real.log (1 + k) = 1 := by
  have hlog : 0 < Real.log (1 + k) := Real.log_pos (by linarith)
  have hΔ : ∀ S > 0, S + Δ S = (1 + k) * S := fun S hS => by
    rw [(div_eq_iff (ne_of_gt hS)).mp (h S hS)]
    ring
  have hu : LRepresents (fun x : Set.Ioi (0 : ℝ) => Real.log x / Real.log (1 + k))
      (fun x y : Set.Ioi (0 : ℝ) => Δ y < x.val - y.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    dsimp only
    rw [← sub_div, one_lt_div hlog, lt_sub_iff_add_lt', lt_sub_iff_add_lt', hΔ y hy,
      ← Real.log_mul hy.ne' (by positivity), mul_comm y, Real.log_lt_log_iff (by positivity) hx]
  refine ⟨semiorder_of_jnd zero_le_one hu, hu, fun S hS => ?_⟩
  rw [hΔ S hS, Real.log_mul (by positivity) (ne_of_gt hS)]
  field_simp
  ring

/-- **Luce's cups of coffee under transitivity** (Gilboa, pp. 95-96): with a complete and
transitive preference, indifference between any two consecutive cups makes all cups
equivalent. -/
theorem claim_7_4_coffee {r : X → X → Prop} (hr : Rational r) (c : ℕ → X)
    (hc : ∀ i, Indifferent r (c i) (c (i + 1))) (i j : ℕ) : Indifferent r (c i) (c j) := by
  have h0 : ∀ i, Indifferent r (c 0) (c i) := fun i => by
    induction i with
    | zero => exact proposition_1_9d hr.1 _
    | succ n ih => exact proposition_1_9f hr.2 ih (hc n)
  exact proposition_1_9f hr.2 (proposition_1_9e (h0 i)) (h0 j)

/-- A semi-order allows the pattern that is observed: every two consecutive cups are equivalent,
and cups far enough apart are strictly ranked (Gilboa, p. 96). -/
theorem claim_7_4_coffee_semiorder :
    ∃ P : ℕ → ℕ → Prop, IsSemiorder P ∧ (∀ i, Indiff P i (i + 1)) ∧
      ∀ i j, i + 2 < j → P j i := by
  have hu : LRepresents (fun i : ℕ => (i : ℝ) / 2) (fun i j : ℕ => 1 < (i : ℝ) / 2 - j / 2) :=
    fun _ _ => Iff.rfl
  refine ⟨_, semiorder_of_jnd zero_le_one hu, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · have : (i : ℝ) + 2 < j := by exact_mod_cast hij
    linarith

/-- **Cutting the grain in half** (Gilboa, p. 95): if the utility of the amount of sugar is
continuous at zero, then after finitely many halvings the cup with the remaining grain is not
distinguished from the cup without sugar. -/
theorem claim_7_4_halving {P : ℝ → ℝ → Prop} {u : ℝ → ℝ} (hu : LRepresents u P)
    (hc : ContinuousAt u 0) : ∃ n : ℕ, Indiff P ((1 / 2) ^ n) 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := ((hc.tendsto.comp ht).eventually (Metric.ball_mem_nhds _ one_pos)).exists
  rw [Real.dist_eq, abs_lt] at hn
  refine ⟨n, fun h => ?_, fun h => ?_⟩
  · have := (hu _ _).mp h
    dsimp only [Function.comp_apply] at hn
    linarith [hn.2]
  · have := (hu _ _).mp h
    dsimp only [Function.comp_apply] at hn
    linarith [hn.1]

/-- **Proximity is not transitive** (Gilboa, p. 96): neither being within `ε` of each other on the
line, nor sitting next to each other in a row. -/
theorem claim_7_4_proximity :
    (∀ ε > 0, ¬ TransitivePref fun x y : ℝ => |x - y| < ε) ∧
      ¬ TransitivePref fun i j : ℤ => |i - j| = 1 := by
  refine ⟨fun ε hε h => ?_, fun h => ?_⟩
  · have h1 : |(0 : ℝ) - ε / 2| < ε := by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
    have h2 : |ε / 2 - ε| < ε := by
      rw [show ε / 2 - ε = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith
    have h3 : |(0 : ℝ) - ε| < ε := h 0 (ε / 2) ε h1 h2
    rw [zero_sub, abs_neg, abs_of_pos hε] at h3
    exact lt_irrefl _ h3
  · have := h 0 1 0 (by norm_num) (by norm_num)
    norm_num at this

/-- **Counting just noticeable differences of money** (Gilboa, p. 101). Let the utility of a daily
amount of money be continuous and strictly concave on the nonnegative amounts, and let `P` be its
semi-order. The second hundred dollars add less utility than the first, and whenever `n + 1`
successive strict preferences lead from 200 down to 100, as many lead from 100 down to 0. -/
theorem claim_7_4_fewer_jnds {u : ℝ → ℝ} (hc : ContinuousOn u (Set.Ici 0))
    (hconc : StrictConcaveOn ℝ (Set.Ici 0) u) :
    u 200 - u 100 < u 100 - u 0 ∧
      ∀ n : ℕ, PrefSteps (fun x y : Set.Ici (0 : ℝ) => 1 < u x - u y) (n + 1)
          ⟨200, by norm_num⟩ ⟨100, by norm_num⟩ →
        PrefSteps (fun x y : Set.Ici (0 : ℝ) => 1 < u x - u y) (n + 1)
          ⟨100, by norm_num⟩ ⟨0, by norm_num⟩ := by
  have hmid := hconc.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
    (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 200 by norm_num)) (by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  norm_num at hmid
  have hlt : u 200 - u 100 < u 100 - u 0 := by linarith
  have hu : LRepresents (fun x : Set.Ici (0 : ℝ) => u x) (fun x y => 1 < u x - u y) :=
    fun _ _ => Iff.rfl
  refine ⟨hlt, fun n h => ?_⟩
  have h1 := prefSteps_lt hu n _ _ h
  refine (claim_7_4_count_steps hu n _ _ fun t h2 h3 => ?_).mpr (h1.trans hlt)
  obtain ⟨z, hz, hzt⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 100 by norm_num)
    (hc.mono Set.Icc_subset_Ici_self) ⟨h2, h3⟩
  exact ⟨⟨z, hz.1⟩, hzt⟩

/-- **Bernoulli's logarithm** (Gilboa, p. 102, note 57): marginal utility inversely proportional to
the amount of money gives a logarithmic utility. -/
theorem claim_7_4_bernoulli {u : ℝ → ℝ} {c : ℝ} (h : ∀ x > 0, HasDerivAt u (c / x) x) :
    ∃ b, ∀ x > 0, u x = c * Real.log x + b := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x => u x - c * Real.log x) 0
      (Set.Ioi 0) x := fun x hx => by
    have h1 := (h x hx).sub ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul c)
    have he : c / x - c * x⁻¹ = 0 := by rw [div_eq_mul_inv, sub_self]
    rw [he] at h1
    exact h1.hasDerivWithinAt
  refine ⟨u 1, fun x hx => ?_⟩
  have h2 := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun x => u x - c * Real.log x) (fun y hy => (hd y hy).differentiableWithinAt)
    (fun y hy => by
      have := (hd y hy).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 0 y hy)
      rw [this]
      ext
      simp) hx (Set.mem_Ioi.mpr one_pos)
  rw [Real.log_one, mul_zero, sub_zero] at h2
  linarith

/-- Conversely the logarithmic utility has marginal utility inversely proportional to the amount,
and it is strictly concave when the factor is positive. -/
theorem claim_7_4_bernoulli_converse {c : ℝ} (hc : 0 < c) (b : ℝ) :
    (∀ x > 0, HasDerivAt (fun x => c * Real.log x + b) (c / x) x) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) fun x => c * Real.log x + b := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have h := ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul c).add_const b
    rwa [← div_eq_mul_inv] at h
  · refine ⟨convex_Ioi 0, fun x hx y hy hxy s t hs ht hst => ?_⟩
    have h := strictConcaveOn_log_Ioi.2 hx hy hxy hs ht hst
    simp only [smul_eq_mul] at h ⊢
    have hb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_lt_mul_of_pos_left h hc]

end Gilboa.UtilitySemiorders

set_option linter.style.longLine false
#print axioms Gilboa.UtilitySemiorders.SeparatesC3
#print axioms Gilboa.UtilitySemiorders.SeparableC3
#print axioms Gilboa.UtilitySemiorders.separatesC3_of_orderSeparating
#print axioms Gilboa.UtilitySemiorders.cantorLower
#print axioms Gilboa.UtilitySemiorders.cantorUpper
#print axioms Gilboa.UtilitySemiorders.cantorUtility
#print axioms Gilboa.UtilitySemiorders.cantor_summable
#print axioms Gilboa.UtilitySemiorders.cantor_sum_mono
#print axioms Gilboa.UtilitySemiorders.cantor_sum_strict
#print axioms Gilboa.UtilitySemiorders.claim_7_2_formula_12_bounded
#print axioms Gilboa.UtilitySemiorders.cantorUtility_mono
#print axioms Gilboa.UtilitySemiorders.cantorUtility_strict
#print axioms Gilboa.UtilitySemiorders.claim_7_2_formula_12
#print axioms Gilboa.UtilitySemiorders.represents_of_axioms
#print axioms Gilboa.UtilitySemiorders.claim_7_2_full_range
#print axioms Gilboa.UtilitySemiorders.claim_7_2_range_misses_rationals
#print axioms Gilboa.UtilitySemiorders.BookSequences
#print axioms Gilboa.UtilitySemiorders.BookSequences.mk
#print axioms Gilboa.UtilitySemiorders.BookSequences.upper_mem
#print axioms Gilboa.UtilitySemiorders.BookSequences.upper_anti
#print axioms Gilboa.UtilitySemiorders.BookSequences.upper_tendsto
#print axioms Gilboa.UtilitySemiorders.BookSequences.lower_mem
#print axioms Gilboa.UtilitySemiorders.BookSequences.lower_mono
#print axioms Gilboa.UtilitySemiorders.BookSequences.lower_tendsto
#print axioms Gilboa.UtilitySemiorders.claim_7_2_sequences_exist
#print axioms Gilboa.UtilitySemiorders.claim_7_2_sequences_corrected
#print axioms Gilboa.UtilitySemiorders.separable_of_represents
#print axioms Gilboa.UtilitySemiorders.theorem_1
#print axioms Gilboa.UtilitySemiorders.theorem_1_unique
#print axioms Gilboa.UtilitySemiorders.theorem_1_unique_range_needed
#print axioms Gilboa.UtilitySemiorders.GapLine
#print axioms Gilboa.UtilitySemiorders.gapUpper
#print axioms Gilboa.UtilitySemiorders.gapLower
#print axioms Gilboa.UtilitySemiorders.cantor_tendsto_sInf
#print axioms Gilboa.UtilitySemiorders.cantor_tendsto_sSup
#print axioms Gilboa.UtilitySemiorders.cantor_recip_anti
#print axioms Gilboa.UtilitySemiorders.cantor_recip_tendsto
#print axioms Gilboa.UtilitySemiorders.gap_bookSequences
#print axioms Gilboa.UtilitySemiorders.claim_7_2_sequences_printed_false
#print axioms Gilboa.UtilitySemiorders.claim_7_1_countable_separable
#print axioms Gilboa.UtilitySemiorders.claim_7_1_separability_not_refutable
#print axioms Gilboa.UtilitySemiorders.claim_7_1_debreu_not_separable
#print axioms Gilboa.UtilitySemiorders.claim_7_1_debreu_not_representable
#print axioms Gilboa.UtilitySemiorders.claim_7_1_debreu_not_open
#print axioms Gilboa.UtilitySemiorders.claim_7_1_no_continuity
#print axioms Gilboa.UtilitySemiorders.indifferenceSetoid
#print axioms Gilboa.UtilitySemiorders.quotientPref
#print axioms Gilboa.UtilitySemiorders.claim_7_2_quotient
#print axioms Gilboa.UtilitySemiorders.claim_7_2_extension
#print axioms Gilboa.UtilitySemiorders.claim_7_2_finite
#print axioms Gilboa.UtilitySemiorders.claim_7_2_countable
#print axioms Gilboa.UtilitySemiorders.claim_7_2_formula_11a
#print axioms Gilboa.UtilitySemiorders.claim_7_2_ranks
#print axioms Gilboa.UtilitySemiorders.claim_7_2_count_infinite
#print axioms Gilboa.UtilitySemiorders.claim_7_2_transfinite_obstacle
#print axioms Gilboa.UtilitySemiorders.claim_7_3_concave_or_convex
#print axioms Gilboa.UtilitySemiorders.claim_7_3_no_cycles
#print axioms Gilboa.UtilitySemiorders.claim_7_3_no_cycles_printed_false
#print axioms Gilboa.UtilitySemiorders.Indiff
#print axioms Gilboa.UtilitySemiorders.AxiomL1
#print axioms Gilboa.UtilitySemiorders.AxiomL2
#print axioms Gilboa.UtilitySemiorders.AxiomL3
#print axioms Gilboa.UtilitySemiorders.AxiomL4
#print axioms Gilboa.UtilitySemiorders.IsSemiorder
#print axioms Gilboa.UtilitySemiorders.IsSemiorder.mk
#print axioms Gilboa.UtilitySemiorders.IsSemiorder.l1
#print axioms Gilboa.UtilitySemiorders.IsSemiorder.l2
#print axioms Gilboa.UtilitySemiorders.IsSemiorder.l3
#print axioms Gilboa.UtilitySemiorders.IsIntervalOrder
#print axioms Gilboa.UtilitySemiorders.IsIntervalOrder.mk
#print axioms Gilboa.UtilitySemiorders.IsIntervalOrder.l1
#print axioms Gilboa.UtilitySemiorders.IsIntervalOrder.l2
#print axioms Gilboa.UtilitySemiorders.JndRepresents
#print axioms Gilboa.UtilitySemiorders.LRepresents
#print axioms Gilboa.UtilitySemiorders.lRepresents_iff_jnd
#print axioms Gilboa.UtilitySemiorders.lRepresents_iff_threshold
#print axioms Gilboa.UtilitySemiorders.claim_7_4_jnd_normalized
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L2_meaning
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L3_meaning
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L4_meaning
#print axioms Gilboa.UtilitySemiorders.claim_7_4_I_refl
#print axioms Gilboa.UtilitySemiorders.indiff_symm
#print axioms Gilboa.UtilitySemiorders.claim_7_4_trans_of_L2
#print axioms Gilboa.UtilitySemiorders.claim_7_4_trans_of_L3
#print axioms Gilboa.UtilitySemiorders.trans_of_L4
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L3_iff_L4
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L4_redundant
#print axioms Gilboa.UtilitySemiorders.semiorder_of_jnd
#print axioms Gilboa.UtilitySemiorders.claim_7_4_axioms_necessary
#print axioms Gilboa.UtilitySemiorders.claim_7_4_I_not_transitive
#print axioms Gilboa.UtilitySemiorders.claim_7_4_pareto
#print axioms Gilboa.UtilitySemiorders.claim_7_4_pareto_strict
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L2_independent
#print axioms Gilboa.UtilitySemiorders.ThreePlusOne
#print axioms Gilboa.UtilitySemiorders.claim_7_4_L3_independent
#print axioms Gilboa.UtilitySemiorders.IsSemiorder.toIntervalOrder
#print axioms Gilboa.UtilitySemiorders.IndirectPref
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_meaning
#print axioms Gilboa.UtilitySemiorders.indirectPref_of_pref
#print axioms Gilboa.UtilitySemiorders.indirectPref_iff_trace
#print axioms Gilboa.UtilitySemiorders.not_indirectPref_iff
#print axioms Gilboa.UtilitySemiorders.IsIntervalOrder.nested
#print axioms Gilboa.UtilitySemiorders.IsSemiorder.indirect_asymm
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_weak_order
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_example
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_needs_L3
#print axioms Gilboa.UtilitySemiorders.luce_same_trace
#print axioms Gilboa.UtilitySemiorders.luce_finset
#print axioms Gilboa.UtilitySemiorders.theorem_2_indirect
#print axioms Gilboa.UtilitySemiorders.theorem_2
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_sound
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_not_automatic
#print axioms Gilboa.UtilitySemiorders.IntervalRepresents
#print axioms Gilboa.UtilitySemiorders.claim_7_4_interval_meaning
#print axioms Gilboa.UtilitySemiorders.intervalOrder_of_represents
#print axioms Gilboa.UtilitySemiorders.claim_7_4_fishburn
#print axioms Gilboa.UtilitySemiorders.VariableJndRepresents
#print axioms Gilboa.UtilitySemiorders.claim_7_4_formula_14
#print axioms Gilboa.UtilitySemiorders.claim_7_4_variable_and_constant
#print axioms Gilboa.UtilitySemiorders.semiorder_of_rational
#print axioms Gilboa.UtilitySemiorders.claim_7_4_first_difficulty
#print axioms Gilboa.UtilitySemiorders.lRepresents_chain
#print axioms Gilboa.UtilitySemiorders.claim_7_4_second_difficulty
#print axioms Gilboa.UtilitySemiorders.claim_7_4_second_difficulty_example
#print axioms Gilboa.UtilitySemiorders.jnd_lt_iff
#print axioms Gilboa.UtilitySemiorders.claim_7_4_Q_of_full_range
#print axioms Gilboa.UtilitySemiorders.jnd_eq_iff
#print axioms Gilboa.UtilitySemiorders.jnd_same_order
#print axioms Gilboa.UtilitySemiorders.jnd_same_step
#print axioms Gilboa.UtilitySemiorders.jnd_transform_props
#print axioms Gilboa.UtilitySemiorders.jnd_exists_transform
#print axioms Gilboa.UtilitySemiorders.claim_7_4_uniqueness_exact
#print axioms Gilboa.UtilitySemiorders.jnd_transform_int
#print axioms Gilboa.UtilitySemiorders.jnd_same_int
#print axioms Gilboa.UtilitySemiorders.claim_7_4_unique_one
#print axioms Gilboa.UtilitySemiorders.claim_7_4_unique_int
#print axioms Gilboa.UtilitySemiorders.claim_7_4_unique_between
#print axioms Gilboa.UtilitySemiorders.claim_7_4_three_four
#print axioms Gilboa.UtilitySemiorders.claim_7_4_three_four_needs_range
#print axioms Gilboa.UtilitySemiorders.jnd_unique_diff
#print axioms Gilboa.UtilitySemiorders.claim_7_4_normalization
#print axioms Gilboa.UtilitySemiorders.claim_7_4_unique_bound
#print axioms Gilboa.UtilitySemiorders.claim_7_4_sup_bound
#print axioms Gilboa.UtilitySemiorders.claim_7_4_zero_jnd
#print axioms Gilboa.UtilitySemiorders.periodicExtension
#print axioms Gilboa.UtilitySemiorders.periodicExtension_props
#print axioms Gilboa.UtilitySemiorders.claim_7_4_free_on_unit
#print axioms Gilboa.UtilitySemiorders.claim_7_4_one_jnd_not_unique
#print axioms Gilboa.UtilitySemiorders.PrefSteps
#print axioms Gilboa.UtilitySemiorders.prefSteps_lt
#print axioms Gilboa.UtilitySemiorders.claim_7_4_count_steps
#print axioms Gilboa.UtilitySemiorders.affine_of_dense_shifts
#print axioms Gilboa.UtilitySemiorders.family_unique_of_dense
#print axioms Gilboa.UtilitySemiorders.family_dense
#print axioms Gilboa.UtilitySemiorders.claim_7_4_family_unique
#print axioms Gilboa.UtilitySemiorders.claim_7_4_family_affine
#print axioms Gilboa.UtilitySemiorders.claim_7_4_family_identical
#print axioms Gilboa.UtilitySemiorders.claim_7_4_family_bound
#print axioms Gilboa.UtilitySemiorders.claim_7_4_family_printed_false
#print axioms Gilboa.UtilitySemiorders.claim_7_4_fechner_family
#print axioms Gilboa.UtilitySemiorders.claim_7_4_fechner_logistic
#print axioms Gilboa.UtilitySemiorders.WeberLaw
#print axioms Gilboa.UtilitySemiorders.claim_7_4_rods
#print axioms Gilboa.UtilitySemiorders.claim_7_4_weber_semiorder
#print axioms Gilboa.UtilitySemiorders.claim_7_4_coffee
#print axioms Gilboa.UtilitySemiorders.claim_7_4_coffee_semiorder
#print axioms Gilboa.UtilitySemiorders.claim_7_4_halving
#print axioms Gilboa.UtilitySemiorders.claim_7_4_proximity
#print axioms Gilboa.UtilitySemiorders.claim_7_4_fewer_jnds
#print axioms Gilboa.UtilitySemiorders.claim_7_4_bernoulli
#print axioms Gilboa.UtilitySemiorders.claim_7_4_bernoulli_converse
