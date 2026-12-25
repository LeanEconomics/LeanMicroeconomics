/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoicePreferenceUtility.UtilityEquivalence
import ChoicePreferenceUtility.UtilityExamples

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
