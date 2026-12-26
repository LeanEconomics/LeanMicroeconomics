/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import GilboaUtilitySemiorders.CantorTheorem
import ChoicePreferenceUtility.FiniteUtility
import ChoicePreferenceUtility.Lexicographic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Set.Card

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
