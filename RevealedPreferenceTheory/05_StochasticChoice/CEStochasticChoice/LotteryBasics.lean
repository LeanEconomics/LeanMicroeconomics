/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEStochasticChoice.Definitions
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.UnitInterval

/-!
# Lotteries, mixtures of decision problems and the sets `N(A, x)`

Chambers and Echenique, *Revealed Preference Theory*, Section 7.3 (pp. 109-110). The set `Y` of
prizes is finite and the alternatives are the lotteries over `Y`. We define mixtures of lotteries
and of finite sets of lotteries, the set `optSet A x` of utility vectors for which `x` is optimal in
`A` (the book's `N(A, x)`), the set `cell A x` of utility vectors for which `x` is the only optimum,
and the axioms on a system of choice probabilities: linear, extreme and mixture continuous
(monotonicity is `ChoiceProbabilities.Regular`).

The weight `λ` of the linearity axiom is in the open interval `(0, 1)`: for `λ = 0` the condition
would say that `P_A(x) = 1`. Mixture continuity is continuity on the closed interval `[0, 1]`, for
weak convergence of the probability measures `P_{λA + (1 - λ)A'}`; it is stated through expected
values of continuous functions.
-/

namespace CE.StochasticChoice

variable {Y : Type*} [Fintype Y]

/-- The set of **lotteries** over the finite set `Y` of prizes (Chambers-Echenique, p. 109). -/
abbrev Lottery (Y : Type*) [Fintype Y] : Type _ := {x : Y → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The mixture `t x + (1 - t) y` of two lotteries. -/
def mix (t : unitInterval) (x y : Lottery Y) : Lottery Y :=
  ⟨(t : ℝ) • x.1 + (1 - (t : ℝ)) • y.1,
    fun i => add_nonneg (mul_nonneg t.2.1 (x.2.1 i)) (mul_nonneg (sub_nonneg.2 t.2.2) (y.2.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        x.2.2, y.2.2]
      ring⟩

open Classical in
/-- The mixture `t A + (1 - t) B` of two finite sets of lotteries. -/
noncomputable def mixSet (t : unitInterval) (A B : Finset (Lottery Y)) : Finset (Lottery Y) :=
  (A ×ˢ B).image fun p => mix t p.1 p.2

/-- The book's `N(A, x)` (p. 110): the utility vectors for which `x` is optimal in `A`. -/
def optSet (A : Finset (Lottery Y)) (x : Lottery Y) : Set (Y → ℝ) :=
  {u | ∀ y ∈ A, u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1}

/-- The utility vectors for which `x` is strictly better than every other element of `A`. -/
def cell (A : Finset (Lottery Y)) (x : Lottery Y) : Set (Y → ℝ) :=
  {u | ∀ y ∈ A, y ≠ x → u ⬝ᵥ y.1 < u ⬝ᵥ x.1}

/-- The convex hull of a finite set of lotteries, as a set of vectors. -/
def hull (A : Finset (Lottery Y)) : Set (Y → ℝ) :=
  convexHull ℝ (Subtype.val '' (A : Set (Lottery Y)))

/-- The expected value of `f` under `P_A`. -/
def expect (C : ChoiceProbabilities (Lottery Y)) (A : Finset (Lottery Y)) (f : Lottery Y → ℝ) : ℝ :=
  ∑ x ∈ A, C.P A x * f x

/-- **Linear** systems of choice probabilities (p. 109). -/
def LinearRule (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → ∀ A : Finset (Lottery Y), ∀ x ∈ A,
    ∀ y : Lottery Y, C.P (mixSet t A {y}) (mix t x y) = C.P A x

open Classical in
/-- **Extreme** systems of choice probabilities (p. 110): the extreme points of the convex hull of
`A` have probability one. -/
def ExtremeRule (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ A : Finset (Lottery Y), A.Nonempty →
    ∑ x ∈ A with x.1 ∈ (hull A).extremePoints ℝ, C.P A x = 1

/-- **Mixture continuous** systems of choice probabilities (p. 110): the probability measure
`P_{t A + (1 - t) B}` is weakly continuous in `t ∈ [0, 1]`. -/
def MixtureContinuous (C : ChoiceProbabilities (Lottery Y)) : Prop :=
  ∀ A B : Finset (Lottery Y), A.Nonempty → B.Nonempty → ∀ f : Lottery Y → ℝ, Continuous f →
    Continuous fun t : unitInterval => expect C (mixSet t A B) f

theorem mix_dot (t : unitInterval) (x y : Lottery Y) (u : Y → ℝ) :
    u ⬝ᵥ (mix t x y).1 = t * (u ⬝ᵥ x.1) + (1 - t) * (u ⬝ᵥ y.1) := by
  simp only [mix, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem mix_apply (t : unitInterval) (x y : Lottery Y) (i : Y) :
    (mix t x y).1 i = t * x.1 i + (1 - t) * y.1 i := by
  simp [mix]

theorem mem_mixSet {t : unitInterval} {A B : Finset (Lottery Y)} {z : Lottery Y} :
    z ∈ mixSet t A B ↔ ∃ a ∈ A, ∃ b ∈ B, mix t a b = z := by
  classical
  simp only [mixSet, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, b, ⟨ha, hb⟩, h⟩

theorem mix_mem_mixSet (t : unitInterval) {A B : Finset (Lottery Y)} {a b : Lottery Y}
    (ha : a ∈ A) (hb : b ∈ B) : mix t a b ∈ mixSet t A B :=
  mem_mixSet.2 ⟨a, ha, b, hb, rfl⟩

theorem mixSet_nonempty (t : unitInterval) {A B : Finset (Lottery Y)} (hA : A.Nonempty)
    (hB : B.Nonempty) : (mixSet t A B).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  exact ⟨_, mix_mem_mixSet t ha hb⟩

theorem mix_one (x y : Lottery Y) : mix 1 x y = x := by
  apply Subtype.ext
  simp [mix]

theorem mix_zero (x y : Lottery Y) : mix 0 x y = y := by
  apply Subtype.ext
  simp [mix]

theorem mixSet_one (A : Finset (Lottery Y)) {B : Finset (Lottery Y)} (hB : B.Nonempty) :
    mixSet 1 A B = A := by
  ext z
  rw [mem_mixSet]
  obtain ⟨b, hb⟩ := hB
  constructor
  · rintro ⟨a, ha, b, -, h⟩
    rwa [← h, mix_one]
  · exact fun h => ⟨z, h, b, hb, mix_one _ _⟩

theorem mixSet_zero {A : Finset (Lottery Y)} (hA : A.Nonempty) (B : Finset (Lottery Y)) :
    mixSet 0 A B = B := by
  ext z
  rw [mem_mixSet]
  obtain ⟨a, ha⟩ := hA
  constructor
  · rintro ⟨a, -, b, hb, h⟩
    rwa [← h, mix_zero]
  · exact fun h => ⟨a, ha, z, h, mix_zero _ _⟩

theorem mix_left_cancel {t : unitInterval} (h1 : (t : ℝ) < 1) {a b b' : Lottery Y}
    (h : mix t a b = mix t a b') : b = b' := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun z : Lottery Y => z.1 i) h
  simp only [mix_apply] at hi
  have h2 : (1 - (t : ℝ)) * (b.1 i - b'.1 i) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

theorem mix_right_cancel {t : unitInterval} (h0 : 0 < (t : ℝ)) {a a' b : Lottery Y}
    (h : mix t a b = mix t a' b) : a = a' := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun z : Lottery Y => z.1 i) h
  simp only [mix_apply] at hi
  have h2 : (t : ℝ) * (a.1 i - a'.1 i) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

theorem continuous_mix (x y : Lottery Y) : Continuous fun t : unitInterval => mix t x y := by
  unfold mix
  fun_prop

theorem optSet_mixSet {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    {A B : Finset (Lottery Y)} {a b : Lottery Y} (ha : a ∈ A) (hb : b ∈ B) :
    optSet (mixSet t A B) (mix t a b) = optSet A a ∩ optSet B b := by
  ext u
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have := h _ (mix_mem_mixSet t hy hb)
      rw [mix_dot, mix_dot] at this
      exact le_of_mul_le_mul_left (by linarith) h0
    · have := h _ (mix_mem_mixSet t ha hy)
      rw [mix_dot, mix_dot] at this
      exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1)
  · rintro ⟨h2, h3⟩ z hz
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mixSet.1 hz
    rw [mix_dot, mix_dot]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 _ ha') h0.le)
      (mul_le_mul_of_nonneg_left (h3 _ hb') (sub_pos.2 h1).le)

theorem cell_subset_optSet (A : Finset (Lottery Y)) (x : Lottery Y) : cell A x ⊆ optSet A x := by
  intro u hu y hy
  by_cases h : y = x
  · rw [h]
  · exact (hu y hy h).le

theorem cell_mixSet {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    {A B : Finset (Lottery Y)} {a b : Lottery Y} (ha : a ∈ A) (hb : b ∈ B) :
    cell (mixSet t A B) (mix t a b) = cell A a ∩ cell B b := by
  ext u
  constructor
  · intro h
    refine ⟨fun y hy hne => ?_, fun y hy hne => ?_⟩
    · have := h _ (mix_mem_mixSet t hy hb) fun h' => hne (mix_right_cancel h0 h')
      rw [mix_dot, mix_dot] at this
      exact lt_of_mul_lt_mul_left (by linarith) h0.le
    · have := h _ (mix_mem_mixSet t ha hy) fun h' => hne (mix_left_cancel h1 h')
      rw [mix_dot, mix_dot] at this
      exact lt_of_mul_lt_mul_left (by linarith) (sub_pos.2 h1).le
  · rintro ⟨h2, h3⟩ z hz hne
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_mixSet.1 hz
    rw [mix_dot, mix_dot]
    by_cases ea : a' = a
    · subst ea
      have eb : b' ≠ b := fun e => hne (by rw [e])
      have := mul_lt_mul_of_pos_left (h3 _ hb' eb) (sub_pos.2 h1)
      linarith
    · have := mul_lt_mul_of_pos_left (h2 _ ha' ea) h0
      have := mul_le_mul_of_nonneg_left (cell_subset_optSet _ _ h3 _ hb') (sub_pos.2 h1).le
      linarith

theorem optSet_singleton (x : Lottery Y) : optSet {x} x = Set.univ := by
  ext u
  simp [optSet]

/-- Two different optimal elements are not strictly optimal. -/
theorem cell_disjoint {A : Finset (Lottery Y)} {x y : Lottery Y} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : Disjoint (cell A x) (optSet A y) := by
  rw [Set.disjoint_left]
  exact fun u h1 h2 => absurd (h1 y hy hne.symm) (not_lt.2 (h2 x hx))

theorem mem_hull {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) : x.1 ∈ hull A :=
  subset_convexHull ℝ _ ⟨x, hx, rfl⟩

/-- A strict optimum is an extreme point of the convex hull. -/
theorem extreme_of_mem_cell {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A) {u : Y → ℝ}
    (hu : u ∈ cell A x) : x.1 ∈ (hull A).extremePoints ℝ := by
  have hsub : ∀ z ∈ hull A, u ⬝ᵥ z < u ⬝ᵥ x.1 ∨ z = x.1 := by
    have : hull A ⊆ {z | u ⬝ᵥ z < u ⬝ᵥ x.1 ∨ z = x.1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        by_cases h : y = x
        · exact Or.inr (by rw [h])
        · exact Or.inl (hu y hy h)
      · intro z hz w hw a b ha hb hab
        simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hle : ∀ v : Y → ℝ, (u ⬝ᵥ v < u ⬝ᵥ x.1 ∨ v = x.1) → u ⬝ᵥ v ≤ u ⬝ᵥ x.1 := by
          rintro v (h | h)
          · exact h.le
          · rw [h]
        have e : u ⬝ᵥ x.1 = a * (u ⬝ᵥ x.1) + b * (u ⬝ᵥ x.1) := by rw [← add_mul, hab, one_mul]
        rcases ha.eq_or_lt with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hw
        rcases hb.eq_or_lt with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1
          simpa using hz
        rcases hz with hz | hz
        · left
          have h1 := mul_lt_mul_of_pos_left hz ha'
          have h2 := mul_le_mul_of_nonneg_left (hle w hw) hb
          linarith
        rcases hw with hw | hw
        · left
          have h1 := mul_lt_mul_of_pos_left hw hb'
          have h2 := mul_le_mul_of_nonneg_left (hle z (Or.inr hz)) ha
          linarith
        · right
          rw [hz, hw, ← add_smul, hab, one_smul]
    exact fun z hz => this hz
  rw [mem_extremePoints]
  refine ⟨mem_hull hx, fun z hz w hw hxz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hxz
  have e := congrArg (fun v => u ⬝ᵥ v) h
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at e
  have e' : u ⬝ᵥ x.1 = a * (u ⬝ᵥ x.1) + b * (u ⬝ᵥ x.1) := by rw [← add_mul, hab, one_mul]
  have key : ∀ v ∈ hull A, u ⬝ᵥ v ≤ u ⬝ᵥ x.1 := by
    intro v hv
    rcases hsub v hv with h | h
    · exact h.le
    · rw [h]
  constructor
  · rcases hsub z hz with h1 | h1
    · have h2 := mul_lt_mul_of_pos_left h1 ha
      have h3 := mul_le_mul_of_nonneg_left (key w hw) hb.le
      linarith
    · exact h1
  · rcases hsub w hw with h1 | h1
    · have h2 := mul_lt_mul_of_pos_left h1 hb
      have h3 := mul_le_mul_of_nonneg_left (key z hz) ha.le
      linarith
    · exact h1

/-- An extreme system gives probability zero to the elements that are not extreme points. -/
theorem ExtremeRule.eq_zero {C : ChoiceProbabilities (Lottery Y)} (hC : ExtremeRule C)
    {A : Finset (Lottery Y)} {x : Lottery Y} (hx : x ∈ A)
    (h : x.1 ∉ (hull A).extremePoints ℝ) : C.P A x = 0 := by
  classical
  have h1 := hC A ⟨x, hx⟩
  have h2 := Finset.sum_filter_add_sum_filter_not A
    (fun x : Lottery Y => x.1 ∈ (hull A).extremePoints ℝ) (C.P A)
  rw [C.sum_eq_one A ⟨x, hx⟩] at h2
  have h3 : ∑ x ∈ A with ¬ x.1 ∈ (hull A).extremePoints ℝ, C.P A x = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => C.nonneg A y).1 h3 x
    (Finset.mem_filter.2 ⟨hx, h⟩)

/-- A system is extreme if the points that are not extreme have probability zero. -/
theorem extremeRule_of_eq_zero {C : ChoiceProbabilities (Lottery Y)}
    (h : ∀ A : Finset (Lottery Y), ∀ x ∈ A, x.1 ∉ (hull A).extremePoints ℝ → C.P A x = 0) :
    ExtremeRule C := by
  classical
  intro A hA
  rw [Finset.sum_filter_of_ne, C.sum_eq_one A hA]
  intro x hx hne
  by_contra h'
  exact hne (h A x hx h')

/-- A point of `t A + (1 - t) B` with two representations is not an extreme point. -/
theorem not_extreme_of_two {t : unitInterval} (h1 : (t : ℝ) < 1)
    (h0 : 0 < (t : ℝ)) {A B : Finset (Lottery Y)} {a a' b b' : Lottery Y} (ha : a ∈ A)
    (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hne : (a, b) ≠ (a', b'))
    (h : mix t a b = mix t a' b') :
    (mix t a b).1 ∉ (hull (mixSet t A B)).extremePoints ℝ := by
  intro hex
  rw [mem_extremePoints] at hex
  have h2 := (hex.2 _ (mem_hull (mix_mem_mixSet t ha hb')) _ (mem_hull (mix_mem_mixSet t ha' hb))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext i
      have hi := congrArg (fun z : Lottery Y => z.1 i) h
      simp only [mix_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mix_apply]
      linarith⟩).1
  have eb : b' = b := mix_left_cancel h1 (Subtype.ext h2)
  subst eb
  exact hne (by rw [mix_right_cancel h0 h])

/-- Sums over a mixture of two sets, for an extreme system. -/
theorem ExtremeRule.sum_mixSet {C : ChoiceProbabilities (Lottery Y)} (hC : ExtremeRule C)
    {t : unitInterval} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (A B : Finset (Lottery Y))
    (g : Lottery Y → ℝ) :
    ∑ z ∈ mixSet t A B, C.P (mixSet t A B) z * g z =
      ∑ a ∈ A, ∑ b ∈ B, C.P (mixSet t A B) (mix t a b) * g (mix t a b) := by
  classical
  rw [← Finset.sum_product']
  conv_lhs => rw [mixSet]
  refine Finset.sum_image_of_pairwise_eq_zero ?_
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq hne h
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
  obtain ⟨ha', hb'⟩ := Finset.mem_product.1 hq
  have := hC.eq_zero (mix_mem_mixSet t ha hb) (not_extreme_of_two h1 h0 ha ha' hb hb' hne h)
  change C.P (mixSet t A B) (mix t a b) * _ = 0
  rw [this, zero_mul]

/-- Utility vectors matter only up to a positive factor and an additive constant. -/
theorem claim_7_3_scale_translation (A : Finset (Lottery Y)) (x : Lottery Y) (u : Y → ℝ) {k : ℝ}
    (hk : 0 < k) (c : ℝ) : (fun i => k * u i + c) ∈ optSet A x ↔ u ∈ optSet A x := by
  have e : ∀ y : Lottery Y, (fun i => k * u i + c) ⬝ᵥ y.1 = k * (u ⬝ᵥ y.1) + c := by
    intro y
    have h1 : ∑ i, y.1 i = 1 := y.2.2
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_one,
      mul_assoc]
  refine forall₂_congr fun y _ => ?_
  rw [e, e, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ hk

/-- **Footnote 5** (p. 109): expected-utility preferences satisfy independence. -/
theorem claim_7_3_independence (u : Y → ℝ) (x y z : Lottery Y) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) :
    u ⬝ᵥ y.1 ≤ u ⬝ᵥ x.1 ↔ u ⬝ᵥ (mix t y z).1 ≤ u ⬝ᵥ (mix t x z).1 := by
  rw [mix_dot, mix_dot, add_le_add_iff_right]
  exact (mul_le_mul_iff_right₀ h0).symm

end CE.StochasticChoice
