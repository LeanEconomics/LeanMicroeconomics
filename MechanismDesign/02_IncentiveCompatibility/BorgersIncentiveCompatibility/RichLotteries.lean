/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersIncentiveCompatibility.RichTypeSpaces
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weak monotonicity does not suffice for lotteries

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 5.7 (p. 109): Proposition 5.7
does not apply if the alternatives are lotteries. The set of all lotteries over three outcomes and
the type space of *all* vectors of Bernoulli utilities admit a decision rule that is weakly monotone
and not implementable. What fails is richness and not finiteness: expected utility is linear in the
lottery, whereas `proposition_5_7` holds for infinite sets of alternatives too.

The rule depends on the two utility differences `x₁ = θ₁ - θ₀`, `x₂ = θ₂ - θ₀`, cut off at `±1`, and
adds a small rotation to the identity.
-/

namespace Borgers.IncentiveCompatibility

/-- The lotteries over a finite set of outcomes. -/
abbrev RichLottery (ι : Type*) [Fintype ι] : Type _ :=
  {p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Expected utility of the lottery `p` for the vector `θ` of Bernoulli utilities. -/
def richExpectedUtility {ι : Type*} [Fintype ι] (p : RichLottery ι) (θ : ι → ℝ) : ℝ :=
  ∑ i, p.1 i * θ i

/-- A real number cut off at `-1` and `1`. -/
noncomputable def richClip (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- First coordinate of the rotated identity on the square. -/
noncomputable def richTwist₁ (a b : ℝ) : ℝ := a - (1 - a ^ 2) * b / 3

/-- Second coordinate of the rotated identity on the square. -/
noncomputable def richTwist₂ (a b : ℝ) : ℝ := b + (1 - b ^ 2) * a / 3

/-- The cut-off is in `[-1, 1]` and is `1` or `-1` where it changes the number. -/
theorem richClip_spec (x : ℝ) : -1 ≤ richClip x ∧ richClip x ≤ 1 ∧
    (richClip x = x ∨ (richClip x = 1 ∧ 1 ≤ x) ∨ (richClip x = -1 ∧ x ≤ -1)) := by
  unfold richClip
  rcases le_total x 1 with h | h
  · rcases le_total x (-1) with h' | h'
    · rw [min_eq_right h, max_eq_left h']
      exact ⟨le_rfl, by norm_num, Or.inr (Or.inr ⟨rfl, h'⟩)⟩
    · rw [min_eq_right h, max_eq_right h']
      exact ⟨h', h, Or.inl rfl⟩
  · rw [min_eq_left h, max_eq_right (by norm_num)]
    exact ⟨by norm_num, le_rfl, Or.inr (Or.inl ⟨rfl, h⟩)⟩

/-- The cut-off does not change numbers in `[-1, 1]`. -/
theorem richClip_of_mem {x : ℝ} (h : -1 ≤ x) (h' : x ≤ 1) : richClip x = x := by
  rw [richClip, min_eq_right h', max_eq_right h]

/-- The twist maps the square into `[-1, 1]` (first coordinate). -/
theorem richTwist₁_mem {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    -1 ≤ richTwist₁ a b ∧ richTwist₁ a b ≤ 1 := by
  have h1 : 0 ≤ (1 - a) * (1 + a) := mul_nonneg (by linarith) (by linarith)
  unfold richTwist₁
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hb')]
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 + b)]

/-- The twist maps the square into `[-1, 1]` (second coordinate). -/
theorem richTwist₂_mem {a b : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    -1 ≤ richTwist₂ a b ∧ richTwist₂ a b ≤ 1 := by
  have h1 : 0 ≤ (1 - b) * (1 + b) := mul_nonneg (by linarith) (by linarith)
  unfold richTwist₂
  constructor
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 + a)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 ha')]

/-- The twist is a monotone map of the square. -/
theorem richTwist_monotone {a b a' b' : ℝ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (ha' : -1 ≤ a' ∧ a' ≤ 1) (hb' : -1 ≤ b' ∧ b' ≤ 1) :
    0 ≤ (richTwist₁ a b - richTwist₁ a' b') * (a - a')
      + (richTwist₂ a b - richTwist₂ a' b') * (b - b') := by
  -- `d₁, d₂` are the differences and `m`, `r` symmetric expressions bounded by one
  have sq : ∀ {x : ℝ}, -1 ≤ x ∧ x ≤ 1 → x ^ 2 ≤ 1 := fun h => by nlinarith [h.1, h.2]
  have hid : (richTwist₁ a b - richTwist₁ a' b') * (a - a')
      + (richTwist₂ a b - richTwist₂ a' b') * (b - b')
      = (a - a') ^ 2 * (1 + (a + a') * (b + b') / 6) + (b - b') ^ 2 * (1 - (a + a') * (b + b') / 6)
        + (a - a') * (b - b') * ((a ^ 2 + a' ^ 2) / 2 - (b ^ 2 + b' ^ 2) / 2) / 3 := by
    unfold richTwist₁ richTwist₂; ring
  have h1 : |(a + a') * (b + b')| ≤ 4 := by
    rw [abs_mul]
    have h2 : |a + a'| ≤ 2 := abs_le.2 ⟨by linarith [ha.1, ha'.1], by linarith [ha.2, ha'.2]⟩
    have h3 : |b + b'| ≤ 2 := abs_le.2 ⟨by linarith [hb.1, hb'.1], by linarith [hb.2, hb'.2]⟩
    nlinarith [abs_nonneg (a + a'), abs_nonneg (b + b')]
  have h4 : |(a ^ 2 + a' ^ 2) / 2 - (b ^ 2 + b' ^ 2) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [sq ha, sq ha', sq hb, sq hb', sq_nonneg a, sq_nonneg a',
      sq_nonneg b, sq_nonneg b']
  have h5 : |(a - a') * (b - b') * ((a ^ 2 + a' ^ 2) / 2 - (b ^ 2 + b' ^ 2) / 2)|
      ≤ ((a - a') ^ 2 + (b - b') ^ 2) / 2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) h4).trans (abs_le.2 ⟨?_, ?_⟩)
    · nlinarith [sq_nonneg (a - a' + (b - b'))]
    · nlinarith [sq_nonneg (a - a' - (b - b'))]
  rw [hid]
  have h1' := abs_le.1 h1
  have h5' := abs_le.1 h5
  have h6 : (a - a') ^ 2 * (1 / 3) ≤ (a - a') ^ 2 * (1 + (a + a') * (b + b') / 6) :=
    mul_le_mul_of_nonneg_left (by linarith [h1'.1]) (sq_nonneg _)
  have h7 : (b - b') ^ 2 * (1 / 3) ≤ (b - b') ^ 2 * (1 - (a + a') * (b + b') / 6) :=
    mul_le_mul_of_nonneg_left (by linarith [h1'.2]) (sq_nonneg _)
  linarith [h5'.1, sq_nonneg (a - a'), sq_nonneg (b - b')]

/-- If `f` and `f'` are values in `[-1, 1]` that equal `±1` where the cut-off binds, then replacing
the numbers by their cut-offs lowers the product of differences. -/
theorem richClip_mul_le {x x' f f' : ℝ} (hf : -1 ≤ f ∧ f ≤ 1) (hf' : -1 ≤ f' ∧ f' ≤ 1)
    (h1 : richClip x = 1 → f = 1) (h2 : richClip x = -1 → f = -1)
    (h1' : richClip x' = 1 → f' = 1) (h2' : richClip x' = -1 → f' = -1) :
    (f - f') * (richClip x - richClip x') ≤ (f - f') * (x - x') := by
  have key : ∀ {y g g' : ℝ}, (-1 ≤ g' ∧ g' ≤ 1) → (richClip y = 1 → g = 1) →
      (richClip y = -1 → g = -1) → 0 ≤ (g - g') * (y - richClip y) := by
    intro y g g' hg' k1 k2
    rcases (richClip_spec y).2.2 with h | ⟨h, hy⟩ | ⟨h, hy⟩
    · rw [h, sub_self, mul_zero]
    · rw [k1 h, h]
      exact mul_nonneg (by linarith [hg'.2]) (by linarith)
    · rw [k2 h, h]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hg'.1]) (by linarith)
  nlinarith [key (y := x) hf' h1 h2, key (y := x') hf h1' h2']

/-- First coordinate of the decision rule before rescaling. -/
noncomputable def richField₁ (θ : Fin 3 → ℝ) : ℝ :=
  richTwist₁ (richClip (θ 1 - θ 0)) (richClip (θ 2 - θ 0))

/-- Second coordinate of the decision rule before rescaling. -/
noncomputable def richField₂ (θ : Fin 3 → ℝ) : ℝ :=
  richTwist₂ (richClip (θ 1 - θ 0)) (richClip (θ 2 - θ 0))

/-- The first coordinate lies in `[-1, 1]`. -/
theorem richField₁_mem (θ : Fin 3 → ℝ) : -1 ≤ richField₁ θ ∧ richField₁ θ ≤ 1 :=
  richTwist₁_mem (richClip_spec _).1 (richClip_spec _).2.1 (richClip_spec _).1
    (richClip_spec _).2.1

/-- The second coordinate lies in `[-1, 1]`. -/
theorem richField₂_mem (θ : Fin 3 → ℝ) : -1 ≤ richField₂ θ ∧ richField₂ θ ≤ 1 :=
  richTwist₂_mem (richClip_spec _).1 (richClip_spec _).2.1 (richClip_spec _).1
    (richClip_spec _).2.1

/-- The decision rule: outcomes `1` and `2` get the rescaled coordinates as probabilities. -/
noncomputable def richLotteryRule (θ : Fin 3 → ℝ) : RichLottery (Fin 3) :=
  ⟨![1 - (richField₁ θ + 1) / 4 - (richField₂ θ + 1) / 4, (richField₁ θ + 1) / 4,
      (richField₂ θ + 1) / 4], by
    have h1 := richField₁_mem θ
    have h2 := richField₂_mem θ
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ 1 - (richField₁ θ + 1) / 4 - (richField₂ θ + 1) / 4
        linarith [h1.2, h2.2]
      · change 0 ≤ (richField₁ θ + 1) / 4
        linarith [h1.1]
      · change 0 ≤ (richField₂ θ + 1) / 4
        linarith [h2.1]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring⟩

/-- Expected utility from the report `θ'` in terms of utility differences. -/
theorem richExpectedUtility_rule (θ θ' : Fin 3 → ℝ) :
    richExpectedUtility (richLotteryRule θ') θ = θ 0
      + ((richField₁ θ' + 1) * (θ 1 - θ 0) + (richField₂ θ' + 1) * (θ 2 - θ 0)) / 4 := by
  simp only [richExpectedUtility, richLotteryRule, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The rule is weakly monotone on the set of all Bernoulli utility vectors. -/
theorem richLotteryRule_weaklyMonotone :
    WeaklyMonotone richExpectedUtility richLotteryRule := by
  intro θ θ'
  simp only [richExpectedUtility_rule]
  have h1 := richTwist_monotone
    ⟨(richClip_spec (θ 1 - θ 0)).1, (richClip_spec (θ 1 - θ 0)).2.1⟩
    ⟨(richClip_spec (θ 2 - θ 0)).1, (richClip_spec (θ 2 - θ 0)).2.1⟩
    ⟨(richClip_spec (θ' 1 - θ' 0)).1, (richClip_spec (θ' 1 - θ' 0)).2.1⟩
    ⟨(richClip_spec (θ' 2 - θ' 0)).1, (richClip_spec (θ' 2 - θ' 0)).2.1⟩
  have h2 := richClip_mul_le (x := θ 1 - θ 0) (x' := θ' 1 - θ' 0) (richField₁_mem θ)
    (richField₁_mem θ') (fun h => by simp [richField₁, richTwist₁, h])
    (fun h => by simp [richField₁, richTwist₁, h])
    (fun h => by simp [richField₁, richTwist₁, h])
    (fun h => by simp [richField₁, richTwist₁, h])
  have h3 := richClip_mul_le (x := θ 2 - θ 0) (x' := θ' 2 - θ' 0) (richField₂_mem θ)
    (richField₂_mem θ') (fun h => by simp [richField₂, richTwist₂, h])
    (fun h => by simp [richField₂, richTwist₂, h])
    (fun h => by simp [richField₂, richTwist₂, h])
    (fun h => by simp [richField₂, richTwist₂, h])
  have h4 : 0 ≤ (richField₁ θ - richField₁ θ') * ((θ 1 - θ 0) - (θ' 1 - θ' 0))
      + (richField₂ θ - richField₂ θ') * ((θ 2 - θ 0) - (θ' 2 - θ' 0)) :=
    h1.trans (add_le_add h2 h3)
  linarith

/-- The rule is not implementable: a cycle of twelve types around the origin gains in total. -/
theorem richLotteryRule_not_implementable :
    ¬ Implementable richExpectedUtility richLotteryRule := by
  rintro ⟨t, ht⟩
  have key : ∀ a b a' b' : ℝ, (-1 ≤ a ∧ a ≤ 1) → (-1 ≤ b ∧ b ≤ 1) → (-1 ≤ a' ∧ a' ≤ 1) →
      (-1 ≤ b' ∧ b' ≤ 1) →
      ((richTwist₁ a b + 1) * a' + (richTwist₂ a b + 1) * b') / 4 - t ![0, a, b]
        ≤ ((richTwist₁ a' b' + 1) * a' + (richTwist₂ a' b' + 1) * b') / 4 - t ![0, a', b'] := by
    intro a b a' b' ha hb ha' hb'
    have h := ht ![0, a', b'] ![0, a, b]
    simp only [richExpectedUtility_rule, richField₁, richField₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, sub_zero, zero_add, richClip_of_mem ha.1 ha.2,
      richClip_of_mem hb.1 hb.2, richClip_of_mem ha'.1 ha'.2, richClip_of_mem hb'.1 hb'.2] at h
    exact h
  have h1 := key (7 / 50) (2 / 50) (5 / 50) (5 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := key (5 / 50) (5 / 50) (2 / 50) (7 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := key (2 / 50) (7 / 50) (-2 / 50) (7 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h4 := key (-2 / 50) (7 / 50) (-5 / 50) (5 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h5 := key (-5 / 50) (5 / 50) (-7 / 50) (2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h6 := key (-7 / 50) (2 / 50) (-7 / 50) (-2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h7 := key (-7 / 50) (-2 / 50) (-5 / 50) (-5 / 50) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := key (-5 / 50) (-5 / 50) (-2 / 50) (-7 / 50) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := key (-2 / 50) (-7 / 50) (2 / 50) (-7 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h10 := key (2 / 50) (-7 / 50) (5 / 50) (-5 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h11 := key (5 / 50) (-5 / 50) (7 / 50) (-2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h12 := key (7 / 50) (-2 / 50) (7 / 50) (2 / 50) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [richTwist₁, richTwist₂] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  linarith

/-- **Section 5.7** (Börgers, p. 109). Weak monotonicity does not imply implementability when the
alternatives are the lotteries over three outcomes, even if every vector of Bernoulli utilities is a
type. -/
theorem claim_5_7_lotteries :
    ∃ q : (Fin 3 → ℝ) → RichLottery (Fin 3),
      WeaklyMonotone richExpectedUtility q ∧ ¬ Implementable richExpectedUtility q :=
  ⟨richLotteryRule, richLotteryRule_weaklyMonotone, richLotteryRule_not_implementable⟩

/-- The type space of all Bernoulli utilities on lotteries is rich in the printed sense of
Definition 5.10, because it contains the constant utilities, but it is not a rich domain: the
utilities of the types are not all the functions representing any order of the lotteries. -/
theorem claim_5_7_lotteries_not_richDomain :
    IsRich (richExpectedUtility (ι := Fin 3)) ∧
      ¬ IsRichDomain (richExpectedUtility (ι := Fin 3)) := by
  refine ⟨⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial, fun v hv => ?_⟩,
    fun h => richLotteryRule_not_implementable
      (proposition_5_7 h richLotteryRule_weaklyMonotone)⟩
  refine ⟨fun _ => v (richLotteryRule 0), fun p => ?_⟩
  rw [richExpectedUtility, ← Finset.sum_mul, p.2.2, one_mul]
  exact le_antisymm (hv _ _ trivial) (hv _ _ trivial)

end Borgers.IncentiveCompatibility
