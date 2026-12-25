/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import StrzaleckiMenusExpectations.MenuUtility

/-!
# Normalized Bernoulli utilities as subjective states

Strzalecki, *Stochastic Choice Theory*, Section 8.2.2 (p. 116). Every nonconstant Bernoulli utility
`u` on a finite set `Z` is `u = k n + d` with `k > 0` and `n` in the compact set `normalStates Z` of
the utilities with mean zero and maximum one. The scale `k = spread u` is the difference between the
value of the menu of all sure prizes and the value of the uniform lottery, so that the constant
function one on `normalStates Z` is a difference of support functions.

* `menuMax_decomp`: `max_A E_p u = k max_A E_p n + d`.
* `prefOf_eq_iff`: two Bernoulli utilities represent the same preference over lotteries iff both are
  constant, or neither is constant and they have the same normalization.
-/

namespace Strzalecki.MenusExpectations

open StochasticRisk

universe u

variable {Z : Type u} [Fintype Z]

/-! ### The normalization -/

/-- The **normalized Bernoulli utilities**: mean zero and largest value one. -/
def normalStates (Z : Type u) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ (∀ z, u z ≤ 1) ∧ ∃ z, u z = 1}

theorem isCompact_normalStates : IsCompact (normalStates Z) := by
  have h1 : IsClosed (normalStates Z) := by
    have e : normalStates Z = {u : Z → ℝ | ∑ z, u z = 0} ∩ ((⋂ z, {u : Z → ℝ | u z ≤ 1}) ∩
        ⋃ z, {u : Z → ℝ | u z = 1}) := by
      ext u
      simp [normalStates]
    rw [e]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun z => isClosed_le (continuous_apply z) continuous_const).inter
        (isClosed_iUnion_of_finite fun z => isClosed_eq (continuous_apply z) continuous_const))
  have h0 : IsCompact (Set.Icc (fun _ : Z => -(Fintype.card Z : ℝ)) fun _ => 1) := isCompact_Icc
  refine h0.of_isClosed_subset h1 fun u hu => ⟨fun z => ?_, fun z => hu.2.1 z⟩
  classical
  have h2 := Finset.sum_erase_add Finset.univ u (Finset.mem_univ z)
  have h3 : ∑ x ∈ Finset.univ.erase z, u x ≤ ∑ _x ∈ (Finset.univ : Finset Z), (1 : ℝ) :=
    (Finset.sum_le_sum fun x _ => hu.2.1 x).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => zero_le_one)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
  have h4 := hu.1
  linarith

variable [Nonempty Z]

/-- The uniform lottery. -/
noncomputable def uniformLottery (Z : Type u) [Fintype Z] [Nonempty Z] : Lottery Z :=
  lotteryEquiv.symm ⟨fun _ => (Fintype.card Z : ℝ)⁻¹, fun _ => inv_nonneg.2 (Nat.cast_nonneg _), by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]⟩

theorem EU_uniform (u : Z → ℝ) :
    EU u (uniformLottery Z) = (Fintype.card Z : ℝ)⁻¹ * ∑ z, u z := by
  rw [EU_eq_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => rfl

/-- The menu of all sure prizes. -/
noncomputable def sureMenu (Z : Type u) [Fintype Z] [Nonempty Z] : LotteryMenu Z :=
  ⟨Set.range pointMass, Set.range_nonempty _, ((Set.finite_range _).image _).isCompact⟩

theorem menuMax_sure_le_iff {u : Z → ℝ} {c : ℝ} :
    menuMax (EU u) (sureMenu Z) ≤ c ↔ ∀ z, u z ≤ c := by
  rw [menuMax_le_iff]
  constructor
  · intro h z
    have := h _ ⟨z, rfl⟩
    rwa [EU_pointMass] at this
  · rintro h _ ⟨z, rfl⟩
    rw [EU_pointMass]
    exact h z

/-- No menu is better than the menu of all sure prizes. -/
theorem menuMax_le_sure (u : Z → ℝ) (A : LotteryMenu Z) :
    menuMax (EU u) A ≤ menuMax (EU u) (sureMenu Z) := by
  refine menuMax_le_iff.2 fun p _ => ?_
  have h := EU_mono (u := u) (v := fun _ => menuMax (EU u) (sureMenu Z)) (p := p)
    fun z _ => menuMax_sure_le_iff.1 le_rfl z
  rwa [EU_const] at h

/-- The **scale** of a Bernoulli utility: its largest value minus its mean. -/
noncomputable def spread (u : Z → ℝ) : ℝ :=
  menuMax (EU u) (sureMenu Z) - EU u (uniformLottery Z)

theorem spread_nonneg (u : Z → ℝ) : 0 ≤ spread u := by
  have h := menuMax_le_sure u (singleLM (uniformLottery Z))
  rw [menuMax_single] at h
  exact sub_nonneg.2 h

/-- The scale is zero iff the utility is constant. -/
theorem spread_eq_zero_iff {u : Z → ℝ} :
    spread u = 0 ↔ ∀ z, u z = EU u (uniformLottery Z) := by
  constructor
  · intro h
    have h1 : ∀ z, u z ≤ EU u (uniformLottery Z) := by
      rw [← menuMax_sure_le_iff]
      exact (sub_eq_zero.1 h).le
    have hc : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : ∑ z, (EU u (uniformLottery Z) - u z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, EU_uniform,
        mul_inv_cancel_left₀ hc, sub_self]
    intro z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.2 (h1 z)).1 h2 z
      (Finset.mem_univ z)
    linarith
  · intro h
    refine le_antisymm (sub_nonpos.2 ?_) (spread_nonneg u)
    exact menuMax_sure_le_iff.2 fun z => (h z).le

/-- The scale is positive iff the utility is not constant. -/
theorem spread_pos_iff {u : Z → ℝ} : 0 < spread u ↔ ∃ x y, u x ≠ u y := by
  rw [lt_iff_le_and_ne, and_iff_right (spread_nonneg u), ne_comm, Ne, spread_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    refine h fun z => ?_
    rw [show u = fun _ => u z from funext fun x => hne x z, EU_const]
  · rintro ⟨x, y, hxy⟩ h
    exact hxy ((h x).trans (h y).symm)

/-- The **normalization** of a Bernoulli utility. -/
noncomputable def normalState (u : Z → ℝ) : Z → ℝ :=
  fun z => (spread u)⁻¹ * (u z - EU u (uniformLottery Z))

theorem eq_normalState (u : Z → ℝ) :
    u = fun z => spread u * normalState u z + EU u (uniformLottery Z) := by
  funext z
  by_cases h : spread u = 0
  · rw [h, zero_mul, zero_add]
    exact spread_eq_zero_iff.1 h z
  · rw [normalState, mul_inv_cancel_left₀ h, sub_add_cancel]

/-- The largest expected utility in terms of the normalized utility. -/
theorem menuMax_decomp (u : Z → ℝ) (A : LotteryMenu Z) : menuMax (EU u) A =
    spread u * menuMax (EU (normalState u)) A + EU u (uniformLottery Z) := by
  conv_lhs => rw [eq_normalState u]
  exact menuMax_affine _ (spread_nonneg u) _ A

theorem EU_decomp (u : Z → ℝ) (p : Lottery Z) : EU u p =
    spread u * EU (normalState u) p + EU u (uniformLottery Z) := by
  conv_lhs => rw [eq_normalState u]
  exact EU_affine _ _ _ p

theorem EU_uniform_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) :
    EU u (uniformLottery Z) = 0 := by rw [EU_uniform, hu.1, mul_zero]

theorem menuMax_sure_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) :
    menuMax (EU u) (sureMenu Z) = 1 := by
  obtain ⟨z, hz⟩ := hu.2.2
  refine le_antisymm (menuMax_sure_le_iff.2 hu.2.1) ?_
  rw [← hz]
  exact menuMax_sure_le_iff.1 le_rfl z

theorem spread_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) : spread u = 1 := by
  rw [spread, menuMax_sure_of_mem hu, EU_uniform_of_mem hu, sub_zero]

theorem normalState_mem {u : Z → ℝ} (h : 0 < spread u) : normalState u ∈ normalStates Z := by
  have h1 : ∀ z, u z ≤ menuMax (EU u) (sureMenu Z) := menuMax_sure_le_iff.1 le_rfl
  refine ⟨?_, fun z => ?_, ?_⟩
  · have hc : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [normalState]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      EU_uniform, mul_inv_cancel_left₀ hc, sub_self, mul_zero]
  · rw [normalState, inv_mul_le_iff₀ h, mul_one]
    exact sub_le_sub_right (h1 z) _
  · obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_menuMax u (sureMenu Z)
    refine ⟨z, ?_⟩
    rw [EU_pointMass] at hz
    rw [normalState, hz]
    exact inv_mul_cancel₀ h.ne'

theorem spread_affine (u : Z → ℝ) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    spread (fun z => c * u z + d) = c * spread u := by
  rw [spread, menuMax_affine u hc, EU_affine, spread]
  ring

theorem normalState_affine (u : Z → ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    normalState (fun z => c * u z + d) = normalState u := by
  funext z
  rw [normalState, spread_affine u hc.le, EU_affine, normalState, mul_inv]
  field_simp
  ring

theorem normalState_of_mem {u : Z → ℝ} (hu : u ∈ normalStates Z) : normalState u = u := by
  funext z
  rw [normalState, spread_of_mem hu, EU_uniform_of_mem hu, inv_one, one_mul, sub_zero]

/-- A comparison of support functions on the normalized utilities extends to all utilities. -/
theorem menuMax_le_of_normal {A B : LotteryMenu Z}
    (h : ∀ u ∈ normalStates Z, menuMax (EU u) B ≤ menuMax (EU u) A) (u : Z → ℝ) :
    menuMax (EU u) B ≤ menuMax (EU u) A := by
  rw [menuMax_decomp u A, menuMax_decomp u B]
  rcases (spread_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact add_le_add (mul_le_mul_of_nonneg_left (h _ (normalState_mem h0)) h0.le) le_rfl

/-! ### Measurability -/

omit [Fintype Z] [Nonempty Z] in
theorem continuous_EU (p : Lottery Z) : Continuous fun u : Z → ℝ => EU u p := by
  simp only [EU_eq_support]
  fun_prop

theorem continuous_spread : Continuous (spread (Z := Z)) :=
  (continuous_menuMax _).sub (continuous_EU _)

theorem measurable_normalState : Measurable (normalState (Z := Z)) :=
  measurable_pi_iff.2 fun z => continuous_spread.measurable.inv.mul
    ((measurable_pi_apply z).sub (continuous_EU _).measurable)

omit [Nonempty Z] in
theorem measurableSet_normalStates : MeasurableSet (normalStates Z) :=
  isCompact_normalStates.isClosed.measurableSet

/-! ### Preferences over lotteries -/

omit [Fintype Z] [Nonempty Z] in
/-- The preference over lotteries that is represented by `U`, the book's `≽_ω` for
`U = U(·, ω)` (Strzalecki, p. 116). -/
def prefOf (U : Lottery Z → ℝ) : Lottery Z → Lottery Z → Prop := fun p q => U q ≤ U p

omit [Fintype Z] [Nonempty Z] in
theorem prefOf_eq_iff_affine {u v : Z → ℝ} :
    prefOf (EU u) = prefOf (EU v) ↔ ∃ c > 0, ∃ d : ℝ, ∀ z, v z = c * u z + d := by
  constructor
  · intro h
    refine Kreps.ChoiceUnderUncertainty.proposition_5_3_unique (r := prefOf (EU u))
      (fun _ _ => Iff.rfl) ?_
    rw [h]
    exact fun _ _ => Iff.rfl
  · rintro ⟨c, hc, d, h⟩
    rw [show v = fun z => c * u z + d from funext h]
    funext p q
    simp only [prefOf, EU_affine, add_le_add_iff_right, mul_le_mul_iff_right₀ hc]

/-- Two Bernoulli utilities represent the same preference iff both are constant or they have the
same normalization. -/
theorem prefOf_eq_iff {u v : Z → ℝ} : prefOf (EU u) = prefOf (EU v) ↔
    (spread u = 0 ∧ spread v = 0) ∨
      (0 < spread u ∧ 0 < spread v ∧ normalState u = normalState v) := by
  rw [prefOf_eq_iff_affine]
  constructor
  · rintro ⟨c, hc, d, h⟩
    rw [show v = fun z => c * u z + d from funext h, spread_affine u hc.le,
      normalState_affine u hc]
    rcases (spread_nonneg u).eq_or_lt with h0 | h0
    · exact Or.inl ⟨h0.symm, by rw [← h0, mul_zero]⟩
    · exact Or.inr ⟨h0, mul_pos hc h0, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨1, one_pos, EU v (uniformLottery Z) - EU u (uniformLottery Z), fun z => ?_⟩
      rw [spread_eq_zero_iff.1 h1 z, spread_eq_zero_iff.1 h2 z]
      ring
    · refine ⟨spread v / spread u, div_pos h2 h1,
        EU v (uniformLottery Z) - spread v / spread u * EU u (uniformLottery Z), fun z => ?_⟩
      rw [congrFun (eq_normalState v) z, ← h3]
      conv_rhs => rw [congrFun (eq_normalState u) z]
      field_simp
      ring

end Strzalecki.MenusExpectations
