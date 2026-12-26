/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEUncertainty.ObjectiveData
import CEFoundations.UtilityRepresentation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

/-!
# Acts, null states and monotone preferences

Chambers and Echenique, *Revealed Preference Theory*, Section 8.3, pp. 123-124: definitions.

An act is a function `f : Ω → X` from a finite set of states to an arbitrary set of payoffs. A
payoff `x` is identified with the constant act `constAct x`, and a relation `R` on acts ranks
payoffs through constant acts (`constRank R`). Null states and monotonicity are those of p. 124:
null states are defined from the relation itself, and the strict part of monotonicity asks for a
strict improvement in a state that is not null.

The set `Δ(Ω)` of priors is `probSimplex Ω`. It is empty when `Ω` is.
-/

namespace CE.Uncertainty

open CE.Foundations

variable {Ω X : Type*}

/-- The **constant act** with payoff `x`, p. 124. -/
def constAct (Ω : Type*) {X : Type*} (x : X) : Ω → X := fun _ => x

/-- The ranking of payoffs through constant acts, p. 124. -/
def constRank (R : (Ω → X) → (Ω → X) → Prop) (x y : X) : Prop := R (constAct Ω x) (constAct Ω y)

/-- State `ω` is **null** (p. 124): `xωf ∼ yωf` for all payoffs `x, y` and all acts `f`. The act
`xωf` is `Function.update f ω x`. -/
def NullState [DecidableEq Ω] (R : (Ω → X) → (Ω → X) → Prop) (ω : Ω) : Prop :=
  ∀ (x y : X) (f : Ω → X), IndiffPart R (Function.update f ω x) (Function.update f ω y)

/-- **Monotonicity** (p. 124): an act that is at least as good state by state is at least as good,
and better if it is better in some state that is not null. -/
def MonotoneActs [DecidableEq Ω] (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∀ f g : Ω → X, (∀ ω, constRank R (f ω) (g ω)) → R f g ∧
    ((∃ ω, ¬ NullState R ω ∧ StrictPart (constRank R) (f ω) (g ω)) → StrictPart R f g)

/-- The expected utility of the act `f` for the utility `u` and the prior `p`. -/
def seuValue [Fintype Ω] (u : X → ℝ) (p : Ω → ℝ) (f : Ω → X) : ℝ := ∑ ω, u (f ω) * p ω

/-- The relation on acts given by expected utility for `u` and `p`. -/
def seuRel [Fintype Ω] (u : X → ℝ) (p : Ω → ℝ) (f g : Ω → X) : Prop :=
  seuValue u p g ≤ seuValue u p f

/-- `R` is a **subjective expected utility preference** (p. 124). -/
def IsSEUPreference [Fintype Ω] (R : (Ω → X) → (Ω → X) → Prop) : Prop :=
  ∃ (u : X → ℝ) (p : Ω → ℝ), p ∈ probSimplex Ω ∧ ∀ f g, R f g ↔ seuRel u p f g

variable {R : (Ω → X) → (Ω → X) → Prop}

theorem constRank_isPreference (hR : IsPreference R) : IsPreference (constRank R) :=
  ⟨fun _ _ => hR.complete _ _, fun _ _ _ => hR.trans _ _ _⟩

/-! ### Null states -/

/-- Changing the payoffs of an act in null states only is a matter of indifference. -/
theorem act_indiff_of_null [Finite Ω] [DecidableEq Ω] (hR : IsPreference R) {f g : Ω → X}
    (h : ∀ ω, ¬ NullState R ω → f ω = g ω) : IndiffPart R f g := by
  have hI := claim_1_2_indiffPart hR
  have key : ∀ S : Finset Ω, (∀ ω ∈ S, NullState R ω) →
      IndiffPart R (fun ω => if ω ∈ S then f ω else g ω) g := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => by simpa using hI.refl g
    | insert a S ha ih =>
      intro hS
      refine hI.trans _ _ _ ?_ (ih fun ω hω => hS ω (Finset.mem_insert_of_mem hω))
      have h1 := hS a (Finset.mem_insert_self a S) (f a) (g a) fun ω => if ω ∈ S then f ω else g ω
      convert h1 using 1 <;> funext ω <;> by_cases hω : ω = a
      · subst hω; simp
      · simp [hω]
      · subst hω; simp [ha]
      · simp [hω]
  classical
  cases nonempty_fintype Ω
  have h2 := key (Finset.univ.filter fun ω => NullState R ω) (by simp)
  convert h2 using 1
  funext ω
  by_cases hω : NullState R ω
  · simp [hω]
  · simp [hω, h ω hω]

/-- Every state is null exactly when the preference is indifferent between all acts. -/
theorem claim_8_3_all_null_iff [Finite Ω] [DecidableEq Ω] (hR : IsPreference R) :
    (∀ ω, NullState R ω) ↔ ∀ f g, R f g :=
  ⟨fun h _ _ => (act_indiff_of_null hR fun ω hω => absurd (h ω) hω).1,
    fun h _ _ _ _ => ⟨h _ _, h _ _⟩⟩

/-- Under monotonicity, an act that is strictly better than another is strictly better in some
state that is not null (first step of the proof of Theorem 8.7, p. 124). -/
theorem claim_8_3_exists_better_state [Finite Ω] [DecidableEq Ω] (hR : IsPreference R)
    (hm : MonotoneActs R) {f g : Ω → X} (h : StrictPart R f g) :
    ∃ ω, ¬ NullState R ω ∧ StrictPart (constRank R) (f ω) (g ω) := by
  classical
  by_contra hn
  push Not at hn
  have h1 : IndiffPart R (fun ω => if NullState R ω then f ω else g ω) g :=
    act_indiff_of_null hR fun ω hω => by simp [hω]
  refine h.2 (hR.trans _ _ _ h1.2 (hm _ _ fun ω => ?_).1)
  by_cases hω : NullState R ω
  · simpa [hω] using (constRank_isPreference hR).refl (f ω)
  · simpa [hω] using (constRank_isPreference hR).complete.not_strictPart_iff.1 (hn ω hω)

/-- Under monotonicity, if some state is not null then some payoff is strictly better than some
other one. -/
theorem claim_8_3_exists_better_payoff [Finite Ω] [DecidableEq Ω] (hR : IsPreference R)
    (hm : MonotoneActs R) {ω : Ω} (h : ¬ NullState R ω) :
    ∃ x y, StrictPart (constRank R) x y := by
  by_contra hn
  push Not at hn
  have hall : ∀ x y, constRank R x y :=
    fun x y => (constRank_isPreference hR).complete.not_strictPart_iff.1 (hn y x)
  exact h ((claim_8_3_all_null_iff hR).2 (fun f g => (hm f g fun _ => hall _ _).1) ω)

/-- An extreme case: total indifference satisfies monotonicity, and all
states are null. -/
theorem monotoneActs_total [DecidableEq Ω] :
    MonotoneActs (fun _ _ : Ω → X => True) ∧
      ∀ ω, NullState (fun _ _ : Ω → X => True) ω :=
  ⟨fun _ _ _ => ⟨trivial, fun ⟨_, _, h⟩ => absurd trivial h.2⟩, fun _ _ _ _ => ⟨trivial, trivial⟩⟩

/-! ### Subjective expected utility preferences -/

variable [Fintype Ω] {u : X → ℝ} {p : Ω → ℝ}

/-- A point mass is a prior. -/
theorem single_mem_probSimplex [DecidableEq Ω] (ω : Ω) : Pi.single ω 1 ∈ probSimplex Ω := by
  refine ⟨fun ω' => ?_, by simp⟩
  by_cases h : ω' = ω
  · subst h; simp
  · simp [h]

theorem seuRel_represents (u : X → ℝ) (p : Ω → ℝ) : Represents (seuValue u p) (seuRel u p) :=
  fun _ _ => Iff.rfl

/-- A subjective expected utility preference is a preference relation. -/
theorem IsSEUPreference.isPreference (h : IsSEUPreference R) : IsPreference R := by
  obtain ⟨u, p, -, h⟩ := h
  exact Represents.isPreference (u := seuValue u p) h

theorem seuValue_constAct (hp : p ∈ probSimplex Ω) (x : X) :
    seuValue u p (constAct Ω x) = u x := by
  simp only [seuValue, constAct]
  rw [← Finset.mul_sum, hp.2, mul_one]

/-- Subjective expected utility ranks constant acts by the utility of their payoffs. -/
theorem seuRel_constRank (hp : p ∈ probSimplex Ω) : Represents u (constRank (seuRel u p)) := by
  intro x y
  rw [constRank, seuRel, seuValue_constAct hp, seuValue_constAct hp]

theorem seuValue_update_sub [DecidableEq Ω] (ω : Ω) (x y : X) (f : Ω → X) :
    seuValue u p (Function.update f ω x) - seuValue u p (Function.update f ω y) =
      (u x - u y) * p ω := by
  rw [seuValue, seuValue, ← Finset.sum_sub_distrib, Finset.sum_eq_single ω]
  · simp [sub_mul]
  · intro b _ hb
    simp [hb]
  · exact fun h => absurd (Finset.mem_univ ω) h

/-- For subjective expected utility a state is null iff its probability is zero or the utility
function is constant. -/
theorem claim_8_3_seu_null_iff [DecidableEq Ω] (ω : Ω) :
    NullState (seuRel u p) ω ↔ p ω = 0 ∨ ∀ x y, u x = u y := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨hp, x, y, hxy⟩ := hn
    have h1 := h x y (constAct Ω x)
    have h2 := seuValue_update_sub (u := u) (p := p) ω x y (constAct Ω x)
    rw [le_antisymm h1.2 h1.1, sub_self] at h2
    exact mul_ne_zero (sub_ne_zero.2 hxy) hp h2.symm
  · intro h x y f
    have h2 := seuValue_update_sub (u := u) (p := p) ω x y f
    have h3 : (u x - u y) * p ω = 0 := by
      rcases h with h | h
      · rw [h, mul_zero]
      · rw [h x y, sub_self, zero_mul]
    rw [h3, sub_eq_zero] at h2
    exact ⟨h2.ge, h2.le⟩

theorem seuRel_monotone [DecidableEq Ω] (hp : p ∈ probSimplex Ω) :
    MonotoneActs (seuRel u p) := by
  have hc := seuRel_constRank (u := u) hp
  intro f g h
  have hle : ∀ ω ∈ Finset.univ, u (g ω) * p ω ≤ u (f ω) * p ω :=
    fun ω _ => mul_le_mul_of_nonneg_right ((hc _ _).1 (h ω)) (hp.1 ω)
  refine ⟨Finset.sum_le_sum hle, ?_⟩
  rintro ⟨ω, hω, hs⟩
  rw [claim_8_3_seu_null_iff] at hω
  push Not at hω
  refine (seuRel_represents u p).strict_iff.2 (Finset.sum_lt_sum hle ⟨ω, Finset.mem_univ ω, ?_⟩)
  exact mul_lt_mul_of_pos_right (hc.strict_iff.1 hs) (lt_of_le_of_ne (hp.1 ω) (Ne.symm hω.1))

/-- Subjective expected utility preferences satisfy monotonicity. -/
theorem claim_8_3_seu_monotone [DecidableEq Ω] (h : IsSEUPreference R) : MonotoneActs R := by
  obtain ⟨u, p, hp, h⟩ := h
  obtain rfl : R = seuRel u p := funext fun f => funext fun g => propext (h f g)
  exact seuRel_monotone hp

/-- Without states there is no subjective expected utility preference: there is no probability
measure on the empty set. -/
theorem claim_8_3_no_states [IsEmpty Ω] (R : (Ω → X) → (Ω → X) → Prop) :
    ¬ IsSEUPreference R := by
  rintro ⟨u, p, hp, -⟩
  simpa using hp.2

/-- A concrete case: two states, one of them null, payoffs on the real line. -/
theorem monotoneActs_instance : ∃ R : (Bool → ℝ) → (Bool → ℝ) → Prop, IsSEUPreference R ∧
    IsPreference R ∧ MonotoneActs R ∧ NullState R false ∧ ¬ NullState R true ∧
      StrictPart (constRank R) 1 0 := by
  have hp : (fun b : Bool => if b then (1 : ℝ) else 0) ∈ probSimplex Bool :=
    ⟨fun b => by cases b <;> simp, by simp⟩
  have hs : IsSEUPreference (seuRel (fun x : ℝ => x) fun b : Bool => if b then (1 : ℝ) else 0) :=
    ⟨_, _, hp, fun _ _ => Iff.rfl⟩
  refine ⟨_, hs, hs.isPreference, claim_8_3_seu_monotone hs, ?_, ?_, ?_⟩
  · rw [claim_8_3_seu_null_iff]
    exact Or.inl (by simp)
  · rw [claim_8_3_seu_null_iff]
    push Not
    exact ⟨by simp, 1, 0, one_ne_zero⟩
  · exact (seuRel_constRank hp).strict_iff.2 zero_lt_one

end CE.Uncertainty
