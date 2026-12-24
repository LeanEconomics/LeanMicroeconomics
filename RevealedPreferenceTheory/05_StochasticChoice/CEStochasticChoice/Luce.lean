/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEFoundations.UtilityRepresentation
import CEStochasticChoice.StochasticPreferences
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Luce's model

Chambers and Echenique, *Revealed Preference Theory*, §7.2, pp. 103-104: Luce's independence of
irrelevant alternatives, the Luce model and equation (7.11), the relation `≽*`, the test with the
index `u = P_X`, and Debreu's example of the car and the two buses.

The set `X` of alternatives is arbitrary unless it is stated to be finite. The book lets the index
`u` take values in `ℝ₊`; (7.11) for one-element sets forces `u > 0` (`luce_index_pos`), so there is
no division by zero in a system that conforms to the model.
-/

namespace CE.StochasticChoice

variable {X : Type*}

/-- A system of choice probabilities **conforms to the Luce model with index `u`** (p. 104): `u ≥ 0`
and (7.11) holds, `P_A(y) = u(y) / ∑_{x ∈ A} u(x)`. -/
def LuceIndex (C : ChoiceProbabilities X) (u : X → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ A : Finset X, ∀ y ∈ A, C.P A y = u y / ∑ x ∈ A, u x

/-- A system of choice probabilities **conforms to the Luce model** (p. 104). -/
def LuceModel (C : ChoiceProbabilities X) : Prop := ∃ u, LuceIndex C u

/-- **The index of a Luce model is strictly positive**, although only `u ≥ 0` is required. -/
theorem luce_index_pos {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u) (x : X) :
    0 < u x := by
  refine lt_of_le_of_ne (h.1 x) fun h0 => ?_
  have h1 := h.2 {x} x (Finset.mem_singleton_self x)
  have h2 := C.sum_eq_one {x} (Finset.singleton_nonempty x)
  rw [Finset.sum_singleton] at h1 h2
  rw [h2, ← h0, zero_div] at h1
  exact one_ne_zero h1

/-- The Luce system with a given positive index. -/
noncomputable def luceSystem [DecidableEq X] (u : X → ℝ) (hu : ∀ x, 0 < u x) :
    ChoiceProbabilities X where
  P A x := if x ∈ A then u x / ∑ y ∈ A, u y else 0
  nonneg A x := by
    split_ifs
    · exact div_nonneg (hu x).le (Finset.sum_nonneg fun y _ => (hu y).le)
    · exact le_rfl
  eq_zero A x hx := ite_eq_right hx
  sum_eq_one A hA := by
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun y _ => hu y) hA).ne'

variable [DecidableEq X]

/-- Every positive function is the index of a Luce model. -/
theorem luceSystem_index (u : X → ℝ) (hu : ∀ x, 0 < u x) : LuceIndex (luceSystem u hu) u :=
  ⟨fun x => (hu x).le, fun _ _ hy => ite_eq_left hy⟩

/-- The binary choice probability `q_{x,y} = P_{{x,y}}(x)` (p. 104). -/
def binaryProb (C : ChoiceProbabilities X) (x y : X) : ℝ := C.P {x, y} x

/-- `P_{{x,y}}(y) = q_{y,x}`. -/
theorem binaryProb_swap (C : ChoiceProbabilities X) (x y : X) :
    C.P {x, y} y = binaryProb C y x := by
  rw [binaryProb, Finset.pair_comm]

/-! ### Independence of irrelevant alternatives -/

/-- **LIIA as an equality of ratios** (p. 103): with positive probabilities LIIA says that
`P_A(x) / P_A(y) = P_{{x,y}}(x) / P_{{x,y}}(y)`. -/
theorem claim_7_2_liia_iff_ratio {C : ChoiceProbabilities X}
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) :
    C.LIIA ↔ ∀ A : Finset X, ∀ x ∈ A, ∀ y ∈ A,
      C.P A x / C.P A y = C.P {x, y} x / C.P {x, y} y := by
  refine forall_congr' fun A => forall₂_congr fun x _ => forall₂_congr fun y hy => ?_
  rw [div_eq_div_iff (hpos A y hy).ne' (hpos {x, y} y (by simp)).ne']

/-- **First step to (7.11)** (p. 104): under LIIA `1 = P_A(y) ∑_{x ∈ A} q_{x,y} / q_{y,x}`. -/
theorem claim_7_2_sum_ratio {C : ChoiceProbabilities X} (h : C.LIIA)
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) {A : Finset X} {y : X} (hy : y ∈ A) :
    1 = C.P A y * ∑ x ∈ A, binaryProb C x y / binaryProb C y x := by
  rw [← C.sum_eq_one A ⟨y, hy⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := h A x hx y hy
  rw [binaryProb_swap] at h1
  have h2 : 0 < binaryProb C y x := hpos _ _ (by simp)
  rw [← mul_div_assoc, eq_div_iff h2.ne', h1, mul_comm]
  rfl

/-- **Second step to (7.11)** (p. 104): with `u(x) = q_{x,z} / q_{z,x}` for a fixed `z`,
`q_{x,y} / q_{y,x} = P_{{x,y,z}}(x) / P_{{x,y,z}}(y) = u(x) / u(y)`. -/
theorem claim_7_2_ratio_eq_index {C : ChoiceProbabilities X} (h : C.LIIA)
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) (x y z : X) :
    binaryProb C x y / binaryProb C y x = C.P {x, y, z} x / C.P {x, y, z} y ∧
      C.P {x, y, z} x / C.P {x, y, z} y =
        (binaryProb C x z / binaryProb C z x) / (binaryProb C y z / binaryProb C z y) := by
  have hr := (claim_7_2_liia_iff_ratio hpos).1 h {x, y, z}
  have h1 := hr x (by simp) y (by simp)
  have h2 := hr x (by simp) z (by simp)
  have h3 := hr y (by simp) z (by simp)
  rw [binaryProb_swap] at h1 h2 h3
  refine ⟨h1.symm, ?_⟩
  change _ = binaryProb C x z / binaryProb C z x at h2
  change _ = binaryProb C y z / binaryProb C z y at h3
  rw [← h2, ← h3, div_div_div_cancel_right₀ (hpos _ z (by simp)).ne']

/-- **Equation (7.11)** (Chambers-Echenique, p. 104): if all choice probabilities are positive and
LIIA holds, then the system conforms to the Luce model with index `u(x) = q_{x,z} / q_{z,x}`, for
any fixed `z`. -/
theorem equation_7_11 {C : ChoiceProbabilities X} (h : C.LIIA)
    (hpos : ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x) (z : X) :
    LuceIndex C fun x => binaryProb C x z / binaryProb C z x := by
  have hq : ∀ x y, 0 < binaryProb C x y := fun x y => hpos _ _ (by simp)
  refine ⟨fun x => (div_pos (hq x z) (hq z x)).le, fun A y hy => ?_⟩
  have h1 := claim_7_2_sum_ratio h hpos hy
  have h2 : ∀ x ∈ A, binaryProb C x y / binaryProb C y x =
      (binaryProb C x z / binaryProb C z x) / (binaryProb C y z / binaryProb C z y) :=
    fun x _ => (claim_7_2_ratio_eq_index h hpos x y z).1.trans
      (claim_7_2_ratio_eq_index h hpos x y z).2
  rw [Finset.sum_congr rfl h2, ← Finset.sum_div] at h1
  have h3 : 0 < binaryProb C y z / binaryProb C z y := div_pos (hq y z) (hq z y)
  have h4 : 0 < ∑ x ∈ A, binaryProb C x z / binaryProb C z x :=
    Finset.sum_pos (fun x _ => div_pos (hq x z) (hq z x)) ⟨y, hy⟩
  rw [eq_div_iff h4.ne']
  rw [← mul_div_assoc, eq_div_iff h3.ne', one_mul] at h1
  exact h1.symm

/-- **The Luce model and LIIA** (pp. 103-104): a system conforms to the Luce model iff it satisfies
LIIA and all choice probabilities are positive. -/
theorem claim_7_2_luce_iff_liia (C : ChoiceProbabilities X) :
    LuceModel C ↔ C.LIIA ∧ ∀ A : Finset X, ∀ x ∈ A, 0 < C.P A x := by
  constructor
  · rintro ⟨u, hu⟩
    have hpos := luce_index_pos hu
    have hs : ∀ A : Finset X, ∀ x ∈ A, 0 < ∑ y ∈ A, u y := fun A x hx =>
      Finset.sum_pos (fun y _ => hpos y) ⟨x, hx⟩
    refine ⟨fun A x hx y hy => ?_, fun A x hx => ?_⟩
    · rw [hu.2 A x hx, hu.2 A y hy, hu.2 {x, y} x (by simp), hu.2 {x, y} y (by simp)]
      ring
    · rw [hu.2 A x hx]
      exact div_pos (hpos x) (hs A x hx)
  · rintro ⟨h, hpos⟩
    cases isEmpty_or_nonempty X with
    | inl he => exact ⟨fun _ => 1, fun _ => zero_le_one, fun _ y => he.elim y⟩
    | inr hne => exact ⟨_, equation_7_11 h hpos hne.some⟩

/-- The system on two alternatives in which `1` is always chosen if it is available. -/
def deterministicPair : ChoiceProbabilities (Fin 2) where
  P A x := if x ∈ A ∧ ∀ y ∈ A, y ≤ x then 1 else 0
  nonneg A x := by split_ifs <;> norm_num
  eq_zero A x hx := ite_eq_right fun h => hx h.1
  sum_eq_one A hA := by
    have h : ∀ A : Finset (Fin 2), A.Nonempty →
        ∑ x ∈ A, (if x ∈ A ∧ ∀ y ∈ A, y ≤ x then 1 else 0 : ℕ) = 1 := by decide
    exact_mod_cast h A hA

/-- **Positivity is needed for (7.11)** (p. 104): a deterministic choice satisfies LIIA but does not
conform to the Luce model. -/
theorem claim_7_2_positivity_needed :
    deterministicPair.LIIA ∧ ¬ LuceModel deterministicPair := by
  constructor
  · have h : ∀ A : Finset (Fin 2), ∀ x ∈ A, ∀ y ∈ A,
        (if x ∈ A ∧ ∀ z ∈ A, z ≤ x then 1 else 0 : ℕ) *
            (if y ∈ ({x, y} : Finset (Fin 2)) ∧ ∀ z ∈ ({x, y} : Finset (Fin 2)), z ≤ y
              then 1 else 0) =
          (if x ∈ ({x, y} : Finset (Fin 2)) ∧ ∀ z ∈ ({x, y} : Finset (Fin 2)), z ≤ x
              then 1 else 0) * (if y ∈ A ∧ ∀ z ∈ A, z ≤ y then 1 else 0) := by decide
    intro A x hx y hy
    have := h A x hx y hy
    simp only [deterministicPair]
    exact_mod_cast this
  · intro h
    have := ((claim_7_2_luce_iff_liia _).1 h).2 {0, 1} 0 (by decide)
    simp [deterministicPair] at this

/-! ### The relation `≽*` and the index -/

/-- The relation `x ≽* y` (p. 104): `x` is chosen from `{x, y}` with probability at least one
half. -/
def StochasticallyPreferred (C : ChoiceProbabilities X) (x y : X) : Prop :=
  1 / 2 ≤ binaryProb C x y

/-- **The index represents `≽*`** (p. 104): in a Luce model `x ≽* y` iff `u(x) ≥ u(y)`. -/
theorem claim_7_2_index_represents {C : ChoiceProbabilities X} {u : X → ℝ}
    (h : LuceIndex C u) : CE.Foundations.Represents u (StochasticallyPreferred C) := by
  intro x y
  have hx := luce_index_pos h x
  have hy := luce_index_pos h y
  rw [StochasticallyPreferred, binaryProb, h.2 _ x (by simp)]
  rcases eq_or_ne x y with rfl | hxy
  · rw [Finset.pair_eq_singleton, Finset.sum_singleton, div_self hx.ne']
    norm_num
  · rw [Finset.sum_pair hxy, div_le_div_iff₀ two_pos (add_pos hx hy)]
    constructor <;> intro h <;> linarith

/-- In a Luce model `≽*` is a preference relation: complete and transitive (p. 104). -/
theorem claim_7_2_preference_relation {C : ChoiceProbabilities X} (h : LuceModel C) :
    CE.Foundations.IsPreference (StochasticallyPreferred C) := by
  obtain ⟨u, hu⟩ := h
  exact (claim_7_2_index_represents hu).isPreference

omit [DecidableEq X] in
/-- **Utility intensities** (p. 104): in a Luce model an alternative with a higher utility has a
higher probability of being chosen, from every set that contains both. -/
theorem claim_7_2_intensity {C : ChoiceProbabilities X} {u : X → ℝ} (h : LuceIndex C u)
    {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) : C.P A y < C.P A x ↔ u y < u x := by
  rw [h.2 A x hx, h.2 A y hy]
  exact div_lt_div_iff_of_pos_right (Finset.sum_pos (fun z _ => luce_index_pos h z) ⟨x, hx⟩)

omit [DecidableEq X] in
/-- The index of a Luce model is unique up to a positive factor. -/
theorem claim_7_2_index_unique {C : ChoiceProbabilities X} {u w : X → ℝ} (hu : LuceIndex C u)
    (hw : LuceIndex C w) : ∀ x y, u x / u y = w x / w y := by
  classical
  have key : ∀ {v : X → ℝ}, LuceIndex C v → ∀ x y, v x / v y = C.P {x, y} x / C.P {x, y} y := by
    intro v hv x y
    have h0 : 0 < ∑ z ∈ {x, y}, v z :=
      Finset.sum_pos (fun z _ => luce_index_pos hv z) (Finset.insert_nonempty _ _)
    rw [hv.2 _ x (by simp), hv.2 _ y (by simp), div_div_div_cancel_right₀ h0.ne']
  exact fun x y => (key hu x y).trans (key hw x y).symm

omit [DecidableEq X] in
/-- **The test of Luce's model** (p. 104): for a finite set `X` the system conforms to the model iff
it conforms with the index `u(x) = P_X(x)`. -/
theorem claim_7_2_test [Fintype X] (C : ChoiceProbabilities X) :
    LuceModel C ↔ LuceIndex C (C.P Finset.univ) := by
  refine ⟨fun ⟨u, hu⟩ => ⟨fun x => C.nonneg _ x, fun A y hy => ?_⟩, fun h => ⟨_, h⟩⟩
  have h0 : 0 < ∑ x, u x := Finset.sum_pos (fun z _ => luce_index_pos hu z) ⟨y, Finset.mem_univ y⟩
  have h1 : ∀ x, C.P Finset.univ x = u x / ∑ x, u x := fun x => hu.2 _ x (Finset.mem_univ x)
  rw [hu.2 A y hy, h1 y, Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_div,
    div_div_div_cancel_right₀ h0.ne']

/-! ### The car and the two buses -/

/-- **Debreu's example** (pp. 103-104), alternatives `0 = car`, `1 = bus₁`, `2 = bus₂`: if the car
is chosen with probability one half against each of the buses, LIIA implies that every alternative
is chosen from the three with probability one third. -/
theorem claim_7_2_bus {C : ChoiceProbabilities (Fin 3)} (h : C.LIIA)
    (h1 : C.P {0, 1} 0 = 1 / 2) (h2 : C.P {0, 2} 0 = 1 / 2) (x : Fin 3) :
    C.P Finset.univ x = 1 / 3 := by
  have e1 := C.sum_eq_one {0, 1} (by simp)
  have e2 := C.sum_eq_one {0, 2} (by simp)
  have e3 := C.sum_eq_one Finset.univ (by simp)
  rw [Finset.sum_pair (by decide)] at e1 e2
  rw [Fin.sum_univ_three] at e3
  have l1 := h Finset.univ 0 (by simp) 1 (by simp)
  have l2 := h Finset.univ 0 (by simp) 2 (by simp)
  rw [h1, show C.P {0, 1} 1 = 1 / 2 by linarith] at l1
  rw [h2, show C.P {0, 2} 2 = 1 / 2 by linarith] at l2
  fin_cases x
  · change C.P Finset.univ 0 = 1 / 3
    linarith
  · change C.P Finset.univ 1 = 1 / 3
    linarith
  · change C.P Finset.univ 2 = 1 / 3
    linarith

/-- The data that the example names, probability one half in `{car, bus₁}`, do not suffice for the
conclusion: it uses also that the buses are treated alike. With the index `(1, 1, 2)` the car is
chosen with probability one quarter from the three alternatives. -/
theorem claim_7_2_bus_second_bus_needed : ∃ C : ChoiceProbabilities (Fin 3), LuceModel C ∧
    C.LIIA ∧ C.P {0, 1} 0 = 1 / 2 ∧ C.P Finset.univ 0 = 1 / 4 := by
  have hu : ∀ x : Fin 3, (0 : ℝ) < ![1, 1, 2] x := by
    intro x
    fin_cases x <;> simp
  have hL : LuceModel (luceSystem ![1, 1, 2] hu) := ⟨_, luceSystem_index _ hu⟩
  refine ⟨_, hL, ((claim_7_2_luce_iff_liia _).1 hL).1, ?_, ?_⟩
  · rw [(luceSystem_index _ hu).2 _ 0 (by simp), Finset.sum_pair (by decide)]
    norm_num
  · rw [(luceSystem_index _ hu).2 _ 0 (by simp), Fin.sum_univ_three]
    norm_num

end CE.StochasticChoice
