/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.AlternatingOffers
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Fishburn-Rubinstein representation (O&R §7.2, claim 7.2.f, p. 119)

Osborne and Rubinstein, *A Course in Game Theory*, §7.2 (p. 119), state that C1-C4 imply that
for every `δ ∈ (0, 1)` a player's preference `≿ᵢ` over `X × T` is represented by `δᵗ uᵢ(x)`
for a continuous `uᵢ` (Fishburn and Rubinstein, 1982). As printed this is false: the book's
stationarity C3 only makes the comparisons `(x, t) ≿ (y, t)` and `(x, t) ≿ (y, t + 1)` time
invariant, which does not make indifference and strict preference between agreements further
apart in time invariant when an agreement has no "delayed equivalent".

## Contents

* **Full stationarity** `IsFullyStationary r`: `(x, t) ≿ (y, s)` iff `(x, t + 1) ≿ (y, s + 1)`
  (Fishburn and Rubinstein's stationarity). `IsFullyStationary.shift`, and the two halves of C3
  (`IsFullyStationary.stationary_succ`, `IsFullyStationary.stationary_same`).
* **The printed claim is false** (`claim_7_2_f_printed_false`): on `X = [1, 2]` (compact and
  connected) the relation `frCexPref` (`D` strictly worst; agreements ranked by `10 + x` in
  period `0` and by `x - t` in period `t ≥ 1`) satisfies C1-C4, but no `δ ∈ (0, 1)` and no
  `u : X → ℝ` at all give a representation `δᵗ u(x)`, and it is not fully stationary.
* **A zero agreement gives full stationarity**
  (`isFullyStationary_of_indifferent_disagreement`): if `X` is preconnected and sequential and
  `D ∼ (x₀, 0)` for some `x₀`, C1-C4 imply full stationarity. The steps are exported:
  `IsBargainingPref.indifferent_disagreement_of_zero` (`D ∼ (x₀, t)`),
  `IsBargainingPref.exists_delayed_equiv_of_pref` (a delayed equivalent `(y', 0) ∼ (y, 1)` exists
  as soon as `(y, 1) ≿ (z, 0)` for some `z`), `IsBargainingPref.exists_delayed_equiv`,
  `IsBargainingPref.delayed_equiv_propagate` (`(y', t) ∼ (y, t + 1)` for all `t`),
  `IsBargainingPref.indifferent_iterate` (`(y, k) ∼ (eᵏ y, 0)`) and
  `IsBargainingPref.pref_iff_iterate`; helpers `IsBargainingPref.pref_congr`,
  `IsBargainingPref.pref_add`, `IsBargainingPref.isClosed_pref_left`/`_right`,
  `IsBargainingPref.exists_indifferent_of_between`, `IsBargainingPref.pref_delayed_equiv_iff`,
  `IsBargainingPref.pref_iterate_iff`.

## Departures

* C4 is the book's sequential continuity; turning its sequential closedness into closedness
  uses `[SequentialSpace X]` (every first-countable space, in particular every subset of a
  Euclidean space, is sequential). Connectedness is used as `[PreconnectedSpace X]`.
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames Filter Topology

variable {X : Type*}

/-! ### Full stationarity -/

/-- Fishburn and Rubinstein's *stationarity* (the form the representation theorem needs,
stronger than the book's C3, O&R §7.2, p. 119): `(x, t) ≿ (y, s)` iff
`(x, t + 1) ≿ (y, s + 1)`, for all agreements and periods. -/
def IsFullyStationary (r : Option (X × ℕ) → Option (X × ℕ) → Prop) : Prop :=
  ∀ x y t s, r (some (x, t)) (some (y, s)) ↔ r (some (x, t + 1)) (some (y, s + 1))

/-- Full stationarity: comparisons are invariant under a delay of `k` periods. -/
theorem IsFullyStationary.shift {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (h : IsFullyStationary r) (x y : X) (t s k : ℕ) :
    r (some (x, t)) (some (y, s)) ↔ r (some (x, t + k)) (some (y, s + k)) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (h x y (t + k) (s + k))

/-- Full stationarity implies the first half of the book's C3 (O&R, §7.2, p. 119):
`(x, t) ≿ (y, t + 1)` iff `(x, 0) ≿ (y, 1)`. -/
theorem IsFullyStationary.stationary_succ {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (h : IsFullyStationary r) (x y : X) (t : ℕ) :
    r (some (x, t)) (some (y, t + 1)) ↔ r (some (x, 0)) (some (y, 1)) := by
  rw [h.shift x y 0 1 t, zero_add, add_comm 1 t]

/-- Full stationarity implies the second half of the book's C3 (O&R, §7.2, p. 119):
`(x, t) ≿ (y, t)` iff `(x, 0) ≿ (y, 0)`. -/
theorem IsFullyStationary.stationary_same {r : Option (X × ℕ) → Option (X × ℕ) → Prop}
    (h : IsFullyStationary r) (x y : X) (t : ℕ) :
    r (some (x, t)) (some (y, t)) ↔ r (some (x, 0)) (some (y, 0)) := by
  rw [h.shift x y 0 0 t, zero_add]

/-! ### The printed claim is false (p. 119) -/

/-- The period term of the counterexample's value: `10` in period `0`, `-t` in period
`t ≥ 1`. -/
def frCexShift : ℕ → ℝ
  | 0 => 10
  | n + 1 => -((n : ℝ) + 1)

/-- The counterexample's value of the agreement `(x, t)` on `X = [1, 2]`: `10 + x` in period
`0` and `x - t` in period `t ≥ 1`. -/
def frCexVal (p : ↥(Set.Icc (1 : ℝ) 2) × ℕ) : ℝ := (p.1 : ℝ) + frCexShift p.2

/-- The counterexample to the printed claim 7.2.f (O&R, §7.2, p. 119): disagreement `D`
(`none`) is strictly worse than every agreement, and agreements are ranked by `frCexVal`. -/
def frCexPref :
    Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Prop
  | _, none => True
  | none, some _ => False
  | some p, some q => frCexVal q ≤ frCexVal p

/-- Every alternative of the counterexample is at least as good as `D`. -/
theorem frCexPref_none_right (a : Option (↥(Set.Icc (1 : ℝ) 2) × ℕ)) :
    frCexPref a none := by
  cases a <;> trivial

/-- The value `frCexVal (x, t)` is continuous in `x` for fixed `t`. -/
theorem frCexVal_continuous (t : ℕ) :
    Continuous fun x : ↥(Set.Icc (1 : ℝ) 2) => frCexVal (x, t) :=
  continuous_subtype_val.add (continuous_const (y := frCexShift t))

/-- The counterexample `frCexPref` satisfies C1-C4 (O&R, §7.2, p. 119). -/
theorem frCexPref_isBargainingPref : IsBargainingPref frCexPref := by
  have hx : ∀ x : ↥(Set.Icc (1 : ℝ) 2), 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 := fun x => x.2
  have hstep : ∀ (x : ↥(Set.Icc (1 : ℝ) 2)) t, frCexVal (x, t + 1) < frCexVal (x, t) := by
    intro x t
    cases t with
    | zero => simp only [frCexVal, frCexShift]; push_cast; linarith [hx x]
    | succ n => simp only [frCexVal, frCexShift]; push_cast; linarith
  refine ⟨⟨?_, ?_, ?_⟩, fun x t => trivial, fun x t => (hstep x t).le,
    fun x t _ => ⟨(hstep x t).le, not_le.mpr (hstep x t)⟩, fun x y t => ?_, fun x y t => ?_,
    fun xn yn x y t s hxn hyn h => ?_⟩
  · rintro (_ | p) (_ | q)
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Or.inl trivial
    · exact le_total (frCexVal p) (frCexVal q) |>.symm
  · rintro (_ | p)
    · trivial
    · exact le_refl (frCexVal p)
  · rintro a b (_ | w) hab hbc
    · exact frCexPref_none_right a
    · rcases a with _ | p
      · rcases b with _ | q
        · exact hbc
        · exact hab.elim
      · rcases b with _ | q
        · exact hbc.elim
        · exact le_trans (b := frCexVal q) hbc hab
  · change frCexVal (y, t + 1) ≤ frCexVal (x, t) ↔ frCexVal (y, 1) ≤ frCexVal (x, 0)
    cases t with
    | zero => exact Iff.rfl
    | succ n =>
      simp only [frCexVal, frCexShift]
      push_cast
      constructor <;> intro <;> linarith [hx x, hx y]
  · change frCexVal (y, t) ≤ frCexVal (x, t) ↔ frCexVal (y, 0) ≤ frCexVal (x, 0)
    cases t with
    | zero => exact Iff.rfl
    | succ n =>
      simp only [frCexVal, frCexShift]
      constructor <;> intro <;> linarith
  · change frCexVal (y, s) ≤ frCexVal (x, t)
    exact le_of_tendsto_of_tendsto' (((frCexVal_continuous s).tendsto y).comp hyn)
      (((frCexVal_continuous t).tendsto x).comp hxn) h

/-- The point `1` of the counterexample's `X = [1, 2]`. -/
def frCexOne : ↥(Set.Icc (1 : ℝ) 2) := ⟨1, by norm_num, by norm_num⟩

/-- The point `2` of the counterexample's `X = [1, 2]`. -/
def frCexTwo : ↥(Set.Icc (1 : ℝ) 2) := ⟨2, by norm_num, by norm_num⟩

/-- In the counterexample `(1, 1) ∼ (2, 2)` (both have value `0`). -/
theorem frCexPref_one_one_two_two :
    Indifferent frCexPref (some (frCexOne, 1)) (some (frCexTwo, 2)) := by
  refine ⟨?_, ?_⟩
  · change frCexVal (frCexTwo, 2) ≤ frCexVal (frCexOne, 1)
    simp only [frCexVal, frCexShift, frCexOne, frCexTwo]
    norm_num
  · change frCexVal (frCexOne, 1) ≤ frCexVal (frCexTwo, 2)
    simp only [frCexVal, frCexShift, frCexOne, frCexTwo]
    norm_num

/-- In the counterexample `(1, 0) ≻ (2, 1)` (values `11` and `1`). -/
theorem frCexPref_not_two_one_one_zero :
    ¬frCexPref (some (frCexTwo, 1)) (some (frCexOne, 0)) := by
  change ¬frCexVal (frCexOne, 0) ≤ frCexVal (frCexTwo, 1)
  simp only [frCexVal, frCexShift, frCexOne, frCexTwo]
  norm_num

/-- The counterexample `frCexPref` is not fully stationary: `(1, 0) ≻ (2, 1)` but
`(1, 1) ∼ (2, 2)`. -/
theorem frCexPref_not_isFullyStationary : ¬IsFullyStationary frCexPref := fun h =>
  frCexPref_not_two_one_one_zero ((h frCexTwo frCexOne 1 0).mpr frCexPref_one_one_two_two.2)

/-- No `δ ∈ (0, 1)` and no `u` (continuous or not) represent the counterexample by `δᵗ u(x)`:
`(1, 1) ∼ (2, 2)` forces `u 1 = δ u 2`, hence `(1, 0) ∼ (2, 1)`, but `(1, 0) ≻ (2, 1)`. -/
theorem frCexPref_not_isDiscountedRep : ¬∃ (δ : ℝ) (u : ↥(Set.Icc (1 : ℝ) 2) → ℝ),
    0 < δ ∧ δ < 1 ∧ IsDiscountedRep δ u frCexPref := by
  rintro ⟨δ, u, hδ0, -, hr⟩
  have h12 := (hr frCexOne 1 frCexTwo 2).mp frCexPref_one_one_two_two.1
  have h21 := (hr frCexTwo 2 frCexOne 1).mp frCexPref_one_one_two_two.2
  have heq : δ * u frCexOne = δ * (δ * u frCexTwo) := by
    rw [pow_one] at h12 h21
    nlinarith
  have hu := mul_left_cancel₀ hδ0.ne' heq
  refine frCexPref_not_two_one_one_zero ((hr frCexTwo 1 frCexOne 0).mpr ?_)
  rw [pow_zero, one_mul, pow_one, hu]

/-- **Claim** (O&R, §7.2, p. 119), as printed: "if `≿ᵢ` satisfies C1-C4 (and `X` is a compact
connected subset of a Euclidean space) then for every `δ ∈ (0, 1)` there is a continuous `uᵢ`
with `δᵗ uᵢ(x)` representing `≿ᵢ` on `X × T`". This is false: on `X = [1, 2]` (compact and
connected) the relation `frCexPref` satisfies C1-C4, but no `δ ∈ (0, 1)` and no `u : X → ℝ`
whatsoever give a representation; it is also not fully stationary (the hypothesis
Fishburn and Rubinstein actually use). -/
theorem claim_7_2_f_printed_false :
    IsCompact (Set.Icc (1 : ℝ) 2) ∧ IsConnected (Set.Icc (1 : ℝ) 2) ∧
      ∃ r : Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Option (↥(Set.Icc (1 : ℝ) 2) × ℕ) → Prop,
        IsBargainingPref r ∧ (¬∃ (δ : ℝ) (u : ↥(Set.Icc (1 : ℝ) 2) → ℝ),
          0 < δ ∧ δ < 1 ∧ IsDiscountedRep δ u r) ∧ ¬IsFullyStationary r :=
  ⟨isCompact_Icc, isConnected_Icc (by norm_num), frCexPref, frCexPref_isBargainingPref,
    frCexPref_not_isDiscountedRep, frCexPref_not_isFullyStationary⟩

/-! ### A zero agreement gives full stationarity -/

variable [TopologicalSpace X] {r : Option (X × ℕ) → Option (X × ℕ) → Prop}

/-- Comparisons respect indifference on both sides: if `a ∼ a'` and `b ∼ b'` then `a ≿ b` iff
`a' ≿ b'`. -/
theorem IsBargainingPref.pref_congr (hb : IsBargainingPref r) {a a' b b' : Option (X × ℕ)}
    (ha : Indifferent r a a') (hb' : Indifferent r b b') : r a b ↔ r a' b' :=
  ⟨fun h => hb.isPreference.trans _ _ _ ha.2 (hb.isPreference.trans _ _ _ h hb'.1),
    fun h => hb.isPreference.trans _ _ _ ha.1 (hb.isPreference.trans _ _ _ h hb'.2)⟩

/-- Time is valuable over several periods: `(x, t) ≿ (x, t + k)` (C2 iterated). -/
theorem IsBargainingPref.pref_add (hb : IsBargainingPref r) (x : X) (t k : ℕ) :
    r (some (x, t)) (some (x, t + k)) := by
  induction k with
  | zero => exact hb.isPreference.refl _
  | succ k ih => exact hb.isPreference.trans _ _ _ ih (hb.time_valuable x (t + k))

/-- Step 1: if `D ∼ (x₀, 0)` then `D ∼ (x₀, t)` for every period `t` (C1 and C2). -/
theorem IsBargainingPref.indifferent_disagreement_of_zero (hb : IsBargainingPref r) {x₀ : X}
    (hx₀ : Indifferent r none (some (x₀, 0))) (t : ℕ) : Indifferent r none (some (x₀, t)) :=
  ⟨hb.isPreference.trans _ _ _ hx₀.1 (by simpa using hb.pref_add x₀ 0 t),
    hb.agree_pref_disagree x₀ t⟩

/-- C4 makes `{z | (z, t) ≿ (y, s)}` sequentially closed. -/
theorem IsBargainingPref.isSeqClosed_pref_left (hb : IsBargainingPref r) (y : X) (t s : ℕ) :
    IsSeqClosed {z | r (some (z, t)) (some (y, s))} := fun zn z hzn hz =>
  hb.continuous zn (fun _ => y) z y t s hz tendsto_const_nhds hzn

/-- C4 makes `{z | (y, s) ≿ (z, t)}` sequentially closed. -/
theorem IsBargainingPref.isSeqClosed_pref_right (hb : IsBargainingPref r) (y : X) (t s : ℕ) :
    IsSeqClosed {z | r (some (y, s)) (some (z, t))} := fun zn z hzn hz =>
  hb.continuous (fun _ => y) zn y z s t tendsto_const_nhds hz hzn

/-- In a sequential space C4 makes `{z | (z, t) ≿ (y, s)}` closed. -/
theorem IsBargainingPref.isClosed_pref_left [SequentialSpace X] (hb : IsBargainingPref r)
    (y : X) (t s : ℕ) : IsClosed {z | r (some (z, t)) (some (y, s))} :=
  (hb.isSeqClosed_pref_left y t s).isClosed

/-- In a sequential space C4 makes `{z | (y, s) ≿ (z, t)}` closed. -/
theorem IsBargainingPref.isClosed_pref_right [SequentialSpace X] (hb : IsBargainingPref r)
    (y : X) (t s : ℕ) : IsClosed {z | r (some (y, s)) (some (z, t))} :=
  (hb.isSeqClosed_pref_right y t s).isClosed

/-- Connectedness: if `(a, t) ≿ (y, s) ≿ (b, t)` then some `(z, t)` is indifferent to
`(y, s)` (`X` preconnected and sequential). -/
theorem IsBargainingPref.exists_indifferent_of_between [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {a b y : X} {t s : ℕ} (ha : r (some (a, t)) (some (y, s)))
    (hb2 : r (some (y, s)) (some (b, t))) : ∃ z, Indifferent r (some (z, t)) (some (y, s)) := by
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    {z | r (some (z, t)) (some (y, s))} {z | r (some (y, s)) (some (z, t))}
    (hb.isClosed_pref_left y t s) (hb.isClosed_pref_right y t s)
    (fun z _ => hb.isPreference.complete _ _) ⟨a, trivial, ha⟩ ⟨b, trivial, hb2⟩
  exact ⟨z, hz1, hz2⟩

/-- A delayed equivalent exists as soon as `(y, 1) ≿ (z, 0)` for some `z`: then
`(y', 0) ∼ (y, 1)` for some `y'` (no zero agreement needed; connectedness argument). -/
theorem IsBargainingPref.exists_delayed_equiv_of_pref [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {y z : X} (hyz : r (some (y, 1)) (some (z, 0))) :
    ∃ y', Indifferent r (some (y', 0)) (some (y, 1)) :=
  hb.exists_indifferent_of_between (hb.time_valuable y 0) hyz

/-- Step 2: if `D ∼ (x₀, 0)`, every `(y, 1)` has a delayed equivalent `(y', 0) ∼ (y, 1)`. -/
theorem IsBargainingPref.exists_delayed_equiv [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) (y : X) :
    ∃ y', Indifferent r (some (y', 0)) (some (y, 1)) :=
  hb.exists_delayed_equiv_of_pref
    (hb.isPreference.trans _ _ _ (hb.agree_pref_disagree y 1) hx₀.1)

/-- Step 3 (propagation): if `D ∼ (x₀, 0)` and `(y', 0) ∼ (y, 1)` then `(y', t) ∼ (y, t + 1)`
for every period `t`. -/
theorem IsBargainingPref.delayed_equiv_propagate [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) {y y' : X}
    (h : Indifferent r (some (y', 0)) (some (y, 1))) (t : ℕ) :
    Indifferent r (some (y', t)) (some (y, t + 1)) := by
  have h1 : r (some (y', t)) (some (y, t + 1)) := (hb.stationary_succ y' y t).mpr h.1
  refine ⟨h1, ?_⟩
  have hlow : r (some (y, t + 1)) (some (x₀, t)) := hb.isPreference.trans _ _ _
    (hb.agree_pref_disagree y (t + 1)) (hb.indifferent_disagreement_of_zero hx₀ t).1
  obtain ⟨z, hz⟩ := hb.exists_indifferent_of_between h1 hlow
  have h2 : r (some (z, 0)) (some (y', 0)) :=
    hb.isPreference.trans _ _ _ ((hb.stationary_succ z y t).mp hz.1) h.2
  exact hb.isPreference.trans _ _ _ hz.2 ((hb.stationary_same z y' t).mpr h2)

/-- `e` maps preferences at time `0` both ways when `(e y, 0) ∼ (y, 1)` for every `y`:
`(e a, 0) ≿ (e b, 0)` iff `(a, 0) ≿ (b, 0)` (C3). -/
theorem IsBargainingPref.pref_delayed_equiv_iff (hb : IsBargainingPref r) {e : X → X}
    (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (a b : X) :
    r (some (e a, 0)) (some (e b, 0)) ↔ r (some (a, 0)) (some (b, 0)) :=
  (hb.pref_congr (he a) (he b)).trans (hb.stationary_same a b 1)

/-- Iterating `pref_delayed_equiv_iff`: `(eᵏ a, 0) ≿ (eᵏ b, 0)` iff `(a, 0) ≿ (b, 0)`. -/
theorem IsBargainingPref.pref_iterate_iff (hb : IsBargainingPref r) {e : X → X}
    (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (k : ℕ) (a b : X) :
    r (some (e^[k] a, 0)) (some (e^[k] b, 0)) ↔ r (some (a, 0)) (some (b, 0)) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hb.pref_delayed_equiv_iff he, ih]

/-- Step 4: if `D ∼ (x₀, 0)` and `(e y, 0) ∼ (y, 1)` for every `y`, then
`(y, k) ∼ (eᵏ y, 0)` for every `k` and `y`. -/
theorem IsBargainingPref.indifferent_iterate [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0)))
    {e : X → X} (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (k : ℕ) (y : X) :
    Indifferent r (some (y, k)) (some (e^[k] y, 0)) := by
  induction k generalizing y with
  | zero => exact hb.isPreference.indifferent_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact hb.isPreference.indifferent_trans
      (IsPreference.indifferent_symm (hb.delayed_equiv_propagate hx₀ (he y) k)) (ih (e y))

/-- Step 5: if `D ∼ (x₀, 0)` and `(e y, 0) ∼ (y, 1)` for every `y`, then
`(x, t) ≿ (y, s)` iff `(eᵗ x, 0) ≿ (eˢ y, 0)`. -/
theorem IsBargainingPref.pref_iff_iterate [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0)))
    {e : X → X} (he : ∀ y, Indifferent r (some (e y, 0)) (some (y, 1))) (x y : X) (t s : ℕ) :
    r (some (x, t)) (some (y, s)) ↔ r (some (e^[t] x, 0)) (some (e^[s] y, 0)) :=
  hb.pref_congr (hb.indifferent_iterate hx₀ he t x) (hb.indifferent_iterate hx₀ he s y)

/-- Fishburn-Rubinstein's condition gives full stationarity (O&R, §7.2, p. 119): if `X` is
preconnected (and sequential, so that C4 gives closed sets), `≿` satisfies C1-C4 and
`D ∼ (x₀, 0)` for some agreement `x₀`, then `(x, t) ≿ (y, s)` iff `(x, t + 1) ≿ (y, s + 1)`. -/
theorem isFullyStationary_of_indifferent_disagreement [PreconnectedSpace X] [SequentialSpace X]
    (hb : IsBargainingPref r) {x₀ : X} (hx₀ : Indifferent r none (some (x₀, 0))) :
    IsFullyStationary r := by
  choose e he using hb.exists_delayed_equiv hx₀
  intro x y t s
  rw [hb.pref_iff_iterate hx₀ he x y t s, hb.pref_iff_iterate hx₀ he x y (t + 1) (s + 1),
    Function.iterate_succ_apply', Function.iterate_succ_apply', hb.pref_delayed_equiv_iff he]

end OR.BargainingGames
