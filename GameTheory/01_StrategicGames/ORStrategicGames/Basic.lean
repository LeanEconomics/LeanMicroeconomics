/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ChoicePreferenceUtility.ContinuousPreference
import MWGPreferenceChoice.PreferenceRelations
import MWGSimultaneousMoveGames.Bimatrix
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Setoid.Partition
import Mathlib.Logic.Equiv.Prod

/-!
# Preferences, notation and strategic games

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 1, §1.4 (pp. 4-5), §1.6 (p. 6),
§1.7 (pp. 6-7), and Chapter 2, §2.1 (pp. 11-14).

This module holds the definitions that every later O&R project reuses.

* **Preference relations** (§1.7). `IsPreference r` is O&R's complete, reflexive, transitive
  relation (`r a b` reads `a ≿ b`). Strict preference `≻` and indifference `∼` are Kreps's
  `Strict` and `Indifferent` (the notions MWG Chapter 1 also uses); `isPreference_iff_rational`
  bridges `IsPreference` to Kreps/MWG `Rational`. Lemmas: `≻` irreflexive and transitive, `∼`
  an equivalence, mixed transitivity, `¬ a ≿ b ↔ b ≻ a`.
* **Rational choice** (§1.4): `RationalChoiceModel`, its optimal actions, payoff representation
  (Kreps/MWG `Represents`, an `Iff` as on p. 4), `argmaxOn`, and choice under risk
  (`expectedUtility`, `savageValue`, `claim_1_4_d`: Savage = vNM with the induced lotteries).
* **Notation** (§1.7): componentwise orders `CoordGe`, `CoordGt` (O&R's `x > y` is strict in
  every coordinate, not Mathlib's `<`), increasing/nondecreasing functions, concavity, profiles
  `Profile`, `OthersProfile`, `others` (`a₋ᵢ`) and `combine` (`(a₋ᵢ, xᵢ)`, equal to
  `Function.update`), sequential continuity of preferences (closed graph; bridge to Kreps's open
  strict graph), quasi-concavity (bridge to Mathlib `QuasiconcaveOn` through a representation),
  partitions, Pareto efficiency, and probability measures on countable sets (`PMF`).
* **Strategic games** (§2.1): `StrategicGame ι A` with a preference relation over action
  profiles as the primitive (Definition 11.1), the game `StrategicGame.ofPayoff N` of a payoff
  game (MWG Chapter 7 `NormalForm`, which is O&R's `⟨N, (Aᵢ), (uᵢ)⟩`), payoff representations
  (`StrategicGame.IsPayoffRep`, with `isPayoffRep_iff_eq_ofPayoff`), consequence- and
  lottery-induced preferences (`claim_2_1_b`, `claim_2_1_c`), and Figure 13.1 (MWG `bimatrix`).

Design decisions. Player and action types are arbitrary (`ι : Type*`, `A : ι → Type*`). The
book's requirements that `N` be finite and each `Aᵢ` nonempty are not fields of
`StrategicGame`: they are type-class hypotheses (`[Finite ι]`, `[∀ i, Nonempty (A i)]`) used
only where a proof needs them; `IsStrategicGameData` and `definition_11_1` state the printed
definition with them. Departures: the p. 13 payoff-function wording is one-directional and too
weak (`claim_2_1_d_printed_false`); the p. 7 probability measure on a countable set needs
countable additivity (`claim_1_7_l_printed_false`); "strictly convex" (p. 7) is undefined and
is read as Mathlib's `StrictConvex`; the implicit "strongly Pareto efficient implies Pareto
efficient" needs a nonempty player set (`claim_1_7_k_empty`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames MWG.SimultaneousMoveGames
open Filter Topology Function

variable {X C : Type*}

/-! ### Preference relations (§1.7, p. 7) -/

/-- **Claim** (O&R, §1.7, p. 7). A *preference relation* on `X` is a complete, reflexive and
transitive binary relation; `r a b` reads `a ≿ b`. -/
structure IsPreference (r : X → X → Prop) : Prop where
  /-- Completeness: `a ≿ b` or `b ≿ a`. -/
  complete : ∀ a b, r a b ∨ r b a
  /-- Reflexivity: `a ≿ a`. -/
  refl : ∀ a, r a a
  /-- Transitivity: `a ≿ b` and `b ≿ c` give `a ≿ c`. -/
  trans : ∀ a b c, r a b → r b c → r a c

/-- **Claim** (O&R, §1.7, p. 7). The definitions of §1.7: a preference relation is complete,
reflexive and transitive; `a ≻ b` iff `a ≿ b` and not `b ≿ a` (Kreps's `Strict`); `a ∼ b` iff
`a ≿ b` and `b ≿ a` (Kreps's `Indifferent`). -/
theorem claim_1_7_f (r : X → X → Prop) :
    (IsPreference r ↔ (∀ a b, r a b ∨ r b a) ∧ (∀ a, r a a) ∧
      ∀ a b c, r a b → r b c → r a c) ∧
    (∀ a b, Strict r a b ↔ r a b ∧ ¬r b a) ∧ (∀ a b, Indifferent r a b ↔ r a b ∧ r b a) :=
  ⟨⟨fun h => ⟨h.complete, h.refl, h.trans⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Bridge to Kreps Chapter 1 and MWG Definition 1.B.1: O&R's preference relations are exactly
the rational (complete and transitive) relations; reflexivity follows from completeness. -/
theorem isPreference_iff_rational {r : X → X → Prop} : IsPreference r ↔ Rational r := by
  rw [MWG.PreferenceChoice.definition_1_B_1]
  exact ⟨fun h => ⟨h.complete, h.trans⟩,
    fun h => ⟨h.1, fun a => (h.1 a a).elim id id, h.2⟩⟩

/-- A relation represented by a real function is a preference relation (MWG Proposition
1.B.2). -/
theorem isPreference_of_represents {r : X → X → Prop} {u : X → ℝ} (hu : Represents u r) :
    IsPreference r :=
  isPreference_iff_rational.mpr (MWG.PreferenceChoice.proposition_1_B_2 hu)

namespace IsPreference

variable {r : X → X → Prop}

/-- Strict preference is irreflexive. -/
theorem strict_irrefl (a : X) : ¬Strict r a a := fun h => h.2 h.1

/-- `a ≻ b` and `b ≿ c` give `a ≻ c`. -/
theorem strict_of_strict_of_pref (h : IsPreference r) {a b c : X} (hab : Strict r a b)
    (hbc : r b c) : Strict r a c :=
  ⟨h.trans a b c hab.1 hbc, fun hca => hab.2 (h.trans b c a hbc hca)⟩

/-- `a ≿ b` and `b ≻ c` give `a ≻ c`. -/
theorem strict_of_pref_of_strict (h : IsPreference r) {a b c : X} (hab : r a b)
    (hbc : Strict r b c) : Strict r a c :=
  ⟨h.trans a b c hab hbc.1, fun hca => hbc.2 (h.trans c a b hca hab)⟩

/-- Strict preference is transitive. -/
theorem strict_trans (h : IsPreference r) {a b c : X} (hab : Strict r a b)
    (hbc : Strict r b c) : Strict r a c :=
  h.strict_of_strict_of_pref hab hbc.1

/-- Indifference is reflexive. -/
theorem indifferent_refl (h : IsPreference r) (a : X) : Indifferent r a a :=
  ⟨h.refl a, h.refl a⟩

/-- Indifference is symmetric. -/
theorem indifferent_symm {a b : X} (hab : Indifferent r a b) : Indifferent r b a :=
  ⟨hab.2, hab.1⟩

/-- Indifference is transitive. -/
theorem indifferent_trans (h : IsPreference r) {a b c : X} (hab : Indifferent r a b)
    (hbc : Indifferent r b c) : Indifferent r a c :=
  ⟨h.trans a b c hab.1 hbc.1, h.trans c b a hbc.2 hab.2⟩

/-- Indifference of a preference relation is an equivalence relation. -/
theorem indifferent_equivalence (h : IsPreference r) : Equivalence (Indifferent r) :=
  ⟨h.indifferent_refl, indifferent_symm, h.indifferent_trans⟩

/-- For a complete relation, `¬ a ≿ b` iff `b ≻ a`. -/
theorem not_pref_iff (h : IsPreference r) {a b : X} : ¬r a b ↔ Strict r b a :=
  ⟨fun hab => ⟨(h.complete a b).resolve_left hab, hab⟩, fun hba => hba.2⟩

/-- For a complete relation, `a ≻ b` iff `¬ b ≿ a`. -/
theorem strict_iff_not_pref (h : IsPreference r) {a b : X} : Strict r a b ↔ ¬r b a :=
  h.not_pref_iff.symm

/-- `a ≿ b` iff `a ≻ b` or `a ∼ b`. -/
theorem pref_iff_strict_or_indifferent {a b : X} : r a b ↔ Strict r a b ∨ Indifferent r a b := by
  constructor
  · intro hab
    by_cases hba : r b a
    · exact Or.inr ⟨hab, hba⟩
    · exact Or.inl ⟨hab, hba⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

/-- At least one of `a ≻ b`, `a ∼ b`, `b ≻ a` holds. -/
theorem strict_or_indifferent_or_strict (h : IsPreference r) (a b : X) :
    Strict r a b ∨ Indifferent r a b ∨ Strict r b a := by
  by_cases hab : r a b
  · by_cases hba : r b a
    · exact Or.inr (Or.inl ⟨hab, hba⟩)
    · exact Or.inl ⟨hab, hba⟩
  · exact Or.inr (Or.inr (h.not_pref_iff.mp hab))

end IsPreference

/-! ### Rational choice (§1.4, pp. 4-5) -/

/-- **Claim** (O&R, §1.4, p. 4). A model of rational choice: actions `A`, consequences `C`, a
consequence function `g : A → C` and a preference relation `≿` on `C`. -/
structure RationalChoiceModel (A C : Type*) where
  /-- The consequence function `g : A → C`. -/
  conseq : A → C
  /-- The preference relation on consequences. -/
  pref : C → C → Prop
  /-- `pref` is complete, reflexive and transitive. -/
  isPreference : IsPreference pref

/-- **Claim** (O&R, §1.4, p. 4). A model of rational choice exists: actions `ℕ`, consequences
`ℝ`, `g n = n`, and the usual order. -/
theorem claim_1_4_a : Nonempty (RationalChoiceModel ℕ ℝ) :=
  ⟨⟨fun n => n, UtilityPref id, isPreference_of_represents (u := id) fun _ _ => Iff.rfl⟩⟩

/-- **Claim** (O&R, §1.7, p. 7). `arg max_{x ∈ s} f(x)`, the set of maximizers of `f` on `s`. -/
def argmaxOn {α β : Type*} [LE β] (f : α → β) (s : Set α) : Set α :=
  {x | x ∈ s ∧ ∀ y ∈ s, f y ≤ f x}

/-- **Claim** (O&R, §1.7, p. 7). For `f : X → ℝ`, `arg max_{x ∈ X} f(x)` is the set of
maximizers, and `f(Y) = {f(x) : x ∈ Y}` is `Set.image`. The set of maximizers on `s` is Kreps's
preference-maximal set `PrefChoice` for the relation induced by `f`. -/
theorem claim_1_7_d (f : X → ℝ) (Y s : Set X) :
    (∀ x, x ∈ argmaxOn f Set.univ ↔ ∀ y, f y ≤ f x) ∧ f '' Y = {z | ∃ x ∈ Y, f x = z} ∧
      argmaxOn f s = PrefChoice (UtilityPref f) s :=
  ⟨fun _ => ⟨fun h y => h.2 y trivial, fun h => ⟨trivial, fun y _ => h y⟩⟩, rfl, rfl⟩

/-- The optimal actions of a rational decision-maker in the feasible set `B`: the feasible
`a*` with `g(a*) ≿ g(a)` for all `a ∈ B` (O&R, §1.4, p. 4). -/
def RationalChoiceModel.optimal {A : Type*} (M : RationalChoiceModel A C) (B : Set A) : Set A :=
  {a | a ∈ B ∧ ∀ b ∈ B, M.pref (M.conseq a) (M.conseq b)}

/-- **Claim** (O&R, §1.4, p. 4). A utility function `U : C → ℝ` defines a preference relation
by `x ≿ y ↔ U(x) ≥ U(y)`, and `U` represents it (MWG Proposition 1.B.2). -/
theorem claim_1_4_b (U : C → ℝ) :
    IsPreference (UtilityPref U) ∧ Represents U (UtilityPref U) ∧
      ∀ x y, UtilityPref U x y ↔ U x ≥ U y :=
  ⟨isPreference_of_represents (u := U) fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩

/-- **Claim** (O&R, §1.4, p. 4). If `U` represents the decision-maker's preference relation,
the optimal actions in `B` are the solutions of `max_{a ∈ B} U(g(a))`. -/
theorem claim_1_4_c {A : Type*} (M : RationalChoiceModel A C) {U : C → ℝ}
    (hU : Represents U M.pref) (B : Set A) :
    M.optimal B = argmaxOn (fun a => U (M.conseq a)) B := by
  ext a
  exact ⟨fun h => ⟨h.1, fun b hb => (hU _ _).mp (h.2 b hb)⟩,
    fun h => ⟨h.1, fun b hb => (hU _ _).mpr (h.2 b hb)⟩⟩

/-- The expected value `∑_c p(c) u(c)` of the (von Neumann-Morgenstern) utility `u` under a
lottery `p` on a finite set of consequences (O&R, §1.4, p. 5). -/
noncomputable def expectedUtility [Fintype C] (p : PMF C) (u : C → ℝ) : ℝ :=
  ∑ c, (p c).toReal * u c

/-- Savage's criterion (O&R, §1.4, p. 5): the expected value of `u(g(a, ω))` under the
probability measure `μ` on a finite state space `Ω`. -/
noncomputable def savageValue {A Ω : Type*} [Fintype Ω] (μ : PMF Ω) (g : A × Ω → C)
    (u : C → ℝ) (a : A) : ℝ :=
  ∑ ω, (μ ω).toReal * u (g (a, ω))

/-- **Claim** (O&R, §1.4, p. 5). Savage's expected utility of an action equals the
von Neumann-Morgenstern expected utility of the lottery on consequences that the action
induces: `E_μ[u(g(a, ω))] = ∑_c P(g(a, ·) = c) u(c)`. -/
theorem claim_1_4_d {A Ω : Type*} [Fintype Ω] [Fintype C] (μ : PMF Ω) (g : A × Ω → C)
    (u : C → ℝ) (a : A) :
    savageValue μ g u a = expectedUtility (μ.map fun ω => g (a, ω)) u := by
  classical
  unfold savageValue expectedUtility
  have hmap : ∀ c, ((μ.map fun ω => g (a, ω)) c).toReal =
      ∑ ω, if c = g (a, ω) then (μ ω).toReal else 0 := by
    intro c
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ => by
      split_ifs
      · exact μ.apply_ne_top ω
      · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

/-- **Claim** (O&R, §1.4, p. 5). Hence a Savage decision-maker chooses from `B` exactly as a
von Neumann-Morgenstern decision-maker facing the induced lotteries. -/
theorem claim_1_4_d_choice {A Ω : Type*} [Fintype Ω] [Fintype C] (μ : PMF Ω) (g : A × Ω → C)
    (u : C → ℝ) (B : Set A) :
    argmaxOn (savageValue μ g u) B =
      argmaxOn (fun a => expectedUtility (μ.map fun ω => g (a, ω)) u) B := by
  have h : savageValue μ g u = fun a => expectedUtility (μ.map fun ω => g (a, ω)) u :=
    funext (claim_1_4_d μ g u)
  rw [h]

/-! ### Notation of §1.7 (p. 7) -/

/-- O&R's `x ≥ y` on `ℝⁿ` (more generally on `ι → β`): `xᵢ ≥ yᵢ` for every `i`. -/
def CoordGe {ι β : Type*} [LE β] (x y : ι → β) : Prop := ∀ i, y i ≤ x i

/-- O&R's `x > y` on `ℝⁿ`: `xᵢ > yᵢ` for **every** `i`. This is not Mathlib's `<` on
functions (which is `≤` and `≠`). -/
def CoordGt {ι β : Type*} [LT β] (x y : ι → β) : Prop := ∀ i, y i < x i

/-- `ℝⁿ₊` (`ℝ^ι₊`): the vectors with nonnegative coordinates. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- **Claim** (O&R, §1.7, p. 7). The componentwise orders: `x ≥ y` is Mathlib's pointwise
`y ≤ x`; `x > y` (all coordinates strictly larger) implies `y < x` when there is a coordinate;
`ℝⁿ₊` is `{x : x ≥ 0}`. -/
theorem claim_1_7_a {ι : Type*} (x y : ι → ℝ) :
    (CoordGe x y ↔ y ≤ x) ∧ ([Nonempty ι] → CoordGt x y → y < x) ∧
      (x ∈ nonnegOrthant ι ↔ CoordGe x 0) := by
  refine ⟨Pi.le_def.symm, fun h => ?_, Iff.rfl⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Pi.lt_def.mpr ⟨fun j => (h j).le, i, h i⟩

/-- **Claim** (O&R, §1.7, p. 7). O&R's `x > y` is strictly stronger than Mathlib's `y < x`:
`(0, 0) < (0, 1)` in Mathlib's order, but not `(0, 1) > (0, 0)` in O&R's. -/
theorem claim_1_7_a_gt_ne_lt :
    (![0, 0] : Fin 2 → ℝ) < ![0, 1] ∧ ¬CoordGt (![0, 1] : Fin 2 → ℝ) ![0, 0] := by
  refine ⟨Pi.lt_def.mpr ⟨fun j => ?_, 1, by simp⟩, fun h => by simpa using h 0⟩
  fin_cases j <;> simp

/-- O&R's *increasing* function: `x > y` implies `f(x) > f(y)`. -/
def IncreasingFn {α β : Type*} [LT α] [LT β] (f : α → β) : Prop := ∀ x y, y < x → f y < f x

/-- O&R's *nondecreasing* function: `x > y` implies `f(x) ≥ f(y)`. -/
def NondecreasingFn {α β : Type*} [LT α] [LE β] (f : α → β) : Prop :=
  ∀ x y, y < x → f y ≤ f x

/-- **Claim** (O&R, §1.7, p. 7). Increasing is Mathlib's `StrictMono`, and nondecreasing
(stated with `x > y` only) is Mathlib's `Monotone`. -/
theorem claim_1_7_b {α β : Type*} [PartialOrder α] [Preorder β] (f : α → β) :
    (IncreasingFn f ↔ StrictMono f) ∧ (NondecreasingFn f ↔ Monotone f) := by
  refine ⟨⟨fun h x y hxy => h y x hxy, fun h x y hxy => h hxy⟩,
    ⟨fun h x y hxy => ?_, fun h x y hxy => h hxy.le⟩⟩
  rcases hxy.lt_or_eq with hlt | heq
  · exact h y x hlt
  · rw [heq]

/-- O&R's concave function `f : ℝ → ℝ`: `f(αx + (1-α)x') ≥ αf(x) + (1-α)f(x')` for all `x`,
`x'` and `α ∈ [0, 1]`. -/
def ConcaveFn (f : ℝ → ℝ) : Prop :=
  ∀ x x' α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → α * f x + (1 - α) * f x' ≤ f (α * x + (1 - α) * x')

/-- **Claim** (O&R, §1.7, p. 7). O&R's concavity is Mathlib's `ConcaveOn ℝ univ`. -/
theorem claim_1_7_c (f : ℝ → ℝ) : ConcaveFn f ↔ ConcaveOn ℝ Set.univ f := by
  constructor
  · intro h
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    simpa [smul_eq_mul] using h x y a ⟨ha, by linarith⟩
  · intro h x x' α hα
    have := h.2 (Set.mem_univ x) (Set.mem_univ x') hα.1 (sub_nonneg.mpr hα.2) (by ring)
    simpa [smul_eq_mul] using this

/-! ### Profiles (§1.7, p. 7) -/

/-- A profile `(xᵢ)_{i ∈ N}`; for actions, an *outcome* (action profile) `a ∈ A = ×_{j ∈ N} Aⱼ`
(O&R, §2.1.1, p. 11). -/
abbrev Profile {ι : Type*} (A : ι → Type*) := (i : ι) → A i

/-- `X₋ᵢ = ×_{j ∈ N \ {i}} Xⱼ`: the lists of entries for all players except `i`. -/
abbrev OthersProfile {ι : Type*} (A : ι → Type*) (i : ι) := (j : {j // j ≠ i}) → A j

/-- `x₋ᵢ = (xⱼ)_{j ∈ N \ {i}}`: the entries of the profile `x` for all players except `i`. -/
def others {ι : Type*} {A : ι → Type*} (a : Profile A) (i : ι) : OthersProfile A i :=
  fun j => a j

/-- `(x₋ᵢ, xᵢ)`: the profile with entries `x₋ᵢ` for the players other than `i` and `xᵢ` for
`i` (Mathlib's `Equiv.piSplitAt`). -/
def combine {ι : Type*} [DecidableEq ι] {A : ι → Type*} {i : ι} (b : OthersProfile A i)
    (x : A i) : Profile A :=
  (Equiv.piSplitAt i A).symm (x, b)

variable {ι : Type*} {A : ι → Type*}

@[simp] theorem others_apply (a : Profile A) (i : ι) (j : {j // j ≠ i}) :
    others a i j = a j := rfl

@[simp] theorem combine_self [DecidableEq ι] {i : ι} (b : OthersProfile A i) (x : A i) :
    combine b x i = x := by
  simp [combine, Equiv.piSplitAt]

theorem combine_of_ne [DecidableEq ι] {i : ι} (b : OthersProfile A i) (x : A i) {j : ι}
    (hj : j ≠ i) : combine b x j = b ⟨j, hj⟩ := by
  simp [combine, Equiv.piSplitAt, hj]

@[simp] theorem others_combine [DecidableEq ι] {i : ι} (b : OthersProfile A i) (x : A i) :
    others (combine b x) i = b := by
  funext j
  exact combine_of_ne b x j.2

/-- `(a₋ᵢ, xᵢ)` is `Function.update a i xᵢ`, the form used by MWG Chapter 8. -/
@[simp] theorem combine_others [DecidableEq ι] (a : Profile A) (i : ι) (x : A i) :
    combine (others a i) x = update a i x := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [combine_of_ne _ _ hj, update_of_ne hj, others_apply]

@[simp] theorem others_update [DecidableEq ι] (a : Profile A) (i : ι) (x : A i) :
    others (update a i x) i = others a i := by
  funext j
  exact update_of_ne j.2 x a

/-- **Claim** (O&R, §1.7, p. 7). Profile notation: `(a₋ᵢ, xᵢ)` is `Function.update a i xᵢ`,
`(a₋ᵢ, aᵢ) = a`, `(a₋ᵢ, xᵢ)₋ᵢ = a₋ᵢ`, and `A ≃ Aᵢ × A₋ᵢ`. -/
theorem claim_1_7_e [DecidableEq ι] (a : Profile A) (i : ι) (x : A i) :
    combine (others a i) x = update a i x ∧ combine (others a i) (a i) = a ∧
      others (combine (others a i) x) i = others a i ∧
      Nonempty (Profile A ≃ A i × OthersProfile A i) := by
  refine ⟨combine_others a i x, ?_, others_combine _ _, ⟨Equiv.piSplitAt i A⟩⟩
  rw [combine_others, update_eq_self]

/-! ### Continuity and quasi-concavity of preferences (§1.7, p. 7) -/

/-- O&R's *continuous* preference relation: whenever `aₖ → a`, `bₖ → b` and `aₖ ≿ bₖ` for all
`k`, then `a ≿ b`. -/
def SeqContinuousPref [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ (a b : ℕ → X) (x y : X), Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 y) →
    (∀ k, r (a k) (b k)) → r x y

/-- **Claim** (O&R, §1.7, p. 7). In a first-countable space (e.g. a metric space, such as
`ℝⁿ`), O&R's sequential continuity is closedness of the graph `{(a, b) : a ≿ b}`. -/
theorem claim_1_7_g [TopologicalSpace X] [FirstCountableTopology X] (r : X → X → Prop) :
    SeqContinuousPref r ↔ IsClosed {p : X × X | r p.1 p.2} := by
  rw [← isSeqClosed_iff_isClosed]
  constructor
  · intro h s p hs hp
    exact h (fun n => (s n).1) (fun n => (s n).2) p.1 p.2
      ((continuous_fst.tendsto p).comp hp) ((continuous_snd.tendsto p).comp hp) hs
  · intro h a b x y ha hb hab
    exact h (x := fun k => (a k, b k)) (p := (x, y)) hab (ha.prodMk_nhds hb)

/-- Bridge to Kreps Chapter 1: for a preference relation on a first-countable space, O&R's
continuity is Kreps's continuity (the strict-preference graph is open). -/
theorem seqContinuousPref_iff_continuousPreference [TopologicalSpace X]
    [FirstCountableTopology X] {r : X → X → Prop} (h : IsPreference r) :
    SeqContinuousPref r ↔ ContinuousPreference r := by
  rw [claim_1_7_g, ← isOpen_compl_iff]
  have hset : {p : X × X | r p.1 p.2}ᶜ =
      Prod.swap ⁻¹' {p : X × X | Strict r p.1 p.2} := by
    ext p
    exact h.not_pref_iff
  rw [hset]
  exact (Homeomorph.prodComm X X).isOpen_preimage

/-- A preference relation represented by a continuous payoff function is continuous. -/
theorem seqContinuousPref_of_represents [TopologicalSpace X] {r : X → X → Prop} {u : X → ℝ}
    (hu : Represents u r) (hc : Continuous u) : SeqContinuousPref r := by
  intro a b x y ha hb hab
  exact (hu x y).mpr (le_of_tendsto_of_tendsto' ((hc.tendsto y).comp hb)
    ((hc.tendsto x).comp ha) fun k => (hu _ _).mp (hab k))

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- O&R's *quasi-concave* preference relation on `ℝⁿ` (more generally a real vector space):
every upper contour set `{a : a ≿ b}` is convex. -/
def QuasiConcavePref (r : E → E → Prop) : Prop := ∀ b, Convex ℝ {a | r a b}

/-- O&R's *strictly quasi-concave* preference relation: every upper contour set is strictly
convex. O&R do not define "strictly convex"; we use Mathlib's `StrictConvex`. -/
def StrictlyQuasiConcavePref [TopologicalSpace E] (r : E → E → Prop) : Prop :=
  ∀ b, StrictConvex ℝ {a | r a b}

/-- **Claim** (O&R, §1.7, p. 7). A preference relation represented by `u` is quasi-concave iff
`u` is quasi-concave (Mathlib's `QuasiconcaveOn`, used by MWG's existence theorem), and strict
quasi-concavity implies quasi-concavity. -/
theorem claim_1_7_h {r : E → E → Prop} {u : E → ℝ} (hu : Represents u r) :
    (QuasiConcavePref r ↔ QuasiconcaveOn ℝ Set.univ u) ∧
      ∀ [TopologicalSpace E], StrictlyQuasiConcavePref r → QuasiConcavePref r := by
  refine ⟨⟨fun h t => ?_, fun h b => ?_⟩, fun hs b => (hs b).convex⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨trivial, ?_⟩
    rcases le_total (u x) (u y) with hxy | hxy
    · have hx' : x ∈ {z | r z x} := (hu x x).mpr le_rfl
      have hy' : y ∈ {z | r z x} := (hu y x).mpr hxy
      exact hx.2.trans ((hu _ x).mp (h x hx' hy' ha hb hab))
    · have hx' : x ∈ {z | r z y} := (hu x y).mpr hxy
      have hy' : y ∈ {z | r z y} := (hu y y).mpr le_rfl
      exact hy.2.trans ((hu _ y).mp (h y hx' hy' ha hb hab))
  · have hset : {a | r a b} = {x | x ∈ Set.univ ∧ u b ≤ u x} := by
      ext a
      simp [hu a b]
    rw [hset]
    exact h (u b)

/-! ### Partitions and Pareto efficiency (§1.7, p. 7) -/

/-- O&R's *partition* of `X`: a collection of pairwise disjoint subsets whose union is `X`
(empty members are not excluded). -/
def IsPartitionOf (P : Set (Set X)) : Prop :=
  (∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D) ∧ ⋃₀ P = Set.univ

/-- **Claim** (O&R, §1.7, p. 7). A partition without the empty set is Mathlib's
`Setoid.IsPartition`; O&R's wording also allows `∅` as a member. -/
theorem claim_1_7_i (P : Set (Set X)) :
    (IsPartitionOf P ∧ ∅ ∉ P ↔ Setoid.IsPartition P) ∧
      (IsPartitionOf P → IsPartitionOf (insert ∅ P)) := by
  refine ⟨⟨fun ⟨⟨hd, hu⟩, he⟩ => ⟨he, fun a => ?_⟩, fun hc =>
    ⟨⟨fun B hB D hD hne => hc.pairwiseDisjoint hB hD hne, hc.sUnion_eq_univ⟩, hc.1⟩⟩, ?_⟩
  · have ha : a ∈ ⋃₀ P := hu ▸ Set.mem_univ a
    obtain ⟨B, hB, haB⟩ := Set.mem_sUnion.mp ha
    refine ⟨B, ⟨hB, haB⟩, fun D hD => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hd D hD.1 B hB hne) hD.2 haB
  · rintro ⟨hd, hu⟩
    refine ⟨fun B hB D hD hne => ?_, ?_⟩
    · rcases hB with rfl | hB
      · exact Set.empty_disjoint D
      · rcases hD with rfl | hD
        · exact Set.disjoint_empty B
        · exact hd B hB D hD hne
    · rw [Set.sUnion_insert, Set.empty_union, hu]

/-- O&R's *Pareto efficient* point of `S ⊆ ℝᴺ`: no `y ∈ S` with `yᵢ > xᵢ` for all `i`. -/
def ParetoEfficient {β : Type*} [LT β] (S : Set (ι → β)) (x : ι → β) : Prop :=
  x ∈ S ∧ ¬∃ y ∈ S, ∀ i, x i < y i

/-- O&R's *strongly Pareto efficient* point of `S`: no `y ∈ S` with `yᵢ ≥ xᵢ` for all `i` and
`yᵢ > xᵢ` for some `i`. -/
def StronglyParetoEfficient {β : Type*} [LE β] [LT β] (S : Set (ι → β)) (x : ι → β) : Prop :=
  x ∈ S ∧ ¬∃ y ∈ S, (∀ i, x i ≤ y i) ∧ ∃ i, x i < y i

/-- **Claim** (O&R, §1.7, p. 7, implicit). With at least one player, a strongly Pareto efficient
point is Pareto efficient. -/
theorem claim_1_7_k {β : Type*} [Preorder β] [Nonempty ι] {S : Set (ι → β)} {x : ι → β}
    (h : StronglyParetoEfficient S x) : ParetoEfficient S x := by
  refine ⟨h.1, fun ⟨y, hy, hxy⟩ => h.2 ⟨y, hy, fun i => (hxy i).le, ?_⟩⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨i, hxy i⟩

/-- **Claim** (O&R, §1.7, p. 7). The nonempty player set is needed: with no players, the only
point of `{x}` is strongly Pareto efficient but not Pareto efficient. -/
theorem claim_1_7_k_empty {β : Type*} [Preorder β] [IsEmpty ι] (x : ι → β) :
    StronglyParetoEfficient {x} x ∧ ¬ParetoEfficient {x} x :=
  ⟨⟨rfl, fun ⟨_, _, _, i, _⟩ => isEmptyElim i⟩,
    fun h => h.2 ⟨x, rfl, fun i => isEmptyElim i⟩⟩

/-- **Claim** (O&R, §1.7, p. 7). The converse fails: in `S = {(0, 0), (0, 1)}`, `(0, 0)` is
Pareto efficient but not strongly Pareto efficient. -/
theorem claim_1_7_k_converse_false :
    ParetoEfficient ({![0, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ![0, 0] ∧
      ¬StronglyParetoEfficient ({![0, 0], ![0, 1]} : Set (Fin 2 → ℝ)) ![0, 0] := by
  refine ⟨⟨Set.mem_insert _ _, fun ⟨y, hy, hlt⟩ => ?_⟩, fun h => h.2 ⟨![0, 1], by simp,
    fun i => ?_, 1, by simp⟩⟩
  · have h0 := hlt 0
    rcases hy with rfl | rfl <;> simp at h0
  · fin_cases i <;> simp

/-! ### Probability measures on countable sets (§1.7, p. 7) -/

/-- O&R's probability measure on a finite or countable set, as printed: a nonnegative,
finitely additive function on subsets with total mass one. -/
def IsFinAddProb (μ : Set X → ℝ) : Prop :=
  (∀ B, 0 ≤ μ B) ∧ (∀ B D, Disjoint B D → μ (B ∪ D) = μ B + μ D) ∧ μ Set.univ = 1

/-- The (real-valued) probability of a set under a probability mass function. -/
noncomputable def pmfProb (p : PMF X) (B : Set X) : ℝ := (p.toOuterMeasure B).toReal

/-- A probability mass function gives a probability measure in O&R's sense. -/
theorem pmfProb_isFinAddProb (p : PMF X) : IsFinAddProb (pmfProb p) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, fun B D hBD => ?_, ?_⟩
  · unfold pmfProb
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      Set.indicator_union_of_disjoint hBD, ENNReal.tsum_add,
      ENNReal.toReal_add (p.tsum_coe_indicator_ne_top B) (p.tsum_coe_indicator_ne_top D)]
  · unfold pmfProb
    rw [(p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _),
      ENNReal.toReal_one]

/-- A finitely additive set function is additive over finite sets of points. -/
theorem IsFinAddProb.eq_sum {μ : Set X → ℝ} (hμ : IsFinAddProb μ) (s : Finset X) :
    μ s = ∑ x ∈ s, μ {x} := by
  classical
  have h0 : μ ∅ = 0 := by
    have := hμ.2.1 ∅ ∅ (Set.disjoint_empty ∅)
    rw [Set.empty_union] at this
    linarith
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, hμ.2.1 _ _ (Set.disjoint_singleton_left.mpr ha), ih,
      Finset.sum_insert ha]

/-- **Claim** (O&R, §1.7, p. 7). On a finite set, O&R's probability measures are exactly those
of probability mass functions. -/
theorem claim_1_7_l [Finite X] (μ : Set X → ℝ) : IsFinAddProb μ ↔ ∃ p : PMF X, μ = pmfProb p := by
  classical
  have := Fintype.ofFinite X
  constructor
  · intro hμ
    have hsum : ∑ x, ENNReal.ofReal (μ {x}) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hμ.1 {x}, ← hμ.eq_sum, Finset.coe_univ,
        hμ.2.2, ENNReal.ofReal_one]
    refine ⟨PMF.ofFintype _ hsum, funext fun B => ?_⟩
    have hB : B = ((B.toFinite.toFinset : Finset X) : Set X) := (Set.Finite.coe_toFinset _).symm
    rw [hB, hμ.eq_sum, pmfProb, PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum fun x _ => PMF.apply_ne_top _ x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hμ.1 {x})]
  · rintro ⟨p, rfl⟩
    exact pmfProb_isFinAddProb p

open Classical in
/-- A finitely additive {0, 1}-valued probability on `ℕ`: the indicator of membership in a free
ultrafilter (`Filter.hyperfilter`). -/
noncomputable def hyperfilterProb (B : Set ℕ) : ℝ :=
  if B ∈ (Filter.hyperfilter ℕ : Filter ℕ) then 1 else 0

/-- **Claim** (O&R, §1.7, p. 7), printed version false. On a countable set, a nonnegative
finitely additive set function with total mass one need not be a probability measure: the
ultrafilter indicator `hyperfilterProb` on `ℕ` gives every point probability zero, so it is the
probability of no probability mass function. Countable additivity (i.e. `PMF`) is needed. -/
theorem claim_1_7_l_printed_false :
    IsFinAddProb hyperfilterProb ∧ ¬∃ p : PMF ℕ, hyperfilterProb = pmfProb p := by
  classical
  set U := Filter.hyperfilter ℕ
  refine ⟨⟨fun B => ?_, fun B D hBD => ?_, ?_⟩, fun ⟨p, hp⟩ => ?_⟩
  · unfold hyperfilterProb
    split_ifs <;> norm_num
  · unfold hyperfilterProb
    by_cases hB : B ∈ (U : Filter ℕ)
    · have hD : D ∉ (U : Filter ℕ) := fun hD => U.empty_notMem
        (by simpa [hBD.inter_eq] using (U : Filter ℕ).inter_mem hB hD)
      have hBD' : B ∪ D ∈ (U : Filter ℕ) := U.union_mem_iff.mpr (Or.inl hB)
      simp [U, hB, hD, hBD']
    · by_cases hD : D ∈ (U : Filter ℕ)
      · have hBD' : B ∪ D ∈ (U : Filter ℕ) := U.union_mem_iff.mpr (Or.inr hD)
        simp [U, hB, hD, hBD']
      · have hBD' : B ∪ D ∉ (U : Filter ℕ) := fun h => (U.union_mem_iff.mp h).elim hB hD
        simp [U, hB, hD, hBD']
  · unfold hyperfilterProb
    simp [Filter.univ_mem]
  · have hzero : ∀ n, p n = 0 := by
      intro n
      have h1 : hyperfilterProb {n} = 0 := by
        unfold hyperfilterProb
        simp [Filter.notMem_hyperfilter_of_finite (Set.finite_singleton n)]
      rw [hp, pmfProb, PMF.toOuterMeasure_apply_singleton] at h1
      exact ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right (p.apply_ne_top n)
    have := p.tsum_coe
    simp [hzero] at this

/-! ### Strategic games (§2.1, pp. 11-14) -/

/-- **Definition 11.1** (O&R, p. 11). A *strategic game* `⟨N, (Aᵢ), (≿ᵢ)⟩`: players `ι`,
actions `A i`, and for each player a preference relation `≿ᵢ` on the set `A = ×_{j ∈ N} Aⱼ` of
action profiles (outcomes). The book's finiteness of `N` and nonemptiness of each `Aᵢ` are
imposed as hypotheses where needed (see `IsStrategicGameData`, `definition_11_1`). -/
@[ext]
structure StrategicGame (ι : Type*) (A : ι → Type*) where
  /-- Player `i`'s preference `≿ᵢ` over action profiles; `pref i a b` reads `a ≿ᵢ b`. -/
  pref : ι → Profile A → Profile A → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

/-- The data of Definition 11.1 as printed: finitely many players, nonempty action sets, and a
preference relation for each player over action profiles. -/
def IsStrategicGameData (ι : Type*) (A : ι → Type*) (pref : ι → Profile A → Profile A → Prop) :
    Prop :=
  Finite ι ∧ (∀ i, Nonempty (A i)) ∧ ∀ i, IsPreference (pref i)

/-- **Definition 11.1** (O&R, p. 11). Data form a strategic game as printed iff the player set
is finite, every action set is nonempty, and the preferences are those of a `StrategicGame`. -/
theorem definition_11_1 (pref : ι → Profile A → Profile A → Prop) :
    IsStrategicGameData ι A pref ↔
      Finite ι ∧ (∀ i, Nonempty (A i)) ∧ ∃ G : StrategicGame ι A, G.pref = pref := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨pref, h3⟩, rfl⟩, ?_⟩
  rintro ⟨h1, h2, G, rfl⟩
  exact ⟨h1, h2, G.isPreference⟩

/-- **Definition 11.1** (O&R, p. 11). A strategic game is *finite* if every action set is
finite. -/
def IsFiniteGame (A : ι → Type*) : Prop := ∀ i, Finite (A i)

/-- **Claim** (O&R, §2.1.1, p. 11). Outcomes are action profiles: in a finite game with
finitely many players the set `A` of outcomes is finite, and with nonempty action sets it is
nonempty. -/
theorem claim_2_1_a [Finite ι] (h : IsFiniteGame A) :
    Finite (Profile A) ∧ ((∀ i, Nonempty (A i)) → Nonempty (Profile A)) := by
  have : ∀ i, Finite (A i) := h
  exact ⟨Pi.finite, fun hne => ⟨fun i => (hne i).some⟩⟩

/-- The game `⟨N, (Aᵢ), (uᵢ)⟩` given by payoff functions (O&R, §2.1.1, p. 13): `a ≿ᵢ b` iff
`uᵢ(a) ≥ uᵢ(b)`. Payoff games are MWG Chapter 7's `NormalForm`. -/
def StrategicGame.ofPayoff (N : NormalForm ι A) : StrategicGame ι A where
  pref i := UtilityPref (N.payoff i)
  isPreference i := (claim_1_4_b (N.payoff i)).1

/-- **Definition 11.1** (O&R, p. 11). An instance: two players with actions `Bool` and any
payoff functions form a finite strategic game as printed. -/
theorem definition_11_1_example (N : NormalForm (Fin 2) fun _ => Bool) :
    IsStrategicGameData (Fin 2) (fun _ => Bool) (StrategicGame.ofPayoff N).pref ∧
      IsFiniteGame fun _ : Fin 2 => Bool :=
  ⟨(definition_11_1 _).mpr ⟨inferInstance, fun _ => ⟨true⟩, _, rfl⟩, fun _ => inferInstance⟩

/-- The payoff functions `u` represent the preferences of `G`: `a ≿ᵢ b ↔ uᵢ(a) ≥ uᵢ(b)`
(O&R, §2.1.1, p. 13, read as an `Iff`). -/
def StrategicGame.IsPayoffRep (G : StrategicGame ι A) (u : ι → Profile A → ℝ) : Prop :=
  ∀ i, Represents (u i) (G.pref i)

/-- **Claim** (O&R, §2.1.1, p. 13). `uᵢ` represents `≿ᵢ`: `a ≿ᵢ b ↔ uᵢ(a) ≥ uᵢ(b)` for all
`a, b` (Kreps/MWG Definition 1.B.2). -/
theorem claim_2_1_d (G : StrategicGame ι A) (u : ι → Profile A → ℝ) :
    G.IsPayoffRep u ↔ ∀ i a b, G.pref i a b ↔ u i a ≥ u i b :=
  forall_congr' fun i => MWG.PreferenceChoice.definition_1_B_2 (u i) (G.pref i)

/-- The payoffs of a payoff game represent the preferences of the game they define. -/
theorem StrategicGame.ofPayoff_isPayoffRep (N : NormalForm ι A) :
    (StrategicGame.ofPayoff N).IsPayoffRep N.payoff :=
  fun _ _ _ => Iff.rfl

/-- `u` represents `G` iff `G` is the game defined by the payoff game with payoffs `u`. -/
theorem StrategicGame.isPayoffRep_iff_eq_ofPayoff (G : StrategicGame ι A)
    (u : ι → Profile A → ℝ) : G.IsPayoffRep u ↔ G = StrategicGame.ofPayoff ⟨u⟩ := by
  constructor
  · intro h
    ext i a b
    exact h i a b
  · rintro rfl
    exact StrategicGame.ofPayoff_isPayoffRep _

/-- The book's printed condition on p. 13: `uᵢ(a) ≥ uᵢ(b)` whenever `a ≿ᵢ b` (one direction
only). -/
def PrintedPayoffRep (u : X → ℝ) (r : X → X → Prop) : Prop := ∀ a b, r a b → u b ≤ u a

/-- **Claim** (O&R, §2.1.1, p. 13), printed version false. The one-directional condition is
too weak to define a representation: a constant function satisfies it for every relation, but
does not represent the preference relation `true ≻ false` on `Bool`. -/
theorem claim_2_1_d_printed_false :
    (∀ r : X → X → Prop, PrintedPayoffRep (fun _ => (0 : ℝ)) r) ∧
      ∃ r : Bool → Bool → Prop, IsPreference r ∧ PrintedPayoffRep (fun _ => (0 : ℝ)) r ∧
        ¬Represents (fun _ => (0 : ℝ)) r := by
  refine ⟨fun _ _ _ _ => le_rfl, UtilityPref fun b => if b then (1 : ℝ) else 0,
    (claim_1_4_b _).1, fun _ _ _ => le_rfl, fun h => ?_⟩
  have := (h false true).mpr le_rfl
  norm_num [UtilityPref] at this

/-- **Claim** (O&R, §2.1.1, p. 13), corrected. For a preference relation, `u` represents `≿`
iff the printed condition holds together with its strict counterpart
(`a ≻ b ⇒ u(a) > u(b)`). -/
theorem claim_2_1_d_corrected {r : X → X → Prop} (h : IsPreference r) (u : X → ℝ) :
    Represents u r ↔ PrintedPayoffRep u r ∧ ∀ a b, Strict r a b → u b < u a := by
  constructor
  · intro hu
    refine ⟨fun a b hab => (hu a b).mp hab, fun a b hab => lt_of_not_ge fun hle => ?_⟩
    exact hab.2 ((hu b a).mpr hle)
  · rintro ⟨hp, hs⟩ a b
    refine ⟨hp a b, fun hle => ?_⟩
    by_contra hab
    exact absurd hle (not_le.mpr (hs b a (h.not_pref_iff.mp hab)))

/-- Preferences induced by consequences: `a ≿ b` iff `g(a) ≿* g(b)` (O&R, §2.1.1, p. 12). -/
def consequencePref (g : X → C) (r : C → C → Prop) : X → X → Prop := fun a b => r (g a) (g b)

/-- **Claim** (O&R, §2.1.1, p. 12). If `≿*` is a preference relation on consequences, the
relation induced on action profiles by `g` is a preference relation; a representation `u` of
`≿*` gives the representation `u ∘ g`. -/
theorem claim_2_1_b (g : X → C) {r : C → C → Prop} (h : IsPreference r) :
    IsPreference (consequencePref g r) ∧
      ∀ u : C → ℝ, Represents u r → Represents (fun a => u (g a)) (consequencePref g r) :=
  ⟨⟨fun a b => h.complete (g a) (g b), fun a => h.refl (g a),
    fun a b c => h.trans (g a) (g b) (g c)⟩, fun _ hu a b => hu (g a) (g b)⟩

/-- The strategic game in which each player cares only about the consequence `g(a)` of the
action profile (O&R, §2.1.1, p. 12). -/
def StrategicGame.ofConsequences (g : Profile A → C) (r : ι → C → C → Prop)
    (h : ∀ i, IsPreference (r i)) : StrategicGame ι A where
  pref i := consequencePref g (r i)
  isPreference i := (claim_2_1_b g (h i)).1

open MeasureTheory in
/-- Preferences induced by lotteries (O&R, §2.1.1, p. 12): with a probability space `(Ω, μ)`
and `g : A × Ω → C`, `a ≿ b` iff the law of `g(a, ·)` is at least as good, by `≿*` on
measures on `C`, as the law of `g(b, ·)`. -/
noncomputable def lotteryPref {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (μ : Measure Ω) (g : X × Ω → C) (r : Measure C → Measure C → Prop) : X → X → Prop :=
  consequencePref (fun a => μ.map fun ω => g (a, ω)) r

/-- Lottery-induced preferences with a discrete probability space, lotteries being probability
mass functions (O&R, §2.1.1, p. 12). -/
noncomputable def pmfLotteryPref {Ω : Type*} (μ : PMF Ω) (g : X × Ω → C)
    (r : PMF C → PMF C → Prop) : X → X → Prop :=
  consequencePref (fun a => μ.map fun ω => g (a, ω)) r

open MeasureTheory in
/-- **Claim** (O&R, §2.1.1, p. 12). If `≿*` is a preference relation on lotteries, the induced
relation on action profiles is a preference relation (general probability space, and the
discrete version). With finitely many states and consequences, if `≿*` is represented by
expected utility `E u`, the induced relation is represented by `a ↦ E_μ[u(g(a, ω))]`. -/
theorem claim_2_1_c {Ω : Type*} :
    (∀ [MeasurableSpace Ω] [MeasurableSpace C] (μ : Measure Ω) (g : X × Ω → C)
      (r : Measure C → Measure C → Prop), IsPreference r → IsPreference (lotteryPref μ g r)) ∧
    (∀ (μ : PMF Ω) (g : X × Ω → C) (r : PMF C → PMF C → Prop),
      IsPreference r → IsPreference (pmfLotteryPref μ g r)) ∧
    (∀ [Fintype Ω] [Fintype C] (μ : PMF Ω) (g : X × Ω → C) (r : PMF C → PMF C → Prop)
      (u : C → ℝ), Represents (fun p => expectedUtility p u) r →
        Represents (savageValue μ g u) (pmfLotteryPref μ g r)) := by
  refine ⟨fun μ g r h => (claim_2_1_b _ h).1, fun μ g r h => (claim_2_1_b _ h).1,
    fun μ g r u hu a b => ?_⟩
  rw [claim_1_4_d, claim_1_4_d]
  exact hu _ _

/-- Figure 13.1 (O&R, p. 13): the two-player game with actions `T, B` (rows `0, 1`, player 1)
and `L, R` (columns `0, 1`, player 2) and payoff pairs `w, x` (row `T`) and `y, z` (row `B`),
as an MWG payoff table. -/
def figure_13_1 (w x y z : ℝ × ℝ) : NormalForm (Fin 2) (S2 2 2) :=
  bimatrix ![![w.1, x.1], ![y.1, z.1]] ![![w.2, x.2], ![y.2, z.2]]

/-- **Claim** (O&R, §2.1.1, p. 13). In the table of Figure 13.1 the row player is player 1 and
the entry in row `r`, column `c` is the payoff pair at `(r, c)`: `(T, L) ↦ w`, `(T, R) ↦ x`,
`(B, L) ↦ y`, `(B, R) ↦ z`. -/
theorem claim_2_1_e (w x y z : ℝ × ℝ) :
    ((figure_13_1 w x y z).payoff 0 (pp 0 0), (figure_13_1 w x y z).payoff 1 (pp 0 0)) = w ∧
    ((figure_13_1 w x y z).payoff 0 (pp 0 1), (figure_13_1 w x y z).payoff 1 (pp 0 1)) = x ∧
    ((figure_13_1 w x y z).payoff 0 (pp 1 0), (figure_13_1 w x y z).payoff 1 (pp 1 0)) = y ∧
    ((figure_13_1 w x y z).payoff 0 (pp 1 1), (figure_13_1 w x y z).payoff 1 (pp 1 1)) = z := by
  simp [figure_13_1]

end OR.StrategicGames
