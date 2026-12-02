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
import MWGSimultaneousMoveGames.ExercisesBD
import Mathlib.Data.EReal.Basic
import MWGSimultaneousMoveGames.Bayesian
import Mathlib.Probability.Distributions.Uniform
import MWGSimultaneousMoveGames.Examples8B
import MWGNoncooperativeGames.MatchingPennies
import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MWGSimultaneousMoveGames.Existence
import LeanEconomics.FixedPoint.Kakutani
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash equilibrium, best responses, strictly competitive games and maxminimizers

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.2 (pp. 14-15), the
best-response correspondence of §2.4 (p. 19), and the definitions of §2.5 (pp. 21-22).

* **Nash equilibrium** (Definition 14.1): `StrategicGame.IsNashEquilibrium G a`, stated without
  any decidability assumption: `a ≿ᵢ b` for every profile `b` that differs from `a` at most in
  player `i`'s action. `definition_14_1` gives the book's form `(a*₋ᵢ, a*ᵢ) ≿ᵢ (a*₋ᵢ, aᵢ)` with
  `combine`, `isNashEquilibrium_iff_update` the `Function.update` form, and
  `isNashEquilibrium_iff_not_strict` the "no profitable deviation" form.
* **Best responses** (15.1)-(15.2): `StrategicGame.bestResponse G i a₋ᵢ` (`claim_2_2_a`), Nash
  equilibrium iff `a*ᵢ ∈ Bᵢ(a*₋ᵢ)` for all `i` (`claim_2_2_b`), the singleton-valued case
  (`claim_2_2_c`), and the correspondence `B(a) = ×ᵢ Bᵢ(a₋ᵢ)` with `a*` a Nash equilibrium iff
  `a* ∈ B(a*)` (`claim_2_4_b`).
* **Bridges to MWG Chapter 8**: for a payoff game, O&R's Nash equilibria and best responses are
  MWG's `IsNashEquilibrium` and `bestResponse` (`isNashEquilibrium_ofPayoff_iff`,
  `bestResponse_ofPayoff`), for any payoff representation (`IsPayoffRep.isNashEquilibrium_iff`).
* **Invariance**: Nash equilibria depend only on each player's comparisons of outcomes that
  differ in his own action (`claim_2_6_f`, p. 27); hence they are invariant under strictly
  increasing transformations of the payoffs (`isNashEquilibrium_ofPayoff_comp`) and do not
  depend on the payoff representation chosen (`IsPayoffRep.isNashEquilibrium_iff_of_isPayoffRep`).
* **Two-player games** (§2.5). Players are `Fin 2`: O&R's player 1 is `0` and player 2 is `1`,
  as in MWG Chapter 8 (`bimatrix`, `IsZeroSum2`). Action profiles are `Profile B` for
  `B : Fin 2 → Type*`, and `prof2 x y` is the profile `(x, y)`; O&R's `u₁(x, y)` is
  `N.payoff 0 (prof2 x y)`.
* **Strictly competitive games** (Definition 21.1): `StrategicGame.IsStrictlyCompetitive`, with
  the payoff characterisation (`isStrictlyCompetitive_iff_represents_neg`: given a
  representation `u₁` of `≿₁`, the game is strictly competitive iff `-u₁` represents `≿₂`) and
  the bridges to MWG's `IsZeroSum2` and `NormalForm.IsZeroSum`. A strictly competitive payoff
  game need not be zero-sum (`strictlyCompetitive_not_zeroSum`).
* **Maxminimizers** (Definition 21.2). The book writes `min_y u₁(x, y)` as if every minimum were
  attained. We use the security level `securityLevel₁ N x = ⨅_y u₁(x, y)` in `EReal` (always
  defined: `⊥` when unbounded below, `⊤` when `A₂ = ∅`) and call `x*` a maxminimizer when its
  security level is maximal. `definition_21_2` recovers the printed definition when the minima
  exist, and `isMaxminimizer₁_iff_forall_exists_le` the "guarantee" form
  `∀ x y', ∃ y, u₁(x, y) ≤ u₁(x*, y')`.

The theorems of §2.5 (Lemma 22.1, Proposition 22.2, the value) are in a later module.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Profiles that differ in one coordinate -/

/-- `a₋ᵢ = b₋ᵢ` iff `a` and `b` agree at every player other than `i`. -/
theorem others_eq_others_iff {a b : Profile A} {i : ι} :
    others a i = others b i ↔ ∀ j, j ≠ i → a j = b j :=
  ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j j.2⟩

/-- Two profiles with the same `-i` part and the same `i`-th entry are equal. -/
theorem eq_of_others_eq_of_apply_eq {a b : Profile A} {i : ι} (h : others a i = others b i)
    (hi : a i = b i) : a = b := by
  funext j
  by_cases hj : j = i
  · subst hj
    exact hi
  · exact congrFun h ⟨j, hj⟩

/-- `(a₋ᵢ, aᵢ) = a`. -/
@[simp] theorem combine_others_self [DecidableEq ι] (a : Profile A) (i : ι) :
    combine (others a i) (a i) = a := by
  rw [combine_others, update_eq_self]

/-- A profile with the same `-i` part as `a` is `a` with player `i`'s action replaced. -/
theorem eq_update_of_others_eq [DecidableEq ι] {a b : Profile A} {i : ι}
    (h : others b i = others a i) : b = update a i (b i) := by
  rw [← combine_others, ← h, combine_others_self]

namespace StrategicGame

/-! ### Nash equilibrium (§2.2, pp. 14-15) -/

/-- **Definition 14.1** (O&R, p. 14). A *Nash equilibrium* of `G` is a profile `a*` such that
for every player `i`, `a* ≿ᵢ b` for every profile `b` that differs from `a*` at most in player
`i`'s action, i.e. `(a*₋ᵢ, a*ᵢ) ≿ᵢ (a*₋ᵢ, aᵢ)` for all `aᵢ ∈ Aᵢ` (see `definition_14_1`). -/
def IsNashEquilibrium (G : StrategicGame ι A) (a : Profile A) : Prop :=
  ∀ i (b : Profile A), others b i = others a i → G.pref i a b

/-- **Definition 14.1** (O&R, p. 14), as printed: `a*` is a Nash equilibrium iff for every
player `i`, `(a*₋ᵢ, a*ᵢ) ≿ᵢ (a*₋ᵢ, aᵢ)` for all `aᵢ ∈ Aᵢ`. -/
theorem definition_14_1 [DecidableEq ι] (G : StrategicGame ι A) (a : Profile A) :
    G.IsNashEquilibrium a ↔
      ∀ i (x : A i), G.pref i (combine (others a i) (a i)) (combine (others a i) x) := by
  constructor
  · intro h i x
    rw [combine_others_self]
    exact h i _ (others_combine _ _)
  · intro h i b hb
    have := h i (b i)
    rwa [combine_others_self, ← hb, combine_others_self] at this

/-- Nash equilibrium with `Function.update` (the form used by MWG Chapter 8): no player `i`
prefers `update a* i aᵢ` to `a*`. -/
theorem isNashEquilibrium_iff_update [DecidableEq ι] (G : StrategicGame ι A) (a : Profile A) :
    G.IsNashEquilibrium a ↔ ∀ i (x : A i), G.pref i a (update a i x) := by
  rw [definition_14_1]
  simp only [combine_others, update_eq_self]

/-- **Claim** (O&R, §2.2, p. 14). Briefly, no player can profitably deviate: `a*` is a Nash
equilibrium iff no player `i` has an action `aᵢ` with `(a*₋ᵢ, aᵢ) ≻ᵢ a*`. -/
theorem isNashEquilibrium_iff_not_strict [DecidableEq ι] (G : StrategicGame ι A)
    (a : Profile A) :
    G.IsNashEquilibrium a ↔ ∀ i (x : A i), ¬Strict (G.pref i) (update a i x) a := by
  rw [isNashEquilibrium_iff_update]
  exact forall_congr' fun i => forall_congr' fun x => by
    rw [← (G.isPreference i).not_pref_iff, not_not]

/-- A Nash equilibrium is weakly preferred by `i` to every unilateral deviation of `i`. -/
theorem IsNashEquilibrium.pref_update [DecidableEq ι] {G : StrategicGame ι A} {a : Profile A}
    (h : G.IsNashEquilibrium a) (i : ι) (x : A i) : G.pref i a (update a i x) :=
  (G.isNashEquilibrium_iff_update a).mp h i x

/-! ### Best responses (§2.2, p. 15) -/

/-- **Claim** (O&R, §2.2, (15.1), p. 15). Player `i`'s *best-response function*: for
`a₋ᵢ ∈ A₋ᵢ`, `Bᵢ(a₋ᵢ)` is the set of `aᵢ ∈ Aᵢ` with `(a₋ᵢ, aᵢ) ≿ᵢ (a₋ᵢ, a'ᵢ)` for all
`a'ᵢ ∈ Aᵢ`. It is stated without decidability: every profile with `-i` part `a₋ᵢ` and `i`-th
entry `aᵢ` is weakly preferred to every profile with `-i` part `a₋ᵢ` (see `claim_2_2_a`). -/
def bestResponse (G : StrategicGame ι A) (i : ι) (b : OthersProfile A i) : Set (A i) :=
  {x | ∀ a a' : Profile A, others a i = b → a i = x → others a' i = b → G.pref i a a'}

/-- **Claim** (O&R, §2.2, (15.1), p. 15). `aᵢ ∈ Bᵢ(a₋ᵢ)` iff `(a₋ᵢ, aᵢ) ≿ᵢ (a₋ᵢ, a'ᵢ)` for
all `a'ᵢ ∈ Aᵢ`. -/
theorem claim_2_2_a [DecidableEq ι] (G : StrategicGame ι A) (i : ι) (b : OthersProfile A i)
    (x : A i) : x ∈ G.bestResponse i b ↔ ∀ x', G.pref i (combine b x) (combine b x') := by
  constructor
  · intro h x'
    exact h _ _ (others_combine b x) (combine_self b x) (others_combine b x')
  · rintro h a a' rfl rfl ha'
    have := h (a' i)
    rwa [combine_others_self, ← ha', combine_others_self] at this

/-- Best responses with `Function.update` (the form of MWG Chapter 8). -/
theorem mem_bestResponse_iff_update [DecidableEq ι] (G : StrategicGame ι A) (i : ι)
    (a : Profile A) (x : A i) :
    x ∈ G.bestResponse i (others a i) ↔ ∀ x', G.pref i (update a i x) (update a i x') := by
  rw [claim_2_2_a]
  simp only [combine_others]

/-- **Claim** (O&R, §2.2, (15.2), p. 15). `a*` is a Nash equilibrium iff `a*ᵢ ∈ Bᵢ(a*₋ᵢ)` for
every player `i`. -/
theorem claim_2_2_b (G : StrategicGame ι A) (a : Profile A) :
    G.IsNashEquilibrium a ↔ ∀ i, a i ∈ G.bestResponse i (others a i) := by
  constructor
  · intro h i a₀ a' h₀ hi h'
    rw [eq_of_others_eq_of_apply_eq h₀ hi]
    exact h i a' h'
  · intro h i b hb
    exact h i a b rfl rfl hb

/-- **Claim** (O&R, §2.2, p. 15). If every best-response function is singleton-valued,
`Bᵢ(a₋ᵢ) = {βᵢ(a₋ᵢ)}`, then `a*` is a Nash equilibrium iff it solves the `|N|` equations
`a*ᵢ = βᵢ(a*₋ᵢ)`. -/
theorem claim_2_2_c (G : StrategicGame ι A) (β : ∀ i, OthersProfile A i → A i)
    (hβ : ∀ i b, G.bestResponse i b = {β i b}) (a : Profile A) :
    G.IsNashEquilibrium a ↔ ∀ i, a i = β i (others a i) := by
  rw [claim_2_2_b]
  simp only [hβ, Set.mem_singleton_iff]

/-- The best-response correspondence `B : A ⇉ A`, `B(a) = ×_{i ∈ N} Bᵢ(a₋ᵢ)` (O&R, §2.4,
p. 19). -/
def bestResponseCorr (G : StrategicGame ι A) (a : Profile A) : Set (Profile A) :=
  Set.univ.pi fun i => G.bestResponse i (others a i)

/-- `b ∈ B(a)` iff `bᵢ ∈ Bᵢ(a₋ᵢ)` for every `i`. -/
@[simp] theorem mem_bestResponseCorr (G : StrategicGame ι A) (a b : Profile A) :
    b ∈ G.bestResponseCorr a ↔ ∀ i, b i ∈ G.bestResponse i (others a i) :=
  Set.mem_univ_pi

/-- **Claim** (O&R, §2.4, p. 19). With `B(a) = ×_{i ∈ N} Bᵢ(a₋ᵢ)`, (15.2) reads `a* ∈ B(a*)`:
`a*` is a Nash equilibrium iff it is a fixed point of the best-response correspondence. -/
theorem claim_2_4_b (G : StrategicGame ι A) (a : Profile A) :
    (∀ b, b ∈ G.bestResponseCorr a ↔ ∀ i, b i ∈ G.bestResponse i (others a i)) ∧
      (G.IsNashEquilibrium a ↔ a ∈ G.bestResponseCorr a) :=
  ⟨G.mem_bestResponseCorr a, (G.claim_2_2_b a).trans (G.mem_bestResponseCorr a a).symm⟩

/-! ### Invariance (§2.6.1, p. 27) -/

/-- **Claim** (O&R, §2.6.1, p. 27). To define Nash equilibrium we need to know only how each
player `i` compares outcomes `(a₋ᵢ, aᵢ)` and `(a₋ᵢ, bᵢ)`: two games whose preferences agree on
all such comparisons have the same best responses and the same Nash equilibria. -/
theorem claim_2_6_f (G G' : StrategicGame ι A)
    (h : ∀ i (a b : Profile A), others a i = others b i → (G.pref i a b ↔ G'.pref i a b)) :
    (∀ i b, G.bestResponse i b = G'.bestResponse i b) ∧
      ∀ a, G.IsNashEquilibrium a ↔ G'.IsNashEquilibrium a := by
  refine ⟨fun i b => Set.ext fun x => ?_, fun a => ?_⟩
  · exact forall_congr' fun a => forall_congr' fun a' => forall_congr' fun ha =>
      forall_congr' fun _ => forall_congr' fun ha' => h i a a' (ha.trans ha'.symm)
  · exact forall_congr' fun i => forall_congr' fun b => forall_congr' fun hb =>
      h i a b hb.symm

/-! ### Bridges to MWG Chapter 8 (payoff games) -/

/-- For a payoff game, O&R's Nash equilibrium (Definition 14.1) is MWG Definition 8.D.1. -/
theorem isNashEquilibrium_ofPayoff_iff [DecidableEq ι] (N : NormalForm ι A) (a : Profile A) :
    (ofPayoff N).IsNashEquilibrium a ↔ MWG.SimultaneousMoveGames.IsNashEquilibrium N a := by
  rw [isNashEquilibrium_iff_update]
  rfl

/-- For a payoff game, O&R's best-response function (15.1) is MWG's best-response
correspondence (Section 8.D). -/
theorem bestResponse_ofPayoff [DecidableEq ι] (N : NormalForm ι A) (i : ι) (a : Profile A) :
    (ofPayoff N).bestResponse i (others a i) = MWG.SimultaneousMoveGames.bestResponse N i a := by
  ext x
  rw [mem_bestResponse_iff_update]
  rfl

/-- If `u` represents the preferences of `G`, the Nash equilibria of `G` are MWG's Nash
equilibria of the payoff game `⟨N, (Aᵢ), (uᵢ)⟩`. -/
theorem IsPayoffRep.isNashEquilibrium_iff [DecidableEq ι] {G : StrategicGame ι A}
    {u : ι → Profile A → ℝ} (hu : G.IsPayoffRep u) (a : Profile A) :
    G.IsNashEquilibrium a ↔ MWG.SimultaneousMoveGames.IsNashEquilibrium ⟨u⟩ a := by
  rw [(G.isPayoffRep_iff_eq_ofPayoff u).mp hu, isNashEquilibrium_ofPayoff_iff]

/-- The Nash equilibria do not depend on the payoff representation: two representations of the
same preferences have the same MWG Nash equilibria. -/
theorem IsPayoffRep.isNashEquilibrium_iff_of_isPayoffRep [DecidableEq ι] {G : StrategicGame ι A}
    {u v : ι → Profile A → ℝ} (hu : G.IsPayoffRep u) (hv : G.IsPayoffRep v) (a : Profile A) :
    MWG.SimultaneousMoveGames.IsNashEquilibrium ⟨u⟩ a ↔
      MWG.SimultaneousMoveGames.IsNashEquilibrium ⟨v⟩ a := by
  rw [← hu.isNashEquilibrium_iff, ← hv.isNashEquilibrium_iff]

/-- A strictly increasing transformation of each player's payoff function defines the same
preferences, hence the same strategic game. -/
theorem ofPayoff_comp_strictMono (N : NormalForm ι A) (f : ι → ℝ → ℝ)
    (hf : ∀ i, StrictMono (f i)) :
    ofPayoff ⟨fun i a => f i (N.payoff i a)⟩ = ofPayoff N := by
  ext i a b
  exact (hf i).le_iff_le

/-- Nash equilibria are invariant under strictly increasing transformations of the payoffs. -/
theorem isNashEquilibrium_ofPayoff_comp (N : NormalForm ι A) (f : ι → ℝ → ℝ)
    (hf : ∀ i, StrictMono (f i)) (a : Profile A) :
    (ofPayoff ⟨fun i a => f i (N.payoff i a)⟩).IsNashEquilibrium a ↔
      (ofPayoff N).IsNashEquilibrium a := by
  rw [ofPayoff_comp_strictMono N f hf]

/-! ### A concrete instance -/

/-- The payoff game on `Bool` actions in which each player gets `1` from `true` and `0` from
`false`, whatever the others do. -/
noncomputable def trueGame (ι : Type*) : StrategicGame ι fun _ => Bool :=
  ofPayoff ⟨fun i a => if a i then 1 else 0⟩

/-- In `trueGame`, every best-response set is the singleton `{true}`, so the hypothesis of
`claim_2_2_c` holds, and `(true, …, true)` is the unique Nash equilibrium. -/
theorem trueGame_bestResponse_isNashEquilibrium (ι : Type*) :
    (∀ i b, (trueGame ι).bestResponse i b = {true}) ∧
      ∀ a, (trueGame ι).IsNashEquilibrium a ↔ a = fun _ => true := by
  classical
  have hB : ∀ i b, (trueGame ι).bestResponse i b = {true} := by
    intro i b
    ext x
    rw [claim_2_2_a, Set.mem_singleton_iff]
    simp only [trueGame, ofPayoff, UtilityPref, combine_self]
    constructor
    · intro h
      have := h true
      cases x
      · norm_num at this
      · rfl
    · rintro rfl x'
      cases x' <;> simp
  refine ⟨hB, fun a => ?_⟩
  rw [claim_2_2_c _ (fun _ _ => true) hB]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

end StrategicGame

/-! ### Two-player games (§2.5) -/

variable {B : Fin 2 → Type*}

/-- The two-player profile `(x, y)`: player 1 (`0`) plays `x`, player 2 (`1`) plays `y`. -/
def prof2 (x : B 0) (y : B 1) : Profile B := Fin.cons x (Fin.cons y finZeroElim)

@[simp] theorem prof2_zero (x : B 0) (y : B 1) : prof2 x y 0 = x := rfl

@[simp] theorem prof2_one (x : B 0) (y : B 1) : prof2 x y 1 = y := rfl

/-- Every two-player profile is `(a₁, a₂)`. -/
theorem eq_prof2 (a : Profile B) : a = prof2 (a 0) (a 1) := by
  funext i
  fin_cases i <;> rfl

/-- `(x, y)` with player 1's action replaced is `(x', y)`. -/
@[simp] theorem update_prof2_zero (x x' : B 0) (y : B 1) :
    update (prof2 x y) 0 x' = prof2 x' y := by
  funext i
  fin_cases i <;> rfl

/-- `(x, y)` with player 2's action replaced is `(x, y')`. -/
@[simp] theorem update_prof2_one (x : B 0) (y y' : B 1) :
    update (prof2 x y) 1 y' = prof2 x y' := by
  funext i
  fin_cases i <;> rfl

/-- Two-player profiles are pairs. -/
def prof2Equiv : Profile B ≃ B 0 × B 1 where
  toFun a := (a 0, a 1)
  invFun p := prof2 p.1 p.2
  left_inv a := (eq_prof2 a).symm
  right_inv _ := rfl

/-- A two-player Nash equilibrium `(x*, y*)`: `(x*, y*) ≿₁ (x, y*)` for all `x` and
`(x*, y*) ≿₂ (x*, y)` for all `y`. -/
theorem StrategicGame.isNashEquilibrium_prof2_iff (G : StrategicGame (Fin 2) B) (x : B 0)
    (y : B 1) :
    G.IsNashEquilibrium (prof2 x y) ↔
      (∀ x', G.pref 0 (prof2 x y) (prof2 x' y)) ∧ ∀ y', G.pref 1 (prof2 x y) (prof2 x y') := by
  rw [isNashEquilibrium_iff_update, Fin.forall_fin_two]
  simp only [update_prof2_zero, update_prof2_one]

/-! ### Strictly competitive games (§2.5, p. 21) -/

/-- **Definition 21.1** (O&R, p. 21). A two-player strategic game is *strictly competitive* if
for all action profiles `a, b`, `a ≿₁ b` iff `b ≿₂ a` (players `1, 2` are `0, 1`). -/
def StrategicGame.IsStrictlyCompetitive (G : StrategicGame (Fin 2) B) : Prop :=
  ∀ a b, G.pref 0 a b ↔ G.pref 1 b a

/-- **Definition 21.1** (O&R, p. 21). -/
theorem definition_21_1 (G : StrategicGame (Fin 2) B) :
    G.IsStrictlyCompetitive ↔ ∀ a b, G.pref 0 a b ↔ G.pref 1 b a :=
  Iff.rfl

/-- In a strictly competitive game, player 2's strict preference is the reverse of player 1's. -/
theorem StrategicGame.IsStrictlyCompetitive.strict_iff {G : StrategicGame (Fin 2) B}
    (h : G.IsStrictlyCompetitive) (a b : Profile B) :
    Strict (G.pref 0) a b ↔ Strict (G.pref 1) b a := by
  unfold Strict
  rw [h a b, h b a]

/-- Payoff characterisation of Definition 21.1: if `u₁` represents `≿₁`, the game is strictly
competitive iff `-u₁` represents `≿₂` (the "zerosum" remark of p. 21 and its converse). -/
theorem StrategicGame.isStrictlyCompetitive_iff_represents_neg (G : StrategicGame (Fin 2) B)
    {u : Profile B → ℝ} (hu : Represents u (G.pref 0)) :
    G.IsStrictlyCompetitive ↔ Represents (fun a => -u a) (G.pref 1) := by
  constructor
  · intro h a b
    rw [← h b a, hu b a, neg_le_neg_iff]
  · intro h a b
    rw [h b a, hu a b, neg_le_neg_iff]

/-- A game represented by payoffs with `u₁ + u₂ = 0` is strictly competitive. -/
theorem StrategicGame.isStrictlyCompetitive_of_isPayoffRep {G : StrategicGame (Fin 2) B}
    {u : Fin 2 → Profile B → ℝ} (hu : G.IsPayoffRep u) (hz : ∀ a, u 1 a = -u 0 a) :
    G.IsStrictlyCompetitive := by
  rw [G.isStrictlyCompetitive_iff_represents_neg (hu 0)]
  intro a b
  rw [hu 1 a b, hz a, hz b]

/-- MWG's two-player zero-sum condition `u₂ = -u₁` (`IsZeroSum2`) is MWG Chapter 7's
`NormalForm.IsZeroSum` for two players. -/
theorem isZeroSum2_iff_isZeroSum (N : NormalForm (Fin 2) B) :
    MWG.SimultaneousMoveGames.IsZeroSum2 N ↔ N.IsZeroSum := by
  refine forall_congr' fun a => ?_
  rw [Fin.sum_univ_two]
  constructor <;> intro h <;> linarith

/-- A zero-sum two-player payoff game (MWG `IsZeroSum2`) is strictly competitive. -/
theorem ofPayoff_isStrictlyCompetitive (N : NormalForm (Fin 2) B)
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) :
    (StrategicGame.ofPayoff N).IsStrictlyCompetitive :=
  StrategicGame.isStrictlyCompetitive_of_isPayoffRep (StrategicGame.ofPayoff_isPayoffRep N) hz

/-- The two-player payoff game on `Bool` actions in which player 1 gets `u` and player 2 gets
`c · (-u)`, where `u = 1` if the actions match and `-1` otherwise (Matching Pennies for
`c = 1`). -/
def scaledPennies (c : ℝ) : NormalForm (Fin 2) fun _ => Bool where
  payoff i a := (if i = 0 then 1 else -c) * (if a 0 = a 1 then 1 else -1)

/-- An instance of Definition 21.1, and a strictly competitive payoff game that is not
zero-sum: with `u₂ = -2u₁` the game is strictly competitive but `u₁ + u₂ ≠ 0`. "Zerosum"
(p. 21) refers to some representation, not to every one. -/
theorem strictlyCompetitive_not_zeroSum :
    (StrategicGame.ofPayoff (scaledPennies 1)).IsStrictlyCompetitive ∧
      (StrategicGame.ofPayoff (scaledPennies 2)).IsStrictlyCompetitive ∧
      ¬(scaledPennies 2).IsZeroSum := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine StrategicGame.isStrictlyCompetitive_of_isPayoffRep
      (StrategicGame.ofPayoff_isPayoffRep _) fun a => ?_
    simp only [scaledPennies]
    split_ifs <;> simp_all
  · rw [StrategicGame.isStrictlyCompetitive_iff_represents_neg _
      (StrategicGame.ofPayoff_isPayoffRep _ 0)]
    intro a b
    simp only [StrategicGame.ofPayoff, UtilityPref, scaledPennies]
    split_ifs <;> norm_num <;> simp_all
  · have := h (fun _ => true)
    simp [scaledPennies, Fin.sum_univ_two] at this
    norm_num at this

/-! ### Maxminimizers (§2.5, pp. 21-22) -/

/-- The infimum `inf_y f(y)` of a real function in the extended reals: always defined (`⊥` if
`f` is unbounded below, `⊤` on an empty domain), and equal to `min_y f(y)` when the minimum
exists (`eInf_eq_of_isLeast`). -/
noncomputable def eInf {β : Type*} (f : β → ℝ) : EReal := ⨅ y, (f y : EReal)

/-- `inf_y f(y) ≤ f(y)`. -/
theorem eInf_le {β : Type*} (f : β → ℝ) (y : β) : eInf f ≤ f y :=
  iInf_le (fun y => (f y : EReal)) y

/-- `c ≤ inf_y f(y)` iff `c ≤ f(y)` for all `y`. -/
theorem le_eInf_iff {β : Type*} (f : β → ℝ) (c : EReal) : c ≤ eInf f ↔ ∀ y, c ≤ f y :=
  le_iInf_iff

/-- When the minimum `m = min_y f(y)` exists, `inf_y f(y) = m`. -/
theorem eInf_eq_of_isLeast {β : Type*} {f : β → ℝ} {m : ℝ} (h : IsLeast (Set.range f) m) :
    eInf f = m := by
  obtain ⟨⟨y₀, hy₀⟩, hm⟩ := h
  refine le_antisymm (hy₀ ▸ eInf_le f y₀) ((le_eInf_iff f _).mpr fun y => ?_)
  exact EReal.coe_le_coe_iff.mpr (hm ⟨y, rfl⟩)

/-- Player 1's security level of `x`: the payoff `inf_{y ∈ A₂} u₁(x, y)` he can guarantee by
playing `x`. -/
noncomputable def securityLevel₁ (N : NormalForm (Fin 2) B) (x : B 0) : EReal :=
  eInf fun y => N.payoff 0 (prof2 x y)

/-- Player 2's security level of `y`: `inf_{x ∈ A₁} u₂(x, y)`. -/
noncomputable def securityLevel₂ (N : NormalForm (Fin 2) B) (y : B 1) : EReal :=
  eInf fun x => N.payoff 1 (prof2 x y)

/-- **Definition 21.2** (O&R, p. 21). `x*` is a *maxminimizer for player 1* if
`inf_y u₁(x*, y) ≥ inf_y u₁(x, y)` for all `x ∈ A₁` (the book's `min`, see `definition_21_2`). -/
def IsMaxminimizer₁ (N : NormalForm (Fin 2) B) (xs : B 0) : Prop :=
  ∀ x, securityLevel₁ N x ≤ securityLevel₁ N xs

/-- **Definition 21.2** (O&R, p. 21). `y*` is a *maxminimizer for player 2* if
`inf_x u₂(x, y*) ≥ inf_x u₂(x, y)` for all `y ∈ A₂`. -/
def IsMaxminimizer₂ (N : NormalForm (Fin 2) B) (ys : B 1) : Prop :=
  ∀ y, securityLevel₂ N y ≤ securityLevel₂ N ys

/-- **Definition 21.2** (O&R, p. 21), as printed. When every minimum `min_y u₁(x, y)` exists,
`x*` is a maxminimizer for player 1 iff `min_y u₁(x*, y) ≥ min_y u₁(x, y)` for all `x`; when
every `min_x u₂(x, y)` exists, `y*` is a maxminimizer for player 2 iff
`min_x u₂(x, y*) ≥ min_x u₂(x, y)` for all `y`. -/
theorem definition_21_2 (N : NormalForm (Fin 2) B) (xs : B 0) (ys : B 1)
    (h₁ : ∀ x, ∃ m, IsLeast (Set.range fun y => N.payoff 0 (prof2 x y)) m)
    (h₂ : ∀ y, ∃ m, IsLeast (Set.range fun x => N.payoff 1 (prof2 x y)) m) :
    (IsMaxminimizer₁ N xs ↔ ∀ x (m m' : ℝ),
      IsLeast (Set.range fun y => N.payoff 0 (prof2 xs y)) m →
      IsLeast (Set.range fun y => N.payoff 0 (prof2 x y)) m' → m' ≤ m) ∧
    (IsMaxminimizer₂ N ys ↔ ∀ y (m m' : ℝ),
      IsLeast (Set.range fun x => N.payoff 1 (prof2 x ys)) m →
      IsLeast (Set.range fun x => N.payoff 1 (prof2 x y)) m' → m' ≤ m) := by
  constructor
  · constructor
    · intro h x m m' hm hm'
      have := h x
      rwa [securityLevel₁, securityLevel₁, eInf_eq_of_isLeast hm, eInf_eq_of_isLeast hm',
        EReal.coe_le_coe_iff] at this
    · intro h x
      obtain ⟨m, hm⟩ := h₁ xs
      obtain ⟨m', hm'⟩ := h₁ x
      rw [securityLevel₁, securityLevel₁, eInf_eq_of_isLeast hm, eInf_eq_of_isLeast hm',
        EReal.coe_le_coe_iff]
      exact h x m m' hm hm'
  · constructor
    · intro h y m m' hm hm'
      have := h y
      rwa [securityLevel₂, securityLevel₂, eInf_eq_of_isLeast hm, eInf_eq_of_isLeast hm',
        EReal.coe_le_coe_iff] at this
    · intro h y
      obtain ⟨m, hm⟩ := h₂ ys
      obtain ⟨m', hm'⟩ := h₂ y
      rw [securityLevel₂, securityLevel₂, eInf_eq_of_isLeast hm, eInf_eq_of_isLeast hm',
        EReal.coe_le_coe_iff]
      exact h y m m' hm hm'

/-- The guarantee form implies maxminimization, with no attainment assumption: if against every
`y'` the action `x` can be pushed down to `u₁(x*, y')` or below, `x*` is a maxminimizer. -/
theorem isMaxminimizer₁_of_forall_exists_le (N : NormalForm (Fin 2) B) (xs : B 0)
    (h : ∀ x y', ∃ y, N.payoff 0 (prof2 x y) ≤ N.payoff 0 (prof2 xs y')) :
    IsMaxminimizer₁ N xs := by
  intro x
  refine (le_eInf_iff _ _).mpr fun y' => ?_
  obtain ⟨y, hy⟩ := h x y'
  exact (eInf_le _ y).trans (EReal.coe_le_coe_iff.mpr hy)

/-- When every `min_y u₁(x, y)` is attained, `x*` is a maxminimizer for player 1 iff for every
`x` and `y'` there is `y` with `u₁(x, y) ≤ u₁(x*, y')`. -/
theorem isMaxminimizer₁_iff_forall_exists_le (N : NormalForm (Fin 2) B) (xs : B 0)
    (hmin : ∀ x, ∃ y₀, ∀ y, N.payoff 0 (prof2 x y₀) ≤ N.payoff 0 (prof2 x y)) :
    IsMaxminimizer₁ N xs ↔ ∀ x y', ∃ y, N.payoff 0 (prof2 x y) ≤ N.payoff 0 (prof2 xs y') := by
  refine ⟨fun h x y' => ?_, isMaxminimizer₁_of_forall_exists_le N xs⟩
  obtain ⟨y₀, hy₀⟩ := hmin x
  refine ⟨y₀, EReal.coe_le_coe_iff.mp ?_⟩
  have hx : securityLevel₁ N x = N.payoff 0 (prof2 x y₀) :=
    eInf_eq_of_isLeast ⟨⟨y₀, rfl⟩, fun _ ⟨y, hy⟩ => hy ▸ hy₀ y⟩
  rw [← hx]
  exact (h x).trans (eInf_le _ y')

/-- An instance of Definition 21.2: in Matching Pennies (`scaledPennies 1`), every action of
player 1 is a maxminimizer, as is every action of player 2 (each guarantees `-1`). -/
theorem scaledPennies_isMaxminimizer (x : Bool) (y : Bool) :
    IsMaxminimizer₁ (scaledPennies 1) x ∧ IsMaxminimizer₂ (scaledPennies 1) y := by
  refine ⟨isMaxminimizer₁_of_forall_exists_le _ _ fun x' y' => ⟨!x', ?_⟩, fun y' => ?_⟩
  · simp only [scaledPennies, prof2_zero, prof2_one]
    cases x <;> cases x' <;> cases y' <;> norm_num
  · refine (le_eInf_iff _ _).mpr fun x' => ?_
    refine (eInf_le _ y').trans (EReal.coe_le_coe_iff.mpr ?_)
    simp only [scaledPennies, prof2_zero, prof2_one]
    cases x' <;> cases y <;> cases y' <;> norm_num

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bayesian games

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.6.1 (pp. 24-27).

* **Bayesian games** (Definition 25.1): `BayesianGame ι Ω A T` with players `ι`, states `Ω`,
  actions `A i`, types (signals) `T i`, signal functions `τᵢ : Ω → Tᵢ`, priors `pᵢ` (probability
  mass functions, possibly different across players) with `pᵢ(τᵢ⁻¹(tᵢ)) > 0` for every type, and
  preference relations on lotteries over `A × Ω` (`PMF (Profile A × Ω)`). The structure does not
  require `N`, `Ω` or `Tᵢ` to be finite: later chapters (§3.2.4, the electronic mail game of
  §5.5) use infinitely many types. `definition_25_1` gives the printed (finite) definition.
* **Posteriors** (`claim_2_6_a`): `posterior G i tᵢ` is `pᵢ` conditioned on `τᵢ⁻¹(tᵢ)` (Mathlib's
  `PMF.filter`), with the book's formula `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))`; full information gives point
  masses (`claim_2_6_b`); independent signals teach nothing about the others (`claim_2_6_c`;
  with a product measure over all players as printed, `claim_2_6_c_product`).
* **Agent form and Bayesian Nash equilibrium** (Definition 26.1): `agentForm G` is the strategic
  game `G*` with players `(i, tᵢ)` (`Σ i, T i`) and actions `Aᵢ`, in which `(i, tᵢ)` ranks profiles
  `a*` by the lottery `Lᵢ(a*, tᵢ)` (`lottery`, the image of the posterior under
  `ω ↦ ((a*(j, τⱼ(ω)))ⱼ, ω)`, with the explicit formula `lottery_apply`); a Nash equilibrium of
  `G` is a Nash equilibrium of `G*` (`BayesianGame.IsNashEquilibrium`, `definition_26_1`).
* **Expected payoffs**: `ofExpectedPayoff` (preferences represented by expected payoffs
  `uᵢ : A × Ω → ℝ`), the expected payoff of `Lᵢ(a*, tᵢ)` (`pmfExpectation_lottery`), and the
  bridge to MWG Section 8.E (`isNashEquilibrium_iff_isBNE`): with a common prior on type
  profiles `Ω = ×ᵢ Θᵢ` and `τᵢ(θ) = θᵢ`, O&R's Nash equilibria of the agent form are exactly MWG's
  Bayesian Nash equilibria (Definition 8.E.1), through MWG Proposition 8.E.1.

Departures (see `docs/corrections.md`): finiteness of `Ω` and `Tᵢ` is dropped from the structure;
the book does not require `Aᵢ ≠ ∅`, but the agent form is a strategic game in the sense of
Definition 11.1 only if every `Aᵢ` is nonempty (`agentForm_not_isStrategicGameData`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility Function
open scoped ENNReal

/-! ### Probability mass functions: images and expectations -/

/-- The image of a probability mass function under an injective map gives `f(a)` the
probability of `a`. -/
theorem pmf_map_apply_of_injective {X Y : Type*} {f : Y → X} (hf : Injective f) (p : PMF Y)
    (y : Y) : p.map f (f y) = p y := by
  classical
  rw [PMF.map_apply, tsum_eq_single y fun y' hy' => ?_]
  · simp
  · rw [ite_eq_right_iff]
    exact fun h => absurd (hf h).symm hy'

/-- The image of a probability mass function gives probability zero outside the range. -/
theorem pmf_map_apply_of_notMem_range {X Y : Type*} {f : Y → X} (p : PMF Y) {x : X}
    (hx : x ∉ Set.range f) : p.map f x = 0 := by
  classical
  rw [PMF.map_apply]
  exact ENNReal.tsum_eq_zero.mpr fun y => by
    rw [ite_eq_right_iff]
    exact fun h => absurd ⟨y, h.symm⟩ hx

/-- The expected value `∑ₓ p(x) u(x)` of `u` under a probability mass function (the sum is a
`tsum`: it is the usual expectation when it converges absolutely, e.g. for finite support). -/
noncomputable def pmfExpectation {X : Type*} (p : PMF X) (u : X → ℝ) : ℝ :=
  ∑' x, (p x).toReal * u x

/-- On a finite set, `pmfExpectation` is the expected utility of §1.4 (`expectedUtility`). -/
theorem pmfExpectation_eq_expectedUtility {X : Type*} [Fintype X] (p : PMF X) (u : X → ℝ) :
    pmfExpectation p u = expectedUtility p u :=
  tsum_fintype _

/-- The expectation of `u` under the image of `p` by an injective `f` is the expectation of
`u ∘ f` under `p`. -/
theorem pmfExpectation_map_of_injective {X Y : Type*} {f : Y → X} (hf : Injective f)
    (p : PMF Y) (u : X → ℝ) :
    pmfExpectation (p.map f) u = ∑' y, (p y).toReal * u (f y) := by
  unfold pmfExpectation
  rw [← hf.tsum_eq fun x hx => ?_]
  · simp only [pmf_map_apply_of_injective hf]
  · by_contra h
    exact hx (by simp only [pmf_map_apply_of_notMem_range p h, ENNReal.toReal_zero, zero_mul])

/-- The expectation of a constant is the constant. -/
theorem pmfExpectation_const {X : Type*} (p : PMF X) (c : ℝ) :
    pmfExpectation p (fun _ => c) = c := by
  unfold pmfExpectation
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq fun x => p.apply_ne_top x, p.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-! ### Bayesian games (§2.6.1, pp. 24-25) -/

/-- **Definition 25.1** (O&R, p. 25). A *Bayesian game* `⟨N, Ω, (Aᵢ), (Tᵢ), (τᵢ), (pᵢ), (≿ᵢ)⟩`:
players `ι`, states `Ω`, and for each player `i` a set of actions `A i`, a set of signals
(types) `T i` with a signal function `τᵢ : Ω → Tᵢ`, a prior belief `pᵢ` on `Ω` (a probability
mass function) with `pᵢ(τᵢ⁻¹(tᵢ)) > 0` for all `tᵢ ∈ Tᵢ`, and a preference relation `≿ᵢ` on
the lotteries over `A × Ω`. Finiteness of `N`, `Ω` and `Tᵢ` is not required (see
`definition_25_1` for the printed definition). -/
structure BayesianGame (ι Ω : Type*) (A T : ι → Type*) where
  /-- The signal function `τᵢ : Ω → Tᵢ` of player `i`. -/
  signal : (i : ι) → Ω → T i
  /-- The prior belief `pᵢ` of player `i` about the state. -/
  prior : ι → PMF Ω
  /-- Every type has positive prior probability: `pᵢ(τᵢ⁻¹(tᵢ)) > 0`. -/
  prior_pos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t})
  /-- The preference relation `≿ᵢ` of player `i` over lotteries on `A × Ω`. -/
  pref : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop
  /-- Each `≿ᵢ` is a preference relation. -/
  isPreference : ∀ i, IsPreference (pref i)

variable {ι Ω : Type*} {A T : ι → Type*}

/-- The data of Definition 25.1 as printed: finitely many players and states, finite type sets,
priors `pᵢ` with `pᵢ(τᵢ⁻¹(tᵢ)) > 0` (as real probabilities, `pmfProb`), and preference relations
on lotteries over `A × Ω`. -/
def IsBayesianGameData (ι Ω : Type*) (A T : ι → Type*) (signal : (i : ι) → Ω → T i)
    (prior : ι → PMF Ω) (pref : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop) : Prop :=
  Finite ι ∧ Finite Ω ∧ (∀ i, Finite (T i)) ∧
    (∀ i (t : T i), 0 < pmfProb (prior i) (signal i ⁻¹' {t})) ∧ ∀ i, IsPreference (pref i)

/-- A positive real probability is a positive probability. -/
theorem pmfProb_pos_iff {X : Type*} (p : PMF X) (s : Set X) :
    0 < pmfProb p s ↔ 0 < p.toOuterMeasure s := by
  rw [pmfProb, ENNReal.toReal_pos_iff, and_iff_left_iff_imp]
  intro _
  rw [PMF.toOuterMeasure_apply, lt_top_iff_ne_top]
  exact p.tsum_coe_indicator_ne_top s

/-- **Definition 25.1** (O&R, p. 25). Data form a Bayesian game as printed iff the players,
states and types are finite and the data are those of a `BayesianGame`. -/
theorem definition_25_1 (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (pref : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop) :
    IsBayesianGameData ι Ω A T signal prior pref ↔
      Finite ι ∧ Finite Ω ∧ (∀ i, Finite (T i)) ∧
        ∃ G : BayesianGame ι Ω A T, G.signal = signal ∧ G.prior = prior ∧ G.pref = pref := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, ⟨signal, prior, fun i t => (pmfProb_pos_iff _ _).mp (h4 i t), pref, h5⟩,
      rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, G, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3, fun i t => (pmfProb_pos_iff _ _).mpr (G.prior_pos i t), G.isPreference⟩

namespace BayesianGame

variable (G : BayesianGame ι Ω A T)

/-- The prior probability `pᵢ(τᵢ⁻¹(tᵢ))` that player `i` receives the signal `tᵢ`. -/
noncomputable def typeProb (i : ι) (t : T i) : ℝ≥0∞ :=
  (G.prior i).toOuterMeasure (G.signal i ⁻¹' {t})

theorem typeProb_ne_zero (i : ι) (t : T i) : G.typeProb i t ≠ 0 :=
  (G.prior_pos i t).ne'

theorem typeProb_ne_top (i : ι) (t : T i) : G.typeProb i t ≠ ⊤ := by
  rw [typeProb, PMF.toOuterMeasure_apply]
  exact (G.prior i).tsum_coe_indicator_ne_top _

/-- Some state in `τᵢ⁻¹(tᵢ)` has positive prior probability. -/
theorem exists_mem_support (i : ι) (t : T i) :
    ∃ ω ∈ G.signal i ⁻¹' {t}, ω ∈ (G.prior i).support := by
  have h := G.typeProb_ne_zero i t
  rw [typeProb, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at h
  obtain ⟨ω, h1, h2⟩ := h
  exact ⟨ω, h2, h1⟩

/-- Positivity makes every signal function onto: `Tᵢ` is the set of possible values of `τᵢ`. -/
theorem signal_surjective (i : ι) : Surjective (G.signal i) := fun t =>
  let ⟨ω, h, _⟩ := G.exists_mem_support i t
  ⟨ω, h⟩

include G in
/-- There is a state (a prior is a probability mass function). -/
theorem nonempty_state (i : ι) : Nonempty Ω :=
  ⟨(G.prior i).support_nonempty.some⟩

/-- **Claim** (O&R, §2.6.1, pp. 24-25). Player `i`'s *posterior belief* after the signal `tᵢ`:
the prior `pᵢ` conditioned on `τᵢ⁻¹(tᵢ)`. -/
noncomputable def posterior (i : ι) (t : T i) : PMF Ω :=
  (G.prior i).filter (G.signal i ⁻¹' {t}) (G.exists_mem_support i t)

/-- The posterior of `tᵢ` assigns `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to `ω ∈ τᵢ⁻¹(tᵢ)`. -/
theorem posterior_apply_of_eq {i : ι} {t : T i} {ω : Ω} (h : G.signal i ω = t) :
    G.posterior i t ω = G.prior i ω / G.typeProb i t := by
  rw [posterior, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
    Set.indicator_of_mem (show ω ∈ G.signal i ⁻¹' {t} from h), div_eq_mul_inv]
  rfl

/-- The posterior of `tᵢ` assigns zero to every state outside `τᵢ⁻¹(tᵢ)`. -/
theorem posterior_apply_of_ne {i : ι} {t : T i} {ω : Ω} (h : G.signal i ω ≠ t) :
    G.posterior i t ω = 0 :=
  PMF.filter_apply_eq_zero_of_notMem _ h

open Classical in
/-- The posterior assigns `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to `ω ∈ τᵢ⁻¹(tᵢ)` and zero to other states. -/
theorem posterior_apply (i : ι) (t : T i) (ω : Ω) :
    G.posterior i t ω = if G.signal i ω = t then G.prior i ω / G.typeProb i t else 0 := by
  by_cases h : G.signal i ω = t
  · simp only [h, ↓reduceIte, G.posterior_apply_of_eq h]
  · simp only [h, ↓reduceIte, G.posterior_apply_of_ne h]

open Classical in
/-- **Claim** (O&R, §2.6.1, pp. 24-25). The posterior of type `tᵢ` assigns
`pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to each `ω ∈ τᵢ⁻¹(tᵢ)` and zero to every other state; it is a probability
measure on `Ω` concentrated on `τᵢ⁻¹(tᵢ)`; and `Tᵢ` is the set of all values of `τᵢ`. -/
theorem claim_2_6_a (i : ι) (t : T i) :
    (∀ ω, G.posterior i t ω = if G.signal i ω = t then G.prior i ω / G.typeProb i t else 0) ∧
      (G.posterior i t).support ⊆ G.signal i ⁻¹' {t} ∧ ∑' ω, G.posterior i t ω = 1 ∧
      (G.posterior i t).toOuterMeasure (G.signal i ⁻¹' {t}) = 1 ∧
      Set.range (G.signal i) = Set.univ := by
  have hsupp : (G.posterior i t).support ⊆ G.signal i ⁻¹' {t} := by
    rw [posterior, PMF.support_filter]
    exact Set.inter_subset_left
  exact ⟨G.posterior_apply i t, hsupp, PMF.tsum_coe _,
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsupp,
    Set.range_eq_univ.mpr (G.signal_surjective i)⟩

/-- **Claim** (O&R, §2.6.1, p. 25). Full information: if `τᵢ` is one-to-one (e.g.
`τᵢ(ω) = ω`), the posterior of the type `τᵢ(ω)` is the point mass at `ω`. -/
theorem claim_2_6_b (i : ι) (hinj : Injective (G.signal i)) (ω : Ω) :
    G.posterior i (G.signal i ω) = PMF.pure ω := by
  have hpre : G.signal i ⁻¹' {G.signal i ω} = {ω} := Set.ext fun _ => hinj.eq_iff
  have htype : G.typeProb i (G.signal i ω) = G.prior i ω := by
    rw [typeProb, hpre, PMF.toOuterMeasure_apply_singleton]
  ext ω'
  rw [PMF.pure_apply]
  by_cases h : ω' = ω
  · subst h
    rw [G.posterior_apply_of_eq rfl, htype]
    simp only [↓reduceIte]
    rw [ENNReal.div_self (htype ▸ G.typeProb_ne_zero i _) (PMF.apply_ne_top _ _)]
  · rw [G.posterior_apply_of_ne (hinj.ne h)]
    simp only [h, ↓reduceIte]

open Classical in
/-- The independent product: `t ∼ ν` and `b ∼ ρ` independently give the state
`ω = (b, t)` (`combine b t`) of the profile space `Ω = ×ⱼ Tⱼ`. -/
theorem pmf_map_combine_apply [DecidableEq ι] {i : ι} (ρ : PMF (OthersProfile T i)) (t : T i)
    (ω : Profile T) :
    ρ.map (fun b => combine b t) ω = if ω i = t then ρ (others ω i) else 0 := by
  have hinj : Injective fun b : OthersProfile T i => combine b t := fun b b' h => by
    rw [← others_combine b t, ← others_combine b' t]
    exact congrArg (others · i) h
  by_cases h : ω i = t
  · simp only [h, ↓reduceIte]
    have hω : ω = combine (others ω i) t := by
      rw [← h, combine_others_self]
    rw [hω, pmf_map_apply_of_injective hinj, others_combine]
  · simp only [h, ↓reduceIte]
    exact pmf_map_apply_of_notMem_range ρ fun ⟨b, hb⟩ => h (hb ▸ combine_self b t)

/-- **Claim** (O&R, §2.6.1, p. 25). Independent signals: let `Ω = ×ⱼ Tⱼ` with `τᵢ(ω) = ωᵢ`, and
let `pᵢ` be the product of a distribution `ν` of `ωᵢ` and a distribution `ρ` of `ω₋ᵢ` (a product
measure over all players is of this form). Then the posterior of every type `tᵢ` is
`δ_{tᵢ} ⊗ ρ`, and its marginal on the others' signals is `ρ`, the prior marginal: player `i`
learns nothing from his signal about the other players' information. -/
theorem claim_2_6_c [DecidableEq ι] (G : BayesianGame ι (Profile T) A T) (i : ι)
    (hsig : ∀ ω, G.signal i ω = ω i) (ν : PMF (T i)) (ρ : PMF (OthersProfile T i))
    (hp : G.prior i = ν.bind fun t => ρ.map fun b => combine b t) (t : T i) :
    G.posterior i t = ρ.map (fun b => combine b t) ∧
      (G.posterior i t).map (fun ω => others ω i) = ρ ∧
      (G.prior i).map (fun ω => others ω i) = ρ := by
  have hs : G.signal i = fun ω => ω i := funext hsig
  -- the prior of a state
  have hprior : ∀ ω, G.prior i ω = ν (ω i) * ρ (others ω i) := by
    intro ω
    rw [hp, PMF.bind_apply, tsum_eq_single (ω i) fun t' ht' => ?_]
    · rw [pmf_map_combine_apply]
      simp
    · rw [pmf_map_combine_apply]
      simp [Ne.symm ht']
  -- the prior marginal of `ωᵢ` is `ν`
  have hmarg : (G.prior i).map (fun ω => ω i) = ν := by
    rw [hp, PMF.map_bind]
    have : ∀ t', (ρ.map fun b => combine b t').map (fun ω => ω i) = PMF.pure t' := by
      intro t'
      rw [PMF.map_comp]
      have hc : ((fun ω : Profile T => ω i) ∘ fun b => combine b t') = Function.const _ t' :=
        funext fun b => combine_self b t'
      rw [hc, PMF.map_const]
    simp only [this]
    exact PMF.bind_pure ν
  have htype : G.typeProb i t = ν t := by
    rw [typeProb, hs, ← PMF.toOuterMeasure_map_apply, hmarg, PMF.toOuterMeasure_apply_singleton]
  have hpost : G.posterior i t = ρ.map (fun b => combine b t) := by
    ext ω
    rw [posterior_apply, pmf_map_combine_apply, hs]
    by_cases h : ω i = t
    · simp only [h, ↓reduceIte]
      rw [hprior, htype, h, mul_comm, mul_div_assoc,
        ENNReal.div_self (htype ▸ G.typeProb_ne_zero i t) (PMF.apply_ne_top _ _), mul_one]
    · simp only [h, ↓reduceIte]
  have hothers : ∀ t', (ρ.map fun b => combine b t').map (fun ω => others ω i) = ρ := by
    intro t'
    rw [PMF.map_comp]
    have hc : ((fun ω : Profile T => others ω i) ∘ fun b => combine b t') = id :=
      funext fun b => others_combine b t'
    rw [hc, PMF.map_id]
  refine ⟨hpost, hpost ▸ hothers t, ?_⟩
  rw [hp, PMF.map_bind]
  simp only [hothers]
  exact PMF.bind_const ν ρ

open Classical in
/-- **Claim** (O&R, §2.6.1, p. 25), as printed: `Ω = ×ⱼ Tⱼ`, `τᵢ(ω) = ωᵢ`, and `pᵢ` is a product
measure over all players, `pᵢ(ω) = ∏ⱼ μⱼ(ωⱼ)` (finitely many players). Then the posterior of
every type `tᵢ` is `δ_{tᵢ} ⊗ ρ` with `ρ` the prior marginal of `ω₋ᵢ`, and the posterior marginal
on the others' signals is that prior marginal: player `i` learns nothing from his signal about
the other players' information. Obtained from `claim_2_6_c`. -/
theorem claim_2_6_c_product [DecidableEq ι] [Fintype ι] (G : BayesianGame ι (Profile T) A T)
    (i : ι) (hsig : ∀ ω, G.signal i ω = ω i) (μ : ∀ j, PMF (T j))
    (hprod : ∀ ω, G.prior i ω = ∏ j, μ j (ω j)) (t : T i) :
    G.posterior i t = ((G.prior i).map fun ω => others ω i).map (fun b => combine b t) ∧
      (G.posterior i t).map (fun ω => others ω i) =
        (G.prior i).map (fun ω => others ω i) := by
  set ρ := (G.prior i).map fun ω => others ω i with hρ
  -- the product over the players other than `i`
  have hQconst : ∀ (b : OthersProfile T i) (s s' : T i),
      ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) =
        ∏ j ∈ Finset.univ.erase i, μ j (combine b s' j) := fun b s s' =>
    Finset.prod_congr rfl fun j hj => by
      rw [combine_of_ne b s (Finset.ne_of_mem_erase hj),
        combine_of_ne b s' (Finset.ne_of_mem_erase hj)]
  have hpriorQ : ∀ (b : OthersProfile T i) (s : T i),
      G.prior i (combine b s) = μ i s * ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) := by
    intro b s
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), combine_self]
  -- the prior marginal of `ω₋ᵢ` is the product over the others
  have hρQ : ∀ (b : OthersProfile T i) (s : T i),
      ρ b = ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) := by
    intro b s
    have hinj : Injective fun s' : T i => combine b s' := fun s₁ s₂ h => by
      simpa using congrFun h i
    rw [hρ, PMF.map_apply, ← hinj.tsum_eq ?_]
    · have hsum : ∀ s', μ i s' * ∏ j ∈ Finset.univ.erase i, μ j (combine b s' j) =
          μ i s' * ∏ j ∈ Finset.univ.erase i, μ j (combine b s j) := fun s' => by
        rw [hQconst b s' s]
      simp only [others_combine, ↓reduceIte, hpriorQ]
      rw [tsum_congr hsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · intro ω hω
      have hb : b = others ω i := by
        by_contra hne
        exact hω (by simp [hne])
      exact ⟨ω i, by simp only [hb, combine_others_self]⟩
  have hp : G.prior i = (μ i).bind fun s => ρ.map fun b => combine b s := by
    ext ω
    rw [PMF.bind_apply, tsum_eq_single (ω i) fun s hs => ?_]
    · simp only [pmf_map_combine_apply, ↓reduceIte]
      rw [hρQ _ (ω i), ← hpriorQ, combine_others_self]
    · simp only [pmf_map_combine_apply, Ne.symm hs, ↓reduceIte, mul_zero]
  obtain ⟨h1, h2, -⟩ := G.claim_2_6_c i hsig (μ i) ρ hp t
  exact ⟨h1, h2⟩

/-! ### The agent form and Bayesian Nash equilibrium (§2.6.1, pp. 26-27) -/

/-- The action profile `(a*(j, τⱼ(ω)))_{j ∈ N}` played in state `ω` when each type `(j, tⱼ)`
of the agent form plays `a*(j, tⱼ)`. -/
def outcome (a : (k : Σ i, T i) → A k.1) (ω : Ω) : Profile A := fun j => a ⟨j, G.signal j ω⟩

/-- **Definition 26.1** (O&R, p. 26). The lottery `Lᵢ(a*, tᵢ)` over `A × Ω`: the image of the
posterior of type `tᵢ` under `ω ↦ ((a*(j, τⱼ(ω)))_{j ∈ N}, ω)`. -/
noncomputable def lottery (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i) :
    PMF (Profile A × Ω) :=
  (G.posterior i t).map fun ω => (G.outcome a ω, ω)

open Classical in
/-- **Definition 26.1** (O&R, p. 26). `Lᵢ(a*, tᵢ)` assigns probability `pᵢ(ω)/pᵢ(τᵢ⁻¹(tᵢ))` to
`((a*(j, τⱼ(ω)))_{j ∈ N}, ω)` if `ω ∈ τᵢ⁻¹(tᵢ)`, and zero to every other pair. -/
theorem lottery_apply (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i) (c : Profile A)
    (ω : Ω) :
    G.lottery i a t (c, ω) =
      if G.signal i ω = t ∧ c = G.outcome a ω then G.prior i ω / G.typeProb i t else 0 := by
  have hinj : Injective fun ω => (G.outcome a ω, ω) := fun ω ω' h => congrArg Prod.snd h
  by_cases hc : c = G.outcome a ω
  · subst hc
    rw [lottery, pmf_map_apply_of_injective hinj, posterior_apply]
    simp
  · have hnot : (c, ω) ∉ Set.range fun ω => (G.outcome a ω, ω) := by
      rintro ⟨ω', h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      simp only at h1 h2
      subst h2
      exact hc h1.symm
    rw [lottery, pmf_map_apply_of_notMem_range _ hnot]
    simp [hc]

/-- **Definition 26.1** (O&R, p. 26). The *agent form* `G*` of a Bayesian game: its players are
the pairs `(i, tᵢ)`, player `(i, tᵢ)` has the actions `Aᵢ`, and `a* ≿*_{(i, tᵢ)} b*` iff
`Lᵢ(a*, tᵢ) ≿ᵢ Lᵢ(b*, tᵢ)`. -/
noncomputable def agentForm : StrategicGame (Σ i, T i) fun k => A k.1 where
  pref k := consequencePref (fun a => G.lottery k.1 a k.2) (G.pref k.1)
  isPreference k := (claim_2_1_b _ (G.isPreference k.1)).1

/-- **Definition 26.1** (O&R, p. 26). A *Nash equilibrium of a Bayesian game* is a Nash
equilibrium (Definition 14.1) of its agent form `G*`. -/
def IsNashEquilibrium (a : (k : Σ i, T i) → A k.1) : Prop :=
  G.agentForm.IsNashEquilibrium a

/-- **Definition 26.1** (O&R, p. 26), unfolded: `a*` is a Nash equilibrium iff for every type
`(i, tᵢ)` and every profile `b*` that differs from `a*` only in the action of `(i, tᵢ)`,
`Lᵢ(a*, tᵢ) ≿ᵢ Lᵢ(b*, tᵢ)`. -/
theorem definition_26_1 (a : (k : Σ i, T i) → A k.1) :
    G.IsNashEquilibrium a ↔ ∀ (i : ι) (t : T i) (b : (k : Σ i, T i) → A k.1),
      (∀ k, k ≠ ⟨i, t⟩ → b k = a k) → G.pref i (G.lottery i a t) (G.lottery i b t) := by
  unfold IsNashEquilibrium StrategicGame.IsNashEquilibrium
  rw [Sigma.forall]
  simp only [others_eq_others_iff]
  rfl

open Classical in
/-- **Claim** (O&R, §2.6.1, p. 26). The agent form: the preference of player `(i, tᵢ)` compares
the lotteries `Lᵢ(·, tᵢ)`; the action profiles of `G*` are the elements of
`×_{j ∈ N} (×_{tⱼ ∈ Tⱼ} Aⱼ)`, i.e. profiles of type-contingent actions; and `Lᵢ(a*, tᵢ)` is given
by the formula of Definition 26.1. -/
theorem claim_2_6_d :
    (∀ (k : Σ i, T i) (a b : (k : Σ i, T i) → A k.1),
      G.agentForm.pref k a b ↔ G.pref k.1 (G.lottery k.1 a k.2) (G.lottery k.1 b k.2)) ∧
    Nonempty (((k : Σ i, T i) → A k.1) ≃ ((j : ι) → T j → A j)) ∧
    ∀ i (a : (k : Σ i, T i) → A k.1) (t : T i) c ω, G.lottery i a t (c, ω) =
      if G.signal i ω = t ∧ c = G.outcome a ω then G.prior i ω / G.typeProb i t else 0 :=
  ⟨fun _ _ _ => Iff.rfl, ⟨Equiv.piCurry fun j _ => A j⟩, G.lottery_apply⟩

/-- With finitely many players and types and nonempty action sets, the agent form is a strategic
game as printed in Definition 11.1. -/
theorem agentForm_isStrategicGameData [Finite ι] [∀ i, Finite (T i)] [∀ i, Nonempty (A i)] :
    IsStrategicGameData (Σ i, T i) (fun k => A k.1) G.agentForm.pref :=
  (definition_11_1 _).mpr ⟨inferInstance, fun _ => inferInstance, _, rfl⟩

/-- Definition 25.1 does not require `Aᵢ ≠ ∅`; but if some `Aᵢ` is empty, the agent form `G*`
has a player `(i, tᵢ)` with no action, so it is not a strategic game as printed in
Definition 11.1. -/
theorem agentForm_not_isStrategicGameData (i : ι) [IsEmpty (A i)] :
    ¬IsStrategicGameData (Σ i, T i) (fun k => A k.1) G.agentForm.pref := by
  rintro ⟨-, hne, -⟩
  obtain ⟨ω⟩ := G.nonempty_state i
  exact isEmptyElim (hne ⟨i, G.signal i ω⟩).some

/-! ### Expected payoffs -/

/-- The expected payoff of the lottery `Lᵢ(a*, tᵢ)`: the posterior expectation of
`u((a*(j, τⱼ(ω)))ⱼ, ω)`. -/
theorem pmfExpectation_lottery (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i)
    (u : Profile A × Ω → ℝ) :
    pmfExpectation (G.lottery i a t) u =
      ∑' ω, (G.posterior i t ω).toReal * u (G.outcome a ω, ω) :=
  pmfExpectation_map_of_injective (fun _ _ h => congrArg Prod.snd h) _ u

/-- If player `i`'s payoff depends only on his own action, `vᵢ(aᵢ)`, the expected payoff of
`Lᵢ(a*, tᵢ)` is `vᵢ(a*(i, tᵢ))`. -/
theorem pmfExpectation_lottery_own (i : ι) (v : A i → ℝ) (a : (k : Σ i, T i) → A k.1)
    (t : T i) : pmfExpectation (G.lottery i a t) (fun x => v (x.1 i)) = v (a ⟨i, t⟩) := by
  rw [pmfExpectation_lottery]
  have h : ∀ ω, (G.posterior i t ω).toReal * v (G.outcome a ω i) =
      (G.posterior i t ω).toReal * v (a ⟨i, t⟩) := by
    intro ω
    by_cases hω : G.signal i ω = t
    · simp only [outcome]
      rw [hω]
    · rw [G.posterior_apply_of_ne hω, ENNReal.toReal_zero, zero_mul, zero_mul]
  simp only [h]
  exact pmfExpectation_const _ _

end BayesianGame

/-- The Bayesian game whose preferences are represented by expected payoffs: `L ≿ᵢ L'` iff
`E_L[uᵢ] ≥ E_{L'}[uᵢ]`, for payoff functions `uᵢ : A × Ω → ℝ`. -/
noncomputable def BayesianGame.ofExpectedPayoff (signal : (i : ι) → Ω → T i)
    (prior : ι → PMF Ω) (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → Profile A × Ω → ℝ) : BayesianGame ι Ω A T where
  signal := signal
  prior := prior
  prior_pos := hpos
  pref i := UtilityPref fun p => pmfExpectation p (u i)
  isPreference _ := (claim_1_4_b _).1

/-- In a Bayesian game in which each player's payoff `vᵢ(aᵢ)` depends only on his own action,
`a*` is a Nash equilibrium iff every type `(i, tᵢ)` chooses a maximizer of `vᵢ`. -/
theorem BayesianGame.isNashEquilibrium_ofExpectedPayoff_own (signal : (i : ι) → Ω → T i)
    (prior : ι → PMF Ω) (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (v : ∀ i, A i → ℝ) (a : (k : Σ i, T i) → A k.1) :
    (ofExpectedPayoff signal prior hpos fun i x => v i (x.1 i)).IsNashEquilibrium a ↔
      ∀ i (t : T i) (x : A i), v i x ≤ v i (a ⟨i, t⟩) := by
  classical
  rw [definition_26_1]
  simp only [ofExpectedPayoff, UtilityPref]
  constructor
  · intro h i t x
    have := h i t (update a ⟨i, t⟩ x) fun k hk => update_of_ne hk _ _
    rwa [BayesianGame.pmfExpectation_lottery_own, BayesianGame.pmfExpectation_lottery_own,
      update_self] at this
  · intro h i t b _
    rw [BayesianGame.pmfExpectation_lottery_own, BayesianGame.pmfExpectation_lottery_own]
    exact h i t _

/-- A concrete Bayesian game: each player observes only his own fair coin (`Ω = ι → Bool`,
uniform common prior, `τᵢ(ω) = ωᵢ`), chooses `true` or `false`, and gets `1` from `true`. -/
noncomputable def coinGame (ι : Type*) [Fintype ι] [DecidableEq ι] :
    BayesianGame ι (ι → Bool) (fun _ => Bool) (fun _ => Bool) :=
  BayesianGame.ofExpectedPayoff (fun i ω => ω i) (fun _ => PMF.uniformOfFintype _)
    (fun i t => by
      rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff,
        PMF.support_uniformOfFintype, top_disjoint]
      intro h
      have hmem : (fun _ => t) ∈ (fun ω : ι → Bool => ω i) ⁻¹' {t} := rfl
      rw [h] at hmem
      exact hmem)
    fun i x => if x.1 i then 1 else 0

/-- An instance of Definition 26.1: in `coinGame`, the unique Nash equilibrium is that every
type of every player chooses `true`. -/
theorem coinGame_isNashEquilibrium_iff (ι : Type*) [Fintype ι] [DecidableEq ι]
    (a : (k : Σ _ : ι, Bool) → Bool) :
    (coinGame ι).IsNashEquilibrium a ↔ a = fun _ => true := by
  rw [coinGame, BayesianGame.isNashEquilibrium_ofExpectedPayoff_own _ _ _
    (fun _ (b : Bool) => if b then (1 : ℝ) else 0)]
  constructor
  · intro h
    funext k
    have := h k.1 k.2 true
    revert this
    cases a k <;> simp
  · rintro rfl i t x
    cases x <;> simp

/-! ### Bridge to MWG Section 8.E (common prior, types as states) -/

/-- Bridge to MWG Definition 8.E.1. Take finitely many players with finite type sets `Θᵢ`, the
states `Ω = ×ᵢ Θᵢ` (type profiles), signals `τᵢ(θ) = θᵢ`, a common prior `F` giving every type
positive probability, and preferences given by expected payoffs `uᵢ(a, θ)`. Then O&R's Nash
equilibria of the Bayesian game (Definition 26.1) are exactly MWG's (pure strategy) Bayesian
Nash equilibria of `[I, {Sᵢ}, {uᵢ}, Θ, F]`, the profile `a*` of the agent form being the profile
of decision rules `sᵢ(θᵢ) = a*(i, θᵢ)`. The proof goes through MWG Proposition 8.E.1. -/
theorem BayesianGame.isNashEquilibrium_iff_isBNE [Fintype ι] [DecidableEq ι] {S Θ : ι → Type*}
    [∀ i, Fintype (Θ i)] (F : PMF ((i : ι) → Θ i))
    (hpos : ∀ i (t : Θ i), 0 < F.toOuterMeasure ((fun θ => θ i) ⁻¹' {t}))
    (u : ι → ((i : ι) → S i) → ((i : ι) → Θ i) → ℝ) (a : (k : Σ i, Θ i) → S k.1) :
    (ofExpectedPayoff (A := S) (fun i θ => θ i) (fun _ => F) hpos
        fun i y => u i y.1 y.2).IsNashEquilibrium a ↔
      MWG.SimultaneousMoveGames.BayesianGame.IsBNE ⟨fun θ => (F θ).toReal, u⟩
        fun i t => a ⟨i, t⟩ := by
  classical
  set G := ofExpectedPayoff (A := S) (fun i θ => θ i) (fun _ => F) hpos
    fun i y => u i y.1 y.2 with hG
  set M : MWG.SimultaneousMoveGames.BayesianGame ι S Θ := ⟨fun θ => (F θ).toReal, u⟩ with hM
  have hprior : M.IsPrior := by
    refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
    have h1 := F.tsum_coe
    rw [tsum_fintype] at h1
    rw [hM, ← ENNReal.toReal_sum fun θ _ => F.apply_ne_top θ, h1, ENNReal.toReal_one]
  -- the probability of a type
  have htp : ∀ i (t : Θ i), (G.typeProb i t).toReal = M.typeProb i t := by
    intro i t
    rw [BayesianGame.typeProb, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum fun θ _ => by
        by_cases h : θ i = t
        · rw [Set.indicator_of_mem (show θ ∈ G.signal i ⁻¹' {t} from h)]
          exact F.apply_ne_top θ
        · rw [Set.indicator_of_notMem (show θ ∉ G.signal i ⁻¹' {t} from h)]
          exact ENNReal.zero_ne_top,
      MWG.SimultaneousMoveGames.BayesianGame.typeProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases h : θ i = t
    · rw [Set.indicator_of_mem (show θ ∈ G.signal i ⁻¹' {t} from h)]
      simp only [h, ↓reduceIte, hM, hG, ofExpectedPayoff]
    · rw [Set.indicator_of_notMem (show θ ∉ G.signal i ⁻¹' {t} from h)]
      simp only [h, ↓reduceIte, ENNReal.toReal_zero]
  -- the expected payoff of a type's lottery is MWG's conditional expected payoff (8.E.2)
  have key : ∀ i (t : Θ i) (x : S i),
      pmfExpectation (G.lottery i (update a ⟨i, t⟩ x) t) (fun y => u i y.1 y.2) =
        M.condPayoff (fun i t => a ⟨i, t⟩) i t x := by
    intro i t x
    rw [BayesianGame.pmfExpectation_lottery, tsum_fintype,
      MWG.SimultaneousMoveGames.BayesianGame.condPayoff,
      MWG.SimultaneousMoveGames.BayesianGame.typeGain, ← htp, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω i = t
    · have hout : G.outcome (update a ⟨i, t⟩ x) ω =
          update (MWG.SimultaneousMoveGames.BayesianGame.play (fun i t => a ⟨i, t⟩) ω) i x := by
        funext j
        by_cases hj : j = i
        · subst hj
          change update a ⟨j, t⟩ x ⟨j, ω j⟩ = update _ j x j
          rw [update_self]
          rw [h, update_self]
        · have hne : (⟨j, ω j⟩ : Σ i, Θ i) ≠ ⟨i, t⟩ := fun e => hj (congrArg Sigma.fst e)
          change update a ⟨i, t⟩ x ⟨j, ω j⟩ = _
          rw [update_of_ne hne, update_of_ne hj]
          rfl
      rw [G.posterior_apply_of_eq (show G.signal i ω = t from h), hout, ENNReal.toReal_div]
      simp only [h, ↓reduceIte, hM, hG, ofExpectedPayoff]
      ring
    · rw [G.posterior_apply_of_ne (show G.signal i ω ≠ t from h)]
      simp only [h, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  have hself : ∀ i (t : Θ i),
      pmfExpectation (G.lottery i a t) (fun y => u i y.1 y.2) =
        M.condPayoff (fun i t => a ⟨i, t⟩) i t (a ⟨i, t⟩) := by
    intro i t
    rw [← key, update_eq_self]
  rw [MWG.SimultaneousMoveGames.BayesianGame.proposition_8_E_1 M hprior,
    BayesianGame.IsNashEquilibrium, StrategicGame.isNashEquilibrium_iff_update, Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun t => ?_
  have hpos' : 0 < M.typeProb i t := by
    rw [← htp]
    exact ENNReal.toReal_pos (G.typeProb_ne_zero i t) (G.typeProb_ne_top i t)
  simp only [hpos', true_implies]
  refine forall_congr' fun x => ?_
  rw [← key, ← hself]
  rfl

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The two-player examples of §2.3

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.3 (pp. 15-17), with the claims
about these examples on p. 19 (§2.4), pp. 20-21 (Exercise 20.4) and pp. 23-24 (§2.5).

* **Encoding.** Players are `Fin 2` (O&R's player 1 is `0`, player 2 is `1`), and both players
  have the action set `Fin 2`, the row (column) `0` being the first row (column) printed. The
  game is the constant family `fun _ => Fin 2`, so that `A₁ = A₂` holds literally, as symmetric
  games (Exercise 20.4) require. `payoffTable u₁ u₂` is the payoff game with payoff tables
  `u₁, u₂ : α → α → ℝ` (rows are player 1's actions), and the strategic game is
  `StrategicGame.ofPayoff` of it: as the book says, the payoff functions represent the
  preferences. Actions have readable names (`BoS.bach`, `HawkDove.hawk`, ...).
* **The games** (reusable values): `bos` (Example 15.3), `coordination` (Example 16.1),
  `prisonersDilemma` (Example 16.2), `hawkDove` (Example 16.3) and `matchingPenniesGame`
  (Example 17.1; the name avoids MWG's `matchingPennies`). Their payoff games are `bosPayoff`,
  `coordinationPayoff`, `prisonersDilemmaPayoff`, `hawkDovePayoff`, `matchingPenniesPayoff`.
* **Nash equilibria.** The set of Nash equilibria is computed exactly for each game
  (`example_15_3`, `example_16_1`, `example_16_2`, `example_16_3`, `example_17_1`), together with
  the verbal claims: mutual interest in the coordination game (`claim_2_3_b`), strict dominance
  and gains from cooperation in the Prisoner's Dilemma (`example_16_2_dominance`, `claim_2_3_c`),
  the ordering of outcomes in Hawk–Dove (`example_16_3_ordering`), strict competitiveness of
  Matching Pennies (`claim_2_3_a`), the existence of games without Nash equilibrium
  (`claim_2_4_a`), `max min < min max` in Matching Pennies (`claim_2_5_j`), and the failure of
  the guarantee property of equilibrium strategies in BoS (`claim_2_5_m`).
* **Symmetric games** (Exercise 20.4): `StrategicGame.IsSymmetric` and
  `StrategicGame.IsSymmetricEquilibrium` (`claim_2_4_i`); Hawk–Dove is a finite symmetric game
  all of whose Nash equilibria are asymmetric (`exercise_20_4_2`).
* **Bridges.** The Prisoner's Dilemma of MWG Figure 8.B.1 has different payoffs but the same
  preferences (`prisonersDilemma_pref_iff_mwg`, `prisonersDilemma_isNashEquilibrium_iff_mwg`);
  MWG's Matching Pennies (Example 7.B.1) is O&R's with the players' roles exchanged (in MWG
  player 1 pays on a match: `matchingPenniesPayoff_eq_mwg`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

/-! ### Two-player payoff tables -/

/-- The two-player payoff game in which both players choose from `α` and the payoffs are given by
the tables `u₁ u₂ : α → α → ℝ`: `uᵢ x y` is player `i`'s payoff when player 1 chooses the row
`x` and player 2 the column `y` (O&R, Figure 13.1 convention, p. 13). -/
def payoffTable {α : Type*} (u₁ u₂ : α → α → ℝ) : NormalForm (Fin 2) fun _ => α where
  payoff i a := if i = 0 then u₁ (a 0) (a 1) else u₂ (a 0) (a 1)

variable {α : Type*}

@[simp] theorem payoffTable_payoff_zero (u₁ u₂ : α → α → ℝ) (x y : α) :
    (payoffTable u₁ u₂).payoff 0 (prof2 x y) = u₁ x y := rfl

@[simp] theorem payoffTable_payoff_one (u₁ u₂ : α → α → ℝ) (x y : α) :
    (payoffTable u₁ u₂).payoff 1 (prof2 x y) = u₂ x y := rfl

/-- Two-player profiles are equal iff both players' actions are. -/
theorem prof2_inj {B : Fin 2 → Type*} {x x' : B 0} {y y' : B 1} :
    prof2 x y = prof2 x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1

/-- In a payoff game `a ≻ᵢ b` iff `uᵢ(a) > uᵢ(b)`. -/
theorem StrategicGame.strict_ofPayoff_iff {ι : Type*} {A : ι → Type*} (N : NormalForm ι A)
    (i : ι) (a b : Profile A) :
    Strict ((StrategicGame.ofPayoff N).pref i) a b ↔ N.payoff i b < N.payoff i a :=
  ⟨fun h => not_le.mp h.2, fun h => ⟨h.le, not_le.mpr h⟩⟩

/-- Player 1's preference in a payoff table: `(x, y) ≿₁ (x', y')` iff `u₁(x, y) ≥ u₁(x', y')`. -/
theorem pref_payoffTable_zero (u₁ u₂ : α → α → ℝ) (x y x' y' : α) :
    (StrategicGame.ofPayoff (payoffTable u₁ u₂)).pref 0 (prof2 x y) (prof2 x' y') ↔
      u₁ x' y' ≤ u₁ x y :=
  Iff.rfl

/-- Player 2's preference in a payoff table: `(x, y) ≿₂ (x', y')` iff `u₂(x, y) ≥ u₂(x', y')`. -/
theorem pref_payoffTable_one (u₁ u₂ : α → α → ℝ) (x y x' y' : α) :
    (StrategicGame.ofPayoff (payoffTable u₁ u₂)).pref 1 (prof2 x y) (prof2 x' y') ↔
      u₂ x' y' ≤ u₂ x y :=
  Iff.rfl

/-- Nash equilibrium in a payoff table: `(x, y)` is a Nash equilibrium iff `x` maximises
`u₁(·, y)` and `y` maximises `u₂(x, ·)`. -/
theorem isNashEquilibrium_payoffTable_iff (u₁ u₂ : α → α → ℝ) (x y : α) :
    (StrategicGame.ofPayoff (payoffTable u₁ u₂)).IsNashEquilibrium (prof2 x y) ↔
      (∀ x', u₁ x' y ≤ u₁ x y) ∧ ∀ y', u₂ x y' ≤ u₂ x y := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  rfl

/-! ### Example 15.3: Bach or Stravinsky? (BoS) -/

/-- The action Bach (row and column `0` of Figure 16.1). -/
abbrev BoS.bach : Fin 2 := 0

/-- The action Stravinsky (row and column `1` of Figure 16.1). -/
abbrev BoS.stravinsky : Fin 2 := 1

/-- Player 1's payoffs in BoS (Figure 16.1): `(B, B) ↦ 2`, `(S, S) ↦ 1`, otherwise `0`. -/
def bosU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 1]]

/-- Player 2's payoffs in BoS (Figure 16.1): `(B, B) ↦ 1`, `(S, S) ↦ 2`, otherwise `0`. -/
def bosU₂ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 2]]

/-- BoS as a payoff game (Figure 16.1, O&R, p. 16). -/
def bosPayoff : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable bosU₁ bosU₂

/-- **Example 15.3** (O&R, p. 15). The game BoS: the preferences are those represented by the
payoffs of Figure 16.1. -/
def bos : StrategicGame (Fin 2) fun _ => Fin 2 := StrategicGame.ofPayoff bosPayoff

/-- **Example 15.3** (O&R, p. 15). BoS has exactly two Nash equilibria, `(Bach, Bach)` and
`(Stravinsky, Stravinsky)`. -/
theorem example_15_3 :
    {a | bos.IsNashEquilibrium a} =
      {prof2 BoS.bach BoS.bach, prof2 BoS.stravinsky BoS.stravinsky} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, prof2_inj, bos,
    bosPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [bosU₁, bosU₂]

/-- **Example 15.3** (O&R, p. 15). The story of BoS: the players' main concern is to go out
together (each strictly prefers either coordinated outcome to either uncoordinated one), but
player 1 prefers Bach and player 2 prefers Stravinsky. -/
theorem example_15_3_preferences :
    (∀ i (x y : Fin 2), x ≠ y → Strict (bos.pref i) (prof2 BoS.bach BoS.bach) (prof2 x y) ∧
      Strict (bos.pref i) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 x y)) ∧
    Strict (bos.pref 0) (prof2 BoS.bach BoS.bach) (prof2 BoS.stravinsky BoS.stravinsky) ∧
    Strict (bos.pref 1) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 BoS.bach BoS.bach) := by
  simp only [bos, bosPayoff, StrategicGame.strict_ofPayoff_iff]
  refine ⟨fun i x y hxy => ?_, by norm_num [bosU₁], by norm_num [bosU₂]⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all [bosU₁, bosU₂]

/-! ### Example 16.1: a coordination game -/

/-- The action Mozart (row and column `0` of Figure 16.2). -/
abbrev Coord.mozart : Fin 2 := 0

/-- The action Mahler (row and column `1` of Figure 16.2). -/
abbrev Coord.mahler : Fin 2 := 1

/-- The (common) payoffs of the coordination game (Figure 16.2): `(Mo, Mo) ↦ 2`,
`(Ma, Ma) ↦ 1`, otherwise `0`. -/
def coordinationU : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 1]]

/-- The coordination game as a payoff game (Figure 16.2, O&R, p. 16): both players get
`coordinationU`. -/
def coordinationPayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable coordinationU coordinationU

/-- **Example 16.1** (O&R, p. 16). The coordination game of Figure 16.2. -/
def coordination : StrategicGame (Fin 2) fun _ => Fin 2 :=
  StrategicGame.ofPayoff coordinationPayoff

/-- **Example 16.1** (O&R, p. 16). Like BoS, the coordination game has exactly two Nash
equilibria, `(Mozart, Mozart)` and `(Mahler, Mahler)`. -/
theorem example_16_1 :
    {a | coordination.IsNashEquilibrium a} =
      {prof2 Coord.mozart Coord.mozart, prof2 Coord.mahler Coord.mahler} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, prof2_inj,
    coordination, coordinationPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [coordinationU]

/-- **Claim** (O&R, §2.3, p. 16). In the coordination game the players have a mutual interest in
reaching `(Mozart, Mozart)`: it is each player's most preferred outcome, and both players
strictly prefer it to the other equilibrium `(Mahler, Mahler)`, which is nevertheless a Nash
equilibrium. -/
theorem claim_2_3_b :
    (∀ i b, coordination.pref i (prof2 Coord.mozart Coord.mozart) b) ∧
      (∀ i, Strict (coordination.pref i) (prof2 Coord.mozart Coord.mozart)
        (prof2 Coord.mahler Coord.mahler)) ∧
      coordination.IsNashEquilibrium (prof2 Coord.mahler Coord.mahler) := by
  refine ⟨fun i b => ?_, fun i => ?_, ?_⟩
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
    fin_cases i
    · simp only [Fin.zero_eta, coordination, coordinationPayoff, pref_payoffTable_zero]
      fin_cases x <;> fin_cases y <;> norm_num [coordinationU]
    · simp only [Fin.mk_one, coordination, coordinationPayoff, pref_payoffTable_one]
      fin_cases x <;> fin_cases y <;> norm_num [coordinationU]
  · simp only [coordination, StrategicGame.strict_ofPayoff_iff]
    fin_cases i <;> norm_num [coordinationPayoff, coordinationU]
  · have h := example_16_1
    rw [Set.ext_iff] at h
    exact (h _).mpr (Or.inr rfl)

/-! ### Example 16.2: the Prisoner's Dilemma -/

/-- The action Don't Confess (row and column `0` of Figure 17.1). -/
abbrev PD.dontConfess : Fin 2 := 0

/-- The action Confess (row and column `1` of Figure 17.1). -/
abbrev PD.confess : Fin 2 := 1

/-- Player 1's payoffs in the Prisoner's Dilemma (Figure 17.1): `(D, D) ↦ 3`, `(D, C) ↦ 0`,
`(C, D) ↦ 4`, `(C, C) ↦ 1`. -/
def prisonersDilemmaU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![4, 1]]

/-- Player 2's payoffs in the Prisoner's Dilemma (Figure 17.1): `(D, D) ↦ 3`, `(D, C) ↦ 4`,
`(C, D) ↦ 0`, `(C, C) ↦ 1`. -/
def prisonersDilemmaU₂ : Fin 2 → Fin 2 → ℝ := ![![3, 4], ![0, 1]]

/-- The Prisoner's Dilemma as a payoff game (Figure 17.1, O&R, p. 17). -/
def prisonersDilemmaPayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable prisonersDilemmaU₁ prisonersDilemmaU₂

/-- **Example 16.2** (O&R, p. 16). The Prisoner's Dilemma of Figure 17.1. -/
def prisonersDilemma : StrategicGame (Fin 2) fun _ => Fin 2 :=
  StrategicGame.ofPayoff prisonersDilemmaPayoff

/-- The prison sentences (in years) of the story of Example 16.2: both confess, three years each;
only one confesses, he is freed and the other gets four years; neither confesses, one year
each. Entry `x y` is the sentence of player 1 when player 1 plays `x` and player 2 plays `y`. -/
def prisonersDilemmaYears : Fin 2 → Fin 2 → ℝ := ![![1, 4], ![0, 3]]

/-- **Example 16.2** (O&R, p. 16). The payoffs of Figure 17.1 are "a convenient payoff
representation" of the story: each prisoner prefers fewer years in prison, so the game is the
one in which each player's payoff is minus his sentence. -/
theorem example_16_2_story :
    prisonersDilemma = StrategicGame.ofPayoff (payoffTable (fun x y => -prisonersDilemmaYears x y)
      (fun x y => -prisonersDilemmaYears y x)) := by
  ext i a b
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  obtain ⟨x', y', rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
  fin_cases i
  · simp only [Fin.zero_eta, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_zero]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₁, prisonersDilemmaYears]
  · simp only [Fin.mk_one, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_one]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₂, prisonersDilemmaYears]

/-- **Example 16.2** (O&R, p. 16). "Whatever one player does, the other prefers Confess to
Don't Confess": Confess strictly dominates Don't Confess for each player. -/
theorem example_16_2_dominance :
    (∀ y, Strict (prisonersDilemma.pref 0) (prof2 PD.confess y) (prof2 PD.dontConfess y)) ∧
      ∀ x, Strict (prisonersDilemma.pref 1) (prof2 x PD.confess) (prof2 x PD.dontConfess) := by
  simp only [prisonersDilemma, StrategicGame.strict_ofPayoff_iff, prisonersDilemmaPayoff,
    payoffTable_payoff_zero, payoffTable_payoff_one]
  refine ⟨fun y => ?_, fun x => ?_⟩
  · fin_cases y <;> norm_num [prisonersDilemmaU₁]
  · fin_cases x <;> norm_num [prisonersDilemmaU₂]

/-- **Example 16.2** (O&R, p. 16). The Prisoner's Dilemma has a unique Nash equilibrium,
`(Confess, Confess)`. -/
theorem example_16_2 :
    {a | prisonersDilemma.IsNashEquilibrium a} = {prof2 PD.confess PD.confess} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, prof2_inj, prisonersDilemma,
    prisonersDilemmaPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [prisonersDilemmaU₁, prisonersDilemmaU₂]

/-- **Claim** (O&R, §2.3, p. 16). There are gains from cooperation: both players strictly prefer
`(Don't Confess, Don't Confess)` to the equilibrium `(Confess, Confess)`, so the unique Nash
equilibrium is Pareto dominated. -/
theorem claim_2_3_c :
    ∀ i, Strict (prisonersDilemma.pref i) (prof2 PD.dontConfess PD.dontConfess)
      (prof2 PD.confess PD.confess) := by
  intro i
  simp only [prisonersDilemma, StrategicGame.strict_ofPayoff_iff]
  fin_cases i <;> norm_num [prisonersDilemmaPayoff, prisonersDilemmaU₁, prisonersDilemmaU₂]

open MWG.SimultaneousMoveGames in
/-- Bridge to MWG Figure 8.B.1. MWG's Prisoner's Dilemma has different payoffs (`-2, -10, -1, -5`
for player 1) but, with the same labelling (`0` = don't confess, `1` = confess), it represents
the same preferences as O&R's Figure 17.1. -/
theorem prisonersDilemma_pref_iff_mwg (i : Fin 2) (x y x' y' : Fin 2) :
    prisonersDilemma.pref i (prof2 x y) (prof2 x' y') ↔
      (bimatrix pdU₁ pdU₂).payoff i (pp x' y') ≤ (bimatrix pdU₁ pdU₂).payoff i (pp x y) := by
  fin_cases i
  · simp only [Fin.zero_eta, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_zero,
      bimatrix_payoff_zero, pp_zero, pp_one]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₁, pdU₁]
  · simp only [Fin.mk_one, prisonersDilemma, prisonersDilemmaPayoff, pref_payoffTable_one,
      bimatrix_payoff_one, pp_zero, pp_one]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      norm_num [prisonersDilemmaU₂, pdU₂]

open MWG.SimultaneousMoveGames in
/-- Bridge to MWG Figure 8.B.1: O&R's and MWG's Prisoner's Dilemmas have the same Nash
equilibria (MWG Definition 8.D.1); in particular `figure_8_B_1_dilemma` is the MWG counterpart
of `example_16_2`. -/
theorem prisonersDilemma_isNashEquilibrium_iff_mwg (x y : Fin 2) :
    prisonersDilemma.IsNashEquilibrium (prof2 x y) ↔
      IsNashEquilibrium (bimatrix pdU₁ pdU₂) (pp x y) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff, bimatrix_isNash_iff]
  simp only [prisonersDilemma_pref_iff_mwg, bimatrix_payoff_zero, bimatrix_payoff_one, pp_zero,
    pp_one]

/-! ### Example 16.3: Hawk–Dove -/

/-- The action Dove (row and column `0` of Figure 17.2). -/
abbrev HD.dove : Fin 2 := 0

/-- The action Hawk (row and column `1` of Figure 17.2). -/
abbrev HD.hawk : Fin 2 := 1

/-- Player 1's payoffs in Hawk–Dove (Figure 17.2): `(D, D) ↦ 3`, `(D, H) ↦ 1`, `(H, D) ↦ 4`,
`(H, H) ↦ 0`. -/
def hawkDoveU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![4, 0]]

/-- Player 2's payoffs in Hawk–Dove (Figure 17.2): `(D, D) ↦ 3`, `(D, H) ↦ 4`, `(H, D) ↦ 1`,
`(H, H) ↦ 0`. -/
def hawkDoveU₂ : Fin 2 → Fin 2 → ℝ := ![![3, 4], ![1, 0]]

/-- Hawk–Dove as a payoff game (Figure 17.2, O&R, p. 17). -/
def hawkDovePayoff : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable hawkDoveU₁ hawkDoveU₂

/-- **Example 16.3** (O&R, p. 16). The game Hawk–Dove of Figure 17.2. -/
def hawkDove : StrategicGame (Fin 2) fun _ => Fin 2 := StrategicGame.ofPayoff hawkDovePayoff

/-- **Example 16.3** (O&R, p. 17). Hawk–Dove has exactly two Nash equilibria,
`(Dove, Hawk)` and `(Hawk, Dove)`. -/
theorem example_16_3 :
    {a | hawkDove.IsNashEquilibrium a} = {prof2 HD.dove HD.hawk, prof2 HD.hawk HD.dove} := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, prof2_inj, hawkDove,
    hawkDovePayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [hawkDoveU₁, hawkDoveU₂]

/-- **Example 16.3** (O&R, pp. 16-17). The payoffs of Figure 17.2 capture the verbal
description: each animal's best outcome is that in which it is a hawk and the other a dove, the
worst is that in which both are hawks, and each prefers to be hawkish if its opponent is dovish
and dovish if its opponent is hawkish. -/
theorem example_16_3_ordering :
    (∀ b, b ≠ prof2 HD.hawk HD.dove → Strict (hawkDove.pref 0) (prof2 HD.hawk HD.dove) b) ∧
    (∀ b, b ≠ prof2 HD.dove HD.hawk → Strict (hawkDove.pref 1) (prof2 HD.dove HD.hawk) b) ∧
    (∀ i b, b ≠ prof2 HD.hawk HD.hawk → Strict (hawkDove.pref i) b (prof2 HD.hawk HD.hawk)) ∧
    Strict (hawkDove.pref 0) (prof2 HD.hawk HD.dove) (prof2 HD.dove HD.dove) ∧
    Strict (hawkDove.pref 0) (prof2 HD.dove HD.hawk) (prof2 HD.hawk HD.hawk) ∧
    Strict (hawkDove.pref 1) (prof2 HD.dove HD.hawk) (prof2 HD.dove HD.dove) ∧
    Strict (hawkDove.pref 1) (prof2 HD.hawk HD.dove) (prof2 HD.hawk HD.hawk) := by
  simp only [hawkDove, StrategicGame.strict_ofPayoff_iff, hawkDovePayoff]
  refine ⟨fun b hb => ?_, fun b hb => ?_, Fin.forall_fin_two.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩,
    by norm_num [hawkDoveU₁], by norm_num [hawkDoveU₁], by norm_num [hawkDoveU₂],
    by norm_num [hawkDoveU₂]⟩ <;>
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, b = prof2 x y := ⟨b 0, b 1, eq_prof2 b⟩
    rw [Ne, prof2_inj] at hb
    simp only [payoffTable_payoff_zero, payoffTable_payoff_one]
    revert hb
    fin_cases x <;> fin_cases y <;> norm_num [hawkDoveU₁, hawkDoveU₂]

/-! ### Example 17.1: Matching Pennies -/

/-- The action Head (row and column `0` of Figure 17.3). -/
abbrev MP.head : Fin 2 := 0

/-- The action Tail (row and column `1` of Figure 17.3). -/
abbrev MP.tail : Fin 2 := 1

/-- Player 1's payoffs in Matching Pennies (Figure 17.3): the dollars she receives, `1` if the
choices are the same and `-1` if they differ. -/
def matchingPenniesU₁ : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]

/-- Player 2's payoffs in Matching Pennies (Figure 17.3): `-1` if the choices are the same and
`1` if they differ. -/
def matchingPenniesU₂ : Fin 2 → Fin 2 → ℝ := ![![-1, 1], ![1, -1]]

/-- Matching Pennies as a payoff game (Figure 17.3, O&R, p. 17). -/
def matchingPenniesPayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable matchingPenniesU₁ matchingPenniesU₂

/-- **Example 17.1** (O&R, p. 17). The game Matching Pennies of Figure 17.3 (named so as not to
clash with MWG's `matchingPennies`). -/
def matchingPenniesGame : StrategicGame (Fin 2) fun _ => Fin 2 :=
  StrategicGame.ofPayoff matchingPenniesPayoff

/-- Player 1's payoff in Matching Pennies is `1` on a match and `-1` otherwise, player 2's is its
negative: each person cares only about the money he receives (O&R, Example 17.1, p. 17). -/
theorem matchingPenniesPayoff_apply (x y : Fin 2) :
    matchingPenniesPayoff.payoff 0 (prof2 x y) = (if x = y then 1 else -1) ∧
      matchingPenniesPayoff.payoff 1 (prof2 x y) = -matchingPenniesPayoff.payoff 0 (prof2 x y) := by
  simp only [matchingPenniesPayoff, payoffTable_payoff_zero, payoffTable_payoff_one]
  fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁, matchingPenniesU₂]

/-- **Example 17.1** (O&R, p. 17). Matching Pennies has no Nash equilibrium. -/
theorem example_17_1 : {a | matchingPenniesGame.IsNashEquilibrium a} = ∅ := by
  ext a
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, matchingPenniesGame,
    matchingPenniesPayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
  fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁, matchingPenniesU₂]

/-- **Claim** (O&R, §2.3, p. 17). Matching Pennies, in which the interests of the players are
diametrically opposed, is strictly competitive (Definition 21.1): its payoffs sum to zero. -/
theorem claim_2_3_a : matchingPenniesGame.IsStrictlyCompetitive := by
  refine ofPayoff_isStrictlyCompetitive _ fun a => ?_
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  exact (matchingPenniesPayoff_apply x y).2

/-- Bridge to MWG Example 7.B.1. MWG's Matching Pennies (`matchingPennies`, same action labels:
`0` = heads) has the players' roles exchanged: there player 1 pays on a match. O&R's player 1
gets what MWG's player 2 gets, and vice versa. -/
theorem matchingPenniesPayoff_eq_mwg (a : Profile fun _ : Fin 2 => Fin 2) :
    matchingPenniesPayoff.payoff 0 a = matchingPennies.payoff 1 a ∧
      matchingPenniesPayoff.payoff 1 a = matchingPennies.payoff 0 a := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
  simp only [matchingPenniesPayoff, payoffTable_payoff_zero, payoffTable_payoff_one,
    matchingPennies, mpPay, prof2_zero, prof2_one]
  fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁, matchingPenniesU₂]

/-- **Claim** (O&R, §2.4, p. 19). Not every strategic game has a Nash equilibrium: Matching
Pennies is a finite strategic game (Definition 11.1) with none. -/
theorem claim_2_4_a :
    ∃ G : StrategicGame (Fin 2) fun _ => Fin 2,
      IsStrategicGameData (Fin 2) (fun _ => Fin 2) G.pref ∧ IsFiniteGame (fun _ : Fin 2 => Fin 2) ∧
      ∀ a, ¬G.IsNashEquilibrium a := by
  refine ⟨matchingPenniesGame, (definition_11_1 _).mpr ⟨inferInstance, fun _ => ⟨0⟩, _, rfl⟩,
    fun _ => inferInstance, fun a ha => ?_⟩
  have h : a ∈ {a | matchingPenniesGame.IsNashEquilibrium a} := ha
  rw [example_17_1] at h
  exact h

/-- **Claim** (O&R, §2.5, p. 23). In Matching Pennies `max_x min_y u₁(x, y) = -1` and
`min_y max_x u₁(x, y) = 1`, so `max_x min_y u₁ < min_y max_x u₁`: every `min_y u₁(x, y)` is `-1`
and every `max_x u₁(x, y)` is `1` (both attained), stated also with player 1's security levels
and suprema/infima in `EReal`. -/
theorem claim_2_5_j :
    (∀ x, IsLeast (Set.range fun y => matchingPenniesPayoff.payoff 0 (prof2 x y)) (-1)) ∧
    (∀ y, IsGreatest (Set.range fun x => matchingPenniesPayoff.payoff 0 (prof2 x y)) 1) ∧
    (⨆ x, securityLevel₁ matchingPenniesPayoff x) = ((-1 : ℝ) : EReal) ∧
    (⨅ y, ⨆ x, (matchingPenniesPayoff.payoff 0 (prof2 x y) : EReal)) = ((1 : ℝ) : EReal) ∧
    ((-1 : ℝ) : EReal) < ((1 : ℝ) : EReal) := by
  have hL : ∀ x, IsLeast (Set.range fun y => matchingPenniesPayoff.payoff 0 (prof2 x y)) (-1) := by
    intro x
    simp only [matchingPenniesPayoff, payoffTable_payoff_zero]
    refine ⟨?_, ?_⟩
    · fin_cases x
      · exact ⟨1, by norm_num [matchingPenniesU₁]⟩
      · exact ⟨0, by norm_num [matchingPenniesU₁]⟩
    · rintro _ ⟨y, rfl⟩
      fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁]
  have hG : ∀ y, IsGreatest (Set.range fun x => matchingPenniesPayoff.payoff 0 (prof2 x y)) 1 := by
    intro y
    simp only [matchingPenniesPayoff, payoffTable_payoff_zero]
    refine ⟨⟨y, ?_⟩, ?_⟩
    · fin_cases y <;> norm_num [matchingPenniesU₁]
    · rintro _ ⟨x, rfl⟩
      fin_cases x <;> fin_cases y <;> norm_num [matchingPenniesU₁]
  have hS : ∀ x, securityLevel₁ matchingPenniesPayoff x = ((-1 : ℝ) : EReal) :=
    fun x => eInf_eq_of_isLeast (hL x)
  have hM : ∀ y, (⨆ x, (matchingPenniesPayoff.payoff 0 (prof2 x y) : EReal)) = ((1 : ℝ) : EReal) :=
    by
    intro y
    obtain ⟨⟨x₀, hx₀⟩, hub⟩ := hG y
    refine le_antisymm (iSup_le fun x => EReal.coe_le_coe_iff.mpr (hub ⟨x, rfl⟩)) ?_
    exact le_iSup_of_le x₀ (EReal.coe_le_coe_iff.mpr hx₀.ge)
  refine ⟨hL, hG, ?_, ?_, EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
  · simp only [hS, iSup_const]
  · simp only [hM, iInf_const]

/-- **Claim** (O&R, §2.5, p. 24). In a game that is not strictly competitive an equilibrium
strategy need not guarantee the equilibrium payoff. BoS is not strictly competitive; at each of
its equilibria, each player is strictly worse off if the other player changes action, so neither
player's equilibrium strategy guarantees his equilibrium payoff. In payoffs: player 1's security
level of Bach is `0`, below her payoff `2` at `(Bach, Bach)`. -/
theorem claim_2_5_m :
    ¬bos.IsStrictlyCompetitive ∧
    bos.IsNashEquilibrium (prof2 BoS.bach BoS.bach) ∧
    Strict (bos.pref 0) (prof2 BoS.bach BoS.bach) (prof2 BoS.bach BoS.stravinsky) ∧
    Strict (bos.pref 1) (prof2 BoS.bach BoS.bach) (prof2 BoS.stravinsky BoS.bach) ∧
    bos.IsNashEquilibrium (prof2 BoS.stravinsky BoS.stravinsky) ∧
    Strict (bos.pref 0) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 BoS.stravinsky BoS.bach) ∧
    Strict (bos.pref 1) (prof2 BoS.stravinsky BoS.stravinsky) (prof2 BoS.bach BoS.stravinsky) ∧
    securityLevel₁ bosPayoff BoS.bach = ((0 : ℝ) : EReal) ∧
    bosPayoff.payoff 0 (prof2 BoS.bach BoS.bach) = 2 := by
  have hNE := example_15_3
  rw [Set.ext_iff] at hNE
  have hL : IsLeast (Set.range fun y => bosPayoff.payoff 0 (prof2 BoS.bach y)) 0 := by
    simp only [bosPayoff, payoffTable_payoff_zero]
    refine ⟨⟨1, by norm_num [bosU₁]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    fin_cases y <;> norm_num [bosU₁]
  refine ⟨fun h => ?_, (hNE _).mpr (Or.inl rfl), ?_, ?_, (hNE _).mpr (Or.inr rfl), ?_, ?_,
    eInf_eq_of_isLeast hL, by norm_num [bosPayoff, bosU₁]⟩
  · have := (h (prof2 BoS.bach BoS.bach) (prof2 BoS.bach BoS.stravinsky)).mp
      (by norm_num [bos, bosPayoff, pref_payoffTable_zero, bosU₁])
    norm_num [bos, bosPayoff, pref_payoffTable_one, bosU₂] at this
  all_goals
    simp only [bos, StrategicGame.strict_ofPayoff_iff, bosPayoff, payoffTable_payoff_zero,
      payoffTable_payoff_one]
    norm_num [bosU₁, bosU₂]

/-! ### Symmetric games (Exercise 20.4, pp. 20-21) -/

/-- **Claim** (O&R, Exercise 20.4, p. 20). A two-player game is *symmetric* if `A₁ = A₂` (the
game has the constant action family `fun _ => α`) and `(a₁, a₂) ≿₁ (b₁, b₂)` iff
`(a₂, a₁) ≿₂ (b₂, b₁)` for all `a, b ∈ A`. -/
def StrategicGame.IsSymmetric (G : StrategicGame (Fin 2) fun _ => α) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : α, G.pref 0 (prof2 a₁ a₂) (prof2 b₁ b₂) ↔ G.pref 1 (prof2 a₂ a₁) (prof2 b₂ b₁)

/-- **Claim** (O&R, Exercise 20.4, p. 21). A *symmetric equilibrium* of a two-player game with
`A₁ = A₂` is a Nash equilibrium `(a*, a*)` in which both players choose the same action. -/
def StrategicGame.IsSymmetricEquilibrium (G : StrategicGame (Fin 2) fun _ => α)
    (a : Profile fun _ : Fin 2 => α) : Prop :=
  G.IsNashEquilibrium a ∧ a 0 = a 1

/-- **Claim** (O&R, §2.4, Exercise 20.4, pp. 20-21). Symmetric games and symmetric equilibria:
in profile form, `G` is symmetric iff `a ≿₁ b ⟺ (a₂, a₁) ≿₂ (b₂, b₁)` for all profiles, and a
symmetric equilibrium is a Nash equilibrium of the form `(a*, a*)`. -/
theorem claim_2_4_i (G : StrategicGame (Fin 2) fun _ => α) :
    (G.IsSymmetric ↔
      ∀ a b : Profile fun _ : Fin 2 => α,
        G.pref 0 a b ↔ G.pref 1 (prof2 (a 1) (a 0)) (prof2 (b 1) (b 0))) ∧
    ∀ a, G.IsSymmetricEquilibrium a ↔ ∃ x, a = prof2 x x ∧ G.IsNashEquilibrium (prof2 x x) := by
  refine ⟨⟨fun h a b => ?_, fun h a₁ a₂ b₁ b₂ => h (prof2 a₁ a₂) (prof2 b₁ b₂)⟩, fun a => ?_⟩
  · conv_lhs => rw [eq_prof2 a, eq_prof2 b]
    exact h _ _ _ _
  · constructor
    · rintro ⟨hN, h01⟩
      have ha : a = prof2 (a 0) (a 0) := by
        conv_lhs => rw [eq_prof2 a]
        rw [h01]
      exact ⟨a 0, ha, by rw [← ha]; exact hN⟩
    · rintro ⟨x, rfl, hN⟩
      exact ⟨hN, rfl⟩

/-- A payoff table with `u₂(x, y) = u₁(y, x)` defines a symmetric game. -/
theorem isSymmetric_ofPayoff_payoffTable (u : α → α → ℝ) :
    (StrategicGame.ofPayoff (payoffTable u fun x y => u y x)).IsSymmetric :=
  fun _ _ _ _ => Iff.rfl

/-- In a symmetric game, if `(x, y)` is a Nash equilibrium so is `(y, x)`. -/
theorem StrategicGame.IsSymmetric.isNashEquilibrium_swap {G : StrategicGame (Fin 2) fun _ => α}
    (hG : G.IsSymmetric) {x y : α} (h : G.IsNashEquilibrium (prof2 x y)) :
    G.IsNashEquilibrium (prof2 y x) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff] at h ⊢
  exact ⟨fun x' => (hG y x x' x).mpr (h.2 x'), fun y' => (hG x y y' y).mp (h.1 y')⟩

/-- Player 2's Hawk–Dove payoffs are player 1's with the roles exchanged. -/
theorem hawkDoveU₂_eq : hawkDoveU₂ = fun x y => hawkDoveU₁ y x := by
  funext x y
  fin_cases x <;> fin_cases y <;> rfl

/-- Hawk–Dove is a symmetric game. -/
theorem hawkDove_isSymmetric : hawkDove.IsSymmetric := by
  rw [hawkDove, hawkDovePayoff, hawkDoveU₂_eq]
  exact isSymmetric_ofPayoff_payoffTable _

/-- Matching Pennies is not symmetric (a discriminating instance for
`StrategicGame.IsSymmetric`). -/
theorem matchingPenniesGame_not_isSymmetric : ¬matchingPenniesGame.IsSymmetric := by
  intro h
  have := (h MP.head MP.head MP.head MP.tail).mp
    (by norm_num [matchingPenniesGame, matchingPenniesPayoff, pref_payoffTable_zero,
      matchingPenniesU₁])
  norm_num [matchingPenniesGame, matchingPenniesPayoff, pref_payoffTable_one,
    matchingPenniesU₂] at this

/-- **Exercise 20.4** (O&R, p. 21), second part, for Hawk–Dove: it is a finite symmetric game
that has Nash equilibria, all of them asymmetric. -/
theorem exercise_20_4_2_hawkDove :
    IsFiniteGame (fun _ : Fin 2 => Fin 2) ∧ hawkDove.IsSymmetric ∧
      (∃ a, hawkDove.IsNashEquilibrium a) ∧ ∀ a, ¬hawkDove.IsSymmetricEquilibrium a := by
  have hNE := example_16_3
  rw [Set.ext_iff] at hNE
  refine ⟨fun _ => inferInstance, hawkDove_isSymmetric, ⟨_, (hNE _).mpr (Or.inl rfl)⟩, ?_⟩
  rintro a ⟨ha, h01⟩
  rcases (hNE a).mp ha with rfl | rfl <;> simp at h01

/-- **Exercise 20.4** (O&R, p. 21), second part: there is a finite symmetric game that has a
Nash equilibrium but only asymmetric ones (Hawk–Dove, Example 16.3). -/
theorem exercise_20_4_2 :
    ∃ G : StrategicGame (Fin 2) fun _ => Fin 2,
      IsStrategicGameData (Fin 2) (fun _ => Fin 2) G.pref ∧ IsFiniteGame (fun _ : Fin 2 => Fin 2) ∧
      G.IsSymmetric ∧ (∃ a, G.IsNashEquilibrium a) ∧
      ∀ a, G.IsNashEquilibrium a → ¬G.IsSymmetricEquilibrium a := by
  obtain ⟨hfin, hsym, hex, hasym⟩ := exercise_20_4_2_hawkDove
  exact ⟨hawkDove, (definition_11_1 _).mpr ⟨inferInstance, fun _ => ⟨0⟩, _, rfl⟩, hfin, hsym,
    hex, fun a _ => hasym a⟩

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Auctions and the war of attrition

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.3 (p. 18): Example 18.1,
Exercises 18.2 and 18.3, Example 18.4 and Exercise 18.5.

* **Sealed-bid auctions** (Example 18.1). Players are `Fin n` (O&R's player `k` is `k - 1`),
  bids are nonnegative reals (`NNReal`), valuations satisfy `v₁ > v₂ > ⋯ > vₙ > 0`
  (`IsAuctionValuation`, with the instance `isAuctionValuation_example`). The winner is the
  player with the lowest index among the highest bidders (`IsWinner`, for bids in any linear
  order; `isWinner_iff_isLeast`, `existsUnique_isWinner`, `winner`). The winner pays his own
  bid in the first-price auction (`firstPriceU`, `firstPricePayoff`, `firstPriceAuction`) and
  the highest bid of the other players in the second-price auction (`highestOtherBid`,
  `secondPriceU`, `secondPricePayoff`, `secondPriceAuction`; `claim_2_3_d`, `claim_2_3_e`).
  The payoff functions are general in the valuation and bid profiles, for reuse in the
  Bayesian version (Example 27.1).
* **Exercise 18.2** (first price, `n ≥ 2`, players `Fin (n + 2)`): `b` is a Nash equilibrium
  iff `b₁ = max_{j ≥ 2} bⱼ` and `v₂ ≤ b₁ ≤ v₁` (`exercise_18_2_1`, with the max written out in
  `exercise_18_2_1_explicit`), and in every equilibrium player 1 wins (`exercise_18_2_2`).
* **Exercise 18.3** (second price): bidding `vᵢ` is weakly dominant in the book's inline sense
  (`StrategicGame.IsWeaklyDominantAction`, `exercise_18_3_1`), and also in the stronger sense
  of Definition 62.1 when `n ≥ 2` (`exercise_18_3_1_strict`), which fails with one bidder
  (`exercise_18_3_1_strict_one_bidder_false`); Nash equilibria are the profiles
  in which each player gets `max(vᵢ - max_{j ≠ i} bⱼ, 0)` (`secondPrice_isNash_iff`); there is
  an equilibrium won by player 2 (`exercise_18_3_2`).
* **War of attrition** (Example 18.4, Exercise 18.5): concession times in `NNReal`
  (`attritionU`, `warOfAttritionPayoff`, `warOfAttrition`). The Nash equilibria are exactly
  `{(0, t₂) : t₂ ≥ v₁} ∪ {(t₁, 0) : t₁ ≥ v₂}` (`exercise_18_5_2_set`); in particular one player
  concedes at once (`exercise_18_5_2`) and `(t, t)` is never an equilibrium
  (`exercise_18_5_no_tie`).

Departures (see `docs/corrections.md`): the book does not state the auction payoffs (we use
valuation minus payment for the winner and `0` for the others, as in Example 27.1); Exercises
18.2 and 18.3 [2] need `n ≥ 2`; "weakly dominant" in Exercise 18.3 is the book's inline notion,
weaker than Definition 62.1, whose version we also prove.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Payoff games and weak dominance -/

/-- In a payoff game, `a*` is a Nash equilibrium iff no unilateral deviation raises the
deviator's payoff. -/
theorem StrategicGame.isNashEquilibrium_ofPayoff_iff_le [DecidableEq ι] (N : NormalForm ι A)
    (a : Profile A) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium a ↔
      ∀ i (x : A i), N.payoff i (update a i x) ≤ N.payoff i a := by
  rw [StrategicGame.isNashEquilibrium_iff_update]
  rfl

/-- **Exercise 18.3** (O&R, p. 18). The book's inline notion of a *weakly dominant* action:
player `i`'s outcome when he plays `x` is at least as good as when he plays any other action,
regardless of the actions of the other players. (Definition 62.1 additionally requires a strict
improvement against some profile; see `exercise_18_3_1_strict`.) -/
def StrategicGame.IsWeaklyDominantAction (G : StrategicGame ι A) (i : ι) (x : A i) : Prop :=
  ∀ a b : Profile A, others a i = others b i → a i = x → G.pref i a b

/-- Weak dominance with `Function.update`: `(a₋ᵢ, x) ≿ᵢ (a₋ᵢ, y)` for all `a` and `y`. -/
theorem StrategicGame.isWeaklyDominantAction_iff_update [DecidableEq ι] (G : StrategicGame ι A)
    (i : ι) (x : A i) :
    G.IsWeaklyDominantAction i x ↔ ∀ (a : Profile A) (y : A i),
      G.pref i (update a i x) (update a i y) := by
  constructor
  · intro h a y
    exact h _ _ (by rw [others_update, others_update]) (update_self i x a)
  · intro h a b hab ha
    have := h a (b i)
    rwa [← ha, update_eq_self, ← eq_update_of_others_eq hab.symm] at this

/-! ### The winner of a sealed-bid auction (Example 18.1) -/

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- **Example 18.1** (O&R, p. 18). Player `i` wins the auction with bids `b`: the object is
given to the player with the lowest index among those who submit the highest bid, i.e. `bᵢ` is
a highest bid and every player with a lower index bids strictly less. -/
def IsWinner (b : Fin n → β) (i : Fin n) : Prop :=
  (∀ j, b j ≤ b i) ∧ ∀ j, j < i → b j < b i

/-- **Example 18.1** (O&R, p. 18). The winner is the least element of the set of highest
bidders. -/
theorem isWinner_iff_isLeast (b : Fin n → β) (i : Fin n) :
    IsWinner b i ↔ IsLeast {j | ∀ k, b k ≤ b j} i := by
  constructor
  · rintro ⟨hmax, hlt⟩
    refine ⟨hmax, fun j hj => ?_⟩
    by_contra h
    exact absurd (hj i) (not_le.mpr (hlt j (not_le.mp h)))
  · rintro ⟨hmax, hleast⟩
    refine ⟨hmax, fun j hj => lt_of_le_of_ne (hmax j) fun he => ?_⟩
    exact absurd (hleast (show ∀ k, b k ≤ b j from fun k => (hmax k).trans_eq he.symm))
      (not_le.mpr hj)

/-- There is at most one winner. -/
theorem IsWinner.unique {b : Fin n → β} {i k : Fin n} (hi : IsWinner b i) (hk : IsWinner b k) :
    i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact absurd (hk.2 i h) (not_lt.mpr (hi.1 k))
  · exact h
  · exact absurd (hi.2 k h) (not_lt.mpr (hk.1 i))

/-- With at least one player there is a winner. -/
theorem exists_isWinner [NeZero n] (b : Fin n → β) : ∃ i, IsWinner b i := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hne : (Finset.univ.filter fun j => ∀ k, b k ≤ b j).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun k => hm k (Finset.mem_univ k)⟩⟩
  refine ⟨_, (isWinner_iff_isLeast b _).mpr
    ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩⟩
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- **Example 18.1** (O&R, p. 18). With at least one player the winner exists and is unique,
and it is the lowest index among the highest bidders. -/
theorem example_18_1 [NeZero n] (b : Fin n → β) :
    (∃! i, IsWinner b i) ∧ ∀ i, IsWinner b i ↔ IsLeast {j | ∀ k, b k ≤ b j} i := by
  obtain ⟨i, hi⟩ := exists_isWinner b
  exact ⟨⟨i, hi, fun k hk => hk.unique hi⟩, isWinner_iff_isLeast b⟩

/-- The winner `w(b)` of the auction with bids `b` (at least one player). -/
noncomputable def winner [NeZero n] (b : Fin n → β) : Fin n := (exists_isWinner b).choose

/-- `w(b)` wins. -/
theorem isWinner_winner [NeZero n] (b : Fin n → β) : IsWinner b (winner b) :=
  (exists_isWinner b).choose_spec

/-- `i` wins iff `i = w(b)`. -/
theorem isWinner_iff_eq_winner [NeZero n] {b : Fin n → β} {i : Fin n} :
    IsWinner b i ↔ i = winner b :=
  ⟨fun h => h.unique (isWinner_winner b), fun h => h ▸ isWinner_winner b⟩

/-- Player `i` wins after changing his bid to `x` iff `x` is at least every other bid and
exceeds the bids of all players with lower index. -/
theorem isWinner_update_self_iff (b : Fin n → β) (i : Fin n) (x : β) :
    IsWinner (update b i x) i ↔ (∀ j, j ≠ i → b j ≤ x) ∧ ∀ j, j < i → b j < x := by
  unfold IsWinner
  simp only [update_self]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · simpa [update_of_ne hj] using h1 j
    · simpa [update_of_ne hj.ne] using h2 j hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp
      · rw [update_of_ne hj]
        exact h1 j hj
    · rw [update_of_ne hj.ne]
      exact h2 j hj

/-! ### The highest bid of the other players -/

variable [OrderBot β]

/-- **Claim** (O&R, §2.3, p. 18). `max_{j ≠ i} bⱼ`, the highest bid submitted by the players
other than `i` (`⊥`, i.e. `0` for nonnegative bids, if there is no other player). This is the
price `(univ.erase i).sup b` of MWG's Vickrey auction (`MWG.SimultaneousMoveGames.vickrey`). -/
def highestOtherBid (b : Fin n → β) (i : Fin n) : β := (Finset.univ.erase i).sup b

/-- Every other bid is at most `max_{j ≠ i} bⱼ`. -/
theorem le_highestOtherBid (b : Fin n → β) {i j : Fin n} (h : j ≠ i) :
    b j ≤ highestOtherBid b i :=
  Finset.le_sup (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩)

/-- `max_{j ≠ i} bⱼ ≤ x` iff every other bid is at most `x`. -/
theorem highestOtherBid_le_iff (b : Fin n → β) (i : Fin n) (x : β) :
    highestOtherBid b i ≤ x ↔ ∀ j, j ≠ i → b j ≤ x := by
  unfold highestOtherBid
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- `max_{j ≠ i} bⱼ` does not depend on `i`'s own bid. -/
theorem highestOtherBid_update_self (b : Fin n → β) (i : Fin n) (x : β) :
    highestOtherBid (update b i x) i = highestOtherBid b i :=
  Finset.sup_congr rfl fun _ hj => update_of_ne (Finset.ne_of_mem_erase hj) x b

/-- With another player, `max_{j ≠ i} bⱼ` is the bid of some other player. -/
theorem exists_eq_highestOtherBid (b : Fin n → β) {i : Fin n} (h : ∃ j, j ≠ i) :
    ∃ j, j ≠ i ∧ b j = highestOtherBid b i := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase i)
    ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩ b
  exact ⟨j, Finset.ne_of_mem_erase hj, he.symm⟩

/-! ### First-price and second-price auctions -/

/-- **Example 18.1** (O&R, p. 18). The valuations `v₁ > v₂ > ⋯ > vₙ > 0`. -/
def IsAuctionValuation (v : Fin n → ℝ) : Prop := StrictAnti v ∧ ∀ i, 0 < v i

/-- An instance of the hypotheses of Example 18.1: `vᵢ = n - i` (indices from `0`). -/
theorem isAuctionValuation_example (n : ℕ) :
    IsAuctionValuation fun i : Fin n => (n : ℝ) - i := by
  refine ⟨fun a b hab => ?_, fun i => ?_⟩
  · have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  · have : (i : ℝ) < n := by exact_mod_cast i.isLt
    linarith

open Classical in
/-- **Example 18.1** (O&R, p. 18). Player `i`'s payoff in the *first-price* auction with
valuations `v` and bids `b`: `vᵢ - bᵢ` if `i` wins (the winner pays his bid), `0` otherwise.
(The book does not state the payoff; this is the reading of Example 27.1.) -/
noncomputable def firstPriceU (v : Fin n → ℝ) (b : Fin n → NNReal) (i : Fin n) : ℝ :=
  if IsWinner b i then v i - b i else 0

open Classical in
/-- **Claim** (O&R, §2.3, p. 18). Player `i`'s payoff in the *second-price* auction: the
winner pays the highest bid among those submitted by the other players,
`vᵢ - max_{j ≠ i} bⱼ`; the others get `0`. This is the payoff of Example 27.1 in state `v`. -/
noncomputable def secondPriceU (v : Fin n → ℝ) (b : Fin n → NNReal) (i : Fin n) : ℝ :=
  if IsWinner b i then v i - highestOtherBid b i else 0

/-- **Example 18.1** (O&R, p. 18). The first-price auction as a payoff game: actions are
nonnegative bids. -/
noncomputable def firstPricePayoff (v : Fin n → ℝ) : NormalForm (Fin n) fun _ => NNReal where
  payoff i b := firstPriceU v b i

/-- **Exercise 18.2** (O&R, p. 18). The first-price auction as a strategic game. -/
noncomputable def firstPriceAuction (v : Fin n → ℝ) : StrategicGame (Fin n) fun _ => NNReal :=
  StrategicGame.ofPayoff (firstPricePayoff v)

/-- **Claim** (O&R, §2.3, p. 18). The second-price auction as a payoff game. -/
noncomputable def secondPricePayoff (v : Fin n → ℝ) : NormalForm (Fin n) fun _ => NNReal where
  payoff i b := secondPriceU v b i

/-- **Exercise 18.3** (O&R, p. 18). The second-price auction as a strategic game. -/
noncomputable def secondPriceAuction (v : Fin n → ℝ) : StrategicGame (Fin n) fun _ => NNReal :=
  StrategicGame.ofPayoff (secondPricePayoff v)

variable {v : Fin n → ℝ} {b : Fin n → NNReal} {i : Fin n}

/-- The winner of the first-price auction gets `vᵢ - bᵢ`. -/
theorem firstPriceU_of_isWinner (h : IsWinner b i) : firstPriceU v b i = v i - b i := by
  simp [firstPriceU, h]

/-- A loser of the first-price auction gets `0`. -/
theorem firstPriceU_of_not_isWinner (h : ¬IsWinner b i) : firstPriceU v b i = 0 := by
  simp [firstPriceU, h]

/-- The winner of the second-price auction gets `vᵢ - max_{j ≠ i} bⱼ`. -/
theorem secondPriceU_of_isWinner (h : IsWinner b i) :
    secondPriceU v b i = v i - highestOtherBid b i := by
  simp [secondPriceU, h]

/-- A loser of the second-price auction gets `0`. -/
theorem secondPriceU_of_not_isWinner (h : ¬IsWinner b i) : secondPriceU v b i = 0 := by
  simp [secondPriceU, h]

/-- **Example 18.1** (O&R, p. 18). First-price payoffs with the winner function. -/
theorem example_18_1_firstPrice [NeZero n] (v : Fin n → ℝ) (b : Fin n → NNReal) (i : Fin n) :
    firstPriceU v b i = if i = winner b then v i - b i else 0 := by
  by_cases h : i = winner b
  · rw [firstPriceU_of_isWinner (isWinner_iff_eq_winner.mpr h)]
    simp [h]
  · rw [firstPriceU_of_not_isWinner (mt isWinner_iff_eq_winner.mp h)]
    simp [h]

/-- **Claim** (O&R, §2.3, p. 18). The second-price auction: the winner `i` pays the highest bid
among the other players, `max_{j ≠ i} bⱼ` (the greatest bid of another player when there is
one), and every other player gets `0`. -/
theorem claim_2_3_d (v : Fin n → ℝ) (b : Fin n → NNReal) {i : Fin n} (hi : IsWinner b i)
    (h : ∃ j, j ≠ i) :
    secondPriceU v b i = v i - highestOtherBid b i ∧
      (∀ k, k ≠ i → secondPriceU v b k = 0) ∧
      IsGreatest {p | ∃ j, j ≠ i ∧ b j = p} (highestOtherBid b i) := by
  refine ⟨secondPriceU_of_isWinner hi, fun k hk => ?_, ?_, ?_⟩
  · exact secondPriceU_of_not_isWinner fun hk' => hk (hk'.unique hi)
  · exact exists_eq_highestOtherBid b h
  · rintro p ⟨j, hj, rfl⟩
    exact le_highestOtherBid b hj

/-- **Claim** (O&R, §2.3, p. 18). If only one player `i` submits the highest bid, then `i` wins
and the price is the second-highest bid: the greatest bid below `bᵢ`. -/
theorem claim_2_3_e (b : Fin n → NNReal) {i : Fin n} (hi : ∀ j, j ≠ i → b j < b i)
    (h : ∃ j, j ≠ i) :
    IsWinner b i ∧ IsGreatest {p | ∃ j, b j = p ∧ p < b i} (highestOtherBid b i) := by
  refine ⟨⟨fun j => ?_, fun j hj => hi j hj.ne⟩, ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj]
    · exact (hi j hj).le
  · obtain ⟨j, hj, he⟩ := exists_eq_highestOtherBid b h
    exact ⟨j, he, he ▸ hi j hj⟩
  · rintro p ⟨j, rfl, hj⟩
    exact le_highestOtherBid b fun h' => (h' ▸ hj).false

/-- **Claim** (O&R, §2.3, p. 18). If the highest bid is submitted by more than one player, the
price in the second-price auction is the highest bid. -/
theorem claim_2_3_e_tie (b : Fin n → NNReal) {i : Fin n} (hi : IsWinner b i)
    (htie : ∃ j, j ≠ i ∧ b j = b i) : highestOtherBid b i = b i := by
  obtain ⟨j, hj, he⟩ := htie
  exact le_antisymm ((highestOtherBid_le_iff b i _).mpr fun k _ => hi.1 k)
    (he ▸ le_highestOtherBid b hj)

/-! ### Exercise 18.2: the first-price auction -/

/-- Nash equilibrium of the first-price auction: no bidder gains by changing his bid. -/
theorem firstPriceAuction_isNash_iff (v : Fin n → ℝ) (b : Fin n → NNReal) :
    (firstPriceAuction v).IsNashEquilibrium b ↔
      ∀ i x, firstPriceU v (update b i x) i ≤ firstPriceU v b i :=
  StrategicGame.isNashEquilibrium_ofPayoff_iff_le _ _

/-- **Exercise 18.2** (O&R, p. 18). The first-price auction is a strategic game whose
preferences are represented by the payoffs `firstPriceU`. -/
theorem exercise_18_2_1_game (v : Fin n → ℝ) :
    (firstPriceAuction v).IsPayoffRep fun i b => firstPriceU v b i :=
  StrategicGame.ofPayoff_isPayoffRep _

/-- A positive player index is at least `1` (player 2). -/
theorem auction_one_le_of_ne_zero {m : ℕ} {i : Fin (m + 2)} (hi : i ≠ 0) : 1 ≤ i := by
  rw [Fin.le_def, Fin.val_one]
  have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  omega

/-- A positive player index is positive. -/
theorem auction_pos_of_ne_zero {m : ℕ} {i : Fin (m + 2)} (hi : i ≠ 0) : 0 < i := by
  rw [Fin.lt_def, Fin.val_zero]
  have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  omega

/-- **Exercise 18.2** (O&R, p. 18), with the maximum written out. With `n ≥ 2` bidders
(`Fin (n + 2)`, O&R's players `1, 2` are `0, 1`), `b` is a Nash equilibrium of the first-price
auction iff player 1's bid is a highest bid, matched by some other player, and
`v₂ ≤ b₁ ≤ v₁`. -/
theorem exercise_18_2_1_explicit {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v)
    (b : Fin (n + 2) → NNReal) :
    (firstPriceAuction v).IsNashEquilibrium b ↔
      (∀ j, b j ≤ b 0) ∧ (∃ j, j ≠ 0 ∧ b j = b 0) ∧ v 1 ≤ b 0 ∧ (b 0 : ℝ) ≤ v 0 := by
  rw [firstPriceAuction_isNash_iff]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_isWinner b
    have hw0 : w = 0 := by
      by_contra hne
      have hpos : (0 : Fin (n + 2)) < w := auction_pos_of_ne_zero hne
      have h1 := h w 0
      have hnw : ¬IsWinner (update b w 0) w := by
        rw [isWinner_update_self_iff]
        rintro ⟨-, h2⟩
        exact absurd (h2 0 hpos) (not_lt.mpr zero_le)
      rw [firstPriceU_of_not_isWinner hnw, firstPriceU_of_isWinner hw] at h1
      have h2 := h 0 (b w)
      have hw0' : IsWinner (update b 0 (b w)) 0 := by
        rw [isWinner_update_self_iff]
        exact ⟨fun j _ => hw.1 j, fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩
      have hn0 : ¬IsWinner b 0 := fun h0 => hne (h0.unique hw).symm
      rw [firstPriceU_of_isWinner hw0', firstPriceU_of_not_isWinner hn0, update_self] at h2
      have hv' : v w < v 0 := hv.1 hpos
      linarith
    subst hw0
    have hb0 : (0 : ℝ) ≤ b 0 := (b 0).coe_nonneg
    -- `b₁ ≤ v₁`: otherwise bid `0`
    have hle : (b 0 : ℝ) ≤ v 0 := by
      have h1 := h 0 0
      rw [firstPriceU_of_isWinner hw] at h1
      by_cases hx : IsWinner (update b 0 0) 0
      · rw [firstPriceU_of_isWinner hx, update_self, NNReal.coe_zero] at h1
        linarith [hv.2 0]
      · rw [firstPriceU_of_not_isWinner hx] at h1
        linarith
    -- `b₁` is matched: otherwise lower the bid to `max_{j ≥ 2} bⱼ`
    have hM : highestOtherBid b 0 = b 0 := by
      refine le_antisymm ((highestOtherBid_le_iff b 0 _).mpr fun j _ => hw.1 j) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hx : IsWinner (update b 0 (highestOtherBid b 0)) 0 := by
        rw [isWinner_update_self_iff]
        exact ⟨fun j hj => le_highestOtherBid b hj,
          fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩
      have h1 := h 0 (highestOtherBid b 0)
      rw [firstPriceU_of_isWinner hx, firstPriceU_of_isWinner hw, update_self] at h1
      have : ((highestOtherBid b 0 : NNReal) : ℝ) < b 0 := NNReal.coe_lt_coe.mpr hlt
      linarith
    obtain ⟨k, hk0, hk⟩ := exists_eq_highestOtherBid b (exists_ne (0 : Fin (n + 2)))
    refine ⟨hw.1, ⟨k, hk0, hk.trans hM⟩, ?_, hle⟩
    -- `v₂ ≤ b₁`: otherwise player 2 outbids player 1
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hr0 : 0 ≤ r := hb0.trans hr1.le
    have hc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
    have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h' => by simp at h'
    have hx : IsWinner (update b 1 r.toNNReal) 1 := by
      rw [isWinner_update_self_iff]
      have hlt' : b 0 < r.toNNReal := by
        rw [← NNReal.coe_lt_coe, hc]
        exact hr1
      exact ⟨fun j _ => (hw.1 j).trans hlt'.le, fun j _ => (hw.1 j).trans_lt hlt'⟩
    have hn1 : ¬IsWinner b 1 := fun h1 => h10 (h1.unique hw)
    have h1 := h 1 r.toNNReal
    rw [firstPriceU_of_isWinner hx, firstPriceU_of_not_isWinner hn1, update_self, hc] at h1
    linarith
  · rintro ⟨hmax, ⟨k, hk0, hk⟩, hv1, hv0⟩ i x
    have hw : IsWinner b 0 := ⟨hmax, fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩
    by_cases hi : i = 0
    · subst hi
      rw [firstPriceU_of_isWinner hw]
      by_cases hx : IsWinner (update b 0 x) 0
      · rw [firstPriceU_of_isWinner hx, update_self]
        have h1 : b 0 ≤ x := by
          rw [← hk]
          exact ((isWinner_update_self_iff _ _ _).mp hx).1 k hk0
        have : (b 0 : ℝ) ≤ x := NNReal.coe_le_coe.mpr h1
        linarith
      · rw [firstPriceU_of_not_isWinner hx]
        linarith
    · have hpos : 0 < i := auction_pos_of_ne_zero hi
      have hni : ¬IsWinner b i := fun h' => hi (h'.unique hw)
      rw [firstPriceU_of_not_isWinner hni]
      by_cases hx : IsWinner (update b i x) i
      · rw [firstPriceU_of_isWinner hx, update_self]
        have h0x : (b 0 : ℝ) < x :=
          NNReal.coe_lt_coe.mpr (((isWinner_update_self_iff _ _ _).mp hx).2 0 hpos)
        have hvi : v i ≤ v 1 := hv.1.antitone (auction_one_le_of_ne_zero hi)
        linarith
      · rw [firstPriceU_of_not_isWinner hx]

/-- **Exercise 18.2** (O&R, p. 18). With `n ≥ 2` bidders, `b` is a Nash equilibrium of the
first-price auction iff `b₁ = max_{j ≥ 2} bⱼ` and `v₂ ≤ b₁ ≤ v₁`. -/
theorem exercise_18_2_1 {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v)
    (b : Fin (n + 2) → NNReal) :
    (firstPriceAuction v).IsNashEquilibrium b ↔
      b 0 = highestOtherBid b 0 ∧ v 1 ≤ b 0 ∧ (b 0 : ℝ) ≤ v 0 := by
  rw [exercise_18_2_1_explicit hv]
  constructor
  · rintro ⟨hmax, ⟨k, hk0, hk⟩, h1, h2⟩
    exact ⟨le_antisymm (hk ▸ le_highestOtherBid b hk0)
      ((highestOtherBid_le_iff b 0 _).mpr fun j _ => hmax j), h1, h2⟩
  · rintro ⟨hM, h1, h2⟩
    refine ⟨fun j => ?_, ?_, h1, h2⟩
    · by_cases hj : j = 0
      · rw [hj]
      · exact (le_highestOtherBid b hj).trans_eq hM.symm
    · obtain ⟨k, hk0, hk⟩ := exists_eq_highestOtherBid b (exists_ne (0 : Fin (n + 2)))
      exact ⟨k, hk0, hk.trans hM.symm⟩

/-- **Exercise 18.2** (O&R, p. 18). In every Nash equilibrium of the first-price auction
(`n ≥ 2`), player 1 obtains the object. -/
theorem exercise_18_2_2 {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v)
    {b : Fin (n + 2) → NNReal} (h : (firstPriceAuction v).IsNashEquilibrium b) :
    IsWinner b 0 :=
  ⟨((exercise_18_2_1_explicit hv b).mp h).1,
    fun j hj => absurd hj (not_lt.mpr (Fin.zero_le j))⟩

/-- An instance of Exercise 18.2: with valuations `(2, 1)`, both bidding `1` is an
equilibrium. -/
theorem exercise_18_2_example :
    (firstPriceAuction fun i : Fin 2 => (2 : ℝ) - i).IsNashEquilibrium fun _ => 1 := by
  refine (exercise_18_2_1_explicit (n := 0) (isAuctionValuation_example 2) _).mpr
    ⟨fun _ => le_rfl, ⟨1, by decide, rfl⟩, ?_, ?_⟩ <;> norm_num

/-! ### Exercise 18.3: the second-price auction -/

/-- In the second-price auction, the winner after a change of bid pays `max_{j ≠ i} bⱼ`. -/
theorem secondPriceU_update_of_isWinner {x : NNReal} (h : IsWinner (update b i x) i) :
    secondPriceU v (update b i x) i = v i - highestOtherBid b i := by
  rw [secondPriceU_of_isWinner h, highestOtherBid_update_self]

/-- Whatever player `i` bids, his payoff is at most `max(vᵢ - max_{j ≠ i} bⱼ, 0)`. -/
theorem secondPriceU_update_le (x : NNReal) :
    secondPriceU v (update b i x) i ≤ max (v i - highestOtherBid b i) 0 := by
  by_cases h : IsWinner (update b i x) i
  · rw [secondPriceU_update_of_isWinner h]
    exact le_max_left _ _
  · rw [secondPriceU_of_not_isWinner h]
    exact le_max_right _ _

/-- Bidding one's valuation `vᵢ ≥ 0` yields `max(vᵢ - max_{j ≠ i} bⱼ, 0)`. -/
theorem secondPriceU_update_truthful (hvi : 0 ≤ v i) :
    secondPriceU v (update b i (v i).toNNReal) i = max (v i - highestOtherBid b i) 0 := by
  have hc : ((v i).toNNReal : ℝ) = v i := Real.coe_toNNReal _ hvi
  by_cases h : IsWinner (update b i (v i).toNNReal) i
  · rw [secondPriceU_update_of_isWinner h]
    have hp : highestOtherBid b i ≤ (v i).toNNReal :=
      (highestOtherBid_le_iff b i _).mpr ((isWinner_update_self_iff _ _ _).mp h).1
    have : ((highestOtherBid b i : NNReal) : ℝ) ≤ v i := hc ▸ NNReal.coe_le_coe.mpr hp
    rw [max_eq_left (by linarith)]
  · rw [secondPriceU_of_not_isWinner h]
    have hp : (v i).toNNReal ≤ highestOtherBid b i := by
      by_contra hlt
      rw [not_le] at hlt
      refine h ((isWinner_update_self_iff _ _ _).mpr ⟨fun j hj => ?_, fun j hj => ?_⟩)
      · exact (le_highestOtherBid b hj).trans hlt.le
      · exact (le_highestOtherBid b hj.ne).trans_lt hlt
    have : v i ≤ ((highestOtherBid b i : NNReal) : ℝ) := hc ▸ NNReal.coe_le_coe.mpr hp
    rw [max_eq_right (by linarith)]

/-- Nash equilibria of the second-price auction (nonnegative valuations): `b` is a Nash
equilibrium iff every player gets `max(vᵢ - max_{j ≠ i} bⱼ, 0)`, the most he can get given the
others' bids. -/
theorem secondPrice_isNash_iff (hv : ∀ i, 0 ≤ v i) (b : Fin n → NNReal) :
    (secondPriceAuction v).IsNashEquilibrium b ↔
      ∀ i, max (v i - highestOtherBid b i) 0 ≤ secondPriceU v b i := by
  rw [secondPriceAuction, StrategicGame.isNashEquilibrium_ofPayoff_iff_le]
  constructor
  · intro h i
    have := h i (v i).toNNReal
    change secondPriceU v (update b i (v i).toNNReal) i ≤ secondPriceU v b i at this
    rwa [secondPriceU_update_truthful (hv i)] at this
  · intro h i x
    exact (secondPriceU_update_le x).trans (h i)

/-- **Exercise 18.3** (O&R, p. 18). In the second-price auction, bidding his valuation
`vᵢ ≥ 0` is a weakly dominant action of player `i` in the book's sense: his payoff when he bids
`vᵢ` is at least as high as when he submits any other bid, whatever the others bid. -/
theorem exercise_18_3_1 (v : Fin n → ℝ) (i : Fin n) (hvi : 0 ≤ v i) :
    (secondPriceAuction v).IsWeaklyDominantAction i (v i).toNNReal := by
  rw [StrategicGame.isWeaklyDominantAction_iff_update]
  intro a y
  change secondPriceU v (update a i y) i ≤ secondPriceU v (update a i (v i).toNNReal) i
  rw [secondPriceU_update_truthful hvi]
  exact secondPriceU_update_le y

/-- **Exercise 18.3** (O&R, p. 18), for the valuations of Example 18.1. -/
theorem exercise_18_3_1_valuation (hv : IsAuctionValuation v) (i : Fin n) :
    (secondPriceAuction v).IsWeaklyDominantAction i (v i).toNNReal :=
  exercise_18_3_1 v i (hv.2 i).le

/-- **Exercise 18.3** (O&R, p. 18), in the sense of Definition 62.1. With `n ≥ 2` bidders,
bidding `vᵢ` is strictly better than any other bid `x` against some profile of the others'
bids. -/
theorem exercise_18_3_1_strict (v : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (hvi : 0 ≤ v i)
    (x : NNReal) (hx : x ≠ (v i).toNNReal) :
    ∃ b : Fin (n + 2) → NNReal, Strict ((secondPriceAuction v).pref i)
      (update b i (v i).toNNReal) (update b i x) := by
  have hc : ((v i).toNNReal : ℝ) = v i := Real.coe_toNNReal _ hvi
  obtain ⟨j, hj⟩ := exists_ne i
  have hconst : ∀ c : NNReal, highestOtherBid (fun _ => c) i = c := fun c =>
    le_antisymm ((highestOtherBid_le_iff _ i c).mpr fun _ _ => le_rfl)
      (le_highestOtherBid (fun _ => c) hj)
  suffices ∃ b : Fin (n + 2) → NNReal,
      secondPriceU v (update b i x) i < secondPriceU v (update b i (v i).toNNReal) i by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, hb.le, not_le.mpr hb⟩
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · obtain ⟨c, hxc, hcw⟩ := exists_between hlt
    refine ⟨fun _ => c, ?_⟩
    have hlose : ¬IsWinner (update (fun _ => c) i x) i := by
      rw [isWinner_update_self_iff]
      rintro ⟨h1, -⟩
      exact absurd (h1 j hj) (not_le.mpr hxc)
    have hwin : IsWinner (update (fun _ => c) i (v i).toNNReal) i :=
      (isWinner_update_self_iff _ _ _).mpr ⟨fun _ _ => hcw.le, fun _ _ => hcw⟩
    rw [secondPriceU_of_not_isWinner hlose, secondPriceU_update_of_isWinner hwin, hconst]
    have : (c : ℝ) < v i := hc ▸ NNReal.coe_lt_coe.mpr hcw
    linarith
  · obtain ⟨c, hwc, hcx⟩ := exists_between hlt
    refine ⟨fun _ => c, ?_⟩
    have hwin : IsWinner (update (fun _ => c) i x) i :=
      (isWinner_update_self_iff _ _ _).mpr ⟨fun _ _ => hcx.le, fun _ _ => hcx⟩
    have hlose : ¬IsWinner (update (fun _ => c) i (v i).toNNReal) i := by
      rw [isWinner_update_self_iff]
      rintro ⟨h1, -⟩
      exact absurd (h1 j hj) (not_le.mpr hwc)
    rw [secondPriceU_of_not_isWinner hlose, secondPriceU_update_of_isWinner hwin, hconst]
    have : v i < (c : ℝ) := hc ▸ NNReal.coe_lt_coe.mpr hwc
    linarith

/-- **Exercise 18.3** (O&R, p. 18), one bidder. With `n = 1` the single bidder wins at price
`0` whatever he bids, so he is indifferent between bidding `v₁` and any bid `x`: against no
profile is bidding `v₁` strictly better. -/
theorem exercise_18_3_1_one_bidder_indifferent (v : Fin 1 → ℝ) (b : Fin 1 → NNReal)
    (x : NNReal) :
    ¬Strict ((secondPriceAuction v).pref 0) (update b 0 (v 0).toNNReal) (update b 0 x) := by
  have hpay : ∀ c : Fin 1 → NNReal, secondPriceU v c 0 = v 0 := by
    intro c
    have hw : IsWinner c 0 :=
      ⟨fun j => by rw [Subsingleton.elim j 0], fun j hj => (Fin.not_lt_zero j hj).elim⟩
    have hp : highestOtherBid c 0 = 0 :=
      le_antisymm ((highestOtherBid_le_iff c 0 0).mpr fun j hj =>
        absurd (Subsingleton.elim j 0) hj) zero_le
    rw [secondPriceU_of_isWinner hw, hp, NNReal.coe_zero, sub_zero]
  rintro ⟨-, h⟩
  apply h
  change secondPriceU v (update b 0 (v 0).toNNReal) 0 ≤ secondPriceU v (update b 0 x) 0
  rw [hpay, hpay]

/-- **Exercise 18.3** (O&R, p. 18). The Definition 62.1 form of `exercise_18_3_1_strict` fails
with a single bidder (`n = 1`): bidding `v₁` is weakly dominant (`exercise_18_3_1`) but not
strictly better than another bid against any profile (`v₁ = 0`, `x = 1`). -/
theorem exercise_18_3_1_strict_one_bidder_false :
    ¬∀ (v : Fin 1 → ℝ) (i : Fin 1), 0 ≤ v i → ∀ x : NNReal, x ≠ (v i).toNNReal →
      ∃ b : Fin 1 → NNReal, Strict ((secondPriceAuction v).pref i)
        (update b i (v i).toNNReal) (update b i x) := by
  intro h
  obtain ⟨b, hb⟩ := h (fun _ => 0) 0 le_rfl 1 (by simp)
  exact exercise_18_3_1_one_bidder_indifferent (fun _ => 0) b 1 hb

/-- **Exercise 18.3** (O&R, p. 18). With `n ≥ 2` bidders the second-price auction has an
("inefficient") Nash equilibrium in which the winner is not player 1: player 2 bids `v₁ + 1`
and everybody else bids `0`. -/
theorem exercise_18_3_2 {v : Fin (n + 2) → ℝ} (hv : IsAuctionValuation v) :
    ∃ b : Fin (n + 2) → NNReal, (secondPriceAuction v).IsNashEquilibrium b ∧
      IsWinner b 1 ∧ ¬IsWinner b 0 := by
  set B : NNReal := (v 0).toNNReal + 1 with hB
  have hBv : (B : ℝ) = v 0 + 1 := by
    rw [hB, NNReal.coe_add, Real.coe_toNNReal _ (hv.2 0).le, NNReal.coe_one]
  have hBpos : 0 < B := add_pos_of_nonneg_of_pos zero_le one_pos
  set b : Fin (n + 2) → NNReal := update (fun _ => 0) 1 B with hb
  have hb1 : b 1 = B := update_self _ _ _
  have hbj : ∀ j, j ≠ 1 → b j = 0 := fun j hj => update_of_ne hj _ _
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h' => by simp at h'
  have hw : IsWinner b 1 := by
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j = 1
      · rw [hj]
      · rw [hbj j hj]
        exact zero_le
    · rw [hbj j hj.ne, hb1]
      exact hBpos
  refine ⟨b, (secondPrice_isNash_iff (fun i => (hv.2 i).le) b).mpr fun i => ?_, hw,
    fun h0 => h10 (hw.unique h0)⟩
  by_cases hi : i = 1
  · subst hi
    have hp : highestOtherBid b 1 = 0 :=
      le_antisymm ((highestOtherBid_le_iff b 1 0).mpr fun j hj => (hbj j hj).le) zero_le
    rw [secondPriceU_of_isWinner hw, hp, NNReal.coe_zero]
    exact max_le le_rfl (by linarith [hv.2 1])
  · have hni : ¬IsWinner b i := fun h' => hi (h'.unique hw)
    rw [secondPriceU_of_not_isWinner hni]
    have hp : B ≤ highestOtherBid b i := hb1 ▸ le_highestOtherBid b (Ne.symm hi)
    have hp' : v 0 + 1 ≤ ((highestOtherBid b i : NNReal) : ℝ) := hBv ▸ NNReal.coe_le_coe.mpr hp
    have hvi : v i ≤ v 0 := hv.1.antitone (Fin.zero_le i)
    exact max_le (by linarith) le_rfl

/-! ### Example 18.4 and Exercise 18.5: a war of attrition -/

/-- **Example 18.4** (O&R, p. 18). The payoff of a player with value `vᵢ` who concedes at time
`s` when the other concedes at time `s'`: if he concedes first he loses `s`; if the other
concedes first he gets the object at time `s'`, `vᵢ - s'`; if they concede simultaneously the
object is split, `vᵢ / 2 - s`. -/
noncomputable def attritionU (vi s s' : ℝ) : ℝ :=
  if s < s' then -s else if s' < s then vi - s' else vi / 2 - s

/-- **Example 18.4** (O&R, p. 18). The war of attrition as a payoff game: two players (O&R's
players `1, 2` are `0, 1`) with values `v₁, v₂`, choosing concession times `tᵢ ∈ [0, ∞)`. -/
noncomputable def warOfAttritionPayoff (v : Fin 2 → ℝ) : NormalForm (Fin 2) fun _ => NNReal where
  payoff i t := if i = 0 then attritionU (v 0) (t 0) (t 1) else attritionU (v 1) (t 1) (t 0)

/-- **Exercise 18.5** (O&R, p. 18). The war of attrition as a strategic game. -/
noncomputable def warOfAttrition (v : Fin 2 → ℝ) : StrategicGame (Fin 2) fun _ => NNReal :=
  StrategicGame.ofPayoff (warOfAttritionPayoff v)

/-- The player who concedes first loses his concession time. -/
theorem attritionU_of_lt {vi s s' : ℝ} (h : s < s') : attritionU vi s s' = -s := by
  simp only [attritionU, h, ↓reduceIte]

/-- If the other player concedes first, at `s'`, the payoff is `vᵢ - s'`. -/
theorem attritionU_of_gt {vi s s' : ℝ} (h : s' < s) : attritionU vi s s' = vi - s' := by
  simp only [attritionU, not_lt.mpr h.le, h, ↓reduceIte]

/-- Simultaneous concession at `s` splits the object: `vᵢ / 2 - s`. -/
theorem attritionU_self (vi s : ℝ) : attritionU vi s s = vi / 2 - s := by
  simp [attritionU]

/-- Player 1's payoff at `(t₁, t₂)`. -/
@[simp] theorem warOfAttritionPayoff_zero (v : Fin 2 → ℝ) (x y : NNReal) :
    (warOfAttritionPayoff v).payoff 0 (prof2 x y) = attritionU (v 0) x y := rfl

/-- Player 2's payoff at `(t₁, t₂)`. -/
@[simp] theorem warOfAttritionPayoff_one (v : Fin 2 → ℝ) (x y : NNReal) :
    (warOfAttritionPayoff v).payoff 1 (prof2 x y) = attritionU (v 1) y x := rfl

/-- **Example 18.4** (O&R, p. 18). The payoffs: if player 1 concedes first, at `t₁ < t₂`, he
gets `-t₁` and player 2 gets `v₂ - t₁` (and symmetrically); if both concede at `t` each gets
`vᵢ / 2 - t`. -/
theorem example_18_4 (v : Fin 2 → ℝ) (x y : NNReal) :
    ((x : ℝ) < y → (warOfAttritionPayoff v).payoff 0 (prof2 x y) = -x ∧
        (warOfAttritionPayoff v).payoff 1 (prof2 x y) = v 1 - x) ∧
      ((y : ℝ) < x → (warOfAttritionPayoff v).payoff 0 (prof2 x y) = v 0 - y ∧
        (warOfAttritionPayoff v).payoff 1 (prof2 x y) = -y) ∧
      (x = y → (warOfAttritionPayoff v).payoff 0 (prof2 x y) = v 0 / 2 - x ∧
        (warOfAttritionPayoff v).payoff 1 (prof2 x y) = v 1 / 2 - y) := by
  simp only [warOfAttritionPayoff_zero, warOfAttritionPayoff_one]
  refine ⟨fun h => ⟨attritionU_of_lt h, attritionU_of_gt h⟩,
    fun h => ⟨attritionU_of_gt h, attritionU_of_lt h⟩, ?_⟩
  rintro rfl
  exact ⟨attritionU_self _ _, attritionU_self _ _⟩

/-- **Exercise 18.5** (O&R, p. 18). The war of attrition is a strategic game whose preferences
are represented by the payoffs of Example 18.4. -/
theorem exercise_18_5_1 (v : Fin 2 → ℝ) :
    (warOfAttrition v).IsPayoffRep (warOfAttritionPayoff v).payoff :=
  StrategicGame.ofPayoff_isPayoffRep _

/-- Best responses in the war of attrition: against a concession time `s'`, the time `s` is
optimal for a player with value `vᵢ > 0` iff he outlasts the other at a time `s'` not exceeding
his value, or concedes at once when `s' ≥ vᵢ`. -/
theorem attritionU_best_iff {vi : ℝ} (hv : 0 < vi) (s s' : NNReal) :
    (∀ r : NNReal, attritionU vi r s' ≤ attritionU vi s s') ↔
      (s' < s ∧ (s' : ℝ) ≤ vi) ∨ (s = 0 ∧ vi ≤ s') := by
  have hs := s.coe_nonneg
  have hs' := s'.coe_nonneg
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (s' + 1)
    rw [NNReal.coe_add, NNReal.coe_one, attritionU_of_gt (by linarith)] at h1
    rw [NNReal.coe_zero] at h0
    rcases lt_trichotomy (s : ℝ) s' with hlt | heq | hgt
    · rw [attritionU_of_lt hlt] at h0 h1
      rw [attritionU_of_lt (by linarith)] at h0
      right
      refine ⟨?_, by linarith⟩
      have : (s : ℝ) = 0 := by linarith
      exact NNReal.coe_eq_zero.mp this
    · rw [heq, attritionU_self] at h1
      linarith
    · rw [attritionU_of_gt hgt] at h0 h1
      left
      refine ⟨NNReal.coe_lt_coe.mp hgt, ?_⟩
      rcases hs'.lt_or_eq with hpos | hzero
      · rw [attritionU_of_lt hpos] at h0
        linarith
      · rw [← hzero]
        exact hv.le
  · rintro (⟨hlt, hle⟩ | ⟨rfl, hle⟩) r
    · rw [attritionU_of_gt (NNReal.coe_lt_coe.mpr hlt)]
      rcases lt_trichotomy (r : ℝ) s' with h | h | h
      · rw [attritionU_of_lt h]
        linarith [r.coe_nonneg]
      · rw [h, attritionU_self]
        linarith
      · rw [attritionU_of_gt h]
    · have hpos : (0 : ℝ) < s' := lt_of_lt_of_le hv hle
      rw [NNReal.coe_zero, attritionU_of_lt hpos]
      rcases lt_trichotomy (r : ℝ) s' with h | h | h
      · rw [attritionU_of_lt h]
        linarith [r.coe_nonneg]
      · rw [h, attritionU_self]
        linarith
      · rw [attritionU_of_gt h]
        linarith

/-- **Exercise 18.5** (O&R, p. 18). `(t₁, t₂)` is a Nash equilibrium of the war of attrition
iff player 1 concedes at once and `t₂ ≥ v₁`, or player 2 concedes at once and `t₁ ≥ v₂`. -/
theorem warOfAttrition_isNash_prof2_iff {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) (x y : NNReal) :
    (warOfAttrition v).IsNashEquilibrium (prof2 x y) ↔
      (x = 0 ∧ v 0 ≤ y) ∨ (y = 0 ∧ v 1 ≤ x) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  change ((∀ x' : NNReal, attritionU (v 0) x' y ≤ attritionU (v 0) x y) ∧
    ∀ y' : NNReal, attritionU (v 1) y' x ≤ attritionU (v 1) y x) ↔ _
  rw [attritionU_best_iff (hv 0), attritionU_best_iff (hv 1)]
  constructor
  · rintro ⟨⟨hyx, -⟩ | h0, ⟨hxy, -⟩ | h1⟩
    · exact absurd hyx (not_lt.mpr hxy.le)
    · exact Or.inr h1
    · exact Or.inl h0
    · exact Or.inl h0
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · have hy : (0 : ℝ) < y := lt_of_lt_of_le (hv 0) h
      refine ⟨Or.inr ⟨rfl, h⟩, Or.inl ⟨NNReal.coe_pos.mp hy, ?_⟩⟩
      rw [NNReal.coe_zero]
      exact (hv 1).le
    · have hx : (0 : ℝ) < x := lt_of_lt_of_le (hv 1) h
      refine ⟨Or.inl ⟨NNReal.coe_pos.mp hx, ?_⟩, Or.inr ⟨rfl, h⟩⟩
      rw [NNReal.coe_zero]
      exact (hv 0).le

/-- **Exercise 18.5** (O&R, p. 18). The set of Nash equilibria of the war of attrition is
`{(0, t₂) : t₂ ≥ v₁} ∪ {(t₁, 0) : t₁ ≥ v₂}`. -/
theorem exercise_18_5_2_set {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) :
    {t | (warOfAttrition v).IsNashEquilibrium t} =
      {t | t 0 = 0 ∧ v 0 ≤ t 1} ∪ {t | t 1 = 0 ∧ v 1 ≤ t 0} := by
  ext t
  have := warOfAttrition_isNash_prof2_iff hv (t 0) (t 1)
  rw [← eq_prof2 t] at this
  exact this

/-- **Exercise 18.5** (O&R, p. 18). In every Nash equilibrium of the war of attrition one of
the players concedes immediately. -/
theorem exercise_18_5_2 {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) {t : Profile fun _ : Fin 2 => NNReal}
    (h : (warOfAttrition v).IsNashEquilibrium t) : t 0 = 0 ∨ t 1 = 0 := by
  have h' : t ∈ {t | (warOfAttrition v).IsNashEquilibrium t} := h
  rw [exercise_18_5_2_set hv] at h'
  rcases h' with h' | h'
  · exact Or.inl h'.1
  · exact Or.inr h'.1

/-- **Exercise 18.5** (O&R, p. 18). Simultaneous concession is never an equilibrium; in
particular `(0, 0)` is not. -/
theorem exercise_18_5_no_tie {v : Fin 2 → ℝ} (hv : ∀ i, 0 < v i) (s : NNReal) :
    ¬(warOfAttrition v).IsNashEquilibrium (prof2 s s) := by
  rw [warOfAttrition_isNash_prof2_iff hv]
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · rw [NNReal.coe_zero] at h
    linarith [hv 0]
  · rw [NNReal.coe_zero] at h
    linarith [hv 1]

/-- An instance of Exercise 18.5: with values `v₁ = v₂ = 1`, `(0, 1)` is a Nash equilibrium. -/
theorem exercise_18_5_example :
    (warOfAttrition fun _ => 1).IsNashEquilibrium (prof2 (0 : NNReal) (1 : NNReal)) :=
  (warOfAttrition_isNash_prof2_iff (fun _ => one_pos) 0 1).mpr
    (Or.inl ⟨rfl, by rw [NNReal.coe_one]⟩)

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A location game

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.3 (pp. 18-19): Example 18.6
(a Hotelling location game of political candidates) and Exercise 19.1.

* **Citizens.** The distribution of favourite positions is given by its distribution function
  `F` (`IsCitizenCDF`: continuous, nondecreasing, strictly increasing on `[0, 1]`, `F 0 = 0`,
  `F 1 = 1`); a positive continuous density on `[0, 1]` yields such an `F`
  (`isCitizenCDF_of_density`), the uniform distribution is `isCitizenCDF_uniform`. The mass of
  a set of citizens is the Stieltjes measure of `F` (`citizenMeasure`).
* **Votes** (Example 18.6). Actions are `LocAction = Option [0, 1]` (`none` = stay out). A
  candidate at `p` attracts the citizens whose favourite positions are strictly closer to `p`
  than to every other position taken (`locRegion`), shared equally among the `k` candidates at
  `p` (`locVotes`, `locCount`). The region lies between the midpoints with the neighbouring
  positions (`locLo`, `locHi`; `Ioo_subset_locRegion`, `locRegion_subset_Icc`), so its mass is
  `F (locHi) - F (locLo)` (`citizenMeasure_locRegion`, `example_18_6`).
* **The game** (Exercise 19.1 [1]). Winners are the candidates with the most votes
  (`IsLocWinner`, `IsLocUniqueWinner`); preferences are represented by the rank `locRank`
  (unique winner `3` ≻ tie for first place `2` ≻ stay out `1` ≻ enter and lose `0`), and
  `locationGame ι hF` is the strategic game (`exercise_19_1_1`, `locationGame_isNash_iff`).
* **Deviations** (any finite set of people): in a Nash equilibrium every candidate wins
  (`isLocWinner_of_isNash`); nobody entering, or all candidates at one position with someone
  out, is not an equilibrium (`not_isNash_of_forall_none`, `not_isNash_of_common`); all
  `n ≥ 2` people at `p` is not an equilibrium unless `F p = 1/2` and `n = 2`
  (`not_isNash_allAt_of_lt`, `not_isNash_allAt_of_gt`, by continuity of `F`); a lone candidate
  at an extreme position gains by moving inwards (`not_isNash_leftmost`,
  `not_isNash_rightmost`), which excludes two distinct positions when `n ≤ 3`
  (`not_isNash_of_two_positions`).
* **Exercise 19.1 [2]-[3].** For `n = 2` the unique Nash equilibrium is `(m, m)` with `m` the
  median, `F m = 1/2` (`exercise_19_1_2`, `exercise_19_1_2_set`; `exists_citizenMedian`,
  `citizenMedian_unique`); for `n = 3` there is none (`exercise_19_1_3`,
  `exercise_19_1_3_set`); the uniform case is `exercise_19_1_uniform`.

Departures (see `docs/corrections.md`): the book ranks only four classes of outcomes, and we
assume indifference within each class (`locRank`); the primitive is the distribution function
`F` rather than the density `f` (with the bridge `isCitizenCDF_of_density`); citizens equidistant
between two positions vote for neither (a null set). MWG's ice-cream game
(`exercise_8_D_5b`) has forced entry and vote-share payoffs, a different model.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

/-! ### The distribution of favourite positions -/

/-- The distribution of the citizens' favourite positions (O&R, Example 18.6, p. 19), given by
its cumulative distribution function `F` (`F x` is the mass of citizens with favourite position
at most `x`): `F` is continuous and nondecreasing, strictly increasing on `[0, 1]` (the density
is positive there), `F 0 = 0` and `F 1 = 1`. A positive continuous density yields such an `F`
(`isCitizenCDF_of_density`). -/
structure IsCitizenCDF (F : ℝ → ℝ) : Prop where
  /-- `F` is continuous (no atoms). -/
  continuous : Continuous F
  /-- `F` is nondecreasing. -/
  monotone : Monotone F
  /-- `F` is strictly increasing on `[0, 1]`. -/
  strictMonoOn : StrictMonoOn F (Set.Icc 0 1)
  /-- No citizen has a favourite position below `0`. -/
  map_zero : F 0 = 0
  /-- Every citizen has a favourite position at most `1`. -/
  map_one : F 1 = 1

/-- The uniform distribution on `[0, 1]` (density `f = 1`): `F x = max 0 (min x 1)`. -/
theorem isCitizenCDF_uniform : IsCitizenCDF fun x => max 0 (min x 1) where
  continuous := continuous_const.max (continuous_id.min continuous_const)
  monotone _ _ h := max_le_max le_rfl (min_le_min h le_rfl)
  strictMonoOn x hx y hy h := by
    simp only
    rw [min_eq_left hx.2, min_eq_left hy.2, max_eq_right hx.1, max_eq_right hy.1]
    exact h
  map_zero := by norm_num
  map_one := by norm_num

/-- **Example 18.6** (O&R, p. 19), the book's primitive. A density `f` on `[0, 1]`, continuous
and positive there, with total mass `1`, yields the distribution function
`F x = ∫₀^{max 0 (min x 1)} f` satisfying `IsCitizenCDF`. -/
theorem isCitizenCDF_of_density {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x) (h1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    IsCitizenCDF fun x => ∫ t in (0 : ℝ)..(max 0 (min x 1)), f t := by
  have hclamp : ∀ x : ℝ, max 0 (min x 1) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hint : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable f MeasureTheory.volume a b := fun a ha b hb =>
    (hf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hsm : StrictMonoOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
    have hsub := intervalIntegral.integral_interval_sub_left (hint 0 h0 y hy) (hint 0 h0 x hx)
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (hint x hx y hy)
      (fun t ht => hpos t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩) hxy
    simp only
    linarith
  have hcl : ∀ x ∈ Set.Icc (0 : ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 1) (f := f) (by
          rw [Set.uIcc_of_le zero_le_one]
          exact hf.integrableOn_Icc)
      rwa [Set.uIcc_of_le zero_le_one] at this
    exact hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
  · intro x y hxy
    exact hsm.monotoneOn (hclamp x) (hclamp y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  · intro x hx y hy hxy
    simp only [hcl x hx, hcl y hy]
    exact hsm hx hy hxy
  · simp
  · simpa using h1

variable {F : ℝ → ℝ}

/-- `F` as a Stieltjes function (monotone and right-continuous). -/
def citizenStieltjes (hF : IsCitizenCDF F) : StieltjesFunction ℝ where
  toFun := F
  mono' := hF.monotone
  right_continuous' _ := hF.continuous.continuousWithinAt

theorem citizenStieltjes_coe (hF : IsCitizenCDF F) : ⇑(citizenStieltjes hF) = F :=
  rfl

/-- The measure of citizens' favourite positions: the Stieltjes measure of `F`, so that the mass
of `(a, b]` is `F b - F a`. -/
noncomputable def citizenMeasure (hF : IsCitizenCDF F) : MeasureTheory.Measure ℝ :=
  (citizenStieltjes hF).measure

/-- The citizens with favourite position in `(a, b)` have mass `F b - F a` (no atoms). -/
theorem citizenMeasure_Ioo (hF : IsCitizenCDF F) (a b : ℝ) :
    citizenMeasure hF (Set.Ioo a b) = ENNReal.ofReal (F b - F a) := by
  rw [citizenMeasure, StieltjesFunction.measure_Ioo, citizenStieltjes_coe,
    hF.continuous.continuousWithinAt.leftLim_eq]

/-- The citizens with favourite position in `[a, b]` have mass `F b - F a` (no atoms). -/
theorem citizenMeasure_Icc (hF : IsCitizenCDF F) (a b : ℝ) :
    citizenMeasure hF (Set.Icc a b) = ENNReal.ofReal (F b - F a) := by
  rw [citizenMeasure, StieltjesFunction.measure_Icc, citizenStieltjes_coe,
    hF.continuous.continuousWithinAt.leftLim_eq]

/-- The whole population, with favourite positions in `[0, 1]`, has mass `1`. -/
theorem citizenMeasure_Icc_zero_one (hF : IsCitizenCDF F) :
    citizenMeasure hF (Set.Icc 0 1) = 1 := by
  rw [citizenMeasure_Icc, hF.map_zero, hF.map_one]
  norm_num

/-! ### The citizens attracted by a position -/

/-- A citizen with favourite position `x` is strictly closer to `p` than to `q < p` iff `x` lies
to the right of the midpoint `(q + p) / 2`. -/
theorem abs_sub_lt_abs_sub_iff_of_lt {p q x : ℝ} (h : q < p) :
    |x - p| < |x - q| ↔ (q + p) / 2 < x := by
  rw [← sq_lt_sq]
  constructor <;> intro hx <;> nlinarith

/-- A citizen with favourite position `x` is strictly closer to `p` than to `q > p` iff `x` lies
to the left of the midpoint `(p + q) / 2`. -/
theorem abs_sub_lt_abs_sub_iff_of_gt {p q x : ℝ} (h : p < q) :
    |x - p| < |x - q| ↔ x < (p + q) / 2 := by
  rw [← sq_lt_sq]
  constructor <;> intro hx <;> nlinarith

/-- The citizens attracted by a candidate at `p` when the set of positions taken is `S` (O&R,
Example 18.6, p. 19): those whose favourite position (in `[0, 1]`) is strictly closer to `p`
than to every other position taken. -/
def locRegion (S : Finset ℝ) (p : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 1 ∧ ∀ q ∈ S, q ≠ p → |x - p| < |x - q|}

/-- The left end of the region attracted by `p`: the largest midpoint `(q + p) / 2` with a
position `q < p`, or `0` if there is none. -/
noncomputable def locLo (S : Finset ℝ) (p : ℝ) : ℝ :=
  (insert 0 ((S.filter (· < p)).image fun q => (q + p) / 2)).max' (Finset.insert_nonempty _ _)

/-- The right end of the region attracted by `p`: the smallest midpoint `(p + q) / 2` with a
position `q > p`, or `1` if there is none. -/
noncomputable def locHi (S : Finset ℝ) (p : ℝ) : ℝ :=
  (insert 1 ((S.filter (p < ·)).image fun q => (p + q) / 2)).min' (Finset.insert_nonempty _ _)

variable {S S' : Finset ℝ} {p q x y : ℝ}

theorem zero_le_locLo : 0 ≤ locLo S p :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem mid_le_locLo (hq : q ∈ S) (h : q < p) : (q + p) / 2 ≤ locLo S p := by
  unfold locLo
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, h⟩, rfl⟩)

theorem locLo_le (h0 : 0 ≤ x) (h : ∀ q ∈ S, q < p → (q + p) / 2 ≤ x) : locLo S p ≤ x := by
  refine Finset.max'_le _ _ _ fun z hz => ?_
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact h0
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    exact h q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2

theorem locHi_le_one : locHi S p ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem locHi_le_mid (hq : q ∈ S) (h : p < q) : locHi S p ≤ (p + q) / 2 := by
  unfold locHi
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, h⟩, rfl⟩)

theorem le_locHi (h1 : x ≤ 1) (h : ∀ q ∈ S, p < q → x ≤ (p + q) / 2) : x ≤ locHi S p := by
  refine Finset.le_min' _ _ _ fun z hz => ?_
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact h1
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    exact h q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2

/-- With no position to the left of `p`, the region of `p` starts at `0`. -/
theorem locLo_eq_zero (h : ∀ q ∈ S, ¬q < p) : locLo S p = 0 :=
  le_antisymm (locLo_le le_rfl fun q hq h' => absurd h' (h q hq)) zero_le_locLo

/-- If `q` is the nearest position to the left of `p`, the region of `p` starts at
`(q + p) / 2`. -/
theorem locLo_eq_mid (hq : q ∈ S) (hqp : q < p) (hmax : ∀ r ∈ S, r < p → r ≤ q)
    (h0 : 0 ≤ q + p) : locLo S p = (q + p) / 2 :=
  le_antisymm (locLo_le (by linarith) fun r hr hrp => by linarith [hmax r hr hrp])
    (mid_le_locLo hq hqp)

/-- With no position to the right of `p`, the region of `p` ends at `1`. -/
theorem locHi_eq_one (h : ∀ q ∈ S, ¬p < q) : locHi S p = 1 :=
  le_antisymm locHi_le_one (le_locHi le_rfl fun q hq h' => absurd h' (h q hq))

/-- If `q` is the nearest position to the right of `p`, the region of `p` ends at
`(p + q) / 2`. -/
theorem locHi_eq_mid (hq : q ∈ S) (hpq : p < q) (hmin : ∀ r ∈ S, p < r → q ≤ r)
    (h2 : p + q ≤ 2) : locHi S p = (p + q) / 2 :=
  le_antisymm (locHi_le_mid hq hpq)
    (le_locHi (by linarith) fun r hr hpr => by linarith [hmin r hr hpr])

/-- The left end of the region of `p` only depends on the positions in `[y, p)` when `y < p` is
a position. -/
theorem locLo_le_locLo (hy : y ∈ S') (hyp : y < p) (hS : ∀ r ∈ S, y ≤ r → r < p → r ∈ S') :
    locLo S p ≤ locLo S' p :=
  locLo_le zero_le_locLo fun r hr hrp => by
    by_cases h : y ≤ r
    · exact mid_le_locLo (hS r hr h hrp) hrp
    · exact le_trans (by linarith) (mid_le_locLo hy hyp)

/-- The right end of the region of `p` only depends on the positions to the right of `p`. -/
theorem locHi_le_locHi (hS : ∀ r ∈ S, p < r → r ∈ S') : locHi S' p ≤ locHi S p :=
  le_locHi locHi_le_one fun _ hq hpq => locHi_le_mid (hS _ hq hpq) hpq

/-- The left end of the region of `p` only depends on the positions to the left of `p`. -/
theorem locLo_le_locLo_of_subset (hS : ∀ r ∈ S, r < p → r ∈ S') : locLo S p ≤ locLo S' p :=
  locLo_le zero_le_locLo fun r hr hrp => mid_le_locLo (hS r hr hrp) hrp

/-- The right end of the region of `p` only depends on the positions in `(p, y]` when `y > p` is
a position. -/
theorem locHi_le_locHi_of_near (hy : y ∈ S') (hpy : p < y)
    (hS : ∀ r ∈ S, p < r → r ≤ y → r ∈ S') : locHi S' p ≤ locHi S p :=
  le_locHi locHi_le_one fun r hr hpr => by
    by_cases h : r ≤ y
    · exact locHi_le_mid (hS r hr hpr h) hpr
    · exact (locHi_le_mid hy hpy).trans (by linarith)

/-- The region of `p` is an interval: it ends to the right of where it starts when `p` lies in
`[0, 1]`. -/
theorem locLo_le_locHi (hp : p ∈ Set.Icc (0 : ℝ) 1) : locLo S p ≤ locHi S p :=
  locLo_le (le_locHi zero_le_one fun _ _ hpq => by linarith [hp.1])
    fun _ _ hqp => le_locHi (by linarith [hp.2]) fun _ _ hpr => by linarith

/-- The open interval between the ends is attracted by `p`. -/
theorem Ioo_subset_locRegion : Set.Ioo (locLo S p) (locHi S p) ⊆ locRegion S p := by
  intro x hx
  refine ⟨⟨zero_le_locLo.trans hx.1.le, hx.2.le.trans locHi_le_one⟩, fun q hq hqp => ?_⟩
  rcases lt_or_gt_of_ne hqp with h | h
  · exact (abs_sub_lt_abs_sub_iff_of_lt h).2 ((mid_le_locLo hq h).trans_lt hx.1)
  · exact (abs_sub_lt_abs_sub_iff_of_gt h).2 (hx.2.trans_le (locHi_le_mid hq h))

/-- The region attracted by `p` lies between the ends. -/
theorem locRegion_subset_Icc : locRegion S p ⊆ Set.Icc (locLo S p) (locHi S p) := by
  rintro x ⟨hx, hS⟩
  refine ⟨locLo_le hx.1 fun q hq hqp => ?_, le_locHi hx.2 fun q hq hpq => ?_⟩
  · exact ((abs_sub_lt_abs_sub_iff_of_lt hqp).1 (hS q hq hqp.ne)).le
  · exact ((abs_sub_lt_abs_sub_iff_of_gt hpq).1 (hS q hq hpq.ne')).le

/-- The mass of the citizens attracted by `p` is `F (locHi S p) - F (locLo S p)` (the citizens
equidistant from two positions form a null set). -/
theorem citizenMeasure_locRegion (hF : IsCitizenCDF F) :
    citizenMeasure hF (locRegion S p) = ENNReal.ofReal (F (locHi S p) - F (locLo S p)) :=
  le_antisymm ((MeasureTheory.measure_mono locRegion_subset_Icc).trans_eq
      (citizenMeasure_Icc hF _ _))
    ((citizenMeasure_Ioo hF _ _).symm.trans_le (MeasureTheory.measure_mono Ioo_subset_locRegion))

/-- The vote share of the citizens attracted by `p`, as a real number. -/
theorem citizenMeasure_locRegion_toReal (hF : IsCitizenCDF F) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (citizenMeasure hF (locRegion S p)).toReal = F (locHi S p) - F (locLo S p) := by
  rw [citizenMeasure_locRegion, ENNReal.toReal_ofReal
    (sub_nonneg.2 (hF.monotone (locLo_le_locHi hp)))]

/-! ### The location game (Example 18.6) -/

/-- A person's action in the location game (O&R, Example 18.6, p. 18): `none` is "stay out",
`some p` is "become a candidate at position `p ∈ [0, 1]`". -/
abbrev LocAction : Type := Option (Set.Icc (0 : ℝ) 1)

variable {ι : Type*} [Fintype ι]

/-- The set of positions taken by the candidates in the profile `a`. -/
noncomputable def locPos (a : ι → LocAction) : Finset ℝ :=
  Finset.univ.biUnion fun j => ((a j).map Subtype.val).toFinset

theorem mem_locPos {a : ι → LocAction} {r : ℝ} :
    r ∈ locPos a ↔ ∃ j q, a j = some q ∧ (q : ℝ) = r := by
  simp only [locPos, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
    Option.mem_def, Option.map_eq_some_iff]

theorem mem_locPos_of {a : ι → LocAction} {j : ι} {q : Set.Icc (0 : ℝ) 1} (h : a j = some q) :
    (q : ℝ) ∈ locPos a :=
  mem_locPos.2 ⟨j, q, h, rfl⟩

theorem mem_Icc_of_mem_locPos {a : ι → LocAction} {r : ℝ} (hr : r ∈ locPos a) :
    r ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, q, -, rfl⟩ := mem_locPos.1 hr
  exact q.2

/-- The number of candidates who take the same action as `i` (for a candidate: the `k` of the
book, the number of candidates at his position). -/
noncomputable def locCount (a : ι → LocAction) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => a j = a i).card

theorem locCount_pos (a : ι → LocAction) (i : ι) : 0 < locCount a i :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- **Example 18.6** (O&R, pp. 18-19). The votes of person `i`: `0` if he stays out; if he is a
candidate at `p`, the mass of the citizens whose favourite positions are closer to `p` than to
any other position taken, divided by the number `k` of candidates at `p`. -/
noncomputable def locVotes (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : ℝ :=
  (a i).elim 0 fun p => (citizenMeasure hF (locRegion (locPos a) p)).toReal / locCount a i

theorem locVotes_of_eq_none (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (h : a i = none) : locVotes hF a i = 0 := by
  rw [locVotes, h]
  rfl

/-- The votes of a candidate at `p`, in terms of the ends of his region. -/
theorem locVotes_of_eq_some (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    {p : Set.Icc (0 : ℝ) 1} (h : a i = some p) :
    locVotes hF a i =
      (F (locHi (locPos a) p) - F (locLo (locPos a) p)) / locCount a i := by
  rw [locVotes, h, Option.elim_some, citizenMeasure_locRegion_toReal hF p.2]

/-- Candidates at the same position share its votes equally. -/
theorem locVotes_congr (hF : IsCitizenCDF F) {a : ι → LocAction} {i j : ι} (h : a i = a j) :
    locVotes hF a i = locVotes hF a j := by
  unfold locVotes locCount
  rw [h]

/-- **Example 18.6** (O&R, p. 19). The winners: candidates whose votes are at least those of
every candidate. -/
def IsLocWinner (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : Prop :=
  a i ≠ none ∧ ∀ j, a j ≠ none → locVotes hF a j ≤ locVotes hF a i

/-- **Example 18.6** (O&R, p. 19). The unique winner: a winner whose votes exceed those of every
other candidate. -/
def IsLocUniqueWinner (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : Prop :=
  IsLocWinner hF a i ∧ ∀ j, j ≠ i → a j ≠ none → locVotes hF a j < locVotes hF a i

open Classical in
/-- **Exercise 19.1** (O&R, p. 19). The rank of person `i`'s outcome, a payoff representation of
his preferences: `3` for the unique winner, `2` for a tie for first place, `1` for staying out
and `0` for entering and losing. Outcomes within a class are indifferent (an assumption: the
book only ranks the four classes). -/
noncomputable def locRank (hF : IsCitizenCDF F) (a : ι → LocAction) (i : ι) : ℝ :=
  if a i = none then 1 else if IsLocUniqueWinner hF a i then 3 else
    if IsLocWinner hF a i then 2 else 0

theorem locRank_of_eq_none (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (h : a i = none) : locRank hF a i = 1 := by
  simp only [locRank, h, ↓reduceIte]

theorem locRank_of_isLocUniqueWinner (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (h : IsLocUniqueWinner hF a i) : locRank hF a i = 3 := by
  simp only [locRank, h.1.1, h, ↓reduceIte]

theorem locRank_of_tie (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    (hw : IsLocWinner hF a i) (hu : ¬IsLocUniqueWinner hF a i) : locRank hF a i = 2 := by
  simp only [locRank, hw.1, hw, hu, ↓reduceIte]

theorem locRank_of_lose (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι} (hi : a i ≠ none)
    (hw : ¬IsLocWinner hF a i) : locRank hF a i = 0 := by
  have hu : ¬IsLocUniqueWinner hF a i := fun h => hw h.1
  simp only [locRank, hi, hw, hu, ↓reduceIte]

/-- A candidate who is matched by another candidate's votes is not the unique winner: his rank
is at most `2`. -/
theorem locRank_le_two (hF : IsCitizenCDF F) {a : ι → LocAction} {i k : ι} (hi : a i ≠ none)
    (hk : k ≠ i) (hka : a k ≠ none) (hv : locVotes hF a i ≤ locVotes hF a k) :
    locRank hF a i ≤ 2 := by
  have hu : ¬IsLocUniqueWinner hF a i := fun h => (h.2 k hk hka).not_ge hv
  by_cases hw : IsLocWinner hF a i
  · rw [locRank_of_tie hF hw hu]
  · rw [locRank_of_lose hF hi hw]
    norm_num

/-- A candidate whose votes exceed those of every other candidate has rank `3`. -/
theorem locRank_eq_three (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι} (hi : a i ≠ none)
    (h : ∀ j, j ≠ i → a j ≠ none → locVotes hF a j < locVotes hF a i) :
    locRank hF a i = 3 := by
  refine locRank_of_isLocUniqueWinner hF ⟨⟨hi, fun j hj => ?_⟩, h⟩
  by_cases hji : j = i
  · rw [hji]
  · exact (h j hji hj).le

/-- A candidate tied with another candidate whose votes are maximal has rank `2`. -/
theorem locRank_eq_two (hF : IsCitizenCDF F) {a : ι → LocAction} {i k : ι}
    (hw : IsLocWinner hF a i) (hk : k ≠ i) (hka : a k ≠ none)
    (hv : locVotes hF a i ≤ locVotes hF a k) : locRank hF a i = 2 :=
  locRank_of_tie hF hw fun h => (h.2 k hk hka).not_ge hv

/-- A candidate with fewer votes than another candidate has rank `0`. -/
theorem locRank_eq_zero (hF : IsCitizenCDF F) {a : ι → LocAction} {i k : ι} (hi : a i ≠ none)
    (hka : a k ≠ none) (hv : locVotes hF a i < locVotes hF a k) : locRank hF a i = 0 :=
  locRank_of_lose hF hi fun h => (h.2 k hka).not_gt hv

variable (ι) in
/-- **Exercise 19.1** (O&R, p. 19). The location game of Example 18.6 as a strategic game: the
players are the `n` people `ι`, the actions are `{Out} ∪ [0, 1]` (`LocAction`), and the
preferences are represented by `locRank`. -/
noncomputable def locationGame (hF : IsCitizenCDF F) : StrategicGame ι fun _ => LocAction :=
  StrategicGame.ofPayoff ⟨fun i a => locRank hF a i⟩

/-- **Exercise 19.1** (O&R, p. 19). In the location game, `a ≿ᵢ b` iff `i`'s rank at `a` is at
least his rank at `b`; the ranks are `3` (unique winner), `2` (tie for first place), `1` (out)
and `0` (enter and lose), so that each person prefers to be the unique winner than to tie, to
tie than to stay out, and to stay out than to enter and lose. -/
theorem exercise_19_1_1 (hF : IsCitizenCDF F) (i : ι) :
    (∀ a b, (locationGame ι hF).pref i a b ↔ locRank hF b i ≤ locRank hF a i) ∧
      (∀ a, IsLocUniqueWinner hF a i → locRank hF a i = 3) ∧
      (∀ a, IsLocWinner hF a i → ¬IsLocUniqueWinner hF a i → locRank hF a i = 2) ∧
      (∀ a : ι → LocAction, a i = none → locRank hF a i = 1) ∧
      (∀ a : ι → LocAction, a i ≠ none → ¬IsLocWinner hF a i → locRank hF a i = 0) :=
  ⟨fun _ _ => Iff.rfl, fun _ => locRank_of_isLocUniqueWinner hF,
    fun _ => locRank_of_tie hF, fun _ => locRank_of_eq_none hF, fun _ => locRank_of_lose hF⟩

/-- **Exercise 19.1** (O&R, p. 19). A profile is a Nash equilibrium of the location game iff no
person can raise his rank by a unilateral change of action. -/
theorem locationGame_isNash_iff [DecidableEq ι] (hF : IsCitizenCDF F) (a : ι → LocAction) :
    (locationGame ι hF).IsNashEquilibrium a ↔
      ∀ i (x : LocAction), locRank hF (update a i x) i ≤ locRank hF a i :=
  StrategicGame.isNashEquilibrium_ofPayoff_iff_le _ _

/-! ### Profitable deviations in the location game -/

/-- In a Nash equilibrium every candidate is a winner: a losing candidate prefers to stay out. -/
theorem isLocWinner_of_isNash (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i : ι} (hi : a i ≠ none) :
    IsLocWinner hF a i := by
  classical
  by_contra hw
  have h := (locationGame_isNash_iff hF a).1 hN i none
  rw [locRank_of_eq_none hF (update_self i none a), locRank_of_lose hF hi hw] at h
  norm_num at h

/-- In a Nash equilibrium all candidates receive the same votes. -/
theorem locVotes_eq_of_isNash (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i j : ι} (hi : a i ≠ none)
    (hj : a j ≠ none) : locVotes hF a j = locVotes hF a i :=
  le_antisymm ((isLocWinner_of_isNash hF hN hi).2 j hj) ((isLocWinner_of_isNash hF hN hj).2 i hi)

/-- If nobody is a candidate, entering makes a person the unique winner: no Nash equilibrium. -/
theorem not_isNash_of_forall_none [Nonempty ι] (hF : IsCitizenCDF F)
    {a : ι → LocAction} (h : ∀ j, a j = none) : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  classical
  intro hN
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hd := (locationGame_isNash_iff hF a).1 hN i (some ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)
  have h3 : locRank hF (update a i (some ⟨0, Set.left_mem_Icc.2 zero_le_one⟩)) i = 3 :=
    locRank_eq_three hF (by simp) fun j hj hja => absurd (h j) (by rwa [update_of_ne hj] at hja)
  rw [h3, locRank_of_eq_none hF (h i)] at hd
  norm_num at hd

/-- If all candidates share the position `p` and someone stays out, he can enter at `p` and tie
for first place: no Nash equilibrium. -/
theorem not_isNash_of_common (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p : Set.Icc (0 : ℝ) 1} (hc : ∀ j, a j = none ∨ a j = some p) {i k : ι} (hi : a i = none)
    (hk : a k = some p) : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  have hki : k ≠ i := by
    rintro rfl
    rw [hi] at hk
    exact Option.some_ne_none p hk.symm
  obtain ⟨a', ha'⟩ : ∃ a', a' = update a i (some p) := ⟨_, rfl⟩
  have hai : a' i = some p := by rw [ha', update_self]
  have hak : a' k = some p := by rw [ha', update_of_ne hki]; exact hk
  have hall : ∀ j, a' j ≠ none → a' j = some p := by
    intro j hj
    by_cases hji : j = i
    · rw [hji, hai]
    · rw [ha', update_of_ne hji] at hj ⊢
      exact (hc j).resolve_left hj
  have hw : IsLocWinner hF a' i :=
    ⟨by rw [hai]; simp, fun j hj => (locVotes_congr hF ((hall j hj).trans hai.symm)).le⟩
  have h2 :=
    locRank_eq_two hF hw hki (by rw [hak]; simp) (locVotes_congr hF (hai.trans hak.symm)).le
  have hd := (locationGame_isNash_iff hF a).1 hN i (some p)
  rw [← ha', h2, locRank_of_eq_none hF hi] at hd
  norm_num at hd

/-! #### All people at one position -/

/-- If everybody is at `p` and `i` moves to `q ≠ p`, the positions taken are `q` and `p`. -/
theorem mem_locPos_update_allAt {a : ι → LocAction} {p q : Set.Icc (0 : ℝ) 1}
    (ha : ∀ j, a j = some p) [DecidableEq ι] {i k : ι} (hki : k ≠ i) (r : ℝ) :
    r ∈ locPos (update a i (some q)) ↔ r = q ∨ r = p := by
  rw [mem_locPos]
  constructor
  · rintro ⟨j, s, hs, rfl⟩
    by_cases hji : j = i
    · rw [hji, update_self] at hs
      left
      rw [Option.some.inj hs]
    · rw [update_of_ne hji, ha j] at hs
      right
      rw [Option.some.inj hs]
  · rintro (rfl | rfl)
    · exact ⟨i, q, update_self _ _ _, rfl⟩
    · exact ⟨k, p, by rw [update_of_ne hki, ha k], rfl⟩

/-- If everybody is at `p` and `i` moves to `q ≠ p`, he is alone at `q`. -/
theorem locCount_update_allAt_self [DecidableEq ι] {a : ι → LocAction} {p q : Set.Icc (0 : ℝ) 1}
    (ha : ∀ j, a j = some p) (hqp : q ≠ p) (i : ι) : locCount (update a i (some q)) i = 1 := by
  rw [locCount, Finset.card_eq_one]
  refine ⟨i, Finset.ext fun j => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, update_self]
  constructor
  · intro hj
    by_contra hji
    rw [update_of_ne hji, ha j] at hj
    exact hqp (Option.some.inj hj).symm
  · rintro rfl
    exact update_self _ _ _

/-- If everybody is at `p` and `i` moves to `q ≠ p`, the other `n - 1` people remain at `p`. -/
theorem locCount_update_allAt_other [DecidableEq ι] {a : ι → LocAction}
    {p q : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hqp : q ≠ p) {i k : ι} (hki : k ≠ i) :
    locCount (update a i (some q)) k = Fintype.card ι - 1 := by
  rw [locCount, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
    update_of_ne hki, ha k]
  constructor
  · rintro hj rfl
    rw [update_self] at hj
    exact hqp (Option.some.inj hj)
  · intro hji
    rw [update_of_ne hji, ha j]

/-- If everybody is at `p` and `i` moves to `q < p`, then `i` receives `F ((q + p) / 2)` and
each of the others `(1 - F ((q + p) / 2)) / (n - 1)`. -/
theorem locVotes_update_allAt_left [DecidableEq ι] (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p q : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hqp : (q : ℝ) < p) {i k : ι}
    (hki : k ≠ i) :
    locVotes hF (update a i (some q)) i = F ((q + p) / 2) ∧
      ∀ j, j ≠ i → locVotes hF (update a i (some q)) j =
        (1 - F ((q + p) / 2)) / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have hqp' : q ≠ p := fun h => hqp.ne (congrArg Subtype.val h)
  have hmem := mem_locPos_update_allAt (q := q) ha hki
  have hqS : (q : ℝ) ∈ locPos (update a i (some q)) := (hmem q).2 (Or.inl rfl)
  have hpS : (p : ℝ) ∈ locPos (update a i (some q)) := (hmem p).2 (Or.inr rfl)
  have hloq : locLo (locPos (update a i (some q))) q = 0 := by
    refine locLo_eq_zero fun r hr hrq => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_irrefl _ hrq
    · exact lt_asymm hqp hrq
  have hhiq : locHi (locPos (update a i (some q))) q = (q + p) / 2 := by
    refine locHi_eq_mid hpS hqp (fun r hr hqr => ?_) (by linarith [q.2.2, p.2.2])
    rcases (hmem r).1 hr with rfl | rfl
    · exact absurd hqr (lt_irrefl _)
    · exact le_rfl
  have hlop : locLo (locPos (update a i (some q))) p = (q + p) / 2 := by
    refine locLo_eq_mid hqS hqp (fun r hr hrp => ?_) (by linarith [q.2.1, p.2.1])
    rcases (hmem r).1 hr with rfl | rfl
    · exact le_rfl
    · exact absurd hrp (lt_irrefl _)
  have hhip : locHi (locPos (update a i (some q))) p = 1 := by
    refine locHi_eq_one fun r hr hpr => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_asymm hqp hpr
    · exact lt_irrefl _ hpr
  refine ⟨?_, fun j hji => ?_⟩
  · rw [locVotes_of_eq_some hF (update_self _ _ _), locCount_update_allAt_self ha hqp' i, hloq,
      hhiq, hF.map_zero]
    simp
  · have hj : update a i (some q) j = some p := by rw [update_of_ne hji, ha j]
    rw [locVotes_of_eq_some hF hj, locCount_update_allAt_other ha hqp' hji, hlop, hhip,
      hF.map_one]

/-- If everybody is at `p` and `i` moves to `q > p`, then `i` receives `1 - F ((p + q) / 2)` and
each of the others `F ((p + q) / 2) / (n - 1)`. -/
theorem locVotes_update_allAt_right [DecidableEq ι] (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p q : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hpq : (p : ℝ) < q) {i k : ι}
    (hki : k ≠ i) :
    locVotes hF (update a i (some q)) i = 1 - F ((p + q) / 2) ∧
      ∀ j, j ≠ i → locVotes hF (update a i (some q)) j =
        F ((p + q) / 2) / ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  have hqp' : q ≠ p := fun h => hpq.ne' (congrArg Subtype.val h)
  have hmem := mem_locPos_update_allAt (q := q) ha hki
  have hqS : (q : ℝ) ∈ locPos (update a i (some q)) := (hmem q).2 (Or.inl rfl)
  have hpS : (p : ℝ) ∈ locPos (update a i (some q)) := (hmem p).2 (Or.inr rfl)
  have hloq : locLo (locPos (update a i (some q))) q = (p + q) / 2 := by
    refine locLo_eq_mid hpS hpq (fun r hr hrq => ?_) (by linarith [q.2.1, p.2.1])
    rcases (hmem r).1 hr with rfl | rfl
    · exact absurd hrq (lt_irrefl _)
    · exact le_rfl
  have hhiq : locHi (locPos (update a i (some q))) q = 1 := by
    refine locHi_eq_one fun r hr hqr => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_irrefl _ hqr
    · exact lt_asymm hpq hqr
  have hlop : locLo (locPos (update a i (some q))) p = 0 := by
    refine locLo_eq_zero fun r hr hrp => ?_
    rcases (hmem r).1 hr with rfl | rfl
    · exact lt_asymm hpq hrp
    · exact lt_irrefl _ hrp
  have hhip : locHi (locPos (update a i (some q))) p = (p + q) / 2 := by
    refine locHi_eq_mid hqS hpq (fun r hr hpr => ?_) (by linarith [q.2.2, p.2.2])
    rcases (hmem r).1 hr with rfl | rfl
    · exact le_rfl
    · exact absurd hpr (lt_irrefl _)
  refine ⟨?_, fun j hji => ?_⟩
  · rw [locVotes_of_eq_some hF (update_self _ _ _), locCount_update_allAt_self ha hqp' i, hloq,
      hhiq, hF.map_one]
    simp
  · have hj : update a i (some q) j = some p := by rw [update_of_ne hji, ha j]
    rw [locVotes_of_eq_some hF hj, locCount_update_allAt_other ha hqp' hji, hlop, hhip,
      hF.map_zero]
    simp

/-- If all `n ≥ 2` people are candidates at `p` and `n F(p) > 1`, a candidate who moves slightly
to the left of `p` becomes the unique winner: no Nash equilibrium. -/
theorem not_isNash_allAt_of_lt (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hn : 2 ≤ Fintype.card ι)
    (hp : 1 < (Fintype.card ι : ℝ) * F p) : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hki : k ≠ i := hik.symm
  have hold : locRank hF a i ≤ 2 :=
    locRank_le_two hF (by rw [ha i]; simp) hki (by rw [ha k]; simp)
      (locVotes_congr hF ((ha i).trans (ha k).symm)).le
  have hp0 : 0 < (p : ℝ) := by
    rcases p.2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hF.map_zero, mul_zero] at hp
      norm_num at hp
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t, 1 < (Fintype.card ι : ℝ) * F t ∧ (p : ℝ) / 2 < t ∧ t < p := by
    have h1 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Iio (p : ℝ)), 1 < (Fintype.card ι : ℝ) * F t :=
      (((continuous_const.mul hF.continuous).tendsto (p : ℝ)).eventually_const_lt hp).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Iio (p : ℝ)), (p : ℝ) / 2 < t :=
      (eventually_gt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Iio (p : ℝ)), t < (p : ℝ) :=
      self_mem_nhdsWithin
    exact (h1.and (h2.and h3)).exists
  obtain ⟨q, hq⟩ : ∃ q : Set.Icc (0 : ℝ) 1, (q : ℝ) = 2 * t - p :=
    ⟨⟨2 * t - p, by constructor <;> linarith [p.2.2]⟩, rfl⟩
  have hqp : (q : ℝ) < p := by rw [hq]; linarith
  have hmid : ((q : ℝ) + p) / 2 = t := by rw [hq]; ring
  obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_left hF ha hqp hki
  rw [hmid] at hvi hvj
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hcast : (((Fintype.card ι - 1 : ℕ) : ℕ) : ℝ) = Fintype.card ι - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : locRank hF (update a i (some q)) i = 3 := by
    refine locRank_eq_three hF (by simp) fun j hji _ => ?_
    rw [hvi, hvj j hji, hcast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hd := (locationGame_isNash_iff hF a).1 hN i (some q)
  linarith

/-- If all `n ≥ 2` people are candidates at `p` and `n F(p) < n - 1`, a candidate who moves
slightly to the right of `p` becomes the unique winner: no Nash equilibrium. -/
theorem not_isNash_allAt_of_gt (hF : IsCitizenCDF F) {a : ι → LocAction}
    {p : Set.Icc (0 : ℝ) 1} (ha : ∀ j, a j = some p) (hn : 2 ≤ Fintype.card ι)
    (hp : (Fintype.card ι : ℝ) * F p < Fintype.card ι - 1) :
    ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  obtain ⟨i, k, hik⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have hki : k ≠ i := hik.symm
  have hold : locRank hF a i ≤ 2 :=
    locRank_le_two hF (by rw [ha i]; simp) hki (by rw [ha k]; simp)
      (locVotes_congr hF ((ha i).trans (ha k).symm)).le
  have hp1 : (p : ℝ) < 1 := by
    rcases p.2.2.lt_or_eq with h | h
    · exact h
    · rw [h, hF.map_one, mul_one] at hp
      linarith
  obtain ⟨t, ht1, ht2, ht3⟩ :
      ∃ t, (Fintype.card ι : ℝ) * F t < Fintype.card ι - 1 ∧ t < ((p : ℝ) + 1) / 2 ∧ p < t := by
    have h1 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Ioi (p : ℝ)),
        (Fintype.card ι : ℝ) * F t < Fintype.card ι - 1 :=
      (((continuous_const.mul hF.continuous).tendsto (p : ℝ)).eventually_lt_const hp).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Ioi (p : ℝ)), t < ((p : ℝ) + 1) / 2 :=
      (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in nhdsWithin (p : ℝ) (Set.Ioi (p : ℝ)), (p : ℝ) < t := self_mem_nhdsWithin
    exact (h1.and (h2.and h3)).exists
  obtain ⟨q, hq⟩ : ∃ q : Set.Icc (0 : ℝ) 1, (q : ℝ) = 2 * t - p :=
    ⟨⟨2 * t - p, by constructor <;> linarith [p.2.1]⟩, rfl⟩
  have hpq : (p : ℝ) < q := by rw [hq]; linarith
  have hmid : ((p : ℝ) + q) / 2 = t := by rw [hq]; ring
  obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_right hF ha hpq hki
  rw [hmid] at hvi hvj
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hcast : (((Fintype.card ι - 1 : ℕ) : ℕ) : ℝ) = Fintype.card ι - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h3 : locRank hF (update a i (some q)) i = 3 := by
    refine locRank_eq_three hF (by simp) fun j hji _ => ?_
    rw [hvi, hvj j hji, hcast, div_lt_iff₀ (by linarith)]
    nlinarith
  have hd := (locationGame_isNash_iff hF a).1 hN i (some q)
  linarith

/-! #### A lone candidate at an extreme position moves inwards -/

/-- If all candidates tie and the leftmost position `x` is taken by `i` alone while some other
position is taken, then `i` moving halfway towards the next position `y` becomes the unique
winner: his votes rise from `F((x + y)/2)` to `F((x' + y)/2)`, those of the candidates at `y`
fall, and those of all other candidates are unchanged. So this is not a Nash equilibrium. -/
theorem not_isNash_leftmost (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i j : ι} {x w : Set.Icc (0 : ℝ) 1}
    (hi : a i = some x) (hmin : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → (x : ℝ) ≤ u)
    (halone : ∀ k, k ≠ i → a k ≠ some x) (hj : a j = some w) (hwx : w ≠ x) : False := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = locPos a := ⟨_, rfl⟩
  have hne : (x : ℝ) ≠ w := fun h => hwx (Subtype.ext h).symm
  have hwS : (w : ℝ) ∈ S.erase x := Finset.mem_erase.2 ⟨hne.symm, hS ▸ mem_locPos_of hj⟩
  obtain ⟨y, hyS, hyx, hymin⟩ : ∃ y ∈ S, y ≠ x ∧ ∀ r ∈ S, r ≠ x → y ≤ r :=
    ⟨(S.erase x).min' ⟨_, hwS⟩, (Finset.mem_erase.1 (Finset.min'_mem _ _)).2,
      (Finset.mem_erase.1 (Finset.min'_mem _ _)).1,
      fun r hr hrx => Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hrx, hr⟩)⟩
  have hxS : ∀ r ∈ S, (x : ℝ) ≤ r := fun r hr => by
    rw [hS] at hr
    obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
    exact hmin k u hk
  have hxy : (x : ℝ) < y := lt_of_le_of_ne (hxS y hyS) (Ne.symm hyx)
  have hy1 : y ≤ 1 := (mem_Icc_of_mem_locPos (hS ▸ hyS)).2
  obtain ⟨j0, y0, hj0, hy0⟩ := mem_locPos.1 (hS ▸ hyS)
  have hj0i : j0 ≠ i := by
    rintro rfl
    rw [hi] at hj0
    exact hyx (by rw [← hy0, ← Option.some.inj hj0])
  have hsome : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → a k ≠ none := fun k u h => by
    rw [h]
    exact Option.some_ne_none u
  have htie : ∀ k, a k ≠ none → locVotes hF a k = locVotes hF a i := fun k hk =>
    locVotes_eq_of_isNash hF hN (hsome i x hi) hk
  -- the votes of `i` before the deviation
  have hcount : locCount a i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      exact halone k hki (hk.trans hi)
    · rintro rfl
      rfl
  have hlo : locLo S x = 0 := locLo_eq_zero fun r hr hrx => (hxS r hr).not_gt hrx
  have hhi : locHi S x = (x + y) / 2 :=
    locHi_eq_mid hyS hxy (fun r hr hxr => hymin r hr hxr.ne') (by linarith [x.2.2])
  have hvi : locVotes hF a i = F ((x + y) / 2) := by
    rw [locVotes_of_eq_some hF hi, ← hS, hhi, hlo, hcount, hF.map_zero]
    simp
  -- the deviation
  obtain ⟨x', hx'⟩ : ∃ x' : Set.Icc (0 : ℝ) 1, (x' : ℝ) = (x + y) / 2 :=
    ⟨⟨(x + y) / 2, by constructor <;> linarith [x.2.1]⟩, rfl⟩
  have hx'y : (x' : ℝ) < y := by rw [hx']; linarith
  have hxx' : (x : ℝ) < x' := by rw [hx']; linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' = update a i (some x') := ⟨_, rfl⟩
  have hai' : a' i = some x' := by rw [ha', update_self]
  have hak' : ∀ k, k ≠ i → a' k = a k := fun k hk => by rw [ha', update_of_ne hk]
  obtain ⟨S', hS'⟩ : ∃ S', S' = locPos a' := ⟨_, rfl⟩
  have hmem' : ∀ r, r ∈ S' ↔ r = x' ∨ (r ∈ S ∧ r ≠ x) := by
    intro r
    rw [hS', hS]
    constructor
    · intro hr
      obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
      by_cases hki : k = i
      · rw [hki, hai'] at hk
        left
        rw [Option.some.inj hk]
      · rw [hak' k hki] at hk
        refine Or.inr ⟨mem_locPos_of hk, fun h => halone k hki ?_⟩
        rw [hk, Subtype.ext h]
    · rintro (rfl | ⟨hr, hrx⟩)
      · exact mem_locPos_of hai'
      · obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
        have hki : k ≠ i := by
          rintro rfl
          rw [hi] at hk
          exact hrx (by rw [← Option.some.inj hk])
        exact mem_locPos_of ((hak' k hki).trans hk)
  have hS'ge : ∀ r ∈ S', r ≠ x' → y ≤ r := fun r hr hrx' => by
    rcases (hmem' r).1 hr with h | ⟨h1, h2⟩
    · exact absurd h hrx'
    · exact hymin r h1 h2
  have hyS' : y ∈ S' := (hmem' y).2 (Or.inr ⟨hyS, hyx⟩)
  have hx'S' : (x' : ℝ) ∈ S' := (hmem' x').2 (Or.inl rfl)
  -- the votes of `i` after the deviation
  have hcount' : locCount a' i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      rw [hak' k hki, hai'] at hk
      have hx'S : (x' : ℝ) ∈ S := hS ▸ mem_locPos_of hk
      have := hymin _ hx'S (ne_of_gt hxx')
      linarith
    · rintro rfl
      rfl
  have hlo' : locLo S' x' = 0 := by
    refine locLo_eq_zero fun r hr hrx' => ?_
    by_cases h : r = x'
    · rw [h] at hrx'
      exact lt_irrefl _ hrx'
    · linarith [hS'ge r hr h]
  have hhi' : locHi S' x' = (x' + y) / 2 :=
    locHi_eq_mid hyS' hx'y (fun r hr hxr => hS'ge r hr hxr.ne') (by linarith)
  have hvi' : locVotes hF a' i = F ((x' + y) / 2) := by
    rw [locVotes_of_eq_some hF hai', ← hS', hhi', hlo', hcount', hF.map_zero]
    simp
  have hFlt : F ((x + y) / 2) < F ((x' + y) / 2) :=
    hF.strictMonoOn ⟨by linarith [x.2.1], by linarith⟩ ⟨by linarith [x.2.1], by linarith⟩
      (by linarith)
  -- every other candidate gets fewer votes than `i` after the deviation
  have hothers : ∀ k, k ≠ i → a' k ≠ none → locVotes hF a' k < locVotes hF a' i := by
    intro k hki hk
    rw [hak' k hki] at hk
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hk
    have huS : (u : ℝ) ∈ S := hS ▸ mem_locPos_of hu
    have hux : (u : ℝ) ≠ x := fun h => halone k hki (by rw [hu, Subtype.ext h])
    have hyu : y ≤ u := hymin _ huS hux
    have hcountk : locCount a' k = locCount a k := by
      unfold locCount
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hak' k hki]
      by_cases hli : l = i
      · rw [hli, hai', hi, hu]
        constructor
        · intro h
          have := congrArg Subtype.val (Option.some.inj h)
          linarith
        · intro h
          exact absurd (congrArg Subtype.val (Option.some.inj h)).symm hux
      · rw [hak' l hli]
    have hhik : locHi S' u = locHi S u := by
      refine le_antisymm (locHi_le_locHi fun r hr hur => (hmem' r).2 (Or.inr ⟨hr, ?_⟩))
        (locHi_le_locHi fun r hr hur => ?_)
      · intro h
        linarith
      · rcases (hmem' r).1 hr with h | h
        · linarith
        · exact h.1
    have hvk : locVotes hF a k = F ((x + y) / 2) := (htie k (hsome k u hu)).trans hvi
    have hvkS : locVotes hF a k = (F (locHi S u) - F (locLo S u)) / locCount a k := by
      rw [locVotes_of_eq_some hF hu, hS]
    have hvk' : locVotes hF a' k = (F (locHi S u) - F (locLo S' u)) / locCount a k := by
      rw [locVotes_of_eq_some hF ((hak' k hki).trans hu), ← hS', hhik, hcountk]
    have hc : (0 : ℝ) < locCount a k := Nat.cast_pos.2 (locCount_pos a k)
    rw [hvi']
    rcases hyu.lt_or_eq with hyu | hyu
    · -- a candidate to the right of `y`: nothing changes for him
      have hlok : locLo S' u = locLo S u := by
        refine le_antisymm (locLo_le_locLo hyS hyu fun r hr hyr _ => ?_)
          (locLo_le_locLo hyS' hyu fun r _ hyr _ => (hmem' r).2 (Or.inr ⟨?_, ?_⟩))
        · rcases (hmem' r).1 hr with h | h
          · linarith
          · exact h.1
        · assumption
        · intro h
          linarith
      rw [hvk', hlok, ← hvkS, hvk]
      exact hFlt
    · -- a candidate at `y`: his region shrinks
      have hloS : locLo S u = (x + y) / 2 := by
        rw [← hyu]
        refine locLo_eq_mid (by rw [hS]; exact mem_locPos_of hi) hxy (fun r hr hry => ?_)
          (by linarith [x.2.1])
        by_contra hrx
        exact absurd (hymin r hr (fun h => hrx h.le)) (not_le.2 hry)
      have hloS' : locLo S' u = (x' + y) / 2 := by
        rw [← hyu]
        refine locLo_eq_mid hx'S' hx'y (fun r hr hry => ?_) (by linarith [x.2.1])
        by_contra hrx
        exact absurd (hS'ge r hr (fun h => hrx h.le)) (not_le.2 hry)
      have hlt : locVotes hF a' k < locVotes hF a k := by
        rw [hvk', hvkS, hloS, hloS']
        exact div_lt_div_of_pos_right (by linarith) hc
      linarith
  have h3 : locRank hF a' i = 3 := locRank_eq_three hF (by rw [hai']; simp) hothers
  have h2 : locRank hF a i ≤ 2 :=
    locRank_le_two hF (hsome i x hi) hj0i (hsome j0 y0 hj0) (htie j0 (hsome j0 y0 hj0)).ge
  have hd := (locationGame_isNash_iff hF a).1 hN i (some x')
  rw [← ha', h3] at hd
  linarith

/-- The mirror image of `not_isNash_leftmost`: if all candidates tie and the rightmost position
`x` is taken by `i` alone while some other position is taken, then `i` moving halfway towards
the next position `y` becomes the unique winner. So this is not a Nash equilibrium. -/
theorem not_isNash_rightmost (hF : IsCitizenCDF F) {a : ι → LocAction}
    (hN : (locationGame ι hF).IsNashEquilibrium a) {i j : ι} {x w : Set.Icc (0 : ℝ) 1}
    (hi : a i = some x) (hmax : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → (u : ℝ) ≤ x)
    (halone : ∀ k, k ≠ i → a k ≠ some x) (hj : a j = some w) (hwx : w ≠ x) : False := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = locPos a := ⟨_, rfl⟩
  have hne : (x : ℝ) ≠ w := fun h => hwx (Subtype.ext h).symm
  have hwS : (w : ℝ) ∈ S.erase x := Finset.mem_erase.2 ⟨hne.symm, hS ▸ mem_locPos_of hj⟩
  obtain ⟨y, hyS, hyx, hymax⟩ : ∃ y ∈ S, y ≠ x ∧ ∀ r ∈ S, r ≠ x → r ≤ y :=
    ⟨(S.erase x).max' ⟨_, hwS⟩, (Finset.mem_erase.1 (Finset.max'_mem _ _)).2,
      (Finset.mem_erase.1 (Finset.max'_mem _ _)).1,
      fun r hr hrx => Finset.le_max' _ _ (Finset.mem_erase.2 ⟨hrx, hr⟩)⟩
  have hxS : ∀ r ∈ S, r ≤ (x : ℝ) := fun r hr => by
    rw [hS] at hr
    obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
    exact hmax k u hk
  have hyx' : y < (x : ℝ) := lt_of_le_of_ne (hxS y hyS) hyx
  have hy0 : 0 ≤ y := (mem_Icc_of_mem_locPos (hS ▸ hyS)).1
  obtain ⟨j0, y0, hj0, hy0'⟩ := mem_locPos.1 (hS ▸ hyS)
  have hj0i : j0 ≠ i := by
    rintro rfl
    rw [hi] at hj0
    exact hyx (by rw [← hy0', ← Option.some.inj hj0])
  have hsome : ∀ k (u : Set.Icc (0 : ℝ) 1), a k = some u → a k ≠ none := fun k u h => by
    rw [h]
    exact Option.some_ne_none u
  have htie : ∀ k, a k ≠ none → locVotes hF a k = locVotes hF a i := fun k hk =>
    locVotes_eq_of_isNash hF hN (hsome i x hi) hk
  -- the votes of `i` before the deviation
  have hcount : locCount a i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      exact halone k hki (hk.trans hi)
    · rintro rfl
      rfl
  have hhi : locHi S x = 1 := locHi_eq_one fun r hr hxr => (hxS r hr).not_gt hxr
  have hlo : locLo S x = (y + x) / 2 :=
    locLo_eq_mid hyS hyx' (fun r hr hrx => hymax r hr hrx.ne) (by linarith [x.2.1])
  have hvi : locVotes hF a i = 1 - F ((y + x) / 2) := by
    rw [locVotes_of_eq_some hF hi, ← hS, hhi, hlo, hcount, hF.map_one]
    simp
  -- the deviation
  obtain ⟨x', hx'⟩ : ∃ x' : Set.Icc (0 : ℝ) 1, (x' : ℝ) = (y + x) / 2 :=
    ⟨⟨(y + x) / 2, by constructor <;> linarith [x.2.2]⟩, rfl⟩
  have hyx'' : y < (x' : ℝ) := by rw [hx']; linarith
  have hx'x : (x' : ℝ) < x := by rw [hx']; linarith
  obtain ⟨a', ha'⟩ : ∃ a', a' = update a i (some x') := ⟨_, rfl⟩
  have hai' : a' i = some x' := by rw [ha', update_self]
  have hak' : ∀ k, k ≠ i → a' k = a k := fun k hk => by rw [ha', update_of_ne hk]
  obtain ⟨S', hS'⟩ : ∃ S', S' = locPos a' := ⟨_, rfl⟩
  have hmem' : ∀ r, r ∈ S' ↔ r = x' ∨ (r ∈ S ∧ r ≠ x) := by
    intro r
    rw [hS', hS]
    constructor
    · intro hr
      obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
      by_cases hki : k = i
      · rw [hki, hai'] at hk
        left
        rw [Option.some.inj hk]
      · rw [hak' k hki] at hk
        refine Or.inr ⟨mem_locPos_of hk, fun h => halone k hki ?_⟩
        rw [hk, Subtype.ext h]
    · rintro (rfl | ⟨hr, hrx⟩)
      · exact mem_locPos_of hai'
      · obtain ⟨k, u, hk, rfl⟩ := mem_locPos.1 hr
        have hki : k ≠ i := by
          rintro rfl
          rw [hi] at hk
          exact hrx (by rw [← Option.some.inj hk])
        exact mem_locPos_of ((hak' k hki).trans hk)
  have hS'le : ∀ r ∈ S', r ≠ x' → r ≤ y := fun r hr hrx' => by
    rcases (hmem' r).1 hr with h | ⟨h1, h2⟩
    · exact absurd h hrx'
    · exact hymax r h1 h2
  have hyS' : y ∈ S' := (hmem' y).2 (Or.inr ⟨hyS, hyx⟩)
  have hx'S' : (x' : ℝ) ∈ S' := (hmem' x').2 (Or.inl rfl)
  -- the votes of `i` after the deviation
  have hcount' : locCount a' i = 1 := by
    rw [locCount, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hki
      rw [hak' k hki, hai'] at hk
      have hx'S : (x' : ℝ) ∈ S := hS ▸ mem_locPos_of hk
      have := hymax _ hx'S (ne_of_lt hx'x)
      linarith
    · rintro rfl
      rfl
  have hhi' : locHi S' x' = 1 := by
    refine locHi_eq_one fun r hr hx'r => ?_
    by_cases h : r = x'
    · rw [h] at hx'r
      exact lt_irrefl _ hx'r
    · linarith [hS'le r hr h]
  have hlo' : locLo S' x' = (y + x') / 2 :=
    locLo_eq_mid hyS' hyx'' (fun r hr hrx => hS'le r hr hrx.ne) (by linarith)
  have hvi' : locVotes hF a' i = 1 - F ((y + x') / 2) := by
    rw [locVotes_of_eq_some hF hai', ← hS', hhi', hlo', hcount', hF.map_one]
    simp
  have hFlt : F ((y + x') / 2) < F ((y + x) / 2) :=
    hF.strictMonoOn ⟨by linarith, by linarith [x.2.2]⟩ ⟨by linarith, by linarith [x.2.2]⟩
      (by linarith)
  -- every other candidate gets fewer votes than `i` after the deviation
  have hothers : ∀ k, k ≠ i → a' k ≠ none → locVotes hF a' k < locVotes hF a' i := by
    intro k hki hk
    rw [hak' k hki] at hk
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hk
    have huS : (u : ℝ) ∈ S := hS ▸ mem_locPos_of hu
    have hux : (u : ℝ) ≠ x := fun h => halone k hki (by rw [hu, Subtype.ext h])
    have huy : (u : ℝ) ≤ y := hymax _ huS hux
    have hcountk : locCount a' k = locCount a k := by
      unfold locCount
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hak' k hki]
      by_cases hli : l = i
      · rw [hli, hai', hi, hu]
        constructor
        · intro h
          have := congrArg Subtype.val (Option.some.inj h)
          linarith
        · intro h
          exact absurd (congrArg Subtype.val (Option.some.inj h)).symm hux
      · rw [hak' l hli]
    have hlok : locLo S' u = locLo S u := by
      refine le_antisymm (locLo_le_locLo_of_subset fun r hr hru => ?_)
        (locLo_le_locLo_of_subset fun r hr hru => (hmem' r).2 (Or.inr ⟨hr, ?_⟩))
      · rcases (hmem' r).1 hr with h | h
        · linarith
        · exact h.1
      · intro h
        linarith
    have hvk : locVotes hF a k = 1 - F ((y + x) / 2) := (htie k (hsome k u hu)).trans hvi
    have hvkS : locVotes hF a k = (F (locHi S u) - F (locLo S u)) / locCount a k := by
      rw [locVotes_of_eq_some hF hu, hS]
    have hvk' : locVotes hF a' k = (F (locHi S' u) - F (locLo S u)) / locCount a k := by
      rw [locVotes_of_eq_some hF ((hak' k hki).trans hu), ← hS', hlok, hcountk]
    have hc : (0 : ℝ) < locCount a k := Nat.cast_pos.2 (locCount_pos a k)
    rw [hvi']
    rcases huy.lt_or_eq with huy | huy
    · -- a candidate to the left of `y`: nothing changes for him
      have hhik : locHi S' u = locHi S u := by
        refine le_antisymm (locHi_le_locHi_of_near hyS' huy fun r hr _ hry =>
            (hmem' r).2 (Or.inr ⟨hr, ?_⟩))
          (locHi_le_locHi_of_near hyS huy fun r hr _ hry => ?_)
        · intro h
          linarith
        · rcases (hmem' r).1 hr with h | h
          · linarith
          · exact h.1
      rw [hvk', hhik, ← hvkS, hvk]
      linarith
    · -- a candidate at `y`: his region shrinks
      have hhiS : locHi S u = (y + x) / 2 := by
        rw [huy]
        refine locHi_eq_mid (by rw [hS]; exact mem_locPos_of hi) hyx' (fun r hr hyr => ?_)
          (by linarith [x.2.2])
        by_contra hrx
        exact absurd (hymax r hr (fun h => hrx h.ge)) (not_le.2 hyr)
      have hhiS' : locHi S' u = (y + x') / 2 := by
        rw [huy]
        refine locHi_eq_mid hx'S' hyx'' (fun r hr hyr => ?_) (by linarith [x.2.2])
        by_contra hrx
        exact absurd (hS'le r hr (fun h => hrx h.ge)) (not_le.2 hyr)
      have hlt : locVotes hF a' k < locVotes hF a k := by
        rw [hvk', hvkS, hhiS, hhiS']
        exact div_lt_div_of_pos_right (by linarith) hc
      linarith
  have h3 : locRank hF a' i = 3 := locRank_eq_three hF (by rw [hai']; simp) hothers
  have h2 : locRank hF a i ≤ 2 :=
    locRank_le_two hF (hsome i x hi) hj0i (hsome j0 y0 hj0) (htie j0 (hsome j0 y0 hj0)).ge
  have hd := (locationGame_isNash_iff hF a).1 hN i (some x')
  rw [← ha', h3] at hd
  linarith

/-- With at most three people, a Nash equilibrium cannot have two distinct positions: one of
the two extreme positions is taken by a single candidate, who can move inwards and win. -/
theorem not_isNash_of_two_positions (hF : IsCitizenCDF F) (hcard : Fintype.card ι ≤ 3)
    {a : ι → LocAction} {j k : ι} {w w' : Set.Icc (0 : ℝ) 1} (hj : a j = some w)
    (hk : a k = some w') (hww : w ≠ w') : ¬(locationGame ι hF).IsNashEquilibrium a := by
  classical
  intro hN
  have hne : (locPos a).Nonempty := ⟨_, mem_locPos_of hj⟩
  obtain ⟨ix, x, hix, hx⟩ := mem_locPos.1 (Finset.min'_mem _ hne)
  obtain ⟨iz, z, hiz, hz⟩ := mem_locPos.1 (Finset.max'_mem _ hne)
  have hmin : ∀ l (u : Set.Icc (0 : ℝ) 1), a l = some u → (x : ℝ) ≤ u := fun l u hu => by
    rw [hx]
    exact Finset.min'_le _ _ (mem_locPos_of hu)
  have hmax : ∀ l (u : Set.Icc (0 : ℝ) 1), a l = some u → (u : ℝ) ≤ z := fun l u hu => by
    rw [hz]
    exact Finset.le_max' _ _ (mem_locPos_of hu)
  have hxz : (x : ℝ) < z := by
    rcases lt_or_gt_of_ne (fun h => hww (Subtype.ext h) : (w : ℝ) ≠ w') with h | h
    · exact (hmin j w hj).trans_lt (h.trans_le (hmax k w' hk))
    · exact (hmin k w' hk).trans_lt (h.trans_le (hmax j w hj))
  have hxz' : x ≠ z := fun h => hxz.ne (congrArg Subtype.val h)
  -- the numbers of candidates at `x` and at `z` add up to at most three
  have hsum : locCount a ix + locCount a iz ≤ 3 := by
    rw [locCount, locCount, ← Finset.card_union_of_disjoint]
    · exact (Finset.card_le_univ _).trans hcard
    · refine Finset.disjoint_left.2 fun l hl hl' => ?_
      rw [Finset.mem_filter, hix] at hl
      rw [Finset.mem_filter, hiz] at hl'
      exact hxz' (Option.some.inj (hl.2.symm.trans hl'.2))
  have halone : ∀ i₀ (v : Set.Icc (0 : ℝ) 1), a i₀ = some v → locCount a i₀ = 1 →
      ∀ l, l ≠ i₀ → a l ≠ some v := by
    intro i₀ v hv h1 l hl hlv
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
    have h1' : l ∈ Finset.univ.filter fun m => a m = a i₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlv.trans hv.symm⟩
    have h2' : i₀ ∈ Finset.univ.filter fun m => a m = a i₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    rw [hb, Finset.mem_singleton] at h1' h2'
    exact hl (h1'.trans h2'.symm)
  have hpx := locCount_pos a ix
  have hpz := locCount_pos a iz
  by_cases h1 : locCount a ix = 1
  · exact not_isNash_leftmost hF hN hix hmin (halone ix x hix h1) hiz hxz'.symm
  · exact not_isNash_rightmost hF hN hiz hmax (halone iz z hiz (by omega)) hix hxz'

/-! ### Example 18.6 and Exercise 19.1 -/

/-- **Example 18.6** (O&R, pp. 18-19). A candidate `i` at `p` receives the mass of the citizens
whose favourite positions are closer to `p` than to any other position taken, shared equally
among the `k` candidates at `p`; this mass is `F (locHi) - F (locLo)`, the region lying between
the midpoints with the neighbouring positions (up to the null set of its end points). -/
theorem example_18_6 (hF : IsCitizenCDF F) {a : ι → LocAction} {i : ι}
    {p : Set.Icc (0 : ℝ) 1} (h : a i = some p) :
    locVotes hF a i = (citizenMeasure hF (locRegion (locPos a) p)).toReal / locCount a i ∧
      locVotes hF a i =
        (F (locHi (locPos a) p) - F (locLo (locPos a) p)) / locCount a i ∧
      Set.Ioo (locLo (locPos a) p) (locHi (locPos a) p) ⊆ locRegion (locPos a) p ∧
      locRegion (locPos a) p ⊆ Set.Icc (locLo (locPos a) p) (locHi (locPos a) p) ∧
      ∀ j, a j = some p → locVotes hF a j = locVotes hF a i := by
  refine ⟨?_, locVotes_of_eq_some hF h, Ioo_subset_locRegion, locRegion_subset_Icc,
    fun j hj => locVotes_congr hF (hj.trans h.symm)⟩
  rw [locVotes, h, Option.elim_some]

/-- The median of the distribution of favourite positions exists. -/
theorem exists_citizenMedian (hF : IsCitizenCDF F) : ∃ m : Set.Icc (0 : ℝ) 1, F m = 1 / 2 := by
  obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc zero_le_one hF.continuous.continuousOn
    (⟨by rw [hF.map_zero]; norm_num, by rw [hF.map_one]; norm_num⟩ :
      (1 / 2 : ℝ) ∈ Set.Icc (F 0) (F 1))
  exact ⟨⟨c, hc⟩, hFc⟩

/-- The median of the distribution of favourite positions is unique. -/
theorem citizenMedian_unique (hF : IsCitizenCDF F) {m m' : Set.Icc (0 : ℝ) 1}
    (hm : F m = 1 / 2) (hm' : F m' = 1 / 2) : m = m' :=
  Subtype.ext (hF.strictMonoOn.injOn m.2 m'.2 (hm.trans hm'.symm))

/-- **Exercise 19.1** (O&R, p. 19), `n = 2`. Both people entering at the median `m` is a Nash
equilibrium, and it is the only one. -/
theorem exercise_19_1_2 (hF : IsCitizenCDF F) {m : Set.Icc (0 : ℝ) 1} (hm : F m = 1 / 2)
    (a : Fin 2 → LocAction) :
    (locationGame (Fin 2) hF).IsNashEquilibrium a ↔ a = fun _ => some m := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  constructor
  · intro hN
    by_cases h0 : ∀ j, a j = none
    · exact absurd hN (not_isNash_of_forall_none hF h0)
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hk
    by_cases hc : ∀ j, a j = none ∨ a j = some p
    · by_cases ho : ∃ i, a i = none
      · obtain ⟨i, hi⟩ := ho
        exact absurd hN (not_isNash_of_common hF hc hi hp)
      push Not at ho
      have ha : ∀ j, a j = some p := fun j => (hc j).resolve_left (ho j)
      rcases lt_trichotomy (F p) (1 / 2) with h | h | h
      · refine absurd hN (not_isNash_allAt_of_gt hF ha (by rw [hcard]) ?_)
        rw [hcard]
        push_cast
        linarith
      · have hpm : p = m := citizenMedian_unique hF h hm
        funext j
        rw [ha j, hpm]
      · refine absurd hN (not_isNash_allAt_of_lt hF ha (by rw [hcard]) ?_)
        rw [hcard]
        push_cast
        linarith
    · push Not at hc
      obtain ⟨j, hj1, hj2⟩ := hc
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hj1
      exact absurd hN
        (not_isNash_of_two_positions hF (by rw [hcard]; norm_num) hw hp
          fun h => hj2 (by rw [hw, h]))
  · rintro rfl
    rw [locationGame_isNash_iff]
    intro i x
    obtain ⟨k, hk⟩ := exists_ne i
    have hall : ∀ j : Fin 2, (fun _ => some m : Fin 2 → LocAction) j = some m := fun _ => rfl
    have h2 : locRank hF (fun _ => some m) i = 2 :=
      locRank_eq_two hF ⟨by simp, fun j _ => (locVotes_congr hF rfl).le⟩ hk (by simp)
        (locVotes_congr hF rfl).le
    rw [h2]
    have hone : (((Fintype.card (Fin 2) - 1 : ℕ) : ℕ) : ℝ) = 1 := by rw [hcard]; norm_num
    rcases x with _ | q
    · rw [locRank_of_eq_none hF (update_self _ _ _)]
      norm_num
    by_cases hqm : q = m
    · rw [hqm, update_eq_self_iff.2 rfl, h2]
    have hqm' : (q : ℝ) ≠ m := fun h => hqm (Subtype.ext h)
    have hk' : update (fun _ => some m) i (some q) k ≠ none := by
      rw [update_of_ne hk]
      exact Option.some_ne_none m
    rcases lt_or_gt_of_ne hqm' with h | h
    · obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_left hF hall h hk
      have hlt : F ((q + m) / 2) < 1 / 2 := by
        rw [← hm]
        exact hF.strictMonoOn ⟨by linarith [q.2.1, m.2.1], by linarith [q.2.2, m.2.2]⟩ m.2
          (by linarith)
      rw [locRank_eq_zero hF (by simp) hk' (by rw [hvi, hvj k hk, hone]; linarith)]
      norm_num
    · obtain ⟨hvi, hvj⟩ := locVotes_update_allAt_right hF hall h hk
      have hlt : 1 / 2 < F ((m + q) / 2) := by
        rw [← hm]
        exact hF.strictMonoOn m.2 ⟨by linarith [q.2.1, m.2.1], by linarith [q.2.2, m.2.2]⟩
          (by linarith)
      rw [locRank_eq_zero hF (by simp) hk' (by rw [hvi, hvj k hk, hone]; linarith)]
      norm_num

/-- **Exercise 19.1** (O&R, p. 19), `n = 2`, as a set: the set of Nash equilibria is
`{(m, m)}`, where `m` is the median of the distribution of favourite positions. -/
theorem exercise_19_1_2_set (hF : IsCitizenCDF F) {m : Set.Icc (0 : ℝ) 1} (hm : F m = 1 / 2) :
    {a | (locationGame (Fin 2) hF).IsNashEquilibrium a} = {fun _ => some m} :=
  Set.ext fun a => exercise_19_1_2 hF hm a

/-- **Exercise 19.1** (O&R, p. 19), `n = 3`. The location game with three people has no Nash
equilibrium. -/
theorem exercise_19_1_3 (hF : IsCitizenCDF F) (a : Fin 3 → LocAction) :
    ¬(locationGame (Fin 3) hF).IsNashEquilibrium a := by
  intro hN
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  by_cases h0 : ∀ j, a j = none
  · exact not_isNash_of_forall_none hF h0 hN
  push Not at h0
  obtain ⟨k, hk⟩ := h0
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hk
  by_cases hc : ∀ j, a j = none ∨ a j = some p
  · by_cases ho : ∃ i, a i = none
    · obtain ⟨i, hi⟩ := ho
      exact not_isNash_of_common hF hc hi hp hN
    push Not at ho
    have ha : ∀ j, a j = some p := fun j => (hc j).resolve_left (ho j)
    by_cases h : 1 < (3 : ℝ) * F p
    · refine not_isNash_allAt_of_lt hF ha (by rw [hcard]; norm_num) ?_ hN
      rw [hcard]
      exact_mod_cast h
    · refine not_isNash_allAt_of_gt hF ha (by rw [hcard]; norm_num) ?_ hN
      rw [hcard]
      push_cast
      linarith
  · push Not at hc
    obtain ⟨j, hj1, hj2⟩ := hc
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hj1
    exact not_isNash_of_two_positions hF (by rw [hcard]) hw hp (fun h => hj2 (by rw [hw, h])) hN

/-- **Exercise 19.1** (O&R, p. 19), `n = 3`, as a set: the set of Nash equilibria is empty. -/
theorem exercise_19_1_3_set (hF : IsCitizenCDF F) :
    {a | (locationGame (Fin 3) hF).IsNashEquilibrium a} = ∅ :=
  Set.eq_empty_of_forall_notMem fun a => exercise_19_1_3 hF a

/-- **Exercise 19.1** (O&R, p. 19), with the uniform distribution: for `n = 2` the unique Nash
equilibrium has both people entering at `1/2`, and for `n = 3` there is none. -/
theorem exercise_19_1_uniform :
    (∀ a : Fin 2 → LocAction, (locationGame (Fin 2) isCitizenCDF_uniform).IsNashEquilibrium a ↔
      a = fun _ => some ⟨1 / 2, by norm_num, by norm_num⟩) ∧
      ∀ a : Fin 3 → LocAction, ¬(locationGame (Fin 3) isCitizenCDF_uniform).IsNashEquilibrium a :=
  ⟨exercise_19_1_2 isCitizenCDF_uniform (by norm_num), exercise_19_1_3 isCitizenCDF_uniform⟩

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Existence of a Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.4 (pp. 19-21).

* **Kakutani's fixed point theorem** (Lemma 20.1). The book's closed-graph condition is the
  sequential one: `SeqClosedGraph X f` (for sequences in `X` with limit in `X`); for closed `X` it
  is closedness of the graph of `f` over `X` (`seqClosedGraph_iff`). `lemma_20_1` (in
  `EuclideanSpace ℝ (Fin n)`, i.e. `ℝⁿ`) and `lemma_20_1_normed` (any real normed space) are
  obtained from LeanEconomics' `kakutani_euclidean` and `kakutani`, not re-proved. The book omits
  `X ≠ ∅`, which is needed: `lemma_20_1_printed_false`.
* **Exercise 20.2**: each hypothesis is necessary. For each of (i) compactness, (ii) convexity of
  `X`, (iii) convexity of the values and (iv) the closed graph, a nonempty `X ⊆ ℝ` and `f`
  satisfying all the other hypotheses, violating that one, without a fixed point
  (`exercise_20_2_i`, ..., `exercise_20_2_iv`).
* **Games with actions in normed spaces.** Proposition 20.3 concerns games whose action sets
  `Aᵢ` are subsets `S i` of real normed spaces `V i` (Euclidean spaces in the book; the proof
  works in any real normed space, and `proposition_20_3_euclidean` is the book's case). Such a
  game is a `StrategicGame ι fun i => S i`: actions are points of `S i` (subtypes), profiles
  carry the product of the subspace topologies, and `profileVal a ∈ ∏ V i` is the profile `a` as
  a point of the ambient space.
* **Quasi-concavity on `Aᵢ`** (p. 20): `StrategicGame.IsQuasiConcaveOn G i` (`claim_2_4_c`:
  every set `{aᵢ ∈ Aᵢ : (a*₋ᵢ, aᵢ) ≿ᵢ a*}` is convex). The hypotheses of Proposition 20.3 are
  `StrategicGame.SatisfiesProp203`.
* **The steps of the proof of Proposition 20.3**: best responses are nonempty
  (`claim_2_4_d`: a continuous preference attains a maximum on a compact set, by Cantor's
  intersection theorem applied to the closed upper contour sets), convex (`claim_2_4_e`), and
  the best-response correspondence has a closed graph (`bestResponse_seqClosed`, `claim_2_4_f`).
  `proposition_20_3` applies Kakutani's theorem to `B` directly, in preference form: no utility
  representation is needed.
* **Payoff form** (bridge to MWG Proposition 8.D.3): `proposition_20_3_payoff` is MWG's
  `nash_exists_of_quasiconcave` read through `isNashEquilibrium_ofPayoff_iff`, and
  `satisfiesProp203_ofPayoff` shows that continuous payoffs quasi-concave in the own action
  give a game satisfying the hypotheses of Proposition 20.3.
* **An instance**: `quadGame`, two players choosing `aᵢ ∈ [0, 1]` with payoffs
  `-(aᵢ - aⱼ/2)²`, satisfies the hypotheses of Proposition 20.3 (`quadGame_satisfiesProp203`), is
  symmetric, and `(0, 0)` is a (symmetric) equilibrium.
* **Comments after the proof** (p. 20): existence, not uniqueness (`claim_2_4_g`, BoS has two
  equilibria). The book's "Proposition 20.3 does not apply to any game in which some player has
  finitely many actions" is false for one-point action sets (`claim_2_4_h_printed_false`); the
  correct statement needs at least two (finitely many) actions (`claim_2_4_h`).
* **Exercise 20.4**: a symmetric two-player game satisfying the hypotheses of Proposition 20.3
  has a symmetric equilibrium (`exercise_20_4`), by Kakutani's theorem applied to
  `x ↦ B₁(x, x)` on `A₁` (the finite part, `exercise_20_4_2`, is in `Examples`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames MWG.SimultaneousMoveGames
open Function Filter Topology

/-! ### Kakutani's fixed point theorem (Lemma 20.1) -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed-graph condition of Lemma 20.1 (O&R, p. 20), for `f : X → 2^X` given as a map
`E → Set E` considered on `X`: whenever `xₙ ∈ X`, `yₙ ∈ f(xₙ)`, `xₙ → x ∈ X` and `yₙ → y`, then
`y ∈ f(x)`. -/
def SeqClosedGraph (X : Set E) (f : E → Set E) : Prop :=
  ∀ (x y : ℕ → E) (x₀ y₀ : E), (∀ n, x n ∈ X) → x₀ ∈ X → (∀ n, y n ∈ f (x n)) →
    Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ f x₀

omit [NormedSpace ℝ E] in
/-- For closed `X`, the sequential closed-graph condition is closedness of the graph of `f` over
`X` (LeanEconomics' `graphOn`). -/
theorem seqClosedGraph_iff {X : Set E} {f : E → Set E} (hX : IsClosed X) :
    SeqClosedGraph X f ↔ IsClosed (LeanEconomics.FixedPoint.graphOn X f) := by
  constructor
  · intro h
    refine IsSeqClosed.isClosed fun p q hp hq => ?_
    have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
    have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    have hq1 : q.1 ∈ X := hX.mem_of_tendsto h1 (Eventually.of_forall fun n => (hp n).1)
    exact ⟨hq1, h _ _ _ _ (fun n => (hp n).1) hq1 (fun n => (hp n).2) h1 h2⟩
  · intro h x y x₀ y₀ hx _ hy hxl hyl
    have hmem : (x₀, y₀) ∈ LeanEconomics.FixedPoint.graphOn X f :=
      h.mem_of_tendsto (hxl.prodMk_nhds hyl) (Eventually.of_forall fun n => ⟨hx n, hy n⟩)
    exact hmem.2

omit [NormedSpace ℝ E] in
/-- A continuous single-valued map, as a correspondence, has a closed graph. -/
theorem seqClosedGraph_singleton {g : E → E} (hg : Continuous g) (X : Set E) :
    SeqClosedGraph X fun x => {g x} := by
  intro x y x₀ y₀ _ _ hy hxl hyl
  have hyx : y = fun n => g (x n) := funext hy
  subst hyx
  exact tendsto_nhds_unique hyl ((hg.tendsto x₀).comp hxl)

/-- **Lemma 20.1** (Kakutani's fixed point theorem, O&R, p. 20), in a real normed space, with
`X` nonempty (see `lemma_20_1_printed_false`). Obtained from LeanEconomics' `kakutani`. -/
theorem lemma_20_1_normed {X : Set E} {f : E → Set E} (hne : X.Nonempty) (hc : IsCompact X)
    (hconv : Convex ℝ X) (hfX : ∀ x ∈ X, f x ⊆ X)
    (hf : ∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) (hgr : SeqClosedGraph X f) :
    ∃ x ∈ X, x ∈ f x :=
  LeanEconomics.FixedPoint.kakutani hc hconv hne (fun x hx => (hf x hx).1)
    (fun x hx => (hf x hx).2) hfX ((seqClosedGraph_iff hc.isClosed).mp hgr)

/-- **Lemma 20.1** (Kakutani's fixed point theorem, O&R, p. 20). Let `X ⊆ ℝⁿ` be nonempty,
compact and convex, and `f : X → 2^X` with `f(x)` nonempty and convex for all `x ∈ X` and a
closed graph. Then `x* ∈ f(x*)` for some `x* ∈ X`. The book omits `X ≠ ∅`
(`lemma_20_1_printed_false`). Obtained from LeanEconomics' `kakutani_euclidean`. -/
theorem lemma_20_1 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    (hc : IsCompact X) (hconv : Convex ℝ X) (hfX : ∀ x ∈ X, f x ⊆ X)
    (hf : ∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) (hgr : SeqClosedGraph X f) :
    ∃ x ∈ X, x ∈ f x :=
  LeanEconomics.FixedPoint.kakutani_euclidean hc hconv hne (fun x hx => (hf x hx).1)
    (fun x hx => (hf x hx).2) hfX ((seqClosedGraph_iff hc.isClosed).mp hgr)

/-- **Lemma 20.1** (O&R, p. 20), printed version false. Without `X ≠ ∅` the statement fails:
`X = ∅` is compact and convex and satisfies the conditions on `f` vacuously, but has no fixed
point. -/
theorem lemma_20_1_printed_false (n : ℕ) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Set _),
      IsCompact X ∧ Convex ℝ X ∧ (∀ x ∈ X, f x ⊆ X) ∧
        (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧ SeqClosedGraph X f ∧
        ¬∃ x ∈ X, x ∈ f x :=
  ⟨∅, fun _ => ∅, isCompact_empty, convex_empty, fun _ h => h.elim, fun _ h => h.elim,
    fun _ _ _ _ _ h => h.elim, fun ⟨_, h, _⟩ => h⟩

/-- **Lemma 20.1** (O&R, p. 20): its hypotheses hold for `X = [0, 1] ⊆ ℝ` and `f(x) = {1 - x}`
(fixed point `1/2`), and for `X = {0} ⊆ ℝⁿ` with `f(x) = {0}`. -/
theorem lemma_20_1_instance (n : ℕ) :
    ((Set.Icc (0 : ℝ) 1).Nonempty ∧ IsCompact (Set.Icc (0 : ℝ) 1) ∧
      Convex ℝ (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ({1 - x} : Set ℝ) ⊆ Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ({1 - x} : Set ℝ).Nonempty ∧ Convex ℝ ({1 - x} : Set ℝ)) ∧
      SeqClosedGraph (Set.Icc (0 : ℝ) 1) (fun x => {1 - x})) ∧
    (({0} : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      IsCompact ({0} : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex ℝ ({0} : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))), ({0} : Set _) ⊆ {0}) ∧
      (∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))),
        ({0} : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
          Convex ℝ ({0} : Set (EuclideanSpace ℝ (Fin n)))) ∧
      SeqClosedGraph ({0} : Set (EuclideanSpace ℝ (Fin n))) (fun _ => {0})) := by
  refine ⟨⟨Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc, convex_Icc 0 1, ?_,
    fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton (continuous_const.sub continuous_id) _⟩,
    Set.singleton_nonempty _, isCompact_singleton, convex_singleton _, fun _ _ => le_rfl,
    fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton continuous_const _⟩
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-! ### Exercise 20.2: each hypothesis of Kakutani's theorem is needed -/

/-- **Exercise 20.2 (i)** (O&R, p. 20). Compactness is needed: `X = [0, ∞)` and `f(x) = {x + 1}`
satisfy all the other hypotheses of Lemma 20.1 (`X` nonempty and convex, values nonempty and
convex, closed graph), `X` is not compact, and there is no fixed point. -/
theorem exercise_20_2_i :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ ¬IsCompact X ∧ Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧
      SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨Set.Ici 0, fun x => {x + 1}, ⟨0, Set.mem_Ici.mpr le_rfl⟩,
    fun h => not_bddAbove_Ici (0 : ℝ) h.bddAbove, convex_Ici 0, ?_,
    fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton (continuous_id.add continuous_const) _, ?_⟩
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
  · rintro ⟨x, -, hx⟩
    rw [Set.mem_singleton_iff] at hx
    linarith

/-- **Exercise 20.2 (ii)** (O&R, p. 20). Convexity of `X` is needed: `X = {0, 1}` and
`f(x) = {1 - x}` satisfy all the other hypotheses, `X` is not convex, and there is no fixed
point. (MWG's `circle_rotation_no_fixedPoint` is the analogous example with a circle.) -/
theorem exercise_20_2_ii :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ IsCompact X ∧ ¬Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧
      SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨{0, 1}, fun x => {1 - x}, Set.insert_nonempty _ _, (Set.toFinite _).isCompact,
    fun h => ?_, ?_, fun _ _ => ⟨Set.singleton_nonempty _, convex_singleton _⟩,
    seqClosedGraph_singleton (continuous_const.sub continuous_id) _, ?_⟩
  · have := footnote_8_5 (Set.toFinite _) h (Set.mem_insert 0 {1})
      (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    norm_num at this
  · intro x hx y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rcases hx with rfl | hx
    · norm_num
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      norm_num
  · rintro ⟨x, hx, hfx⟩
    rw [Set.mem_singleton_iff] at hfx
    rcases hx with rfl | hx
    · norm_num at hfx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      norm_num at hfx

/-- The correspondence of Exercise 20.2 (iii): `f(x) = {1}` for `x < 1/2`, `{0, 1}` at `1/2`,
`{0}` for `x > 1/2`. -/
def exercise_20_2_iii_corr (x : ℝ) : Set ℝ := {y | (x ≤ 1 / 2 ∧ y = 1) ∨ (1 / 2 ≤ x ∧ y = 0)}

/-- **Exercise 20.2 (iii)** (O&R, p. 20). Convexity of the values is needed: on `X = [0, 1]`,
`f(x) = {1}` for `x < 1/2`, `{0, 1}` at `1/2` and `{0}` for `x > 1/2` satisfies all the other
hypotheses (its graph is closed), `f(1/2)` is not convex, and there is no fixed point. -/
theorem exercise_20_2_iii :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty) ∧ (∃ x ∈ X, ¬Convex ℝ (f x)) ∧
      SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨Set.Icc 0 1, exercise_20_2_iii_corr, Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc,
    convex_Icc 0 1, ?_, ?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩, ?_, ?_⟩
  · rintro x - y (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> norm_num
  · intro x _
    rcases le_total x (1 / 2) with h | h
    · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  · have h0 : (0 : ℝ) ∈ exercise_20_2_iii_corr (1 / 2) := Or.inr ⟨le_rfl, rfl⟩
    have h1 : (1 : ℝ) ∈ exercise_20_2_iii_corr (1 / 2) := Or.inl ⟨le_rfl, rfl⟩
    have hm := h h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩ <;> norm_num at hm
  · have hcl : IsClosed {p : ℝ × ℝ | (p.1 ≤ 1 / 2 ∧ p.2 = 1) ∨ (1 / 2 ≤ p.1 ∧ p.2 = 0)} :=
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)).union
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_eq continuous_snd continuous_const))
    intro x y x₀ y₀ _ _ hy hxl hyl
    exact hcl.mem_of_tendsto (hxl.prodMk_nhds hyl) (Eventually.of_forall hy)
  · rintro ⟨x, -, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ <;> norm_num at hx

/-- The correspondence of Exercise 20.2 (iv): `f(x) = {1}` for `x ≤ 1/2`, `{0}` for
`x > 1/2`. -/
noncomputable def exercise_20_2_iv_corr (x : ℝ) : Set ℝ := if x ≤ 1 / 2 then {1} else {0}

/-- **Exercise 20.2 (iv)** (O&R, p. 20). The closed graph is needed: on `X = [0, 1]`,
`f(x) = {1}` for `x ≤ 1/2` and `{0}` for `x > 1/2` satisfies all the other hypotheses, its graph
is not closed, and there is no fixed point. -/
theorem exercise_20_2_iv :
    ∃ (X : Set ℝ) (f : ℝ → Set ℝ), X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      (∀ x ∈ X, f x ⊆ X) ∧ (∀ x ∈ X, (f x).Nonempty ∧ Convex ℝ (f x)) ∧
      ¬SeqClosedGraph X f ∧ ¬∃ x ∈ X, x ∈ f x := by
  refine ⟨Set.Icc 0 1, exercise_20_2_iv_corr, Set.nonempty_Icc.mpr zero_le_one, isCompact_Icc,
    convex_Icc 0 1, ?_, ?_, fun h => ?_, ?_⟩
  · intro x _ y hy
    unfold exercise_20_2_iv_corr at hy
    split_ifs at hy <;> rw [Set.mem_singleton_iff] at hy <;> subst hy <;> norm_num
  · intro x _
    unfold exercise_20_2_iv_corr
    split_ifs
    · exact ⟨Set.singleton_nonempty _, convex_singleton _⟩
    · exact ⟨Set.singleton_nonempty _, convex_singleton _⟩
  · obtain ⟨x, hxe⟩ : ∃ x : ℕ → ℝ, x = fun n : ℕ => 1 / 2 + 1 / ((n : ℝ) + 1) / 2 := ⟨_, rfl⟩
    have hxn : ∀ n : ℕ, x n = 1 / 2 + 1 / ((n : ℝ) + 1) / 2 := fun n => by rw [hxe]
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
      (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hxX : ∀ n, x n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨by linarith [hpos n, hxn n], by linarith [hle n, hxn n]⟩
    have hxl : Tendsto x atTop (𝓝 (1 / 2)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)).const_add (1 / 2 : ℝ)
      rw [zero_div, add_zero] at this
      rw [hxe]
      exact this
    have hy : ∀ n, (0 : ℝ) ∈ exercise_20_2_iv_corr (x n) := by
      intro n
      have : ¬x n ≤ 1 / 2 := by linarith [hpos n, hxn n]
      simp only [exercise_20_2_iv_corr, this, ↓reduceIte, Set.mem_singleton_iff]
    have h0 := h x (fun _ => 0) (1 / 2) 0 hxX ⟨by norm_num, by norm_num⟩ hy hxl
      tendsto_const_nhds
    simp [exercise_20_2_iv_corr] at h0
  · rintro ⟨x, -, hx⟩
    unfold exercise_20_2_iv_corr at hx
    split_ifs at hx with h <;> rw [Set.mem_singleton_iff] at hx <;> subst hx <;> norm_num at h

/-! ### Games whose actions are points of subsets of normed spaces -/

variable {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {S : (i : ι) → Set (V i)}

/-- A profile of actions `aᵢ ∈ S i` as a point of the ambient product space `∏ V i`. -/
def profileVal (a : Profile fun i => S i) : (i : ι) → V i := fun i => (a i : V i)

/-- The profile of actions given by a point of `∏ S i`. -/
def profileMk (x : (i : ι) → V i) (hx : x ∈ Set.univ.pi S) : Profile fun i => S i :=
  fun i => ⟨x i, hx i (Set.mem_univ i)⟩

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
@[simp] theorem profileVal_profileMk (x : (i : ι) → V i) (hx : x ∈ Set.univ.pi S) :
    profileVal (profileMk x hx) = x := rfl

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
theorem profileVal_mem (a : Profile fun i => S i) : profileVal a ∈ Set.univ.pi S :=
  fun i _ => (a i).2

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
theorem profileVal_injective : Injective (profileVal (S := S)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

omit [∀ i, NormedSpace ℝ (V i)] in
theorem continuous_profileVal : Continuous (profileVal (S := S)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

omit [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] in
theorem profileVal_update [DecidableEq ι] (a : Profile fun i => S i) (i : ι) (x : S i) :
    profileVal (update a i x) = update (profileVal a) i (x : V i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [profileVal]
  · simp [profileVal, update_of_ne hj]

omit [∀ i, NormedSpace ℝ (V i)] in
/-- Convergence of action profiles is convergence in the ambient space. -/
theorem tendsto_profile_iff {β : Type*} {l : Filter β} {a : β → Profile fun i => S i}
    {a₀ : Profile fun i => S i} :
    Tendsto a l (𝓝 a₀) ↔ Tendsto (fun n => profileVal (a n)) l (𝓝 (profileVal a₀)) := by
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  exact forall_congr' fun _ => tendsto_subtype_rng

/-- **Claim** (O&R, §2.4, p. 20). The definition of a preference relation quasi-concave on
`Aᵢ`, stated without decidability: see `claim_2_4_c` for the book's form. -/
def StrategicGame.IsQuasiConcaveOn (G : StrategicGame ι fun i => S i) (i : ι) : Prop :=
  ∀ a : Profile fun i => S i, Convex ℝ
    {x : V i | ∃ b : Profile fun i => S i, others b i = others a i ∧ (b i : V i) = x ∧
      G.pref i b a}

/-- **Claim** (O&R, §2.4, p. 20). `≿ᵢ` is *quasi-concave on `Aᵢ`* iff for every `a* ∈ A` the
set `{aᵢ ∈ Aᵢ : (a*₋ᵢ, aᵢ) ≿ᵢ a*}` is convex. -/
theorem claim_2_4_c [DecidableEq ι] (G : StrategicGame ι fun i => S i) (i : ι) :
    G.IsQuasiConcaveOn i ↔
      ∀ a : Profile fun i => S i,
        Convex ℝ (Subtype.val '' {x : S i | G.pref i (combine (others a i) x) a}) := by
  have hset : ∀ a : Profile fun i => S i,
      {x : V i | ∃ b : Profile fun i => S i, others b i = others a i ∧ (b i : V i) = x ∧
        G.pref i b a} = Subtype.val '' {x : S i | G.pref i (combine (others a i) x) a} := by
    intro a
    ext x
    constructor
    · rintro ⟨b, hb, rfl, hpref⟩
      refine ⟨b i, ?_, rfl⟩
      change G.pref i (combine (others a i) (b i)) a
      rw [← hb, combine_others_self]
      exact hpref
    · rintro ⟨y, hy, rfl⟩
      exact ⟨combine (others a i) y, others_combine _ _, by rw [combine_self], hy⟩
  simp only [StrategicGame.IsQuasiConcaveOn, hset]

/-- Quasi-concavity on `Aᵢ` with `Function.update`: every set
`{aᵢ ∈ Aᵢ : update a* i aᵢ ≿ᵢ a*}` is convex. -/
theorem StrategicGame.isQuasiConcaveOn_iff_update [DecidableEq ι]
    (G : StrategicGame ι fun i => S i) (i : ι) :
    G.IsQuasiConcaveOn i ↔
      ∀ a : Profile fun i => S i,
        Convex ℝ (Subtype.val '' {x : S i | G.pref i (update a i x) a}) := by
  rw [claim_2_4_c]
  simp only [combine_others]

/-- The hypotheses of Proposition 20.3 (O&R, p. 20): every action set `Aᵢ` is a nonempty
compact convex subset of a real normed space, and every preference relation `≿ᵢ` is continuous
and quasi-concave on `Aᵢ`. -/
def StrategicGame.SatisfiesProp203 (G : StrategicGame ι fun i => S i) : Prop :=
  ∀ i, (S i).Nonempty ∧ IsCompact (S i) ∧ Convex ℝ (S i) ∧ SeqContinuousPref (G.pref i) ∧
    G.IsQuasiConcaveOn i

/-! ### The steps of the proof of Proposition 20.3 -/

omit [∀ i, NormedSpace ℝ (V i)] in
/-- **Claim** (O&R, §2.4, proof of Proposition 20.3, p. 20). If `Aᵢ` is compact and `≿ᵢ` is
continuous, then `Bᵢ(a₋ᵢ)` is nonempty for every `a`: a continuous preference relation attains
a maximum on a compact set. (The upper contour sets `{x : (a₋ᵢ, x) ≿ᵢ (a₋ᵢ, y)}` are closed,
nonempty and directed, so they have a common point by Cantor's intersection theorem.) -/
theorem claim_2_4_d (G : StrategicGame ι fun i => S i) (i : ι) (hc : IsCompact (S i))
    (hcont : SeqContinuousPref (G.pref i)) (a : Profile fun i => S i) :
    (G.bestResponse i (others a i)).Nonempty := by
  classical
  have hP := G.isPreference i
  let U : S i → Set (V i) := fun y =>
    {x | ∃ hx : x ∈ S i, G.pref i (update a i ⟨x, hx⟩) (update a i y)}
  have hUsub : ∀ y, U y ⊆ S i := fun y x hx => hx.1
  have hUcl : ∀ y, IsClosed (U y) := by
    intro y
    refine IsSeqClosed.isClosed fun xs x hxs hlim => ?_
    have hxS : x ∈ S i :=
      hc.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hUsub y (hxs n))
    choose hS hpref using hxs
    refine ⟨hxS, hcont _ _ _ _ ?_ tendsto_const_nhds hpref⟩
    have hsub : Tendsto (fun n => (⟨xs n, hS n⟩ : S i)) atTop (𝓝 ⟨x, hxS⟩) :=
      tendsto_subtype_rng.mpr hlim
    exact ((continuous_const.update i continuous_id).tendsto _).comp hsub
  have hdir : Directed (· ⊇ ·) U := by
    intro y₁ y₂
    rcases hP.complete (update a i y₁) (update a i y₂) with h | h
    · exact ⟨y₁, le_rfl, fun x hx => ⟨hx.1, hP.trans _ _ _ hx.2 h⟩⟩
    · exact ⟨y₂, fun x hx => ⟨hx.1, hP.trans _ _ _ hx.2 h⟩, le_rfl⟩
  have hne : ∀ y, (U y).Nonempty := fun y => ⟨y, y.2, hP.refl _⟩
  have : Nonempty (S i) := ⟨a i⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U hdir
    hne (fun y => hc.of_isClosed_subset (hUcl y) (hUsub y)) hUcl
  rw [Set.mem_iInter] at hx
  obtain ⟨hxS, -⟩ := hx (a i)
  refine ⟨⟨x, hxS⟩, (G.mem_bestResponse_iff_update i a _).mpr fun x' => ?_⟩
  obtain ⟨_, h⟩ := hx x'
  exact h

/-- **Claim** (O&R, §2.4, proof of Proposition 20.3, p. 20). If `≿ᵢ` is quasi-concave on `Aᵢ`,
then `Bᵢ(a₋ᵢ)` is convex (as a subset of the ambient space). -/
theorem claim_2_4_e (G : StrategicGame ι fun i => S i) (i : ι) (hqc : G.IsQuasiConcaveOn i)
    (a : Profile fun i => S i) : Convex ℝ (Subtype.val '' G.bestResponse i (others a i)) := by
  classical
  rcases (G.bestResponse i (others a i)).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, Set.image_empty]
    exact convex_empty
  · have heq : Subtype.val '' G.bestResponse i (others a i) =
        {x : V i | ∃ b : Profile fun i => S i, others b i = others (update a i x₀) i ∧
          (b i : V i) = x ∧ G.pref i b (update a i x₀)} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨update a i y, by simp, by simp, (G.mem_bestResponse_iff_update i a y).mp hy x₀⟩
      · rintro ⟨b, hb, rfl, hpref⟩
        rw [others_update] at hb
        have hb' : b = update a i (b i) := eq_update_of_others_eq hb
        refine ⟨b i, (G.mem_bestResponse_iff_update i a (b i)).mpr fun x' => ?_, rfl⟩
        rw [← hb']
        exact (G.isPreference i).trans _ _ _ hpref
          ((G.mem_bestResponse_iff_update i a x₀).mp hx₀ x')
    rw [heq]
    exact hqc _

/-- The best responses of a player with continuous preferences form a closed graph
(sequential form, any topological action spaces): if `aₙ → a`, `xₙ → x` and
`xₙ ∈ Bᵢ(aₙ₋ᵢ)` for all `n`, then `x ∈ Bᵢ(a₋ᵢ)`. -/
theorem bestResponse_seqClosed {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (G : StrategicGame ι A) (i : ι) (hcont : SeqContinuousPref (G.pref i))
    {a : ℕ → Profile A} {x : ℕ → A i} {a₀ : Profile A} {x₀ : A i}
    (ha : Tendsto a atTop (𝓝 a₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hax : ∀ n, x n ∈ G.bestResponse i (others (a n) i)) :
    x₀ ∈ G.bestResponse i (others a₀ i) := by
  classical
  refine (G.mem_bestResponse_iff_update i a₀ x₀).mpr fun x' => ?_
  refine hcont _ _ _ _ ?_ ?_ fun n => (G.mem_bestResponse_iff_update i (a n) (x n)).mp (hax n) x'
  · exact ((continuous_fst.update i continuous_snd).tendsto (a₀, x₀)).comp (ha.prodMk_nhds hx)
  · exact ((continuous_id.update i continuous_const).tendsto a₀).comp ha

/-- **Claim** (O&R, §2.4, proof of Proposition 20.3, p. 20). If every `≿ᵢ` is continuous, the
best-response correspondence `B` has a closed graph: `aₙ → a`, `bₙ → b` and `bₙ ∈ B(aₙ)` for
all `n` imply `b ∈ B(a)`. -/
theorem claim_2_4_f {A : ι → Type*} [∀ i, TopologicalSpace (A i)] (G : StrategicGame ι A)
    (hcont : ∀ i, SeqContinuousPref (G.pref i)) {a b : ℕ → Profile A} {a₀ b₀ : Profile A}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hab : ∀ n, b n ∈ G.bestResponseCorr (a n)) : b₀ ∈ G.bestResponseCorr a₀ :=
  (G.mem_bestResponseCorr a₀ b₀).mpr fun i =>
    bestResponse_seqClosed G i (hcont i) ha (((continuous_apply i).tendsto b₀).comp hb)
      fun n => (G.mem_bestResponseCorr (a n) (b n)).mp (hab n) i

/-! ### Proposition 20.3 -/

/-- **Proposition 20.3** (O&R, p. 20). A strategic game `⟨N, (Aᵢ), (≿ᵢ)⟩` with finitely many
players has a Nash equilibrium if for every player `i` the action set `Aᵢ` is a nonempty
compact convex subset of a real normed space (a Euclidean space in the book:
`proposition_20_3_euclidean`) and `≿ᵢ` is continuous and quasi-concave on `Aᵢ`. As in the book,
Kakutani's theorem (`LeanEconomics.FixedPoint.kakutani`) is applied to `B(a) = ×ᵢ Bᵢ(a₋ᵢ)`,
viewed in `∏ V i`; its fixed points are Nash equilibria (`claim_2_4_b`). -/
theorem proposition_20_3 [Finite ι] (G : StrategicGame ι fun i => S i)
    (hG : G.SatisfiesProp203) : ∃ a, G.IsNashEquilibrium a := by
  classical
  have := Fintype.ofFinite ι
  let K : Set ((i : ι) → V i) := Set.univ.pi S
  let Fc : ((i : ι) → V i) → Set ((i : ι) → V i) := fun x =>
    {y | ∃ a b : Profile fun i => S i, profileVal a = x ∧ profileVal b = y ∧
      b ∈ G.bestResponseCorr a}
  have hKc : IsCompact K := isCompact_univ_pi fun i => (hG i).2.1
  have hKconv : Convex ℝ K := convex_pi fun i _ => (hG i).2.2.1
  have hKne : K.Nonempty := Set.univ_pi_nonempty_iff.mpr fun i => (hG i).1
  have hFeq : ∀ x (hx : x ∈ K), Fc x =
      Set.univ.pi fun i => Subtype.val '' G.bestResponse i (others (profileMk x hx) i) := by
    intro x hx
    ext y
    constructor
    · rintro ⟨a, b, rfl, rfl, hb⟩ i -
      have hamk : profileMk (profileVal a) hx = a := profileVal_injective rfl
      rw [hamk]
      exact ⟨b i, (G.mem_bestResponseCorr a b).mp hb i, rfl⟩
    · intro h
      choose c hc hcy using fun i => h i (Set.mem_univ i)
      exact ⟨profileMk x hx, c, rfl, funext hcy, (G.mem_bestResponseCorr _ _).mpr hc⟩
  have hFne : ∀ x ∈ K, (Fc x).Nonempty := by
    intro x hx
    rw [hFeq x hx]
    exact Set.univ_pi_nonempty_iff.mpr fun i =>
      (claim_2_4_d G i (hG i).2.1 (hG i).2.2.2.1 _).image _
  have hFconv : ∀ x ∈ K, Convex ℝ (Fc x) := by
    intro x hx
    rw [hFeq x hx]
    exact convex_pi fun i _ => claim_2_4_e G i (hG i).2.2.2.2 _
  have hFK : ∀ x ∈ K, Fc x ⊆ K := by
    rintro x - y ⟨a, b, -, rfl, -⟩
    exact profileVal_mem b
  have hgraph : SeqClosedGraph K Fc := by
    intro xs ys x y _ hx hys hxl hyl
    choose as bs has hbs hbr using hys
    have hyK : y ∈ K := hKc.isClosed.mem_of_tendsto hyl
      (Eventually.of_forall fun n => hbs n ▸ profileVal_mem (bs n))
    refine ⟨profileMk x hx, profileMk y hyK, rfl, rfl, ?_⟩
    refine claim_2_4_f G (fun i => (hG i).2.2.2.1) ?_ ?_ hbr
    · rw [tendsto_profile_iff]
      simpa only [has, profileVal_profileMk] using hxl
    · rw [tendsto_profile_iff]
      simpa only [hbs, profileVal_profileMk] using hyl
  obtain ⟨x, -, a, b, hax, hbx, hb⟩ :=
    lemma_20_1_normed hKne hKc hKconv hFK (fun x hx => ⟨hFne x hx, hFconv x hx⟩) hgraph
  have hab : a = b := profileVal_injective (hax.trans hbx.symm)
  subst hab
  exact ⟨a, ((G.claim_2_4_b a).2).mpr hb⟩

/-- **Proposition 20.3** (O&R, p. 20), with the action sets in Euclidean spaces
`Aᵢ ⊆ ℝ^{mᵢ}` as printed. -/
theorem proposition_20_3_euclidean [Finite ι] {m : ι → ℕ}
    {T : (i : ι) → Set (EuclideanSpace ℝ (Fin (m i)))} (G : StrategicGame ι fun i => T i)
    (hG : G.SatisfiesProp203) : ∃ a, G.IsNashEquilibrium a :=
  proposition_20_3 G hG

/-! ### Payoff form: the bridge to MWG Proposition 8.D.3 -/

/-- Payoff functions continuous on `∏ S i` and quasi-concave in the own action (the hypotheses
of MWG's `nash_exists_of_quasiconcave`) give a game satisfying the hypotheses of
Proposition 20.3 (O&R, p. 20): continuity of `≿ᵢ` from continuity of `uᵢ`
(`seqContinuousPref_of_represents`), quasi-concavity on `Aᵢ` from `QuasiconcaveOn`. -/
theorem satisfiesProp203_ofPayoff [DecidableEq ι] {u : ι → ((i : ι) → V i) → ℝ}
    (hSne : ∀ i, (S i).Nonempty) (hcpt : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi S))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi S, QuasiconcaveOn ℝ (S i) fun t => u i (update s i t)) :
    (StrategicGame.ofPayoff (restrictGame u S)).SatisfiesProp203 := by
  intro i
  refine ⟨hSne i, hcpt i, hconv i, ?_, ?_⟩
  · refine seqContinuousPref_of_represents (StrategicGame.ofPayoff_isPayoffRep _ i) ?_
    exact (hcont i).comp_continuous continuous_profileVal profileVal_mem
  · intro a
    have hset : {x : V i | ∃ b : Profile fun i => S i, others b i = others a i ∧
        (b i : V i) = x ∧ (StrategicGame.ofPayoff (restrictGame u S)).pref i b a} =
        {x | x ∈ S i ∧ u i (profileVal a) ≤ u i (update (profileVal a) i x)} := by
      ext x
      constructor
      · rintro ⟨b, hb, rfl, hpref⟩
        have hb' : b = update a i (b i) := eq_update_of_others_eq hb
        have h2 := profileVal_update a i (b i)
        rw [← hb'] at h2
        refine ⟨(b i).2, ?_⟩
        rw [← h2]
        exact hpref
      · rintro ⟨hx, hle⟩
        refine ⟨update a i ⟨x, hx⟩, by simp, by simp, ?_⟩
        change u i (profileVal a) ≤ u i (profileVal (update a i ⟨x, hx⟩))
        rw [profileVal_update]
        exact hle
    rw [hset]
    exact hqc i _ (profileVal_mem a) _

/-- **Proposition 20.3** (O&R, p. 20), payoff form: the game `⟨N, (Sᵢ), (uᵢ)⟩` with nonempty
compact convex `Sᵢ`, payoffs continuous on `∏ Sᵢ` and quasi-concave in the own action has a
Nash equilibrium. This is MWG's Proposition 8.D.3 (`nash_exists_of_quasiconcave`), read through
the bridge `isNashEquilibrium_ofPayoff_iff`. -/
theorem proposition_20_3_payoff [Finite ι] [DecidableEq ι] {u : ι → ((i : ι) → V i) → ℝ}
    (hSne : ∀ i, (S i).Nonempty) (hcpt : ∀ i, IsCompact (S i)) (hconv : ∀ i, Convex ℝ (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi S))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi S, QuasiconcaveOn ℝ (S i) fun t => u i (update s i t)) :
    ∃ a, (StrategicGame.ofPayoff (restrictGame u S)).IsNashEquilibrium a := by
  obtain ⟨s, hs, hne⟩ := nash_exists_of_quasiconcave hSne hcpt hconv hcont hqc
  exact ⟨_, (StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).mpr
    (isNashEquilibrium_restrictGame hs hne)⟩

/-- The payoff form of Proposition 20.3 (O&R, p. 20) also follows from the preference form
(`proposition_20_3`) through `satisfiesProp203_ofPayoff`. -/
theorem proposition_20_3_payoff_of_pref [Finite ι] [DecidableEq ι]
    {u : ι → ((i : ι) → V i) → ℝ} (hSne : ∀ i, (S i).Nonempty) (hcpt : ∀ i, IsCompact (S i))
    (hconv : ∀ i, Convex ℝ (S i)) (hcont : ∀ i, ContinuousOn (u i) (Set.univ.pi S))
    (hqc : ∀ i, ∀ s ∈ Set.univ.pi S, QuasiconcaveOn ℝ (S i) fun t => u i (update s i t)) :
    ∃ a, (StrategicGame.ofPayoff (restrictGame u S)).IsNashEquilibrium a :=
  proposition_20_3 _ (satisfiesProp203_ofPayoff hSne hcpt hconv hcont hqc)

/-! ### Comments after the proof (p. 20) -/

/-- **Claim** (O&R, §2.4, p. 20). Proposition 20.3 asserts existence, not uniqueness: a game can
have more than one Nash equilibrium (BoS, Example 15.3). -/
theorem claim_2_4_g :
    ∃ a b, a ≠ b ∧ bos.IsNashEquilibrium a ∧ bos.IsNashEquilibrium b := by
  have h := example_15_3
  rw [Set.ext_iff] at h
  refine ⟨_, _, fun hab => ?_, (h _).mpr (Or.inl rfl), (h _).mpr (Or.inr rfl)⟩
  have := congrFun hab 0
  simp at this

/-- **Claim** (O&R, §2.4, p. 20), corrected. Proposition 20.3 does not apply to a game in which
some player has *at least two but finitely many* actions: a finite set with two or more points is
not convex (MWG's `footnote_8_5`). -/
theorem claim_2_4_h (G : StrategicGame ι fun i => S i) {i : ι} (hfin : (S i).Finite)
    (hnt : (S i).Nontrivial) : ¬G.SatisfiesProp203 :=
  fun hG => hnt.not_subsingleton (footnote_8_5 hfin (hG i).2.2.1)

/-- The two-player game in which each player's only action is `0 ∈ ℝ`. -/
noncomputable def pointGame : StrategicGame (Fin 2) fun _ => ↥({0} : Set ℝ) :=
  StrategicGame.ofPayoff (restrictGame (E := fun _ => ℝ) (fun _ _ => 0) fun _ => {0})

/-- **Claim** (O&R, §2.4, p. 20), printed version false. "Proposition 20.3 does not apply to any
game in which some player has finitely many actions" fails when the finite action set is a
single point: in `pointGame` every action set is the finite set `{0}`, yet the game satisfies all
the hypotheses of Proposition 20.3 (and has a Nash equilibrium). -/
theorem claim_2_4_h_printed_false :
    (∀ _ : Fin 2, ({0} : Set ℝ).Finite) ∧ pointGame.SatisfiesProp203 ∧
      ∃ a, pointGame.IsNashEquilibrium a := by
  have h : pointGame.SatisfiesProp203 :=
    satisfiesProp203_ofPayoff (V := fun _ => ℝ) (fun _ => Set.singleton_nonempty 0)
      (fun _ => isCompact_singleton) (fun _ => convex_singleton 0)
      (fun _ => continuousOn_const)
      (fun _ _ _ _ => (Set.subsingleton_singleton.anti fun _ hx => hx.1).convex)
  exact ⟨fun _ => Set.finite_singleton 0, h, proposition_20_3 _ h⟩

/-! ### Exercise 20.4: symmetric equilibria -/

/-- **Exercise 20.4** (O&R, pp. 20-21). A symmetric two-player game (`A₁ = A₂ = T`, and
`(a₁, a₂) ≿₁ (b₁, b₂) ⟺ (a₂, a₁) ≿₂ (b₂, b₁)`) satisfying the hypotheses of Proposition 20.3
has a symmetric equilibrium `(a*, a*)`. Kakutani's theorem is applied to `x ↦ B₁(x)` on `A₁`
(player 1's best responses when player 2 plays `x`); a fixed point `a* ∈ B₁(a*)` gives player 1's
equilibrium condition, and symmetry gives player 2's. -/
theorem exercise_20_4 {T : Set E} (G : StrategicGame (Fin 2) fun _ => ↥T)
    (hG : G.SatisfiesProp203) (hsym : G.IsSymmetric) :
    ∃ x : T, G.IsSymmetricEquilibrium (prof2 x x) := by
  classical
  obtain ⟨hne, hc, hconv, hcont, hqc⟩ := hG 0
  let br : T → Set T := fun z => G.bestResponse 0 (others (prof2 (B := fun _ => ↥T) z z) 0)
  let Fc : E → Set E := fun x => {y | ∃ (hx : x ∈ T) (hy : y ∈ T), (⟨y, hy⟩ : T) ∈ br ⟨x, hx⟩}
  have hFeq : ∀ x (hx : x ∈ T), Fc x = Subtype.val '' br ⟨x, hx⟩ := by
    intro x hx
    ext y
    constructor
    · rintro ⟨_, hy, h⟩
      exact ⟨⟨y, hy⟩, h, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hx, z.2, hz⟩
  have hprof : ∀ {z : ℕ → T} {z₀ : T}, Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n => prof2 (B := fun _ => ↥T) (z n) (z n)) atTop (𝓝 (prof2 z₀ z₀)) := by
    intro z z₀ hz
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact hz
    · exact hz
  have hgraph : SeqClosedGraph T Fc := by
    intro xs ys x y _ hx hys hxl hyl
    choose hx' hy' hbr using hys
    have hyT : y ∈ T := hc.isClosed.mem_of_tendsto hyl (Eventually.of_forall hy')
    have hxs : Tendsto (fun n => (⟨xs n, hx' n⟩ : T)) atTop (𝓝 ⟨x, hx⟩) :=
      tendsto_subtype_rng.mpr hxl
    have hys : Tendsto (fun n => (⟨ys n, hy' n⟩ : T)) atTop (𝓝 ⟨y, hyT⟩) :=
      tendsto_subtype_rng.mpr hyl
    exact ⟨hx, hyT, bestResponse_seqClosed G 0 hcont (hprof hxs) hys hbr⟩
  have hFT : ∀ x ∈ T, Fc x ⊆ T := by
    intro x hx
    rw [hFeq x hx]
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hFv : ∀ x ∈ T, (Fc x).Nonempty ∧ Convex ℝ (Fc x) := by
    intro x hx
    rw [hFeq x hx]
    exact ⟨(claim_2_4_d G 0 hc hcont _).image _, claim_2_4_e G 0 hqc _⟩
  obtain ⟨x, hx, _, hx'', hbr⟩ := lemma_20_1_normed hne hc hconv hFT hFv hgraph
  let z : T := ⟨x, hx⟩
  have h1 : ∀ x' : T, G.pref 0 (prof2 z z) (prof2 x' z) := by
    intro x'
    have := (G.mem_bestResponse_iff_update 0 (prof2 z z) _).mp hbr x'
    simpa only [update_prof2_zero] using this
  refine ⟨z, ?_, rfl⟩
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  exact ⟨h1, fun y' => (hsym z z y' z).mp (h1 y')⟩

/-! ### An instance: a quadratic game on `[0, 1]` -/

/-- Payoffs of the quadratic game: `uᵢ(a) = -(aᵢ - aⱼ/2)²` (`j ≠ i`). -/
noncomputable def quadU (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := -(x i - x (1 - i) / 2) ^ 2

/-- The quadratic game: two players choose `aᵢ ∈ [0, 1]`, with payoffs `-(aᵢ - aⱼ/2)²`. -/
noncomputable def quadGame : StrategicGame (Fin 2) fun _ => ↥(Set.Icc (0 : ℝ) 1) :=
  StrategicGame.ofPayoff (restrictGame (E := fun _ => ℝ) quadU fun _ => Set.Icc 0 1)

/-- **Proposition 20.3** (O&R, p. 20): its hypotheses hold for the quadratic game (actions in
the nonempty compact convex `[0, 1]`, continuous preferences, quasi-concave on `Aᵢ`). -/
theorem quadGame_satisfiesProp203 : quadGame.SatisfiesProp203 := by
  refine satisfiesProp203_ofPayoff (V := fun _ => ℝ) (fun _ => Set.nonempty_Icc.mpr zero_le_one)
    (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1) (fun i => ?_) (fun i s _ => ?_)
  · exact ((((continuous_apply i).sub ((continuous_apply (1 - i)).div_const 2)).pow 2).neg
      ).continuousOn
  · have hne : (1 - i) ≠ i := by fin_cases i <;> decide
    have hfun : (fun t => quadU i (update s i t)) = fun t => -(t - s (1 - i) / 2) ^ 2 := by
      funext t
      simp [quadU, update_of_ne hne]
    rw [hfun]
    refine ConcaveOn.quasiconcaveOn ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- The quadratic game is symmetric. -/
theorem quadGame_isSymmetric : quadGame.IsSymmetric := by
  intro a₁ a₂ b₁ b₂
  change quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) b₁ b₂ j : ℝ)) ≤
      quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) a₁ a₂ j : ℝ)) ↔
    quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) b₂ b₁ j : ℝ)) ≤
      quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) a₂ a₁ j : ℝ))
  simp [quadU]

/-- The action `0 ∈ [0, 1]`. -/
def zeroIcc : ↥(Set.Icc (0 : ℝ) 1) := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- `(0, 0)` is a symmetric equilibrium of the quadratic game. -/
theorem quadGame_isSymmetricEquilibrium_zero :
    quadGame.IsSymmetricEquilibrium (prof2 zeroIcc zeroIcc) := by
  refine ⟨?_, rfl⟩
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  constructor
  · intro x'
    change quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) x' zeroIcc j : ℝ)) ≤
      quadU 0 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) zeroIcc zeroIcc j : ℝ))
    simpa [quadU, zeroIcc] using sq_nonneg _
  · intro y'
    change quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) zeroIcc y' j : ℝ)) ≤
      quadU 1 (fun j => (prof2 (B := fun _ => ↥(Set.Icc (0 : ℝ) 1)) zeroIcc zeroIcc j : ℝ))
    simpa [quadU, zeroIcc] using sq_nonneg _

/-- **Exercise 20.4** (O&R, pp. 20-21): its hypotheses hold for the quadratic game, which
satisfies the hypotheses of Proposition 20.3 and is symmetric; `(0, 0)` is a symmetric
equilibrium. -/
theorem exercise_20_4_instance :
    quadGame.SatisfiesProp203 ∧ quadGame.IsSymmetric ∧
      ∃ x, quadGame.IsSymmetricEquilibrium (prof2 x x) :=
  ⟨quadGame_satisfiesProp203, quadGame_isSymmetric, _, quadGame_isSymmetricEquilibrium_zero⟩

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Strictly competitive games: maxminimization and Nash equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.5 (pp. 21-24): Lemma 22.1,
Proposition 22.2, the claims of pp. 21-23 and Exercise 24.1. The definitions (Definition 21.1,
strictly competitive games; Definition 21.2, maxminimizers via the security levels
`securityLevel₁`, `securityLevel₂` in `EReal`) are in `ORStrategicGames.NashEquilibrium`.

* **Payoff form.** As the book does from p. 22 on, the results are stated for a payoff game
  `N : NormalForm (Fin 2) B` with `u₂ = -u₁` (MWG's `IsZeroSum2`). Claim 2.5 (a)
  (`claim_2_5_a`) is the reduction: in a strictly competitive game with a representation `u₁` of
  `≿₁`, `-u₁` represents `≿₂`, and the game is `ofPayoff (zeroSumOf u₁)`. Maxminimizers are
  ordinal only when the minima are attained (`claim_2_5_e`, `claim_2_5_e_wlog`); without
  attainment a strictly increasing transformation can change them
  (`claim_2_5_e_needs_attainment`).
* **Sup and inf.** The book writes `max`/`min` as if attained. We work in `EReal` with
  `⨆`/`⨅`, unconditionally: player 1's security level `inf_y u₁(x, y)` and the level
  `ceilingLevel₁ N y = sup_x u₁(x, y)` to which player 2 holds player 1 by playing `y`.
  Lemma 22.1 holds unconditionally (`lemma_22_1`; attained form `lemma_22_1_attained`).
  Proposition 22.2 (`proposition_22_2_a`, `proposition_22_2_b`, `proposition_22_2_c`) holds with
  `sup`/`inf`; in (b) the outer maximum and minimum are attained (at `x*` and `y*`), and (c)
  needs no attainment besides the maxminimizers themselves. Preference forms:
  `proposition_22_2_a_pref`, `proposition_22_2_b_pref`, `proposition_22_2_c_pref`. Instances of
  the hypotheses: the `2 × 2` zero-sum game `saddlePayoff` (`saddlePayoff_instance`,
  `saddlePayoff_pref_instance`).
* **Claims.** Equilibria are the pairs of maxminimizers (`claim_2_5_c`, `claim_2_5_g`);
  interchangeability (`claim_2_5_h`); `sup inf ≤ inf sup` in every game (`claim_2_5_i`, with the
  real bounded form through MWG's `iSup_iInf_le_iInf_iSup_of_bdd`); the value
  (`IsValue`, `claim_2_5_k`) and the guarantee property of equilibrium strategies
  (`claim_2_5_l`).
* **Exercise 24.1.** (a) raising player 1's payoffs cannot make her worse off in equilibrium
  (`exercise_24_1_a`; strict competitiveness of the new game is not needed); (b) removing actions
  of player 1 cannot make her better off (`exercise_24_1_b` for any subset `S ⊆ A₁`, the book's
  case `exercise_24_1_b_remove`); (c) both fail outside strictly competitive games
  (`exercise_24_1_c_a`, `exercise_24_1_c_b`).
* **Bridge to MWG Exercise 8.D.7.** For a finite game, the mixed extension
  `mixedExt N` (actions `Δ₁`, `Δ₂`, payoffs `pay2`) is a two-player payoff game; its Nash
  equilibria are MWG's mixed Nash equilibria (`isMixedNash_iff_mixedExt`), and MWG's
  interchangeability (`exercise_8_D_7c`) is recovered from `claim_2_5_h`
  (`claim_2_5_h_mixed`).
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility MWG.NoncooperativeGames Function

universe u

/-! ### Two-player payoff games with arbitrary action sets -/

/-- The two-player payoff game with action sets `X` (player 1) and `Y` (player 2) and payoff
functions `u₁, u₂ : X → Y → ℝ`. -/
def game2 {X Y : Type u} (u₁ u₂ : X → Y → ℝ) : NormalForm (Fin 2) ![X, Y] where
  payoff i a := if i = 0 then u₁ (a 0) (a 1) else u₂ (a 0) (a 1)

@[simp] theorem game2_payoff_zero {X Y : Type u} (u₁ u₂ : X → Y → ℝ) (x : X) (y : Y) :
    (game2 u₁ u₂).payoff 0 (prof2 (B := ![X, Y]) x y) = u₁ x y := rfl

@[simp] theorem game2_payoff_one {X Y : Type u} (u₁ u₂ : X → Y → ℝ) (x : X) (y : Y) :
    (game2 u₁ u₂).payoff 1 (prof2 (B := ![X, Y]) x y) = u₂ x y := rfl

/-- Nash equilibrium of `game2 u₁ u₂`: `x` maximises `u₁(·, y)` and `y` maximises `u₂(x, ·)`. -/
theorem isNashEquilibrium_game2_iff {X Y : Type u} (u₁ u₂ : X → Y → ℝ) (x : X) (y : Y) :
    (StrategicGame.ofPayoff (game2 u₁ u₂)).IsNashEquilibrium (prof2 (B := ![X, Y]) x y) ↔
      (∀ x', u₁ x' y ≤ u₁ x y) ∧ ∀ y', u₂ x y' ≤ u₂ x y :=
  StrategicGame.isNashEquilibrium_prof2_iff (B := ![X, Y]) _ x y

variable {B : Fin 2 → Type u}

/-! ### Extended-real suprema and Claim 2.5 (f) -/

/-- The supremum `sup_x f(x)` of a real function in the extended reals: always defined (`⊤` if
`f` is unbounded above, `⊥` on an empty domain), and equal to `max_x f(x)` when the maximum
exists (`eSup_eq_of_isGreatest`). -/
noncomputable def eSup {β : Type*} (f : β → ℝ) : EReal := ⨆ y, (f y : EReal)

/-- `f(y) ≤ sup_x f(x)`. -/
theorem le_eSup {β : Type*} (f : β → ℝ) (y : β) : (f y : EReal) ≤ eSup f :=
  le_iSup (fun y => (f y : EReal)) y

/-- `sup_x f(x) ≤ c` iff `f(y) ≤ c` for all `y`. -/
theorem eSup_le_iff {β : Type*} (f : β → ℝ) (c : EReal) : eSup f ≤ c ↔ ∀ y, (f y : EReal) ≤ c :=
  iSup_le_iff

/-- When the maximum `m = max_y f(y)` exists, `sup_y f(y) = m`. -/
theorem eSup_eq_of_isGreatest {β : Type*} {f : β → ℝ} {m : ℝ}
    (h : IsGreatest (Set.range f) m) : eSup f = m := by
  obtain ⟨⟨y₀, hy₀⟩, hm⟩ := h
  refine le_antisymm ((eSup_le_iff f _).mpr fun y => ?_) (hy₀ ▸ le_eSup f y₀)
  exact EReal.coe_le_coe_iff.mpr (hm ⟨y, rfl⟩)

/-- In `EReal`, `-(sup_i gᵢ) = inf_i (-gᵢ)`. -/
theorem ereal_neg_iSup {β : Type*} (g : β → EReal) : -(⨆ i, g i) = ⨅ i, -g i := by
  refine le_antisymm (le_iInf fun i => EReal.neg_le_neg_iff.mpr (le_iSup g i)) ?_
  rw [EReal.le_neg]
  exact iSup_le fun i => EReal.le_neg.mp (iInf_le (fun i => -g i) i)

/-- In `EReal`, `-(inf_i gᵢ) = sup_i (-gᵢ)`. -/
theorem ereal_neg_iInf {β : Type*} (g : β → EReal) : -(⨅ i, g i) = ⨆ i, -g i := by
  rw [← neg_neg (⨆ i, -g i), ereal_neg_iSup]
  simp only [neg_neg]

/-- **Claim** (O&R, §2.5, proof of Lemma 22.1, p. 22). For any function `f`,
`min_z (-f(z)) = -max_z f(z)` and `argmin_z (-f(z)) = argmax_z f(z)`: unconditionally as
`inf (-f) = -sup f` in `EReal`, for attained extrema as `IsLeast`/`IsGreatest`, and for the
solution sets. -/
theorem claim_2_5_f {β : Type*} (f : β → ℝ) :
    eInf (fun z => -f z) = -eSup f ∧
    (∀ m : ℝ, IsLeast (Set.range fun z => -f z) (-m) ↔ IsGreatest (Set.range f) m) ∧
    ∀ z, (∀ z', -f z ≤ -f z') ↔ ∀ z', f z' ≤ f z := by
  refine ⟨?_, fun m => ⟨?_, ?_⟩, fun z => forall_congr' fun z' => neg_le_neg_iff⟩
  · simp only [eInf, eSup, EReal.coe_neg]
    exact (ereal_neg_iSup _).symm
  · rintro ⟨⟨z, hz⟩, h⟩
    refine ⟨⟨z, neg_inj.mp hz⟩, ?_⟩
    rintro _ ⟨z', rfl⟩
    exact neg_le_neg_iff.mp (h ⟨z', rfl⟩)
  · rintro ⟨⟨z, hz⟩, h⟩
    refine ⟨⟨z, by simp only [hz]⟩, ?_⟩
    rintro _ ⟨z', rfl⟩
    exact neg_le_neg_iff.mpr (h ⟨z', rfl⟩)

/-! ### Minmaximization by player 2 -/

/-- The level `sup_{x ∈ A₁} u₁(x, y)` to which player 2 holds player 1 by playing `y`. -/
noncomputable def ceilingLevel₁ (N : NormalForm (Fin 2) B) (y : B 1) : EReal :=
  eSup fun x => N.payoff 0 (prof2 x y)

/-- `y*` solves `min_y max_x u₁(x, y)` (with `sup`): its level `sup_x u₁(x, y*)` is minimal. -/
def IsMinmaximizer₁ (N : NormalForm (Fin 2) B) (ys : B 1) : Prop :=
  ∀ y, ceilingLevel₁ N ys ≤ ceilingLevel₁ N y

/-- With `u₂ = -u₁`, player 2's security level of `y` is `-sup_x u₁(x, y)`. -/
theorem securityLevel₂_eq_neg_ceilingLevel₁ {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (y : B 1) :
    securityLevel₂ N y = -ceilingLevel₁ N y := by
  have h : (fun x => N.payoff 1 (prof2 x y)) = fun x => -N.payoff 0 (prof2 x y) :=
    funext fun x => hz _
  rw [securityLevel₂, h, (claim_2_5_f _).1, ceilingLevel₁]

/-- **Lemma 22.1** (O&R, p. 22). Let `u₂ = -u₁`. Then
`sup_y inf_x u₂(x, y) = -inf_y sup_x u₁(x, y)`, and `y` solves `max_y min_x u₂(x, y)` (is a
maxminimizer for player 2) iff it solves `min_y max_x u₁(x, y)`. No attainment is needed. -/
theorem lemma_22_1 {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) :
    (⨆ y, securityLevel₂ N y) = -⨅ y, ceilingLevel₁ N y ∧
      ∀ y, IsMaxminimizer₂ N y ↔ IsMinmaximizer₁ N y := by
  refine ⟨?_, fun y => forall_congr' fun y' => ?_⟩
  · simp only [securityLevel₂_eq_neg_ceilingLevel₁ hz]
    exact (ereal_neg_iInf _).symm
  · rw [securityLevel₂_eq_neg_ceilingLevel₁ hz, securityLevel₂_eq_neg_ceilingLevel₁ hz,
      EReal.neg_le_neg_iff]

/-- **Lemma 22.1** (O&R, p. 22), with attained extrema. Let `u₂ = -u₁` and let
`M(y) = max_x u₁(x, y)` exist for every `y`. Then `min_x u₂(x, y) = -M(y)`;
`max_y (-M(y)) = w` iff `min_y M(y) = -w`; and `y` maximises `-M` iff it minimises `M`. -/
theorem lemma_22_1_attained {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (M : B 1 → ℝ)
    (hM : ∀ y, IsGreatest (Set.range fun x => N.payoff 0 (prof2 x y)) (M y)) :
    (∀ y, IsLeast (Set.range fun x => N.payoff 1 (prof2 x y)) (-M y)) ∧
    (∀ w : ℝ, IsGreatest (Set.range fun y => -M y) w ↔ IsLeast (Set.range M) (-w)) ∧
    ∀ y, (∀ y', -M y' ≤ -M y) ↔ ∀ y', M y ≤ M y' := by
  refine ⟨fun y => ?_, fun w => ?_, fun y => forall_congr' fun y' => neg_le_neg_iff⟩
  · have h : (fun x => N.payoff 1 (prof2 x y)) = fun x => -N.payoff 0 (prof2 x y) :=
      funext fun x => hz _
    rw [h]
    exact ((claim_2_5_f _).2.1 (M y)).mpr (hM y)
  · have := (claim_2_5_f fun y => -M y).2.1 w
    simp only [neg_neg] at this
    exact this.symm

/-! ### Proposition 22.2 -/

/-- Nash equilibrium of a payoff game with `u₂ = -u₁`: `(x*, y*)` is a Nash equilibrium iff it
is a saddle point of `u₁`, `u₁(x, y*) ≤ u₁(x*, y*) ≤ u₁(x*, y)` for all `x, y`. -/
theorem isNashEquilibrium_zeroSum_iff {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (xs : B 0) (ys : B 1) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys) ↔
      (∀ x, N.payoff 0 (prof2 x ys) ≤ N.payoff 0 (prof2 xs ys)) ∧
        ∀ y, N.payoff 0 (prof2 xs ys) ≤ N.payoff 0 (prof2 xs y) := by
  rw [StrategicGame.isNashEquilibrium_prof2_iff]
  refine and_congr Iff.rfl (forall_congr' fun y => ?_)
  change N.payoff 1 (prof2 xs y) ≤ N.payoff 1 (prof2 xs ys) ↔ _
  rw [hz, hz, neg_le_neg_iff]

/-- **Proposition 22.2 (b)** (O&R, p. 22). Let `u₂ = -u₁` and let `(x*, y*)` be a Nash
equilibrium. Then `max_x min_y u₁(x, y) = min_y max_x u₁(x, y) = u₁(x*, y*)`: player 1's security
level of `x*` is `u₁(x*, y*)` (a minimum attained at `y*`), it is the greatest security level
(attained at `x*`), the level `sup_x u₁(x, y*)` is `u₁(x*, y*)` (a maximum attained at `x*`), and
it is the least such level (attained at `y*`). -/
theorem proposition_22_2_b {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    IsLeast (Set.range fun y => N.payoff 0 (prof2 xs y)) (N.payoff 0 (prof2 xs ys)) ∧
    IsGreatest (Set.range fun x => N.payoff 0 (prof2 x ys)) (N.payoff 0 (prof2 xs ys)) ∧
    IsGreatest (Set.range (securityLevel₁ N)) (N.payoff 0 (prof2 xs ys)) ∧
    IsLeast (Set.range (ceilingLevel₁ N)) (N.payoff 0 (prof2 xs ys)) ∧
    (⨆ x, securityLevel₁ N x) = N.payoff 0 (prof2 xs ys) ∧
    (⨅ y, ceilingLevel₁ N y) = N.payoff 0 (prof2 xs ys) := by
  obtain ⟨h1, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have hL : IsLeast (Set.range fun y => N.payoff 0 (prof2 xs y)) (N.payoff 0 (prof2 xs ys)) :=
    ⟨⟨ys, rfl⟩, by rintro _ ⟨y, rfl⟩; exact h2 y⟩
  have hG : IsGreatest (Set.range fun x => N.payoff 0 (prof2 x ys)) (N.payoff 0 (prof2 xs ys)) :=
    ⟨⟨xs, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  have hs : securityLevel₁ N xs = N.payoff 0 (prof2 xs ys) := eInf_eq_of_isLeast hL
  have hc : ceilingLevel₁ N ys = N.payoff 0 (prof2 xs ys) := eSup_eq_of_isGreatest hG
  have hsx : ∀ x, securityLevel₁ N x ≤ N.payoff 0 (prof2 xs ys) := fun x =>
    (eInf_le _ ys).trans (EReal.coe_le_coe_iff.mpr (h1 x))
  have hcy : ∀ y, (N.payoff 0 (prof2 xs ys) : EReal) ≤ ceilingLevel₁ N y := fun y =>
    (EReal.coe_le_coe_iff.mpr (h2 y)).trans (le_eSup (fun x => N.payoff 0 (prof2 x y)) xs)
  refine ⟨hL, hG, ⟨⟨xs, hs⟩, ?_⟩, ⟨⟨ys, hc⟩, ?_⟩, le_antisymm (iSup_le hsx) (hs ▸ le_iSup _ xs),
    le_antisymm (hc ▸ iInf_le _ ys) (le_iInf hcy)⟩
  · rintro _ ⟨x, rfl⟩
    exact hsx x
  · rintro _ ⟨y, rfl⟩
    exact hcy y

/-- **Proposition 22.2 (b)** (O&R, p. 22), second part: all Nash equilibria of a game with
`u₂ = -u₁` yield the same payoffs. -/
theorem proposition_22_2_b_payoffs {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs x' : B 0} {ys y' : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys))
    (h' : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y')) :
    ∀ i, N.payoff i (prof2 xs ys) = N.payoff i (prof2 x' y') := by
  have e : N.payoff 0 (prof2 xs ys) = N.payoff 0 (prof2 x' y') := by
    have := (proposition_22_2_b hz h).2.2.2.2.1
    rw [(proposition_22_2_b hz h').2.2.2.2.1] at this
    exact (EReal.coe_eq_coe_iff.mp this).symm
  rw [Fin.forall_fin_two, hz, hz, e]
  exact ⟨rfl, rfl⟩

/-- **Proposition 22.2 (a)** (O&R, p. 22). Let `u₂ = -u₁`. If `(x*, y*)` is a Nash equilibrium
then `x*` is a maxminimizer for player 1 and `y*` is a maxminimizer for player 2. -/
theorem proposition_22_2_a {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    IsMaxminimizer₁ N xs ∧ IsMaxminimizer₂ N ys := by
  obtain ⟨-, -, ⟨⟨x₀, hx₀⟩, hs⟩, ⟨⟨y₀, hy₀⟩, hc⟩, -, -⟩ := proposition_22_2_b hz h
  obtain ⟨h1, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have hsx : securityLevel₁ N xs = N.payoff 0 (prof2 xs ys) :=
    eInf_eq_of_isLeast ⟨⟨ys, rfl⟩, by rintro _ ⟨y, rfl⟩; exact h2 y⟩
  have hcy : ceilingLevel₁ N ys = N.payoff 0 (prof2 xs ys) :=
    eSup_eq_of_isGreatest ⟨⟨xs, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h1 x⟩
  refine ⟨fun x => hsx ▸ hs ⟨x, rfl⟩, ((lemma_22_1 hz).2 ys).mpr fun y => hcy ▸ hc ⟨y, rfl⟩⟩

/-- **Proposition 22.2 (c)** (O&R, p. 22). Let `u₂ = -u₁`. If
`sup_x inf_y u₁(x, y) = inf_y sup_x u₁(x, y)`, `x*` is a maxminimizer for player 1 and `y*` is a
maxminimizer for player 2, then `(x*, y*)` is a Nash equilibrium. (The book assumes that both
sides exist as a maximum and a minimum; that is not needed.) -/
theorem proposition_22_2_c {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    (hv : (⨆ x, securityLevel₁ N x) = ⨅ y, ceilingLevel₁ N y) {xs : B 0} {ys : B 1}
    (hx : IsMaxminimizer₁ N xs) (hy : IsMaxminimizer₂ N ys) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys) := by
  have hy' := ((lemma_22_1 hz).2 ys).mp hy
  have hsx : securityLevel₁ N xs = ⨆ x, securityLevel₁ N x :=
    le_antisymm (le_iSup _ xs) (iSup_le hx)
  have hcy : ceilingLevel₁ N ys = ⨅ y, ceilingLevel₁ N y :=
    le_antisymm (le_iInf hy') (iInf_le _ ys)
  have key : ceilingLevel₁ N ys = securityLevel₁ N xs := by rw [hsx, hcy, hv]
  rw [isNashEquilibrium_zeroSum_iff hz]
  refine ⟨fun x => EReal.coe_le_coe_iff.mp ?_, fun y => EReal.coe_le_coe_iff.mp ?_⟩
  · exact (le_eSup (fun x => N.payoff 0 (prof2 x ys)) x).trans
      (key.le.trans (eInf_le (fun y => N.payoff 0 (prof2 xs y)) ys))
  · exact (le_eSup (fun x => N.payoff 0 (prof2 x ys)) xs).trans
      (key.le.trans (eInf_le (fun y => N.payoff 0 (prof2 xs y)) y))

/-! ### The claims of pp. 21-23 -/

/-- The zero-sum two-player payoff game with payoffs `(u₁, -u₁)` (O&R, §2.5, p. 21). -/
def zeroSumOf (v : Profile B → ℝ) : NormalForm (Fin 2) B where
  payoff i a := if i = 0 then v a else -v a

/-- `zeroSumOf u₁` satisfies `u₂ = -u₁`. -/
theorem isZeroSum2_zeroSumOf (v : Profile B → ℝ) :
    MWG.SimultaneousMoveGames.IsZeroSum2 (zeroSumOf v) :=
  fun _ => rfl

/-- **Claim** (O&R, §2.5, p. 21). In a strictly competitive game, if `u₁` represents `≿₁` then
`-u₁` represents `≿₂`; so the game is the payoff game with payoffs `(u₁, -u₁)`, which is
zero-sum. (The converse is `StrategicGame.isStrictlyCompetitive_iff_represents_neg`.) -/
theorem claim_2_5_a {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Profile B → ℝ} (hv : Represents v (G.pref 0)) :
    Represents (fun a => -v a) (G.pref 1) ∧ G = StrategicGame.ofPayoff (zeroSumOf v) ∧
      MWG.SimultaneousMoveGames.IsZeroSum2 (zeroSumOf v) := by
  have h1 := (G.isStrictlyCompetitive_iff_represents_neg hv).mp hG
  refine ⟨h1, ?_, isZeroSum2_zeroSumOf v⟩
  ext i a b
  fin_cases i
  · exact hv a b
  · exact h1 a b

/-- An instance of the hypotheses of `claim_2_5_a`: Matching Pennies is strictly competitive and
its payoff `u₁` represents `≿₁`. -/
theorem claim_2_5_a_instance :
    matchingPenniesGame.IsStrictlyCompetitive ∧
      Represents (matchingPenniesPayoff.payoff 0) (matchingPenniesGame.pref 0) :=
  ⟨claim_2_3_a, StrategicGame.ofPayoff_isPayoffRep _ 0⟩

/-- **Claim** (O&R, §2.5, p. 22). In words: a maxminimizer for player `i` maximizes the payoff
that player `i` can guarantee. The security level `inf_y u₁(x, y)` is the greatest payoff `c`
that player 1 guarantees with `x` (`c ≤ u₁(x, y)` for every `y`); `x*` is a maxminimizer iff it
solves `max_x inf_y u₁(x, y)`; similarly for player 2. -/
theorem claim_2_5_d (N : NormalForm (Fin 2) B) (xs : B 0) (ys : B 1) :
    (∀ x, IsGreatest {c : EReal | ∀ y, c ≤ N.payoff 0 (prof2 x y)} (securityLevel₁ N x)) ∧
    (∀ y, IsGreatest {c : EReal | ∀ x, c ≤ N.payoff 1 (prof2 x y)} (securityLevel₂ N y)) ∧
    (IsMaxminimizer₁ N xs ↔ securityLevel₁ N xs = ⨆ x, securityLevel₁ N x) ∧
    (IsMaxminimizer₂ N ys ↔ securityLevel₂ N ys = ⨆ y, securityLevel₂ N y) := by
  refine ⟨fun x => ⟨eInf_le _, fun c hc => (le_eInf_iff _ c).mpr hc⟩,
    fun y => ⟨eInf_le _, fun c hc => (le_eInf_iff _ c).mpr hc⟩, ⟨fun h => ?_, fun h x => ?_⟩,
    ⟨fun h => ?_, fun h y => ?_⟩⟩
  · exact le_antisymm (le_iSup _ xs) (iSup_le h)
  · exact h ▸ le_iSup _ x
  · exact le_antisymm (le_iSup _ ys) (iSup_le h)
  · exact h ▸ le_iSup _ y

/-- When every `min_x u₂(x, y)` is attained, `y*` is a maxminimizer for player 2 iff for every
`y` and `x'` there is `x` with `u₂(x, y) ≤ u₂(x', y*)` (the mirror image of
`isMaxminimizer₁_iff_forall_exists_le`). -/
theorem isMaxminimizer₂_iff_forall_exists_le (N : NormalForm (Fin 2) B) (ys : B 1)
    (hmin : ∀ y, ∃ x₀, ∀ x, N.payoff 1 (prof2 x₀ y) ≤ N.payoff 1 (prof2 x y)) :
    IsMaxminimizer₂ N ys ↔ ∀ y x', ∃ x, N.payoff 1 (prof2 x y) ≤ N.payoff 1 (prof2 x' ys) := by
  constructor
  · intro h y x'
    obtain ⟨x₀, hx₀⟩ := hmin y
    refine ⟨x₀, EReal.coe_le_coe_iff.mp ?_⟩
    have hy : securityLevel₂ N y = N.payoff 1 (prof2 x₀ y) :=
      eInf_eq_of_isLeast ⟨⟨x₀, rfl⟩, fun _ ⟨x, hx⟩ => hx ▸ hx₀ x⟩
    rw [← hy]
    exact (h y).trans (eInf_le _ x')
  · intro h y
    refine (le_eInf_iff _ _).mpr fun x' => ?_
    obtain ⟨x, hx⟩ := h y x'
    exact (eInf_le _ x).trans (EReal.coe_le_coe_iff.mpr hx)

/-- **Claim** (O&R, §2.5, p. 22, implicit in "without loss of generality `u₂ = -u₁`").
Maxminimizers are ordinal when the minima are attained: if `u₁` and `u₁'` order the outcomes in
the same way and every `min_y u₁(x, y)` exists, the maxminimizers for player 1 under `u₁` and
`u₁'` coincide; likewise for player 2. -/
theorem claim_2_5_e {N N' : NormalForm (Fin 2) B}
    (h0 : ∀ a b, N.payoff 0 a ≤ N.payoff 0 b ↔ N'.payoff 0 a ≤ N'.payoff 0 b)
    (h1 : ∀ a b, N.payoff 1 a ≤ N.payoff 1 b ↔ N'.payoff 1 a ≤ N'.payoff 1 b)
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, N.payoff 0 (prof2 x y₀) ≤ N.payoff 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, N.payoff 1 (prof2 x₀ y) ≤ N.payoff 1 (prof2 x y)) :
    (∀ xs, IsMaxminimizer₁ N xs ↔ IsMaxminimizer₁ N' xs) ∧
      ∀ ys, IsMaxminimizer₂ N ys ↔ IsMaxminimizer₂ N' ys := by
  have hmin₁' : ∀ x, ∃ y₀, ∀ y, N'.payoff 0 (prof2 x y₀) ≤ N'.payoff 0 (prof2 x y) :=
    fun x => (hmin₁ x).imp fun _ h y => (h0 _ _).mp (h y)
  have hmin₂' : ∀ y, ∃ x₀, ∀ x, N'.payoff 1 (prof2 x₀ y) ≤ N'.payoff 1 (prof2 x y) :=
    fun y => (hmin₂ y).imp fun _ h x => (h1 _ _).mp (h x)
  refine ⟨fun xs => ?_, fun ys => ?_⟩
  · rw [isMaxminimizer₁_iff_forall_exists_le N xs hmin₁,
      isMaxminimizer₁_iff_forall_exists_le N' xs hmin₁']
    exact forall_congr' fun x => forall_congr' fun y' => exists_congr fun y => h0 _ _
  · rw [isMaxminimizer₂_iff_forall_exists_le N ys hmin₂,
      isMaxminimizer₂_iff_forall_exists_le N' ys hmin₂']
    exact forall_congr' fun y => forall_congr' fun x' => exists_congr fun x => h1 _ _

/-- **Claim** (O&R, §2.5, p. 22). Maxminimizers are invariant under strictly increasing
transformations `fᵢ ∘ uᵢ` of the payoffs, when the minima are attained ("minima commute with
`f`"). -/
theorem claim_2_5_e_strictMono (N : NormalForm (Fin 2) B) (f : Fin 2 → ℝ → ℝ)
    (hf : ∀ i, StrictMono (f i))
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, N.payoff 0 (prof2 x y₀) ≤ N.payoff 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, N.payoff 1 (prof2 x₀ y) ≤ N.payoff 1 (prof2 x y)) :
    (∀ xs, IsMaxminimizer₁ N xs ↔ IsMaxminimizer₁ ⟨fun i a => f i (N.payoff i a)⟩ xs) ∧
      ∀ ys, IsMaxminimizer₂ N ys ↔ IsMaxminimizer₂ ⟨fun i a => f i (N.payoff i a)⟩ ys :=
  claim_2_5_e (fun _ _ => (hf 0).le_iff_le.symm) (fun _ _ => (hf 1).le_iff_le.symm) hmin₁ hmin₂

/-- **Claim** (O&R, §2.5, p. 22). The "without loss of generality `u₂ = -u₁`": let `G` be
strictly competitive with a payoff representation `u` whose minima `min_y u₁(x, y)` and
`min_x u₂(x, y)` are attained. Then the maxminimizers computed from `u` are those computed from
`(u₁, -u₁)`, and the Nash equilibria of `G` are those of the payoff game `(u₁, -u₁)`. -/
theorem claim_2_5_e_wlog {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Fin 2 → Profile B → ℝ} (hv : G.IsPayoffRep v)
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, v 0 (prof2 x y₀) ≤ v 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, v 1 (prof2 x₀ y) ≤ v 1 (prof2 x y)) :
    (∀ xs, IsMaxminimizer₁ ⟨v⟩ xs ↔ IsMaxminimizer₁ (zeroSumOf (v 0)) xs) ∧
    (∀ ys, IsMaxminimizer₂ ⟨v⟩ ys ↔ IsMaxminimizer₂ (zeroSumOf (v 0)) ys) ∧
    ∀ a, G.IsNashEquilibrium a ↔
      (StrategicGame.ofPayoff (zeroSumOf (v 0))).IsNashEquilibrium a := by
  obtain ⟨hneg, hGeq, -⟩ := claim_2_5_a hG (hv 0)
  have h1 : ∀ a b, v 1 a ≤ v 1 b ↔ (zeroSumOf (v 0)).payoff 1 a ≤ (zeroSumOf (v 0)).payoff 1 b :=
    fun a b => ((hv 1 b a).symm.trans (hneg b a) :)
  have h := claim_2_5_e (N := ⟨v⟩) (N' := zeroSumOf (v 0)) (fun _ _ => Iff.rfl) h1 hmin₁ hmin₂
  exact ⟨h.1, h.2, fun a => by rw [← hGeq]⟩

/-- The strictly increasing map `t ↦ t` for `t ≤ 0`, `t ↦ t + 1` for `t > 0` (it jumps at `0`). -/
noncomputable def jumpAtZero (t : ℝ) : ℝ := if t ≤ 0 then t else t + 1

/-- A payoff game in which an infimum is not attained: player 1's action `0` gives `0`, every
other action `x` gives `1/(n+1)` against player 2's action `n` (infimum `0`, not attained). -/
noncomputable def unattainedPayoff : NormalForm (Fin 2) fun _ => ℕ where
  payoff i a := if i = 0 then (if a 0 = 0 then 0 else 1 / ((a 1 : ℝ) + 1)) else 0

/-- **Claim** (O&R, §2.5, p. 22): attainment cannot be dropped from `claim_2_5_e`. In
`unattainedPayoff` the action `0` is a maxminimizer for player 1 (every security level is `0`);
after the strictly increasing transformation `jumpAtZero` of the payoffs it is not (the other
actions now guarantee `1`). -/
theorem claim_2_5_e_needs_attainment :
    StrictMono jumpAtZero ∧ IsMaxminimizer₁ unattainedPayoff 0 ∧
      ¬IsMaxminimizer₁ ⟨fun i a => jumpAtZero (unattainedPayoff.payoff i a)⟩ 0 := by
  have hp : ∀ x n : ℕ, unattainedPayoff.payoff 0 (prof2 x n) =
      if x = 0 then 0 else 1 / ((n : ℝ) + 1) := fun _ _ => rfl
  refine ⟨fun s t hst => ?_, fun x => ?_, fun h => ?_⟩
  · simp only [jumpAtZero]
    split_ifs <;> linarith
  · have h0 : securityLevel₁ unattainedPayoff 0 = ((0 : ℝ) : EReal) :=
      eInf_eq_of_isLeast ⟨⟨0, by simp [hp]⟩, by rintro _ ⟨n, rfl⟩; simp [hp]⟩
    rw [h0]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact h0.le
    by_contra hlt
    rw [not_le] at hlt
    set m := securityLevel₁ unattainedPayoff x with hm
    have hle : ∀ n : ℕ, m ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have := eInf_le (fun n => unattainedPayoff.payoff 0 (prof2 x n)) n
      change m ≤ _ at this
      rw [hp] at this
      simpa only [hx.ne', ↓reduceIte] using this
    have hne_top : m ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle 0)
    have hne_bot : m ≠ ⊥ := ne_bot_of_gt hlt
    obtain ⟨r, hr⟩ : ∃ r : ℝ, m = r := ⟨m.toReal, (EReal.coe_toReal hne_top hne_bot).symm⟩
    rw [hr, EReal.coe_lt_coe_iff] at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlt
    have := hle n
    rw [hr, EReal.coe_le_coe_iff] at this
    linarith
  · have h0 := h 1
    have hF : securityLevel₁ ⟨fun i a => jumpAtZero (unattainedPayoff.payoff i a)⟩ 0 =
        ((0 : ℝ) : EReal) :=
      eInf_eq_of_isLeast ⟨⟨0, by simp [hp, jumpAtZero]⟩, by
        rintro _ ⟨n, rfl⟩; simp [hp, jumpAtZero]⟩
    have hT : ((1 : ℝ) : EReal) ≤
        securityLevel₁ ⟨fun i a => jumpAtZero (unattainedPayoff.payoff i a)⟩ 1 := by
      refine (le_eInf_iff _ _).mpr fun n => EReal.coe_le_coe_iff.mpr ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change 1 ≤ jumpAtZero (unattainedPayoff.payoff 0 (prof2 1 n))
      rw [hp, jumpAtZero]
      simp only [one_ne_zero, ite_false, not_le.mpr hpos]
      linarith
    rw [hF] at h0
    have := hT.trans h0
    rw [EReal.coe_le_coe_iff] at this
    norm_num at this

/-! ### Equilibria are pairs of maxminimizers (pp. 21-23) -/

/-- **Claim** (O&R, §2.5, pp. 21-22). For a game with `u₂ = -u₁` that possesses a Nash
equilibrium, a pair of actions is a Nash equilibrium iff the action of each player is a
maxminimizer (Proposition 22.2 (a), (c)); and all Nash equilibria yield the same payoffs
(Proposition 22.2 (b)). -/
theorem claim_2_5_c {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    (hne : ∃ x₀ y₀, (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x₀ y₀)) :
    (∀ x y, (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y) ↔
      IsMaxminimizer₁ N x ∧ IsMaxminimizer₂ N y) ∧
    ∀ x y x' y', (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y) →
      (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y') →
      ∀ i, N.payoff i (prof2 x y) = N.payoff i (prof2 x' y') := by
  obtain ⟨x₀, y₀, h₀⟩ := hne
  have hv : (⨆ x, securityLevel₁ N x) = ⨅ y, ceilingLevel₁ N y := by
    rw [(proposition_22_2_b hz h₀).2.2.2.2.1, (proposition_22_2_b hz h₀).2.2.2.2.2]
  exact ⟨fun x y => ⟨proposition_22_2_a hz, fun h => proposition_22_2_c hz hv h.1 h.2⟩,
    fun _ _ _ _ h h' => proposition_22_2_b_payoffs hz h h'⟩

/-- **Claim** (O&R, §2.5, p. 23). By Proposition 22.2 (c) (and Lemma 22.1) the Nash equilibria
are found by solving `max_x min_y u₁(x, y)` and `max_y min_x u₂(x, y)` (equivalently
`min_y max_x u₁(x, y)`): for a game with `u₂ = -u₁` that has a Nash equilibrium, the set of
Nash equilibria is the set of pairs of solutions. -/
theorem claim_2_5_g {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    (hne : ∃ x₀ y₀, (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x₀ y₀)) :
    {a | (StrategicGame.ofPayoff N).IsNashEquilibrium a} =
      {a | IsMaxminimizer₁ N (a 0) ∧ IsMaxminimizer₂ N (a 1)} ∧
    {a | (StrategicGame.ofPayoff N).IsNashEquilibrium a} =
      {a | IsMaxminimizer₁ N (a 0) ∧ IsMinmaximizer₁ N (a 1)} := by
  have hc := (claim_2_5_c hz hne).1
  refine ⟨Set.ext fun a => ?_, Set.ext fun a => ?_⟩
  · have := hc (a 0) (a 1)
    rwa [← eq_prof2 a] at this
  · have := (hc (a 0) (a 1)).trans (and_congr Iff.rfl ((lemma_22_1 hz).2 (a 1)))
    rwa [← eq_prof2 a] at this

/-- **Claim** (O&R, §2.5, p. 23). By Proposition 22.2 (a) and (c), the Nash equilibria of a
game with `u₂ = -u₁` are interchangeable: if `(x, y)` and `(x', y')` are equilibria then so are
`(x, y')` and `(x', y)`. -/
theorem claim_2_5_h {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {x x' : B 0} {y y' : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y))
    (h' : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y')) :
    (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x y') ∧
      (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 x' y) := by
  have hc := (claim_2_5_c hz ⟨x, y, h⟩).1
  obtain ⟨hx, hy⟩ := (hc x y).mp h
  obtain ⟨hx', hy'⟩ := (hc x' y').mp h'
  exact ⟨(hc x y').mpr ⟨hx, hy'⟩, (hc x' y).mpr ⟨hx', hy⟩⟩

/-- **Claim** (O&R, §2.5, p. 23). In any two-player game (strictly competitive or not)
`sup_x inf_y u₁(x, y) ≤ inf_y sup_x u₁(x, y)`: for every `x₀`, `inf_y u₁(x₀, y)` is at most
`inf_y sup_x u₁(x, y)`. The payoff player 1 can guarantee is at most the amount to which
player 2 can hold her down. -/
theorem claim_2_5_i (N : NormalForm (Fin 2) B) :
    (∀ x₀, securityLevel₁ N x₀ ≤ ⨅ y, ceilingLevel₁ N y) ∧
      (⨆ x, securityLevel₁ N x) ≤ ⨅ y, ceilingLevel₁ N y := by
  have h : ∀ x₀, securityLevel₁ N x₀ ≤ ⨅ y, ceilingLevel₁ N y := fun x₀ =>
    le_iInf fun y => (eInf_le (fun y => N.payoff 0 (prof2 x₀ y)) y).trans
      (le_eSup (fun x => N.payoff 0 (prof2 x y)) x₀)
  exact ⟨h, iSup_le h⟩

/-- **Claim** (O&R, §2.5, p. 23), real form for bounded payoffs (`sup`/`inf` in `ℝ`), through
MWG's `iSup_iInf_le_iInf_iSup_of_bdd` (used there for Exercise 8.D.7 (a)). -/
theorem claim_2_5_i_real [Nonempty (B 0)] [Nonempty (B 1)] (N : NormalForm (Fin 2) B) {C : ℝ}
    (hC : ∀ x y, |N.payoff 0 (prof2 x y)| ≤ C) :
    ⨆ x, ⨅ y, N.payoff 0 (prof2 x y) ≤ ⨅ y, ⨆ x, N.payoff 0 (prof2 x y) :=
  MWG.SimultaneousMoveGames.iSup_iInf_le_iInf_iSup_of_bdd (fun x y => N.payoff 0 (prof2 x y)) hC

/-- **Claim** (O&R, §2.5, p. 23). `v` is the *value* of the game if
`sup_x inf_y u₁(x, y) = inf_y sup_x u₁(x, y) = v`. -/
def IsValue (N : NormalForm (Fin 2) B) (v : EReal) : Prop :=
  (⨆ x, securityLevel₁ N x) = v ∧ (⨅ y, ceilingLevel₁ N y) = v

/-- **Claim** (O&R, §2.5, p. 23). The game has a value iff
`sup_x inf_y u₁(x, y) = inf_y sup_x u₁(x, y)`, and the value is then unique. -/
theorem claim_2_5_k (N : NormalForm (Fin 2) B) :
    ((∃ v, IsValue N v) ↔ (⨆ x, securityLevel₁ N x) = ⨅ y, ceilingLevel₁ N y) ∧
      ∀ v w, IsValue N v → IsValue N w → v = w :=
  ⟨⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, rfl, h.symm⟩⟩,
    fun _ _ hv hw => hv.1.symm.trans hw.1⟩

/-- **Claim** (O&R, §2.5, p. 23). With `u₂ = -u₁`, if `(x*, y*)` is a Nash equilibrium then the
value of the game exists and is player 1's equilibrium payoff `u₁(x*, y*)`. -/
theorem claim_2_5_k_eqm {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {xs : B 0} {ys : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    IsValue N (N.payoff 0 (prof2 xs ys)) :=
  ⟨(proposition_22_2_b hz h).2.2.2.2.1, (proposition_22_2_b hz h).2.2.2.2.2⟩

/-- **Claim** (O&R, §2.5, pp. 23-24). If `v*` is the value of a game with `u₂ = -u₁`, then every
equilibrium strategy `x*` of player 1 guarantees her at least `v*`, every equilibrium strategy
`y*` of player 2 guarantees him at least `-v*`, so that `y*` holds player 1 to at most `v*`. -/
theorem claim_2_5_l {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {v : EReal} (hv : IsValue N v) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) :
    (∀ y, v ≤ N.payoff 0 (prof2 xs y)) ∧ (∀ x, -v ≤ N.payoff 1 (prof2 x ys)) ∧
      ∀ x, (N.payoff 0 (prof2 x ys) : EReal) ≤ v := by
  have hv' : v = N.payoff 0 (prof2 xs ys) := hv.1.symm.trans (claim_2_5_k_eqm hz h).1
  obtain ⟨h1, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  subst hv'
  refine ⟨fun y => EReal.coe_le_coe_iff.mpr (h2 y), fun x => ?_,
    fun x => EReal.coe_le_coe_iff.mpr (h1 x)⟩
  rw [hz, EReal.coe_neg, EReal.neg_le_neg_iff, EReal.coe_le_coe_iff]
  exact h1 x

/-! ### Preference forms of Proposition 22.2 -/

/-- **Proposition 22.2 (a)** (O&R, p. 22), preference form. Let `G` be strictly competitive with
a payoff representation `u` whose minima `min_y u₁(x, y)`, `min_x u₂(x, y)` are attained. If
`(x*, y*)` is a Nash equilibrium of `G` then `x*` and `y*` are maxminimizers for `u`. -/
theorem proposition_22_2_a_pref {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Fin 2 → Profile B → ℝ} (hv : G.IsPayoffRep v)
    (hmin₁ : ∀ x, ∃ y₀, ∀ y, v 0 (prof2 x y₀) ≤ v 0 (prof2 x y))
    (hmin₂ : ∀ y, ∃ x₀, ∀ x, v 1 (prof2 x₀ y) ≤ v 1 (prof2 x y)) {xs : B 0} {ys : B 1}
    (h : G.IsNashEquilibrium (prof2 xs ys)) :
    IsMaxminimizer₁ ⟨v⟩ xs ∧ IsMaxminimizer₂ ⟨v⟩ ys := by
  obtain ⟨e1, e2, e3⟩ := claim_2_5_e_wlog hG hv hmin₁ hmin₂
  have h' := proposition_22_2_a (isZeroSum2_zeroSumOf (v 0)) ((e3 _).mp h)
  exact ⟨(e1 xs).mpr h'.1, (e2 ys).mpr h'.2⟩

/-- **Proposition 22.2 (b)** (O&R, p. 22), preference form: in a strictly competitive game
(with a representation of `≿₁`) any two Nash equilibria are indifferent for both players. -/
theorem proposition_22_2_b_pref {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Profile B → ℝ} (hv : Represents v (G.pref 0)) {xs x' : B 0} {ys y' : B 1}
    (h : G.IsNashEquilibrium (prof2 xs ys)) (h' : G.IsNashEquilibrium (prof2 x' y')) :
    ∀ i, G.pref i (prof2 xs ys) (prof2 x' y') ∧ G.pref i (prof2 x' y') (prof2 xs ys) := by
  obtain ⟨-, hGeq, hz⟩ := claim_2_5_a hG hv
  rw [hGeq] at h h' ⊢
  intro i
  have e := proposition_22_2_b_payoffs hz h h' i
  exact ⟨e.symm.le, e.le⟩

/-- **Proposition 22.2 (c)** (O&R, p. 22), preference form: in a strictly competitive game with a
representation `u₁` of `≿₁`, if `sup_x inf_y u₁ = inf_y sup_x u₁` then any pair of
maxminimizers (for the payoffs `(u₁, -u₁)`) is a Nash equilibrium of `G`. -/
theorem proposition_22_2_c_pref {G : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v : Profile B → ℝ} (hv : Represents v (G.pref 0))
    (hval : (⨆ x, securityLevel₁ (zeroSumOf v) x) = ⨅ y, ceilingLevel₁ (zeroSumOf v) y)
    {xs : B 0} {ys : B 1} (hx : IsMaxminimizer₁ (zeroSumOf v) xs)
    (hy : IsMaxminimizer₂ (zeroSumOf v) ys) : G.IsNashEquilibrium (prof2 xs ys) := by
  obtain ⟨-, hGeq, hz⟩ := claim_2_5_a hG hv
  rw [hGeq]
  exact proposition_22_2_c hz hval hx hy

/-! ### A concrete zero-sum game with a saddle point -/

/-- Player 1's payoffs in a `2 × 2` zero-sum game with a saddle point at `(0, 0)`:
rows `(2, 3)` and `(1, 0)`. -/
def saddleU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![1, 0]]

/-- The zero-sum payoff game `(u₁, -u₁)` with `u₁ = saddleU₁`. -/
def saddlePayoff : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable saddleU₁ fun x y => -saddleU₁ x y

/-- The same game after raising player 1's payoff at `(1, 1)` from `0` to `5` (and lowering
player 2's accordingly), for Exercise 24.1 (a). -/
def saddleU₁' : Fin 2 → Fin 2 → ℝ := ![![2, 3], ![1, 5]]

/-- The zero-sum payoff game `(u₁', -u₁')` with `u₁' = saddleU₁'`. -/
def saddlePayoff' : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable saddleU₁' fun x y => -saddleU₁' x y

/-- Instances of the hypotheses of Lemma 22.1, Proposition 22.2 and the claims of §2.5:
`saddlePayoff` has `u₂ = -u₁`, its unique Nash equilibrium is `(0, 0)`, its value is `2`,
`sup inf = inf sup`, and `0` is a maxminimizer for both players. -/
theorem saddlePayoff_instance :
    MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff ∧
    (∀ x y, (StrategicGame.ofPayoff saddlePayoff).IsNashEquilibrium (prof2 x y) ↔
      x = 0 ∧ y = 0) ∧
    IsValue saddlePayoff ((2 : ℝ) : EReal) ∧
    (⨆ x, securityLevel₁ saddlePayoff x) = ⨅ y, ceilingLevel₁ saddlePayoff y ∧
    IsMaxminimizer₁ saddlePayoff 0 ∧ IsMaxminimizer₂ saddlePayoff 0 := by
  have hz : MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff := fun _ => rfl
  have hNE : ∀ x y, (StrategicGame.ofPayoff saddlePayoff).IsNashEquilibrium (prof2 x y) ↔
      x = 0 ∧ y = 0 := by
    intro x y
    simp only [saddlePayoff, isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [saddleU₁]
  have h00 := (hNE 0 0).mpr ⟨rfl, rfl⟩
  have hval := claim_2_5_k_eqm hz h00
  have h2 : saddlePayoff.payoff 0 (prof2 0 0) = 2 := rfl
  rw [h2] at hval
  exact ⟨hz, hNE, hval, hval.1.trans hval.2.symm, proposition_22_2_a hz h00⟩

/-- Instances of the hypotheses of `claim_2_5_e`, `claim_2_5_e_wlog` and the preference forms
of Proposition 22.2: the game `ofPayoff saddlePayoff` is strictly competitive, represented by
its payoffs, and every minimum is attained (the action sets are finite). -/
theorem saddlePayoff_pref_instance :
    (StrategicGame.ofPayoff saddlePayoff).IsStrictlyCompetitive ∧
    (StrategicGame.ofPayoff saddlePayoff).IsPayoffRep saddlePayoff.payoff ∧
    (∀ x, ∃ y₀, ∀ y, saddlePayoff.payoff 0 (prof2 x y₀) ≤ saddlePayoff.payoff 0 (prof2 x y)) ∧
    ∀ y, ∃ x₀, ∀ x, saddlePayoff.payoff 1 (prof2 x₀ y) ≤ saddlePayoff.payoff 1 (prof2 x y) :=
  ⟨ofPayoff_isStrictlyCompetitive _ saddlePayoff_instance.1,
    StrategicGame.ofPayoff_isPayoffRep _, fun _ => Finite.exists_min _,
    fun _ => Finite.exists_min _⟩

/-! ### Exercise 24.1 -/

/-- **Exercise 24.1 (a)** (O&R, p. 24). Let `G` have `u₂ = -u₁` and a Nash equilibrium
`(x*, y*)`, and let `G'` have the same action sets and player 1's payoffs `u₁' ≥ u₁`. Then in
every Nash equilibrium `(x', y')` of `G'` player 1 is at least as well off as in `(x*, y*)`:
`u₁'(x', y') ≥ u₁(x*, y*)`. (The book also requires `G'` to be strictly competitive; this is not
needed. `G'` may have no equilibrium.) -/
theorem exercise_24_1_a {N N' : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) (hle : ∀ a, N.payoff 0 a ≤ N'.payoff 0 a)
    {xs : B 0} {ys : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys))
    {x' : B 0} {y' : B 1} (h' : (StrategicGame.ofPayoff N').IsNashEquilibrium (prof2 x' y')) :
    N.payoff 0 (prof2 xs ys) ≤ N'.payoff 0 (prof2 x' y') := by
  obtain ⟨-, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have h1' : N'.payoff 0 (prof2 xs y') ≤ N'.payoff 0 (prof2 x' y') :=
    ((StrategicGame.isNashEquilibrium_prof2_iff _ x' y').mp h').1 xs
  linarith [h2 y', hle (prof2 xs y')]

/-- **Exercise 24.1 (a)** (O&R, p. 24), preference form. Let `G` be strictly competitive with a
Nash equilibrium `(x*, y*)` and `u₁` a representation of `≿₁`, and let `G'` (same action sets)
have player 1's preference represented by `u₁' ≥ u₁`. Then every Nash equilibrium `(x', y')`
of `G'` has `u₁'(x', y') ≥ u₁(x*, y*)`. -/
theorem exercise_24_1_a_pref {G G' : StrategicGame (Fin 2) B} (hG : G.IsStrictlyCompetitive)
    {v v' : Profile B → ℝ} (hv : Represents v (G.pref 0)) (hv' : Represents v' (G'.pref 0))
    (hle : ∀ a, v a ≤ v' a) {xs : B 0} {ys : B 1} (h : G.IsNashEquilibrium (prof2 xs ys))
    {x' : B 0} {y' : B 1} (h' : G'.IsNashEquilibrium (prof2 x' y')) :
    v (prof2 xs ys) ≤ v' (prof2 x' y') := by
  obtain ⟨-, hGeq, hz⟩ := claim_2_5_a hG hv
  rw [hGeq] at h
  obtain ⟨-, h2⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have h1' : v' (prof2 xs y') ≤ v' (prof2 x' y') :=
    (hv' _ _).mp (((StrategicGame.isNashEquilibrium_prof2_iff _ x' y').mp h').1 xs)
  have h2' : v (prof2 xs ys) ≤ v (prof2 xs y') := h2 y'
  linarith [hle (prof2 xs y')]

/-- An instance of the hypotheses of Exercise 24.1 (a): raising player 1's payoff in
`saddlePayoff` at `(1, 1)` gives `saddlePayoff'`, which is zero-sum and still has the Nash
equilibrium `(0, 0)`. -/
theorem exercise_24_1_a_instance :
    MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff ∧
    MWG.SimultaneousMoveGames.IsZeroSum2 saddlePayoff' ∧
    (∀ a, saddlePayoff.payoff 0 a ≤ saddlePayoff'.payoff 0 a) ∧
    (StrategicGame.ofPayoff saddlePayoff).IsNashEquilibrium (prof2 0 0) ∧
    (StrategicGame.ofPayoff saddlePayoff').IsNashEquilibrium (prof2 0 0) := by
  refine ⟨saddlePayoff_instance.1, fun _ => rfl, fun a => ?_,
    (saddlePayoff_instance.2.1 0 0).mpr ⟨rfl, rfl⟩, ?_⟩
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    simp only [saddlePayoff, saddlePayoff', payoffTable_payoff_zero]
    fin_cases x <;> fin_cases y <;> norm_num [saddleU₁, saddleU₁']
  · simp only [saddlePayoff', isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    norm_num [saddleU₁']

/-- The game in which player 1 may use only the actions in `S ⊆ A₁` (O&R, Exercise 24.1 (b)). -/
def restrict₁ (N : NormalForm (Fin 2) B) (S : Set (B 0)) : NormalForm (Fin 2) ![↥S, B 1] :=
  game2 (fun x y => N.payoff 0 (prof2 x.1 y)) (fun x y => N.payoff 1 (prof2 x.1 y))

/-- **Exercise 24.1 (b)** (O&R, p. 24), for any set `S` of permitted actions of player 1. Let `G`
have `u₂ = -u₁` and a Nash equilibrium `(x*, y*)`. If player 1 may use only the actions in `S`,
the resulting game has no equilibrium in which player 1's payoff exceeds `u₁(x*, y*)`. -/
theorem exercise_24_1_b {N : NormalForm (Fin 2) B} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {xs : B 0} {ys : B 1} (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys))
    (S : Set (B 0)) {x'' : S} {y'' : B 1}
    (h'' : (StrategicGame.ofPayoff (restrict₁ N S)).IsNashEquilibrium
      (prof2 (B := ![↥S, B 1]) x'' y'')) :
    N.payoff 0 (prof2 x''.1 y'') ≤ N.payoff 0 (prof2 xs ys) := by
  obtain ⟨h1, -⟩ := (isNashEquilibrium_zeroSum_iff hz xs ys).mp h
  have h2 : N.payoff 1 (prof2 x''.1 ys) ≤ N.payoff 1 (prof2 x''.1 y'') :=
    ((isNashEquilibrium_game2_iff (fun (x : S) y => N.payoff 0 (prof2 x.1 y))
      (fun (x : S) y => N.payoff 1 (prof2 x.1 y)) x'' y'').mp h'').2 ys
  rw [hz, hz, neg_le_neg_iff] at h2
  linarith [h1 x''.1]

/-- **Exercise 24.1 (b)** (O&R, p. 24), as printed: player 1 is prohibited from using one action
`x₀` (the book needs `|A₁| ≥ 2` for the new game to have a nonempty action set; the inequality
holds regardless). -/
theorem exercise_24_1_b_remove {N : NormalForm (Fin 2) B}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {xs : B 0} {ys : B 1}
    (h : (StrategicGame.ofPayoff N).IsNashEquilibrium (prof2 xs ys)) (x₀ : B 0)
    {x'' : {x // x ≠ x₀}} {y'' : B 1}
    (h'' : (StrategicGame.ofPayoff (restrict₁ N {x | x ≠ x₀})).IsNashEquilibrium
      (prof2 (B := ![↥{x | x ≠ x₀}, B 1]) x'' y'')) :
    N.payoff 0 (prof2 x''.1 y'') ≤ N.payoff 0 (prof2 xs ys) :=
  exercise_24_1_b hz h {x | x ≠ x₀} h''

/-- An instance of the hypotheses of Exercise 24.1 (b): removing player 1's action `1` from
`saddlePayoff` leaves a game with the Nash equilibrium `(0, 0)`. -/
theorem exercise_24_1_b_instance :
    (StrategicGame.ofPayoff (restrict₁ saddlePayoff {x | x ≠ 1})).IsNashEquilibrium
      (prof2 (B := ![↥{x : Fin 2 | x ≠ 1}, Fin 2]) ⟨0, by simp⟩ (0 : Fin 2)) := by
  refine (isNashEquilibrium_game2_iff _ _ _ _).mpr ⟨fun ⟨x, hx⟩ => ?_, fun y => ?_⟩
  · fin_cases x
    · exact le_rfl
    · exact absurd rfl hx
  · fin_cases y <;> norm_num [saddlePayoff, saddleU₁]

/-- Player 2's payoffs in the examples of Exercise 24.1 (c): player 2 wants to match player 1
(`1` on the diagonal, `0` off it). -/
def matchU₂ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Player 1's payoffs before the increase in the example for Exercise 24.1 (c), part (a):
rows `(3, 1)` and `(0, 0)` (row `0` dominant). -/
def raiseU₁ : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![0, 0]]

/-- Player 1's payoffs after the increase: rows `(3, 1)` and `(4, 2)` (row `1` dominant). -/
def raiseU₁' : Fin 2 → Fin 2 → ℝ := ![![3, 1], ![4, 2]]

/-- **Exercise 24.1 (c)** (O&R, p. 24), property (a) fails outside strictly competitive games.
`G = (raiseU₁, matchU₂)` and `G' = (raiseU₁', matchU₂)` are not strictly competitive,
`u₁' ≥ u₁` and `u₂' = u₂`; `G` has the unique Nash equilibrium `(0, 0)` with `u₁ = 3`, `G'` the
unique Nash equilibrium `(1, 1)` with `u₁' = 2 < 3`. -/
theorem exercise_24_1_c_a :
    ¬(StrategicGame.ofPayoff (payoffTable raiseU₁ matchU₂)).IsStrictlyCompetitive ∧
    ¬(StrategicGame.ofPayoff (payoffTable raiseU₁' matchU₂)).IsStrictlyCompetitive ∧
    (∀ a, (payoffTable raiseU₁ matchU₂).payoff 0 a ≤ (payoffTable raiseU₁' matchU₂).payoff 0 a) ∧
    (∀ a, (payoffTable raiseU₁ matchU₂).payoff 1 a = (payoffTable raiseU₁' matchU₂).payoff 1 a) ∧
    (∀ x y, (StrategicGame.ofPayoff (payoffTable raiseU₁ matchU₂)).IsNashEquilibrium
      (prof2 x y) ↔ x = 0 ∧ y = 0) ∧
    (∀ x y, (StrategicGame.ofPayoff (payoffTable raiseU₁' matchU₂)).IsNashEquilibrium
      (prof2 x y) ↔ x = 1 ∧ y = 1) ∧
    raiseU₁' 1 1 < raiseU₁ 0 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun a => ?_, fun _ => rfl, fun x y => ?_, fun x y => ?_,
    by norm_num [raiseU₁, raiseU₁']⟩
  · have := (h (prof2 0 0) (prof2 0 1)).mp (by norm_num [pref_payoffTable_zero, raiseU₁])
    norm_num [pref_payoffTable_one, matchU₂] at this
  · have := (h (prof2 0 0) (prof2 0 1)).mp (by norm_num [pref_payoffTable_zero, raiseU₁'])
    norm_num [pref_payoffTable_one, matchU₂] at this
  · obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, a = prof2 x y := ⟨a 0, a 1, eq_prof2 a⟩
    simp only [payoffTable_payoff_zero]
    fin_cases x <;> fin_cases y <;> norm_num [raiseU₁, raiseU₁']
  · simp only [isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [raiseU₁, matchU₂]
  · simp only [isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [raiseU₁', matchU₂]

/-- Player 1's payoffs in the example for Exercise 24.1 (c), part (b): rows `(2, 0)` and
`(3, 1)` (row `1` dominant). -/
def commitU₁ : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![3, 1]]

/-- **Exercise 24.1 (c)** (O&R, p. 24), property (b) fails outside strictly competitive games.
`G = (commitU₁, matchU₂)` is not strictly competitive and has the unique Nash equilibrium
`(1, 1)`, with `u₁ = 1`. If player 1 may not use action `1`, the game has the Nash equilibrium
`(0, 0)`, with `u₁ = 2 > 1`. -/
theorem exercise_24_1_c_b :
    ¬(StrategicGame.ofPayoff (payoffTable commitU₁ matchU₂)).IsStrictlyCompetitive ∧
    (∀ x y, (StrategicGame.ofPayoff (payoffTable commitU₁ matchU₂)).IsNashEquilibrium
      (prof2 x y) ↔ x = 1 ∧ y = 1) ∧
    (StrategicGame.ofPayoff
      (restrict₁ (payoffTable commitU₁ matchU₂) {x | x ≠ 1})).IsNashEquilibrium
      (prof2 (B := ![↥{x : Fin 2 | x ≠ 1}, Fin 2]) ⟨0, by simp⟩ (0 : Fin 2)) ∧
    (payoffTable commitU₁ matchU₂).payoff 0 (prof2 1 1) <
      (payoffTable commitU₁ matchU₂).payoff 0 (prof2 0 0) := by
  refine ⟨fun h => ?_, fun x y => ?_, ?_, by norm_num [commitU₁]⟩
  · have := (h (prof2 0 0) (prof2 0 1)).mp (by norm_num [pref_payoffTable_zero, commitU₁])
    norm_num [pref_payoffTable_one, matchU₂] at this
  · simp only [isNashEquilibrium_payoffTable_iff, Fin.forall_fin_two]
    fin_cases x <;> fin_cases y <;> norm_num [commitU₁, matchU₂]
  · refine (isNashEquilibrium_game2_iff _ _ _ _).mpr ⟨fun ⟨x, hx⟩ => ?_, fun y => ?_⟩
    · fin_cases x
      · exact le_rfl
      · exact absurd rfl hx
    · fin_cases y <;> norm_num [matchU₂]

/-! ### Bridge to MWG Exercise 8.D.7 (finite games in mixed strategies) -/

variable {T : Fin 2 → Type u} [∀ i, Fintype (T i)]

/-- The mixed extension of a finite two-player game (MWG Section 7.E) as a two-player payoff
game: player 1 chooses `σ₁ ∈ Δ₁`, player 2 chooses `σ₂ ∈ Δ₂`, payoffs are expected payoffs. -/
noncomputable def mixedExt (N : NormalForm (Fin 2) T) :
    NormalForm (Fin 2) ![MWG.SimultaneousMoveGames.Δ₁ T, MWG.SimultaneousMoveGames.Δ₂ T] :=
  game2 (MWG.SimultaneousMoveGames.pay2 N 0) (MWG.SimultaneousMoveGames.pay2 N 1)

/-- MWG's mixed Nash equilibria (Definition 8.D.2) are the Nash equilibria (Definition 14.1) of
the mixed extension. -/
theorem isMixedNash_iff_mixedExt (N : NormalForm (Fin 2) T)
    (x : MWG.SimultaneousMoveGames.Δ₁ T) (y : MWG.SimultaneousMoveGames.Δ₂ T) :
    MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y.1) ↔
      (StrategicGame.ofPayoff (mixedExt N)).IsNashEquilibrium
        (prof2 (B := ![MWG.SimultaneousMoveGames.Δ₁ T, MWG.SimultaneousMoveGames.Δ₂ T]) x y) :=
  by
    classical
    exact (MWG.SimultaneousMoveGames.isMixedNash_mprof_iff N x y).trans
      (isNashEquilibrium_game2_iff _ _ x y).symm

/-- The mixed extension of a zero-sum game is zero-sum. -/
theorem isZeroSum2_mixedExt {N : NormalForm (Fin 2) T}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) :
    MWG.SimultaneousMoveGames.IsZeroSum2 (mixedExt N) :=
  fun s => MWG.SimultaneousMoveGames.pay2_zeroSum hz (s 0) (s 1)

/-- **Claim** (O&R, §2.5, p. 23), interchangeability for mixed strategies: MWG Exercise 8.D.7 (c)
(`exercise_8_D_7c`) obtained from `claim_2_5_h` through the mixed extension. -/
theorem claim_2_5_h_mixed {N : NormalForm (Fin 2) T} (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N)
    {x x' : MWG.SimultaneousMoveGames.Δ₁ T} {y y' : MWG.SimultaneousMoveGames.Δ₂ T}
    (h : MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y.1))
    (h' : MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x'.1 y'.1)) :
    MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y'.1) ∧
      MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x'.1 y.1) := by
  have e := claim_2_5_h (isZeroSum2_mixedExt hz) ((isMixedNash_iff_mixedExt N x y).mp h)
    ((isMixedNash_iff_mixedExt N x' y').mp h')
  exact ⟨(isMixedNash_iff_mixedExt N x y').mpr e.1, (isMixedNash_iff_mixedExt N x' y).mpr e.2⟩

/-- **Proposition 22.2 (b)** (O&R, p. 22) for mixed strategies, and MWG Exercise 8.D.7 (b): in a
finite zero-sum game with a mixed equilibrium, MWG's maximin and minimax levels
(`maximin₁`, `minimax₁`, real `⨆`/`⨅` over the simplices) are the `EReal` levels of
Proposition 22.2 for the mixed extension. -/
theorem proposition_22_2_b_mixed [∀ i, Nonempty (T i)] {N : NormalForm (Fin 2) T}
    (hz : MWG.SimultaneousMoveGames.IsZeroSum2 N) {x : MWG.SimultaneousMoveGames.Δ₁ T}
    {y : MWG.SimultaneousMoveGames.Δ₂ T}
    (h : MWG.SimultaneousMoveGames.IsMixedNash N (MWG.SimultaneousMoveGames.mprof x.1 y.1)) :
    ((MWG.SimultaneousMoveGames.maximin₁ N : ℝ) : EReal) = ⨆ σ, securityLevel₁ (mixedExt N) σ ∧
      ((MWG.SimultaneousMoveGames.minimax₁ N : ℝ) : EReal) =
        ⨅ τ, ceilingLevel₁ (mixedExt N) τ := by
  classical
  obtain ⟨e1, e2, -, -⟩ := MWG.SimultaneousMoveGames.exercise_8_D_7b hz x y h
  have hb := proposition_22_2_b (isZeroSum2_mixedExt hz) ((isMixedNash_iff_mixedExt N x y).mp h)
  rw [← e1, ← e2]
  exact ⟨hb.2.2.2.2.1.symm, hb.2.2.2.2.2.symm⟩

end OR.StrategicGames

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bayesian games: examples and comments

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.6.1-§2.6.3 (pp. 27-29).

* **Only lotteries with the same marginal on `Ω` matter** (`claim_2_6_e`, p. 27): the marginal
  on `Ω` of `Lᵢ(a*, tᵢ)` is the posterior of `tᵢ` for every `a*` (`lottery_map_snd`), so two
  Bayesian games whose preferences agree on such pairs of lotteries have the same equilibria.
* **Finite state spaces** (tools): with expected-payoff preferences the equilibrium conditions
  compare prior-weighted sums over `τᵢ⁻¹(tᵢ)` (`isNashEquilibrium_ofExpectedPayoff_iff`,
  `agentForm_pref_ofExpectedPayoff_iff`, `sum_posterior_mul`).
* **Example 27.1** (second-price auction): `secondPriceBayes` with the product prior `iidPrior`;
  bidding one's valuation is weakly dominant for every type (`example_27_1_weaklyDominant`) and
  the truthful profile is a Nash equilibrium (`example_27_1`). Built on `secondPriceU` and the
  bounds of Exercise 18.3.
* **Exercise 27.2** (BoS with uncertain preferences): `bosBayes` for arbitrary (possibly
  different) priors on the type profiles; the complete list of Nash equilibria as a function of
  the posterior beliefs `bosBelief` (`exercise_27_2_a`: all-Bach, all-Stravinsky, and four
  type-contingent profiles under explicit belief inequalities); with the uniform prior there is
  an equilibrium with miscoordination of positive probability (`exercise_27_2_b`).
* **Exercise 28.1** (exchange game): `exchangeGame` (prizes in a finite `S ⊆ ℝ`, common prior
  `F ⊗ F`); equilibria characterised by the gains from exchanging (`exchangeGain`,
  `exchangeGame_isNashEquilibrium_iff`); the unravelling argument shows that every type that
  chooses Exchange in an equilibrium holds the smallest prize (`exercise_28_1_b`,
  `exercise_28_1_b_exchange`; the bound is attained, `exercise_28_1_b_attained`); under the
  weak reading of "willing" the claim fails (`exercise_28_1_weak_reading_false`,
  `exercise_28_1_instance`).
* **Exercise 28.2** (more information may hurt): `moreInfoGame` (player 1 informed, player 2
  not) has a unique equilibrium giving player 2 the payoff `15/4`; each complete-information
  game `moreInfoComplete ω` has a unique equilibrium giving him `1` (`exercise_28_2`).
* **Uncertainty about knowledge** (§2.6.3, `claim_2_6_h`): knowledge as `BayesianGame.Knows`;
  the three-state example (`knowSignal`, instance `knowGame`).

Not formalised: the common-prior remark of §2.6.3 (forward reference to §5.3) and the
Mertens–Zamir universal type space (the book omits the argument).

Departures (see `docs/corrections.md`): Example 27.1 and Exercise 28.1 need full-support
distributions (positivity in Definition 25.1); Exercise 28.1 is proved for "willing to exchange"
read as "chooses Exchange", and refuted under the weak reading.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility Function
open scoped ENNReal

variable {ι Ω : Type*} {A T : ι → Type*}

/-! ### Only lotteries with the same marginal on `Ω` are compared (§2.6.1, p. 27) -/

/-- The marginal on `Ω` of the lottery `Lᵢ(a*, tᵢ)` is the posterior of `tᵢ`, whatever `a*`. -/
theorem BayesianGame.lottery_map_snd (G : BayesianGame ι Ω A T) (i : ι)
    (a : (k : Σ i, T i) → A k.1) (t : T i) :
    (G.lottery i a t).map Prod.snd = G.posterior i t := by
  rw [BayesianGame.lottery, PMF.map_comp]
  exact PMF.map_id _

/-- **Claim** (O&R, §2.6.1, p. 27). The distribution over `Ω` of the lottery `Lᵢ(a*, tᵢ)` is
player `i`'s posterior after `tᵢ`, the same for every profile `a*`; so to determine the Nash
equilibria one needs to know only how each player compares lotteries over `A × Ω` with the same
distribution over `Ω`: two Bayesian games that differ only in preferences that agree on all such
pairs of lotteries have the same Nash equilibria. -/
theorem claim_2_6_e (G : BayesianGame ι Ω A T)
    (pref' : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop)
    (hpref' : ∀ i, IsPreference (pref' i))
    (h : ∀ i (L L' : PMF (Profile A × Ω)), L.map Prod.snd = L'.map Prod.snd →
      (G.pref i L L' ↔ pref' i L L')) :
    (∀ i (a b : (k : Σ i, T i) → A k.1) (t : T i),
      (G.lottery i a t).map Prod.snd = G.posterior i t ∧
        (G.lottery i a t).map Prod.snd = (G.lottery i b t).map Prod.snd) ∧
    ∀ a, ({ G with pref := pref', isPreference := hpref' } :
      BayesianGame ι Ω A T).IsNashEquilibrium a ↔ G.IsNashEquilibrium a := by
  refine ⟨fun i a b t => ⟨G.lottery_map_snd i a t, by
    rw [G.lottery_map_snd, G.lottery_map_snd]⟩, fun a => ?_⟩
  rw [BayesianGame.definition_26_1, BayesianGame.definition_26_1]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun b =>
    forall_congr' fun _ => ?_
  exact (h i (G.lottery i a t) (G.lottery i b t)
    (by rw [G.lottery_map_snd, G.lottery_map_snd])).symm

/-- An instance of the hypotheses of `claim_2_6_e`: replacing the preferences of `coinGame` by
the same preferences gives the same equilibria (and any preference agrees with itself). -/
theorem claim_2_6_e_instance (a : (k : Σ _ : Fin 2, Bool) → Bool) :
    BayesianGame.IsNashEquilibrium { (coinGame (Fin 2)) with
        pref := (coinGame (Fin 2)).pref, isPreference := (coinGame (Fin 2)).isPreference } a ↔
      a = fun _ => true := by
  rw [(claim_2_6_e (coinGame (Fin 2)) _ _ fun _ _ _ _ => Iff.rfl).2 a,
    coinGame_isNashEquilibrium_iff]

/-! ### Expected payoffs over finitely many states -/

/-- With finitely many states, the posterior expectation of `f` is the prior-weighted sum over
the states that send the signal `tᵢ`, divided by `pᵢ(τᵢ⁻¹(tᵢ))`. -/
theorem BayesianGame.sum_posterior_mul [∀ i, DecidableEq (T i)] [Fintype Ω]
    (G : BayesianGame ι Ω A T) (i : ι) (t : T i) (f : Ω → ℝ) :
    ∑ ω, (G.posterior i t ω).toReal * f ω =
      (∑ ω, if G.signal i ω = t then (G.prior i ω).toReal * f ω else 0) /
        (G.typeProb i t).toReal := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : G.signal i ω = t
  · rw [G.posterior_apply_of_eq h, ENNReal.toReal_div]
    simp only [h, ↓reduceIte]
    ring
  · rw [G.posterior_apply_of_ne h]
    simp only [h, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_div]

/-- The probability `pᵢ(τᵢ⁻¹(tᵢ))` of a type, as a positive real number. -/
theorem BayesianGame.typeProb_toReal_pos (G : BayesianGame ι Ω A T) (i : ι) (t : T i) :
    0 < (G.typeProb i t).toReal :=
  ENNReal.toReal_pos (G.typeProb_ne_zero i t) (G.typeProb_ne_top i t)

/-- Nash equilibria of a Bayesian game with expected-payoff preferences and finitely many states:
no type `(i, tᵢ)` gains by a deviation `x`, comparing the prior-weighted sums of `uᵢ` over the
states in `τᵢ⁻¹(tᵢ)` (the posterior expectations multiplied by `pᵢ(τᵢ⁻¹(tᵢ)) > 0`). -/
theorem BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff [DecidableEq ι]
    [∀ i, DecidableEq (T i)] [Fintype Ω] (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → Profile A × Ω → ℝ) (a : (k : Σ i, T i) → A k.1) :
    (ofExpectedPayoff signal prior hpos u).IsNashEquilibrium a ↔ ∀ i (t : T i) (x : A i),
      (∑ ω, if signal i ω = t then
          (prior i ω).toReal * u i (fun j => update a ⟨i, t⟩ x ⟨j, signal j ω⟩, ω) else 0) ≤
        ∑ ω, if signal i ω = t then
          (prior i ω).toReal * u i (fun j => a ⟨j, signal j ω⟩, ω) else 0 := by
  set G := ofExpectedPayoff signal prior hpos u with hG
  rw [BayesianGame.IsNashEquilibrium, StrategicGame.isNashEquilibrium_iff_update, Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun x => ?_
  change pmfExpectation (G.lottery i (update a ⟨i, t⟩ x) t) (u i) ≤
    pmfExpectation (G.lottery i a t) (u i) ↔ _
  rw [G.pmfExpectation_lottery, G.pmfExpectation_lottery, tsum_fintype, tsum_fintype,
    G.sum_posterior_mul, G.sum_posterior_mul, div_le_div_iff_of_pos_right
      (G.typeProb_toReal_pos i t)]
  rfl

/-- The preference of type `(i, tᵢ)` in the agent form of a Bayesian game with expected-payoff
preferences and finitely many states: compare the prior-weighted sums of `uᵢ` over `τᵢ⁻¹(tᵢ)`. -/
theorem BayesianGame.agentForm_pref_ofExpectedPayoff_iff [∀ i, DecidableEq (T i)] [Fintype Ω]
    (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → Profile A × Ω → ℝ) (k : Σ i, T i) (b b' : (k : Σ i, T i) → A k.1) :
    (ofExpectedPayoff signal prior hpos u).agentForm.pref k b b' ↔
      (∑ ω, if signal k.1 ω = k.2 then
          (prior k.1 ω).toReal * u k.1 (fun j => b' ⟨j, signal j ω⟩, ω) else 0) ≤
        ∑ ω, if signal k.1 ω = k.2 then
          (prior k.1 ω).toReal * u k.1 (fun j => b ⟨j, signal j ω⟩, ω) else 0 := by
  set G := ofExpectedPayoff signal prior hpos u with hG
  change pmfExpectation (G.lottery k.1 b' k.2) (u k.1) ≤
    pmfExpectation (G.lottery k.1 b k.2) (u k.1) ↔ _
  rw [G.pmfExpectation_lottery, G.pmfExpectation_lottery, tsum_fintype, tsum_fintype,
    G.sum_posterior_mul, G.sum_posterior_mul, div_le_div_iff_of_pos_right
      (G.typeProb_toReal_pos k.1 k.2)]
  rfl

/-- The prior-weighted sum of `uᵢ` over `τᵢ⁻¹(tᵢ)` is the posterior expectation times the
probability of `tᵢ`: the left-hand sides of `isNashEquilibrium_ofExpectedPayoff_iff` are the
expected payoffs `E[uᵢ | tᵢ] pᵢ(τᵢ⁻¹(tᵢ))`. -/
theorem BayesianGame.pmfExpectation_lottery_fintype [∀ i, DecidableEq (T i)] [Fintype Ω]
    (G : BayesianGame ι Ω A T) (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i)
    (u : Profile A × Ω → ℝ) :
    pmfExpectation (G.lottery i a t) u * (G.typeProb i t).toReal =
      ∑ ω, if G.signal i ω = t then (G.prior i ω).toReal * u (G.outcome a ω, ω) else 0 := by
  rw [G.pmfExpectation_lottery, tsum_fintype, G.sum_posterior_mul,
    div_mul_cancel₀ _ (G.typeProb_toReal_pos i t).ne']

/-! ### Example 27.1: the second-price auction, each bidder knowing his valuation (p. 27) -/

/-- The product `pᵢ(v₁, …, vₙ) = ∏ⱼ π(vⱼ)` of a distribution `π` on the finite set `V`: the
valuations are independent and identically distributed. -/
noncomputable def iidPrior {n : ℕ} {V : Type*} [Fintype V] (ν : PMF V) : PMF (Fin n → V) :=
  PMF.ofFintype (fun ω => ∏ j, ν (ω j)) (by
    have h1 : ∑ v, ν v = 1 := by rw [← ν.tsum_coe]; exact (tsum_fintype _).symm
    calc ∑ ω : Fin n → V, ∏ j, ν (ω j) = ∏ _j : Fin n, ∑ v, ν v := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = 1 := by rw [h1, Finset.prod_const_one])

theorem iidPrior_apply {n : ℕ} {V : Type*} [Fintype V] (ν : PMF V) (ω : Fin n → V) :
    iidPrior ν ω = ∏ j, ν (ω j) :=
  rfl

/-- If `π(v) > 0` for every `v ∈ V`, every signal `vᵢ` has positive probability under the
product prior (the positivity condition of Definition 25.1). -/
theorem iidPrior_pos {n : ℕ} {V : Type*} [Fintype V] (ν : PMF V) (hν : ∀ v, ν v ≠ 0)
    (i : Fin n) (v : V) :
    0 < (iidPrior ν).toOuterMeasure ((fun ω : Fin n → V => ω i) ⁻¹' {v}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨fun _ => v, ?_, rfl⟩
  rw [PMF.mem_support_iff, iidPrior_apply]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => hν v

/-- **Example 27.1** (O&R, p. 27). The second-price auction in which each bidder knows only his
own valuation, as a Bayesian game: players `Fin n`, states `Ω = Vⁿ` (profiles of valuations,
`V` finite, the valuation of `v ∈ V` being `val v ≥ 0`), actions `Aᵢ = ℝ₊`, signals `Tᵢ = V`
with `τᵢ(v) = vᵢ`, priors `pᵢ(v) = ∏ⱼ π(vⱼ)`, and preferences represented by the expectation
of `secondPriceU`, which in state `v` is `vᵢ - max_{j ≠ i} aⱼ` if `i` is the lowest-indexed
highest bidder and `0` otherwise.
The book does not require `π(v) > 0`; it is needed for the positivity condition of
Definition 25.1. -/
noncomputable def secondPriceBayes {n : ℕ} {V : Type*} [Fintype V] (val : V → NNReal)
    (ν : PMF V) (hν : ∀ v, ν v ≠ 0) :
    BayesianGame (Fin n) (Fin n → V) (fun _ => NNReal) (fun _ => V) :=
  BayesianGame.ofExpectedPayoff (fun i ω => ω i) (fun _ => iidPrior ν)
    (fun i v => iidPrior_pos ν hν i v) fun i y => secondPriceU (fun j => (val (y.2 j) : ℝ)) y.1 i

/-- **Example 27.1** (O&R, p. 27). For every type `(i, vᵢ)` of every player, bidding the
valuation `vᵢ` is a weakly dominant action in the agent form: whatever the type-contingent bids
`a*` of all other types, the expected payoff of `(i, vᵢ)` from bidding `vᵢ` is at least that from
any other bid (as in Exercise 18.3). -/
theorem example_27_1_weaklyDominant {n : ℕ} {V : Type*} [Fintype V] (val : V → NNReal)
    (ν : PMF V) (hν : ∀ v, ν v ≠ 0) (i : Fin n) (v : V) :
    (secondPriceBayes val ν hν).agentForm.IsWeaklyDominantAction ⟨i, v⟩ (val v) := by
  classical
  set G := secondPriceBayes val ν hν with hG
  rw [StrategicGame.isWeaklyDominantAction_iff_update]
  intro a y
  change pmfExpectation (G.lottery i (update a ⟨i, v⟩ y) v) _ ≤
    pmfExpectation (G.lottery i (update a ⟨i, v⟩ (val v)) v) _
  rw [G.pmfExpectation_lottery, G.pmfExpectation_lottery, tsum_fintype, tsum_fintype]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω i = v
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hout : ∀ x, G.outcome (update a ⟨i, v⟩ x) ω = update (G.outcome a ω) i x := by
      intro x
      funext j
      by_cases hj : j = i
      · subst hj
        change update a ⟨j, v⟩ x ⟨j, ω j⟩ = _
        rw [update_self, hω, update_self]
      · have hne : (⟨j, ω j⟩ : Σ _ : Fin n, V) ≠ ⟨i, v⟩ := fun e => hj (congrArg Sigma.fst e)
        change update a ⟨i, v⟩ x ⟨j, ω j⟩ = _
        rw [update_of_ne hne, update_of_ne hj]
        rfl
    change secondPriceU _ (G.outcome (update a ⟨i, v⟩ y) ω) i ≤
      secondPriceU _ (G.outcome (update a ⟨i, v⟩ (val v)) ω) i
    rw [hout, hout]
    have htv : val v = ((val (ω i) : ℝ)).toNNReal := by rw [Real.toNNReal_coe, hω]
    rw [htv, secondPriceU_update_truthful (NNReal.coe_nonneg _)]
    exact secondPriceU_update_le y
  · have hne : G.signal i ω ≠ v := hω
    rw [G.posterior_apply_of_ne hne, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- **Example 27.1** (O&R, p. 27). The truthful profile `a*(i, vᵢ) = vᵢ` (each type bids his
valuation) is a Nash equilibrium of the Bayesian second-price auction. -/
theorem example_27_1 {n : ℕ} {V : Type*} [Fintype V] (val : V → NNReal) (ν : PMF V)
    (hν : ∀ v, ν v ≠ 0) :
    (secondPriceBayes (n := n) val ν hν).IsNashEquilibrium fun k => val k.2 :=
  fun k _ hb => example_27_1_weaklyDominant val ν hν k.1 k.2 _ _ hb.symm rfl

/-- An instance of the hypotheses of Example 27.1: two bidders, valuations `V = Bool` (`0` or
`1`), and the uniform distribution on `V`, which gives every valuation positive probability. -/
theorem example_27_1_instance :
    (secondPriceBayes (n := 2) (fun b : Bool => if b then 1 else 0) (PMF.uniformOfFintype Bool)
      fun _ => by simp).IsNashEquilibrium fun k => if k.2 then 1 else 0 :=
  example_27_1 _ _ _

/-! ### Exercise 27.2: BoS with uncertainty about preferences (pp. 27-28) -/

/-- The signal functions of Exercise 27.2: the state `ω = (t₁, t₂)` is the pair of types, and
player `0` (O&R's player 1) observes `ω.1`, player `1` observes `ω.2`. A type `true` prefers
Bach, `false` Stravinsky. -/
def bosSignal (i : Fin 2) (ω : Bool × Bool) : Bool := if i = 0 then ω.1 else ω.2

/-- The payoff of a type: `2` from going together to its favourite concert, `1` from going
together to the other one, `0` if the players miscoordinate (the payoffs of Figure 16.1; the
action `true` is Bach). -/
def bosTypePayoff (t x y : Bool) : ℝ := if x = y then (if x = t then 2 else 1) else 0

/-- **Exercise 27.2** (O&R, pp. 27-28), [1], the model. BoS with two-sided uncertainty about
preferences as a Bayesian game: players `Fin 2`, states `Ω = Bool × Bool` (type profiles),
signals `τᵢ(ω) = ωᵢ`, actions `Bool` (`true` = Bach), arbitrary priors `pᵢ` (possibly different
across players) giving each own type positive probability, and preferences represented by the
expected payoff `bosTypePayoff`. -/
noncomputable def bosBayes (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) :
    BayesianGame (Fin 2) (Bool × Bool) (fun _ => Bool) (fun _ => Bool) :=
  BayesianGame.ofExpectedPayoff bosSignal prior hpos
    fun i y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0

/-- The state in which player `i` has type `t` and the other player has type `s`. -/
def bosState (i : Fin 2) (t s : Bool) : Bool × Bool := if i = 0 then (t, s) else (s, t)

/-- The belief of type `t` of player `i`: the posterior probability that the other player
prefers Bach. -/
noncomputable def bosBelief (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) : ℝ :=
  ((bosBayes prior hpos).posterior i t (bosState i t true)).toReal

/-- Beliefs are probabilities: `q ≥ 0`. -/
theorem bosBelief_nonneg (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) : 0 ≤ bosBelief prior hpos i t :=
  ENNReal.toReal_nonneg

/-- The posterior of type `t` of player `i` puts `1 - q` on the other player preferring
Stravinsky. -/
theorem bosBelief_compl (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) :
    ((bosBayes prior hpos).posterior i t (bosState i t false)).toReal =
      1 - bosBelief prior hpos i t := by
  set G := bosBayes prior hpos
  have h1 := (G.posterior i t).tsum_coe
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool] at h1
  have hz : ∀ ω, bosSignal i ω ≠ t → G.posterior i t ω = 0 := fun ω h =>
    G.posterior_apply_of_ne h
  have hsum : G.posterior i t (bosState i t true) + G.posterior i t (bosState i t false) = 1 := by
    rw [← h1]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> cases t <;>
      simp [bosState, hz (true, true), hz (true, false), hz (false, true), hz (false, false),
        bosSignal, add_comm]
  have := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one]
    at this
  rw [bosBelief]
  linarith

/-- Beliefs are probabilities: `q ≤ 1`. -/
theorem bosBelief_le_one (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) : bosBelief prior hpos i t ≤ 1 := by
  have h := bosBelief_compl prior hpos i t
  have : (0 : ℝ) ≤ _ := ENNReal.toReal_nonneg (a := (bosBayes prior hpos).posterior i t
    (bosState i t false))
  linarith

theorem bosBayes_signal (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) :
    (bosBayes prior hpos).signal = bosSignal :=
  rfl

/-- The expected payoff of type `t` of player `i` from the lottery `Lᵢ(b, t)`: with probability
`q` (the belief `bosBelief`) the other player is a Bach type and plays `b(1 - i, true)`, with
probability `1 - q` he plays `b(1 - i, false)`. -/
theorem bosBayes_expectedPayoff (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) (b : (k : Σ _ : Fin 2, Bool) → Bool) :
    pmfExpectation ((bosBayes prior hpos).lottery i b t)
      (fun y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0) =
      bosBelief prior hpos i t * bosTypePayoff t (b ⟨i, t⟩) (b ⟨1 - i, true⟩) +
        (1 - bosBelief prior hpos i t) * bosTypePayoff t (b ⟨i, t⟩) (b ⟨1 - i, false⟩) := by
  have hz : ∀ ω, bosSignal i ω ≠ t → (bosBayes prior hpos).posterior i t ω = 0 := fun ω h =>
    (bosBayes prior hpos).posterior_apply_of_ne h
  have h1 := bosBelief_compl prior hpos i t
  have h2 : ((bosBayes prior hpos).posterior i t (bosState i t true)).toReal =
      bosBelief prior hpos i t := rfl
  rw [BayesianGame.pmfExpectation_lottery, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> cases t <;> simp [bosState] at h1 h2 <;>
    simp [hz (true, true), hz (true, false), hz (false, true), hz (false, false), bosSignal,
      BayesianGame.outcome, bosBayes_signal, h1, h2, bosTypePayoff]
  all_goals simp only [eq_comm (a := b ⟨1, false⟩), eq_comm (a := b ⟨1, true⟩)]

/-- Nash equilibria of `bosBayes`: every type `t` of every player `i` chooses an action that
maximises its expected payoff given its belief `q` that the other player is a Bach type. -/
theorem bosBayes_isNashEquilibrium_iff (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t}))
    (a : (k : Σ _ : Fin 2, Bool) → Bool) :
    (bosBayes prior hpos).IsNashEquilibrium a ↔ ∀ (i : Fin 2) (t x : Bool),
      bosBelief prior hpos i t * bosTypePayoff t x (a ⟨1 - i, true⟩) +
          (1 - bosBelief prior hpos i t) * bosTypePayoff t x (a ⟨1 - i, false⟩) ≤
        bosBelief prior hpos i t * bosTypePayoff t (a ⟨i, t⟩) (a ⟨1 - i, true⟩) +
          (1 - bosBelief prior hpos i t) * bosTypePayoff t (a ⟨i, t⟩) (a ⟨1 - i, false⟩) := by
  rw [BayesianGame.IsNashEquilibrium, StrategicGame.isNashEquilibrium_iff_update, Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun x => ?_
  change pmfExpectation ((bosBayes prior hpos).lottery i (update a ⟨i, t⟩ x) t)
      (fun y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0) ≤
    pmfExpectation ((bosBayes prior hpos).lottery i a t)
      (fun y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0) ↔ _
  have hne : ∀ s, (⟨1 - i, s⟩ : Σ _ : Fin 2, Bool) ≠ ⟨i, t⟩ := by
    intro s h
    have := congrArg Sigma.fst h
    fin_cases i <;> simp at this
  rw [bosBayes_expectedPayoff, bosBayes_expectedPayoff, update_self, update_of_ne (hne true),
    update_of_ne (hne false)]

/-- **Exercise 27.2** (O&R, pp. 27-28), [1]: all Nash equilibria for all possible beliefs. Write
`qᵢ(t)` for the posterior probability that type `t` of player `i` assigns to the other player
preferring Bach (`bosBelief`). A profile of type-contingent actions is a Nash equilibrium iff it
is one of the following:
* everybody goes to Bach, or everybody goes to Stravinsky (for all beliefs);
* each type goes to its favourite concert, when `q₀(B) ≥ 1/3`, `q₀(S) ≤ 2/3`, `q₁(B) ≥ 1/3`,
  `q₁(S) ≤ 2/3`;
* player 1 (`0`) goes to his favourite and player 2 (`1`) to her less preferred concert, when
  `q₀(B) ≤ 2/3`, `q₀(S) ≥ 1/3`, `q₁(B) ≤ 1/3`, `q₁(S) ≥ 2/3`;
* the same with the roles exchanged;
* each type goes to its less preferred concert, when `q₀(B) ≥ 2/3`, `q₀(S) ≤ 1/3`,
  `q₁(B) ≥ 2/3`, `q₁(S) ≤ 1/3`. -/
theorem exercise_27_2_a (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t}))
    (a : (k : Σ _ : Fin 2, Bool) → Bool) :
    (bosBayes prior hpos).IsNashEquilibrium a ↔
      (∀ k, a k = true) ∨ (∀ k, a k = false) ∨
      ((∀ k, a k = k.2) ∧ 1 / 3 ≤ bosBelief prior hpos 0 true ∧
        bosBelief prior hpos 0 false ≤ 2 / 3 ∧ 1 / 3 ≤ bosBelief prior hpos 1 true ∧
        bosBelief prior hpos 1 false ≤ 2 / 3) ∨
      ((∀ t, a ⟨0, t⟩ = t) ∧ (∀ t, a ⟨1, t⟩ = !t) ∧ bosBelief prior hpos 0 true ≤ 2 / 3 ∧
        1 / 3 ≤ bosBelief prior hpos 0 false ∧ bosBelief prior hpos 1 true ≤ 1 / 3 ∧
        2 / 3 ≤ bosBelief prior hpos 1 false) ∨
      ((∀ t, a ⟨0, t⟩ = !t) ∧ (∀ t, a ⟨1, t⟩ = t) ∧ bosBelief prior hpos 0 true ≤ 1 / 3 ∧
        2 / 3 ≤ bosBelief prior hpos 0 false ∧ bosBelief prior hpos 1 true ≤ 2 / 3 ∧
        1 / 3 ≤ bosBelief prior hpos 1 false) ∨
      ((∀ k, a k = !k.2) ∧ 2 / 3 ≤ bosBelief prior hpos 0 true ∧
        bosBelief prior hpos 0 false ≤ 1 / 3 ∧ 2 / 3 ≤ bosBelief prior hpos 1 true ∧
        bosBelief prior hpos 1 false ≤ 1 / 3) := by
  rw [bosBayes_isNashEquilibrium_iff]
  have l1 := bosBelief_le_one prior hpos 0 true
  have l2 := bosBelief_le_one prior hpos 0 false
  have l3 := bosBelief_le_one prior hpos 1 true
  have l4 := bosBelief_le_one prior hpos 1 false
  have n1 := bosBelief_nonneg prior hpos 0 true
  have n2 := bosBelief_nonneg prior hpos 0 false
  have n3 := bosBelief_nonneg prior hpos 1 true
  have n4 := bosBelief_nonneg prior hpos 1 false
  simp only [Fin.forall_fin_two, Bool.forall_bool, Sigma.forall, sub_zero, sub_self]
  generalize bosBelief prior hpos 0 true = p1 at *
  generalize bosBelief prior hpos 0 false = p2 at *
  generalize bosBelief prior hpos 1 true = p3 at *
  generalize bosBelief prior hpos 1 false = p4 at *
  cases a ⟨0, true⟩ <;> cases a ⟨0, false⟩ <;> cases a ⟨1, true⟩ <;> cases a ⟨1, false⟩ <;>
    simp only [bosTypePayoff, ↓reduceIte, Std.le_refl, Bool.true_eq_false, mul_zero, add_zero,
      true_and, Bool.false_eq_true, mul_one, add_sub_cancel, zero_le_one, and_self, and_true,
      and_false, one_div, false_and, Bool.not_false, Bool.not_true, or_self, or_false, or_true,
      iff_true, zero_add, tsub_le_iff_right, iff_false, not_and, not_le, and_imp, zero_lt_one,
      implies_true, false_or, isEmpty_Prop, IsEmpty.forall_iff]
  all_goals first
    | (constructor
       · rintro ⟨⟨h1, h2⟩, h3, h4⟩
         exact ⟨by linarith, by linarith, by linarith, by linarith⟩
       · rintro ⟨h1, h2, h3, h4⟩
         exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    | (intro h1 h2; linarith)
    | (constructor <;> linarith)

/-- `τᵢ` takes the value `t` at the state `bosState i t s`. -/
theorem bosSignal_bosState (i : Fin 2) (t s : Bool) : bosSignal i (bosState i t s) = t := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> simp [bosSignal, bosState]

/-- The uniform (common) prior on the type profiles gives every type positive probability. -/
theorem bosUniform_pos (i : Fin 2) (t : Bool) :
    0 < (PMF.uniformOfFintype (Bool × Bool)).toOuterMeasure (bosSignal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
  exact ⟨bosState i t true, bosSignal_bosState i t true⟩

/-- With the uniform common prior (independent types, each equally likely), every type believes
the other player prefers Bach with probability `1/2`. -/
theorem bosBelief_uniform (i : Fin 2) (t : Bool) :
    bosBelief (fun _ => PMF.uniformOfFintype (Bool × Bool)) (fun i t => bosUniform_pos i t) i t =
      1 / 2 := by
  have h := bosBelief_compl (fun _ => PMF.uniformOfFintype (Bool × Bool))
    (fun i t => bosUniform_pos i t) i t
  have heq : ((bosBayes (fun _ => PMF.uniformOfFintype (Bool × Bool))
      (fun i t => bosUniform_pos i t)).posterior i t (bosState i t false)).toReal =
      bosBelief (fun _ => PMF.uniformOfFintype (Bool × Bool)) (fun i t => bosUniform_pos i t)
        i t := by
    rw [bosBelief, BayesianGame.posterior_apply_of_eq _ (bosSignal_bosState i t false),
      BayesianGame.posterior_apply_of_eq _ (bosSignal_bosState i t true)]
    simp only [bosBayes, BayesianGame.ofExpectedPayoff, PMF.uniformOfFintype_apply]
  linarith

/-- **Exercise 27.2** (O&R, p. 28), [2]. There are beliefs and a Nash equilibrium in which the
players go to different concerts with positive probability: with the uniform common prior, the
profile in which each type goes to its favourite concert is a Nash equilibrium, and the players
miscoordinate (in the states in which their preferences differ) with positive probability. -/
theorem exercise_27_2_b :
    ∃ (prior : Fin 2 → PMF (Bool × Bool))
      (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t}))
      (a : (k : Σ _ : Fin 2, Bool) → Bool), (bosBayes prior hpos).IsNashEquilibrium a ∧
      ∀ i, 0 < (prior i).toOuterMeasure
        {ω | (bosBayes prior hpos).outcome a ω 0 ≠ (bosBayes prior hpos).outcome a ω 1} := by
  refine ⟨fun _ => PMF.uniformOfFintype (Bool × Bool), fun i t => bosUniform_pos i t,
    fun k => k.2, ?_, fun i => ?_⟩
  · rw [exercise_27_2_a]
    right; right; left
    simp only [bosBelief_uniform]
    norm_num
  · rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
      Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
    exact ⟨(true, false), by simp [BayesianGame.outcome, bosBayes_signal, bosSignal]⟩

/-! ### Exercise 28.1: an exchange game (p. 28) -/

/-- The probabilities of a probability mass function on a finite set, as real numbers, add up
to `1`. -/
theorem pmf_sum_toReal {X : Type*} [Fintype X] (p : PMF X) : ∑ x, (p x).toReal = 1 := by
  have h1 := p.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, h1, ENNReal.toReal_one]

/-- A sum over pairs restricted to first coordinate `s`. -/
theorem sum_ite_fst_eq {X : Type*} [Fintype X] [DecidableEq X] (f : X × X → ℝ) (s : X) :
    (∑ ω : X × X, if ω.1 = s then f ω else 0) = ∑ s', f (s, s') := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- A sum over pairs restricted to second coordinate `s`. -/
theorem sum_ite_snd_eq {X : Type*} [Fintype X] [DecidableEq X] (f : X × X → ℝ) (s : X) :
    (∑ ω : X × X, if ω.2 = s then f ω else 0) = ∑ s', f (s', s) := by
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

variable (S : Finset ℝ)

/-- The signals of the exchange game: the state is the pair of prizes `(s₁, s₂) ∈ S × S`, and
each player observes his own prize. -/
def exchangeSignal (i : Fin 2) (ω : S × S) : S := if i = 0 then ω.1 else ω.2

/-- The common prior `F ⊗ F` of the exchange game: the two prizes are independent, each with
distribution `F`. -/
noncomputable def exchangePrior (F : PMF S) : PMF (S × S) :=
  PMF.ofFintype (fun ω => F ω.1 * F ω.2) (by
    have h1 := F.tsum_coe
    rw [tsum_fintype] at h1
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul])

theorem exchangePrior_apply (F : PMF S) (ω : S × S) : exchangePrior S F ω = F ω.1 * F ω.2 :=
  rfl

/-- If `F` gives every prize positive probability, so does `F ⊗ F` to every type. -/
theorem exchangePrior_pos (F : PMF S) (hF : ∀ s, F s ≠ 0) (i : Fin 2) (s : S) :
    0 < (exchangePrior S F).toOuterMeasure (exchangeSignal S i ⁻¹' {s}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨(s, s), ?_, ?_⟩
  · rw [PMF.mem_support_iff, exchangePrior_apply]
    exact mul_ne_zero (hF s) (hF s)
  · simp [exchangeSignal]

/-- **Exercise 28.1** (O&R, p. 28), [1]. The exchange game as a Bayesian game: two players,
states `Ω = S × S` (the pair of prizes, `S` a finite set of numbers), each player observing his
own prize (`exchangeSignal`), the common prior `F ⊗ F` (we need `F(s) > 0` for every `s ∈ S`,
for the positivity condition of Definition 25.1), actions `Bool` (`true` = Exchange,
`false` = Keep), and preferences represented by the expected prize, the prizes being exchanged
iff both players choose Exchange. -/
noncomputable def exchangeGame (F : PMF S) (hF : ∀ s, F s ≠ 0) :
    BayesianGame (Fin 2) (S × S) (fun _ => Bool) (fun _ => S) :=
  BayesianGame.ofExpectedPayoff (exchangeSignal S) (fun _ => exchangePrior S F)
    (fun i s => exchangePrior_pos S F hF i s)
    fun i y => if y.1 0 = true ∧ y.1 1 = true then ((exchangeSignal S (1 - i) y.2 : S) : ℝ)
      else ((exchangeSignal S i y.2 : S) : ℝ)

/-- The gain `Σ_{s'} F(s') [a(j, s') = Exchange] (s' - s)` of type `s` of player `i` from
choosing Exchange rather than Keep, when the other player `j = 1 - i` follows `a`. -/
noncomputable def exchangeGain (F : PMF S) (a : (k : Σ _ : Fin 2, S) → Bool) (i : Fin 2)
    (s : S) : ℝ :=
  ∑ s', (F s').toReal * ((if a ⟨1 - i, s'⟩ = true then 1 else 0) * ((s' : ℝ) - s))

/-- The prior-weighted payoff of type `s` of player `i`, against the profile `b`. -/
theorem exchangeGame_sum (F : PMF S) [DecidableEq S] (i : Fin 2) (s : S)
    (b : (k : Σ _ : Fin 2, S) → Bool) :
    (∑ ω, if exchangeSignal S i ω = s then (exchangePrior S F ω).toReal *
        (if b ⟨0, exchangeSignal S 0 ω⟩ = true ∧ b ⟨1, exchangeSignal S 1 ω⟩ = true then
          ((exchangeSignal S (1 - i) ω : S) : ℝ) else ((exchangeSignal S i ω : S) : ℝ))
        else 0) =
      (F s).toReal * ∑ s', (F s').toReal *
        (if b ⟨i, s⟩ = true ∧ b ⟨1 - i, s'⟩ = true then (s' : ℝ) else s) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [exchangeSignal, ↓reduceIte, sub_zero, one_ne_zero]
    rw [sum_ite_fst_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [exchangePrior_apply, ENNReal.toReal_mul]
    by_cases h1 : b ⟨0, s⟩ = true <;> by_cases h2 : b ⟨1, s'⟩ = true <;> simp [h1, h2] <;> ring
  · simp only [exchangeSignal, one_ne_zero, ↓reduceIte, sub_self]
    rw [sum_ite_snd_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [exchangePrior_apply, ENNReal.toReal_mul]
    by_cases h1 : b ⟨0, s'⟩ = true <;> by_cases h2 : b ⟨1, s⟩ = true <;> simp [h1, h2] <;> ring

/-- Nash equilibria of the exchange game: a type chooses Exchange only if its gain from
exchanging is nonnegative, and Keep only if it is nonpositive. -/
theorem exchangeGame_isNashEquilibrium_iff (F : PMF S) (hF : ∀ s, F s ≠ 0)
    (a : (k : Σ _ : Fin 2, S) → Bool) :
    (exchangeGame S F hF).IsNashEquilibrium a ↔ ∀ i (s : S),
      (a ⟨i, s⟩ = true → 0 ≤ exchangeGain S F a i s) ∧
        (a ⟨i, s⟩ = false → exchangeGain S F a i s ≤ 0) := by
  classical
  rw [exchangeGame, BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff]
  refine forall_congr' fun i => forall_congr' fun s => ?_
  have hne : ∀ s', (⟨1 - i, s'⟩ : Σ _ : Fin 2, S) ≠ ⟨i, s⟩ := by
    intro s' h
    have := congrArg Sigma.fst h
    fin_cases i <;> simp at this
  have hpos : 0 < (F s).toReal := ENNReal.toReal_pos (hF s) (F.apply_ne_top s)
  -- the payoff of choosing `x` is `s + [x = Exchange] * gain`
  have hval : ∀ x : Bool, ∑ s' : S, (F s').toReal *
      (if x = true ∧ a ⟨1 - i, s'⟩ = true then (s' : ℝ) else s) =
      s + (if x = true then 1 else 0) * exchangeGain S F a i s := by
    intro x
    calc ∑ s' : S, (F s').toReal * (if x = true ∧ a ⟨1 - i, s'⟩ = true then (s' : ℝ) else s)
        = ∑ s' : S, ((F s').toReal * s + (if x = true then 1 else 0) * ((F s').toReal *
            ((if a ⟨1 - i, s'⟩ = true then 1 else 0) * ((s' : ℝ) - s)))) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          cases x <;> by_cases hc : a ⟨1 - i, s'⟩ = true <;> simp [hc]
          ring
      _ = (∑ s' : S, (F s').toReal) * s + (if x = true then 1 else 0) *
            exchangeGain S F a i s := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, exchangeGain]
      _ = _ := by rw [pmf_sum_toReal, one_mul]
  simp only [exchangeGame_sum S F i s, update_self, update_of_ne (hne _),
    mul_le_mul_iff_of_pos_left hpos, hval, Bool.forall_bool]
  cases a ⟨i, s⟩ <;> simp

/-- **Exercise 28.1** (O&R, p. 28), [2]. In every Nash equilibrium of the exchange game, the
highest prize that either player chooses to exchange is the smallest possible prize: if type `s`
of player `i` chooses Exchange, then `s ≤ s'` for every `s' ∈ S`. (The unravelling argument: a
type above the minimum that exchanges makes the lowest type of the other player exchange, and
then the highest exchanging type of either player would lose from exchanging.) -/
theorem exercise_28_1_b (F : PMF S) (hF : ∀ s, F s ≠ 0) (a : (k : Σ _ : Fin 2, S) → Bool)
    (ha : (exchangeGame S F hF).IsNashEquilibrium a) (i : Fin 2) (s : S)
    (hs : a ⟨i, s⟩ = true) (s' : S) : (s : ℝ) ≤ s' := by
  classical
  rw [exchangeGame_isNashEquilibrium_iff] at ha
  have hFpos : ∀ s, 0 < (F s).toReal := fun s => ENNReal.toReal_pos (hF s) (F.apply_ne_top s)
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun s : S => (s : ℝ))
    ⟨s, Finset.mem_univ _⟩
  suffices hsm : (s : ℝ) ≤ m from hsm.trans (hm s' (Finset.mem_univ _))
  by_contra hlt
  rw [not_le] at hlt
  -- a type above the minimum that exchanges makes the lowest type of the other player exchange
  have step1 : ∀ k (t : S), a ⟨k, t⟩ = true → (m : ℝ) < t → a ⟨1 - k, m⟩ = true := by
    intro k t hkt hmt
    by_contra hf
    rw [Bool.not_eq_true] at hf
    have h0 := (ha (1 - k) m).2 hf
    have hpos : 0 < exchangeGain S F a (1 - k) m := by
      rw [exchangeGain, sub_sub_cancel, ← Finset.sum_const_zero (s := (Finset.univ : Finset S))]
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨t, Finset.mem_univ _, ?_⟩
      · by_cases hr : a ⟨k, r⟩ = true
        · simp only [hr, ↓reduceIte, one_mul]
          exact mul_nonneg (hFpos r).le (by linarith [hm r (Finset.mem_univ _)])
        · simp [hr]
      · simp only [hkt, ↓reduceIte, one_mul]
        exact mul_pos (hFpos t) (by linarith)
    linarith
  -- the highest exchanging type of either player
  obtain ⟨⟨k, M⟩, hkM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun p : (Σ _ : Fin 2, S) => a p = true) (fun p => (p.2 : ℝ))
    ⟨⟨i, s⟩, by simp [hs]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkM
  have hsM : (s : ℝ) ≤ M := hmax ⟨i, s⟩ (by simp [hs])
  have hm' := step1 k M hkM (by linarith)
  have hg := (ha k M).1 hkM
  have hneg : exchangeGain S F a k M < 0 := by
    rw [exchangeGain, ← Finset.sum_const_zero (s := (Finset.univ : Finset S))]
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
    · by_cases hr : a ⟨1 - k, r⟩ = true
      · simp only [hr, ↓reduceIte, one_mul]
        have := hmax ⟨1 - k, r⟩ (by simp [hr])
        exact mul_nonpos_of_nonneg_of_nonpos (hFpos r).le (by linarith)
      · simp [hr]
    · simp only [hm', ↓reduceIte, one_mul]
      exact mul_neg_of_pos_of_neg (hFpos m) (by linarith)
  linarith

/-- **Exercise 28.1** (O&R, p. 28), [2], restated: in every Nash equilibrium an exchange takes
place (both players choose Exchange) only in states in which both prizes are the smallest
possible prize. Since every state has positive probability, an exchange occurs with positive
probability only between two prizes equal to `min S`. -/
theorem exercise_28_1_b_exchange (F : PMF S) (hF : ∀ s, F s ≠ 0)
    (a : (k : Σ _ : Fin 2, S) → Bool) (ha : (exchangeGame S F hF).IsNashEquilibrium a)
    (s₁ s₂ : S) (h₁ : a ⟨0, s₁⟩ = true) (h₂ : a ⟨1, s₂⟩ = true) :
    ∀ s' : S, (s₁ : ℝ) ≤ s' ∧ (s₂ : ℝ) ≤ s' := fun s' =>
  ⟨exercise_28_1_b S F hF a ha 0 s₁ h₁ s', exercise_28_1_b S F hF a ha 1 s₂ h₂ s'⟩

/-- **Exercise 28.1** (O&R, p. 28), [2]: the bound is attained, and the hypotheses of
`exercise_28_1_b` have instances. If `m` is the smallest prize, the profile in which exactly the
types holding `m` choose Exchange (for both players) is a Nash equilibrium. -/
theorem exercise_28_1_b_attained (F : PMF S) (hF : ∀ s, F s ≠ 0) (m : S)
    (hm : ∀ s : S, (m : ℝ) ≤ s) :
    (exchangeGame S F hF).IsNashEquilibrium fun k => decide (k.2 = m) := by
  classical
  rw [exchangeGame_isNashEquilibrium_iff]
  intro i s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : s = m := of_decide_eq_true h
    rw [exchangeGain]
    refine (Finset.sum_eq_zero fun r _ => ?_).ge
    by_cases hr : r = m
    · simp [hr, hs]
    · simp [hr]
  · have hs : s ≠ m := of_decide_eq_false h
    refine Finset.sum_nonpos fun r _ => ?_
    by_cases hr : r = m
    · simp only [hr, decide_true, ↓reduceIte, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (by linarith [hm s])
    · simp [hr]

/-- **Exercise 28.1** (O&R, p. 28): the printed claim under the weak reading of "willing to
exchange" (Exchange is a best response, possibly with indifference) is false. The profile in
which every type keeps its prize is a Nash equilibrium, and in it Exchange is a best response for
every type of every player (an exchange never happens), in particular for types above `min S`. -/
theorem exercise_28_1_weak_reading_false (F : PMF S) (hF : ∀ s, F s ≠ 0) :
    (exchangeGame S F hF).IsNashEquilibrium (fun _ => false) ∧ ∀ (i : Fin 2) (s : S),
      true ∈ (exchangeGame S F hF).agentForm.bestResponse ⟨i, s⟩
        (others (fun _ => false : (k : Σ _ : Fin 2, S) → Bool) ⟨i, s⟩) := by
  classical
  refine ⟨(exchangeGame_isNashEquilibrium_iff S F hF _).mpr fun i s => ⟨fun h => ?_, fun _ => ?_⟩,
    fun i s => ?_⟩
  · exact absurd h Bool.false_ne_true
  · simp [exchangeGain]
  · rw [StrategicGame.mem_bestResponse_iff_update]
    intro x
    rw [exchangeGame, BayesianGame.agentForm_pref_ofExpectedPayoff_iff]
    have hne : ∀ s', (⟨1 - i, s'⟩ : Σ _ : Fin 2, S) ≠ ⟨i, s⟩ := by
      intro s' h
      have := congrArg Sigma.fst h
      fin_cases i <;> simp at this
    simp only [exchangeGame_sum S F i s, update_self, update_of_ne (hne _)]
    simp

/-- An instance of the hypotheses of Exercise 28.1: prizes `S = {0, 1}`, uniformly distributed.
In the all-Keep equilibrium, Exchange is a best response for the type with prize `1 > 0 = min S`,
so the printed claim fails under the weak reading. -/
theorem exercise_28_1_instance :
    ∃ (F : PMF ({0, 1} : Finset ℝ)) (hF : ∀ s, F s ≠ 0) (s : ({0, 1} : Finset ℝ)),
      (exchangeGame {0, 1} F hF).IsNashEquilibrium (fun _ => false) ∧
      true ∈ (exchangeGame {0, 1} F hF).agentForm.bestResponse ⟨0, s⟩
        (others (fun _ => false : (k : Σ _ : Fin 2, ({0, 1} : Finset ℝ)) → Bool) ⟨0, s⟩) ∧
        ∃ s' : ({0, 1} : Finset ℝ), (s' : ℝ) < s := by
  refine ⟨@PMF.uniformOfFintype _ _ ⟨⟨0, by simp⟩⟩, fun _ => by simp, ⟨1, by simp⟩,
    (exercise_28_1_weak_reading_false _ _ _).1, (exercise_28_1_weak_reading_false _ _ _).2 0 _,
    ⟨0, by simp⟩, by norm_num⟩

/-! ### Exercise 28.2: more information may hurt (p. 28) -/

/-- The types of Exercise 28.2: player `0` (O&R's player 1) has the types `Bool` (he observes
the state), player `1` (O&R's player 2) has the single type `true` (the subtype
`{b | i = 1 → b = true}` of `Bool`). -/
abbrev moreInfoType (i : Fin 2) : Type := {b : Bool // i = 1 → b = true}

/-- The signal functions of Exercise 28.2: `τ₁ = id`, `τ₂` constant. -/
def moreInfoSignal (i : Fin 2) (ω : Bool) : moreInfoType i :=
  ⟨ω || decide (i = 1), fun h => by simp [h]⟩

/-- The state-dependent part of player 2's payoff: in state `true` his action `0` gives `1`,
`1` gives `3/4` and `2` gives `0`; in state `false` the actions `0` and `2` are swapped. -/
noncomputable def moreInfoF (x : Fin 3) (ω : Bool) : ℝ :=
  if x = 1 then 3 / 4 else if x = 0 then (if ω then 1 else 0) else (if ω then 0 else 1)

/-- The payoffs of Exercise 28.2: both players have the actions `Fin 3`; player 1 gets `1` if he
matches player 2's action and `0` otherwise; player 2 gets `moreInfoF(a₂, ω)` plus `3` if player
1 plays the middle action `1`. -/
noncomputable def moreInfoU (i : Fin 2) (y : Profile (fun _ : Fin 2 => Fin 3) × Bool) : ℝ :=
  if i = 0 then (if y.1 0 = y.1 1 then 1 else 0)
  else moreInfoF (y.1 1) y.2 + if y.1 0 = 1 then 3 else 0

/-- Under the uniform prior on the two states, every type has positive probability. -/
theorem moreInfo_pos (i : Fin 2) (t : moreInfoType i) :
    0 < (PMF.uniformOfFintype Bool).toOuterMeasure (moreInfoSignal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
  obtain ⟨b, hb⟩ := t
  fin_cases i
  · exact ⟨b, by simp [moreInfoSignal]⟩
  · exact ⟨true, by simp [moreInfoSignal, hb rfl]⟩

/-- **Exercise 28.2** (O&R, p. 28). The Bayesian game: two equally likely states, player 1 fully
informed (`τ₁ = id`), player 2 uninformed, payoffs `moreInfoU`, preferences represented by
expected payoffs (common uniform prior). -/
noncomputable def moreInfoGame : BayesianGame (Fin 2) Bool (fun _ => Fin 3) moreInfoType :=
  BayesianGame.ofExpectedPayoff moreInfoSignal (fun _ => PMF.uniformOfFintype Bool) moreInfo_pos
    moreInfoU

/-- **Exercise 28.2** (O&R, p. 28). Nash equilibria of `moreInfoGame`: player 2's action `1` is
strictly dominant given his belief (it yields `3/4` for sure, the others `1/2` in expectation),
and every type of player 1 matches it. -/
theorem moreInfoGame_isNashEquilibrium_iff (a : (k : Σ i, moreInfoType i) → Fin 3) :
    moreInfoGame.IsNashEquilibrium a ↔ (∀ t, a ⟨0, t⟩ = 1) ∧ ∀ t, a ⟨1, t⟩ = 1 := by
  classical
  rw [moreInfoGame, BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff]
  simp only [Fin.forall_fin_two]
  simp only [Fin.isValue, Fintype.univ_bool, moreInfoSignal, zero_ne_one, decide_false,
    Bool.or_false, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, moreInfoU, ↓reduceIte, update_apply, Sigma.mk.injEq,
    heq_eq_eq, true_and, decide_true, Bool.or_true, one_ne_zero, false_and,
    not_false_eq_true, mul_ite, mul_one, mul_zero, Finset.mem_singleton,
    Bool.true_eq_false, Finset.sum_insert, Finset.sum_singleton, Subtype.forall,
    IsEmpty.forall_iff, Subtype.mk.injEq, forall_const,
    Bool.forall_bool, Bool.false_eq_true, zero_add, add_zero, forall_eq, forall_true_left]
  generalize a ⟨0, ⟨true, fun _ => rfl⟩⟩ = y₁
  generalize a ⟨0, ⟨false, fun h => absurd h (by decide)⟩⟩ = y₀
  generalize a ⟨1, ⟨true, fun _ => rfl⟩⟩ = z
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    have hz : z = 1 := by
      have := h₂ 1
      fin_cases z <;> simp [moreInfoF] at this ⊢ <;> split_ifs at this <;> linarith
    have := h₀ z
    have := h₁ z
    by_cases e₀ : y₀ = z <;> by_cases e₁ : y₁ = z <;> simp_all <;> linarith
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x => ?_⟩ <;> fin_cases x <;> simp [moreInfoF] <;>
      norm_num

/-- **Exercise 28.2** (O&R, p. 28). The Bayesian game has a unique Nash equilibrium: every type
of both players plays the middle action `1`. -/
theorem moreInfoGame_existsUnique : ∃! a, moreInfoGame.IsNashEquilibrium a := by
  refine ⟨fun _ => 1, (moreInfoGame_isNashEquilibrium_iff _).mpr ⟨fun _ => rfl, fun _ => rfl⟩,
    fun b hb => ?_⟩
  obtain ⟨h0, h1⟩ := (moreInfoGame_isNashEquilibrium_iff b).mp hb
  funext k
  obtain ⟨i, t⟩ := k
  fin_cases i
  · exact h0 t
  · exact h1 t

/-- **Exercise 28.2** (O&R, p. 28). In the Nash equilibrium of the Bayesian game, player 2's
expected payoff is `15/4` (`3/4` from his own action and `3` from player 1's action). -/
theorem moreInfoGame_payoff (a : (k : Σ i, moreInfoType i) → Fin 3)
    (ha : moreInfoGame.IsNashEquilibrium a) (t : moreInfoType 1) :
    pmfExpectation (moreInfoGame.lottery 1 a t) (moreInfoU 1) = 15 / 4 := by
  obtain ⟨h0, h1⟩ := (moreInfoGame_isNashEquilibrium_iff a).mp ha
  have hout : ∀ ω, moreInfoGame.outcome a ω = fun _ => 1 := by
    intro ω
    funext j
    fin_cases j
    · exact h0 _
    · exact h1 _
  have hval : ∀ ω, moreInfoU 1 (fun _ => 1, ω) = 15 / 4 := by
    intro ω
    simp only [moreInfoU, moreInfoF]
    norm_num
  rw [BayesianGame.pmfExpectation_lottery]
  simp only [hout, hval]
  exact pmfExpectation_const _ _

/-- **Exercise 28.2** (O&R, p. 28). The related game with complete information in state `ω`, in
which player 2 knows player 1's type: the strategic game with payoffs `moreInfoU i (·, ω)`. -/
noncomputable def moreInfoComplete (ω : Bool) : StrategicGame (Fin 2) fun _ => Fin 3 :=
  StrategicGame.ofPayoff { payoff := fun i a => moreInfoU i (a, ω) }

/-- **Exercise 28.2** (O&R, p. 28). Each complete-information game has a unique Nash
equilibrium: in state `true` both players play `0`, in state `false` both play `2` (player 2's
best action in that state is strictly dominant and player 1 matches it). -/
theorem moreInfoComplete_isNashEquilibrium_iff (ω : Bool) (b : (i : Fin 2) → Fin 3) :
    (moreInfoComplete ω).IsNashEquilibrium b ↔ b = fun _ => if ω then 0 else 2 := by
  rw [moreInfoComplete, StrategicGame.isNashEquilibrium_ofPayoff_iff_le, funext_iff]
  simp only [moreInfoU, Fin.isValue, update_apply, Fin.forall_fin_two, ↓reduceIte, one_ne_zero,
    zero_ne_one, add_le_add_iff_right]
  have key : ∀ y z : Fin 3, ((∀ x : Fin 3, (if x = z then (1 : ℝ) else 0) ≤
      if y = z then 1 else 0) ∧ ∀ x : Fin 3, moreInfoF x ω ≤ moreInfoF z ω) ↔
      (y = if ω = true then 0 else 2) ∧ z = if ω = true then 0 else 2 := by
    intro y z
    fin_cases y <;> fin_cases z <;> cases ω <;> simp [Fin.forall_fin_succ, moreInfoF] <;> norm_num
  exact key (b 0) (b 1)

/-- **Exercise 28.2** (O&R, p. 28). In the unique equilibrium of each complete-information
game, player 2's payoff is `1`. -/
theorem moreInfoComplete_payoff (ω : Bool) (b : (i : Fin 2) → Fin 3)
    (hb : (moreInfoComplete ω).IsNashEquilibrium b) : moreInfoU 1 (b, ω) = 1 := by
  rw [(moreInfoComplete_isNashEquilibrium_iff ω b).mp hb]
  cases ω <;> simp [moreInfoU, moreInfoF]

/-- **Exercise 28.2** (O&R, p. 28). More information may hurt a player. In the two-player
Bayesian game `moreInfoGame` player 1 is fully informed (`τ₁` is one-to-one) and player 2 is not
(`τ₂` is constant); the game has a unique Nash equilibrium; each related game with complete
information (`moreInfoComplete ω`, in which player 2 knows player 1's type `ω`) has a unique Nash
equilibrium; and player 2's payoff in the equilibrium of the Bayesian game (`15/4`) is strictly
higher than his payoff in the equilibrium of each complete-information game (`1`). -/
theorem exercise_28_2 :
    Injective (moreInfoSignal 0) ∧ ¬Injective (moreInfoSignal 1) ∧
      (∃! a, moreInfoGame.IsNashEquilibrium a) ∧
      (∀ ω, ∃! b, (moreInfoComplete ω).IsNashEquilibrium b) ∧
      ∀ a, moreInfoGame.IsNashEquilibrium a → ∀ (t : moreInfoType 1) ω b,
        (moreInfoComplete ω).IsNashEquilibrium b →
          moreInfoU 1 (b, ω) < pmfExpectation (moreInfoGame.lottery 1 a t) (moreInfoU 1) := by
  refine ⟨fun ω ω' h => ?_, fun h => ?_, moreInfoGame_existsUnique, fun ω => ?_,
    fun a ha t ω b hb => ?_⟩
  · have := congrArg Subtype.val h
    simpa [moreInfoSignal] using this
  · have := @h true false (Subtype.ext (by simp [moreInfoSignal]))
    exact Bool.noConfusion this
  · exact ⟨_, (moreInfoComplete_isNashEquilibrium_iff ω _).mpr rfl,
      fun b hb => (moreInfoComplete_isNashEquilibrium_iff ω b).mp hb⟩
  · rw [moreInfoComplete_payoff ω b hb, moreInfoGame_payoff a ha t]
    norm_num

/-! ### Uncertainty about the other players' knowledge (§2.6.3, p. 29) -/

/-- Player `i` *knows* the event `E ⊆ Ω` at the state `ω` if every state that gives him the same
signal as `ω` is in `E`. -/
def BayesianGame.Knows (G : BayesianGame ι Ω A T) (i : ι) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ ω', G.signal i ω' = G.signal i ω → ω' ∈ E

/-- The signal functions of the three-state example of §2.6.3 (states `ω₁, ω₂, ω₃` are `0, 1,
2`): player `0` (O&R's player 1) receives `t₁′ = false` in `ω₁, ω₂` and `t₁″ = true` in `ω₃`;
player `1` receives `t₂′ = true` in `ω₁` and `t₂″ = false` in `ω₂, ω₃`. -/
def knowSignal (i : Fin 2) (ω : Fin 3) : Bool := if i = 0 then decide (ω = 2) else decide (ω = 0)

/-- **Claim** (O&R, §2.6.3, p. 29). In any Bayesian game with three states and the signal
functions `knowSignal`, in which player 1 (`0`) prefers `(b, ωⱼ)` to `(c, ωⱼ)` for `j = 1, 2` and
`(c, ω₃)` to `(b, ω₃)` (comparing the degenerate lotteries): in state `ω₁` player 2 knows that
player 1 prefers `b` to `c`; in state `ω₂` he knows neither that player 1 prefers `b` to `c` nor
that she prefers `c` to `b`; and in state `ω₁` player 1 knows neither the event "(i) player 2
knows that she prefers `b` to `c`" nor the event "(ii) player 2 is not sure whether she prefers
`b` to `c` or `c` to `b`". (The priors and player 2's preferences play no role.) -/
theorem claim_2_6_h {B : Fin 2 → Type*} (G : BayesianGame (Fin 2) (Fin 3) B fun _ => Bool)
    (hsig : G.signal = knowSignal) (b c : Profile B)
    (hb : ∀ j : Fin 3, j ≠ 2 → Strict (G.pref 0) (PMF.pure (b, j)) (PMF.pure (c, j)))
    (hc : Strict (G.pref 0) (PMF.pure (c, 2)) (PMF.pure (b, 2))) :
    G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} 0 ∧
      ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} 1 ∧
      ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω))} 1 ∧
      ¬G.Knows 0 {ω | G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} ω}
        0 ∧
      ¬G.Knows 0 {ω | ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} ω ∧
        ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω))} ω} 0 := by
  have hP : ∀ ω, Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω)) ↔ ω ≠ 2 := by
    intro ω
    refine ⟨fun h hω => ?_, hb ω⟩
    subst hω
    exact hc.2 h.1
  have hQ : ∀ ω, Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω)) ↔ ω = 2 := by
    intro ω
    refine ⟨fun h => ?_, fun hω => hω ▸ hc⟩
    by_contra hω
    exact (hb ω hω).2 h.1
  have hK1P : ∀ ω, G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} ω ↔
      ω = 0 := by
    intro ω
    simp only [BayesianGame.Knows, Set.mem_ofPred_eq, hP, hsig]
    fin_cases ω <;> simp [knowSignal, Fin.forall_fin_succ]
  have hK1Q : ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω))} 1 := by
    simp only [BayesianGame.Knows, Set.mem_ofPred_eq, hQ, hsig]
    simp [knowSignal, Fin.forall_fin_succ]
  refine ⟨(hK1P 0).mpr rfl, fun h => absurd ((hK1P 1).mp h) (by decide), hK1Q, ?_, ?_⟩
  · intro h
    have h1 : G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} 1 :=
      h 1 (by simp [hsig, knowSignal])
    exact absurd ((hK1P 1).mp h1) (by decide)
  · intro h
    exact (h 0 rfl).1 ((hK1P 0).mpr rfl)

/-- The expected value of a degenerate lottery. -/
theorem pmfExpectation_pure {X : Type*} (x : X) (u : X → ℝ) :
    pmfExpectation (PMF.pure x) u = u x := by
  classical
  unfold pmfExpectation
  rw [tsum_eq_single x fun y hy => by simp [PMF.pure_apply, hy]]
  simp

/-- Under the uniform prior on three states, every signal of `knowSignal` has positive
probability. -/
theorem knowSignal_pos (i : Fin 2) (t : Bool) :
    0 < (PMF.uniformOfFintype (Fin 3)).toOuterMeasure (knowSignal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
  fin_cases i <;> cases t
  exacts [⟨0, by simp [knowSignal]⟩, ⟨2, by simp [knowSignal]⟩, ⟨1, by simp [knowSignal]⟩,
    ⟨0, by simp [knowSignal]⟩]

/-- The three-state game of §2.6.3: uniform priors, actions `Bool`; player 1 (`0`) gets `1` if
she plays `true` in `ω₁, ω₂` or `false` in `ω₃` and `0` otherwise; player 2 gets `0` always
(he is indifferent among all pairs `(a, ω)`). -/
noncomputable def knowGame : BayesianGame (Fin 2) (Fin 3) (fun _ => Bool) fun _ => Bool :=
  BayesianGame.ofExpectedPayoff knowSignal (fun _ => PMF.uniformOfFintype (Fin 3)) knowSignal_pos
    fun i y => if i = 0 then (if (y.1 0 = true) = (y.2 ≠ 2) then 1 else 0) else 0

/-- An instance of the hypotheses of `claim_2_6_h` with all the features of the book's example:
uniform priors, the signal functions `knowSignal`, player 1 preferring `b = (true, true)` to
`c = (false, false)` in `ω₁, ω₂` and `c` to `b` in `ω₃`, and player 2 indifferent among all
lotteries. -/
theorem claim_2_6_h_instance :
    knowGame.signal = knowSignal ∧ (∀ i, knowGame.prior i = PMF.uniformOfFintype (Fin 3)) ∧
      (∀ L L', knowGame.pref 1 L L') ∧
      (∀ j : Fin 3, j ≠ 2 → Strict (knowGame.pref 0) (PMF.pure (fun _ => true, j))
        (PMF.pure (fun _ => false, j))) ∧
      Strict (knowGame.pref 0) (PMF.pure (fun _ => false, 2)) (PMF.pure (fun _ => true, 2)) := by
  refine ⟨rfl, fun _ => rfl, fun L L' => ?_, fun j hj => ?_, ?_⟩
  · change pmfExpectation L' _ ≤ pmfExpectation L _
    simp [pmfExpectation]
  · change pmfExpectation _ _ ≤ pmfExpectation _ _ ∧ ¬pmfExpectation _ _ ≤ pmfExpectation _ _
    simp [pmfExpectation_pure, hj]
  · change pmfExpectation _ _ ≤ pmfExpectation _ _ ∧ ¬pmfExpectation _ _ ≤ pmfExpectation _ _
    simp [pmfExpectation_pure]

end OR.StrategicGames

set_option linter.style.longLine false
#print axioms OR.StrategicGames.IsPreference
#print axioms OR.StrategicGames.IsPreference.mk
#print axioms OR.StrategicGames.IsPreference.complete
#print axioms OR.StrategicGames.IsPreference.refl
#print axioms OR.StrategicGames.IsPreference.trans
#print axioms OR.StrategicGames.claim_1_7_f
#print axioms OR.StrategicGames.isPreference_iff_rational
#print axioms OR.StrategicGames.isPreference_of_represents
#print axioms OR.StrategicGames.IsPreference.strict_irrefl
#print axioms OR.StrategicGames.IsPreference.strict_of_strict_of_pref
#print axioms OR.StrategicGames.IsPreference.strict_of_pref_of_strict
#print axioms OR.StrategicGames.IsPreference.strict_trans
#print axioms OR.StrategicGames.IsPreference.indifferent_refl
#print axioms OR.StrategicGames.IsPreference.indifferent_symm
#print axioms OR.StrategicGames.IsPreference.indifferent_trans
#print axioms OR.StrategicGames.IsPreference.indifferent_equivalence
#print axioms OR.StrategicGames.IsPreference.not_pref_iff
#print axioms OR.StrategicGames.IsPreference.strict_iff_not_pref
#print axioms OR.StrategicGames.IsPreference.pref_iff_strict_or_indifferent
#print axioms OR.StrategicGames.IsPreference.strict_or_indifferent_or_strict
#print axioms OR.StrategicGames.RationalChoiceModel
#print axioms OR.StrategicGames.RationalChoiceModel.mk
#print axioms OR.StrategicGames.RationalChoiceModel.conseq
#print axioms OR.StrategicGames.RationalChoiceModel.pref
#print axioms OR.StrategicGames.RationalChoiceModel.isPreference
#print axioms OR.StrategicGames.claim_1_4_a
#print axioms OR.StrategicGames.argmaxOn
#print axioms OR.StrategicGames.claim_1_7_d
#print axioms OR.StrategicGames.RationalChoiceModel.optimal
#print axioms OR.StrategicGames.claim_1_4_b
#print axioms OR.StrategicGames.claim_1_4_c
#print axioms OR.StrategicGames.expectedUtility
#print axioms OR.StrategicGames.savageValue
#print axioms OR.StrategicGames.claim_1_4_d
#print axioms OR.StrategicGames.claim_1_4_d_choice
#print axioms OR.StrategicGames.CoordGe
#print axioms OR.StrategicGames.CoordGt
#print axioms OR.StrategicGames.nonnegOrthant
#print axioms OR.StrategicGames.claim_1_7_a
#print axioms OR.StrategicGames.claim_1_7_a_gt_ne_lt
#print axioms OR.StrategicGames.IncreasingFn
#print axioms OR.StrategicGames.NondecreasingFn
#print axioms OR.StrategicGames.claim_1_7_b
#print axioms OR.StrategicGames.ConcaveFn
#print axioms OR.StrategicGames.claim_1_7_c
#print axioms OR.StrategicGames.Profile
#print axioms OR.StrategicGames.OthersProfile
#print axioms OR.StrategicGames.others
#print axioms OR.StrategicGames.combine
#print axioms OR.StrategicGames.others_apply
#print axioms OR.StrategicGames.combine_self
#print axioms OR.StrategicGames.combine_of_ne
#print axioms OR.StrategicGames.others_combine
#print axioms OR.StrategicGames.combine_others
#print axioms OR.StrategicGames.others_update
#print axioms OR.StrategicGames.claim_1_7_e
#print axioms OR.StrategicGames.SeqContinuousPref
#print axioms OR.StrategicGames.claim_1_7_g
#print axioms OR.StrategicGames.seqContinuousPref_iff_continuousPreference
#print axioms OR.StrategicGames.seqContinuousPref_of_represents
#print axioms OR.StrategicGames.QuasiConcavePref
#print axioms OR.StrategicGames.StrictlyQuasiConcavePref
#print axioms OR.StrategicGames.claim_1_7_h
#print axioms OR.StrategicGames.IsPartitionOf
#print axioms OR.StrategicGames.claim_1_7_i
#print axioms OR.StrategicGames.ParetoEfficient
#print axioms OR.StrategicGames.StronglyParetoEfficient
#print axioms OR.StrategicGames.claim_1_7_k
#print axioms OR.StrategicGames.claim_1_7_k_empty
#print axioms OR.StrategicGames.claim_1_7_k_converse_false
#print axioms OR.StrategicGames.IsFinAddProb
#print axioms OR.StrategicGames.pmfProb
#print axioms OR.StrategicGames.pmfProb_isFinAddProb
#print axioms OR.StrategicGames.IsFinAddProb.eq_sum
#print axioms OR.StrategicGames.claim_1_7_l
#print axioms OR.StrategicGames.hyperfilterProb
#print axioms OR.StrategicGames.claim_1_7_l_printed_false
#print axioms OR.StrategicGames.StrategicGame
#print axioms OR.StrategicGames.StrategicGame.mk
#print axioms OR.StrategicGames.StrategicGame.pref
#print axioms OR.StrategicGames.StrategicGame.isPreference
#print axioms OR.StrategicGames.IsStrategicGameData
#print axioms OR.StrategicGames.definition_11_1
#print axioms OR.StrategicGames.IsFiniteGame
#print axioms OR.StrategicGames.claim_2_1_a
#print axioms OR.StrategicGames.StrategicGame.ofPayoff
#print axioms OR.StrategicGames.definition_11_1_example
#print axioms OR.StrategicGames.StrategicGame.IsPayoffRep
#print axioms OR.StrategicGames.claim_2_1_d
#print axioms OR.StrategicGames.StrategicGame.ofPayoff_isPayoffRep
#print axioms OR.StrategicGames.StrategicGame.isPayoffRep_iff_eq_ofPayoff
#print axioms OR.StrategicGames.PrintedPayoffRep
#print axioms OR.StrategicGames.claim_2_1_d_printed_false
#print axioms OR.StrategicGames.claim_2_1_d_corrected
#print axioms OR.StrategicGames.consequencePref
#print axioms OR.StrategicGames.claim_2_1_b
#print axioms OR.StrategicGames.StrategicGame.ofConsequences
#print axioms OR.StrategicGames.lotteryPref
#print axioms OR.StrategicGames.pmfLotteryPref
#print axioms OR.StrategicGames.claim_2_1_c
#print axioms OR.StrategicGames.figure_13_1
#print axioms OR.StrategicGames.claim_2_1_e
#print axioms OR.StrategicGames.others_eq_others_iff
#print axioms OR.StrategicGames.eq_of_others_eq_of_apply_eq
#print axioms OR.StrategicGames.combine_others_self
#print axioms OR.StrategicGames.eq_update_of_others_eq
#print axioms OR.StrategicGames.StrategicGame.IsNashEquilibrium
#print axioms OR.StrategicGames.StrategicGame.definition_14_1
#print axioms OR.StrategicGames.StrategicGame.isNashEquilibrium_iff_update
#print axioms OR.StrategicGames.StrategicGame.isNashEquilibrium_iff_not_strict
#print axioms OR.StrategicGames.StrategicGame.IsNashEquilibrium.pref_update
#print axioms OR.StrategicGames.StrategicGame.bestResponse
#print axioms OR.StrategicGames.StrategicGame.claim_2_2_a
#print axioms OR.StrategicGames.StrategicGame.mem_bestResponse_iff_update
#print axioms OR.StrategicGames.StrategicGame.claim_2_2_b
#print axioms OR.StrategicGames.StrategicGame.claim_2_2_c
#print axioms OR.StrategicGames.StrategicGame.bestResponseCorr
#print axioms OR.StrategicGames.StrategicGame.mem_bestResponseCorr
#print axioms OR.StrategicGames.StrategicGame.claim_2_4_b
#print axioms OR.StrategicGames.StrategicGame.claim_2_6_f
#print axioms OR.StrategicGames.StrategicGame.isNashEquilibrium_ofPayoff_iff
#print axioms OR.StrategicGames.StrategicGame.bestResponse_ofPayoff
#print axioms OR.StrategicGames.StrategicGame.IsPayoffRep.isNashEquilibrium_iff
#print axioms OR.StrategicGames.StrategicGame.IsPayoffRep.isNashEquilibrium_iff_of_isPayoffRep
#print axioms OR.StrategicGames.StrategicGame.ofPayoff_comp_strictMono
#print axioms OR.StrategicGames.StrategicGame.isNashEquilibrium_ofPayoff_comp
#print axioms OR.StrategicGames.StrategicGame.trueGame
#print axioms OR.StrategicGames.StrategicGame.trueGame_bestResponse_isNashEquilibrium
#print axioms OR.StrategicGames.prof2
#print axioms OR.StrategicGames.prof2_zero
#print axioms OR.StrategicGames.prof2_one
#print axioms OR.StrategicGames.eq_prof2
#print axioms OR.StrategicGames.update_prof2_zero
#print axioms OR.StrategicGames.update_prof2_one
#print axioms OR.StrategicGames.prof2Equiv
#print axioms OR.StrategicGames.StrategicGame.isNashEquilibrium_prof2_iff
#print axioms OR.StrategicGames.StrategicGame.IsStrictlyCompetitive
#print axioms OR.StrategicGames.definition_21_1
#print axioms OR.StrategicGames.StrategicGame.IsStrictlyCompetitive.strict_iff
#print axioms OR.StrategicGames.StrategicGame.isStrictlyCompetitive_iff_represents_neg
#print axioms OR.StrategicGames.StrategicGame.isStrictlyCompetitive_of_isPayoffRep
#print axioms OR.StrategicGames.isZeroSum2_iff_isZeroSum
#print axioms OR.StrategicGames.ofPayoff_isStrictlyCompetitive
#print axioms OR.StrategicGames.scaledPennies
#print axioms OR.StrategicGames.strictlyCompetitive_not_zeroSum
#print axioms OR.StrategicGames.eInf
#print axioms OR.StrategicGames.eInf_le
#print axioms OR.StrategicGames.le_eInf_iff
#print axioms OR.StrategicGames.eInf_eq_of_isLeast
#print axioms OR.StrategicGames.securityLevel₁
#print axioms OR.StrategicGames.securityLevel₂
#print axioms OR.StrategicGames.IsMaxminimizer₁
#print axioms OR.StrategicGames.IsMaxminimizer₂
#print axioms OR.StrategicGames.definition_21_2
#print axioms OR.StrategicGames.isMaxminimizer₁_of_forall_exists_le
#print axioms OR.StrategicGames.isMaxminimizer₁_iff_forall_exists_le
#print axioms OR.StrategicGames.scaledPennies_isMaxminimizer
#print axioms OR.StrategicGames.pmf_map_apply_of_injective
#print axioms OR.StrategicGames.pmf_map_apply_of_notMem_range
#print axioms OR.StrategicGames.pmfExpectation
#print axioms OR.StrategicGames.pmfExpectation_eq_expectedUtility
#print axioms OR.StrategicGames.pmfExpectation_map_of_injective
#print axioms OR.StrategicGames.pmfExpectation_const
#print axioms OR.StrategicGames.BayesianGame
#print axioms OR.StrategicGames.BayesianGame.mk
#print axioms OR.StrategicGames.BayesianGame.signal
#print axioms OR.StrategicGames.BayesianGame.prior
#print axioms OR.StrategicGames.BayesianGame.prior_pos
#print axioms OR.StrategicGames.BayesianGame.pref
#print axioms OR.StrategicGames.BayesianGame.isPreference
#print axioms OR.StrategicGames.IsBayesianGameData
#print axioms OR.StrategicGames.pmfProb_pos_iff
#print axioms OR.StrategicGames.definition_25_1
#print axioms OR.StrategicGames.BayesianGame.typeProb
#print axioms OR.StrategicGames.BayesianGame.typeProb_ne_zero
#print axioms OR.StrategicGames.BayesianGame.typeProb_ne_top
#print axioms OR.StrategicGames.BayesianGame.exists_mem_support
#print axioms OR.StrategicGames.BayesianGame.signal_surjective
#print axioms OR.StrategicGames.BayesianGame.nonempty_state
#print axioms OR.StrategicGames.BayesianGame.posterior
#print axioms OR.StrategicGames.BayesianGame.posterior_apply_of_eq
#print axioms OR.StrategicGames.BayesianGame.posterior_apply_of_ne
#print axioms OR.StrategicGames.BayesianGame.posterior_apply
#print axioms OR.StrategicGames.BayesianGame.claim_2_6_a
#print axioms OR.StrategicGames.BayesianGame.claim_2_6_b
#print axioms OR.StrategicGames.BayesianGame.pmf_map_combine_apply
#print axioms OR.StrategicGames.BayesianGame.claim_2_6_c
#print axioms OR.StrategicGames.BayesianGame.claim_2_6_c_product
#print axioms OR.StrategicGames.BayesianGame.outcome
#print axioms OR.StrategicGames.BayesianGame.lottery
#print axioms OR.StrategicGames.BayesianGame.lottery_apply
#print axioms OR.StrategicGames.BayesianGame.agentForm
#print axioms OR.StrategicGames.BayesianGame.IsNashEquilibrium
#print axioms OR.StrategicGames.BayesianGame.definition_26_1
#print axioms OR.StrategicGames.BayesianGame.claim_2_6_d
#print axioms OR.StrategicGames.BayesianGame.agentForm_isStrategicGameData
#print axioms OR.StrategicGames.BayesianGame.agentForm_not_isStrategicGameData
#print axioms OR.StrategicGames.BayesianGame.pmfExpectation_lottery
#print axioms OR.StrategicGames.BayesianGame.pmfExpectation_lottery_own
#print axioms OR.StrategicGames.BayesianGame.ofExpectedPayoff
#print axioms OR.StrategicGames.BayesianGame.isNashEquilibrium_ofExpectedPayoff_own
#print axioms OR.StrategicGames.coinGame
#print axioms OR.StrategicGames.coinGame_isNashEquilibrium_iff
#print axioms OR.StrategicGames.BayesianGame.isNashEquilibrium_iff_isBNE
#print axioms OR.StrategicGames.payoffTable
#print axioms OR.StrategicGames.payoffTable_payoff_zero
#print axioms OR.StrategicGames.payoffTable_payoff_one
#print axioms OR.StrategicGames.prof2_inj
#print axioms OR.StrategicGames.StrategicGame.strict_ofPayoff_iff
#print axioms OR.StrategicGames.pref_payoffTable_zero
#print axioms OR.StrategicGames.pref_payoffTable_one
#print axioms OR.StrategicGames.isNashEquilibrium_payoffTable_iff
#print axioms OR.StrategicGames.BoS.bach
#print axioms OR.StrategicGames.BoS.stravinsky
#print axioms OR.StrategicGames.bosU₁
#print axioms OR.StrategicGames.bosU₂
#print axioms OR.StrategicGames.bosPayoff
#print axioms OR.StrategicGames.bos
#print axioms OR.StrategicGames.example_15_3
#print axioms OR.StrategicGames.example_15_3_preferences
#print axioms OR.StrategicGames.Coord.mozart
#print axioms OR.StrategicGames.Coord.mahler
#print axioms OR.StrategicGames.coordinationU
#print axioms OR.StrategicGames.coordinationPayoff
#print axioms OR.StrategicGames.coordination
#print axioms OR.StrategicGames.example_16_1
#print axioms OR.StrategicGames.claim_2_3_b
#print axioms OR.StrategicGames.PD.dontConfess
#print axioms OR.StrategicGames.PD.confess
#print axioms OR.StrategicGames.prisonersDilemmaU₁
#print axioms OR.StrategicGames.prisonersDilemmaU₂
#print axioms OR.StrategicGames.prisonersDilemmaPayoff
#print axioms OR.StrategicGames.prisonersDilemma
#print axioms OR.StrategicGames.prisonersDilemmaYears
#print axioms OR.StrategicGames.example_16_2_story
#print axioms OR.StrategicGames.example_16_2_dominance
#print axioms OR.StrategicGames.example_16_2
#print axioms OR.StrategicGames.claim_2_3_c
#print axioms OR.StrategicGames.prisonersDilemma_pref_iff_mwg
#print axioms OR.StrategicGames.prisonersDilemma_isNashEquilibrium_iff_mwg
#print axioms OR.StrategicGames.HD.dove
#print axioms OR.StrategicGames.HD.hawk
#print axioms OR.StrategicGames.hawkDoveU₁
#print axioms OR.StrategicGames.hawkDoveU₂
#print axioms OR.StrategicGames.hawkDovePayoff
#print axioms OR.StrategicGames.hawkDove
#print axioms OR.StrategicGames.example_16_3
#print axioms OR.StrategicGames.example_16_3_ordering
#print axioms OR.StrategicGames.MP.head
#print axioms OR.StrategicGames.MP.tail
#print axioms OR.StrategicGames.matchingPenniesU₁
#print axioms OR.StrategicGames.matchingPenniesU₂
#print axioms OR.StrategicGames.matchingPenniesPayoff
#print axioms OR.StrategicGames.matchingPenniesGame
#print axioms OR.StrategicGames.matchingPenniesPayoff_apply
#print axioms OR.StrategicGames.example_17_1
#print axioms OR.StrategicGames.claim_2_3_a
#print axioms OR.StrategicGames.matchingPenniesPayoff_eq_mwg
#print axioms OR.StrategicGames.claim_2_4_a
#print axioms OR.StrategicGames.claim_2_5_j
#print axioms OR.StrategicGames.claim_2_5_m
#print axioms OR.StrategicGames.StrategicGame.IsSymmetric
#print axioms OR.StrategicGames.StrategicGame.IsSymmetricEquilibrium
#print axioms OR.StrategicGames.claim_2_4_i
#print axioms OR.StrategicGames.isSymmetric_ofPayoff_payoffTable
#print axioms OR.StrategicGames.StrategicGame.IsSymmetric.isNashEquilibrium_swap
#print axioms OR.StrategicGames.hawkDoveU₂_eq
#print axioms OR.StrategicGames.hawkDove_isSymmetric
#print axioms OR.StrategicGames.matchingPenniesGame_not_isSymmetric
#print axioms OR.StrategicGames.exercise_20_4_2_hawkDove
#print axioms OR.StrategicGames.exercise_20_4_2
#print axioms OR.StrategicGames.StrategicGame.isNashEquilibrium_ofPayoff_iff_le
#print axioms OR.StrategicGames.StrategicGame.IsWeaklyDominantAction
#print axioms OR.StrategicGames.StrategicGame.isWeaklyDominantAction_iff_update
#print axioms OR.StrategicGames.IsWinner
#print axioms OR.StrategicGames.isWinner_iff_isLeast
#print axioms OR.StrategicGames.IsWinner.unique
#print axioms OR.StrategicGames.exists_isWinner
#print axioms OR.StrategicGames.example_18_1
#print axioms OR.StrategicGames.winner
#print axioms OR.StrategicGames.isWinner_winner
#print axioms OR.StrategicGames.isWinner_iff_eq_winner
#print axioms OR.StrategicGames.isWinner_update_self_iff
#print axioms OR.StrategicGames.highestOtherBid
#print axioms OR.StrategicGames.le_highestOtherBid
#print axioms OR.StrategicGames.highestOtherBid_le_iff
#print axioms OR.StrategicGames.highestOtherBid_update_self
#print axioms OR.StrategicGames.exists_eq_highestOtherBid
#print axioms OR.StrategicGames.IsAuctionValuation
#print axioms OR.StrategicGames.isAuctionValuation_example
#print axioms OR.StrategicGames.firstPriceU
#print axioms OR.StrategicGames.secondPriceU
#print axioms OR.StrategicGames.firstPricePayoff
#print axioms OR.StrategicGames.firstPriceAuction
#print axioms OR.StrategicGames.secondPricePayoff
#print axioms OR.StrategicGames.secondPriceAuction
#print axioms OR.StrategicGames.firstPriceU_of_isWinner
#print axioms OR.StrategicGames.firstPriceU_of_not_isWinner
#print axioms OR.StrategicGames.secondPriceU_of_isWinner
#print axioms OR.StrategicGames.secondPriceU_of_not_isWinner
#print axioms OR.StrategicGames.example_18_1_firstPrice
#print axioms OR.StrategicGames.claim_2_3_d
#print axioms OR.StrategicGames.claim_2_3_e
#print axioms OR.StrategicGames.claim_2_3_e_tie
#print axioms OR.StrategicGames.firstPriceAuction_isNash_iff
#print axioms OR.StrategicGames.exercise_18_2_1_game
#print axioms OR.StrategicGames.auction_one_le_of_ne_zero
#print axioms OR.StrategicGames.auction_pos_of_ne_zero
#print axioms OR.StrategicGames.exercise_18_2_1_explicit
#print axioms OR.StrategicGames.exercise_18_2_1
#print axioms OR.StrategicGames.exercise_18_2_2
#print axioms OR.StrategicGames.exercise_18_2_example
#print axioms OR.StrategicGames.secondPriceU_update_of_isWinner
#print axioms OR.StrategicGames.secondPriceU_update_le
#print axioms OR.StrategicGames.secondPriceU_update_truthful
#print axioms OR.StrategicGames.secondPrice_isNash_iff
#print axioms OR.StrategicGames.exercise_18_3_1
#print axioms OR.StrategicGames.exercise_18_3_1_valuation
#print axioms OR.StrategicGames.exercise_18_3_1_strict
#print axioms OR.StrategicGames.exercise_18_3_1_one_bidder_indifferent
#print axioms OR.StrategicGames.exercise_18_3_1_strict_one_bidder_false
#print axioms OR.StrategicGames.exercise_18_3_2
#print axioms OR.StrategicGames.attritionU
#print axioms OR.StrategicGames.warOfAttritionPayoff
#print axioms OR.StrategicGames.warOfAttrition
#print axioms OR.StrategicGames.attritionU_of_lt
#print axioms OR.StrategicGames.attritionU_of_gt
#print axioms OR.StrategicGames.attritionU_self
#print axioms OR.StrategicGames.warOfAttritionPayoff_zero
#print axioms OR.StrategicGames.warOfAttritionPayoff_one
#print axioms OR.StrategicGames.example_18_4
#print axioms OR.StrategicGames.exercise_18_5_1
#print axioms OR.StrategicGames.attritionU_best_iff
#print axioms OR.StrategicGames.warOfAttrition_isNash_prof2_iff
#print axioms OR.StrategicGames.exercise_18_5_2_set
#print axioms OR.StrategicGames.exercise_18_5_2
#print axioms OR.StrategicGames.exercise_18_5_no_tie
#print axioms OR.StrategicGames.exercise_18_5_example
#print axioms OR.StrategicGames.IsCitizenCDF
#print axioms OR.StrategicGames.IsCitizenCDF.mk
#print axioms OR.StrategicGames.IsCitizenCDF.continuous
#print axioms OR.StrategicGames.IsCitizenCDF.monotone
#print axioms OR.StrategicGames.IsCitizenCDF.strictMonoOn
#print axioms OR.StrategicGames.IsCitizenCDF.map_zero
#print axioms OR.StrategicGames.IsCitizenCDF.map_one
#print axioms OR.StrategicGames.isCitizenCDF_uniform
#print axioms OR.StrategicGames.isCitizenCDF_of_density
#print axioms OR.StrategicGames.citizenStieltjes
#print axioms OR.StrategicGames.citizenStieltjes_coe
#print axioms OR.StrategicGames.citizenMeasure
#print axioms OR.StrategicGames.citizenMeasure_Ioo
#print axioms OR.StrategicGames.citizenMeasure_Icc
#print axioms OR.StrategicGames.citizenMeasure_Icc_zero_one
#print axioms OR.StrategicGames.abs_sub_lt_abs_sub_iff_of_lt
#print axioms OR.StrategicGames.abs_sub_lt_abs_sub_iff_of_gt
#print axioms OR.StrategicGames.locRegion
#print axioms OR.StrategicGames.locLo
#print axioms OR.StrategicGames.locHi
#print axioms OR.StrategicGames.zero_le_locLo
#print axioms OR.StrategicGames.mid_le_locLo
#print axioms OR.StrategicGames.locLo_le
#print axioms OR.StrategicGames.locHi_le_one
#print axioms OR.StrategicGames.locHi_le_mid
#print axioms OR.StrategicGames.le_locHi
#print axioms OR.StrategicGames.locLo_eq_zero
#print axioms OR.StrategicGames.locLo_eq_mid
#print axioms OR.StrategicGames.locHi_eq_one
#print axioms OR.StrategicGames.locHi_eq_mid
#print axioms OR.StrategicGames.locLo_le_locLo
#print axioms OR.StrategicGames.locHi_le_locHi
#print axioms OR.StrategicGames.locLo_le_locLo_of_subset
#print axioms OR.StrategicGames.locHi_le_locHi_of_near
#print axioms OR.StrategicGames.locLo_le_locHi
#print axioms OR.StrategicGames.Ioo_subset_locRegion
#print axioms OR.StrategicGames.locRegion_subset_Icc
#print axioms OR.StrategicGames.citizenMeasure_locRegion
#print axioms OR.StrategicGames.citizenMeasure_locRegion_toReal
#print axioms OR.StrategicGames.LocAction
#print axioms OR.StrategicGames.locPos
#print axioms OR.StrategicGames.mem_locPos
#print axioms OR.StrategicGames.mem_locPos_of
#print axioms OR.StrategicGames.mem_Icc_of_mem_locPos
#print axioms OR.StrategicGames.locCount
#print axioms OR.StrategicGames.locCount_pos
#print axioms OR.StrategicGames.locVotes
#print axioms OR.StrategicGames.locVotes_of_eq_none
#print axioms OR.StrategicGames.locVotes_of_eq_some
#print axioms OR.StrategicGames.locVotes_congr
#print axioms OR.StrategicGames.IsLocWinner
#print axioms OR.StrategicGames.IsLocUniqueWinner
#print axioms OR.StrategicGames.locRank
#print axioms OR.StrategicGames.locRank_of_eq_none
#print axioms OR.StrategicGames.locRank_of_isLocUniqueWinner
#print axioms OR.StrategicGames.locRank_of_tie
#print axioms OR.StrategicGames.locRank_of_lose
#print axioms OR.StrategicGames.locRank_le_two
#print axioms OR.StrategicGames.locRank_eq_three
#print axioms OR.StrategicGames.locRank_eq_two
#print axioms OR.StrategicGames.locRank_eq_zero
#print axioms OR.StrategicGames.locationGame
#print axioms OR.StrategicGames.exercise_19_1_1
#print axioms OR.StrategicGames.locationGame_isNash_iff
#print axioms OR.StrategicGames.isLocWinner_of_isNash
#print axioms OR.StrategicGames.locVotes_eq_of_isNash
#print axioms OR.StrategicGames.not_isNash_of_forall_none
#print axioms OR.StrategicGames.not_isNash_of_common
#print axioms OR.StrategicGames.mem_locPos_update_allAt
#print axioms OR.StrategicGames.locCount_update_allAt_self
#print axioms OR.StrategicGames.locCount_update_allAt_other
#print axioms OR.StrategicGames.locVotes_update_allAt_left
#print axioms OR.StrategicGames.locVotes_update_allAt_right
#print axioms OR.StrategicGames.not_isNash_allAt_of_lt
#print axioms OR.StrategicGames.not_isNash_allAt_of_gt
#print axioms OR.StrategicGames.not_isNash_leftmost
#print axioms OR.StrategicGames.not_isNash_rightmost
#print axioms OR.StrategicGames.not_isNash_of_two_positions
#print axioms OR.StrategicGames.example_18_6
#print axioms OR.StrategicGames.exists_citizenMedian
#print axioms OR.StrategicGames.citizenMedian_unique
#print axioms OR.StrategicGames.exercise_19_1_2
#print axioms OR.StrategicGames.exercise_19_1_2_set
#print axioms OR.StrategicGames.exercise_19_1_3
#print axioms OR.StrategicGames.exercise_19_1_3_set
#print axioms OR.StrategicGames.exercise_19_1_uniform
#print axioms OR.StrategicGames.SeqClosedGraph
#print axioms OR.StrategicGames.seqClosedGraph_iff
#print axioms OR.StrategicGames.seqClosedGraph_singleton
#print axioms OR.StrategicGames.lemma_20_1_normed
#print axioms OR.StrategicGames.lemma_20_1
#print axioms OR.StrategicGames.lemma_20_1_printed_false
#print axioms OR.StrategicGames.lemma_20_1_instance
#print axioms OR.StrategicGames.exercise_20_2_i
#print axioms OR.StrategicGames.exercise_20_2_ii
#print axioms OR.StrategicGames.exercise_20_2_iii_corr
#print axioms OR.StrategicGames.exercise_20_2_iii
#print axioms OR.StrategicGames.exercise_20_2_iv_corr
#print axioms OR.StrategicGames.exercise_20_2_iv
#print axioms OR.StrategicGames.profileVal
#print axioms OR.StrategicGames.profileMk
#print axioms OR.StrategicGames.profileVal_profileMk
#print axioms OR.StrategicGames.profileVal_mem
#print axioms OR.StrategicGames.profileVal_injective
#print axioms OR.StrategicGames.continuous_profileVal
#print axioms OR.StrategicGames.profileVal_update
#print axioms OR.StrategicGames.tendsto_profile_iff
#print axioms OR.StrategicGames.StrategicGame.IsQuasiConcaveOn
#print axioms OR.StrategicGames.claim_2_4_c
#print axioms OR.StrategicGames.StrategicGame.isQuasiConcaveOn_iff_update
#print axioms OR.StrategicGames.StrategicGame.SatisfiesProp203
#print axioms OR.StrategicGames.claim_2_4_d
#print axioms OR.StrategicGames.claim_2_4_e
#print axioms OR.StrategicGames.bestResponse_seqClosed
#print axioms OR.StrategicGames.claim_2_4_f
#print axioms OR.StrategicGames.proposition_20_3
#print axioms OR.StrategicGames.proposition_20_3_euclidean
#print axioms OR.StrategicGames.satisfiesProp203_ofPayoff
#print axioms OR.StrategicGames.proposition_20_3_payoff
#print axioms OR.StrategicGames.proposition_20_3_payoff_of_pref
#print axioms OR.StrategicGames.claim_2_4_g
#print axioms OR.StrategicGames.claim_2_4_h
#print axioms OR.StrategicGames.pointGame
#print axioms OR.StrategicGames.claim_2_4_h_printed_false
#print axioms OR.StrategicGames.exercise_20_4
#print axioms OR.StrategicGames.quadU
#print axioms OR.StrategicGames.quadGame
#print axioms OR.StrategicGames.quadGame_satisfiesProp203
#print axioms OR.StrategicGames.quadGame_isSymmetric
#print axioms OR.StrategicGames.zeroIcc
#print axioms OR.StrategicGames.quadGame_isSymmetricEquilibrium_zero
#print axioms OR.StrategicGames.exercise_20_4_instance
#print axioms OR.StrategicGames.game2
#print axioms OR.StrategicGames.game2_payoff_zero
#print axioms OR.StrategicGames.game2_payoff_one
#print axioms OR.StrategicGames.isNashEquilibrium_game2_iff
#print axioms OR.StrategicGames.eSup
#print axioms OR.StrategicGames.le_eSup
#print axioms OR.StrategicGames.eSup_le_iff
#print axioms OR.StrategicGames.eSup_eq_of_isGreatest
#print axioms OR.StrategicGames.ereal_neg_iSup
#print axioms OR.StrategicGames.ereal_neg_iInf
#print axioms OR.StrategicGames.claim_2_5_f
#print axioms OR.StrategicGames.ceilingLevel₁
#print axioms OR.StrategicGames.IsMinmaximizer₁
#print axioms OR.StrategicGames.securityLevel₂_eq_neg_ceilingLevel₁
#print axioms OR.StrategicGames.lemma_22_1
#print axioms OR.StrategicGames.lemma_22_1_attained
#print axioms OR.StrategicGames.isNashEquilibrium_zeroSum_iff
#print axioms OR.StrategicGames.proposition_22_2_b
#print axioms OR.StrategicGames.proposition_22_2_b_payoffs
#print axioms OR.StrategicGames.proposition_22_2_a
#print axioms OR.StrategicGames.proposition_22_2_c
#print axioms OR.StrategicGames.zeroSumOf
#print axioms OR.StrategicGames.isZeroSum2_zeroSumOf
#print axioms OR.StrategicGames.claim_2_5_a
#print axioms OR.StrategicGames.claim_2_5_a_instance
#print axioms OR.StrategicGames.claim_2_5_d
#print axioms OR.StrategicGames.isMaxminimizer₂_iff_forall_exists_le
#print axioms OR.StrategicGames.claim_2_5_e
#print axioms OR.StrategicGames.claim_2_5_e_strictMono
#print axioms OR.StrategicGames.claim_2_5_e_wlog
#print axioms OR.StrategicGames.jumpAtZero
#print axioms OR.StrategicGames.unattainedPayoff
#print axioms OR.StrategicGames.claim_2_5_e_needs_attainment
#print axioms OR.StrategicGames.claim_2_5_c
#print axioms OR.StrategicGames.claim_2_5_g
#print axioms OR.StrategicGames.claim_2_5_h
#print axioms OR.StrategicGames.claim_2_5_i
#print axioms OR.StrategicGames.claim_2_5_i_real
#print axioms OR.StrategicGames.IsValue
#print axioms OR.StrategicGames.claim_2_5_k
#print axioms OR.StrategicGames.claim_2_5_k_eqm
#print axioms OR.StrategicGames.claim_2_5_l
#print axioms OR.StrategicGames.proposition_22_2_a_pref
#print axioms OR.StrategicGames.proposition_22_2_b_pref
#print axioms OR.StrategicGames.proposition_22_2_c_pref
#print axioms OR.StrategicGames.saddleU₁
#print axioms OR.StrategicGames.saddlePayoff
#print axioms OR.StrategicGames.saddleU₁'
#print axioms OR.StrategicGames.saddlePayoff'
#print axioms OR.StrategicGames.saddlePayoff_instance
#print axioms OR.StrategicGames.saddlePayoff_pref_instance
#print axioms OR.StrategicGames.exercise_24_1_a
#print axioms OR.StrategicGames.exercise_24_1_a_pref
#print axioms OR.StrategicGames.exercise_24_1_a_instance
#print axioms OR.StrategicGames.restrict₁
#print axioms OR.StrategicGames.exercise_24_1_b
#print axioms OR.StrategicGames.exercise_24_1_b_remove
#print axioms OR.StrategicGames.exercise_24_1_b_instance
#print axioms OR.StrategicGames.matchU₂
#print axioms OR.StrategicGames.raiseU₁
#print axioms OR.StrategicGames.raiseU₁'
#print axioms OR.StrategicGames.exercise_24_1_c_a
#print axioms OR.StrategicGames.commitU₁
#print axioms OR.StrategicGames.exercise_24_1_c_b
#print axioms OR.StrategicGames.mixedExt
#print axioms OR.StrategicGames.isMixedNash_iff_mixedExt
#print axioms OR.StrategicGames.isZeroSum2_mixedExt
#print axioms OR.StrategicGames.claim_2_5_h_mixed
#print axioms OR.StrategicGames.proposition_22_2_b_mixed
#print axioms OR.StrategicGames.BayesianGame.lottery_map_snd
#print axioms OR.StrategicGames.claim_2_6_e
#print axioms OR.StrategicGames.claim_2_6_e_instance
#print axioms OR.StrategicGames.BayesianGame.sum_posterior_mul
#print axioms OR.StrategicGames.BayesianGame.typeProb_toReal_pos
#print axioms OR.StrategicGames.BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff
#print axioms OR.StrategicGames.BayesianGame.agentForm_pref_ofExpectedPayoff_iff
#print axioms OR.StrategicGames.BayesianGame.pmfExpectation_lottery_fintype
#print axioms OR.StrategicGames.iidPrior
#print axioms OR.StrategicGames.iidPrior_apply
#print axioms OR.StrategicGames.iidPrior_pos
#print axioms OR.StrategicGames.secondPriceBayes
#print axioms OR.StrategicGames.example_27_1_weaklyDominant
#print axioms OR.StrategicGames.example_27_1
#print axioms OR.StrategicGames.example_27_1_instance
#print axioms OR.StrategicGames.bosSignal
#print axioms OR.StrategicGames.bosTypePayoff
#print axioms OR.StrategicGames.bosBayes
#print axioms OR.StrategicGames.bosState
#print axioms OR.StrategicGames.bosBelief
#print axioms OR.StrategicGames.bosBelief_nonneg
#print axioms OR.StrategicGames.bosBelief_compl
#print axioms OR.StrategicGames.bosBelief_le_one
#print axioms OR.StrategicGames.bosBayes_signal
#print axioms OR.StrategicGames.bosBayes_expectedPayoff
#print axioms OR.StrategicGames.bosBayes_isNashEquilibrium_iff
#print axioms OR.StrategicGames.exercise_27_2_a
#print axioms OR.StrategicGames.bosSignal_bosState
#print axioms OR.StrategicGames.bosUniform_pos
#print axioms OR.StrategicGames.bosBelief_uniform
#print axioms OR.StrategicGames.exercise_27_2_b
#print axioms OR.StrategicGames.pmf_sum_toReal
#print axioms OR.StrategicGames.sum_ite_fst_eq
#print axioms OR.StrategicGames.sum_ite_snd_eq
#print axioms OR.StrategicGames.exchangeSignal
#print axioms OR.StrategicGames.exchangePrior
#print axioms OR.StrategicGames.exchangePrior_apply
#print axioms OR.StrategicGames.exchangePrior_pos
#print axioms OR.StrategicGames.exchangeGame
#print axioms OR.StrategicGames.exchangeGain
#print axioms OR.StrategicGames.exchangeGame_sum
#print axioms OR.StrategicGames.exchangeGame_isNashEquilibrium_iff
#print axioms OR.StrategicGames.exercise_28_1_b
#print axioms OR.StrategicGames.exercise_28_1_b_exchange
#print axioms OR.StrategicGames.exercise_28_1_b_attained
#print axioms OR.StrategicGames.exercise_28_1_weak_reading_false
#print axioms OR.StrategicGames.exercise_28_1_instance
#print axioms OR.StrategicGames.moreInfoType
#print axioms OR.StrategicGames.moreInfoSignal
#print axioms OR.StrategicGames.moreInfoF
#print axioms OR.StrategicGames.moreInfoU
#print axioms OR.StrategicGames.moreInfo_pos
#print axioms OR.StrategicGames.moreInfoGame
#print axioms OR.StrategicGames.moreInfoGame_isNashEquilibrium_iff
#print axioms OR.StrategicGames.moreInfoGame_existsUnique
#print axioms OR.StrategicGames.moreInfoGame_payoff
#print axioms OR.StrategicGames.moreInfoComplete
#print axioms OR.StrategicGames.moreInfoComplete_isNashEquilibrium_iff
#print axioms OR.StrategicGames.moreInfoComplete_payoff
#print axioms OR.StrategicGames.exercise_28_2
#print axioms OR.StrategicGames.BayesianGame.Knows
#print axioms OR.StrategicGames.knowSignal
#print axioms OR.StrategicGames.claim_2_6_h
#print axioms OR.StrategicGames.pmfExpectation_pure
#print axioms OR.StrategicGames.knowSignal_pos
#print axioms OR.StrategicGames.knowGame
#print axioms OR.StrategicGames.claim_2_6_h_instance
