import ORCore.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Combination
import ChoiceUnderUncertainty.MixtureRepresentation
import MWGChoiceUnderUncertainty.ExpectedUtilityTheorem
import MWGChoiceUnderUncertainty.MoreRiskAverse
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Order.IntermediateValue
import MWGWelfareBargaining.NashSolution
import Mathlib.Analysis.Convex.Topology
import MWGWelfareBargaining.KSCharacterization
import ORBargainingGames.Breakdown
import ORImplementation.Basic
import ORPerfectInformation.SubgamePerfect
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Bargaining problems and the definition of the Nash solution (O&R, §15.1–15.2.1, pp. 299–302)

**Representation.** O&R's bargaining problem `⟨X, D, ≿₁, ≿₂⟩` (Definition 300.1) has preference
relations on the set `L(X)` of all lotteries over `X` satisfying the von Neumann–Morgenstern
assumptions. Here (proposal decision 8) the continuous vNM utilities `uᵢ : X → ℝ` are taken as
data, and the preferences are the expected-utility relations they induce. The chapter only ever
compares two-point lotteries `p · x ⊕ (1 − p) · y` (`Lottery2`, `mix`, `sure`), so the relations
`P.Pref i` are defined on those. Two problems with the same agreements, disagreement outcome and
preferences are identified by `SamePrefs`; for bargaining problems this is exactly "the utilities
differ by positive affine transformations" (`samePrefs_iff_affine`, the uniqueness half of the
vNM theorem, proved here on two-point lotteries).

* Definition 300.1: `BargainingProblem` (utility form of the bullets) and `IsBargainingData`
  (the bullets in the book's preference language); `definition_300_1` says they agree.
* Claims of §15.1: the problem as an NTU coalitional game of project 13 with
  `V({1,2}) = X`, `V({i}) = {D}` (`claim_15_1_a`, and its core = weakly Pareto efficient
  agreements, `toNTU_core`); `claim_15_1_b` (the vNM representation theorem on `L(X)`, for the
  simple lotteries, with a continuous `U`, from Kreps's mixture-space theorem; also
  `claim_15_1_b_iff`, `claim_15_1_b_lottery2`); every finite lottery is equivalent to an
  agreement (`claim_15_1_c`); best agreements are strongly Pareto efficient (`claim_15_1_d`);
  normalisation `d = (0, 0)` (`claim_15_1_e`); `U` compact, convex, with a point above `d`
  (`claim_15_1_f`); different problems with the same `⟨U, d⟩` (`claim_15_1_g`).
* Definition 301.1: `BargainingSolution`, `IsBargainingSolution` (it may depend only on the
  preferences), `definition_301_1`, the affine form `isBargainingSolution_iff_affine`, and the
  instance `disagreementSolution`.
* Definition 301.2: the predicate `IsNashSolution` ((301.3)), `definition_301_2` (utility form),
  `isNashSolution_congr` (it depends only on the preferences), `IsNashBargainingSolution`; the
  objection/counterobjection form `claim_15_2_a`. Existence and uniqueness (which the definition
  presupposes) are Proposition 302.1(b), in a later module.
* The concrete problem `trianglePie` (`X = {v ≥ 0, v₀ + v₁ ≤ 1}`, `D = 0`, `uᵢ(v) = vᵢ`), with
  `trianglePie_isNashSolution` (the agreement `(1/2, 1/2)` satisfies (301.3)).

**API for later modules.** Players are `Fin 2`. For `P : BargainingProblem X`: `P.D`, `P.u i`,
`P.compact`, `P.continuous i`, `P.disagree_le`, `P.exists_gt`, `P.convex`, `P.nonredundant`,
`P.best`, `P.best_other`; lotteries `mix p x y`, `sure x`, `P.pD p x` (= `p · x`), with
`eu_mix`, `eu_sure`, `P.eu_pD`; preferences `P.Pref`, `P.Strict`, `P.Indiff` with `P.pref_iff`,
`P.strict_iff`, `P.indiff_iff`; best agreements `P.B i` (`P.u_le_B`, `P.eq_B_of_best`,
`P.u_B_other`); utility vectors `P.uvec`, `P.U`, `P.d` (`P.convex_U`, `P.isCompact_U`);
`P.IsStronglyEfficient`; rescaling `P.affine a b ha`, `P.normalize` (`P.normalize_u_D`),
`samePrefs_affine`, `samePrefs_iff_affine`, `BargainingProblem.ext_of`; players swapped
`P.swap` (the problem `⟨X, D, ≿₂, ≿₁⟩`, `P.swap_u`); `IsNashSolution`, `definition_301_2`,
`isNashSolution_congr`, `IsNashBargainingSolution` (instance due from Proposition 302.1(b)).
-/

namespace OR.NashSolution

universe u

/-! ### Two-point lotteries (O&R, p. 300) -/

/-- **Notation** (O&R, p. 300). A two-point lottery `p · x ⊕ (1 − p) · y`: the prize `first`
with probability `prob` and the prize `second` with probability `1 − prob`. (A description of a
lottery; only expected utilities of lotteries are ever used.) -/
structure Lottery2 (X : Type u) where
  /-- The probability `p` of the first prize. -/
  prob : unitInterval
  /-- The first prize. -/
  first : X
  /-- The second prize. -/
  second : X

variable {X : Type u}

/-- **Notation** (O&R, p. 300). The lottery `p · x ⊕ (1 − p) · y`. -/
def mix (p : unitInterval) (x y : X) : Lottery2 X :=
  ⟨p, x, y⟩

/-- The degenerate lottery giving the agreement `x` for sure (O&R identify it with `x`). -/
def sure (x : X) : Lottery2 X :=
  ⟨1, x, x⟩

/-- The expected utility of a two-point lottery under the vNM utility `v`. -/
def Lottery2.eu (v : X → ℝ) (L : Lottery2 X) : ℝ :=
  (L.prob : ℝ) * v L.first + (1 - (L.prob : ℝ)) * v L.second

theorem eu_mix (v : X → ℝ) (p : unitInterval) (x y : X) :
    (mix p x y).eu v = p * v x + (1 - p) * v y :=
  rfl

theorem eu_sure (v : X → ℝ) (x : X) : (sure x).eu v = v x := by
  simp [sure, Lottery2.eu]

/-- The expected utility of a positive affine transformation of `v`. -/
theorem eu_affine (v : X → ℝ) (a b : ℝ) (L : Lottery2 X) :
    L.eu (fun x => a * v x + b) = a * L.eu v + b := by
  simp only [Lottery2.eu]
  ring

/-- The preference relation on two-point lotteries represented by the expected utility of `v`:
`EUPref v L M` is `L ≿ M`. -/
def EUPref (v : X → ℝ) (L M : Lottery2 X) : Prop :=
  M.eu v ≤ L.eu v

/-- Strict preference `L ≻ M` of `EUPref v`. -/
def EUStrict (v : X → ℝ) (L M : Lottery2 X) : Prop :=
  EUPref v L M ∧ ¬ EUPref v M L

/-- Indifference `L ∼ M` of `EUPref v`. -/
def EUIndiff (v : X → ℝ) (L M : Lottery2 X) : Prop :=
  EUPref v L M ∧ EUPref v M L

theorem euStrict_iff (v : X → ℝ) (L M : Lottery2 X) : EUStrict v L M ↔ M.eu v < L.eu v := by
  simp only [EUStrict, EUPref, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem euIndiff_iff (v : X → ℝ) (L M : Lottery2 X) : EUIndiff v L M ↔ L.eu v = M.eu v := by
  simp only [EUIndiff, EUPref]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- The expected-utility relation is complete. -/
theorem euPref_total (v : X → ℝ) (L M : Lottery2 X) : EUPref v L M ∨ EUPref v M L :=
  le_total _ _

/-- The expected-utility relation is transitive. -/
theorem euPref_trans (v : X → ℝ) (L M N : Lottery2 X) :
    EUPref v L M → EUPref v M N → EUPref v L N :=
  fun h1 h2 => h2.trans h1

/-! ### Definition 300.1: bargaining problems -/

/-- **Definition 300.1** (O&R, p. 300), in the book's language: `X` is compact, `D ∈ X`, and the
relations `≿ᵢ` (expected utility of the continuous `uᵢ`) satisfy: `x ≿ᵢ D` for all `x` and some
`x` has `x ≻ᵢ D` for both players; (convexity) every `p · x ⊕ (1 − p) · y` is indifferent for
both players to some agreement; (non-redundancy) no `x' ≠ x` with `x ∼ᵢ x'` for both; (unique
best agreements) a unique `Bᵢ` with `Bᵢ ≿ᵢ x` for all `x`; and `Bᵢ ∼ⱼ D` for `j ≠ i`. -/
def IsBargainingData [TopologicalSpace X] (D : X) (u : Fin 2 → X → ℝ) : Prop :=
  CompactSpace X ∧ (∀ i, Continuous (u i)) ∧
    ((∀ i x, EUPref (u i) (sure x) (sure D)) ∧ ∃ x, ∀ i, EUStrict (u i) (sure x) (sure D)) ∧
    (∀ x y : X, ∀ p : unitInterval, ∃ z, ∀ i, EUIndiff (u i) (sure z) (mix p x y)) ∧
    (∀ x x' : X, (∀ i, EUIndiff (u i) (sure x) (sure x')) → x' = x) ∧
    (∀ i, ∃! b : X, ∀ x, EUPref (u i) (sure b) (sure x)) ∧
    ∀ i j : Fin 2, j ≠ i → ∀ b : X, (∀ x, EUPref (u i) (sure b) (sure x)) →
      EUIndiff (u j) (sure b) (sure D)

/-- **Definition 300.1** (O&R, p. 300). A bargaining problem `⟨X, D, ≿₁, ≿₂⟩`, with the
preferences given by continuous vNM utilities `u i` (players `0, 1` for O&R's `1, 2`); the
bullets of the definition in utility form (`definition_300_1`). -/
structure BargainingProblem (X : Type u) [TopologicalSpace X] where
  /-- The disagreement outcome `D ∈ X`. -/
  D : X
  /-- The vNM utilities `uᵢ : X → ℝ`. -/
  u : Fin 2 → X → ℝ
  /-- `X` is compact. -/
  compact : CompactSpace X
  /-- The utilities are continuous. -/
  continuous : ∀ i, Continuous (u i)
  /-- `x ≿ᵢ D` for all `x`. -/
  disagree_le : ∀ i x, u i D ≤ u i x
  /-- Some agreement is strictly better than `D` for both players. -/
  exists_gt : ∃ x, ∀ i, u i D < u i x
  /-- Convexity. -/
  convex : ∀ x y : X, ∀ p : unitInterval, ∃ z, ∀ i, u i z = p * u i x + (1 - p) * u i y
  /-- Non-redundancy. -/
  nonredundant : ∀ x x' : X, (∀ i, u i x = u i x') → x' = x
  /-- Unique best agreements. -/
  best : ∀ i, ∃! b : X, ∀ x, u i x ≤ u i b
  /-- `Bᵢ ∼ⱼ D` for `j ≠ i`. -/
  best_other : ∀ i j : Fin 2, j ≠ i → ∀ b : X, (∀ x, u i x ≤ u i b) → u j b = u j D

/-- **Definition 300.1** (O&R, p. 300), name of the book item: the bullets in the book's
preference language hold exactly for the data of bargaining problems. -/
theorem definition_300_1 [TopologicalSpace X] (D : X) (u : Fin 2 → X → ℝ) :
    IsBargainingData D u ↔ ∃ P : BargainingProblem X, P.D = D ∧ P.u = u := by
  simp only [IsBargainingData, EUPref, euStrict_iff, euIndiff_iff, eu_sure, eu_mix]
  constructor
  · rintro ⟨hc, hcont, ⟨hD, hx⟩, hconv, hred, hbest, hoth⟩
    exact ⟨⟨D, u, hc, hcont, hD, hx, hconv, hred, hbest, hoth⟩, rfl, rfl⟩
  · rintro ⟨P, rfl, rfl⟩
    exact ⟨P.compact, P.continuous, ⟨P.disagree_le, P.exists_gt⟩, P.convex, P.nonredundant,
      P.best, P.best_other⟩

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Two bargaining problems with the same disagreement outcome and utilities are equal. -/
theorem ext_of {P Q : BargainingProblem X} (h1 : P.D = Q.D) (h2 : P.u = Q.u) : P = Q := by
  cases P
  cases Q
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

/-- Player `i`'s preference relation `≿ᵢ` on two-point lotteries. -/
def Pref (i : Fin 2) (L M : Lottery2 X) : Prop :=
  EUPref (P.u i) L M

/-- Player `i`'s strict preference `≻ᵢ`. -/
def Strict (i : Fin 2) (L M : Lottery2 X) : Prop :=
  P.Pref i L M ∧ ¬ P.Pref i M L

/-- Player `i`'s indifference `∼ᵢ`. -/
def Indiff (i : Fin 2) (L M : Lottery2 X) : Prop :=
  P.Pref i L M ∧ P.Pref i M L

/-- **Notation** (O&R, p. 300). The lottery `p · x = p · x ⊕ (1 − p) · D`. -/
def pD (p : unitInterval) (x : X) : Lottery2 X :=
  mix p x P.D

theorem pref_iff (i : Fin 2) (L M : Lottery2 X) : P.Pref i L M ↔ M.eu (P.u i) ≤ L.eu (P.u i) :=
  Iff.rfl

theorem strict_iff (i : Fin 2) (L M : Lottery2 X) :
    P.Strict i L M ↔ M.eu (P.u i) < L.eu (P.u i) :=
  euStrict_iff _ _ _

theorem indiff_iff (i : Fin 2) (L M : Lottery2 X) :
    P.Indiff i L M ↔ L.eu (P.u i) = M.eu (P.u i) :=
  euIndiff_iff _ _ _

theorem eu_pD (i : Fin 2) (p : unitInterval) (x : X) :
    (P.pD p x).eu (P.u i) = p * P.u i x + (1 - p) * P.u i P.D :=
  rfl

/-! #### Best agreements -/

/-- Player `i`'s best agreement `Bᵢ`. -/
noncomputable def B (i : Fin 2) : X :=
  (P.best i).exists.choose

theorem u_le_B (i : Fin 2) (x : X) : P.u i x ≤ P.u i (P.B i) :=
  (P.best i).exists.choose_spec x

theorem eq_B_of_best {i : Fin 2} {b : X} (hb : ∀ x, P.u i x ≤ P.u i b) : b = P.B i :=
  (P.best i).unique hb (P.u_le_B i)

theorem u_B_other {i j : Fin 2} (h : j ≠ i) : P.u j (P.B i) = P.u j P.D :=
  P.best_other i j h _ (P.u_le_B i)

/-- Strong Pareto efficiency (O&R, p. 300): no agreement is at least as good for both players
and better for one. -/
def IsStronglyEfficient (x : X) : Prop :=
  ¬ ∃ y, (∀ k, P.u k x ≤ P.u k y) ∧ ∃ k, P.u k x < P.u k y

/-- **Claim** (O&R, §15.1, p. 300). Unique best agreements imply that each best agreement `Bᵢ`
is strongly Pareto efficient. -/
theorem claim_15_1_d (i : Fin 2) : P.IsStronglyEfficient (P.B i) := by
  rintro ⟨y, hle, k, hk⟩
  have hy : y = P.B i := P.eq_B_of_best fun x => (P.u_le_B i x).trans (hle i)
  rw [hy] at hk
  exact lt_irrefl _ hk

/-! #### Utility possibility set -/

/-- The utility pair `(u₁(x), u₂(x))`. -/
def uvec (x : X) : Fin 2 → ℝ :=
  fun i => P.u i x

/-- O&R's `U = {(u₁(x), u₂(x)) : x ∈ X}` (p. 301). -/
def U : Set (Fin 2 → ℝ) :=
  Set.range P.uvec

/-- O&R's `d = (u₁(D), u₂(D))` (p. 301). -/
def d : Fin 2 → ℝ :=
  P.uvec P.D

theorem convex_U : Convex ℝ P.U := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  obtain ⟨z, hz⟩ := P.convex x y ⟨a, ha, by linarith⟩
  refine ⟨z, funext fun i => ?_⟩
  simp only [uvec, hz i, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hab]
  ring

theorem isCompact_U : IsCompact P.U := by
  have := P.compact
  exact isCompact_range (continuous_pi fun i => P.continuous i)

/-- **Claim** (O&R, §15.1, p. 301). `U` is compact and convex and contains a point `y` with
`yᵢ > dᵢ` for `i = 1, 2`. -/
theorem claim_15_1_f : IsCompact P.U ∧ Convex ℝ P.U ∧ ∃ y ∈ P.U, ∀ i, P.d i < y i := by
  obtain ⟨x, hx⟩ := P.exists_gt
  exact ⟨P.isCompact_U, P.convex_U, P.uvec x, ⟨x, rfl⟩, hx⟩

/-- **Claim** (O&R, §15.1, p. 300). By convexity every lottery is equivalent for both players
to some agreement: for a finite-support lottery with weights `w k` on the agreements `x k`
there is an agreement `z` with `uᵢ(z) = ∑ₖ w k · uᵢ(x k)` for `i = 1, 2`. -/
theorem claim_15_1_c {ι : Type*} (t : Finset ι) (w : ι → ℝ) (x : ι → X)
    (hw : ∀ k ∈ t, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k = 1) :
    ∃ z, ∀ i, P.u i z = ∑ k ∈ t, w k * P.u i (x k) := by
  obtain ⟨z, hz⟩ := P.convex_U.sum_mem hw hw1 (fun k _ => ⟨x k, rfl⟩)
  refine ⟨z, fun i => ?_⟩
  have := congrFun hz i
  simpa [uvec, Finset.sum_apply] using this

/-! #### Rescaling the utilities -/

/-- The problem with utilities `a i * uᵢ + b i` (`a i > 0`): the same preferences
(`samePrefs_affine`). -/
def affine (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) : BargainingProblem X where
  D := P.D
  u i x := a i * P.u i x + b i
  compact := P.compact
  continuous i := ((P.continuous i).const_mul (a i)).add continuous_const
  disagree_le i x := by
    have := P.disagree_le i x
    have := ha i
    nlinarith
  exists_gt := by
    obtain ⟨x, hx⟩ := P.exists_gt
    refine ⟨x, fun i => ?_⟩
    have := hx i
    have := ha i
    nlinarith
  convex x y p := by
    obtain ⟨z, hz⟩ := P.convex x y p
    exact ⟨z, fun i => by rw [hz i]; ring⟩
  nonredundant x x' h := P.nonredundant x x' fun i => by
    have := h i
    have := ha i
    have h2 : a i * (P.u i x - P.u i x') = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  best i := by
    obtain ⟨c0, hc0, hu⟩ := P.best i
    have key : ∀ c, (∀ x, a i * P.u i x + b i ≤ a i * P.u i c + b i) ↔ ∀ x, P.u i x ≤ P.u i c :=
      fun c => forall_congr' fun x => by
        rw [add_le_add_iff_right, mul_le_mul_iff_of_pos_left (ha i)]
    exact ⟨c0, (key c0).2 hc0, fun c hc => hu c ((key c).1 hc)⟩
  best_other i j hji c hc := by
    have hc' : ∀ x, P.u i x ≤ P.u i c := fun x => by
      have := hc x
      have := ha i
      have h2 : 0 ≤ a i * (P.u i c - P.u i x) := by linarith
      have := (mul_nonneg_iff_of_pos_left (ha i)).1 h2
      linarith
    simp only [P.best_other i j hji c hc']

theorem affine_u (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) (i : Fin 2) (x : X) :
    (P.affine a b ha).u i x = a i * P.u i x + b i :=
  rfl

/-- The normalisation `uᵢ(D) = 0` (O&R, p. 301). -/
def normalize : BargainingProblem X :=
  P.affine (fun _ => 1) (fun i => - P.u i P.D) fun _ => one_pos

theorem normalize_u (i : Fin 2) (x : X) : P.normalize.u i x = P.u i x - P.u i P.D := by
  simp only [normalize, affine_u]
  ring

theorem normalize_u_D (i : Fin 2) : P.normalize.u i P.normalize.D = 0 := by
  simp only [normalize, affine]
  ring

/-- The problem `⟨X, D, ≿₂, ≿₁⟩` with the players' roles exchanged. -/
def swap : BargainingProblem X where
  D := P.D
  u i := P.u i.rev
  compact := P.compact
  continuous i := P.continuous i.rev
  disagree_le i := P.disagree_le i.rev
  exists_gt := by
    obtain ⟨x, hx⟩ := P.exists_gt
    exact ⟨x, fun i => hx i.rev⟩
  convex x y p := by
    obtain ⟨z, hz⟩ := P.convex x y p
    exact ⟨z, fun i => hz i.rev⟩
  nonredundant x x' h := P.nonredundant x x' fun i => by simpa using h i.rev
  best i := P.best i.rev
  best_other i j hji := P.best_other i.rev j.rev fun h => hji (Fin.rev_injective h)

theorem swap_u (i : Fin 2) : P.swap.u i = P.u i.rev :=
  rfl

end BargainingProblem


/-- Two bargaining problems on the same agreement set are the same problem `⟨X, D, ≿₁, ≿₂⟩`
when they have the same disagreement outcome and the same preference relations. -/
def SamePrefs [TopologicalSpace X] (P Q : BargainingProblem X) : Prop :=
  P.D = Q.D ∧ ∀ i L M, P.Pref i L M ↔ Q.Pref i L M

/-- Positive affine transformations of the utilities do not change the problem. -/
theorem samePrefs_affine [TopologicalSpace X] (P : BargainingProblem X) (a b : Fin 2 → ℝ)
    (ha : ∀ i, 0 < a i) : SamePrefs P (P.affine a b ha) := by
  refine ⟨rfl, fun i L M => ?_⟩
  simp only [BargainingProblem.pref_iff]
  rw [show (P.affine a b ha).u i = fun x => a i * P.u i x + b i from rfl, eu_affine, eu_affine,
    add_le_add_iff_right, mul_le_mul_iff_of_pos_left (ha i)]

/-- **Claim** (O&R, §15.1, p. 301). The utilities can be chosen with `d = (0, 0)`: the
normalised problem is the same problem and has `uᵢ(D) = 0`. -/
theorem claim_15_1_e [TopologicalSpace X] (P : BargainingProblem X) :
    SamePrefs P P.normalize ∧ P.normalize.D = P.D ∧ P.normalize.d = 0 := by
  refine ⟨samePrefs_affine _ _ _ _, rfl, funext fun i => ?_⟩
  exact P.normalize_u_D i

/-- **Uniqueness of vNM utilities** (on two-point lotteries). Two bargaining problems on `X` are
the same problem iff they have the same disagreement outcome and each player's utilities differ
by a positive affine transformation. -/
theorem samePrefs_iff_affine [TopologicalSpace X] (P Q : BargainingProblem X) :
    SamePrefs P Q ↔ P.D = Q.D ∧ ∀ i, ∃ a > 0, ∃ b, ∀ x, Q.u i x = a * P.u i x + b := by
  constructor
  · rintro ⟨hD, hpref⟩
    refine ⟨hD, fun i => ?_⟩
    have hind : ∀ L M : Lottery2 X, L.eu (P.u i) = M.eu (P.u i) →
        L.eu (Q.u i) = M.eu (Q.u i) := fun L M h =>
      le_antisymm ((hpref i M L).1 (P.pref_iff i M L |>.2 h.le))
        ((hpref i L M).1 (P.pref_iff i L M |>.2 h.ge))
    obtain ⟨x0, hx0⟩ := P.exists_gt
    have hu0 : P.u i P.D < P.u i x0 := hx0 i
    have hv0 : Q.u i P.D < Q.u i x0 := by
      have hn : ¬ P.Pref i (sure P.D) (sure x0) := by
        rw [BargainingProblem.pref_iff, eu_sure, eu_sure, not_le]
        exact hu0
      rw [hpref, BargainingProblem.pref_iff, eu_sure, eu_sure, not_le] at hn
      exact hn
    set c := P.u i x0 - P.u i P.D with hc
    have hcpos : 0 < c := by linarith
    refine ⟨(Q.u i x0 - Q.u i P.D) / c, div_pos (by linarith) hcpos,
      Q.u i P.D - (Q.u i x0 - Q.u i P.D) / c * P.u i P.D, fun x => ?_⟩
    have hxD := P.disagree_le i x
    rcases le_or_gt (P.u i x) (P.u i x0) with hle | hlt
    · -- `x ∼ p · x0` with `p = (u x − u D) / c`
      have hp0 : 0 ≤ (P.u i x - P.u i P.D) / c := div_nonneg (by linarith) hcpos.le
      have hp1 : (P.u i x - P.u i P.D) / c ≤ 1 := by rw [div_le_one hcpos]; linarith
      have h := hind (sure x) (mix ⟨_, hp0, hp1⟩ x0 P.D) (by
        rw [eu_sure, eu_mix]
        field_simp
        ring)
      rw [eu_sure, eu_mix] at h
      simp only at h
      rw [h]
      field_simp
      ring
    · -- `p · x ∼ x0` with `p = c / (u x − u D)`
      have hc2 : 0 < P.u i x - P.u i P.D := by linarith
      have hp0 : 0 ≤ c / (P.u i x - P.u i P.D) := div_nonneg hcpos.le hc2.le
      have hp1 : c / (P.u i x - P.u i P.D) ≤ 1 := by rw [div_le_one hc2]; linarith
      have h := hind (sure x0) (mix ⟨_, hp0, hp1⟩ x P.D) (by
        rw [eu_sure, eu_mix]
        field_simp
        ring)
      rw [eu_sure, eu_mix] at h
      simp only at h
      field_simp at h ⊢
      linear_combination (-1 : ℝ) * h
  · rintro ⟨hD, haff⟩
    choose a ha b hb using haff
    have hQ : Q = P.affine a b ha :=
      BargainingProblem.ext_of hD.symm (funext fun i => funext fun x => hb i x)
    rw [hQ]
    exact samePrefs_affine P a b ha

/-! ### Definition 301.1: bargaining solutions -/

/-- **Definition 301.1** (O&R, p. 301). A map assigning to every bargaining problem (on an
agreement set in `Type u`) a member of its agreement set. -/
abbrev BargainingSolution : Type (u + 1) :=
  ∀ (X : Type u) [TopologicalSpace X], BargainingProblem X → X

/-- **Definition 301.1** (O&R, p. 301). A bargaining solution is a function of the bargaining
problem `⟨X, D, ≿₁, ≿₂⟩`: its value depends only on the preferences, not on the utilities
chosen to represent them. -/
def IsBargainingSolution (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P Q : BargainingProblem X), SamePrefs P Q →
    F X P = F X Q

/-- **Definition 301.1** (O&R, p. 301), name of the book item. -/
theorem definition_301_1 (F : BargainingSolution.{u}) :
    IsBargainingSolution F ↔ ∀ (X : Type u) [TopologicalSpace X] (P Q : BargainingProblem X),
      SamePrefs P Q → F X P = F X Q :=
  Iff.rfl

/-- A map is a bargaining solution iff it is invariant under positive affine transformations
of the utilities. -/
theorem isBargainingSolution_iff_affine (F : BargainingSolution.{u}) :
    IsBargainingSolution F ↔ ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X)
      (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i), F X (P.affine a b ha) = F X P := by
  constructor
  · intro hF X _ P a b ha
    exact (hF X P _ (samePrefs_affine P a b ha)).symm
  · intro hF X _ P Q h
    obtain ⟨hD, haff⟩ := (samePrefs_iff_affine P Q).1 h
    choose a ha b hb using haff
    have hQ : Q = P.affine a b ha :=
      BargainingProblem.ext_of hD.symm (funext fun i => funext fun x => hb i x)
    rw [hQ, hF]

/-- The solution assigning the disagreement outcome to every problem (O&R, p. 309). -/
def disagreementSolution : BargainingSolution.{u} :=
  fun _ _ P => P.D

/-- The disagreement solution is a bargaining solution (an instance of Definition 301.1). -/
theorem disagreementSolution_isBargainingSolution :
    IsBargainingSolution disagreementSolution.{u} :=
  fun _ _ _ _ h => h.1

/-! ### Definition 301.2: the Nash solution -/

/-- **Definition 301.2** (O&R, p. 301), condition (301.3): `x*` is a Nash solution of `P` if
whenever `p · x ≻ᵢ x*` for some `p ∈ [0, 1]` and `x ∈ X`, then `p · x* ≿ⱼ x` for `j ≠ i`. -/
def IsNashSolution [TopologicalSpace X] (P : BargainingProblem X) (xs : X) : Prop :=
  ∀ i j : Fin 2, j ≠ i → ∀ (p : unitInterval) (x : X),
    P.Strict i (P.pD p x) (sure xs) → P.Pref j (P.pD p xs) (sure x)

/-- **Definition 301.2** (O&R, p. 301), name of the book item: (301.3) in utility form. -/
theorem definition_301_2 [TopologicalSpace X] (P : BargainingProblem X) (xs : X) :
    IsNashSolution P xs ↔ ∀ i j : Fin 2, j ≠ i → ∀ (p : unitInterval) (x : X),
      P.u i xs < p * P.u i x + (1 - p) * P.u i P.D →
        P.u j x ≤ p * P.u j xs + (1 - p) * P.u j P.D := by
  simp only [IsNashSolution, BargainingProblem.strict_iff, BargainingProblem.pref_iff,
    BargainingProblem.eu_pD, eu_sure]

/-- (301.3) depends only on the problem `⟨X, D, ≿₁, ≿₂⟩`, not on the utilities. -/
theorem isNashSolution_congr [TopologicalSpace X] {P Q : BargainingProblem X}
    (h : SamePrefs P Q) (xs : X) : IsNashSolution P xs ↔ IsNashSolution Q xs := by
  simp only [IsNashSolution, BargainingProblem.Strict, BargainingProblem.pD, h.1, h.2]

/-- **Definition 301.2** (O&R, p. 301). A bargaining solution is the Nash solution if it assigns
to every problem an agreement satisfying (301.3). (Existence and uniqueness: Proposition
302.1(b).) -/
def IsNashBargainingSolution (F : BargainingSolution.{u}) : Prop :=
  IsBargainingSolution F ∧ ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
    IsNashSolution P (F X P)

/-- **Definition** (O&R, p. 302). An objection of player `i` to `x*`: a pair `(x, p)` with
`p · x ≻ᵢ x*`. -/
def IsObjection [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2) (xs x : X)
    (p : unitInterval) : Prop :=
  P.Strict i (P.pD p x) (sure xs)

/-- **Definition** (O&R, p. 302). Player `j` can counterobject to the objection `(x, p)` to `x*`
if `p · x* ≿ⱼ x`. -/
def IsCounterobjection [TopologicalSpace X] (P : BargainingProblem X) (j : Fin 2) (xs x : X)
    (p : unitInterval) : Prop :=
  P.Pref j (P.pD p xs) (sure x)

/-- **Claim** (O&R, §15.2.1, p. 302). Definition 301.2 in objection form: `x*` is a Nash
solution iff for every objection of a player `i` to `x*` the other player `j` has a
counterobjection. -/
theorem claim_15_2_a [TopologicalSpace X] (P : BargainingProblem X) (xs : X) :
    IsNashSolution P xs ↔ ∀ i j : Fin 2, j ≠ i → ∀ (x : X) (p : unitInterval),
      IsObjection P i xs x p → IsCounterobjection P j xs x p :=
  ⟨fun h i j hji x p => h i j hji p x, fun h i j hji p x => h i j hji x p⟩

/-! ### Claim 15.1 a: the bargaining problem as a coalitional game without transferable payoff -/

/-- The coalitional game `⟨{1, 2}, L(X), V, (≿ᵢ)⟩` of a bargaining problem (O&R, p. 299):
consequences are lotteries, `V({1, 2}) = X` (as sure lotteries), `V({i}) = {D}`. -/
def BargainingProblem.toNTU [TopologicalSpace X] (P : BargainingProblem X) :
    OR.Core.CoalitionalGame (Fin 2) (Lottery2 X) where
  N := Finset.univ
  V S := if S = Finset.univ then Set.range sure else if S.card = 1 then {sure P.D} else ∅
  pref i := P.Pref i
  pref_total _ L M := euPref_total _ L M
  pref_trans _ L M N := euPref_trans _ L M N

/-- **Claim** (O&R, §15.1, p. 299). A bargaining problem is identified with the coalitional game
without transferable payoff `⟨{1, 2}, L(X), V, (≿ᵢ)⟩` with `V({1, 2}) = X` and `V({i}) = {D}`
(Definition 268.2). -/
theorem claim_15_1_a [TopologicalSpace X] (P : BargainingProblem X) :
    P.toNTU.N = Finset.univ ∧ P.toNTU.V Finset.univ = Set.range sure ∧
      (∀ i, P.toNTU.V {i} = {sure P.D}) ∧ ∀ i, P.toNTU.pref i = P.Pref i := by
  refine ⟨rfl, by simp [BargainingProblem.toNTU], fun i => ?_, fun _ => rfl⟩
  have h : ({i} : Finset (Fin 2)) ≠ Finset.univ := by
    intro h
    have h2 := congrArg Finset.card h
    simp at h2
  simp [BargainingProblem.toNTU, h]

/-- The core of the associated coalitional game consists of the weakly Pareto efficient
agreements (no singleton coalition can improve on an agreement, as `D` is worst). -/
theorem toNTU_core [TopologicalSpace X] (P : BargainingProblem X) (L : Lottery2 X) :
    L ∈ P.toNTU.core ↔ ∃ x, L = sure x ∧ ¬ ∃ y, ∀ i, P.u i x < P.u i y := by
  have hstr : ∀ i (L M : Lottery2 X), P.toNTU.StrictPref i L M ↔ M.eu (P.u i) < L.eu (P.u i) :=
    fun i L M => P.strict_iff i L M
  constructor
  · rintro ⟨hV, hnb⟩
    simp only [BargainingProblem.toNTU, ↓reduceIte] at hV
    obtain ⟨x, rfl⟩ := hV
    refine ⟨x, rfl, ?_⟩
    rintro ⟨y, hy⟩
    refine hnb Finset.univ ⟨⟨⟨0, Finset.mem_univ _⟩, Finset.Subset.refl _⟩, sure y, ?_, ?_⟩
    · simp [BargainingProblem.toNTU]
    · intro i _
      rw [hstr, eu_sure, eu_sure]
      exact hy i
  · rintro ⟨x, rfl, hx⟩
    refine ⟨by simp [BargainingProblem.toNTU], fun S ⟨⟨⟨s, hs⟩, _⟩, y, hyV, hy⟩ => ?_⟩
    by_cases hS : S = Finset.univ
    · simp only [BargainingProblem.toNTU, hS, ↓reduceIte] at hyV
      obtain ⟨y', rfl⟩ := hyV
      refine hx ⟨y', fun i => ?_⟩
      have := (hstr i _ _).1 (hy i (hS ▸ Finset.mem_univ i))
      rwa [eu_sure, eu_sure] at this
    · by_cases h1 : S.card = 1
      · simp only [BargainingProblem.toNTU, hS, h1, ↓reduceIte, Set.mem_singleton_iff] at hyV
        subst hyV
        have := (hstr s _ _).1 (hy s hs)
        rw [eu_sure, eu_sure] at this
        exact absurd (P.disagree_le s x) (not_le.2 this)
      · simp [BargainingProblem.toNTU, hS, h1] at hyV

/-! ### A concrete bargaining problem: the triangle pie -/

/-- The agreements `{v ∈ ℝ² : v ≥ 0, v₀ + v₁ ≤ 1}` of splitting a pie with free disposal. -/
def triangle : Set (Fin 2 → ℝ) :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}

theorem isCompact_triangle : IsCompact triangle := by
  have hcl : IsClosed triangle := by
    refine (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).of_isClosed_subset hcl ?_
  rintro v ⟨h0, h1, h2⟩
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp <;> linarith

/-- The vertex of the triangle giving the whole pie to player `i`. -/
def triangleVertex (i : Fin 2) : triangle :=
  ⟨fun k => if k = i then 1 else 0, by fin_cases i <;> simp [triangle]⟩

/-- The pie-splitting problem with risk-neutral players: `X` the triangle, `D = (0, 0)`,
`uᵢ(v) = vᵢ`. A concrete bargaining problem (instance of Definition 300.1). -/
def trianglePie : BargainingProblem triangle where
  D := ⟨0, by simp [triangle]⟩
  u i v := v.1 i
  compact := isCompact_iff_compactSpace.1 isCompact_triangle
  continuous i := (continuous_apply i).comp continuous_subtype_val
  disagree_le i v := by
    obtain ⟨h0, h1, -⟩ := v.2
    fin_cases i <;> simpa
  exists_gt := ⟨⟨fun _ => 1 / 3, by simp [triangle]; norm_num⟩, fun i => by norm_num⟩
  convex x y p := by
    obtain ⟨x0, x1, x2⟩ := x.2
    obtain ⟨y0, y1, y2⟩ := y.2
    have p0 := unitInterval.nonneg p
    have p1 := unitInterval.le_one p
    refine ⟨⟨fun k => p * x.1 k + (1 - p) * y.1 k, ?_, ?_, ?_⟩, fun i => rfl⟩
    · have := mul_nonneg p0 x0
      have := mul_nonneg (sub_nonneg.2 p1) y0
      simp only
      linarith
    · have := mul_nonneg p0 x1
      have := mul_nonneg (sub_nonneg.2 p1) y1
      simp only
      linarith
    · simp only
      nlinarith
  nonredundant x x' h := Subtype.ext (funext fun k => (h k).symm)
  best i := by
    refine ⟨triangleVertex i, fun v => ?_, fun b hb => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := v.2
      fin_cases i <;> simp [triangleVertex] <;> linarith
    · have h := hb (triangleVertex i)
      obtain ⟨h0, h1, h2⟩ := b.2
      apply Subtype.ext
      funext k
      fin_cases i <;> fin_cases k <;> simp [triangleVertex] at h ⊢ <;> linarith
  best_other i j hji b hb := by
    have h := hb (triangleVertex i)
    obtain ⟨h0, h1, h2⟩ := b.2
    fin_cases i <;> fin_cases j <;> simp [triangleVertex] at h hji ⊢ <;> linarith

theorem trianglePie_u (i : Fin 2) (v : triangle) : trianglePie.u i v = v.1 i :=
  rfl

/-- The equal split `(1/2, 1/2)` of the triangle pie. -/
noncomputable def triangleHalf : triangle :=
  ⟨fun _ => 1 / 2, by simp [triangle]; norm_num⟩

/-- The equal split satisfies (301.3) in the triangle pie problem: a concrete Nash solution. -/
theorem trianglePie_isNashSolution : IsNashSolution trianglePie triangleHalf := by
  rw [definition_301_2]
  intro i j hji p x h
  have p0 := unitInterval.nonneg p
  have p1 := unitInterval.le_one p
  obtain ⟨x0, x1, x2⟩ := x.2
  have hD : ∀ k, trianglePie.u k trianglePie.D = 0 := fun _ => rfl
  have hH : ∀ k, trianglePie.u k triangleHalf = 1 / 2 := fun _ => rfl
  simp only [hD, hH, trianglePie_u, mul_zero, add_zero] at h ⊢
  fin_cases i <;> fin_cases j <;> simp at hji h ⊢ <;> nlinarith [sq_nonneg ((p : ℝ) - 1)]

/-- **Claim** (O&R, §15.1, p. 301). Bargaining problems with different preference relations can
lead to the same pair `⟨U, d⟩`: the triangle pie and the same problem with the players' roles
exchanged are different problems with the same `U` and `d`. -/
theorem claim_15_1_g :
    ¬ SamePrefs trianglePie trianglePie.swap ∧ trianglePie.U = trianglePie.swap.U ∧
      trianglePie.d = trianglePie.swap.d := by
  refine ⟨fun h => ?_, ?_, rfl⟩
  · have h0 := (h.2 0 (sure (triangleVertex 0)) (sure (triangleVertex 1))).1
    simp only [BargainingProblem.pref_iff, eu_sure, BargainingProblem.swap_u, trianglePie_u,
      triangleVertex] at h0
    norm_num at h0
  · have hsw : ∀ v : triangle, ∃ w : triangle, trianglePie.uvec v = trianglePie.swap.uvec w :=
      fun v => ⟨⟨fun k => v.1 k.rev, by
        obtain ⟨h0, h1, h2⟩ := v.2
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith⟩, funext fun k => by
          fin_cases k <;> rfl⟩
    have hsw' : ∀ v : triangle, ∃ w : triangle, trianglePie.swap.uvec v = trianglePie.uvec w :=
      fun v => ⟨⟨fun k => v.1 k.rev, by
        obtain ⟨h0, h1, h2⟩ := v.2
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith⟩, funext fun k => by
          fin_cases k <;> rfl⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hsw v
      exact ⟨w, hw.symm⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hsw' v
      exact ⟨w, hw.symm⟩

/-! ### Claim 15.1 b: the vNM representation on simple lotteries -/

/-- An expected utility on simple lotteries attains every value between two prize utilities. -/
theorem exists_simpleLottery_expectedUtility (U : X → ℝ) {y z : X} {c : ℝ} (hy : U y ≤ c)
    (hz : c ≤ U z) :
    ∃ L : Kreps.ChoiceUnderUncertainty.SimpleLottery X,
      Kreps.ChoiceUnderUncertainty.ExpectedUtility U L = c := by
  rcases eq_or_lt_of_le (hy.trans hz) with he | hlt
  · refine ⟨Kreps.ChoiceUnderUncertainty.PureLottery y, ?_⟩
    rw [Kreps.ChoiceUnderUncertainty.expectedUtility_pure]
    linarith
  · have hd : 0 < U z - U y := sub_pos.2 hlt
    let a : Kreps.ChoiceUnderUncertainty.Weight := ⟨(c - U y) / (U z - U y),
      div_nonneg (sub_nonneg.2 hy) hd.le, (div_le_one hd).2 (by linarith)⟩
    have ha : a.val * (U z - U y) = c - U y := div_mul_cancel₀ _ hd.ne'
    refine ⟨Kreps.ChoiceUnderUncertainty.Mix a (Kreps.ChoiceUnderUncertainty.PureLottery z)
      (Kreps.ChoiceUnderUncertainty.PureLottery y), ?_⟩
    rw [Kreps.ChoiceUnderUncertainty.expectedUtility_affine,
      Kreps.ChoiceUnderUncertainty.expectedUtility_pure,
      Kreps.ChoiceUnderUncertainty.expectedUtility_pure]
    linarith

/-- If `U` represents (in expected utility) a relation on simple lotteries whose sections at
sure prizes are closed, then each sublevel set `{x | U x ≤ c}` is closed. -/
theorem isClosed_le_of_sections [TopologicalSpace X]
    {r : Kreps.ChoiceUnderUncertainty.SimpleLottery X →
      Kreps.ChoiceUnderUncertainty.SimpleLottery X → Prop} {U : X → ℝ}
    (hU : Kreps.ChoiceUnderUncertainty.Represents
      (Kreps.ChoiceUnderUncertainty.ExpectedUtility U) r)
    (hc : ∀ L, IsClosed {x | r (Kreps.ChoiceUnderUncertainty.PureLottery x) L} ∧
      IsClosed {x | r L (Kreps.ChoiceUnderUncertainty.PureLottery x)}) (c : ℝ) :
    IsClosed {x | U x ≤ c} ∧ IsClosed {x | c ≤ U x} := by
  have hset : ∀ L, {x | U x ≤ Kreps.ChoiceUnderUncertainty.ExpectedUtility U L} =
        {x | r L (Kreps.ChoiceUnderUncertainty.PureLottery x)} ∧
      {x | Kreps.ChoiceUnderUncertainty.ExpectedUtility U L ≤ U x} =
        {x | r (Kreps.ChoiceUnderUncertainty.PureLottery x) L} := fun L => by
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · change _ ↔ r L _
      rw [hU, Kreps.ChoiceUnderUncertainty.expectedUtility_pure]
      exact Iff.rfl
    · change _ ↔ r _ L
      rw [hU, Kreps.ChoiceUnderUncertainty.expectedUtility_pure]
      exact Iff.rfl
  by_cases hlo : ∃ y, U y ≤ c
  · by_cases hhi : ∃ z, c ≤ U z
    · obtain ⟨y, hy⟩ := hlo
      obtain ⟨z, hz⟩ := hhi
      obtain ⟨L, hL⟩ := exists_simpleLottery_expectedUtility U hy hz
      rw [← hL, (hset L).1, (hset L).2]
      exact ⟨(hc L).2, (hc L).1⟩
    · simp only [not_exists, not_le] at hhi
      have e1 : {x | U x ≤ c} = Set.univ := Set.eq_univ_of_forall fun x => (hhi x).le
      have e2 : {x | c ≤ U x} = ∅ := Set.eq_empty_of_forall_notMem fun x h => absurd h
        (not_le.2 (hhi x))
      rw [e1, e2]
      exact ⟨isClosed_univ, isClosed_empty⟩
  · simp only [not_exists, not_le] at hlo
    have e1 : {x | U x ≤ c} = ∅ := Set.eq_empty_of_forall_notMem fun x h => absurd h
      (not_le.2 (hlo x))
    have e2 : {x | c ≤ U x} = Set.univ := Set.eq_univ_of_forall fun x => (hlo x).le
    rw [e1, e2]
    exact ⟨isClosed_empty, isClosed_univ⟩

/-- A real function on `X` whose sublevel and superlevel sets are closed is continuous. -/
theorem continuous_of_isClosed_levels [TopologicalSpace X] {U : X → ℝ}
    (h : ∀ c, IsClosed {x | U x ≤ c} ∧ IsClosed {x | c ≤ U x}) : Continuous U := by
  rw [OrderTopology.continuous_iff]
  intro a
  refine ⟨?_, ?_⟩
  · have e : U ⁻¹' Set.Ioi a = {x | U x ≤ a}ᶜ := by
      ext x
      simp [not_le]
    rw [e]
    exact (h a).1.isOpen_compl
  · have e : U ⁻¹' Set.Iio a = {x | a ≤ U x}ᶜ := by
      ext x
      simp [not_le]
    rw [e]
    exact (h a).2.isOpen_compl

/-- **Claim** (O&R, §15.1, p. 300), for the simple (finitely supported) lotteries `L(X)`: "the
first three assumptions guarantee that each player's preference relation over `L(X)` can be
represented by the expectation of some continuous function over `X`". A relation on the simple
lotteries over a topological space `X` that is rational and satisfies the von Neumann–Morgenstern
continuity and independence axioms (MWG's Definitions 6.B.3-6.B.4), and is continuous in the
sure prize (`{x | x ≿ L}` and `{x | L ≿ x}` closed for every lottery `L`, implied by continuity on
`L(X)` with the weak topology) has an expected utility representation with a continuous
`U : X → ℝ`. (Kreps's Proposition 5.3 via MWG's `mixtureAxioms_of_mwg`; compactness of `X` is not
needed.) -/
theorem claim_15_1_b [TopologicalSpace X]
    (r : Kreps.ChoiceUnderUncertainty.SimpleLottery X →
      Kreps.ChoiceUnderUncertainty.SimpleLottery X → Prop)
    (hr : Kreps.ChoiceUnderUncertainty.Rational r)
    (hm : MWG.ChoiceUnderUncertainty.MixContinuous r)
    (hi : MWG.ChoiceUnderUncertainty.Independence r)
    (hc : ∀ L, IsClosed {x | r (Kreps.ChoiceUnderUncertainty.PureLottery x) L} ∧
      IsClosed {x | r L (Kreps.ChoiceUnderUncertainty.PureLottery x)}) :
    ∃ U : X → ℝ, Continuous U ∧
      Kreps.ChoiceUnderUncertainty.Represents
        (Kreps.ChoiceUnderUncertainty.ExpectedUtility U) r := by
  obtain ⟨U, hU⟩ := Kreps.ChoiceUnderUncertainty.proposition_5_3.mp
    (MWG.ChoiceUnderUncertainty.mixtureAxioms_of_mwg hr hm hi)
  exact ⟨U, continuous_of_isClosed_levels (isClosed_le_of_sections hU hc), hU⟩

/-- **Claim** (O&R, §15.1, p. 300), characterisation form: a relation on the simple lotteries
over `X` satisfies Kreps's mixture-space (vNM) axioms and is continuous in the sure prize iff it is
the expected utility of a continuous `U : X → ℝ`. -/
theorem claim_15_1_b_iff [TopologicalSpace X]
    (r : Kreps.ChoiceUnderUncertainty.SimpleLottery X →
      Kreps.ChoiceUnderUncertainty.SimpleLottery X → Prop) :
    (Kreps.ChoiceUnderUncertainty.MixtureAxioms r ∧
      ∀ L, IsClosed {x | r (Kreps.ChoiceUnderUncertainty.PureLottery x) L} ∧
        IsClosed {x | r L (Kreps.ChoiceUnderUncertainty.PureLottery x)}) ↔
      ∃ U : X → ℝ, Continuous U ∧
        Kreps.ChoiceUnderUncertainty.Represents
          (Kreps.ChoiceUnderUncertainty.ExpectedUtility U) r := by
  constructor
  · rintro ⟨hm, hc⟩
    obtain ⟨U, hU⟩ := Kreps.ChoiceUnderUncertainty.proposition_5_3.mp hm
    exact ⟨U, continuous_of_isClosed_levels (isClosed_le_of_sections hU hc), hU⟩
  · rintro ⟨U, hcont, hU⟩
    refine ⟨Kreps.ChoiceUnderUncertainty.proposition_5_3.mpr ⟨U, hU⟩, fun L => ⟨?_, ?_⟩⟩
    · have e : {x | r (Kreps.ChoiceUnderUncertainty.PureLottery x) L} =
          {x | Kreps.ChoiceUnderUncertainty.ExpectedUtility U L ≤ U x} := Set.ext fun x => by
        change r _ L ↔ _
        rw [hU, Kreps.ChoiceUnderUncertainty.expectedUtility_pure]
        exact Iff.rfl
      rw [e]
      exact isClosed_le continuous_const hcont
    · have e : {x | r L (Kreps.ChoiceUnderUncertainty.PureLottery x)} =
          {x | U x ≤ Kreps.ChoiceUnderUncertainty.ExpectedUtility U L} := Set.ext fun x => by
        change r L _ ↔ _
        rw [hU, Kreps.ChoiceUnderUncertainty.expectedUtility_pure]
        exact Iff.rfl
      rw [e]
      exact isClosed_le hcont continuous_const

/-- Bridge to the representation used in this library: the expected utility of the simple
lottery `p · x ⊕ (1 − p) · y` is `Lottery2.eu` of `mix p x y`. -/
theorem claim_15_1_b_lottery2 (U : X → ℝ) (p : unitInterval) (x y : X) :
    Kreps.ChoiceUnderUncertainty.ExpectedUtility U (Kreps.ChoiceUnderUncertainty.Mix p
      (Kreps.ChoiceUnderUncertainty.PureLottery x) (Kreps.ChoiceUnderUncertainty.PureLottery y)) =
      (mix p x y).eu U := by
  rw [Kreps.ChoiceUnderUncertainty.expectedUtility_affine,
    Kreps.ChoiceUnderUncertainty.expectedUtility_pure,
    Kreps.ChoiceUnderUncertainty.expectedUtility_pure, eu_mix]

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Characterization of the Nash solution; risk aversion (O&R, §15.2.2–15.2.3, pp. 302–304)

* The gains `P.gain i x = uᵢ(x) − uᵢ(D)` and the Nash product `P.nashProduct x`
  (`= u₁(x) u₂(x)` once `uᵢ(D) = 0`).
* **Proposition 302.1(a)**: `x*` satisfies (301.3) iff it maximises the Nash product
  (`isNashSolution_iff_isMax`, in the book's normalised form `proposition_302_1_a`, for every
  representation with `uᵢ(D) = 0`). Book gap E7 is filled: a Nash solution gives both players a
  positive gain (`IsNashSolution.gain_pos`), proved before dividing by it, and the limit
  `p ↓ uᵢ(x*)/uᵢ(x)` is replaced by an explicit choice of `p`.
* **Proposition 302.1(b)**: exactly one agreement satisfies (301.3)
  (`existsUnique_isNashSolution`), and it does not depend on the utilities representing the
  preferences (`nashSolution_congr`); together `proposition_302_1_b`. The Nash solution as a
  function: `BargainingProblem.nashSolution`, and as a bargaining solution
  `nashBargainingSolution`, with the instance `nashBargainingSolution_isNash` of
  `IsNashBargainingSolution` and its uniqueness `isNashBargainingSolution_iff`.
* **Figure 304.1** (`claim_15_2_b`): `U` lies below the hyperbola through `u(x*)`, touches it only
  at `u(x*)`, and is supported there by the tangent line `v₁/u₁(x*) + v₂/u₂(x*) = 2`.
* "At least as risk-averse" (p. 303–304): `AtLeastAsRiskAverse`; its equivalence with the
  standard utility definition (`claim_15_2_c`: `u'₁ = ψ ∘ u₁` with `ψ` strictly increasing and
  concave on `u₁(X)`), and the bridge to MWG's Proposition 6.C.2(ii) condition
  `MWG.ChoiceUnderUncertainty.MoreRiskAverseII` (`atLeastAsRiskAverse_iff_moreRiskAverseII`).
  Lotteries are the two-point lotteries of the representation (see `BargainingProblem.lean`).
* **Proposition 304.1** (`proposition_304_1`): risk aversion hurts a player in the Nash solution.
  Book gap E5 is filled: the transfer of `z* ≻₁ p · x'` to `≿'₁` goes through the indifference
  `z ∼₁ q · x'` with `q > p` and the positive gain of `x'` under `≿'₁`. The proof uses the
  midpoint agreement directly (the efficient `z*` of the book is not needed).
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Player `i`'s gain `uᵢ(x) − uᵢ(D)` from the agreement `x` over disagreement. -/
def gain (i : Fin 2) (x : X) : ℝ :=
  P.u i x - P.u i P.D

theorem gain_nonneg (i : Fin 2) (x : X) : 0 ≤ P.gain i x :=
  sub_nonneg.2 (P.disagree_le i x)

/-- The Nash product `(u₁(x) − u₁(D)) (u₂(x) − u₂(D))`. -/
def nashProduct (x : X) : ℝ :=
  P.gain 0 x * P.gain 1 x

theorem nashProduct_eq {i j : Fin 2} (hji : j ≠ i) (x : X) :
    P.nashProduct x = P.gain i x * P.gain j x := by
  unfold nashProduct
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · rfl
  · exact mul_comm _ _
  · exact absurd rfl hji

theorem continuous_nashProduct : Continuous P.nashProduct := by
  have h0 := P.continuous 0
  have h1 := P.continuous 1
  unfold nashProduct gain
  fun_prop

/-- The range of each utility is convex (from the convexity of the problem). -/
theorem convex_range_u (i : Fin 2) : Convex ℝ (Set.range (P.u i)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  obtain ⟨z, hz⟩ := P.convex x y ⟨a, ha, by linarith⟩
  refine ⟨z, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  rw [hz i, smul_eq_mul, smul_eq_mul]

/-- If the Nash product of `x` is positive, both gains of `x` are positive. -/
theorem gain_pos_of_nashProduct_pos {x : X} (h : 0 < P.nashProduct x) (k : Fin 2) :
    0 < P.gain k x := by
  rcases (P.gain_nonneg k x).lt_or_eq with hk | hk
  · exact hk
  · obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ k := by
      fin_cases k
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
    rw [P.nashProduct_eq hj, ← hk, zero_mul] at h
    exact absurd h (lt_irrefl 0)

/-- Some agreement has positive Nash product. -/
theorem exists_nashProduct_pos : ∃ y, 0 < P.nashProduct y := by
  obtain ⟨y, hy⟩ := P.exists_gt
  exact ⟨y, mul_pos (sub_pos.2 (hy 0)) (sub_pos.2 (hy 1))⟩

end BargainingProblem

/-- (301.3) in terms of the gains: `uᵢ(x*) − uᵢ(D) < p (uᵢ(x) − uᵢ(D))` implies
`uⱼ(x) − uⱼ(D) ≤ p (uⱼ(x*) − uⱼ(D))`. -/
theorem isNashSolution_iff_gain [TopologicalSpace X] (P : BargainingProblem X) (xs : X) :
    IsNashSolution P xs ↔ ∀ i j : Fin 2, j ≠ i → ∀ (p : unitInterval) (x : X),
      P.gain i xs < p * P.gain i x → P.gain j x ≤ p * P.gain j xs := by
  rw [definition_301_2]
  simp only [BargainingProblem.gain]
  constructor
  · intro h i j hji p x hx
    have h1 := h i j hji p x (by linarith)
    linarith
  · intro h i j hji p x hx
    have h1 := h i j hji p x (by linarith)
    linarith

/-- **Book gap E7** (O&R, p. 303). A Nash solution gives each player a positive gain over
disagreement: `uⱼ(x*) > uⱼ(D)`. (The book divides by `uⱼ(x*)` without proving this.) -/
theorem IsNashSolution.gain_pos [TopologicalSpace X] {P : BargainingProblem X} {xs : X}
    (h : IsNashSolution P xs) (j : Fin 2) : 0 < P.gain j xs := by
  rw [isNashSolution_iff_gain] at h
  by_contra hle
  have h0 : P.gain j xs = 0 := le_antisymm (not_lt.1 hle) (P.gain_nonneg j xs)
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := by
    fin_cases j
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  obtain ⟨y, hy⟩ := P.exists_nashProduct_pos
  have hyk := P.gain_pos_of_nashProduct_pos hy
  have hb : 0 < P.gain i y := hyk i
  have ha := P.gain_nonneg i xs
  have hs : 0 < P.gain i y + P.gain i xs := by linarith
  obtain ⟨p, hp⟩ : ∃ p : unitInterval, (p : ℝ) = P.gain i y / (P.gain i y + P.gain i xs) :=
    ⟨⟨_, div_nonneg hb.le hs.le, (div_le_one hs).2 (by linarith)⟩, rfl⟩
  have hp0 : 0 < (p : ℝ) := by rw [hp]; exact div_pos hb hs
  have hpm : (p : ℝ) * (P.gain i y + P.gain i xs) = P.gain i y := by
    rw [hp]; exact div_mul_cancel₀ _ hs.ne'
  have h1 := h j i hij p y (by rw [h0]; exact mul_pos hp0 (hyk j))
  nlinarith [mul_pos hp0 hb]

/-- **Proposition 302.1(a)** (O&R, p. 302), for arbitrary representing utilities: `x*` satisfies
(301.3) iff it maximises the Nash product `(u₁(x) − u₁(D)) (u₂(x) − u₂(D))` over `X`. -/
theorem isNashSolution_iff_isMax [TopologicalSpace X] (P : BargainingProblem X) (xs : X) :
    IsNashSolution P xs ↔ ∀ x, P.nashProduct x ≤ P.nashProduct xs := by
  constructor
  · intro h x
    have hpos := h.gain_pos
    rw [isNashSolution_iff_gain] at h
    by_contra hlt
    have hlt' : P.nashProduct xs < P.nashProduct x := not_le.1 hlt
    have hxpos : 0 < P.nashProduct x := lt_of_le_of_lt (mul_pos (hpos 0) (hpos 1)).le hlt'
    have hxk := P.gain_pos_of_nashProduct_pos hxpos
    -- some player gains more at `x` than at `x*`
    obtain ⟨i, hi⟩ : ∃ i, P.gain i xs < P.gain i x := by
      by_contra hno
      have h0 : P.gain 0 x ≤ P.gain 0 xs := not_lt.1 fun h' => hno ⟨0, h'⟩
      have h1 : P.gain 1 x ≤ P.gain 1 xs := not_lt.1 fun h' => hno ⟨1, h'⟩
      have : P.nashProduct x ≤ P.nashProduct xs :=
        mul_le_mul h0 h1 (P.gain_nonneg 1 x) (hpos 0).le
      linarith
    obtain ⟨j, hji⟩ : ∃ j : Fin 2, j ≠ i := by
      fin_cases i
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
    rw [P.nashProduct_eq hji, P.nashProduct_eq hji] at hlt'
    have hai := hxk i
    have haj := hxk j
    have hbi := hpos i
    have hbj := hpos j
    -- `r = uᵢ(x*)/uᵢ(x) < s = min 1 (uⱼ(x)/uⱼ(x*))`; take `p` between them
    set r := P.gain i xs / P.gain i x with hr
    set s := min 1 (P.gain j x / P.gain j xs) with hs
    have hr0 : 0 ≤ r := div_nonneg hbi.le hai.le
    have hr1 : r < 1 := (div_lt_one hai).2 hi
    have hr2 : r < P.gain j x / P.gain j xs := by
      rw [hr, div_lt_div_iff₀ hai hbj]
      linarith [mul_comm (P.gain j x) (P.gain i x)]
    have hrs : r < s := lt_min hr1 hr2
    have hs1 : s ≤ 1 := min_le_left _ _
    obtain ⟨p, hp⟩ : ∃ p : unitInterval, (p : ℝ) = (r + s) / 2 :=
      ⟨⟨(r + s) / 2, by linarith, by linarith⟩, rfl⟩
    have hpr : r < p := by rw [hp]; linarith
    have hps : (p : ℝ) < P.gain j x / P.gain j xs :=
      lt_of_lt_of_le (by rw [hp]; linarith : (p : ℝ) < s) (min_le_right _ _)
    have hobj : P.gain i xs < p * P.gain i x := by
      rw [hr, div_lt_iff₀ hai] at hpr
      linarith
    have hc := h i j hji p x hobj
    rw [lt_div_iff₀ hbj] at hps
    linarith
  · intro hmax
    obtain ⟨y, hy⟩ := P.exists_nashProduct_pos
    have hpos := P.gain_pos_of_nashProduct_pos (lt_of_lt_of_le hy (hmax y))
    rw [isNashSolution_iff_gain]
    intro i j hji p x hx
    have hprod := hmax x
    rw [P.nashProduct_eq hji, P.nashProduct_eq hji] at hprod
    have hbi := hpos i
    have hbj := hpos j
    have hp0 := unitInterval.nonneg p
    have hp1 := unitInterval.le_one p
    have hai : 0 < P.gain i x := by
      by_contra hn
      have h0 : P.gain i x = 0 := le_antisymm (not_lt.1 hn) (P.gain_nonneg i x)
      rw [h0, mul_zero] at hx
      linarith
    by_contra hc
    have hc' : (p : ℝ) * P.gain j xs < P.gain j x := not_le.1 hc
    nlinarith [mul_lt_mul_of_pos_right hx hbj, mul_lt_mul_of_pos_left hc' hai]

/-- **Proposition 302.1(a)** (O&R, p. 302). If `Q` represents the same problem as `P` with
utilities normalised so that `uᵢ(D) = 0`, then `x*` is a Nash solution of the problem iff
`u₁(x*) u₂(x*) ≥ u₁(x) u₂(x)` for all `x ∈ X`. (Such a `Q` exists: `claim_15_1_e`.) -/
theorem proposition_302_1_a [TopologicalSpace X] (P Q : BargainingProblem X)
    (hPQ : SamePrefs P Q) (hQ : ∀ i, Q.u i Q.D = 0) (xs : X) :
    IsNashSolution P xs ↔ ∀ x, Q.u 0 x * Q.u 1 x ≤ Q.u 0 xs * Q.u 1 xs := by
  rw [isNashSolution_congr hPQ, isNashSolution_iff_isMax]
  simp only [BargainingProblem.nashProduct, BargainingProblem.gain, hQ, sub_zero]

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Two maximisers of the Nash product coincide (strict quasi-concavity of `v₁ v₂` on the
positive quadrant, convexity of `U` and non-redundancy). -/
theorem eq_of_isMax {x y : X} (hx : ∀ z, P.nashProduct z ≤ P.nashProduct x)
    (hy : ∀ z, P.nashProduct z ≤ P.nashProduct y) : y = x := by
  obtain ⟨w, hw⟩ := P.exists_nashProduct_pos
  have hxy : P.nashProduct x = P.nashProduct y := le_antisymm (hy x) (hx y)
  have hxp := P.gain_pos_of_nashProduct_pos (lt_of_lt_of_le hw (hx w))
  have hyp := P.gain_pos_of_nashProduct_pos (lt_of_lt_of_le hw (hy w))
  obtain ⟨z, hz⟩ := P.convex x y ⟨1 / 2, by norm_num, by norm_num⟩
  have hzk : ∀ k, P.gain k z = (P.gain k x + P.gain k y) / 2 := fun k => by
    simp only [gain, hz k]
    ring
  have hzle := hx z
  simp only [nashProduct, hzk] at hzle hxy
  have ha := hxp 0
  have hb := hxp 1
  have ha' := hyp 0
  have hb' := hyp 1
  set a := P.gain 0 x
  set b := P.gain 1 x
  set a' := P.gain 0 y
  set b' := P.gain 1 y
  -- `a b' + a' b ≤ 2 a b`, hence `(a b' − a' b)² ≤ 0`
  have hcross : a * b' = a' * b := by
    have h1 : a * b' + a' * b ≤ 2 * (a * b) := by nlinarith
    have h2 : (a * b' - a' * b) ^ 2 ≤ 0 := by nlinarith [mul_pos ha hb', mul_pos ha' hb]
    have h3 : a * b' - a' * b = 0 := by nlinarith [sq_nonneg (a * b' - a' * b)]
    linarith
  have hbb : b = b' := by
    have h1 : a' * (b * b) = a' * (b' * b') := by nlinarith
    have h2 : b * b = b' * b' := mul_left_cancel₀ ha'.ne' h1
    nlinarith
  have haa : a = a' := by
    rw [← hbb] at hxy
    exact mul_right_cancel₀ hb.ne' hxy
  refine P.nonredundant x y fun k => ?_
  have hk : P.gain k x = P.gain k y := by
    fin_cases k
    · exact haa
    · exact hbb
  simpa [gain] using hk

/-- **Proposition 302.1(b)** (O&R, p. 302), existence and uniqueness: exactly one agreement
satisfies (301.3). -/
theorem existsUnique_isNashSolution : ∃! xs, IsNashSolution P xs := by
  have := P.compact
  obtain ⟨xs, -, hxs⟩ := isCompact_univ.exists_isMaxOn ⟨P.D, Set.mem_univ _⟩
    P.continuous_nashProduct.continuousOn
  have hmax : ∀ x, P.nashProduct x ≤ P.nashProduct xs := fun x => hxs (Set.mem_univ x)
  refine ⟨xs, (isNashSolution_iff_isMax P xs).2 hmax, fun y hy => ?_⟩
  exact P.eq_of_isMax hmax ((isNashSolution_iff_isMax P y).1 hy)

/-- **The Nash solution** of a bargaining problem (O&R, Definition 301.2, well defined by
Proposition 302.1(b)). -/
noncomputable def nashSolution : X :=
  P.existsUnique_isNashSolution.exists.choose

theorem nashSolution_spec : IsNashSolution P P.nashSolution :=
  P.existsUnique_isNashSolution.exists.choose_spec

theorem eq_nashSolution {xs : X} (h : IsNashSolution P xs) : xs = P.nashSolution :=
  P.existsUnique_isNashSolution.unique h P.nashSolution_spec

theorem isNashSolution_iff_eq (xs : X) : IsNashSolution P xs ↔ xs = P.nashSolution :=
  ⟨P.eq_nashSolution, fun h => h ▸ P.nashSolution_spec⟩

/-- The Nash solution maximises the Nash product. -/
theorem nashProduct_le_nashSolution (x : X) : P.nashProduct x ≤ P.nashProduct P.nashSolution :=
  (isNashSolution_iff_isMax P _).1 P.nashSolution_spec x

end BargainingProblem

/-- The Nash solution does not depend on the utilities chosen to represent the preferences. -/
theorem nashSolution_congr [TopologicalSpace X] {P Q : BargainingProblem X} (h : SamePrefs P Q) :
    P.nashSolution = Q.nashSolution :=
  Q.eq_nashSolution ((isNashSolution_congr h _).1 P.nashSolution_spec)

/-- **Proposition 302.1(b)** (O&R, p. 302). The Nash solution is well defined: exactly one
agreement satisfies (301.3), and the agreement does not depend on the vNM utilities chosen to
represent the preferences. -/
theorem proposition_302_1_b [TopologicalSpace X] (P : BargainingProblem X) :
    (∃! xs, IsNashSolution P xs) ∧ ∀ Q : BargainingProblem X, SamePrefs P Q →
      Q.nashSolution = P.nashSolution :=
  ⟨P.existsUnique_isNashSolution, fun _ h => (nashSolution_congr h).symm⟩

/-- The Nash solution as a bargaining solution (Definition 301.1). -/
noncomputable def nashBargainingSolution : BargainingSolution.{u} :=
  fun _ _ P => P.nashSolution

/-- The Nash solution is a bargaining solution satisfying (301.3) on every problem: the
instance of `IsNashBargainingSolution` (Definition 301.2). -/
theorem nashBargainingSolution_isNash : IsNashBargainingSolution nashBargainingSolution.{u} :=
  ⟨fun _ _ _ _ h => nashSolution_congr h, fun _ _ P => P.nashSolution_spec⟩

/-- `nashBargainingSolution` is the only Nash bargaining solution. -/
theorem isNashBargainingSolution_iff (F : BargainingSolution.{u}) :
    IsNashBargainingSolution F ↔ IsBargainingSolution F ∧
      ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
        F X P = nashBargainingSolution X P := by
  constructor
  · rintro ⟨hF, hN⟩
    exact ⟨hF, fun X _ P => P.eq_nashSolution (hN X P)⟩
  · rintro ⟨hF, hN⟩
    refine ⟨hF, fun X _ P => ?_⟩
    rw [hN X P]
    exact P.nashSolution_spec

/-! ### Figure 304.1 -/

/-- **Claim** (O&R, §15.2.2, Figure 304.1, pp. 303–304). For the Nash solution `x*`, with
`d = (u₁(D), u₂(D))`: every `v ∈ U` has `(v₁ − d₁)(v₂ − d₂) ≤ (u₁(x*) − d₁)(u₂(x*) − d₂)` (`U` lies
below the hyperbola through `u(x*)`), the hyperbola touches `U` only at `u(x*)`, `u(x*) − d` lies
in the open positive quadrant, and the tangent line
`(v₁ − d₁)/(u₁(x*) − d₁) + (v₂ − d₂)/(u₂(x*) − d₂) = 2` supports `U`. -/
theorem claim_15_2_b [TopologicalSpace X] (P : BargainingProblem X) (xs : X)
    (h : IsNashSolution P xs) :
    (∀ v ∈ P.U, (v 0 - P.d 0) * (v 1 - P.d 1) ≤
        (P.uvec xs 0 - P.d 0) * (P.uvec xs 1 - P.d 1)) ∧
      (∀ v ∈ P.U, (v 0 - P.d 0) * (v 1 - P.d 1) =
        (P.uvec xs 0 - P.d 0) * (P.uvec xs 1 - P.d 1) → v = P.uvec xs) ∧
      (∀ k, P.d k < P.uvec xs k) ∧
      ∀ v ∈ P.U, (v 0 - P.d 0) / (P.uvec xs 0 - P.d 0) +
        (v 1 - P.d 1) / (P.uvec xs 1 - P.d 1) ≤ 2 := by
  have hmax := (isNashSolution_iff_isMax P xs).1 h
  have hpos := h.gain_pos
  refine ⟨?_, ?_, fun k => sub_pos.1 (hpos k), ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hmax y
  · rintro _ ⟨y, rfl⟩ hy
    have hymax : ∀ x, P.nashProduct x ≤ P.nashProduct y := fun x => (hmax x).trans hy.ge
    rw [P.eq_of_isMax hmax hymax]
  · rintro _ ⟨y, rfl⟩
    change P.gain 0 y / P.gain 0 xs + P.gain 1 y / P.gain 1 xs ≤ 2
    have ha := hpos 0
    have hb := hpos 1
    rw [div_add_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)]
    by_contra hgt
    have hK : 0 < P.gain 0 y * P.gain 1 xs + P.gain 0 xs * P.gain 1 y -
        2 * (P.gain 0 xs * P.gain 1 xs) := by linarith [not_le.1 hgt]
    set a := P.gain 0 xs
    set b := P.gain 1 xs
    set K := P.gain 0 y * b + a * P.gain 1 y - 2 * (a * b) with hKdef
    set E := (P.gain 0 y - a) * (P.gain 1 y - b) with hE
    have hden : 0 < K + |E| := by positivity
    obtain ⟨t, ht⟩ : ∃ t : unitInterval, (t : ℝ) = K / (K + |E|) :=
      ⟨⟨_, div_nonneg hK.le hden.le, (div_le_one hden).2 (by linarith [abs_nonneg E])⟩, rfl⟩
    have ht0 : 0 < (t : ℝ) := by rw [ht]; exact div_pos hK hden
    have htm : (t : ℝ) * K + t * |E| = K := by
      rw [← mul_add, ht]; exact div_mul_cancel₀ _ hden.ne'
    obtain ⟨z, hz⟩ := P.convex y xs t
    have hzk : ∀ k, P.gain k z = t * P.gain k y + (1 - t) * P.gain k xs := fun k => by
      simp only [BargainingProblem.gain, hz k]
      ring
    have hzle := hmax z
    simp only [BargainingProblem.nashProduct, hzk] at hzle
    have hE2 : -((t : ℝ) * (t * |E|)) ≤ t * (t * E) := by
      nlinarith [neg_abs_le E, mul_pos ht0 ht0]
    have hexp : (t * P.gain 0 y + (1 - t) * a) * (t * P.gain 1 y + (1 - t) * b) =
        a * b + t * K + t * (t * E) := by
      rw [hKdef, hE]
      ring
    rw [hexp] at hzle
    nlinarith [mul_pos (mul_pos ht0 ht0) hK]

/-! ### Comparative statics of risk aversion (O&R, §15.2.3, pp. 303–304) -/

/-- **Definition** (O&R, pp. 303–304). The preference relation represented by `v'` is *at least
as risk-averse* as the one represented by `v` if they agree on `X` and whenever `x ∼ L` (for
`v`) for an agreement `x` and a lottery `L`, then `x ≿' L`. (Lotteries are two-point
lotteries, as everywhere in this formalisation.) -/
def AtLeastAsRiskAverse (v' v : X → ℝ) : Prop :=
  (∀ x y : X, EUPref v (sure x) (sure y) ↔ EUPref v' (sure x) (sure y)) ∧
    ∀ (x : X) (L : Lottery2 X), EUIndiff v (sure x) L → EUPref v' (sure x) L

/-- Every preference relation is at least as risk-averse as itself. -/
theorem atLeastAsRiskAverse_refl (v : X → ℝ) : AtLeastAsRiskAverse v v :=
  ⟨fun _ _ => Iff.rfl, fun _ _ h => h.1⟩

/-- **Claim** (O&R, §15.2.3, p. 304). "At least as risk-averse" is equivalent to the standard
definition in terms of utility representations: when `v(X)` is convex (as for the utilities of
a bargaining problem, `BargainingProblem.convex_range_u`), `v'` is at least as risk-averse as
`v` iff `v' = ψ ∘ v` for some `ψ` strictly increasing and concave on `v(X)`. -/
theorem claim_15_2_c (v v' : X → ℝ) (hconv : Convex ℝ (Set.range v)) :
    AtLeastAsRiskAverse v' v ↔ ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Set.range v) ∧
      ConcaveOn ℝ (Set.range v) ψ ∧ ∀ x, v' x = ψ (v x) := by
  constructor
  · rintro ⟨hagree, hra⟩
    classical
    have hle : ∀ x y, v y ≤ v x ↔ v' y ≤ v' x := fun x y => by
      have := hagree x y
      simp only [EUPref, eu_sure] at this
      exact this
    have hwd : ∀ x y, v x = v y → v' x = v' y := fun x y h =>
      le_antisymm ((hle y x).1 h.le) ((hle x y).1 h.ge)
    let ψ : ℝ → ℝ := fun t => if h : ∃ x, v x = t then v' h.choose else 0
    have hψ : ∀ x, ψ (v x) = v' x := fun x => by
      simp only [ψ]
      split_ifs with h
      · exact hwd _ _ h.choose_spec
      · exact absurd ⟨x, rfl⟩ h
    refine ⟨ψ, ?_, ⟨hconv, ?_⟩, fun x => (hψ x).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      rw [hψ, hψ]
      by_contra hn
      exact absurd ((hle x y).2 (not_lt.1 hn)) (not_le.2 hxy)
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
      obtain ⟨z, hz⟩ := hconv ⟨x, rfl⟩ ⟨y, rfl⟩ ha hb hab
      obtain rfl : b = 1 - a := by linarith
      rw [← hz, hψ, hψ, hψ, smul_eq_mul, smul_eq_mul]
      have hind : EUIndiff v (sure z) (mix ⟨a, ha, by linarith⟩ x y) := by
        rw [euIndiff_iff, eu_sure, eu_mix, hz, smul_eq_mul, smul_eq_mul]
      have h1 := hra z _ hind
      simp only [EUPref, eu_sure, eu_mix] at h1
      exact h1
  · rintro ⟨ψ, hmono, hconc, he⟩
    refine ⟨fun x y => ?_, fun x L hL => ?_⟩
    · simp only [EUPref, eu_sure, he]
      exact (hmono.le_iff_le ⟨y, rfl⟩ ⟨x, rfl⟩).symm
    · obtain ⟨p, y, z⟩ := L
      rw [euIndiff_iff, eu_sure] at hL
      simp only [EUPref, eu_sure]
      simp only [Lottery2.eu, he] at hL ⊢
      have hp0 := unitInterval.nonneg p
      have hp1 := unitInterval.le_one p
      have h1 := hconc.2 ⟨y, rfl⟩ ⟨z, rfl⟩ hp0 (sub_nonneg.2 hp1) (by ring)
      simp only [smul_eq_mul] at h1
      rw [hL]
      exact h1

/-- **Bridge to MWG, Proposition 6.C.2(ii).** With `S = v(X) ⊆ ℝ` the set of utility levels,
`v'` is at least as risk-averse as `v` iff `v' = ψ ∘ v` where `ψ` (as a utility for money on
`S`) is more risk-averse than the identity in MWG's sense `MoreRiskAverseII S id ψ`. -/
theorem atLeastAsRiskAverse_iff_moreRiskAverseII (v v' : X → ℝ)
    (hconv : Convex ℝ (Set.range v)) :
    AtLeastAsRiskAverse v' v ↔ ∃ ψ : ℝ → ℝ,
      MWG.ChoiceUnderUncertainty.MoreRiskAverseII (Set.range v) id ψ ∧ ∀ x, v' x = ψ (v x) := by
  rw [claim_15_2_c v v' hconv]
  constructor
  · rintro ⟨ψ, h1, h2, h3⟩
    exact ⟨ψ, ⟨ψ, by rwa [Set.image_id], by rwa [Set.image_id], fun _ _ => rfl⟩, h3⟩
  · rintro ⟨ψ, ⟨φ, h1, h2, h3⟩, h4⟩
    rw [Set.image_id] at h1 h2
    exact ⟨φ, h1, h2, fun x => (h4 x).trans (h3 _ ⟨x, rfl⟩)⟩

/-- A concrete strictly more risk-averse relation: in the pie-splitting problem `trianglePie`,
the utility `√v₁` is at least as risk-averse as the risk-neutral `v₁`. -/
theorem trianglePie_sqrt_atLeastAsRiskAverse :
    AtLeastAsRiskAverse (fun v => √(trianglePie.u 0 v)) (trianglePie.u 0) := by
  have hconv := trianglePie.convex_range_u 0
  have hsub : Set.range (trianglePie.u 0) ⊆ Set.Ici 0 := by
    rintro _ ⟨v, rfl⟩
    exact v.2.1
  refine (claim_15_2_c _ _ hconv).2 ⟨Real.sqrt, ?_, ?_, fun _ => rfl⟩
  · intro s hs t _ hst
    exact Real.sqrt_lt_sqrt (hsub hs) hst
  · exact Real.strictConcaveOn_sqrt.concaveOn.subset hsub hconv

/-- ... and not conversely: `v₁` is not at least as risk-averse as `√v₁`. -/
theorem trianglePie_not_atLeastAsRiskAverse :
    ¬ AtLeastAsRiskAverse (trianglePie.u 0) (fun v => √(trianglePie.u 0 v)) := by
  rintro ⟨-, hra⟩
  -- `(1/4, 0) ∼ ½ · (1, 0) ⊕ ½ · (0, 0)` under `√v₁`, but `1/4 < 1/2` under `v₁`
  let q : triangle := ⟨fun k => if k = 0 then 1 / 4 else 0, by simp [triangle]; norm_num⟩
  have h := hra q (mix ⟨1 / 2, by norm_num, by norm_num⟩ (triangleVertex 0) trianglePie.D) (by
    rw [euIndiff_iff, eu_sure, eu_mix]
    simp only [q, triangleVertex, trianglePie]
    norm_num)
  simp only [EUPref, eu_sure, eu_mix, q, triangleVertex, trianglePie] at h
  norm_num at h

/-- **Proposition 304.1** (O&R, p. 304). Let `x` and `x'` be the Nash solutions of
`⟨X, D, ≿₁, ≿₂⟩` (`P`) and `⟨X, D, ≿'₁, ≿₂⟩` (`Q`: same disagreement outcome, same `≿₂`), where
`≿'₁` is at least as risk-averse as `≿₁`. Then `x ≿₁ x'`. (Players `0, 1` are O&R's `1, 2`.)
Book gap E5: the step from `z ≻₁ p · x'` to `z ≻'₁ p · x'` is made through `z ∼₁ q · x'` with
`q > p`. -/
theorem proposition_304_1 [TopologicalSpace X] (P Q : BargainingProblem X) (hD : Q.D = P.D)
    (h2 : ∀ L M, P.Pref 1 L M ↔ Q.Pref 1 L M) (hra : AtLeastAsRiskAverse (Q.u 0) (P.u 0))
    {x x' : X} (hx : IsNashSolution P x) (hx' : IsNashSolution Q x') :
    P.Pref 0 (sure x) (sure x') := by
  rw [BargainingProblem.pref_iff, eu_sure, eu_sure]
  by_contra hlt'
  have hlt : P.u 0 x < P.u 0 x' := not_le.1 hlt'
  have hxpos := hx.gain_pos
  have hQpos := hx'.gain_pos
  -- `x' ≻₂ D` transfers from `Q` to `P`
  have hb' : 0 < P.gain 1 x' := by
    have hQs : Q.Strict 1 (sure x') (sure Q.D) := by
      rw [BargainingProblem.strict_iff, eu_sure, eu_sure]
      exact sub_pos.1 (hQpos 1)
    rw [hD] at hQs
    have hPs : P.Strict 1 (sure x') (sure P.D) :=
      ⟨(h2 _ _).2 hQs.1, fun h => hQs.2 ((h2 _ _).1 h)⟩
    rw [BargainingProblem.strict_iff, eu_sure, eu_sure] at hPs
    exact sub_pos.2 hPs
  have ha := hxpos 0
  have hb := hxpos 1
  have hga : P.gain 0 x < P.gain 0 x' := by
    simp only [BargainingProblem.gain]
    linarith
  have ha' : 0 < P.gain 0 x' := ha.trans hga
  -- the Nash product of `x` is strictly larger than that of `x'`
  have hmax := (isNashSolution_iff_isMax P x).1 hx
  have hprod : P.nashProduct x' < P.nashProduct x := by
    refine lt_of_le_of_ne (hmax x') fun heq => ?_
    have hx'max : ∀ z, P.nashProduct z ≤ P.nashProduct x' := fun z => heq ▸ hmax z
    rw [P.eq_of_isMax hx'max hmax] at hga
    exact lt_irrefl _ hga
  simp only [BargainingProblem.nashProduct] at hprod
  -- the midpoint agreement `z ∼ᵢ ½ · x' ⊕ ½ · x`
  obtain ⟨z, hz⟩ := P.convex x x' ⟨1 / 2, by norm_num, by norm_num⟩
  have hzk : ∀ k, P.gain k z = (P.gain k x + P.gain k x') / 2 := fun k => by
    simp only [BargainingProblem.gain, hz k]
    ring
  set a := P.gain 0 x
  set b := P.gain 1 x
  set a' := P.gain 0 x'
  set b' := P.gain 1 x'
  have hz0 : P.gain 0 z < a' := by rw [hzk]; linarith
  have hz0p : 0 < P.gain 0 z := by rw [hzk]; linarith
  have hz1p : 0 < P.gain 1 z := by rw [hzk]; linarith
  -- quasi-concavity of `v₁ v₂`: `u(z)` has a larger product than `u(x')`
  have hzprod : a' * b' < P.gain 0 z * P.gain 1 z := by
    rw [hzk, hzk]
    have hsq : (2 * (a' * b')) ^ 2 < (a * b' + a' * b) ^ 2 := by
      nlinarith [sq_nonneg (a * b' - a' * b), mul_lt_mul_of_pos_right hprod (mul_pos ha' hb')]
    have hcross : 2 * (a' * b') < a * b' + a' * b :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    nlinarith
  -- `r = u₂(x')/u₂(z) < q = u₁(z)/u₁(x') < 1`, and `p` between them
  set q := P.gain 0 z / a' with hq
  set r := b' / P.gain 1 z with hr
  have hq1 : q < 1 := (div_lt_one ha').2 hz0
  have hr0 : 0 ≤ r := div_nonneg hb'.le hz1p.le
  have hrq : r < q := by
    rw [hq, hr, div_lt_div_iff₀ hz1p ha']
    linarith
  obtain ⟨p, hp⟩ : ∃ p : unitInterval, (p : ℝ) = (r + q) / 2 :=
    ⟨⟨(r + q) / 2, by linarith, by linarith⟩, rfl⟩
  have hpr : r < p := by rw [hp]; linarith
  have hpq : (p : ℝ) < q := by rw [hp]; linarith
  -- `(z, p)` is an objection of player 2 to `x'` in `⟨X, D, ≿'₁, ≿₂⟩`
  have hobjP : P.Strict 1 (P.pD p z) (sure x') := by
    rw [BargainingProblem.strict_iff, eu_sure, BargainingProblem.eu_pD]
    rw [hr, div_lt_iff₀ hz1p] at hpr
    simp only [b', BargainingProblem.gain] at hpr
    nlinarith
  have hobjQ : Q.Strict 1 (Q.pD p z) (sure x') := by
    unfold BargainingProblem.pD
    rw [hD]
    exact ⟨(h2 _ _).1 hobjP.1, fun h => hobjP.2 ((h2 _ _).2 h)⟩
  have hcounter := hx' 1 0 (by decide) p z hobjQ
  rw [BargainingProblem.pref_iff, eu_sure, BargainingProblem.eu_pD, hD] at hcounter
  -- but `z ∼₁ q · x'`, so `z ≿'₁ q · x' ≻'₁ p · x'`
  have hq0 : 0 ≤ q := div_nonneg hz0p.le ha'.le
  have hind : EUIndiff (P.u 0) (sure z) (mix ⟨q, hq0, hq1.le⟩ x' P.D) := by
    rw [euIndiff_iff, eu_sure, eu_mix]
    have hqa : q * a' = P.gain 0 z := by rw [hq]; exact div_mul_cancel₀ _ ha'.ne'
    simp only [a', BargainingProblem.gain] at hqa
    simp only
    linarith
  have hQra := hra.2 z _ hind
  simp only [EUPref, eu_sure, eu_mix] at hQra
  have hw : 0 < Q.u 0 x' - Q.u 0 P.D := by
    have := hQpos 0
    simp only [BargainingProblem.gain, hD] at this
    exact this
  nlinarith [mul_lt_mul_of_pos_right hpq hw]

/-- The hypotheses of Proposition 304.1 have an instance (any problem compared with itself). -/
theorem proposition_304_1_instance :
    trianglePie.D = trianglePie.D ∧ (∀ L M, trianglePie.Pref 1 L M ↔ trianglePie.Pref 1 L M) ∧
      AtLeastAsRiskAverse (trianglePie.u 0) (trianglePie.u 0) ∧
      IsNashSolution trianglePie triangleHalf :=
  ⟨rfl, fun _ _ => Iff.rfl, atLeastAsRiskAverse_refl _, trianglePie_isNashSolution⟩

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The axioms PAR, SYM, IIA and the axiomatic characterization (O&R, §15.3.1–15.3.2, pp. 305–308)

* **PAR** (`SatisfiesPAR`, in the book's preference language; utility form
  `satisfiesPAR_iff`). The Nash solution satisfies PAR (`claim_15_3_a`).
* **Definition 305.1**: symmetry functions and symmetric problems (`IsSymmetryFunction`,
  `IsSymmetric`, `definition_305_1`); lotteries are mapped prize by prize (`Lottery2.map`).
  The pie example (`claim_15_3_b`): the triangle pie is symmetric under `(x₁, x₂) ↦ (x₂, x₁)`.
* **SYM** (`SatisfiesSYM`) and **Lemma 306.1** (`lemma_306_1`): the Nash solution satisfies
  SYM. Book error E1 is corrected: the proof shows that `φ(x*)` satisfies (301.3) for the
  original problem `⟨X, D, ≿₁, ≿₂⟩` (not `⟨X, D, ≿₂, ≿₁⟩`), and concludes `φ(x*) = x*` from the
  uniqueness half of Proposition 302.1(b), which the book uses without citing it.
* **IIA** in O&R's preference-modification form (`IsIIAModification`, `SatisfiesIIA`). Book
  gap E10: a bargaining solution is defined only on bargaining problems, so the modified tuple
  `⟨X, D, ≿'ᵢ, ≿ⱼ⟩` is required to be a bargaining problem (it is a `BargainingProblem`).
  The two remarks of p. 306 (`claim_15_3_c`: fewer objections of `i`; `claim_15_3_d`: `i`'s
  ability to counterobject is unchanged) and **Lemma 307.1** (`lemma_307_1`), with the index
  slip E2 of its proof corrected (the proof is for a general player `i`).
* **Proposition 307.2** (`proposition_307_2`): the Nash solution is the only bargaining solution
  satisfying PAR, SYM and IIA. Step 1: `proposition_307_2_step1_sum`,
  `proposition_307_2_step1`. Step 2 (`proposition_307_2_step2`) uses the auxiliary
  preferences `≿'₁, ≿'₂` of p. 308, built explicitly from the efficient frontier
  (`BargainingProblem.frontier`, `BargainingProblem.step2Problem`): they are completely
  determined by the book's conditions (`claim_15_3_e`), form a bargaining problem whose utility
  set is the triangle `{v ≥ 0, v₁ + v₂ ≤ 2}` (`claim_15_3_f`), which is symmetric
  (`claim_15_3_g`), and the two pairs of problems to which IIA is applied satisfy its
  hypotheses (`claim_15_3_h`). Book gap E3 is filled: the intermediate tuple
  `⟨X, D, ≿₁, ≿'₂⟩` is proved to be a bargaining problem (`step2Mid`, convexity through the
  concavity of the frontier, `BargainingProblem.midBound_concave`).
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

/-! ### PAR -/

/-- **PAR** (O&R, p. 305). There is no agreement `x` with `x ≿ᵢ F(X, D, ≿₁, ≿₂)` for both
players, strictly for at least one. -/
def SatisfiesPAR (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
    ¬ ∃ x, (∀ i, P.Pref i (sure x) (sure (F X P))) ∧ ∃ i, P.Strict i (sure x) (sure (F X P))

/-- PAR in utility form: the solution is strongly Pareto efficient on every problem. -/
theorem satisfiesPAR_iff (F : BargainingSolution.{u}) :
    SatisfiesPAR F ↔ ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
      P.IsStronglyEfficient (F X P) := by
  simp only [SatisfiesPAR, BargainingProblem.IsStronglyEfficient, BargainingProblem.pref_iff,
    BargainingProblem.strict_iff, eu_sure]

/-- The Nash solution is strongly Pareto efficient. -/
theorem BargainingProblem.nashSolution_isStronglyEfficient [TopologicalSpace X]
    (P : BargainingProblem X) : P.IsStronglyEfficient P.nashSolution := by
  rintro ⟨y, hle, k, hk⟩
  have hpos := P.nashSolution_spec.gain_pos
  obtain ⟨l, hlk⟩ : ∃ l : Fin 2, l ≠ k := by
    fin_cases k
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
  have h1 : P.gain k P.nashSolution < P.gain k y := by
    simp only [BargainingProblem.gain]; linarith
  have h2 : P.gain l P.nashSolution ≤ P.gain l y := by
    simp only [BargainingProblem.gain]; linarith [hle l]
  have hmax := P.nashProduct_le_nashSolution y
  rw [P.nashProduct_eq hlk, P.nashProduct_eq hlk] at hmax
  nlinarith [hpos k, hpos l]

/-- **Claim** (O&R, §15.3.1, p. 305). The Nash solution satisfies PAR ("immediate from
Proposition 302.1a"). -/
theorem claim_15_3_a : SatisfiesPAR nashBargainingSolution.{u} :=
  (satisfiesPAR_iff _).2 fun _ _ P => P.nashSolution_isStronglyEfficient

/-! ### Definition 305.1: symmetric bargaining problems -/

/-- The lottery `φ(L)`: each prize `x` of `L` replaced by `φ(x)` (O&R, p. 305). -/
def Lottery2.map (φ : X → X) (L : Lottery2 X) : Lottery2 X :=
  ⟨L.prob, φ L.first, φ L.second⟩

theorem Lottery2.eu_map (v : X → ℝ) (φ : X → X) (L : Lottery2 X) :
    (L.map φ).eu v = L.eu (v ∘ φ) :=
  rfl

theorem Lottery2.map_sure (φ : X → X) (x : X) : (sure x).map φ = sure (φ x) :=
  rfl

theorem BargainingProblem.map_pD [TopologicalSpace X] (P : BargainingProblem X) (φ : X → X)
    (hD : φ P.D = P.D) (p : unitInterval) (x : X) : (P.pD p x).map φ = P.pD p (φ x) := by
  simp only [BargainingProblem.pD, mix, Lottery2.map, hD]

/-- **Definition 305.1** (O&R, p. 305). `φ : X → X` is a symmetry function of `P`: `φ(D) = D`,
`φ(x) = y` iff `φ(y) = x`, and `L₁ ≿ᵢ L₂` iff `φ(L₁) ≿ⱼ φ(L₂)` for `i ≠ j` and all (two-point)
lotteries `L₁, L₂`. -/
def IsSymmetryFunction [TopologicalSpace X] (P : BargainingProblem X) (φ : X → X) : Prop :=
  φ P.D = P.D ∧ (∀ x y, φ x = y ↔ φ y = x) ∧
    ∀ i j : Fin 2, j ≠ i → ∀ L M : Lottery2 X, P.Pref i L M ↔ P.Pref j (L.map φ) (M.map φ)

/-- **Definition 305.1** (O&R, p. 305). A bargaining problem is symmetric if it has a symmetry
function. -/
def IsSymmetric [TopologicalSpace X] (P : BargainingProblem X) : Prop :=
  ∃ φ, IsSymmetryFunction P φ

/-- **Definition 305.1** (O&R, p. 305), name of the book item. -/
theorem definition_305_1 [TopologicalSpace X] (P : BargainingProblem X) :
    IsSymmetric P ↔ ∃ φ : X → X, φ P.D = P.D ∧ (∀ x y, φ x = y ↔ φ y = x) ∧
      ∀ i j : Fin 2, j ≠ i → ∀ L M : Lottery2 X, P.Pref i L M ↔ P.Pref j (L.map φ) (M.map φ) :=
  Iff.rfl

theorem IsSymmetryFunction.involutive [TopologicalSpace X] {P : BargainingProblem X}
    {φ : X → X} (h : IsSymmetryFunction P φ) (x : X) : φ (φ x) = x :=
  (h.2.1 x (φ x)).1 rfl

/-- The swap `(v₀, v₁) ↦ (v₁, v₀)` of the triangle pie. -/
def triangleSwap (v : triangle) : triangle :=
  ⟨fun k => v.1 k.rev, by
    obtain ⟨h0, h1, h2⟩ := v.2
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith⟩

/-- **Claim** (O&R, §15.3.1, p. 305). Splitting a pie between two risk-neutral players who get
nothing on disagreement is a symmetric problem, with symmetry function
`φ(x₁, x₂) = (x₂, x₁)`. (The agreement set is the triangle `{x ≥ 0, x₁ + x₂ ≤ 1}`, so that
Definition 300.1 holds.) -/
theorem claim_15_3_b : IsSymmetryFunction trianglePie triangleSwap := by
  have hu : ∀ i j : Fin 2, j ≠ i → ∀ v, trianglePie.u j (triangleSwap v) = trianglePie.u i v := by
    intro i j hji v
    fin_cases i <;> fin_cases j <;> simp at hji <;> rfl
  refine ⟨Subtype.ext (funext fun k => rfl), fun x y => ?_, fun i j hji L M => ?_⟩
  · have hinv : ∀ v, triangleSwap (triangleSwap v) = v := fun v =>
      Subtype.ext (funext fun k => by simp [triangleSwap])
    constructor
    · rintro rfl; exact hinv x
    · rintro rfl; exact hinv y
  · simp only [BargainingProblem.pref_iff, Lottery2.eu, Lottery2.map, hu i j hji]

/-- The triangle pie is a symmetric bargaining problem. -/
theorem trianglePie_isSymmetric : IsSymmetric trianglePie :=
  ⟨triangleSwap, claim_15_3_b⟩

/-! ### SYM and Lemma 306.1 -/

/-- **SYM** (O&R, p. 305). If `⟨X, D, ≿₁, ≿₂⟩` is symmetric with symmetry function `φ` then
`φ(F(X, D, ≿₁, ≿₂)) = F(X, D, ≿₁, ≿₂)`. -/
def SatisfiesSYM (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X) (φ : X → X),
    IsSymmetryFunction P φ → φ (F X P) = F X P

/-- The image under a symmetry function of the Nash solution satisfies (301.3) for the same
problem `⟨X, D, ≿₁, ≿₂⟩` (book error E1: the book writes `⟨X, D, ≿₂, ≿₁⟩`). -/
theorem IsSymmetryFunction.isNashSolution [TopologicalSpace X] {P : BargainingProblem X}
    {φ : X → X} (h : IsSymmetryFunction P φ) {xs : X} (hxs : IsNashSolution P xs) :
    IsNashSolution P (φ xs) := by
  intro i j hji p x hobj
  have hsym := h.2.2
  by_contra hno
  -- `(φ x, p)` is an objection of `j` to `x*` without counterobjection by `i`
  have hobj' : P.Strict j (P.pD p (φ x)) (sure xs) := by
    refine ⟨?_, ?_⟩
    · have := (hsym i j hji _ _).1 hobj.1
      rwa [P.map_pD φ h.1, Lottery2.map_sure, h.involutive] at this
    · intro hc
      apply hobj.2
      rw [hsym i j hji, P.map_pD φ h.1, Lottery2.map_sure, h.involutive]
      exact hc
  have hc := hxs j i (Ne.symm hji) p (φ x) hobj'
  apply hno
  have := (hsym i j hji _ _).1 hc
  rwa [P.map_pD φ h.1, Lottery2.map_sure, h.involutive] at this

/-- **Lemma 306.1** (O&R, p. 306). The Nash solution satisfies SYM: for a symmetric problem
with symmetry function `φ`, `φ(x*) = x*`. (The last step uses the uniqueness half of
Proposition 302.1(b), which the book does not cite.) -/
theorem lemma_306_1 : SatisfiesSYM nashBargainingSolution.{u} := by
  intro X _ P φ h
  exact (P.eq_nashSolution (h.isNashSolution P.nashSolution_spec))

/-- The Nash solution of the triangle pie is fixed by the swap (SYM on `claim_15_3_b`). -/
theorem trianglePie_nashSolution_swap :
    triangleSwap trianglePie.nashSolution = trianglePie.nashSolution :=
  lemma_306_1 _ trianglePie triangleSwap claim_15_3_b

/-! ### IIA and Lemma 307.1 -/

/-- The hypotheses of **IIA** (O&R, p. 306): `Q = ⟨X, D, ≿'ᵢ, ≿ⱼ⟩` is a bargaining problem
(book gap E10) with the same `D` and the same `≿ⱼ` as `P = ⟨X, D, ≿ᵢ, ≿ⱼ⟩`, `≿'ᵢ` agrees with
`≿ᵢ` on `X`, and (with `x*` given)
* if `x ≿ᵢ x*` and `p · x ∼ᵢ x*` then `p · x ≾'ᵢ x*`;
* if `x ≾ᵢ x*` and `x ∼ᵢ p · x*` then `x ∼'ᵢ p · x*`.
(`P.pD p x = Q.pD p x`, as `D` is the same.) -/
def IsIIAModification [TopologicalSpace X] (P Q : BargainingProblem X) (i : Fin 2) (xs : X) :
    Prop :=
  Q.D = P.D ∧ (∀ j : Fin 2, j ≠ i → ∀ L M, Q.Pref j L M ↔ P.Pref j L M) ∧
    (∀ x y : X, Q.Pref i (sure x) (sure y) ↔ P.Pref i (sure x) (sure y)) ∧
    (∀ (x : X) (p : unitInterval), P.Pref i (sure x) (sure xs) →
      P.Indiff i (P.pD p x) (sure xs) → Q.Pref i (sure xs) (P.pD p x)) ∧
    ∀ (x : X) (p : unitInterval), P.Pref i (sure xs) (sure x) →
      P.Indiff i (sure x) (P.pD p xs) → Q.Indiff i (sure x) (P.pD p xs)

/-- **IIA** (O&R, p. 306). If `x* = F(X, D, ≿ᵢ, ≿ⱼ)` and `≿'ᵢ` satisfies the hypotheses of
`IsIIAModification` then `F(X, D, ≿ᵢ, ≿ⱼ) = F(X, D, ≿'ᵢ, ≿ⱼ)`. -/
def SatisfiesIIA (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P Q : BargainingProblem X) (i : Fin 2),
    IsIIAModification P Q i (F X P) → F X P = F X Q

theorem BargainingProblem.pD_eq [TopologicalSpace X] {P Q : BargainingProblem X}
    (hD : Q.D = P.D) (p : unitInterval) (x : X) : Q.pD p x = P.pD p x := by
  simp only [BargainingProblem.pD, hD]

/-- **Claim** (O&R, §15.3.1, p. 306). Under the IIA modification fewer pairs `(x, p)` are
objections of player `i`: every objection of `i` to `x*` in `⟨X, D, ≿'ᵢ, ≿ⱼ⟩` is one in
`⟨X, D, ≿ᵢ, ≿ⱼ⟩`. -/
theorem claim_15_3_c [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2} {xs : X}
    (h : IsIIAModification P Q i xs) (x : X) (p : unitInterval) :
    IsObjection Q i xs x p → IsObjection P i xs x p := by
  obtain ⟨hD, -, hX, h1, -⟩ := h
  intro hQ
  unfold IsObjection at hQ ⊢
  rw [BargainingProblem.pD_eq hD] at hQ
  simp only [BargainingProblem.strict_iff, BargainingProblem.pD, eu_mix, eu_sure] at hQ ⊢
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hQD : Q.u i P.D ≤ Q.u i xs := hD ▸ Q.disagree_le i xs
  have hQx : Q.u i xs < Q.u i x := by
    by_contra hn
    have := mul_le_mul_of_nonneg_left (not_lt.1 hn) hp0
    have := mul_le_mul_of_nonneg_left hQD (sub_nonneg.2 hp1)
    linarith
  have hPx : P.u i xs < P.u i x := by
    have h' := hX xs x
    simp only [BargainingProblem.pref_iff, eu_sure] at h'
    by_contra hn
    exact absurd (h'.2 (not_lt.1 hn)) (not_le.2 hQx)
  by_contra hle
  have hle' := not_lt.1 hle
  have hPD := P.disagree_le i xs
  have hg : 0 < P.u i x - P.u i P.D := by linarith
  set q : ℝ := (P.u i xs - P.u i P.D) / (P.u i x - P.u i P.D) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hg.le
  have hq1 : q ≤ 1 := (div_le_one hg).2 (by linarith)
  have hqm : q * (P.u i x - P.u i P.D) = P.u i xs - P.u i P.D := div_mul_cancel₀ _ hg.ne'
  have hb := h1 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hPx.le))
    ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
  simp only [BargainingProblem.pref_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
  -- `q ≥ p` and `q · x ≾'ᵢ x*` contradict `p · x ≻'ᵢ x*`
  have hqp : (p : ℝ) ≤ q := by
    by_contra hn
    have := mul_lt_mul_of_pos_right (not_le.1 hn) hg
    linarith
  have := mul_le_mul_of_nonneg_right hqp (by linarith : (0 : ℝ) ≤ Q.u i x - Q.u i P.D)
  linarith

/-- **Claim** (O&R, §15.3.1, p. 306). Player `i`'s ability to counterobject is unchanged by the
IIA modification: if `x* ≻ᵢ D` (true for the Nash solution) then for every `x ≾ᵢ x*` and every
`p`, `p · x* ≿ᵢ x` iff `p · x* ≿'ᵢ x`. -/
theorem claim_15_3_d [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2} {xs : X}
    (h : IsIIAModification P Q i xs) (hpos : P.u i P.D < P.u i xs) (x : X)
    (hx : P.Pref i (sure xs) (sure x)) (p : unitInterval) :
    IsCounterobjection P i xs x p ↔ IsCounterobjection Q i xs x p := by
  obtain ⟨hD, -, hX, -, h2⟩ := h
  unfold IsCounterobjection
  rw [BargainingProblem.pD_eq hD]
  rw [BargainingProblem.pref_iff, eu_sure, eu_sure] at hx
  have hPD := P.disagree_le i x
  have hg : 0 < P.u i xs - P.u i P.D := by linarith
  set q : ℝ := (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hg.le
  have hq1 : q ≤ 1 := (div_le_one hg).2 (by linarith)
  have hqm : q * (P.u i xs - P.u i P.D) = P.u i x - P.u i P.D := div_mul_cancel₀ _ hg.ne'
  have hb := h2 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hx))
    ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
  simp only [BargainingProblem.indiff_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
  have hQpos : Q.u i P.D < Q.u i xs := by
    have h' := hX P.D xs
    simp only [BargainingProblem.pref_iff, eu_sure] at h'
    by_contra hn
    exact absurd (h'.1 (not_lt.1 hn)) (not_le.2 hpos)
  have hQg : 0 < Q.u i xs - Q.u i P.D := by linarith
  simp only [BargainingProblem.pref_iff, BargainingProblem.pD, eu_mix, eu_sure]
  constructor
  · intro hc
    have hqp : q ≤ p := by
      by_contra hn
      have := mul_lt_mul_of_pos_right (not_le.1 hn) hg
      linarith
    have := mul_le_mul_of_nonneg_right hqp hQg.le
    linarith
  · intro hc
    have hqp : q ≤ p := by
      by_contra hn
      have := mul_lt_mul_of_pos_right (not_le.1 hn) hQg
      linarith
    have := mul_le_mul_of_nonneg_right hqp hg.le
    linarith

/-- In `Fin 2`, two indices different from a third coincide. -/
theorem fin2_eq_of_ne {i j k : Fin 2} (hj : j ≠ i) (hk : k ≠ i) : j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- **Lemma 307.1** (O&R, p. 307), for one problem: if `≿'ᵢ` satisfies the hypotheses of IIA
for the Nash solution `x*` of `⟨X, D, ≿ᵢ, ≿ⱼ⟩`, then `x*` is the Nash solution of
`⟨X, D, ≿'ᵢ, ≿ⱼ⟩`. (Book error E2: the proof's `⟨X, D, ≿'₁, ≿₂⟩` is `⟨X, D, ≿'ᵢ, ≿ⱼ⟩`.) -/
theorem nashSolution_eq_of_isIIAModification [TopologicalSpace X] {P Q : BargainingProblem X}
    {i : Fin 2} (h : IsIIAModification P Q i P.nashSolution) :
    P.nashSolution = Q.nashSolution := by
  set xs := P.nashSolution
  have hN := (claim_15_2_a P xs).1 P.nashSolution_spec
  refine Q.eq_nashSolution ((claim_15_2_a Q xs).2 fun k l hlk x p hobj => ?_)
  by_cases hki : k = i
  · subst hki
    -- an objection of `i` in `Q` is one in `P`; `l`'s counterobjection is unchanged
    have hc := hN k l hlk x p (claim_15_3_c h x p hobj)
    unfold IsCounterobjection at hc ⊢
    rw [BargainingProblem.pD_eq h.1]
    exact (h.2.1 l hlk _ _).2 hc
  · have hli : l = i := by
      by_contra hli
      exact hlk (fin2_eq_of_ne hli hki)
    subst hli
    -- an objection of `k ≠ i` is unchanged; `i`'s counterobjection survives (`claim_15_3_d`)
    have hobjP : IsObjection P k xs x p := by
      unfold IsObjection at hobj ⊢
      rw [BargainingProblem.pD_eq h.1] at hobj
      exact ⟨(h.2.1 k hki _ _).1 hobj.1, fun hc => hobj.2 ((h.2.1 k hki _ _).2 hc)⟩
    have hc := hN k l hlk x p hobjP
    have hpos : P.u l P.D < P.u l xs := sub_pos.1 (P.nashSolution_spec.gain_pos l)
    have hx : P.Pref l (sure xs) (sure x) := by
      have hc' := hc
      unfold IsCounterobjection at hc'
      rw [BargainingProblem.pref_iff, BargainingProblem.eu_pD, eu_sure] at hc'
      rw [BargainingProblem.pref_iff, eu_sure, eu_sure]
      have hp0 := unitInterval.nonneg p
      have hp1 := unitInterval.le_one p
      have := mul_le_mul_of_nonneg_left hpos.le (sub_nonneg.2 hp1)
      linarith
    exact (claim_15_3_d h hpos x hx p).1 hc

/-- **Lemma 307.1** (O&R, p. 307). The Nash solution satisfies IIA. -/
theorem lemma_307_1 : SatisfiesIIA nashBargainingSolution.{u} :=
  fun _ _ _ _ _ h => nashSolution_eq_of_isIIAModification h

/-! ### Proposition 307.2, Step 1 -/

/-- The probability `1 / (2 − p)` of Step 1 (O&R, p. 307). -/
noncomputable def stepOneProb (p : unitInterval) : unitInterval :=
  ⟨1 / (2 - p), div_nonneg zero_le_one (by linarith [unitInterval.le_one p]),
    (div_le_one (by linarith [unitInterval.le_one p])).2 (by linarith [unitInterval.le_one p])⟩

theorem stepOneProb_val (p : unitInterval) : (stepOneProb p : ℝ) = 1 / (2 - p) :=
  rfl

/-- **Proposition 307.2, Step 1** (O&R, p. 307), first part: with vNM utilities normalised by
`uᵢ(x*) = 1` and `uᵢ(D) = 0` (any representation `Q` of the problem), `u₁(y) + u₂(y) ≤ 2` for
every agreement `y`. -/
theorem proposition_307_2_step1_sum [TopologicalSpace X] (P Q : BargainingProblem X)
    (hPQ : SamePrefs P Q) (h1 : ∀ i, Q.u i P.nashSolution = 1) (h0 : ∀ i, Q.u i Q.D = 0)
    (y : X) : Q.u 0 y + Q.u 1 y ≤ 2 := by
  rw [nashSolution_congr hPQ] at h1
  have h := (claim_15_2_b Q Q.nashSolution Q.nashSolution_spec).2.2.2 _ ⟨y, rfl⟩
  simp only [BargainingProblem.uvec, BargainingProblem.d, h1, h0, sub_zero, div_one] at h
  exact h

/-- **Proposition 307.2, Step 1** (O&R, p. 307). If `x*` is the Nash solution and
`x ∼ᵢ p · x*` then `[1/(2 − p)] · x ≾ⱼ x*`. -/
theorem proposition_307_2_step1 [TopologicalSpace X] (P : BargainingProblem X) {i j : Fin 2}
    (hji : j ≠ i) (x : X) (p : unitInterval) (h : P.Indiff i (sure x) (P.pD p P.nashSolution)) :
    P.Pref j (sure P.nashSolution) (P.pD (stepOneProb p) x) := by
  set xs := P.nashSolution
  have hb := (claim_15_2_b P xs P.nashSolution_spec).2.2.2 _ ⟨x, rfl⟩
  have hpos := P.nashSolution_spec.gain_pos
  rw [BargainingProblem.indiff_iff, eu_sure, BargainingProblem.eu_pD] at h
  rw [BargainingProblem.pref_iff, eu_sure, BargainingProblem.eu_pD, stepOneProb_val]
  simp only [BargainingProblem.uvec, BargainingProblem.d] at hb
  have hp1 := unitInterval.le_one p
  have h2p : 0 < 2 - (p : ℝ) := by linarith
  -- the normalised utilities: `vᵢ(x) = p`, so `vⱼ(x) ≤ 2 − p`
  have hvi : (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) = p := by
    have hg : P.u i xs - P.u i P.D ≠ 0 := (hpos i).ne'
    rw [div_eq_iff hg]
    linear_combination h
  have hsum : (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) +
      (P.u j x - P.u j P.D) / (P.u j xs - P.u j P.D) ≤ 2 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · exact hb
    · simpa [add_comm] using hb
    · exact absurd rfl hji
  rw [hvi] at hsum
  have hvj : (P.u j x - P.u j P.D) ≤ (2 - p) * (P.u j xs - P.u j P.D) := by
    have := (div_le_iff₀ (hpos j)).1 (by linarith : (P.u j x - P.u j P.D) /
      (P.u j xs - P.u j P.D) ≤ 2 - p)
    exact this
  have key : 1 / (2 - (p : ℝ)) * (P.u j x - P.u j P.D) ≤ P.u j xs - P.u j P.D := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2p]
    linarith
  linarith

/-! ### Proposition 307.2, Step 2: normalised utilities and the efficient frontier -/

theorem fin2_rev_ne (i : Fin 2) : i.rev ≠ i := by
  fin_cases i <;> decide

theorem fin2_rev_eq {i j : Fin 2} (h : j ≠ i) : i.rev = j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem fin2_cases {i j : Fin 2} (h : j ≠ i) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- A bargaining problem with the same disagreement outcome as `P` and utilities `w` that
order the agreements as `P` does (each `≿'ᵢ` agrees with `≿ᵢ` on `X`); only continuity and
convexity have to be checked. -/
def ofOrderEquiv (w : Fin 2 → X → ℝ) (hcont : ∀ i, Continuous (w i))
    (hord : ∀ i x y, w i x ≤ w i y ↔ P.u i x ≤ P.u i y)
    (hconv : ∀ x y : X, ∀ p : unitInterval, ∃ z, ∀ i, w i z = p * w i x + (1 - p) * w i y) :
    BargainingProblem X where
  D := P.D
  u := w
  compact := P.compact
  continuous := hcont
  disagree_le i x := (hord i _ _).2 (P.disagree_le i x)
  exists_gt := by
    obtain ⟨x, hx⟩ := P.exists_gt
    exact ⟨x, fun i => not_le.1 fun h => absurd ((hord i _ _).1 h) (not_le.2 (hx i))⟩
  convex := hconv
  nonredundant x x' h := P.nonredundant x x' fun i =>
    le_antisymm ((hord i _ _).1 (h i).le) ((hord i _ _).1 (h i).ge)
  best i := by
    obtain ⟨b, hb, hu⟩ := P.best i
    exact ⟨b, fun x => (hord i _ _).2 (hb x), fun b' hb' => hu b' fun x => (hord i _ _).1 (hb' x)⟩
  best_other i j hji b hb := by
    have := P.best_other i j hji b fun x => (hord i _ _).1 (hb x)
    exact le_antisymm ((hord j _ _).2 this.le) ((hord j _ _).2 this.ge)

theorem gain_nash_pos (i : Fin 2) : 0 < P.gain i P.nashSolution :=
  P.nashSolution_spec.gain_pos i

/-- The normalised utilities `vᵢ(x) = (uᵢ(x) − uᵢ(D)) / (uᵢ(x*) − uᵢ(D))` of p. 307:
`vᵢ(D) = 0` and `vᵢ(x*) = 1`. -/
noncomputable def normU (i : Fin 2) (x : X) : ℝ :=
  P.gain i x / P.gain i P.nashSolution

theorem normU_D (i : Fin 2) : P.normU i P.D = 0 := by
  simp [normU, gain]

theorem normU_nash (i : Fin 2) : P.normU i P.nashSolution = 1 :=
  div_self (P.gain_nash_pos i).ne'

theorem normU_nonneg (i : Fin 2) (x : X) : 0 ≤ P.normU i x :=
  div_nonneg (P.gain_nonneg i x) (P.gain_nash_pos i).le

theorem normU_le_iff (i : Fin 2) (x y : X) :
    P.normU i x ≤ P.normU i y ↔ P.u i x ≤ P.u i y := by
  rw [normU, normU, div_le_div_iff_of_pos_right (P.gain_nash_pos i)]
  simp only [gain, sub_le_sub_iff_right]

theorem normU_eq_iff (i : Fin 2) (x y : X) : P.normU i x = P.normU i y ↔ P.u i x = P.u i y := by
  rw [le_antisymm_iff, le_antisymm_iff, P.normU_le_iff, P.normU_le_iff]

theorem continuous_normU (i : Fin 2) : Continuous (P.normU i) := by
  have := P.continuous i
  unfold normU gain
  fun_prop

theorem normU_convex (x y : X) (p : unitInterval) :
    ∃ z, ∀ i, P.normU i z = p * P.normU i x + (1 - p) * P.normU i y := by
  obtain ⟨z, hz⟩ := P.convex x y p
  refine ⟨z, fun i => ?_⟩
  have hg := (P.gain_nash_pos i).ne'
  simp only [normU, gain, hz i] at hg ⊢
  field_simp
  ring

/-- Step 1 in normalised utilities: `vᵢ(x) + vⱼ(x) ≤ 2`. -/
theorem normU_sum_le {i j : Fin 2} (hji : j ≠ i) (x : X) : P.normU i x + P.normU j x ≤ 2 := by
  have hb := (claim_15_2_b P _ P.nashSolution_spec).2.2.2 _ ⟨x, rfl⟩
  simp only [uvec, d] at hb
  have h : P.normU 0 x + P.normU 1 x ≤ 2 := hb
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · exact h
  · rw [add_comm]
    exact h
  · exact absurd rfl hji

theorem eu_normU (i : Fin 2) (L : Lottery2 X) :
    L.eu (P.normU i) = (L.eu (P.u i) - P.u i P.D) / P.gain i P.nashSolution := by
  have hg := (P.gain_nash_pos i).ne'
  simp only [Lottery2.eu, normU, gain] at hg ⊢
  field_simp
  ring

/-- The normalised utilities represent the same preferences. -/
theorem pref_iff_normU (i : Fin 2) (L M : Lottery2 X) :
    P.Pref i L M ↔ EUPref (P.normU i) L M := by
  rw [pref_iff, EUPref, eu_normU, eu_normU, div_le_div_iff_of_pos_right (P.gain_nash_pos i),
    sub_le_sub_iff_right]

theorem indiff_iff_normU (i : Fin 2) (L M : Lottery2 X) :
    P.Indiff i L M ↔ L.eu (P.normU i) = M.eu (P.normU i) := by
  rw [Indiff, pref_iff_normU, pref_iff_normU, EUPref, EUPref, le_antisymm_iff, and_comm]

theorem strict_sure_iff_normU (i : Fin 2) (x y : X) :
    P.Strict i (sure x) (sure y) ↔ P.normU i y < P.normU i x := by
  rw [strict_iff, eu_sure, eu_sure, ← not_le, ← not_le, P.normU_le_iff]

/-- `vᵢ(Bᵢ)`, the largest normalised utility of player `i`. -/
noncomputable def normB (i : Fin 2) : ℝ :=
  P.normU i (P.B i)

theorem normU_le_normB (i : Fin 2) (x : X) : P.normU i x ≤ P.normB i :=
  (P.normU_le_iff i x (P.B i)).2 (P.u_le_B i x)

theorem one_le_normB (i : Fin 2) : 1 ≤ P.normB i := by
  have := P.normU_le_normB i P.nashSolution
  rwa [P.normU_nash] at this

theorem normU_B_other {i j : Fin 2} (hji : j ≠ i) : P.normU j (P.B i) = 0 := by
  rw [← P.normU_D j]
  exact (P.normU_eq_iff j _ _).2 (P.u_B_other hji)

theorem eq_B_of_normB_le {i : Fin 2} {y : X} (h : P.normB i ≤ P.normU i y) : y = P.B i :=
  P.eq_B_of_best fun x => (P.normU_le_iff i x y).1 ((P.normU_le_normB i x).trans h)

/-- Strong efficiency in normalised utilities. -/
theorem isStronglyEfficient_iff_normU {i j : Fin 2} (hji : j ≠ i) (x : X) :
    P.IsStronglyEfficient x ↔ ¬ ∃ y, P.normU i x ≤ P.normU i y ∧ P.normU j x ≤ P.normU j y ∧
      (P.normU i x < P.normU i y ∨ P.normU j x < P.normU j y) := by
  unfold IsStronglyEfficient
  have hlt : ∀ k a b, P.normU k a < P.normU k b ↔ P.u k a < P.u k b := fun k a b => by
    rw [← not_le, ← not_le, P.normU_le_iff]
  constructor
  · rintro hne ⟨y, h1, h2, h3⟩
    refine hne ⟨y, fun k => ?_, ?_⟩
    · rcases fin2_cases hji k with rfl | rfl
      · exact (P.normU_le_iff _ _ _).1 h1
      · exact (P.normU_le_iff _ _ _).1 h2
    · rcases h3 with h3 | h3
      · exact ⟨i, (hlt _ _ _).1 h3⟩
      · exact ⟨j, (hlt _ _ _).1 h3⟩
  · rintro hne ⟨y, h1, k, hk⟩
    refine hne ⟨y, (P.normU_le_iff _ _ _).2 (h1 i), (P.normU_le_iff _ _ _).2 (h1 j), ?_⟩
    rcases fin2_cases hji k with rfl | rfl
    · exact Or.inl ((hlt _ _ _).2 hk)
    · exact Or.inr ((hlt _ _ _).2 hk)

/-- The efficient frontier (O&R, p. 308): the largest normalised utility `vⱼ` among agreements
with `vᵢ ≥ s`. -/
noncomputable def paretoFrontier (i j : Fin 2) (s : ℝ) : ℝ :=
  sSup (P.normU j '' {y | s ≤ P.normU i y})

theorem paretoFrontier_spec (i j : Fin 2) {s : ℝ} (hs : s ≤ P.normB i) :
    (∃ y, s ≤ P.normU i y ∧ P.normU j y = P.paretoFrontier i j s) ∧
      ∀ y, s ≤ P.normU i y → P.normU j y ≤ P.paretoFrontier i j s := by
  have := P.compact
  have hK : IsCompact {y | s ≤ P.normU i y} :=
    (isClosed_le continuous_const (P.continuous_normU i)).isCompact
  have hKc := hK.image (P.continuous_normU j)
  have hne : (P.normU j '' {y | s ≤ P.normU i y}).Nonempty := ⟨_, P.B i, hs, rfl⟩
  refine ⟨?_, fun y hy => le_csSup hKc.bddAbove ⟨y, hy, rfl⟩⟩
  obtain ⟨y, hy, hyv⟩ := hKc.sSup_mem hne
  exact ⟨y, hy, hyv⟩

theorem paretoFrontier_le_two_sub {i j : Fin 2} (hji : j ≠ i) {s : ℝ} (hs : s ≤ P.normB i) :
    P.paretoFrontier i j s ≤ 2 - s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  have := P.normU_sum_le hji y
  linarith

theorem paretoFrontier_nonneg (i j : Fin 2) {s : ℝ} (hs : s ≤ P.normB i) :
    0 ≤ P.paretoFrontier i j s := by
  obtain ⟨⟨y, -, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  rw [← hyv]
  exact P.normU_nonneg j y

theorem paretoFrontier_one {i j : Fin 2} (hji : j ≠ i) : P.paretoFrontier i j 1 = 1 := by
  have h1 := P.one_le_normB i
  refine le_antisymm ?_ ?_
  · have := P.paretoFrontier_le_two_sub hji h1
    linarith
  · have := (P.paretoFrontier_spec i j h1).2 P.nashSolution (by rw [P.normU_nash])
    rwa [P.normU_nash] at this

theorem paretoFrontier_normB {i j : Fin 2} (hji : j ≠ i) :
    P.paretoFrontier i j (P.normB i) = 0 := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j (le_refl (P.normB i))
  rw [← hyv, P.eq_B_of_normB_le hy, P.normU_B_other hji]

theorem paretoFrontier_anti (i j : Fin 2) {s s' : ℝ} (hss : s ≤ s') (hs' : s' ≤ P.normB i) :
    P.paretoFrontier i j s' ≤ P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs'
  rw [← hyv]
  exact (P.paretoFrontier_spec i j (hss.trans hs')).2 y (hss.trans hy)

/-- The frontier is concave (convexity of the problem). -/
theorem paretoFrontier_concave (i j : Fin 2) {s s' : ℝ} (hs : s ≤ P.normB i)
    (hs' : s' ≤ P.normB i) (t : unitInterval) :
    t * P.paretoFrontier i j s + (1 - t) * P.paretoFrontier i j s' ≤
      P.paretoFrontier i j (t * s + (1 - t) * s') := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  obtain ⟨⟨y', hy', hyv'⟩, -⟩ := P.paretoFrontier_spec i j hs'
  obtain ⟨z, hz⟩ := P.normU_convex y y' t
  have ht0 := unitInterval.nonneg t
  have ht1 := sub_nonneg.2 (unitInterval.le_one t)
  have hmid : t * s + (1 - t) * s' ≤ P.normB i := by
    nlinarith [mul_le_mul_of_nonneg_left hs ht0, mul_le_mul_of_nonneg_left hs' ht1]
  have hzi : t * s + (1 - t) * s' ≤ P.normU i z := by
    rw [hz i]
    nlinarith [mul_le_mul_of_nonneg_left hy ht0, mul_le_mul_of_nonneg_left hy' ht1]
  have := (P.paretoFrontier_spec i j hmid).2 z hzi
  rwa [hz j, hyv, hyv'] at this

/-- The frontier is strictly decreasing on `[0, vᵢ(Bᵢ)]`. -/
theorem paretoFrontier_strictAnti {i j : Fin 2} (hji : j ≠ i) {s s' : ℝ} (hs0 : 0 ≤ s)
    (hss : s < s') (hs' : s' ≤ P.normB i) :
    P.paretoFrontier i j s' < P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs'
  have hpos : 0 < P.normU i y := by linarith
  by_cases hc : P.normU j y < P.normB j
  · have ht0 : 0 < 1 - s / P.normU i y := by
      rw [sub_pos, div_lt_one hpos]
      linarith
    have ht1 : 1 - s / P.normU i y ≤ 1 := by
      have := div_nonneg hs0 hpos.le
      linarith
    obtain ⟨z, hz⟩ := P.normU_convex (P.B j) y ⟨_, ht0.le, ht1⟩
    have hzi : P.normU i z = s := by
      rw [hz i, P.normU_B_other (Ne.symm hji)]
      simp only
      field_simp
      ring
    have hzj : P.normU j z = (1 - s / P.normU i y) * P.normB j +
        (1 - (1 - s / P.normU i y)) * P.normU j y := hz j
    have hle := (P.paretoFrontier_spec i j (hss.le.trans hs')).2 z hzi.ge
    rw [← hyv]
    nlinarith [mul_pos ht0 (sub_pos.2 hc)]
  · have hyB := P.eq_B_of_normB_le (not_lt.1 hc)
    rw [hyB, P.normU_B_other (Ne.symm hji)] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- The frontier value at `s` is attained by an agreement with `vᵢ = s` exactly. -/
theorem paretoFrontier_attained {i j : Fin 2} (hji : j ≠ i) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ P.normB i) : ∃ y, P.normU i y = s ∧ P.normU j y = P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs
  refine ⟨y, ?_, hyv⟩
  by_contra hne
  have hlt : s < P.normU i y := lt_of_le_of_ne hy (Ne.symm hne)
  have h1 := P.paretoFrontier_strictAnti hji hs0 hlt (P.normU_le_normB i y)
  have h2 := (P.paretoFrontier_spec i j (P.normU_le_normB i y)).2 y le_rfl
  linarith

/-- An efficient agreement lies on the frontier. -/
theorem paretoFrontier_of_efficient {i j : Fin 2} (hji : j ≠ i) {x : X}
    (hx : P.IsStronglyEfficient x) : P.paretoFrontier i j (P.normU i x) = P.normU j x := by
  obtain ⟨⟨y, hy, hyv⟩, h2⟩ := P.paretoFrontier_spec i j (P.normU_le_normB i x)
  refine le_antisymm ?_ (h2 x le_rfl)
  by_contra hlt
  exact (P.isStronglyEfficient_iff_normU hji x).1 hx ⟨y, hy, by linarith, Or.inr (by linarith)⟩

/-- A point of the frontier is efficient. -/
theorem efficient_of_paretoFrontier {i j : Fin 2} (hji : j ≠ i) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ P.normB i) {y : X} (hyi : P.normU i y = s)
    (hyj : P.normU j y = P.paretoFrontier i j s) : P.IsStronglyEfficient y := by
  rw [P.isStronglyEfficient_iff_normU hji]
  rintro ⟨y', h1, h2, h3⟩
  rw [hyi] at h1 h3
  have hb := (P.paretoFrontier_spec i j hs).2 y' h1
  rcases h3 with h3 | h3
  · have hlt := P.paretoFrontier_strictAnti hji hs0 h3 (P.normU_le_normB i y')
    have := (P.paretoFrontier_spec i j (P.normU_le_normB i y')).2 y' le_rfl
    linarith
  · linarith

/-- Every agreement is indifferent for player `i` to an efficient agreement (O&R, p. 308). -/
theorem exists_efficient_indiff (i : Fin 2) (x : X) :
    ∃ x', P.IsStronglyEfficient x' ∧ P.Indiff i (sure x) (sure x') := by
  have hji := fin2_rev_ne i
  obtain ⟨y, hyi, hyj⟩ :=
    P.paretoFrontier_attained hji (P.normU_nonneg i x) (P.normU_le_normB i x)
  refine ⟨y, P.efficient_of_paretoFrontier hji (P.normU_nonneg i x) (P.normU_le_normB i x)
    hyi hyj, ?_⟩
  rw [indiff_iff, eu_sure, eu_sure]
  exact ((P.normU_eq_iff i y x).1 hyi).symm

/-- Right continuity estimate for the frontier (mixing with `Bᵢ`). -/
theorem paretoFrontier_right {i j : Fin 2} (hji : j ≠ i) {s₀ s : ℝ} (hs₀ : s₀ ≤ s)
    (hs : s ≤ P.normB i) (hlt : s₀ < P.normB i) :
    (P.normB i - s) * P.paretoFrontier i j s₀ ≤ (P.normB i - s₀) * P.paretoFrontier i j s := by
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j (hs₀.trans hs)
  have hd : 0 < P.normB i - s₀ := sub_pos.2 hlt
  have ht0 : 0 ≤ (s - s₀) / (P.normB i - s₀) := div_nonneg (by linarith) hd.le
  have ht1 : (s - s₀) / (P.normB i - s₀) ≤ 1 := (div_le_one hd).2 (by linarith)
  obtain ⟨z, hz⟩ := P.normU_convex (P.B i) y ⟨_, ht0, ht1⟩
  have htm : (s - s₀) / (P.normB i - s₀) * (P.normB i - s₀) = s - s₀ :=
    div_mul_cancel₀ _ hd.ne'
  set t := (s - s₀) / (P.normB i - s₀)
  have hzi : s ≤ P.normU i z := by
    rw [hz i]
    change s ≤ t * P.normB i + (1 - t) * P.normU i y
    nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.2 ht1)]
  have hzj := (P.paretoFrontier_spec i j hs).2 z hzi
  rw [hz j, P.normU_B_other hji, hyv] at hzj
  change t * 0 + (1 - t) * P.paretoFrontier i j s₀ ≤ P.paretoFrontier i j s at hzj
  have he : P.normB i - s = (1 - t) * (P.normB i - s₀) := by linarith
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hzj hd.le]

/-- Left continuity of the frontier (compactness). -/
theorem paretoFrontier_left (i j : Fin 2) {s₀ : ℝ} (hs₀ : s₀ ≤ P.normB i) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ s, s₀ - δ < s → s ≤ s₀ →
      P.paretoFrontier i j s < P.paretoFrontier i j s₀ + ε := by
  have := P.compact
  by_cases hK : ∃ y, P.paretoFrontier i j s₀ + ε ≤ P.normU j y
  · have hKc : IsCompact {y | P.paretoFrontier i j s₀ + ε ≤ P.normU j y} :=
      (isClosed_le continuous_const (P.continuous_normU j)).isCompact
    obtain ⟨y0, hy0⟩ := hK
    obtain ⟨ys, hys, hmax⟩ := hKc.exists_isMaxOn ⟨y0, hy0⟩ (P.continuous_normU i).continuousOn
    have hys' : P.paretoFrontier i j s₀ + ε ≤ P.normU j ys := hys
    have hm : P.normU i ys < s₀ := by
      by_contra hn
      have := (P.paretoFrontier_spec i j hs₀).2 ys (not_lt.1 hn)
      linarith
    refine ⟨s₀ - P.normU i ys, by linarith, fun s hs hss => ?_⟩
    obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j (hss.trans hs₀)
    rw [← hyv]
    by_contra hn
    have hle : P.normU i y ≤ P.normU i ys := hmax (not_lt.1 hn)
    linarith
  · refine ⟨1, one_pos, fun s _ hss => ?_⟩
    obtain ⟨⟨y, -, hyv⟩, -⟩ := P.paretoFrontier_spec i j (hss.trans hs₀)
    rw [← hyv]
    exact not_le.1 fun h => hK ⟨y, h⟩

/-- The frontier is continuous on `[0, vᵢ(Bᵢ)]`. -/
theorem continuousOn_paretoFrontier {i j : Fin 2} (hji : j ≠ i) :
    ContinuousOn (P.paretoFrontier i j) (Set.Icc 0 (P.normB i)) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ₁, hδ₁, hleft⟩ := P.paretoFrontier_left i j hs₀.2 (half_pos hε)
  obtain ⟨δ₂, hδ₂, hright⟩ : ∃ δ₂ > 0, ∀ s, s₀ ≤ s → s ≤ P.normB i → s < s₀ + δ₂ →
      P.paretoFrontier i j s₀ - ε < P.paretoFrontier i j s := by
    rcases hs₀.2.lt_or_eq with hlt | heq
    · have hd : 0 < P.normB i - s₀ := sub_pos.2 hlt
      refine ⟨ε * (P.normB i - s₀) / 4, by positivity, fun s h1 h2 h3 => ?_⟩
      have hR := P.paretoFrontier_right hji h1 h2 hlt
      have hf2 : P.paretoFrontier i j s₀ ≤ 2 := by
        have := P.paretoFrontier_le_two_sub hji hs₀.2
        linarith [hs₀.1]
      by_contra hn
      have hn' : P.paretoFrontier i j s ≤ P.paretoFrontier i j s₀ - ε := not_lt.1 hn
      nlinarith [mul_le_mul_of_nonneg_left hn' hd.le,
        mul_le_mul_of_nonneg_left hf2 (sub_nonneg.2 h1), mul_pos hε hd]
    · refine ⟨1, one_pos, fun s h1 h2 _ => ?_⟩
      have : s = s₀ := le_antisymm (by linarith) h1
      rw [this]
      linarith
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  rcases le_or_gt s s₀ with hle | hgt
  · have h1 := hleft s (by linarith [min_le_left δ₁ δ₂]) hle
    have h2 := P.paretoFrontier_anti i j hle hs₀.2
    constructor <;> linarith
  · have h1 := hright s hgt.le hs.2 (by linarith [min_le_right δ₁ δ₂])
    have h2 := P.paretoFrontier_anti i j hgt.le hs.2
    constructor <;> linarith

/-! ### Proposition 307.2, Step 2: the preferences `≿'₁, ≿'₂` -/

/-- The utility transformation of Step 2 (O&R, p. 308): `ψᵢ(s) = s` for `s ≤ 1` and
`ψᵢ(s) = 2 − (frontier value of the other player at s)` for `s ≥ 1`. -/
noncomputable def step2Util (i : Fin 2) (s : ℝ) : ℝ :=
  min s 1 + 1 - P.paretoFrontier i i.rev (max s 1)

/-- The vNM utility `u'ᵢ = ψᵢ ∘ vᵢ` of `≿'ᵢ` (normalised by `u'ᵢ(D) = 0`, `u'ᵢ(x*) = 1`). -/
noncomputable def step2U (i : Fin 2) (x : X) : ℝ :=
  P.step2Util i (P.normU i x)

theorem step2Util_of_le_one (i : Fin 2) {s : ℝ} (hs : s ≤ 1) : P.step2Util i s = s := by
  rw [step2Util, min_eq_left hs, max_eq_right hs, P.paretoFrontier_one (fin2_rev_ne i)]
  ring

theorem step2Util_of_one_le (i : Fin 2) {s : ℝ} (hs : 1 ≤ s) :
    P.step2Util i s = 2 - P.paretoFrontier i i.rev s := by
  rw [step2Util, min_eq_right hs, max_eq_left hs]
  ring

theorem le_step2Util (i : Fin 2) {s : ℝ} (hs : s ≤ P.normB i) : s ≤ P.step2Util i s := by
  rcases le_total s 1 with h | h
  · rw [P.step2Util_of_le_one i h]
  · rw [P.step2Util_of_one_le i h]
    have := P.paretoFrontier_le_two_sub (fin2_rev_ne i) hs
    linarith

theorem step2Util_strictMonoOn (i : Fin 2) :
    StrictMonoOn (P.step2Util i) (Set.Icc 0 (P.normB i)) := by
  intro s hs s' hs' hlt
  have hji := fin2_rev_ne i
  rcases le_total s' 1 with h' | h'
  · rw [P.step2Util_of_le_one i h', P.step2Util_of_le_one i (hlt.le.trans h')]
    exact hlt
  · rw [P.step2Util_of_one_le i h']
    rcases le_total s 1 with h | h
    · rw [P.step2Util_of_le_one i h]
      have := P.paretoFrontier_le_two_sub hji hs'.2
      linarith
    · rw [P.step2Util_of_one_le i h]
      have := P.paretoFrontier_strictAnti hji hs.1 hlt hs'.2
      linarith

theorem step2U_le_iff (i : Fin 2) (x y : X) : P.step2U i x ≤ P.step2U i y ↔ P.u i x ≤ P.u i y := by
  rw [step2U, step2U, (P.step2Util_strictMonoOn i).le_iff_le
    ⟨P.normU_nonneg i x, P.normU_le_normB i x⟩ ⟨P.normU_nonneg i y, P.normU_le_normB i y⟩,
    P.normU_le_iff]

theorem step2U_D (i : Fin 2) : P.step2U i P.D = 0 := by
  rw [step2U, P.normU_D, P.step2Util_of_le_one i zero_le_one]

theorem step2U_nash (i : Fin 2) : P.step2U i P.nashSolution = 1 := by
  rw [step2U, P.normU_nash, P.step2Util_of_le_one i le_rfl]

theorem normU_le_step2U (i : Fin 2) (x : X) : P.normU i x ≤ P.step2U i x :=
  P.le_step2Util i (P.normU_le_normB i x)

theorem step2U_eq_normU (i : Fin 2) (x : X) (h : P.normU i x ≤ 1) :
    P.step2U i x = P.normU i x :=
  P.step2Util_of_le_one i h

theorem normU_le_one_of_step2U (i : Fin 2) (x : X) (h : P.step2U i x ≤ 1) : P.normU i x ≤ 1 :=
  (P.normU_le_step2U i x).trans h

theorem step2U_nonneg (i : Fin 2) (x : X) : 0 ≤ P.step2U i x :=
  (P.normU_nonneg i x).trans (P.normU_le_step2U i x)

theorem continuous_step2U (i : Fin 2) : Continuous (P.step2U i) := by
  have hc := P.continuous_normU i
  have hf := P.continuousOn_paretoFrontier (fin2_rev_ne i)
  have h2 : Continuous fun x => P.paretoFrontier i i.rev (max (P.normU i x) 1) :=
    hf.comp_continuous (hc.max continuous_const) fun x =>
      ⟨zero_le_one.trans (le_max_right _ _), max_le (P.normU_le_normB i x) (P.one_le_normB i)⟩
  exact ((hc.min continuous_const).add continuous_const).sub h2

/-- Lowering one normalised utility while keeping the other (mixing with `Bᵢ` and `D`). -/
theorem normU_lower {i j : Fin 2} (hji : j ≠ i) (y : X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ P.normU j y) : ∃ x, P.normU i x = P.normU i y ∧ P.normU j x = t := by
  have hβpos : 0 < P.normB i := by linarith [P.one_le_normB i]
  have hp0 : 0 ≤ P.normU i y / P.normB i := div_nonneg (P.normU_nonneg i y) hβpos.le
  have hp1 : P.normU i y / P.normB i ≤ 1 := (div_le_one hβpos).2 (P.normU_le_normB i y)
  obtain ⟨z, hz⟩ := P.normU_convex (P.B i) P.D ⟨_, hp0, hp1⟩
  have hzi : P.normU i z = P.normU i y := by
    rw [hz i, P.normU_D, mul_zero, add_zero]
    exact div_mul_cancel₀ _ hβpos.ne'
  have hzj : P.normU j z = 0 := by
    rw [hz j, P.normU_B_other hji, P.normU_D]
    ring
  rcases (P.normU_nonneg j y).lt_or_eq with hpos | hzero
  · have hq0 : 0 ≤ t / P.normU j y := div_nonneg ht0 hpos.le
    have hq1 : t / P.normU j y ≤ 1 := (div_le_one hpos).2 ht
    obtain ⟨x, hx⟩ := P.normU_convex y z ⟨_, hq0, hq1⟩
    refine ⟨x, ?_, ?_⟩
    · rw [hx i, hzi]
      ring
    · rw [hx j, hzj, mul_zero, add_zero]
      exact div_mul_cancel₀ _ hpos.ne'
  · refine ⟨z, hzi, ?_⟩
    rw [hzj]
    linarith

/-- The utility set is comprehensive in the positive quadrant. -/
theorem normU_comprehensive {i j : Fin 2} (hji : j ≠ i) (y : X) {wi wj : ℝ} (hi0 : 0 ≤ wi)
    (hi : wi ≤ P.normU i y) (hj0 : 0 ≤ wj) (hj : wj ≤ P.normU j y) :
    ∃ x, P.normU i x = wi ∧ P.normU j x = wj := by
  obtain ⟨x₁, h1i, h1j⟩ := P.normU_lower hji y hj0 hj
  obtain ⟨x, hxj, hxi⟩ := P.normU_lower (Ne.symm hji) x₁ hi0 (by rw [h1i]; exact hi)
  exact ⟨x, hxi, hxj.trans h1j⟩

/-- Every `(a, b)` with `a ≥ 1`, `b ≥ 0`, `a + b ≤ 2` is a pair of `≿'`-utilities (IVT on the
frontier). -/
theorem step2U_surj_of_one_le {i j : Fin 2} (hji : j ≠ i) {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 2) : ∃ x, P.step2U i x = a ∧ P.step2U j x = b := by
  have hrev := fin2_rev_eq hji
  have hβ := P.one_le_normB i
  have hcont := (P.continuousOn_paretoFrontier hji).mono (Set.Icc_subset_Icc_left zero_le_one)
  have hmem : 2 - a ∈ Set.Icc (P.paretoFrontier i j (P.normB i)) (P.paretoFrontier i j 1) := by
    rw [P.paretoFrontier_normB hji, P.paretoFrontier_one hji]
    constructor <;> linarith
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hβ hcont hmem
  obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec i j hs.2
  obtain ⟨x, hxi, hxj⟩ := P.normU_comprehensive hji y (by linarith [hs.1]) hy hb
    (by rw [hyv, hfs]; linarith)
  refine ⟨x, ?_, ?_⟩
  · rw [step2U, hxi, P.step2Util_of_one_le i hs.1, hrev, hfs]
    ring
  · rw [step2U, hxj, P.step2Util_of_le_one j (by linarith)]

/-- The `≿'`-utility pairs fill the triangle `{w ≥ 0, w₁ + w₂ ≤ 2}`. -/
theorem step2U_surj {w₀ w₁ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : w₀ + w₁ ≤ 2) :
    ∃ x, P.step2U 0 x = w₀ ∧ P.step2U 1 x = w₁ := by
  rcases le_or_gt 1 w₀ with ha | ha
  · exact P.step2U_surj_of_one_le (by decide) ha h1 h2
  rcases le_or_gt 1 w₁ with hb | hb
  · obtain ⟨x, hx1, hx0⟩ :=
      P.step2U_surj_of_one_le (i := 1) (j := 0) (by decide) hb h0 (by linarith)
    exact ⟨x, hx0, hx1⟩
  obtain ⟨x, hx0, hx1⟩ := P.normU_comprehensive (i := 0) (j := 1) (by decide) P.nashSolution
    h0 (by rw [P.normU_nash]; exact ha.le) h1 (by rw [P.normU_nash]; exact hb.le)
  refine ⟨x, ?_, ?_⟩
  · rw [P.step2U_eq_normU 0 x (by rw [hx0]; exact ha.le), hx0]
  · rw [P.step2U_eq_normU 1 x (by rw [hx1]; exact hb.le), hx1]

theorem step2U_sum_le_aux {i j : Fin 2} (hji : j ≠ i) (x : X) (h : 1 ≤ P.normU i x) :
    P.step2U i x + P.step2U j x ≤ 2 := by
  have hrev := fin2_rev_eq hji
  have hs := P.normU_sum_le hji x
  have hfr := (P.paretoFrontier_spec i j (P.normU_le_normB i x)).2 x le_rfl
  rw [step2U, step2U, P.step2Util_of_one_le i h, hrev, P.step2Util_of_le_one j (by linarith)]
  linarith

theorem step2U_sum_le (x : X) : P.step2U 0 x + P.step2U 1 x ≤ 2 := by
  rcases le_total 1 (P.normU 0 x) with h | h
  · exact P.step2U_sum_le_aux (by decide) x h
  rcases le_total 1 (P.normU 1 x) with h' | h'
  · have := P.step2U_sum_le_aux (i := 1) (j := 0) (by decide) x h'
    linarith
  · rw [P.step2U_eq_normU 0 x h, P.step2U_eq_normU 1 x h']
    exact P.normU_sum_le (by decide) x

theorem step2U_convex (x y : X) (p : unitInterval) :
    ∃ z, ∀ i, P.step2U i z = p * P.step2U i x + (1 - p) * P.step2U i y := by
  have hp0 := unitInterval.nonneg p
  have hp1 := sub_nonneg.2 (unitInterval.le_one p)
  have hx := P.step2U_sum_le x
  have hy := P.step2U_sum_le y
  obtain ⟨z, h0, h1⟩ := P.step2U_surj
    (add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 0 x)) (mul_nonneg hp1 (P.step2U_nonneg 0 y)))
    (add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 1 x)) (mul_nonneg hp1 (P.step2U_nonneg 1 y)))
    (by nlinarith [mul_le_mul_of_nonneg_left hx hp0, mul_le_mul_of_nonneg_left hy hp1])
  refine ⟨z, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

/-- The bargaining problem `⟨X, D, ≿'₁, ≿'₂⟩` of Step 2 (O&R, p. 308). -/
noncomputable def step2Problem : BargainingProblem X :=
  P.ofOrderEquiv P.step2U P.continuous_step2U P.step2U_le_iff P.step2U_convex

theorem step2Problem_u (i : Fin 2) (x : X) : P.step2Problem.u i x = P.step2U i x :=
  rfl

/-! #### The intermediate problem `⟨X, D, ≿₁, ≿'₂⟩` (book gap E3) -/

/-- The upper boundary of the utility set of `⟨X, D, ≿₁, ≿'₂⟩` (in `v₁`, `u'₂`): `2 − a` for
`a ≤ 1`, the frontier for `a ≥ 1`. -/
noncomputable def midBound (a : ℝ) : ℝ :=
  if a ≤ 1 then 2 - a else P.paretoFrontier 0 1 a

theorem midBound_of_le_one {a : ℝ} (h : a ≤ 1) : P.midBound a = 2 - a := by
  simp only [midBound, h, ↓reduceIte]

theorem midBound_of_one_le {a : ℝ} (h : 1 ≤ a) : P.midBound a = P.paretoFrontier 0 1 a := by
  rcases h.lt_or_eq with h | h
  · simp only [midBound, not_le.2 h, ↓reduceIte]
  · subst h
    rw [P.midBound_of_le_one le_rfl, P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
    norm_num

theorem midBound_le {a : ℝ} (h : a ≤ P.normB 0) : P.midBound a ≤ 2 - a := by
  rcases le_total a 1 with h1 | h1
  · rw [P.midBound_of_le_one h1]
  · rw [P.midBound_of_one_le h1]
    exact P.paretoFrontier_le_two_sub (by decide) h

theorem midBound_concave_aux {a c t : ℝ} (ha1 : a < 1) (hc : c ≤ P.normB 0) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hb : 1 < t * a + (1 - t) * c) :
    t * P.midBound a + (1 - t) * P.midBound c ≤ P.midBound (t * a + (1 - t) * c) := by
  set b := t * a + (1 - t) * c with hbdef
  have hc1 : 1 < c := by
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_left ha1.le ht0,
      mul_le_mul_of_nonneg_left (not_lt.1 hn) (sub_nonneg.2 ht1)]
  have hbc : b ≤ c := by nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ c - a)]
  rw [P.midBound_of_le_one ha1.le, P.midBound_of_one_le hc1.le, P.midBound_of_one_le hb.le]
  have hg : P.paretoFrontier 0 1 c ≤ 2 - c := P.paretoFrontier_le_two_sub (by decide) hc
  set g := P.paretoFrontier 0 1 c
  have hd : 0 < c - 1 := by linarith
  have hμ0 : 0 ≤ (c - b) / (c - 1) := div_nonneg (by linarith) hd.le
  have hμ1 : (c - b) / (c - 1) ≤ 1 := (div_le_one hd).2 (by linarith)
  have hμm : (c - b) / (c - 1) * (c - 1) = c - b := div_mul_cancel₀ _ hd.ne'
  have hconc := P.paretoFrontier_concave 0 1 (P.one_le_normB 0) hc ⟨_, hμ0, hμ1⟩
  set μ := (c - b) / (c - 1)
  have hpt : μ * 1 + (1 - μ) * c = b := by linarith
  change μ * P.paretoFrontier 0 1 1 + (1 - μ) * g ≤ P.paretoFrontier 0 1 (μ * 1 + (1 - μ) * c)
    at hconc
  rw [hpt, P.paretoFrontier_one (i := 0) (j := 1) (by decide)] at hconc
  have key2 : (c - 1) * (μ * 1 + (1 - μ) * g) - (c - 1) * (t * (2 - a) + (1 - t) * g) =
      t * (1 - a) * (2 - c - g) := by
    linear_combination (1 - g) * hμm + (g - 1) * hbdef
  have hnn : 0 ≤ t * (1 - a) * (2 - c - g) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
  have key : (c - 1) * (t * (2 - a) + (1 - t) * g) ≤ (c - 1) * (μ * 1 + (1 - μ) * g) := by
    linarith
  have := le_of_mul_le_mul_left key hd
  linarith

/-- The boundary `midBound` is concave on `[0, v₁(B₁)]`. -/
theorem midBound_concave {a c t : ℝ} (ha : a ≤ P.normB 0) (hc : c ≤ P.normB 0) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    t * P.midBound a + (1 - t) * P.midBound c ≤ P.midBound (t * a + (1 - t) * c) := by
  rcases le_or_gt (t * a + (1 - t) * c) 1 with hb | hb
  · rw [P.midBound_of_le_one hb]
    nlinarith [mul_le_mul_of_nonneg_left (P.midBound_le ha) ht0,
      mul_le_mul_of_nonneg_left (P.midBound_le hc) (sub_nonneg.2 ht1)]
  rcases lt_or_ge a 1 with ha1 | ha1
  · exact P.midBound_concave_aux ha1 hc ht0 ht1 hb
  rcases lt_or_ge c 1 with hc1 | hc1
  · have h := P.midBound_concave_aux (t := 1 - t) hc1 ha (by linarith) (by linarith)
      (by linarith)
    have e1 : (1 - t) * c + (1 - (1 - t)) * a = t * a + (1 - t) * c := by ring
    rw [e1] at h
    linarith
  · rw [P.midBound_of_one_le ha1, P.midBound_of_one_le hc1, P.midBound_of_one_le hb.le]
    exact P.paretoFrontier_concave 0 1 ha hc ⟨t, ht0, ht1⟩

theorem step2U_one_le_midBound (x : X) : P.step2U 1 x ≤ P.midBound (P.normU 0 x) := by
  rcases le_total (P.normU 0 x) 1 with h | h
  · rw [P.midBound_of_le_one h]
    have := P.step2U_sum_le x
    rw [P.step2U_eq_normU 0 x h] at this
    linarith
  · rw [P.midBound_of_one_le h]
    have hs := P.normU_sum_le (i := 0) (j := 1) (by decide) x
    rw [P.step2U_eq_normU 1 x (by linarith)]
    exact (P.paretoFrontier_spec 0 1 (P.normU_le_normB 0 x)).2 x le_rfl

theorem mid_surj {w₀ w₁ : ℝ} (h0 : 0 ≤ w₀) (hβ : w₀ ≤ P.normB 0) (h1 : 0 ≤ w₁)
    (h2 : w₁ ≤ P.midBound w₀) : ∃ x, P.normU 0 x = w₀ ∧ P.step2U 1 x = w₁ := by
  rcases le_or_gt w₀ 1 with ha | ha
  · rw [P.midBound_of_le_one ha] at h2
    rcases le_or_gt w₁ 1 with hb | hb
    · obtain ⟨x, hx0, hx1⟩ := P.normU_comprehensive (i := 0) (j := 1) (by decide)
        P.nashSolution h0 (by rw [P.normU_nash]; exact ha) h1 (by rw [P.normU_nash]; exact hb)
      exact ⟨x, hx0, by rw [P.step2U_eq_normU 1 x (by rw [hx1]; exact hb), hx1]⟩
    · obtain ⟨x, hx1, hx0⟩ :=
        P.step2U_surj_of_one_le (i := 1) (j := 0) (by decide) hb.le h0 (by linarith)
      refine ⟨x, ?_, hx1⟩
      have hle := P.normU_le_one_of_step2U 0 x (by rw [hx0]; exact ha)
      rw [← hx0, P.step2U_eq_normU 0 x hle]
  · rw [P.midBound_of_one_le ha.le] at h2
    obtain ⟨⟨y, hy, hyv⟩, -⟩ := P.paretoFrontier_spec 0 1 hβ
    obtain ⟨x, hx0, hx1⟩ := P.normU_comprehensive (i := 0) (j := 1) (by decide) y h0 hy h1
      (by rw [hyv]; exact h2)
    have hfr := P.paretoFrontier_le_two_sub (i := 0) (j := 1) (by decide) hβ
    exact ⟨x, hx0, by rw [P.step2U_eq_normU 1 x (by rw [hx1]; linarith), hx1]⟩

/-- **Book gap E3** (O&R, p. 308): the intermediate tuple `⟨X, D, ≿₁, ≿'₂⟩` is convex. -/
theorem mid_convex (x y : X) (p : unitInterval) :
    ∃ z, P.normU 0 z = p * P.normU 0 x + (1 - p) * P.normU 0 y ∧
      P.step2U 1 z = p * P.step2U 1 x + (1 - p) * P.step2U 1 y := by
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hp1' := sub_nonneg.2 hp1
  have hbx := P.normU_le_normB 0 x
  have hby := P.normU_le_normB 0 y
  apply P.mid_surj
  · exact add_nonneg (mul_nonneg hp0 (P.normU_nonneg 0 x)) (mul_nonneg hp1' (P.normU_nonneg 0 y))
  · nlinarith [mul_le_mul_of_nonneg_left hbx hp0, mul_le_mul_of_nonneg_left hby hp1']
  · exact add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 1 x)) (mul_nonneg hp1' (P.step2U_nonneg 1 y))
  · calc (p : ℝ) * P.step2U 1 x + (1 - p) * P.step2U 1 y
        ≤ p * P.midBound (P.normU 0 x) + (1 - p) * P.midBound (P.normU 0 y) := by
          nlinarith [mul_le_mul_of_nonneg_left (P.step2U_one_le_midBound x) hp0,
            mul_le_mul_of_nonneg_left (P.step2U_one_le_midBound y) hp1']
      _ ≤ _ := P.midBound_concave hbx hby hp0 hp1

/-- The intermediate bargaining problem `⟨X, D, ≿₁, ≿'₂⟩` of Step 2 (O&R, p. 308). -/
noncomputable def step2Mid : BargainingProblem X :=
  P.ofOrderEquiv ![P.normU 0, P.step2U 1]
    (fun i => by
      fin_cases i
      · exact P.continuous_normU 0
      · exact P.continuous_step2U 1)
    (fun i x y => by
      fin_cases i
      · exact P.normU_le_iff 0 x y
      · exact P.step2U_le_iff 1 x y)
    (fun x y p => by
      obtain ⟨z, h0, h1⟩ := P.mid_convex x y p
      refine ⟨z, fun i => ?_⟩
      fin_cases i
      · exact h0
      · exact h1)

theorem step2Mid_u0 : P.step2Mid.u 0 = P.normU 0 :=
  rfl

theorem step2Mid_u1 : P.step2Mid.u 1 = P.step2U 1 :=
  rfl

/-- The IIA hypotheses for a base problem `R` whose `≿ᵢ` is represented by `u'ᵢ` and a modified
problem `R'` whose `≿ᵢ` is the original one (O&R, p. 308, "by Step 1"). -/
theorem isIIAModification_step2 {R R' : BargainingProblem X} {i : Fin 2} (hD : R.D = P.D)
    (hD' : R'.D = P.D) (hR : ∀ L M, R.Pref i L M ↔ EUPref (P.step2U i) L M)
    (hR' : ∀ L M, R'.Pref i L M ↔ EUPref (P.normU i) L M)
    (hj : ∀ j : Fin 2, j ≠ i → ∀ L M, R'.Pref j L M ↔ R.Pref j L M) :
    IsIIAModification R R' i P.nashSolution := by
  refine ⟨hD'.trans hD.symm, hj, fun x y => ?_, fun x p h1 h2 => ?_, fun x p h1 h2 => ?_⟩
  · rw [hR', hR]
    simp only [EUPref, eu_sure]
    rw [P.step2U_le_iff, P.normU_le_iff]
  · rw [hR] at h1
    simp only [Indiff, hR] at h2
    rw [hR']
    simp only [EUPref, eu_sure, pD, eu_mix, hD, P.step2U_D, P.step2U_nash, P.normU_D,
      P.normU_nash] at h1 h2 ⊢
    have hp0 := unitInterval.nonneg p
    nlinarith [mul_le_mul_of_nonneg_left (P.normU_le_step2U i x) hp0]
  · rw [hR] at h1
    simp only [Indiff, hR] at h2
    simp only [Indiff, hR']
    simp only [EUPref, eu_sure, pD, eu_mix, hD, P.step2U_D, P.step2U_nash, P.normU_D,
      P.normU_nash] at h1 h2 ⊢
    have hle := P.normU_le_one_of_step2U i x h1
    rw [P.step2U_eq_normU i x hle] at h2
    exact ⟨h2.1, h2.2⟩

end BargainingProblem

/-! ### Claims of Step 2 (O&R, p. 308) -/

/-- The conditions of Step 2 (O&R, p. 308) on `≿'₁, ≿'₂` (the problem `R`): `R` has the same `D`,
`≿'ᵢ` agrees with `≿ᵢ` on `X`, and for every Pareto efficient `x` and `p ∈ [0, 1]`
* if `x ≻₁ x*` and `x ∼₂ p · x*` then `x ∼'₂ p · x*` and `x* ∼'₁ [1/(2 − p)] · x`;
* if `x ≺₁ x*` and `x ∼₁ p · x*` then `x ∼'₁ p · x*` and `x* ∼'₂ [1/(2 − p)] · x`. -/
def IsStep2Modification [TopologicalSpace X] (P R : BargainingProblem X) : Prop :=
  R.D = P.D ∧ (∀ (i : Fin 2) (x y : X), R.Pref i (sure x) (sure y) ↔ P.Pref i (sure x) (sure y)) ∧
    ∀ x, P.IsStronglyEfficient x → ∀ p : unitInterval,
      (P.Strict 0 (sure x) (sure P.nashSolution) → P.Indiff 1 (sure x) (P.pD p P.nashSolution) →
        R.Indiff 1 (sure x) (P.pD p P.nashSolution) ∧
          R.Indiff 0 (sure P.nashSolution) (P.pD (stepOneProb p) x)) ∧
      (P.Strict 0 (sure P.nashSolution) (sure x) → P.Indiff 0 (sure x) (P.pD p P.nashSolution) →
        R.Indiff 0 (sure x) (P.pD p P.nashSolution) ∧
          R.Indiff 1 (sure P.nashSolution) (P.pD (stepOneProb p) x))

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

theorem indiff_pD_nash_iff (i : Fin 2) (x : X) (p : unitInterval) :
    P.Indiff i (sure x) (P.pD p P.nashSolution) ↔ P.normU i x = p := by
  rw [P.indiff_iff_normU]
  simp only [eu_sure, pD, eu_mix, P.normU_D, P.normU_nash]
  ring_nf

/-- The constructed `≿'₁, ≿'₂` satisfy the conditions of Step 2. -/
theorem step2Problem_isStep2Modification : IsStep2Modification P P.step2Problem := by
  have h01 : (0 : Fin 2).rev = 1 := fin2_rev_eq (by decide)
  have h10 : (1 : Fin 2).rev = 0 := fin2_rev_eq (by decide)
  refine ⟨rfl, fun i x y => ?_, fun x hx p => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
  · simp only [pref_iff, eu_sure, step2Problem_u]
    exact P.step2U_le_iff i y x
  · rw [P.strict_sure_iff_normU, P.normU_nash] at h1
    rw [P.indiff_pD_nash_iff] at h2
    have hs := P.normU_sum_le (i := 0) (j := 1) (by decide) x
    have hfr := P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx
    have hp1 := unitInterval.le_one p
    simp only [indiff_iff, eu_sure, pD, eu_mix, step2Problem, ofOrderEquiv,
      P.step2U_D, P.step2U_nash, stepOneProb_val]
    refine ⟨?_, ?_⟩
    · rw [P.step2U_eq_normU 1 x (by linarith), h2]
      ring
    · rw [step2U, P.step2Util_of_one_le 0 h1.le, h01, hfr, h2]
      have : (2 : ℝ) - p ≠ 0 := by linarith
      field_simp
      ring
  · rw [P.strict_sure_iff_normU, P.normU_nash] at h1
    rw [P.indiff_pD_nash_iff] at h2
    have hfr := P.paretoFrontier_of_efficient (i := 1) (j := 0) (by decide) hx
    have hfr0 := P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx
    have hge : 1 ≤ P.normU 1 x := by
      rw [← hfr0, ← P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
      exact P.paretoFrontier_anti 0 1 h1.le (P.one_le_normB 0)
    have hp1 := unitInterval.le_one p
    simp only [indiff_iff, eu_sure, pD, eu_mix, step2Problem, ofOrderEquiv,
      P.step2U_D, P.step2U_nash, stepOneProb_val]
    refine ⟨?_, ?_⟩
    · rw [P.step2U_eq_normU 0 x h1.le, h2]
      ring
    · rw [step2U, P.step2Util_of_one_le 1 hge, h10, hfr, h2]
      have : (2 : ℝ) - p ≠ 0 := by linarith
      field_simp
      ring

/-- Any problem satisfying the conditions of Step 2 represents the constructed preferences. -/
theorem samePrefs_step2Problem {R : BargainingProblem X} (hR : IsStep2Modification P R) :
    SamePrefs P.step2Problem R := by
  obtain ⟨hD, hX, hb⟩ := hR
  set xs := P.nashSolution
  have hXu : ∀ i x y, R.u i x ≤ R.u i y ↔ P.u i x ≤ P.u i y := fun i x y => by
    have := hX i y x
    simp only [pref_iff, eu_sure] at this
    exact this
  have hgain : ∀ i, R.u i P.D < R.u i xs := fun i =>
    not_le.1 fun h => absurd ((hXu i _ _).1 h) (not_le.2 (sub_pos.1 (P.gain_nash_pos i)))
  -- `R.u i x = R.u i D + (R.u i x* − R.u i D) u'ᵢ(x)`, first on efficient agreements
  have heff : ∀ x, P.IsStronglyEfficient x → ∀ i,
      R.u i x = R.u i P.D + (R.u i xs - R.u i P.D) * P.step2U i x := by
    intro x hx
    have hs := P.normU_sum_le (i := 0) (j := 1) (by decide) x
    have hfr0 := P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx
    have hfr1 := P.paretoFrontier_of_efficient (i := 1) (j := 0) (by decide) hx
    have h01 : (0 : Fin 2).rev = 1 := fin2_rev_eq (by decide)
    have h10 : (1 : Fin 2).rev = 0 := fin2_rev_eq (by decide)
    rcases lt_trichotomy 1 (P.normU 0 x) with hgt | heq | hlt
    · -- `x ≻₁ x*`
      have hq1 : P.normU 1 x ≤ 1 := by linarith
      obtain ⟨hA, hB⟩ := (hb x hx ⟨_, P.normU_nonneg 1 x, hq1⟩).1
        ((P.strict_sure_iff_normU 0 x xs).2 (by rw [P.normU_nash]; exact hgt))
        ((P.indiff_pD_nash_iff 1 x _).2 rfl)
      simp only [indiff_iff, eu_sure, pD, eu_mix, stepOneProb_val] at hA hB
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [step2U, P.step2Util_of_one_le 0 hgt.le, h01, hfr0]
        have h2 : (2 : ℝ) - P.normU 1 x ≠ 0 := by linarith
        field_simp at hB
        linear_combination (-1 : ℝ) * hB
      · rw [P.step2U_eq_normU 1 x hq1]
        linear_combination hA
    · -- `x ∼₁ x*`: `x = x*`
      have h1 : P.normU 1 x = 1 := by rw [← hfr0, ← heq, P.paretoFrontier_one (by decide)]
      have hxs : x = xs := P.nonredundant xs x fun k => by
        refine (P.normU_eq_iff k xs x).1 ?_
        rw [P.normU_nash]
        fin_cases k
        · exact heq
        · exact h1.symm
      subst hxs
      intro i
      rw [P.step2U_nash]
      ring
    · -- `x ≺₁ x*`
      have hge : 1 ≤ P.normU 1 x := by
        rw [← hfr0, ← P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
        exact P.paretoFrontier_anti 0 1 hlt.le (P.one_le_normB 0)
      obtain ⟨hA, hB⟩ := (hb x hx ⟨_, P.normU_nonneg 0 x, hlt.le⟩).2
        ((P.strict_sure_iff_normU 0 xs x).2 (by rw [P.normU_nash]; exact hlt))
        ((P.indiff_pD_nash_iff 0 x _).2 rfl)
      simp only [indiff_iff, eu_sure, pD, eu_mix, stepOneProb_val] at hA hB
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [P.step2U_eq_normU 0 x hlt.le]
        linear_combination hA
      · rw [step2U, P.step2Util_of_one_le 1 hge, h10, hfr1]
        have h2 : (2 : ℝ) - P.normU 0 x ≠ 0 := by linarith
        field_simp at hB
        linear_combination (-1 : ℝ) * hB
  -- then on all agreements, through an efficient indifferent agreement
  have hall : ∀ i x, R.u i x = R.u i P.D + (R.u i xs - R.u i P.D) * P.step2U i x := by
    intro i x
    obtain ⟨x', hx', hind⟩ := P.exists_efficient_indiff i x
    rw [indiff_iff, eu_sure, eu_sure] at hind
    have hR : R.u i x = R.u i x' :=
      le_antisymm ((hXu i _ _).2 hind.le) ((hXu i _ _).2 hind.ge)
    have hQ : P.step2U i x = P.step2U i x' :=
      le_antisymm ((P.step2U_le_iff i _ _).2 hind.le) ((P.step2U_le_iff i _ _).2 hind.ge)
    rw [hR, hQ]
    exact heff x' hx' i
  refine (samePrefs_iff_affine _ _).2 ⟨hD.symm, fun i => ⟨R.u i xs - R.u i P.D,
    sub_pos.2 (hgain i), R.u i P.D, fun x => ?_⟩⟩
  rw [hall i x, step2Problem_u]
  ring

end BargainingProblem

/-- **Claim** (O&R, §15.3.2, p. 308). The conditions of Step 2 completely describe a pair of
vNM preference relations: every agreement is indifferent for each player to some Pareto
efficient agreement; the constructed `⟨X, D, ≿'₁, ≿'₂⟩` satisfies the conditions; and any two
problems satisfying them have the same preferences. -/
theorem claim_15_3_e [TopologicalSpace X] (P : BargainingProblem X) :
    (∀ (i : Fin 2) (x : X), ∃ x', P.IsStronglyEfficient x' ∧ P.Indiff i (sure x) (sure x')) ∧
      IsStep2Modification P P.step2Problem ∧
      ∀ R R' : BargainingProblem X, IsStep2Modification P R → IsStep2Modification P R' →
        SamePrefs R R' := by
  refine ⟨P.exists_efficient_indiff, P.step2Problem_isStep2Modification, fun R R' hR hR' => ?_⟩
  have h := P.samePrefs_step2Problem hR
  have h' := P.samePrefs_step2Problem hR'
  exact ⟨h.1.symm.trans h'.1, fun i L M => (h.2 i L M).symm.trans (h'.2 i L M)⟩

/-- **Claim** (O&R, §15.3.2, p. 308). `⟨X, D, ≿'₁, ≿'₂⟩` is a bargaining problem (it is a
`BargainingProblem`; in particular it is convex): with `u'ᵢ(D) = 0`, `u'ᵢ(x*) = 1` its utility
set is the triangle `{v : vᵢ ≥ 0, v₁ + v₂ ≤ 2}`, `u'ⱼ(Bᵢ) = 0`, `u'ᵢ(Bᵢ) = 2`, and
`u'₁(x) + u'₂(x) = 2` for every Pareto efficient `x`. -/
theorem claim_15_3_f [TopologicalSpace X] (P : BargainingProblem X) :
    P.step2Problem.D = P.D ∧
      P.step2Problem.U = {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 2} ∧
      (∀ i, P.step2Problem.u i P.D = 0 ∧ P.step2Problem.u i P.nashSolution = 1) ∧
      (∀ i j : Fin 2, j ≠ i → P.step2Problem.u j (P.B i) = 0 ∧ P.step2Problem.u i (P.B i) = 2) ∧
      ∀ x, P.IsStronglyEfficient x → P.step2Problem.u 0 x + P.step2Problem.u 1 x = 2 := by
  refine ⟨rfl, Set.ext fun v => ⟨?_, ?_⟩, fun i => ⟨P.step2U_D i, P.step2U_nash i⟩,
    fun i j hji => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨P.step2U_nonneg 0 x, P.step2U_nonneg 1 x, P.step2U_sum_le x⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨x, hx0, hx1⟩ := P.step2U_surj h0 h1 h2
    refine ⟨x, funext fun k => ?_⟩
    fin_cases k
    · exact hx0
    · exact hx1
  · rw [BargainingProblem.step2Problem_u, BargainingProblem.step2U, P.normU_B_other hji,
      P.step2Util_of_le_one j zero_le_one]
  · rw [BargainingProblem.step2Problem_u, BargainingProblem.step2U]
    change P.step2Util i (P.normB i) = 2
    rw [P.step2Util_of_one_le i (P.one_le_normB i), fin2_rev_eq hji, P.paretoFrontier_normB hji]
    ring
  · have aux : ∀ i j : Fin 2, j ≠ i → 1 ≤ P.normU i x → P.step2U i x + P.step2U j x = 2 := by
      intro i j hji h
      have hs := P.normU_sum_le hji x
      rw [BargainingProblem.step2U, P.step2Util_of_one_le i h, fin2_rev_eq hji,
        P.paretoFrontier_of_efficient hji hx, P.step2U_eq_normU j x (by linarith)]
      ring
    rcases le_total 1 (P.normU 0 x) with h | h
    · exact aux 0 1 (by decide) h
    · have hge : 1 ≤ P.normU 1 x := by
        rw [← P.paretoFrontier_of_efficient (i := 0) (j := 1) (by decide) hx,
          ← P.paretoFrontier_one (i := 0) (j := 1) (by decide)]
        exact P.paretoFrontier_anti 0 1 h (P.one_le_normB 0)
      have := aux 1 0 (by decide) hge
      change P.step2U 0 x + P.step2U 1 x = 2
      linarith

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

theorem step2U_swap_exists (x : X) :
    ∃ y, P.step2U 0 y = P.step2U 1 x ∧ P.step2U 1 y = P.step2U 0 x :=
  P.step2U_surj (P.step2U_nonneg 1 x) (P.step2U_nonneg 0 x) (by linarith [P.step2U_sum_le x])

/-- The symmetry function of `⟨X, D, ≿'₁, ≿'₂⟩` (O&R, p. 308): an agreement with utilities
`(v₁, v₂)` is sent to one with utilities `(v₂, v₁)`. -/
noncomputable def step2Swap (x : X) : X :=
  (P.step2U_swap_exists x).choose

theorem step2Swap_spec (x : X) :
    P.step2U 0 (P.step2Swap x) = P.step2U 1 x ∧ P.step2U 1 (P.step2Swap x) = P.step2U 0 x :=
  (P.step2U_swap_exists x).choose_spec

theorem step2Swap_u {i j : Fin 2} (hji : j ≠ i) (x : X) :
    P.step2U j (P.step2Swap x) = P.step2U i x := by
  have h := P.step2Swap_spec x
  fin_cases i <;> fin_cases j
  · exact absurd rfl hji
  · exact h.2
  · exact h.1
  · exact absurd rfl hji

end BargainingProblem

/-- **Claim** (O&R, §15.3.2, p. 308). The map sending an agreement with `≿'`-utilities
`(v₁, v₂)` to one with utilities `(v₂, v₁)` is a symmetry function of `⟨X, D, ≿'₁, ≿'₂⟩`, it is
the book's `φ` (`[p · B₁ ∼'₁ x and q · B₂ ∼'₂ x]` iff `[p · B₂ ∼'₂ φ(x) and q · B₁ ∼'₁ φ(x)]`),
and an efficient fixed point of it is `x*` (it has utilities `(1, 1)`; non-redundancy). -/
theorem claim_15_3_g [TopologicalSpace X] (P : BargainingProblem X) :
    IsSymmetryFunction P.step2Problem P.step2Swap ∧
      (∀ (x : X) (p q : unitInterval),
        (P.step2Problem.Indiff 0 (P.pD p (P.B 0)) (sure x) ∧
          P.step2Problem.Indiff 1 (P.pD q (P.B 1)) (sure x)) ↔
        (P.step2Problem.Indiff 1 (P.pD p (P.B 1)) (sure (P.step2Swap x)) ∧
          P.step2Problem.Indiff 0 (P.pD q (P.B 0)) (sure (P.step2Swap x)))) ∧
      ∀ x, P.step2Problem.IsStronglyEfficient x → P.step2Swap x = x → x = P.nashSolution := by
  set Q := P.step2Problem
  have hnr : ∀ x y, (∀ k, P.step2U k x = P.step2U k y) → y = x := Q.nonredundant
  have hinv : ∀ x, P.step2Swap (P.step2Swap x) = x := fun x =>
    hnr _ _ (Fin.forall_fin_two.2 ⟨by rw [(P.step2Swap_spec _).1, (P.step2Swap_spec x).2],
      by rw [(P.step2Swap_spec _).2, (P.step2Swap_spec x).1]⟩)
  have hB := (claim_15_3_f P).2.2.2.1
  have hB00 : P.step2U 0 (P.B 0) = 2 := (hB 0 1 (by decide)).2
  have hB11 : P.step2U 1 (P.B 1) = 2 := (hB 1 0 (by decide)).2
  refine ⟨⟨?_, fun x y => ?_, fun i j hji L M => ?_⟩, fun x p q => ?_, fun x hx hfix => ?_⟩
  · refine hnr _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change P.step2U 0 P.D = P.step2U 0 (P.step2Swap P.D)
      rw [(P.step2Swap_spec _).1, P.step2U_D, P.step2U_D]
    · change P.step2U 1 P.D = P.step2U 1 (P.step2Swap P.D)
      rw [(P.step2Swap_spec _).2, P.step2U_D, P.step2U_D]
  · constructor
    · rintro rfl
      exact hinv x
    · rintro rfl
      exact hinv y
  · have hc : Q.u j ∘ P.step2Swap = Q.u i := funext fun x => P.step2Swap_u hji x
    simp only [BargainingProblem.pref_iff, Lottery2.eu_map, hc]
  · have hQ : ∀ k y, Q.u k y = P.step2U k y := fun _ _ => rfl
    simp only [BargainingProblem.indiff_iff, BargainingProblem.pD, eu_mix, eu_sure, hQ,
      P.step2U_D, hB00, hB11, (P.step2Swap_spec x).1, (P.step2Swap_spec x).2]
  · have h0 := (P.step2Swap_spec x).1
    rw [hfix] at h0
    have hs := P.step2U_sum_le x
    have hle : P.step2U 1 x ≤ 1 := by linarith
    have heq1 : P.step2U 1 x = 1 := by
      by_contra hne
      have hlt : P.step2U 1 x < 1 := lt_of_le_of_ne hle hne
      obtain ⟨y, hy0, hy1⟩ := P.step2U_surj (w₀ := 2 - P.step2U 1 x) (by linarith)
        (P.step2U_nonneg 1 x) (by linarith)
      refine hx ⟨y, Fin.forall_fin_two.2 ⟨?_, ?_⟩, 0, ?_⟩
      · change P.step2U 0 x ≤ P.step2U 0 y
        linarith
      · change P.step2U 1 x ≤ P.step2U 1 y
        linarith
      · change P.step2U 0 x < P.step2U 0 y
        linarith
    refine (hnr _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · rw [P.step2U_nash, h0, heq1]
    · rw [P.step2U_nash, heq1]

/-- **Claim** (O&R, §15.3.2, p. 308). The intermediate tuple `⟨X, D, ≿₁, ≿'₂⟩` is a bargaining
problem (book gap E3: the book only checks `⟨X, D, ≿'₁, ≿'₂⟩`), with the stated preferences,
and the two pairs to which IIA is applied satisfy its hypotheses: base `⟨X, D, ≿'₁, ≿'₂⟩`
with `≿₁` as the modified relation of player 1, and base `⟨X, D, ≿₁, ≿'₂⟩` with `≿₂` as the
modified relation of player 2 (both by Step 1). -/
theorem claim_15_3_h [TopologicalSpace X] (P : BargainingProblem X) :
    (P.step2Mid.D = P.D ∧ (∀ L M, P.step2Mid.Pref 0 L M ↔ P.Pref 0 L M) ∧
        ∀ L M, P.step2Mid.Pref 1 L M ↔ P.step2Problem.Pref 1 L M) ∧
      IsIIAModification P.step2Problem P.step2Mid 0 P.nashSolution ∧
      IsIIAModification P.step2Mid P 1 P.nashSolution := by
  have h1 : ∀ j : Fin 2, j ≠ 0 → j = 1 := fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  have h0 : ∀ j : Fin 2, j ≠ 1 → j = 0 := fun j hj => by
    fin_cases j
    · rfl
    · exact absurd rfl hj
  refine ⟨⟨rfl, fun L M => (P.pref_iff_normU 0 L M).symm, fun L M => Iff.rfl⟩, ?_, ?_⟩
  · refine P.isIIAModification_step2 rfl rfl (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      fun j hj L M => ?_
    obtain rfl := h1 j hj
    exact Iff.rfl
  · refine P.isIIAModification_step2 rfl rfl (fun _ _ => Iff.rfl) (P.pref_iff_normU 1)
      fun j hj L M => ?_
    obtain rfl := h0 j hj
    exact P.pref_iff_normU 0 L M

/-! ### Proposition 307.2 -/

/-- **Proposition 307.2, Step 2** (O&R, p. 308). Any bargaining solution satisfying PAR, SYM
and IIA is the Nash solution. -/
theorem proposition_307_2_step2 (F : BargainingSolution.{u}) (hPAR : SatisfiesPAR F)
    (hSYM : SatisfiesSYM F) (hIIA : SatisfiesIIA F) (X : Type u) [TopologicalSpace X]
    (P : BargainingProblem X) : F X P = P.nashSolution := by
  have hg := claim_15_3_g P
  have hFQ : F X P.step2Problem = P.nashSolution :=
    hg.2.2 _ ((satisfiesPAR_iff F).1 hPAR X _) (hSYM X _ _ hg.1)
  have hh := claim_15_3_h P
  have e1 : F X P.step2Problem = F X P.step2Mid :=
    hIIA X _ _ 0 (by rw [hFQ]; exact hh.2.1)
  have e2 : F X P.step2Mid = F X P := hIIA X _ _ 1 (by rw [← e1, hFQ]; exact hh.2.2)
  rw [← e2, ← e1, hFQ]

/-- **Proposition 307.2** (O&R, p. 307). The Nash solution is the only bargaining solution that
satisfies PAR, SYM and IIA: a bargaining solution satisfies the three axioms iff it is the Nash
solution. -/
theorem proposition_307_2 (F : BargainingSolution.{u}) :
    (IsBargainingSolution F ∧ SatisfiesPAR F ∧ SatisfiesSYM F ∧ SatisfiesIIA F) ↔
      ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
        F X P = nashBargainingSolution X P := by
  constructor
  · rintro ⟨-, hPAR, hSYM, hIIA⟩ X _ P
    exact proposition_307_2_step2 F hPAR hSYM hIIA X P
  · intro h
    have hF : F = nashBargainingSolution :=
      funext fun X => funext fun _ => funext fun P => h X P
    subst hF
    exact ⟨nashBargainingSolution_isNash.1, claim_15_3_a, lemma_306_1, lemma_307_1⟩

/-- The Nash solution satisfies the three axioms (the axiom bundle holds for it). -/
theorem nashBargainingSolution_axioms :
    IsBargainingSolution nashBargainingSolution.{u} ∧ SatisfiesPAR nashBargainingSolution.{u} ∧
      SatisfiesSYM nashBargainingSolution.{u} ∧ SatisfiesIIA nashBargainingSolution.{u} :=
  (proposition_307_2 _).2 fun _ _ _ => rfl

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# A strict instance of Proposition 304.1 (O&R, §15.2.3, pp. 303–304)

The triangle pie `trianglePie` (`X = {v ≥ 0, v₁ + v₂ ≤ 1}`, `D = 0`, risk-neutral players,
Nash solution the equal split `(1/2, 1/2)`) is compared with the problem `sqrtPie` on the same
`X` and `D` in which player 1's utility is `√v₁` (strictly more risk-averse,
`trianglePie_sqrt_atLeastAsRiskAverse`, not conversely) and player 2's is unchanged. `sqrtPie`
is a bargaining problem (convexity: `(p√a + (1 − p)√b)² ≤ pa + (1 − p)b`), its Nash solution is
`(1/3, 2/3)` (`sqrtPie_isNashSolution`: `√s (1 − s)` is maximal at `s = 1/3`), so the more
risk-averse player 1 gets strictly less, as Proposition 304.1 says
(`proposition_304_1_strict_instance`, and the proposition applied, `proposition_304_1_sqrtPie`).
-/

namespace OR.NashSolution

/-- The utilities of `sqrtPie`: `√v₁` for player 1, `v₂` for player 2. -/
noncomputable def sqrtPieU (i : Fin 2) (v : triangle) : ℝ :=
  if i = 0 then √(v.1 0) else v.1 1

theorem sqrtPieU_zero (v : triangle) : sqrtPieU 0 v = √(trianglePie.u 0 v) := by
  simp [sqrtPieU, trianglePie_u]

theorem sqrtPieU_one (v : triangle) : sqrtPieU 1 v = trianglePie.u 1 v := by
  simp [sqrtPieU, trianglePie_u]

theorem continuous_sqrtPieU (i : Fin 2) : Continuous (sqrtPieU i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [show sqrtPieU 0 = fun v => √(trianglePie.u 0 v) from funext sqrtPieU_zero]
    exact Real.continuous_sqrt.comp (trianglePie.continuous 0)
  · rw [show sqrtPieU 1 = trianglePie.u 1 from funext sqrtPieU_one]
    exact trianglePie.continuous 1

theorem sqrtPieU_le_iff (i : Fin 2) (x y : triangle) :
    sqrtPieU i x ≤ sqrtPieU i y ↔ trianglePie.u i x ≤ trianglePie.u i y := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [sqrtPieU_zero, sqrtPieU_zero]
    exact Real.sqrt_le_sqrt_iff y.2.1
  · rw [sqrtPieU_one, sqrtPieU_one]

theorem sqrtPieU_convex (x y : triangle) (p : unitInterval) :
    ∃ z, ∀ i, sqrtPieU i z = p * sqrtPieU i x + (1 - p) * sqrtPieU i y := by
  obtain ⟨x0, x1, x2⟩ := x.2
  obtain ⟨y0, y1, y2⟩ := y.2
  have p0 := unitInterval.nonneg p
  have p1 := unitInterval.le_one p
  set s := √(x.1 0) with hs
  set t := √(y.1 0) with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x.1 0 := Real.sq_sqrt x0
  have ht2 : t ^ 2 = y.1 0 := Real.sq_sqrt y0
  set m := (p : ℝ) * s + (1 - p) * t with hm
  have hm0 : 0 ≤ m := add_nonneg (mul_nonneg p0 hs0) (mul_nonneg (sub_nonneg.2 p1) ht0)
  set n := (p : ℝ) * x.1 1 + (1 - p) * y.1 1 with hn
  have hn0 : 0 ≤ n := add_nonneg (mul_nonneg p0 x1) (mul_nonneg (sub_nonneg.2 p1) y1)
  have hjensen : m ^ 2 + (p : ℝ) * (1 - p) * (s - t) ^ 2 = p * s ^ 2 + (1 - p) * t ^ 2 := by
    rw [hm]
    ring
  have hpq : 0 ≤ (p : ℝ) * (1 - p) * (s - t) ^ 2 :=
    mul_nonneg (mul_nonneg p0 (sub_nonneg.2 p1)) (sq_nonneg _)
  have hsum : m ^ 2 + n ≤ 1 := by
    have := mul_le_mul_of_nonneg_left x2 p0
    have := mul_le_mul_of_nonneg_left y2 (sub_nonneg.2 p1)
    rw [hn]
    nlinarith
  let z : triangle := ⟨fun k => if k = 0 then m ^ 2 else n, by
    refine ⟨?_, ?_, ?_⟩
    · simp only [↓reduceIte]
      positivity
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      exact hn0
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      exact hsum⟩
  refine ⟨z, fun i => ?_⟩
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [sqrtPieU, ↓reduceIte, z, Real.sqrt_sq hm0]
    rfl
  · simp only [sqrtPieU, Fin.isValue, one_ne_zero, ↓reduceIte, z]
    rfl

/-- The problem `⟨X, D, ≿'₁, ≿₂⟩` with `X` the triangle, `D = 0`, `u'₁(v) = √v₁`, `u₂(v) = v₂`: a
bargaining problem with the agreements, disagreement outcome and player 2's preferences of
`trianglePie`. -/
noncomputable def sqrtPie : BargainingProblem triangle :=
  trianglePie.ofOrderEquiv sqrtPieU continuous_sqrtPieU sqrtPieU_le_iff sqrtPieU_convex

theorem sqrtPie_u : sqrtPie.u = sqrtPieU :=
  rfl

theorem sqrtPie_D : sqrtPie.D = trianglePie.D :=
  rfl

/-- Player 1's utility in `sqrtPie` is `√` of the risk-neutral one. -/
theorem sqrtPie_u_zero : sqrtPie.u 0 = fun v => √(trianglePie.u 0 v) :=
  funext sqrtPieU_zero

/-- Player 2's utility is unchanged. -/
theorem sqrtPie_u_one : sqrtPie.u 1 = trianglePie.u 1 :=
  funext sqrtPieU_one

/-- The split `(1/3, 2/3)`. -/
noncomputable def sqrtThird : triangle :=
  ⟨fun k => if k = 0 then 1 / 3 else 2 / 3, by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num⟩

theorem trianglePie_u_sqrtThird_zero : trianglePie.u 0 sqrtThird = 1 / 3 := by
  simp [trianglePie_u, sqrtThird]

theorem trianglePie_u_sqrtThird_one : trianglePie.u 1 sqrtThird = 2 / 3 := by
  simp [trianglePie_u, sqrtThird]

/-- The Nash solution of `sqrtPie` is `(1/3, 2/3)`: `√v₁ · v₂ ≤ √(1/3) · 2/3` on the triangle,
since `c (1 − c²) − s (1 − s²) = (c − s)² (s + 2c)` for `c = √(1/3)`. -/
theorem sqrtPie_isNashSolution : IsNashSolution sqrtPie sqrtThird := by
  rw [isNashSolution_iff_isMax]
  intro x
  obtain ⟨x0, x1, x2⟩ := x.2
  have hD0 : sqrtPie.u 0 sqrtPie.D = 0 := by
    rw [sqrtPie_u_zero, sqrtPie_D]
    simp [trianglePie]
  have hD1 : sqrtPie.u 1 sqrtPie.D = 0 := by
    rw [sqrtPie_u_one, sqrtPie_D]
    rfl
  simp only [BargainingProblem.nashProduct, BargainingProblem.gain, hD0, hD1, sub_zero]
  rw [sqrtPie_u_one, sqrtPie_u, sqrtPieU_zero, sqrtPieU_zero, trianglePie_u_sqrtThird_zero,
    trianglePie_u_sqrtThird_one]
  simp only [trianglePie_u]
  set s := √(x.1 0) with hs
  set c := √(1 / 3 : ℝ) with hc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x.1 0 := Real.sq_sqrt x0
  have hc2 : c ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have key : c * (1 - c ^ 2) - s * (1 - s ^ 2) = (c - s) ^ 2 * (s + 2 * c) := by
    linear_combination (-3 * (c - s)) * hc2
  have hk : 0 ≤ (c - s) ^ 2 * (s + 2 * c) := mul_nonneg (sq_nonneg _) (by linarith)
  have hx1 : s * x.1 1 ≤ s * (1 - s ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hs0
  nlinarith

/-- **Proposition 304.1** (O&R, p. 304), a strict instance of its hypotheses and conclusion:
`trianglePie` and `sqrtPie` have the same `X`, the same `D` and the same `≿₂`; player 1's
`≿'₁` (utility `√v₁`) is at least as risk-averse as `≿₁` (`v₁`) and not conversely; the Nash
solutions are `(1/2, 1/2)` and `(1/3, 2/3)`; and the more risk-averse player 1 gets strictly
less (player 2 strictly more). -/
theorem proposition_304_1_strict_instance :
    sqrtPie.D = trianglePie.D ∧ (∀ L M, trianglePie.Pref 1 L M ↔ sqrtPie.Pref 1 L M) ∧
      AtLeastAsRiskAverse (sqrtPie.u 0) (trianglePie.u 0) ∧
      ¬ AtLeastAsRiskAverse (trianglePie.u 0) (sqrtPie.u 0) ∧
      IsNashSolution trianglePie triangleHalf ∧ IsNashSolution sqrtPie sqrtThird ∧
      trianglePie.Strict 0 (sure triangleHalf) (sure sqrtThird) ∧
      trianglePie.Strict 1 (sure sqrtThird) (sure triangleHalf) := by
  have hH : ∀ k, trianglePie.u k triangleHalf = 1 / 2 := fun _ => rfl
  refine ⟨rfl, fun L M => ?_, ?_, ?_, trianglePie_isNashSolution, sqrtPie_isNashSolution, ?_, ?_⟩
  · simp only [BargainingProblem.pref_iff, sqrtPie_u_one]
  · rw [sqrtPie_u_zero]
    exact trianglePie_sqrt_atLeastAsRiskAverse
  · rw [sqrtPie_u_zero]
    exact trianglePie_not_atLeastAsRiskAverse
  · rw [BargainingProblem.strict_iff, eu_sure, eu_sure, hH, trianglePie_u_sqrtThird_zero]
    norm_num
  · rw [BargainingProblem.strict_iff, eu_sure, eu_sure, hH, trianglePie_u_sqrtThird_one]
    norm_num

/-- **Proposition 304.1** (O&R, p. 304) applied to `trianglePie` and `sqrtPie`: the Nash
solution `(1/2, 1/2)` of the risk-neutral problem is at least as good for player 1 as the Nash
solution `(1/3, 2/3)` of the problem where player 1 is more risk-averse. -/
theorem proposition_304_1_sqrtPie : trianglePie.Pref 0 (sure triangleHalf) (sure sqrtThird) :=
  proposition_304_1 trianglePie sqrtPie rfl proposition_304_1_strict_instance.2.1
    proposition_304_1_strict_instance.2.2.1 trianglePie_isNashSolution sqrtPie_isNashSolution

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash's `⟨U, d⟩` model and Exercise 309.1 (O&R, §15.3.2, pp. 308–309)

Nash's model (p. 308): a bargaining problem is a pair `⟨U, d⟩` with `U ⊆ ℝ²` compact and convex
and `d ∈ U`; a bargaining solution assigns a point of `U` to every problem.

* `NashProblem`: the pair `⟨U, d⟩`. **Book gap E11**: the book omits non-degeneracy; without a
  point `v ∈ U` with `v ≫ d` the maximiser of the product is not unique
  (`nashModel_degenerate`), so it is added (it holds for every problem coming from Definition
  300.1, `claim_15_1_f`; `BargainingProblem.toNashProblem`).
* Weighted Nash points `IsWPoint w P v` (`v` maximises `∏ (vᵢ − dᵢ)^{wᵢ}` over `U ∩ {v ≥ d}`)
  exist and are unique (`exists_isWPoint`, `isWPoint_unique`). Both are obtained from MWG 22
  (`MWG.WelfareBargaining.exists_nashPoint`, `nashPoint_unique`) through the comprehensive hull
  `P.hull = U + ℝ²₋` (a problem in MWG's sense: closed, convex, comprehensive, `d` interior);
  the bridges are `isWPoint_of_isNashPoint` and `isNashPoint_of_isWPoint`.
* The Nash solution of the model `nashPt` and the analogs of the axioms: `NMPareto` (PAR, strong
  Pareto), `NMSymmetric` (SYM), `NMCovariant` (covariance with positive affine transformations),
  `NMIIA` (IIA). **Exercise 309.1**: the Nash solution satisfies them
  (`exercise_309_1_a`) and is the only bargaining solution that does (`exercise_309_1_b`,
  proved here "following the line of the proof of Proposition 307.2": normalise to `d = 0`,
  `nashPt = (1, 1)`, compare with the symmetric compact problem
  `{w₀ + w₁ ≤ 2, wᵢ ≥ −M}`, use PAR and SYM there, covariance and IIA back; the common core is
  `nm_eq_nashPt_of_symBox`); `exercise_309_1`.
* Roth's (1977) theorem cited on p. 309 (`claim_15_3_j`): in Nash's model SYM, covariance, IIA
  and strict individual rationality already characterise the Nash solution (the same proof,
  with `f(symBox) = (s, s)`, `s > 0`, rescaled to `(1, 1)` by covariance).
* **Correction**: the book describes the solution as "the pair in `U` for which
  `(v₁ − d₁)(v₂ − d₂)` is highest"; in Nash's model `U` may contain points below `d` in both
  coordinates, where this product is large. The solution maximises the product over
  `U ∩ {v ≥ d}`; `exercise_309_1_printed_false` gives a problem where the unrestricted
  maximiser is not the solution.
* The bridge from O&R's model: the utility pair of the Nash solution of `⟨X, D, ≿₁, ≿₂⟩` is the
  Nash solution of `⟨U, d⟩` (`uvec_nashSolution`).
-/

namespace OR.NashSolution

universe u

/-! ### Nash's model -/

/-- **Nash's model** (O&R, p. 308). A bargaining problem `⟨U, d⟩`: `U ⊆ ℝ²` compact and convex,
`d ∈ U`, and (book gap E11) some `v ∈ U` with `v ≫ d`. -/
structure NashProblem where
  /-- The set of pairs of payoffs to agreements. -/
  U : Set (Fin 2 → ℝ)
  /-- The pair of payoffs in the event of disagreement. -/
  d : Fin 2 → ℝ
  /-- `U` is compact. -/
  compact : IsCompact U
  /-- `U` is convex. -/
  convex : Convex ℝ U
  /-- `d ∈ U`. -/
  d_mem : d ∈ U
  /-- Non-degeneracy (added, book gap E11). -/
  nondeg : ∃ v ∈ U, ∀ i, d i < v i

/-- The weighted product `(v₀ − d₀)^{w₀} (v₁ − d₁)^{w₁}` (real powers). -/
noncomputable def wprod (w d v : Fin 2 → ℝ) : ℝ :=
  (v 0 - d 0) ^ w 0 * (v 1 - d 1) ^ w 1

theorem wprod_one (d v : Fin 2 → ℝ) : wprod (fun _ => 1) d v = (v 0 - d 0) * (v 1 - d 1) := by
  simp [wprod]

theorem wprod_pos {w d v : Fin 2 → ℝ} (h : ∀ i, d i < v i) : 0 < wprod w d v :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.2 (h 0)) _) (Real.rpow_pos_of_pos (sub_pos.2 (h 1)) _)

theorem wprod_nonneg (w : Fin 2 → ℝ) {d v : Fin 2 → ℝ} (h : d ≤ v) : 0 ≤ wprod w d v :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 (h 0)) _) (Real.rpow_nonneg (sub_nonneg.2 (h 1)) _)

/-- At a point `v ≥ d` with `vᵢ = dᵢ` for some `i` the weighted product vanishes. -/
theorem wprod_eq_zero {w d v : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {i : Fin 2} (hi : v i = d i) :
    wprod w d v = 0 := by
  unfold wprod
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hi
    rw [hi, sub_self, Real.zero_rpow (hw 0).ne', zero_mul]
  · simp only [Fin.mk_one, Fin.isValue] at hi
    rw [hi, sub_self, Real.zero_rpow (hw 1).ne', mul_zero]

/-- The weighted product is monotone above `d`. -/
theorem wprod_le_wprod {w d v v' : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (hd : d ≤ v) (h : v ≤ v') :
    wprod w d v ≤ wprod w d v' :=
  mul_le_mul (Real.rpow_le_rpow (sub_nonneg.2 (hd 0)) (by linarith [h 0]) (hw 0).le)
    (Real.rpow_le_rpow (sub_nonneg.2 (hd 1)) (by linarith [h 1]) (hw 1).le)
    (Real.rpow_nonneg (sub_nonneg.2 (hd 1)) _)
    (Real.rpow_nonneg (by linarith [hd 0, h 0]) _)

/-- The logarithm of the weighted product is MWG's weighted Nash objective. -/
theorem log_wprod {w d v : Fin 2 → ℝ} (h : ∀ i, d i < v i) :
    Real.log (wprod w d v) = MWG.WelfareBargaining.nashObj w d v := by
  have h0 := sub_pos.2 (h 0)
  have h1 := sub_pos.2 (h 1)
  rw [wprod, Real.log_mul (Real.rpow_pos_of_pos h0 _).ne' (Real.rpow_pos_of_pos h1 _).ne',
    Real.log_rpow h0, Real.log_rpow h1, MWG.WelfareBargaining.nashObj, Fin.sum_univ_two]

/-- `v` is a weighted Nash point of `⟨U, d⟩` with weights `w`: it lies in `U ∩ {v ≥ d}` and
maximises the weighted product `∏ (vᵢ − dᵢ)^{wᵢ}` there. -/
def IsWPoint (w : Fin 2 → ℝ) (P : NashProblem) (v : Fin 2 → ℝ) : Prop :=
  v ∈ P.U ∧ P.d ≤ v ∧ ∀ u ∈ P.U, P.d ≤ u → wprod w P.d u ≤ wprod w P.d v

namespace NashProblem

variable (P : NashProblem)

open scoped Pointwise in
/-- The comprehensive hull `U + ℝ²₋ = {w : w ≤ v for some v ∈ U}` of `U`, with threat point
`d`: a bargaining problem in the sense of MWG 22 (closed, convex, comprehensive, `d` interior,
bounded above `d`). -/
noncomputable def hull : MWG.WelfareBargaining.BargainingProblem (Fin 2) where
  U := P.U + Set.Iic 0
  d := P.d
  convex := P.convex.add (convex_Iic 0)
  closed := isClosed_Iic.add_left_of_isCompact P.compact
  comprehensive := by
    rintro _ ⟨v, hv, n, hn, rfl⟩ w hw
    refine ⟨v, hv, w - v, fun i => ?_, by simp⟩
    have h1 := hw i
    have h2 : n i ≤ 0 := hn i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 ⊢
    linarith
  interior_d := by
    obtain ⟨y, hy, hdy⟩ := P.nondeg
    refine mem_interior.2 ⟨Set.univ.pi fun i => Set.Iio (y i), fun w hw => ?_,
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio, fun i _ => hdy i⟩
    refine ⟨y, hy, w - y, fun i => ?_, by simp⟩
    have := hw i (Set.mem_univ i)
    simp only [Set.mem_Iio] at this
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith
  bdd := by
    obtain ⟨m, hm, hmax⟩ := P.compact.exists_isMaxOn ⟨P.d, P.d_mem⟩
      (((continuous_apply 0).max (continuous_apply 1)).continuousOn
        (f := fun v : Fin 2 → ℝ => max (v 0) (v 1)))
    refine ⟨max (m 0) (m 1), ?_⟩
    rintro _ ⟨v, hv, n, hn, rfl⟩ - i
    have h1 : max (v 0) (v 1) ≤ max (m 0) (m 1) := hmax hv
    have h2 : n i ≤ 0 := hn i
    have h3 : v i ≤ max (v 0) (v 1) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [Pi.add_apply]
    linarith

theorem hull_d : P.hull.d = P.d :=
  rfl

open scoped Pointwise in
theorem mem_hull_iff (w : Fin 2 → ℝ) : w ∈ P.hull.U ↔ ∃ v ∈ P.U, w ≤ v := by
  constructor
  · rintro ⟨v, hv, n, hn, rfl⟩
    refine ⟨v, hv, fun i => ?_⟩
    have h2 : n i ≤ 0 := hn i
    simp only [Pi.add_apply]
    linarith
  · rintro ⟨v, hv, hwv⟩
    refine ⟨v, hv, w - v, fun i => ?_, by simp⟩
    have := hwv i
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith

theorem subset_hull : P.U ⊆ P.hull.U := fun v hv => (P.mem_hull_iff v).2 ⟨v, hv, le_rfl⟩

end NashProblem

/-- **Bridge** (MWG 22 → Nash's model). A weighted Nash point of the hull (MWG's `IsNashPoint`)
lies in `U` and is a weighted Nash point of `⟨U, d⟩`. -/
theorem isWPoint_of_isNashPoint {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v : Fin 2 → ℝ} (h : MWG.WelfareBargaining.IsNashPoint w P.hull v) : IsWPoint w P v := by
  obtain ⟨u, hu, hvu⟩ := (P.mem_hull_iff v).1 h.1
  have heq : u = v := MWG.WelfareBargaining.nashPoint_strong_pareto hw h (P.subset_hull hu) hvu
  have hdv : ∀ i, P.d i < v i := h.2.1
  refine ⟨heq ▸ hu, fun i => (hdv i).le, fun y hy hdy => ?_⟩
  by_cases hstrict : ∀ i, P.d i < y i
  · have hle := h.2.2 y (P.subset_hull hy) hstrict
    change MWG.WelfareBargaining.nashObj w P.d y ≤ MWG.WelfareBargaining.nashObj w P.d v at hle
    rw [← log_wprod hstrict, ← log_wprod hdv] at hle
    exact (Real.log_le_log_iff (wprod_pos hstrict) (wprod_pos hdv)).1 hle
  · push Not at hstrict
    obtain ⟨i, hi⟩ := hstrict
    rw [wprod_eq_zero hw (le_antisymm hi (hdy i))]
    exact (wprod_pos hdv).le

/-- **Bridge** (Nash's model → MWG 22). A weighted Nash point of `⟨U, d⟩` is MWG's weighted Nash
point of the hull. -/
theorem isNashPoint_of_isWPoint {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v : Fin 2 → ℝ} (h : IsWPoint w P v) : MWG.WelfareBargaining.IsNashPoint w P.hull v := by
  obtain ⟨y, hy, hdy⟩ := P.nondeg
  have hpos : 0 < wprod w P.d v := lt_of_lt_of_le (wprod_pos hdy) (h.2.2 y hy fun i => (hdy i).le)
  have hdv : ∀ i, P.d i < v i := by
    intro i
    by_contra hn
    rw [wprod_eq_zero hw (le_antisymm (not_lt.1 hn) (h.2.1 i))] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨P.subset_hull h.1, hdv, fun u hu hdu' => ?_⟩
  have hdu : ∀ i, P.d i < u i := hdu'
  obtain ⟨u', hu', huu'⟩ := (P.mem_hull_iff u).1 hu
  change MWG.WelfareBargaining.nashObj w P.d u ≤ MWG.WelfareBargaining.nashObj w P.d v
  rw [← log_wprod hdu, ← log_wprod hdv]
  refine Real.log_le_log (wprod_pos hdu) ?_
  exact (wprod_le_wprod hw (fun i => (hdu i).le) huu').trans
    (h.2.2 u' hu' fun i => (hdu i).le.trans (huu' i))

/-- Existence of weighted Nash points (through MWG's `exists_nashPoint` on the hull). -/
theorem exists_isWPoint {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (P : NashProblem) :
    ∃ v, IsWPoint w P v := by
  obtain ⟨v, hv⟩ := MWG.WelfareBargaining.exists_nashPoint hw P.hull
  exact ⟨v, isWPoint_of_isNashPoint hw hv⟩

/-- Uniqueness of weighted Nash points (through MWG's `nashPoint_unique` on the hull). -/
theorem isWPoint_unique {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v v' : Fin 2 → ℝ} (h : IsWPoint w P v) (h' : IsWPoint w P v') : v = v' :=
  MWG.WelfareBargaining.nashPoint_unique hw (isNashPoint_of_isWPoint hw h)
    (isNashPoint_of_isWPoint hw h')

/-- A weighted Nash point is strictly above `d`. -/
theorem IsWPoint.d_lt {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem}
    {v : Fin 2 → ℝ} (h : IsWPoint w P v) (i : Fin 2) : P.d i < v i :=
  (isNashPoint_of_isWPoint hw h).2.1 i

/-- The weighted Nash point of `⟨U, d⟩` (weights `w`). -/
noncomputable def wPoint (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) (P : NashProblem) : Fin 2 → ℝ :=
  (exists_isWPoint hw P).choose

theorem wPoint_spec {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) (P : NashProblem) :
    IsWPoint w P (wPoint w hw P) :=
  (exists_isWPoint hw P).choose_spec

theorem wPoint_eq {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) {P : NashProblem} {v : Fin 2 → ℝ}
    (h : IsWPoint w P v) : wPoint w hw P = v :=
  isWPoint_unique hw (wPoint_spec hw P) h

/-! ### The Nash solution of the model -/

/-- `v` is the Nash solution of `⟨U, d⟩`: it maximises `(v₁ − d₁)(v₂ − d₂)` over `U ∩ {v ≥ d}`. -/
def IsNashPt (P : NashProblem) (v : Fin 2 → ℝ) : Prop :=
  IsWPoint (fun _ => 1) P v

theorem isNashPt_iff (P : NashProblem) (v : Fin 2 → ℝ) :
    IsNashPt P v ↔ v ∈ P.U ∧ P.d ≤ v ∧ ∀ u ∈ P.U, P.d ≤ u →
      (u 0 - P.d 0) * (u 1 - P.d 1) ≤ (v 0 - P.d 0) * (v 1 - P.d 1) := by
  simp only [IsNashPt, IsWPoint, wprod_one]

/-- **Nash's solution** of `⟨U, d⟩` (O&R, p. 309). -/
noncomputable def nashPt (P : NashProblem) : Fin 2 → ℝ :=
  wPoint (fun _ => 1) (fun _ => one_pos) P

theorem nashPt_spec (P : NashProblem) : IsNashPt P (nashPt P) :=
  wPoint_spec _ P

theorem nashPt_eq {P : NashProblem} {v : Fin 2 → ℝ} (h : IsNashPt P v) : nashPt P = v :=
  wPoint_eq _ h

theorem nashPt_d_lt (P : NashProblem) (i : Fin 2) : P.d i < nashPt P i :=
  (nashPt_spec P).d_lt (fun _ => one_pos) i

/-- The problem `⟨U', d'⟩` with `U' = {(aᵢ vᵢ + bᵢ)ᵢ : v ∈ U}`, `d'ᵢ = aᵢ dᵢ + bᵢ` (`aᵢ > 0`). -/
def NashProblem.affine (P : NashProblem) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) :
    NashProblem where
  U := (fun v i => a i * v i + b i) '' P.U
  d := fun i => a i * P.d i + b i
  compact := P.compact.image (continuous_pi fun i =>
    (continuous_const.mul (continuous_apply i)).add continuous_const)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨s • x + t • y, P.convex hx hy hs ht hst, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-b i) * hst
  d_mem := ⟨P.d, P.d_mem, rfl⟩
  nondeg := by
    obtain ⟨v, hv, hdv⟩ := P.nondeg
    refine ⟨_, ⟨v, hv, rfl⟩, fun i => ?_⟩
    have := mul_lt_mul_of_pos_left (hdv i) (ha i)
    simp only
    linarith

/-- The Nash solution is covariant with positive affine transformations (as a point). -/
theorem isNashPt_affine {P : NashProblem} {v : Fin 2 → ℝ} (h : IsNashPt P v) (a b : Fin 2 → ℝ)
    (ha : ∀ i, 0 < a i) : IsNashPt (P.affine a b ha) (fun i => a i * v i + b i) := by
  rw [isNashPt_iff] at h ⊢
  obtain ⟨hv, hdv, hmax⟩ := h
  refine ⟨⟨v, hv, rfl⟩, fun i => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hdv i) (ha i).le
    change a i * P.d i + b i ≤ a i * v i + b i
    linarith
  · rintro _ ⟨u, hu, rfl⟩ hdu
    have hdu' : P.d ≤ u := fun i => by
      have h1 : a i * P.d i + b i ≤ a i * u i + b i := hdu i
      exact le_of_mul_le_mul_left (by linarith) (ha i)
    have hm := hmax u hu hdu'
    change (a 0 * u 0 + b 0 - (a 0 * P.d 0 + b 0)) * (a 1 * u 1 + b 1 - (a 1 * P.d 1 + b 1)) ≤
      (a 0 * v 0 + b 0 - (a 0 * P.d 0 + b 0)) * (a 1 * v 1 + b 1 - (a 1 * P.d 1 + b 1))
    have e1 : ∀ w : Fin 2 → ℝ, (a 0 * w 0 + b 0 - (a 0 * P.d 0 + b 0)) *
        (a 1 * w 1 + b 1 - (a 1 * P.d 1 + b 1)) =
        (a 0 * a 1) * ((w 0 - P.d 0) * (w 1 - P.d 1)) := fun w => by ring
    rw [e1, e1]
    exact mul_le_mul_of_nonneg_left hm (mul_pos (ha 0) (ha 1)).le

/-! ### The axioms of Exercise 309.1 -/

/-- A bargaining solution in Nash's model assigns to every problem a point of `U` (O&R,
p. 308). -/
def IsNMSolution (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P, f P ∈ P.U

/-- The analog of **PAR**: no `v ∈ U` with `v ≥ f(U, d)` and `v ≠ f(U, d)`. -/
def NMPareto (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P, ¬ ∃ v ∈ P.U, (∀ i, f P i ≤ v i) ∧ ∃ i, f P i < v i

/-- The analog of **SYM**: if `U` is symmetric (`(v₁, v₂) ∈ U ⇒ (v₂, v₁) ∈ U`) and `d₁ = d₂`
then `f₁(U, d) = f₂(U, d)`. -/
def NMSymmetric (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P : NashProblem, (∀ v ∈ P.U, ![v 1, v 0] ∈ P.U) → P.d 0 = P.d 1 → f P 0 = f P 1

/-- **Covariance with positive affine transformations** (O&R, p. 309):
`fᵢ(U', d') = αᵢ fᵢ(U, d) + βᵢ`. -/
def NMCovariant (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ (P : NashProblem) (a b : Fin 2 → ℝ) (ha : ∀ i, 0 < a i),
    f (P.affine a b ha) = fun i => a i * f P i + b i

/-- **Independence of irrelevant alternatives** in Nash's model (O&R, p. 309): if `U ⊆ U'` and
`f(U', d) ∈ U` then `f(U', d) = f(U, d)`. -/
def NMIIA (f : NashProblem → Fin 2 → ℝ) : Prop :=
  ∀ P P' : NashProblem, P.U ⊆ P'.U → P.d = P'.d → f P' ∈ P.U → f P' = f P

theorem nashPt_isNMSolution : IsNMSolution nashPt :=
  fun P => (nashPt_spec P).1

theorem nashPt_pareto : NMPareto nashPt := by
  rintro P ⟨v, hv, hle, i, hi⟩
  have hn := (isNashPt_iff P _).1 (nashPt_spec P)
  have h0 := nashPt_d_lt P 0
  have h1 := nashPt_d_lt P 1
  have hm := hn.2.2 v hv fun k => (nashPt_d_lt P k).le.trans (hle k)
  have hl0 := hle 0
  have hl1 := hle 1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hi
    nlinarith [mul_lt_mul_of_pos_right (sub_lt_sub_right hi (P.d 0)) (sub_pos.2 h1)]
  · simp only [Fin.mk_one, Fin.isValue] at hi
    nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hi (P.d 1)) (sub_pos.2 h0)]

theorem nashPt_symmetric : NMSymmetric nashPt := by
  intro P hsym hd
  have hn := (isNashPt_iff P _).1 (nashPt_spec P)
  set n := nashPt P
  have hn' : IsNashPt P ![n 1, n 0] := by
    rw [isNashPt_iff]
    refine ⟨hsym n hn.1, fun i => ?_, fun u hu hdu => ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [hd]
        exact hn.2.1 1
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← hd]
        exact hn.2.1 0
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have := hn.2.2 u hu hdu
      rw [hd] at this ⊢
      linarith
  have := congrFun (nashPt_eq hn') 0
  simpa using this

theorem nashPt_covariant : NMCovariant nashPt :=
  fun _ a b ha => nashPt_eq (isNashPt_affine (nashPt_spec _) a b ha)

theorem nashPt_IIA : NMIIA nashPt := by
  intro P P' hsub hd hmem
  have hn := (isNashPt_iff P' _).1 (nashPt_spec P')
  refine (nashPt_eq ((isNashPt_iff P _).2 ⟨hmem, hd ▸ hn.2.1, fun u hu hdu => ?_⟩)).symm
  rw [hd] at hdu ⊢
  exact hn.2.2 u (hsub hu) hdu

/-- **Exercise 309.1** (O&R, p. 309), existence half: the Nash solution of Nash's model is a
bargaining solution satisfying the analogs of PAR and SYM, covariance with positive affine
transformations, and IIA. -/
theorem exercise_309_1_a :
    IsNMSolution nashPt ∧ NMPareto nashPt ∧ NMSymmetric nashPt ∧ NMCovariant nashPt ∧
      NMIIA nashPt :=
  ⟨nashPt_isNMSolution, nashPt_pareto, nashPt_symmetric, nashPt_covariant, nashPt_IIA⟩

/-! ### Uniqueness (Exercise 309.1, following Proposition 307.2) -/

/-- The symmetric compact problem `{w : w₀ + w₁ ≤ 2, w₀ ≥ c, w₁ ≥ c}` with `d = 0` (`c ≤ 0`),
which replaces the triangle of Proposition 307.2 (in Nash's model `U` may contain points below
`d`). -/
def symBox (c : ℝ) (hc : c ≤ 0) : NashProblem where
  U := {w | w 0 + w 1 ≤ 2 ∧ c ≤ w 0 ∧ c ≤ w 1}
  d := 0
  compact := by
    have hcl : IsClosed {w : Fin 2 → ℝ | w 0 + w 1 ≤ 2 ∧ c ≤ w 0 ∧ c ≤ w 1} :=
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
        ((isClosed_le continuous_const (continuous_apply 0)).inter
          (isClosed_le continuous_const (continuous_apply 1)))
    refine (isCompact_Icc (a := fun _ => c) (b := fun _ => 2 - c)).of_isClosed_subset hcl ?_
    rintro w ⟨h2, h0, h1⟩
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp <;> linarith
  convex := by
    rintro x ⟨x2, x0, x1⟩ y ⟨y2, y0, y1⟩ s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left x2 hs, mul_le_mul_of_nonneg_left y2 ht]
    · nlinarith [mul_le_mul_of_nonneg_left x0 hs, mul_le_mul_of_nonneg_left y0 ht]
    · nlinarith [mul_le_mul_of_nonneg_left x1 hs, mul_le_mul_of_nonneg_left y1 ht]
  d_mem := ⟨by simp, by simpa using hc, by simpa using hc⟩
  nondeg := ⟨fun _ => 1 / 2, ⟨by norm_num, by linarith, by linarith⟩, fun i => by simp⟩

/-- The uniqueness argument of Exercise 309.1 (following Proposition 307.2): a bargaining solution
of Nash's model satisfying SYM, covariance and IIA, whose value on the symmetric problems
`symBox c` is above `d = 0`, is the Nash solution. Normalise `d = 0`, `nashPt = (1, 1)`; then
`U ⊆ symBox c`; SYM gives `f(symBox c) = (s, s)`, `0 < s ≤ 1`; covariance gives
`f((1/s) · symBox c) = (1, 1)`, and `U ⊆ (1/s) · symBox c`; IIA gives `f(U) = (1, 1)`. -/
theorem nm_eq_nashPt_of_symBox (f : NashProblem → Fin 2 → ℝ) (hS : IsNMSolution f)
    (hV : ∀ (c : ℝ) (hc : c ≤ 0), 0 < f (symBox c hc) 0)
    (hSym : NMSymmetric f) (hCov : NMCovariant f) (hIIA : NMIIA f) (P : NashProblem) :
    f P = nashPt P := by
  set n := nashPt P with hndef
  have hdn : ∀ i, 0 < n i - P.d i := fun i => sub_pos.2 (nashPt_d_lt P i)
  set a : Fin 2 → ℝ := fun i => 1 / (n i - P.d i) with hadef
  set b : Fin 2 → ℝ := fun i => -P.d i / (n i - P.d i) with hbdef
  have ha : ∀ i, 0 < a i := fun i => one_div_pos.2 (hdn i)
  set P' := P.affine a b ha with hP'
  have hP'd : P'.d = 0 := funext fun i => by
    change a i * P.d i + b i = 0
    simp only [hadef, hbdef]
    field_simp
    ring
  have hn' : nashPt P' = fun _ => 1 := by
    rw [nashPt_eq (isNashPt_affine (nashPt_spec P) a b ha)]
    funext i
    simp only [hadef, hbdef]
    field_simp [(hdn i).ne']
    ring
  -- `U' ⊆ {w₀ + w₁ ≤ 2}`: the supporting line at `(1, 1)` (MWG's `nash_foc`)
  have hfoc : ∀ w ∈ P'.U, w 0 + w 1 ≤ 2 := by
    intro w hw
    have hN := isNashPoint_of_isWPoint (fun _ => one_pos) (nashPt_spec P')
    rw [hn'] at hN
    have := MWG.WelfareBargaining.nash_foc hN (P'.subset_hull hw)
    simp only [NashProblem.hull_d, hP'd, Pi.zero_apply, sub_zero, div_one, one_mul,
      Fin.sum_univ_two] at this
    linarith
  -- a lower bound `c ≤ 0` for the coordinates of `U'`
  obtain ⟨m, hm, hmin⟩ := P'.compact.exists_isMinOn ⟨P'.d, P'.d_mem⟩
    (((continuous_apply 0).min (continuous_apply 1)).continuousOn
      (f := fun v : Fin 2 → ℝ => min (v 0) (v 1)))
  set c := min (m 0) (m 1) with hc
  have hcw : ∀ w ∈ P'.U, ∀ i, c ≤ w i := by
    intro w hw i
    have h1 : c ≤ min (w 0) (w 1) := hmin hw
    fin_cases i
    · exact h1.trans (min_le_left _ _)
    · exact h1.trans (min_le_right _ _)
  have hc0 : c ≤ 0 := by
    have := hcw P'.d P'.d_mem 0
    rwa [hP'd] at this
  set V := symBox c hc0
  have hsub : P'.U ⊆ V.U := fun w hw => ⟨hfoc w hw, hcw w hw 0, hcw w hw 1⟩
  -- SYM on `V`: `f(V) = (s, s)` with `0 < s ≤ 1`
  set s := f V 0 with hsdef
  have hs1 : f V 1 = s := (hSym V (fun v ⟨h2, h0, h1⟩ => ⟨by simp; linarith, by simpa using h1,
    by simpa using h0⟩) rfl).symm
  have hspos : 0 < s := hV c hc0
  have hsle : s ≤ 1 := by
    obtain ⟨h2, -, -⟩ := hS V
    rw [← hsdef, hs1] at h2
    linarith
  -- covariance: `f((1/s) · V) = (1, 1)`
  set W := V.affine (fun _ => s⁻¹) (fun _ => 0) (fun _ => inv_pos.2 hspos)
  have hW : f W = fun _ => 1 := by
    rw [hCov V]
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, add_zero]
      exact inv_mul_cancel₀ hspos.ne'
    · simp only [Fin.mk_one, Fin.isValue, add_zero, hs1]
      exact inv_mul_cancel₀ hspos.ne'
  have hsubW : P'.U ⊆ W.U := by
    intro w hw
    have hmem := V.convex (hsub hw) V.d_mem hspos.le (by linarith : (0 : ℝ) ≤ 1 - s)
      (by ring)
    refine ⟨_, hmem, funext fun i => ?_⟩
    have hVd : V.d = 0 := rfl
    simp only [hVd, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hWd : P'.d = W.d := by
    rw [hP'd]
    funext i
    change (0 : ℝ) = s⁻¹ * 0 + 0
    ring
  -- IIA: `f(U') = f(W) = (1, 1)`
  have hfP' : f P' = fun _ => 1 := by
    have hmem : f W ∈ P'.U := by
      rw [hW, ← hn']
      exact (nashPt_spec P').1
    rw [← hW]
    exact (hIIA P' W hsubW hWd hmem).symm
  -- covariance
  have hcov := hCov P a b ha
  rw [← hP', hfP'] at hcov
  funext i
  have h1 := (congrFun hcov i).symm
  simp only [hadef, hbdef] at h1
  field_simp [(hdn i).ne'] at h1
  linarith

/-- **Exercise 309.1** (O&R, p. 309), uniqueness half: a bargaining solution of Nash's model
satisfying PAR, SYM, covariance and IIA is the Nash solution. -/
theorem exercise_309_1_b (f : NashProblem → Fin 2 → ℝ) (hS : IsNMSolution f) (hPar : NMPareto f)
    (hSym : NMSymmetric f) (hCov : NMCovariant f) (hIIA : NMIIA f) (P : NashProblem) :
    f P = nashPt P := by
  refine nm_eq_nashPt_of_symBox f hS (fun c hc => ?_) hSym hCov hIIA P
  -- PAR and SYM on `symBox c` give `f = (1, 1)`
  set V := symBox c hc
  have hs := hSym V (fun v ⟨h2, h0, h1⟩ => ⟨by simp; linarith, by simpa using h1,
    by simpa using h0⟩) rfl
  obtain ⟨h2, -, -⟩ := hS V
  have hle : f V 0 ≤ 1 := by linarith
  by_contra hn
  refine hPar V ⟨fun _ => 1, ⟨by norm_num, by linarith, by linarith⟩, fun i => ?_, 0, by
    linarith⟩
  fin_cases i
  · exact hle
  · simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- **Claim** (O&R, §15.3.3, p. 309, citing Roth 1977). In Nash's `⟨U, d⟩` model, SYM, IIA,
covariance and strict individual rationality (`f(U, d) ≫ d`) characterise the Nash solution
(PAR is not needed). -/
theorem claim_15_3_j (f : NashProblem → Fin 2 → ℝ) :
    (IsNMSolution f ∧ (∀ P i, P.d i < f P i) ∧ NMSymmetric f ∧ NMCovariant f ∧ NMIIA f) ↔
      f = nashPt := by
  constructor
  · rintro ⟨hS, hIR, hSym, hCov, hIIA⟩
    exact funext (nm_eq_nashPt_of_symBox f hS (fun c hc => hIR (symBox c hc) 0)
      hSym hCov hIIA)
  · rintro rfl
    exact ⟨nashPt_isNMSolution, nashPt_d_lt, nashPt_symmetric, nashPt_covariant, nashPt_IIA⟩

/-- **Exercise 309.1** (O&R, p. 309). In Nash's model (with non-degeneracy, book gap E11) there
is a unique bargaining solution satisfying the analogs of PAR and SYM, covariance with positive
affine transformations and IIA: the Nash solution, which assigns to `⟨U, d⟩` the point of
`U ∩ {v ≥ d}` maximising `(v₁ − d₁)(v₂ − d₂)`. -/
theorem exercise_309_1 (f : NashProblem → Fin 2 → ℝ) :
    (IsNMSolution f ∧ NMPareto f ∧ NMSymmetric f ∧ NMCovariant f ∧ NMIIA f) ↔ f = nashPt := by
  constructor
  · rintro ⟨hS, hPar, hSym, hCov, hIIA⟩
    exact funext (exercise_309_1_b f hS hPar hSym hCov hIIA)
  · rintro rfl
    exact exercise_309_1_a

/-! ### The book's description of the solution; degenerate problems -/

/-- The three vertices `(−2, −2)`, `(1, 0)`, `(0, 1)` of the example below. -/
def belowVertices : Set (Fin 2 → ℝ) :=
  {![-2, -2], ![1, 0], ![0, 1]}

theorem half_mem_belowHull : (fun _ => (1 / 2 : ℝ)) ∈ convexHull ℝ belowVertices := by
  have h := convex_convexHull ℝ belowVertices
    (subset_convexHull ℝ belowVertices (show ![(1 : ℝ), 0] ∈ belowVertices by
      simp [belowVertices]))
    (subset_convexHull ℝ belowVertices (show ![(0 : ℝ), 1] ∈ belowVertices by
      simp [belowVertices]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  funext k
  fin_cases k <;> simp

theorem zero_mem_belowHull : (0 : Fin 2 → ℝ) ∈ convexHull ℝ belowVertices := by
  have h := convex_convexHull ℝ belowVertices
    (subset_convexHull ℝ belowVertices (show ![(-2 : ℝ), -2] ∈ belowVertices by
      simp [belowVertices]))
    half_mem_belowHull (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (by norm_num)
  convert h using 1
  funext k
  fin_cases k <;> simp <;> norm_num

/-- The example `U = conv{(−2, −2), (1, 0), (0, 1)}`, `d = (0, 0)` (correction to p. 309). -/
noncomputable def belowExample : NashProblem where
  U := convexHull ℝ belowVertices
  d := 0
  compact := Set.Finite.isCompact_convexHull ℝ
    (show Set.Finite ({![-2, -2], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ)) from
      ((Set.finite_singleton _).insert _).insert _)
  convex := convex_convexHull ℝ _
  d_mem := zero_mem_belowHull
  nondeg := ⟨_, half_mem_belowHull, fun i => by simp⟩

theorem belowExample_sum_le (w : Fin 2 → ℝ) (hw : w ∈ belowExample.U) : w 0 + w 1 ≤ 1 := by
  have hconv : Convex ℝ {w : Fin 2 → ℝ | w 0 + w 1 ≤ 1} := by
    rintro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]
  have hsub : belowVertices ⊆ {w : Fin 2 → ℝ | w 0 + w 1 ≤ 1} := by
    intro v hv
    simp only [belowVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num
  exact convexHull_min hsub hconv (show w ∈ convexHull ℝ belowVertices from hw)

/-- **Exercise 309.1, printed description refuted** (O&R, pp. 308–309). The book says Nash's
solution assigns "the pair `(v₁, v₂)` of payoffs in `U` for which the product
`(v₁ − d₁)(v₂ − d₂)` is highest". In Nash's model `U` may contain points below `d` in both
coordinates: for `U = conv{(−2, −2), (1, 0), (0, 1)}`, `d = 0`, the point `(−2, −2) ∈ U` has
product `4`, more than the product at the solution characterised by the axioms
(`exercise_309_1`), which maximises the product over `U ∩ {v ≥ d}` only. -/
theorem exercise_309_1_printed_false :
    ∃ P : NashProblem, ∃ v ∈ P.U, (nashPt P 0 - P.d 0) * (nashPt P 1 - P.d 1) <
      (v 0 - P.d 0) * (v 1 - P.d 1) := by
  refine ⟨belowExample, ![-2, -2], subset_convexHull ℝ belowVertices
    (show ![(-2 : ℝ), -2] ∈ belowVertices by simp [belowVertices]), ?_⟩
  have hn := (isNashPt_iff _ _).1 (nashPt_spec belowExample)
  have hd : belowExample.d = 0 := rfl
  have h0 : (0 : ℝ) ≤ nashPt belowExample 0 := by simpa [hd] using hn.2.1 0
  have h1 : (0 : ℝ) ≤ nashPt belowExample 1 := by simpa [hd] using hn.2.1 1
  have hs := belowExample_sum_le _ hn.1
  simp only [hd, Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (nashPt belowExample 0 - nashPt belowExample 1)]

/-- **Book gap E11** (O&R, p. 308). Without non-degeneracy the product maximiser need not be
unique: for the compact convex `U = {(t, 0) : t ∈ [0, 1]}` with `d = (0, 0) ∈ U` every point of
`U` has product `0`, so the two distinct points `(0, 0)` and `(1, 0)` both maximise it. -/
theorem nashModel_degenerate :
    ∃ U : Set (Fin 2 → ℝ), IsCompact U ∧ Convex ℝ U ∧ (0 : Fin 2 → ℝ) ∈ U ∧
      ∃ v ∈ U, ∃ v' ∈ U, v ≠ v' ∧ ∀ w ∈ U, 0 ≤ w → w 0 * w 1 ≤ v 0 * v 1 ∧
        w 0 * w 1 ≤ v' 0 * v' 1 := by
  refine ⟨Set.Icc 0 ![1, 0], isCompact_Icc, convex_Icc _ _, ⟨le_rfl, fun k => ?_⟩, 0,
    ⟨le_rfl, fun k => ?_⟩, ![1, 0], ⟨fun k => ?_, le_rfl⟩, fun h => ?_, fun w hw _ => ?_⟩
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · have := congrFun h 0
    simp at this
  · have h1 : w 1 = 0 := le_antisymm (by simpa using hw.2 1) (by simpa using hw.1 1)
    simp [h1]

/-! ### The bridge from O&R's model -/

/-- The pair `⟨U, d⟩` of a bargaining problem `⟨X, D, ≿₁, ≿₂⟩` (O&R, p. 301) is a problem of
Nash's model (non-degenerate by Definition 300.1, `claim_15_1_f`). -/
def BargainingProblem.toNashProblem {X : Type u} [TopologicalSpace X]
    (P : BargainingProblem X) : NashProblem where
  U := P.U
  d := P.d
  compact := P.isCompact_U
  convex := P.convex_U
  d_mem := ⟨P.D, rfl⟩
  nondeg := P.claim_15_1_f.2.2

/-- **Bridge** (O&R, pp. 308–309: "Nash showed …"). The utility pair of the Nash solution of
`⟨X, D, ≿₁, ≿₂⟩` (Definition 301.2) is the Nash solution of its pair `⟨U, d⟩`. -/
theorem uvec_nashSolution {X : Type u} [TopologicalSpace X] (P : BargainingProblem X) :
    P.uvec P.nashSolution = nashPt P.toNashProblem := by
  refine (nashPt_eq ((isNashPt_iff _ _).2 ⟨show P.uvec P.nashSolution ∈ Set.range P.uvec
    from ⟨_, rfl⟩, fun i => P.disagree_le i _, ?_⟩)).symm
  intro w hw _
  obtain ⟨y, rfl⟩ : w ∈ Set.range P.uvec := hw
  exact P.nashProduct_le_nashSolution y

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# PAR and strict individual rationality: Exercise 309.2 (O&R, §15.3.3, p. 309)

* **PAR is not superfluous** (`claim_15_3_i`): the solution `F ≡ D` (`disagreementSolution`)
  satisfies SYM and IIA, violates PAR and differs from the Nash solution.
* **Exercise 309.2** asks for a solution different from the Nash solution satisfying SYM, IIA
  and strict individual rationality (`SatisfiesStrictIR`). **The printed claim is false**: in
  O&R's model SYM, IIA and strict individual rationality already characterise the Nash solution
  (`strictIR_characterization`, Roth's (1977) theorem transposed; Roth's own statement in
  Nash's model is `claim_15_3_j` in `NashModel`), so no such
  solution exists (`exercise_309_2_printed_false`; the corrected statement `exercise_309_2`:
  with weak individual rationality `F ≡ D` is such a solution, and with strict individual
  rationality only the Nash solution qualifies).
* Proof: on the problem `⟨X, D, ≿'₁, ≿'₂⟩` of Proposition 307.2, Step 2 (utility set the
  triangle `{w ≥ 0, w₁ + w₂ ≤ 2}`), SYM puts the solution `z` on the diagonal, `u'(z) = (t, t)`,
  with `t > 0` by strict individual rationality. If `t < 1`, the IIA modification of player 2's
  preferences above `z` given by `u''₂ = κ g_κ(u'₂)` (`kapProblem`; `g_κ(b) = min (b/κ)
  (2 − κ(2 − b))` is linear up to `2κ/(1 + κ) ≥ t` and concave, `κ = (1 + t)/2`) is a symmetric
  problem whose symmetry function (`kapSwap`, `(a, b) ↦ (g_κ(b), h_κ(a))` in `u'`-utilities)
  sends `z` to an agreement with `u'₁ = t/κ ≠ t`: SYM and IIA contradict each other. So `t = 1`
  and `z = x*` (`step2Problem_eq_of_strictIR`). The two IIA steps of Proposition 307.2
  (`claim_15_3_h`) then give `F = x*` on every problem. The verbal part (ii) ("account for the
  difference" with Roth's result) has no difference to account for.
* Faithfulness checks: SYM's two-point symmetry functions are the book's
  (`isSymmetryFunction_iff_affine`, via `BargainingProblem.affine_of_pref_iff`), and an IIA
  modification lowers player `i`'s normalised utility above `x*` only
  (`isIIAModification_gain_le`), a special case of Nash's IIA, which is why Roth's argument
  transfers.
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

/-! ### PAR: the solution `F ≡ D` -/

theorem disagreementSolution_SYM : SatisfiesSYM disagreementSolution.{u} :=
  fun _ _ _ _ h => h.1

theorem disagreementSolution_IIA : SatisfiesIIA disagreementSolution.{u} :=
  fun _ _ _ _ _ h => h.1.symm

/-- The Nash solution of the triangle pie is the equal split. -/
theorem trianglePie_nashSolution : trianglePie.nashSolution = triangleHalf :=
  (trianglePie.eq_nashSolution trianglePie_isNashSolution).symm

/-- **Claim** (O&R, §15.3.3, p. 309). The solution `F(X, D, ≿₁, ≿₂) = D` satisfies SYM and IIA,
violates PAR, and differs from the Nash solution. -/
theorem claim_15_3_i :
    SatisfiesSYM disagreementSolution.{0} ∧ SatisfiesIIA disagreementSolution.{0} ∧
      ¬ SatisfiesPAR disagreementSolution.{0} ∧
      disagreementSolution.{0} ≠ nashBargainingSolution.{0} := by
  refine ⟨disagreementSolution_SYM, disagreementSolution_IIA, fun h => ?_, fun h => ?_⟩
  · have hE := (satisfiesPAR_iff _).1 h triangle trianglePie
    refine hE ⟨triangleHalf, fun k => ?_, 0, ?_⟩
    · change trianglePie.u k trianglePie.D ≤ trianglePie.u k triangleHalf
      simp only [trianglePie_u]
      change (0 : ℝ) ≤ 1 / 2
      norm_num
    · change trianglePie.u 0 trianglePie.D < trianglePie.u 0 triangleHalf
      simp only [trianglePie_u]
      change (0 : ℝ) < 1 / 2
      norm_num
  · have h1 := congrArg (fun F : BargainingSolution.{0} => F triangle trianglePie) h
    change trianglePie.D = nashBargainingSolution triangle trianglePie at h1
    have h2 := trianglePie.nashSolution_spec.gain_pos 0
    change 0 < trianglePie.u 0 trianglePie.nashSolution - trianglePie.u 0 trianglePie.D at h2
    change trianglePie.D = trianglePie.nashSolution at h1
    rw [← h1, sub_self] at h2
    exact lt_irrefl 0 h2

/-! ### The definitions behind Exercise 309.2 match the book's

Two checks that the Lean forms of SYM and IIA are the book's and not stronger. Symmetry
functions are tested on two-point lotteries only; this is equivalent to the book's condition on
all of `L(X)`, because it forces `uⱼ ∘ φ` to be a positive affine transformation of `uᵢ`
(`isSymmetryFunction_iff_affine`), which transfers expected utilities of every lottery. And an
IIA modification at `x*` is, in normalised utilities `vᵢ(D) = 0`, `vᵢ(x*) = 1`, a map
`v'ᵢ = ψ ∘ vᵢ` with `ψ(s) ≤ s` for all `s` and `ψ(s) = s` for `s ≤ 1`
(`isIIAModification_gain_le`): the utility set is pushed down in coordinate `i` above `x*`
only, so (for a comprehensive set) it shrinks to a subset still containing `u(x*)`, an instance
of Nash's IIA. -/

/-- A utility `v` inducing player `i`'s relation `≿ᵢ` on two-point lotteries is a positive affine
transformation of `uᵢ` (the uniqueness half of the vNM theorem, for an arbitrary function `v`). -/
theorem BargainingProblem.affine_of_pref_iff [TopologicalSpace X] (P : BargainingProblem X)
    (i : Fin 2) (v : X → ℝ) (h : ∀ L M, P.Pref i L M ↔ EUPref v L M) :
    ∃ a > 0, ∃ b, ∀ x, v x = a * P.u i x + b := by
  have hind : ∀ L M : Lottery2 X, L.eu (P.u i) = M.eu (P.u i) → L.eu v = M.eu v :=
    fun L M hLM => le_antisymm ((h M L).1 ((P.pref_iff i M L).2 hLM.le))
      ((h L M).1 ((P.pref_iff i L M).2 hLM.ge))
  obtain ⟨x0, hx0⟩ := P.exists_gt
  have hu0 : P.u i P.D < P.u i x0 := hx0 i
  have hv0 : v P.D < v x0 := by
    have hn : ¬ P.Pref i (sure P.D) (sure x0) := by
      rw [BargainingProblem.pref_iff, eu_sure, eu_sure, not_le]
      exact hu0
    rw [h] at hn
    simp only [EUPref, eu_sure, not_le] at hn
    exact hn
  set c := P.u i x0 - P.u i P.D with hc
  have hcpos : 0 < c := by linarith
  refine ⟨(v x0 - v P.D) / c, div_pos (by linarith) hcpos,
    v P.D - (v x0 - v P.D) / c * P.u i P.D, fun x => ?_⟩
  have hxD := P.disagree_le i x
  rcases le_or_gt (P.u i x) (P.u i x0) with hle | hlt
  · have hp0 : 0 ≤ (P.u i x - P.u i P.D) / c := div_nonneg (by linarith) hcpos.le
    have hp1 : (P.u i x - P.u i P.D) / c ≤ 1 := by rw [div_le_one hcpos]; linarith
    have he := hind (sure x) (mix ⟨_, hp0, hp1⟩ x0 P.D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at he
    simp only at he
    rw [he]
    field_simp
    ring
  · have hc2 : 0 < P.u i x - P.u i P.D := by linarith
    have hp0 : 0 ≤ c / (P.u i x - P.u i P.D) := div_nonneg hcpos.le hc2.le
    have hp1 : c / (P.u i x - P.u i P.D) ≤ 1 := by rw [div_le_one hc2]; linarith
    have he := hind (sure x0) (mix ⟨_, hp0, hp1⟩ x P.D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at he
    simp only at he
    field_simp at he ⊢
    linear_combination (-1 : ℝ) * he

/-- **Definition 305.1** (O&R, p. 305), faithfulness of the two-point form: `φ` is a symmetry
function iff `φ(D) = D`, `φ` is an involution in the book's form, and for `i ≠ j` the utility
`uⱼ ∘ φ` is a positive affine transformation of `uᵢ`. The latter makes `L₁ ≿ᵢ L₂ ⇔
φ(L₁) ≿ⱼ φ(L₂)` hold for lotteries of any support, so `IsSymmetryFunction` (and hence SYM) is
exactly the book's notion. -/
theorem isSymmetryFunction_iff_affine [TopologicalSpace X] (P : BargainingProblem X)
    (φ : X → X) :
    IsSymmetryFunction P φ ↔ φ P.D = P.D ∧ (∀ x y, φ x = y ↔ φ y = x) ∧
      ∀ i j : Fin 2, j ≠ i → ∃ a > 0, ∃ b, ∀ x, P.u j (φ x) = a * P.u i x + b := by
  constructor
  · rintro ⟨hD, hinv, hpref⟩
    exact ⟨hD, hinv, fun i j hji =>
      P.affine_of_pref_iff i (P.u j ∘ φ) fun L M => (hpref i j hji L M).trans Iff.rfl⟩
  · rintro ⟨hD, hinv, haff⟩
    refine ⟨hD, hinv, fun i j hji L M => ?_⟩
    obtain ⟨a, ha, b, hab⟩ := haff i j hji
    have e : P.u j ∘ φ = fun x => a * P.u i x + b := funext hab
    simp only [BargainingProblem.pref_iff, Lottery2.eu_map, e, eu_affine]
    rw [add_le_add_iff_right, mul_le_mul_iff_of_pos_left ha]

/-- **IIA** (O&R, p. 306) in utility form: if `≿'ᵢ` is an IIA modification of `≿ᵢ` at `x*` with
`x* ≻ᵢ D`, then with gains `gᵢ = uᵢ − uᵢ(D)`, `g'ᵢ = u'ᵢ − u'ᵢ(D)` normalised at `x*`,
`g'ᵢ(x)/g'ᵢ(x*) ≤ gᵢ(x)/gᵢ(x*)` for every `x`, with equality when `x ≾ᵢ x*` (stated
cross-multiplied). -/
theorem isIIAModification_gain_le [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2}
    {xs : X} (h : IsIIAModification P Q i xs) (hpos : P.u i P.D < P.u i xs) (x : X) :
    (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) ≤
        (P.u i x - P.u i P.D) * (Q.u i xs - Q.u i P.D) ∧
      (P.u i x ≤ P.u i xs → (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) =
        (P.u i x - P.u i P.D) * (Q.u i xs - Q.u i P.D)) := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  have hg : 0 < P.u i xs - P.u i P.D := by linarith
  have hPD := P.disagree_le i x
  have heq : P.u i x ≤ P.u i xs → (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) =
      (P.u i x - P.u i P.D) * (Q.u i xs - Q.u i P.D) := by
    intro hx
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (P.u i x - P.u i P.D) / (P.u i xs - P.u i P.D) :=
      ⟨_, rfl⟩
    have hq0 : 0 ≤ q := hqdef ▸ div_nonneg (by linarith) hg.le
    have hq1 : q ≤ 1 := hqdef ▸ (div_le_one hg).2 (by linarith)
    have hqm : q * (P.u i xs - P.u i P.D) = P.u i x - P.u i P.D := by
      rw [hqdef]
      exact div_mul_cancel₀ _ hg.ne'
    have hb := h2 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hx))
      ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
    simp only [BargainingProblem.indiff_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
    rw [hb]
    linear_combination (Q.u i xs - Q.u i P.D) * hqm
  rcases le_or_gt (P.u i x) (P.u i xs) with hx | hx
  · exact ⟨(heq hx).le, heq⟩
  · refine ⟨?_, fun h' => absurd h' (not_le.2 hx)⟩
    have hgx : 0 < P.u i x - P.u i P.D := by linarith
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (P.u i xs - P.u i P.D) / (P.u i x - P.u i P.D) :=
      ⟨_, rfl⟩
    have hq0 : 0 ≤ q := hqdef ▸ div_nonneg hg.le hgx.le
    have hq1 : q ≤ 1 := hqdef ▸ (div_le_one hgx).2 (by linarith)
    have hqm : q * (P.u i x - P.u i P.D) = P.u i xs - P.u i P.D := by
      rw [hqdef]
      exact div_mul_cancel₀ _ hgx.ne'
    have hb := h1 x ⟨q, hq0, hq1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hx.le))
      ((P.indiff_iff _ _ _).2 (by rw [BargainingProblem.eu_pD, eu_sure]; simp only; linarith))
    simp only [BargainingProblem.pref_iff, BargainingProblem.pD, eu_mix, eu_sure] at hb
    have hb' : q * (Q.u i x - Q.u i P.D) ≤ Q.u i xs - Q.u i P.D := by linarith
    have hm := mul_le_mul_of_nonneg_right hb' hgx.le
    have e : (Q.u i x - Q.u i P.D) * (P.u i xs - P.u i P.D) =
        q * (Q.u i x - Q.u i P.D) * (P.u i x - P.u i P.D) := by
      rw [← hqm]
      ring
    rw [e]
    linarith

/-! ### Exercise 309.2: SYM, IIA and strict individual rationality -/

/-- **Strict individual rationality** (O&R, p. 309): `F(X, D, ≿₁, ≿₂) ≻ᵢ D` for `i = 1, 2`. -/
def SatisfiesStrictIR (F : BargainingSolution.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2),
    P.Strict i (sure (F X P)) (sure P.D)

/-- The Nash solution is strictly individually rational. -/
theorem nashBargainingSolution_strictIR : SatisfiesStrictIR nashBargainingSolution.{u} := by
  intro X _ P i
  rw [BargainingProblem.strict_iff, eu_sure, eu_sure]
  exact sub_pos.1 (P.nashSolution_spec.gain_pos i)

/-- The concave utility transformation `g_κ(b) = min (b/κ) (2 − κ(2 − b))` used to modify
player 2's preferences above `z` (linear with slope `1/κ` up to `2κ/(1 + κ)`). -/
noncomputable def kapG (k b : ℝ) : ℝ :=
  min (b / k) (2 - k * (2 - b))

/-- The inverse `h_κ(a) = max (κ a) (2 − (2 − a)/κ)` of `g_κ`. -/
noncomputable def kapH (k a : ℝ) : ℝ :=
  max (k * a) (2 - (2 - a) / k)

theorem kapG_kapH {k : ℝ} (hk0 : 0 < k) (a : ℝ) : kapG k (kapH k a) = a := by
  have hk := hk0.ne'
  rcases le_total (k * a) (2 - (2 - a) / k) with h | h
  · rw [kapH, max_eq_right h, kapG]
    have e : 2 - k * (2 - (2 - (2 - a) / k)) = a := by
      field_simp
      ring
    rw [e]
    apply min_eq_right
    rw [le_div_iff₀ hk0]
    linarith
  · rw [kapH, max_eq_left h, kapG]
    have e : k * a / k = a := by field_simp
    rw [e]
    apply min_eq_left
    have h' : 2 * k - (2 - a) ≤ k * (k * a) := by
      have := mul_le_mul_of_nonneg_left h hk0.le
      have e2 : k * (2 - (2 - a) / k) = 2 * k - (2 - a) := by
        field_simp
      linarith
    nlinarith

theorem kapH_kapG {k : ℝ} (hk0 : 0 < k) (b : ℝ) : kapH k (kapG k b) = b := by
  have hk := hk0.ne'
  rcases le_total (b / k) (2 - k * (2 - b)) with h | h
  · rw [kapG, min_eq_left h, kapH]
    have e : k * (b / k) = b := by field_simp
    rw [e]
    apply max_eq_left
    have h2 : (2 - b) * k ≤ 2 - b / k := by linarith
    have h3 : 2 - b ≤ (2 - b / k) / k := by
      rw [le_div_iff₀ hk0]
      exact h2
    linarith
  · rw [kapG, min_eq_right h, kapH]
    have e : 2 - (2 - (2 - k * (2 - b))) / k = b := by
      field_simp
      ring
    rw [e]
    apply max_eq_right
    have h' : k * (2 - k * (2 - b)) ≤ b := by rwa [le_div_iff₀ hk0, mul_comm] at h
    linarith

theorem kapG_strictMono {k : ℝ} (hk0 : 0 < k) : StrictMono (kapG k) := by
  intro b b' h
  exact min_lt_min (div_lt_div_of_pos_right h hk0) (by nlinarith)

theorem kapH_strictMono {k : ℝ} (hk0 : 0 < k) : StrictMono (kapH k) := by
  intro a a' h
  exact max_lt_max (by nlinarith) (by
    have := div_lt_div_of_pos_right (by linarith : 2 - a' < 2 - a) hk0
    linarith)

theorem kapG_le {k : ℝ} (hk0 : 0 < k) (b : ℝ) : k * kapG k b ≤ b := by
  have := mul_le_mul_of_nonneg_left (min_le_left (b / k) (2 - k * (2 - b))) hk0.le
  rw [mul_div_cancel₀ _ hk0.ne'] at this
  exact this

theorem kapG_of_le {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {b : ℝ} (hb : b * (1 + k) ≤ 2 * k) :
    kapG k b = b / k := by
  apply min_eq_left
  rw [div_le_iff₀ hk0]
  nlinarith

theorem kapG_nonneg {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ kapG k b :=
  le_min (div_nonneg hb hk0.le) (by nlinarith)

theorem kapH_nonneg (k : ℝ) {a : ℝ} (hk0 : 0 < k) (ha : 0 ≤ a) : 0 ≤ kapH k a :=
  le_max_of_le_left (mul_nonneg hk0.le ha)

theorem kapG_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : kapG k 0 = 0 := by
  rw [kapG_of_le hk0 hk1 (by nlinarith), zero_div]

theorem kapH_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : kapH k 0 = 0 := by
  have h := kapH_kapG hk0 0
  rwa [kapG_zero hk0 hk1] at h

theorem kapG_two_sub (k a : ℝ) :
    kapG k (2 - a) = 2 - kapH k a := by
  rw [kapG, kapH]
  have e1 : 2 - k * (2 - (2 - a)) = 2 - k * a := by ring
  rw [e1]
  rcases le_total (k * a) (2 - (2 - a) / k) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith)]

/-- `g_κ` is concave. -/
theorem kapG_concave {k : ℝ} (hk0 : 0 < k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b b' : ℝ) :
    p * kapG k b + (1 - p) * kapG k b' ≤ kapG k (p * b + (1 - p) * b') := by
  have hq : 0 ≤ 1 - p := by linarith
  refine le_min ?_ ?_
  · have h1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (b / k) (2 - k * (2 - b))) hp0)
      (mul_le_mul_of_nonneg_left (min_le_left (b' / k) (2 - k * (2 - b'))) hq)
    have e : p * (b / k) + (1 - p) * (b' / k) = (p * b + (1 - p) * b') / k := by
      field_simp
    rw [kapG, kapG]
    linarith
  · have h1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_right (b / k) (2 - k * (2 - b))) hp0)
      (mul_le_mul_of_nonneg_left (min_le_right (b' / k) (2 - k * (2 - b'))) hq)
    rw [kapG, kapG]
    nlinarith

/-! #### The modified problem and its symmetry function -/

/-- `L.eu (c · v) = c · L.eu v`. -/
theorem eu_const_mul (v : X → ℝ) (c : ℝ) (L : Lottery2 X) :
    L.eu (fun x => c * v x) = c * L.eu v := by
  simp only [Lottery2.eu]
  ring

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The utilities of the modification of `⟨X, D, ≿'₁, ≿'₂⟩` (Step 2 of Proposition 307.2):
player 1 keeps `u'₁`, player 2 gets `κ g_κ(u'₂)`. -/
noncomputable def kapU (k : ℝ) (i : Fin 2) (x : X) : ℝ :=
  if i = 0 then P.step2U 0 x else k * kapG k (P.step2U 1 x)

theorem kapU_zero (k : ℝ) : P.kapU k 0 = P.step2U 0 :=
  funext fun x => by simp [kapU]

theorem kapU_one (k : ℝ) (x : X) : P.kapU k 1 x = k * kapG k (P.step2U 1 x) := by
  simp [kapU]

theorem continuous_kapU (k : ℝ) (i : Fin 2) : Continuous (P.kapU k i) := by
  have h1 := P.continuous_step2U 1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, kapU_zero]
    exact P.continuous_step2U 0
  · have e : P.kapU k 1 = fun x => k * kapG k (P.step2U 1 x) := funext (P.kapU_one k)
    simp only [Fin.mk_one, Fin.isValue, e, kapG]
    exact continuous_const.mul ((h1.div_const k).min (continuous_const.sub
      (continuous_const.mul (continuous_const.sub h1))))

theorem kapU_le_iff {k : ℝ} (hk0 : 0 < k) (i : Fin 2) (x y : X) :
    P.kapU k i x ≤ P.kapU k i y ↔ P.step2Problem.u i x ≤ P.step2Problem.u i y := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, kapU_zero, step2Problem_u]
  · simp only [Fin.mk_one, Fin.isValue, kapU_one, step2Problem_u]
    rw [mul_le_mul_iff_of_pos_left hk0]
    exact (kapG_strictMono hk0).le_iff_le

theorem kapU_convex {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x y : X) (p : unitInterval) :
    ∃ z, ∀ i, P.kapU k i z = p * P.kapU k i x + (1 - p) * P.kapU k i y := by
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have hq : (0 : ℝ) ≤ 1 - p := by linarith
  set a := (p : ℝ) * P.step2U 0 x + (1 - p) * P.step2U 0 y with ha
  set c := (p : ℝ) * kapG k (P.step2U 1 x) + (1 - p) * kapG k (P.step2U 1 y) with hc
  have hx := P.step2U_sum_le x
  have hy := P.step2U_sum_le y
  have hgx := kapG_nonneg hk0 hk1 (P.step2U_nonneg 1 x)
  have hgy := kapG_nonneg hk0 hk1 (P.step2U_nonneg 1 y)
  have ha0 : 0 ≤ a := add_nonneg (mul_nonneg hp0 (P.step2U_nonneg 0 x))
    (mul_nonneg hq (P.step2U_nonneg 0 y))
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hp0 hgx) (mul_nonneg hq hgy)
  have hcle : c ≤ kapG k (2 - a) := by
    refine (kapG_concave hk0 hp0 hp1 _ _).trans ((kapG_strictMono hk0).monotone ?_)
    nlinarith [mul_le_mul_of_nonneg_left hx hp0, mul_le_mul_of_nonneg_left hy hq]
  have hhle : kapH k c ≤ 2 - a := by
    have := (kapH_strictMono hk0).monotone hcle
    rwa [kapH_kapG hk0] at this
  obtain ⟨z, hz0, hz1⟩ := P.step2U_surj ha0 (kapH_nonneg k hk0 hc0) (by linarith)
  refine ⟨z, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, kapU_zero, hz0, ha]
  · simp only [Fin.mk_one, Fin.isValue, kapU_one, hz1, kapG_kapH hk0, hc]
    ring

/-- The modified problem `⟨X, D, ≿'₁, ≿''₂⟩` with `u''₂ = κ g_κ(u'₂)` (`0 < κ < 1`): a
bargaining problem (convexity from the concavity of `g_κ`). -/
noncomputable def kapProblem {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : BargainingProblem X :=
  P.step2Problem.ofOrderEquiv (P.kapU k) (P.continuous_kapU k) (P.kapU_le_iff hk0)
    (P.kapU_convex hk0 hk1)

theorem kapProblem_u {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (P.kapProblem hk0 hk1).u = P.kapU k :=
  rfl

theorem kapProblem_D {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : (P.kapProblem hk0 hk1).D = P.D :=
  rfl

theorem step2U_eq_of {x y : X} (h0 : P.step2U 0 x = P.step2U 0 y)
    (h1 : P.step2U 1 x = P.step2U 1 y) : y = x :=
  P.step2Problem.nonredundant x y (Fin.forall_fin_two.2 ⟨h0, h1⟩)

theorem kapSwap_exists {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : X) :
    ∃ y, P.step2U 0 y = kapG k (P.step2U 1 x) ∧ P.step2U 1 y = kapH k (P.step2U 0 x) := by
  refine P.step2U_surj (kapG_nonneg hk0 hk1 (P.step2U_nonneg 1 x))
    (kapH_nonneg k hk0 (P.step2U_nonneg 0 x)) ?_
  have hs := P.step2U_sum_le x
  have h := (kapG_strictMono hk0).monotone (by linarith : P.step2U 1 x ≤ 2 - P.step2U 0 x)
  rw [kapG_two_sub] at h
  linarith

/-- The symmetry function of the modified problem: an agreement with `(u'₁, u'₂) = (a, b)` is
sent to one with `(u'₁, u'₂) = (g_κ(b), h_κ(a))`. -/
noncomputable def kapSwap {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : X) : X :=
  (P.kapSwap_exists hk0 hk1 x).choose

theorem kapSwap_spec {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (x : X) :
    P.step2U 0 (P.kapSwap hk0 hk1 x) = kapG k (P.step2U 1 x) ∧
      P.step2U 1 (P.kapSwap hk0 hk1 x) = kapH k (P.step2U 0 x) :=
  (P.kapSwap_exists hk0 hk1 x).choose_spec

/-- The modified problem is symmetric (with a symmetry function that is not the utility swap
of `⟨X, D, ≿'₁, ≿'₂⟩`). -/
theorem kapSwap_isSymmetryFunction {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsSymmetryFunction (P.kapProblem hk0 hk1) (P.kapSwap hk0 hk1) := by
  set ψ := P.kapSwap hk0 hk1
  have hinv : ∀ x, ψ (ψ x) = x := fun x => by
    refine P.step2U_eq_of ?_ ?_
    · rw [(P.kapSwap_spec hk0 hk1 _).1, (P.kapSwap_spec hk0 hk1 x).2, kapG_kapH hk0]
    · rw [(P.kapSwap_spec hk0 hk1 _).2, (P.kapSwap_spec hk0 hk1 x).1, kapH_kapG hk0]
  have hu10 : ∀ x, P.kapU k 1 (ψ x) = k * P.kapU k 0 x := fun x => by
    rw [kapU_one, (P.kapSwap_spec hk0 hk1 x).2, kapG_kapH hk0, kapU_zero]
  have hu01 : ∀ x, P.kapU k 0 (ψ x) = k⁻¹ * P.kapU k 1 x := fun x => by
    rw [kapU_one, kapU_zero, (P.kapSwap_spec hk0 hk1 x).1, ← mul_assoc,
      inv_mul_cancel₀ hk0.ne', one_mul]
  refine ⟨?_, fun x y => ⟨fun h => h ▸ hinv x, fun h => h ▸ hinv y⟩, fun i j hji L M => ?_⟩
  · refine P.step2U_eq_of ?_ ?_
    · change P.step2U 0 P.D = P.step2U 0 (ψ P.D)
      rw [(P.kapSwap_spec hk0 hk1 _).1, P.step2U_D, P.step2U_D, kapG_zero hk0 hk1]
    · change P.step2U 1 P.D = P.step2U 1 (ψ P.D)
      rw [(P.kapSwap_spec hk0 hk1 _).2, P.step2U_D, P.step2U_D, kapH_zero hk0 hk1]
  · simp only [pref_iff, Lottery2.eu_map, kapProblem_u]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · have e : P.kapU k 1 ∘ ψ = fun x => k * P.kapU k 0 x := funext hu10
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e, eu_const_mul]
      exact (mul_le_mul_iff_of_pos_left hk0).symm
    · have e : P.kapU k 0 ∘ ψ = fun x => k⁻¹ * P.kapU k 1 x := funext hu01
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e, eu_const_mul]
      exact (mul_le_mul_iff_of_pos_left (inv_pos.2 hk0)).symm
    · exact absurd rfl hji

/-- The modified problem is an IIA modification of `⟨X, D, ≿'₁, ≿'₂⟩` for player 2 at any `z`
whose utility `u'₂(z) = t` lies in the linear range of `g_κ` (`t (1 + κ) ≤ 2κ`). -/
theorem kap_isIIAModification {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (z : X)
    (hz : P.step2U 1 z * (1 + k) ≤ 2 * k) :
    IsIIAModification P.step2Problem (P.kapProblem hk0 hk1) 1 z := by
  have hz0 := P.step2U_nonneg 1 z
  have hgz : k * kapG k (P.step2U 1 z) = P.step2U 1 z := by
    rw [kapG_of_le hk0 hk1 hz]
    field_simp
  have hD1 : P.kapU k 1 P.D = 0 := by
    rw [kapU_one, P.step2U_D, kapG_zero hk0 hk1, mul_zero]
  have hRD : P.step2Problem.D = P.D := rfl
  refine ⟨rfl, fun j hj L M => ?_, fun x y => ?_, fun x p hx hind => ?_, fun x p hx hind => ?_⟩
  · have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    subst hj0
    simp only [pref_iff, kapProblem_u, kapU_zero]
    rfl
  · simp only [pref_iff, eu_sure, kapProblem_u]
    exact P.kapU_le_iff hk0 1 y x
  · rw [indiff_iff, eu_pD, eu_sure] at hind
    simp only [step2Problem_u, hRD, P.step2U_D, mul_zero, add_zero] at hind
    simp only [pref_iff, eu_sure, kapProblem_u]
    rw [show P.step2Problem.pD p x = mix p x P.D from rfl, eu_mix, hD1, kapU_one, kapU_one, hgz,
      mul_zero, add_zero, ← hind]
    exact mul_le_mul_of_nonneg_left (kapG_le hk0 _) (unitInterval.nonneg p)
  · rw [indiff_iff, eu_pD, eu_sure] at hind
    simp only [step2Problem_u, hRD, P.step2U_D, mul_zero, add_zero] at hind
    have hp0 := unitInterval.nonneg p
    have hp1 := unitInterval.le_one p
    simp only [indiff_iff, eu_sure, kapProblem_u]
    rw [show P.step2Problem.pD p z = mix p z P.D from rfl, eu_mix, hD1, kapU_one, kapU_one, hgz,
      mul_zero, add_zero, hind, kapG_of_le hk0 hk1 (by nlinarith)]
    field_simp

end BargainingProblem

/-- With SYM, IIA and strict individual rationality, the solution of the problem
`⟨X, D, ≿'₁, ≿'₂⟩` of Proposition 307.2, Step 2 is `x*` (PAR is not used). -/
theorem step2Problem_eq_of_strictIR {F : BargainingSolution.{u}} (hSYM : SatisfiesSYM F)
    (hIIA : SatisfiesIIA F) (hIR : SatisfiesStrictIR F) (X : Type u) [TopologicalSpace X]
    (P : BargainingProblem X) : F X P.step2Problem = P.nashSolution := by
  set R := P.step2Problem
  set z := F X R with hzdef
  have hfix : P.step2Swap z = z := hSYM X R _ (claim_15_3_g P).1
  have ht : P.step2U 0 z = P.step2U 1 z := by
    have := (P.step2Swap_spec z).1
    rwa [hfix] at this
  have htpos : 0 < P.step2U 1 z := by
    have h := hIR X R 1
    rw [BargainingProblem.strict_iff, eu_sure, eu_sure] at h
    change P.step2U 1 P.D < P.step2U 1 z at h
    rwa [P.step2U_D] at h
  have hsum := P.step2U_sum_le z
  set t := P.step2U 1 z with htdef
  have hle : t ≤ 1 := by linarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    set k := (1 + t) / 2 with hkdef
    have hk0 : 0 < k := by linarith
    have hk1 : k < 1 := by linarith
    have hz : P.step2U 1 z * (1 + k) ≤ 2 * k := by
      rw [← htdef, hkdef]
      nlinarith
    set S := P.kapProblem hk0 hk1
    have hFS : F X R = F X S := hIIA X R S 1 (P.kap_isIIAModification hk0 hk1 z hz)
    have hψ := hSYM X S _ (P.kapSwap_isSymmetryFunction hk0 hk1)
    rw [← hFS] at hψ
    have h0 := (P.kapSwap_spec hk0 hk1 z).1
    rw [hψ, ht, kapG_of_le hk0 hk1 hz] at h0
    have h1 : t < t / k := by
      rw [lt_div_iff₀ hk0]
      nlinarith
    rw [← htdef] at h0
    linarith
  · refine (P.step2U_eq_of ?_ ?_).symm
    · rw [P.step2U_nash, ht, heq]
    · rw [P.step2U_nash, ← htdef, heq]

/-- **Roth's theorem in O&R's model** (O&R, §15.3.3, p. 309; Roth 1977 is `claim_15_3_j` in
Nash's model). The Nash solution is the only bargaining solution satisfying SYM, IIA and strict
individual rationality (covariance is built into Definition 301.1; PAR is not needed). -/
theorem strictIR_characterization (F : BargainingSolution.{u}) :
    (SatisfiesSYM F ∧ SatisfiesIIA F ∧ SatisfiesStrictIR F) ↔
      ∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X),
        F X P = nashBargainingSolution X P := by
  constructor
  · rintro ⟨hSYM, hIIA, hIR⟩ X _ P
    have hFQ := step2Problem_eq_of_strictIR hSYM hIIA hIR X P
    have hh := claim_15_3_h P
    have e1 : F X P.step2Problem = F X P.step2Mid :=
      hIIA X _ _ 0 (by rw [hFQ]; exact hh.2.1)
    have e2 : F X P.step2Mid = F X P := hIIA X _ _ 1 (by rw [← e1, hFQ]; exact hh.2.2)
    rw [← e2, ← e1, hFQ]
    rfl
  · intro h
    have hF : F = nashBargainingSolution :=
      funext fun X => funext fun _ => funext fun P => h X P
    subst hF
    exact ⟨lemma_306_1, lemma_307_1, nashBargainingSolution_strictIR⟩

/-- **Exercise 309.2(i), printed claim refuted** (O&R, p. 309). The book asks to show that some
solution different from the Nash solution satisfies SYM, IIA and strict individual
rationality. There is none: these three axioms characterise the Nash solution
(`strictIR_characterization`). -/
theorem exercise_309_2_printed_false :
    ¬ ∃ F : BargainingSolution.{u}, SatisfiesSYM F ∧ SatisfiesIIA F ∧ SatisfiesStrictIR F ∧
      F ≠ nashBargainingSolution.{u} := by
  rintro ⟨F, hSYM, hIIA, hIR, hne⟩
  have h := (strictIR_characterization F).1 ⟨hSYM, hIIA, hIR⟩
  exact hne (funext fun X => funext fun _ => funext fun P => h X P)

/-- **Exercise 309.2(i), corrected** (O&R, p. 309). Dropping strictness, there is a solution
different from the Nash solution satisfying SYM, IIA and (weak) individual rationality
`F(X, D, ≿₁, ≿₂) ≿ᵢ D`: the solution `F ≡ D` of `claim_15_3_i`; and every solution satisfying
SYM, IIA and strict individual rationality is the Nash solution. -/
theorem exercise_309_2 :
    (SatisfiesSYM disagreementSolution.{0} ∧ SatisfiesIIA disagreementSolution.{0} ∧
      (∀ (X : Type) [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2),
        P.Pref i (sure (disagreementSolution X P)) (sure P.D)) ∧
      disagreementSolution.{0} ≠ nashBargainingSolution.{0}) ∧
    ∀ F : BargainingSolution.{u}, SatisfiesSYM F → SatisfiesIIA F → SatisfiesStrictIR F →
      F = nashBargainingSolution.{u} := by
  refine ⟨⟨claim_15_3_i.1, claim_15_3_i.2.1, fun X _ P i => le_rfl, claim_15_3_i.2.2.2⟩,
    fun F hSYM hIIA hIR => ?_⟩
  have h := (strictIR_characterization F).1 ⟨hSYM, hIIA, hIR⟩
  exact funext fun X => funext fun _ => funext fun P => h X P

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Is any axiom superfluous? SYM and IIA (O&R, §15.3.3, pp. 309–310, and the Notes, p. 312)

* Utility representations: equivalent utilities have proportional gains
  (`gain_cross_of_euPref`); symmetry functions rescale gains (`IsSymmetryFunction.gain_map`);
  an IIA modification lowers the normalised gains of the modified player
  (`IsIIAModification.gain_le`) and rescales the other's (`IsIIAModification.gain_other`).
* **SYM**: the asymmetric Nash solutions (`asymNashSolution`, `0 < α < 1`). **Exercise 310.1**:
  well defined (`exercise_310_1_i`: a unique maximiser of `u₁^α u₂^{1−α}`, through MWG 22's
  weighted Nash points on the comprehensive hull of `⟨U, d⟩` (`NashModel`), and independent of
  the utilities), PAR (`exercise_310_1_ii`), IIA in O&R's sense (`exercise_310_1_iii`, proved
  directly: MWG's IIA is set contraction), and for `α ≠ ½` it differs from the Nash solution
  (`exercise_310_1_iv`, on the triangle pie, via `log x < x − 1`). Bridge: `uvec_asymNash`
  (MWG's `nashSol (α, 1 − α)` of the hull).
* **IIA**: the Kalai–Smorodinsky solution (`ksSolution`). **Exercise 310.2**: well defined
  (`exercise_310_2_i`; existence through MWG's `ks` of the hull, `uvec_ksPoint`, MWG's ray point
  being strongly efficient here because best agreements are unique), SYM (`exercise_310_2_ii`),
  PAR (`exercise_310_2_iii`), and it differs from the Nash solution (`exercise_310_2_iv`, on the
  problem `kitePie`: `(8/7, 6/7)` against `(1, 1)`).
* `claim_15_3_k`: the asymmetric Nash solutions (`α ≠ ½`) violate SYM and the
  Kalai–Smorodinsky solution violates IIA (from Proposition 307.2).
* Notes: `claim_15_N_a` (Kalai–Smorodinsky's axiomatisation, MWG's `exercise_22_E_6`, in the
  `⟨U, d⟩` model); `claim_15_N_b` (axiomatisations of the asymmetric Nash solutions: the
  direction "they satisfy the axioms other than symmetry" in MWG's setting; the converse is in
  `ORNashSolution/AsymmetricNash.lean`).

The negative statements (a solution violates an axiom, differs from the Nash solution) are
witnessed by problems on subsets of `ℝ²`, so they are stated for solutions on `Type`.
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

/-! ### Utility representations: proportional gains -/

/-- If two utilities `v, w` with the same worst point `D` represent the same preferences on
two-point lotteries, their gains over `D` are proportional:
`(w x − w D)(v y − v D) = (v x − v D)(w y − w D)`. -/
theorem gain_cross_of_euPref {v w : X → ℝ} {D : X} (hv : ∀ x, v D ≤ v x)
    (h : ∀ L M : Lottery2 X, EUPref v L M ↔ EUPref w L M) (x y : X) :
    (w x - w D) * (v y - v D) = (v x - v D) * (w y - w D) := by
  have hind : ∀ L M : Lottery2 X, L.eu v = M.eu v → L.eu w = M.eu w := fun L M e =>
    le_antisymm ((h M L).1 e.le) ((h L M).1 e.ge)
  have hx := hv x
  have hy := hv y
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · have e := hind (sure y) (sure D) (by rw [eu_sure, eu_sure, hy0])
    rw [eu_sure, eu_sure] at e
    rw [← hy0, e, sub_self, sub_self, mul_zero, mul_zero]
  rcases le_total (v x) (v y) with hxy | hxy
  · have hg : 0 < v y - v D := by linarith
    have hp0 : 0 ≤ (v x - v D) / (v y - v D) := div_nonneg (by linarith) hg.le
    have hp1 : (v x - v D) / (v y - v D) ≤ 1 := (div_le_one hg).2 (by linarith)
    have e := hind (sure x) (mix ⟨_, hp0, hp1⟩ y D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at e
    simp only at e
    rw [e]
    field_simp
    ring
  · have hg : 0 < v x - v D := by linarith
    have hp0 : 0 ≤ (v y - v D) / (v x - v D) := div_nonneg (by linarith) hg.le
    have hp1 : (v y - v D) / (v x - v D) ≤ 1 := (div_le_one hg).2 (by linarith)
    have e := hind (sure y) (mix ⟨_, hp0, hp1⟩ x D) (by
      rw [eu_sure, eu_mix]
      field_simp
      ring)
    rw [eu_sure, eu_mix] at e
    simp only at e
    rw [e]
    field_simp
    ring

/-- A symmetry function rescales gains: `uⱼ(φ(x)) − uⱼ(D) = c (uᵢ(x) − uᵢ(D))` with `c > 0`. -/
theorem IsSymmetryFunction.gain_map [TopologicalSpace X] {P : BargainingProblem X} {φ : X → X}
    (h : IsSymmetryFunction P φ) {i j : Fin 2} (hji : j ≠ i) :
    ∃ c > 0, ∀ x, P.gain j (φ x) = c * P.gain i x := by
  have hD : φ P.D = P.D := h.1
  have hpref : ∀ L M : Lottery2 X, EUPref (P.u i) L M ↔ EUPref (P.u j ∘ φ) L M := fun L M => by
    have := h.2.2 i j hji L M
    simp only [BargainingProblem.Pref, EUPref, Lottery2.eu_map] at this
    exact this
  obtain ⟨x0, hx0⟩ := P.exists_gt
  have hg0 : 0 < P.gain i x0 := sub_pos.2 (hx0 i)
  have hw0 : 0 < P.gain j (φ x0) := by
    have hn : ¬ EUPref (P.u i) (sure P.D) (sure x0) := by
      simp only [EUPref, eu_sure, not_le]
      exact hx0 i
    rw [hpref] at hn
    simp only [EUPref, eu_sure, not_le, Function.comp, hD] at hn
    exact sub_pos.2 hn
  refine ⟨P.gain j (φ x0) / P.gain i x0, div_pos hw0 hg0, fun x => ?_⟩
  have e := gain_cross_of_euPref (P.disagree_le i) hpref x x0
  simp only [Function.comp, hD] at e
  simp only [BargainingProblem.gain] at hg0 hw0 ⊢
  field_simp
  linarith

/-- Under an IIA modification (O&R, p. 306) of player `i` at `x*` with `x* ≻ᵢ D`, the new gains
of `i` are at most the old ones, after normalising at `x*`:
`(u'ᵢ(y) − u'ᵢ(D)) (uᵢ(x*) − uᵢ(D)) ≤ (uᵢ(y) − uᵢ(D)) (u'ᵢ(x*) − u'ᵢ(D))`. -/
theorem IsIIAModification.gain_le [TopologicalSpace X] {P Q : BargainingProblem X} {i : Fin 2}
    {xs : X} (h : IsIIAModification P Q i xs) (hpos : 0 < P.gain i xs) (y : X) :
    Q.gain i y * P.gain i xs ≤ P.gain i y * Q.gain i xs := by
  obtain ⟨hD, -, hX, h1, h2⟩ := h
  simp only [BargainingProblem.gain] at hpos ⊢
  rw [hD]
  have hyD := P.disagree_le i y
  rcases le_or_gt (P.u i y) (P.u i xs) with hle | hlt
  · have hp0 : 0 ≤ (P.u i y - P.u i P.D) / (P.u i xs - P.u i P.D) := div_nonneg (by linarith)
      hpos.le
    have hp1 : (P.u i y - P.u i P.D) / (P.u i xs - P.u i P.D) ≤ 1 :=
      (div_le_one hpos).2 (by linarith)
    have hb := h2 y ⟨_, hp0, hp1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hle))
      ((P.indiff_iff _ _ _).2 (by
        rw [BargainingProblem.eu_pD, eu_sure]
        simp only
        field_simp
        ring))
    rw [Q.indiff_iff, BargainingProblem.pD, eu_sure, eu_mix] at hb
    simp only at hb
    rw [hb]
    field_simp
    ring_nf
    rfl
  · have hg : 0 < P.u i y - P.u i P.D := by linarith
    have hp0 : 0 ≤ (P.u i xs - P.u i P.D) / (P.u i y - P.u i P.D) := div_nonneg hpos.le hg.le
    have hp1 : (P.u i xs - P.u i P.D) / (P.u i y - P.u i P.D) ≤ 1 :=
      (div_le_one hg).2 (by linarith)
    have hb := h1 y ⟨_, hp0, hp1⟩ ((P.pref_iff _ _ _).2 (by rw [eu_sure, eu_sure]; exact hlt.le))
      ((P.indiff_iff _ _ _).2 (by
        rw [BargainingProblem.eu_pD, eu_sure]
        simp only
        field_simp
        ring))
    rw [Q.pref_iff, BargainingProblem.pD, eu_sure, eu_mix] at hb
    simp only at hb
    have hb' : (P.u i xs - P.u i P.D) * (Q.u i y - Q.u i P.D) ≤
        (P.u i y - P.u i P.D) * (Q.u i xs - Q.u i P.D) := by
      have := mul_le_mul_of_nonneg_left hb hg.le
      field_simp at this
      linarith
    linarith

/-- Under an IIA modification of player `i`, the other player's gains are rescaled. -/
theorem IsIIAModification.gain_other [TopologicalSpace X] {P Q : BargainingProblem X}
    {i j : Fin 2} {xs : X} (h : IsIIAModification P Q i xs) (hji : j ≠ i) (y : X) :
    Q.gain j y * P.gain j xs = P.gain j y * Q.gain j xs := by
  obtain ⟨hD, hj, -, -, -⟩ := h
  have e := gain_cross_of_euPref (P.disagree_le j) (fun L M => (hj j hji L M).symm) y xs
  simp only [BargainingProblem.gain, hD]
  exact e

/-! ### SYM: asymmetric Nash solutions (Exercise 310.1) -/

/-- The weights `(α, 1 − α)`. -/
def asymW (α : ℝ) : Fin 2 → ℝ :=
  ![α, 1 - α]

theorem asymW_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin 2) : 0 < asymW α i := by
  fin_cases i
  · simpa [asymW] using hα0
  · simpa [asymW] using hα1

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The asymmetric Nash product `(u₁(x) − u₁(D))^α (u₂(x) − u₂(D))^{1−α}` (O&R, p. 309). -/
noncomputable def asymProduct (α : ℝ) (x : X) : ℝ :=
  P.gain 0 x ^ α * P.gain 1 x ^ (1 - α)

theorem asymProduct_eq_wprod (α : ℝ) (x : X) :
    P.asymProduct α x = wprod (asymW α) P.d (P.uvec x) := by
  simp [asymProduct, wprod, asymW, gain, uvec, d]

/-- `x*` is an asymmetric Nash solution (O&R, p. 309): it maximises the asymmetric Nash
product. -/
def IsAsymNash (α : ℝ) (xs : X) : Prop :=
  ∀ x, P.asymProduct α x ≤ P.asymProduct α xs

theorem isAsymNash_iff_isWPoint (α : ℝ) (xs : X) :
    P.IsAsymNash α xs ↔ IsWPoint (asymW α) P.toNashProblem (P.uvec xs) := by
  constructor
  · intro h
    refine ⟨⟨xs, rfl⟩, fun i => P.disagree_le i xs, fun w hw _ => ?_⟩
    obtain ⟨y, rfl⟩ : w ∈ Set.range P.uvec := hw
    have := h y
    rwa [asymProduct_eq_wprod, asymProduct_eq_wprod] at this
  · intro h y
    rw [asymProduct_eq_wprod, asymProduct_eq_wprod]
    exact h.2.2 _ ⟨y, rfl⟩ fun i => P.disagree_le i y

theorem existsUnique_isAsymNash {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! xs, P.IsAsymNash α xs := by
  have hw := asymW_pos hα0 hα1
  obtain ⟨v, hv⟩ := exists_isWPoint hw P.toNashProblem
  obtain ⟨xs, rfl⟩ : v ∈ Set.range P.uvec := hv.1
  refine ⟨xs, (P.isAsymNash_iff_isWPoint α xs).2 hv, fun y hy => ?_⟩
  have e := isWPoint_unique hw ((P.isAsymNash_iff_isWPoint α y).1 hy) hv
  exact P.nonredundant xs y fun i => (congrFun e i).symm

/-- The asymmetric Nash solution with weight `α ∈ (0, 1)` (O&R, p. 309). -/
noncomputable def asymNash {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : X :=
  (P.existsUnique_isAsymNash hα0 hα1).exists.choose

theorem asymNash_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.IsAsymNash α (P.asymNash hα0 hα1) :=
  (P.existsUnique_isAsymNash hα0 hα1).exists.choose_spec

theorem eq_asymNash {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {xs : X} (h : P.IsAsymNash α xs) :
    xs = P.asymNash hα0 hα1 :=
  (P.existsUnique_isAsymNash hα0 hα1).unique h (P.asymNash_spec hα0 hα1)

/-- The asymmetric Nash solution gives both players a positive gain. -/
theorem gain_asymNash_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : Fin 2) :
    0 < P.gain k (P.asymNash hα0 hα1) := by
  have hw := asymW_pos hα0 hα1
  have h := (P.isAsymNash_iff_isWPoint α _).1 (P.asymNash_spec hα0 hα1)
  have := h.d_lt hw k
  simp only [toNashProblem, uvec, d] at this
  exact sub_pos.2 this

end BargainingProblem

/-- The asymmetric Nash solution as a bargaining solution. -/
noncomputable def asymNashSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    BargainingSolution.{u} :=
  fun _ _ P => P.asymNash hα0 hα1

/-- The asymmetric Nash product changes by a positive factor when the utilities are replaced
by positive affine transformations. -/
theorem asymProduct_samePrefs [TopologicalSpace X] {P Q : BargainingProblem X}
    (h : SamePrefs P Q) (α : ℝ) : ∃ c > 0, ∀ x, Q.asymProduct α x = c * P.asymProduct α x := by
  obtain ⟨hD, haff⟩ := (samePrefs_iff_affine P Q).1 h
  choose a ha b hb using haff
  have hg : ∀ i x, Q.gain i x = a i * P.gain i x := fun i x => by
    simp only [BargainingProblem.gain, ← hD, hb]
    ring
  refine ⟨a 0 ^ α * a 1 ^ (1 - α), mul_pos (Real.rpow_pos_of_pos (ha 0) _)
    (Real.rpow_pos_of_pos (ha 1) _), fun x => ?_⟩
  simp only [BargainingProblem.asymProduct, hg]
  rw [Real.mul_rpow (ha 0).le (P.gain_nonneg 0 x), Real.mul_rpow (ha 1).le (P.gain_nonneg 1 x)]
  ring

/-- **Exercise 310.1(i)** (O&R, p. 310). Every asymmetric Nash solution is well defined: exactly
one agreement maximises `u₁^α u₂^{1−α}`, and it does not depend on the utility functions chosen
to represent the preferences (it is a bargaining solution, Definition 301.1). (Existence and
uniqueness through MWG 22's weighted Nash points, `exists_isWPoint`, `isWPoint_unique`.) -/
theorem exercise_310_1_i {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X), ∃! xs, P.IsAsymNash α xs) ∧
      IsBargainingSolution (asymNashSolution.{u} hα0 hα1) := by
  refine ⟨fun X _ P => P.existsUnique_isAsymNash hα0 hα1, fun X _ P Q h => ?_⟩
  obtain ⟨c, hc, hcx⟩ := asymProduct_samePrefs h α
  refine Q.eq_asymNash hα0 hα1 fun x => ?_
  rw [hcx, hcx]
  exact mul_le_mul_of_nonneg_left (P.asymNash_spec hα0 hα1 x) hc.le

/-- **Exercise 310.1(ii)** (O&R, p. 310). Every asymmetric Nash solution satisfies PAR. -/
theorem exercise_310_1_ii {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    SatisfiesPAR (asymNashSolution.{u} hα0 hα1) := by
  rw [satisfiesPAR_iff]
  intro X _ P
  change P.IsStronglyEfficient (P.asymNash hα0 hα1)
  rintro ⟨y, hle, k, hk⟩
  set xs := P.asymNash hα0 hα1
  have hpos := P.gain_asymNash_pos hα0 hα1
  have hle' : ∀ i, P.gain i xs ≤ P.gain i y := fun i => by
    simp only [BargainingProblem.gain]
    linarith [hle i]
  have hk' : P.gain k xs < P.gain k y := by
    simp only [BargainingProblem.gain]
    linarith
  have hmax := P.asymNash_spec hα0 hα1 y
  simp only [BargainingProblem.asymProduct] at hmax
  have hb : (0 : ℝ) < 1 - α := by linarith
  have a0 := Real.rpow_le_rpow (hpos 0).le (hle' 0) hα0.le
  have a1 := Real.rpow_le_rpow (hpos 1).le (hle' 1) hb.le
  have p0 := Real.rpow_pos_of_pos (hpos 0) α
  have p1 := Real.rpow_pos_of_pos (hpos 1) (1 - α)
  rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
  · have s0 := Real.rpow_lt_rpow (hpos 0).le hk' hα0
    nlinarith [mul_lt_mul_of_pos_right s0 p1, mul_le_mul_of_nonneg_left a1 (p0.le.trans a0)]
  · have s1 := Real.rpow_lt_rpow (hpos 1).le hk' hb
    nlinarith [mul_lt_mul_of_pos_left s1 p0, mul_le_mul_of_nonneg_right a0 (p1.le.trans a1)]

/-- **Exercise 310.1(iii)** (O&R, p. 310). Every asymmetric Nash solution satisfies IIA (O&R's
preference-modification form; MWG's `nashSol_IIA` is the set-contraction form, so this is
proved directly). -/
theorem exercise_310_1_iii {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    SatisfiesIIA (asymNashSolution.{u} hα0 hα1) := by
  intro X _ P Q i h
  change IsIIAModification P Q i (P.asymNash hα0 hα1) at h
  change P.asymNash hα0 hα1 = Q.asymNash hα0 hα1
  have hpos := P.gain_asymNash_pos hα0 hα1
  set xs := P.asymNash hα0 hα1
  have hb : (0 : ℝ) < 1 - α := by linarith
  -- the new gains of each player are at most `cₖ` times the old ones, with equality at `x*`
  have hD : Q.D = P.D := h.1
  have hord : ∀ k, Q.Pref k (sure P.D) (sure xs) ↔ P.Pref k (sure P.D) (sure xs) := fun k => by
    by_cases hki : k = i
    · subst hki
      exact h.2.2.1 P.D xs
    · exact h.2.1 k hki _ _
  have hQpos : ∀ k, 0 < Q.gain k xs := fun k => by
    have hk := hord k
    simp only [BargainingProblem.pref_iff, eu_sure] at hk
    have hp := hpos k
    simp only [BargainingProblem.gain, hD] at hp ⊢
    by_contra hn
    have := hk.1 (by linarith)
    linarith
  have hbound : ∀ k y, Q.gain k y ≤ Q.gain k xs / P.gain k xs * P.gain k y := by
    intro k y
    rw [div_mul_eq_mul_div, le_div_iff₀ (hpos k)]
    by_cases hki : k = i
    · subst hki
      have := h.gain_le (hpos k) y
      linarith
    · exact (h.gain_other hki y).le.trans (by rw [mul_comm])
  refine Q.eq_asymNash hα0 hα1 fun y => ?_
  have hc0 := div_pos (hQpos 0) (hpos 0)
  have hc1 := div_pos (hQpos 1) (hpos 1)
  have e0 : Q.gain 0 xs = Q.gain 0 xs / P.gain 0 xs * P.gain 0 xs :=
    (div_mul_cancel₀ _ (hpos 0).ne').symm
  have e1 : Q.gain 1 xs = Q.gain 1 xs / P.gain 1 xs * P.gain 1 xs :=
    (div_mul_cancel₀ _ (hpos 1).ne').symm
  simp only [BargainingProblem.asymProduct]
  calc Q.gain 0 y ^ α * Q.gain 1 y ^ (1 - α)
      ≤ (Q.gain 0 xs / P.gain 0 xs * P.gain 0 y) ^ α *
          (Q.gain 1 xs / P.gain 1 xs * P.gain 1 y) ^ (1 - α) :=
        mul_le_mul (Real.rpow_le_rpow (Q.gain_nonneg 0 y) (hbound 0 y) hα0.le)
          (Real.rpow_le_rpow (Q.gain_nonneg 1 y) (hbound 1 y) hb.le)
          (Real.rpow_nonneg (Q.gain_nonneg 1 y) _)
          (Real.rpow_nonneg (mul_nonneg hc0.le (P.gain_nonneg 0 y)) _)
    _ = (Q.gain 0 xs / P.gain 0 xs) ^ α * (Q.gain 1 xs / P.gain 1 xs) ^ (1 - α) *
          (P.gain 0 y ^ α * P.gain 1 y ^ (1 - α)) := by
        rw [Real.mul_rpow hc0.le (P.gain_nonneg 0 y), Real.mul_rpow hc1.le (P.gain_nonneg 1 y)]
        ring
    _ ≤ (Q.gain 0 xs / P.gain 0 xs) ^ α * (Q.gain 1 xs / P.gain 1 xs) ^ (1 - α) *
          (P.gain 0 xs ^ α * P.gain 1 xs ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left (P.asymNash_spec hα0 hα1 y)
          (mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hc1.le _))
    _ = Q.gain 0 xs ^ α * Q.gain 1 xs ^ (1 - α) := by
        rw [mul_mul_mul_comm, ← Real.mul_rpow hc0.le (hpos 0).le,
          ← Real.mul_rpow hc1.le (hpos 1).le, ← e0, ← e1]

/-- **Bridge** to MWG 22: the utility pair of the asymmetric Nash solution is MWG's weighted
Nash solution `nashSol (α, 1 − α)` of the comprehensive hull of `⟨U, d⟩`. -/
theorem uvec_asymNash [TopologicalSpace X] (P : BargainingProblem X) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    P.uvec (P.asymNash hα0 hα1) =
      MWG.WelfareBargaining.nashSol (asymW α) P.toNashProblem.hull :=
  (MWG.WelfareBargaining.nashSol_eq (asymW_pos hα0 hα1) (isNashPoint_of_isWPoint
    (asymW_pos hα0 hα1) ((P.isAsymNash_iff_isWPoint α _).1 (P.asymNash_spec hα0 hα1)))).symm

/-- The agreement `(α, 1 − α)` of the triangle pie. -/
def triangleAsym {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : triangle :=
  ⟨![α, 1 - α], by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith⟩

theorem trianglePie_asymProduct (α : ℝ) (v : triangle) :
    trianglePie.asymProduct α v = v.1 0 ^ α * v.1 1 ^ (1 - α) := by
  have hD : ∀ k, trianglePie.u k trianglePie.D = 0 := fun _ => rfl
  simp only [BargainingProblem.asymProduct, BargainingProblem.gain, hD, sub_zero, trianglePie_u]

/-- For `α ≠ ½` the agreement `(α, 1 − α)` has a larger asymmetric Nash product than the equal
split: `α^α (1 − α)^{1−α} > ½`. -/
theorem half_lt_asym {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≠ 1 / 2) :
    (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) < α ^ α * (1 - α) ^ (1 - α) := by
  have hb : 0 < 1 - α := by linarith
  have hhalf : (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
  rw [hhalf]
  have hpos : 0 < α ^ α * (1 - α) ^ (1 - α) :=
    mul_pos (Real.rpow_pos_of_pos hα0 _) (Real.rpow_pos_of_pos hb _)
  rw [← Real.log_lt_log_iff (by norm_num) hpos, Real.log_mul (Real.rpow_pos_of_pos hα0 _).ne'
    (Real.rpow_pos_of_pos hb _).ne', Real.log_rpow hα0, Real.log_rpow hb]
  have h1 := Real.log_lt_sub_one_of_pos (inv_pos.2 (mul_pos two_pos hα0)) (by
    intro h
    apply hα
    have := inv_eq_one.1 h
    linarith)
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos two_pos hb))
  rw [Real.log_inv, Real.log_mul two_ne_zero hα0.ne'] at h1
  rw [Real.log_inv, Real.log_mul two_ne_zero hb.ne'] at h2
  have e1 : α * (2 * α)⁻¹ = 1 / 2 := by field_simp
  have e2 : (1 - α) * (2 * (1 - α))⁻¹ = 1 / 2 := by field_simp
  have h1' := mul_lt_mul_of_pos_left h1 hα0
  have h2' := mul_le_mul_of_nonneg_left h2 hb.le
  rw [mul_sub, e1] at h1'
  rw [mul_sub, e2] at h2'
  rw [one_div, Real.log_inv]
  nlinarith

/-- For `α ≠ ½` the asymmetric Nash solution of the triangle pie is not the equal split, the
Nash solution. -/
theorem trianglePie_asymNash_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≠ 1 / 2) :
    trianglePie.asymNash hα0 hα1 ≠ trianglePie.nashSolution := by
  intro h
  rw [trianglePie_nashSolution] at h
  have hmax := trianglePie.asymNash_spec hα0 hα1 (triangleAsym hα0 hα1)
  rw [h, trianglePie_asymProduct, trianglePie_asymProduct] at hmax
  have hlt := half_lt_asym hα0 hα1 hα
  change α ^ α * (1 - α) ^ (1 - α) ≤ (1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) at hmax
  linarith

/-- **Exercise 310.1(iv)** (O&R, p. 310). For `α ≠ ½` the asymmetric Nash solution differs from
the Nash solution (on the triangle pie: it gives `(α, 1 − α)`'s side more than the equal split
gives). -/
theorem exercise_310_1_iv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≠ 1 / 2) :
    asymNashSolution.{0} hα0 hα1 ≠ nashBargainingSolution.{0} := fun h =>
  trianglePie_asymNash_ne hα0 hα1 hα
    (congrArg (fun F : BargainingSolution.{0} => F triangle trianglePie) h)

/-- **Exercise 310.1** (O&R, p. 310), all parts. -/
theorem exercise_310_1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsBargainingSolution (asymNashSolution.{u} hα0 hα1) ∧
      SatisfiesPAR (asymNashSolution.{u} hα0 hα1) ∧
      SatisfiesIIA (asymNashSolution.{u} hα0 hα1) ∧
      (α ≠ 1 / 2 → asymNashSolution.{0} hα0 hα1 ≠ nashBargainingSolution.{0}) :=
  ⟨(exercise_310_1_i hα0 hα1).2, exercise_310_1_ii hα0 hα1, exercise_310_1_iii hα0 hα1,
    exercise_310_1_iv hα0 hα1⟩

/-! ### IIA: the Kalai–Smorodinsky solution (Exercise 310.2) -/

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

theorem gain_B_pos (i : Fin 2) : 0 < P.gain i (P.B i) := by
  obtain ⟨x, hx⟩ := P.exists_gt
  exact sub_pos.2 ((hx i).trans_le (P.u_le_B i x))

/-- `x` is the **Kalai–Smorodinsky solution** (O&R, p. 310): it is Pareto efficient and
`u₁(x)/u₂(x) = u₁(B₁)/u₂(B₂)` with `uᵢ(D) = 0`, i.e. (cross-multiplied, in gains over `D`)
`(u₁(x) − u₁(D)) (u₂(B₂) − u₂(D)) = (u₂(x) − u₂(D)) (u₁(B₁) − u₁(D))`. -/
def IsKS (x : X) : Prop :=
  P.IsStronglyEfficient x ∧ P.gain 0 x * P.gain 1 (P.B 1) = P.gain 1 x * P.gain 0 (P.B 0)

theorem isKS_unique {x y : X} (hx : P.IsKS x) (hy : P.IsKS y) : y = x := by
  have G0 := P.gain_B_pos 0
  have G1 := P.gain_B_pos 1
  have key : ∀ a b : X, P.IsKS a → P.IsKS b → ¬ P.gain 0 a < P.gain 0 b := by
    intro a b ha hb hlt
    have h1 : P.gain 1 a < P.gain 1 b := by
      have e1 := ha.2
      have e2 := hb.2
      have := mul_lt_mul_of_pos_right hlt G1
      have h3 : P.gain 1 a * P.gain 0 (P.B 0) < P.gain 1 b * P.gain 0 (P.B 0) := by linarith
      exact lt_of_mul_lt_mul_right h3 G0.le
    refine ha.1 ⟨b, fun k => ?_, 0, ?_⟩
    · fin_cases k
      · have := hlt.le
        simp only [gain] at this
        simpa using this
      · have := h1.le
        simp only [gain] at this
        simpa using this
    · simp only [gain] at hlt
      linarith
  have h0 : P.gain 0 x = P.gain 0 y :=
    le_antisymm (not_lt.1 (key y x hy hx)) (not_lt.1 (key x y hx hy))
  have h1 : P.gain 1 x = P.gain 1 y := by
    have e1 := hx.2
    have e2 := hy.2
    rw [h0] at e1
    have : P.gain 1 x * P.gain 0 (P.B 0) = P.gain 1 y * P.gain 0 (P.B 0) := by linarith
    exact mul_right_cancel₀ G0.ne' this
  refine P.nonredundant x y fun k => ?_
  fin_cases k
  · simpa [gain] using h0
  · simpa [gain] using h1

/-- The ideal point of the hull of `⟨U, d⟩` is `(u₁(B₁), u₂(B₂))`. -/
theorem ideal_hull (i : Fin 2) : P.toNashProblem.hull.ideal i = P.u i (P.B i) := by
  refine P.toNashProblem.hull.ideal_eq i ⟨P.uvec (P.B i),
    P.toNashProblem.subset_hull ⟨P.B i, rfl⟩, fun k => P.disagree_le k _, rfl⟩ ?_
  intro w hw _
  obtain ⟨v, hv, hwv⟩ := (P.toNashProblem.mem_hull_iff w).1 hw
  obtain ⟨y, rfl⟩ : v ∈ Set.range P.uvec := hv
  exact (hwv i).trans (P.u_le_B i y)

theorem idealGap_hull (i : Fin 2) : P.toNashProblem.hull.idealGap i = P.gain i (P.B i) := by
  rw [MWG.WelfareBargaining.BargainingProblem.idealGap, ideal_hull]
  rfl

/-- **Existence of the Kalai–Smorodinsky solution**, through MWG 22's `ks` on the comprehensive
hull of `⟨U, d⟩`: MWG's ray point (only weakly Pareto optimal in general) is the utility pair of
a strongly efficient agreement here, because the best agreements are unique and `Bᵢ ∼ⱼ D`. -/
theorem exists_isKS_uvec :
    ∃ x, P.IsKS x ∧ P.uvec x = MWG.WelfareBargaining.ks P.toNashProblem.hull := by
  set H := P.toNashProblem.hull
  have hgpos : ∀ i, 0 < H.idealGap i := fun i => H.idealGap_pos i
  set lam := H.rayLevel H.idealGap with hlamdef
  have hlam : 0 < lam := H.rayLevel_pos hgpos
  set r := MWG.WelfareBargaining.ks H with hrdef
  have hr : ∀ i, r i = P.u i P.D + lam * P.gain i (P.B i) := fun i => by
    rw [hrdef, MWG.WelfareBargaining.ks, MWG.WelfareBargaining.BargainingProblem.rayPoint,
      idealGap_hull]
    rfl
  have hrmem : r ∈ H.U := H.rayPoint_mem hgpos
  have hpar : ¬ ∃ v ∈ H.U, ∀ i, r i < v i := H.rayPoint_pareto hgpos
  have key : ∀ y, (∀ i, r i ≤ P.u i y) → ∀ i, P.u i y = r i := by
    intro y hy
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := hne
    have hk' : r k < P.u k y := lt_of_le_of_ne (hy k) (Ne.symm hk)
    set l := k.rev
    have hlk : l ≠ k := fin2_rev_ne k
    have hGk := P.gain_B_pos k
    have hGl := P.gain_B_pos l
    have hrk := hr k
    have hrl := hr l
    have hBlk : P.u k (P.B l) = P.u k P.D := P.u_B_other (Ne.symm hlk)
    have hlam1 : lam < 1 := by
      by_contra hge
      push Not at hge
      have hyl : P.u l (P.B l) ≤ P.u l y := by
        have h1 := hy l
        have h2 := mul_le_mul_of_nonneg_right hge hGl.le
        have hgl : P.gain l (P.B l) = P.u l (P.B l) - P.u l P.D := rfl
        linarith
      have hyB : y = P.B l := P.eq_B_of_best fun x => (P.u_le_B l x).trans hyl
      rw [hyB, hBlk] at hk'
      have := mul_pos hlam hGk
      linarith
    have hyk : 0 < P.u k y - P.u k P.D := by
      have := mul_pos hlam hGk
      linarith
    set θ := (P.u k y - r k) / (2 * (P.u k y - P.u k P.D)) with hθ
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by
      rw [hθ, div_le_one (by linarith)]
      have := mul_pos hlam hGk
      linarith
    obtain ⟨z, hz⟩ := P.convex y (P.B l) ⟨1 - θ, by linarith, by linarith⟩
    refine hpar ⟨P.uvec z, P.toNashProblem.subset_hull ⟨z, rfl⟩, fun i => ?_⟩
    have hzi := hz i
    simp only at hzi
    change r i < P.u i z
    rcases fin2_cases hlk i with hi | hi
    · rw [hi] at hzi ⊢
      rw [hzi, hBlk]
      have hm : θ * (P.u k y - P.u k P.D) = (P.u k y - r k) / 2 := by
        rw [hθ]
        field_simp
      nlinarith
    · rw [hi] at hzi ⊢
      rw [hzi]
      have h1 : r l < P.u l (P.B l) := by
        have h3 := mul_lt_mul_of_pos_right hlam1 hGl
        have hgl : P.gain l (P.B l) = P.u l (P.B l) - P.u l P.D := rfl
        linarith
      have h2 := hy l
      nlinarith
  obtain ⟨v, hv, hrv⟩ := (P.toNashProblem.mem_hull_iff r).1 hrmem
  obtain ⟨y, rfl⟩ : v ∈ Set.range P.uvec := hv
  have hyr := key y hrv
  refine ⟨y, ⟨?_, ?_⟩, funext fun i => hyr i⟩
  · rintro ⟨y', hle, k, hk⟩
    have := key y' fun i => (hrv i).trans (hle i)
    rw [this k, ← hyr k] at hk
    exact lt_irrefl _ hk
  · have e : ∀ i, P.gain i y = lam * P.gain i (P.B i) := fun i => by
      simp only [gain, hyr i, hr i]
      ring
    rw [e 0, e 1]
    ring

theorem existsUnique_isKS : ∃! x, P.IsKS x := by
  obtain ⟨x, hx, -⟩ := P.exists_isKS_uvec
  exact ⟨x, hx, fun y hy => P.isKS_unique hx hy⟩

/-- The Kalai–Smorodinsky solution of `P` (O&R, p. 310). -/
noncomputable def ksPoint : X :=
  P.existsUnique_isKS.exists.choose

theorem ksPoint_spec : P.IsKS P.ksPoint :=
  P.existsUnique_isKS.exists.choose_spec

theorem eq_ksPoint {x : X} (h : P.IsKS x) : x = P.ksPoint :=
  P.isKS_unique P.ksPoint_spec h

/-- **Bridge** to MWG 22: the utility pair of the Kalai–Smorodinsky solution is MWG's `ks` of the
comprehensive hull of `⟨U, d⟩`. -/
theorem uvec_ksPoint : P.uvec P.ksPoint = MWG.WelfareBargaining.ks P.toNashProblem.hull := by
  obtain ⟨x, hx, hxu⟩ := P.exists_isKS_uvec
  rw [← P.eq_ksPoint hx, hxu]

end BargainingProblem

/-- The Kalai–Smorodinsky solution as a bargaining solution. -/
noncomputable def ksSolution : BargainingSolution.{u} :=
  fun _ _ P => P.ksPoint

/-- Strong Pareto efficiency depends only on the preferences. -/
theorem isStronglyEfficient_congr [TopologicalSpace X] {P Q : BargainingProblem X}
    (h : SamePrefs P Q) (x : X) : P.IsStronglyEfficient x ↔ Q.IsStronglyEfficient x := by
  have hle : ∀ k a b, P.u k a ≤ P.u k b ↔ Q.u k a ≤ Q.u k b := fun k a b => by
    have := h.2 k (sure b) (sure a)
    simp only [BargainingProblem.pref_iff, eu_sure] at this
    exact this
  have hlt : ∀ k a b, P.u k a < P.u k b ↔ Q.u k a < Q.u k b := fun k a b => by
    rw [← not_le, ← not_le, hle]
  simp only [BargainingProblem.IsStronglyEfficient, hle, hlt]

/-- The Kalai–Smorodinsky conditions depend only on the preferences. -/
theorem isKS_congr [TopologicalSpace X] {P Q : BargainingProblem X} (h : SamePrefs P Q) (x : X) :
    P.IsKS x ↔ Q.IsKS x := by
  obtain ⟨hD, haff⟩ := (samePrefs_iff_affine P Q).1 h
  choose a ha b hb using haff
  have hB : ∀ i, Q.B i = P.B i := fun i => (Q.eq_B_of_best fun y => by
    rw [hb, hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (P.u_le_B i y) (ha i).le) le_rfl).symm
  have hg : ∀ i y, Q.gain i y = a i * P.gain i y := fun i y => by
    simp only [BargainingProblem.gain, ← hD, hb]
    ring
  unfold BargainingProblem.IsKS
  rw [isStronglyEfficient_congr h, hB, hB, hg, hg, hg, hg]
  have hpos : 0 < a 0 * a 1 := mul_pos (ha 0) (ha 1)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linear_combination (a 0 * a 1) * h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : (a 0 * a 1) * (P.gain 0 x * P.gain 1 (P.B 1)) =
        (a 0 * a 1) * (P.gain 1 x * P.gain 0 (P.B 0)) := by linear_combination h2
    exact mul_left_cancel₀ hpos.ne' this

/-- **Exercise 310.2(i)** (O&R, p. 310). The Kalai–Smorodinsky solution is well defined: exactly
one Pareto efficient agreement has `u₁(x)/u₂(x) = u₁(B₁)/u₂(B₂)` (existence through MWG 22's
`ks`), and it does not depend on the utilities representing the preferences. -/
theorem exercise_310_2_i :
    (∀ (X : Type u) [TopologicalSpace X] (P : BargainingProblem X), ∃! x, P.IsKS x) ∧
      IsBargainingSolution ksSolution.{u} :=
  ⟨fun _ _ P => P.existsUnique_isKS, fun _ _ P Q h =>
    Q.eq_ksPoint ((isKS_congr h _).1 P.ksPoint_spec)⟩

/-- **Exercise 310.2(iii)** (O&R, p. 310). The Kalai–Smorodinsky solution satisfies PAR. -/
theorem exercise_310_2_iii : SatisfiesPAR ksSolution.{u} :=
  (satisfiesPAR_iff _).2 fun _ _ P => P.ksPoint_spec.1

/-- **Exercise 310.2(ii)** (O&R, p. 310). The Kalai–Smorodinsky solution satisfies SYM. -/
theorem exercise_310_2_ii : SatisfiesSYM ksSolution.{u} := by
  intro X _ P φ h
  change φ P.ksPoint = P.ksPoint
  refine P.eq_ksPoint ?_
  have hx := P.ksPoint_spec
  set x := P.ksPoint
  obtain ⟨c01, hc01, h01⟩ := h.gain_map (i := 0) (j := 1) (by decide)
  obtain ⟨c10, hc10, h10⟩ := h.gain_map (i := 1) (j := 0) (by decide)
  have hinv := h.involutive
  have hgle : ∀ k a b, P.u k a ≤ P.u k b ↔ P.gain k a ≤ P.gain k b := fun k a b => by
    simp only [BargainingProblem.gain, sub_le_sub_iff_right]
  have hglt : ∀ k a b, P.u k a < P.u k b ↔ P.gain k a < P.gain k b := fun k a b => by
    simp only [BargainingProblem.gain, sub_lt_sub_iff_right]
  have hB1 : φ (P.B 0) = P.B 1 := P.eq_B_of_best fun y => by
    rw [hgle, ← hinv y, h01, h01]
    exact mul_le_mul_of_nonneg_left ((hgle 0 _ _).1 (P.u_le_B 0 _)) hc01.le
  have ex0 : P.gain 0 x = c10 * P.gain 1 (φ x) := by rw [← h10, hinv]
  have ex1 : P.gain 1 x = c01 * P.gain 0 (φ x) := by rw [← h01, hinv]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hle, k, hk⟩
    have hle0 := (hgle 0 _ _).1 (hle 0)
    have hle1 := (hgle 1 _ _).1 (hle 1)
    refine hx.1 ⟨φ y, fun m => ?_, ?_⟩
    · rw [hgle]
      rcases (show m = 0 ∨ m = 1 by fin_cases m <;> simp) with rfl | rfl
      · rw [h10, ex0]
        exact mul_le_mul_of_nonneg_left hle1 hc10.le
      · rw [h01, ex1]
        exact mul_le_mul_of_nonneg_left hle0 hc01.le
    · rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · refine ⟨1, ?_⟩
        rw [hglt, h01, ex1]
        exact mul_lt_mul_of_pos_left ((hglt 0 _ _).1 hk) hc01
      · refine ⟨0, ?_⟩
        rw [hglt, h10, ex0]
        exact mul_lt_mul_of_pos_left ((hglt 1 _ _).1 hk) hc10
  · have hc : c10 * c01 = 1 := by
      have e := h10 (φ (P.B 0))
      rw [hinv, h01] at e
      have G0 := P.gain_B_pos 0
      have e' : (c10 * c01) * P.gain 0 (P.B 0) = 1 * P.gain 0 (P.B 0) := by linarith
      exact mul_right_cancel₀ G0.ne' e'
    have E1 := h10 x
    have E3 := h01 x
    have E2 : P.gain 1 (P.B 1) = c01 * P.gain 0 (P.B 0) := by rw [← hB1, h01]
    linear_combination P.gain 1 (P.B 1) * E1 - P.gain 0 (P.B 0) * E3 +
      (c10 * P.gain 1 x + P.gain 0 x) * E2 + P.gain 1 x * P.gain 0 (P.B 0) * hc - hx.2

/-! #### A problem on which the Kalai–Smorodinsky and Nash solutions differ -/

/-- The agreement set `{v ≥ 0 : v₀ + v₁ ≤ 2, v₀ + 2 v₁ ≤ 3}` (a quadrilateral with vertices
`(0, 0)`, `(2, 0)`, `(1, 1)`, `(0, 3/2)`), the O&R analogue of MWG's `ksSmall`. -/
def kite : Set (Fin 2 → ℝ) :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 2 ∧ v 0 + 2 * v 1 ≤ 3}

theorem isCompact_kite : IsCompact kite := by
  have hcl : IsClosed kite :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        ((isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).inter
          (isClosed_le ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))
            continuous_const)))
  refine (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := fun _ => 2)).of_isClosed_subset hcl ?_
  rintro v ⟨h0, h1, h2, -⟩
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> fin_cases k <;> simp <;> linarith

/-- Player 1's best agreement `(2, 0)` of the kite. -/
def kiteB0 : kite :=
  ⟨![2, 0], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

/-- Player 2's best agreement `(0, 3/2)` of the kite. -/
noncomputable def kiteB1 : kite :=
  ⟨![0, 3 / 2], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

theorem kite_le (v : kite) : v.1 0 ≤ 2 ∧ v.1 1 ≤ 3 / 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := v.2
  constructor <;> linarith

theorem kite_best0 {b : kite} (hb : 2 ≤ b.1 0) : b = kiteB0 := by
  obtain ⟨h0, h1, h2, h3⟩ := b.2
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [kiteB0] <;> linarith

theorem kite_best1 {b : kite} (hb : 3 / 2 ≤ b.1 1) : b = kiteB1 := by
  obtain ⟨h0, h1, h2, h3⟩ := b.2
  apply Subtype.ext
  funext k
  fin_cases k <;> simp [kiteB1] <;> linarith

/-- The kite problem: `X = kite`, `D = (0, 0)`, `uᵢ(v) = vᵢ` (an instance of Definition 300.1). -/
def kitePie : BargainingProblem kite where
  D := ⟨0, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
  u i v := v.1 i
  compact := isCompact_iff_compactSpace.1 isCompact_kite
  continuous i := (continuous_apply i).comp continuous_subtype_val
  disagree_le i v := by
    obtain ⟨h0, h1, -, -⟩ := v.2
    fin_cases i <;> simpa
  exists_gt := ⟨⟨fun _ => 1 / 2, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num⟩,
    fun i => by norm_num⟩
  convex x y p := by
    obtain ⟨x0, x1, x2, x3⟩ := x.2
    obtain ⟨y0, y1, y2, y3⟩ := y.2
    have p0 := unitInterval.nonneg p
    have p1 := unitInterval.le_one p
    have q0 : (0 : ℝ) ≤ 1 - p := by linarith
    refine ⟨⟨fun k => p * x.1 k + (1 - p) * y.1 k, ?_, ?_, ?_, ?_⟩, fun i => rfl⟩
    · simp only
      nlinarith [mul_nonneg p0 x0, mul_nonneg q0 y0]
    · simp only
      nlinarith [mul_nonneg p0 x1, mul_nonneg q0 y1]
    · simp only
      nlinarith [mul_le_mul_of_nonneg_left x2 p0, mul_le_mul_of_nonneg_left y2 q0]
    · simp only
      nlinarith [mul_le_mul_of_nonneg_left x3 p0, mul_le_mul_of_nonneg_left y3 q0]
  nonredundant x x' h := Subtype.ext (funext fun k => (h k).symm)
  best i := by
    fin_cases i
    · refine ⟨kiteB0, fun v => ?_, fun b hb => kite_best0 ?_⟩
      · simpa [kiteB0] using (kite_le v).1
      · simpa [kiteB0] using hb kiteB0
    · refine ⟨kiteB1, fun v => ?_, fun b hb => kite_best1 ?_⟩
      · simpa [kiteB1] using (kite_le v).2
      · simpa [kiteB1] using hb kiteB1
  best_other i j hji b hb := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hji
    · have := kite_best0 (by simpa [kiteB0] using hb kiteB0)
      subst this
      simp [kiteB0]
    · have := kite_best1 (by simpa [kiteB1] using hb kiteB1)
      subst this
      simp [kiteB1]
    · exact absurd rfl hji

theorem kitePie_u (i : Fin 2) (v : kite) : kitePie.u i v = v.1 i :=
  rfl

theorem kitePie_gain (i : Fin 2) (v : kite) : kitePie.gain i v = v.1 i := by
  simp only [BargainingProblem.gain, kitePie_u]
  change v.1 i - 0 = v.1 i
  rw [sub_zero]

theorem kitePie_B0 : kitePie.B 0 = kiteB0 :=
  (kitePie.eq_B_of_best fun v => by simpa [kitePie_u, kiteB0] using (kite_le v).1).symm

theorem kitePie_B1 : kitePie.B 1 = kiteB1 :=
  (kitePie.eq_B_of_best fun v => by simpa [kitePie_u, kiteB1] using (kite_le v).2).symm

/-- The agreement `(1, 1)` of the kite. -/
def kiteOne : kite :=
  ⟨![1, 1], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

/-- The agreement `(8/7, 6/7)` of the kite. -/
noncomputable def kiteKS : kite :=
  ⟨![8 / 7, 6 / 7], by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num⟩

/-- The Nash solution of the kite problem is `(1, 1)`. -/
theorem kitePie_nashSolution : kitePie.nashSolution = kiteOne := by
  refine (kitePie.eq_nashSolution ((isNashSolution_iff_isMax _ _).2 fun v => ?_)).symm
  obtain ⟨h0, h1, h2, -⟩ := v.2
  simp only [BargainingProblem.nashProduct, kitePie_gain, kiteOne]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (v.1 0 - v.1 1)]

/-- The Kalai–Smorodinsky solution of the kite problem is `(8/7, 6/7)`: on the frontier, and
`(8/7)/(6/7) = 2/(3/2) = u₁(B₁)/u₂(B₂)`. -/
theorem kitePie_ksPoint : kitePie.ksPoint = kiteKS := by
  refine (kitePie.eq_ksPoint ⟨?_, ?_⟩).symm
  · rintro ⟨y, hle, k, hk⟩
    obtain ⟨-, -, h2, -⟩ := y.2
    have e0 := hle 0
    have e1 := hle 1
    simp only [kitePie_u, kiteKS, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at e0 e1
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · simp only [kitePie_u, kiteKS, Matrix.cons_val_zero] at hk
      linarith
    · simp only [kitePie_u, kiteKS, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk
      linarith
  · simp only [kitePie_gain, kitePie_B0, kitePie_B1, kiteKS, kiteB0, kiteB1, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- **Exercise 310.2(iv)** (O&R, p. 310). The Kalai–Smorodinsky solution differs from the Nash
solution: on the kite problem it is `(8/7, 6/7)`, the Nash solution is `(1, 1)` (the O&R
counterpart of MWG's `ks_not_IIA` example `ksSmall`). -/
theorem exercise_310_2_iv : ksSolution.{0} ≠ nashBargainingSolution.{0} := by
  intro h
  have h1 := congrArg (fun F : BargainingSolution.{0} => F kite kitePie) h
  change kitePie.ksPoint = kitePie.nashSolution at h1
  rw [kitePie_ksPoint, kitePie_nashSolution] at h1
  have := congrArg (fun v : kite => v.1 0) h1
  simp [kiteKS, kiteOne] at this
  norm_num at this

/-- **Exercise 310.2** (O&R, p. 310), all parts. -/
theorem exercise_310_2 :
    IsBargainingSolution ksSolution.{u} ∧ SatisfiesSYM ksSolution.{u} ∧
      SatisfiesPAR ksSolution.{u} ∧ ksSolution.{0} ≠ nashBargainingSolution.{0} :=
  ⟨exercise_310_2_i.2, exercise_310_2_ii, exercise_310_2_iii, exercise_310_2_iv⟩

/-! ### Each alternative violates the omitted axiom -/

/-- **Claim** (O&R, §15.3.3, pp. 309–310). Each alternative solution violates the omitted axiom:
the asymmetric Nash solutions with `α ≠ ½` violate SYM, and the Kalai–Smorodinsky solution
violates IIA (by Proposition 307.2, since each satisfies the other two axioms and differs from
the Nash solution). -/
theorem claim_15_3_k :
    (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1), α ≠ 1 / 2 →
      ¬ SatisfiesSYM (asymNashSolution.{0} hα0 hα1)) ∧ ¬ SatisfiesIIA ksSolution.{0} := by
  refine ⟨fun hα0 hα1 hα hSYM => ?_, fun hIIA => ?_⟩
  · have h := proposition_307_2_step2 _ (exercise_310_1_ii hα0 hα1) hSYM
      (exercise_310_1_iii hα0 hα1) triangle trianglePie
    exact trianglePie_asymNash_ne hα0 hα1 hα h
  · have h := proposition_307_2_step2 _ exercise_310_2_iii exercise_310_2_ii hIIA kite kitePie
    change kitePie.ksPoint = kitePie.nashSolution at h
    rw [kitePie_ksPoint, kitePie_nashSolution] at h
    have := congrArg (fun v : kite => v.1 0) h
    simp [kiteKS, kiteOne] at this
    norm_num at this

/-! ### Notes (p. 312) -/

/-- **Claim** (O&R, Notes, p. 312). Kalai and Smorodinsky (1975) axiomatise the
Kalai–Smorodinsky solution: in the `⟨U, d⟩` model (MWG's setting: comprehensive problems) it is
the only bargaining solution that is independent of utility origins and units, Paretian,
symmetric and partially monotone (MWG's `exercise_22_E_6` and `example_22_E_4`). -/
theorem claim_15_N_a (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ MWG.WelfareBargaining.IUO f ∧
      MWG.WelfareBargaining.IUU f ∧ MWG.WelfareBargaining.ParetoBS f ∧
      MWG.WelfareBargaining.SymmetricBS f ∧ MWG.WelfareBargaining.PartiallyMonotoneBS f) ↔
      f = MWG.WelfareBargaining.ks := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact MWG.WelfareBargaining.exercise_22_E_6 h1 h2 h3 h4 h5 h6
  · rintro rfl
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := MWG.WelfareBargaining.example_22_E_4 (ι := Fin 2)
    exact ⟨h1, h2, h3, h4, h5, MWG.WelfareBargaining.ks_partiallyMonotone⟩

/-- **Claim** (O&R, Notes, p. 312). The asymmetric Nash solutions are axiomatised (Kalai 1977;
Roth 1979): the direction proved here is that, in the `⟨U, d⟩` model (MWG's setting), the
weighted Nash solution with weights `(α, 1 − α)` is a bargaining solution, independent of
utility origins and units, Paretian, individually rational and independent of irrelevant
alternatives (all axioms but symmetry). The converse (with strong individual rationality these
axioms characterise the weighted Nash solutions) is `claim_15_N_b_roth` (module
`AsymmetricNash`). -/
theorem claim_15_N_b {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MWG.WelfareBargaining.IsBargainingSolution (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IUO (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IUU (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.ParetoBS (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IndivRational (MWG.WelfareBargaining.nashSol (asymW α)) ∧
      MWG.WelfareBargaining.IIA (MWG.WelfareBargaining.nashSol (asymW α)) :=
  ⟨MWG.WelfareBargaining.nashSol_isBargainingSolution (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IUO (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IUU (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_pareto (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IR (asymW_pos hα0 hα1),
    MWG.WelfareBargaining.nashSol_IIA (asymW_pos hα0 hα1)⟩

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The axiomatisation of the asymmetric Nash solutions (O&R, Notes to Chapter 15, p. 312)

The Notes (p. 312) cite Kalai (1977) and Roth (1979) for the axiomatisation of the asymmetric
Nash solutions. `claim_15_N_b` (`AxiomIndependence`) proves that the weighted Nash solution
`nashSol (asymW α)` (weights `(α, 1 − α)`, `0 < α < 1`) satisfies all of Nash's axioms but
symmetry, in MWG 22's model of problems `⟨U, d⟩` (`U ⊆ ℝ²` convex, closed, comprehensive,
`d ∈ interior U`). This module proves the converse.

* `StrongIRBS` (strong individual rationality, Roth 1979: `dᵢ < fᵢ(U, d)`) and
  `StrongParetoBS` (strong Pareto optimality).
* The unit half-space problem `unitHalfSpace` (`u₀ + u₁ ≤ 1`, `d = 0`): a Paretian,
  individually rational solution assigns it some `(a, 1 − a)`, `0 ≤ a ≤ 1`
  (`exists_unitHalfSpace_eq`); the weighted Nash solution assigns it `(α, 1 − α)`
  (`nashSol_asymW_unitHalfSpace`).
* The key step (`eq_nashSol_asymW_of_unitHalfSpace`): a solution with IUO, IUU and IIA that
  assigns `(α, 1 − α)` to the unit half-space, `0 < α < 1`, is `nashSol (asymW α)`. The proof
  is the asymmetric form of the proof of MWG's Proposition 22.E.1: normalise, rescale the unit
  half-space so that it supports `U` at the weighted Nash point (`nash_foc`), and apply IIA.
* `claim_15_N_b_roth` (Roth 1979): IUO, IUU, Pareto, strong individual rationality and IIA
  characterise the asymmetric Nash solutions with `0 < α < 1`; also with strong Pareto
  (`claim_15_N_b_roth_strongPareto`).
* `claim_15_N_b_kalai` (Kalai 1977): with weak individual rationality, a solution satisfying the
  axioms is an asymmetric Nash solution with `0 < α < 1`, or it assigns a dictatorial point
  `(1, 0)` or `(0, 1)` to the unit half-space; `claim_15_N_b_kalai_iff`: the axioms together
  with a non-dictatorial value on the unit half-space characterise the asymmetric Nash
  solutions.
-/

namespace OR.NashSolution

open MWG.WelfareBargaining (IUO IUU ParetoBS IndivRational IIA nashSol halfSpace IsNashPoint
  nashSol_spec nash_foc normalize_eq nashSol_IUO nashPoint_strong_pareto)

variable {ι : Type*}

/-- **Strong individual rationality** (Roth 1979; cf. O&R, Notes, p. 312): every player gets
strictly more than at the disagreement point, `dᵢ < fᵢ(U, d)`. -/
def StrongIRBS (f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ) : Prop :=
  ∀ P i, P.d i < f P i

/-- **Strong Pareto optimality** (Kalai 1977; cf. O&R, Notes, p. 312): no feasible vector is
weakly better for every player and different from `f(U, d)`. -/
def StrongParetoBS (f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ) : Prop :=
  ∀ P, ¬∃ v ∈ P.U, f P ≤ v ∧ f P ≠ v

/-- Strong individual rationality implies (weak) individual rationality. -/
theorem StrongIRBS.indivRational {f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ}
    (h : StrongIRBS f) : IndivRational f :=
  fun P i => (h P i).le

/-- Strong Pareto optimality implies MWG's (weak) Pareto property. -/
theorem StrongParetoBS.paretoBS [Nonempty ι]
    {f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ} (h : StrongParetoBS f) :
    ParetoBS f := by
  rintro P ⟨v, hv, hlt⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact h P ⟨v, hv, fun j => (hlt j).le, fun e => (hlt i).ne (congrFun e i)⟩

/-- The unit half-space problem `u₀ + u₁ ≤ 1` with disagreement point `0` (MWG's `halfSpace`;
the problem `T` of Roth's (1979) and Kalai's (1977) proofs, O&R, Notes, p. 312). -/
def unitHalfSpace : MWG.WelfareBargaining.BargainingProblem (Fin 2) :=
  halfSpace (fun _ => 1) (fun _ => one_pos) 1 one_pos

theorem unitHalfSpace_U (u : Fin 2 → ℝ) : u ∈ unitHalfSpace.U ↔ u 0 + u 1 ≤ 1 := by
  simp [unitHalfSpace, MWG.WelfareBargaining.halfSpace_U, Fin.sum_univ_two]

theorem unitHalfSpace_d : unitHalfSpace.d = 0 :=
  rfl

/-- (Kalai 1977; Roth 1979; O&R, Notes, p. 312.) A Paretian, individually rational bargaining
solution assigns the unit half-space a point `(a, 1 − a)` with `0 ≤ a ≤ 1`. -/
theorem exists_unitHalfSpace_eq {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hB : MWG.WelfareBargaining.IsBargainingSolution f) (hP : ParetoBS f)
    (hR : IndivRational f) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ f unitHalfSpace = ![a, 1 - a] := by
  have hmem := (unitHalfSpace_U _).1 (hB unitHalfSpace)
  have h0 : 0 ≤ f unitHalfSpace 0 := by simpa [unitHalfSpace_d] using hR unitHalfSpace 0
  have h1 : 0 ≤ f unitHalfSpace 1 := by simpa [unitHalfSpace_d] using hR unitHalfSpace 1
  have hsum : f unitHalfSpace 0 + f unitHalfSpace 1 = 1 := by
    by_contra hne
    have hlt : f unitHalfSpace 0 + f unitHalfSpace 1 < 1 := lt_of_le_of_ne hmem hne
    set s := f unitHalfSpace 0 + f unitHalfSpace 1
    apply hP unitHalfSpace
    refine ⟨fun i => f unitHalfSpace i + (1 - s) / 2, ?_, fun i => by linarith⟩
    rw [unitHalfSpace_U]
    linarith
  refine ⟨f unitHalfSpace 0, h0, by linarith, ?_⟩
  funext i
  fin_cases i
  · simp
  · simp; linarith

/-- (Roth 1979; O&R, Notes, p. 312.) The weighted Nash solution with weights `(α, 1 − α)`
assigns the unit half-space the point `(α, 1 − α)`. -/
theorem nashSol_asymW_unitHalfSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    nashSol (asymW α) unitHalfSpace = ![α, 1 - α] := by
  have hw := asymW_pos hα0 hα1
  have hspec := nashSol_spec hw unitHalfSpace
  set û := nashSol (asymW α) unitHalfSpace
  have hmem := (unitHalfSpace_U _).1 hspec.1
  have hpos : ∀ i, 0 < û i := fun i => by simpa [unitHalfSpace_d] using hspec.2.1 i
  have hA := nash_foc hspec ((unitHalfSpace_U ![1, 0]).2 (by simp))
  have hB := nash_foc hspec ((unitHalfSpace_U ![0, 1]).2 (by simp))
  simp only [unitHalfSpace_d, Pi.zero_apply, sub_zero, Fin.sum_univ_two, asymW] at hA hB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, mul_zero, add_zero,
    zero_add] at hA hB
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hA' : α ≤ û 0 := by
    have : α * (1 / û 0) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one hp0] at this
    exact this
  have hB' : 1 - α ≤ û 1 := by
    have : (1 - α) * (1 / û 1) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one hp1] at this
    exact this
  funext i
  fin_cases i
  · simp; linarith
  · simp; linarith

/-- (Roth 1979; Kalai 1977; O&R, Notes, p. 312.) **The key step.** A bargaining solution that is
independent of utility origins and units and of irrelevant alternatives, and that assigns the
unit half-space the point `(α, 1 − α)` with `0 < α < 1`, is the weighted Nash solution with
weights `(α, 1 − α)`. (The proof of MWG's Proposition 22.E.1 with weights: normalise; rescale
the unit half-space by `β = (û₀/α, û₁/(1 − α))`, `û` the weighted Nash point, so that it
contains `U` (`nash_foc`) and its solution is `û` (IUU); then IIA.) -/
theorem eq_nashSol_asymW_of_unitHalfSpace
    {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hO : IUO f) (hU : IUU f) (hI : IIA f) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : f unitHalfSpace = ![α, 1 - α]) : f = nashSol (asymW α) := by
  have hw := asymW_pos hα0 hα1
  funext P
  rw [normalize_eq hO P, normalize_eq (nashSol_IUO hw) P]
  congr 1
  set Q := P.normalize
  have hQd : Q.d = 0 := P.normalize_d
  have hspec : IsNashPoint (asymW α) Q (nashSol (asymW α) Q) := nashSol_spec hw Q
  set û := nashSol (asymW α) Q
  have hûpos : ∀ i, 0 < û i := fun i => by have := hspec.2.1 i; rwa [hQd] at this
  have hβ : ∀ i, 0 < û i / asymW α i := fun i => div_pos (hûpos i) (hw i)
  set H := unitHalfSpace.scale (fun i => û i / asymW α i) hβ
  have hHd : H.d = Q.d := by
    rw [hQd]
    funext i
    simp [H, MWG.WelfareBargaining.BargainingProblem.scale_d, unitHalfSpace_d]
  have hsub : Q.U ⊆ H.U := by
    intro u hu
    have hfoc := nash_foc hspec hu
    rw [hQd] at hfoc
    simp only [Pi.zero_apply, sub_zero, Fin.sum_univ_two] at hfoc
    rw [MWG.WelfareBargaining.BargainingProblem.scale_U, unitHalfSpace_U]
    have e : ∀ i, u i / (û i / asymW α i) = asymW α i * (u i / û i) := fun i => by
      field_simp [(hûpos i).ne', (hw i).ne']
    have hs : asymW α 0 + asymW α 1 = 1 := by simp [asymW]
    rw [e 0, e 1]
    linarith
  have hfH : f H = û := by
    rw [hU, hT]
    funext i
    fin_cases i
    · simp [asymW]; field_simp
    · simp [asymW]; field_simp [(sub_pos.2 hα1).ne']
  rw [hI H Q hsub hHd.symm (by rw [hfH]; exact hspec.1), hfH]

/-- (Roth 1979; O&R, Notes, p. 312.) For `0 < α < 1` the weighted Nash solution with weights
`(α, 1 − α)` is strongly individually rational. -/
theorem nashSol_asymW_strongIR {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrongIRBS (nashSol (asymW α)) :=
  fun P i => (nashSol_spec (asymW_pos hα0 hα1) P).2.1 i

/-- (Kalai 1977; O&R, Notes, p. 312.) For `0 < α < 1` the weighted Nash solution with weights
`(α, 1 − α)` is strongly Pareto optimal. -/
theorem nashSol_asymW_strongPareto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrongParetoBS (nashSol (asymW α)) := by
  rintro P ⟨v, hv, hle, hne⟩
  exact hne (nashPoint_strong_pareto (asymW_pos hα0 hα1)
    (nashSol_spec (asymW_pos hα0 hα1) P) hv hle).symm

/-- **Claim** (O&R, Notes, p. 312; Roth 1979). In the `⟨U, d⟩` model (MWG's setting), a
bargaining solution is independent of utility origins and units, Paretian, strongly
individually rational and independent of irrelevant alternatives if and only if it is an
asymmetric Nash solution with weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem claim_15_N_b_roth (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ IUO f ∧ IUU f ∧ ParetoBS f ∧
      StrongIRBS f ∧ IIA f) ↔ ∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α) := by
  constructor
  · rintro ⟨hB, hO, hU, hP, hS, hI⟩
    obtain ⟨a, -, -, ha⟩ := exists_unitHalfSpace_eq hB hP hS.indivRational
    have h0 := hS unitHalfSpace 0
    have h1 := hS unitHalfSpace 1
    simp only [ha, unitHalfSpace_d, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    exact ⟨a, h0, by linarith, eq_nashSol_asymW_of_unitHalfSpace hO hU hI h0 (by linarith) ha⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := claim_15_N_b hα0 hα1
    exact ⟨h1, h2, h3, h4, nashSol_asymW_strongIR hα0 hα1, h6⟩

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977, Roth 1979). The same characterisation with
strong Pareto optimality in place of (weak) Pareto optimality. -/
theorem claim_15_N_b_roth_strongPareto
    (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ IUO f ∧ IUU f ∧ StrongParetoBS f ∧
      StrongIRBS f ∧ IIA f) ↔ ∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α) := by
  constructor
  · rintro ⟨hB, hO, hU, hP, hS, hI⟩
    exact (claim_15_N_b_roth f).1 ⟨hB, hO, hU, hP.paretoBS, hS, hI⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := (claim_15_N_b_roth _).2 ⟨α, hα0, hα1, rfl⟩
    exact ⟨h1, h2, h3, nashSol_asymW_strongPareto hα0 hα1, h5, h6⟩

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977). With (weak) individual rationality, a
bargaining solution that is independent of utility origins and units, Paretian and independent
of irrelevant alternatives is an asymmetric Nash solution with weights `(α, 1 − α)`,
`0 < α < 1`, or assigns a dictatorial point, `(1, 0)` or `(0, 1)`, to the unit half-space. -/
theorem claim_15_N_b_kalai {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hB : MWG.WelfareBargaining.IsBargainingSolution f) (hO : IUO f) (hU : IUU f)
    (hP : ParetoBS f) (hR : IndivRational f) (hI : IIA f) :
    (∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α)) ∨ f unitHalfSpace = ![1, 0] ∨
      f unitHalfSpace = ![0, 1] := by
  obtain ⟨a, ha0, ha1, ha⟩ := exists_unitHalfSpace_eq hB hP hR
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · right; right
    rw [ha, ← h0, sub_zero]
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · right; left
    rw [ha, h1, sub_self]
  exact Or.inl ⟨a, h0, h1, eq_nashSol_asymW_of_unitHalfSpace hO hU hI h0 h1 ha⟩

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977). The axioms with (weak) individual rationality,
together with a non-dictatorial value on the unit half-space (`0 < f₀(T) < 1`), characterise
the asymmetric Nash solutions with weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem claim_15_N_b_kalai_iff
    (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ IUO f ∧ IUU f ∧ ParetoBS f ∧
      IndivRational f ∧ IIA f ∧ 0 < f unitHalfSpace 0 ∧ f unitHalfSpace 0 < 1) ↔
      ∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α) := by
  constructor
  · rintro ⟨hB, hO, hU, hP, hR, hI, h0, h1⟩
    obtain ⟨a, -, -, ha⟩ := exists_unitHalfSpace_eq hB hP hR
    have ea : f unitHalfSpace 0 = a := by rw [ha]; simp
    rw [ea] at h0 h1
    exact ⟨a, h0, h1, eq_nashSol_asymW_of_unitHalfSpace hO hU hI h0 h1 ha⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := claim_15_N_b hα0 hα1
    have e : nashSol (asymW α) unitHalfSpace 0 = α := by
      rw [nashSol_asymW_unitHalfSpace hα0 hα1]; simp
    exact ⟨h1, h2, h3, h4, h5, h6, by rw [e]; exact hα0, by rw [e]; exact hα1⟩

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Dictatorial bargaining solutions (O&R, Notes to Chapter 15, p. 312)

The Notes (p. 312) cite Kalai (1977) and Roth (1979) for the axiomatisation of the asymmetric
Nash solutions. `AsymmetricNash` proves Roth's characterisation (`claim_15_N_b_roth`: with
*strong* individual rationality the axioms give exactly the asymmetric Nash solutions with
weights `(α, 1 − α)`, `0 < α < 1`) and Kalai's (`claim_15_N_b_kalai`: with weak individual
rationality the unit half-space may also receive a dictatorial point). This module shows, in
MWG 22's model of problems `⟨U, d⟩`, that the dictatorial alternatives really occur, so that
strong individual rationality cannot be dropped from Roth's theorem.

* `dictWeak`, the weak dictatorial solution for player `0`: player `0` gets the largest utility
  `dictB P` among the individually rational points `{u ∈ U | d ≤ u}` (a compact set), player `1`
  gets `d₁`. It is a bargaining solution with IUO, IUU, MWG's (weak) Pareto property, (weak)
  individual rationality and IIA (`dictWeak_kalaiAxioms`), but it is not strongly individually
  rational, not strongly Pareto optimal and no asymmetric Nash solution with `0 < α < 1`
  (`claim_15_N_b_weakIR_dictator`).
* `dictLex`, the lexicographic dictatorial solution for player `0`: player `0` gets `dictB P`,
  and player `1` the largest utility `dictC P` compatible with it. It satisfies the same axioms
  and even strong Pareto optimality, and it is still no asymmetric Nash solution with
  `0 < α < 1` (`claim_15_N_b_strongPareto_dictator`).
* `dictWeak` and `dictLex` both assign `(1, 0)` to the unit half-space but differ on the unit
  box `unitBox` (`u ≤ (1, 1)`, `d = 0`), so with (weak) Pareto the extreme `α = 1` of Kalai's
  theorem does not determine the solution (`claim_15_N_b_dictators_ne`).
-/

namespace OR.NashSolution

open MWG.WelfareBargaining (IUO IUU ParetoBS IndivRational IIA nashSol)

/-! ### The individually rational part and player `0`'s maximal utility -/

/-- The individually rational part `{u ∈ U | d ≤ u}` of a two-player problem is compact
(closed, and bounded by MWG's boundedness assumption). -/
theorem dict_isCompact_ir (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    IsCompact {u ∈ P.U | P.d ≤ u} :=
  Metric.isCompact_of_isClosed_isBounded
    (P.closed.inter (isClosed_le continuous_const continuous_id)) P.isBounded

/-- Player `0`'s largest utility among the individually rational points of `U`
(Kalai 1977; O&R, Notes, p. 312). -/
noncomputable def dictB (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : ℝ :=
  sSup ((fun u : Fin 2 → ℝ => u 0) '' {u ∈ P.U | P.d ≤ u})

/-- `dictB P` is attained on `{u ∈ U | d ≤ u}` and bounds player `0`'s utility there. -/
theorem dictB_spec (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    (∃ u ∈ P.U, P.d ≤ u ∧ u 0 = dictB P) ∧ ∀ u ∈ P.U, P.d ≤ u → u 0 ≤ dictB P := by
  have hK := (dict_isCompact_ir P).image (continuous_apply 0)
  have hne : ((fun u : Fin 2 → ℝ => u 0) '' {u ∈ P.U | P.d ≤ u}).Nonempty :=
    ⟨_, P.d, ⟨P.d_mem, le_rfl⟩, rfl⟩
  obtain ⟨⟨u, ⟨hu, hdu⟩, hu0⟩, hub⟩ := hK.isGreatest_sSup hne
  exact ⟨⟨u, hu, hdu, hu0⟩, fun v hv hdv => hub ⟨v, ⟨hv, hdv⟩, rfl⟩⟩

/-- `dictB P` is the only value attained by player `0` on `{u ∈ U | d ≤ u}` that bounds it. -/
theorem dictB_eq_of (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (x : ℝ)
    (h1 : ∃ u ∈ P.U, P.d ≤ u ∧ u 0 = x) (h2 : ∀ u ∈ P.U, P.d ≤ u → u 0 ≤ x) :
    dictB P = x := by
  obtain ⟨⟨u, hu, hdu, hu0⟩, hb⟩ := dictB_spec P
  obtain ⟨v, hv, hdv, hv0⟩ := h1
  have e1 := h2 u hu hdu
  have e2 := hb v hv hdv
  linarith

/-- Player `0`'s dictatorial utility is at least her disagreement utility. -/
theorem dictB_ge (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : P.d 0 ≤ dictB P :=
  (dictB_spec P).2 _ P.d_mem le_rfl

/-- `dictB` under translation: `dictB (U + a, d + a) = dictB (U, d) + a₀`. -/
theorem dictB_translate (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (a : Fin 2 → ℝ) :
    dictB (P.translate a) = dictB P + a 0 := by
  obtain ⟨⟨u, hu, hdu, hu0⟩, hb⟩ := dictB_spec P
  apply dictB_eq_of
  · refine ⟨u + a, by simpa using hu, fun i => ?_, by simp [hu0]⟩
    simpa using hdu i
  · intro v hv hdv
    have := hb (v - a) hv (fun i => by have := hdv i; simp at this ⊢; linarith)
    simp only [Pi.sub_apply] at this
    linarith

/-- `dictB` under rescaling: `dictB (βU, βd) = β₀ dictB (U, d)`. -/
theorem dictB_scale (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (β : Fin 2 → ℝ)
    (hβ : ∀ i, 0 < β i) : dictB (P.scale β hβ) = β 0 * dictB P := by
  obtain ⟨⟨u, hu, hdu, hu0⟩, hb⟩ := dictB_spec P
  apply dictB_eq_of
  · refine ⟨fun i => β i * u i, P.mem_scale β hβ hu, fun i => ?_, by simp [hu0]⟩
    rw [MWG.WelfareBargaining.BargainingProblem.scale_d]
    exact mul_le_mul_of_nonneg_left (hdu i) (hβ i).le
  · intro v hv hdv
    rw [MWG.WelfareBargaining.BargainingProblem.scale_U] at hv
    have := hb _ hv (fun i => by
      rw [le_div_iff₀ (hβ i), mul_comm]; exact hdv i)
    rw [div_le_iff₀ (hβ 0)] at this
    linarith

/-! ### The weak dictatorial solution -/

/-- **The weak dictatorial solution** for player `0` (Kalai 1977; O&R, Notes, p. 312): player
`0` gets the largest utility `dictB P` among the individually rational points, player `1` gets
the disagreement utility `d₁`. -/
noncomputable def dictWeak (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : Fin 2 → ℝ :=
  ![dictB P, P.d 1]

/-- The weak dictatorial solution is a bargaining solution (free disposal). -/
theorem dictWeak_isBargainingSolution :
    MWG.WelfareBargaining.IsBargainingSolution dictWeak := by
  intro P
  obtain ⟨⟨u, hu, hdu, hu0⟩, -⟩ := dictB_spec P
  refine P.comprehensive u hu _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [dictWeak, hu0]
  · simpa [dictWeak] using hdu 1

/-- The weak dictatorial solution is independent of utility origins. -/
theorem dictWeak_IUO : IUO dictWeak := by
  intro P a
  funext i
  fin_cases i <;> simp [dictWeak, dictB_translate]

/-- The weak dictatorial solution is independent of utility units. -/
theorem dictWeak_IUU : IUU dictWeak := by
  intro P β hβ
  funext i
  fin_cases i <;> simp [dictWeak, dictB_scale, MWG.WelfareBargaining.BargainingProblem.scale_d]

/-- The weak dictatorial solution has MWG's (weak) Pareto property. -/
theorem dictWeak_paretoBS : ParetoBS dictWeak := by
  rintro P ⟨v, hv, hlt⟩
  have h0 := hlt 0
  have h1 := hlt 1
  simp only [dictWeak, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hge := dictB_ge P
  have := (dictB_spec P).2 v hv (Fin.forall_fin_two.2 ⟨by linarith, h1.le⟩)
  linarith

/-- The weak dictatorial solution is (weakly) individually rational. -/
theorem dictWeak_indivRational : IndivRational dictWeak :=
  fun P => Fin.forall_fin_two.2 ⟨by simpa [dictWeak] using dictB_ge P, by simp [dictWeak]⟩

/-- The weak dictatorial solution is independent of irrelevant alternatives. -/
theorem dictWeak_IIA : IIA dictWeak := by
  intro P P' hsub hd hmem
  have hB : dictB P' = dictB P := by
    refine dictB_eq_of P' _ ⟨dictWeak P, hmem, ?_, by simp [dictWeak]⟩
      (fun v hv hdv => (dictB_spec P).2 v (hsub hv) (hd ▸ hdv))
    rw [hd]
    exact dictWeak_indivRational P
  simp [dictWeak, hB, hd]

/-- The weak dictatorial solution satisfies all of Kalai's (1977) axioms: it is a bargaining
solution with IUO, IUU, (weak) Pareto, (weak) individual rationality and IIA. -/
theorem dictWeak_kalaiAxioms :
    MWG.WelfareBargaining.IsBargainingSolution dictWeak ∧ IUO dictWeak ∧ IUU dictWeak ∧
      ParetoBS dictWeak ∧ IndivRational dictWeak ∧ IIA dictWeak :=
  ⟨dictWeak_isBargainingSolution, dictWeak_IUO, dictWeak_IUU, dictWeak_paretoBS,
    dictWeak_indivRational, dictWeak_IIA⟩

/-- On the unit half-space player `0`'s largest individually rational utility is `1`. -/
theorem dictB_unitHalfSpace : dictB unitHalfSpace = 1 := by
  apply dictB_eq_of
  · refine ⟨![1, 0], (unitHalfSpace_U _).2 (by simp), ?_, by simp⟩
    rw [unitHalfSpace_d]
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · intro v hv hdv
    rw [unitHalfSpace_U] at hv
    have := hdv 1
    simp only [unitHalfSpace_d, Pi.zero_apply] at this
    linarith

/-- The weak dictatorial solution assigns the dictatorial point `(1, 0)` to the unit
half-space. -/
theorem dictWeak_unitHalfSpace : dictWeak unitHalfSpace = ![1, 0] := by
  simp [dictWeak, dictB_unitHalfSpace, unitHalfSpace_d]

/-- The weak dictatorial solution is not strongly individually rational. -/
theorem dictWeak_not_strongIR : ¬ StrongIRBS dictWeak := by
  intro h
  have := h unitHalfSpace 1
  rw [dictWeak_unitHalfSpace, unitHalfSpace_d] at this
  simp at this

/-- **The unit box** `{u | u ≤ (1, 1)}` with disagreement point `0`: a two-player bargaining
problem in MWG's sense on which the weak and the lexicographic dictators differ. -/
def unitBox : MWG.WelfareBargaining.BargainingProblem (Fin 2) where
  U := Set.Iic 1
  d := 0
  convex := convex_Iic 1
  closed := isClosed_Iic
  comprehensive := fun _ hu _ hv => le_trans hv hu
  interior_d := mem_interior.2 ⟨Set.pi Set.univ (fun _ => Set.Iio 1),
    fun _ hu i => (hu i (Set.mem_univ i)).le,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio), fun i _ => by simp⟩
  bdd := ⟨1, fun _ hu _ i => hu i⟩

/-- Membership in the unit box: `u ≤ (1, 1)`. -/
theorem unitBox_U (u : Fin 2 → ℝ) : u ∈ unitBox.U ↔ u ≤ 1 :=
  Iff.rfl

/-- The disagreement point of the unit box is `0`. -/
theorem unitBox_d : unitBox.d = 0 :=
  rfl

/-- On the unit box player `0`'s largest individually rational utility is `1`. -/
theorem dictB_unitBox : dictB unitBox = 1 := by
  apply dictB_eq_of
  · exact ⟨1, (unitBox_U _).2 le_rfl, by rw [unitBox_d]; exact zero_le_one, rfl⟩
  · intro v hv _
    exact (unitBox_U v).1 hv 0

/-- The weak dictatorial solution assigns `(1, 0)` to the unit box. -/
theorem dictWeak_unitBox : dictWeak unitBox = ![1, 0] := by
  simp [dictWeak, dictB_unitBox, unitBox_d]

/-- The weak dictatorial solution is not strongly Pareto optimal: on the unit box, `(1, 1)` is
weakly better than `(1, 0)` for both players. -/
theorem dictWeak_not_strongPareto : ¬ StrongParetoBS dictWeak := by
  intro h
  apply h unitBox
  refine ⟨1, (unitBox_U _).2 le_rfl, ?_, ?_⟩
  · rw [dictWeak_unitBox]
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · intro e
    have := congrFun e 1
    rw [dictWeak_unitBox] at this
    simp at this

/-- A solution assigning `(1, 0)` to the unit half-space is no asymmetric Nash solution with
weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem ne_nashSol_asymW_of_unitHalfSpace
    {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hT : f unitHalfSpace = ![1, 0]) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    f ≠ nashSol (asymW α) := by
  intro e
  have h := congrFun e unitHalfSpace
  rw [hT, nashSol_asymW_unitHalfSpace hα0 hα1] at h
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero] at h0
  linarith

/-- The weak dictatorial solution is no asymmetric Nash solution with `0 < α < 1`. -/
theorem dictWeak_ne_nashSol_asymW {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    dictWeak ≠ nashSol (asymW α) :=
  ne_nashSol_asymW_of_unitHalfSpace dictWeak_unitHalfSpace hα0 hα1

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977, Roth 1979). Weak individual rationality does not
suffice for Roth's characterisation (`claim_15_N_b_roth`): the weak dictatorial solution for
player `0` satisfies all of Kalai's axioms (IUO, IUU, Pareto, weak individual rationality, IIA)
but is not strongly individually rational, not strongly Pareto optimal, and no asymmetric Nash
solution with weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem claim_15_N_b_weakIR_dictator :
    (MWG.WelfareBargaining.IsBargainingSolution dictWeak ∧ IUO dictWeak ∧ IUU dictWeak ∧
      ParetoBS dictWeak ∧ IndivRational dictWeak ∧ IIA dictWeak) ∧
      ¬ StrongIRBS dictWeak ∧ ¬ StrongParetoBS dictWeak ∧
      ¬ ∃ α, 0 < α ∧ α < 1 ∧ dictWeak = nashSol (asymW α) := by
  refine ⟨dictWeak_kalaiAxioms, dictWeak_not_strongIR, dictWeak_not_strongPareto, ?_⟩
  rintro ⟨α, hα0, hα1, e⟩
  exact dictWeak_ne_nashSol_asymW hα0 hα1 e


/-! ### The lexicographic dictatorial solution -/

/-- The individually rational points at which player `0` gets `dictB P` form a compact set. -/
theorem dict_isCompact_top (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    IsCompact {u ∈ P.U | P.d ≤ u ∧ u 0 = dictB P} :=
  Metric.isCompact_of_isClosed_isBounded
    (P.closed.inter ((isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_apply 0) continuous_const)))
    (P.isBounded.subset fun _ hu => ⟨hu.1, hu.2.1⟩)

/-- Player `1`'s largest utility among the individually rational points at which player `0`
gets `dictB P` (Kalai 1977; O&R, Notes, p. 312). -/
noncomputable def dictC (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : ℝ :=
  sSup ((fun u : Fin 2 → ℝ => u 1) '' {u ∈ P.U | P.d ≤ u ∧ u 0 = dictB P})

/-- `dictC P` is attained, and it bounds player `1`'s utility at the individually rational
points where player `0` gets `dictB P`. -/
theorem dictC_spec (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    (∃ u ∈ P.U, P.d ≤ u ∧ u 0 = dictB P ∧ u 1 = dictC P) ∧
      ∀ u ∈ P.U, P.d ≤ u → u 0 = dictB P → u 1 ≤ dictC P := by
  have hK := (dict_isCompact_top P).image (continuous_apply 1)
  obtain ⟨⟨w, hw, hdw, hw0⟩, -⟩ := dictB_spec P
  have hne : ((fun u : Fin 2 → ℝ => u 1) '' {u ∈ P.U | P.d ≤ u ∧ u 0 = dictB P}).Nonempty :=
    ⟨_, w, ⟨hw, hdw, hw0⟩, rfl⟩
  obtain ⟨⟨u, ⟨hu, hdu, hu0⟩, hu1⟩, hub⟩ := hK.isGreatest_sSup hne
  exact ⟨⟨u, hu, hdu, hu0, hu1⟩, fun v hv hdv hv0 => hub ⟨v, ⟨hv, hdv, hv0⟩, rfl⟩⟩

/-- `dictC P` is the only value attained and bounding player `1`'s utility at the individually
rational points where player `0` gets `dictB P`. -/
theorem dictC_eq_of (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (x : ℝ)
    (h1 : ∃ u ∈ P.U, P.d ≤ u ∧ u 0 = dictB P ∧ u 1 = x)
    (h2 : ∀ u ∈ P.U, P.d ≤ u → u 0 = dictB P → u 1 ≤ x) : dictC P = x := by
  obtain ⟨⟨u, hu, hdu, hu0, hu1⟩, hc⟩ := dictC_spec P
  obtain ⟨v, hv, hdv, hv0, hv1⟩ := h1
  have e1 := h2 u hu hdu hu0
  have e2 := hc v hv hdv hv0
  linarith

/-- `dictC` under translation: `dictC (U + a, d + a) = dictC (U, d) + a₁`. -/
theorem dictC_translate (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (a : Fin 2 → ℝ) :
    dictC (P.translate a) = dictC P + a 1 := by
  obtain ⟨⟨u, hu, hdu, hu0, hu1⟩, hc⟩ := dictC_spec P
  apply dictC_eq_of
  · refine ⟨u + a, by simpa using hu, fun i => ?_, by simp [hu0, dictB_translate],
      by simp [hu1]⟩
    simpa using hdu i
  · intro v hv hdv hv0
    rw [dictB_translate] at hv0
    have := hc (v - a) hv (fun i => by have := hdv i; simp at this ⊢; linarith)
      (by simp [hv0])
    simp only [Pi.sub_apply] at this
    linarith

/-- `dictC` under rescaling: `dictC (βU, βd) = β₁ dictC (U, d)`. -/
theorem dictC_scale (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (β : Fin 2 → ℝ)
    (hβ : ∀ i, 0 < β i) : dictC (P.scale β hβ) = β 1 * dictC P := by
  obtain ⟨⟨u, hu, hdu, hu0, hu1⟩, hc⟩ := dictC_spec P
  apply dictC_eq_of
  · refine ⟨fun i => β i * u i, P.mem_scale β hβ hu, fun i => ?_,
      by simp [hu0, dictB_scale], by simp [hu1]⟩
    rw [MWG.WelfareBargaining.BargainingProblem.scale_d]
    exact mul_le_mul_of_nonneg_left (hdu i) (hβ i).le
  · intro v hv hdv hv0
    rw [dictB_scale] at hv0
    rw [MWG.WelfareBargaining.BargainingProblem.scale_U] at hv
    have := hc _ hv (fun i => by rw [le_div_iff₀ (hβ i), mul_comm]; exact hdv i)
      (by rw [hv0]; field_simp [(hβ 0).ne'])
    rw [div_le_iff₀ (hβ 1)] at this
    linarith

/-- **The lexicographic dictatorial solution** for player `0` (Kalai 1977; O&R, Notes,
p. 312): player `0` gets the largest utility `dictB P` among the individually rational points,
and player `1` the largest utility `dictC P` compatible with that. -/
noncomputable def dictLex (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : Fin 2 → ℝ :=
  ![dictB P, dictC P]

/-- The lexicographic dictatorial solution is (weakly) individually rational. -/
theorem dictLex_indivRational : IndivRational dictLex := by
  intro P
  obtain ⟨⟨u, -, hdu, -, hu1⟩, -⟩ := dictC_spec P
  refine Fin.forall_fin_two.2 ⟨by simpa [dictLex] using dictB_ge P, ?_⟩
  simpa [dictLex, hu1] using hdu 1

/-- The lexicographic dictatorial solution is a bargaining solution. -/
theorem dictLex_isBargainingSolution :
    MWG.WelfareBargaining.IsBargainingSolution dictLex := by
  intro P
  obtain ⟨⟨u, hu, -, hu0, hu1⟩, -⟩ := dictC_spec P
  refine P.comprehensive u hu _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [dictLex, hu0]
  · simp [dictLex, hu1]

/-- The lexicographic dictatorial solution is independent of utility origins. -/
theorem dictLex_IUO : IUO dictLex := by
  intro P a
  funext i
  fin_cases i <;> simp [dictLex, dictB_translate, dictC_translate]

/-- The lexicographic dictatorial solution is independent of utility units. -/
theorem dictLex_IUU : IUU dictLex := by
  intro P β hβ
  funext i
  fin_cases i <;> simp [dictLex, dictB_scale, dictC_scale]

/-- The lexicographic dictatorial solution is strongly Pareto optimal. -/
theorem dictLex_strongPareto : StrongParetoBS dictLex := by
  rintro P ⟨v, hv, hle, hne⟩
  have hdv : P.d ≤ v := le_trans (dictLex_indivRational P) hle
  have h0 := hle 0
  have h1 := hle 1
  simp only [dictLex, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hb := (dictB_spec P).2 v hv hdv
  have hv0 : v 0 = dictB P := le_antisymm hb h0
  have hc := (dictC_spec P).2 v hv hdv hv0
  apply hne
  funext i
  fin_cases i
  · simp [dictLex, hv0]
  · exact le_antisymm h1 hc

/-- The lexicographic dictatorial solution has MWG's (weak) Pareto property. -/
theorem dictLex_paretoBS : ParetoBS dictLex :=
  dictLex_strongPareto.paretoBS

/-- The lexicographic dictatorial solution is independent of irrelevant alternatives. -/
theorem dictLex_IIA : IIA dictLex := by
  intro P P' hsub hd hmem
  have hdl : P'.d ≤ dictLex P := by rw [hd]; exact dictLex_indivRational P
  have hB : dictB P' = dictB P :=
    dictB_eq_of P' _ ⟨dictLex P, hmem, hdl, by simp [dictLex]⟩
      (fun v hv hdv => (dictB_spec P).2 v (hsub hv) (hd ▸ hdv))
  have hC : dictC P' = dictC P :=
    dictC_eq_of P' _ ⟨dictLex P, hmem, hdl, by simp [dictLex, hB], by simp [dictLex]⟩
      (fun v hv hdv hv0 => (dictC_spec P).2 v (hsub hv) (hd ▸ hdv) (hv0.trans hB))
  simp [dictLex, hB, hC]

/-- The lexicographic dictatorial solution satisfies all of Kalai's (1977) axioms. -/
theorem dictLex_kalaiAxioms :
    MWG.WelfareBargaining.IsBargainingSolution dictLex ∧ IUO dictLex ∧ IUU dictLex ∧
      ParetoBS dictLex ∧ IndivRational dictLex ∧ IIA dictLex :=
  ⟨dictLex_isBargainingSolution, dictLex_IUO, dictLex_IUU, dictLex_paretoBS,
    dictLex_indivRational, dictLex_IIA⟩

/-- On the unit half-space player `1` gets `0` once player `0` gets `1`. -/
theorem dictC_unitHalfSpace : dictC unitHalfSpace = 0 := by
  apply dictC_eq_of
  · refine ⟨![1, 0], (unitHalfSpace_U _).2 (by simp), ?_, by simp [dictB_unitHalfSpace],
      by simp⟩
    rw [unitHalfSpace_d]
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · intro v hv _ hv0
    rw [unitHalfSpace_U] at hv
    rw [dictB_unitHalfSpace] at hv0
    linarith

/-- The lexicographic dictatorial solution assigns the dictatorial point `(1, 0)` to the unit
half-space. -/
theorem dictLex_unitHalfSpace : dictLex unitHalfSpace = ![1, 0] := by
  simp [dictLex, dictB_unitHalfSpace, dictC_unitHalfSpace]

/-- On the unit box player `1` gets `1` once player `0` gets `1`. -/
theorem dictC_unitBox : dictC unitBox = 1 := by
  apply dictC_eq_of
  · exact ⟨1, (unitBox_U _).2 le_rfl, by rw [unitBox_d]; exact zero_le_one,
      by rw [dictB_unitBox]; rfl, rfl⟩
  · intro v hv _ _
    exact (unitBox_U v).1 hv 1

/-- The lexicographic dictatorial solution assigns `(1, 1)` to the unit box. -/
theorem dictLex_unitBox : dictLex unitBox = ![1, 1] := by
  simp [dictLex, dictB_unitBox, dictC_unitBox]

/-- The lexicographic dictatorial solution is not strongly individually rational. -/
theorem dictLex_not_strongIR : ¬ StrongIRBS dictLex := by
  intro h
  have := h unitHalfSpace 1
  rw [dictLex_unitHalfSpace, unitHalfSpace_d] at this
  simp at this

/-- The lexicographic dictatorial solution is no asymmetric Nash solution with `0 < α < 1`. -/
theorem dictLex_ne_nashSol_asymW {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    dictLex ≠ nashSol (asymW α) :=
  ne_nashSol_asymW_of_unitHalfSpace dictLex_unitHalfSpace hα0 hα1

/-- The weak and the lexicographic dictatorial solutions differ (on the unit box). -/
theorem dictWeak_ne_dictLex : dictWeak ≠ dictLex := by
  intro e
  have h := congrFun (congrFun e unitBox) 1
  rw [dictWeak_unitBox, dictLex_unitBox] at h
  simp at h

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977, Roth 1979). Strong Pareto optimality does not
exclude dictators either: the lexicographic dictatorial solution for player `0` is a bargaining
solution with IUO, IUU, strong Pareto optimality, (weak) individual rationality and IIA, but it
is not strongly individually rational and no asymmetric Nash solution with weights
`(α, 1 − α)`, `0 < α < 1`. So `claim_15_N_b_roth_strongPareto` also needs strong individual
rationality. -/
theorem claim_15_N_b_strongPareto_dictator :
    (MWG.WelfareBargaining.IsBargainingSolution dictLex ∧ IUO dictLex ∧ IUU dictLex ∧
      StrongParetoBS dictLex ∧ IndivRational dictLex ∧ IIA dictLex) ∧
      ¬ StrongIRBS dictLex ∧ ¬ ∃ α, 0 < α ∧ α < 1 ∧ dictLex = nashSol (asymW α) := by
  refine ⟨⟨dictLex_isBargainingSolution, dictLex_IUO, dictLex_IUU, dictLex_strongPareto,
    dictLex_indivRational, dictLex_IIA⟩, dictLex_not_strongIR, ?_⟩
  rintro ⟨α, hα0, hα1, e⟩
  exact dictLex_ne_nashSol_asymW hα0 hα1 e

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977). With (weak) Pareto and (weak) individual
rationality, the dictatorial extreme `α = 1` of `claim_15_N_b_kalai` does not determine the
solution: the weak and the lexicographic dictatorial solutions both satisfy all of Kalai's
axioms and both assign `(1, 0)` to the unit half-space, yet they differ. -/
theorem claim_15_N_b_dictators_ne :
    (MWG.WelfareBargaining.IsBargainingSolution dictWeak ∧ IUO dictWeak ∧ IUU dictWeak ∧
      ParetoBS dictWeak ∧ IndivRational dictWeak ∧ IIA dictWeak) ∧
      (MWG.WelfareBargaining.IsBargainingSolution dictLex ∧ IUO dictLex ∧ IUU dictLex ∧
      ParetoBS dictLex ∧ IndivRational dictLex ∧ IIA dictLex) ∧
      dictWeak unitHalfSpace = ![1, 0] ∧ dictLex unitHalfSpace = ![1, 0] ∧
      dictWeak ≠ dictLex :=
  ⟨dictWeak_kalaiAxioms, dictLex_kalaiAxioms, dictWeak_unitHalfSpace, dictLex_unitHalfSpace,
    dictWeak_ne_dictLex⟩

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Nash solution and the bargaining game of alternating offers (O&R, §15.4, pp. 310–311)

The game is project 06's bargaining game of alternating offers with a risk of breakdown
(O&R §7.4.4, `OR.BargainingGames.BkIsSPE`), played on the agreements `X` of a bargaining problem
`P` with breakdown outcome `D`. Project 06 values breakdown at `0`, so the players' vNM utilities
in that game are the gains `P.gain i = uᵢ − uᵢ(D)` (a representation of `≿ᵢ` with `uᵢ(D) = 0`,
as in O&R's proof).

* **The hypotheses of Exercise 130.2 hold for every bargaining problem** (book gap E8, which
  O&R leave unchecked): `BargainingProblem.bkHyp` (project 06's `BkHyp`; weak and strong
  efficiency coincide, `bkEfficient_gain_iff`), `X` is preconnected (`preconnectedSpace`: the
  utility map `uvec` is a closed embedding, `isClosedEmbedding_uvec`, onto the convex `U`) and
  nontrivial (`nontrivial`).
* **`claim_15_4_b`**: there is exactly one pair of Pareto efficient agreements with
  `(1 − α) · x* ∼₁ y*` and `(1 − α) · y* ∼₂ x*` (O&R take it for granted, "the pair"), in the
  book's preference form and in project 06's form (`bkHyp_unique_pair`, its hypothesis `hA4`).
  Existence by the intermediate value theorem on the efficient frontier, uniqueness by its
  concavity (`frontier_root_unique`). The pair: `BargainingProblem.bkPair`.
* **`claim_15_4_a`** (via project 06's `exercise_130_2`): the game has a subgame perfect
  equilibrium, and in every one player 1 proposes `x*(α)` at the start and player 2 accepts
  (`claim_15_4_a_start`).
* **`claim_15_4_c`** (the proof of Proposition 310.3, Figure 311.1): equal Nash products,
  `x*(α) ≻₁ y*(α)` and `x*(α) ≿₁ z* ≿₁ y*(α)`. Book error E4: the strict preference is claimed
  for `α ∈ [0, 1)`; at `α = 0` the two agreements coincide (`claim_15_4_c_printed_false`).
  The ordering step, which the book reads off the figure, is proved from convexity.
* **Proposition 310.3** (`proposition_310_3`): `x*(α) → z*` and `y*(α) → z*` as `α → 0`. Book
  gap E9: the passage from convergence of utilities to convergence of agreements uses that the
  utility map is a homeomorphism onto `U` (continuous injective from a compact space to a
  Hausdorff one); the utilities are squeezed between `1 − α` and `1/(1 − α)` (normalised).
* **`claim_15_5_a`**: the breakdown game approximately SPE-implements the Nash solution: for
  every neighbourhood `N` of `z*` there is `α₀ > 0` such that for `α < α₀` the agreement reached
  in every subgame perfect equilibrium lies in `N`.
-/

namespace OR.NashSolution

universe u

variable {X : Type u}

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-! ### The hypotheses of Exercise 130.2 for a bargaining problem -/

theorem gain_lt_gain_iff (i : Fin 2) (x y : X) :
    P.gain i x < P.gain i y ↔ P.u i x < P.u i y := by
  simp only [gain, sub_lt_sub_iff_right]

theorem gain_eq_gain_iff (i : Fin 2) (x y : X) :
    P.gain i x = P.gain i y ↔ P.u i x = P.u i y := by
  simp only [gain, sub_left_inj]

/-- In a bargaining problem weak Pareto efficiency (no agreement better for both players, the
efficiency of project 06, `BkEfficient`) is strong Pareto efficiency. -/
theorem bkEfficient_gain_iff (x : X) :
    BargainingGames.BkEfficient P.gain x ↔ P.IsStronglyEfficient x := by
  constructor
  · rintro hw ⟨y, hle, k, hk⟩
    have hlk : k.rev ≠ k := fin2_rev_ne k
    by_cases hB : P.u k.rev (P.B k.rev) ≤ P.u k.rev x
    · have hx : x = P.B k.rev := P.eq_B_of_best fun z => (P.u_le_B k.rev z).trans hB
      exact P.claim_15_1_d k.rev (hx ▸ ⟨y, hle, k, hk⟩)
    · push Not at hB
      have hBk : P.u k (P.B k.rev) = P.u k P.D := P.u_B_other (Ne.symm hlk)
      obtain ⟨a, ha⟩ : ∃ a, a = P.u k y - P.u k x := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = P.u k x - P.u k P.D := ⟨_, rfl⟩
      have ha0 : 0 < a := by rw [ha]; linarith
      have hb0 : 0 ≤ b := by rw [hb]; linarith [P.disagree_le k x]
      have hab : 0 < a + b := by linarith
      have hq : 0 < a / (2 * (a + b)) := div_pos ha0 (by linarith)
      have hq1 : a / (2 * (a + b)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have ht0 : 0 ≤ 1 - a / (2 * (a + b)) := by linarith
      have ht1 : 1 - a / (2 * (a + b)) ≤ 1 := by linarith
      have hkey : (1 - a / (2 * (a + b))) * (a + b) = a / 2 + b := by
        field_simp
        ring
      obtain ⟨z, hz⟩ := P.convex y (P.B k.rev) ⟨_, ht0, ht1⟩
      refine hw ⟨z, fun i => ?_⟩
      rw [P.gain_lt_gain_iff, hz i]
      simp only
      rcases fin2_cases hlk i with rfl | rfl
      · rw [hBk]
        have e : P.u i y = P.u i P.D + (a + b) := by rw [ha, hb]; ring
        rw [e]
        nlinarith
      · have h1 := hle k.rev
        nlinarith
  · rintro hs ⟨y, hy⟩
    exact hs ⟨y, fun k => ((P.gain_lt_gain_iff k x y).1 (hy k)).le, 0,
      (P.gain_lt_gain_iff 0 x y).1 (hy 0)⟩

/-- The utility map is continuous. -/
theorem continuous_uvec : Continuous P.uvec :=
  continuous_pi fun i => P.continuous i

/-- The utility map is injective (non-redundancy). -/
theorem uvec_injective : Function.Injective P.uvec :=
  fun a b h => P.nonredundant b a fun i => (congrFun h i).symm

/-- Book gap E9: the utility map `x ↦ (u₁(x), u₂(x))` is a closed embedding (a continuous
injection of the compact `X` into the Hausdorff `ℝ²`), so `X` is homeomorphic to `U`. -/
theorem isClosedEmbedding_uvec : Topology.IsClosedEmbedding P.uvec := by
  have := P.compact
  exact P.continuous_uvec.isClosedEmbedding P.uvec_injective

/-- The set of agreements of a bargaining problem is preconnected (homeomorphic to the convex
set `U`). -/
theorem preconnectedSpace (P : BargainingProblem X) : PreconnectedSpace X := by
  refine ⟨?_⟩
  have h := P.isClosedEmbedding_uvec.isInducing.isPreconnected_image (s := Set.univ)
  rw [Set.image_univ] at h
  exact h.1 P.convex_U.isPreconnected

/-- A bargaining problem has two distinct agreements (`D` and an agreement better than `D`). -/
theorem nontrivial (P : BargainingProblem X) : Nontrivial X := by
  obtain ⟨x, hx⟩ := P.exists_gt
  exact ⟨⟨P.D, x, fun h => lt_irrefl _ (h ▸ hx 0)⟩⟩

theorem continuous_gain (i : Fin 2) : Continuous (P.gain i) :=
  (P.continuous i).sub continuous_const

/-- Book gap E8: the standing hypotheses `BkHyp` of project 06's Exercise 130.2 hold for the
gains `uᵢ − uᵢ(D)` of every bargaining problem, with the best agreements `Bᵢ`. -/
theorem bkHyp : BargainingGames.BkHyp P.gain P.B where
  nonneg := P.gain_nonneg
  cont := P.continuous_gain
  best i x := by
    simp only [gain]
    linarith [P.u_le_B i x]
  best0 := by
    simp [gain, P.u_B_other (show (1 : Fin 2) ≠ 0 by decide)]
  best1 := by
    simp [gain, P.u_B_other (show (0 : Fin 2) ≠ 1 by decide)]
  a3 x hx y hyx h := by
    have hs := (P.bkEfficient_gain_iff x).1 hx
    have hle : ∀ i, P.u i x ≤ P.u i y := fun i => by
      have := h i
      simp only [gain] at this
      linarith
    refine hs ⟨y, hle, ?_⟩
    by_contra hno
    push Not at hno
    exact hyx (P.nonredundant x y fun i => le_antisymm (hle i) (hno i))
  frontier i z := by
    obtain ⟨x', hx', hind⟩ := P.exists_efficient_indiff i z
    refine ⟨x', (P.bkEfficient_gain_iff x').2 hx', ?_⟩
    rw [indiff_iff, eu_sure, eu_sure] at hind
    exact (P.gain_eq_gain_iff i x' z).2 hind.symm

/-! ### The pair `(x*(α), y*(α))` (claim 15.4 b) -/

/-- Gains in terms of the normalised utilities of p. 307 (`vᵢ(z*) = 1`). -/
theorem gain_eq_normU_mul (i : Fin 2) (x : X) :
    P.gain i x = P.normU i x * P.gain i P.nashSolution := by
  rw [normU, div_mul_cancel₀ _ (P.gain_nash_pos i).ne']

/-- Equations (130.1) for the gains, in normalised utilities. -/
theorem bkEq130_iff_normU (α : BargainingGames.BkProb) (x y : X) :
    BargainingGames.BkEq130 α P.gain x y ↔
      P.normU 0 y = (1 - (α : ℝ)) * P.normU 0 x ∧
        P.normU 1 x = (1 - (α : ℝ)) * P.normU 1 y := by
  unfold BargainingGames.BkEq130
  rw [P.gain_eq_normU_mul 0 y, P.gain_eq_normU_mul 0 x, P.gain_eq_normU_mul 1 x,
    P.gain_eq_normU_mul 1 y]
  have h0 := (P.gain_nash_pos 0).ne'
  have h1 := (P.gain_nash_pos 1).ne'
  constructor
  · rintro ⟨e0, e1⟩
    exact ⟨mul_right_cancel₀ h0 (by rw [e0]; ring), mul_right_cancel₀ h1 (by rw [e1]; ring)⟩
  · rintro ⟨e0, e1⟩
    exact ⟨by rw [e0]; ring, by rw [e1]; ring⟩

/-- The probability `1 − α` of continuing, as a member of `[0, 1]`. -/
def contProb (α : BargainingGames.BkProb) : unitInterval :=
  ⟨1 - (α : ℝ), by linarith [α.lt_one], by linarith [α.pos]⟩

/-- Equations (130.1) in O&R's preference form (p. 310): `(1 − α) · x ∼₁ y` and
`(1 − α) · y ∼₂ x`. -/
theorem bkEq130_iff_indiff (α : BargainingGames.BkProb) (x y : X) :
    BargainingGames.BkEq130 α P.gain x y ↔
      P.Indiff 0 (P.pD (contProb α) x) (sure y) ∧ P.Indiff 1 (P.pD (contProb α) y) (sure x) := by
  unfold BargainingGames.BkEq130
  simp only [indiff_iff, eu_pD, eu_sure, contProb, gain]
  constructor
  · rintro ⟨e0, e1⟩
    constructor <;> linarith
  · rintro ⟨e0, e1⟩
    constructor <;> linarith

/-- The efficient frontier is positive at `0`. -/
theorem frontier_zero_pos : 0 < P.paretoFrontier 0 1 0 := by
  have h := (P.paretoFrontier_spec 0 1 (zero_le_one.trans (P.one_le_normB 0))).2
    P.nashSolution (P.normU_nonneg 0 _)
  rw [P.normU_nash] at h
  linarith

/-- Concavity of the efficient frontier at three points. -/
theorem frontier_three {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hz : z ≤ P.normB 0) :
    (z - y) * P.paretoFrontier 0 1 x + (y - x) * P.paretoFrontier 0 1 z ≤
      (z - x) * P.paretoFrontier 0 1 y := by
  have hzx : 0 < z - x := by linarith
  have ht0 : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) hzx.le
  have ht1 : (z - y) / (z - x) ≤ 1 := (div_le_one hzx).2 (by linarith)
  have h := P.paretoFrontier_concave 0 1 (hxy.le.trans (hyz.le.trans hz)) hz ⟨_, ht0, ht1⟩
  have hy : (z - y) / (z - x) * x + (1 - (z - y) / (z - x)) * z = y := by
    field_simp
    ring
  change (z - y) / (z - x) * P.paretoFrontier 0 1 x +
      (1 - (z - y) / (z - x)) * P.paretoFrontier 0 1 z ≤
    P.paretoFrontier 0 1 ((z - y) / (z - x) * x + (1 - (z - y) / (z - x)) * z) at h
  rw [hy] at h
  have h2 := mul_le_mul_of_nonneg_left h hzx.le
  have e : (z - x) * ((z - y) / (z - x) * P.paretoFrontier 0 1 x +
      (1 - (z - y) / (z - x)) * P.paretoFrontier 0 1 z) =
      (z - y) * P.paretoFrontier 0 1 x + (y - x) * P.paretoFrontier 0 1 z := by
    field_simp
    ring
  linarith

/-- An efficient agreement lies on the frontier `v₂ = f(v₁)`. -/
theorem normU_one_eq_frontier {x : X} (hx : P.IsStronglyEfficient x) :
    P.normU 1 x = P.paretoFrontier 0 1 (P.normU 0 x) :=
  (P.paretoFrontier_of_efficient (show (1 : Fin 2) ≠ 0 by decide) hx).symm

/-- Two roots `a < a'` of `f(a) = (1 − α) f((1 − α) a)` are impossible (concavity of the
frontier `f`). -/
theorem frontier_root_lt_false {lam a a' : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha0 : 0 ≤ a)
    (haa : a < a') (ha' : a' ≤ P.normB 0)
    (hr : P.paretoFrontier 0 1 a = lam * P.paretoFrontier 0 1 (lam * a))
    (hr' : P.paretoFrontier 0 1 a' = lam * P.paretoFrontier 0 1 (lam * a')) : False := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hapos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · subst h
      simp only [mul_zero] at hr
      have := P.frontier_zero_pos
      nlinarith
  have hla : lam * a < a := by nlinarith
  have hlaa : lam * a < lam * a' := by nlinarith
  have hla' : lam * a' < a' := by nlinarith
  have hFF : P.paretoFrontier 0 1 (lam * a') < P.paretoFrontier 0 1 (lam * a) :=
    P.paretoFrontier_strictAnti h10 (by positivity) hlaa (hla'.le.trans ha')
  have hF0 : 0 ≤ P.paretoFrontier 0 1 (lam * a') := P.paretoFrontier_nonneg 0 1 (hla'.le.trans ha')
  have h1 := P.frontier_three hla haa ha'
  have h2 := P.frontier_three hlaa hla' ha'
  rw [hr, hr'] at h1
  rw [hr'] at h2
  set F := P.paretoFrontier 0 1 (lam * a)
  set F' := P.paretoFrontier 0 1 (lam * a')
  have h1' : (a' - a) * F - a * lam * (F - F') ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hl1) hc]
  have h2' : a' * (F - F') - lam * (a' - a) * F' ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hl1) hc]
  have e3 := mul_le_mul_of_nonneg_left (sub_nonpos.1 h1') (by linarith : (0 : ℝ) ≤ a')
  have e4 := mul_le_mul_of_nonneg_left (sub_nonpos.1 h2') (by positivity : (0 : ℝ) ≤ a * lam)
  have hl2 : lam * lam ≤ 1 := by nlinarith
  nlinarith [mul_pos hapos (sub_pos.2 hFF), mul_nonneg hapos.le hF0,
    mul_pos (sub_pos.2 haa) (sub_pos.2 hFF)]

/-- `f(a) = (1 − α) f((1 − α) a)` has at most one root in `[0, v₁(B₁)]`. -/
theorem frontier_root_unique {lam a a' : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (ha0 : 0 ≤ a)
    (ha : a ≤ P.normB 0) (ha0' : 0 ≤ a') (ha' : a' ≤ P.normB 0)
    (hr : P.paretoFrontier 0 1 a = lam * P.paretoFrontier 0 1 (lam * a))
    (hr' : P.paretoFrontier 0 1 a' = lam * P.paretoFrontier 0 1 (lam * a')) : a = a' := by
  rcases lt_trichotomy a a' with h | h | h
  · exact (P.frontier_root_lt_false hl0 hl1 ha0 h ha' hr hr').elim
  · exact h
  · exact (P.frontier_root_lt_false hl0 hl1 ha0' h ha hr' hr).elim

/-- Existence of the pair: a pair of strongly efficient agreements satisfying (130.1). -/
theorem exists_bkPair (α : BargainingGames.BkProb) :
    ∃ p : X × X, BargainingGames.BkEq130 α P.gain p.1 p.2 ∧ P.IsStronglyEfficient p.1 ∧
      P.IsStronglyEfficient p.2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  set lam : ℝ := 1 - α with hlam
  have hl0 : 0 < lam := by linarith [α.lt_one]
  have hl1 : lam < 1 := by linarith [α.pos]
  set f := P.paretoFrontier 0 1 with hf
  set β := P.normB 0 with hβ
  have hβ1 : 1 ≤ β := P.one_le_normB 0
  have hmaps : Set.MapsTo (fun s => lam * s) (Set.Icc 0 β) (Set.Icc 0 β) := fun s hs =>
    ⟨by have := hs.1; positivity, by nlinarith [hs.1, hs.2]⟩
  have hfc : ContinuousOn f (Set.Icc 0 β) := P.continuousOn_paretoFrontier h10
  have hgc : ContinuousOn (fun s => f s - lam * f (lam * s)) (Set.Icc 0 β) :=
    hfc.sub (continuousOn_const.mul (hfc.comp (continuousOn_const.mul continuousOn_id) hmaps))
  have hg0 : 0 ≤ f 0 - lam * f (lam * 0) := by
    rw [mul_zero]
    nlinarith [P.frontier_zero_pos]
  have hgβ : f β - lam * f (lam * β) ≤ 0 := by
    have h1 : f β = 0 := P.paretoFrontier_normB h10
    have h2 : 0 ≤ f (lam * β) := P.paretoFrontier_nonneg 0 1 (by nlinarith)
    rw [h1]
    nlinarith
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ β) hgc ⟨hgβ, hg0⟩
  simp only at hgs
  have hls0 : 0 ≤ lam * s := by have := hs.1; positivity
  have hls : lam * s ≤ β := hmaps hs |>.2
  obtain ⟨x, hx0, hx1⟩ := P.paretoFrontier_attained h10 hs.1 hs.2
  obtain ⟨y, hy0, hy1⟩ := P.paretoFrontier_attained h10 hls0 hls
  refine ⟨(x, y), (P.bkEq130_iff_normU α x y).2 ⟨?_, ?_⟩,
    P.efficient_of_paretoFrontier h10 hs.1 hs.2 hx0 hx1,
    P.efficient_of_paretoFrontier h10 hls0 hls hy0 hy1⟩
  · rw [hy0, hx0]
  · rw [hx1, hy1]
    linarith

/-- Uniqueness of the pair. -/
theorem bkPair_unique (α : BargainingGames.BkProb) {x y x' y' : X}
    (h : BargainingGames.BkEq130 α P.gain x y) (hx : P.IsStronglyEfficient x)
    (hy : P.IsStronglyEfficient y) (h' : BargainingGames.BkEq130 α P.gain x' y')
    (hx' : P.IsStronglyEfficient x') (hy' : P.IsStronglyEfficient y') : x' = x ∧ y' = y := by
  have hl0 : 0 < 1 - (α : ℝ) := by linarith [α.lt_one]
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  rw [P.bkEq130_iff_normU] at h h'
  have rx := P.normU_one_eq_frontier hx
  have ry := P.normU_one_eq_frontier hy
  have rx' := P.normU_one_eq_frontier hx'
  have ry' := P.normU_one_eq_frontier hy'
  rw [h.1] at ry
  rw [h'.1] at ry'
  have hr : P.paretoFrontier 0 1 (P.normU 0 x) =
      (1 - (α : ℝ)) * P.paretoFrontier 0 1 ((1 - (α : ℝ)) * P.normU 0 x) := by
    rw [← rx, ← ry, h.2]
  have hr' : P.paretoFrontier 0 1 (P.normU 0 x') =
      (1 - (α : ℝ)) * P.paretoFrontier 0 1 ((1 - (α : ℝ)) * P.normU 0 x') := by
    rw [← rx', ← ry', h'.2]
  have ha := P.frontier_root_unique hl0 hl1 (P.normU_nonneg 0 x) (P.normU_le_normB 0 x)
    (P.normU_nonneg 0 x') (P.normU_le_normB 0 x') hr hr'
  have e0x : P.normU 0 x = P.normU 0 x' := ha
  have e1x : P.normU 1 x = P.normU 1 x' := by rw [rx, rx', ha]
  have e0y : P.normU 0 y = P.normU 0 y' := by rw [h.1, h'.1, ha]
  have e1y : P.normU 1 y = P.normU 1 y' := by rw [ry, ry', ha]
  refine ⟨P.nonredundant x x' fun i => ?_, P.nonredundant y y' fun i => ?_⟩
  · fin_cases i
    · exact (P.normU_eq_iff 0 x x').1 e0x
    · exact (P.normU_eq_iff 1 x x').1 e1x
  · fin_cases i
    · exact (P.normU_eq_iff 0 y y').1 e0y
    · exact (P.normU_eq_iff 1 y y').1 e1y

/-- The pair `(x*(α), y*(α))` (O&R, p. 310). -/
noncomputable def bkPair (α : BargainingGames.BkProb) : X × X :=
  (P.exists_bkPair α).choose

theorem bkPair_spec (α : BargainingGames.BkProb) :
    BargainingGames.BkEq130 α P.gain (P.bkPair α).1 (P.bkPair α).2 ∧
      P.IsStronglyEfficient (P.bkPair α).1 ∧ P.IsStronglyEfficient (P.bkPair α).2 :=
  (P.exists_bkPair α).choose_spec

/-- Project 06's hypothesis `hA4` of Exercise 130.2 holds: exactly one pair of (weakly)
efficient agreements satisfies (130.1). -/
theorem bkHyp_unique_pair (α : BargainingGames.BkProb) :
    ∃! p : X × X, BargainingGames.BkEq130 α P.gain p.1 p.2 ∧
      BargainingGames.BkEfficient P.gain p.1 ∧ BargainingGames.BkEfficient P.gain p.2 := by
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  refine ⟨P.bkPair α, ⟨h, (P.bkEfficient_gain_iff _).2 hx, (P.bkEfficient_gain_iff _).2 hy⟩,
    fun p ⟨hp, hpx, hpy⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := P.bkPair_unique α h hx hy hp ((P.bkEfficient_gain_iff _).1 hpx)
    ((P.bkEfficient_gain_iff _).1 hpy)
  exact Prod.ext e1 e2

end BargainingProblem

/-- **Claim** (O&R, §15.4, p. 310). For a bargaining problem and `α ∈ (0, 1)` there is exactly
one pair `(x*(α), y*(α))` of Pareto efficient agreements with `(1 − α) · x*(α) ∼₁ y*(α)` and
`(1 − α) · y*(α) ∼₂ x*(α)` (the book's "the pair"; not checked in the book, gap E8). -/
theorem claim_15_4_b [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) :
    ∃! p : X × X, P.Indiff 0 (P.pD (BargainingProblem.contProb α) p.1) (sure p.2) ∧
      P.Indiff 1 (P.pD (BargainingProblem.contProb α) p.2) (sure p.1) ∧
      P.IsStronglyEfficient p.1 ∧ P.IsStronglyEfficient p.2 := by
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  refine ⟨P.bkPair α, ⟨(P.bkEq130_iff_indiff α _ _).1 h |>.1,
    (P.bkEq130_iff_indiff α _ _).1 h |>.2, hx, hy⟩, fun p ⟨h0, h1, hpx, hpy⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := P.bkPair_unique α h hx hy ((P.bkEq130_iff_indiff α _ _).2 ⟨h0, h1⟩) hpx hpy
  exact Prod.ext e1 e2


/-! ### The ordering of the pair and the Nash solution (claim 15.4 c) -/

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The ordering step of the proof of Proposition 310.3 (Figure 311.1), in normalised
utilities: if `x` is efficient, `vᵢ(y) = λ vᵢ(x)` and `vⱼ(x) = λ vⱼ(y)` with `λ ∈ (0, 1)`, then
`vᵢ(x) ≥ 1 = vᵢ(z*)`. -/
theorem one_le_normU_of_pair {i j : Fin 2} (hji : j ≠ i) {lam : ℝ} (hl0 : 0 < lam)
    (hl1 : lam < 1) {x y : X} (hy : P.normU i y = lam * P.normU i x)
    (hx1 : P.normU j x = lam * P.normU j y) (hx : P.IsStronglyEfficient x) :
    1 ≤ P.normU i x := by
  by_contra hlt
  push Not at hlt
  rw [P.isStronglyEfficient_iff_normU hji] at hx
  have hsum := P.normU_sum_le hji x
  have ha0 := P.normU_nonneg i x
  have hb0 := P.normU_nonneg j y
  by_cases hb : P.normU j y < 1
  · apply hx
    refine ⟨P.nashSolution, ?_, ?_, Or.inl ?_⟩ <;> rw [P.normU_nash]
    · exact hlt.le
    · rw [hx1]
      nlinarith
    · exact hlt
  · push Not at hb
    have hla : lam * P.normU i x < 1 := by nlinarith
    have hθ0 : 0 ≤ (1 - P.normU i x) / (1 - lam * P.normU i x) :=
      div_nonneg (by linarith) (by linarith)
    have hθ1 : (1 - P.normU i x) / (1 - lam * P.normU i x) ≤ 1 :=
      (div_le_one (by linarith)).2 (by nlinarith)
    obtain ⟨w, hw⟩ := P.normU_convex y P.nashSolution ⟨_, hθ0, hθ1⟩
    have hwi := hw i
    have hwj := hw j
    rw [P.normU_nash] at hwi hwj
    change P.normU i w = (1 - P.normU i x) / (1 - lam * P.normU i x) * P.normU i y +
      (1 - (1 - P.normU i x) / (1 - lam * P.normU i x)) * 1 at hwi
    change P.normU j w = (1 - P.normU i x) / (1 - lam * P.normU i x) * P.normU j y +
      (1 - (1 - P.normU i x) / (1 - lam * P.normU i x)) * 1 at hwj
    rw [hy] at hwi
    rw [hx1] at hx hsum
    set a := P.normU i x
    set b' := P.normU j y
    set θ := (1 - a) / (1 - lam * a)
    have hθ : θ * (1 - lam * a) = 1 - a := div_mul_cancel₀ _ (by linarith)
    have hwi' : P.normU i w = a := by
      rw [hwi]
      linear_combination -hθ
    have key : 0 < b' * (1 - a - lam * a) + a := by
      nlinarith [mul_le_mul_of_nonneg_left (show lam * b' ≤ 2 - a by linarith) ha0,
        mul_nonneg (sub_nonneg.2 hlt.le) (sub_nonneg.2 hb),
        mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]
    have e : (1 - lam * a) * (P.normU j w - lam * b') =
        (1 - lam) * (b' * (1 - a - lam * a) + a) := by
      rw [hwj]
      linear_combination (b' - 1) * hθ
    have hpos : 0 < (1 - lam * a) * (P.normU j w - lam * b') := by
      rw [e]
      exact mul_pos (sub_pos.2 hl1) key
    have hwj' : lam * b' < P.normU j w := by
      have := (pos_iff_pos_of_mul_pos hpos).1 (by linarith)
      linarith
    exact hx ⟨w, hwi'.ge, hwj'.le, Or.inr hwj'⟩

/-- The utilities of the pair are squeezed around those of `z*`: `1 ≤ v₁(x*(α))`,
`(1 − α) v₁(x*(α)) ≤ 1`, `1 ≤ v₂(y*(α))`, `(1 − α) v₂(y*(α)) ≤ 1` (normalised utilities,
`vᵢ(z*) = 1`). -/
theorem bkPair_bounds (α : BargainingGames.BkProb) {x y : X}
    (h : BargainingGames.BkEq130 α P.gain x y) (hx : P.IsStronglyEfficient x)
    (hy : P.IsStronglyEfficient y) :
    1 ≤ P.normU 0 x ∧ (1 - (α : ℝ)) * P.normU 0 x ≤ 1 ∧ 1 ≤ P.normU 1 y ∧
      (1 - (α : ℝ)) * P.normU 1 y ≤ 1 := by
  have hl0 : 0 < 1 - (α : ℝ) := by linarith [α.lt_one]
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  rw [P.bkEq130_iff_normU] at h
  have h1 := P.one_le_normU_of_pair (show (1 : Fin 2) ≠ 0 by decide) hl0 hl1 h.1 h.2 hx
  have h2 := P.one_le_normU_of_pair (show (0 : Fin 2) ≠ 1 by decide) hl0 hl1 h.2 h.1 hy
  have hz := P.nashSolution_isStronglyEfficient
  rw [P.isStronglyEfficient_iff_normU (show (1 : Fin 2) ≠ 0 by decide), P.normU_nash,
    P.normU_nash] at hz
  refine ⟨h1, ?_, h2, ?_⟩
  · by_contra hc
    push Not at hc
    exact hz ⟨y, by rw [h.1]; exact hc.le, h2, Or.inl (by rw [h.1]; exact hc)⟩
  · by_contra hc
    push Not at hc
    exact hz ⟨x, h1, by rw [h.2]; exact hc.le, Or.inr (by rw [h.2]; exact hc)⟩

/-- The normalised utilities of the pair lie between `1 − α` and `1 / (1 − α)`. -/
theorem bkPair_normU_mem (α : BargainingGames.BkProb) (i : Fin 2) :
    (1 - (α : ℝ) ≤ P.normU i (P.bkPair α).1 ∧ P.normU i (P.bkPair α).1 ≤ (1 - (α : ℝ))⁻¹) ∧
      (1 - (α : ℝ) ≤ P.normU i (P.bkPair α).2 ∧ P.normU i (P.bkPair α).2 ≤ (1 - (α : ℝ))⁻¹) := by
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  obtain ⟨b1, b2, b3, b4⟩ := P.bkPair_bounds α h hx hy
  have hn := (P.bkEq130_iff_normU α _ _).1 h
  have hl0 : 0 < 1 - (α : ℝ) := by linarith [α.lt_one]
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  have hle : ∀ v : ℝ, (1 - (α : ℝ)) * v ≤ 1 → v ≤ (1 - (α : ℝ))⁻¹ := fun v hv => by
    rw [inv_eq_one_div, le_div_iff₀ hl0]
    linarith
  have hinv : 1 ≤ (1 - (α : ℝ))⁻¹ := hle 1 (by linarith)
  fin_cases i
  · refine ⟨⟨by change 1 - (α : ℝ) ≤ P.normU 0 (P.bkPair α).1; linarith, hle _ b2⟩, ⟨?_, ?_⟩⟩
    · change 1 - (α : ℝ) ≤ P.normU 0 (P.bkPair α).2
      rw [hn.1]
      nlinarith
    · change P.normU 0 (P.bkPair α).2 ≤ (1 - (α : ℝ))⁻¹
      rw [hn.1]
      linarith
  · refine ⟨⟨?_, ?_⟩, ⟨by change 1 - (α : ℝ) ≤ P.normU 1 (P.bkPair α).2; linarith,
      hle _ b4⟩⟩
    · change 1 - (α : ℝ) ≤ P.normU 1 (P.bkPair α).1
      rw [hn.2]
      nlinarith
    · change P.normU 1 (P.bkPair α).1 ≤ (1 - (α : ℝ))⁻¹
      rw [hn.2]
      linarith

end BargainingProblem

/-- **Claim** (O&R, §15.4, pp. 310–311, proof of Proposition 310.3 and Figure 311.1). For
`α ∈ (0, 1)` a pair `(x*(α), y*(α))` of efficient agreements satisfying (130.1) has
`u₁(x*(α)) u₂(x*(α)) = u₁(y*(α)) u₂(y*(α))` (gains over `D`, i.e. `uᵢ(D) = 0`),
`x*(α) ≻₁ y*(α)`, and `x*(α) ≿₁ z* ≿₁ y*(α)` with `z*` the Nash solution. The ordering, which the
book reads off Figure 311.1, is proved from convexity (`one_le_normU_of_pair`). (Book error E4:
the book claims `x*(α) ≻₁ y*(α)` for `α ∈ [0, 1)`; see `claim_15_4_c_printed_false`.) -/
theorem claim_15_4_c [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) {x y : X} (h : BargainingGames.BkEq130 α P.gain x y)
    (hx : P.IsStronglyEfficient x) (hy : P.IsStronglyEfficient y) :
    P.nashProduct x = P.nashProduct y ∧ P.Strict 0 (sure x) (sure y) ∧
      P.Pref 0 (sure x) (sure P.nashSolution) ∧ P.Pref 0 (sure P.nashSolution) (sure y) := by
  obtain ⟨b1, b2, -, -⟩ := P.bkPair_bounds α h hx hy
  have hn := (P.bkEq130_iff_normU α x y).1 h
  have hl1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BargainingProblem.nashProduct
    rw [h.1, h.2]
    ring
  · rw [BargainingProblem.strict_iff, eu_sure, eu_sure]
    have hlt : P.normU 0 y < P.normU 0 x := by
      rw [hn.1]
      nlinarith
    exact lt_of_not_ge fun hc => absurd ((P.normU_le_iff 0 x y).2 hc) (not_le.2 hlt)
  · rw [BargainingProblem.pref_iff, eu_sure, eu_sure, ← P.normU_le_iff, P.normU_nash]
    exact b1
  · rw [BargainingProblem.pref_iff, eu_sure, eu_sure, ← P.normU_le_iff, P.normU_nash, hn.1]
    exact b2

/-- **Claim 15.4 c as printed is false at `α = 0`** (book error E4, O&R p. 310: "for all
`α ∈ [0, 1)`"). With `α = 0` the conditions `(1 − α) · x ∼₁ y`, `(1 − α) · y ∼₂ x` on efficient
agreements hold for `x = y = z*`, and `x ≻₁ y` fails. -/
theorem claim_15_4_c_printed_false [TopologicalSpace X] (P : BargainingProblem X) :
    ¬ ∀ α ∈ Set.Ico (0 : ℝ) 1, ∀ x y : X, P.IsStronglyEfficient x → P.IsStronglyEfficient y →
      P.gain 0 y = (1 - α) * P.gain 0 x → P.gain 1 x = (1 - α) * P.gain 1 y →
      P.Strict 0 (sure x) (sure y) := by
  intro h
  have hs := h 0 ⟨le_rfl, zero_lt_one⟩ P.nashSolution P.nashSolution
    P.nashSolution_isStronglyEfficient P.nashSolution_isStronglyEfficient (by ring) (by ring)
  exact hs.2 hs.1

/-! ### Claim 15.4 a: the subgame perfect equilibria (via Exercise 130.2) -/

/-- **Claim** (O&R, §15.4, p. 310). For a bargaining problem and `α ∈ (0, 1)` the bargaining
game of alternating offers with breakdown probability `α` (project 06, utilities `uᵢ − uᵢ(D)`)
has a subgame perfect equilibrium, and in every subgame perfect equilibrium, after any rounds
`xs` of rejected proposals, the proposer proposes `x*(α)` or `y*(α)` (the pair of
`claim_15_4_b`, by the parity of the period) and the responder accepts it, accepts every
proposal he strictly prefers and rejects every proposal he finds strictly worse. This is
project 06's Exercise 130.2, whose hypotheses ("assumptions analogous to A1–A4", unchecked in
the book, gap E8) hold by `bkHyp`, `bkHyp_unique_pair`, `preconnectedSpace`, `nontrivial`. -/
theorem claim_15_4_a [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) :
    BargainingGames.BkIsSPE α P.gain (BargainingGames.bkRubProfile α P.gain P.bkHyp.cont
        P.bkHyp.nonneg (P.bkPair α).1 (P.bkPair α).2) ∧
    ∀ s : BargainingGames.BkProfile X, BargainingGames.BkIsSPE α P.gain s → ∀ xs : List X,
      (s (BargainingGames.proposerAt xs.length) ⟨BargainingGames.brounds xs,
          BargainingGames.isNonterminal_brounds xs (P.bkPair α).1,
          BargainingGames.bkPlayer_brounds xs⟩).1 =
        Sum.inl (Sum.inl (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2
          xs.length)) ∧
      (s (BargainingGames.responderAt xs.length) ⟨BargainingGames.brounds xs ++
          [Sum.inl (Sum.inl (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2
            xs.length))],
          BargainingGames.isNonterminal_bpropose xs _, BargainingGames.bkPlayer_propose xs _⟩).1 =
        Sum.inl (Sum.inr true) ∧
      (∀ y, P.gain (BargainingGames.responderAt xs.length)
            (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2 xs.length) <
          P.gain (BargainingGames.responderAt xs.length) y →
        (s (BargainingGames.responderAt xs.length) ⟨BargainingGames.brounds xs ++
          [Sum.inl (Sum.inl y)], BargainingGames.isNonterminal_bpropose xs y,
          BargainingGames.bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr true)) ∧
      (∀ y, P.gain (BargainingGames.responderAt xs.length) y <
          P.gain (BargainingGames.responderAt xs.length)
            (BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2 xs.length) →
        (s (BargainingGames.responderAt xs.length) ⟨BargainingGames.brounds xs ++
          [Sum.inl (Sum.inl y)], BargainingGames.isNonterminal_bpropose xs y,
          BargainingGames.bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr false)) := by
  have := P.nontrivial
  have := P.preconnectedSpace
  obtain ⟨h, hx, hy⟩ := P.bkPair_spec α
  exact BargainingGames.exercise_130_2 α P.bkHyp (P.bkHyp_unique_pair α)
    ⟨h, (P.bkEfficient_gain_iff _).2 hx, (P.bkEfficient_gain_iff _).2 hy⟩

/-- **Claim 15.4 a at the start of the game** (O&R, p. 310): the game has a subgame perfect
equilibrium, and in every one player 1 proposes `x*(α)` at the start and player 2 accepts, so
the outcome is the agreement `x*(α)` reached immediately. -/
theorem claim_15_4_a_start [TopologicalSpace X] (P : BargainingProblem X)
    (α : BargainingGames.BkProb) :
    (∃ s, BargainingGames.BkIsSPE α P.gain s) ∧
    ∀ s : BargainingGames.BkProfile X, BargainingGames.BkIsSPE α P.gain s →
      (s (BargainingGames.proposerAt 0) ⟨BargainingGames.brounds [],
          BargainingGames.isNonterminal_brounds [] (P.bkPair α).1,
          BargainingGames.bkPlayer_brounds []⟩).1 = Sum.inl (Sum.inl (P.bkPair α).1) ∧
      (s (BargainingGames.responderAt 0) ⟨BargainingGames.brounds [] ++
          [Sum.inl (Sum.inl (P.bkPair α).1)],
          BargainingGames.isNonterminal_bpropose [] _, BargainingGames.bkPlayer_propose [] _⟩).1 =
        Sum.inl (Sum.inr true) := by
  obtain ⟨hex, hall⟩ := claim_15_4_a P α
  refine ⟨⟨_, hex⟩, fun s hs => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hall s hs []
  have e : BargainingGames.eqProposal (P.bkPair α).1 (P.bkPair α).2 ([] : List X).length =
      (P.bkPair α).1 := by
    simp [BargainingGames.eqProposal]
  rw [e] at h1
  exact ⟨h1, h2⟩

/-! ### Proposition 310.3: the limit `α → 0` -/

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- A family of agreements whose normalised utilities are squeezed between `1 − α` and
`1 / (1 − α)` converges to the Nash solution as `α → 0`. Book gap E9: the passage from the
utilities to the agreements uses that the utility map is a homeomorphism onto `U`
(`isClosedEmbedding_uvec`). -/
theorem tendsto_nash_of_normU (f : BargainingGames.BkProb → X)
    (hf : ∀ (α : BargainingGames.BkProb) i,
      1 - (α : ℝ) ≤ P.normU i (f α) ∧ P.normU i (f α) ≤ (1 - (α : ℝ))⁻¹) :
    Filter.Tendsto f (Filter.comap Subtype.val (nhds 0)) (nhds P.nashSolution) := by
  have hv : Filter.Tendsto (fun α : BargainingGames.BkProb => (α : ℝ))
      (Filter.comap Subtype.val (nhds 0)) (nhds 0) := Filter.tendsto_comap
  have hl : Filter.Tendsto (fun α : BargainingGames.BkProb => 1 - (α : ℝ))
      (Filter.comap Subtype.val (nhds 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  have hinv : Filter.Tendsto (fun α : BargainingGames.BkProb => (1 - (α : ℝ))⁻¹)
      (Filter.comap Subtype.val (nhds 0)) (nhds 1) := by
    simpa using hl.inv₀ one_ne_zero
  rw [P.isClosedEmbedding_uvec.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  have hn : Filter.Tendsto (fun α => P.normU i (f α)) (Filter.comap Subtype.val (nhds 0))
      (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl hinv (fun α => (hf α i).1) fun α => (hf α i).2
  have e : ∀ x, P.uvec x i = P.normU i x * P.gain i P.nashSolution + P.u i P.D := fun x => by
    rw [← P.gain_eq_normU_mul, gain]
    simp [uvec]
  have h := (hn.mul_const (P.gain i P.nashSolution)).add_const (P.u i P.D)
  rw [one_mul] at h
  simp only [Function.comp_apply, e, P.normU_nash, one_mul]
  exact h

end BargainingProblem

/-- The limit `α → 0` within `(0, 1)` is a proper filter, so Proposition 310.3 is not vacuous. -/
theorem bkProb_comap_neBot :
    (Filter.comap (Subtype.val : BargainingGames.BkProb → ℝ) (nhds 0)).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have h0 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have h1 : min (ε / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨⟨min (ε / 2) (1 / 2), h0, h1⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- **Proposition 310.3** (O&R, p. 310). For a bargaining problem, the agreements `x*(α)` and
`y*(α)` proposed in the subgame perfect equilibria of the game with breakdown probability
`α ∈ (0, 1)` (`claim_15_4_a`) both converge to the Nash solution `z*` as `α → 0`. Book error
E4 ("`α ∈ [0, 1)`") is corrected to `α ∈ (0, 1)` (`claim_15_4_c_printed_false`); book gap E9
(convergence of agreements from convergence of utilities) is supplied by the homeomorphism of
`X` onto `U` (`BargainingProblem.tendsto_nash_of_normU`). -/
theorem proposition_310_3 [TopologicalSpace X] (P : BargainingProblem X) :
    Filter.Tendsto (fun α => (P.bkPair α).1) (Filter.comap Subtype.val (nhds 0))
        (nhds P.nashSolution) ∧
      Filter.Tendsto (fun α => (P.bkPair α).2) (Filter.comap Subtype.val (nhds 0))
        (nhds P.nashSolution) :=
  ⟨P.tendsto_nash_of_normU _ fun (α : BargainingGames.BkProb) i => (P.bkPair_normU_mem α i).1,
    P.tendsto_nash_of_normU _ fun (α : BargainingGames.BkProb) i => (P.bkPair_normU_mem α i).2⟩

/-- **Claim** (O&R, §15.5, p. 311). The bargaining game with breakdown probability `α`
approximately SPE-implements the Nash solution: for every neighbourhood `N` of the Nash solution
`z*` there is `α₀ > 0` such that for every `α ∈ (0, α₀)`, in every subgame perfect equilibrium
player 1 proposes at the start an agreement in `N` and player 2 accepts it. -/
theorem claim_15_5_a [TopologicalSpace X] (P : BargainingProblem X) {N : Set X}
    (hN : N ∈ nhds P.nashSolution) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : BargainingGames.BkProb, (α : ℝ) < α₀ →
      (∃ s, BargainingGames.BkIsSPE α P.gain s) ∧
      ∀ s : BargainingGames.BkProfile X, BargainingGames.BkIsSPE α P.gain s →
        ∃ x ∈ N, (s (BargainingGames.proposerAt 0) ⟨BargainingGames.brounds [],
            BargainingGames.isNonterminal_brounds [] x,
            BargainingGames.bkPlayer_brounds []⟩).1 = Sum.inl (Sum.inl x) ∧
          (s (BargainingGames.responderAt 0) ⟨BargainingGames.brounds [] ++
            [Sum.inl (Sum.inl x)], BargainingGames.isNonterminal_bpropose [] _,
            BargainingGames.bkPlayer_propose [] _⟩).1 = Sum.inl (Sum.inr true) := by
  have h := (proposition_310_3 P).1 hN
  rw [Filter.mem_map, Filter.mem_comap] at h
  obtain ⟨t, ht, hsub⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ε, hε, fun α hα => ⟨(claim_15_4_a_start P α).1, fun s hs => ?_⟩⟩
  have hmem : (P.bkPair α).1 ∈ N := by
    apply hsub
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos α.2.1]
    exact hα
  exact ⟨_, hmem, (claim_15_4_a_start P α).2 s hs⟩

end OR.NashSolution

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# An exact implementation of the Nash solution (O&R, §15.5, pp. 311–312)

Howard's game form: player 1 chooses `y ∈ X`; player 2 chooses `x ∈ X` and `p ∈ [0, 1]`; with
probability `1 − p` the game ends with the outcome `D`, with probability `p` it continues; player
1 chooses either `x` or the lottery `p · y`. We use the reading in which the chance move comes
before player 1's last choice (book point E12), so the outcome lotteries are `p · x` and
`p · (p · y) = p² · y`.

**Relation to project 09.** Project 09's extensive game forms (`OR.Implementation.ExtGameForm`)
have perfect information without chance moves and deterministic consequences. The chance move of
Howard's game is folded into the consequences: the consequences are the lotteries `q · z`
(`q · z ⊕ (1 − q) · D`), written as pairs `(q, z)` and put in canonical form by `lotCanon`
(`(1, D)` for the sure outcome `D`; two canonical pairs are equal iff they are the same lottery,
`lotCanon_eq_iff`), and player 1 makes his last choice at the history `(y, (x, p))` itself. The
folding changes no outcome: when `p > 0` player 1's comparison of `x` and `p · y` after the
chance move is his comparison of `p · x` and `p² · y`, and when `p = 0` both choices give `D`.
The game form is `howardForm D` (on the tree `howardTree X`); the preference profiles are those
of bargaining problems with disagreement outcome `D` (`howardProfiles`, preferences by expected
utility, `howardPrefs`); the Nash solution is the choice rule `nashRule D` (condition (301.3)
stated in the consequences' preferences), equal to `{x*}` on every such profile
(`nashRule_howardPrefs`).

* **Exercise 312.2** (`exercise_312_2`): if `x*` is the Nash solution, the game has a subgame
  perfect equilibrium and every subgame perfect equilibrium has outcome `x*`. The backward
  induction over the continuum of actions is done directly: one deviation property (project 05)
  gives the three stage conditions (`howard_isSPE_iff`); the continuation after any `y` gives
  player 1 at most his utility at `x*`, with equality only if the outcome is `x*`
  (`howard_continuation`), and after `y = x*` exactly that (`howard_continuation_nash`).
* **Proposition 312.1** (`proposition_312_1`): Howard's game form SPE-implements the Nash
  solution, in project 09's sense (`OR.Implementation.ExtSImplements` with the solution concept
  `OR.Implementation.spe`), on all profiles for which `⟨X, D, ≿₁, ≿₂⟩` is a bargaining problem.
* **Point E12**: under the other reading (the chance move only inside the lottery `p · y`, so the
  outcomes are `x` and `p · y`), the implementation fails: player 2 can offer `(B₂, 0)`, leaving
  player 1 indifferent between `B₂` and `D`, and there is a subgame perfect equilibrium with
  outcome `B₂ ≠ x*` (`howardAlt_spe_outcome`, `howardAlt_not_implements`).
-/

namespace OR.NashSolution

universe u v

variable {X : Type u}

/-! ### Lotteries `q · z` as consequences -/

open Classical in
/-- The canonical pair for the lottery `q · z = q · z ⊕ (1 − q) · D`: `(1, D)` when the lottery
is `D` for sure (`q = 0` or `z = D`), `(q, z)` otherwise. -/
noncomputable def lotCanon (D : X) (q : unitInterval) (z : X) : unitInterval × X :=
  if (q : ℝ) = 0 ∨ z = D then (1, D) else (q, z)

/-- The probability that the lottery `q · z` gives the prize `w`. -/
noncomputable def lotProb (D : X) (c : unitInterval × X) (w : X) : ℝ := by
  classical
  exact (if w = c.2 then (c.1 : ℝ) else 0) + (if w = D then 1 - (c.1 : ℝ) else 0)

/-- Canonical pairs are equal exactly when they describe the same lottery. -/
theorem lotCanon_eq_iff (D : X) (q q' : unitInterval) (z z' : X) :
    lotCanon D q z = lotCanon D q' z' ↔ lotProb D (q, z) = lotProb D (q', z') := by
  classical
  have key : ∀ (q : unitInterval) (z : X), lotProb D (lotCanon D q z) = lotProb D (q, z) := by
    intro q z
    funext w
    unfold lotCanon lotProb
    by_cases h : (q : ℝ) = 0 ∨ z = D
    · simp only [h, ↓reduceIte, Set.Icc.coe_one, sub_self]
      rcases h with h | rfl
      · by_cases hw : w = z <;> by_cases hwD : w = D <;> simp [hw, hwD, h]
      · by_cases hw : w = z <;> simp [hw]
    · simp only [h, ↓reduceIte]
  constructor
  · intro h
    rw [← key q z, ← key q' z', h]
  · intro h
    rw [← key q z, ← key q' z'] at h
    unfold lotCanon at h ⊢
    by_cases h1 : (q : ℝ) = 0 ∨ z = D <;> by_cases h2 : (q' : ℝ) = 0 ∨ z' = D
    · simp only [h1, h2, ↓reduceIte]
    · exfalso
      simp only [h1, h2, ↓reduceIte] at h
      push Not at h2
      have hz := congrFun h z'
      have e1 : lotProb D (1, D) z' = 0 := by simp [lotProb, h2.2]
      have e2 : lotProb D (q', z') z' = q' := by simp [lotProb, h2.2]
      exact h2.1 (by linarith)
    · exfalso
      simp only [h1, h2, ↓reduceIte] at h
      push Not at h1
      have hz := congrFun h z
      have e1 : lotProb D (1, D) z = 0 := by simp [lotProb, h1.2]
      have e2 : lotProb D (q, z) z = q := by simp [lotProb, h1.2]
      exact h1.1 (by linarith)
    · simp only [h1, h2, ↓reduceIte] at h ⊢
      push Not at h1 h2
      have hz := congrFun h z
      simp only [lotProb, ↓reduceIte, h1.2, add_zero] at hz
      by_cases hzz : z = z'
      · subst hzz
        simp only [↓reduceIte] at hz
        exact Prod.ext (Subtype.ext hz) rfl
      · simp only [hzz, ↓reduceIte] at hz
        exact absurd hz h1.1

theorem lotCanon_one (D x : X) (hx : x ≠ D) : lotCanon D 1 x = (1, x) := by
  simp [lotCanon, hx]

/-- The expected utility of the lottery `q · z` under player `i`'s preferences in `P`. -/
noncomputable def lotEU [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2)
    (c : unitInterval × X) : ℝ :=
  (P.pD c.1 c.2).eu (P.u i)

theorem lotEU_eq [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2)
    (c : unitInterval × X) : lotEU P i c = c.1 * P.gain i c.2 + P.u i P.D := by
  simp only [lotEU, BargainingProblem.eu_pD, BargainingProblem.gain]
  ring

theorem lotEU_canon [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2) (q : unitInterval)
    (z : X) : lotEU P i (lotCanon P.D q z) = lotEU P i (q, z) := by
  classical
  rw [lotEU_eq, lotEU_eq]
  unfold lotCanon
  by_cases h : (q : ℝ) = 0 ∨ z = P.D
  · simp only [h, ↓reduceIte, Set.Icc.coe_one, one_mul]
    rcases h with h | rfl
    · simp [h, BargainingProblem.gain]
    · simp [BargainingProblem.gain]
  · simp only [h, ↓reduceIte]

/-- The preference profile on the lotteries `q · z` of a bargaining problem: expected utility. -/
def howardPrefs [TopologicalSpace X] (P : BargainingProblem X) :
    Implementation.PrefProfile (Fin 2) (unitInterval × X) :=
  fun i => Kreps.ChoicePreferenceUtility.UtilityPref (lotEU P i)

theorem howardPrefs_iff [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2)
    (c c' : unitInterval × X) :
    howardPrefs P i c c' ↔ c'.1 * P.gain i c'.2 ≤ c.1 * P.gain i c.2 := by
  change lotEU P i c' ≤ lotEU P i c ↔ _
  rw [lotEU_eq, lotEU_eq, add_le_add_iff_right]

theorem howardPrefs_isPrefProfile [TopologicalSpace X] (P : BargainingProblem X) :
    Implementation.IsPrefProfile (howardPrefs P) :=
  fun i => (StrategicGames.claim_1_4_b (lotEU P i)).1

/-- The profiles `(≿₁, ≿₂)` (on lotteries `q · z`) for which `⟨X, D, ≿₁, ≿₂⟩` is a bargaining
problem. -/
def howardProfiles [TopologicalSpace X] (D : X) :
    Set (Implementation.PrefProfile (Fin 2) (unitInterval × X)) :=
  {p | ∃ P : BargainingProblem X, P.D = D ∧ p = howardPrefs P}

/-- The Nash solution as a choice rule on the lotteries `q · z` (`(q, z)` stands for
`q · z ⊕ (1 − q) · D`): the agreements `x*` (as the sure lottery `(1, x*)`) satisfying (301.3),
`p · x ≻ᵢ x* ⇒ p · x* ≿ⱼ x`, stated in the profile `≿`. -/
def nashRule (_D : X) : Implementation.ChoiceRule (Fin 2) (unitInterval × X) :=
  fun p => {c | ∃ xs : X, c = (1, xs) ∧ ∀ i j : Fin 2, j ≠ i → ∀ (q : unitInterval) (x : X),
    (p i (q, x) (1, xs) ∧ ¬ p i (1, xs) (q, x)) → p j (q, xs) (1, x)}

/-- On the profile of a bargaining problem the choice rule `nashRule` is `{x*}`. -/
theorem nashRule_howardPrefs [TopologicalSpace X] (P : BargainingProblem X) :
    nashRule P.D (howardPrefs P) = {((1 : unitInterval), P.nashSolution)} := by
  have key : ∀ xs, (∀ i j : Fin 2, j ≠ i → ∀ (q : unitInterval) (x : X),
      (howardPrefs P i (q, x) (1, xs) ∧ ¬ howardPrefs P i (1, xs) (q, x)) →
        howardPrefs P j (q, xs) (1, x)) ↔ IsNashSolution P xs := by
    intro xs
    rw [isNashSolution_iff_gain]
    simp only [howardPrefs_iff, Set.Icc.coe_one, one_mul, not_le]
    exact ⟨fun h i j hji q x hlt => h i j hji q x ⟨hlt.le, hlt⟩,
      fun h i j hji q x hlt => h i j hji q x hlt.2⟩
  ext c
  simp only [nashRule, Set.mem_ofPred_eq, Set.mem_singleton_iff, key]
  constructor
  · rintro ⟨xs, rfl, hxs⟩
    rw [P.eq_nashSolution hxs]
  · rintro rfl
    exact ⟨_, rfl, P.nashSolution_spec⟩

/-! ### Howard's game form -/

/-- The actions of Howard's game form: `Sum.inl y` (player 1 chooses `y`), `Sum.inr (Sum.inl
(x, p))` (player 2 chooses `x` and `p`), `Sum.inr (Sum.inr b)` (player 1 chooses `x` if
`b = true`, the lottery `p · y` if `b = false`). -/
abbrev HowardAct (X : Type u) : Type u := X ⊕ ((X × unitInterval) ⊕ Bool)

/-- The histories and player function of Howard's game form (chance folded into the
consequences): `∅`, `(y)`, `(y, (x, p))` and the terminal `(y, (x, p), b)`; player 1 (`0`)
moves at `∅` and `(y, (x, p))`, player 2 (`1`) at `(y)`. -/
def howardTree (X : Type u) : PerfectInformation.ExtensiveGameForm (Fin 2) (HowardAct X) where
  H := {h | h = [] ∨ (∃ y, h = [Sum.inl y]) ∨ (∃ y xp, h = [Sum.inl y, Sum.inr (Sum.inl xp)]) ∨
    ∃ y xp b, h = [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with e | ⟨y, e⟩ | ⟨y, xp, e⟩ | ⟨y, xp, b, e⟩
    · exact Or.inl (List.append_eq_nil_iff.mp e).1
    · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨y, rfl⟩)
    · rcases h with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inl ⟨y, by rw [e.1]⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inr (Or.inl ⟨y, xp, by rw [e.1, e.2.1]⟩))
      · simp at e
    · rcases h with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨k, t⟩⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inl ⟨y, by rw [e.1]⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inr (Or.inl ⟨y, xp, by rw [e.1, e.2.1]⟩))
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inr (Or.inr ⟨y, xp, b, by rw [e.1, e.2.1, e.2.2.1]⟩))
      · simp at e
  player h := if h.length = 1 then 1 else 0

theorem howardTree_mem0 : ([] : List (HowardAct X)) ∈ (howardTree X).H :=
  Or.inl rfl

theorem howardTree_mem1 (y : X) : [Sum.inl y] ∈ (howardTree X).H :=
  Or.inr (Or.inl ⟨y, rfl⟩)

theorem howardTree_mem2 (y : X) (xp : X × unitInterval) :
    [Sum.inl y, Sum.inr (Sum.inl xp)] ∈ (howardTree X).H :=
  Or.inr (Or.inr (Or.inl ⟨y, xp, rfl⟩))

theorem howardTree_mem3 (y : X) (xp : X × unitInterval) (b : Bool) :
    [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] ∈ (howardTree X).H :=
  Or.inr (Or.inr (Or.inr ⟨y, xp, b, rfl⟩))

theorem howardTree_nt0 (d : X) : (howardTree X).IsNonterminal [] :=
  (howardTree X).isNonterminal_iff.2 ⟨Sum.inl d, howardTree_mem1 d⟩

theorem howardTree_nt1 (y : X) : (howardTree X).IsNonterminal [Sum.inl y] :=
  ⟨howardTree_mem1 y, Sum.inr (Sum.inl (y, 0)), howardTree_mem2 y _⟩

theorem howardTree_nt2 (y : X) (xp : X × unitInterval) :
    (howardTree X).IsNonterminal [Sum.inl y, Sum.inr (Sum.inl xp)] :=
  ⟨howardTree_mem2 y xp, Sum.inr (Sum.inr true), howardTree_mem3 y xp true⟩

theorem howardTree_terminal (y : X) (xp : X × unitInterval) (b : Bool) :
    (howardTree X).IsFiniteTerminal [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] := by
  refine ⟨howardTree_mem3 y xp b, fun a ha => ?_⟩
  rcases ha with e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e

theorem howardTree_act0 {a : HowardAct X} (ha : [] ++ [a] ∈ (howardTree X).H) :
    ∃ y, a = Sum.inl y := by
  rcases ha with e | ⟨y, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩
  · simp at e
  · exact ⟨y, by simpa using e⟩
  · simp at e
  · simp at e

theorem howardTree_act1 {y : X} {a : HowardAct X}
    (ha : [Sum.inl y] ++ [a] ∈ (howardTree X).H) : ∃ xp, a = Sum.inr (Sum.inl xp) := by
  rcases ha with e | ⟨_, e⟩ | ⟨_, xp, e⟩ | ⟨_, _, _, e⟩
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    exact ⟨xp, e.2⟩
  · simp at e

theorem howardTree_act2 {y : X} {xp : X × unitInterval} {a : HowardAct X}
    (ha : [Sum.inl y, Sum.inr (Sum.inl xp)] ++ [a] ∈ (howardTree X).H) :
    ∃ b, a = Sum.inr (Sum.inr b) := by
  rcases ha with e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, b, e⟩
  · simp at e
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    exact ⟨b, e.2.2⟩

theorem howardTree_nonterminal {h : List (HowardAct X)} (hh : (howardTree X).IsNonterminal h) :
    h = [] ∨ (∃ y, h = [Sum.inl y]) ∨ ∃ y xp, h = [Sum.inl y, Sum.inr (Sum.inl xp)] := by
  obtain ⟨hm, a, ha⟩ := hh
  rcases hm with rfl | ⟨y, rfl⟩ | ⟨y, xp, rfl⟩ | ⟨y, xp, b, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨y, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, xp, rfl⟩)
  · exact absurd ha ((howardTree_terminal y xp b).2 a)

theorem howardTree_hasFiniteHorizon : (howardTree X).HasFiniteHorizon := by
  refine ⟨3, fun h hh => ?_⟩
  rcases hh with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

/-- The outcome function of Howard's game form, given the consequence `o y (x, p) b` of each
terminal history `(y, (x, p), b)` (and a value `c₀` on the other action sequences, which are
not terminal histories). -/
def howardOutcome {C : Type v} (c₀ : C) (o : X → X × unitInterval → Bool → C) :
    PerfectInformation.ActionSeq (HowardAct X) → C
  | Sum.inl [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] => o y xp b
  | _ => c₀

/-- Howard's game form with consequences `o y (x, p) b`, as a project 09 extensive game form. -/
def howardGameForm {C : Type v} (c₀ : C) (o : X → X × unitInterval → Bool → C) :
    Implementation.ExtGameForm (Fin 2) (HowardAct X) C :=
  ⟨howardTree X, fun z => howardOutcome c₀ o z.1⟩

/-- The square `p²` of a probability. -/
def sqProb (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * p, unitInterval.mul_mem p.2 p.2⟩

/-- The consequences of Howard's game (O&R, pp. 311–312, chance before player 1's last
choice): choosing `x` gives `p · x`, choosing `p · y` gives `p · (p · y) = p² · y`. -/
noncomputable def howardOut (D : X) (y : X) (xp : X × unitInterval) (b : Bool) :
    unitInterval × X :=
  if b then lotCanon D xp.2 xp.1 else lotCanon D (sqProb xp.2) y

/-- **Howard's game form** (O&R, pp. 311–312) with disagreement outcome `D`. -/
noncomputable def howardForm (D : X) :
    Implementation.ExtGameForm (Fin 2) (HowardAct X) (unitInterval × X) :=
  howardGameForm (1, D) (howardOut D)

/-! ### Strategies and the one deviation property -/

/-- Reading player 1's first choice off an action. -/
def decY (d : X) : HowardAct X → X :=
  Sum.elim id fun _ => d

/-- Reading player 2's choice off an action. -/
def decXP (d : X) : HowardAct X → X × unitInterval :=
  Sum.elim (fun _ => (d, 0)) (Sum.elim id fun _ => (d, 0))

/-- Reading player 1's last choice off an action. -/
def decB : HowardAct X → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) id)

variable (d : X) (s : StrategicGames.Profile (howardTree X).Strategy)

/-- Player 1's first choice `y` under `s`. -/
def howardY : X :=
  decY d ((howardTree X).act s [] (howardTree_nt0 d))

/-- Player 2's choice `(x, p)` after `y` under `s`. -/
def howardR (y : X) : X × unitInterval :=
  decXP d ((howardTree X).act s [Sum.inl y] (howardTree_nt1 y))

/-- Player 1's last choice after `(y, (x, p))` under `s`. -/
def howardC (y : X) (xp : X × unitInterval) : Bool :=
  decB ((howardTree X).act s [Sum.inl y, Sum.inr (Sum.inl xp)] (howardTree_nt2 y xp))

theorem howard_act0 : (howardTree X).act s [] (howardTree_nt0 d) = Sum.inl (howardY d s) := by
  obtain ⟨y, hy⟩ := howardTree_act0 ((howardTree X).act_mem s [] (howardTree_nt0 d))
  rw [howardY, hy]
  rfl

theorem howard_act1 (y : X) :
    (howardTree X).act s [Sum.inl y] (howardTree_nt1 y) = Sum.inr (Sum.inl (howardR d s y)) := by
  obtain ⟨xp, hxp⟩ := howardTree_act1 ((howardTree X).act_mem s [Sum.inl y] (howardTree_nt1 y))
  rw [howardR, hxp]
  rfl

theorem howard_act2 (y : X) (xp : X × unitInterval) :
    (howardTree X).act s [Sum.inl y, Sum.inr (Sum.inl xp)] (howardTree_nt2 y xp) =
      Sum.inr (Sum.inr (howardC s y xp)) := by
  obtain ⟨b, hb⟩ := howardTree_act2 ((howardTree X).act_mem s _ (howardTree_nt2 y xp))
  rw [howardC, hb]
  rfl

variable {C : Type v} (c₀ : C) (o : X → X × unitInterval → Bool → C)

theorem howard_outcome3 (y : X) (xp : X × unitInterval) (b : Bool)
    (hh : [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] ∈ (howardTree X).H) :
    (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ hh) = o y xp b := by
  rw [(howardTree X).outcomeFrom_of_isFiniteTerminal s (howardTree_terminal y xp b)]
  rfl

theorem howard_outcome2 (y : X) (xp : X × unitInterval)
    (hh : [Sum.inl y, Sum.inr (Sum.inl xp)] ∈ (howardTree X).H) :
    (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ hh) =
      o y xp (howardC s y xp) := by
  rw [(howardTree X).outcomeFrom_eq_append_act s (howardTree_nt2 y xp)]
  rw [(howardTree X).outcomeFrom_congr s (by rw [howard_act2]; rfl) _
    (howardTree_mem3 y xp (howardC s y xp))]
  exact howard_outcome3 s c₀ o y xp _ _

theorem howard_outcome1 (y : X) (hh : [Sum.inl y] ∈ (howardTree X).H) :
    (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ hh) =
      o y (howardR d s y) (howardC s y (howardR d s y)) := by
  rw [(howardTree X).outcomeFrom_eq_append_act s (howardTree_nt1 y)]
  rw [(howardTree X).outcomeFrom_congr s (by rw [howard_act1 d]; rfl) _
    (howardTree_mem2 y (howardR d s y))]
  exact howard_outcome2 s c₀ o y _ _

theorem howard_outcome0 :
    (howardGameForm c₀ o).outcome ((howardTree X).outcome s) =
      o (howardY d s) (howardR d s (howardY d s)) (howardC s (howardY d s)
        (howardR d s (howardY d s))) := by
  change (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s [] _) = _
  rw [(howardTree X).outcomeFrom_eq_append_act s (howardTree_nt0 d)]
  rw [(howardTree X).outcomeFrom_congr s (by rw [howard_act0 d]; rfl) _
    (howardTree_mem1 (howardY d s))]
  exact howard_outcome1 d s c₀ o _ _

/-- **Backward induction in Howard's game form** (one deviation property, project 05's
`one_deviation_property`): a profile is a subgame perfect equilibrium iff (3) player 1's last
choice is optimal after every `(y, (x, p))`, (2) player 2's choice is optimal after every `y`,
and (1) player 1's first choice is optimal. -/
theorem howard_isSPE_iff (p : Implementation.PrefProfile (Fin 2) C)
    (hp : Implementation.IsPrefProfile p) :
    (Implementation.inducedExtGame (howardGameForm c₀ o) p hp).IsSubgamePerfect s ↔
      (∀ y xp b, p 0 (o y xp (howardC s y xp)) (o y xp b)) ∧
      (∀ y xp, p 1 (o y (howardR d s y) (howardC s y (howardR d s y)))
        (o y xp (howardC s y xp))) ∧
      ∀ y, p 0 (o (howardY d s) (howardR d s (howardY d s))
          (howardC s (howardY d s) (howardR d s (howardY d s))))
        (o y (howardR d s y) (howardC s y (howardR d s y))) := by
  rw [(Implementation.inducedExtGame (howardGameForm c₀ o) p hp).one_deviation_property
    howardTree_hasFiniteHorizon s]
  constructor
  · intro hd
    refine ⟨fun y xp b => ?_, fun y xp => ?_, fun y => ?_⟩
    · have h := hd _ (howardTree_nt2 y xp) (Sum.inr (Sum.inr b)) (howardTree_mem3 y xp b)
      change p ((howardTree X).player [Sum.inl y, Sum.inr (Sum.inl xp)])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem3 y xp b))) at h
      rw [howard_outcome2, howard_outcome3] at h
      exact h
    · have h := hd _ (howardTree_nt1 y) (Sum.inr (Sum.inl xp)) (howardTree_mem2 y xp)
      change p ((howardTree X).player [Sum.inl y])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem1 y)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp))) at h
      rw [howard_outcome1 d, howard_outcome2] at h
      exact h
    · have h := hd _ (howardTree_nt0 d) (Sum.inl y) (howardTree_mem1 y)
      change p ((howardTree X).player [])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcome s))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem1 y))) at h
      rw [howard_outcome0 d, howard_outcome1 d] at h
      exact h
  · rintro ⟨h3, h2, h1⟩ h hh a ha
    rcases howardTree_nonterminal hh with rfl | ⟨y, rfl⟩ | ⟨y, xp, rfl⟩
    · obtain ⟨y, rfl⟩ := howardTree_act0 ha
      change p ((howardTree X).player [])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcome s))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem1 y)))
      rw [howard_outcome0 d, howard_outcome1 d]
      exact h1 y
    · obtain ⟨xp, rfl⟩ := howardTree_act1 ha
      change p ((howardTree X).player [Sum.inl y])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem1 y)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp)))
      rw [howard_outcome1 d, howard_outcome2]
      exact h2 y xp
    · obtain ⟨b, rfl⟩ := howardTree_act2 ha
      change p ((howardTree X).player [Sum.inl y, Sum.inr (Sum.inl xp)])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem3 y xp b)))
      rw [howard_outcome2, howard_outcome3]
      exact h3 y xp b

/-- Howard's game form with expected-utility preferences of a bargaining problem, in gains:
if the consequences have gains `W i y (x, p) b` (`q · uᵢ(z) − q · uᵢ(D)` for the lottery
`q · z`), the stage conditions of `howard_isSPE_iff` are inequalities between gains. -/
theorem howard_isSPE_iff_gain [TopologicalSpace X] (P : BargainingProblem X)
    (o : X → X × unitInterval → Bool → unitInterval × X)
    (W : Fin 2 → X → X × unitInterval → Bool → ℝ)
    (hW : ∀ i y xp b, ((o y xp b).1 : ℝ) * P.gain i (o y xp b).2 = W i y xp b)
    (s : StrategicGames.Profile (howardTree X).Strategy) :
    (Implementation.inducedExtGame (howardGameForm (1, P.D) o) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s ↔
      (∀ y xp b, W 0 y xp b ≤ W 0 y xp (howardC s y xp)) ∧
      (∀ y xp, W 1 y xp (howardC s y xp) ≤
        W 1 y (howardR P.D s y) (howardC s y (howardR P.D s y))) ∧
      ∀ y, W 0 y (howardR P.D s y) (howardC s y (howardR P.D s y)) ≤
        W 0 (howardY P.D s) (howardR P.D s (howardY P.D s))
          (howardC s (howardY P.D s) (howardR P.D s (howardY P.D s))) := by
  rw [howard_isSPE_iff P.D s (1, P.D) o]
  simp only [howardPrefs_iff, hW]

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Player `i`'s gain from the end `(y, (x, p), b)` of Howard's game: `p (uᵢ(x) − uᵢ(D))` if
player 1 chooses `x`, `p² (uᵢ(y) − uᵢ(D))` if he chooses `p · y`. -/
def howardGain (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) : ℝ :=
  if b then (xp.2 : ℝ) * P.gain i xp.1 else (xp.2 : ℝ) * xp.2 * P.gain i y

theorem lotCanon_gain (i : Fin 2) (q : unitInterval) (z : X) :
    ((lotCanon P.D q z).1 : ℝ) * P.gain i (lotCanon P.D q z).2 = q * P.gain i z := by
  have h := lotEU_canon P i q z
  rw [lotEU_eq, lotEU_eq] at h
  linarith

theorem howardOut_gain (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) :
    ((howardOut P.D y xp b).1 : ℝ) * P.gain i (howardOut P.D y xp b).2 =
      P.howardGain i y xp b := by
  cases b
  · simp only [howardOut, Bool.false_eq_true, ↓reduceIte, howardGain]
    rw [P.lotCanon_gain]
    rfl
  · simp only [howardOut, ↓reduceIte, howardGain]
    rw [P.lotCanon_gain]

theorem howardGain_nonneg (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) :
    0 ≤ P.howardGain i y xp b := by
  have h0 := unitInterval.nonneg xp.2
  have g1 := P.gain_nonneg i xp.1
  have g2 := P.gain_nonneg i y
  unfold howardGain
  split_ifs <;> positivity

theorem nashSolution_ne_D : P.nashSolution ≠ P.D := by
  intro h
  have := P.gain_nash_pos 0
  rw [h, gain, sub_self] at this
  exact lt_irrefl 0 this

/-- A supremum bound: if `q K ≤ bnd` for all `q ∈ [0, t)`, then `t K ≤ bnd`. -/
theorem howard_sup_le {K t bnd : ℝ} (hK : 0 ≤ K) (ht0 : 0 < t)
    (h : ∀ q : ℝ, 0 ≤ q → q < t → q * K ≤ bnd) : t * K ≤ bnd := by
  by_contra hlt
  push Not at hlt
  have hbnd : 0 ≤ bnd := by simpa using h 0 le_rfl ht0
  have hKp : 0 < K := by
    rcases hK.lt_or_eq with hK | hK
    · exact hK
    · rw [← hK, mul_zero] at hlt
      linarith
  have hbndK : bnd / K < t := (div_lt_iff₀ hKp).2 hlt
  have hq := h ((bnd / K + t) / 2) (by positivity) (by linarith)
  have e : (bnd / K + t) / 2 * K = (bnd + t * K) / 2 := by
    field_simp
  rw [e] at hq
  linarith

variable {P}

/-- Player 2's gain after `y` is at least `q (u₂(x*) − u₂(D))` whenever `q · y ≺₁ x*` (player 2
can offer `(x*, q)`, which player 1 then accepts). -/
theorem howard_offer_nash (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q * P.gain 0 y < P.gain 0 P.nashSolution) :
    q * P.gain 1 P.nashSolution ≤ P.howardGain 1 y r (c r) := by
  rcases hq0.lt_or_eq with hq0 | rfl
  · have hc : c (P.nashSolution, ⟨q, hq0.le, hq1⟩) = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      have h := hS3 (P.nashSolution, ⟨q, hq0.le, hq1⟩) true
      simp only [howardGain, hc, ↓reduceIte, Bool.false_eq_true] at h
      nlinarith
    have h := hS2 (P.nashSolution, ⟨q, hq0.le, hq1⟩)
    simp only [howardGain, hc, ↓reduceIte] at h
    exact h
  · rw [zero_mul]
    exact P.howardGain_nonneg 1 y r (c r)

/-- If `y ≾₁ x*`, player 2's gain after `y` is at least `u₂(x*) − u₂(D)`. -/
theorem howard_bound_le (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    (hy : P.gain 0 y ≤ P.gain 0 P.nashSolution) :
    P.gain 1 P.nashSolution ≤ P.howardGain 1 y r (c r) := by
  have hz0 := P.gain_nash_pos 0
  have h := howard_sup_le (P.gain_nonneg 1 P.nashSolution) one_pos fun q hq0 hq1 =>
    howard_offer_nash y hS3 hS2 hq0 hq1.le (by
      calc q * P.gain 0 y ≤ q * P.gain 0 P.nashSolution := mul_le_mul_of_nonneg_left hy hq0
        _ < P.gain 0 P.nashSolution := by nlinarith)
  linarith

/-- If `y ≻₁ x*`, player 2's gain after `y` times `u₁(y) − u₁(D)` is at least the Nash
product of `x*`. -/
theorem howard_bound_gt (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    (hy : P.gain 0 P.nashSolution < P.gain 0 y) :
    P.nashProduct P.nashSolution ≤ P.howardGain 1 y r (c r) * P.gain 0 y := by
  have hz0 := P.gain_nash_pos 0
  have hy0 : 0 < P.gain 0 y := hz0.trans hy
  have h := howard_sup_le (P.gain_nonneg 1 P.nashSolution)
    (div_pos hz0 hy0) fun q hq0 hq1 =>
    howard_offer_nash y hS3 hS2 hq0
      (hq1.le.trans ((div_le_one hy0).2 hy.le)) (by rwa [lt_div_iff₀ hy0] at hq1)
  rw [div_mul_eq_mul_div, div_le_iff₀ hy0] at h
  simp only [nashProduct]
  linarith

/-- An agreement whose Nash product is at least that of `x*` is `x*`. -/
theorem eq_nash_of_le_nashProduct {x : X} (h : P.nashProduct P.nashSolution ≤ P.nashProduct x) :
    x = P.nashSolution :=
  P.eq_of_isMax P.nashProduct_le_nashSolution fun w => (P.nashProduct_le_nashSolution w).trans h

/-- **The continuation after `y`** (backward induction, stages 2 and 3). If player 1's last
choices are optimal after `y` and player 2's choice `r` is optimal, then player 1 obtains at
most `u₁(x*)`; if he obtains at least `u₁(x*)`, he obtains exactly that and the outcome is the
sure lottery `x*`. -/
theorem howard_continuation (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    (h1 : P.gain 0 P.nashSolution ≤ P.howardGain 0 y r (c r)) :
    P.howardGain 0 y r (c r) = P.gain 0 P.nashSolution ∧
      howardOut P.D y r (c r) = (1, P.nashSolution) := by
  have hz0 := P.gain_nash_pos 0
  have hz1 := P.gain_nash_pos 1
  have hmax := P.nashProduct_le_nashSolution
  obtain ⟨x, p⟩ := r
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have gx0 := P.gain_nonneg 0 x
  have gx1 := P.gain_nonneg 1 x
  have gy0 := P.gain_nonneg 0 y
  have gy1 := P.gain_nonneg 1 y
  have hS3r := hS3 (x, p)
  have hne := P.nashSolution_ne_D
  have hone : ∀ {q : unitInterval}, (q : ℝ) = 1 → q = 1 := fun h => Subtype.ext h
  rcases le_or_gt (P.gain 0 y) (P.gain 0 P.nashSolution) with hy | hy
  · have h2 := howard_bound_le y hS3 hS2 hy
    cases hc : c (x, p)
    · simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      have hpp : (p : ℝ) * p ≤ 1 := by nlinarith
      have hgy : P.gain 0 y = P.gain 0 P.nashSolution := by nlinarith
      have hpp1 : (p : ℝ) * p = 1 := by nlinarith
      have hp : (p : ℝ) = 1 := by nlinarith
      have hg1 : P.gain 1 y = P.gain 1 P.nashSolution := by
        rw [hp, one_mul, one_mul] at h2
        by_contra hne1
        refine P.nashSolution_isStronglyEfficient ⟨y, fun k => ?_, 1, ?_⟩
        · fin_cases k
          · simp only [gain] at hgy
            simp only [Fin.zero_eta, Fin.isValue]
            linarith
          · simp only [gain] at h2
            simp only [Fin.mk_one, Fin.isValue]
            linarith
        · have := lt_of_le_of_ne h2 (Ne.symm hne1)
          simp only [gain] at this
          linarith
      have hyz : y = P.nashSolution := by
        refine (P.nonredundant P.nashSolution y fun k => ?_)
        fin_cases k
        · simp only [gain] at hgy
          simp only [Fin.zero_eta, Fin.isValue]
          linarith
        · simp only [gain] at hg1
          simp only [Fin.mk_one, Fin.isValue]
          linarith
      refine ⟨by rw [hpp1, one_mul, hgy], ?_⟩
      simp only [howardOut, Bool.false_eq_true, ↓reduceIte]
      rw [hyz, show sqProb p = 1 from hone (by simp [sqProb, hp]), lotCanon_one _ _ hne]
    · simp only [howardGain, hc, ↓reduceIte] at h1 h2 ⊢
      have hN : P.nashProduct P.nashSolution ≤ P.nashProduct x := by
        simp only [nashProduct]
        have hm := hmax x
        simp only [nashProduct] at hm
        have hm1 := mul_le_mul h1 h2 hz1.le (mul_nonneg hp0 gx0)
        have hpp : (p : ℝ) * p ≤ 1 := by nlinarith
        have hxx := mul_le_of_le_one_left (mul_nonneg gx0 gx1) hpp
        linarith
      have hxz := eq_nash_of_le_nashProduct hN
      subst hxz
      have hp : (p : ℝ) = 1 := by nlinarith
      refine ⟨by rw [hp, one_mul], ?_⟩
      simp only [howardOut, ↓reduceIte]
      rw [hone hp, lotCanon_one _ _ hne]
  · have h2 := howard_bound_gt y hS3 hS2 hy
    have hNz : P.nashProduct P.nashSolution = P.gain 0 P.nashSolution * P.gain 1 P.nashSolution :=
      rfl
    exfalso
    cases hc : c (x, p)
    · simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hN : P.nashProduct P.nashSolution ≤ P.nashProduct y := by
        simp only [nashProduct] at h2 ⊢
        have hpp : (p : ℝ) * p ≤ 1 := by nlinarith
        have hyy := mul_le_of_le_one_left (mul_nonneg gy1 gy0) hpp
        linarith
      have hyz := eq_nash_of_le_nashProduct hN
      rw [hyz] at hy
      exact lt_irrefl _ hy
    · have h3 := hS3r false
      simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
      have hpos : 0 < (p : ℝ) := by
        rcases hp0.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at h1
          linarith
      have h4 : (p : ℝ) * P.gain 0 y ≤ P.gain 0 x := by nlinarith
      have hN : P.nashProduct P.nashSolution ≤ P.nashProduct x := by
        simp only [nashProduct] at h2 ⊢
        have h5 := mul_le_mul_of_nonneg_left h4 gx1
        linarith
      have hxz := eq_nash_of_le_nashProduct hN
      subst hxz
      simp only [nashProduct] at hNz h2
      have h5 : (p : ℝ) * P.gain 0 y = P.gain 0 P.nashSolution := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hz1.le]
      nlinarith

/-- **The continuation after `y = x*`**: player 1 obtains at least `u₁(x*)`. -/
theorem howard_continuation_nash {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 P.nashSolution xp b ≤ P.howardGain 0 P.nashSolution xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 P.nashSolution xp (c xp) ≤
      P.howardGain 1 P.nashSolution r (c r)) :
    P.gain 0 P.nashSolution ≤ P.howardGain 0 P.nashSolution r (c r) := by
  have hz0 := P.gain_nash_pos 0
  have hz1 := P.gain_nash_pos 1
  have h2 := howard_bound_le P.nashSolution hS3 hS2 le_rfl
  obtain ⟨x, p⟩ := r
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have gx0 := P.gain_nonneg 0 x
  have gx1 := P.gain_nonneg 1 x
  cases hc : c (x, p)
  · simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    have hpp : (p : ℝ) * p = 1 := by nlinarith
    rw [hpp, one_mul]
  · have h3 := hS3 (x, p) false
    simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h2 h3 ⊢
    have hpos : 0 < (p : ℝ) := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at h2
        linarith
    have h4 : (p : ℝ) * P.gain 0 P.nashSolution ≤ P.gain 0 x := by nlinarith
    have hN : P.nashProduct P.nashSolution ≤ P.nashProduct x := by
      simp only [nashProduct]
      nlinarith [mul_le_mul h4 h2 hz1.le gx0]
    have hxz := eq_nash_of_le_nashProduct hN
    subst hxz
    have hp : (p : ℝ) = 1 := by nlinarith
    rw [hp, one_mul]

end BargainingProblem

/-! ### Profiles given by choice functions -/

/-- The choice function of the profile in which player 1 chooses `y₀`, player 2 answers `y`
with `r y`, and player 1 then chooses `c y (x, p)`. -/
def howardChoice (y₀ : X) (r : X → X × unitInterval) (c : X → X × unitInterval → Bool) :
    List (HowardAct X) → HowardAct X
  | [Sum.inl y] => Sum.inr (Sum.inl (r y))
  | [Sum.inl y, Sum.inr (Sum.inl xp)] => Sum.inr (Sum.inr (c y xp))
  | _ => Sum.inl y₀

/-- The profile `(y₀, r, c)` of Howard's game form. -/
def howardProfile (y₀ : X) (r : X → X × unitInterval) (c : X → X × unitInterval → Bool) :
    StrategicGames.Profile (howardTree X).Strategy :=
  (howardTree X).ofChoiceProfile (howardChoice y₀ r c) fun h hh => by
    rcases howardTree_nonterminal hh with rfl | ⟨y, rfl⟩ | ⟨y, xp, rfl⟩
    · exact howardTree_mem1 y₀
    · exact howardTree_mem2 y (r y)
    · exact howardTree_mem3 y xp (c y xp)

theorem howardY_profile (d y₀ : X) (r : X → X × unitInterval)
    (c : X → X × unitInterval → Bool) : howardY d (howardProfile y₀ r c) = y₀ :=
  rfl

theorem howardR_profile (d y₀ : X) (r : X → X × unitInterval)
    (c : X → X × unitInterval → Bool) (y : X) : howardR d (howardProfile y₀ r c) y = r y :=
  rfl

theorem howardC_profile (y₀ : X) (r : X → X × unitInterval)
    (c : X → X × unitInterval → Bool) (y : X) (xp : X × unitInterval) :
    howardC (howardProfile y₀ r c) y xp = c y xp :=
  rfl

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The largest probability `p ≤ 1` with `p · y ≾₁ x` (player 1 then accepts `x`). -/
noncomputable def acceptProb (y x : X) : ℝ :=
  if P.gain 0 y ≤ P.gain 0 x then 1 else P.gain 0 x / P.gain 0 y

theorem acceptProb_nonneg (y x : X) : 0 ≤ P.acceptProb y x := by
  unfold acceptProb
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (P.gain_nonneg 0 x) (P.gain_nonneg 0 y)

theorem acceptProb_le_one (y x : X) : P.acceptProb y x ≤ 1 := by
  unfold acceptProb
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact (div_le_one ((P.gain_nonneg 0 x).trans_lt h)).2 h.le

theorem acceptProb_mul_le (y x : X) : P.acceptProb y x * P.gain 0 y ≤ P.gain 0 x := by
  unfold acceptProb
  split_ifs with h
  · rw [one_mul]
    exact h
  · push Not at h
    rw [div_mul_cancel₀ _ ((P.gain_nonneg 0 x).trans_lt h).ne']

theorem le_acceptProb (y x : X) {q : ℝ} (hq1 : q ≤ 1) (hq : q * P.gain 0 y ≤ P.gain 0 x) :
    q ≤ P.acceptProb y x := by
  unfold acceptProb
  split_ifs with h
  · exact hq1
  · push Not at h
    rw [le_div_iff₀ ((P.gain_nonneg 0 x).trans_lt h)]
    exact hq

theorem continuous_acceptProb (y : X) : Continuous (P.acceptProb y) := by
  rcases (P.gain_nonneg 0 y).lt_or_eq with hy | hy
  · have e : P.acceptProb y = fun x => min 1 (P.gain 0 x / P.gain 0 y) := by
      funext x
      unfold acceptProb
      split_ifs with h
      · exact (min_eq_left ((le_div_iff₀ hy).2 (by rwa [one_mul]))).symm
      · push Not at h
        exact (min_eq_right ((div_le_one hy).2 h.le)).symm
    rw [e]
    exact continuous_const.min (((P.continuous 0).sub continuous_const).div_const _)
  · have e : P.acceptProb y = fun _ => 1 := by
      funext x
      unfold acceptProb
      have h0 : P.gain 0 y ≤ P.gain 0 x := hy ▸ P.gain_nonneg 0 x
      simp only [h0, ↓reduceIte]
    rw [e]
    exact continuous_const

/-- Player 2's best offer after `y` against the acceptance rule `p · y ≾₁ x`: an agreement `x`
maximising `acceptProb y x · (u₂(x) − u₂(D))` (compactness). -/
theorem exists_bestOffer (y : X) :
    ∃ x, ∀ x', P.acceptProb y x' * P.gain 1 x' ≤ P.acceptProb y x * P.gain 1 x := by
  have := P.compact
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨P.D, Set.mem_univ _⟩
    ((P.continuous_acceptProb y).mul ((P.continuous 1).sub continuous_const)).continuousOn
  exact ⟨x, fun x' => hx (Set.mem_univ x')⟩

/-- The agreement player 2 offers after `y` in the equilibrium of Exercise 312.2. -/
noncomputable def bestOffer (y : X) : X :=
  (P.exists_bestOffer y).choose

/-- Player 2's choice after `y`: `(x, acceptProb y x)` with `x` the best offer. -/
noncomputable def howardR₀ (y : X) : X × unitInterval :=
  (P.bestOffer y, ⟨P.acceptProb y (P.bestOffer y), P.acceptProb_nonneg _ _,
    P.acceptProb_le_one _ _⟩)

/-- Player 1's last choice: `x` iff `p · y ≾₁ x`. -/
noncomputable def howardC₀ (y : X) (xp : X × unitInterval) : Bool := by
  classical
  exact decide ((xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1)

theorem howardC₀_eq_true_iff (y : X) (xp : X × unitInterval) :
    P.howardC₀ y xp = true ↔ (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1 := by
  unfold howardC₀
  simp

theorem howardC₀_stage3 (y : X) (xp : X × unitInterval) (b : Bool) :
    P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (P.howardC₀ y xp) := by
  have hp0 := unitInterval.nonneg xp.2
  by_cases h : (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1
  · rw [(P.howardC₀_eq_true_iff y xp).2 h]
    cases b
    · simp only [howardGain, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · exact le_rfl
  · have hc : P.howardC₀ y xp = false := by
      rw [← Bool.not_eq_true, P.howardC₀_eq_true_iff]
      exact h
    rw [hc]
    push Not at h
    cases b
    · exact le_rfl
    · simp only [howardGain, Bool.false_eq_true, ↓reduceIte]
      nlinarith

theorem howardC₀_stage2 (y : X) (xp : X × unitInterval) :
    P.howardGain 1 y xp (P.howardC₀ y xp) ≤
      P.howardGain 1 y (P.howardR₀ y) (P.howardC₀ y (P.howardR₀ y)) := by
  have hbest := (P.exists_bestOffer y).choose_spec
  have hacc : P.howardC₀ y (P.howardR₀ y) = true :=
    (P.howardC₀_eq_true_iff _ _).2 (P.acceptProb_mul_le y _)
  rw [hacc]
  simp only [howardGain, ↓reduceIte, howardR₀]
  have hp0 := unitInterval.nonneg xp.2
  have hp1 := unitInterval.le_one xp.2
  by_cases h : (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1
  · rw [(P.howardC₀_eq_true_iff y xp).2 h]
    simp only [↓reduceIte]
    have hle := P.le_acceptProb y xp.1 hp1 h
    calc (xp.2 : ℝ) * P.gain 1 xp.1 ≤ P.acceptProb y xp.1 * P.gain 1 xp.1 :=
          mul_le_mul_of_nonneg_right hle (P.gain_nonneg 1 _)
      _ ≤ _ := hbest xp.1
  · have hc : P.howardC₀ y xp = false := by
      rw [← Bool.not_eq_true, P.howardC₀_eq_true_iff]
      exact h
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hyy : P.acceptProb y y = 1 := by simp [acceptProb]
    have h1 := hbest y
    rw [hyy, one_mul] at h1
    have hpp : (xp.2 : ℝ) * xp.2 ≤ 1 := by nlinarith
    calc (xp.2 : ℝ) * xp.2 * P.gain 1 y ≤ P.gain 1 y := by
          nlinarith [P.gain_nonneg 1 y]
      _ ≤ _ := h1

/-- The subgame perfect equilibrium of Exercise 312.2: player 1 demands `x*`, player 2 makes
his best offer, player 1 takes `x` iff `p · y ≾₁ x`. -/
noncomputable def howardSPE : StrategicGames.Profile (howardTree X).Strategy :=
  howardProfile P.nashSolution P.howardR₀ P.howardC₀

end BargainingProblem

/-- Subgame perfection in Howard's game form with the preferences of `P`, in gains. -/
theorem howardForm_isSPE_iff [TopologicalSpace X] (P : BargainingProblem X)
    (s : StrategicGames.Profile (howardTree X).Strategy) :
    (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s ↔
      (∀ y xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (howardC s y xp)) ∧
      (∀ y xp, P.howardGain 1 y xp (howardC s y xp) ≤
        P.howardGain 1 y (howardR P.D s y) (howardC s y (howardR P.D s y))) ∧
      ∀ y, P.howardGain 0 y (howardR P.D s y) (howardC s y (howardR P.D s y)) ≤
        P.howardGain 0 (howardY P.D s) (howardR P.D s (howardY P.D s))
          (howardC s (howardY P.D s) (howardR P.D s (howardY P.D s))) :=
  howard_isSPE_iff_gain P (howardOut P.D) P.howardGain P.howardOut_gain s

/-- **Exercise 312.2** (O&R, p. 312). Let `x*` be the Nash solution of `⟨X, D, ≿₁, ≿₂⟩`. Then
`x*` is the unique subgame perfect equilibrium outcome of Howard's game form when the players'
preferences are `(≿₁, ≿₂)`: a subgame perfect equilibrium exists, and every subgame perfect
equilibrium has the outcome `x*` (the sure lottery `(1, x*)`). -/
theorem exercise_312_2 [TopologicalSpace X] (P : BargainingProblem X) :
    (∃ s, (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s ∧
      (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = (1, P.nashSolution)) ∧
    ∀ s, (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s →
      (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = (1, P.nashSolution) := by
  have hcont : ∀ s : StrategicGames.Profile (howardTree X).Strategy,
      (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s →
      (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = (1, P.nashSolution) := by
    intro s hs
    obtain ⟨h3, h2, h1⟩ := (howardForm_isSPE_iff P s).1 hs
    have hz := BargainingProblem.howard_continuation_nash (h3 P.nashSolution)
      (h2 P.nashSolution)
    have hy := (h1 P.nashSolution).trans' hz
    have hc := BargainingProblem.howard_continuation (howardY P.D s) (h3 _) (h2 _) hy
    rw [show (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = _ from
      howard_outcome0 P.D s (1, P.D) (howardOut P.D)]
    exact hc.2
  refine ⟨⟨P.howardSPE, ?_, hcont _ ?_⟩, hcont⟩ <;>
  · rw [howardForm_isSPE_iff]
    refine ⟨fun y xp b => P.howardC₀_stage3 y xp b, fun y xp => P.howardC₀_stage2 y xp,
      fun y => ?_⟩
    change P.howardGain 0 y (P.howardR₀ y) (P.howardC₀ y (P.howardR₀ y)) ≤
      P.howardGain 0 P.nashSolution (P.howardR₀ P.nashSolution)
        (P.howardC₀ P.nashSolution (P.howardR₀ P.nashSolution))
    have hz := BargainingProblem.howard_continuation_nash (P.howardC₀_stage3 P.nashSolution)
      (P.howardC₀_stage2 P.nashSolution)
    refine le_trans ?_ hz
    by_contra hlt
    push Not at hlt
    have hc := BargainingProblem.howard_continuation y (P.howardC₀_stage3 y)
      (P.howardC₀_stage2 y) hlt.le
    rw [hc.1] at hlt
    exact lt_irrefl _ hlt

/-- **Proposition 312.1** (O&R, p. 312). Howard's game form SPE-implements the Nash solution on
all preference profiles `(≿₁, ≿₂)` for which `⟨X, D, ≿₁, ≿₂⟩` is a bargaining problem (project
09's `ExtSImplements` with the solution concept `spe`). Stated without proof in the book; the
proof is Exercise 312.2. -/
theorem proposition_312_1 [TopologicalSpace X] (D : X) :
    Implementation.ExtSImplements Implementation.spe (howardProfiles D) (howardForm D)
      (nashRule D) := by
  rintro _ ⟨P, rfl, rfl⟩
  rw [nashRule_howardPrefs]
  ext c
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨hp, s, hs, rfl⟩, rfl⟩
    exact (exercise_312_2 P).2 s hs
  · rintro rfl
    obtain ⟨s, hs, ho⟩ := (exercise_312_2 P).1
    exact ⟨_, ⟨howardPrefs_isPrefProfile P, s, hs, rfl⟩, ho⟩

/-! ### Point E12: the other reading of the last stage -/

/-- The consequences under the reading in which there is no chance move before player 1's last
choice (chance only inside the lottery): choosing `x` gives `x`, choosing `p · y` gives
`p · y`. -/
noncomputable def howardOutAlt (D : X) (y : X) (xp : X × unitInterval) (b : Bool) :
    unitInterval × X :=
  if b then lotCanon D 1 xp.1 else lotCanon D xp.2 y

/-- Howard's game form under the other reading. -/
noncomputable def howardFormAlt (D : X) :
    Implementation.ExtGameForm (Fin 2) (HowardAct X) (unitInterval × X) :=
  howardGameForm (1, D) (howardOutAlt D)

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Gains under the other reading. -/
def howardGainAlt (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) : ℝ :=
  if b then P.gain i xp.1 else (xp.2 : ℝ) * P.gain i y

theorem howardOutAlt_gain (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) :
    ((howardOutAlt P.D y xp b).1 : ℝ) * P.gain i (howardOutAlt P.D y xp b).2 =
      P.howardGainAlt i y xp b := by
  cases b
  · simp only [howardOutAlt, Bool.false_eq_true, ↓reduceIte, howardGainAlt]
    rw [P.lotCanon_gain]
  · simp only [howardOutAlt, ↓reduceIte, howardGainAlt]
    rw [P.lotCanon_gain, Set.Icc.coe_one, one_mul]

/-- The profile of the counterexample: player 1 demands `D`, player 2 always offers `(B₂, 0)`,
player 1 takes `x` iff `p · y ≾₁ x`. -/
noncomputable def howardAltSPE : StrategicGames.Profile (howardTree X).Strategy :=
  howardProfile P.D (fun _ => (P.B 1, 0)) P.howardC₀

end BargainingProblem

/-- **Point E12** (O&R, pp. 311–312). Under the reading without a chance move before player 1's
last choice there is a subgame perfect equilibrium whose outcome is `B₂`, not the Nash
solution: player 2 offers `(B₂, 0)`, and player 1, indifferent between `B₂` and `0 · y = D`,
takes `B₂`. -/
theorem howardAlt_spe_outcome [TopologicalSpace X] (P : BargainingProblem X) :
    (Implementation.inducedExtGame (howardFormAlt P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect P.howardAltSPE ∧
      (howardFormAlt P.D).outcome ((howardFormAlt P.D).form.outcome P.howardAltSPE) =
        (1, P.B 1) ∧ P.B 1 ≠ P.nashSolution := by
  have hB0 : P.gain 0 (P.B 1) = 0 := by
    simp [BargainingProblem.gain, P.u_B_other (show (0 : Fin 2) ≠ 1 by decide)]
  have hBD : P.B 1 ≠ P.D := by
    intro h
    obtain ⟨x, hx⟩ := P.exists_gt
    have := P.u_le_B 1 x
    rw [h] at this
    linarith [hx 1]
  have hacc : ∀ y, P.howardC₀ y (P.B 1, 0) = true := fun y =>
    (P.howardC₀_eq_true_iff _ _).2 (by simp [P.gain_nonneg 0 (P.B 1)])
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine (howard_isSPE_iff_gain P (howardOutAlt P.D) P.howardGainAlt P.howardOutAlt_gain
      P.howardAltSPE).2 ?_
    refine ⟨fun y xp b => ?_, fun y xp => ?_, fun y => ?_⟩
    · change P.howardGainAlt 0 y xp b ≤ P.howardGainAlt 0 y xp (P.howardC₀ y xp)
      by_cases hc : (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1
      · rw [(P.howardC₀_eq_true_iff y xp).2 hc]
        cases b
        · exact hc
        · exact le_rfl
      · have hc' : P.howardC₀ y xp = false := by
          rw [← Bool.not_eq_true, P.howardC₀_eq_true_iff]
          exact hc
        rw [hc']
        push Not at hc
        cases b
        · exact le_rfl
        · exact hc.le
    · change P.howardGainAlt 1 y xp (P.howardC₀ y xp) ≤
        P.howardGainAlt 1 y (P.B 1, 0) (P.howardC₀ y (P.B 1, 0))
      rw [hacc]
      simp only [BargainingProblem.howardGainAlt, ↓reduceIte]
      have hB := P.u_le_B 1
      cases P.howardC₀ y xp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := unitInterval.le_one xp.2
        have := P.gain_nonneg 1 y
        have : P.gain 1 y ≤ P.gain 1 (P.B 1) := by
          simp only [BargainingProblem.gain]
          linarith [hB y]
        nlinarith
      · simp only [↓reduceIte, BargainingProblem.gain]
        linarith [hB xp.1]
    · change P.howardGainAlt 0 y (P.B 1, 0) (P.howardC₀ y (P.B 1, 0)) ≤
        P.howardGainAlt 0 P.D (P.B 1, 0) (P.howardC₀ P.D (P.B 1, 0))
      rw [hacc, hacc]
      exact le_rfl
  · rw [show (howardFormAlt P.D).outcome ((howardFormAlt P.D).form.outcome P.howardAltSPE) = _
      from howard_outcome0 P.D P.howardAltSPE (1, P.D) (howardOutAlt P.D)]
    change howardOutAlt P.D P.D (P.B 1, 0) (P.howardC₀ P.D (P.B 1, 0)) = _
    rw [hacc]
    simp only [howardOutAlt, ↓reduceIte]
    exact lotCanon_one _ _ hBD
  · have := P.gain_nash_pos 0
    rw [← h, hB0] at this
    exact lt_irrefl 0 this

/-- **Point E12** (O&R, pp. 311–312). Under the other reading Howard's game form does not
SPE-implement the Nash solution (whenever some bargaining problem has disagreement outcome
`D`). -/
theorem howardAlt_not_implements [TopologicalSpace X] (D : X)
    (hP : ∃ P : BargainingProblem X, P.D = D) :
    ¬ Implementation.ExtSImplements Implementation.spe (howardProfiles D) (howardFormAlt D)
      (nashRule D) := by
  obtain ⟨P, rfl⟩ := hP
  intro himp
  have h := himp (howardPrefs P) ⟨P, rfl, rfl⟩
  rw [nashRule_howardPrefs] at h
  obtain ⟨hspe, hout, hne⟩ := howardAlt_spe_outcome P
  have hmem : (1, P.B 1) ∈ (howardFormAlt P.D).outcome ''
      Implementation.spe _ (howardFormAlt P.D) (howardPrefs P) :=
    ⟨_, ⟨howardPrefs_isPrefProfile P, P.howardAltSPE, hspe, rfl⟩, hout⟩
  rw [h, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  exact hne hmem.2

/-- The other reading fails on the triangle pie (an instance of `howardAlt_not_implements`). -/
theorem howardAlt_not_implements_trianglePie :
    ¬ Implementation.ExtSImplements Implementation.spe (howardProfiles trianglePie.D)
      (howardFormAlt trianglePie.D) (nashRule trianglePie.D) :=
  howardAlt_not_implements _ ⟨trianglePie, rfl⟩

end OR.NashSolution

set_option linter.style.longLine false
#print axioms OR.NashSolution.Lottery2
#print axioms OR.NashSolution.Lottery2.mk
#print axioms OR.NashSolution.Lottery2.prob
#print axioms OR.NashSolution.Lottery2.first
#print axioms OR.NashSolution.Lottery2.second
#print axioms OR.NashSolution.mix
#print axioms OR.NashSolution.sure
#print axioms OR.NashSolution.Lottery2.eu
#print axioms OR.NashSolution.eu_mix
#print axioms OR.NashSolution.eu_sure
#print axioms OR.NashSolution.eu_affine
#print axioms OR.NashSolution.EUPref
#print axioms OR.NashSolution.EUStrict
#print axioms OR.NashSolution.EUIndiff
#print axioms OR.NashSolution.euStrict_iff
#print axioms OR.NashSolution.euIndiff_iff
#print axioms OR.NashSolution.euPref_total
#print axioms OR.NashSolution.euPref_trans
#print axioms OR.NashSolution.IsBargainingData
#print axioms OR.NashSolution.BargainingProblem
#print axioms OR.NashSolution.BargainingProblem.mk
#print axioms OR.NashSolution.BargainingProblem.D
#print axioms OR.NashSolution.BargainingProblem.u
#print axioms OR.NashSolution.BargainingProblem.compact
#print axioms OR.NashSolution.BargainingProblem.continuous
#print axioms OR.NashSolution.BargainingProblem.disagree_le
#print axioms OR.NashSolution.BargainingProblem.exists_gt
#print axioms OR.NashSolution.BargainingProblem.convex
#print axioms OR.NashSolution.BargainingProblem.nonredundant
#print axioms OR.NashSolution.BargainingProblem.best
#print axioms OR.NashSolution.BargainingProblem.best_other
#print axioms OR.NashSolution.definition_300_1
#print axioms OR.NashSolution.BargainingProblem.ext_of
#print axioms OR.NashSolution.BargainingProblem.Pref
#print axioms OR.NashSolution.BargainingProblem.Strict
#print axioms OR.NashSolution.BargainingProblem.Indiff
#print axioms OR.NashSolution.BargainingProblem.pD
#print axioms OR.NashSolution.BargainingProblem.pref_iff
#print axioms OR.NashSolution.BargainingProblem.strict_iff
#print axioms OR.NashSolution.BargainingProblem.indiff_iff
#print axioms OR.NashSolution.BargainingProblem.eu_pD
#print axioms OR.NashSolution.BargainingProblem.B
#print axioms OR.NashSolution.BargainingProblem.u_le_B
#print axioms OR.NashSolution.BargainingProblem.eq_B_of_best
#print axioms OR.NashSolution.BargainingProblem.u_B_other
#print axioms OR.NashSolution.BargainingProblem.IsStronglyEfficient
#print axioms OR.NashSolution.BargainingProblem.claim_15_1_d
#print axioms OR.NashSolution.BargainingProblem.uvec
#print axioms OR.NashSolution.BargainingProblem.U
#print axioms OR.NashSolution.BargainingProblem.d
#print axioms OR.NashSolution.BargainingProblem.convex_U
#print axioms OR.NashSolution.BargainingProblem.isCompact_U
#print axioms OR.NashSolution.BargainingProblem.claim_15_1_f
#print axioms OR.NashSolution.BargainingProblem.claim_15_1_c
#print axioms OR.NashSolution.BargainingProblem.affine
#print axioms OR.NashSolution.BargainingProblem.affine_u
#print axioms OR.NashSolution.BargainingProblem.normalize
#print axioms OR.NashSolution.BargainingProblem.normalize_u
#print axioms OR.NashSolution.BargainingProblem.normalize_u_D
#print axioms OR.NashSolution.BargainingProblem.swap
#print axioms OR.NashSolution.BargainingProblem.swap_u
#print axioms OR.NashSolution.SamePrefs
#print axioms OR.NashSolution.samePrefs_affine
#print axioms OR.NashSolution.claim_15_1_e
#print axioms OR.NashSolution.samePrefs_iff_affine
#print axioms OR.NashSolution.BargainingSolution
#print axioms OR.NashSolution.IsBargainingSolution
#print axioms OR.NashSolution.definition_301_1
#print axioms OR.NashSolution.isBargainingSolution_iff_affine
#print axioms OR.NashSolution.disagreementSolution
#print axioms OR.NashSolution.disagreementSolution_isBargainingSolution
#print axioms OR.NashSolution.IsNashSolution
#print axioms OR.NashSolution.definition_301_2
#print axioms OR.NashSolution.isNashSolution_congr
#print axioms OR.NashSolution.IsNashBargainingSolution
#print axioms OR.NashSolution.IsObjection
#print axioms OR.NashSolution.IsCounterobjection
#print axioms OR.NashSolution.claim_15_2_a
#print axioms OR.NashSolution.BargainingProblem.toNTU
#print axioms OR.NashSolution.claim_15_1_a
#print axioms OR.NashSolution.toNTU_core
#print axioms OR.NashSolution.triangle
#print axioms OR.NashSolution.isCompact_triangle
#print axioms OR.NashSolution.triangleVertex
#print axioms OR.NashSolution.trianglePie
#print axioms OR.NashSolution.trianglePie_u
#print axioms OR.NashSolution.triangleHalf
#print axioms OR.NashSolution.trianglePie_isNashSolution
#print axioms OR.NashSolution.claim_15_1_g
#print axioms OR.NashSolution.exists_simpleLottery_expectedUtility
#print axioms OR.NashSolution.isClosed_le_of_sections
#print axioms OR.NashSolution.continuous_of_isClosed_levels
#print axioms OR.NashSolution.claim_15_1_b
#print axioms OR.NashSolution.claim_15_1_b_iff
#print axioms OR.NashSolution.claim_15_1_b_lottery2
#print axioms OR.NashSolution.BargainingProblem.gain
#print axioms OR.NashSolution.BargainingProblem.gain_nonneg
#print axioms OR.NashSolution.BargainingProblem.nashProduct
#print axioms OR.NashSolution.BargainingProblem.nashProduct_eq
#print axioms OR.NashSolution.BargainingProblem.continuous_nashProduct
#print axioms OR.NashSolution.BargainingProblem.convex_range_u
#print axioms OR.NashSolution.BargainingProblem.gain_pos_of_nashProduct_pos
#print axioms OR.NashSolution.BargainingProblem.exists_nashProduct_pos
#print axioms OR.NashSolution.isNashSolution_iff_gain
#print axioms OR.NashSolution.IsNashSolution.gain_pos
#print axioms OR.NashSolution.isNashSolution_iff_isMax
#print axioms OR.NashSolution.proposition_302_1_a
#print axioms OR.NashSolution.BargainingProblem.eq_of_isMax
#print axioms OR.NashSolution.BargainingProblem.existsUnique_isNashSolution
#print axioms OR.NashSolution.BargainingProblem.nashSolution
#print axioms OR.NashSolution.BargainingProblem.nashSolution_spec
#print axioms OR.NashSolution.BargainingProblem.eq_nashSolution
#print axioms OR.NashSolution.BargainingProblem.isNashSolution_iff_eq
#print axioms OR.NashSolution.BargainingProblem.nashProduct_le_nashSolution
#print axioms OR.NashSolution.nashSolution_congr
#print axioms OR.NashSolution.proposition_302_1_b
#print axioms OR.NashSolution.nashBargainingSolution
#print axioms OR.NashSolution.nashBargainingSolution_isNash
#print axioms OR.NashSolution.isNashBargainingSolution_iff
#print axioms OR.NashSolution.claim_15_2_b
#print axioms OR.NashSolution.AtLeastAsRiskAverse
#print axioms OR.NashSolution.atLeastAsRiskAverse_refl
#print axioms OR.NashSolution.claim_15_2_c
#print axioms OR.NashSolution.atLeastAsRiskAverse_iff_moreRiskAverseII
#print axioms OR.NashSolution.trianglePie_sqrt_atLeastAsRiskAverse
#print axioms OR.NashSolution.trianglePie_not_atLeastAsRiskAverse
#print axioms OR.NashSolution.proposition_304_1
#print axioms OR.NashSolution.proposition_304_1_instance
#print axioms OR.NashSolution.SatisfiesPAR
#print axioms OR.NashSolution.satisfiesPAR_iff
#print axioms OR.NashSolution.BargainingProblem.nashSolution_isStronglyEfficient
#print axioms OR.NashSolution.claim_15_3_a
#print axioms OR.NashSolution.Lottery2.map
#print axioms OR.NashSolution.Lottery2.eu_map
#print axioms OR.NashSolution.Lottery2.map_sure
#print axioms OR.NashSolution.BargainingProblem.map_pD
#print axioms OR.NashSolution.IsSymmetryFunction
#print axioms OR.NashSolution.IsSymmetric
#print axioms OR.NashSolution.definition_305_1
#print axioms OR.NashSolution.IsSymmetryFunction.involutive
#print axioms OR.NashSolution.triangleSwap
#print axioms OR.NashSolution.claim_15_3_b
#print axioms OR.NashSolution.trianglePie_isSymmetric
#print axioms OR.NashSolution.SatisfiesSYM
#print axioms OR.NashSolution.IsSymmetryFunction.isNashSolution
#print axioms OR.NashSolution.lemma_306_1
#print axioms OR.NashSolution.trianglePie_nashSolution_swap
#print axioms OR.NashSolution.IsIIAModification
#print axioms OR.NashSolution.SatisfiesIIA
#print axioms OR.NashSolution.BargainingProblem.pD_eq
#print axioms OR.NashSolution.claim_15_3_c
#print axioms OR.NashSolution.claim_15_3_d
#print axioms OR.NashSolution.fin2_eq_of_ne
#print axioms OR.NashSolution.nashSolution_eq_of_isIIAModification
#print axioms OR.NashSolution.lemma_307_1
#print axioms OR.NashSolution.stepOneProb
#print axioms OR.NashSolution.stepOneProb_val
#print axioms OR.NashSolution.proposition_307_2_step1_sum
#print axioms OR.NashSolution.proposition_307_2_step1
#print axioms OR.NashSolution.fin2_rev_ne
#print axioms OR.NashSolution.fin2_rev_eq
#print axioms OR.NashSolution.fin2_cases
#print axioms OR.NashSolution.BargainingProblem.ofOrderEquiv
#print axioms OR.NashSolution.BargainingProblem.gain_nash_pos
#print axioms OR.NashSolution.BargainingProblem.normU
#print axioms OR.NashSolution.BargainingProblem.normU_D
#print axioms OR.NashSolution.BargainingProblem.normU_nash
#print axioms OR.NashSolution.BargainingProblem.normU_nonneg
#print axioms OR.NashSolution.BargainingProblem.normU_le_iff
#print axioms OR.NashSolution.BargainingProblem.normU_eq_iff
#print axioms OR.NashSolution.BargainingProblem.continuous_normU
#print axioms OR.NashSolution.BargainingProblem.normU_convex
#print axioms OR.NashSolution.BargainingProblem.normU_sum_le
#print axioms OR.NashSolution.BargainingProblem.eu_normU
#print axioms OR.NashSolution.BargainingProblem.pref_iff_normU
#print axioms OR.NashSolution.BargainingProblem.indiff_iff_normU
#print axioms OR.NashSolution.BargainingProblem.strict_sure_iff_normU
#print axioms OR.NashSolution.BargainingProblem.normB
#print axioms OR.NashSolution.BargainingProblem.normU_le_normB
#print axioms OR.NashSolution.BargainingProblem.one_le_normB
#print axioms OR.NashSolution.BargainingProblem.normU_B_other
#print axioms OR.NashSolution.BargainingProblem.eq_B_of_normB_le
#print axioms OR.NashSolution.BargainingProblem.isStronglyEfficient_iff_normU
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_spec
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_le_two_sub
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_nonneg
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_one
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_normB
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_anti
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_concave
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_strictAnti
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_attained
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_of_efficient
#print axioms OR.NashSolution.BargainingProblem.efficient_of_paretoFrontier
#print axioms OR.NashSolution.BargainingProblem.exists_efficient_indiff
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_right
#print axioms OR.NashSolution.BargainingProblem.paretoFrontier_left
#print axioms OR.NashSolution.BargainingProblem.continuousOn_paretoFrontier
#print axioms OR.NashSolution.BargainingProblem.step2Util
#print axioms OR.NashSolution.BargainingProblem.step2U
#print axioms OR.NashSolution.BargainingProblem.step2Util_of_le_one
#print axioms OR.NashSolution.BargainingProblem.step2Util_of_one_le
#print axioms OR.NashSolution.BargainingProblem.le_step2Util
#print axioms OR.NashSolution.BargainingProblem.step2Util_strictMonoOn
#print axioms OR.NashSolution.BargainingProblem.step2U_le_iff
#print axioms OR.NashSolution.BargainingProblem.step2U_D
#print axioms OR.NashSolution.BargainingProblem.step2U_nash
#print axioms OR.NashSolution.BargainingProblem.normU_le_step2U
#print axioms OR.NashSolution.BargainingProblem.step2U_eq_normU
#print axioms OR.NashSolution.BargainingProblem.normU_le_one_of_step2U
#print axioms OR.NashSolution.BargainingProblem.step2U_nonneg
#print axioms OR.NashSolution.BargainingProblem.continuous_step2U
#print axioms OR.NashSolution.BargainingProblem.normU_lower
#print axioms OR.NashSolution.BargainingProblem.normU_comprehensive
#print axioms OR.NashSolution.BargainingProblem.step2U_surj_of_one_le
#print axioms OR.NashSolution.BargainingProblem.step2U_surj
#print axioms OR.NashSolution.BargainingProblem.step2U_sum_le_aux
#print axioms OR.NashSolution.BargainingProblem.step2U_sum_le
#print axioms OR.NashSolution.BargainingProblem.step2U_convex
#print axioms OR.NashSolution.BargainingProblem.step2Problem
#print axioms OR.NashSolution.BargainingProblem.step2Problem_u
#print axioms OR.NashSolution.BargainingProblem.midBound
#print axioms OR.NashSolution.BargainingProblem.midBound_of_le_one
#print axioms OR.NashSolution.BargainingProblem.midBound_of_one_le
#print axioms OR.NashSolution.BargainingProblem.midBound_le
#print axioms OR.NashSolution.BargainingProblem.midBound_concave_aux
#print axioms OR.NashSolution.BargainingProblem.midBound_concave
#print axioms OR.NashSolution.BargainingProblem.step2U_one_le_midBound
#print axioms OR.NashSolution.BargainingProblem.mid_surj
#print axioms OR.NashSolution.BargainingProblem.mid_convex
#print axioms OR.NashSolution.BargainingProblem.step2Mid
#print axioms OR.NashSolution.BargainingProblem.step2Mid_u0
#print axioms OR.NashSolution.BargainingProblem.step2Mid_u1
#print axioms OR.NashSolution.BargainingProblem.isIIAModification_step2
#print axioms OR.NashSolution.IsStep2Modification
#print axioms OR.NashSolution.BargainingProblem.indiff_pD_nash_iff
#print axioms OR.NashSolution.BargainingProblem.step2Problem_isStep2Modification
#print axioms OR.NashSolution.BargainingProblem.samePrefs_step2Problem
#print axioms OR.NashSolution.claim_15_3_e
#print axioms OR.NashSolution.claim_15_3_f
#print axioms OR.NashSolution.BargainingProblem.step2U_swap_exists
#print axioms OR.NashSolution.BargainingProblem.step2Swap
#print axioms OR.NashSolution.BargainingProblem.step2Swap_spec
#print axioms OR.NashSolution.BargainingProblem.step2Swap_u
#print axioms OR.NashSolution.claim_15_3_g
#print axioms OR.NashSolution.claim_15_3_h
#print axioms OR.NashSolution.proposition_307_2_step2
#print axioms OR.NashSolution.proposition_307_2
#print axioms OR.NashSolution.nashBargainingSolution_axioms
#print axioms OR.NashSolution.sqrtPieU
#print axioms OR.NashSolution.sqrtPieU_zero
#print axioms OR.NashSolution.sqrtPieU_one
#print axioms OR.NashSolution.continuous_sqrtPieU
#print axioms OR.NashSolution.sqrtPieU_le_iff
#print axioms OR.NashSolution.sqrtPieU_convex
#print axioms OR.NashSolution.sqrtPie
#print axioms OR.NashSolution.sqrtPie_u
#print axioms OR.NashSolution.sqrtPie_D
#print axioms OR.NashSolution.sqrtPie_u_zero
#print axioms OR.NashSolution.sqrtPie_u_one
#print axioms OR.NashSolution.sqrtThird
#print axioms OR.NashSolution.trianglePie_u_sqrtThird_zero
#print axioms OR.NashSolution.trianglePie_u_sqrtThird_one
#print axioms OR.NashSolution.sqrtPie_isNashSolution
#print axioms OR.NashSolution.proposition_304_1_strict_instance
#print axioms OR.NashSolution.proposition_304_1_sqrtPie
#print axioms OR.NashSolution.NashProblem
#print axioms OR.NashSolution.NashProblem.mk
#print axioms OR.NashSolution.NashProblem.U
#print axioms OR.NashSolution.NashProblem.d
#print axioms OR.NashSolution.NashProblem.compact
#print axioms OR.NashSolution.NashProblem.convex
#print axioms OR.NashSolution.NashProblem.d_mem
#print axioms OR.NashSolution.NashProblem.nondeg
#print axioms OR.NashSolution.wprod
#print axioms OR.NashSolution.wprod_one
#print axioms OR.NashSolution.wprod_pos
#print axioms OR.NashSolution.wprod_nonneg
#print axioms OR.NashSolution.wprod_eq_zero
#print axioms OR.NashSolution.wprod_le_wprod
#print axioms OR.NashSolution.log_wprod
#print axioms OR.NashSolution.IsWPoint
#print axioms OR.NashSolution.NashProblem.hull
#print axioms OR.NashSolution.NashProblem.hull_d
#print axioms OR.NashSolution.NashProblem.mem_hull_iff
#print axioms OR.NashSolution.NashProblem.subset_hull
#print axioms OR.NashSolution.isWPoint_of_isNashPoint
#print axioms OR.NashSolution.isNashPoint_of_isWPoint
#print axioms OR.NashSolution.exists_isWPoint
#print axioms OR.NashSolution.isWPoint_unique
#print axioms OR.NashSolution.IsWPoint.d_lt
#print axioms OR.NashSolution.wPoint
#print axioms OR.NashSolution.wPoint_spec
#print axioms OR.NashSolution.wPoint_eq
#print axioms OR.NashSolution.IsNashPt
#print axioms OR.NashSolution.isNashPt_iff
#print axioms OR.NashSolution.nashPt
#print axioms OR.NashSolution.nashPt_spec
#print axioms OR.NashSolution.nashPt_eq
#print axioms OR.NashSolution.nashPt_d_lt
#print axioms OR.NashSolution.NashProblem.affine
#print axioms OR.NashSolution.isNashPt_affine
#print axioms OR.NashSolution.IsNMSolution
#print axioms OR.NashSolution.NMPareto
#print axioms OR.NashSolution.NMSymmetric
#print axioms OR.NashSolution.NMCovariant
#print axioms OR.NashSolution.NMIIA
#print axioms OR.NashSolution.nashPt_isNMSolution
#print axioms OR.NashSolution.nashPt_pareto
#print axioms OR.NashSolution.nashPt_symmetric
#print axioms OR.NashSolution.nashPt_covariant
#print axioms OR.NashSolution.nashPt_IIA
#print axioms OR.NashSolution.exercise_309_1_a
#print axioms OR.NashSolution.symBox
#print axioms OR.NashSolution.nm_eq_nashPt_of_symBox
#print axioms OR.NashSolution.exercise_309_1_b
#print axioms OR.NashSolution.claim_15_3_j
#print axioms OR.NashSolution.exercise_309_1
#print axioms OR.NashSolution.belowVertices
#print axioms OR.NashSolution.half_mem_belowHull
#print axioms OR.NashSolution.zero_mem_belowHull
#print axioms OR.NashSolution.belowExample
#print axioms OR.NashSolution.belowExample_sum_le
#print axioms OR.NashSolution.exercise_309_1_printed_false
#print axioms OR.NashSolution.nashModel_degenerate
#print axioms OR.NashSolution.BargainingProblem.toNashProblem
#print axioms OR.NashSolution.uvec_nashSolution
#print axioms OR.NashSolution.disagreementSolution_SYM
#print axioms OR.NashSolution.disagreementSolution_IIA
#print axioms OR.NashSolution.trianglePie_nashSolution
#print axioms OR.NashSolution.claim_15_3_i
#print axioms OR.NashSolution.BargainingProblem.affine_of_pref_iff
#print axioms OR.NashSolution.isSymmetryFunction_iff_affine
#print axioms OR.NashSolution.isIIAModification_gain_le
#print axioms OR.NashSolution.SatisfiesStrictIR
#print axioms OR.NashSolution.nashBargainingSolution_strictIR
#print axioms OR.NashSolution.kapG
#print axioms OR.NashSolution.kapH
#print axioms OR.NashSolution.kapG_kapH
#print axioms OR.NashSolution.kapH_kapG
#print axioms OR.NashSolution.kapG_strictMono
#print axioms OR.NashSolution.kapH_strictMono
#print axioms OR.NashSolution.kapG_le
#print axioms OR.NashSolution.kapG_of_le
#print axioms OR.NashSolution.kapG_nonneg
#print axioms OR.NashSolution.kapH_nonneg
#print axioms OR.NashSolution.kapG_zero
#print axioms OR.NashSolution.kapH_zero
#print axioms OR.NashSolution.kapG_two_sub
#print axioms OR.NashSolution.kapG_concave
#print axioms OR.NashSolution.eu_const_mul
#print axioms OR.NashSolution.BargainingProblem.kapU
#print axioms OR.NashSolution.BargainingProblem.kapU_zero
#print axioms OR.NashSolution.BargainingProblem.kapU_one
#print axioms OR.NashSolution.BargainingProblem.continuous_kapU
#print axioms OR.NashSolution.BargainingProblem.kapU_le_iff
#print axioms OR.NashSolution.BargainingProblem.kapU_convex
#print axioms OR.NashSolution.BargainingProblem.kapProblem
#print axioms OR.NashSolution.BargainingProblem.kapProblem_u
#print axioms OR.NashSolution.BargainingProblem.kapProblem_D
#print axioms OR.NashSolution.BargainingProblem.step2U_eq_of
#print axioms OR.NashSolution.BargainingProblem.kapSwap_exists
#print axioms OR.NashSolution.BargainingProblem.kapSwap
#print axioms OR.NashSolution.BargainingProblem.kapSwap_spec
#print axioms OR.NashSolution.BargainingProblem.kapSwap_isSymmetryFunction
#print axioms OR.NashSolution.BargainingProblem.kap_isIIAModification
#print axioms OR.NashSolution.step2Problem_eq_of_strictIR
#print axioms OR.NashSolution.strictIR_characterization
#print axioms OR.NashSolution.exercise_309_2_printed_false
#print axioms OR.NashSolution.exercise_309_2
#print axioms OR.NashSolution.gain_cross_of_euPref
#print axioms OR.NashSolution.IsSymmetryFunction.gain_map
#print axioms OR.NashSolution.IsIIAModification.gain_le
#print axioms OR.NashSolution.IsIIAModification.gain_other
#print axioms OR.NashSolution.asymW
#print axioms OR.NashSolution.asymW_pos
#print axioms OR.NashSolution.BargainingProblem.asymProduct
#print axioms OR.NashSolution.BargainingProblem.asymProduct_eq_wprod
#print axioms OR.NashSolution.BargainingProblem.IsAsymNash
#print axioms OR.NashSolution.BargainingProblem.isAsymNash_iff_isWPoint
#print axioms OR.NashSolution.BargainingProblem.existsUnique_isAsymNash
#print axioms OR.NashSolution.BargainingProblem.asymNash
#print axioms OR.NashSolution.BargainingProblem.asymNash_spec
#print axioms OR.NashSolution.BargainingProblem.eq_asymNash
#print axioms OR.NashSolution.BargainingProblem.gain_asymNash_pos
#print axioms OR.NashSolution.asymNashSolution
#print axioms OR.NashSolution.asymProduct_samePrefs
#print axioms OR.NashSolution.exercise_310_1_i
#print axioms OR.NashSolution.exercise_310_1_ii
#print axioms OR.NashSolution.exercise_310_1_iii
#print axioms OR.NashSolution.uvec_asymNash
#print axioms OR.NashSolution.triangleAsym
#print axioms OR.NashSolution.trianglePie_asymProduct
#print axioms OR.NashSolution.half_lt_asym
#print axioms OR.NashSolution.trianglePie_asymNash_ne
#print axioms OR.NashSolution.exercise_310_1_iv
#print axioms OR.NashSolution.exercise_310_1
#print axioms OR.NashSolution.BargainingProblem.gain_B_pos
#print axioms OR.NashSolution.BargainingProblem.IsKS
#print axioms OR.NashSolution.BargainingProblem.isKS_unique
#print axioms OR.NashSolution.BargainingProblem.ideal_hull
#print axioms OR.NashSolution.BargainingProblem.idealGap_hull
#print axioms OR.NashSolution.BargainingProblem.exists_isKS_uvec
#print axioms OR.NashSolution.BargainingProblem.existsUnique_isKS
#print axioms OR.NashSolution.BargainingProblem.ksPoint
#print axioms OR.NashSolution.BargainingProblem.ksPoint_spec
#print axioms OR.NashSolution.BargainingProblem.eq_ksPoint
#print axioms OR.NashSolution.BargainingProblem.uvec_ksPoint
#print axioms OR.NashSolution.ksSolution
#print axioms OR.NashSolution.isStronglyEfficient_congr
#print axioms OR.NashSolution.isKS_congr
#print axioms OR.NashSolution.exercise_310_2_i
#print axioms OR.NashSolution.exercise_310_2_iii
#print axioms OR.NashSolution.exercise_310_2_ii
#print axioms OR.NashSolution.kite
#print axioms OR.NashSolution.isCompact_kite
#print axioms OR.NashSolution.kiteB0
#print axioms OR.NashSolution.kiteB1
#print axioms OR.NashSolution.kite_le
#print axioms OR.NashSolution.kite_best0
#print axioms OR.NashSolution.kite_best1
#print axioms OR.NashSolution.kitePie
#print axioms OR.NashSolution.kitePie_u
#print axioms OR.NashSolution.kitePie_gain
#print axioms OR.NashSolution.kitePie_B0
#print axioms OR.NashSolution.kitePie_B1
#print axioms OR.NashSolution.kiteOne
#print axioms OR.NashSolution.kiteKS
#print axioms OR.NashSolution.kitePie_nashSolution
#print axioms OR.NashSolution.kitePie_ksPoint
#print axioms OR.NashSolution.exercise_310_2_iv
#print axioms OR.NashSolution.exercise_310_2
#print axioms OR.NashSolution.claim_15_3_k
#print axioms OR.NashSolution.claim_15_N_a
#print axioms OR.NashSolution.claim_15_N_b
#print axioms OR.NashSolution.StrongIRBS
#print axioms OR.NashSolution.StrongParetoBS
#print axioms OR.NashSolution.StrongIRBS.indivRational
#print axioms OR.NashSolution.StrongParetoBS.paretoBS
#print axioms OR.NashSolution.unitHalfSpace
#print axioms OR.NashSolution.unitHalfSpace_U
#print axioms OR.NashSolution.unitHalfSpace_d
#print axioms OR.NashSolution.exists_unitHalfSpace_eq
#print axioms OR.NashSolution.nashSol_asymW_unitHalfSpace
#print axioms OR.NashSolution.eq_nashSol_asymW_of_unitHalfSpace
#print axioms OR.NashSolution.nashSol_asymW_strongIR
#print axioms OR.NashSolution.nashSol_asymW_strongPareto
#print axioms OR.NashSolution.claim_15_N_b_roth
#print axioms OR.NashSolution.claim_15_N_b_roth_strongPareto
#print axioms OR.NashSolution.claim_15_N_b_kalai
#print axioms OR.NashSolution.claim_15_N_b_kalai_iff
#print axioms OR.NashSolution.dict_isCompact_ir
#print axioms OR.NashSolution.dictB
#print axioms OR.NashSolution.dictB_spec
#print axioms OR.NashSolution.dictB_eq_of
#print axioms OR.NashSolution.dictB_ge
#print axioms OR.NashSolution.dictB_translate
#print axioms OR.NashSolution.dictB_scale
#print axioms OR.NashSolution.dictWeak
#print axioms OR.NashSolution.dictWeak_isBargainingSolution
#print axioms OR.NashSolution.dictWeak_IUO
#print axioms OR.NashSolution.dictWeak_IUU
#print axioms OR.NashSolution.dictWeak_paretoBS
#print axioms OR.NashSolution.dictWeak_indivRational
#print axioms OR.NashSolution.dictWeak_IIA
#print axioms OR.NashSolution.dictWeak_kalaiAxioms
#print axioms OR.NashSolution.dictB_unitHalfSpace
#print axioms OR.NashSolution.dictWeak_unitHalfSpace
#print axioms OR.NashSolution.dictWeak_not_strongIR
#print axioms OR.NashSolution.unitBox
#print axioms OR.NashSolution.unitBox_U
#print axioms OR.NashSolution.unitBox_d
#print axioms OR.NashSolution.dictB_unitBox
#print axioms OR.NashSolution.dictWeak_unitBox
#print axioms OR.NashSolution.dictWeak_not_strongPareto
#print axioms OR.NashSolution.ne_nashSol_asymW_of_unitHalfSpace
#print axioms OR.NashSolution.dictWeak_ne_nashSol_asymW
#print axioms OR.NashSolution.claim_15_N_b_weakIR_dictator
#print axioms OR.NashSolution.dict_isCompact_top
#print axioms OR.NashSolution.dictC
#print axioms OR.NashSolution.dictC_spec
#print axioms OR.NashSolution.dictC_eq_of
#print axioms OR.NashSolution.dictC_translate
#print axioms OR.NashSolution.dictC_scale
#print axioms OR.NashSolution.dictLex
#print axioms OR.NashSolution.dictLex_indivRational
#print axioms OR.NashSolution.dictLex_isBargainingSolution
#print axioms OR.NashSolution.dictLex_IUO
#print axioms OR.NashSolution.dictLex_IUU
#print axioms OR.NashSolution.dictLex_strongPareto
#print axioms OR.NashSolution.dictLex_paretoBS
#print axioms OR.NashSolution.dictLex_IIA
#print axioms OR.NashSolution.dictLex_kalaiAxioms
#print axioms OR.NashSolution.dictC_unitHalfSpace
#print axioms OR.NashSolution.dictLex_unitHalfSpace
#print axioms OR.NashSolution.dictC_unitBox
#print axioms OR.NashSolution.dictLex_unitBox
#print axioms OR.NashSolution.dictLex_not_strongIR
#print axioms OR.NashSolution.dictLex_ne_nashSol_asymW
#print axioms OR.NashSolution.dictWeak_ne_dictLex
#print axioms OR.NashSolution.claim_15_N_b_strongPareto_dictator
#print axioms OR.NashSolution.claim_15_N_b_dictators_ne
#print axioms OR.NashSolution.BargainingProblem.gain_lt_gain_iff
#print axioms OR.NashSolution.BargainingProblem.gain_eq_gain_iff
#print axioms OR.NashSolution.BargainingProblem.bkEfficient_gain_iff
#print axioms OR.NashSolution.BargainingProblem.continuous_uvec
#print axioms OR.NashSolution.BargainingProblem.uvec_injective
#print axioms OR.NashSolution.BargainingProblem.isClosedEmbedding_uvec
#print axioms OR.NashSolution.BargainingProblem.preconnectedSpace
#print axioms OR.NashSolution.BargainingProblem.nontrivial
#print axioms OR.NashSolution.BargainingProblem.continuous_gain
#print axioms OR.NashSolution.BargainingProblem.bkHyp
#print axioms OR.NashSolution.BargainingProblem.gain_eq_normU_mul
#print axioms OR.NashSolution.BargainingProblem.bkEq130_iff_normU
#print axioms OR.NashSolution.BargainingProblem.contProb
#print axioms OR.NashSolution.BargainingProblem.bkEq130_iff_indiff
#print axioms OR.NashSolution.BargainingProblem.frontier_zero_pos
#print axioms OR.NashSolution.BargainingProblem.frontier_three
#print axioms OR.NashSolution.BargainingProblem.normU_one_eq_frontier
#print axioms OR.NashSolution.BargainingProblem.frontier_root_lt_false
#print axioms OR.NashSolution.BargainingProblem.frontier_root_unique
#print axioms OR.NashSolution.BargainingProblem.exists_bkPair
#print axioms OR.NashSolution.BargainingProblem.bkPair_unique
#print axioms OR.NashSolution.BargainingProblem.bkPair
#print axioms OR.NashSolution.BargainingProblem.bkPair_spec
#print axioms OR.NashSolution.BargainingProblem.bkHyp_unique_pair
#print axioms OR.NashSolution.claim_15_4_b
#print axioms OR.NashSolution.BargainingProblem.one_le_normU_of_pair
#print axioms OR.NashSolution.BargainingProblem.bkPair_bounds
#print axioms OR.NashSolution.BargainingProblem.bkPair_normU_mem
#print axioms OR.NashSolution.claim_15_4_c
#print axioms OR.NashSolution.claim_15_4_c_printed_false
#print axioms OR.NashSolution.claim_15_4_a
#print axioms OR.NashSolution.claim_15_4_a_start
#print axioms OR.NashSolution.BargainingProblem.tendsto_nash_of_normU
#print axioms OR.NashSolution.bkProb_comap_neBot
#print axioms OR.NashSolution.proposition_310_3
#print axioms OR.NashSolution.claim_15_5_a
#print axioms OR.NashSolution.lotCanon
#print axioms OR.NashSolution.lotProb
#print axioms OR.NashSolution.lotCanon_eq_iff
#print axioms OR.NashSolution.lotCanon_one
#print axioms OR.NashSolution.lotEU
#print axioms OR.NashSolution.lotEU_eq
#print axioms OR.NashSolution.lotEU_canon
#print axioms OR.NashSolution.howardPrefs
#print axioms OR.NashSolution.howardPrefs_iff
#print axioms OR.NashSolution.howardPrefs_isPrefProfile
#print axioms OR.NashSolution.howardProfiles
#print axioms OR.NashSolution.nashRule
#print axioms OR.NashSolution.nashRule_howardPrefs
#print axioms OR.NashSolution.HowardAct
#print axioms OR.NashSolution.howardTree
#print axioms OR.NashSolution.howardTree_mem0
#print axioms OR.NashSolution.howardTree_mem1
#print axioms OR.NashSolution.howardTree_mem2
#print axioms OR.NashSolution.howardTree_mem3
#print axioms OR.NashSolution.howardTree_nt0
#print axioms OR.NashSolution.howardTree_nt1
#print axioms OR.NashSolution.howardTree_nt2
#print axioms OR.NashSolution.howardTree_terminal
#print axioms OR.NashSolution.howardTree_act0
#print axioms OR.NashSolution.howardTree_act1
#print axioms OR.NashSolution.howardTree_act2
#print axioms OR.NashSolution.howardTree_nonterminal
#print axioms OR.NashSolution.howardTree_hasFiniteHorizon
#print axioms OR.NashSolution.howardOutcome
#print axioms OR.NashSolution.howardGameForm
#print axioms OR.NashSolution.sqProb
#print axioms OR.NashSolution.howardOut
#print axioms OR.NashSolution.howardForm
#print axioms OR.NashSolution.decY
#print axioms OR.NashSolution.decXP
#print axioms OR.NashSolution.decB
#print axioms OR.NashSolution.howardY
#print axioms OR.NashSolution.howardR
#print axioms OR.NashSolution.howardC
#print axioms OR.NashSolution.howard_act0
#print axioms OR.NashSolution.howard_act1
#print axioms OR.NashSolution.howard_act2
#print axioms OR.NashSolution.howard_outcome3
#print axioms OR.NashSolution.howard_outcome2
#print axioms OR.NashSolution.howard_outcome1
#print axioms OR.NashSolution.howard_outcome0
#print axioms OR.NashSolution.howard_isSPE_iff
#print axioms OR.NashSolution.howard_isSPE_iff_gain
#print axioms OR.NashSolution.BargainingProblem.howardGain
#print axioms OR.NashSolution.BargainingProblem.lotCanon_gain
#print axioms OR.NashSolution.BargainingProblem.howardOut_gain
#print axioms OR.NashSolution.BargainingProblem.howardGain_nonneg
#print axioms OR.NashSolution.BargainingProblem.nashSolution_ne_D
#print axioms OR.NashSolution.BargainingProblem.howard_sup_le
#print axioms OR.NashSolution.BargainingProblem.howard_offer_nash
#print axioms OR.NashSolution.BargainingProblem.howard_bound_le
#print axioms OR.NashSolution.BargainingProblem.howard_bound_gt
#print axioms OR.NashSolution.BargainingProblem.eq_nash_of_le_nashProduct
#print axioms OR.NashSolution.BargainingProblem.howard_continuation
#print axioms OR.NashSolution.BargainingProblem.howard_continuation_nash
#print axioms OR.NashSolution.howardChoice
#print axioms OR.NashSolution.howardProfile
#print axioms OR.NashSolution.howardY_profile
#print axioms OR.NashSolution.howardR_profile
#print axioms OR.NashSolution.howardC_profile
#print axioms OR.NashSolution.BargainingProblem.acceptProb
#print axioms OR.NashSolution.BargainingProblem.acceptProb_nonneg
#print axioms OR.NashSolution.BargainingProblem.acceptProb_le_one
#print axioms OR.NashSolution.BargainingProblem.acceptProb_mul_le
#print axioms OR.NashSolution.BargainingProblem.le_acceptProb
#print axioms OR.NashSolution.BargainingProblem.continuous_acceptProb
#print axioms OR.NashSolution.BargainingProblem.exists_bestOffer
#print axioms OR.NashSolution.BargainingProblem.bestOffer
#print axioms OR.NashSolution.BargainingProblem.howardR₀
#print axioms OR.NashSolution.BargainingProblem.howardC₀
#print axioms OR.NashSolution.BargainingProblem.howardC₀_eq_true_iff
#print axioms OR.NashSolution.BargainingProblem.howardC₀_stage3
#print axioms OR.NashSolution.BargainingProblem.howardC₀_stage2
#print axioms OR.NashSolution.BargainingProblem.howardSPE
#print axioms OR.NashSolution.howardForm_isSPE_iff
#print axioms OR.NashSolution.exercise_312_2
#print axioms OR.NashSolution.proposition_312_1
#print axioms OR.NashSolution.howardOutAlt
#print axioms OR.NashSolution.howardFormAlt
#print axioms OR.NashSolution.BargainingProblem.howardGainAlt
#print axioms OR.NashSolution.BargainingProblem.howardOutAlt_gain
#print axioms OR.NashSolution.BargainingProblem.howardAltSPE
#print axioms OR.NashSolution.howardAlt_spe_outcome
#print axioms OR.NashSolution.howardAlt_not_implements
#print axioms OR.NashSolution.howardAlt_not_implements_trianglePie
