/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Combination
import ChoiceUnderUncertainty.MixtureRepresentation
import MWGChoiceUnderUncertainty.ExpectedUtilityTheorem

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
