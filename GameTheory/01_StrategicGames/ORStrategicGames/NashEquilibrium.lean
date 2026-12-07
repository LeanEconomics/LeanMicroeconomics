/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.Basic
import MWGSimultaneousMoveGames.ExercisesBD
import Mathlib.Data.EReal.Basic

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
