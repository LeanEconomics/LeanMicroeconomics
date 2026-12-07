import ORCore.Basic
import MWGCoreFoundations.ShapleyValue
import Mathlib.Algebra.BigOperators.Expect
import ORStableSetsNucleolus.NucleolusExercises
import ORStableSetsNucleolus.BargainingSet
import ORCore.Examples
import ORCore.Exercises13_2
import MWGCoreFoundations.ShapleyExamples
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Values, balanced contributions and the Shapley value (O&R, §14.4.1, pp. 289–291)

TU games are project 13's `OR.Core.TUGame U` (players `N : Finset U`, worth
`v : Finset U → ℝ` on all finite sets, `v ∅ = 0`).

* A *value* (claim 14.4 b) is a map `ψ : TUGame U → U → ℝ`, defined on games with every finite
  player set, that is efficient: `∑_{i∈N} ψᵢ(N, v) = v(N)` (`IsValue`).
* The subgame `⟨S, v^S⟩` (claim 14.4 c) is `subgame G S = {G with N := S}`: the worth function
  is unchanged, so `v^S(T) = v(T)` for `T ⊆ S`.
* Objections and counterobjections of the two types (claim 14.4 d); the balanced contributions
  property (**Definition 291.1**); a value assigns to a game a profile at which every objection
  has a counterobjection iff it has balanced contributions at that game (claim 14.4 f, both
  directions, gamewise and for all games).
* Marginal contributions `Δᵢ(S) = v(S ∪ {i}) − v(S)` (claim 14.4 g); orderings of `N` are
  bijections `N ≃ Fin |N|` (positions), `Sᵢ(R)` the predecessors of `i`; the **Shapley value**
  (**Definition 291.2**) `φᵢ(N, v) = (1/|N|!) ∑_R Δᵢ(Sᵢ(R))` (`shapley`, `0` off `N`).
* Bridge: `φ` is MWG 22's `WelfareBargaining.shapley` of the relabelled game `G.toMWG`
  (`shapley_labelEmb`, `shapley_eq_mwg`). Through MWG 18's (18.AA.4) we obtain the subset formula
  `φᵢ = ∑_{S ⊆ N∖{i}} |S|!(|N|−|S|−1)!/|N|! · Δᵢ(S)` (`shapley_eq_sum_subsets`).
* `φᵢ` is the expected marginal contribution under the uniform distribution over orderings
  (claim 14.4 h); marginal contributions along every ordering add up to `v(N)`, so `φ` is a
  value (claim 14.4 i).

Claims 14.4 a and e are verbal.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u}

/-! ### Values and subgames (claims 14.4 b–c) -/

/-- **Claim** (O&R, §14.4.1, p. 290). A *value*: a function assigning to every TU game a
feasible (efficient) payoff profile, `∑_{i∈N} ψᵢ(N, v) = v(N)`. -/
def IsValue (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, ∑ i ∈ G.N, ψ G i = G.v G.N

/-- **Claim** (O&R, §14.4.1, p. 290). A value assigns to every game a feasible payoff profile
(in the sense of Definition 258.2). -/
theorem claim_14_4_b (ψ : TUGame U → U → ℝ) : IsValue ψ ↔ ∀ G : TUGame U, G.IsFeasible (ψ G) :=
  Iff.rfl

/-- **Claim** (O&R, §14.4.1, p. 290). The subgame `⟨S, v^S⟩` of `⟨N, v⟩`: players `S`, same
worth function. -/
def subgame (G : TUGame U) (S : Finset U) : TUGame U :=
  { G with N := S }

/-- The players of the subgame. -/
@[simp]
theorem subgame_N (G : TUGame U) (S : Finset U) : (subgame G S).N = S := rfl

/-- The worth function of the subgame is that of the game. -/
@[simp]
theorem subgame_v (G : TUGame U) (S : Finset U) : (subgame G S).v = G.v := rfl

/-- **Claim** (O&R, §14.4.1, p. 290). The subgame `⟨S, v^S⟩` has player set `S` and
`v^S(T) = v(T)` for every `T ⊆ S`. -/
theorem claim_14_4_c (G : TUGame U) (S : Finset U) :
    (subgame G S).N = S ∧ ∀ T ⊆ S, (subgame G S).v T = G.v T :=
  ⟨rfl, fun _ _ => rfl⟩

/-! ### Objections and counterobjections (claims 14.4 d–f), Definition 291.1 -/

variable [DecidableEq U]

/-- **Claim** (O&R, §14.4.1, p. 290). Objection of the first type of `i` against `j` to `x`:
if `i` leaves, `j` gets `ψⱼ(N∖{i}, v^{N∖{i}})` instead of the larger `xⱼ`. -/
def IsObjectionOne (ψ : TUGame U → U → ℝ) (G : TUGame U) (x : U → ℝ) (i j : U) : Prop :=
  ψ (subgame G (G.N.erase i)) j < x j

/-- **Claim** (O&R, §14.4.1, p. 290). Objection of the second type of `i` against `j` to `x`:
if `j` is excluded, `i` gets `ψᵢ(N∖{j}, v^{N∖{j}})` instead of the smaller `xᵢ`. -/
def IsObjectionTwo (ψ : TUGame U → U → ℝ) (G : TUGame U) (x : U → ℝ) (i j : U) : Prop :=
  x i < ψ (subgame G (G.N.erase j)) i

/-- **Claim** (O&R, §14.4.1, p. 290). Counterobjection of `j` to an objection of the first type
of `i`: `xᵢ − ψᵢ(N∖{j}) ≥ xⱼ − ψⱼ(N∖{i})`. -/
def IsCounterobjectionOne (ψ : TUGame U → U → ℝ) (G : TUGame U) (x : U → ℝ) (i j : U) :
    Prop :=
  x j - ψ (subgame G (G.N.erase i)) j ≤ x i - ψ (subgame G (G.N.erase j)) i

/-- **Claim** (O&R, §14.4.1, p. 290). Counterobjection of `j` to an objection of the second type
of `i`: `ψⱼ(N∖{i}) − xⱼ ≥ ψᵢ(N∖{j}) − xᵢ`. -/
def IsCounterobjectionTwo (ψ : TUGame U → U → ℝ) (G : TUGame U) (x : U → ℝ) (i j : U) :
    Prop :=
  ψ (subgame G (G.N.erase j)) i - x i ≤ ψ (subgame G (G.N.erase i)) j - x j

/-- **Claim** (O&R, §14.4.1, p. 290). For every objection of any player `i` against any other
player `j` to `x` there is a counterobjection of `j`. -/
def HasCounterobjections (ψ : TUGame U → U → ℝ) (G : TUGame U) (x : U → ℝ) : Prop :=
  ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j →
    (IsObjectionOne ψ G x i j → IsCounterobjectionOne ψ G x i j) ∧
      (IsObjectionTwo ψ G x i j → IsCounterobjectionTwo ψ G x i j)

/-- **Claim** (O&R, §14.4.1, p. 290). The objections and counterobjections, written out. -/
theorem claim_14_4_d (ψ : TUGame U → U → ℝ) (G : TUGame U) (x : U → ℝ) :
    HasCounterobjections ψ G x ↔ ∀ i ∈ G.N, ∀ j ∈ G.N, i ≠ j →
      (ψ (subgame G (G.N.erase i)) j < x j →
        x j - ψ (subgame G (G.N.erase i)) j ≤ x i - ψ (subgame G (G.N.erase j)) i) ∧
      (x i < ψ (subgame G (G.N.erase j)) i →
        ψ (subgame G (G.N.erase j)) i - x i ≤ ψ (subgame G (G.N.erase i)) j - x j) :=
  Iff.rfl

/-- **Definition 291.1** (O&R, p. 291), at one game: `ψᵢ(N, v) − ψᵢ(N∖{j}, v^{N∖{j}}) =
ψⱼ(N, v) − ψⱼ(N∖{i}, v^{N∖{i}})` for all `i, j ∈ N`. -/
def BalancedContributionsAt (ψ : TUGame U → U → ℝ) (G : TUGame U) : Prop :=
  ∀ i ∈ G.N, ∀ j ∈ G.N,
    ψ G i - ψ (subgame G (G.N.erase j)) i = ψ G j - ψ (subgame G (G.N.erase i)) j

/-- **Definition 291.1** (O&R, p. 291). A value has the *balanced contributions property* if the
balanced contributions equations hold in every TU game. -/
def HasBalancedContributions (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, BalancedContributionsAt ψ G

/-- **Definition 291.1** (O&R, p. 291), name of the book item. -/
theorem definition_291_1 (ψ : TUGame U → U → ℝ) :
    HasBalancedContributions ψ ↔ ∀ G : TUGame U, ∀ i ∈ G.N, ∀ j ∈ G.N,
      ψ G i - ψ (subgame G (G.N.erase j)) i = ψ G j - ψ (subgame G (G.N.erase i)) j :=
  Iff.rfl

/-- The balanced contributions equations are trivial for `i = j`. -/
theorem balancedContributionsAt_self (ψ : TUGame U → U → ℝ) (G : TUGame U) (i : U) :
    ψ G i - ψ (subgame G (G.N.erase i)) i = ψ G i - ψ (subgame G (G.N.erase i)) i := rfl

/-- The zero map has balanced contributions (an instance of the predicate; it is not a value). -/
theorem hasBalancedContributions_zero :
    HasBalancedContributions (fun (_ : TUGame U) (_ : U) => (0 : ℝ)) :=
  fun _ _ _ _ _ => rfl

/-- **Claim** (O&R, §14.4.1, p. 291), at one game. The profile `x = ψ(N, v)` has a
counterobjection to every objection iff `ψ` has balanced contributions at `⟨N, v⟩`. -/
theorem claim_14_4_f_game (ψ : TUGame U → U → ℝ) (G : TUGame U) :
    HasCounterobjections ψ G (ψ G) ↔ BalancedContributionsAt ψ G := by
  constructor
  · intro h i hi j hj
    by_cases hij : i = j
    · subst hij
      rfl
    obtain ⟨h1, h2⟩ := h i hi j hj hij
    obtain ⟨h3, h4⟩ := h j hj i hi (Ne.symm hij)
    simp only [IsObjectionOne, IsObjectionTwo, IsCounterobjectionOne,
      IsCounterobjectionTwo] at h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases lt_or_ge (ψ (subgame G (G.N.erase i)) j) (ψ G j) with hb | hb
      · linarith [h1 hb]
      · rcases lt_or_ge (ψ G i) (ψ (subgame G (G.N.erase j)) i) with ha | ha
        · linarith [h2 ha]
        · linarith
    · rcases lt_or_ge (ψ (subgame G (G.N.erase j)) i) (ψ G i) with ha | ha
      · linarith [h3 ha]
      · rcases lt_or_ge (ψ G j) (ψ (subgame G (G.N.erase i)) j) with hb | hb
        · linarith [h4 hb]
        · linarith
  · intro h i hi j hj _
    have e := h i hi j hj
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp only [IsCounterobjectionOne]
      linarith
    · simp only [IsCounterobjectionTwo]
      linarith

/-- **Claim** (O&R, §14.4.1, p. 291). The requirement that a value assign to every game a
payoff profile at which every objection is balanced by a counterobjection is equivalent to the
balanced contributions property. -/
theorem claim_14_4_f (ψ : TUGame U → U → ℝ) :
    (∀ G : TUGame U, HasCounterobjections ψ G (ψ G)) ↔ HasBalancedContributions ψ :=
  forall_congr' fun G => claim_14_4_f_game ψ G

/-! ### Marginal contributions and orderings (claim 14.4 g) -/

/-- **Claim** (O&R, §14.4.1, p. 291). The marginal contribution of `i` to `S`,
`Δᵢ(S) = v(S ∪ {i}) − v(S)` (used for `i ∉ S`). -/
def margContrib (G : TUGame U) (S : Finset U) (i : U) : ℝ :=
  G.v (insert i S) - G.v S

/-- **Claim** (O&R, §14.4.1, p. 291), name of the book item: `Δᵢ(S) = v(S ∪ {i}) − v(S)`. -/
theorem claim_14_4_g (G : TUGame U) (S : Finset U) (i : U) :
    margContrib G S i = G.v (S ∪ {i}) - G.v S := by
  rw [margContrib, Finset.union_comm, ← Finset.insert_eq]

/-- An ordering of the player set `N` (O&R, p. 291): a bijection assigning to each player his
position `0, …, |N| − 1`. -/
abbrev Ordering (N : Finset U) : Type u :=
  N ≃ Fin N.card

/-- `Sᵢ(R)` (O&R, p. 291): the players preceding `i` in the ordering `R`. -/
def predecessors {N : Finset U} (R : Ordering N) (i : N) : Finset U :=
  (Finset.univ.filter fun j : N => R j < R i).map (Function.Embedding.subtype _)

omit [DecidableEq U] in
/-- Membership in `Sᵢ(R)`. -/
theorem mem_predecessors {N : Finset U} (R : Ordering N) (i : N) (x : U) :
    x ∈ predecessors R i ↔ ∃ hx : x ∈ N, R ⟨x, hx⟩ < R i := by
  simp only [predecessors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.2, hj⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

omit [DecidableEq U] in
/-- A player does not precede himself. -/
theorem notMem_predecessors {N : Finset U} (R : Ordering N) (i : N) :
    (i : U) ∉ predecessors R i := by
  rw [mem_predecessors]
  rintro ⟨_, h⟩
  exact lt_irrefl _ h

/-- There are `|N|!` orderings of `N`. -/
theorem card_ordering (N : Finset U) : Fintype.card (Ordering N) = N.card.factorial := by
  rw [Fintype.card_equiv N.equivFin, Fintype.card_coe]

/-! ### Definition 291.2: the Shapley value -/

/-- **Definition 291.2** (O&R, p. 291). The Shapley value
`φᵢ(N, v) = (1/|N|!) ∑_{R} Δᵢ(Sᵢ(R))` for `i ∈ N`, the sum over the `|N|!` orderings `R` of `N`
(set to `0` for players outside `N`). -/
noncomputable def shapley (G : TUGame U) (i : U) : ℝ :=
  if hi : i ∈ G.N then
    (1 / (G.N.card.factorial : ℝ)) *
      ∑ R : Ordering G.N, margContrib G (predecessors R ⟨i, hi⟩) i
  else 0

/-- **Definition 291.2** (O&R, p. 291), name of the book item. -/
theorem definition_291_2 (G : TUGame U) {i : U} (hi : i ∈ G.N) :
    shapley G i =
      (1 / (G.N.card.factorial : ℝ)) *
        ∑ R : Ordering G.N, margContrib G (predecessors R ⟨i, hi⟩) i := by
  simp only [shapley, hi, ↓reduceDIte]

/-- The Shapley value is `0` off the player set. -/
theorem shapley_of_notMem (G : TUGame U) {i : U} (hi : i ∉ G.N) : shapley G i = 0 := by
  simp only [shapley, hi, ↓reduceDIte]

open scoped BigOperators in
/-- **Claim** (O&R, §14.4.1, p. 291). `φᵢ(N, v)` is the expected marginal contribution of `i` to
his predecessors when all orderings are equally likely. -/
theorem claim_14_4_h (G : TUGame U) {i : U} (hi : i ∈ G.N) :
    shapley G i = 𝔼 R : Ordering G.N, margContrib G (predecessors R ⟨i, hi⟩) i := by
  rw [definition_291_2 G hi, Fintype.expect_eq_sum_div_card, card_ordering]
  ring

/-! ### Bridge to MWG 22's `WelfareBargaining.shapley` -/

omit [DecidableEq U] in
/-- The relabelling of project 13 is the inverse of `Finset.equivFin`. -/
theorem labelEmb_apply (N : Finset U) (k : Fin N.card) :
    labelEmb N k = (N.equivFin.symm k : U) := rfl

/-- Orderings of `N` correspond to permutations of the labels `Fin |N|`. -/
noncomputable def orderingEquivPerm (N : Finset U) : Ordering N ≃ Equiv.Perm (Fin N.card) where
  toFun R := N.equivFin.symm.trans R
  invFun σ := N.equivFin.trans σ
  left_inv R := by
    ext x
    simp
  right_inv σ := by
    ext k
    simp

omit [DecidableEq U] in
/-- The relabelled game has `v'(∅) = 0`. -/
theorem toMWG_empty (G : TUGame U) : G.toMWG ∅ = 0 := by
  simp [TUGame.toMWG, G.v_empty]

omit [DecidableEq U] in
/-- The relabelled game has `v'(univ) = v(N)`. -/
theorem toMWG_univ (G : TUGame U) : G.toMWG Finset.univ = G.v G.N := by
  simp only [TUGame.toMWG, univ_map_labelEmb]

omit [DecidableEq U] in
/-- MWG's predecessors, relabelled, are O&R's predecessors. -/
theorem map_preds_eq (N : Finset U) (R : Ordering N) (k : Fin N.card) :
    (MWG.WelfareBargaining.preds (orderingEquivPerm N R) k).map (labelEmb N) =
      predecessors R (N.equivFin.symm k) := by
  ext x
  simp only [MWG.WelfareBargaining.preds, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_predecessors, labelEmb_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨(N.equivFin.symm h).2, hh⟩
  · rintro ⟨hx, h⟩
    exact ⟨N.equivFin ⟨x, hx⟩, by simpa [orderingEquivPerm] using h, by simp⟩

/-- MWG's marginal contribution in the relabelled game along the corresponding permutation is
O&R's `Δᵢ(Sᵢ(R))`. -/
theorem margContrib_toMWG (G : TUGame U) (R : Ordering G.N) (k : Fin G.N.card) :
    MWG.WelfareBargaining.margContrib G.toMWG (orderingEquivPerm G.N R) k =
      margContrib G (predecessors R (G.N.equivFin.symm k)) (G.N.equivFin.symm k) := by
  simp only [MWG.WelfareBargaining.margContrib, TUGame.toMWG, Finset.map_insert, map_preds_eq,
    margContrib, labelEmb_apply]

omit [DecidableEq U] in
/-- A sum over `N` is the sum over the labels. -/
theorem sum_eq_sum_labels (N : Finset U) (f : U → ℝ) :
    ∑ i ∈ N, f i = ∑ k : Fin N.card, f (labelEmb N k) := by
  conv_lhs => rw [← univ_map_labelEmb N]
  rw [Finset.sum_map]

/-- **Bridge** (O&R Definition 291.2 ↔ MWG Definition 22.F.6). The Shapley value of the player
with label `k` is MWG's Shapley value of the relabelled game. -/
theorem shapley_labelEmb (G : TUGame U) (k : Fin G.N.card) :
    shapley G (labelEmb G.N k) = MWG.WelfareBargaining.shapley G.toMWG k := by
  rw [definition_291_2 G (labelEmb_mem G.N k), MWG.WelfareBargaining.shapley]
  congr 1
  rw [← (orderingEquivPerm G.N).sum_comp]
  exact Finset.sum_congr rfl fun R _ => (margContrib_toMWG G R k).symm

/-- **Bridge** (O&R Definition 291.2 ↔ MWG Definition 22.F.6). For `i ∈ N`, `φᵢ(N, v)` is MWG's
Shapley value of the relabelled game at the label of `i`. -/
theorem shapley_eq_mwg (G : TUGame U) {i : U} (hi : i ∈ G.N) :
    shapley G i = MWG.WelfareBargaining.shapley G.toMWG (G.N.equivFin ⟨i, hi⟩) := by
  rw [← shapley_labelEmb, labelEmb_apply, Equiv.symm_apply_apply]

/-! ### Claim 14.4 i: efficiency -/

/-- **Claim** (O&R, §14.4.1, p. 291). Along every ordering `R` the marginal contributions add up
to `v(N)`: `∑_{i∈N} Δᵢ(Sᵢ(R)) = v(N)`. -/
theorem sum_margContrib_ordering (G : TUGame U) (R : Ordering G.N) :
    ∑ i : G.N, margContrib G (predecessors R i) i = G.v G.N := by
  have h := MWG.WelfareBargaining.sum_margContrib G.toMWG (toMWG_empty G)
    (orderingEquivPerm G.N R)
  rw [toMWG_univ] at h
  rw [← h, ← Equiv.sum_comp G.N.equivFin.symm (fun i => margContrib G (predecessors R i) i)]
  exact Finset.sum_congr rfl fun k _ => (margContrib_toMWG G R k).symm

/-- **Efficiency** of the Shapley value: `∑_{i∈N} φᵢ(N, v) = v(N)`. -/
theorem shapley_efficient (G : TUGame U) : ∑ i ∈ G.N, shapley G i = G.v G.N := by
  rw [sum_eq_sum_labels]
  simp only [shapley_labelEmb]
  rw [MWG.WelfareBargaining.shapley_pareto _ (toMWG_empty G), toMWG_univ]

/-- The Shapley value is a value. -/
theorem shapley_isValue : IsValue (shapley (U := U)) :=
  shapley_efficient

/-- **Claim** (O&R, §14.4.1, p. 291). The sum of the marginal contributions of all players in any
ordering is `v(N)`, so the Shapley value is indeed a value. -/
theorem claim_14_4_i :
    (∀ (G : TUGame U) (R : Ordering G.N), ∑ i : G.N, margContrib G (predecessors R i) i =
      G.v G.N) ∧ IsValue (shapley (U := U)) :=
  ⟨sum_margContrib_ordering, shapley_isValue⟩

/-! ### The subset formula -/

omit [DecidableEq U] in
/-- The sets of labels correspond to the subsets of `N`. -/
theorem powerset_eq_map_labels (N : Finset U) :
    N.powerset = (Finset.univ : Finset (Fin N.card)).powerset.map
      ⟨fun T => T.map (labelEmb N), Finset.map_injective (labelEmb N)⟩ := by
  ext W
  simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.subset_univ, true_and]
  constructor
  · exact exists_map_labelEmb N
  · rintro ⟨T, rfl⟩
    exact map_labelEmb_subset N T

/-- **Subset formula** for the Shapley value (O&R, p. 292, coefficients `α_S`):
`φᵢ(N, v) = ∑_{S ⊆ N∖{i}} |S|! (|N| − |S| − 1)! / |N|! · Δᵢ(S)` for `i ∈ N`
(obtained from MWG's (18.AA.4) through the bridge). -/
theorem shapley_eq_sum_subsets (G : TUGame U) {i : U} (hi : i ∈ G.N) :
    shapley G i = ∑ S ∈ (G.N.erase i).powerset,
      ((S.card.factorial : ℝ) * ((G.N.card - S.card - 1).factorial : ℝ) /
        (G.N.card.factorial : ℝ)) * margContrib G S i := by
  classical
  set k := G.N.equivFin ⟨i, hi⟩ with hk
  have hik : labelEmb G.N k = i := by
    rw [labelEmb_apply, hk, Equiv.symm_apply_apply]
  set c : ℕ → ℝ := fun m =>
    ((G.N.card - m).factorial * (m - 1).factorial / G.N.card.factorial : ℝ) with hc
  set g : Finset U → ℝ := fun W => if i ∈ W then c W.card * (G.v W - G.v (W.erase i)) else 0
    with hg
  rw [shapley_eq_mwg G hi, ← MWG.CoreFoundations.formula_18_AA_4 _ (toMWG_empty G)]
  have h1 : MWG.CoreFoundations.subsetFormula G.toMWG Finset.univ k =
      ∑ W ∈ G.N.powerset, g W := by
    rw [powerset_eq_map_labels, Finset.sum_map]
    simp only [MWG.CoreFoundations.subsetFormula, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [hg, hc, Function.Embedding.coeFn_mk, ← hik, Finset.mem_map' (labelEmb G.N),
      Finset.card_map, ← Finset.map_erase, TUGame.toMWG]
  have h2 : ∑ W ∈ G.N.powerset, g W = ∑ S ∈ (G.N.erase i).powerset,
      ((S.card.factorial : ℝ) * ((G.N.card - S.card - 1).factorial : ℝ) /
        (G.N.card.factorial : ℝ)) * margContrib G S i := by
    have hN : G.N.powerset = (insert i (G.N.erase i)).powerset := by
      rw [Finset.insert_erase hi]
    rw [hN, Finset.sum_powerset_insert (Finset.notMem_erase i G.N)]
    have hz : ∑ t ∈ (G.N.erase i).powerset, g t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have : i ∉ t := fun h => Finset.notMem_erase i G.N (Finset.mem_powerset.1 ht h)
      simp only [hg, this, ↓reduceIte]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => Finset.notMem_erase i G.N (Finset.mem_powerset.1 ht h)
    simp only [hg, hc, Finset.mem_insert_self, ↓reduceIte, Finset.card_insert_of_notMem hit,
      Finset.erase_insert hit, margContrib, Nat.add_sub_cancel, Nat.sub_add_eq]
    ring
  rw [h1, h2]

end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Balanced contributions characterise the Shapley value (O&R, §14.4.1, pp. 291–292)

**Proposition 291.3**: the unique value with the balanced contributions property is the Shapley
value.

* Uniqueness (`proposition_291_3_unique`), by induction on `|N|` with efficiency, as in the book:
  two values with balanced contributions agree on the players of every game. (Values are maps
  on all games `TUGame U → U → ℝ`; off `N` they are unconstrained, so agreement is stated for
  `i ∈ N`.)
* The Shapley value has balanced contributions (`proposition_291_3_shapley`), directly from the
  book's identities: the split of the subset formula (claim 14.4 j), the subset formula in the
  two subgames (claim 14.4 k), and `Δᵢ(S) − Δⱼ(S) = Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})`,
  `α_S + β_S = γ_S` (claim 14.4 l).
* `proposition_291_3`: a map is a value with balanced contributions iff it agrees with `φ` on the
  players of every game.
* Claim 14.4 m (balanced contributions link a game only with its subgames): two maps that are
  efficient and have balanced contributions on the subgames of one game `⟨N, v⟩` agree on
  `⟨N, v⟩` (`claim_14_4_m`). This is obtained through a bridge to MWG 18's
  `IsEgalitarianSolution` (`isEgalitarianSolution_bcFamily`) and `egalitarian_unique`.
* Bridge to MWG 18's Shapley family: `φᵢ(S, v^S) = shapleyFamily (v') S' k` and
  `= Sh_k(v'_{S'})`, where MWG's subgame keeps all players and makes outsiders dummies
  (`v'_{S'}(T) = v'(T ∩ S')`), unlike O&R's subgame, which removes them
  (`shapley_subgame_eq_shapleyFamily`, `shapley_subgame_eq_mwg_subgame`).
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-! ### The coefficients of the proof (O&R, p. 292) -/

/-- `α_S = |S|!(|N| − |S| − 1)!/|N|!` with `n = |N|`, `s = |S|` (O&R, p. 292). -/
noncomputable def bcAlpha (n s : ℕ) : ℝ :=
  (s.factorial : ℝ) * ((n - s - 1).factorial : ℝ) / (n.factorial : ℝ)

/-- `β_S = (|S| + 1)!(|N| − |S| − 2)!/|N|!` with `n = |N|`, `s = |S|` (O&R, p. 292). -/
noncomputable def bcBeta (n s : ℕ) : ℝ :=
  ((s + 1).factorial : ℝ) * ((n - s - 2).factorial : ℝ) / (n.factorial : ℝ)

/-- `γ_S = |S|!(|N| − |S| − 2)!/(|N| − 1)!` with `n = |N|`, `s = |S|` (O&R, p. 292). -/
noncomputable def bcGamma (n s : ℕ) : ℝ :=
  (s.factorial : ℝ) * ((n - s - 2).factorial : ℝ) / ((n - 1).factorial : ℝ)

/-! ### Claims 14.4 j–l -/

/-- Splitting the subsets of `N ∖ {i}` according to whether they contain `j`. -/
theorem bc_sum_powerset_erase_split (N : Finset U) {i j : U} (hj : j ∈ N) (hij : i ≠ j)
    (f : Finset U → ℝ) :
    ∑ T ∈ (N.erase i).powerset, f T =
      ∑ S ∈ ((N.erase i).erase j).powerset, (f S + f (insert j S)) := by
  have hj' : j ∈ N.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
  conv_lhs => rw [← Finset.insert_erase hj']
  rw [Finset.sum_powerset_insert (Finset.notMem_erase j _), Finset.sum_add_distrib]

/-- The subset formula for `φᵢ(N, v)` with the subsets of `N ∖ {i}` split by `j`:
`φᵢ = ∑_{S ⊆ N∖{i,j}} α_S Δᵢ(S) + β_S Δᵢ(S ∪ {j})`. -/
theorem shapley_eq_sum_split (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N)
    (hij : i ≠ j) :
    shapley G i = ∑ S ∈ ((G.N.erase i).erase j).powerset,
      (bcAlpha G.N.card S.card * margContrib G S i +
        bcBeta G.N.card S.card * margContrib G (insert j S) i) := by
  rw [shapley_eq_sum_subsets G hi, bc_sum_powerset_erase_split G.N hj hij]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hjS : j ∉ S := fun h => (Finset.notMem_erase j _) (Finset.mem_powerset.1 hS h)
  have e : G.N.card - (S.card + 1) - 1 = G.N.card - S.card - 2 := by omega
  rw [Finset.card_insert_of_notMem hjS, e]
  rfl

/-- **Claim** (O&R, §14.4.1, p. 292). `φᵢ(N, v) − φⱼ(N, v) = ∑_{S ⊆ N∖{i,j}} α_S[Δᵢ(S) − Δⱼ(S)]
+ β_S[Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})]` for `i, j ∈ N` (for `i = j` both sides are `0`). -/
theorem claim_14_4_j (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N) :
    shapley G i - shapley G j = ∑ S ∈ ((G.N.erase i).erase j).powerset,
      (bcAlpha G.N.card S.card * (margContrib G S i - margContrib G S j) +
        bcBeta G.N.card S.card *
          (margContrib G (insert j S) i - margContrib G (insert i S) j)) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have e : (G.N.erase j).erase i = (G.N.erase i).erase j := Finset.erase_right_comm
  rw [shapley_eq_sum_split G hi hj hij, shapley_eq_sum_split G hj hi (Ne.symm hij), e,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **Claim** (O&R, §14.4.1, p. 292). `φᵢ(N∖{j}, v^{N∖{j}}) − φⱼ(N∖{i}, v^{N∖{i}}) =
∑_{S ⊆ N∖{i,j}} γ_S[Δᵢ(S) − Δⱼ(S)]` for `i, j ∈ N` (for `i = j` both sides are `0`). -/
theorem claim_14_4_k (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N) :
    shapley (subgame G (G.N.erase j)) i - shapley (subgame G (G.N.erase i)) j =
      ∑ S ∈ ((G.N.erase i).erase j).powerset,
        bcGamma G.N.card S.card * (margContrib G S i - margContrib G S j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hi' : i ∈ (subgame G (G.N.erase j)).N := Finset.mem_erase.2 ⟨hij, hi⟩
  have hj' : j ∈ (subgame G (G.N.erase i)).N := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
  rw [shapley_eq_sum_subsets _ hi', shapley_eq_sum_subsets _ hj']
  simp only [subgame_N, Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]
  have e : (G.N.erase j).erase i = (G.N.erase i).erase j := Finset.erase_right_comm
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : G.N.card - 1 - S.card - 1 = G.N.card - S.card - 2 := by omega
  simp only [margContrib, subgame_v, h2, bcGamma]
  ring

/-- **Claim** (O&R, §14.4.1, p. 292), first part. `Δᵢ(S) − Δⱼ(S) = Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})`
(both are `v(S ∪ {i}) − v(S ∪ {j})`). -/
theorem claim_14_4_l_delta (G : TUGame U) (S : Finset U) (i j : U) :
    margContrib G S i - margContrib G S j =
      margContrib G (insert j S) i - margContrib G (insert i S) j := by
  simp only [margContrib]
  rw [Finset.insert_comm i j S]
  ring

/-- **Claim** (O&R, §14.4.1, p. 292), second part. `α_S + β_S = γ_S` whenever
`|S| ≤ |N| − 2`. -/
theorem claim_14_4_l_coef {n s : ℕ} (h : s + 2 ≤ n) : bcAlpha n s + bcBeta n s = bcGamma n s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = s + m + 2 := ⟨n - s - 2, by omega⟩
  have e1 : s + m + 2 - s - 1 = m + 1 := by omega
  have e2 : s + m + 2 - s - 2 = m := by omega
  have e3 : s + m + 2 - 1 = s + m + 1 := by omega
  have f1 : (s + m + 2).factorial = (s + m + 2) * (s + m + 1).factorial :=
    Nat.factorial_succ (s + m + 1)
  have f2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have f3 : (s + 1).factorial = (s + 1) * s.factorial := Nat.factorial_succ s
  simp only [bcAlpha, bcBeta, bcGamma, e1, e2, e3, f1, f2, f3]
  have hs : (s.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hsm : ((s + m + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Claim** (O&R, §14.4.1, p. 292). For `i ≠ j` in `N` and `S ⊆ N ∖ {i, j}`:
`Δᵢ(S) − Δⱼ(S) = Δᵢ(S ∪ {j}) − Δⱼ(S ∪ {i})` and `α_S + β_S = γ_S`. -/
theorem claim_14_4_l (G : TUGame U) {i j : U} (hi : i ∈ G.N) (hj : j ∈ G.N) (hij : i ≠ j)
    {S : Finset U} (hS : S ⊆ (G.N.erase i).erase j) :
    margContrib G S i - margContrib G S j =
        margContrib G (insert j S) i - margContrib G (insert i S) j ∧
      bcAlpha G.N.card S.card + bcBeta G.N.card S.card = bcGamma G.N.card S.card := by
  refine ⟨claim_14_4_l_delta G S i j, claim_14_4_l_coef ?_⟩
  have hj' : j ∈ G.N.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
  have h1 := Finset.card_le_card hS
  rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi] at h1
  have h2 : 0 < (G.N.erase i).card := Finset.card_pos.2 ⟨j, hj'⟩
  rw [Finset.card_erase_of_mem hi] at h2
  omega

/-! ### Proposition 291.3 -/

/-- **Proposition 291.3** (O&R, p. 291), existence part: the Shapley value has the balanced
contributions property. -/
theorem proposition_291_3_shapley : HasBalancedContributions (shapley (U := U)) := by
  intro G i hi j hj
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hJ := claim_14_4_j G hi hj
  have hK := claim_14_4_k G hi hj
  have hsum : ∑ S ∈ ((G.N.erase i).erase j).powerset,
      (bcAlpha G.N.card S.card * (margContrib G S i - margContrib G S j) +
        bcBeta G.N.card S.card *
          (margContrib G (insert j S) i - margContrib G (insert i S) j)) =
      ∑ S ∈ ((G.N.erase i).erase j).powerset,
        bcGamma G.N.card S.card * (margContrib G S i - margContrib G S j) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hd, hc⟩ := claim_14_4_l G hi hj hij (Finset.mem_powerset.1 hS)
    rw [← hd, ← hc]
    ring
  rw [hsum, ← hK] at hJ
  linarith

/-- **Proposition 291.3** (O&R, p. 291), uniqueness part, by induction on the number of players
as in the book: two values with balanced contributions assign the same payoff to every player
of every game. -/
theorem proposition_291_3_unique {ψ ψ' : TUGame U → U → ℝ} (hψ : IsValue ψ)
    (hψ' : IsValue ψ') (hbc : HasBalancedContributions ψ)
    (hbc' : HasBalancedContributions ψ') :
    ∀ G : TUGame U, ∀ i ∈ G.N, ψ G i = ψ' G i := by
  suffices h : ∀ n, ∀ G : TUGame U, G.N.card = n → ∀ i ∈ G.N, ψ G i = ψ' G i from
    fun G => h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn i hi
  have hpos : 0 < G.N.card := Finset.card_pos.2 ⟨i, hi⟩
  have hd : ∀ j ∈ G.N, ψ G j - ψ' G j = ψ G i - ψ' G i := by
    intro j hj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have h1 := hbc G i hi j hj
    have h2 := hbc' G i hi j hj
    have hc1 : (subgame G (G.N.erase j)).N.card < n := by
      rw [subgame_N, Finset.card_erase_of_mem hj, ← hn]
      omega
    have hc2 : (subgame G (G.N.erase i)).N.card < n := by
      rw [subgame_N, Finset.card_erase_of_mem hi, ← hn]
      omega
    have e1 := ih _ hc1 _ rfl i (Finset.mem_erase.2 ⟨hij, hi⟩)
    have e2 := ih _ hc2 _ rfl j (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)
    linarith
  have hsum : ∑ j ∈ G.N, (ψ G j - ψ' G j) = 0 := by
    rw [Finset.sum_sub_distrib, hψ G, hψ' G, sub_self]
  rw [Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul] at hsum
  have hne : (G.N.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have := (mul_eq_zero.1 hsum).resolve_left hne
  linarith

/-- **Proposition 291.3** (O&R, p. 291). A map from games to payoff profiles is a value with
the balanced contributions property iff it coincides with the Shapley value on the players of
every game. -/
theorem proposition_291_3 (ψ : TUGame U → U → ℝ) :
    (IsValue ψ ∧ HasBalancedContributions ψ) ↔
      ∀ G : TUGame U, ∀ i ∈ G.N, ψ G i = shapley G i := by
  constructor
  · rintro ⟨hψ, hbc⟩
    exact proposition_291_3_unique hψ shapley_isValue hbc proposition_291_3_shapley
  · intro h
    refine ⟨fun G => ?_, fun G i hi j hj => ?_⟩
    · rw [Finset.sum_congr rfl (h G)]
      exact shapley_efficient G
    · rcases eq_or_ne i j with rfl | hij
      · rfl
      rw [h G i hi, h G j hj, h _ i (Finset.mem_erase.2 ⟨hij, hi⟩),
        h _ j (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩)]
      exact proposition_291_3_shapley G i hi j hj

/-- **Proposition 291.3** (O&R, p. 291), in "unique value" form: there is a value with balanced
contributions, and any two such values agree on the players of every game. -/
theorem proposition_291_3_existsUnique :
    (IsValue (shapley (U := U)) ∧ HasBalancedContributions (shapley (U := U))) ∧
      ∀ ψ ψ' : TUGame U → U → ℝ, IsValue ψ → HasBalancedContributions ψ → IsValue ψ' →
        HasBalancedContributions ψ' → ∀ G : TUGame U, ∀ i ∈ G.N, ψ G i = ψ' G i :=
  ⟨⟨shapley_isValue, proposition_291_3_shapley⟩,
    fun _ _ hψ hbc hψ' hbc' => proposition_291_3_unique hψ hψ' hbc hbc'⟩

/-! ### Claim 14.4 m: subgames of one game, and the bridge to MWG 18 -/

omit [DecidableEq U] in
/-- A subgame of a subgame is a subgame. -/
theorem subgame_subgame (G : TUGame U) (S T : Finset U) :
    subgame (subgame G S) T = subgame G T := rfl

omit [DecidableEq U] in
/-- The subgame on the whole player set is the game. -/
theorem subgame_self (G : TUGame U) : subgame G G.N = G := rfl

/-- Efficiency on the subgames of `⟨N, v⟩`: `∑_{i∈S} ψᵢ(S, v^S) = v(S)` for every `S ⊆ N`. -/
def IsValueOnSubgames (ψ : TUGame U → U → ℝ) (G : TUGame U) : Prop :=
  ∀ S ⊆ G.N, ∑ i ∈ S, ψ (subgame G S) i = G.v S

/-- Balanced contributions on the subgames of `⟨N, v⟩`. -/
def BalancedContributionsOnSubgames (ψ : TUGame U → U → ℝ) (G : TUGame U) : Prop :=
  ∀ S ⊆ G.N, BalancedContributionsAt ψ (subgame G S)

omit [DecidableEq U] in
/-- A value is efficient on the subgames of every game. -/
theorem IsValue.onSubgames {ψ : TUGame U → U → ℝ} (hψ : IsValue ψ) (G : TUGame U) :
    IsValueOnSubgames ψ G :=
  fun S _ => hψ (subgame G S)

/-- Balanced contributions on all games give balanced contributions on the subgames. -/
theorem HasBalancedContributions.onSubgames {ψ : TUGame U → U → ℝ}
    (h : HasBalancedContributions ψ) (G : TUGame U) : BalancedContributionsOnSubgames ψ G :=
  fun S _ => h (subgame G S)

/-- The payoffs a map `ψ` assigns to the subgames of `G`, relabelled for MWG 18:
`S ↦ k ↦ ψ_{ℓ(k)}(ℓ(S), v^{ℓ(S)})` with `ℓ` the labelling of `N` by `Fin |N|`. -/
noncomputable def bcFamily (ψ : TUGame U → U → ℝ) (G : TUGame U) :
    Finset (Fin G.N.card) → Fin G.N.card → ℝ :=
  fun S k => ψ (subgame G (S.map (labelEmb G.N))) (labelEmb G.N k)

/-- **Bridge** (O&R Definition 291.1 ↔ MWG 18.AA). A map that is efficient and has balanced
contributions on the subgames of `⟨N, v⟩` gives, relabelled, an egalitarian solution
(MWG's `IsEgalitarianSolution`) of the relabelled game. -/
theorem isEgalitarianSolution_bcFamily {ψ : TUGame U → U → ℝ} {G : TUGame U}
    (hv : IsValueOnSubgames ψ G) (hbc : BalancedContributionsOnSubgames ψ G) :
    MWG.CoreFoundations.IsEgalitarianSolution G.toMWG (bcFamily ψ G) := by
  refine ⟨fun S k hk h hh => ?_, fun S _ => ?_⟩
  · have := hbc _ (map_labelEmb_subset G.N S) (labelEmb G.N k) (Finset.mem_map_of_mem _ hk)
      (labelEmb G.N h) (Finset.mem_map_of_mem _ hh)
    simp only [subgame_subgame, subgame_N] at this
    simp only [bcFamily, Finset.map_erase]
    exact this
  · simp only [bcFamily, TUGame.toMWG]
    rw [← Finset.sum_map S (labelEmb G.N) (fun x => ψ (subgame G (S.map (labelEmb G.N))) x)]
    exact hv _ (map_labelEmb_subset G.N S)

/-- **Claim** (O&R, §14.4.1, p. 292). The balanced contributions property links a game only with
its subgames: two maps that are efficient and have balanced contributions on the subgames of
`⟨N, v⟩` agree on `⟨N, v⟩` (via MWG 18's `egalitarian_unique`). -/
theorem claim_14_4_m {ψ ψ' : TUGame U → U → ℝ} {G : TUGame U} (hv : IsValueOnSubgames ψ G)
    (hbc : BalancedContributionsOnSubgames ψ G) (hv' : IsValueOnSubgames ψ' G)
    (hbc' : BalancedContributionsOnSubgames ψ' G) : ∀ i ∈ G.N, ψ G i = ψ' G i := by
  intro i hi
  have h := MWG.CoreFoundations.egalitarian_unique (isEgalitarianSolution_bcFamily hv hbc)
    (isEgalitarianSolution_bcFamily hv' hbc') Finset.univ (G.N.equivFin ⟨i, hi⟩)
    (Finset.mem_univ _)
  simp only [bcFamily, univ_map_labelEmb, labelEmb_apply, Equiv.symm_apply_apply,
    subgame_self] at h
  exact h

/-- **Claim** (O&R, §14.4.1, p. 292), Shapley form: a map that is efficient and has balanced
contributions on the subgames of `⟨N, v⟩` gives the Shapley value of `⟨N, v⟩`. -/
theorem claim_14_4_m_shapley {ψ : TUGame U → U → ℝ} {G : TUGame U} (hv : IsValueOnSubgames ψ G)
    (hbc : BalancedContributionsOnSubgames ψ G) : ∀ i ∈ G.N, ψ G i = shapley G i :=
  claim_14_4_m hv hbc (shapley_isValue.onSubgames G) (proposition_291_3_shapley.onSubgames G)

/-- **Bridge** (O&R ↔ MWG 18.AA). The relabelled family of Shapley values of the O&R subgames
of `⟨N, v⟩` is an egalitarian solution of the relabelled game. -/
theorem shapley_bcFamily_isEgalitarian (G : TUGame U) :
    MWG.CoreFoundations.IsEgalitarianSolution G.toMWG (bcFamily shapley G) :=
  isEgalitarianSolution_bcFamily (shapley_isValue.onSubgames G)
    (proposition_291_3_shapley.onSubgames G)

/-- **Bridge** (O&R ↔ MWG 18.AA). The Shapley value of the O&R subgame `⟨S, v^S⟩` is MWG 18's
`shapleyFamily` of the relabelled game at the relabelled coalition. -/
theorem shapley_subgame_eq_shapleyFamily (G : TUGame U) (S : Finset (Fin G.N.card))
    {k : Fin G.N.card} (hk : k ∈ S) :
    shapley (subgame G (S.map (labelEmb G.N))) (labelEmb G.N k) =
      MWG.CoreFoundations.shapleyFamily G.toMWG S k :=
  MWG.CoreFoundations.egalitarian_unique (shapley_bcFamily_isEgalitarian G)
    (MWG.CoreFoundations.shapleyFamily_isEgalitarian _ (toMWG_empty G)) S k hk

/-- **Bridge** (O&R subgame ↔ MWG 18 subgame). O&R's subgame `⟨S, v^S⟩` removes the players
outside `S`; MWG 18's `subgame v S` keeps them as dummies (`T ↦ v(T ∩ S)`). The two give the
same Shapley value to the members of `S`. -/
theorem shapley_subgame_eq_mwg_subgame (G : TUGame U) (S : Finset (Fin G.N.card))
    {k : Fin G.N.card} (hk : k ∈ S) :
    shapley (subgame G (S.map (labelEmb G.N))) (labelEmb G.N k) =
      MWG.WelfareBargaining.shapley (MWG.CoreFoundations.subgame G.toMWG S) k := by
  rw [shapley_subgame_eq_shapleyFamily G S hk,
    MWG.CoreFoundations.shapley_subgame _ (toMWG_empty G)]

end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The axiomatic characterisation of the Shapley value (O&R, §14.4.2–14.4.3, pp. 292–297)

**Setting.** O&R fix the player set `N` and identify a game with its worth function. We keep
project 13's `TUGame U` and call `G` a *game on `N`* when `G.N = N`. A *value on `N`* is a map
`ψ : TUGame U → U → ℝ` that is efficient on the games on `N` (`IsValueOn`); the axioms are
quantified over the games on `N` and the players in `N`. Since a `TUGame` carries worths of
all finite sets of `U`, a game on `N` also has worths of sets that are not subsets of `N`; these
are irrelevant: a map with DUM and ADD gives the same payoffs to a game and to its restriction
`v(S ∩ N)` (`value_eq_restrict`), and the Shapley value of Definition 291.2 only reads
subsets of `N`.

* Dummies and interchangeable players, SYM, DUM, ADD, game sums (claim 14.4 n). The two forms
  of "interchangeable" agree when the first quantifies over all subsets of `N ∖ {i, j}`,
  including `∅` (claim 14.4 o); with the empty set excluded they do not, and the Shapley value
  then fails SYM (`claim_14_4_o_printed_false`).
* **Proposition 293.1**: the Shapley value satisfies SYM (through the book's swap of `i` and
  `j` in each ordering, claim 14.4 q), DUM (claim 14.4 r) and ADD (claim 14.4 s), and it is
  the only value on `N` that does (`proposition_293_1_unique`, `proposition_293_1`).
* Unanimity games form a basis (claim 14.4 t): existence with the Harsanyi dividends (through
  MWG 22's `sum_dividend` and the relabelling of project 13) and uniqueness by the book's
  minimal-coalition argument. SYM, DUM and efficiency fix the value of `α v_T` for every real
  `α` (claim 14.4 u; the book says `α ≥ 0` and "by SYM and DUM", but efficiency is needed:
  `claim_14_4_u_needs_efficiency`). The decomposition into positive and negative parts and
  ADD then determine `ψ(v)` (claim 14.4 v).
* Comparison with MWG: MWG's dummy axiom (`CoopDummy`) concerns null players, which are the
  O&R dummies with `v({i}) = 0`, so O&R's DUM is the stronger axiom
  (`coopDummy_of_mwgORDum`, `mwgORDum_strictly_stronger`); MWG's symmetry axioms
  (`CoopSymmetric`, `MWGSymmetric`) imply O&R's SYM but not conversely
  (`mwgORSym_of_coopSymmetric`, `mwgORSym_of_mwgSymmetric`, `mwgORSym_not_symmetric`). MWG's
  characterisation theorems therefore do not apply to O&R's axioms; uniqueness is proved
  from O&R's axioms.
* **Exercise 294.2**: independence of the axioms (each map is a value on `N`; the failures
  need two distinct players, and on a one-player set every value is `φ`).
* Cost-sharing (§14.4.3): claims 14.4 w–x as instances.

Claims 14.4 p and y are verbal.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u}

/-! ### Games on a fixed player set; sums of games -/

/-- A *value on `N`* (O&R, §14.4.2, p. 292): efficient on every game with player set `N`. -/
def IsValueOn (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, G.N = N → ∑ i ∈ N, ψ G i = G.v N

/-- **Claim** (O&R, §14.4.2, p. 292). The sum of two games, `(v + w)(S) = v(S) + w(S)`
(player set that of the first game). -/
def gameAdd (G H : TUGame U) : TUGame U where
  N := G.N
  v S := G.v S + H.v S
  v_empty := by rw [G.v_empty, H.v_empty, add_zero]

/-- The zero game on `N`. -/
def zeroGame (N : Finset U) : TUGame U where
  N := N
  v _ := 0
  v_empty := rfl

/-- The sum of finitely many games, as a game on `N`. -/
def gameSum {ι : Type*} (N : Finset U) (s : Finset ι) (f : ι → TUGame U) : TUGame U where
  N := N
  v S := ∑ k ∈ s, (f k).v S
  v_empty := Finset.sum_eq_zero fun k _ => (f k).v_empty

/-- Two TU games with the same players and worths are equal. -/
theorem tuGame_eq {G H : TUGame U} (hN : G.N = H.N) (hv : ∀ S, G.v S = H.v S) : G = H := by
  obtain ⟨GN, Gv, Ge⟩ := G
  obtain ⟨HN, Hv, He⟩ := H
  have e : Gv = Hv := funext hv
  simp only at hN
  subst hN e
  rfl

/-- **Claim** (O&R, §14.4.2, p. 292). ADD (Additivity): `ψᵢ(v + w) = ψᵢ(v) + ψᵢ(w)` for all
games `v, w` on `N` and all `i ∈ N`. -/
def SatisfiesADD (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G H : TUGame U, G.N = N → H.N = N → ∀ i ∈ N, ψ (gameAdd G H) i = ψ G i + ψ H i

/-- ADD gives the zero game the payoff `0`. -/
theorem SatisfiesADD.zero {N : Finset U} {ψ : TUGame U → U → ℝ} (hA : SatisfiesADD N ψ)
    {i : U} (hi : i ∈ N) : ψ (zeroGame N) i = 0 := by
  have e : gameAdd (zeroGame N) (zeroGame N) = zeroGame N :=
    tuGame_eq rfl fun _ => add_zero (0 : ℝ)
  have h := hA (zeroGame N) (zeroGame N) rfl rfl i hi
  rw [e] at h
  linarith

/-- ADD extends to finite sums of games on `N` (the induction implicit in O&R, p. 294). -/
theorem SatisfiesADD.sum {N : Finset U} {ψ : TUGame U → U → ℝ} (hA : SatisfiesADD N ψ)
    {ι : Type*} (s : Finset ι) (f : ι → TUGame U) (hf : ∀ k ∈ s, (f k).N = N) {i : U}
    (hi : i ∈ N) : ψ (gameSum N s f) i = ∑ k ∈ s, ψ (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : gameSum N (∅ : Finset ι) f = zeroGame N := tuGame_eq rfl fun _ => rfl
    rw [e, hA.zero hi, Finset.sum_empty]
  | insert a s ha ih =>
    have hfa : (f a).N = N := hf a (Finset.mem_insert_self a s)
    have e : gameSum N (insert a s) f = gameAdd (f a) (gameSum N s f) :=
      tuGame_eq hfa.symm fun S => by
        simp only [gameSum, gameAdd]
        rw [Finset.sum_insert ha]
    rw [e, hA _ _ hfa rfl i hi, ih fun k hk => hf k (Finset.mem_insert_of_mem hk),
      Finset.sum_insert ha]

/-- The nonempty subsets of `N` (O&R's coalitions `𝒞`). -/
def nonemptySubsets (N : Finset U) : Finset (Finset U) :=
  N.powerset.filter fun T => T.Nonempty

/-- Membership in the coalitions of `N`. -/
theorem mem_nonemptySubsets {N T : Finset U} : T ∈ nonemptySubsets N ↔ T ⊆ N ∧ T.Nonempty := by
  simp only [nonemptySubsets, Finset.mem_filter, Finset.mem_powerset]

/-- **Exercise 294.2(b)** (O&R, p. 294). The equal split `ψᵢ(v) = v(N)/|N|`. -/
noncomputable def exerciseB (G : TUGame U) (_i : U) : ℝ :=
  G.v G.N / G.N.card

variable [DecidableEq U]

/-! ### Claim 14.4 n: dummies, interchangeable players, the axioms -/

/-- **Claim** (O&R, §14.4.2, p. 292). Player `i` is a *dummy* in `v` if `Δᵢ(S) = v({i})` for
every `S ⊆ N` that excludes `i` (for `S = ∅` this holds automatically). -/
def IsDummy (G : TUGame U) (i : U) : Prop :=
  ∀ S ⊆ G.N.erase i, margContrib G S i = G.v {i}

/-- **Claim** (O&R, §14.4.2, p. 292). Players `i` and `j` are *interchangeable* in `v` if
`Δᵢ(S) = Δⱼ(S)` for every `S ⊆ N` that contains neither `i` nor `j` — including `S = ∅`
(see `claim_14_4_o_printed_false`). -/
def IsInterchangeable (G : TUGame U) (i j : U) : Prop :=
  ∀ S ⊆ (G.N.erase i).erase j, margContrib G S i = margContrib G S j

/-- The printed reading of "interchangeable" if coalitions are nonempty: `Δᵢ(S) = Δⱼ(S)` only
for nonempty `S ⊆ N ∖ {i, j}`. -/
def IsInterchangeableNonempty (G : TUGame U) (i j : U) : Prop :=
  ∀ S ⊆ (G.N.erase i).erase j, S.Nonempty → margContrib G S i = margContrib G S j

/-- **Claim** (O&R, §14.4.2, p. 292). SYM (Symmetry): if `i` and `j` are interchangeable in a
game `v` on `N` then `ψᵢ(v) = ψⱼ(v)`. -/
def SatisfiesSYM (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, G.N = N → ∀ i ∈ N, ∀ j ∈ N, IsInterchangeable G i j → ψ G i = ψ G j

/-- **Claim** (O&R, §14.4.2, p. 292). DUM (Dummy player): if `i` is a dummy in a game `v` on
`N` then `ψᵢ(v) = v({i})`. -/
def SatisfiesDUM (N : Finset U) (ψ : TUGame U → U → ℝ) : Prop :=
  ∀ G : TUGame U, G.N = N → ∀ i ∈ N, IsDummy G i → ψ G i = G.v {i}

/-- **Claim** (O&R, §14.4.2, p. 292). The definitions, written out: dummies, interchangeable
players, and the sum of two games. -/
theorem claim_14_4_n (G H : TUGame U) (i j : U) :
    (IsDummy G i ↔ ∀ S ⊆ G.N.erase i, G.v (insert i S) - G.v S = G.v {i}) ∧
      (IsInterchangeable G i j ↔ ∀ S ⊆ (G.N.erase i).erase j,
        G.v (insert i S) - G.v S = G.v (insert j S) - G.v S) ∧
      ∀ S, (gameAdd G H).v S = G.v S + H.v S :=
  ⟨Iff.rfl, Iff.rfl, fun _ => rfl⟩

/-- **Claim** (O&R, §14.4.2, p. 292). The axioms, written out. -/
theorem claim_14_4_n_axioms (N : Finset U) (ψ : TUGame U → U → ℝ) :
    (SatisfiesSYM N ψ ↔ ∀ G : TUGame U, G.N = N → ∀ i ∈ N, ∀ j ∈ N,
        IsInterchangeable G i j → ψ G i = ψ G j) ∧
      (SatisfiesDUM N ψ ↔ ∀ G : TUGame U, G.N = N → ∀ i ∈ N, IsDummy G i → ψ G i = G.v {i}) ∧
      (SatisfiesADD N ψ ↔ ∀ G H : TUGame U, G.N = N → H.N = N → ∀ i ∈ N,
        ψ (gameAdd G H) i = ψ G i + ψ H i) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Interchangeability is symmetric. -/
theorem IsInterchangeable.symm {G : TUGame U} {i j : U} (h : IsInterchangeable G i j) :
    IsInterchangeable G j i := fun S hS =>
  (h S (by rwa [Finset.erase_right_comm])).symm

/-- Interchangeable players have the same worth alone (`S = ∅`). -/
theorem IsInterchangeable.singleton {G : TUGame U} {i j : U} (h : IsInterchangeable G i j) :
    G.v {i} = G.v {j} := by
  have e := h ∅ (Finset.empty_subset _)
  simp only [margContrib, Finset.insert_empty, G.v_empty, sub_zero] at e
  exact e

/-! ### Claim 14.4 o -/

/-- **Claim** (O&R, §14.4.2, p. 292). For `i ∈ N`: `i` and `j` are interchangeable iff
`v((S ∖ {i}) ∪ {j}) = v(S)` for every `S ⊆ N` with `i ∈ S`, `j ∉ S`. -/
theorem claim_14_4_o (G : TUGame U) {i j : U} (hi : i ∈ G.N) :
    IsInterchangeable G i j ↔
      ∀ S ⊆ G.N, i ∈ S → j ∉ S → G.v (insert j (S.erase i)) = G.v S := by
  by_cases hij : i = j
  · subst hij
    exact ⟨fun _ S _ h1 h2 => absurd h1 h2, fun _ S _ => rfl⟩
  constructor
  · intro h S hS hiS hjS
    have hT : S.erase i ⊆ (G.N.erase i).erase j := by
      intro x hx
      obtain ⟨hxi, hxS⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨fun e => hjS (e ▸ hxS), Finset.mem_erase.2 ⟨hxi, hS hxS⟩⟩
    have e := h _ hT
    simp only [margContrib, Finset.insert_erase hiS] at e
    linarith
  · intro h S hS
    have hiS : i ∉ S := fun hx => by simpa using hS hx
    have hjS : j ∉ S := fun hx => by simpa using hS hx
    have hsub : insert i S ⊆ G.N :=
      Finset.insert_subset hi (hS.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    have hj' : j ∉ insert i S := by
      rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hij, hjS⟩
    have e := h (insert i S) hsub (Finset.mem_insert_self i S) hj'
    rw [Finset.erase_insert hiS] at e
    simp only [margContrib]
    linarith

/-! ### Unanimity games -/

/-- **Claim** (O&R, §14.4.2, p. 293). The unanimity game `c · v_T` on `N`: worth `c` if
`S ⊇ T` and `0` otherwise (for nonempty `T`; `T = ∅` gives the zero game). -/
def unanimityGame (N T : Finset U) (c : ℝ) : TUGame U where
  N := N
  v S := if T.Nonempty ∧ T ⊆ S then c else 0
  v_empty := by
    split_ifs with h
    · exact absurd (Finset.subset_empty.1 h.2) h.1.ne_empty
    · rfl

/-- The worth of a unanimity game. -/
theorem unanimity_v (N T : Finset U) (c : ℝ) (S : Finset U) :
    (unanimityGame N T c).v S = if T.Nonempty ∧ T ⊆ S then c else 0 := rfl

/-- A player outside `T` adds nothing in `c · v_T`. -/
theorem unanimity_null {N T : Finset U} {c : ℝ} {i : U} (hiT : i ∉ T) (S : Finset U) :
    (unanimityGame N T c).v (insert i S) = (unanimityGame N T c).v S := by
  simp only [unanimity_v, Finset.subset_insert_iff_of_notMem hiT]

/-- The marginal contribution in `c · v_T` is `0` if some member of `T` is missing from
`S ∪ {i}`. -/
theorem unanimity_margContrib_eq_zero {N T : Finset U} {c : ℝ} {S : Finset U} {i j : U}
    (hjT : j ∈ T) (hj : j ∉ insert i S) : margContrib (unanimityGame N T c) S i = 0 := by
  have h1 : ¬(T.Nonempty ∧ T ⊆ insert i S) := fun h => hj (h.2 hjT)
  have h2 : ¬(T.Nonempty ∧ T ⊆ S) := fun h => hj (Finset.mem_insert_of_mem (h.2 hjT))
  simp only [margContrib, unanimity_v, h1, h2, ↓reduceIte, sub_self]

/-- The marginal contribution in `c · v_T` is `c` if `i` completes `T`. -/
theorem unanimity_margContrib_eq {N T : Finset U} {c : ℝ} {S : Finset U} {i : U}
    (hT : T.Nonempty) (h1 : T ⊆ insert i S) (h2 : ¬T ⊆ S) :
    margContrib (unanimityGame N T c) S i = c := by
  simp only [margContrib, unanimity_v, hT, h1, h2, and_self, and_false, ↓reduceIte, sub_zero]

/-- A null player (`v(S ∪ {i}) = v(S)` for all `S`) is a dummy with `v({i}) = 0`. -/
theorem isDummy_of_null {G : TUGame U} {i : U} (h : ∀ S, G.v (insert i S) = G.v S) :
    IsDummy G i ∧ G.v {i} = 0 := by
  have h0 : G.v {i} = 0 := by
    rw [← Finset.insert_empty, h ∅, G.v_empty]
  exact ⟨fun S _ => by rw [margContrib, h S, sub_self, h0], h0⟩

/-- A player outside `T` is a dummy in `c · v_T`, with `v({i}) = 0`. -/
theorem unanimity_isDummy_of_notMem {N T : Finset U} {c : ℝ} {i : U} (hiT : i ∉ T) :
    IsDummy (unanimityGame N T c) i ∧ (unanimityGame N T c).v {i} = 0 :=
  isDummy_of_null (unanimity_null hiT)

/-- Two members of `T` are interchangeable in `c · v_T`. -/
theorem unanimity_interchangeable {N T : Finset U} {c : ℝ} {i j : U} (hi : i ∈ T)
    (hj : j ∈ T) : IsInterchangeable (unanimityGame N T c) i j := by
  intro S hS
  by_cases hij : i = j
  · subst hij
    rfl
  have hjS : j ∉ S := fun h => by simpa using hS h
  have hiS : i ∉ S := fun h => by simpa using hS h
  have h1 : j ∉ insert i S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hij, hjS⟩
  have h2 : i ∉ insert j S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hij, hiS⟩
  rw [unanimity_margContrib_eq_zero hj h1, unanimity_margContrib_eq_zero hi h2]

/-! ### Proposition 293.1: the Shapley value satisfies the axioms (claims 14.4 q–s) -/

/-- Players preceding `a` lie in `N ∖ {a}`. -/
theorem predecessors_subset_erase {N : Finset U} (R : Ordering N) (a : N) :
    predecessors R a ⊆ N.erase a := fun x hx =>
  Finset.mem_erase.2 ⟨fun e => notMem_predecessors R a (e ▸ hx),
    ((mem_predecessors R a x).1 hx).1⟩

omit [DecidableEq U] in
/-- Membership of a player of `N` in `Sₐ(R)`. -/
theorem coe_mem_predecessors {N : Finset U} (R : Ordering N) (y a : N) :
    (y : U) ∈ predecessors R a ↔ R y < R a := by
  rw [mem_predecessors]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

/-- The ordering `R′` of the proof of Proposition 293.1: `R` with the positions of `a` and `b`
exchanged. -/
def swapOrdering {N : Finset U} (a b : N) (R : Ordering N) : Ordering N :=
  (Equiv.swap a b).trans R

/-- The position of `x` in `R′` is that of its swap in `R`. -/
theorem swapOrdering_apply {N : Finset U} (a b : N) (R : Ordering N) (x : N) :
    swapOrdering a b R x = R (Equiv.swap a b x) := rfl

/-- `R ↦ R′` is a bijection of the orderings (an involution). -/
def swapOrderingEquiv {N : Finset U} (a b : N) : Ordering N ≃ Ordering N where
  toFun := swapOrdering a b
  invFun := swapOrdering a b
  left_inv R := by
    ext x
    simp only [swapOrdering_apply, Equiv.swap_apply_self]
  right_inv R := by
    ext x
    simp only [swapOrdering_apply, Equiv.swap_apply_self]

/-- **Claim** (O&R, §14.4.2, p. 293). If `a` and `b` are interchangeable, then for every
ordering `R`, `Δₐ(Sₐ(R)) = Δ_b(S_b(R′))`, where `R′` exchanges the positions of `a` and `b`. -/
theorem claim_14_4_q (G : TUGame U) (a b : G.N) (h : IsInterchangeable G a b)
    (R : Ordering G.N) :
    margContrib G (predecessors R a) a =
      margContrib G (predecessors (swapOrdering a b R) b) b := by
  by_cases hab : a = b
  · subst hab
    simp only [swapOrdering, Equiv.swap_self, Equiv.refl_trans]
  set P := predecessors R a with hP
  have hmem : ∀ y : G.N, (y : U) ∈ predecessors (swapOrdering a b R) b ↔
      R (Equiv.swap a b y) < R a := by
    intro y
    rw [coe_mem_predecessors, swapOrdering_apply, swapOrdering_apply, Equiv.swap_apply_right]
  have hP' : ∀ y : G.N, (y : U) ∈ P ↔ R y < R a := fun y => coe_mem_predecessors R y a
  have hsubP : P ⊆ G.N.erase a := predecessors_subset_erase R a
  have hsubQ : predecessors (swapOrdering a b R) b ⊆ G.N :=
    (predecessors_subset_erase _ b).trans (Finset.erase_subset _ _)
  have haP : (a : U) ∉ P := notMem_predecessors R a
  by_cases hbP : (b : U) ∈ P
  · have e : predecessors (swapOrdering a b R) b = insert (a : U) (P.erase b) := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x := ⟨⟨x, hsubQ hx⟩, rfl⟩
        rw [hmem] at hx
        by_cases hya : y = a
        · rw [hya]
          exact Finset.mem_insert_self _ _
        by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right] at hx
          exact absurd hx (lt_irrefl _)
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hx
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨fun e => hyb (Subtype.ext e), (hP' y).2 hx⟩)
      · intro hx
        rcases Finset.mem_insert.1 hx with hx | hx
        · rw [hx, hmem, Equiv.swap_apply_left]
          exact (hP' b).1 hbP
        · obtain ⟨hxb, hxP⟩ := Finset.mem_erase.1 hx
          obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x :=
            ⟨⟨x, (Finset.erase_subset _ _) (hsubP hxP)⟩, rfl⟩
          have hya : y ≠ a := fun e => haP (by rw [← e]; exact hxP)
          have hyb : y ≠ b := fun e => hxb (congrArg Subtype.val e)
          rw [hmem, Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact (hP' y).1 hxP
    have hab' : (a : U) ≠ b := fun e => hab (Subtype.ext e)
    have hT : P.erase b ⊆ (G.N.erase a).erase b := by
      intro x hx
      obtain ⟨hxb, hxP⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨hxb, hsubP hxP⟩
    have hint := h _ hT
    rw [e]
    simp only [margContrib] at hint ⊢
    conv_lhs => rw [← Finset.insert_erase hbP]
    rw [Finset.insert_comm (a : U) (b : U)]
    linarith
  · have e : predecessors (swapOrdering a b R) b = P := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x := ⟨⟨x, hsubQ hx⟩, rfl⟩
        rw [hmem] at hx
        by_cases hya : y = a
        · rw [hya, Equiv.swap_apply_left] at hx
          exact absurd ((hP' b).2 hx) hbP
        by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right] at hx
          exact absurd hx (lt_irrefl _)
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hx
        exact (hP' y).2 hx
      · intro hxP
        obtain ⟨y, rfl⟩ : ∃ y : G.N, (y : U) = x :=
          ⟨⟨x, (Finset.erase_subset _ _) (hsubP hxP)⟩, rfl⟩
        have hya : y ≠ a := fun e => haP (by rw [← e]; exact hxP)
        have hyb : y ≠ b := fun e => hbP (by rw [← e]; exact hxP)
        rw [hmem, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact (hP' y).1 hxP
    have hT : P ⊆ (G.N.erase a).erase b := by
      intro x hx
      exact Finset.mem_erase.2 ⟨fun e => hbP (e ▸ hx), hsubP hx⟩
    rw [e]
    exact h P hT

/-- Interchangeable players of `N` have the same Shapley value (summing claim 14.4 q over the
bijection `R ↦ R′`). -/
theorem shapley_eq_of_interchangeable (G : TUGame U) (a b : G.N)
    (h : IsInterchangeable G a b) : shapley G a = shapley G b := by
  rw [definition_291_2 G a.2, definition_291_2 G b.2]
  congr 1
  exact Fintype.sum_equiv (swapOrderingEquiv a b) _ _ fun R => claim_14_4_q G a b h R

/-- **Proposition 293.1(a)** (O&R, p. 293). The Shapley value satisfies SYM. -/
theorem proposition_293_1_sym (N : Finset U) : SatisfiesSYM N (shapley (U := U)) := by
  intro G hG i hi j hj h
  subst hG
  exact shapley_eq_of_interchangeable G ⟨i, hi⟩ ⟨j, hj⟩ h

/-- **Claim** (O&R, §14.4.2, p. 293). The Shapley value of a dummy `i ∈ N` is `v({i})`: each of
his marginal contributions is `v({i})`. -/
theorem claim_14_4_r (G : TUGame U) {i : U} (hi : i ∈ G.N) (hd : IsDummy G i) :
    shapley G i = G.v {i} := by
  rw [definition_291_2 G hi,
    Finset.sum_congr rfl fun R _ => hd _ (predecessors_subset_erase R ⟨i, hi⟩),
    Finset.sum_const, Finset.card_univ, card_ordering, nsmul_eq_mul]
  have : (G.N.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- **Proposition 293.1(b)** (O&R, p. 293). The Shapley value satisfies DUM. -/
theorem proposition_293_1_dum (N : Finset U) : SatisfiesDUM N (shapley (U := U)) := by
  intro G hG i hi hd
  subst hG
  exact claim_14_4_r G hi hd

/-- **Claim** (O&R, §14.4.2, p. 293). Marginal contributions are additive:
`u(S ∪ {i}) − u(S) = v(S ∪ {i}) − v(S) + w(S ∪ {i}) − w(S)` for `u = v + w`. -/
theorem claim_14_4_s (G H : TUGame U) (S : Finset U) (i : U) :
    margContrib (gameAdd G H) S i = margContrib G S i + margContrib H S i := by
  simp only [margContrib, gameAdd]
  ring

/-- **Proposition 293.1(c)** (O&R, p. 293). The Shapley value satisfies ADD. -/
theorem proposition_293_1_add (N : Finset U) : SatisfiesADD N (shapley (U := U)) := by
  intro G H hG hH i hi
  subst hG
  have hi' : i ∈ (gameAdd G H).N := hi
  rw [shapley_eq_sum_subsets _ hi', shapley_eq_sum_subsets G hi,
    shapley_eq_sum_subsets H (hH ▸ hi), hH, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [claim_14_4_s, mul_add]
  rfl

/-- The Shapley value is a value on `N`. -/
theorem shapley_isValueOn (N : Finset U) : IsValueOn N (shapley (U := U)) := by
  intro G hG
  subst hG
  exact shapley_efficient G

/-! ### Claim 14.4 t: unanimity games form a basis -/

/-- The Harsanyi dividend `α_T = ∑_{R ⊆ T} (−1)^{|T|−|R|} v(R)`: the coefficient of `v_T`. -/
noncomputable def harsanyi (G : TUGame U) (T : Finset U) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * G.v R

omit [DecidableEq U] in
/-- The dividend of the empty set is `0`. -/
theorem harsanyi_empty (G : TUGame U) : harsanyi G ∅ = 0 := by
  simp [harsanyi, G.v_empty]

omit [DecidableEq U] in
/-- The subsets of an image are the images of the subsets. -/
theorem powerset_map_labels (N : Finset U) (T : Finset (Fin N.card)) :
    (T.map (labelEmb N)).powerset =
      T.powerset.map ⟨fun R => R.map (labelEmb N), Finset.map_injective (labelEmb N)⟩ := by
  classical
  ext W
  simp only [Finset.mem_powerset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hW
    refine ⟨T.filter fun a => labelEmb N a ∈ W, Finset.filter_subset _ _, ?_⟩
    ext b
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ha
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hW hb)
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact Finset.map_subset_map.2 hR

omit [DecidableEq U] in
/-- **Bridge** to MWG 22: the dividend of the relabelled game is the Harsanyi dividend. -/
theorem dividend_toMWG (G : TUGame U) (T : Finset (Fin G.N.card)) :
    MWG.WelfareBargaining.dividend G.toMWG T = harsanyi G (T.map (labelEmb G.N)) := by
  rw [harsanyi, powerset_map_labels, Finset.sum_map]
  simp only [MWG.WelfareBargaining.dividend, Function.Embedding.coeFn_mk, Finset.card_map,
    TUGame.toMWG]

omit [DecidableEq U] in
/-- Möbius inversion (through MWG 22's `sum_dividend`): `v(S) = ∑_{T ⊆ S} α_T` for `S ⊆ N`. -/
theorem harsanyi_sum (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) :
    ∑ T ∈ S.powerset, harsanyi G T = G.v S := by
  obtain ⟨S', rfl⟩ := exists_map_labelEmb G.N hS
  rw [powerset_map_labels, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, ← dividend_toMWG]
  exact MWG.WelfareBargaining.sum_dividend G.toMWG S'

/-- **Claim** (O&R, §14.4.2, p. 293), existence: every game is a combination of unanimity
games on the subsets of `N`: `v(S) = ∑_{T ∈ 𝒞} α_T v_T(S)` for `S ⊆ N`. -/
theorem claim_14_4_t_exists (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) :
    G.v S = ∑ T ∈ nonemptySubsets G.N, (unanimityGame G.N T (harsanyi G T)).v S := by
  have h1 : ∀ T ∈ nonemptySubsets G.N, (unanimityGame G.N T (harsanyi G T)).v S =
      if T ⊆ S then harsanyi G T else 0 := by
    intro T hT
    simp only [unanimity_v, (mem_nonemptySubsets.1 hT).2, true_and]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← harsanyi_sum G hS,
    ← Finset.sum_filter_add_sum_filter_not S.powerset fun T => T.Nonempty]
  have h0 : ∑ T ∈ S.powerset.filter (fun T => ¬T.Nonempty), harsanyi G T = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hT
    rw [hT.2, harsanyi_empty]
  rw [h0, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp only [Finset.mem_filter, mem_nonemptySubsets, Finset.mem_powerset]
  exact ⟨fun h => ⟨⟨h.1.trans hS, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-- A unanimity game on a subset of `N` does not see worths outside `N`. -/
theorem unanimity_inter {N T : Finset U} (hTN : T ⊆ N) (c : ℝ) (S : Finset U) :
    (unanimityGame N T c).v (S ∩ N) = (unanimityGame N T c).v S := by
  simp only [unanimity_v, Finset.subset_inter_iff, hTN, and_true]

/-- The restriction of a game to the subsets of `N`: `v(S ∩ N)`. -/
def restrictGame (G : TUGame U) : TUGame U where
  N := G.N
  v S := G.v (S ∩ G.N)
  v_empty := by rw [Finset.empty_inter, G.v_empty]

/-- **Claim** (O&R, §14.4.2, p. 293), existence as an identity of games: the restriction of `v`
to the subsets of `N` is `∑_{T ∈ 𝒞} α_T v_T`. -/
theorem claim_14_4_t_game (G : TUGame U) :
    restrictGame G = gameSum G.N (nonemptySubsets G.N)
      (fun T => unanimityGame G.N T (harsanyi G T)) := by
  refine tuGame_eq rfl fun S => ?_
  simp only [restrictGame, gameSum]
  rw [claim_14_4_t_exists G Finset.inter_subset_right]
  exact Finset.sum_congr rfl fun T hT =>
    unanimity_inter (mem_nonemptySubsets.1 hT).1 _ S

/-- Unanimity games are linear in the coefficient. -/
theorem unanimity_sub (N T : Finset U) (c d : ℝ) (S : Finset U) :
    (unanimityGame N T (c - d)).v S = (unanimityGame N T c).v S - (unanimityGame N T d).v S := by
  simp only [unanimity_v]
  split_ifs <;> ring

/-- **Claim** (O&R, §14.4.2, p. 293), linear independence: if `∑_{T ∈ 𝒞} β_T v_T = 0` on the
subsets of `N` then every `β_T = 0` (a coalition `T` with `β_T ≠ 0` all of whose proper
subcoalitions have `β = 0` would give `∑ β_S v_S(T) = β_T ≠ 0`). -/
theorem claim_14_4_t_linearIndependent (N : Finset U) (β : Finset U → ℝ)
    (h : ∀ S ⊆ N, ∑ T ∈ nonemptySubsets N, (unanimityGame N T (β T)).v S = 0) :
    ∀ T ∈ nonemptySubsets N, β T = 0 := by
  suffices H : ∀ n, ∀ T ∈ nonemptySubsets N, T.card = n → β T = 0 from
    fun T hT => H _ T hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT hcard
    have hTN := (mem_nonemptySubsets.1 hT).1
    have hTne := (mem_nonemptySubsets.1 hT).2
    have e := h T hTN
    rw [Finset.sum_eq_single T] at e
    · simpa only [unanimity_v, hTne, Finset.Subset.refl, and_self, ↓reduceIte] using e
    · intro T' hT' hne
      simp only [unanimity_v]
      split_ifs with hsub
      · have hlt : T'.card < n :=
          hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub.2, hne⟩)
        exact ih _ hlt T' hT' rfl
      · rfl
    · intro h'
      exact absurd hT h'

/-- **Claim** (O&R, §14.4.2, p. 293), uniqueness: any coefficients representing `v` on the
subsets of `N` are the Harsanyi dividends. -/
theorem claim_14_4_t_unique (G : TUGame U) (c : Finset U → ℝ)
    (hc : ∀ S ⊆ G.N, G.v S = ∑ T ∈ nonemptySubsets G.N, (unanimityGame G.N T (c T)).v S) :
    ∀ T ∈ nonemptySubsets G.N, c T = harsanyi G T := by
  have H := claim_14_4_t_linearIndependent G.N (fun T => c T - harsanyi G T) fun S hS => by
    simp only [unanimity_sub, Finset.sum_sub_distrib]
    rw [← hc S hS, ← claim_14_4_t_exists G hS, sub_self]
  intro T hT
  linarith [H T hT]

/-- **Claim** (O&R, §14.4.2, p. 293). `(v_T)_{T ∈ 𝒞}` is a basis: every game on `N` is, on the
subsets of `N`, a combination `∑_{T ∈ 𝒞} α_T v_T`, with unique coefficients. -/
theorem claim_14_4_t (G : TUGame U) :
    (∀ S ⊆ G.N, G.v S = ∑ T ∈ nonemptySubsets G.N,
        (unanimityGame G.N T (harsanyi G T)).v S) ∧
      ∀ c : Finset U → ℝ, (∀ S ⊆ G.N, G.v S = ∑ T ∈ nonemptySubsets G.N,
        (unanimityGame G.N T (c T)).v S) → ∀ T ∈ nonemptySubsets G.N, c T = harsanyi G T :=
  ⟨fun _ hS => claim_14_4_t_exists G hS, claim_14_4_t_unique G⟩

/-! ### Claim 14.4 u -/

/-- **Claim** (O&R, §14.4.2, p. 293). If a value on `N` satisfies SYM and DUM, then for
nonempty `T ⊆ N` and every real `α`, `ψᵢ(α v_T) = α/|T|` for `i ∈ T` and `0` otherwise. (The
book states it for `α ≥ 0` and cites SYM and DUM; efficiency is also used.) -/
theorem claim_14_4_u {N T : Finset U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn N ψ)
    (hS : SatisfiesSYM N ψ) (hD : SatisfiesDUM N ψ) (hT : T.Nonempty) (hTN : T ⊆ N) (α : ℝ)
    {i : U} (hi : i ∈ N) :
    ψ (unanimityGame N T α) i = if i ∈ T then α / T.card else 0 := by
  have hnon : ∀ j ∈ N, j ∉ T → ψ (unanimityGame N T α) j = 0 := by
    intro j hj hjT
    obtain ⟨hd, h0⟩ := unanimity_isDummy_of_notMem (N := N) (c := α) hjT
    rw [hD _ rfl j hj hd, h0]
  have heq : ∀ j ∈ T, ∀ k ∈ T, ψ (unanimityGame N T α) j = ψ (unanimityGame N T α) k :=
    fun j hj k hk => hS _ rfl j (hTN hj) k (hTN hk) (unanimity_interchangeable hj hk)
  have hsum := hv (unanimityGame N T α) rfl
  have hval : (unanimityGame N T α).v N = α := by
    simp only [unanimity_v, hT, hTN, and_self, ↓reduceIte]
  obtain ⟨t, ht⟩ := hT
  have hsplit : ∑ j ∈ N, ψ (unanimityGame N T α) j = T.card * ψ (unanimityGame N T α) t := by
    rw [← Finset.sum_subset hTN fun j hj hjT => hnon j hj hjT,
      Finset.sum_congr rfl fun j hj => heq j hj t ht, Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < T.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨t, ht⟩)
  split_ifs with hiT
  · rw [heq i hiT t ht]
    rw [hsplit, hval] at hsum
    field_simp
    linarith
  · exact hnon i hi hiT

open Classical in
/-- The map "`v({i})` for dummies, `0` otherwise" (used to show that claim 14.4 u needs
efficiency). -/
noncomputable def dummyOnly (G : TUGame U) (i : U) : ℝ :=
  if IsDummy G i then G.v {i} else 0

/-- A player interchangeable with a dummy is a dummy (needed for Exercise 294.2(c)). -/
theorem isDummy_of_interchangeable {G : TUGame U} {i j : U} (hi : i ∈ G.N)
    (h : IsInterchangeable G i j) (hd : IsDummy G j) : IsDummy G i := by
  by_cases hij : i = j
  · subst hij
    exact hd
  intro S hS
  rw [h.singleton]
  by_cases hjS : j ∈ S
  · set T := S.erase j with hTdef
    have hT : T ⊆ (G.N.erase i).erase j := by
      intro x hx
      obtain ⟨hxj, hxS⟩ := Finset.mem_erase.1 hx
      exact Finset.mem_erase.2 ⟨hxj, hS hxS⟩
    have hiT : insert i T ⊆ G.N.erase j := by
      refine Finset.insert_subset (Finset.mem_erase.2 ⟨hij, hi⟩) fun x hx => ?_
      obtain ⟨hxj, hx'⟩ := Finset.mem_erase.1 (hT hx)
      exact Finset.mem_erase.2 ⟨hxj, (Finset.mem_erase.1 hx').2⟩
    have e1 := hd _ hiT
    have e2 := h T hT
    simp only [margContrib] at e1 e2 ⊢
    rw [← Finset.insert_erase hjS, ← hTdef, Finset.insert_comm]
    linarith
  · have hS' : S ⊆ (G.N.erase i).erase j := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hjS (e ▸ hx), hS hx⟩
    have hSj : S ⊆ G.N.erase j := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => hjS (e ▸ hx), (Finset.mem_erase.1 (hS hx)).2⟩
    rw [h S hS', hd S hSj]

/-- In the pair game `c · v_{p,q}` (`c ≠ 0`), `p` is not a dummy. -/
theorem unanimity_pair_not_dummy {N : Finset U} {p q : U} (hq : q ∈ N) (hpq : p ≠ q)
    {c : ℝ} (hc : c ≠ 0) : ¬IsDummy (unanimityGame N {p, q} c) p := by
  intro hd
  have e := hd {q} (Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨Ne.symm hpq, hq⟩))
  have hne : ({p, q} : Finset U) ≠ {p} := fun h => hpq (Eq.symm (Finset.mem_singleton.1
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))))
  simp only [margContrib, unanimity_v, Finset.insert_nonempty, Std.le_refl, and_self,
    ↓reduceIte, Finset.subset_singleton_iff, Finset.insert_ne_empty, Finset.insert_eq_self,
    Finset.mem_singleton, hpq, or_self, and_false, sub_zero, false_or, true_and,
    left_eq_ite_iff] at e
  exact hc (e hne)

/-- **Claim** (O&R, §14.4.2, p. 293), imprecision: SYM and DUM alone do not give claim 14.4 u.
The map `dummyOnly` (`v({i})` for dummies, `0` otherwise) satisfies SYM and DUM, but assigns
`0 ≠ 1/2` to a member of a two-player unanimity coalition; efficiency is needed. -/
theorem claim_14_4_u_needs_efficiency {N : Finset U} {p q : U} (hq : q ∈ N) (hpq : p ≠ q) :
    SatisfiesSYM N dummyOnly ∧ SatisfiesDUM N dummyOnly ∧
      dummyOnly (unanimityGame N {p, q} 1) p ≠ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G hG i hi j hj h
    subst hG
    by_cases hdi : IsDummy G i
    · have hdj : IsDummy G j := isDummy_of_interchangeable hj h.symm hdi
      simp only [dummyOnly, hdi, hdj, ↓reduceIte, h.singleton]
    · have hdj : ¬IsDummy G j := fun hdj => hdi (isDummy_of_interchangeable hi h hdj)
      simp only [dummyOnly, hdi, hdj, ↓reduceIte]
  · intro G _ i _ hd
    simp only [dummyOnly, hd, ↓reduceIte]
  · simp only [dummyOnly, unanimity_pair_not_dummy hq hpq one_ne_zero, ↓reduceIte]
    norm_num

/-! ### Claim 14.4 v and the uniqueness part of Proposition 293.1 -/

/-- The part of a game outside the subsets of `N`: `v(S) − v(S ∩ N)`. -/
def outsideGame (G : TUGame U) : TUGame U where
  N := G.N
  v S := G.v S - G.v (S ∩ G.N)
  v_empty := by rw [Finset.empty_inter, G.v_empty, sub_self]

/-- Under DUM and ADD, worths of sets that are not subsets of `N` do not matter:
`ψᵢ(v) = ψᵢ(v(· ∩ N))` (every player of `N` is a dummy with worth `0` in the remainder). -/
theorem value_eq_restrict {N : Finset U} {ψ : TUGame U → U → ℝ} (hD : SatisfiesDUM N ψ)
    (hA : SatisfiesADD N ψ) (G : TUGame U) (hG : G.N = N) {i : U} (hi : i ∈ N) :
    ψ G i = ψ (restrictGame G) i := by
  subst hG
  have e : G = gameAdd (restrictGame G) (outsideGame G) :=
    tuGame_eq rfl fun S => by
      simp only [gameAdd, restrictGame, outsideGame]
      ring
  have h0 : (outsideGame G).v {i} = 0 := by
    simp only [outsideGame, Finset.singleton_inter_of_mem hi, sub_self]
  have hd : IsDummy (outsideGame G) i := by
    intro S hS
    have h1 : insert i S ∩ G.N = insert i S :=
      Finset.inter_eq_left.2 (Finset.insert_subset hi (hS.trans (Finset.erase_subset _ _)))
    have h2 : S ∩ G.N = S := Finset.inter_eq_left.2 (hS.trans (Finset.erase_subset _ _))
    rw [h0]
    simp only [margContrib, outsideGame, h1, h2, sub_self]
  conv_lhs => rw [e]
  rw [hA (restrictGame G) (outsideGame G) rfl rfl i hi, hD (outsideGame G) rfl i hi hd, h0,
    add_zero]

/-- The coalitions with positive dividend. -/
noncomputable def harsanyiPos (G : TUGame U) : Finset (Finset U) :=
  (nonemptySubsets G.N).filter fun T => 0 < harsanyi G T

/-- The coalitions with negative dividend. -/
noncomputable def harsanyiNeg (G : TUGame U) : Finset (Finset U) :=
  (nonemptySubsets G.N).filter fun T => harsanyi G T < 0

/-- **Claim** (O&R, §14.4.2, p. 294). On the subsets of `N`,
`v = ∑_{α_T > 0} α_T v_T − ∑_{α_T < 0} (−α_T v_T)`. -/
theorem claim_14_4_v (G : TUGame U) {S : Finset U} (hS : S ⊆ G.N) :
    G.v S = ∑ T ∈ harsanyiPos G, (unanimityGame G.N T (harsanyi G T)).v S -
      ∑ T ∈ harsanyiNeg G, (unanimityGame G.N T (-harsanyi G T)).v S := by
  rw [claim_14_4_t_exists G hS, harsanyiPos, harsanyiNeg, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [unanimity_v]
  split_ifs <;> linarith

/-- **Claim** (O&R, §14.4.2, p. 294), as an identity of games:
`v + ∑_{α_T < 0} (−α_T v_T) = ∑_{α_T > 0} α_T v_T` (with `v` restricted to the subsets of `N`). -/
theorem claim_14_4_v_game (G : TUGame U) :
    gameAdd (restrictGame G)
        (gameSum G.N (harsanyiNeg G) fun T => unanimityGame G.N T (-harsanyi G T)) =
      gameSum G.N (harsanyiPos G) fun T => unanimityGame G.N T (harsanyi G T) := by
  refine tuGame_eq rfl fun S => ?_
  simp only [gameAdd, restrictGame, gameSum]
  rw [claim_14_4_v G Finset.inter_subset_right]
  have hp : ∑ T ∈ harsanyiPos G, (unanimityGame G.N T (harsanyi G T)).v (S ∩ G.N) =
      ∑ T ∈ harsanyiPos G, (unanimityGame G.N T (harsanyi G T)).v S :=
    Finset.sum_congr rfl fun T hT =>
      unanimity_inter (mem_nonemptySubsets.1 (Finset.mem_filter.1 hT).1).1 _ S
  have hn : ∑ T ∈ harsanyiNeg G, (unanimityGame G.N T (-harsanyi G T)).v (S ∩ G.N) =
      ∑ T ∈ harsanyiNeg G, (unanimityGame G.N T (-harsanyi G T)).v S :=
    Finset.sum_congr rfl fun T hT =>
      unanimity_inter (mem_nonemptySubsets.1 (Finset.mem_filter.1 hT).1).1 _ S
  rw [hp, hn]
  ring

/-- **Claim** (O&R, §14.4.2, p. 294). A value on `N` with SYM, DUM and ADD is determined:
`ψᵢ(v) = ∑_{α_T > 0} [i ∈ T] α_T/|T| − ∑_{α_T < 0} [i ∈ T] (−α_T)/|T|` (ADD applied to
`v + ∑_{α_T<0} (−α_T v_T) = ∑_{α_T>0} α_T v_T`, then claim 14.4 u with nonnegative weights). -/
theorem claim_14_4_v_value {N : Finset U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn N ψ)
    (hS : SatisfiesSYM N ψ) (hD : SatisfiesDUM N ψ) (hA : SatisfiesADD N ψ) (G : TUGame U)
    (hG : G.N = N) {i : U} (hi : i ∈ N) :
    ψ G i = ∑ T ∈ harsanyiPos G, (if i ∈ T then harsanyi G T / T.card else 0) -
      ∑ T ∈ harsanyiNeg G, (if i ∈ T then -harsanyi G T / T.card else 0) := by
  have h1 := value_eq_restrict hD hA G hG hi
  subst hG
  have h2 := congrArg (fun K => ψ K i) (claim_14_4_v_game G)
  rw [hA (restrictGame G)
      (gameSum G.N (harsanyiNeg G) fun T => unanimityGame G.N T (-harsanyi G T)) rfl rfl i hi,
    hA.sum (harsanyiNeg G) (fun T => unanimityGame G.N T (-harsanyi G T)) (fun _ _ => rfl) hi,
    hA.sum (harsanyiPos G) (fun T => unanimityGame G.N T (harsanyi G T)) (fun _ _ => rfl) hi]
    at h2
  have hp : ∑ T ∈ harsanyiPos G, ψ (unanimityGame G.N T (harsanyi G T)) i =
      ∑ T ∈ harsanyiPos G, (if i ∈ T then harsanyi G T / T.card else 0) :=
    Finset.sum_congr rfl fun T hT => by
      obtain ⟨hT', _⟩ := Finset.mem_filter.1 hT
      exact claim_14_4_u hv hS hD (mem_nonemptySubsets.1 hT').2 (mem_nonemptySubsets.1 hT').1
        _ hi
  have hn : ∑ T ∈ harsanyiNeg G, ψ (unanimityGame G.N T (-harsanyi G T)) i =
      ∑ T ∈ harsanyiNeg G, (if i ∈ T then -harsanyi G T / T.card else 0) :=
    Finset.sum_congr rfl fun T hT => by
      obtain ⟨hT', _⟩ := Finset.mem_filter.1 hT
      exact claim_14_4_u hv hS hD (mem_nonemptySubsets.1 hT').2 (mem_nonemptySubsets.1 hT').1
        _ hi
  linarith

/-- **Proposition 293.1(d)** (O&R, p. 293). The Shapley value is the only value on `N` that
satisfies SYM, DUM and ADD: any such value agrees with `φ` on every game on `N`. -/
theorem proposition_293_1_unique {N : Finset U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn N ψ)
    (hS : SatisfiesSYM N ψ) (hD : SatisfiesDUM N ψ) (hA : SatisfiesADD N ψ) (G : TUGame U)
    (hG : G.N = N) {i : U} (hi : i ∈ N) : ψ G i = shapley G i := by
  rw [claim_14_4_v_value hv hS hD hA G hG hi,
    claim_14_4_v_value (shapley_isValueOn N) (proposition_293_1_sym N)
      (proposition_293_1_dum N) (proposition_293_1_add N) G hG hi]

/-- **Proposition 293.1** (O&R, p. 293). A map is a value on `N` satisfying SYM, DUM and ADD
iff it coincides with the Shapley value on the games on `N`. -/
theorem proposition_293_1 (N : Finset U) (ψ : TUGame U → U → ℝ) :
    (IsValueOn N ψ ∧ SatisfiesSYM N ψ ∧ SatisfiesDUM N ψ ∧ SatisfiesADD N ψ) ↔
      ∀ G : TUGame U, G.N = N → ∀ i ∈ N, ψ G i = shapley G i := by
  constructor
  · rintro ⟨hv, hS, hD, hA⟩ G hG i hi
    exact proposition_293_1_unique hv hS hD hA G hG hi
  · intro h
    refine ⟨fun G hG => ?_, fun G hG i hi j hj hij => ?_, fun G hG i hi hd => ?_,
      fun G H hG hH i hi => ?_⟩
    · rw [Finset.sum_congr rfl fun i hi => h G hG i hi]
      exact shapley_isValueOn N G hG
    · rw [h G hG i hi, h G hG j hj]
      exact proposition_293_1_sym N G hG i hi j hj hij
    · rw [h G hG i hi]
      exact proposition_293_1_dum N G hG i hi hd
    · rw [h (gameAdd G H) hG i hi, h G hG i hi, h H hH i hi]
      exact proposition_293_1_add N G H hG hH i hi

/-! ### Comparison with MWG's axioms -/

/-- O&R's dummy notion for an MWG game on `Fin n`: `v(S ∪ {i}) − v(S) = v({i})` for `i ∉ S`. -/
def MWGIsORDummy {n : ℕ} (v : MWG.WelfareBargaining.Game n) (i : Fin n) : Prop :=
  ∀ S, i ∉ S → v (insert i S) - v S = v {i}

/-- O&R's interchangeability for an MWG game on `Fin n`. -/
def MWGIsORInterchangeable {n : ℕ} (v : MWG.WelfareBargaining.Game n) (i j : Fin n) : Prop :=
  ∀ S, i ∉ S → j ∉ S → v (insert i S) - v S = v (insert j S) - v S

/-- O&R's SYM for a solution on MWG games. -/
def MWGORSym {n : ℕ} (f : MWG.WelfareBargaining.Game n → Fin n → ℝ) : Prop :=
  ∀ v : MWG.WelfareBargaining.Game n, v ∅ = 0 → ∀ i j, MWGIsORInterchangeable v i j →
    f v i = f v j

/-- O&R's DUM for a solution on MWG games. -/
def MWGORDum {n : ℕ} (f : MWG.WelfareBargaining.Game n → Fin n → ℝ) : Prop :=
  ∀ v : MWG.WelfareBargaining.Game n, v ∅ = 0 → ∀ i, MWGIsORDummy v i → f v i = v {i}

omit [DecidableEq U] in
/-- MWG's dummy (a null player, `v(S ∪ {i}) = v(S)` for all `S`) is exactly an O&R dummy with
`v({i}) = 0`. -/
theorem mwg_null_iff_orDummy {n : ℕ} (v : MWG.WelfareBargaining.Game n) (hv : v ∅ = 0)
    (i : Fin n) : (∀ S, v (insert i S) = v S) ↔ MWGIsORDummy v i ∧ v {i} = 0 := by
  constructor
  · intro h
    have h0 : v {i} = 0 := by rw [← Finset.insert_empty, h ∅, hv]
    exact ⟨fun S _ => by rw [h S, sub_self, h0], h0⟩
  · rintro ⟨hd, h0⟩ S
    by_cases hiS : i ∈ S
    · rw [Finset.insert_eq_of_mem hiS]
    · linarith [hd S hiS]

omit [DecidableEq U] in
/-- O&R's DUM implies MWG's dummy axiom `CoopDummy`. -/
theorem coopDummy_of_mwgORDum {n : ℕ} {f : MWG.WelfareBargaining.Game n → Fin n → ℝ}
    (hf : MWGORDum f) : MWG.WelfareBargaining.CoopDummy f := by
  intro v i hv hnull
  obtain ⟨hd, h0⟩ := (mwg_null_iff_orDummy v hv i).1 hnull
  rw [hf v hv i hd, h0]

omit [DecidableEq U] in
/-- MWG's dummy axiom does not imply O&R's DUM: the zero solution on one-player games satisfies
`CoopDummy` but not DUM (in `v(S) = |S|` the player is an O&R dummy with `v({0}) = 1`). -/
theorem mwgORDum_strictly_stronger :
    MWG.WelfareBargaining.CoopDummy (fun (_ : MWG.WelfareBargaining.Game 1) (_ : Fin 1) =>
      (0 : ℝ)) ∧
      ¬MWGORDum (fun (_ : MWG.WelfareBargaining.Game 1) (_ : Fin 1) => (0 : ℝ)) := by
  refine ⟨fun _ _ _ _ => rfl, fun h => ?_⟩
  have hd : MWGIsORDummy (fun S : Finset (Fin 1) => (S.card : ℝ)) 0 := by
    intro S hS
    change ((insert 0 S).card : ℝ) - S.card = (({0} : Finset (Fin 1)).card : ℝ)
    rw [Finset.card_insert_of_notMem hS, Finset.card_singleton]
    push_cast
    ring
  have := h (fun S : Finset (Fin 1) => (S.card : ℝ)) (by simp) 0 hd
  simp at this

omit [DecidableEq U] in
/-- An O&R-interchangeable pair is invariant under the transposition of the two players. -/
theorem map_swap_of_mwgIsORInterchangeable {n : ℕ} {v : MWG.WelfareBargaining.Game n}
    {i j : Fin n} (h : MWGIsORInterchangeable v i j) (S : Finset (Fin n)) :
    v (S.map (Equiv.swap i j).toEmbedding) = v S := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [MWG.CoreFoundations.map_swap_of_iff (iff_of_true hi hj)]
  · rw [MWG.CoreFoundations.map_swap_of_mem_notMem hi hj]
    have e := h (S.erase i) (Finset.notMem_erase i S)
      (fun hx => hj (Finset.mem_of_mem_erase hx))
    rw [Finset.insert_erase hi] at e
    linarith
  · rw [Equiv.swap_comm, MWG.CoreFoundations.map_swap_of_mem_notMem hj hi]
    have e := h (S.erase j) (fun hx => hi (Finset.mem_of_mem_erase hx))
      (Finset.notMem_erase j S)
    rw [Finset.insert_erase hj] at e
    linarith
  · rw [MWG.CoreFoundations.map_swap_of_iff (iff_of_false hi hj)]

omit [DecidableEq U] in
/-- MWG's anonymity (`CoopSymmetric`) implies O&R's SYM. -/
theorem mwgORSym_of_coopSymmetric {n : ℕ} {f : MWG.WelfareBargaining.Game n → Fin n → ℝ}
    (hf : MWG.WelfareBargaining.CoopSymmetric f) : MWGORSym f := by
  intro v hv i j h
  have e := hf v (Equiv.swap i j) hv i
  rw [Equiv.swap_apply_left] at e
  have hfun : (fun S => v (S.map (Equiv.swap i j).toEmbedding)) = v :=
    funext (map_swap_of_mwgIsORInterchangeable h)
  rw [hfun] at e
  exact e

omit [DecidableEq U] in
/-- MWG 18's symmetry (`MWGSymmetric`, roles permuted) implies O&R's SYM. -/
theorem mwgORSym_of_mwgSymmetric {n : ℕ} {f : MWG.WelfareBargaining.Game n → Fin n → ℝ}
    (hf : MWG.CoreFoundations.MWGSymmetric f) : MWGORSym f := fun v hv i j h =>
  hf v v i j hv ((MWG.CoreFoundations.rolesPermuted_iff v v i j).2 fun S =>
    (map_swap_of_mwgIsORInterchangeable h S).symm)

omit [DecidableEq U] in
/-- O&R's SYM does not imply MWG's symmetry axioms: on two-player games, `f(v)ᵢ = v({0})`
satisfies SYM (all payoffs are equal) but neither `CoopSymmetric` nor `MWGSymmetric`. -/
theorem mwgORSym_not_symmetric :
    MWGORSym (fun (v : MWG.WelfareBargaining.Game 2) (_ : Fin 2) => v {0}) ∧
      ¬MWG.WelfareBargaining.CoopSymmetric
        (fun (v : MWG.WelfareBargaining.Game 2) (_ : Fin 2) => v {0}) ∧
      ¬MWG.CoreFoundations.MWGSymmetric
        (fun (v : MWG.WelfareBargaining.Game 2) (_ : Fin 2) => v {0}) := by
  set w : MWG.WelfareBargaining.Game 2 := fun S => if (1 : Fin 2) ∈ S then 1 else 0 with hw
  have hw0 : w ∅ = 0 := by simp [hw]
  have hmap : ({0} : Finset (Fin 2)).map (Equiv.swap (0 : Fin 2) 1).toEmbedding = {1} := by
    simp
  refine ⟨fun _ _ _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · have e := h w (Equiv.swap 0 1) hw0 0
    simp only [hmap] at e
    simp [hw] at e
  · have hr : MWG.CoreFoundations.RolesPermuted w
        (fun S => w (S.map (Equiv.swap (0 : Fin 2) 1).toEmbedding)) 0 1 := by
      refine (MWG.CoreFoundations.rolesPermuted_iff _ _ 0 1).2 fun S => ?_
      rw [Finset.map_map]
      congr 1
      ext x
      simp
    have e := h _ _ 0 1 hw0 hr
    simp only [hmap] at e
    simp [hw] at e

/-- On a game on `N`, the MWG null-player property is the O&R dummy property with
`v({i}) = 0`. -/
theorem null_iff_isDummy_zero (G : TUGame U) (i : U) :
    (∀ S ⊆ G.N, G.v (insert i S) = G.v S) ↔ IsDummy G i ∧ G.v {i} = 0 := by
  constructor
  · intro h
    have h0 : G.v {i} = 0 := by
      rw [← Finset.insert_empty, h ∅ (Finset.empty_subset _), G.v_empty]
    refine ⟨fun S hS => ?_, h0⟩
    rw [margContrib, h S (hS.trans (Finset.erase_subset _ _)), sub_self, h0]
  · rintro ⟨hd, h0⟩ S hS
    by_cases hiS : i ∈ S
    · rw [Finset.insert_eq_of_mem hiS]
    · have hS' : S ⊆ G.N.erase i := fun x hx =>
        Finset.mem_erase.2 ⟨fun e => hiS (e ▸ hx), hS hx⟩
      have e := hd S hS'
      simp only [margContrib] at e
      linarith

/-! ### Exercise 294.2: independence of the axioms -/

/-- **Exercise 294.2(a)** (O&R, p. 294). The orderings of `N` in which `p` is first. -/
def firstOrderings (N : Finset U) (p : U) : Finset (Ordering N) :=
  Finset.univ.filter fun R => ∀ j : N, (j : U) = p ∨ p ∈ predecessors R j

/-- There is an ordering of `N` with `p` first (if `p ∈ N`). -/
theorem firstOrderings_nonempty {N : Finset U} {p : U} (hp : p ∈ N) :
    (firstOrderings N p).Nonempty := by
  have hpos : 0 < N.card := Finset.card_pos.2 ⟨p, hp⟩
  refine ⟨N.equivFin.trans (Equiv.swap (N.equivFin ⟨p, hp⟩) ⟨0, hpos⟩),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩⟩
  by_cases hj : (j : U) = p
  · exact Or.inl hj
  · right
    rw [mem_predecessors]
    refine ⟨hp, ?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    have hjk : N.equivFin j ≠ N.equivFin ⟨p, hp⟩ := fun e =>
      hj (congrArg Subtype.val (N.equivFin.injective e))
    have hne : Equiv.swap (N.equivFin ⟨p, hp⟩) ⟨0, hpos⟩ (N.equivFin j) ≠ ⟨0, hpos⟩ := by
      intro e
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
      exact hjk e
    exact lt_of_le_of_ne (Fin.le_iff_val_le_val.2 (Nat.zero_le _)) (Ne.symm hne)

/-- `p` is first in `R` iff `R` puts `p` in position `0`. -/
theorem mem_firstOrderings_iff {N : Finset U} {p : U} (hp : p ∈ N) (R : Ordering N) :
    R ∈ firstOrderings N p ↔ (R ⟨p, hp⟩ : ℕ) = 0 := by
  rw [firstOrderings, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hne
    obtain ⟨j, hj⟩ := R.surjective ⟨0, Finset.card_pos.2 ⟨p, hp⟩⟩
    rcases h j with e | hpj
    · apply hne
      have : j = ⟨p, hp⟩ := Subtype.ext e
      rw [← this, hj]
    · rw [mem_predecessors] at hpj
      obtain ⟨_, hlt⟩ := hpj
      rw [hj, Fin.lt_def] at hlt
      exact Nat.not_lt_zero _ hlt
  · intro h j
    by_cases e : (j : U) = p
    · exact Or.inl e
    · right
      rw [mem_predecessors]
      refine ⟨hp, ?_⟩
      have hne : R j ≠ R ⟨p, hp⟩ := fun h' => e (congrArg Subtype.val (R.injective h'))
      rw [Fin.lt_def, h]
      exact Nat.pos_of_ne_zero fun h0 => hne (Fin.ext (h0.trans h.symm))

/-- **Exercise 294.2(a)** (O&R, p. 294). There are `(|N| − 1)!` orderings of `N` with `p ∈ N`
first: the positions of `p` split the `|N|!` orderings into `|N|` classes of equal size. -/
theorem card_firstOrderings {N : Finset U} {p : U} (hp : p ∈ N) :
    (firstOrderings N p).card = (N.card - 1).factorial := by
  have hpos : 0 < N.card := Finset.card_pos.2 ⟨p, hp⟩
  set z : Fin N.card := ⟨0, hpos⟩
  have hfib : ∀ a : Fin N.card,
      (Finset.univ.filter fun R : Ordering N => R ⟨p, hp⟩ = a).card =
        (firstOrderings N p).card := by
    intro a
    refine Finset.card_bij (fun R _ => R.trans (Equiv.swap a z)) ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter] at hR
      rw [mem_firstOrderings_iff hp]
      simp [hR.2, z]
    · intro R₁ _ R₂ _ h
      ext x
      have := congrArg (fun e => e x) h
      simp only [Equiv.trans_apply] at this
      rw [(Equiv.swap a z).injective this]
    · intro R hR
      refine ⟨R.trans (Equiv.swap a z), ?_, ?_⟩
      · rw [mem_firstOrderings_iff hp] at hR
        have hR' : R ⟨p, hp⟩ = z := Fin.ext hR
        simp [hR']
      · ext x
        simp
  have htot := Finset.card_eq_sum_card_fiberwise
    (f := fun R : Ordering N => R ⟨p, hp⟩) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, card_ordering, Finset.sum_congr rfl fun a _ => hfib a,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm, Nat.factorial_succ] at htot
  rw [hm, Nat.succ_sub_one]
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) htot).symm

/-- If `p` is first in `R` then `q ≠ p` is not a predecessor of `p`. -/
theorem notMem_predecessors_first {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) {R : Ordering N} (hR : R ∈ firstOrderings N p) :
    q ∉ predecessors R ⟨p, hp⟩ := by
  intro hqp
  rcases (Finset.mem_filter.1 hR).2 ⟨q, hq⟩ with e | hpq'
  · exact hpq e.symm
  · rw [coe_mem_predecessors R ⟨q, hq⟩ ⟨p, hp⟩] at hqp
    rw [mem_predecessors] at hpq'
    obtain ⟨_, h⟩ := hpq'
    exact lt_asymm h hqp

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψᵢ(v)` is the average marginal contribution of `i`
over the orderings of `N` in which the designated player `p` ("player 1") is first. -/
noncomputable def exerciseA (p : U) (G : TUGame U) (i : U) : ℝ :=
  if hi : i ∈ G.N then
    (1 / ((firstOrderings G.N p).card : ℝ)) *
      ∑ R ∈ firstOrderings G.N p, margContrib G (predecessors R ⟨i, hi⟩) i
  else 0

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` is a value on `N` (if `p ∈ N`). -/
theorem exercise_294_2_a_value {N : Finset U} {p : U} (hp : p ∈ N) :
    IsValueOn N (exerciseA p) := by
  intro G hG
  subst hG
  have hc : ((firstOrderings G.N p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (firstOrderings_nonempty hp).card_pos.ne'
  rw [← Finset.sum_coe_sort G.N]
  simp only [exerciseA, Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta]
  rw [← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun R _ => sum_margContrib_ordering G R, Finset.sum_const,
    nsmul_eq_mul]
  field_simp

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` satisfies DUM (if `p ∈ N`). -/
theorem exercise_294_2_a_dum {N : Finset U} {p : U} (hp : p ∈ N) :
    SatisfiesDUM N (exerciseA p) := by
  intro G hG i hi hd
  subst hG
  have hc : ((firstOrderings G.N p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (firstOrderings_nonempty hp).card_pos.ne'
  simp only [exerciseA, hi, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun R _ => hd _ (predecessors_subset_erase R ⟨i, hi⟩),
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` satisfies ADD. -/
theorem exercise_294_2_a_add {N : Finset U} (p : U) : SatisfiesADD N (exerciseA p) := by
  intro G H hG hH i hi
  obtain ⟨GN, Gv, Ge⟩ := G
  obtain ⟨HN, Hv, He⟩ := H
  simp only at hG hH
  subst hG hH
  simp only [exerciseA, gameAdd, hi, ↓reduceDIte]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [margContrib]
  ring

/-- **Exercise 294.2(a)** (O&R, p. 294). `ψ` violates SYM when `N` has a second player `q`:
in `v_{p,q}` the players `p, q` are interchangeable, but `ψ_p = 0` and `ψ_q = 1`. -/
theorem exercise_294_2_a_not_sym {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) : ¬SatisfiesSYM N (exerciseA p) := by
  intro hS
  have hpT : p ∈ ({p, q} : Finset U) := Finset.mem_insert_self _ _
  have hqT : q ∈ ({p, q} : Finset U) := Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have h := hS (unanimityGame N {p, q} 1) rfl p hp q hq (unanimity_interchangeable hpT hqT)
  have hc : ((firstOrderings (unanimityGame N {p, q} 1).N p).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (firstOrderings_nonempty (N := N) hp).card_pos.ne'
  have hp' : p ∈ (unanimityGame N {p, q} 1).N := hp
  have hq' : q ∈ (unanimityGame N {p, q} 1).N := hq
  have h0 : exerciseA p (unanimityGame N {p, q} 1) p = 0 := by
    simp only [exerciseA, hp', ↓reduceDIte]
    rw [Finset.sum_eq_zero fun R hR => ?_, mul_zero]
    refine unanimity_margContrib_eq_zero hqT ?_
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hpq, notMem_predecessors_first hp hq hpq hR⟩
  have h1 : exerciseA p (unanimityGame N {p, q} 1) q = 1 := by
    have hterm : ∀ R ∈ firstOrderings (unanimityGame N {p, q} 1).N p,
        margContrib (unanimityGame N {p, q} 1) (predecessors R ⟨q, hq'⟩) q = 1 := by
      intro R hR
      have hpR : p ∈ predecessors R ⟨q, hq'⟩ :=
        ((Finset.mem_filter.1 hR).2 ⟨q, hq'⟩).resolve_left (Ne.symm hpq)
      refine unanimity_margContrib_eq (Finset.insert_nonempty _ _) ?_ ?_
      · exact Finset.insert_subset (Finset.mem_insert_of_mem hpR)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      · exact fun hsub => notMem_predecessors R ⟨q, hq'⟩ (hsub hqT)
    simp only [exerciseA, hq', ↓reduceDIte]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [h0, h1] at h
  exact zero_ne_one h

omit [DecidableEq U] in
/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` is a value on `N`. -/
theorem exercise_294_2_b_value (N : Finset U) : IsValueOn N exerciseB := by
  intro G hG
  subst hG
  simp only [exerciseB, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : G.N.card = 0
  · rw [Finset.card_eq_zero.1 hc, G.v_empty]
    simp
  · have : (G.N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp

/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` satisfies SYM. -/
theorem exercise_294_2_b_sym (N : Finset U) : SatisfiesSYM N exerciseB :=
  fun _ _ _ _ _ _ _ => rfl

omit [DecidableEq U] in
/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` satisfies ADD. -/
theorem exercise_294_2_b_add (N : Finset U) : SatisfiesADD N exerciseB := by
  intro G H hG hH i _
  simp only [exerciseB, gameAdd, hG, hH]
  rw [add_div]

/-- **Exercise 294.2(b)** (O&R, p. 294). `v(N)/|N|` violates DUM when `N` has two players:
in `v_{p}` the player `q ≠ p` is a dummy with `v({q}) = 0` but gets `1/|N|`. -/
theorem exercise_294_2_b_not_dum {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) : ¬SatisfiesDUM N exerciseB := by
  intro hD
  have hqT : q ∉ ({p} : Finset U) := by
    rw [Finset.mem_singleton]
    exact Ne.symm hpq
  obtain ⟨hd, h0⟩ := unanimity_isDummy_of_notMem (N := N) (c := 1) hqT
  have h := hD _ rfl q hq hd
  rw [h0] at h
  have hv : (unanimityGame N {p} 1).v N = 1 := by
    simp only [unanimity_v, Finset.singleton_nonempty, Finset.singleton_subset_iff, hp,
      and_self, ↓reduceIte]
  have hcard : (0 : ℝ) < N.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨p, hp⟩)
  simp only [exerciseB] at h
  change (unanimityGame N {p} 1).v N / N.card = 0 at h
  rw [hv, div_eq_zero_iff] at h
  rcases h with h | h
  · exact one_ne_zero h
  · exact hcard.ne' h

open Classical in
/-- **Exercise 294.2(c)** (O&R, p. 294). `D(v)`, the set of dummies of `v` in `N`. -/
noncomputable def dummySet (G : TUGame U) : Finset U :=
  G.N.filter fun i => IsDummy G i

open Classical in
/-- **Exercise 294.2(c)** (O&R, p. 294). `ψᵢ(v) = v({i})` for dummies and
`(v(N) − ∑_{j∈D(v)} v({j}))/|N ∖ D(v)|` for the other players. -/
noncomputable def exerciseC (G : TUGame U) (i : U) : ℝ :=
  if i ∈ dummySet G then G.v {i}
  else (G.v G.N - ∑ j ∈ dummySet G, G.v {j}) / (G.N \ dummySet G).card

/-- Membership in `D(v)`. -/
theorem mem_dummySet {G : TUGame U} {i : U} : i ∈ dummySet G ↔ i ∈ G.N ∧ IsDummy G i := by
  classical
  simp only [dummySet, Finset.mem_filter]

/-- `ψ` of Exercise 294.2(c) for a dummy. -/
theorem exerciseC_of_mem {G : TUGame U} {i : U} (h : i ∈ dummySet G) :
    exerciseC G i = G.v {i} := by
  simp only [exerciseC, h, ↓reduceIte]

/-- `ψ` of Exercise 294.2(c) for a non-dummy. -/
theorem exerciseC_of_notMem {G : TUGame U} {i : U} (h : i ∉ dummySet G) :
    exerciseC G i = (G.v G.N - ∑ j ∈ dummySet G, G.v {j}) / (G.N \ dummySet G).card := by
  simp only [exerciseC, h, ↓reduceIte]

/-- **Exercise 294.2(c)** (O&R, p. 294), the case `D(v) = N`: if every player is a dummy then
`v(S) = ∑_{j∈S} v({j})` for `S ⊆ N`, in particular `v(N) = ∑_{j∈N} v({j})`. -/
theorem sum_singletons_of_all_dummies {G : TUGame U} (h : ∀ i ∈ G.N, IsDummy G i) :
    ∀ S ⊆ G.N, G.v S = ∑ j ∈ S, G.v {j} := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [G.v_empty, Finset.sum_empty]
  | insert a s ha ih =>
    intro hS
    have hs : s ⊆ G.N := (Finset.subset_insert a s).trans hS
    have haN : a ∈ G.N := hS (Finset.mem_insert_self a s)
    have hs' : s ⊆ G.N.erase a := fun x hx =>
      Finset.mem_erase.2 ⟨fun e => ha (e ▸ hx), hs hx⟩
    have e := h a haN s hs'
    simp only [margContrib] at e
    rw [Finset.sum_insert ha, ← ih hs]
    linarith

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` is a value on `N` (when `D(v) = N` the first
line of the formula is vacuous and efficiency uses `sum_singletons_of_all_dummies`). -/
theorem exercise_294_2_c_value (N : Finset U) : IsValueOn N exerciseC := by
  intro G hG
  subst hG
  have hDN : dummySet G ⊆ G.N := fun i hi => (mem_dummySet.1 hi).1
  rw [← Finset.sum_sdiff hDN,
    Finset.sum_congr rfl fun i hi => exerciseC_of_notMem (Finset.mem_sdiff.1 hi).2,
    Finset.sum_congr rfl fun i hi => exerciseC_of_mem hi, Finset.sum_const, nsmul_eq_mul]
  by_cases hc : (G.N \ dummySet G).card = 0
  · have hall : ∀ i ∈ G.N, IsDummy G i := by
      intro i hi
      by_contra hd
      have : i ∈ G.N \ dummySet G :=
        Finset.mem_sdiff.2 ⟨hi, fun h => hd (mem_dummySet.1 h).2⟩
      rw [Finset.card_eq_zero.1 hc] at this
      exact Finset.notMem_empty i this
    have hDeq : dummySet G = G.N :=
      Finset.Subset.antisymm hDN fun i hi => mem_dummySet.2 ⟨hi, hall i hi⟩
    rw [hc, Nat.cast_zero, zero_mul, zero_add, hDeq]
    exact (sum_singletons_of_all_dummies hall G.N (Finset.Subset.refl _)).symm
  · have : ((G.N \ dummySet G).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc
    field_simp
    ring

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` satisfies SYM: a player interchangeable with a
dummy is a dummy with the same worth alone. -/
theorem exercise_294_2_c_sym (N : Finset U) : SatisfiesSYM N exerciseC := by
  intro G hG i hi j hj h
  subst hG
  by_cases hdi : IsDummy G i
  · have hdj : IsDummy G j := isDummy_of_interchangeable hj h.symm hdi
    rw [exerciseC_of_mem (mem_dummySet.2 ⟨hi, hdi⟩), exerciseC_of_mem (mem_dummySet.2 ⟨hj, hdj⟩),
      h.singleton]
  · have hdj : ¬IsDummy G j := fun hdj => hdi (isDummy_of_interchangeable hi h hdj)
    rw [exerciseC_of_notMem fun hm => hdi (mem_dummySet.1 hm).2,
      exerciseC_of_notMem fun hm => hdj (mem_dummySet.1 hm).2]

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` satisfies DUM. -/
theorem exercise_294_2_c_dum (N : Finset U) : SatisfiesDUM N exerciseC := by
  intro G hG i hi hd
  subst hG
  exact exerciseC_of_mem (mem_dummySet.2 ⟨hi, hd⟩)

/-- `ψ` of Exercise 294.2(c) when exactly two players `p, q` are not dummies and all other
players are dummies with worth `0` alone: `ψ_p = v(N)/2`. -/
theorem exerciseC_two {G : TUGame U} {p q : U} (hp : p ∈ G.N) (hq : q ∈ G.N) (hpq : p ≠ q)
    (hdp : ¬IsDummy G p) (hdq : ¬IsDummy G q)
    (hr : ∀ r ∈ G.N, r ≠ p → r ≠ q → IsDummy G r ∧ G.v {r} = 0) :
    exerciseC G p = G.v G.N / 2 := by
  rw [exerciseC_of_notMem fun hm => hdp (mem_dummySet.1 hm).2]
  have h0 : ∑ j ∈ dummySet G, G.v {j} = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hjN, hdj⟩ := mem_dummySet.1 hj
    exact (hr j hjN (fun e => hdp (e ▸ hdj)) fun e => hdq (e ▸ hdj)).2
  have hset : G.N \ dummySet G = {p, q} := by
    ext x
    simp only [Finset.mem_sdiff, mem_dummySet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hnd⟩
      by_contra hne
      rw [not_or] at hne
      exact hnd ⟨hx, (hr x hx hne.1 hne.2).1⟩
    · rintro (rfl | rfl)
      · exact ⟨hp, fun h => hdp h.2⟩
      · exact ⟨hq, fun h => hdq h.2⟩
  rw [h0, hset, Finset.card_pair hpq, sub_zero]
  norm_num

/-- **Exercise 294.2(c)** (O&R, p. 294). `ψ` violates ADD when `N` has two players `p ≠ q`:
`ψ_p(v_{p,q}) = 1/2`, `ψ_p(v_{p}) = 1`, but `ψ_p(v_{p,q} + v_{p}) = 1`. -/
theorem exercise_294_2_c_not_add {N : Finset U} {p q : U} (hp : p ∈ N) (hq : q ∈ N)
    (hpq : p ≠ q) : ¬SatisfiesADD N exerciseC := by
  intro hA
  set G1 := unanimityGame N {p, q} 1 with hG1
  set G2 := unanimityGame N {p} 1 with hG2
  have hnull : ∀ r, r ≠ p → r ≠ q → ∀ S, (gameAdd G1 G2).v (insert r S) =
      (gameAdd G1 G2).v S := by
    intro r hrp hrq S
    have h1 : r ∉ ({p, q} : Finset U) := by simp [hrp, hrq]
    have h2 : r ∉ ({p} : Finset U) := by simp [hrp]
    simp only [gameAdd, hG1, hG2, unanimity_null h1, unanimity_null h2]
  have hsub : {q} ⊆ N.erase p :=
    Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨Ne.symm hpq, hq⟩)
  have hsub' : {p} ⊆ N.erase q := Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨hpq, hp⟩)
  have hpqN : ({p, q} : Finset U) ⊆ N := Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)
  -- `ψ_p(v_{p,q}) = 1/2`
  have hG1p : exerciseC G1 p = 1 / 2 := by
    have hpq' : ({p, q} : Finset U) = {q, p} := Finset.pair_comm p q
    rw [exerciseC_two (G := G1) hp hq hpq (unanimity_pair_not_dummy hq hpq one_ne_zero)
      (by rw [hG1, hpq']; exact unanimity_pair_not_dummy hp (Ne.symm hpq) one_ne_zero)
      fun r _ hrp hrq => unanimity_isDummy_of_notMem (by simp [hrp, hrq])]
    have hpqN' : ({p, q} : Finset U) ⊆ G1.N := hpqN
    simp only [hG1, unanimity_v, Finset.insert_nonempty, true_and]
    simp only [← hG1, hpqN', ↓reduceIte]
  -- `ψ_p(v_{p}) = 1`
  have hG2p : exerciseC G2 p = 1 := by
    have hd : IsDummy G2 p := by
      intro S hS
      have hpS : p ∉ S := fun h => by simpa using hS h
      rw [unanimity_margContrib_eq (Finset.singleton_nonempty p)
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self p S))
        (fun h => hpS (Finset.singleton_subset_iff.1 h))]
      simp [hG2, unanimity_v]
    rw [exerciseC_of_mem (mem_dummySet.2 ⟨hp, hd⟩)]
    simp [hG2, unanimity_v]
  -- the worth of `v_{p,q} + v_{p}`
  have kv : ∀ S, (gameAdd G1 G2).v S =
      (if ({p, q} : Finset U) ⊆ S then 1 else 0) + (if p ∈ S then 1 else 0) := by
    intro S
    simp only [gameAdd, hG1, hG2, unanimity_v, Finset.insert_nonempty,
      Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff]
  have k1 : ({p, q} : Finset U) ⊆ insert p {q} := Finset.Subset.refl _
  have k2 : p ∈ insert p ({q} : Finset U) := Finset.mem_insert_self _ _
  have k3 : ¬({p, q} : Finset U) ⊆ {q} := fun h =>
    hpq (Finset.mem_singleton.1 (h (Finset.mem_insert_self _ _)))
  have k4 : p ∉ ({q} : Finset U) := fun h => hpq (Finset.mem_singleton.1 h)
  have k5 : ¬({p, q} : Finset U) ⊆ {p} := fun h =>
    hpq (Finset.mem_singleton.1 (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))).symm
  have k6 : p ∈ ({p} : Finset U) := Finset.mem_singleton_self p
  have k7 : ({p, q} : Finset U) ⊆ insert q {p} := Finset.insert_subset
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
  have k8 : p ∈ insert q ({p} : Finset U) := Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
  -- `ψ_p(v_{p,q} + v_{p}) = 1`
  have hKp : exerciseC (gameAdd G1 G2) p = 1 := by
    have hdp : ¬IsDummy (gameAdd G1 G2) p := by
      intro hd
      have e := hd {q} hsub
      simp only [margContrib, kv, k1, k2, k3, k4, k5, k6, ↓reduceIte] at e
      norm_num at e
    have hdq : ¬IsDummy (gameAdd G1 G2) q := by
      intro hd
      have e := hd {p} hsub'
      simp only [margContrib, kv, k7, k8, k3, k4, k5, k6, ↓reduceIte] at e
      norm_num at e
    rw [exerciseC_two (G := gameAdd G1 G2) hp hq hpq hdp hdq
      fun r _ hrp hrq => isDummy_of_null (hnull r hrp hrq)]
    have hN : (gameAdd G1 G2).N = N := rfl
    rw [hN, kv]
    simp only [hpqN, hp, ↓reduceIte]
    norm_num
  have h := hA G1 G2 rfl rfl p hp
  rw [hKp, hG1p, hG2p] at h
  norm_num at h

/-- **Exercise 294.2** (O&R, p. 294), the one-player case: with `N = {p}` efficiency alone
forces `ψ_p(v) = v({p}) = φ_p(v)`, so the failures in (a)–(c) need two players. -/
theorem exercise_294_2_singleton {p : U} {ψ : TUGame U → U → ℝ} (hv : IsValueOn {p} ψ)
    (G : TUGame U) (hG : G.N = {p}) : ψ G p = shapley G p := by
  have h1 := hv G hG
  have h2 := shapley_isValueOn {p} G hG
  rw [Finset.sum_singleton] at h1 h2
  rw [h1, h2]

/-! ### §14.4.3 Cost-sharing (claims 14.4 w–x) -/

/-- **Claim** (O&R, §14.4.3, p. 296). For a cost game `⟨N, C⟩`, the Shapley payments cover the
total cost: `∑_{i∈N} φᵢ(C) = C(N)`. -/
theorem claim_14_4_w (C : TUGame U) : ∑ i ∈ C.N, shapley C i = C.v C.N :=
  shapley_efficient C

/-- **Claim** (O&R, §14.4.3, p. 296–297), DUM: a player whose marginal cost is the same
constant `c` whatever group is being served pays `c`. -/
theorem claim_14_4_x_dum (C : TUGame U) {i : U} (hi : i ∈ C.N) (c : ℝ)
    (h : ∀ S ⊆ C.N.erase i, C.v (insert i S) - C.v S = c) : shapley C i = c := by
  have hc : C.v {i} = c := by
    have e := h ∅ (Finset.empty_subset _)
    rwa [Finset.insert_empty, C.v_empty, sub_zero] at e
  rw [claim_14_4_r C hi fun S hS => (h S hS).trans hc.symm, hc]

/-- **Claim** (O&R, §14.4.3, p. 297), SYM: two players with the same marginal costs pay the
same. -/
theorem claim_14_4_x_sym (C : TUGame U) {i j : U} (hi : i ∈ C.N) (hj : j ∈ C.N)
    (h : ∀ S ⊆ (C.N.erase i).erase j, C.v (insert i S) - C.v S = C.v (insert j S) - C.v S) :
    shapley C i = shapley C j :=
  shapley_eq_of_interchangeable C ⟨i, hi⟩ ⟨j, hj⟩ h

/-- **Claim** (O&R, §14.4.3, p. 297), ADD: the payment for two services is the sum of the
payments for each. -/
theorem claim_14_4_x_add (C D : TUGame U) (hD : D.N = C.N) {i : U} (hi : i ∈ C.N) :
    shapley (gameAdd C D) i = shapley C i + shapley D i :=
  proposition_293_1_add C.N C D rfl hD i hi

/-- **Claim** (O&R, §14.4.2, p. 292), printed reading false. If "coalition" excludes `∅`, the
first form of "interchangeable" does not imply the second, and the Shapley value violates the
resulting SYM: in `v_{0}` on `N = {0, 1}` there is no nonempty `S ⊆ N ∖ {0, 1}`, but
`v({1}) = 0 ≠ 1 = v({0})` and `φ = (1, 0)`. -/
theorem claim_14_4_o_printed_false :
    ∃ G : TUGame (Fin 2), G.N = Finset.univ ∧ IsInterchangeableNonempty G 0 1 ∧
      ¬(∀ S ⊆ G.N, (0 : Fin 2) ∈ S → (1 : Fin 2) ∉ S → G.v (insert 1 (S.erase 0)) = G.v S) ∧
      shapley G 0 ≠ shapley G 1 := by
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  set G : TUGame (Fin 2) := unanimityGame Finset.univ {0} 1 with hG
  refine ⟨G, rfl, ?_, ?_, ?_⟩
  · rintro S hS ⟨x, hx⟩
    have hx' := hS hx
    simp only [Finset.mem_erase] at hx'
    fin_cases x <;> simp_all
  · intro h
    have e := h {0} (Finset.subset_univ _) (Finset.mem_singleton_self 0) (by decide)
    simp [hG, unanimity_v] at e
  · obtain ⟨hd, h0⟩ := unanimity_isDummy_of_notMem (N := Finset.univ) (c := 1) h10
    have h1 : shapley G 1 = 0 := by
      rw [claim_14_4_r G (Finset.mem_univ (1 : Fin 2)) hd, h0]
    have he := shapley_efficient G
    rw [show G.N = Finset.univ from rfl, Fin.sum_univ_two, h1, add_zero] at he
    rw [he, h1]
    simp [hG, unanimity_v]
end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Examples and exercises on the Shapley value (O&R, §14.4.2, pp. 294–295)

Players `1, …, n` of the book are `0, …, n − 1` of `Fin n` in the concrete games.

* Tools: the subset formula with integer worths (`shapley_eq_intSum`,
  `shapley_eq_of_intSum_eq`), so that small games are evaluated by `decide` in `ℤ`; the Shapley
  value when a marginal contribution depends only on the number of predecessors
  (`shapley_eq_avg_card`); `|Sᵢ(R)|` is the position of `i` in `R` (`card_predecessors`); equal
  weights make players interchangeable in a weighted majority game (`wmGame_interchangeable`).
* **Example 294.1** (weighted majority game `w = (1, 1, 1, 2)`, `q = 3`, project 14's `wmGame`):
  (a) player 4's marginal contribution is `0` iff he is first or last, and
  `φ = (1/6, 1/6, 1/6, 1/2)`; (b) the unanimity decomposition with seven terms; (c) `φ₄` from
  (b) by ADD and claim 14.4 u: `3 · ½ + 0 − 3 · ⅓ = ½`.
* **Example 294.3** (one seller, two buyers): `φ = (2/3, 1/6, 1/6)`; the core is `{(1, 0, 0)}`.
* **Exercise 295.1** (Zamir's game): the core is `{(1, 1, 1, 0)}`, `φ = (11/12, 11/12, 11/12,
  1/4)`; for (c), player 4 contributes only as the last player (to `{1, 2, 3}`).
* **Exercise 295.2** (production economy, project 13's `prodGame`): for every `w` and `f`,
  `φ_c = (1/(w+1)) ∑_{k=0}^{w} f(k)` and every worker gets `(f(w) − φ_c)/w`; with concave `f`, `φ`
  is in the core iff the worker payoff is in `[0, f(w) − f(w − 1)]`, and for `w = 2`,
  `f = (0, 1, 1)` it is not; for `w = 1` the Shapley value and the nucleolus (Exercise 289.1)
  coincide, for `w = 2`, `f = (0, 1, 1)` they differ.
* **Example 295.3** (one party with `m − 1` seats, `m` with one seat, `q = m`): the large party
  contributes `1` except when first or last, there are `2 · m!` such orderings, and
  `φ₁ = [(m + 1)! − 2 m!]/(m + 1)! = (m − 1)/(m + 1)` for every `m ≥ 1`; each small party gets
  `2/(m(m + 1))`. For `m = 3` this is project 14's "My aunt and I" game:
  `φ = (1/2, 1/6, 1/6, 1/6)`.
* **Exercise 295.5**: in a convex game (Exercise 260.4) the Shapley value is in the core, through
  MWG's Proposition 18.AA.1 and the relabelling bridges.
-/

namespace OR.ShapleyValue

universe u

open OR.Core OR.StableSetsNucleolus

variable {U : Type u} [DecidableEq U]

/-! ### Tools -/

/-- The subset formula with integer worths: if `v(S) = g(S)` with `g` integer-valued, then
`φᵢ = (1/|N|!) ∑_{S ⊆ N∖{i}} |S|! (|N| − |S| − 1)! (g(S ∪ {i}) − g(S))`. -/
theorem shapley_eq_intSum (G : TUGame U) (g : Finset U → ℤ) (hg : ∀ S, G.v S = g S) {i : U}
    (hi : i ∈ G.N) :
    shapley G i = ((∑ S ∈ (G.N.erase i).powerset, (S.card.factorial : ℤ) *
      ((G.N.card - S.card - 1).factorial : ℤ) * (g (insert i S) - g S) : ℤ) : ℝ) /
        (G.N.card.factorial : ℝ) := by
  rw [shapley_eq_sum_subsets G hi, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [margContrib, hg]
  push_cast
  ring

/-- The Shapley value of a game on all of `Fin n` with integer worths, from the integer sums
`z j = n! φⱼ` (which `decide` evaluates for small games). -/
theorem shapley_eq_of_intSum_eq {n : ℕ} (G : TUGame (Fin n)) (hN : G.N = Finset.univ)
    (g : Finset (Fin n) → ℤ) (hg : ∀ S, G.v S = g S) (z : Fin n → ℤ)
    (hz : ∀ j, ∑ S ∈ (Finset.univ.erase j).powerset, (S.card.factorial : ℤ) *
      ((n - S.card - 1).factorial : ℤ) * (g (insert j S) - g S) = z j) :
    shapley G = fun j => (z j : ℝ) / (n.factorial : ℝ) := by
  funext j
  have hj : j ∈ G.N := hN ▸ Finset.mem_univ j
  rw [shapley_eq_intSum G g hg hj, hN, Finset.card_univ, Fintype.card_fin, hz j]

omit [DecidableEq U] in
/-- `|Sᵢ(R)|` is the position of `i` in the ordering `R` (`0` for the first player). -/
theorem card_predecessors {N : Finset U} (R : Ordering N) (i : N) :
    (predecessors R i).card = R i := by
  have h : (Finset.univ.filter fun j : N => R j < R i).map R.toEmbedding = Finset.Iio (R i) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, Finset.mem_Iio]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hk
      exact ⟨R.symm k, by rwa [Equiv.apply_symm_apply], Equiv.apply_symm_apply R k⟩
  rw [predecessors, Finset.card_map, ← Finset.card_map R.toEmbedding, h, Fin.card_Iio]

/-- If the marginal contribution of `i` to `S ⊆ N∖{i}` depends only on `|S|`, say it is `h(|S|)`,
then `φᵢ = (1/|N|) ∑_{k=0}^{|N|−1} h(k)`: in a random ordering every number of predecessors is
equally likely. -/
theorem shapley_eq_avg_card (G : TUGame U) {i : U} (hi : i ∈ G.N) (h : ℕ → ℝ)
    (hΔ : ∀ S ⊆ G.N.erase i, margContrib G S i = h S.card) :
    shapley G i = (∑ k ∈ Finset.range G.N.card, h k) / G.N.card := by
  rw [shapley_eq_sum_subsets G hi,
    Finset.sum_congr rfl fun S hS => by rw [hΔ S (Finset.mem_powerset.1 hS)],
    Finset.sum_powerset_apply_card
      (f := fun k => (k.factorial : ℝ) * ((G.N.card - k - 1).factorial : ℝ) /
        (G.N.card.factorial : ℝ) * h k)]
  obtain ⟨n, hn⟩ : ∃ n, G.N.card = n + 1 :=
    ⟨G.N.card - 1, by have := Finset.card_pos.2 ⟨i, hi⟩; omega⟩
  rw [Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hc : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have he : n + 1 - k - 1 = n - k := by omega
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [he, nsmul_eq_mul, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination h k * hc

/-- A sum over `S ⊆ Fin n` as a sum over all of `Fin n`. -/
theorem sum_eq_sum_univ_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i ∈ S, x i = ∑ i, if i ∈ S then x i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- In a weighted majority game, two players with equal weights are interchangeable. -/
theorem wmGame_interchangeable (N : Finset U) (w : U → ℝ) (q : ℝ) {i j : U}
    (hw : w i = w j) : IsInterchangeable (wmGame N w q) i j := by
  intro S hS
  have hiS : i ∉ S := fun h => by simpa using hS h
  have hjS : j ∉ S := fun h => by simpa using hS h
  simp only [margContrib, wm_v, Finset.sum_insert hiS, Finset.sum_insert hjS, hw,
    Finset.insert_nonempty, true_and]

/-! ### Example 294.1: a weighted majority game -/

/-- The weights `(1, 1, 1, 2)` of Example 294.1 (O&R's player 4 is `3`). -/
def wm294Weight (i : Fin 4) : ℝ :=
  if i = 3 then 2 else 1

/-- **Example 294.1** (O&R, p. 294). The weighted majority game with weights `(1, 1, 1, 2)` and
quota `3` (project 14's `wmGame`). -/
noncomputable def wm294 : TUGame (Fin 4) :=
  wmGame Finset.univ wm294Weight 3

/-- The worths of `wm294` as integers. -/
def wm294Int (S : Finset (Fin 4)) : ℤ :=
  if S.Nonempty ∧ 3 ≤ ∑ i ∈ S, (if i = 3 then 2 else 1 : ℕ) then 1 else 0

/-- The worths of `wm294` are the integers `wm294Int`. -/
theorem wm294_v (S : Finset (Fin 4)) : wm294.v S = wm294Int S := by
  have hw : ∑ i ∈ S, wm294Weight i = ((∑ i ∈ S, (if i = 3 then 2 else 1 : ℕ) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wm294Weight
    split_ifs <;> norm_num
  simp only [wm294, wm_v, wm294Int, hw, Nat.ofNat_le_cast]
  split_ifs <;> simp

/-- **Example 294.1(a)** (O&R, p. 294), for sets: the marginal contribution of player 4 to a
set `S` of the other players is `0` if `S` is empty or all of them, and `1` otherwise. -/
theorem example_294_1_a_subsets :
    ∀ S ⊆ wm294.N.erase 3, margContrib wm294 S 3 = if S.card = 0 ∨ S.card = 3 then 0 else 1 := by
  have h : ∀ S : Finset (Fin 4), S ⊆ Finset.univ.erase 3 →
      wm294Int (insert 3 S) - wm294Int S = if S.card = 0 ∨ S.card = 3 then 0 else 1 := by
    decide
  intro S hS
  rw [margContrib, wm294_v, wm294_v, ← Int.cast_sub, h S hS]
  split_ifs <;> simp

/-- **Example 294.1(a)** (O&R, p. 294). In every ordering in which player 4 is first or last
his marginal contribution is `0`; in every other ordering it is `1`. -/
theorem example_294_1_a (R : Ordering wm294.N) :
    margContrib wm294 (predecessors R ⟨3, Finset.mem_univ 3⟩) 3 =
      if (R ⟨3, Finset.mem_univ 3⟩ : ℕ) = 0 ∨ (R ⟨3, Finset.mem_univ 3⟩ : ℕ) = 3 then 0
      else 1 := by
  rw [example_294_1_a_subsets _ (predecessors_subset_erase R _), card_predecessors]

/-- **Example 294.1(a)** (O&R, p. 294). The Shapley value is `(1/6, 1/6, 1/6, 1/2)`. -/
theorem example_294_1_shapley : shapley wm294 = ![1 / 6, 1 / 6, 1 / 6, 1 / 2] := by
  rw [shapley_eq_of_intSum_eq wm294 rfl wm294Int wm294_v ![4, 4, 4, 12] (by decide)]
  funext i
  fin_cases i <;> simp [Nat.factorial] <;> norm_num

/-- The coalitions `{1,4}, {2,4}, {3,4}, {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}` of the unanimity
decomposition in Example 294.1. -/
def ex294Coalition : Fin 7 → Finset (Fin 4) :=
  ![{0, 3}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]

/-- The coefficients `1, 1, 1, 1, −1, −1, −1` (as integers). -/
def ex294CoefInt : Fin 7 → ℤ :=
  ![1, 1, 1, 1, -1, -1, -1]

/-- The coefficients of the unanimity decomposition in Example 294.1. -/
def ex294Coef (k : Fin 7) : ℝ :=
  ex294CoefInt k

/-- **Example 294.1(b)** (O&R, p. 294). `v = v_{14} + v_{24} + v_{34} + v_{123} − v_{124} −
v_{134} − v_{234}`, as an identity of games on `N`. -/
theorem example_294_1_b :
    wm294 = gameSum Finset.univ Finset.univ fun k =>
      unanimityGame Finset.univ (ex294Coalition k) (ex294Coef k) := by
  have hint : ∀ S : Finset (Fin 4), wm294Int S = ∑ k : Fin 7,
      (if (ex294Coalition k).Nonempty ∧ ex294Coalition k ⊆ S then ex294CoefInt k else 0) := by
    decide
  refine tuGame_eq rfl fun S => ?_
  simp only [gameSum, unanimity_v, wm294_v, hint S, Int.cast_sum, ex294Coef]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **Example 294.1(c)** (O&R, p. 294). From the decomposition (b), ADD and claim 14.4 u,
`φ₄(v) = 3 · ½ + 0 − 3 · ⅓ = ½`. -/
theorem example_294_1_c :
    shapley wm294 3 = 3 * (1 / 2) + 0 - 3 * (1 / 3) ∧ shapley wm294 3 = 1 / 2 := by
  have hadd := (proposition_293_1_add (Finset.univ : Finset (Fin 4))).sum Finset.univ
    (fun k => unanimityGame Finset.univ (ex294Coalition k) (ex294Coef k)) (fun _ _ => rfl)
    (Finset.mem_univ 3)
  rw [← example_294_1_b] at hadd
  have hne : ∀ k, (ex294Coalition k).Nonempty := by decide
  have hu : ∀ k, shapley (unanimityGame Finset.univ (ex294Coalition k) (ex294Coef k)) 3 =
      if 3 ∈ ex294Coalition k then ex294Coef k / (ex294Coalition k).card else 0 := fun k =>
    claim_14_4_u (shapley_isValueOn _) (proposition_293_1_sym _) (proposition_293_1_dum _)
      (hne k) (Finset.subset_univ _) _ (Finset.mem_univ 3)
  have h : shapley wm294 3 = 3 * (1 / 2) + 0 - 3 * (1 / 3) := by
    rw [hadd, Finset.sum_congr rfl fun k _ => hu k, Fin.sum_univ_seven]
    simp [ex294Coalition, ex294Coef, ex294CoefInt]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-! ### Example 294.3: one seller and two buyers -/

/-- **Example 294.3** (O&R, p. 294). The seller `0` (O&R's player 1) and the buyers `1, 2`:
`v(S) = 1` if `S` contains the seller and a buyer, `0` otherwise. -/
def market294 : TUGame (Fin 3) where
  N := Finset.univ
  v S := if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
  v_empty := by simp

/-- The worths of `market294` as integers. -/
def market294Int (S : Finset (Fin 3)) : ℤ :=
  if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0

/-- The worths of `market294` are the integers `market294Int`. -/
theorem market294_v (S : Finset (Fin 3)) : market294.v S = market294Int S := by
  simp only [market294, market294Int]
  split_ifs <;> simp

/-- **Example 294.3** (O&R, p. 294), the book's description: `v(1,2,3) = v(1,2) = v(1,3) = 1`
and `v(S) = 0` otherwise. -/
theorem example_294_3_worths (S : Finset (Fin 3)) :
    market294.v S = if S = {0, 1, 2} ∨ S = {0, 1} ∨ S = {0, 2} then 1 else 0 := by
  have h : ∀ S : Finset (Fin 3), market294Int S =
      if S = {0, 1, 2} ∨ S = {0, 1} ∨ S = {0, 2} then 1 else 0 := by decide
  rw [market294_v, h S]
  split_ifs <;> simp

/-- **Example 294.3** (O&R, p. 294). The seller's marginal contribution is `1` exactly when a
buyer precedes her (she is second or third), and `0` when she is first. -/
theorem example_294_3_seller (R : Ordering market294.N) :
    margContrib market294 (predecessors R ⟨0, Finset.mem_univ 0⟩) 0 =
      if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 then 0 else 1 := by
  have h : ∀ S : Finset (Fin 3), S ⊆ Finset.univ.erase 0 →
      market294Int (insert 0 S) - market294Int S = if S.card = 0 then 0 else 1 := by
    decide
  rw [margContrib, market294_v, market294_v, ← Int.cast_sub,
    h _ (predecessors_subset_erase R _), card_predecessors]
  split_ifs <;> simp

/-- **Example 294.3(a)** (O&R, p. 294). The Shapley value is `(2/3, 1/6, 1/6)`. -/
theorem example_294_3_a : shapley market294 = ![2 / 3, 1 / 6, 1 / 6] := by
  rw [shapley_eq_of_intSum_eq market294 rfl market294Int market294_v ![4, 1, 1] (by decide)]
  funext i
  fin_cases i <;> norm_num [Nat.factorial]

/-- **Example 294.3(b)** (O&R, p. 294). The core is `{(1, 0, 0)}`. -/
theorem example_294_3_b : market294.core = {![1, 0, 0]} := by
  ext x
  rw [Set.mem_singleton_iff, TUGame.mem_core_iff]
  have hN : market294.N = Finset.univ := rfl
  constructor
  · rintro ⟨hsum, hS⟩
    rw [hN, Fin.sum_univ_three] at hsum
    have h01 := hS {0, 1} ⟨by simp, by simp [hN]⟩
    have h02 := hS {0, 2} ⟨by simp, by simp [hN]⟩
    have h1 := hS {1} ⟨by simp, by simp [hN]⟩
    have h2 := hS {2} ⟨by simp, by simp [hN]⟩
    simp only [market294, Finset.mem_insert, Finset.mem_singleton] at h01 h02 h1 h2 hsum
    norm_num at h01 h02 h1 h2 hsum
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨by simp [market294, Fin.sum_univ_three], fun S _ => ?_⟩
    rw [sum_eq_sum_univ_ite, Fin.sum_univ_three]
    simp only [market294]
    split_ifs <;> simp_all

/-! ### Exercise 295.1: Zamir's game -/

/-- **Exercise 295.1** (O&R, p. 295). Players `0, 1, 2` (O&R's `1, 2, 3`) and `3` (O&R's `4`):
`v(N) = 3`, `v(S) = 0` if `S` contains at most one of `0, 1, 2`, and `v(S) = 2` otherwise. -/
def zamir : TUGame (Fin 4) where
  N := Finset.univ
  v S := if S = Finset.univ then 3 else if 2 ≤ (S.erase 3).card then 2 else 0
  v_empty := by
    have h : (∅ : Finset (Fin 4)) ≠ Finset.univ := by decide
    simp [h]

/-- The worths of `zamir` as integers. -/
def zamirInt (S : Finset (Fin 4)) : ℤ :=
  if S = Finset.univ then 3 else if 2 ≤ (S.erase 3).card then 2 else 0

/-- The worths of `zamir` are the integers `zamirInt`. -/
theorem zamir_v (S : Finset (Fin 4)) : zamir.v S = zamirInt S := by
  simp only [zamir, zamirInt]
  split_ifs <;> simp

/-- **Exercise 295.1(a)** (O&R, p. 295). The core of Zamir's game is `{(1, 1, 1, 0)}`. -/
theorem exercise_295_1_a : zamir.core = {![1, 1, 1, 0]} := by
  ext x
  rw [Set.mem_singleton_iff, TUGame.mem_core_iff]
  have hN : zamir.N = Finset.univ := rfl
  constructor
  · rintro ⟨hsum, hS⟩
    rw [hN, Fin.sum_univ_four, zamir_v, show zamirInt Finset.univ = 3 from by decide] at hsum
    have h01 := hS {0, 1} ⟨by simp, by simp [hN]⟩
    have h02 := hS {0, 2} ⟨by simp, by simp [hN]⟩
    have h12 := hS {1, 2} ⟨by simp, by simp [hN]⟩
    have h3 := hS {3} ⟨by simp, by simp [hN]⟩
    rw [zamir_v, show zamirInt {0, 1} = 2 from by decide, Finset.sum_pair (by decide)] at h01
    rw [zamir_v, show zamirInt {0, 2} = 2 from by decide, Finset.sum_pair (by decide)] at h02
    rw [zamir_v, show zamirInt {1, 2} = 2 from by decide, Finset.sum_pair (by decide)] at h12
    rw [zamir_v, show zamirInt {3} = 0 from by decide, Finset.sum_singleton] at h3
    push_cast at hsum h01 h02 h12 h3
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    have hint : ∀ S : Finset (Fin 4), zamirInt S ≤ ∑ i ∈ S, (![1, 1, 1, 0] : Fin 4 → ℤ) i := by
      decide
    have hc : ∀ S : Finset (Fin 4), ((∑ i ∈ S, (![1, 1, 1, 0] : Fin 4 → ℤ) i : ℤ) : ℝ) =
        ∑ i ∈ S, (![1, 1, 1, 0] : Fin 4 → ℝ) i := fun S => by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> simp
    refine ⟨?_, fun S _ => ?_⟩
    · rw [hN, ← hc, zamir_v]
      exact_mod_cast (show zamirInt Finset.univ = ∑ i, (![1, 1, 1, 0] : Fin 4 → ℤ) i from
        by decide)
    · rw [zamir_v, ← hc]
      exact_mod_cast hint S

/-- **Exercise 295.1(b)** (O&R, p. 295). The Shapley value of Zamir's game is
`(11/12, 11/12, 11/12, 1/4)`. -/
theorem exercise_295_1_b : shapley zamir = ![11 / 12, 11 / 12, 11 / 12, 1 / 4] := by
  rw [shapley_eq_of_intSum_eq zamir rfl zamirInt zamir_v ![22, 22, 22, 6] (by decide)]
  funext i
  fin_cases i <;> norm_num [Nat.factorial]

/-- **Exercise 295.1(c)** (O&R, p. 295), the precise fact behind the verbal explanation: player
4 contributes only when he joins `{1, 2, 3}` (so `φ₄ = 1/4`, the probability that he is last),
while every core payoff gives him `0`: the core only asks whether a coalition can do better on
its own, and every coalition other than `N` gets as much without player 4. -/
theorem exercise_295_1_c :
    (∀ S ⊆ zamir.N.erase 3, margContrib zamir S 3 = if S = {0, 1, 2} then 1 else 0) ∧
      (∀ S, S ≠ Finset.univ → zamir.v (S.erase 3) = zamir.v S) ∧
      (∀ x ∈ zamir.core, x 3 = 0) ∧ shapley zamir 3 = 1 / 4 := by
  have h1 : ∀ S : Finset (Fin 4), S ⊆ Finset.univ.erase 3 →
      zamirInt (insert 3 S) - zamirInt S = if S = {0, 1, 2} then 1 else 0 := by decide
  have h2 : ∀ S : Finset (Fin 4), S ≠ Finset.univ → zamirInt (S.erase 3) = zamirInt S := by
    decide
  refine ⟨fun S hS => ?_, fun S hS => ?_, fun x hx => ?_, ?_⟩
  · rw [margContrib, zamir_v, zamir_v, ← Int.cast_sub, h1 S hS]
    split_ifs <;> simp
  · rw [zamir_v, zamir_v, h2 S hS]
  · rw [exercise_295_1_a, Set.mem_singleton_iff] at hx
    rw [hx]
    rfl
  · rw [exercise_295_1_b]
    rfl

/-! ### Exercise 295.2: the production economy -/

/-- The players of project 13's production economy: `N = {c} ∪ W`. -/
theorem prodGame_N (c : U) (W : Finset U) (f : ℕ → ℝ) : (prodGame c W f).N = insert c W := rfl

/-- The worths of the production economy: `v(S) = f(|S ∩ W|)` if `c ∈ S`, else `0`. -/
theorem prodGame_v (c : U) (W : Finset U) (f : ℕ → ℝ) (S : Finset U) :
    (prodGame c W f).v S = if c ∈ S then f (S ∩ W).card else 0 := rfl

/-- `v(N) = f(w)`. -/
theorem prodGame_v_N {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) :
    (prodGame c W f).v (insert c W) = f W.card := by
  rw [prodGame_v, Finset.insert_inter_of_notMem hc, Finset.inter_self]
  simp

/-- A worker `i ∉ S` joining `S` adds one worker. -/
theorem prodGame_v_insert_worker {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) {i : U}
    (hi : i ∈ W) {S : Finset U} (hiS : i ∉ S) :
    (prodGame c W f).v (insert i S) = if c ∈ S then f ((S ∩ W).card + 1) else 0 := by
  have hic : c ≠ i := fun h => hc (h ▸ hi)
  have hiSW : i ∉ S ∩ W := fun h => hiS (Finset.mem_inter.1 h).1
  rw [prodGame_v, Finset.insert_inter_of_mem hi, Finset.card_insert_of_notMem hiSW]
  simp only [Finset.mem_insert, hic, false_or]

/-- Any two workers are interchangeable in the production economy. -/
theorem prodGame_interchangeable {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) {i j : U}
    (hi : i ∈ W) (hj : j ∈ W) : IsInterchangeable (prodGame c W f) i j := by
  intro S hS
  have hiS : i ∉ S := fun h => by simpa using hS h
  have hjS : j ∉ S := fun h => by simpa using hS h
  rw [margContrib, margContrib, prodGame_v_insert_worker hc f hi hiS,
    prodGame_v_insert_worker hc f hj hjS]

/-- **Exercise 295.2(a)** (O&R, p. 295), the capitalist. Her marginal contribution to a set of
`k` workers is `f(k)`, and every `k = 0, …, w` is equally likely, so
`φ_c = (1/(w + 1)) ∑_{k=0}^{w} f(k)` (no assumption on `f`). -/
theorem exercise_295_2_a_capitalist {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) :
    shapley (prodGame c W f) c = (∑ k ∈ Finset.range (W.card + 1), f k) / (W.card + 1) := by
  have hcN : c ∈ (prodGame c W f).N := Finset.mem_insert_self c W
  have hcard : (prodGame c W f).N.card = W.card + 1 := Finset.card_insert_of_notMem hc
  rw [shapley_eq_avg_card _ hcN f fun S hS => ?_, hcard]
  · simp only [Nat.cast_add, Nat.cast_one]
  · have hSW : S ⊆ W := by rwa [prodGame_N, Finset.erase_insert hc] at hS
    have hcS : c ∉ S := fun h => hc (hSW h)
    rw [margContrib, prodGame_v, prodGame_v, Finset.insert_inter_of_notMem hc,
      Finset.inter_eq_left.2 hSW]
    simp [hcS]

/-- **Exercise 295.2(a)** (O&R, p. 295), the capitalist, with the book's `f(0) = 0`:
`φ_c = (1/(w + 1)) ∑_{k=1}^{w} f(k)`. -/
theorem exercise_295_2_a_capitalist_book {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ)
    (hf0 : f 0 = 0) :
    shapley (prodGame c W f) c = (∑ k ∈ Finset.range W.card, f (k + 1)) / (W.card + 1) := by
  rw [exercise_295_2_a_capitalist hc f, Finset.sum_range_succ', hf0, add_zero]

/-- **Exercise 295.2(a)** (O&R, p. 295), the workers. Workers are interchangeable, so by SYM and
efficiency each gets `(f(w) − φ_c)/w`. -/
theorem exercise_295_2_a_worker {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) {i : U}
    (hi : i ∈ W) :
    shapley (prodGame c W f) i = (f W.card - shapley (prodGame c W f) c) / W.card := by
  have heq : ∀ j ∈ W, shapley (prodGame c W f) j = shapley (prodGame c W f) i := fun j hj =>
    proposition_293_1_sym _ (prodGame c W f) rfl j (Finset.mem_insert_of_mem hj) i
      (Finset.mem_insert_of_mem hi) (prodGame_interchangeable hc f hj hi)
  have heff := shapley_efficient (prodGame c W f)
  rw [prodGame_N, prodGame_v_N hc, Finset.sum_insert hc, Finset.sum_congr rfl heq,
    Finset.sum_const, nsmul_eq_mul] at heff
  have hw : (0 : ℝ) < W.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)
  field_simp
  linarith

/-- **Exercise 295.2(a)** (O&R, p. 295). The Shapley value of the production economy:
`φ_c = (1/(w + 1)) ∑_{k=0}^{w} f(k)` and `φᵢ = (f(w) − φ_c)/w` for every worker `i`. -/
theorem exercise_295_2_a {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ) :
    shapley (prodGame c W f) c = (∑ k ∈ Finset.range (W.card + 1), f k) / (W.card + 1) ∧
      ∀ i ∈ W, shapley (prodGame c W f) i =
        (f W.card - (∑ k ∈ Finset.range (W.card + 1), f k) / (W.card + 1)) / W.card := by
  refine ⟨exercise_295_2_a_capitalist hc f, fun i hi => ?_⟩
  rw [exercise_295_2_a_worker hc f hi, exercise_295_2_a_capitalist hc f]

/-- **Exercise 295.2(b)** (O&R, p. 295), contrast with the core (Exercise 259.3): for concave `f`
and at least one worker, the Shapley value is in the core iff the common worker payoff
`(f(w) − φ_c)/w` lies in `[0, f(w) − f(w − 1)]`. -/
theorem exercise_295_2_b_iff {c : U} {W : Finset U} (hc : c ∉ W) (f : ℕ → ℝ)
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hW : W.Nonempty) :
    shapley (prodGame c W f) ∈ (prodGame c W f).core ↔
      0 ≤ (f W.card - shapley (prodGame c W f) c) / W.card ∧
        (f W.card - shapley (prodGame c W f) c) / W.card ≤ f W.card - f (W.card - 1) := by
  have heff := shapley_efficient (prodGame c W f)
  rw [prodGame_N, prodGame_v_N hc] at heff
  rw [exercise_259_3 hc f hconc]
  obtain ⟨i, hi⟩ := hW
  constructor
  · rintro ⟨h, -⟩
    rw [← exercise_295_2_a_worker hc f hi]
    exact h i hi
  · intro h
    refine ⟨fun j hj => ?_, heff⟩
    rw [exercise_295_2_a_worker hc f hj]
    exact h

/-- The production function `f = (0, 1, 1, …)` of the examples below. -/
def prodF (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1

/-- `prodF` satisfies the book's assumptions: `f(0) = 0`, nondecreasing, concave increments. -/
theorem prodF_book : prodF 0 = 0 ∧ Monotone prodF ∧
    ∀ k, prodF (k + 2) - prodF (k + 1) ≤ prodF (k + 1) - prodF k := by
  refine ⟨rfl, fun a b hab => ?_, fun k => ?_⟩
  · unfold prodF
    split_ifs <;> first | omega | norm_num
  · simp only [prodF, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false,
      ↓reduceIte]
    split_ifs <;> norm_num

/-- The production economy with capitalist `0`, workers `{1, 2}` and `f = (0, 1, 1)`. -/
def prod295 : TUGame (Fin 3) :=
  prodGame 0 {1, 2} prodF

/-- The Shapley value of `prod295`: `φ_c = 2/3`, each worker `1/6`. -/
theorem prod295_shapley : shapley prod295 0 = 2 / 3 ∧ shapley prod295 1 = 1 / 6 ∧
    shapley prod295 2 = 1 / 6 := by
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := rfl
  have h0 : shapley prod295 0 = 2 / 3 := by
    rw [prod295, exercise_295_2_a_capitalist hc, hcard]
    simp [Finset.sum_range_succ, prodF]
    norm_num
  have hw : ∀ i ∈ ({1, 2} : Finset (Fin 3)), shapley prod295 i = 1 / 6 := by
    intro i hi
    rw [prod295, exercise_295_2_a_worker hc prodF hi, ← prod295, h0, hcard]
    norm_num [prodF]
  exact ⟨h0, hw 1 (by decide), hw 2 (by decide)⟩

/-- **Exercise 295.2(b)** (O&R, p. 295). The Shapley value need not be in the core: with two
workers and `f = (0, 1, 1)` (which meets all of the book's assumptions) each worker gets `1/6`,
while every core payoff gives the workers at most `f(2) − f(1) = 0`. -/
theorem exercise_295_2_b : shapley prod295 ∉ prod295.core := by
  intro h
  rw [prod295, exercise_259_3 (by decide) prodF prodF_book.2.2] at h
  have h1 := (h.1 1 (by decide)).2
  rw [← prod295, prod295_shapley.2.1] at h1
  norm_num [prodF] at h1

/-- With one worker the Shapley value is the nucleolus point of Exercise 289.1 on `N`:
both give the worker `(f(1) − f(0))/2` and the capitalist `(f(0) + f(1))/2`. -/
theorem shapley_eq_prodNucPoint_one {c i : U} (hci : c ≠ i) (f : ℕ → ℝ) :
    ∀ j ∈ (prodGame c {i} f).N, shapley (prodGame c {i} f) j = prodNucPoint c {i} f j := by
  have hc : c ∉ ({i} : Finset U) := by simpa using hci
  have h0 : shapley (prodGame c {i} f) c = (f 0 + f 1) / 2 := by
    rw [exercise_295_2_a_capitalist hc]
    simp [Finset.sum_range_succ]
    ring
  intro j hj
  rw [prodGame_N, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [h0]
    simp [prodNucPoint]
    ring
  · rw [exercise_295_2_a_worker hc f (Finset.mem_singleton_self j), h0]
    simp [prodNucPoint, Ne.symm hci]
    ring

/-- **Exercise 295.2(c)** (O&R, p. 295), contrast with the nucleolus (Exercise 289.1): with one
worker (and `f` concave, `f(0) ≤ f(1)`), every point of the nucleolus coincides with the Shapley
value on `N`. -/
theorem exercise_295_2_c_one {c i : U} (hci : c ≠ i) (f : ℕ → ℝ)
    (hconc : ∀ k, f (k + 2) - f (k + 1) ≤ f (k + 1) - f k) (hmono : f 0 ≤ f 1) :
    (nucleolus (prodGame c {i} f)).Nonempty ∧ ∀ y ∈ nucleolus (prodGame c {i} f),
      ∀ j ∈ (prodGame c {i} f).N, y j = shapley (prodGame c {i} f) j := by
  have hc : c ∉ ({i} : Finset U) := by simpa using hci
  have hm : f (({i} : Finset U).card - 1) ≤ f ({i} : Finset U).card := by
    simpa using hmono
  refine ⟨⟨_, (exercise_289_1 hc hconc hm).1⟩, fun y hy j hj => ?_⟩
  rw [exercise_289_1_unique hc hconc hm y hy j hj, shapley_eq_prodNucPoint_one hci f j hj]

/-- **Exercise 295.2(c)** (O&R, p. 295). With two workers and `f = (0, 1, 1)` the nucleolus gives
each worker `½[f(2) − f(1)] = 0`, while the Shapley value gives `1/6`. -/
theorem exercise_295_2_c_differ :
    (nucleolus prod295).Nonempty ∧
      ∀ y ∈ nucleolus prod295, y 1 = 0 ∧ y 1 ≠ shapley prod295 1 := by
  have hc : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hm : prodF (({1, 2} : Finset (Fin 3)).card - 1) ≤ prodF ({1, 2} : Finset (Fin 3)).card :=
    prodF_book.2.1 (Nat.sub_le _ _)
  have h := exercise_289_1 hc prodF_book.2.2 hm
  refine ⟨⟨_, h.1⟩, fun y hy => ?_⟩
  have hy1 := h.2 y hy 1 (by decide)
  have hy0 : y 1 = 0 := by
    rw [hy1]
    norm_num [prodF]
  refine ⟨hy0, ?_⟩
  rw [hy0, prod295_shapley.2.1]
  norm_num

/-! ### Example 295.3: a majority game -/

/-- The seats in Example 295.3: party `0` (O&R's party 1) has `m − 1`, every other one. -/
def partyWeight (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i = 0 then (m : ℝ) - 1 else 1

/-- **Example 295.3** (O&R, p. 295). The weighted majority game on `m + 1` parties with weights
`(m − 1, 1, …, 1)` and quota `m`. -/
noncomputable def partyGame (m : ℕ) : TUGame (Fin (m + 1)) :=
  wmGame Finset.univ (partyWeight m) m

/-- The seats of a set of small parties are its size. -/
theorem partyWeight_sum {m : ℕ} {S : Finset (Fin (m + 1))} (hS : (0 : Fin (m + 1)) ∉ S) :
    ∑ i ∈ S, partyWeight m i = S.card := by
  rw [Finset.sum_congr rfl fun i hi => (show partyWeight m i = 1 by
    have : i ≠ 0 := fun h => hS (h ▸ hi)
    simp [partyWeight, this])]
  simp

/-- **Example 295.3** (O&R, p. 295), for sets: the large party's marginal contribution to a set
`S` of small parties is `0` if `S` is empty or contains all `m` of them, `1` otherwise. -/
theorem example_295_3_margContrib {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin (m + 1))}
    (hS : S ⊆ (partyGame m).N.erase 0) :
    margContrib (partyGame m) S 0 = if S.card = 0 ∨ S.card = m then 0 else 1 := by
  have hN : (partyGame m).N = Finset.univ := rfl
  rw [hN] at hS
  have h0S : (0 : Fin (m + 1)) ∉ S := fun h => by simpa using hS h
  have hk : S.card ≤ m := by
    have := Finset.card_le_card hS
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at this
  have hsum : ∑ i ∈ S, partyWeight m i = S.card := partyWeight_sum h0S
  have hsum' : ∑ i ∈ insert 0 S, partyWeight m i = (m : ℝ) - 1 + S.card := by
    rw [Finset.sum_insert h0S, hsum]
    simp [partyWeight]
  have e1 : ((insert 0 S).Nonempty ∧ (m : ℝ) ≤ (m : ℝ) - 1 + S.card) ↔ 1 ≤ S.card := by
    constructor
    · rintro ⟨-, h⟩
      have : (1 : ℝ) ≤ S.card := by linarith
      exact_mod_cast this
    · intro h
      have : (1 : ℝ) ≤ S.card := by exact_mod_cast h
      exact ⟨Finset.insert_nonempty _ _, by linarith⟩
  have e2 : (S.Nonempty ∧ (m : ℝ) ≤ S.card) ↔ S.card = m := by
    constructor
    · rintro ⟨-, h⟩
      have : m ≤ S.card := by exact_mod_cast h
      omega
    · intro h
      exact ⟨Finset.card_pos.1 (by omega), by rw [h]⟩
  rw [margContrib, partyGame, wm_v, wm_v, hsum', hsum]
  simp only [e1, e2]
  split_ifs <;> first | omega | norm_num

/-- **Example 295.3** (O&R, p. 295). In every ordering the large party's marginal contribution is
`1`, except when it is first or last, where it is `0`. -/
theorem example_295_3_ordering {m : ℕ} (hm : 1 ≤ m) (R : Ordering (partyGame m).N) :
    margContrib (partyGame m) (predecessors R ⟨0, Finset.mem_univ 0⟩) 0 =
      if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m then 0
      else 1 := by
  rw [example_295_3_margContrib hm (predecessors_subset_erase R _), card_predecessors]

/-- **Example 295.3** (O&R, p. 295). The large party's Shapley value is `(m − 1)/(m + 1)`, for
every `m ≥ 1`. -/
theorem example_295_3 {m : ℕ} (hm : 1 ≤ m) :
    shapley (partyGame m) 0 = ((m : ℝ) - 1) / (m + 1) := by
  have hN : (partyGame m).N = Finset.univ := rfl
  rw [shapley_eq_avg_card _ (Finset.mem_univ 0) (fun k => if k = 0 ∨ k = m then 0 else 1)
    fun S hS => example_295_3_margContrib hm hS, hN, Finset.card_univ, Fintype.card_fin]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hs : ∑ k ∈ Finset.range (n + 1 + 1),
      (if k = 0 ∨ k = n + 1 then (0 : ℝ) else 1) = n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_congr rfl fun k hk => (show (if k + 1 = 0 ∨ k + 1 = n + 1 then (0 : ℝ) else 1)
        = 1 by
          have := Finset.mem_range.1 hk
          simp only [show ¬(k + 1 = 0 ∨ k + 1 = n + 1) by omega, ↓reduceIte])]
    simp
  rw [hs]
  push_cast
  ring

/-- **Example 295.3** (O&R, p. 295), the book's form `[(m + 1)! − 2 m!]/(m + 1)!`. -/
theorem example_295_3_book {m : ℕ} (hm : 1 ≤ m) :
    shapley (partyGame m) 0 =
      (((m + 1).factorial : ℝ) - 2 * m.factorial) / (m + 1).factorial := by
  rw [example_295_3 hm, Nat.factorial_succ]
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Example 295.3** (O&R, p. 295). The large party is first or last in exactly `2 · m!` of the
`(m + 1)!` orderings. -/
theorem example_295_3_count {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun R : Ordering (partyGame m).N =>
      (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m).card =
        2 * m.factorial := by
  have hN : (partyGame m).N.card = m + 1 := by
    rw [show (partyGame m).N = Finset.univ from rfl, Finset.card_univ, Fintype.card_fin]
  have hfac : ((partyGame m).N.card.factorial : ℝ) = ((m + 1).factorial : ℝ) := by rw [hN]
  have h1 := definition_291_2 (partyGame m) (Finset.mem_univ 0)
  rw [example_295_3 hm, Finset.sum_congr rfl fun R _ => example_295_3_ordering hm R] at h1
  have h3 : ∀ R : Ordering (partyGame m).N,
      (if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m then (0 : ℝ)
        else 1) = 1 - if (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨
          (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m then 1 else 0 := by
    intro R
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun R _ => h3 R, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_ordering, Finset.sum_boole, nsmul_eq_mul, mul_one, hfac] at h1
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.factorial_succ] at h1
  push_cast at h1
  field_simp at h1
  have key : ((Finset.univ.filter fun R : Ordering (partyGame m).N =>
      (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = 0 ∨ (R ⟨0, Finset.mem_univ 0⟩ : ℕ) = m).card : ℝ) =
        2 * m.factorial := by
    nlinarith
  exact_mod_cast key

/-- **Example 295.3** (O&R, p. 295). Each small party gets `(1 − φ₁)/m = 2/(m(m + 1))`: the small
parties are interchangeable and the value is efficient. -/
theorem example_295_3_small {m : ℕ} (hm : 1 ≤ m) {i : Fin (m + 1)} (hi : i ≠ 0) :
    shapley (partyGame m) i = 2 / (m * (m + 1)) := by
  have hN : (partyGame m).N = Finset.univ := rfl
  have h0e : (0 : Fin (m + 1)) ∉ Finset.univ.erase 0 := Finset.notMem_erase 0 _
  have hce : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have heq : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
      shapley (partyGame m) j = shapley (partyGame m) i := by
    intro j hj
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    exact proposition_293_1_sym _ (partyGame m) rfl j (Finset.mem_univ j) i (Finset.mem_univ i)
      (wmGame_interchangeable _ _ _ (by simp [partyWeight, hj0, hi]))
  have htot : ∑ j, partyWeight m j = (m : ℝ) - 1 + m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), partyWeight_sum h0e, hce]
    simp [partyWeight]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hvN : (partyGame m).v (partyGame m).N = 1 := by
    have hc : (Finset.univ : Finset (Fin (m + 1))).Nonempty ∧ (m : ℝ) ≤ ∑ j, partyWeight m j :=
      ⟨Finset.univ_nonempty, by rw [htot]; linarith⟩
    rw [hN, partyGame, wm_v]
    simp only [hc, and_self, ↓reduceIte]
  have heff := shapley_efficient (partyGame m)
  rw [hvN, hN, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_congr rfl heq,
    Finset.sum_const, hce, nsmul_eq_mul, example_295_3 hm] at heff
  field_simp at heff ⊢
  nlinarith

/-- For `m = 3` the game of Example 295.3 is project 14's "My aunt and I" game. -/
theorem partyGame_three : partyGame 3 = auntGame := by
  rw [← wmAunt_eq, partyGame]
  have hw : partyWeight 3 = auntWeight := by
    funext i
    fin_cases i <;> norm_num [partyWeight, auntWeight, auntWeightNat]
  rw [hw]
  norm_num

/-- **Example 295.3** (O&R, p. 295), `m = 3` ("My aunt and I"): `φ = (1/2, 1/6, 1/6, 1/6)`. -/
theorem example_295_3_aunt : shapley auntGame = ![1 / 2, 1 / 6, 1 / 6, 1 / 6] := by
  rw [← partyGame_three]
  funext i
  fin_cases i
  · change shapley (partyGame 3) 0 = 1 / 2
    rw [example_295_3 (by norm_num)]
    norm_num
  · change shapley (partyGame 3) 1 = 1 / 6
    rw [example_295_3_small (by norm_num) (by decide)]
    norm_num
  · change shapley (partyGame 3) 2 = 1 / 6
    rw [example_295_3_small (by norm_num) (by decide)]
    norm_num
  · change shapley (partyGame 3) 3 = 1 / 6
    rw [example_295_3_small (by norm_num) (by decide)]
    norm_num

/-! ### Exercise 295.5: convex games -/

/-- **Exercise 295.5** (O&R, p. 295). In a convex game (Exercise 260.4) the Shapley value is a
member of the core: through the relabelling bridges, O&R convexity gives MWG's
`IsConvexGame`, and MWG's Proposition 18.AA.1 applies. -/
theorem exercise_295_5 (G : TUGame U) (hG : G.IsConvex) : shapley G ∈ G.core := by
  rw [G.core_iff_mem_tuCore]
  have hpay : G.toMWGPayoff (shapley G) = MWG.WelfareBargaining.shapley G.toMWG :=
    funext fun k => shapley_labelEmb G k
  rw [hpay]
  let G' : TUGame (Fin G.N.card) := ⟨Finset.univ, G.toMWG, toMWG_empty G⟩
  have hG' : G'.IsConvex := by
    intro S T hS hT
    have h := hG _ _ ⟨hS.1.map, map_labelEmb_subset G.N S⟩ ⟨hT.1.map, map_labelEmb_subset G.N T⟩
    rw [← Finset.map_union, ← Finset.map_inter] at h
    exact h
  exact MWG.CoreFoundations.proposition_18_AA_1
    (TUGame.isConvexGame_of_isConvex (G := G') rfl hG') (toMWG_empty G)

end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Limits of the Shapley value (O&R, §14.4.2, pp. 294–295)

* **Example 294.4** (the market of Example 260.1, project 13's `indivGame B L`, replicated `k`
  times). (a) A seller's marginal contribution to a set (in particular to her predecessors in an
  ordering) is `1` iff it contains more buyers than sellers, else `0`
  (`example_294_4_a_seller`, `example_294_4_a`; buyers symmetrically). (b) For `ℓ < b`, the
  Shapley value of every seller of the `k`-fold replica tends to `1` and that of every buyer to
  `0` (`example_294_4_b`, `example_294_4_b_buyer`, and as `Filter.Tendsto` for a concrete
  replicated market on `ℕ`, `example_294_4_b_tendsto`). The proof is the book's heuristic made
  exact: `1 − φᵢ` is the probability that a uniformly random sample (of uniformly random size)
  from the other players has at least as many sellers as buyers (`lim_one_sub_shapley_seller`);
  the first and second moments of the hypergeometric count (`lim_sum_card_inter`,
  `lim_sum_card_inter_sq`) give a Chebyshev bound (`lim_chebyshev`), whence
  `1 − φᵢ ≤ M/|N| + 1/(4Mδ²)` for every `M ≥ 2` (`example_294_4_b_bound`).
  The book's "fraction of buyers … close to `b/ℓ > 1`" means the RATIO of buyers to sellers
  (the fraction is `b/(b + ℓ) > ½`); see docs/corrections.md. Part (c) (Aumann 1975) is cited.
* **Exercise 295.4** (`n = t + 2` parties: two with `1/3` of the seats, `t` with `1/(3t)` each).
  "Majority" is unspecified; we take strict majority, as project 14's `wmGame` with quota
  `½ + 1/(6t)` (`parlGame_v_eq_one_iff`), and record that for `n = 4` a coalition can hold exactly
  half of the seats (`exercise_295_4_tie`). Exact values: `φ = (h + 1)/(2(2h + 1))` for `t = 2h`
  and `(h + 2)/(2(2h + 3))` for `t = 2h + 1` (`exercise_295_4_even`, `exercise_295_4_odd`, from
  `exercise_295_4_formula`); (a) `φ → ¼` for both large parties (`exercise_295_4_a`,
  `exercise_295_4_a_one`); (b) merged, each of the three parties gets `1/3`
  (`exercise_295_4_b_merged`), while unmerged the small parties together get `1 − 2φ₀`, which is
  `> 1/3` for `t ≥ 3` (`exercise_295_4_b`), `= 1/3` for `t = 1, 2` (`exercise_295_4_b_small`), and
  tends to `½` (`exercise_295_4_b_limit`): merging is not desirable for them.
-/

namespace OR.ShapleyValue

universe u

open OR.Core OR.StableSetsNucleolus

variable {U : Type u} [DecidableEq U]

/-! ### Sampling without replacement: first and second moments -/

/-- `|S ∩ A|` as a sum of indicators. -/
theorem lim_card_inter_eq_sum (S A : Finset U) :
    ((S ∩ A).card : ℝ) = ∑ x ∈ A, if x ∈ S then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- The number of `s`-subsets of `Ω` containing a given `x ∈ Ω` is `C(|Ω| − 1, s − 1)`. -/
theorem lim_card_powersetCard_mem {Ω : Finset U} {x : U} (hx : x ∈ Ω) {s : ℕ} (hs : 1 ≤ s) :
    ((Ω.powersetCard s).filter (fun S => x ∈ S)).card = (Ω.card - 1).choose (s - 1) := by
  have h := Finset.card_filter_powersetCard_subset {x} Ω s (Finset.singleton_subset_iff.2 hx)
    (by simpa using hs)
  simp only [Finset.singleton_subset_iff, Finset.card_singleton] at h
  exact h

/-- The number of `s`-subsets of `Ω` containing two given distinct `x, y ∈ Ω` is
`C(|Ω| − 2, s − 2)`. -/
theorem lim_card_powersetCard_mem_two {Ω : Finset U} {x y : U} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxy : x ≠ y) {s : ℕ} (hs : 2 ≤ s) :
    ((Ω.powersetCard s).filter (fun S => x ∈ S ∧ y ∈ S)).card =
      (Ω.card - 2).choose (s - 2) := by
  have hsub : ({x, y} : Finset U) ⊆ Ω := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.1 hz]; exact hy
  have hc : ({x, y} : Finset U).card = 2 := Finset.card_pair hxy
  have h := Finset.card_filter_powersetCard_subset {x, y} Ω s hsub (by omega)
  rw [hc] at h
  rw [← h]
  congr 1
  refine Finset.filter_congr fun S _ => ?_
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- First moment: `∑_{S ⊆ Ω, |S| = s} |S ∩ A| = |A| C(|Ω| − 1, s − 1)` for `A ⊆ Ω`, `s ≥ 1`. -/
theorem lim_sum_card_inter {Ω A : Finset U} (hA : A ⊆ Ω) {s : ℕ} (hs : 1 ≤ s) :
    ∑ S ∈ Ω.powersetCard s, ((S ∩ A).card : ℝ) =
      A.card * ((Ω.card - 1).choose (s - 1) : ℝ) := by
  simp_rw [lim_card_inter_eq_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x hx => (show (∑ S ∈ Ω.powersetCard s,
      if x ∈ S then (1 : ℝ) else 0) = ((Ω.card - 1).choose (s - 1) : ℝ) by
    rw [Finset.sum_boole, lim_card_powersetCard_mem (hA hx) hs])]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Second moment: `∑_{S ⊆ Ω, |S| = s} |S ∩ A|² = |A| C(|Ω| − 1, s − 1) +
|A|(|A| − 1) C(|Ω| − 2, s − 2)` for `A ⊆ Ω`, `s ≥ 2`. -/
theorem lim_sum_card_inter_sq {Ω A : Finset U} (hA : A ⊆ Ω) {s : ℕ} (hs : 2 ≤ s) :
    ∑ S ∈ Ω.powersetCard s, ((S ∩ A).card : ℝ) ^ 2 =
      A.card * ((Ω.card - 1).choose (s - 1) : ℝ) +
        A.card * ((A.card : ℝ) - 1) * ((Ω.card - 2).choose (s - 2) : ℝ) := by
  have hsq : ∀ S : Finset U, ((S ∩ A).card : ℝ) ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0 := by
    intro S
    rw [sq, lim_card_inter_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ A, ∑ S ∈ Ω.powersetCard s, ∑ y ∈ A,
      (if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) =
        ((Ω.card - 1).choose (s - 1) : ℝ) +
          ((A.card : ℝ) - 1) * ((Ω.card - 2).choose (s - 2) : ℝ) := by
    intro x hx
    rw [Finset.sum_comm, ← Finset.add_sum_erase A _ hx]
    have h1 : ∑ S ∈ Ω.powersetCard s, (if x ∈ S ∧ x ∈ S then (1 : ℝ) else 0) =
        ((Ω.card - 1).choose (s - 1) : ℝ) := by
      simp_rw [and_self]
      rw [Finset.sum_boole, lim_card_powersetCard_mem (hA hx) (by omega)]
    have h2 : ∀ y ∈ A.erase x, ∑ S ∈ Ω.powersetCard s,
        (if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) = ((Ω.card - 2).choose (s - 2) : ℝ) := by
      intro y hy
      rw [Finset.sum_boole, lim_card_powersetCard_mem_two (hA hx)
        (hA (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm hs]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.2 ⟨x, hx⟩), Nat.cast_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The variance bound behind `lim_chebyshev`, in plain real variables: with
`C₁ = C s/M₂`, `C₂ = C₁ (s − 1)/M₁`, `M₂ = M₁ + 1`, `p = a/M₂` and `0 ≤ a ≤ M₂`,
`a C₁ + a(a − 1) C₂ − 2 s p a C₁ + (s p)² C ≤ C s/4`. -/
theorem lim_var_bound {C s a M1 M2 : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s) (hM1 : 0 < M1)
    (hM2 : M2 = M1 + 1) (ha0 : 0 ≤ a) (ham : a ≤ M2) :
    a * (C * s / M2) + a * (a - 1) * (C * s / M2 * (s - 1) / M1) -
        2 * (s * (a / M2)) * (a * (C * s / M2)) + (s * (a / M2)) ^ 2 * C ≤ C * s / 4 := by
  have hM2p : 0 < M2 := by rw [hM2]; linarith
  set p := a / M2 with hp
  set q := a * (a - 1) / (M2 * M1) with hq
  have hpq : q ≤ p ^ 2 := by
    rw [hq, hp, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : a * (a - 1) * M2 ^ 2 - a ^ 2 * (M2 * M1) = a * M2 * (a - M2) := by
      rw [hM2]; ring
    nlinarith [mul_nonneg (mul_nonneg ha0 hM2p.le) (sub_nonneg.2 ham)]
  have hCs : 0 ≤ C * s := by positivity
  have hpp : p - p ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  calc a * (C * s / M2) + a * (a - 1) * (C * s / M2 * (s - 1) / M1) -
        2 * (s * p) * (a * (C * s / M2)) + (s * p) ^ 2 * C
        = C * s * (p + (s - 1) * q - s * p ^ 2) := by
          rw [hp, hq]; field_simp; ring
    _ ≤ C * s * (p + (s - 1) * p ^ 2 - s * p ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hCs
          nlinarith [mul_le_mul_of_nonneg_left hpq (by linarith : (0 : ℝ) ≤ s - 1)]
    _ = C * s * (p - p ^ 2) := by ring
    _ ≤ C * s * (1 / 4) := mul_le_mul_of_nonneg_left hpp hCs
    _ = C * s / 4 := by ring

/-- **Chebyshev's inequality** for sampling without replacement: if `A ⊆ Ω`, `|A|/|Ω| ≥ ½ + δ`
with `δ > 0`, then the number of `s`-subsets `S` of `Ω` (`2 ≤ s ≤ |Ω|`) with `2|S ∩ A| ≤ s`
times `(sδ)²` is at most `C(|Ω|, s) · s/4` (the variance of the hypergeometric count is at most
`s p (1 − p) ≤ s/4`). -/
theorem lim_chebyshev {Ω A : Finset U} (hA : A ⊆ Ω) {s : ℕ} (hs : 2 ≤ s) (hsm : s ≤ Ω.card)
    {δ : ℝ} (hδ : 0 < δ) (hδp : δ ≤ (A.card : ℝ) / Ω.card - 1 / 2) :
    (((Ω.powersetCard s).filter (fun S => 2 * (S ∩ A).card ≤ s)).card : ℝ) * (s * δ) ^ 2 ≤
      (Ω.card.choose s : ℝ) * s / 4 := by
  have h1 := lim_sum_card_inter hA (by omega : 1 ≤ s)
  have h2 := lim_sum_card_inter_sq hA hs
  have ham : A.card ≤ Ω.card := Finset.card_le_card hA
  obtain ⟨m, hm⟩ : ∃ m, Ω.card = m + 2 := ⟨Ω.card - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  rw [hm] at h1 h2 hδp ham hsm ⊢
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
    show t + 2 - 1 = t + 1 by omega] at h1 h2
  set C : ℝ := (((m + 2).choose (t + 2) : ℕ) : ℝ) with hC
  set C1 : ℝ := (((m + 1).choose (t + 1) : ℕ) : ℝ) with hC1
  set C2 : ℝ := ((m.choose t : ℕ) : ℝ) with hC2
  set a : ℝ := (A.card : ℝ) with ha
  have e1 : ((m : ℝ) + 2) * C1 = C * ((t : ℝ) + 2) := by
    have := Nat.add_one_mul_choose_eq (m + 1) (t + 1)
    rw [hC, hC1]
    exact_mod_cast this
  have e2 : ((m : ℝ) + 1) * C2 = C1 * ((t : ℝ) + 1) := by
    have := Nat.add_one_mul_choose_eq m t
    rw [hC1, hC2]
    exact_mod_cast this
  have hC0 : 0 ≤ C := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hamR : a ≤ (m : ℝ) + 2 := by rw [ha]; exact_mod_cast ham
  have ha0 : 0 ≤ a := by positivity
  set p : ℝ := a / ((m : ℝ) + 2) with hp
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hδp
  have hsR : ((t + 2 : ℕ) : ℝ) = (t : ℝ) + 2 := by push_cast; ring
  rw [hsR]
  set s : ℝ := (t : ℝ) + 2 with hsdef
  have hs0 : 0 ≤ s := by positivity
  -- bad samples are far from the mean `s p`
  have hbad : ∀ S ∈ ((Ω.powersetCard (t + 2)).filter (fun S => 2 * (S ∩ A).card ≤ t + 2)),
      (s * δ) ^ 2 ≤ (((S ∩ A).card : ℝ) - s * p) ^ 2 := by
    intro S hS
    have h2' : (2 : ℝ) * (S ∩ A).card ≤ s := by
      have := (Finset.mem_filter.1 hS).2
      rw [hsdef]
      exact_mod_cast this
    have hsδ : 0 ≤ s * δ := by positivity
    have hle : s * δ ≤ s * p - (S ∩ A).card := by nlinarith
    nlinarith
  have hsum := Finset.sum_le_sum hbad
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsub : ∑ S ∈ (Ω.powersetCard (t + 2)).filter (fun S => 2 * (S ∩ A).card ≤ t + 2),
      (((S ∩ A).card : ℝ) - s * p) ^ 2 ≤
        ∑ S ∈ Ω.powersetCard (t + 2), (((S ∩ A).card : ℝ) - s * p) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  have hpt : ∀ S : Finset U, (((S ∩ A).card : ℝ) - s * p) ^ 2 =
      ((S ∩ A).card : ℝ) ^ 2 - 2 * (s * p) * ((S ∩ A).card : ℝ) + (s * p) ^ 2 :=
    fun S => by ring
  have hexp : ∑ S ∈ Ω.powersetCard (t + 2), (((S ∩ A).card : ℝ) - s * p) ^ 2 =
      (a * C1 + a * (a - 1) * C2) - 2 * (s * p) * (a * C1) + (s * p) ^ 2 * C := by
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_powersetCard, hm, nsmul_eq_mul, h1, h2]
    ring
  -- the variance is at most `C s / 4`
  have hq : a * (a - 1) * ((m : ℝ) + 2) ^ 2 ≤ a ^ 2 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
    nlinarith [mul_nonneg ha0 hmR.le]
  have hC1' : C1 = C * s / ((m : ℝ) + 2) := by
    rw [hsdef]; field_simp; linarith
  have hC2' : C2 = C1 * (s - 1) / ((m : ℝ) + 1) := by
    rw [hsdef]; field_simp; linarith
  have hvar : (a * C1 + a * (a - 1) * C2) - 2 * (s * p) * (a * C1) + (s * p) ^ 2 * C ≤
      C * s / 4 := by
    rw [hC2', hC1', hp]
    exact lim_var_bound hC0 (by rw [hsdef]; linarith) hm1 (by ring) ha0 hamR
  rw [hexp] at hsub
  linarith

/-! ### Example 294.4: a replicated market -/

/-- For `S ⊆ B ∪ L` with `B`, `L` disjoint, `|S ∩ B| + |S ∩ L| = |S|`. -/
theorem lim_card_inter_add {B L : Finset U} (hBL : Disjoint B L) {S : Finset U}
    (hS : S ⊆ B ∪ L) : (S ∩ B).card + (S ∩ L).card = S.card := by
  rw [← Finset.card_union_of_disjoint (hBL.mono Finset.inter_subset_right
    Finset.inter_subset_right), ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hS]

/-- **Example 294.4(a)** (O&R, p. 295), for sets. In the market of Example 260.1, the marginal
contribution of a seller `i` to a set `S ∌ i` is `1` if `S` contains more buyers than sellers,
and `0` otherwise. -/
theorem example_294_4_a_seller {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L)
    {S : Finset U} (hiS : i ∉ S) :
    margContrib (indivGame B L) S i = if (S ∩ L).card < (S ∩ B).card then 1 else 0 := by
  have hiB : i ∉ B := Finset.disjoint_right.1 hBL hi
  have h1 : insert i S ∩ B = S ∩ B := Finset.insert_inter_of_notMem hiB
  have h2 : (insert i S ∩ L).card = (S ∩ L).card + 1 := by
    rw [Finset.insert_inter_of_mem hi,
      Finset.card_insert_of_notMem fun h => hiS (Finset.mem_inter.1 h).1]
  simp only [margContrib, indivGame, h1, h2]
  split_ifs with h
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    push_cast
    ring
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    simp

/-- **Example 294.4** (O&R, p. 295), for buyers: the marginal contribution of a buyer `j` to a
set `S ∌ j` is `1` if `S` contains more sellers than buyers, and `0` otherwise. -/
theorem example_294_4_a_buyer {B L : Finset U} (hBL : Disjoint B L) {j : U} (hj : j ∈ B)
    {S : Finset U} (hjS : j ∉ S) :
    margContrib (indivGame B L) S j = if (S ∩ B).card < (S ∩ L).card then 1 else 0 := by
  have hjL : j ∉ L := Finset.disjoint_left.1 hBL hj
  have h1 : insert j S ∩ L = S ∩ L := Finset.insert_inter_of_notMem hjL
  have h2 : (insert j S ∩ B).card = (S ∩ B).card + 1 := by
    rw [Finset.insert_inter_of_mem hj,
      Finset.card_insert_of_notMem fun h => hjS (Finset.mem_inter.1 h).1]
  simp only [margContrib, indivGame, h1, h2]
  split_ifs with h
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    push_cast
    ring
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    simp

/-- **Example 294.4(a)** (O&R, p. 295). In every ordering, a seller's marginal contribution is
`1` exactly when her predecessors include more buyers than sellers, and `0` otherwise. -/
theorem example_294_4_a {B L : Finset U} (hBL : Disjoint B L)
    (R : Ordering (indivGame B L).N) (i : (indivGame B L).N) (hi : (i : U) ∈ L) :
    margContrib (indivGame B L) (predecessors R i) i =
      if (predecessors R i ∩ L).card < (predecessors R i ∩ B).card then 1 else 0 :=
  example_294_4_a_seller hBL hi (notMem_predecessors R i)

/-- The weights of the subset formula, times `C(m, k)`, are `1/(m + 1)`: every number `k` of
predecessors is equally likely. -/
theorem lim_choose_mul_weight {m k : ℕ} (hk : k ≤ m) :
    (m.choose k : ℝ) * ((k.factorial : ℝ) * ((m + 1 - k - 1).factorial : ℝ) /
      ((m + 1).factorial : ℝ)) = 1 / ((m : ℝ) + 1) := by
  have hc : ((m.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
      m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have he : m + 1 - k - 1 = m - k := by omega
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [he, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination hc

/-- The weights of the subset formula add up to `1`. -/
theorem lim_sum_weights {N : Finset U} {i : U} (hi : i ∈ N) :
    ∑ S ∈ (N.erase i).powerset, ((S.card.factorial : ℝ) *
      ((N.card - S.card - 1).factorial : ℝ) / (N.card.factorial : ℝ)) = 1 := by
  rw [Finset.sum_powerset_apply_card (f := fun k => (k.factorial : ℝ) *
    ((N.card - k - 1).factorial : ℝ) / (N.card.factorial : ℝ))]
  have hN : N.card = (N.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [hN]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [nsmul_eq_mul, lim_choose_mul_weight (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Example 294.4** (O&R, p. 295). `1 − φᵢ` for a seller `i` is the probability that her
predecessors contain at least as many sellers as buyers: with `Ω = N ∖ {i}`,
`1 − φᵢ = ∑_k w_k · #{S ⊆ Ω : |S| = k, 2|S ∩ B| ≤ k}`, `w_k = k!(|N| − k − 1)!/|N|!`. -/
theorem lim_one_sub_shapley_seller {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L) :
    1 - shapley (indivGame B L) i =
      ∑ k ∈ Finset.range (((B ∪ L).erase i).card + 1),
        ((k.factorial : ℝ) * (((B ∪ L).card - k - 1).factorial : ℝ) /
          ((B ∪ L).card.factorial : ℝ)) *
          ((((B ∪ L).erase i).powersetCard k).filter
            (fun S => 2 * (S ∩ B).card ≤ k)).card := by
  have hiN : i ∈ (indivGame B L).N := Finset.mem_union_right _ hi
  rw [shapley_eq_sum_subsets _ hiN, ← lim_sum_weights hiN, ← Finset.sum_sub_distrib]
  change ∑ S ∈ ((B ∪ L).erase i).powerset, _ = _
  rw [Finset.sum_powerset]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSΩ, hSk⟩ := Finset.mem_powersetCard.1 hS
  have hiS : i ∉ S := fun h => Finset.notMem_erase i _ (hSΩ h)
  have hadd := lim_card_inter_add hBL (hSΩ.trans (Finset.erase_subset _ _))
  have hNc : (indivGame B L).N = B ∪ L := rfl
  rw [example_294_4_a_seller hBL hi hiS, hSk, hNc]
  split_ifs with h1 h2 h2 <;> first | omega | simp

/-- **Example 294.4** (O&R, p. 295). A seller's Shapley value is at most `1`. -/
theorem lim_shapley_seller_le_one {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L) :
    shapley (indivGame B L) i ≤ 1 := by
  have h := lim_one_sub_shapley_seller hBL hi
  have : 0 ≤ 1 - shapley (indivGame B L) i := by
    rw [h]
    exact Finset.sum_nonneg fun k _ => by positivity
  linarith

/-- **Example 294.4(b)** (O&R, p. 295), quantitative form. For a seller `i` in the market with
buyers `B` and sellers `L` (`N = B ∪ L`), any integer `M ≥ 2` and any `δ > 0` with
`|B|/(|N| − 1) ≥ ½ + δ`: `1 − φᵢ ≤ M/|N| + 1/(4 M δ²)`. -/
theorem example_294_4_b_bound {B L : Finset U} (hBL : Disjoint B L) {i : U} (hi : i ∈ L)
    {M : ℕ} (hM : 2 ≤ M) {δ : ℝ} (hδ : 0 < δ)
    (hδp : δ ≤ (B.card : ℝ) / (((B ∪ L).card : ℝ) - 1) - 1 / 2) :
    1 - shapley (indivGame B L) i ≤ M / (B ∪ L).card + 1 / (4 * M * δ ^ 2) := by
  have hiN : i ∈ B ∪ L := Finset.mem_union_right _ hi
  have hiB : i ∉ B := Finset.disjoint_right.1 hBL hi
  set Ω := (B ∪ L).erase i with hΩ
  set m := Ω.card with hm
  have hN : (B ∪ L).card = m + 1 := (Finset.card_erase_add_one hiN).symm
  have hBΩ : B ⊆ Ω := fun x hx => Finset.mem_erase.2
    ⟨fun e => hiB (e ▸ hx), Finset.mem_union_left _ hx⟩
  have hδ' : δ ≤ (B.card : ℝ) / m - 1 / 2 := by
    rw [hN] at hδp
    push_cast at hδp
    simpa using hδp
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [lim_one_sub_shapley_seller hBL hi, hN]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      ((k.factorial : ℝ) * ((m + 1 - k - 1).factorial : ℝ) / ((m + 1).factorial : ℝ)) *
        (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
      1 / ((m : ℝ) + 1) * (if k < M then 1 else 0) +
        1 / ((m : ℝ) + 1) * (1 / (4 * M * δ ^ 2)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hw := lim_choose_mul_weight hkm
    set w : ℝ := (k.factorial : ℝ) * ((m + 1 - k - 1).factorial : ℝ) / ((m + 1).factorial : ℝ)
      with hwdef
    have hw0 : 0 ≤ w := by positivity
    have hcard : (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
        (m.choose k : ℝ) := by
      have := Finset.card_le_card (Finset.filter_subset
        (fun S => 2 * (S ∩ B).card ≤ k) (Ω.powersetCard k))
      rw [Finset.card_powersetCard] at this
      exact_mod_cast this
    have hpos : 0 ≤ 1 / ((m : ℝ) + 1) * (1 / (4 * M * δ ^ 2)) := by positivity
    split_ifs with hkM
    · have := mul_le_mul_of_nonneg_left hcard hw0
      rw [mul_comm w (m.choose k : ℝ), hw] at this
      linarith
    · have hk2 : 2 ≤ k := by omega
      have hcheb := lim_chebyshev hBΩ hk2 hkm hδ hδ'
      have hkR : (M : ℝ) ≤ k := by exact_mod_cast (not_lt.1 hkM)
      have hkpos : (0 : ℝ) < k := by linarith
      have hbound : (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
          (m.choose k : ℝ) * (1 / (4 * M * δ ^ 2)) := by
        have hsq : (0 : ℝ) < (k * δ) ^ 2 := by positivity
        have h1 : (((Ω.powersetCard k).filter (fun S => 2 * (S ∩ B).card ≤ k)).card : ℝ) ≤
            (m.choose k : ℝ) * k / 4 / (k * δ) ^ 2 := by
          rw [le_div_iff₀ hsq]
          exact hcheb
        have hC : (0 : ℝ) ≤ m.choose k := by positivity
        calc _ ≤ _ := h1
          _ = (m.choose k : ℝ) * (1 / (4 * k * δ ^ 2)) := by field_simp
          _ ≤ (m.choose k : ℝ) * (1 / (4 * M * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
              (by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hkR)])) hC
      have := mul_le_mul_of_nonneg_left hbound hw0
      rw [← mul_assoc, mul_comm w (m.choose k : ℝ), hw] at this
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_boole]
  have hcnt : (((Finset.range (m + 1)).filter (fun k => k < M)).card : ℝ) ≤ M := by
    have : (Finset.range (m + 1)).filter (fun k => k < M) ⊆ Finset.range M := fun k hk =>
      Finset.mem_range.2 (Finset.mem_filter.1 hk).2
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact_mod_cast this
  push_cast
  have e : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * (1 / (4 * M * δ ^ 2))) =
      1 / (4 * M * δ ^ 2) := by field_simp
  rw [e]
  have : 1 / ((m : ℝ) + 1) * (((Finset.range (m + 1)).filter (fun k => k < M)).card : ℝ) ≤
      M / ((m : ℝ) + 1) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hcnt hm1.le
  linarith

/-- **Example 294.4(b)** (O&R, p. 295), the core estimate: in the `k`-fold replication of a
market with `b` buyers and `ℓ < b` sellers, `1 − φᵢ < ε` for every seller `i` once `k` is large
(`δ = (b − ℓ)/(2(b + ℓ))`, `M > 1/(2εδ²)`, `k > 2M/ε`). -/
theorem lim_market_eventually {b ℓ : ℕ} (hlb : ℓ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ B L : Finset U, Disjoint B L → B.card = k * b → L.card = k * ℓ →
      ∀ i ∈ L, 1 - shapley (indivGame B L) i < ε := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbl : (ℓ : ℝ) < b := by exact_mod_cast hlb
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  set δ : ℝ := (b - ℓ) / (2 * (b + ℓ)) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; apply div_pos <;> linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / (2 * ε * δ ^ 2))
  have hMR : ((M0 + 2 : ℕ) : ℝ) = (M0 : ℝ) + 2 := by push_cast; ring
  have hM2 : 1 / (4 * ((M0 + 2 : ℕ) : ℝ) * δ ^ 2) < ε / 2 := by
    rw [hMR, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 1 / (2 * ε * δ ^ 2) < (M0 : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * ((M0 + 2 : ℕ) : ℝ) / ε)
  refine ⟨K0 + 1, fun k hk B L hBL hB hL i hi => ?_⟩
  have hkR : (K0 : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hLpos : 0 < L.card := Finset.card_pos.2 ⟨i, hi⟩
  have hℓ1 : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · rw [h, mul_zero] at hL; omega
    · exact h
  have hℓ1R : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hN : (B ∪ L).card = k * b + k * ℓ := by
    rw [Finset.card_union_of_disjoint hBL, hB, hL]
  have hNR : ((B ∪ L).card : ℝ) = k * (b + ℓ) := by rw [hN]; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by linarith [(Nat.cast_nonneg K0 : (0 : ℝ) ≤ K0)]
  have hδp : δ ≤ (B.card : ℝ) / (((B ∪ L).card : ℝ) - 1) - 1 / 2 := by
    rw [hNR, hB]
    push_cast
    have hpos : (0 : ℝ) < k * (b + ℓ) - 1 := by nlinarith
    have h1 : (b : ℝ) / (b + ℓ) ≤ k * b / (k * (b + ℓ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    have h2 : δ = b / (b + ℓ) - 1 / 2 := by
      rw [hδdef]; field_simp; ring
    linarith
  have hbound := example_294_4_b_bound hBL hi (by omega : 2 ≤ M0 + 2) hδ hδp
  have hMN : (((M0 + 2 : ℕ) : ℝ)) / (B ∪ L).card < ε / 2 := by
    rw [hNR, div_lt_iff₀ (by positivity)]
    have h1 : 2 * ((M0 + 2 : ℕ) : ℝ) / ε < k := by linarith
    rw [div_lt_iff₀ hε] at h1
    have h2 : (k : ℝ) ≤ k * (b + ℓ) := by nlinarith
    nlinarith
  linarith

/-- **Example 294.4(b)** (O&R, p. 295). In the `k`-fold replication of the market of
Example 260.1 with `b` buyers and `ℓ < b` sellers (any disjoint `B`, `L` with `|B| = kb`,
`|L| = kℓ`), the Shapley value of every seller converges to `1` as `k → ∞`. -/
theorem example_294_4_b {b ℓ : ℕ} (hlb : ℓ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ B L : Finset U, Disjoint B L → B.card = k * b → L.card = k * ℓ →
      ∀ i ∈ L, |shapley (indivGame B L) i - 1| < ε := by
  obtain ⟨K, hK⟩ := lim_market_eventually (U := U) hlb hε
  refine ⟨K, fun k hk B L hBL hB hL i hi => ?_⟩
  have h1 := hK k hk B L hBL hB hL i hi
  have h2 := lim_shapley_seller_le_one hBL hi
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Two buyers are interchangeable in the market game. -/
theorem lim_buyers_interchangeable {B L : Finset U} (hBL : Disjoint B L) {j j' : U}
    (hj : j ∈ B) (hj' : j' ∈ B) : IsInterchangeable (indivGame B L) j j' := by
  intro S hS
  have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_of_mem_erase (hS h))
  have hj'S : j' ∉ S := fun h => Finset.notMem_erase j' _ (hS h)
  rw [example_294_4_a_buyer hBL hj hjS, example_294_4_a_buyer hBL hj' hj'S]

/-- A buyer's Shapley value is nonnegative (her marginal contributions are `0` or `1`). -/
theorem lim_shapley_buyer_nonneg {B L : Finset U} (hBL : Disjoint B L) {j : U} (hj : j ∈ B) :
    0 ≤ shapley (indivGame B L) j := by
  rw [shapley_eq_sum_subsets _ (Finset.mem_union_left _ hj)]
  refine Finset.sum_nonneg fun S hS => ?_
  have hjS : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.1 hS h)
  rw [example_294_4_a_buyer hBL hj hjS]
  positivity

/-- **Example 294.4(b)** (O&R, p. 295), for buyers: in the `k`-fold replication the Shapley value
of every buyer converges to `0` (buyers are interchangeable and the total payoff is `kℓ`). -/
theorem example_294_4_b_buyer {b ℓ : ℕ} (hlb : ℓ < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ B L : Finset U, Disjoint B L → B.card = k * b → L.card = k * ℓ →
      ∀ j ∈ B, |shapley (indivGame B L) j| < ε := by
  obtain ⟨K, hK⟩ := lim_market_eventually (U := U) hlb hε
  refine ⟨K, fun k hk B L hBL hB hL j hj => ?_⟩
  set G := indivGame B L with hG
  have h0 := lim_shapley_buyer_nonneg hBL hj
  rw [abs_of_nonneg h0]
  have heff := shapley_efficient G
  have hGN : G.N = B ∪ L := rfl
  have hv : G.v (B ∪ L) = L.card := by
    rw [hG]
    simp only [indivGame, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    have hBpos : 0 < B.card := Finset.card_pos.2 ⟨j, hj⟩
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, zero_mul] at hB; omega
      · exact h
    have : L.card ≤ B.card := by rw [hB, hL]; exact Nat.mul_le_mul_left k hlb.le
    rw [min_eq_right this]
  rw [hGN, Finset.sum_union hBL, hv] at heff
  have hBsum : ∑ x ∈ B, shapley G x = B.card * shapley G j := by
    rw [Finset.sum_congr rfl fun x hx => shapley_eq_of_interchangeable G
      ⟨x, Finset.mem_union_left _ hx⟩ ⟨j, Finset.mem_union_left _ hj⟩
      (lim_buyers_interchangeable hBL hx hj), Finset.sum_const, nsmul_eq_mul]
  have hLsum : ∑ x ∈ L, (1 - shapley G x) ≤ ∑ _x ∈ L, ε :=
    Finset.sum_le_sum fun x hx => (hK k hk B L hBL hB hL x hx).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at hLsum
  have hBpos : 0 < B.card := Finset.card_pos.2 ⟨j, hj⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hB; omega
    · exact h
  have hLB : L.card < B.card := by rw [hB, hL]; exact Nat.mul_lt_mul_of_pos_left hlb hk
  have hLBR : (L.card : ℝ) < B.card := by exact_mod_cast hLB
  have hBR : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hsol : (B.card : ℝ) * shapley G j ≤ L.card * ε := by linarith
  have hlt : (B.card : ℝ) * shapley G j < B.card * ε :=
    lt_of_le_of_lt hsol (mul_lt_mul_of_pos_right hLBR hε)
  exact lt_of_mul_lt_mul_left hlt hBR.le

/-- The buyers `{0, …, kb − 1}` of the concrete `k`-fold replicated market on `ℕ`. -/
def marketBuyers (b k : ℕ) : Finset ℕ :=
  Finset.range (k * b)

/-- The sellers `{kb, …, kb + kℓ − 1}` of the concrete `k`-fold replicated market on `ℕ`. -/
def marketSellers (b ℓ k : ℕ) : Finset ℕ :=
  Finset.Ico (k * b) (k * b + k * ℓ)

/-- The concrete buyers and sellers are disjoint, with `kb` and `kℓ` members. -/
theorem market_facts (b ℓ k : ℕ) :
    Disjoint (marketBuyers b k) (marketSellers b ℓ k) ∧ (marketBuyers b k).card = k * b ∧
      (marketSellers b ℓ k).card = k * ℓ := by
  refine ⟨Finset.disjoint_left.2 fun x hx hx' => ?_, Finset.card_range _, ?_⟩
  · simp only [marketBuyers, marketSellers, Finset.mem_range, Finset.mem_Ico] at hx hx'
    omega
  · rw [marketSellers, Nat.card_Ico]
    omega

/-- **Example 294.4(b)** (O&R, p. 295), as a limit, for the concrete replicated market on `ℕ`
with `b` buyers and `1 ≤ ℓ < b` sellers per replica: the Shapley value of seller `kb` tends to
`1` and that of buyer `0` tends to `0` as `k → ∞`. -/
theorem example_294_4_b_tendsto {b ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlb : ℓ < b) :
    Filter.Tendsto (fun k => shapley (indivGame (marketBuyers b k) (marketSellers b ℓ k)) (k * b))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun k => shapley (indivGame (marketBuyers b k) (marketSellers b ℓ k)) 0)
      Filter.atTop (nhds 0) := by
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := example_294_4_b (U := ℕ) hlb hε
    refine ⟨max K 1, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := market_facts b ℓ k
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hi : k * b ∈ marketSellers b ℓ k := by
      simp only [marketSellers, Finset.mem_Ico, le_refl, true_and]
      have : 1 ≤ k * ℓ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      omega
    rw [Real.dist_eq]
    exact hK k (le_of_max_le_left hk) _ _ h1 h2 h3 _ hi
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := example_294_4_b_buyer (U := ℕ) hlb hε
    refine ⟨max K 1, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := market_facts b ℓ k
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hj : 0 ∈ marketBuyers b k := by
      simp only [marketBuyers, Finset.mem_range]
      exact Nat.mul_pos (by omega) (by omega)
    rw [Real.dist_eq, sub_zero]
    exact hK k (le_of_max_le_left hk) _ _ h1 h2 h3 _ hj

/-! ### Exercise 295.4: two large parties and many small ones -/

/-- **Exercise 295.4** (O&R, p. 295). Seat shares with `n = t + 2` parties: parties `0` and `1`
have `1/3` of the seats each, the other `t` parties share the remaining `1/3` equally. -/
noncomputable def parlWeight (t : ℕ) (i : Fin (t + 2)) : ℝ :=
  if i = 0 ∨ i = 1 then 1 / 3 else 1 / (3 * t)

/-- **Exercise 295.4** (O&R, p. 295). The parliament as a weighted majority game (project 14's
`wmGame`) with quota `½ + 1/(6t)`, half a small party's seats above one half: a coalition wins
iff it has a strict majority of the seats (`parlGame_v_eq_one_iff`). -/
noncomputable def parlGame (t : ℕ) : TUGame (Fin (t + 2)) :=
  wmGame Finset.univ (parlWeight t) (1 / 2 + 1 / (6 * t))

/-- The `t` small parties `2, …, t + 1`. -/
def parlSmall (t : ℕ) : Finset (Fin (t + 2)) :=
  (Finset.univ.erase 0).erase 1

/-- There are `t` small parties. -/
theorem parlSmall_card (t : ℕ) : (parlSmall t).card = t := by
  rw [parlSmall, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- `0` is not a small party. -/
theorem zero_notMem_parlSmall (t : ℕ) : (0 : Fin (t + 2)) ∉ parlSmall t := fun h =>
  Finset.notMem_erase 0 _ (Finset.mem_of_mem_erase h)

/-- `1` is not a small party. -/
theorem one_notMem_parlSmall (t : ℕ) : (1 : Fin (t + 2)) ∉ parlSmall t :=
  Finset.notMem_erase 1 _

/-- A small party has `1/(3t)` of the seats. -/
theorem parlWeight_small {t : ℕ} {i : Fin (t + 2)} (hi : i ∈ parlSmall t) :
    parlWeight t i = 1 / (3 * t) := by
  have h0 : i ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
  have h1 : i ≠ 1 := Finset.ne_of_mem_erase hi
  simp only [parlWeight, h0, h1, or_self, ↓reduceIte]

/-- The large parties have `1/3` of the seats each. -/
theorem parlWeight_large (t : ℕ) : parlWeight t 0 = 1 / 3 ∧ parlWeight t 1 = 1 / 3 := by
  simp [parlWeight]

/-- The seats of a set of small parties. -/
theorem parl_sum_small {t : ℕ} {S : Finset (Fin (t + 2))} (hS : S ⊆ parlSmall t) :
    ∑ i ∈ S, parlWeight t i = S.card * (1 / (3 * t)) := by
  rw [Finset.sum_congr rfl fun i hi => parlWeight_small (hS hi), Finset.sum_const, nsmul_eq_mul]

/-- The quota condition for a coalition with `L` large and `j` small parties:
`½ + 1/(6t) ≤ L/3 + j/(3t)` iff `3t + 1 ≤ 2Lt + 2j`. -/
theorem parl_quota_iff {t : ℕ} (ht : 1 ≤ t) (L j : ℕ) :
    (1 / 2 + 1 / (6 * t) ≤ (L : ℝ) * (1 / 3) + j * (1 / (3 * t))) ↔
      3 * t + 1 ≤ 2 * L * t + 2 * j := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have key : (L : ℝ) * (1 / 3) + j * (1 / (3 * t)) - (1 / 2 + 1 / (6 * t)) =
      (((2 * L * t + 2 * j : ℕ) : ℝ) - ((3 * t + 1 : ℕ) : ℝ)) / (6 * t) := by
    push_cast
    field_simp
    ring
  rw [← sub_nonneg, key, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  exact Nat.cast_le

/-- Strict majority for a coalition with `L` large and `j` small parties:
`½ < L/3 + j/(3t)` iff `3t < 2Lt + 2j`. -/
theorem parl_strict_iff {t : ℕ} (ht : 1 ≤ t) (L j : ℕ) :
    (1 / 2 < (L : ℝ) * (1 / 3) + j * (1 / (3 * t))) ↔ 3 * t < 2 * L * t + 2 * j := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have key : (L : ℝ) * (1 / 3) + j * (1 / (3 * t)) - 1 / 2 =
      (((2 * L * t + 2 * j : ℕ) : ℝ) - ((3 * t : ℕ) : ℝ)) / (6 * t) := by
    push_cast
    field_simp
    ring
  rw [← sub_pos, key, lt_div_iff₀ (by positivity), zero_mul, sub_pos]
  exact Nat.cast_lt

/-- The seats of a coalition: `|S ∩ {0, 1}|/3 + |S ∖ {0, 1}|/(3t)`. -/
theorem parl_sum (t : ℕ) (S : Finset (Fin (t + 2))) :
    ∑ i ∈ S, parlWeight t i = ((S.filter fun i => i = 0 ∨ i = 1).card : ℝ) * (1 / 3) +
      ((S.filter fun i => ¬(i = 0 ∨ i = 1)).card : ℝ) * (1 / (3 * t)) := by
  simp only [parlWeight]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- **Exercise 295.4** (O&R, p. 295), the modelling choice: in `parlGame t` (`t ≥ 1`) a
coalition wins iff it holds a strict majority of the seats. -/
theorem parlGame_v_eq_one_iff {t : ℕ} (ht : 1 ≤ t) (S : Finset (Fin (t + 2))) :
    (parlGame t).v S = 1 ↔ 1 / 2 < ∑ i ∈ S, parlWeight t i := by
  rw [parlGame, wm_v_eq_one_iff, parl_sum, parl_quota_iff ht, parl_strict_iff ht]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨?_, by omega⟩
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp at h

/-- **Exercise 295.4** (O&R, p. 295), the imprecision of "majority": for `n = 4` the coalition of a
large party and a small party holds exactly half of the seats, so the weak quota `w(S) ≥ ½` and
strict majority differ. -/
theorem exercise_295_4_tie :
    ∑ i ∈ ({0, 2} : Finset (Fin (2 + 2))), parlWeight 2 i = 1 / 2 := by
  rw [Finset.sum_pair (by decide)]
  simp [parlWeight]
  norm_num

/-- The marginal contribution of party `0` to a set `S` of `j` small parties is `1` iff
`t < 2j`. -/
theorem parl_margContrib_small {t : ℕ} (ht : 1 ≤ t) {S : Finset (Fin (t + 2))}
    (hS : S ⊆ parlSmall t) :
    margContrib (parlGame t) S 0 = if t < 2 * S.card then 1 else 0 := by
  have h0S : (0 : Fin (t + 2)) ∉ S := fun h => zero_notMem_parlSmall t (hS h)
  have hj : S.card ≤ t := (Finset.card_le_card hS).trans (parlSmall_card t).le
  have hsum0 : ∑ i ∈ insert 0 S, parlWeight t i =
      ((1 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [Finset.sum_insert h0S, parl_sum_small hS, (parlWeight_large t).1]
    push_cast
    ring
  have hsum : ∑ i ∈ S, parlWeight t i = ((0 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [parl_sum_small hS]
    push_cast
    ring
  have hA := parl_quota_iff ht 1 S.card
  have hB := parl_quota_iff ht 0 S.card
  have v1 : (parlGame t).v (insert 0 S) = if t < 2 * S.card then 1 else 0 := by
    rw [parlGame, wm_v, hsum0]
    split_ifs with h1 h2
    · rfl
    · exact absurd (by have := hA.1 h1.2; omega : t < 2 * S.card) h2
    · exact absurd ⟨Finset.insert_nonempty _ _, hA.2 (by omega)⟩ h1
    · rfl
  have v0 : (parlGame t).v S = 0 := by
    rw [parlGame, wm_v, hsum]
    split_ifs with h1
    · exfalso
      have := hB.1 h1.2
      omega
    · rfl
  rw [margContrib, v1, v0, sub_zero]

/-- The marginal contribution of party `0` to party `1` together with a set `S` of `j` small
parties is `1` iff `2j ≤ t`. -/
theorem parl_margContrib_large {t : ℕ} (ht : 1 ≤ t) {S : Finset (Fin (t + 2))}
    (hS : S ⊆ parlSmall t) :
    margContrib (parlGame t) (insert 1 S) 0 = if 2 * S.card ≤ t then 1 else 0 := by
  have h0S : (0 : Fin (t + 2)) ∉ S := fun h => zero_notMem_parlSmall t (hS h)
  have h1S : (1 : Fin (t + 2)) ∉ S := fun h => one_notMem_parlSmall t (hS h)
  have h01 : (0 : Fin (t + 2)) ∉ insert 1 S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨zero_ne_one, h0S⟩
  have hsum1 : ∑ i ∈ insert 1 S, parlWeight t i =
      ((1 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [Finset.sum_insert h1S, parl_sum_small hS, (parlWeight_large t).2]
    push_cast
    ring
  have hsum2 : ∑ i ∈ insert 0 (insert 1 S), parlWeight t i =
      ((2 : ℕ) : ℝ) * (1 / 3) + S.card * (1 / (3 * t)) := by
    rw [Finset.sum_insert h01, hsum1, (parlWeight_large t).1]
    push_cast
    ring
  have hA := parl_quota_iff ht 1 S.card
  have hC := parl_quota_iff ht 2 S.card
  have v1 : (parlGame t).v (insert 1 S) = if t < 2 * S.card then 1 else 0 := by
    rw [parlGame, wm_v, hsum1]
    split_ifs with h1 h2
    · rfl
    · exact absurd (by have := hA.1 h1.2; omega : t < 2 * S.card) h2
    · exact absurd ⟨Finset.insert_nonempty _ _, hA.2 (by omega)⟩ h1
    · rfl
  have v2 : (parlGame t).v (insert 0 (insert 1 S)) = 1 := by
    rw [parlGame, wm_v, hsum2]
    split_ifs with h1
    · rfl
    · exact absurd ⟨Finset.insert_nonempty _ _, hC.2 (by nlinarith)⟩ h1
  rw [margContrib, v1, v2]
  split_ifs <;> first | omega | norm_num

omit [DecidableEq U] in
/-- A sum over the subsets of `X` of a function of their size. -/
theorem lim_sum_powerset_card {X : Finset U} (f : Finset U → ℝ) (F : ℕ → ℝ)
    (h : ∀ S ⊆ X, f S = F S.card) :
    ∑ S ∈ X.powerset, f S = ∑ k ∈ Finset.range (X.card + 1), (X.card.choose k : ℝ) * F k := by
  rw [Finset.sum_congr rfl fun S hS => h S (Finset.mem_powerset.1 hS),
    Finset.sum_powerset_apply_card]
  simp only [nsmul_eq_mul]

/-- **Exercise 295.4(a)** (O&R, p. 295), exact formula. For `t ≥ 1` small parties,
`φ₀ = (1/((t + 1)(t + 2))) ∑_{j=0}^{t} g(j)` with `g(j) = j + 1` if `2j ≤ t` (party `0` is pivotal
after party `1` and `j` small parties) and `g(j) = t + 1 − j` if `2j > t` (pivotal after `j` small
parties alone). -/
theorem exercise_295_4_formula {t : ℕ} (ht : 1 ≤ t) :
    shapley (parlGame t) 0 = (∑ j ∈ Finset.range (t + 1),
      if 2 * j ≤ t then (j : ℝ) + 1 else (t : ℝ) + 1 - j) / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  have hN : (parlGame t).N = Finset.univ := rfl
  have hE : (parlGame t).N.erase 0 = insert 1 (parlSmall t) := by
    rw [hN, parlSmall, Finset.insert_erase (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩)]
  have hNc : (parlGame t).N.card = t + 2 := by rw [hN, Finset.card_univ, Fintype.card_fin]
  rw [shapley_eq_sum_subsets _ (Finset.mem_univ 0), hE,
    Finset.sum_powerset_insert (one_notMem_parlSmall t), hNc]
  have e1 : ∑ S ∈ (parlSmall t).powerset, (S.card.factorial : ℝ) *
      ((t + 2 - S.card - 1).factorial : ℝ) / ((t + 2).factorial : ℝ) *
        margContrib (parlGame t) S 0 =
      ∑ k ∈ Finset.range ((parlSmall t).card + 1), ((parlSmall t).card.choose k : ℝ) *
        ((k.factorial : ℝ) * ((t + 2 - k - 1).factorial : ℝ) / ((t + 2).factorial : ℝ) *
          (if t < 2 * k then 1 else 0)) :=
    lim_sum_powerset_card _ _ fun S hS => by rw [parl_margContrib_small ht hS]
  have e2 : ∑ S ∈ (parlSmall t).powerset, ((insert 1 S).card.factorial : ℝ) *
      ((t + 2 - (insert 1 S).card - 1).factorial : ℝ) / ((t + 2).factorial : ℝ) *
        margContrib (parlGame t) (insert 1 S) 0 =
      ∑ k ∈ Finset.range ((parlSmall t).card + 1), ((parlSmall t).card.choose k : ℝ) *
        (((k + 1).factorial : ℝ) * ((t + 2 - (k + 1) - 1).factorial : ℝ) /
          ((t + 2).factorial : ℝ) * (if 2 * k ≤ t then 1 else 0)) :=
    lim_sum_powerset_card _ _ fun S hS => by
      rw [parl_margContrib_large ht hS,
        Finset.card_insert_of_notMem fun h => one_notMem_parlSmall t (hS h)]
  rw [e1, e2, ← Finset.sum_add_distrib, Finset.sum_div, parlSmall_card]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨d, rfl⟩ : ∃ d, t = k + d := ⟨t - k, by
    have := Finset.mem_range.1 hk; omega⟩
  have hc : (((k + d).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (d.factorial : ℝ) =
      ((k + d).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k d)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hf : ((k + d).factorial : ℝ) ≠ 0 := by positivity
  have hC0 : (((k + d).choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right k d)).ne'
  rw [show k + d + 2 - k - 1 = d + 1 by omega, show k + d + 2 - (k + 1) - 1 = d by omega,
    show k + d + 2 = (k + d + 1) + 1 by ring, Nat.factorial_succ (k + d + 1),
    Nat.factorial_succ (k + d), Nat.factorial_succ d, Nat.factorial_succ k]
  by_cases h : 2 * k ≤ k + d
  · have h' : ¬ k + d < 2 * k := by omega
    simp only [h, h', ↓reduceIte, mul_zero, mul_one, zero_add]
    push_cast at hc ⊢
    rw [← hc]
    field_simp
    ring
  · have h' : k + d < 2 * k := by omega
    simp only [h, h', ↓reduceIte, mul_zero, mul_one, add_zero]
    push_cast at hc ⊢
    rw [← hc]
    field_simp
    ring

/-- `∑_{j<n} (j + 1) = n(n + 1)/2`. -/
theorem lim_sum_range_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `∑_{j<n} (n − j) = n(n + 1)/2`. -/
theorem lim_sum_range_rev (n : ℕ) :
    ∑ j ∈ Finset.range n, ((n : ℝ) - j) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rw [Finset.sum_congr rfl fun (j : ℕ) _ => (show (n : ℝ) + 1 - j = ((n : ℝ) - j) + 1 by ring),
      Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- **Exercise 295.4(a)** (O&R, p. 295), even `t = 2h` (an even number `n = 2h + 2` of parties):
`φ₀ = (h + 1)/(2(2h + 1)) = n/(4(n − 1))`. -/
theorem exercise_295_4_even {h : ℕ} (hh : 1 ≤ h) :
    shapley (parlGame (2 * h)) 0 = ((h : ℝ) + 1) / (2 * (2 * h + 1)) := by
  rw [exercise_295_4_formula (by omega : 1 ≤ 2 * h), show 2 * h + 1 = (h + 1) + h by ring,
    Finset.sum_range_add]
  have s1 : ∑ j ∈ Finset.range (h + 1),
      (if 2 * j ≤ 2 * h then (j : ℝ) + 1 else ((2 * h : ℕ) : ℝ) + 1 - j) =
        ∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      simp only [show 2 * j ≤ 2 * h by omega, ↓reduceIte]
  have s2 : ∑ x ∈ Finset.range h,
      (if 2 * (h + 1 + x) ≤ 2 * h then ((h + 1 + x : ℕ) : ℝ) + 1
        else ((2 * h : ℕ) : ℝ) + 1 - ((h + 1 + x : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range h, ((h : ℝ) - x) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [show ¬ 2 * (h + 1 + x) ≤ 2 * h by omega, ↓reduceIte]
      push_cast
      ring
  rw [s1, s2, lim_sum_range_succ, lim_sum_range_rev]
  push_cast
  field_simp
  ring

/-- **Exercise 295.4(a)** (O&R, p. 295), odd `t = 2h + 1` (an odd number `n = 2h + 3` of
parties): `φ₀ = (h + 2)/(2(2h + 3)) = (n + 1)/(4n)`. -/
theorem exercise_295_4_odd (h : ℕ) :
    shapley (parlGame (2 * h + 1)) 0 = ((h : ℝ) + 2) / (2 * (2 * h + 3)) := by
  rw [exercise_295_4_formula (by omega : 1 ≤ 2 * h + 1),
    show 2 * h + 1 + 1 = (h + 1) + (h + 1) by ring, Finset.sum_range_add]
  have s1 : ∑ j ∈ Finset.range (h + 1),
      (if 2 * j ≤ 2 * h + 1 then (j : ℝ) + 1 else ((2 * h + 1 : ℕ) : ℝ) + 1 - j) =
        ∑ j ∈ Finset.range (h + 1), ((j : ℝ) + 1) :=
    Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      simp only [show 2 * j ≤ 2 * h + 1 by omega, ↓reduceIte]
  have s2 : ∑ x ∈ Finset.range (h + 1),
      (if 2 * (h + 1 + x) ≤ 2 * h + 1 then ((h + 1 + x : ℕ) : ℝ) + 1
        else ((2 * h + 1 : ℕ) : ℝ) + 1 - ((h + 1 + x : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range (h + 1), (((h + 1 : ℕ) : ℝ) - x) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [show ¬ 2 * (h + 1 + x) ≤ 2 * h + 1 by omega, ↓reduceIte]
      push_cast
      ring
  rw [s1, s2, lim_sum_range_succ, lim_sum_range_rev]
  push_cast
  field_simp
  ring

/-- **Exercise 295.4(a)** (O&R, p. 295), estimate: for every `t ≥ 1`,
`¼ < φ₀ ≤ ¼ + 1/(4(t + 1))`. -/
theorem exercise_295_4_a_bound {t : ℕ} (ht : 1 ≤ t) :
    1 / 4 < shapley (parlGame t) 0 ∧
      shapley (parlGame t) 0 ≤ 1 / 4 + 1 / 4 * (1 / ((t : ℝ) + 1)) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [exercise_295_4_even (by omega : 1 ≤ h)]
    have hR : (0 : ℝ) ≤ h := by positivity
    push_cast
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
  · rw [exercise_295_4_odd h]
    have hR : (0 : ℝ) ≤ h := by positivity
    push_cast
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith

/-- **Exercise 295.4(a)** (O&R, p. 295). As the number of small parties `t = n − 2` tends to
infinity, the Shapley value of the large party `0` tends to `1/4`. -/
theorem exercise_295_4_a :
    Filter.Tendsto (fun t => shapley (parlGame t) 0) Filter.atTop (nhds (1 / 4)) := by
  have hup : Filter.Tendsto (fun t : ℕ => 1 / 4 + 1 / 4 * (1 / ((t : ℝ) + 1))) Filter.atTop
      (nhds (1 / 4)) := by
    have h0 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)).const_add
      (1 / 4)
    rw [mul_zero, add_zero] at h0
    exact h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (exercise_295_4_a_bound ht).1.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    exact (exercise_295_4_a_bound ht).2

/-- The two large parties are interchangeable. -/
theorem parl_shapley_one_eq (t : ℕ) : shapley (parlGame t) 1 = shapley (parlGame t) 0 :=
  shapley_eq_of_interchangeable (parlGame t) ⟨1, Finset.mem_univ _⟩ ⟨0, Finset.mem_univ _⟩
    (wmGame_interchangeable _ _ _ (by rw [(parlWeight_large t).1, (parlWeight_large t).2]))

/-- **Exercise 295.4(a)** (O&R, p. 295), for the other large party `1`. -/
theorem exercise_295_4_a_one :
    Filter.Tendsto (fun t => shapley (parlGame t) 1) Filter.atTop (nhds (1 / 4)) := by
  simpa only [parl_shapley_one_eq] using exercise_295_4_a

/-- The small parties together get `1 − 2φ₀`. -/
theorem parl_sum_small_shapley {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ parlSmall t, shapley (parlGame t) i = 1 - 2 * shapley (parlGame t) 0 := by
  have heff := shapley_efficient (parlGame t)
  have hN : (parlGame t).N = insert 0 (insert 1 (parlSmall t)) := by
    rw [parlSmall, Finset.insert_erase (Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_univ _⟩),
      Finset.insert_erase (Finset.mem_univ _)]
    rfl
  have h01 : (0 : Fin (t + 2)) ∉ insert 1 (parlSmall t) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨zero_ne_one, zero_notMem_parlSmall t⟩
  have hv : (parlGame t).v (parlGame t).N = 1 := by
    rw [parlGame_v_eq_one_iff ht, hN, Finset.sum_insert h01,
      Finset.sum_insert (one_notMem_parlSmall t), parl_sum_small le_rfl, parlSmall_card,
      (parlWeight_large t).1, (parlWeight_large t).2]
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    field_simp
    norm_num
  rw [hv, hN, Finset.sum_insert h01, Finset.sum_insert (one_notMem_parlSmall t),
    parl_shapley_one_eq] at heff
  linarith

/-- **Exercise 295.4(b)** (O&R, p. 295), the merged parliament: if the small parties form one
party, the three parties have `1/3` of the seats each (this is `parlGame 1`), and each gets
Shapley value `1/3`. -/
theorem exercise_295_4_b_merged (i : Fin (1 + 2)) : shapley (parlGame 1) i = 1 / 3 := by
  have h0 : shapley (parlGame 1) 0 = 1 / 3 := by
    have h : shapley (parlGame 1) 0 = (((0 : ℕ) : ℝ) + 2) / (2 * (2 * ((0 : ℕ) : ℝ) + 3)) :=
      exercise_295_4_odd 0
    rw [h]
    norm_num
  have hs := parl_sum_small_shapley (t := 1) le_rfl
  have hsmall : parlSmall 1 = {2} := by decide
  rw [hsmall, Finset.sum_singleton, h0] at hs
  have h1 := parl_shapley_one_eq 1
  rw [h0] at h1
  fin_cases i
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk]
    rw [show (2 : Fin (1 + 2)) = 2 from rfl, hs]
    norm_num

/-- **Exercise 295.4(b)** (O&R, p. 295). With `t ≥ 3` small parties (`n ≥ 5`), merging into one
party is NOT desirable for the small parties according to the Shapley value: their total payoff
`1 − 2φ₀` exceeds the `1/3` the united party would get. -/
theorem exercise_295_4_b {t : ℕ} (ht : 3 ≤ t) :
    shapley (parlGame 1) 2 < ∑ i ∈ parlSmall t, shapley (parlGame t) i := by
  rw [exercise_295_4_b_merged, parl_sum_small_shapley (by omega)]
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [exercise_295_4_even (by omega : 1 ≤ h)]
    have hR : (2 : ℝ) ≤ h := by exact_mod_cast (by omega : 2 ≤ h)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [exercise_295_4_odd h]
    have hR : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- **Exercise 295.4(b)** (O&R, p. 295), the small cases: with `t = 1` or `t = 2` small parties
(`n = 3, 4`) the small parties are indifferent: their total is exactly `1/3`. -/
theorem exercise_295_4_b_small :
    ∑ i ∈ parlSmall 1, shapley (parlGame 1) i = shapley (parlGame 1) 2 ∧
      ∑ i ∈ parlSmall 2, shapley (parlGame 2) i = shapley (parlGame 1) 2 := by
  have h1 : shapley (parlGame 1) 0 = (((0 : ℕ) : ℝ) + 2) / (2 * (2 * ((0 : ℕ) : ℝ) + 3)) :=
    exercise_295_4_odd 0
  have h2 : shapley (parlGame 2) 0 = (((1 : ℕ) : ℝ) + 1) / (2 * (2 * ((1 : ℕ) : ℝ) + 1)) :=
    exercise_295_4_even le_rfl
  rw [exercise_295_4_b_merged, parl_sum_small_shapley le_rfl,
    parl_sum_small_shapley (by norm_num : 1 ≤ 2), h1, h2]
  norm_num

/-- **Exercise 295.4(b)** (O&R, p. 295), limit form: the small parties' total Shapley value tends
to `1 − 2 · ¼ = ½ > ⅓`. -/
theorem exercise_295_4_b_limit :
    Filter.Tendsto (fun t => ∑ i ∈ parlSmall t, shapley (parlGame t) i) Filter.atTop
      (nhds (1 / 2)) := by
  have h : Filter.Tendsto (fun t => 1 - 2 * shapley (parlGame t) 0) Filter.atTop
      (nhds (1 - 2 * (1 / 4))) :=
    (exercise_295_4_a.const_mul 2).const_sub 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  exact (parl_sum_small_shapley ht).symm

end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Random proposers with ejection: the Shapley value as an equilibrium payoff (O&R, p. 296)

**Exercise 296.1** (Hart and Mas-Colell 1996). In each period a set `S` of players is active
(initially `N`); a uniformly random `i ∈ S` proposes an `S`-feasible vector, the other active
players accept or reject in a fixed order; after a rejection, with probability `ρ` the active set
stays `S`, with probability `1 − ρ` the proposer is ejected with payoff `v({i})`; there is no
discounting. The game has chance moves, which the extensive games of projects 05/06 do not have,
so we formalise the exercise through its stationary payoff recursion.

* A proposal family is `x : Finset U → U → U → ℝ`, `x S i = x^{S,i}`; its average
  `x^S = (1/|S|) ∑_{i∈S} x^{S,i}` (`avgProposal`) is the expected payoff at the start of a period
  with active set `S` when every proposal on the path is accepted. The book's conditions are
  `IsHMCFamily`: every `x^{S,i}` is `S`-feasible and `x^{S,i}_j = ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`
  for `j ∈ S ∖ {i}`. Responders' strategies are not specified in the book; we use "accept iff the
  offer is at least the continuation value `ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`" (`rejectValue`), and
  after a rejection the proposer gets `ρ x^S_i + (1 − ρ) v({i})` (`proposerRejectValue`).
* (a) The one-shot deviation conditions of the stationary profile: under (a)'s conditions every
  proposal `x^{S,i}` is accepted (`exercise_296_1_a_accepted`); the acceptance rule is a best
  reply for each responder whatever the later responders do (`exercise_296_1_a_responder`); and
  proposing `x^{S,i}` is optimal for the proposer among all `S`-feasible proposals
  (`exercise_296_1_a_proposer`), which uses exactly the hypothesis
  `v(S) ≥ v(S ∖ {i}) + v({i})` (through `x^{S,i}_i = ρ x^S_i + (1 − ρ)(v(S) − v(S ∖ {i}))`,
  `proposer_payoff_eq`); `v(S) ≥ 0` is not used. The expected payoff is `x^S`
  (`exercise_296_1_a_value`).
* (b) The collection built from the Shapley values of the subgames (`hmcShapleyFamily`) satisfies
  (a)'s conditions and has `x^S = φ(S, v)` for every `S ⊆ N` (`exercise_296_1_b`), through the
  Hart–Mas-Colell recursion `|S| φⱼ(S) = v(S) − v(S ∖ {j}) + ∑_{i ∈ S∖{j}} φⱼ(S ∖ {i})`
  (`shapley_hmc_recursion`, from balanced contributions and efficiency, Proposition 291.3).
* (c) Hence the expected payoff of every player in the stationary profile is `φᵢ(N, v)`
  (`exercise_296_1_c`).
* (d) `x^{S,i}_j − φⱼ(S) = (1 − ρ) cⱼ` with an explicit `cⱼ` (`exercise_296_1_d`), so every
  proposal tends to `φ(S, v)` as `ρ → 1` (`exercise_296_1_d_tendsto`).
* (e) Cited (Hart and Mas-Colell; Krishna and Serrano). We prove the precise step that every
  collection satisfying (a)'s conditions with `ρ < 1` has `x^S = φ(S, v)` for all `S ⊆ N`
  (`exercise_296_1_e_unique`).

Subgame perfection of the stationary profile in a model of the stochastic game itself
(histories, chance moves, history-dependent strategies, expected payoffs) is proved in
`ORShapleyValue.RandomProposerSPE` (`exercise_296_1_a_spe`, `exercise_296_1_c_spe`).
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-- **Exercise 296.1** (O&R, p. 296). The average proposal `x^S = (1/|S|) ∑_{i∈S} x^{S,i}`
(`x^∅ = 0`): the expected payoff at the start of a period with active set `S`, the proposer being
uniformly random, when every proposal on the path is accepted. -/
noncomputable def avgProposal (x : Finset U → U → U → ℝ) (S : Finset U) (j : U) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, x S i j

/-- **Exercise 296.1** (O&R, p. 296). The continuation value of a responder `j` after a rejection
of `i`'s proposal at `S`: `ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`. -/
noncomputable def rejectValue (ρ : ℝ) (x : Finset U → U → U → ℝ) (S : Finset U) (i j : U) : ℝ :=
  ρ * avgProposal x S j + (1 - ρ) * avgProposal x (S.erase i) j

/-- **Exercise 296.1** (O&R, p. 296). The proposer's payoff after a rejection:
`ρ x^S_i + (1 − ρ) v({i})` (ejected with probability `1 − ρ`). -/
noncomputable def proposerRejectValue (G : TUGame U) (ρ : ℝ) (x : Finset U → U → U → ℝ)
    (S : Finset U) (i : U) : ℝ :=
  ρ * avgProposal x S i + (1 - ρ) * G.v {i}

/-- **Exercise 296.1** (O&R, p. 296). The conditions on the proposal collection: each `x^{S,i}`
(`S ⊆ N`, `i ∈ S`) is `S`-feasible, and `x^{S,i}_j = ρ x^S_j + (1 − ρ) x^{S∖{i}}_j` for every
`j ∈ S ∖ {i}`. -/
def IsHMCFamily (G : TUGame U) (ρ : ℝ) (x : Finset U → U → U → ℝ) : Prop :=
  (∀ S ⊆ G.N, ∀ i ∈ S, G.IsSFeasible S (x S i)) ∧
    ∀ S ⊆ G.N, ∀ i ∈ S, ∀ j ∈ S, j ≠ i → x S i j = rejectValue ρ x S i j

/-- **Exercise 296.1** (O&R, p. 296). The outcome for the proposer `i` at `S` of proposing `y`
when the responders use the acceptance rule (accept iff the offer is at least their continuation
value): `yᵢ` if all accept, the rejection payoff otherwise. -/
noncomputable def proposerPayoff (G : TUGame U) (ρ : ℝ) (x : Finset U → U → U → ℝ)
    (S : Finset U) (i : U) (y : U → ℝ) : ℝ :=
  if ∀ j ∈ S.erase i, rejectValue ρ x S i j ≤ y j then y i else proposerRejectValue G ρ x S i

/-- **Exercise 296.1** (O&R, p. 296). A responder's payoff when she accepts (`a = true`) or rejects
an offer `yⱼ`, given whether all later responders accept (`rest`): `yⱼ` if all accept, otherwise
the continuation value `c` (the same after any rejection). -/
def responderPayoff (c yj : ℝ) (a rest : Bool) : ℝ :=
  if a && rest then yj else c

/-- An average of `S`-feasible vectors is `S`-feasible: `∑_{j∈S} x^S_j = v(S)` (also for
`S = ∅`). -/
theorem sum_avgProposal {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hx : IsHMCFamily G ρ x) {S : Finset U} (hS : S ⊆ G.N) :
    ∑ j ∈ S, avgProposal x S j = G.v S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [G.v_empty]
  · have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
    simp only [avgProposal]
    rw [← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun i hi => hx.1 S hS i hi, Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- The proposer's own share: `x^{S,i}_i = ρ x^S_i + (1 − ρ)(v(S) − v(S ∖ {i}))` under (a)'s
conditions. -/
theorem proposer_payoff_eq {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hx : IsHMCFamily G ρ x) {S : Finset U} (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    x S i i = ρ * avgProposal x S i + (1 - ρ) * (G.v S - G.v (S.erase i)) := by
  have hf : ∑ j ∈ S, x S i j = G.v S := hx.1 S hS i hi
  rw [← Finset.add_sum_erase S _ hi] at hf
  have hr : ∑ j ∈ S.erase i, x S i j = ∑ j ∈ S.erase i, rejectValue ρ x S i j :=
    Finset.sum_congr rfl fun j hj =>
      hx.2 S hS i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  have h1 := sum_avgProposal hx hS
  rw [← Finset.add_sum_erase S _ hi] at h1
  have h2 := sum_avgProposal hx ((Finset.erase_subset i S).trans hS)
  simp only [rejectValue] at hr
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2] at hr
  have : ∑ j ∈ S.erase i, avgProposal x S j = G.v S - avgProposal x S i := by linarith
  rw [this] at hr
  linarith

/-- **Exercise 296.1(a)** (O&R, p. 296). Under (a)'s conditions every responder accepts the
proposal `x^{S,i}`: her offer equals her continuation value. -/
theorem exercise_296_1_a_accepted {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hx : IsHMCFamily G ρ x) {S : Finset U} (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    ∀ j ∈ S.erase i, rejectValue ρ x S i j ≤ x S i j := fun j hj =>
  (hx.2 S hS i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)).ge

/-- **Exercise 296.1(a)** (O&R, p. 296), responders. Accepting iff the offer is at least the
continuation value `c` is a best reply, whatever the later responders do (one-shot deviation
check for responders). -/
theorem exercise_296_1_a_responder (c yj : ℝ) (a rest : Bool) :
    responderPayoff c yj a rest ≤ responderPayoff c yj (decide (c ≤ yj)) rest := by
  unfold responderPayoff
  by_cases h : c ≤ yj
  · cases a <;> cases rest <;> simp [h]
  · have h' : yj ≤ c := le_of_lt (not_le.1 h)
    cases a <;> cases rest <;> simp [h, h']

/-- **Exercise 296.1(a)** (O&R, p. 296), proposers. Under (a)'s conditions, with `ρ ≤ 1` and the
book's hypothesis `v(S ∪ {i}) ≥ v(S) + v({i})`, proposing `x^{S,i}` gives the proposer
`x^{S,i}_i`, and no `S`-feasible proposal gives more (one-shot deviation check for proposers). -/
theorem exercise_296_1_a_proposer {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ : ρ ≤ 1) (hx : IsHMCFamily G ρ x) {S : Finset U} (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    proposerPayoff G ρ x S i (x S i) = x S i i ∧
      ∀ y : U → ℝ, G.IsSFeasible S y → proposerPayoff G ρ x S i y ≤ x S i i := by
  have hxi := proposer_payoff_eq hx hS hi
  have hacc0 := exercise_296_1_a_accepted hx hS hi
  refine ⟨?_, fun y hy => ?_⟩
  · unfold proposerPayoff
    split_ifs
    rfl
  unfold proposerPayoff
  split_ifs with hacc
  · have hf : ∑ j ∈ S, y j = G.v S := hy
    rw [← Finset.add_sum_erase S _ hi] at hf
    have hfx : ∑ j ∈ S, x S i j = G.v S := hx.1 S hS i hi
    rw [← Finset.add_sum_erase S _ hi] at hfx
    have hle : ∑ j ∈ S.erase i, x S i j ≤ ∑ j ∈ S.erase i, y j :=
      Finset.sum_le_sum fun j hj => by
        rw [hx.2 S hS i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)]
        exact hacc j hj
    linarith
  · have hsub := hsup (S.erase i) ((Finset.erase_subset i S).trans hS) i (hS hi)
      (Finset.notMem_erase i S)
    rw [Finset.insert_erase hi] at hsub
    have : (1 - ρ) * G.v {i} ≤ (1 - ρ) * (G.v S - G.v (S.erase i)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hxi, proposerRejectValue]
    linarith

omit [DecidableEq U] in
/-- **Exercise 296.1(a)** (O&R, p. 296), the value of the stationary profile: when every proposal
`x^{S,i}` is accepted, the expected payoff of `j` at the start of a period with active set `S`
(proposer uniform on `S`) is `x^S_j`. -/
theorem exercise_296_1_a_value (x : Finset U → U → U → ℝ) (S : Finset U) (j : U) :
    ∑ i ∈ S, (1 / (S.card : ℝ)) * x S i j = avgProposal x S j := by
  rw [avgProposal, Finset.mul_sum]

/-! ### Part (b): the Shapley collection -/

/-- The Hart–Mas-Colell recursion, from balanced contributions and efficiency (Proposition
291.3): `|S| φⱼ(S) = v(S) − v(S ∖ {j}) + ∑_{i ∈ S∖{j}} φⱼ(S ∖ {i})` for `j ∈ S`. -/
theorem shapley_hmc_recursion (G : TUGame U) {S : Finset U} {j : U} (hj : j ∈ S) :
    (S.card : ℝ) * shapley (subgame G S) j =
      G.v S - G.v (S.erase j) + ∑ i ∈ S.erase j, shapley (subgame G (S.erase i)) j := by
  have hbc : ∀ i ∈ S.erase j,
      shapley (subgame G S) j - shapley (subgame G (S.erase i)) j =
        shapley (subgame G S) i - shapley (subgame G (S.erase j)) i := fun i hi =>
    (proposition_291_3_shapley (subgame G S) i (Finset.mem_of_mem_erase hi) j hj).symm
  have hsum := Finset.sum_congr rfl hbc
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem hj, nsmul_eq_mul] at hsum
  have he1 := shapley_efficient (subgame G S)
  have he2 := shapley_efficient (subgame G (S.erase j))
  rw [subgame_N, subgame_v] at he1 he2
  rw [← Finset.add_sum_erase S _ hj] at he1
  rw [Nat.cast_sub (Finset.card_pos.2 ⟨j, hj⟩), Nat.cast_one] at hsum
  linarith

/-- **Exercise 296.1(b)** (O&R, p. 296). The proposal collection built from the Shapley values
of the subgames: `x^{S,i}_j = ρ φⱼ(S) + (1 − ρ) φⱼ(S ∖ {i})` for `j ≠ i`, and the proposer takes
the rest of `v(S)`. -/
noncomputable def hmcShapleyFamily (G : TUGame U) (ρ : ℝ) (S : Finset U) (i j : U) : ℝ :=
  if j = i then
    G.v S - ∑ k ∈ S.erase i,
      (ρ * shapley (subgame G S) k + (1 - ρ) * shapley (subgame G (S.erase i)) k)
  else ρ * shapley (subgame G S) j + (1 - ρ) * shapley (subgame G (S.erase i)) j

/-- `∑_{k ∈ S∖{j}} φ_k(S) = v(S) − φⱼ(S)`. -/
theorem shapley_sum_erase (G : TUGame U) {S : Finset U} {j : U} (hj : j ∈ S) :
    ∑ k ∈ S.erase j, shapley (subgame G S) k = G.v S - shapley (subgame G S) j := by
  have he := shapley_efficient (subgame G S)
  rw [subgame_N, subgame_v, ← Finset.add_sum_erase S _ hj] at he
  linarith

/-- The proposer's own share in the Shapley collection:
`x^{S,j}_j = ρ φⱼ(S) + (1 − ρ)(v(S) − v(S ∖ {j}))`. -/
theorem hmcShapleyFamily_self (G : TUGame U) (ρ : ℝ) {S : Finset U} {j : U} (hj : j ∈ S) :
    hmcShapleyFamily G ρ S j j =
      ρ * shapley (subgame G S) j + (1 - ρ) * (G.v S - G.v (S.erase j)) := by
  have he2 := shapley_efficient (subgame G (S.erase j))
  rw [subgame_N, subgame_v] at he2
  simp only [hmcShapleyFamily, ↓reduceIte]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, shapley_sum_erase G hj, he2]
  ring

/-- **Exercise 296.1(b)** (O&R, p. 296), the averages: `x^S = φ(S, v)` on `S`. -/
theorem avgProposal_hmcShapleyFamily (G : TUGame U) (ρ : ℝ) {S : Finset U} {j : U} (hj : j ∈ S) :
    avgProposal (hmcShapleyFamily G ρ) S j = shapley (subgame G S) j := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨j, hj⟩).ne'
  have hrec := shapley_hmc_recursion G hj
  have hoth : ∑ i ∈ S.erase j, hmcShapleyFamily G ρ S i j =
      ∑ i ∈ S.erase j, (ρ * shapley (subgame G S) j +
        (1 - ρ) * shapley (subgame G (S.erase i)) j) :=
    Finset.sum_congr rfl fun i hi => by
      simp only [hmcShapleyFamily, (Finset.ne_of_mem_erase hi).symm, ↓reduceIte]
  rw [avgProposal, ← Finset.add_sum_erase S _ hj, hmcShapleyFamily_self G ρ hj, hoth,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_sub (Finset.card_pos.2 ⟨j, hj⟩), Nat.cast_one]
  field_simp
  linear_combination (ρ - 1) * hrec

/-- **Exercise 296.1(b)** (O&R, p. 296). The Shapley collection satisfies the conditions of (a),
and `x^S = φ(S, v)` for every coalition `S ⊆ N`. -/
theorem exercise_296_1_b (G : TUGame U) (ρ : ℝ) :
    IsHMCFamily G ρ (hmcShapleyFamily G ρ) ∧
      ∀ S ⊆ G.N, ∀ j ∈ S, avgProposal (hmcShapleyFamily G ρ) S j = shapley (subgame G S) j := by
  refine ⟨⟨fun S _ i hi => ?_, fun S _ i hi j hj hji => ?_⟩,
    fun S _ j hj => avgProposal_hmcShapleyFamily G ρ hj⟩
  · change ∑ j ∈ S, hmcShapleyFamily G ρ S i j = G.v S
    rw [← Finset.add_sum_erase S _ hi]
    have h : ∑ j ∈ S.erase i, hmcShapleyFamily G ρ S i j = ∑ k ∈ S.erase i,
        (ρ * shapley (subgame G S) k + (1 - ρ) * shapley (subgame G (S.erase i)) k) :=
      Finset.sum_congr rfl fun k hk => by
        simp only [hmcShapleyFamily, Finset.ne_of_mem_erase hk, ↓reduceIte]
    rw [h]
    simp only [hmcShapleyFamily, ↓reduceIte]
    ring
  · simp only [hmcShapleyFamily, hji, ↓reduceIte, rejectValue]
    rw [avgProposal_hmcShapleyFamily G ρ hj,
      avgProposal_hmcShapleyFamily G ρ (Finset.mem_erase.2 ⟨hji, hj⟩)]

/-- **Exercise 296.1(c)** (O&R, p. 296). With the Shapley collection, the stationary profile has
the one-shot deviation properties of (a) and the expected payoff of every player `i ∈ N` at the
start of the game is his Shapley value `φᵢ(N, v)`. -/
theorem exercise_296_1_c (G : TUGame U) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S)) :
    (∀ S ⊆ G.N, ∀ i ∈ S,
      proposerPayoff G ρ (hmcShapleyFamily G ρ) S i (hmcShapleyFamily G ρ S i) =
          hmcShapleyFamily G ρ S i i ∧
        ∀ y : U → ℝ, G.IsSFeasible S y →
          proposerPayoff G ρ (hmcShapleyFamily G ρ) S i y ≤ hmcShapleyFamily G ρ S i i) ∧
      ∀ j ∈ G.N, avgProposal (hmcShapleyFamily G ρ) G.N j = shapley G j := by
  refine ⟨fun S hS i hi =>
    exercise_296_1_a_proposer hsup hρ (exercise_296_1_b G ρ).1 hS hi, fun j hj => ?_⟩
  rw [avgProposal_hmcShapleyFamily G ρ hj, subgame_self]

/-- **Exercise 296.1(d)** (O&R, p. 296). The distance of a proposal from the Shapley value of the
subgame is proportional to `1 − ρ`: `x^{S,i}_j − φⱼ(S) = (1 − ρ) cⱼ` with
`cᵢ = v(S) − v(S ∖ {i}) − φᵢ(S)` and `cⱼ = φⱼ(S ∖ {i}) − φⱼ(S)` for `j ≠ i`. -/
theorem exercise_296_1_d (G : TUGame U) (ρ : ℝ) {S : Finset U} {i j : U} (hi : i ∈ S) :
    hmcShapleyFamily G ρ S i j - shapley (subgame G S) j = (1 - ρ) *
      (if j = i then G.v S - G.v (S.erase i) - shapley (subgame G S) i
        else shapley (subgame G (S.erase i)) j - shapley (subgame G S) j) := by
  by_cases h : j = i
  · subst h
    rw [hmcShapleyFamily_self G ρ hi]
    simp only [↓reduceIte]
    ring
  · simp only [hmcShapleyFamily, h, ↓reduceIte]
    ring

/-- **Exercise 296.1(d)** (O&R, p. 296). As `ρ → 1` every proposal `x^{S,i}` of the Shapley
collection tends to the Shapley value `φ(S, v)` of the subgame. -/
theorem exercise_296_1_d_tendsto (G : TUGame U) {S : Finset U} {i : U} (hi : i ∈ S) (j : U) :
    Filter.Tendsto (fun ρ => hmcShapleyFamily G ρ S i j) (nhds 1)
      (nhds (shapley (subgame G S) j)) := by
  set c : ℝ := if j = i then G.v S - G.v (S.erase i) - shapley (subgame G S) i
    else shapley (subgame G (S.erase i)) j - shapley (subgame G S) j
  have hf : (fun ρ => hmcShapleyFamily G ρ S i j) =
      fun ρ => shapley (subgame G S) j + (1 - ρ) * c := by
    funext ρ
    have := exercise_296_1_d G ρ (j := j) hi
    linarith
  rw [hf]
  have h : Filter.Tendsto (fun ρ : ℝ => shapley (subgame G S) j + (1 - ρ) * c) (nhds 1)
      (nhds (shapley (subgame G S) j + (1 - 1) * c)) :=
    ((tendsto_const_nhds.sub Filter.tendsto_id).mul tendsto_const_nhds).const_add _
  simpa using h

/-- **Exercise 296.1(e)** (O&R, p. 296), the precise step behind Hart and Mas-Colell's result:
if `ρ < 1`, EVERY proposal collection satisfying the conditions of (a) has `x^S = φ(S, v)` for
every `S ⊆ N` (by induction on `|S|`, through the Hart–Mas-Colell recursion). -/
theorem exercise_296_1_e_unique {G : TUGame U} {ρ : ℝ} (hρ : ρ < 1)
    {x : Finset U → U → U → ℝ} (hx : IsHMCFamily G ρ x) :
    ∀ S ⊆ G.N, ∀ j ∈ S, avgProposal x S j = shapley (subgame G S) j := by
  have key : ∀ n : ℕ, ∀ S : Finset U, S.card = n → S ⊆ G.N → ∀ j ∈ S,
      avgProposal x S j = shapley (subgame G S) j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn hS j hj
      have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨j, hj⟩).ne'
      have hIH : ∀ i ∈ S.erase j, avgProposal x (S.erase i) j =
          shapley (subgame G (S.erase i)) j := fun i hi =>
        ih _ (hSn ▸ Finset.card_erase_lt_of_mem (Finset.mem_of_mem_erase hi)) _ rfl
          ((Finset.erase_subset i S).trans hS) j
          (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hi).symm, hj⟩)
      have hjj := proposer_payoff_eq hx hS hj
      have hoth : ∑ i ∈ S.erase j, x S i j = ∑ i ∈ S.erase j,
          (ρ * avgProposal x S j + (1 - ρ) * shapley (subgame G (S.erase i)) j) :=
        Finset.sum_congr rfl fun i hi => by
          rw [hx.2 S hS i (Finset.mem_of_mem_erase hi) j hj (Finset.ne_of_mem_erase hi).symm,
            rejectValue, hIH i hi]
      have hsum : (S.card : ℝ) * avgProposal x S j = ∑ i ∈ S, x S i j := by
        rw [avgProposal]
        field_simp
      rw [← Finset.add_sum_erase S _ hj, hjj, hoth, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem hj, nsmul_eq_mul, ← Finset.mul_sum,
        Nat.cast_sub (Finset.card_pos.2 ⟨j, hj⟩), Nat.cast_one] at hsum
      have hrec := shapley_hmc_recursion G hj
      have h1 : (1 - ρ) * ((S.card : ℝ) * avgProposal x S j) =
          (1 - ρ) * ((S.card : ℝ) * shapley (subgame G S) j) := by
        linear_combination hsum - (1 - ρ) * hrec
      have h2 := mul_left_cancel₀ (by linarith : (1 - ρ) ≠ 0) h1
      exact mul_left_cancel₀ hc h2
  exact fun S hS j hj => key S.card S rfl hS j hj

end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The random-proposer game with ejection as a stochastic extensive game (O&R, p. 296)

**Exercise 296.1(a), (c)**: subgame perfection of the stationary profile in a model of the game
itself, with chance moves.

* **Histories.** A period is recorded as an `RPEvent`: the active set `S`, the proposer `i` (a
  chance move, uniform on `S`), the proposal `y`, the answers of all players and the chance move
  after a rejection (`stay = true`: the active set stays `S`, probability `ρ`; `stay = false`:
  `i` is ejected with payoff `v({i})`, probability `1 − ρ`). A history is the list of past
  periods (latest first).
* **Strategies** (`RPStrategy`) are pure and depend on the whole history: a player proposes
  `propose h S` when he is the proposer at active set `S` after history `h`, and answers
  `respond h S i y` to the proposal `y` of `i`. (Within a period the answer does not depend on
  the earlier answers of that period: the outcome only depends on whether all accept, and against
  the stationary profile the earlier answers are a function of `(h, S, i, y)`.)
* **Expected payoffs.** `rpPay σ F T h S k` is player `k`'s expected payoff over the next `T`
  periods from the start of a period with active set `S` after history `h`, a play still running
  after `T` periods being assigned `F h' S' k` (chance moves averaged with their probabilities:
  `1/|S|` per proposer, `ρ` and `1 − ρ` after a rejection). There is no discounting.
* **The stationary profile** (`rpStationary`): `i` proposes `x^{S,i}`, `j` accepts iff the offer
  is at least `ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`.

Results, for a collection `x` meeting (a)'s conditions, `0 ≤ ρ ≤ 1` and
`v(S ∪ {i}) ≥ v(S) + v({i})`:

* every node: at a proposer's node and at a responder's node (any proposal, on or off the path),
  no deviation over finitely many periods (arbitrary history-dependent strategies, then the
  stationary continuation) gains (`rp_proposer_node`, `rp_responder_node`); from the start of
  every period after every history, `rpPay` of any deviation with the stationary continuation
  `x^S` after `T` periods is at most `x^S_k` (`rp_deviation_le`);
* infinite deviations (`ρ < 1`): play is cut off with probability at most `rpTail ρ (|S|−1) T`,
  which tends to `0` (`rpTail_tendsto`), so for any fallback bounded above the expected payoff of
  any deviation over `T` periods is eventually at most `x^S_k + ε` (`rp_deviation_eventually`,
  and `rp_deviation_eventually_zero` with fallback `0`): no strategy, whatever its dependence on
  the history, gains in the limit (`exercise_296_1_a_spe`);
* on the path every proposal is accepted at once, the expected payoff is `x^S` for every horizon
  `T ≥ 1` (`rpPay_stationary`), and with the Shapley collection of (b) it is `φₖ(N, v)`
  (`exercise_296_1_c_spe`);
* the hypotheses: `v(S) ≥ 0` is never used; superadditivity at `(S, i)` is necessary for the
  stationary profile (with `ρ < 1`, if `v(S) < v(S∖{i}) + v({i})` then proposing a vector that is
  rejected gives the proposer more than `x^{S,i}_i`: `exercise_296_1_a_needs_superadditive`).

What is not formalised: the probability measure on infinite plays (the expected payoff of an
infinite play is taken as the limit of the `T`-period expected payoffs, which is what the
eventual bound controls), mixed or behaviour strategies (O&R's subgame perfect equilibrium in
extensive games with chance moves, §6.3.1, uses pure strategies), and part (e) (that every
stationary SPE has payoffs `φ`), for which only `exercise_296_1_e_unique` is proved.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-- **Exercise 296.1** (O&R, p. 296). The record of one period of the random-proposer game:
the active set, the proposer, the proposal, everybody's answer, and the chance move after a
rejection (`stay`: the active set stays, otherwise the proposer is ejected). -/
structure RPEvent (U : Type u) where
  /-- The active set `S` of the period. -/
  active : Finset U
  /-- The proposer, chosen by chance uniformly from `S`. -/
  proposer : U
  /-- The proposal. -/
  offer : U → ℝ
  /-- The answers (`true` = accept). -/
  answers : U → Bool
  /-- After a rejection: `true` if the active set stays, `false` if the proposer is ejected. -/
  stay : Bool

/-- **Exercise 296.1** (O&R, p. 296). A pure strategy in the random-proposer game: the proposal
at active set `S` after history `h` (latest period first), and the answer to `i`'s proposal `y`
at `S` after `h`. -/
structure RPStrategy (U : Type u) where
  /-- The proposal made when proposing at active set `S` after history `h`. -/
  propose : List (RPEvent U) → Finset U → U → ℝ
  /-- The answer to the proposal `y` of `i` at active set `S` after history `h`. -/
  respond : List (RPEvent U) → Finset U → U → (U → ℝ) → Bool

/-- **Exercise 296.1** (O&R, p. 296). Player `k`'s payoff at the node where `i` has proposed `y`
at active set `S` after history `h`, when the players answer by `σ` and `W` gives `k`'s expected
payoff from the start of the next period: `yₖ` if all other active players accept; after a
rejection `W` at `S` with probability `ρ`, and with probability `1 − ρ` the proposer is ejected
(payoff `v({k})` if `k` is the proposer, `W` at `S ∖ {i}` otherwise). -/
noncomputable def rpOutcome (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (W : List (RPEvent U) → Finset U → U → ℝ) (h : List (RPEvent U)) (S : Finset U)
    (i : U) (y : U → ℝ) (k : U) : ℝ :=
  if ∀ j ∈ S.erase i, (σ j).respond h S i y = true then y k
  else ρ * W (⟨S, i, y, fun j => (σ j).respond h S i y, true⟩ :: h) S k +
    (1 - ρ) * (if i = k then G.v {k}
      else W (⟨S, i, y, fun j => (σ j).respond h S i y, false⟩ :: h) (S.erase i) k)

/-- **Exercise 296.1** (O&R, p. 296). Player `k`'s expected payoff over the next `T` periods
from the start of a period with active set `S` after history `h`, under the profile `σ`; a play
still running after `T` periods gets `F`. The proposer is uniform on `S`. -/
noncomputable def rpPay (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (F : List (RPEvent U) → Finset U → U → ℝ) :
    ℕ → List (RPEvent U) → Finset U → U → ℝ
  | 0, h, S, k => F h S k
  | T + 1, h, S, k => (1 / (S.card : ℝ)) *
      ∑ i ∈ S, rpOutcome G ρ σ (rpPay G ρ σ F T) h S i ((σ i).propose h S) k

/-- **Exercise 296.1** (O&R, p. 296). The stationary profile of (a): player `j` proposes
`x^{S,j}` at `S` and accepts `i`'s proposal `y` iff `yⱼ ≥ ρ x^S_j + (1 − ρ) x^{S∖{i}}_j`,
whatever the history. -/
noncomputable def rpStationary (ρ : ℝ) (x : Finset U → U → U → ℝ) (j : U) : RPStrategy U where
  propose := fun _ S => x S j
  respond := fun _ S i y => decide (rejectValue ρ x S i j ≤ y j)

/-- The stationary continuation value `x^S_k` as a fallback (independent of the history). -/
noncomputable def rpStatValue (x : Finset U → U → U → ℝ) :
    List (RPEvent U) → Finset U → U → ℝ :=
  fun _ S k => avgProposal x S k

/-- **Exercise 296.1(a)** (O&R, p. 296), the proposer's node. If `k` proposes any `S`-feasible
`y` while the others follow the stationary profile and `k`'s continuation payoff is at most
`x^{S'}_k` at every later period start, then `k` gets at most `x^{S,k}_k`, his payoff from
proposing `x^{S,k}` (which is accepted). -/
theorem rp_proposer_node {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    {W : List (RPEvent U) → Finset U → U → ℝ} {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S)
    (hW : ∀ h', W h' S k ≤ avgProposal x S k) (h : List (RPEvent U)) {y : U → ℝ}
    (hy : G.IsSFeasible S y) :
    rpOutcome G ρ (Function.update (rpStationary ρ x) k τ) W h S k y k ≤ x S k k ∧
      rpOutcome G ρ (rpStationary ρ x) W h S k (x S k) k = x S k k := by
  have hacc0 := exercise_296_1_a_accepted hx hS hk
  have hprop := (exercise_296_1_a_proposer hsup hρ1 hx hS hk).2 y hy
  have hresp : ∀ j ∈ S.erase k, (Function.update (rpStationary ρ x) k τ j).respond h S k y =
      decide (rejectValue ρ x S k j ≤ y j) := fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rfl
  refine ⟨?_, ?_⟩
  · unfold rpOutcome
    split_ifs with hacc hkk
    · have hall : ∀ j ∈ S.erase k, rejectValue ρ x S k j ≤ y j := fun j hj => by
        have := hacc j hj
        rw [hresp j hj] at this
        exact of_decide_eq_true this
      unfold proposerPayoff at hprop
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hall)] at hprop
    · have hnot : ¬ ∀ j ∈ S.erase k, rejectValue ρ x S k j ≤ y j := fun hall =>
        hacc fun j hj => by rw [hresp j hj]; exact decide_eq_true (hall j hj)
      unfold proposerPayoff at hprop
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), proposerRejectValue] at hprop
      have h1 := mul_le_mul_of_nonneg_left
        (hW (⟨S, k, y, fun j => (Function.update (rpStationary ρ x) k τ j).respond h S k y,
          true⟩ :: h)) hρ0
      linarith
    · exact absurd rfl hkk
  · unfold rpOutcome
    have hall : ∀ j ∈ S.erase k, (rpStationary ρ x j).respond h S k (x S k) = true :=
      fun j hj => decide_eq_true (hacc0 j hj)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]

/-- **Exercise 296.1(a)** (O&R, p. 296), a responder's node. After ANY proposal `y` of `i ≠ k`
at `S` (on or off the path), if `k` answers by `τ` while the others follow the stationary
profile, and `k`'s continuation payoff is at most `x^{S'}_k` at every later period start, then
`k` gets at most what the stationary profile gives him at that node. -/
theorem rp_responder_node {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {k : U} (τ : RPStrategy U)
    {W : List (RPEvent U) → Finset U → U → ℝ} {S : Finset U} {i : U} (hik : i ≠ k)
    (hW : ∀ h', W h' S k ≤ avgProposal x S k)
    (hW' : ∀ h', W h' (S.erase i) k ≤ avgProposal x (S.erase i) k)
    (h : List (RPEvent U)) (y : U → ℝ) (hk : k ∈ S) :
    rpOutcome G ρ (Function.update (rpStationary ρ x) k τ) W h S i y k ≤
      rpOutcome G ρ (rpStationary ρ x) (rpStatValue x) h S i y k := by
  have hkS : k ∈ S.erase i := Finset.mem_erase.2 ⟨hik.symm, hk⟩
  have hoth : ∀ j ∈ S.erase i, j ≠ k →
      (Function.update (rpStationary ρ x) k τ j).respond h S i y =
        (rpStationary ρ x j).respond h S i y := fun j _ hjk => by
    rw [Function.update_of_ne hjk]
  set A := fun j => (Function.update (rpStationary ρ x) k τ j).respond h S i y
  have hrej : ρ * W (⟨S, i, y, A, true⟩ :: h) S k + (1 - ρ) * W (⟨S, i, y, A, false⟩ :: h)
      (S.erase i) k ≤ rejectValue ρ x S i k := by
    have h1 := mul_le_mul_of_nonneg_left (hW (⟨S, i, y, A, true⟩ :: h)) hρ0
    have h2 := mul_le_mul_of_nonneg_left (hW' (⟨S, i, y, A, false⟩ :: h))
      (by linarith : (0 : ℝ) ≤ 1 - ρ)
    rw [rejectValue]
    linarith
  have hstat : rpOutcome G ρ (rpStationary ρ x) (rpStatValue x) h S i y k =
      if ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true then y k
      else rejectValue ρ x S i k := by
    unfold rpOutcome
    simp only [hik, ↓reduceIte, rpStatValue, rejectValue]
  rw [hstat]
  unfold rpOutcome
  simp only [hik, ↓reduceIte]
  by_cases hothers : ∀ j ∈ S.erase i, j ≠ k → (rpStationary ρ x j).respond h S i y = true
  · by_cases hkacc : rejectValue ρ x S i k ≤ y k
    · have hall : ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          exact decide_eq_true hkacc
        · exact hothers j hj hjk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      split_ifs
      · exact le_rfl
      · linarith
    · have hnot : ¬ ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true :=
        fun hall => hkacc (of_decide_eq_true (hall k hkS))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      split_ifs
      · linarith
      · exact hrej
  · have hnot : ¬ ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i y = true :=
      fun hall => hothers fun j hj _ => hall j hj
    have hnot' : ¬ ∀ j ∈ S.erase i, A j = true := by
      intro hall
      apply hothers
      intro j hj hjk
      rw [← hoth j hj hjk]
      exact hall j hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot')]
    exact hrej

/-- **Exercise 296.1(a)** (O&R, p. 296), deviations over finitely many periods. From the start of
every period, after every history, at every active set `S ⊆ N` containing `k`: if `k` follows an
arbitrary (history-dependent) strategy `τ` with `S`-feasible proposals for `T` periods and the
stationary continuation value applies afterwards, while the others follow the stationary
profile, his expected payoff is at most `x^S_k`. -/
theorem rp_deviation_le {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S)) (T : ℕ) :
    ∀ h S, S ⊆ G.N → k ∈ S →
      rpPay G ρ (Function.update (rpStationary ρ x) k τ) (rpStatValue x) T h S k ≤
        avgProposal x S k := by
  induction T with
  | zero => intro h S _ _; exact le_rfl
  | succ T ih =>
    intro h S hS hk
    have hterm : ∀ i ∈ S, rpOutcome G ρ (Function.update (rpStationary ρ x) k τ)
        (rpPay G ρ (Function.update (rpStationary ρ x) k τ) (rpStatValue x) T) h S i
        ((Function.update (rpStationary ρ x) k τ i).propose h S) k ≤ x S i k := by
      intro i hi
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        exact (rp_proposer_node hsup hρ0 hρ1 hx τ hS hi (fun h' => ih h' S hS hi) h
          (hτ h S hS hi)).1
      · rw [Function.update_of_ne hik]
        have hle := rp_responder_node (G := G) hρ0 hρ1 τ hik (fun h' => ih h' S hS hk)
          (fun h' => ih h' (S.erase i) ((Finset.erase_subset i S).trans hS)
            (Finset.mem_erase.2 ⟨Ne.symm hik, hk⟩)) h (x S i) hk
        have hacc := exercise_296_1_a_accepted hx hS hi
        have hall : ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i (x S i) = true :=
          fun j hj => decide_eq_true (hacc j hj)
        have hst : rpOutcome G ρ (rpStationary ρ x) (rpStatValue x) h S i (x S i) k =
            x S i k := by
          unfold rpOutcome
          rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        rw [hst] at hle
        exact hle
    have hnn : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
    simp only [rpPay]
    rw [avgProposal]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hnn

/-- **Exercise 296.1(a)** (O&R, p. 296), the path of the stationary profile: every proposal is
accepted in the first period, so for every horizon `T ≥ 1`, history and fallback the expected
payoff of `k ∈ S` from a period start with active set `S ⊆ N` is `x^S_k`. -/
theorem rpPay_stationary {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hx : IsHMCFamily G ρ x) (F : List (RPEvent U) → Finset U → U → ℝ) (T : ℕ)
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (k : U) :
    rpPay G ρ (rpStationary ρ x) F (T + 1) h S k = avgProposal x S k := by
  simp only [rpPay, avgProposal]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hacc := exercise_296_1_a_accepted hx hS hi
  have hall : ∀ j ∈ S.erase i, (rpStationary ρ x j).respond h S i (x S i) = true :=
    fun j hj => decide_eq_true (hacc j hj)
  unfold rpOutcome
  exact ite_eq_left_of_eq_true _ _ (eq_true hall)

/-! ### Plays that do not end: the cut-off probability -/

/-- **Exercise 296.1** (O&R, p. 296). A bound on the probability that a play from a period start
with `n + 1` active players is still running after `T` periods: `1` for `T = 0`; `0` after one
period with a single active player (his proposal needs no acceptance); otherwise a rejection
keeps the active set with probability `ρ` and ejects someone with probability `1 − ρ`. -/
noncomputable def rpTail (ρ : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, T + 1 => ρ * rpTail ρ (n + 1) T + (1 - ρ) * rpTail ρ n T

omit [DecidableEq U] in
/-- `0 ≤ rpTail ρ n T ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem rpTail_mem {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ T n, 0 ≤ rpTail ρ n T ∧ rpTail ρ n T ≤ 1 := by
  intro T
  induction T with
  | zero => intro n; cases n <;> simp [rpTail]
  | succ T ih =>
    intro n
    cases n with
    | zero => simp [rpTail]
    | succ n =>
      simp only [rpTail]
      obtain ⟨a0, a1⟩ := ih (n + 1)
      obtain ⟨b0, b1⟩ := ih n
      have h1 : 0 ≤ 1 - ρ := by linarith
      constructor
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_left a1 hρ0, mul_le_mul_of_nonneg_left b1 h1]

omit [DecidableEq U] in
/-- **Exercise 296.1** (O&R, p. 296). For `0 ≤ ρ < 1` the cut-off bound tends to `0`: play ends
with probability one. -/
theorem rpTail_tendsto {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    Filter.Tendsto (rpTail ρ n) Filter.atTop (nhds 0) := by
  induction n with
  | zero =>
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1, fun T hT => ?_⟩
    obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [add_comm]
    simp [rpTail, hε]
  | succ n ih =>
    rw [Metric.tendsto_atTop] at ih ⊢
    intro ε hε
    obtain ⟨T0, hT0⟩ := ih (ε / 2) (by linarith)
    obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 2) hρ1
    have hmem := rpTail_mem hρ0 hρ1.le
    have hstep : ∀ m, rpTail ρ (n + 1) (T0 + m) ≤ ρ ^ m + ε / 2 := by
      intro m
      induction m with
      | zero =>
        have := (hmem T0 (n + 1)).2
        simp only [add_zero, pow_zero]
        linarith
      | succ m ihm =>
        have he : rpTail ρ n (T0 + m) ≤ ε / 2 := by
          have := hT0 (T0 + m) (Nat.le_add_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmem _ _).1] at this
          exact this.le
        rw [← add_assoc]
        simp only [rpTail]
        have h1 : 0 ≤ 1 - ρ := by linarith
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left ihm hρ0, mul_le_mul_of_nonneg_left he h1]
    refine ⟨T0 + m0, fun T hT => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmem _ _).1, add_assoc]
    have hpow : ρ ^ (m0 + m) ≤ ρ ^ m0 := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right _ _)
    linarith [hstep (m0 + m)]

/-- **Exercise 296.1** (O&R, p. 296). Changing the payoff of unfinished plays: if `F ≤ F' + M`
(`M ≥ 0`) at every period start with `S ⊆ N` and `k ∈ S`, then for any profile `σ` the
`T`-period payoffs satisfy `rpPay F ≤ rpPay F' + M · rpTail ρ (|S| − 1) T` (a play is cut off
with probability at most `rpTail`). -/
theorem rpPay_le_of_fallback {G : TUGame U} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (σ : U → RPStrategy U) {F F' : List (RPEvent U) → Finset U → U → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {k : U} (hF : ∀ h S, S ⊆ G.N → k ∈ S → F h S k ≤ F' h S k + M) (T : ℕ) :
    ∀ h S, S ⊆ G.N → k ∈ S → rpPay G ρ σ F T h S k ≤
      rpPay G ρ σ F' T h S k + M * rpTail ρ (S.card - 1) T := by
  have hmem := rpTail_mem hρ0 hρ1
  induction T with
  | zero => intro h S hS hk; simpa [rpPay, rpTail] using hF h S hS hk
  | succ T ih =>
    intro h S hS hk
    have hpos : 0 < S.card := Finset.card_pos.2 ⟨k, hk⟩
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hb0 := (hmem (T + 1) (S.card - 1)).1
    have key : ∀ i ∈ S, rpOutcome G ρ σ (rpPay G ρ σ F T) h S i ((σ i).propose h S) k ≤
        rpOutcome G ρ σ (rpPay G ρ σ F' T) h S i ((σ i).propose h S) k +
          M * rpTail ρ (S.card - 1) (T + 1) := by
      intro i hi
      unfold rpOutcome
      by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hacc), ite_eq_left_of_eq_true _ _ (eq_true hacc)]
        nlinarith [mul_nonneg hM hb0]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc),
          ite_eq_right_of_eq_false _ _ (eq_false hacc)]
        obtain ⟨j0, hj0⟩ : (S.erase i).Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact hacc fun j hj => absurd hj (by rw [hne]; exact Finset.notMem_empty j)
        have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
        have hcpos : 0 < (S.erase i).card := Finset.card_pos.2 ⟨j0, hj0⟩
        obtain ⟨n, hn⟩ : ∃ n, S.card - 1 = n + 1 := ⟨S.card - 1 - 1, by omega⟩
        have hn' : (S.erase i).card - 1 = n := by omega
        rw [hn]
        simp only [rpTail]
        set A := fun j => (σ j).respond h S i ((σ i).propose h S)
        set y := (σ i).propose h S
        have h1 := ih (⟨S, i, y, A, true⟩ :: h) S hS hk
        rw [hn] at h1
        have hr : 0 ≤ 1 - ρ := by linarith
        have hbn := (hmem T n).1
        have hbn1 := (hmem T (n + 1)).1
        by_cases hik : i = k
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hik), ite_eq_left_of_eq_true _ _ (eq_true hik)]
          nlinarith [mul_le_mul_of_nonneg_left h1 hρ0, mul_nonneg hr (mul_nonneg hM hbn)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hik),
            ite_eq_right_of_eq_false _ _ (eq_false hik)]
          have h2 := ih (⟨S, i, y, A, false⟩ :: h) (S.erase i)
            ((Finset.erase_subset i S).trans hS)
            (Finset.mem_erase.2 ⟨Ne.symm hik, hk⟩)
          rw [hn'] at h2
          nlinarith [mul_le_mul_of_nonneg_left h1 hρ0, mul_le_mul_of_nonneg_left h2 hr]
    have hsum := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    simp only [rpPay]
    have hinv : (0 : ℝ) ≤ 1 / (S.card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hsum hinv
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hc, one_mul] at this
    exact this

/-! ### Infinite deviations and the equilibrium -/

/-- **Exercise 296.1(a)** (O&R, p. 296), deviations over infinitely many periods. For `ρ < 1`
and any payoff `F ≤ x^S + M` assigned to plays still running after `T` periods, the `T`-period
expected payoff of any history-dependent deviation `τ` of `k` is eventually at most
`x^S_k + ε`: no deviation gains in the limit. -/
theorem rp_deviation_eventually {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S))
    {F : List (RPEvent U) → Finset U → U → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ h S, S ⊆ G.N → k ∈ S → F h S k ≤ avgProposal x S k + M)
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S) :
    ∀ ε > 0, ∃ T0, ∀ T ≥ T0,
      rpPay G ρ (Function.update (rpStationary ρ x) k τ) F T h S k ≤ avgProposal x S k + ε := by
  intro ε hε
  have ht : Filter.Tendsto (fun T => M * rpTail ρ (S.card - 1) T) Filter.atTop (nhds 0) := by
    simpa using (rpTail_tendsto hρ0 hρ1 (S.card - 1)).const_mul M
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 ε hε)
  refine ⟨T0, fun T hT => ?_⟩
  have h1 := rpPay_le_of_fallback (G := G) hρ0 hρ1.le
    (Function.update (rpStationary ρ x) k τ) (F' := rpStatValue x) hM hF T h S hS hk
  have h2 := rp_deviation_le hsup hρ0 hρ1.le hx τ hτ T h S hS hk
  linarith [hT0 T hT]

/-- **Exercise 296.1(a)** (O&R, p. 296), the same with payoff `0` for plays that never end. -/
theorem rp_deviation_eventually_zero {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) {k : U} (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S))
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S) :
    ∀ ε > 0, ∃ T0, ∀ T ≥ T0, rpPay G ρ (Function.update (rpStationary ρ x) k τ)
      (fun _ _ _ => 0) T h S k ≤ avgProposal x S k + ε := by
  refine rp_deviation_eventually hsup hρ0 hρ1 hx τ hτ
    (M := ∑ S' ∈ G.N.powerset, |avgProposal x S' k|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun _ S' hS' _ => ?_) h hS hk
  have h1 : |avgProposal x S' k| ≤ ∑ S' ∈ G.N.powerset, |avgProposal x S' k| :=
    Finset.single_le_sum (f := fun S' => |avgProposal x S' k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_powerset.2 hS')
  linarith [neg_abs_le (avgProposal x S' k)]

/-- **Exercise 296.1(a)** (O&R, p. 296), subgame perfection. Let `x` meet (a)'s conditions,
`0 ≤ ρ < 1`, and `v(S ∪ {i}) ≥ v(S) + v({i})`. In every subgame starting a period (after any
history, at any active set `S ⊆ N`), for every player `k ∈ S` and every history-dependent
strategy `τ` of `k` with feasible proposals: (i) deviating for any `T` periods and following
the stationary profile afterwards gives at most the stationary profile's expected payoff; (ii)
with payoff `0` for unended plays, the `T`-period expected payoff of the deviation is eventually
at most that of the stationary profile plus any `ε > 0`. (Proposer's and responders' nodes:
`rp_proposer_node`, `rp_responder_node`.) -/
theorem exercise_296_1_a_spe {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) (k : U) (τ : RPStrategy U)
    (hτ : ∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S))
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) (hk : k ∈ S) :
    (∀ T, rpPay G ρ (Function.update (rpStationary ρ x) k τ) (rpStatValue x) T h S k ≤
        rpPay G ρ (rpStationary ρ x) (rpStatValue x) T h S k) ∧
      ∀ ε > 0, ∃ T0, ∀ T ≥ T0, rpPay G ρ (Function.update (rpStationary ρ x) k τ)
        (fun _ _ _ => 0) T h S k ≤ rpPay G ρ (rpStationary ρ x) (fun _ _ _ => 0) T h S k + ε := by
  refine ⟨fun T => ?_, fun ε hε => ?_⟩
  · have h1 := rp_deviation_le hsup hρ0 hρ1.le hx τ hτ T h S hS hk
    cases T with
    | zero => exact le_rfl
    | succ T => rw [rpPay_stationary hx _ T h hS k]; exact h1
  · obtain ⟨T0, hT0⟩ := rp_deviation_eventually_zero hsup hρ0 hρ1 hx τ hτ h hS hk ε hε
    refine ⟨T0 + 1, fun T hT => ?_⟩
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    rw [rpPay_stationary hx _ T' h hS k]
    exact hT0 _ (by omega)

/-- **Exercise 296.1(c)** (O&R, p. 296). With the Shapley collection of (b), `0 ≤ ρ < 1` and
`v(S ∪ {i}) ≥ v(S) + v({i})`, the stationary profile has the subgame-perfection properties of
`exercise_296_1_a_spe` in every period-start subgame, and its expected payoff (for every horizon
`T ≥ 1`, after every history) is the Shapley value `φₖ(N, v)` of every player `k ∈ N`. -/
theorem exercise_296_1_c_spe (G : TUGame U) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S)) :
    (∀ k (τ : RPStrategy U), (∀ h S, S ⊆ G.N → k ∈ S → G.IsSFeasible S (τ.propose h S)) →
      ∀ h S, S ⊆ G.N → k ∈ S →
        (∀ T, rpPay G ρ (Function.update (rpStationary ρ (hmcShapleyFamily G ρ)) k τ)
            (rpStatValue (hmcShapleyFamily G ρ)) T h S k ≤
          rpPay G ρ (rpStationary ρ (hmcShapleyFamily G ρ))
            (rpStatValue (hmcShapleyFamily G ρ)) T h S k) ∧
        ∀ ε > 0, ∃ T0, ∀ T ≥ T0,
          rpPay G ρ (Function.update (rpStationary ρ (hmcShapleyFamily G ρ)) k τ)
              (fun _ _ _ => 0) T h S k ≤
            rpPay G ρ (rpStationary ρ (hmcShapleyFamily G ρ)) (fun _ _ _ => 0) T h S k + ε) ∧
      ∀ (F : List (RPEvent U) → Finset U → U → ℝ) T h, ∀ k ∈ G.N,
        rpPay G ρ (rpStationary ρ (hmcShapleyFamily G ρ)) F (T + 1) h G.N k = shapley G k := by
  have hx := (exercise_296_1_b G ρ).1
  refine ⟨fun k τ hτ h S hS hk => exercise_296_1_a_spe hsup hρ0 hρ1 hx k τ hτ h hS hk,
    fun F T h k hk => ?_⟩
  rw [rpPay_stationary hx F T h subset_rfl k, avgProposal_hmcShapleyFamily G ρ hk, subgame_self]

/-! ### What the hypotheses are needed for -/

/-- **Exercise 296.1(a)** (O&R, p. 296), the superadditivity hypothesis is needed. If `ρ < 1`
and `v(S) < v(S ∖ {i}) + v({i})` for some `S ⊆ N`, `i ∈ S`, then for any collection meeting
(a)'s conditions the proposer `i` does better by a rejected proposal than by `x^{S,i}`, and in
the game a deviation of `i` (propose at `S` a vector everybody else rejects, otherwise follow the
stationary profile) raises his expected payoff from `x^S_i` already over one period. (The
hypothesis `v(S) ≥ 0` is used nowhere.) -/
theorem exercise_296_1_a_needs_superadditive {G : TUGame U} {ρ : ℝ}
    {x : Finset U → U → U → ℝ} (hρ1 : ρ < 1) (hx : IsHMCFamily G ρ x) {S : Finset U}
    (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) (hv : G.v S < G.v (S.erase i) + G.v {i}) :
    x S i i < proposerRejectValue G ρ x S i ∧
      ∃ τ : RPStrategy U, (∀ h S', S' ⊆ G.N → i ∈ S' → G.IsSFeasible S' (τ.propose h S')) ∧
        ∀ h, avgProposal x S i <
          rpPay G ρ (Function.update (rpStationary ρ x) i τ) (rpStatValue x) 1 h S i := by
  have hxi := proposer_payoff_eq hx hS hi
  have hlt : x S i i < proposerRejectValue G ρ x S i := by
    rw [hxi, proposerRejectValue]
    have : (1 - ρ) * (G.v S - G.v (S.erase i)) < (1 - ρ) * G.v {i} :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  refine ⟨hlt, ?_⟩
  set y : U → ℝ := fun j => if j = i then
      G.v S - ∑ l ∈ S.erase i, (rejectValue ρ x S i l - 1) else rejectValue ρ x S i j - 1
  have hyf : G.IsSFeasible S y := by
    change ∑ j ∈ S, y j = G.v S
    rw [← Finset.add_sum_erase S _ hi]
    have h2 : ∑ j ∈ S.erase i, y j = ∑ l ∈ S.erase i, (rejectValue ρ x S i l - 1) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [y, Finset.ne_of_mem_erase hj, ↓reduceIte]
    rw [h2]
    simp only [y, ↓reduceIte]
    ring
  let τ : RPStrategy U :=
    { propose := fun _ S' => if S' = S then y else x S' i
      respond := (rpStationary ρ x i).respond }
  have hresp : ∀ l, (Function.update (rpStationary ρ x) i τ l).respond =
      (rpStationary ρ x l).respond := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
    · rw [Function.update_of_ne hl]
  refine ⟨τ, fun h S' hS' hiS' => ?_, fun h => ?_⟩
  · change G.IsSFeasible S' (if S' = S then y else x S' i)
    split_ifs with e
    · subst e
      exact hyf
    · exact hx.1 S' hS' i hiS'
  obtain ⟨l0, hl0⟩ : (S.erase i).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hne
    rcases hne with rfl | rfl
    · exact Finset.notMem_empty i hi
    · rw [Finset.erase_singleton, G.v_empty] at hv
      linarith
  have hterm : ∀ j ∈ S, x S j i ≤ rpOutcome G ρ (Function.update (rpStationary ρ x) i τ)
      (rpStatValue x) h S j ((Function.update (rpStationary ρ x) i τ j).propose h S) i := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hp : τ.propose h S = y := by
        change (if S = S then y else x S j) = y
        simp
      rw [hp]
      unfold rpOutcome
      have hnot : ¬ ∀ l ∈ S.erase j, (Function.update (rpStationary ρ x) j τ l).respond h S j y
          = true := by
        intro hall
        have := hall l0 hl0
        rw [hresp l0] at this
        have h3 := of_decide_eq_true this
        simp only [y, Finset.ne_of_mem_erase hl0, ↓reduceIte] at h3
        linarith
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot),
        ite_eq_left_of_eq_true _ _ (eq_self j)]
      exact hlt.le
    · rw [Function.update_of_ne hji]
      unfold rpOutcome
      have hall : ∀ l ∈ S.erase j, (Function.update (rpStationary ρ x) i τ l).respond h S j
          ((rpStationary ρ x j).propose h S) = true := by
        intro l hl
        rw [hresp l]
        exact decide_eq_true (exercise_296_1_a_accepted hx hS hj l hl)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      exact le_rfl
  have hstrict : x S i i < rpOutcome G ρ (Function.update (rpStationary ρ x) i τ)
      (rpStatValue x) h S i ((Function.update (rpStationary ρ x) i τ i).propose h S) i := by
    rw [Function.update_self]
    have hp : τ.propose h S = y := by
      change (if S = S then y else x S i) = y
      simp
    rw [hp]
    unfold rpOutcome
    have hnot : ¬ ∀ l ∈ S.erase i, (Function.update (rpStationary ρ x) i τ l).respond h S i y
        = true := by
      intro hall
      have := hall l0 hl0
      rw [hresp l0] at this
      have h3 := of_decide_eq_true this
      simp only [y, Finset.ne_of_mem_erase hl0, ↓reduceIte] at h3
      linarith
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), ite_eq_left_of_eq_true _ _ (eq_self i)]
    exact hlt
  have hsum := Finset.sum_lt_sum hterm ⟨i, hi, hstrict⟩
  have hpos : (0 : ℝ) < 1 / (S.card : ℝ) := by
    have : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
    positivity
  simp only [rpPay]
  rw [avgProposal]
  exact mul_lt_mul_of_pos_left hsum hpos

end OR.ShapleyValue

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Stationary equilibria of the random-proposer game: the Shapley value (O&R, p. 296)

**Exercise 296.1(e)** (O&R, §14.4.2, p. 296; Hart and Mas-Colell 1996): with `0 ≤ ρ < 1` and
`v(S ∪ {i}) ≥ v(S) + v({i})`, every stationary subgame perfect equilibrium of the game of
`ORShapleyValue.RandomProposerSPE` has payoffs equal to the Shapley value.

* A **stationary** profile (`IsRPStationary`) proposes and answers independently of the history.
  Its **value** `V S k` (`IsRPValue`) is the expected payoff of `k` from the start of a period
  with active set `S`, through the one-period recursion. The value is the expected payoff: the
  `T`-period payoffs equal `V` with continuation `V` (`rpPay_value_const`) and tend to `V` for
  every bounded payoff assigned to unended plays (`rpPay_tendsto_value`).
* **Equilibrium conditions** at every node, against the continuation value `V`: proposers make
  `S`-feasible proposals and no `S`-feasible proposal gives more (`IsRPProposerOptimal`);
  responders answer **in the fixed order** given by `rank`, each optimally at the node where all
  earlier responders accepted (`IsRPSeqResponderOptimal`). The stationary profile of (a) meets all
  of them (`rpStationary_isStationarySPE`) and is also Nash among responders answering
  simultaneously (`rpStationary_isSimResponderOptimal`).
* **(e), corrected**: under these conditions (stationarity is not even needed) every proposal on
  the path gives the family `x^{S,i}` read off from `V` (`rpValueFamily`), it is accepted unless
  `v(S) = v(S ∖ {i}) + v({i})`, this family satisfies (a)'s conditions, its averages are `V`, and
  hence `V S = φ(S, v)` for every `S ⊆ N` (`exercise_296_1_e`); in particular the expected payoff
  of a stationary subgame perfect equilibrium, as the limit of the `T`-period payoffs with payoff
  `0` for unended plays, is `φ(N, v)` (`exercise_296_1_e_stationary`).
* **False with simultaneous answers**: if the responders answer simultaneously (Nash among
  responders), a three-player unanimity game has a stationary equilibrium in which, with all
  three active, everybody rejects everything (no single answer matters) and the payoffs are `0`,
  not the Shapley value (`exercise_296_1_e_simultaneous_false`); this profile violates the
  sequential conditions (`exercise_296_1_e_simultaneous_not_seq`).
* The hypothesis `v(S) ≥ 0` is not used.
-/

namespace OR.ShapleyValue

universe u

open OR.Core

variable {U : Type u} [DecidableEq U]

/-- **Exercise 296.1(e)** (O&R, p. 296). A responder `j`'s continuation value after a rejection
of `i`'s proposal at `S`, read off a value function `V`: `ρ V(S)ⱼ + (1 − ρ) V(S ∖ {i})ⱼ`. -/
noncomputable def rpRejectVal (ρ : ℝ) (V : Finset U → U → ℝ) (S : Finset U) (i j : U) : ℝ :=
  ρ * V S j + (1 - ρ) * V (S.erase i) j

/-- **Exercise 296.1(e)** (O&R, p. 296). A value function as a (history-independent)
continuation payoff. -/
def rpValFn (V : Finset U → U → ℝ) : List (RPEvent U) → Finset U → U → ℝ := fun _ S k => V S k

/-- **Exercise 296.1(e)** (O&R, p. 296). A stationary profile: proposals and answers do not
depend on the history. -/
def IsRPStationary (σ : U → RPStrategy U) : Prop :=
  ∀ j h h' S, (σ j).propose h S = (σ j).propose h' S ∧
    ∀ i y, (σ j).respond h S i y = (σ j).respond h' S i y

/-- **Exercise 296.1(e)** (O&R, p. 296). `V` is the value of the profile `σ`: at every period
start (active set `S ⊆ N`, any history) the expected payoff over one period with continuation
`V` is `V` itself. -/
def IsRPValue (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U) (V : Finset U → U → ℝ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ k ∈ S, V S k = rpPay G ρ σ (rpValFn V) 1 h S k

/-- **Exercise 296.1(e)** (O&R, p. 296). Proposers are optimal against the continuation value
`V`: every proposal is `S`-feasible and no `S`-feasible proposal gives the proposer more. -/
def IsRPProposerOptimal (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (V : Finset U → U → ℝ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ i ∈ S, G.IsSFeasible S ((σ i).propose h S) ∧
    ∀ z : U → ℝ, G.IsSFeasible S z →
      rpOutcome G ρ σ (rpValFn V) h S i z i ≤
        rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i

/-- **Exercise 296.1(e)** (O&R, p. 296). Responders answer in the fixed order given by `rank`
(later = larger rank), and `respond` is read as the answer at the node where all earlier
responders accepted (the only node where the answer matters). At that node, if all later
responders accept, accepting gives `yⱼ` and rejecting the continuation value: the answer is
optimal. -/
def IsRPSeqResponderOptimal (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (V : Finset U → U → ℝ) (rank : U → ℕ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ i ∈ S, ∀ y : U → ℝ, ∀ j ∈ S.erase i,
    (∀ l ∈ S.erase i, rank j < rank l → (σ l).respond h S i y = true) →
      ((σ j).respond h S i y = true → rpRejectVal ρ V S i j ≤ y j) ∧
      ((σ j).respond h S i y = false → y j ≤ rpRejectVal ρ V S i j)

/-- **Exercise 296.1(e)** (O&R, p. 296). The simultaneous reading: the responders' answers are a
Nash equilibrium among the responders, against the continuation value `V`. -/
def IsRPSimResponderOptimal (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (V : Finset U → U → ℝ) : Prop :=
  ∀ h S, S ⊆ G.N → ∀ i ∈ S, ∀ y : U → ℝ, ∀ j ∈ S.erase i, ∀ τ : RPStrategy U,
    rpOutcome G ρ (Function.update σ j τ) (rpValFn V) h S i y j ≤
      rpOutcome G ρ σ (rpValFn V) h S i y j

/-- **Exercise 296.1(e)** (O&R, p. 296). A stationary subgame perfect equilibrium with value `V`
and responders answering in the order `rank`. -/
def IsRPStationarySPE (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U) (V : Finset U → U → ℝ)
    (rank : U → ℕ) : Prop :=
  IsRPStationary σ ∧ IsRPValue G ρ σ V ∧ IsRPProposerOptimal G ρ σ V ∧
    IsRPSeqResponderOptimal G ρ σ V rank

/-- **Exercise 296.1(e)** (O&R, p. 296). The proposal family read off from `V`: responders get
their continuation values `ρ V(S)ⱼ + (1 − ρ) V(S ∖ {i})ⱼ`, the proposer the rest of `v(S)`. -/
noncomputable def rpValueFamily (G : TUGame U) (ρ : ℝ) (V : Finset U → U → ℝ)
    (S : Finset U) (i k : U) : ℝ :=
  if k = i then G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j else rpRejectVal ρ V S i k

/-! ### The value is the expected payoff -/

/-- One period of `rpPay`. -/
theorem rpPay_one_eq (G : TUGame U) (ρ : ℝ) (σ : U → RPStrategy U)
    (F : List (RPEvent U) → Finset U → U → ℝ) (h : List (RPEvent U)) (S : Finset U) (k : U) :
    rpPay G ρ σ F 1 h S k =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, rpOutcome G ρ σ F h S i ((σ i).propose h S) k := rfl

/-- The outcome at a proposal node depends on the continuation only through `k`'s payoff at `S`
and, if `k` is not the proposer, at `S ∖ {i}`. -/
theorem rpOutcome_congr {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {W W' : List (RPEvent U) → Finset U → U → ℝ} {h : List (RPEvent U)} {S : Finset U}
    {i : U} (y : U → ℝ) {k : U} (hS : ∀ h', W h' S k = W' h' S k)
    (hE : i ≠ k → ∀ h', W h' (S.erase i) k = W' h' (S.erase i) k) :
    rpOutcome G ρ σ W h S i y k = rpOutcome G ρ σ W' h S i y k := by
  unfold rpOutcome
  by_cases hik : i = k
  · simp only [hik, hS, ↓reduceIte]
  · simp only [hik, hS, hE hik, ↓reduceIte]

/-- **Exercise 296.1(e)** (O&R, p. 296). If `V` is the value of `σ`, the `T`-period expected
payoff with continuation `V` is `V`, for every horizon `T`. -/
theorem rpPay_value_const {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} (hV : IsRPValue G ρ σ V) :
    ∀ T h S, S ⊆ G.N → ∀ k ∈ S, rpPay G ρ σ (rpValFn V) T h S k = V S k := by
  intro T
  induction T with
  | zero => intro h S _ k _; rfl
  | succ T ih =>
    intro h S hS k hk
    rw [hV h S hS k hk, rpPay_one_eq]
    change (1 / (S.card : ℝ)) * ∑ i ∈ S,
      rpOutcome G ρ σ (rpPay G ρ σ (rpValFn V) T) h S i ((σ i).propose h S) k = _
    congr 1
    refine Finset.sum_congr rfl fun i hi => rpOutcome_congr _ (fun h' => ih h' S hS k hk)
      fun hik h' => ih h' (S.erase i) ((Finset.erase_subset i S).trans hS) k
        (Finset.mem_erase.2 ⟨Ne.symm hik, hk⟩)

/-- **Exercise 296.1(e)** (O&R, p. 296). For `0 ≤ ρ < 1` the value is the expected payoff of
the infinite game: whatever payoff `F` within `M` of `V` is assigned to plays still running
after `T` periods, the `T`-period expected payoffs tend to `V`. -/
theorem rpPay_tendsto_value {G : TUGame U} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {σ : U → RPStrategy U} {V : Finset U → U → ℝ} (hV : IsRPValue G ρ σ V) {M : ℝ}
    (hM : 0 ≤ M) {k : U} {F : List (RPEvent U) → Finset U → U → ℝ}
    (hF : ∀ h S, S ⊆ G.N → k ∈ S → |F h S k - V S k| ≤ M) :
    ∀ h S, S ⊆ G.N → k ∈ S →
      Filter.Tendsto (fun T => rpPay G ρ σ F T h S k) Filter.atTop (nhds (V S k)) := by
  intro h S hS hk
  have hup := rpPay_le_of_fallback (G := G) hρ0 hρ1.le σ (F := F) (F' := rpValFn V) hM
    (fun h' S' hS' hk' => by
      have e1 := hF h' S' hS' hk'
      have e2 := le_abs_self (F h' S' k - V S' k)
      change F h' S' k ≤ V S' k + M
      linarith)
  have hlo := rpPay_le_of_fallback (G := G) hρ0 hρ1.le σ (F := rpValFn V) (F' := F) hM
    (fun h' S' hS' hk' => by
      have e1 := hF h' S' hS' hk'
      have e2 := neg_abs_le (F h' S' k - V S' k)
      change V S' k ≤ F h' S' k + M
      linarith)
  have ht : Filter.Tendsto (fun T => M * rpTail ρ (S.card - 1) T) Filter.atTop (nhds 0) := by
    simpa using (rpTail_tendsto hρ0 hρ1 (S.card - 1)).const_mul M
  have hc : ∀ T, rpPay G ρ σ (rpValFn V) T h S k = V S k := fun T =>
    rpPay_value_const hV T h S hS k hk
  have hg : Filter.Tendsto (fun T => V S k - M * rpTail ρ (S.card - 1) T) Filter.atTop
      (nhds (V S k)) := by
    simpa using (tendsto_const_nhds (x := V S k)).sub ht
  have hh : Filter.Tendsto (fun T => V S k + M * rpTail ρ (S.card - 1) T) Filter.atTop
      (nhds (V S k)) := by
    simpa using (tendsto_const_nhds (x := V S k)).add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg hh ?_ ?_
  · intro T
    have e := hlo T h S hS hk
    rw [hc] at e
    change V S k - M * rpTail ρ (S.card - 1) T ≤ rpPay G ρ σ F T h S k
    linarith
  · intro T
    have e := hup T h S hS hk
    rw [hc] at e
    change rpPay G ρ σ F T h S k ≤ V S k + M * rpTail ρ (S.card - 1) T
    linarith

/-! ### The stationary profile of (a) is a stationary equilibrium -/

/-- **Exercise 296.1(e)** (O&R, p. 296). The stationary profile of (a), for a collection `x`
meeting (a)'s conditions, `0 ≤ ρ ≤ 1` and `v(S ∪ {i}) ≥ v(S) + v({i})`, is a stationary subgame
perfect equilibrium with value `x^S` (`avgProposal x`), for any order of the responders. -/
theorem rpStationary_isStationarySPE {G : TUGame U} {ρ : ℝ} {x : Finset U → U → U → ℝ}
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : IsHMCFamily G ρ x) (rank : U → ℕ) :
    IsRPStationarySPE G ρ (rpStationary ρ x) (avgProposal x) rank := by
  refine ⟨fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩,
    fun h S hS k _ => (rpPay_stationary hx _ 0 h hS k).symm,
    fun h S hS i hi => ⟨hx.1 S hS i hi, fun z hz => ?_⟩,
    fun h S _ i _ y j _ _ => ⟨fun ha => ?_, fun hr => ?_⟩⟩
  · have hn := rp_proposer_node hsup hρ0 hρ1 hx (rpStationary ρ x i)
      (W := rpValFn (avgProposal x)) hS hi (fun _ => le_rfl) h hz
    rw [Function.update_eq_self] at hn
    exact hn.1.trans hn.2.ge
  · exact of_decide_eq_true ha
  · exact le_of_lt (not_le.1 (of_decide_eq_false hr))

/-- **Exercise 296.1(e)** (O&R, p. 296). The stationary profile of (a) is also a Nash
equilibrium among the responders answering simultaneously, at every proposal node. -/
theorem rpStationary_isSimResponderOptimal {G : TUGame U} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : Finset U → U → U → ℝ) :
    IsRPSimResponderOptimal G ρ (rpStationary ρ x) (avgProposal x) := by
  intro h S _ i _ y j hj τ
  exact rp_responder_node hρ0 hρ1 τ (Finset.ne_of_mem_erase hj).symm (fun _ => le_rfl)
    (fun _ => le_rfl) h y (Finset.mem_of_mem_erase hj)

/-! ### Part (e): every equilibrium with sequential answers gives the Shapley value -/

/-- With sequential answers, if every responder is offered more than his continuation value,
everybody accepts (otherwise the last rejecter would gain by accepting). -/
theorem rpSeq_all_accept {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hR : IsRPSeqResponderOptimal G ρ σ V rank)
    (h : List (RPEvent U)) {S : Finset U} (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) {y : U → ℝ}
    (hy : ∀ j ∈ S.erase i, rpRejectVal ρ V S i j < y j) :
    ∀ j ∈ S.erase i, (σ j).respond h S i y = true := by
  by_contra hne
  obtain ⟨A, hAdef⟩ : ∃ A : Finset U,
      A = (S.erase i).filter (fun j => (σ j).respond h S i y = false) := ⟨_, rfl⟩
  have hA : A.Nonempty := by
    by_contra hAe
    apply hne
    intro j hj
    by_contra hjf
    exact hAe ⟨j, by rw [hAdef]; exact Finset.mem_filter.2 ⟨hj, by simpa using hjf⟩⟩
  obtain ⟨j, hjA, hjmax⟩ := Finset.exists_max_image A rank hA
  rw [hAdef] at hjA hjmax
  obtain ⟨hj, hjf⟩ := Finset.mem_filter.1 hjA
  have hlater : ∀ l ∈ S.erase i, rank j < rank l → (σ l).respond h S i y = true := by
    intro l hl hlt
    by_contra hlf
    exact absurd (hjmax l (Finset.mem_filter.2 ⟨hl, by simpa using hlf⟩)) (not_le.2 hlt)
  exact absurd ((hR h S hS i hi y j hj hlater).2 hjf) (not_le.2 (hy j hj))

/-- With sequential answers and optimal proposers, the proposer gets at least what is left of
`v(S)` after paying every responder his continuation value. -/
theorem rpSeq_proposer_ge {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) (h : List (RPEvent U)) {S : Finset U}
    (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j ≤
      rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨e, he, hce⟩ : ∃ e : ℝ, 0 < e ∧ ((S.erase i).card : ℝ) * e < ε := by
    refine ⟨ε / ((S.erase i).card + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨z, hz⟩ : ∃ z : U → ℝ, z = fun j => if j = i then
      G.v S - ∑ l ∈ S.erase i, (rpRejectVal ρ V S i l + e) else rpRejectVal ρ V S i j + e :=
    ⟨_, rfl⟩
  have hzoff : ∀ j ∈ S.erase i, z j = rpRejectVal ρ V S i j + e := fun j hj => by
    simp only [hz, Finset.ne_of_mem_erase hj, ↓reduceIte]
  have hzi : z i = G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j -
      ((S.erase i).card : ℝ) * e := by
    simp only [hz, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hzf : G.IsSFeasible S z := by
    change ∑ j ∈ S, z j = G.v S
    rw [← Finset.add_sum_erase S _ hi, Finset.sum_congr rfl hzoff]
    simp only [hz, ↓reduceIte]
    ring
  have hacc := rpSeq_all_accept hR h hS hi (y := z) fun j hj => by rw [hzoff j hj]; linarith
  have hout : rpOutcome G ρ σ (rpValFn V) h S i z i = z i := by
    unfold rpOutcome
    rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
  have hle := (hP h S hS i hi).2 z hzf
  rw [hout, hzi] at hle
  linarith

/-- With sequential answers and optimal proposers, at every proposal node on the path: every
responder gets his continuation value; if the proposal is accepted the proposer gets the rest
of `v(S)`; if it is rejected he gets `ρ V(S)ᵢ + (1 − ρ) v({i})`. -/
theorem rpSeq_outcome {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) (h : List (RPEvent U)) {S : Finset U}
    (hS : S ⊆ G.N) {i : U} (hi : i ∈ S) :
    (∀ k ∈ S.erase i, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
        rpRejectVal ρ V S i k) ∧
      ((∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
        rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i =
          G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j) ∧
      (¬ (∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
        rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i =
          ρ * V S i + (1 - ρ) * G.v {i}) := by
  have hB := rpSeq_proposer_ge hP hR h hS hi
  have hfeas : ∑ j ∈ S, (σ i).propose h S j = G.v S := (hP h S hS i hi).1
  rw [← Finset.add_sum_erase S _ hi] at hfeas
  by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
  · have hout : ∀ k, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
        (σ i).propose h S k := fun k => by
      unfold rpOutcome
      rw [ite_eq_left_of_eq_true _ _ (eq_true hacc)]
    have hR1 : ∀ j ∈ S.erase i, rpRejectVal ρ V S i j ≤ (σ i).propose h S j := fun j hj =>
      (hR h S hS i hi _ j hj fun l hl _ => hacc l hl).1 (hacc j hj)
    have hsle := Finset.sum_le_sum hR1
    rw [hout] at hB
    have hseq : ∑ j ∈ S.erase i, rpRejectVal ρ V S i j =
        ∑ j ∈ S.erase i, (σ i).propose h S j := by linarith
    have heach := (Finset.sum_eq_sum_iff_of_le hR1).1 hseq
    refine ⟨fun k hk => ?_, fun _ => ?_, fun hn => absurd hacc hn⟩
    · rw [hout]
      exact (heach k hk).symm
    · rw [hout]
      linarith
  · refine ⟨fun k hk => ?_, fun hn => absurd hn hacc, fun _ => ?_⟩
    · unfold rpOutcome
      rw [ite_eq_right_of_eq_false _ _ (eq_false hacc)]
      simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte, rpValFn, rpRejectVal]
    · unfold rpOutcome
      rw [ite_eq_right_of_eq_false _ _ (eq_false hacc)]
      simp only [↓reduceIte, rpValFn]

/-- The induction step of (e): if `V` is efficient on every `S ∖ {i}`, then it is efficient on
`S`, every proposer gets exactly the rest of `v(S)` after the responders' continuation values,
and a rejected proposal forces `v(S) = v(S ∖ {i}) + v({i})`. -/
theorem rpSeq_efficient_step {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hV : IsRPValue G ρ σ V) (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) (h : List (RPEvent U)) {S : Finset U}
    (hS : S ⊆ G.N) (hne : S.Nonempty)
    (hIH : ∀ i ∈ S, ∑ j ∈ S.erase i, V (S.erase i) j = G.v (S.erase i)) :
    ∑ k ∈ S, V S k = G.v S ∧ ∀ i ∈ S,
      rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) i =
          G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j ∧
        (¬ (∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
          G.v S = G.v (S.erase i) + G.v {i}) := by
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 hne
  have hn0 : (S.card : ℝ) ≠ 0 := hnpos.ne'
  obtain ⟨o, ho⟩ : ∃ o : U → U → ℝ,
      ∀ i k, o i k = rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : U → ℝ,
      ∀ i, δ i = o i i - (G.v S - ∑ j ∈ S.erase i, rpRejectVal ρ V S i j) :=
    ⟨_, fun _ => rfl⟩
  have hVk : ∀ k ∈ S, (S.card : ℝ) * V S k = ∑ i ∈ S, o i k := fun k hk => by
    have e := hV h S hS k hk
    rw [rpPay_one_eq] at e
    rw [Finset.sum_congr rfl fun i _ => ho i k, e, ← mul_assoc, mul_one_div_cancel hn0,
      one_mul]
  have hrow : ∀ i ∈ S, ∑ k ∈ S, o i k = δ i + G.v S := fun i hi => by
    have hoff := (rpSeq_outcome hP hR h hS hi).1
    rw [← Finset.add_sum_erase S _ hi,
      Finset.sum_congr rfl fun k hk => (ho i k).trans (hoff k hk), hδ i]
    ring
  have hW : (S.card : ℝ) * ∑ k ∈ S, V S k = ∑ i ∈ S, δ i + S.card * G.v S := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hVk, Finset.sum_comm, Finset.sum_congr rfl hrow,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hδ0 : ∀ i ∈ S, 0 ≤ δ i := fun i hi => by
    rw [hδ i, ho i i]
    linarith [rpSeq_proposer_ge hP hR h hS hi]
  have hΔ0 : 0 ≤ ∑ l ∈ S, δ l := Finset.sum_nonneg hδ0
  have hsuper : ∀ i ∈ S, 0 ≤ G.v S - G.v (S.erase i) - G.v {i} := fun i hi => by
    have hsub := hsup (S.erase i) ((Finset.erase_subset i S).trans hS) i (hS hi)
      (Finset.notMem_erase i S)
    rw [Finset.insert_erase hi] at hsub
    linarith
  have hrej : ∀ i ∈ S, ¬ (∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) →
      (S.card : ℝ) * δ i = ρ * ∑ l ∈ S, δ l -
        S.card * (1 - ρ) * (G.v S - G.v (S.erase i) - G.v {i}) := fun i hi hn => by
    have hoi := (rpSeq_outcome hP hR h hS hi).2.2 hn
    have hsumR : ∑ j ∈ S.erase i, rpRejectVal ρ V S i j =
        ρ * (∑ k ∈ S, V S k - V S i) + (1 - ρ) * G.v (S.erase i) := by
      simp only [rpRejectVal]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hIH i hi,
        ← Finset.add_sum_erase S (V S) hi]
      ring
    rw [hδ i, ho i i, hoi, hsumR]
    linear_combination ρ * hW
  have hle : ∀ i ∈ S, (S.card : ℝ) * δ i ≤ ρ * ∑ l ∈ S, δ l := fun i hi => by
    by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
    · have hoi := (rpSeq_outcome hP hR h hS hi).2.1 hacc
      have hz : δ i = 0 := by rw [hδ i, ho i i, hoi]; ring
      rw [hz, mul_zero]
      exact mul_nonneg hρ0 hΔ0
    · rw [hrej i hi hacc]
      have : 0 ≤ (S.card : ℝ) * (1 - ρ) * (G.v S - G.v (S.erase i) - G.v {i}) :=
        mul_nonneg (mul_nonneg hnpos.le (by linarith)) (hsuper i hi)
      linarith
  have hsumle := Finset.sum_le_sum hle
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsumle
  have hΔ : ∑ l ∈ S, δ l = 0 := by
    have h1 : ∑ l ∈ S, δ l ≤ ρ * ∑ l ∈ S, δ l := le_of_mul_le_mul_left hsumle hnpos
    by_contra hne'
    have hpos : 0 < ∑ l ∈ S, δ l := lt_of_le_of_ne hΔ0 (Ne.symm hne')
    have := mul_pos (by linarith : (0 : ℝ) < 1 - ρ) hpos
    linarith
  have hδz : ∀ i ∈ S, δ i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hδ0).1 hΔ
  refine ⟨?_, fun i hi => ⟨?_, fun hn => ?_⟩⟩
  · rw [hΔ, zero_add] at hW
    exact mul_left_cancel₀ hn0 hW
  · have := hδz i hi
    rw [hδ i, ho i i] at this
    linarith
  · have e := hrej i hi hn
    rw [hδz i hi, hΔ, mul_zero, mul_zero, zero_sub] at e
    have e2 : ((S.card : ℝ) * (1 - ρ)) * (G.v S - G.v (S.erase i) - G.v {i}) = 0 := by
      linarith
    rcases mul_eq_zero.1 e2 with e3 | e3
    · exact absurd e3 (mul_pos hnpos (by linarith)).ne'
    · linarith

/-- With sequential answers and optimal proposers, the value is efficient on every `S ⊆ N`:
`∑_{k ∈ S} V(S)ₖ = v(S)` (by strong induction on `|S|`). -/
theorem rpSeq_efficient {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hV : IsRPValue G ρ σ V) (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) :
    ∀ S ⊆ G.N, ∑ k ∈ S, V S k = G.v S := by
  have key : ∀ n : ℕ, ∀ S : Finset U, S.card = n → S ⊆ G.N → ∑ k ∈ S, V S k = G.v S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hSn hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp [G.v_empty]
      · exact (rpSeq_efficient_step hρ0 hρ1 hsup hV hP hR [] hS hne fun i hi =>
          ih _ (hSn ▸ Finset.card_erase_lt_of_mem hi) _ rfl
            ((Finset.erase_subset i S).trans hS)).1
  exact fun S hS => key S.card S rfl hS

/-- **Exercise 296.1(e)** (O&R, p. 296), corrected: responders answer in a fixed order. Let
`0 ≤ ρ < 1`, `v(S ∪ {i}) ≥ v(S) + v({i})`, and let `σ` with value `V` have optimal proposers
and sequentially optimal responders (stationarity is not needed). Then at every proposal node
on the path the outcome is the family `x^{S,i}` read off from `V` (`rpValueFamily`), and the
proposal is accepted unless `v(S) = v(S ∖ {i}) + v({i})`; this family satisfies (a)'s
conditions, its averages are `V`, and `V(S) = φ(S, v)` for every `S ⊆ N`. -/
theorem exercise_296_1_e {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hV : IsRPValue G ρ σ V) (hP : IsRPProposerOptimal G ρ σ V)
    (hR : IsRPSeqResponderOptimal G ρ σ V rank) :
    (∀ h S, S ⊆ G.N → ∀ i ∈ S,
      (∀ k ∈ S, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
          rpValueFamily G ρ V S i k) ∧
      ((∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) ∨
        G.v S = G.v (S.erase i) + G.v {i})) ∧
    IsHMCFamily G ρ (rpValueFamily G ρ V) ∧
    (∀ S ⊆ G.N, ∀ k ∈ S, avgProposal (rpValueFamily G ρ V) S k = V S k) ∧
    (∀ S ⊆ G.N, ∀ k ∈ S, V S k = shapley (subgame G S) k) := by
  have heff := rpSeq_efficient hρ0 hρ1 hsup hV hP hR
  have hnode : ∀ h S, S ⊆ G.N → ∀ i ∈ S,
      (∀ k ∈ S, rpOutcome G ρ σ (rpValFn V) h S i ((σ i).propose h S) k =
          rpValueFamily G ρ V S i k) ∧
      ((∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true) ∨
        G.v S = G.v (S.erase i) + G.v {i}) := by
    intro h S hS i hi
    have hstep := rpSeq_efficient_step hρ0 hρ1 hsup hV hP hR h hS ⟨i, hi⟩ fun l _ =>
      heff _ ((Finset.erase_subset l S).trans hS)
    obtain ⟨hii, hrj⟩ := hstep.2 i hi
    refine ⟨fun k hk => ?_, ?_⟩
    · by_cases hki : k = i
      · subst hki
        rw [hii]
        simp only [rpValueFamily, ↓reduceIte]
      · rw [(rpSeq_outcome hP hR h hS hi).1 k (Finset.mem_erase.2 ⟨hki, hk⟩)]
        simp only [rpValueFamily, hki, ↓reduceIte]
    · by_cases hacc : ∀ j ∈ S.erase i, (σ j).respond h S i ((σ i).propose h S) = true
      · exact Or.inl hacc
      · exact Or.inr (hrj hacc)
  have havg : ∀ S ⊆ G.N, ∀ k ∈ S, avgProposal (rpValueFamily G ρ V) S k = V S k := by
    intro S hS k hk
    rw [hV [] S hS k hk, rpPay_one_eq, avgProposal]
    congr 1
    exact Finset.sum_congr rfl fun i hi => ((hnode [] S hS i hi).1 k hk).symm
  have hx : IsHMCFamily G ρ (rpValueFamily G ρ V) := by
    refine ⟨fun S _ i hi => ?_, fun S hS i _ j hj hji => ?_⟩
    · change ∑ j ∈ S, rpValueFamily G ρ V S i j = G.v S
      have hoff : ∀ j ∈ S.erase i, rpValueFamily G ρ V S i j = rpRejectVal ρ V S i j :=
        fun j hj => by simp only [rpValueFamily, Finset.ne_of_mem_erase hj, ↓reduceIte]
      rw [← Finset.add_sum_erase S _ hi, Finset.sum_congr rfl hoff]
      simp only [rpValueFamily, ↓reduceIte]
      ring
    · have e1 : rpValueFamily G ρ V S i j = rpRejectVal ρ V S i j := by
        simp only [rpValueFamily, hji, ↓reduceIte]
      rw [e1, rejectValue, havg S hS j hj, havg (S.erase i)
        ((Finset.erase_subset i S).trans hS) j (Finset.mem_erase.2 ⟨hji, hj⟩)]
      rfl
  refine ⟨hnode, hx, havg, fun S hS k hk => ?_⟩
  rw [← havg S hS k hk]
  exact exercise_296_1_e_unique hρ1 hx S hS k hk

/-- **Exercise 296.1(e)** (O&R, p. 296). Let `0 ≤ ρ < 1` and `v(S ∪ {i}) ≥ v(S) + v({i})`. In
every stationary subgame perfect equilibrium (responders answering in a fixed order) the value
of every player `k ∈ N` is his Shapley value, and so is his expected payoff, the limit of the
`T`-period expected payoffs (payoff `0` for unended plays), after every history. -/
theorem exercise_296_1_e_stationary {G : TUGame U} {ρ : ℝ} {σ : U → RPStrategy U}
    {V : Finset U → U → ℝ} {rank : U → ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsup : ∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S))
    (hσ : IsRPStationarySPE G ρ σ V rank) :
    (∀ k ∈ G.N, V G.N k = shapley G k) ∧ ∀ h k, k ∈ G.N →
      Filter.Tendsto (fun T => rpPay G ρ σ (fun _ _ _ => 0) T h G.N k) Filter.atTop
        (nhds (shapley G k)) := by
  obtain ⟨_, hV, hP, hR⟩ := hσ
  have hsh := (exercise_296_1_e hρ0 hρ1 hsup hV hP hR).2.2.2
  have hN : ∀ k ∈ G.N, V G.N k = shapley G k := fun k hk => by
    rw [hsh G.N subset_rfl k hk, subgame_self]
  refine ⟨hN, fun h k hk => ?_⟩
  rw [← hN k hk]
  refine rpPay_tendsto_value hρ0 hρ1 hV (M := ∑ S' ∈ G.N.powerset, |V S' k|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun _ S' hS' _ => ?_) h G.N subset_rfl hk
  rw [zero_sub, abs_neg]
  exact Finset.single_le_sum (f := fun S' => |V S' k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.2 hS')

/-! ### Simultaneous answers: a counterexample -/

/-- The three-player unanimity game `v(S) = 1` iff `S = N` used in the counterexample. -/
def rpSimGame : TUGame (Fin 3) := unanimityGame Finset.univ Finset.univ 1

/-- The profile of the counterexample: `j` proposes `v(S)` for himself and `0` for the others,
and accepts iff his offer is nonnegative, except with all three active, where he rejects
everything. -/
noncomputable def rpSimProfile (j : Fin 3) : RPStrategy (Fin 3) where
  propose := fun _ S k => if k = j then rpSimGame.v S else 0
  respond := fun _ S _ y => if S.card = 3 then false else decide (0 ≤ y j)

/-- The worth in the counterexample game. -/
theorem rpSim_v (S : Finset (Fin 3)) :
    rpSimGame.v S = if (Finset.univ : Finset (Fin 3)).Nonempty ∧ Finset.univ ⊆ S then 1 else 0 :=
  rfl

/-- Coalitions other than `N` have worth `0`. -/
theorem rpSim_v_zero {S : Finset (Fin 3)} (hS : S.card ≠ 3) : rpSimGame.v S = 0 := by
  rw [rpSim_v]
  split_ifs with hT
  · exfalso
    apply hS
    rw [Finset.univ_subset_iff.1 hT.2]
    simp
  · rfl

/-- `v(N) = 1`. -/
theorem rpSim_v_univ : rpSimGame.v Finset.univ = 1 := by
  rw [rpSim_v]
  simp

/-- Worths are nonnegative. -/
theorem rpSim_v_nonneg (S : Finset (Fin 3)) : 0 ≤ rpSimGame.v S := by
  rw [rpSim_v]
  split_ifs <;> norm_num

/-- With value `0`, a rejected proposal gives everybody `0`. -/
theorem rpSim_outcome (ρ : ℝ) (σ' : Fin 3 → RPStrategy (Fin 3)) (h : List (RPEvent (Fin 3)))
    (S : Finset (Fin 3)) (i : Fin 3) (y : Fin 3 → ℝ) (k : Fin 3) :
    rpOutcome rpSimGame ρ σ' (rpValFn fun _ _ => 0) h S i y k =
      if ∀ j ∈ S.erase i, (σ' j).respond h S i y = true then y k else 0 := by
  have hk : rpSimGame.v {k} = 0 := rpSim_v_zero (by simp)
  unfold rpOutcome
  by_cases hacc : ∀ j ∈ S.erase i, (σ' j).respond h S i y = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hacc), ite_eq_left_of_eq_true _ _ (eq_true hacc)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hacc),
      ite_eq_right_of_eq_false _ _ (eq_false hacc)]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte, hk, rpValFn, mul_zero, add_zero]
    · simp only [hik, ↓reduceIte, rpValFn, mul_zero, add_zero]

/-- With all three active, a proposal is rejected even if one responder deviates. -/
theorem rpSim_reject3 {S : Finset (Fin 3)} (hS : S.card = 3) {i j : Fin 3}
    (σ' : Fin 3 → RPStrategy (Fin 3)) (hσ' : ∀ l, l ≠ j → σ' l = rpSimProfile l)
    (h : List (RPEvent (Fin 3))) (y : Fin 3 → ℝ) :
    ¬ ∀ l ∈ S.erase i, (σ' l).respond h S i y = true := by
  intro hall
  have h1 := Finset.pred_card_le_card_erase (s := S) (a := i)
  have h2 := Finset.pred_card_le_card_erase (s := S.erase i) (a := j)
  obtain ⟨l, hl⟩ : ((S.erase i).erase j).Nonempty := Finset.card_pos.1 (by omega)
  have e := hall l (Finset.mem_of_mem_erase hl)
  rw [hσ' l (Finset.ne_of_mem_erase hl)] at e
  simp [rpSimProfile, hS] at e

/-- On the path of the counterexample profile everybody gets `0`. -/
theorem rpSim_term (ρ : ℝ) (h : List (RPEvent (Fin 3))) (S : Finset (Fin 3)) (i k : Fin 3) :
    rpOutcome rpSimGame ρ rpSimProfile (rpValFn fun _ _ => 0) h S i
      ((rpSimProfile i).propose h S) k = 0 := by
  rw [rpSim_outcome]
  by_cases hS : S.card = 3
  · split_ifs with hacc
    · exact absurd hacc (rpSim_reject3 hS rpSimProfile (j := i) (fun _ _ => rfl) h _)
    · rfl
  · have hv : rpSimGame.v S = 0 := rpSim_v_zero hS
    split_ifs <;> simp [rpSimProfile, hv]

/-- **Exercise 296.1(e)** (O&R, p. 296), the printed statement is false if the responders answer
simultaneously. For every `0 ≤ ρ < 1` there is a three-player game satisfying the book's
hypotheses (`v(S ∪ {i}) ≥ v(S) + v({i})`, `v ≥ 0`) and a stationary profile with value `V`
whose proposers are optimal and whose responders are a Nash equilibrium at every proposal node,
but whose value is not efficient and not the Shapley value: with all three active everybody
rejects everything (a single acceptance changes nothing), so `V ≡ 0`. -/
theorem exercise_296_1_e_simultaneous_false : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
    ∃ (G : TUGame (Fin 3)) (σ : Fin 3 → RPStrategy (Fin 3)) (V : Finset (Fin 3) → Fin 3 → ℝ),
      (∀ S ⊆ G.N, ∀ i ∈ G.N, i ∉ S → G.v S + G.v {i} ≤ G.v (insert i S)) ∧
      (∀ S, 0 ≤ G.v S) ∧ IsRPStationary σ ∧ IsRPValue G ρ σ V ∧
      IsRPProposerOptimal G ρ σ V ∧ IsRPSimResponderOptimal G ρ σ V ∧
      ∑ k ∈ G.N, V G.N k < G.v G.N ∧ ¬ ∀ k ∈ G.N, V G.N k = shapley G k := by
  intro ρ _ _
  refine ⟨rpSimGame, rpSimProfile, fun _ _ => 0, ?_, rpSim_v_nonneg,
    fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ i _ hiS
    have hS3 : S.card ≠ 3 := by
      intro h3
      have := Finset.eq_univ_of_card S (by simpa using h3)
      exact hiS (this ▸ Finset.mem_univ i)
    rw [rpSim_v_zero hS3, rpSim_v_zero (by simp)]
    simpa using rpSim_v_nonneg (insert i S)
  · intro h S _ k _
    rw [rpPay_one_eq, Finset.sum_eq_zero fun i _ => rpSim_term ρ h S i k, mul_zero]
  · intro h S _ i hi
    refine ⟨?_, fun z hz => ?_⟩
    · change ∑ k ∈ S, (if k = i then rpSimGame.v S else 0) = rpSimGame.v S
      simp [hi]
    · rw [rpSim_outcome, rpSim_term]
      split_ifs with hacc
      · by_cases hS3 : S.card = 3
        · exact absurd hacc (rpSim_reject3 hS3 rpSimProfile (j := i) (fun _ _ => rfl) h z)
        · have hz' : ∑ k ∈ S, z k = rpSimGame.v S := hz
          rw [← Finset.add_sum_erase S _ hi, rpSim_v_zero hS3] at hz'
          have hnn : 0 ≤ ∑ k ∈ S.erase i, z k := Finset.sum_nonneg fun j hj => by
            have e := hacc j hj
            simpa [rpSimProfile, hS3] using e
          linarith
      · exact le_rfl
  · intro h S _ i _ y j hj τ
    rw [rpSim_outcome, rpSim_outcome]
    have hupd : ∀ l, l ≠ j → Function.update rpSimProfile j τ l = rpSimProfile l :=
      fun l hl => Function.update_of_ne hl _ _
    split_ifs with h1 h2 h2
    · exact le_rfl
    · by_contra hlt
      have hpos : 0 < y j := lt_of_not_ge hlt
      by_cases hS3 : S.card = 3
      · exact rpSim_reject3 hS3 _ hupd h y h1
      · apply h2
        intro l hl
        by_cases hlj : l = j
        · subst hlj
          simp [rpSimProfile, hS3, hpos.le]
        · rw [← hupd l hlj]
          exact h1 l hl
    · have e := h2 j hj
      by_cases hS3 : S.card = 3
      · simp [rpSimProfile, hS3] at e
      · simpa [rpSimProfile, hS3] using e
    · exact le_rfl
  · change ∑ k ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) < rpSimGame.v Finset.univ
    rw [Finset.sum_const_zero, rpSim_v_univ]
    norm_num
  · intro hall
    have he := shapley_efficient rpSimGame
    rw [← Finset.sum_congr rfl hall] at he
    change ∑ k ∈ (Finset.univ : Finset (Fin 3)), (0 : ℝ) = rpSimGame.v Finset.univ at he
    rw [Finset.sum_const_zero, rpSim_v_univ] at he
    norm_num at he

/-- **Exercise 296.1(e)** (O&R, p. 296). The counterexample profile violates the sequential
responder conditions for every order of the responders: with all three active, the last
responder rejects an offer above his continuation value `0`. -/
theorem exercise_296_1_e_simultaneous_not_seq (ρ : ℝ) (rank : Fin 3 → ℕ) :
    ¬ IsRPSeqResponderOptimal rpSimGame ρ rpSimProfile (fun _ _ => 0) rank := by
  intro hR
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image ((Finset.univ : Finset (Fin 3)).erase 0) rank ⟨1, by decide⟩
  have e := (hR [] Finset.univ subset_rfl 0 (Finset.mem_univ 0) (fun _ => 1) j hj
    fun l hl hlt => absurd (hmax l hl) (not_le.2 hlt)).2 (by simp [rpSimProfile])
  norm_num [rpRejectVal] at e

end OR.ShapleyValue

set_option linter.style.longLine false
#print axioms OR.ShapleyValue.IsValue
#print axioms OR.ShapleyValue.claim_14_4_b
#print axioms OR.ShapleyValue.subgame
#print axioms OR.ShapleyValue.subgame_N
#print axioms OR.ShapleyValue.subgame_v
#print axioms OR.ShapleyValue.claim_14_4_c
#print axioms OR.ShapleyValue.IsObjectionOne
#print axioms OR.ShapleyValue.IsObjectionTwo
#print axioms OR.ShapleyValue.IsCounterobjectionOne
#print axioms OR.ShapleyValue.IsCounterobjectionTwo
#print axioms OR.ShapleyValue.HasCounterobjections
#print axioms OR.ShapleyValue.claim_14_4_d
#print axioms OR.ShapleyValue.BalancedContributionsAt
#print axioms OR.ShapleyValue.HasBalancedContributions
#print axioms OR.ShapleyValue.definition_291_1
#print axioms OR.ShapleyValue.balancedContributionsAt_self
#print axioms OR.ShapleyValue.hasBalancedContributions_zero
#print axioms OR.ShapleyValue.claim_14_4_f_game
#print axioms OR.ShapleyValue.claim_14_4_f
#print axioms OR.ShapleyValue.margContrib
#print axioms OR.ShapleyValue.claim_14_4_g
#print axioms OR.ShapleyValue.Ordering
#print axioms OR.ShapleyValue.predecessors
#print axioms OR.ShapleyValue.mem_predecessors
#print axioms OR.ShapleyValue.notMem_predecessors
#print axioms OR.ShapleyValue.card_ordering
#print axioms OR.ShapleyValue.shapley
#print axioms OR.ShapleyValue.definition_291_2
#print axioms OR.ShapleyValue.shapley_of_notMem
#print axioms OR.ShapleyValue.claim_14_4_h
#print axioms OR.ShapleyValue.labelEmb_apply
#print axioms OR.ShapleyValue.orderingEquivPerm
#print axioms OR.ShapleyValue.toMWG_empty
#print axioms OR.ShapleyValue.toMWG_univ
#print axioms OR.ShapleyValue.map_preds_eq
#print axioms OR.ShapleyValue.margContrib_toMWG
#print axioms OR.ShapleyValue.sum_eq_sum_labels
#print axioms OR.ShapleyValue.shapley_labelEmb
#print axioms OR.ShapleyValue.shapley_eq_mwg
#print axioms OR.ShapleyValue.sum_margContrib_ordering
#print axioms OR.ShapleyValue.shapley_efficient
#print axioms OR.ShapleyValue.shapley_isValue
#print axioms OR.ShapleyValue.claim_14_4_i
#print axioms OR.ShapleyValue.powerset_eq_map_labels
#print axioms OR.ShapleyValue.shapley_eq_sum_subsets
#print axioms OR.ShapleyValue.bcAlpha
#print axioms OR.ShapleyValue.bcBeta
#print axioms OR.ShapleyValue.bcGamma
#print axioms OR.ShapleyValue.bc_sum_powerset_erase_split
#print axioms OR.ShapleyValue.shapley_eq_sum_split
#print axioms OR.ShapleyValue.claim_14_4_j
#print axioms OR.ShapleyValue.claim_14_4_k
#print axioms OR.ShapleyValue.claim_14_4_l_delta
#print axioms OR.ShapleyValue.claim_14_4_l_coef
#print axioms OR.ShapleyValue.claim_14_4_l
#print axioms OR.ShapleyValue.proposition_291_3_shapley
#print axioms OR.ShapleyValue.proposition_291_3_unique
#print axioms OR.ShapleyValue.proposition_291_3
#print axioms OR.ShapleyValue.proposition_291_3_existsUnique
#print axioms OR.ShapleyValue.subgame_subgame
#print axioms OR.ShapleyValue.subgame_self
#print axioms OR.ShapleyValue.IsValueOnSubgames
#print axioms OR.ShapleyValue.BalancedContributionsOnSubgames
#print axioms OR.ShapleyValue.IsValue.onSubgames
#print axioms OR.ShapleyValue.HasBalancedContributions.onSubgames
#print axioms OR.ShapleyValue.bcFamily
#print axioms OR.ShapleyValue.isEgalitarianSolution_bcFamily
#print axioms OR.ShapleyValue.claim_14_4_m
#print axioms OR.ShapleyValue.claim_14_4_m_shapley
#print axioms OR.ShapleyValue.shapley_bcFamily_isEgalitarian
#print axioms OR.ShapleyValue.shapley_subgame_eq_shapleyFamily
#print axioms OR.ShapleyValue.shapley_subgame_eq_mwg_subgame
#print axioms OR.ShapleyValue.IsValueOn
#print axioms OR.ShapleyValue.gameAdd
#print axioms OR.ShapleyValue.zeroGame
#print axioms OR.ShapleyValue.gameSum
#print axioms OR.ShapleyValue.tuGame_eq
#print axioms OR.ShapleyValue.SatisfiesADD
#print axioms OR.ShapleyValue.SatisfiesADD.zero
#print axioms OR.ShapleyValue.SatisfiesADD.sum
#print axioms OR.ShapleyValue.nonemptySubsets
#print axioms OR.ShapleyValue.mem_nonemptySubsets
#print axioms OR.ShapleyValue.exerciseB
#print axioms OR.ShapleyValue.IsDummy
#print axioms OR.ShapleyValue.IsInterchangeable
#print axioms OR.ShapleyValue.IsInterchangeableNonempty
#print axioms OR.ShapleyValue.SatisfiesSYM
#print axioms OR.ShapleyValue.SatisfiesDUM
#print axioms OR.ShapleyValue.claim_14_4_n
#print axioms OR.ShapleyValue.claim_14_4_n_axioms
#print axioms OR.ShapleyValue.IsInterchangeable.symm
#print axioms OR.ShapleyValue.IsInterchangeable.singleton
#print axioms OR.ShapleyValue.claim_14_4_o
#print axioms OR.ShapleyValue.unanimityGame
#print axioms OR.ShapleyValue.unanimity_v
#print axioms OR.ShapleyValue.unanimity_null
#print axioms OR.ShapleyValue.unanimity_margContrib_eq_zero
#print axioms OR.ShapleyValue.unanimity_margContrib_eq
#print axioms OR.ShapleyValue.isDummy_of_null
#print axioms OR.ShapleyValue.unanimity_isDummy_of_notMem
#print axioms OR.ShapleyValue.unanimity_interchangeable
#print axioms OR.ShapleyValue.predecessors_subset_erase
#print axioms OR.ShapleyValue.coe_mem_predecessors
#print axioms OR.ShapleyValue.swapOrdering
#print axioms OR.ShapleyValue.swapOrdering_apply
#print axioms OR.ShapleyValue.swapOrderingEquiv
#print axioms OR.ShapleyValue.claim_14_4_q
#print axioms OR.ShapleyValue.shapley_eq_of_interchangeable
#print axioms OR.ShapleyValue.proposition_293_1_sym
#print axioms OR.ShapleyValue.claim_14_4_r
#print axioms OR.ShapleyValue.proposition_293_1_dum
#print axioms OR.ShapleyValue.claim_14_4_s
#print axioms OR.ShapleyValue.proposition_293_1_add
#print axioms OR.ShapleyValue.shapley_isValueOn
#print axioms OR.ShapleyValue.harsanyi
#print axioms OR.ShapleyValue.harsanyi_empty
#print axioms OR.ShapleyValue.powerset_map_labels
#print axioms OR.ShapleyValue.dividend_toMWG
#print axioms OR.ShapleyValue.harsanyi_sum
#print axioms OR.ShapleyValue.claim_14_4_t_exists
#print axioms OR.ShapleyValue.unanimity_inter
#print axioms OR.ShapleyValue.restrictGame
#print axioms OR.ShapleyValue.claim_14_4_t_game
#print axioms OR.ShapleyValue.unanimity_sub
#print axioms OR.ShapleyValue.claim_14_4_t_linearIndependent
#print axioms OR.ShapleyValue.claim_14_4_t_unique
#print axioms OR.ShapleyValue.claim_14_4_t
#print axioms OR.ShapleyValue.claim_14_4_u
#print axioms OR.ShapleyValue.dummyOnly
#print axioms OR.ShapleyValue.isDummy_of_interchangeable
#print axioms OR.ShapleyValue.unanimity_pair_not_dummy
#print axioms OR.ShapleyValue.claim_14_4_u_needs_efficiency
#print axioms OR.ShapleyValue.outsideGame
#print axioms OR.ShapleyValue.value_eq_restrict
#print axioms OR.ShapleyValue.harsanyiPos
#print axioms OR.ShapleyValue.harsanyiNeg
#print axioms OR.ShapleyValue.claim_14_4_v
#print axioms OR.ShapleyValue.claim_14_4_v_game
#print axioms OR.ShapleyValue.claim_14_4_v_value
#print axioms OR.ShapleyValue.proposition_293_1_unique
#print axioms OR.ShapleyValue.proposition_293_1
#print axioms OR.ShapleyValue.MWGIsORDummy
#print axioms OR.ShapleyValue.MWGIsORInterchangeable
#print axioms OR.ShapleyValue.MWGORSym
#print axioms OR.ShapleyValue.MWGORDum
#print axioms OR.ShapleyValue.mwg_null_iff_orDummy
#print axioms OR.ShapleyValue.coopDummy_of_mwgORDum
#print axioms OR.ShapleyValue.mwgORDum_strictly_stronger
#print axioms OR.ShapleyValue.map_swap_of_mwgIsORInterchangeable
#print axioms OR.ShapleyValue.mwgORSym_of_coopSymmetric
#print axioms OR.ShapleyValue.mwgORSym_of_mwgSymmetric
#print axioms OR.ShapleyValue.mwgORSym_not_symmetric
#print axioms OR.ShapleyValue.null_iff_isDummy_zero
#print axioms OR.ShapleyValue.firstOrderings
#print axioms OR.ShapleyValue.firstOrderings_nonempty
#print axioms OR.ShapleyValue.mem_firstOrderings_iff
#print axioms OR.ShapleyValue.card_firstOrderings
#print axioms OR.ShapleyValue.notMem_predecessors_first
#print axioms OR.ShapleyValue.exerciseA
#print axioms OR.ShapleyValue.exercise_294_2_a_value
#print axioms OR.ShapleyValue.exercise_294_2_a_dum
#print axioms OR.ShapleyValue.exercise_294_2_a_add
#print axioms OR.ShapleyValue.exercise_294_2_a_not_sym
#print axioms OR.ShapleyValue.exercise_294_2_b_value
#print axioms OR.ShapleyValue.exercise_294_2_b_sym
#print axioms OR.ShapleyValue.exercise_294_2_b_add
#print axioms OR.ShapleyValue.exercise_294_2_b_not_dum
#print axioms OR.ShapleyValue.dummySet
#print axioms OR.ShapleyValue.exerciseC
#print axioms OR.ShapleyValue.mem_dummySet
#print axioms OR.ShapleyValue.exerciseC_of_mem
#print axioms OR.ShapleyValue.exerciseC_of_notMem
#print axioms OR.ShapleyValue.sum_singletons_of_all_dummies
#print axioms OR.ShapleyValue.exercise_294_2_c_value
#print axioms OR.ShapleyValue.exercise_294_2_c_sym
#print axioms OR.ShapleyValue.exercise_294_2_c_dum
#print axioms OR.ShapleyValue.exerciseC_two
#print axioms OR.ShapleyValue.exercise_294_2_c_not_add
#print axioms OR.ShapleyValue.exercise_294_2_singleton
#print axioms OR.ShapleyValue.claim_14_4_w
#print axioms OR.ShapleyValue.claim_14_4_x_dum
#print axioms OR.ShapleyValue.claim_14_4_x_sym
#print axioms OR.ShapleyValue.claim_14_4_x_add
#print axioms OR.ShapleyValue.claim_14_4_o_printed_false
#print axioms OR.ShapleyValue.shapley_eq_intSum
#print axioms OR.ShapleyValue.shapley_eq_of_intSum_eq
#print axioms OR.ShapleyValue.card_predecessors
#print axioms OR.ShapleyValue.shapley_eq_avg_card
#print axioms OR.ShapleyValue.sum_eq_sum_univ_ite
#print axioms OR.ShapleyValue.wmGame_interchangeable
#print axioms OR.ShapleyValue.wm294Weight
#print axioms OR.ShapleyValue.wm294
#print axioms OR.ShapleyValue.wm294Int
#print axioms OR.ShapleyValue.wm294_v
#print axioms OR.ShapleyValue.example_294_1_a_subsets
#print axioms OR.ShapleyValue.example_294_1_a
#print axioms OR.ShapleyValue.example_294_1_shapley
#print axioms OR.ShapleyValue.ex294Coalition
#print axioms OR.ShapleyValue.ex294CoefInt
#print axioms OR.ShapleyValue.ex294Coef
#print axioms OR.ShapleyValue.example_294_1_b
#print axioms OR.ShapleyValue.example_294_1_c
#print axioms OR.ShapleyValue.market294
#print axioms OR.ShapleyValue.market294Int
#print axioms OR.ShapleyValue.market294_v
#print axioms OR.ShapleyValue.example_294_3_worths
#print axioms OR.ShapleyValue.example_294_3_seller
#print axioms OR.ShapleyValue.example_294_3_a
#print axioms OR.ShapleyValue.example_294_3_b
#print axioms OR.ShapleyValue.zamir
#print axioms OR.ShapleyValue.zamirInt
#print axioms OR.ShapleyValue.zamir_v
#print axioms OR.ShapleyValue.exercise_295_1_a
#print axioms OR.ShapleyValue.exercise_295_1_b
#print axioms OR.ShapleyValue.exercise_295_1_c
#print axioms OR.ShapleyValue.prodGame_N
#print axioms OR.ShapleyValue.prodGame_v
#print axioms OR.ShapleyValue.prodGame_v_N
#print axioms OR.ShapleyValue.prodGame_v_insert_worker
#print axioms OR.ShapleyValue.prodGame_interchangeable
#print axioms OR.ShapleyValue.exercise_295_2_a_capitalist
#print axioms OR.ShapleyValue.exercise_295_2_a_capitalist_book
#print axioms OR.ShapleyValue.exercise_295_2_a_worker
#print axioms OR.ShapleyValue.exercise_295_2_a
#print axioms OR.ShapleyValue.exercise_295_2_b_iff
#print axioms OR.ShapleyValue.prodF
#print axioms OR.ShapleyValue.prodF_book
#print axioms OR.ShapleyValue.prod295
#print axioms OR.ShapleyValue.prod295_shapley
#print axioms OR.ShapleyValue.exercise_295_2_b
#print axioms OR.ShapleyValue.shapley_eq_prodNucPoint_one
#print axioms OR.ShapleyValue.exercise_295_2_c_one
#print axioms OR.ShapleyValue.exercise_295_2_c_differ
#print axioms OR.ShapleyValue.partyWeight
#print axioms OR.ShapleyValue.partyGame
#print axioms OR.ShapleyValue.partyWeight_sum
#print axioms OR.ShapleyValue.example_295_3_margContrib
#print axioms OR.ShapleyValue.example_295_3_ordering
#print axioms OR.ShapleyValue.example_295_3
#print axioms OR.ShapleyValue.example_295_3_book
#print axioms OR.ShapleyValue.example_295_3_count
#print axioms OR.ShapleyValue.example_295_3_small
#print axioms OR.ShapleyValue.partyGame_three
#print axioms OR.ShapleyValue.example_295_3_aunt
#print axioms OR.ShapleyValue.exercise_295_5
#print axioms OR.ShapleyValue.lim_card_inter_eq_sum
#print axioms OR.ShapleyValue.lim_card_powersetCard_mem
#print axioms OR.ShapleyValue.lim_card_powersetCard_mem_two
#print axioms OR.ShapleyValue.lim_sum_card_inter
#print axioms OR.ShapleyValue.lim_sum_card_inter_sq
#print axioms OR.ShapleyValue.lim_var_bound
#print axioms OR.ShapleyValue.lim_chebyshev
#print axioms OR.ShapleyValue.lim_card_inter_add
#print axioms OR.ShapleyValue.example_294_4_a_seller
#print axioms OR.ShapleyValue.example_294_4_a_buyer
#print axioms OR.ShapleyValue.example_294_4_a
#print axioms OR.ShapleyValue.lim_choose_mul_weight
#print axioms OR.ShapleyValue.lim_sum_weights
#print axioms OR.ShapleyValue.lim_one_sub_shapley_seller
#print axioms OR.ShapleyValue.lim_shapley_seller_le_one
#print axioms OR.ShapleyValue.example_294_4_b_bound
#print axioms OR.ShapleyValue.lim_market_eventually
#print axioms OR.ShapleyValue.example_294_4_b
#print axioms OR.ShapleyValue.lim_buyers_interchangeable
#print axioms OR.ShapleyValue.lim_shapley_buyer_nonneg
#print axioms OR.ShapleyValue.example_294_4_b_buyer
#print axioms OR.ShapleyValue.marketBuyers
#print axioms OR.ShapleyValue.marketSellers
#print axioms OR.ShapleyValue.market_facts
#print axioms OR.ShapleyValue.example_294_4_b_tendsto
#print axioms OR.ShapleyValue.parlWeight
#print axioms OR.ShapleyValue.parlGame
#print axioms OR.ShapleyValue.parlSmall
#print axioms OR.ShapleyValue.parlSmall_card
#print axioms OR.ShapleyValue.zero_notMem_parlSmall
#print axioms OR.ShapleyValue.one_notMem_parlSmall
#print axioms OR.ShapleyValue.parlWeight_small
#print axioms OR.ShapleyValue.parlWeight_large
#print axioms OR.ShapleyValue.parl_sum_small
#print axioms OR.ShapleyValue.parl_quota_iff
#print axioms OR.ShapleyValue.parl_strict_iff
#print axioms OR.ShapleyValue.parl_sum
#print axioms OR.ShapleyValue.parlGame_v_eq_one_iff
#print axioms OR.ShapleyValue.exercise_295_4_tie
#print axioms OR.ShapleyValue.parl_margContrib_small
#print axioms OR.ShapleyValue.parl_margContrib_large
#print axioms OR.ShapleyValue.lim_sum_powerset_card
#print axioms OR.ShapleyValue.exercise_295_4_formula
#print axioms OR.ShapleyValue.lim_sum_range_succ
#print axioms OR.ShapleyValue.lim_sum_range_rev
#print axioms OR.ShapleyValue.exercise_295_4_even
#print axioms OR.ShapleyValue.exercise_295_4_odd
#print axioms OR.ShapleyValue.exercise_295_4_a_bound
#print axioms OR.ShapleyValue.exercise_295_4_a
#print axioms OR.ShapleyValue.parl_shapley_one_eq
#print axioms OR.ShapleyValue.exercise_295_4_a_one
#print axioms OR.ShapleyValue.parl_sum_small_shapley
#print axioms OR.ShapleyValue.exercise_295_4_b_merged
#print axioms OR.ShapleyValue.exercise_295_4_b
#print axioms OR.ShapleyValue.exercise_295_4_b_small
#print axioms OR.ShapleyValue.exercise_295_4_b_limit
#print axioms OR.ShapleyValue.avgProposal
#print axioms OR.ShapleyValue.rejectValue
#print axioms OR.ShapleyValue.proposerRejectValue
#print axioms OR.ShapleyValue.IsHMCFamily
#print axioms OR.ShapleyValue.proposerPayoff
#print axioms OR.ShapleyValue.responderPayoff
#print axioms OR.ShapleyValue.sum_avgProposal
#print axioms OR.ShapleyValue.proposer_payoff_eq
#print axioms OR.ShapleyValue.exercise_296_1_a_accepted
#print axioms OR.ShapleyValue.exercise_296_1_a_responder
#print axioms OR.ShapleyValue.exercise_296_1_a_proposer
#print axioms OR.ShapleyValue.exercise_296_1_a_value
#print axioms OR.ShapleyValue.shapley_hmc_recursion
#print axioms OR.ShapleyValue.hmcShapleyFamily
#print axioms OR.ShapleyValue.shapley_sum_erase
#print axioms OR.ShapleyValue.hmcShapleyFamily_self
#print axioms OR.ShapleyValue.avgProposal_hmcShapleyFamily
#print axioms OR.ShapleyValue.exercise_296_1_b
#print axioms OR.ShapleyValue.exercise_296_1_c
#print axioms OR.ShapleyValue.exercise_296_1_d
#print axioms OR.ShapleyValue.exercise_296_1_d_tendsto
#print axioms OR.ShapleyValue.exercise_296_1_e_unique
#print axioms OR.ShapleyValue.RPEvent
#print axioms OR.ShapleyValue.RPEvent.mk
#print axioms OR.ShapleyValue.RPEvent.active
#print axioms OR.ShapleyValue.RPEvent.proposer
#print axioms OR.ShapleyValue.RPEvent.offer
#print axioms OR.ShapleyValue.RPEvent.answers
#print axioms OR.ShapleyValue.RPEvent.stay
#print axioms OR.ShapleyValue.RPStrategy
#print axioms OR.ShapleyValue.RPStrategy.mk
#print axioms OR.ShapleyValue.RPStrategy.propose
#print axioms OR.ShapleyValue.RPStrategy.respond
#print axioms OR.ShapleyValue.rpOutcome
#print axioms OR.ShapleyValue.rpPay
#print axioms OR.ShapleyValue.rpStationary
#print axioms OR.ShapleyValue.rpStatValue
#print axioms OR.ShapleyValue.rp_proposer_node
#print axioms OR.ShapleyValue.rp_responder_node
#print axioms OR.ShapleyValue.rp_deviation_le
#print axioms OR.ShapleyValue.rpPay_stationary
#print axioms OR.ShapleyValue.rpTail
#print axioms OR.ShapleyValue.rpTail_mem
#print axioms OR.ShapleyValue.rpTail_tendsto
#print axioms OR.ShapleyValue.rpPay_le_of_fallback
#print axioms OR.ShapleyValue.rp_deviation_eventually
#print axioms OR.ShapleyValue.rp_deviation_eventually_zero
#print axioms OR.ShapleyValue.exercise_296_1_a_spe
#print axioms OR.ShapleyValue.exercise_296_1_c_spe
#print axioms OR.ShapleyValue.exercise_296_1_a_needs_superadditive
#print axioms OR.ShapleyValue.rpRejectVal
#print axioms OR.ShapleyValue.rpValFn
#print axioms OR.ShapleyValue.IsRPStationary
#print axioms OR.ShapleyValue.IsRPValue
#print axioms OR.ShapleyValue.IsRPProposerOptimal
#print axioms OR.ShapleyValue.IsRPSeqResponderOptimal
#print axioms OR.ShapleyValue.IsRPSimResponderOptimal
#print axioms OR.ShapleyValue.IsRPStationarySPE
#print axioms OR.ShapleyValue.rpValueFamily
#print axioms OR.ShapleyValue.rpPay_one_eq
#print axioms OR.ShapleyValue.rpOutcome_congr
#print axioms OR.ShapleyValue.rpPay_value_const
#print axioms OR.ShapleyValue.rpPay_tendsto_value
#print axioms OR.ShapleyValue.rpStationary_isStationarySPE
#print axioms OR.ShapleyValue.rpStationary_isSimResponderOptimal
#print axioms OR.ShapleyValue.rpSeq_all_accept
#print axioms OR.ShapleyValue.rpSeq_proposer_ge
#print axioms OR.ShapleyValue.rpSeq_outcome
#print axioms OR.ShapleyValue.rpSeq_efficient_step
#print axioms OR.ShapleyValue.rpSeq_efficient
#print axioms OR.ShapleyValue.exercise_296_1_e
#print axioms OR.ShapleyValue.exercise_296_1_e_stationary
#print axioms OR.ShapleyValue.rpSimGame
#print axioms OR.ShapleyValue.rpSimProfile
#print axioms OR.ShapleyValue.rpSim_v
#print axioms OR.ShapleyValue.rpSim_v_zero
#print axioms OR.ShapleyValue.rpSim_v_univ
#print axioms OR.ShapleyValue.rpSim_v_nonneg
#print axioms OR.ShapleyValue.rpSim_outcome
#print axioms OR.ShapleyValue.rpSim_reject3
#print axioms OR.ShapleyValue.rpSim_term
#print axioms OR.ShapleyValue.exercise_296_1_e_simultaneous_false
#print axioms OR.ShapleyValue.exercise_296_1_e_simultaneous_not_seq
