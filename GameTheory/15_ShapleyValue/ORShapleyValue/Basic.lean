/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORCore.Basic
import MWGCoreFoundations.ShapleyValue
import Mathlib.Algebra.BigOperators.Expect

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
