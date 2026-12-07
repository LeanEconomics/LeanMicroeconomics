/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORShapleyValue.Examples
import Mathlib.Topology.Algebra.Ring.Real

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
