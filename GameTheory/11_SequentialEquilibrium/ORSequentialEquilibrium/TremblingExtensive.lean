/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.OneDeviation
import ORSequentialEquilibrium.TremblingStrategic

/-!
# Trembling hand perfect equilibrium of extensive games (O&R, §12.5.2, pp. 250-253)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.5.2 "Extensive Games"
(pp. 250-253): the general results. Games are project 10's finite extensive games with imperfect
information (`ImperfectGameForm`); `T = F.toMWG hfin h0 u` is the MWG tree of the game, and the
agent strategic form is MWG's agent normal form `agentNF T` (one agent per information set of a
player, with its owner's payoff).

* **Claim 12.5.m** (pp. 250-251): `behavOfAgent` and `agentOfBehav` translate mixed profiles of
  the agent strategic form and behavioral profiles into each other; `claim_12_5_m`: they are
  inverse bijections and each agent's payoff is its owner's expected payoff (no
  absent-mindedness; MWG's `agentNF_mixedPayoff`).
* **Definition 251.1**: `IsTHPExt` (a behavioral profile corresponding to a trembling hand perfect
  equilibrium of the agent strategic form in the sense of Definition 248.1, `IsTHPE`);
  `definition_251_1`: it is MWG's Definition 9.BB.1 (`IsEFTHP`) on `T`; `isTHPExt_iff_seq`: the
  unfolded form with completely mixed behavioral profiles `βᵏ → β` and agent best responses
  (`agentUpdate`, `IsActionDist`).
* **Proposition 251.2**: `proposition_251_2` (MWG's `isSequentialEq_of_isEFTHP` through the
  bridges), with chance moves of full support (`ChanceFullSupport`).
* **Corollary 253.2**: `corollary_253_2_thp` (existence of a trembling hand perfect equilibrium,
  no hypothesis; MWG's `exists_isEFTHP`), `corollary_253_2` (and a sequential equilibrium, with
  perfect recall and chance moves of full support).
* **Claim 12.5.o** (p. 251): `claim_12_5_o`, every Nash equilibrium under which all information
  sets are reached (as in a game with simultaneous moves) is the profile of a sequential
  equilibrium (MWG version `isSequentialEq_of_isNashB_of_reached`: Proposition 9.C.1 and
  consistency along uniform trembles `trembleUniform`).
* Tools for the examples: `agentUpdate_self`, `agentUpdate_of_ne_set`, `agentUpdate_of_ne`,
  `agent_zero_of_lt`, `agent_br_of_support`, `isActionDist_pure`, `two_action_zero`,
  `ofLists_noAbsentMindedness`, `ofLists_hasPerfectRecall`, `ofChance_hasPerfectRecall`,
  `chanceFullSupport_of_noChance`, `ofChance_isBeliefs_one`.

## Departures

* Proposition 251.2 and the sequential-equilibrium part of Corollary 253.2 assume chance moves of
  full support (see `TremblingExtensive2` for the counterexamples and docs/corrections.md).
* Claim 12.5.o is stated with the hypothesis that every information set (and every history of
  chance) is reached with positive probability; in a game with simultaneous moves this holds.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation MWG.NoncooperativeGames
  MWG.NoncooperativeGames.ExtensiveForm MWG.SimultaneousMoveGames MWG.DynamicGames
  OR.MixedCorrelatedEvolutionary Function Filter Topology

/-! ### The agent strategic form of a MWG tree -/

variable {A I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I] [DecidableEq H]
  [Fintype H]

/-- A probability distribution on the choices available at the information set `k`. -/
def IsMoveDist (G : ExtensiveForm I A H) (k : H) (d : A → ℝ) : Prop :=
  (∀ a, 0 ≤ d a) ∧ (∀ a, a ∉ G.avail k → d a = 0) ∧ ∑ a ∈ G.avail k, d a = 1

/-- The mixed strategy of agent `ag` (a vector on its pure strategies, which are the choices at
its information set) given by the move probabilities `d`. -/
def agentMixedOfMoves (G : ExtensiveForm I A H) (ag : Agent G) (d : A → ℝ) :
    (agentForm G).PureStrategy ag → ℝ :=
  fun s => d (s (agentSelf G ag)).1

/-- The mixed profile of the agent normal form read off the moves `f` at the agents' sets. -/
def agentMixedOf (G : ExtensiveForm I A H) (f : H → A → ℝ) :
    (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ :=
  fun ag => agentMixedOfMoves G ag (f ag.1)

/-- The move probabilities at its information set of a mixed strategy `τ` of agent `ag`. -/
def agentMoves (G : ExtensiveForm I A H) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) : A → ℝ :=
  fun a => if ha : a ∈ G.avail ag.1 then τ (agentPure G ag ⟨a, ha⟩) else 0

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
theorem agentMoves_agentMixedOfMoves (G : ExtensiveForm I A H) (ag : Agent G) {d : A → ℝ}
    (hd : ∀ a, a ∉ G.avail ag.1 → d a = 0) : agentMoves G ag (agentMixedOfMoves G ag d) = d := by
  funext a
  unfold agentMoves
  split_ifs with ha
  · rfl
  · exact (hd a ha).symm

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
theorem agentMixedOfMoves_agentMoves (G : ExtensiveForm I A H) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) :
    agentMixedOfMoves G ag (agentMoves G ag τ) = τ := by
  funext s
  have hm : (s (agentSelf G ag)).1 ∈ G.avail ag.1 := (s (agentSelf G ag)).2
  unfold agentMixedOfMoves agentMoves
  simp only [hm, ↓reduceDIte]
  exact congrArg τ ((agentEquiv G ag).right_inv s)

omit [DecidableEq A] [Fintype A] [DecidableEq I] in
theorem isMixedStrategy_agentMixedOfMoves (G : ExtensiveForm I A H) (ag : Agent G)
    {d : A → ℝ} (hd : IsMoveDist G ag.1 d) : IsMixedStrategy (agentMixedOfMoves G ag d) := by
  refine ⟨fun s => hd.1 _, ?_⟩
  calc ∑ s, agentMixedOfMoves G ag d s
      = ∑ x, agentMixedOfMoves G ag d (agentEquiv G ag x) :=
        (Equiv.sum_comp (agentEquiv G ag) _).symm
    _ = ∑ x : {a // a ∈ G.avail ag.1}, d x.1 := rfl
    _ = 1 := by rw [Finset.sum_coe_sort]; exact hd.2.2

omit [Fintype A] [DecidableEq I] in
theorem isMoveDist_agentMoves (G : ExtensiveForm I A H) (ag : Agent G)
    {τ : (agentForm G).PureStrategy ag → ℝ} (hτ : IsMixedStrategy τ) :
    IsMoveDist G ag.1 (agentMoves G ag τ) := by
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold agentMoves
    split_ifs
    · exact hτ.1 _
    · exact le_rfl
  · unfold agentMoves
    simp only [ha, ↓reduceDIte]
  · rw [← hτ.2, ← Equiv.sum_comp (agentEquiv G ag), ← Finset.sum_coe_sort]
    refine Fintype.sum_congr _ _ fun a => ?_
    unfold agentMoves
    simp only [a.2, ↓reduceDIte]
    rfl

omit [Fintype A] [DecidableEq I] [Fintype H] in
/-- The agent profile of `σ` with agent `ag` switched to `τ`. -/
theorem assemble_agentProfile_update' (G : ExtensiveForm I A H)
    (σ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) :
    G.assemble (agentProfile G (Function.update σ ag τ)) =
      Function.update (G.assemble (agentProfile G σ)) ag.1 (agentMoves G ag τ) := by
  funext k a
  by_cases hk : k = ag.1
  · subst hk
    rw [Function.update_self, assemble_agentProfile_apply, Function.update_self]
    rfl
  · rw [Function.update_of_ne hk]
    cases hp : G.player k with
    | none => rw [G.assemble_of_none _ hp, G.assemble_of_none _ hp]
    | some j =>
      have hne : G.player k ≠ none := by rw [hp]; simp
      have hag : (⟨k, hne⟩ : Agent G) ≠ ag := fun h => hk (congrArg Subtype.val h)
      rw [G.assemble_of_some _ hp, G.assemble_of_some _ hp]
      simp [agentProfile, hne, agentBeh, Function.update_of_ne hag]

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
/-- The agent profile of the agent mixed profile read off `f` has the moves of `f` at every
personal information set. -/
theorem assemble_agentProfile_agentMixedOf (G : ExtensiveForm I A H) {f : H → A → ℝ}
    (hf : ∀ k, G.player k ≠ none → ∀ a, a ∉ G.avail k → f k a = 0) {k : H}
    (hk : G.player k ≠ none) : G.assemble (agentProfile G (agentMixedOf G f)) k = f k := by
  funext a
  rw [assemble_agentProfile_apply G _ ⟨k, hk⟩ a]
  split_ifs with ha
  · rfl
  · exact (hf k hk a ha).symm

omit [Fintype A] [DecidableEq I] [DecidableEq H] [Fintype H] in
/-- Reading off the moves of an agent profile gives back the agent mixed profile. -/
theorem agentMixedOf_assemble_agentProfile (G : ExtensiveForm I A H)
    (σ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ) :
    agentMixedOf G (G.assemble (agentProfile G σ)) = σ := by
  funext ag
  have e : G.assemble (agentProfile G σ) ag.1 = agentMoves G ag (σ ag) := by
    funext a
    rw [assemble_agentProfile_apply]
    rfl
  rw [agentMixedOf, e, agentMixedOfMoves_agentMoves]

omit [DecidableEq I] in
/-- **Appendix 9.B** (MWG, p. 299). Best responses of an agent in the agent normal form: the
agent's mixed payoff after switching to `τ` is the owner's payoff when the moves at the agent's
set are replaced by those of `τ` (no absent-mindedness). -/
theorem agentNF_mixedPayoff_update (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) {σ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ}
    (hσ : ∀ ag, IsMixedStrategy (σ ag)) (ag : Agent G)
    {τ : (agentForm G).PureStrategy ag → ℝ} (hτ : IsMixedStrategy τ) :
    (agentNF G).mixedPayoff (Function.update σ ag τ) ag =
      cont G (Function.update (G.assemble (agentProfile G σ)) ag.1 (agentMoves G ag τ)) []
        (owner G ag) := by
  have hm : ∀ ag', IsMixedStrategy (Function.update σ ag τ ag') := by
    intro ag'
    by_cases h : ag' = ag
    · subst h
      rw [Function.update_self]
      exact hτ
    · rw [Function.update_of_ne h]
      exact hσ ag'
  rw [agentNF_mixedPayoff G hNA hm, assemble_agentProfile_update']

omit [DecidableEq I] in
/-- **Appendix 9.B** (MWG, p. 299). A best response of an agent in the agent normal form,
written with the moves at its information set. -/
theorem agent_isBestResponse_iff (G : ExtensiveForm I A H)
    (hNA : G.NoAbsentMindedness) {ρ : (ag : Agent G) → (agentForm G).PureStrategy ag → ℝ}
    (hρ : ∀ ag, IsMixedStrategy (ρ ag)) (ag : Agent G)
    (τ : (agentForm G).PureStrategy ag → ℝ) :
    IsBestResponse (agentNF G) ag τ ρ ↔ IsMixedStrategy τ ∧ ∀ d, IsMoveDist G ag.1 d →
      cont G (Function.update (G.assemble (agentProfile G ρ)) ag.1 d) [] (owner G ag) ≤
        cont G (Function.update (G.assemble (agentProfile G ρ)) ag.1 (agentMoves G ag τ)) []
          (owner G ag) := by
  constructor
  · rintro ⟨hτ, h⟩
    refine ⟨hτ, fun d hd => ?_⟩
    have h1 := h _ (isMixedStrategy_agentMixedOfMoves G ag hd)
    rw [agentNF_mixedPayoff_update G hNA hρ ag (isMixedStrategy_agentMixedOfMoves G ag hd),
      agentNF_mixedPayoff_update G hNA hρ ag hτ, agentMoves_agentMixedOfMoves G ag hd.2.1] at h1
    exact h1
  · rintro ⟨hτ, h⟩
    refine ⟨hτ, fun τ' hτ' => ?_⟩
    rw [agentNF_mixedPayoff_update G hNA hρ ag hτ', agentNF_mixedPayoff_update G hNA hρ ag hτ]
    exact h _ (isMoveDist_agentMoves G ag hτ')

end OR.SequentialEquilibrium

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.SimultaneousMoveGames MWG.DynamicGames OR.MixedCorrelatedEvolutionary Function Filter
  Topology

/-! ### The agent strategic form of an O&R game (claim 12.5.m) -/

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- The agent of the information set `S` of player `j`: the personal information set of the
MWG tree of `F` corresponding to `S`. -/
noncomputable def agentOf {j : N} (S : F.InfoSet j) : Agent (F.toMWG hfin h0 u) :=
  ⟨(F.toMWGInfoSet hfin h0 u j S).1, by rw [(F.toMWGInfoSet hfin h0 u j S).2]; simp⟩

omit [DecidableEq N] in
/-- The agent of an information set of `j` belongs to `j`. -/
theorem owner_agentOf {j : N} (S : F.InfoSet j) :
    owner (F.toMWG hfin h0 u) (agentOf F hfin h0 u S) = j := by
  have h := player_owner (F.toMWG hfin h0 u) (agentOf F hfin h0 u S)
  have e : (F.toMWG hfin h0 u).player (agentOf F hfin h0 u S).1 = some j :=
    (F.toMWGInfoSet hfin h0 u j S).2
  rw [e] at h
  exact (Option.some_injective _ h).symm

omit [DecidableEq N] in
/-- Every agent is the agent of an information set. -/
theorem exists_agentOf (ag : Agent (F.toMWG hfin h0 u)) :
    ∃ j, ∃ S : F.InfoSet j, agentOf F hfin h0 u S = ag := by
  refine ⟨owner _ ag, (F.toMWGInfoSet hfin h0 u _).symm ⟨ag.1, player_owner _ ag⟩,
    Subtype.ext ?_⟩
  change ((F.toMWGInfoSet hfin h0 u _) ((F.toMWGInfoSet hfin h0 u _).symm
    ⟨ag.1, player_owner _ ag⟩)).1 = ag.1
  rw [Equiv.apply_symm_apply]

/-- **Claim** (O&R, §12.5.2, p. 251). The behavioral profile `β` corresponding to a mixed profile
`σ` of the agent strategic form: `βᵢ(Iᵢ)` is the mixed strategy of player `i`'s agent at `Iᵢ`. -/
noncomputable def behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ) :
    (j : N) → F.InfoSet j → A → ℝ :=
  fun _ S => agentMoves (F.toMWG hfin h0 u) (agentOf F hfin h0 u S) (σ (agentOf F hfin h0 u S))

/-- The mixed profile of the agent strategic form corresponding to a behavioral profile. -/
noncomputable def agentOfBehav (β : (j : N) → F.InfoSet j → A → ℝ) :
    (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ :=
  agentMixedOf (F.toMWG hfin h0 u)
    ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j))

omit [DecidableEq N] in
theorem toMWGBeh_behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ)
    {j : N} {k : F.BridgeLabel hfin} (hk : (F.toMWG hfin h0 u).player k = some j) :
    F.toMWGBeh hfin h0 u (behavOfAgent F hfin h0 u σ j) k =
      agentProfile (F.toMWG hfin h0 u) σ j k := by
  have hne : (F.toMWG hfin h0 u).player k ≠ none := by rw [hk]; simp
  have hag : agentOf F hfin h0 u ((F.toMWGInfoSet hfin h0 u j).symm ⟨k, hk⟩) = ⟨k, hne⟩ :=
    Subtype.ext (by
      change ((F.toMWGInfoSet hfin h0 u j) ((F.toMWGInfoSet hfin h0 u j).symm ⟨k, hk⟩)).1 = k
      rw [Equiv.apply_symm_apply])
  funext a
  rw [F.toMWGBeh_of hfin h0 u _ hk]
  unfold behavOfAgent
  rw [hag]
  simp [agentProfile, hne, agentBeh, agentMoves]

omit [DecidableEq N] in
/-- The moves of the behavioral profile of `σ` are those of MWG's `agentProfile σ`. -/
theorem assemble_behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ) :
    (F.toMWG hfin h0 u).assemble (fun j => F.toMWGBeh hfin h0 u (behavOfAgent F hfin h0 u σ j)) =
      (F.toMWG hfin h0 u).assemble (agentProfile (F.toMWG hfin h0 u) σ) :=
  assemble_congr_of fun _ _ hk => toMWGBeh_behavOfAgent F hfin h0 u σ hk

omit [DecidableEq N] in
/-- **Claim** (O&R, §12.5.2, p. 251). Going from a behavioral profile to the agent strategic
form and back is the identity. -/
theorem behavOfAgent_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (hβ : ∀ j, F.IsBehavioral j (β j)) :
    behavOfAgent F hfin h0 u (agentOfBehav F hfin h0 u β) = β := by
  funext j S
  have e : (F.toMWG hfin h0 u).assemble (fun j => F.toMWGBeh hfin h0 u (β j))
      (F.toMWGInfoSet hfin h0 u j S).1 = β j S := by
    funext a
    rw [(F.toMWG hfin h0 u).assemble_of_some _ (F.toMWGInfoSet hfin h0 u j S).2]
    exact F.toMWGBeh_toMWGInfoSet hfin h0 u (β j) S a
  have hd : ∀ a, a ∉ (F.toMWG hfin h0 u).avail (agentOf F hfin h0 u S).1 → β j S a = 0 :=
    fun a ha => (hβ j S).2.1 a fun ha' => ha ((F.actionsAt_iff_avail hfin h0 u S a).mp ha')
  change agentMoves _ (agentOf F hfin h0 u S) (agentMixedOfMoves _ (agentOf F hfin h0 u S)
    ((F.toMWG hfin h0 u).assemble (fun j => F.toMWGBeh hfin h0 u (β j))
      (F.toMWGInfoSet hfin h0 u j S).1)) = β j S
  rw [e]
  exact agentMoves_agentMixedOfMoves _ _ hd

omit [DecidableEq N] in
/-- **Claim** (O&R, §12.5.2, p. 251). Going from a mixed profile of the agent strategic form to
behavioral strategies and back is the identity. -/
theorem agentOfBehav_behavOfAgent
    (σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ) :
    agentOfBehav F hfin h0 u (behavOfAgent F hfin h0 u σ) = σ := by
  unfold agentOfBehav
  rw [assemble_behavOfAgent, agentMixedOf_assemble_agentProfile]

omit [DecidableEq N] in
/-- Mixed strategies of the agents give behavioral strategies. -/
theorem isBehavioral_behavOfAgent
    {σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    (hσ : ∀ ag, IsMixedStrategy (σ ag)) (j : N) :
    F.IsBehavioral j (behavOfAgent F hfin h0 u σ j) := by
  rw [F.isBehavioral_iff_toMWGBeh hfin h0 u]
  intro k hk
  rw [toMWGBeh_behavOfAgent F hfin h0 u σ hk]
  exact isBehaviorProfile_agentProfile _ hσ j k hk

omit [DecidableEq N] in
/-- Behavioral strategies give mixed strategies of the agents. -/
theorem isMixedStrategy_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (hβ : ∀ j, F.IsBehavioral j (β j)) (ag : Agent (F.toMWG hfin h0 u)) :
    IsMixedStrategy (agentOfBehav F hfin h0 u β ag) := by
  have hp := player_owner (F.toMWG hfin h0 u) ag
  have hb := (F.isBehavioral_iff_toMWGBeh hfin h0 u _).mp (hβ (owner _ ag)) ag.1 hp
  refine isMixedStrategy_agentMixedOfMoves _ ag ?_
  rw [(F.toMWG hfin h0 u).assemble_of_some _ hp]
  exact hb

omit [DecidableEq N] in
/-- **Claim** (O&R, §12.5.2, pp. 250-251), the agent strategic form: the mixed profiles of the
agent strategic form (MWG's agent normal form `agentNF` of the tree of `F`) correspond one to one
to the behavioral profiles of `F` (`behavOfAgent`, `agentOfBehav`), and each agent's payoff is
the expected payoff of the player who owns it (no absent-mindedness). -/
theorem claim_12_5_m (hNA : F.NoAbsentMindedness) :
    (∀ σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ,
      (∀ ag, IsMixedStrategy (σ ag)) →
        (∀ j, F.IsBehavioral j (behavOfAgent F hfin h0 u σ j)) ∧
        agentOfBehav F hfin h0 u (behavOfAgent F hfin h0 u σ) = σ ∧
        ∀ ag, (agentNF (F.toMWG hfin h0 u)).mixedPayoff σ ag =
          F.behavPayoff hfin h0 u (behavOfAgent F hfin h0 u σ) (owner _ ag)) ∧
    ∀ β : (j : N) → F.InfoSet j → A → ℝ, (∀ j, F.IsBehavioral j (β j)) →
      (∀ ag, IsMixedStrategy (agentOfBehav F hfin h0 u β ag)) ∧
        behavOfAgent F hfin h0 u (agentOfBehav F hfin h0 u β) = β := by
  refine ⟨fun σ hσ => ⟨isBehavioral_behavOfAgent F hfin h0 u hσ,
    agentOfBehav_behavOfAgent F hfin h0 u σ, fun ag => ?_⟩, fun β hβ =>
    ⟨isMixedStrategy_agentOfBehav F hfin h0 u hβ, behavOfAgent_agentOfBehav F hfin h0 u hβ⟩⟩
  rw [agentNF_mixedPayoff _ ((F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA) hσ ag,
    behavPayoff_eq_cont, assemble_behavOfAgent]

omit [DecidableEq N] in
/-- Completely mixed agents give a completely mixed behavioral profile. -/
theorem isCompletelyMixed_behavOfAgent
    {ρ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    (hρ : ∀ ag, IsTotallyMixed (ρ ag)) : IsCompletelyMixed F (behavOfAgent F hfin h0 u ρ) := by
  refine ⟨isBehavioral_behavOfAgent F hfin h0 u fun ag => (hρ ag).1, fun j S a ha => ?_⟩
  have ha' : a ∈ (F.toMWG hfin h0 u).avail (agentOf F hfin h0 u S).1 :=
    (F.actionsAt_iff_avail hfin h0 u S a).mp ha
  unfold behavOfAgent agentMoves
  simp only [ha', ↓reduceDIte]
  exact (hρ _).2 _

omit [DecidableEq N] in
/-- A completely mixed behavioral profile gives completely mixed agents. -/
theorem isTotallyMixed_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (h : IsCompletelyMixed F β) (ag : Agent (F.toMWG hfin h0 u)) :
    IsTotallyMixed (agentOfBehav F hfin h0 u β ag) := by
  refine ⟨isMixedStrategy_agentOfBehav F hfin h0 u h.1 ag, fun s => ?_⟩
  have hp := player_owner (F.toMWG hfin h0 u) ag
  unfold agentOfBehav agentMixedOf agentMixedOfMoves
  rw [(F.toMWG hfin h0 u).assemble_of_some _ hp]
  exact ((claim_12_2_i F hfin h0 u β).mp h).2 _ _ hp _ (s (agentSelf _ ag)).2

omit [DecidableEq N] in
theorem tendsto_behavOfAgent
    {ρ : ℕ → (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    {σ : (ag : Agent (F.toMWG hfin h0 u)) → (agentForm (F.toMWG hfin h0 u)).PureStrategy ag → ℝ}
    (h : Tendsto ρ atTop (𝓝 σ)) :
    Tendsto (fun n => behavOfAgent F hfin h0 u (ρ n)) atTop (𝓝 (behavOfAgent F hfin h0 u σ)) := by
  refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun a => ?_
  unfold behavOfAgent agentMoves
  split_ifs
  · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h _) _
  · exact tendsto_const_nhds

omit [DecidableEq N] in
theorem tendsto_agentOfBehav {βs : ℕ → (j : N) → F.InfoSet j → A → ℝ}
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : Tendsto βs atTop (𝓝 β)) :
    Tendsto (fun n => agentOfBehav F hfin h0 u (βs n)) atTop (𝓝 (agentOfBehav F hfin h0 u β)) :=
  tendsto_pi_nhds.2 fun ag => tendsto_pi_nhds.2 fun _ =>
    tendsto_assemble _ (tendsto_toMWGBeh F hfin h0 u h) ag.1 _

omit [DecidableEq N] in
/-- The moves of the agent profile of a behavioral profile. -/
theorem assemble_agentProfile_agentOfBehav {β : (j : N) → F.InfoSet j → A → ℝ}
    (hβ : ∀ j, F.IsBehavioral j (β j)) :
    (F.toMWG hfin h0 u).assemble (agentProfile (F.toMWG hfin h0 u) (agentOfBehav F hfin h0 u β)) =
      (F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j) := by
  rw [← assemble_behavOfAgent, behavOfAgent_agentOfBehav F hfin h0 u hβ]

open Classical in
/-- The profile `β` with the agent of player `j`'s information set `S` switched to the
distribution `b` (the other agents of `j` unchanged). -/
noncomputable def agentUpdate (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) : (i : N) → F.InfoSet i → A → ℝ :=
  update β j (update (β j) S b)

theorem assemble_agentUpdate (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) :
    (F.toMWG hfin h0 u).assemble (fun i => F.toMWGBeh hfin h0 u (agentUpdate F β j S b i)) =
      Function.update ((F.toMWG hfin h0 u).assemble fun i => F.toMWGBeh hfin h0 u (β i))
        (F.toMWGInfoSet hfin h0 u j S).1 b := by
  funext k
  by_cases hk : k = (F.toMWGInfoSet hfin h0 u j S).1
  · subst hk
    rw [Function.update_self, (F.toMWG hfin h0 u).assemble_of_some _
      (F.toMWGInfoSet hfin h0 u j S).2]
    funext a
    rw [F.toMWGBeh_toMWGInfoSet hfin h0 u]
    simp [agentUpdate]
  · rw [Function.update_of_ne hk]
    cases hp : (F.toMWG hfin h0 u).player k with
    | none => rw [(F.toMWG hfin h0 u).assemble_of_none _ hp,
        (F.toMWG hfin h0 u).assemble_of_none _ hp]
    | some i =>
      rw [(F.toMWG hfin h0 u).assemble_of_some _ hp, (F.toMWG hfin h0 u).assemble_of_some _ hp]
      funext a
      rw [F.toMWGBeh_of hfin h0 u _ hp, F.toMWGBeh_of hfin h0 u _ hp]
      by_cases hij : i = j
      · subst hij
        have hS : (F.toMWGInfoSet hfin h0 u i).symm ⟨k, hp⟩ ≠ S := by
          intro he
          apply hk
          rw [← he, Equiv.apply_symm_apply]
        simp [agentUpdate, Function.update_of_ne hS]
      · simp [agentUpdate, Function.update_of_ne hij]

/-- A player's payoff after one of her agents switches to `b`, on the MWG tree. -/
theorem behavPayoff_agentUpdate (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) (i : N) :
    F.behavPayoff hfin h0 u (agentUpdate F β j S b) i =
      cont (F.toMWG hfin h0 u) (Function.update ((F.toMWG hfin h0 u).assemble
        fun i => F.toMWGBeh hfin h0 u (β i)) (F.toMWGInfoSet hfin h0 u j S).1 b) [] i := by
  rw [behavPayoff_eq_cont, assemble_agentUpdate]

/-- A probability distribution on the actions `A(S)` available at the information set `S`. -/
def IsActionDist {j : N} (S : F.InfoSet j) (b : A → ℝ) : Prop :=
  (∀ a, 0 ≤ b a) ∧ (∀ a, a ∉ F.actionsAt S.1 → b a = 0) ∧ ∑ a, b a = 1

omit [DecidableEq N] in
theorem isActionDist_iff {j : N} (S : F.InfoSet j) (b : A → ℝ) :
    IsActionDist F S b ↔ IsMoveDist (F.toMWG hfin h0 u) (F.toMWGInfoSet hfin h0 u j S).1 b := by
  have hz : (∀ a, a ∉ F.actionsAt S.1 → b a = 0) ↔
      ∀ a, a ∉ (F.toMWG hfin h0 u).avail (F.toMWGInfoSet hfin h0 u j S).1 → b a = 0 :=
    forall_congr' fun a => by rw [F.actionsAt_iff_avail hfin h0 u S a]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hz.1 h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, hz.2 h2, ?_⟩⟩
  · rw [← h3]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hz.1 h2 a ha
  · rw [← h3]
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => h2 a ha).symm

/-! ### Definition 251.1 -/

/-- **Definition 251.1** (O&R, p. 251). A trembling hand perfect equilibrium of a finite
extensive game is a behavioral strategy profile that corresponds to a trembling hand perfect
equilibrium (Definition 248.1, `IsTHPE`) of the agent strategic form. -/
def IsTHPExt (β : (j : N) → F.InfoSet j → A → ℝ) : Prop :=
  ∃ α : MixedProfile fun ag : Agent (F.toMWG hfin h0 u) =>
      (agentForm (F.toMWG hfin h0 u)).PureStrategy ag,
    IsTHPE (agentNF (F.toMWG hfin h0 u)) α ∧ β = behavOfAgent F hfin h0 u (mixedVals α)

omit [DecidableEq N] in
/-- **Definition 251.1** (O&R, p. 251) and MWG's Definition 9.BB.1 agree: `β` is a trembling hand
perfect equilibrium of `F` iff its translation is an extensive form trembling-hand perfect Nash
equilibrium of the MWG tree of `F` (`IsEFTHP`). -/
theorem definition_251_1 (β : (j : N) → F.InfoSet j → A → ℝ) :
    IsTHPExt F hfin h0 u β ↔ IsEFTHP (F.toMWG hfin h0 u) fun j => F.toMWGBeh hfin h0 u (β j) := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hσ : ∀ ag, IsMixedStrategy (mixedVals α ag) := fun ag => (α ag).2
    refine ⟨fun j => (F.isBehavioral_iff_toMWGBeh hfin h0 u _).mp
      (isBehavioral_behavOfAgent F hfin h0 u hσ j), mixedVals α, (isTHPE_iff_isTHP _ α).1 hα,
      fun k _ => by rw [assemble_behavOfAgent]⟩
  · rintro ⟨-, σ, hT, hag⟩
    have hσ : ∀ ag, IsMixedStrategy (σ ag) := hT.1.1
    refine ⟨fun ag => ⟨σ ag, hσ ag⟩, (isTHPE_iff_isTHP _ _).2 hT, ?_⟩
    funext j S a
    change β j S a = behavOfAgent F hfin h0 u σ j S a
    have h1 := congrFun (hag (F.toMWGInfoSet hfin h0 u j S).1 (agentOf F hfin h0 u S).2) a
    rw [← assemble_behavOfAgent, (F.toMWG hfin h0 u).assemble_of_some _
      (F.toMWGInfoSet hfin h0 u j S).2, (F.toMWG hfin h0 u).assemble_of_some _
      (F.toMWGInfoSet hfin h0 u j S).2, F.toMWGBeh_toMWGInfoSet hfin h0 u,
      F.toMWGBeh_toMWGInfoSet hfin h0 u] at h1
    exact h1

/-- **Definition 251.1** (O&R, p. 251) unfolded through Definition 248.1: `β` is a trembling
hand perfect equilibrium iff there are completely mixed behavioral profiles `βᵏ → β` such that
for every `k` the strategy `βᵢ(Iᵢ)` of each agent is a best response to `βᵏ` (the agent may
switch only its own information set; the player's other agents keep `βᵏ`). No absent-mindedness
is assumed (an agent's payoff is its owner's expected payoff). -/
theorem isTHPExt_iff_seq (hNA : F.NoAbsentMindedness) (β : (j : N) → F.InfoSet j → A → ℝ) :
    IsTHPExt F hfin h0 u β ↔ (∀ j, F.IsBehavioral j (β j)) ∧
      ∃ βs : ℕ → (j : N) → F.InfoSet j → A → ℝ, (∀ n, IsCompletelyMixed F (βs n)) ∧
        Tendsto βs atTop (𝓝 β) ∧ ∀ n j (S : F.InfoSet j) b, IsActionDist F S b →
          F.behavPayoff hfin h0 u (agentUpdate F (βs n) j S b) j ≤
            F.behavPayoff hfin h0 u (agentUpdate F (βs n) j S (β j S)) j := by
  have hNA' := (F.toMWG_noAbsentMindedness_iff hfin h0 u).mpr hNA
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hσ : ∀ ag, IsMixedStrategy (mixedVals α ag) := fun ag => (α ag).2
    refine ⟨isBehavioral_behavOfAgent F hfin h0 u hσ, ?_⟩
    obtain ⟨ρ, hρ, hlim, hbr⟩ := (isTHPE_iff_seq _ α).1 hα
    refine ⟨fun n => behavOfAgent F hfin h0 u (ρ n), fun n => isCompletelyMixed_behavOfAgent
      F hfin h0 u (hρ n), tendsto_behavOfAgent F hfin h0 u hlim, fun n j S b hb => ?_⟩
    have h := ((agent_isBestResponse_iff _ hNA' (fun ag => (hρ n ag).1) (agentOf F hfin h0 u S)
      _).1 (hbr n (agentOf F hfin h0 u S))).2 b ((isActionDist_iff F hfin h0 u S b).1 hb)
    rw [owner_agentOf] at h
    rw [behavPayoff_agentUpdate, behavPayoff_agentUpdate, assemble_behavOfAgent]
    exact h
  · rintro ⟨hβ, βs, hcm, hlim, hbr⟩
    let α : MixedProfile fun ag : Agent (F.toMWG hfin h0 u) =>
        (agentForm (F.toMWG hfin h0 u)).PureStrategy ag :=
      fun ag => ⟨agentOfBehav F hfin h0 u β ag, isMixedStrategy_agentOfBehav F hfin h0 u hβ ag⟩
    refine ⟨α, (isTHPE_iff_seq _ α).2 ⟨fun n => agentOfBehav F hfin h0 u (βs n),
      fun n ag => isTotallyMixed_agentOfBehav F hfin h0 u (hcm n) ag,
      tendsto_agentOfBehav F hfin h0 u hlim, fun n ag => ?_⟩,
      (behavOfAgent_agentOfBehav F hfin h0 u hβ).symm⟩
    obtain ⟨j, S, rfl⟩ := exists_agentOf F hfin h0 u ag
    refine (agent_isBestResponse_iff _ hNA'
      (fun ag => (isTotallyMixed_agentOfBehav F hfin h0 u (hcm n) ag).1) _ _).2
      ⟨isMixedStrategy_agentOfBehav F hfin h0 u hβ _, fun d hd => ?_⟩
    have h := hbr n j S d ((isActionDist_iff F hfin h0 u S d).2 hd)
    rw [behavPayoff_agentUpdate, behavPayoff_agentUpdate] at h
    have e : agentMoves (F.toMWG hfin h0 u) (agentOf F hfin h0 u S)
        (mixedVals α (agentOf F hfin h0 u S)) = β j S :=
      congrFun (congrFun (behavOfAgent_agentOfBehav F hfin h0 u hβ) j) S
    rw [owner_agentOf, assemble_agentProfile_agentOfBehav F hfin h0 u (hcm n).1, e]
    exact h

/-! ### Proposition 251.2 and Corollary 253.2 -/

/-- **Proposition 251.2** (O&R, p. 251). In a finite extensive game with perfect recall (and chance
moves with full support, see docs/corrections.md), for every trembling hand perfect equilibrium
`β` there is a belief system `μ` such that `(β, μ)` is a sequential equilibrium. Through
MWG's `isSequentialEq_of_isEFTHP` (the proof of p. 251: Bayes limits along the trembles and the
one deviation property, Exercise 227.1). -/
theorem proposition_251_2 (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} (h : IsTHPExt F hfin h0 u β) :
    ∃ μ, IsSeqEquilibrium F hfin h0 u β μ := by
  obtain ⟨ν, hse⟩ := isSequentialEq_of_isEFTHP _ ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR)
    ((chanceFullSupport_iff F hfin h0 u).mp hN) ((definition_251_1 F hfin h0 u β).mp h)
  refine ⟨fromMWGBelief F ν, (definition_225_1 F hfin h0 u hN _ _).mpr ?_⟩
  exact isSequentialEq_congr (fun _ _ _ => rfl)
    (fun x hx => (toMWGBelief_fromMWGBelief F hfin h0 u hse.2.1 hx).symm) hse

omit [DecidableEq N] in
/-- MWG's extensive form trembling-hand perfection depends on a profile only through the moves
of each player at her own information sets. -/
theorem isEFTHP_congr {I H : Type*} [DecidableEq H] [Fintype H]
    {G : ExtensiveForm I A H} {Φ Φ' : I → H → A → ℝ} (h : IsEFTHP G Φ)
    (he : ∀ j k, G.player k = some j → Φ' j k = Φ j k) : IsEFTHP G Φ' := by
  obtain ⟨hB, σ, hT, hag⟩ := h
  refine ⟨fun i k hk => by rw [he i k hk]; exact hB i k hk, σ, hT, fun k hk => ?_⟩
  rw [← hag k hk, assemble_congr_of fun j k hk => he j k hk]

omit [DecidableEq N] in
/-- **Corollary 253.2** (O&R, p. 253), first part: every finite extensive game has a trembling
hand perfect equilibrium (Selten 1975; Proposition 249.1 applied to the agent strategic form,
MWG's `exists_isEFTHP`). No perfect recall and no full support of chance are needed. -/
theorem corollary_253_2_thp : ∃ β, IsTHPExt F hfin h0 u β := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_isEFTHP (F.toMWG hfin h0 u)
  exact ⟨fun j => F.fromMWGBeh hfin h0 u (Φ j), (definition_251_1 F hfin h0 u _).2
    (isEFTHP_congr hΦ fun j k hk => funext fun a => F.toMWGBeh_fromMWGBeh hfin h0 u (Φ j) hk a)⟩

/-- **Corollary 253.2** (O&R, p. 253). Every finite extensive game with perfect recall has a
trembling hand perfect equilibrium and thus (Proposition 251.2), when chance moves have full
support, a sequential equilibrium. -/
theorem corollary_253_2 (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F) :
    (∃ β, IsTHPExt F hfin h0 u β) ∧ ∃ β μ, IsSeqEquilibrium F hfin h0 u β μ := by
  obtain ⟨β, hβ⟩ := corollary_253_2_thp F hfin h0 u
  obtain ⟨μ, hμ⟩ := proposition_251_2 F hfin h0 u hPR hN hβ
  exact ⟨⟨β, hβ⟩, β, μ, hμ⟩

/-! ### Claim 12.5.o: Nash equilibria whose information sets are all reached -/

end OR.SequentialEquilibrium

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames Function Filter Topology

variable {A I H : Type*} [DecidableEq A] [Fintype A] [DecidableEq I] [DecidableEq H]

/-- The uniform distribution on the choices at `k`. -/
noncomputable def uniformMoves (G : ExtensiveForm I A H) (k : H) (a : A) : ℝ :=
  if a ∈ G.avail k then 1 / ((G.avail k).card : ℝ) else 0

/-- The profile that follows `F` with probability `1 - e` and trembles uniformly with
probability `e`. -/
noncomputable def trembleUniform (G : ExtensiveForm I A H) (F : I → H → A → ℝ) (e : ℝ) :
    I → H → A → ℝ :=
  fun i k a => (1 - e) * F i k a + e * uniformMoves G k a

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
theorem sum_uniformMoves (G : ExtensiveForm I A H) (k : H) :
    ∑ a ∈ G.avail k, uniformMoves G k a = 1 := by
  have hc : ((G.avail k).card : ℝ) ≠ 0 := by
    obtain ⟨a, ha⟩ := G.avail_nonempty k
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨a, ha⟩)
  calc ∑ a ∈ G.avail k, uniformMoves G k a = ∑ _a ∈ G.avail k, (1 / ((G.avail k).card : ℝ)) :=
        Finset.sum_congr rfl fun a ha => by simp only [uniformMoves, ha, ↓reduceIte]
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hc]

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
theorem isTotallyMixedB_trembleUniform (G : ExtensiveForm I A H) {F : I → H → A → ℝ}
    (hF : IsBehaviorProfile G F) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsTotallyMixedB G (trembleUniform G F e) := by
  refine ⟨fun i k hk => ⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun i k hk a ha => ?_⟩
  · have h1 := (hF i k hk).1 a
    have h2 : 0 ≤ uniformMoves G k a := by
      unfold uniformMoves
      split_ifs
      · positivity
      · exact le_rfl
    unfold trembleUniform
    have : 0 ≤ 1 - e := by linarith
    positivity
  · simp [trembleUniform, uniformMoves, ha, (hF i k hk).2.1 a ha]
  · simp only [trembleUniform, Finset.sum_add_distrib, ← Finset.mul_sum, (hF i k hk).2.2,
      sum_uniformMoves]
    ring
  · have h1 := (hF i k hk).1 a
    have hc : (0 : ℝ) < (G.avail k).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
    have h2 : 0 < uniformMoves G k a := by
      simp only [uniformMoves, ha, ↓reduceIte]
      positivity
    unfold trembleUniform
    have : 0 ≤ 1 - e := by linarith
    have := mul_nonneg this h1
    have := mul_pos he h2
    linarith

omit [Fintype A] [DecidableEq I] [DecidableEq H] in
theorem tendsto_trembleUniform (G : ExtensiveForm I A H) (F : I → H → A → ℝ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => trembleUniform G F (e n)) atTop (𝓝 F) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a => ?_
  have h : Tendsto (fun n => (1 - e n) * F i k a + e n * uniformMoves G k a) atTop
      (𝓝 ((1 - 0) * F i k a + 0 * uniformMoves G k a)) :=
    ((tendsto_const_nhds.sub he).mul tendsto_const_nhds).add (he.mul tendsto_const_nhds)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h
  exact h

/-- **Claim** (O&R, §12.5.2, p. 251), on MWG trees: in a game with perfect recall, a Nash
equilibrium (in behaviour strategies) under which every information set is reached with
positive probability is the profile of a sequential equilibrium (beliefs by Bayes' rule;
consistency along uniform trembles). -/
theorem isSequentialEq_of_isNashB_of_reached (G : ExtensiveForm I A H) (hPR : G.PerfectRecall)
    {F : I → H → A → ℝ} (hF : IsNashB G F) (hreach : ∀ k, 0 < probInfo G (G.assemble F) k) :
    ∃ μ, IsSequentialEq G F μ := by
  obtain ⟨hB, μ, hμ, hSR, hBayes⟩ := (proposition_9_C_1 G hPR F).1 hF
  have he : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨μ, hB, hμ, fun k => hSR k (hreach k),
    fun n => trembleUniform G F (1 / (((n + 1 : ℕ) : ℝ) + 1)),
    fun n => isTotallyMixedB_trembleUniform G hB (by positivity) ?_,
    tendsto_trembleUniform G F he, fun x hx => ?_⟩
  · rw [div_lt_one (by positivity)]
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have hlim := tendsto_trembleUniform G F he
    have hxk : x ∈ G.infoSet (G.info x) := (mem_infoSet G).2 ⟨hx, rfl⟩
    rw [hBayes (G.info x) (hreach _) x hxk]
    unfold bayesBelief
    exact (tendsto_reach G hlim x).div
      (tendsto_finsetSum _ fun y _ => tendsto_reach G hlim y) (hreach _).ne'

end OR.SequentialEquilibrium

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation MWG.NoncooperativeGames MWG.NoncooperativeGames.ExtensiveForm
  MWG.DynamicGames Function Filter Topology

variable {N A : Type*} [DecidableEq N] [DecidableEq A] [Fintype A] (F : ImperfectGameForm N A)
  (hfin : F.base.form.H.Finite) (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

/-- **Claim** (O&R, §12.5.2, p. 251). "In a game with simultaneous moves every Nash equilibrium
is the strategy profile of a sequential equilibrium": precisely, in a finite game with perfect
recall (chance with full support), every Nash equilibrium `β` under which every information set
of every player and every history of chance is reached with positive probability (as in a game
with simultaneous moves, where each information set is reached with probability one) is the
profile of a sequential equilibrium. -/
theorem claim_12_5_o (hPR : F.HasPerfectRecall) (hN : ChanceFullSupport F)
    {β : (j : N) → F.InfoSet j → A → ℝ} (hNE : F.IsBehavNE hfin h0 u β)
    (hreach : ∀ j (S : F.InfoSet j), 0 < ∑ h ∈ infoFinset F hfin S.1, F.behavOutcome hfin h0 u β h)
    (hchance : ∀ g, F.base.IsChanceHistory g → 0 < F.behavOutcome hfin h0 u β g) :
    ∃ μ, IsSeqEquilibrium F hfin h0 u β μ := by
  have hk : ∀ k, 0 < probInfo (F.toMWG hfin h0 u)
      ((F.toMWG hfin h0 u).assemble fun j => F.toMWGBeh hfin h0 u (β j)) k := by
    intro k
    obtain ⟨g, hg, rfl⟩ := exists_info_eq F hfin h0 u k
    cases hp : F.base.form.player g with
    | none =>
      have hc : F.base.IsChanceHistory g := ⟨hg, hp⟩
      rw [probInfo, toMWG_infoSet_of_chance F hfin h0 u hc, Finset.sum_singleton]
      exact hchance g hc
    | some j =>
      have hm : MovesAt F.base j g := ⟨hg, hp⟩
      rw [← F.toMWGInfoSet_infoOf hfin h0 u hm, probInfo, sum_toMWG_infoSet]
      exact hreach j _
  obtain ⟨ν, hse⟩ := isSequentialEq_of_isNashB_of_reached _
    ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR) ((isBehavNE_iff_isNashB F hfin h0 u β).mp hNE)
    hk
  refine ⟨fromMWGBelief F ν, (definition_225_1 F hfin h0 u hN _ _).mpr ?_⟩
  exact isSequentialEq_congr (fun _ _ _ => rfl)
    (fun x hx => (toMWGBelief_fromMWGBelief F hfin h0 u hse.2.1 hx).symm) hse

/-! ### Tools for the examples -/

omit [DecidableEq A] [Fintype A] in
theorem agentUpdate_self (β : (i : N) → F.InfoSet i → A → ℝ) (j : N) (S : F.InfoSet j)
    (b : A → ℝ) : agentUpdate F β j S b j S = b := by
  simp [agentUpdate]

omit [DecidableEq A] [Fintype A] in
theorem agentUpdate_of_ne_set (β : (i : N) → F.InfoSet i → A → ℝ) {j : N} {S S' : F.InfoSet j}
    (h : S' ≠ S) (b : A → ℝ) : agentUpdate F β j S b j S' = β j S' := by
  simp [agentUpdate, Function.update_of_ne h]

omit [DecidableEq A] [Fintype A] in
theorem agentUpdate_of_ne (β : (i : N) → F.InfoSet i → A → ℝ) {i j : N} (h : i ≠ j)
    (S : F.InfoSet j) (b : A → ℝ) : agentUpdate F β j S b i = β i := by
  simp [agentUpdate, Function.update_of_ne h]

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A player who mixes over two actions with probabilities `x₀, x₁` and whose best response
condition `c₁ ≤ x₀ c₀ + x₁ c₁` holds while `c₀ < c₁` puts probability `0` on the worse action. -/
theorem two_action_zero {x₀ x₁ c₀ c₁ : ℝ} (h0 : 0 ≤ x₀) (hs : x₀ + x₁ = 1)
    (hbr : c₁ ≤ x₀ * c₀ + x₁ * c₁) (hlt : c₀ < c₁) : x₀ = 0 := by
  have hx : x₁ = 1 - x₀ := by linarith
  subst hx
  nlinarith

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A game form without information sets containing a history and a proper continuation of it,
given by lists (decidable for concrete games). -/
theorem ofLists_noAbsentMindedness {B : OR.PerfectInformation.ChanceGameForm N A}
    {L : List (List A)}
    {P : List A → Option N} {hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y}
    {hP : ∀ h, B.form.player h = P h} {I : List A → List (List A)} {hI}
    (hNA : ∀ h ∈ L, ∀ h' ∈ I h, h <+: h' → h = h') :
    (ofLists B L P hH hP I hI).NoAbsentMindedness := by
  intro i h hm h' hh' hp
  obtain ⟨⟨y, hy, rfl⟩, -, -⟩ := (movesAt_iff_list hH hP).mp hm
  exact hNA h hy h' hh' hp

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- Perfect recall of a game form given by lists (decidable for concrete games). -/
theorem ofLists_hasPerfectRecall {B : OR.PerfectInformation.ChanceGameForm N A} {L : List (List A)}
    {P : List A → Option N} {hH : ∀ h, h ∈ B.form.H ↔ ∃ y ∈ L, h = y}
    {hP : ∀ h, B.form.player h = P h} {I : List A → List (List A)} {hI}
    (hNA : ∀ h ∈ L, ∀ h' ∈ I h, h <+: h' → h = h')
    (hR : ∀ h ∈ L, ∀ h' ∈ I h, ∀ p ∈ L, P p = P h → ∀ a : A, p ++ [a] <+: h →
      ∃ p' ∈ I p, p' ++ [a] <+: h') :
    (ofLists B L P hH hP I hI).HasPerfectRecall := by
  rw [ImperfectGameForm.hasPerfectRecall_iff]
  refine ⟨ofLists_noAbsentMindedness hNA, fun i h hm h' hh' p a hpa hpm => ?_⟩
  obtain ⟨⟨y, hy, rfl⟩, -, hpy⟩ := (movesAt_iff_list hH hP).mp hm
  obtain ⟨⟨q, hq, rfl⟩, -, hpq⟩ := (movesAt_iff_list hH hP).mp hpm
  obtain ⟨p', hp', hpa'⟩ := hR h hy h' hh' p hq (hpq.trans hpy.symm) a hpa
  exact ⟨p', hpa', hp'⟩

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A game with perfect information (singleton information sets, `ofChance B`) has perfect
recall. -/
theorem ofChance_hasPerfectRecall (B : OR.PerfectInformation.ChanceGameForm N A) :
    (ofChance B).HasPerfectRecall := by
  rw [ImperfectGameForm.hasPerfectRecall_iff]
  refine ⟨fun i h _ h' hh' _ => (Set.mem_singleton_iff.mp hh').symm,
    fun i h _ h' hh' p a hpa _ => ⟨p, ?_, Set.mem_singleton p⟩⟩
  rw [Set.mem_singleton_iff.mp hh']
  exact hpa

omit [DecidableEq N] in
/-- Best responses of an agent whose payoff is affine in its own move probabilities
`K + M ∑ₐ b(a) w(a)` with `M > 0`: if the agent's strategy `x` is a best response to the pure
move `c` that maximises `w`, then `x` puts probability `0` on every action `a` with
`w(a) < w(c)`. -/
theorem agent_zero_of_lt {j : N} {S : F.InfoSet j} {x : A → ℝ} (hx : IsActionDist F S x)
    {P : (A → ℝ) → ℝ} {K M : ℝ} {w : A → ℝ} (hP : ∀ b, P b = K + M * ∑ a, b a * w a)
    (hM : 0 < M) {c : A} (hbest : ∀ a, w a ≤ w c)
    (hbr : P (fun a => if a = c then 1 else 0) ≤ P x) {a : A} (ha : w a < w c) : x a = 0 := by
  rw [hP, hP] at hbr
  have e : ∑ a, (if a = c then (1 : ℝ) else 0) * w a = w c := by simp
  rw [e] at hbr
  have h1 : w c ≤ ∑ a, x a * w a := le_of_mul_le_mul_left (by linarith) hM
  have h2 : ∑ a, x a * (w c - w a) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun a _ => mul_nonneg (hx.1 a)
      (sub_nonneg.mpr (hbest a)))
    have e2 : ∑ a, x a * (w c - w a) = w c * ∑ a, x a - ∑ a, x a * w a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e2, hx.2.2]
    linarith
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hx.1 a)
    (sub_nonneg.mpr (hbest a))).mp h2 a (Finset.mem_univ a)
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · linarith

omit [DecidableEq N] [DecidableEq A] in
/-- An agent whose payoff is `K + M ∑ₐ b(a) w(a)` with `M ≥ 0` best responds with any
distribution `x` supported on maximisers of `w`. -/
theorem agent_br_of_support {j : N} {S : F.InfoSet j} {x : A → ℝ} (hx : IsActionDist F S x)
    {P : (A → ℝ) → ℝ} {K M : ℝ} {w : A → ℝ} (hP : ∀ b, P b = K + M * ∑ a, b a * w a)
    (hM : 0 ≤ M) {m : ℝ} (hbest : ∀ a, w a ≤ m) (hxs : ∀ a, x a ≠ 0 → w a = m)
    {b : A → ℝ} (hb : IsActionDist F S b) : P b ≤ P x := by
  rw [hP, hP]
  have e : ∑ a, x a * w a = m := by
    rw [show m = ∑ a, x a * m by rw [← Finset.sum_mul, hx.2.2, one_mul]]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : x a = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hxs a h]
  have h1 : ∑ a, b a * w a ≤ m := by
    calc ∑ a, b a * w a ≤ ∑ a, b a * m :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbest a) (hb.1 a)
      _ = m := by rw [← Finset.sum_mul, hb.2.2, one_mul]
  rw [e]
  nlinarith

omit [DecidableEq N] [Fintype A] in
/-- The pure distribution on an available action. -/
theorem isActionDist_pure [Fintype A] {j : N} {S : F.InfoSet j} {c : A}
    (hc : c ∈ F.actionsAt S.1) : IsActionDist F S fun a => if a = c then 1 else 0 := by
  refine ⟨fun a => ?_, fun a ha => ?_, by simp⟩
  · dsimp only
    split_ifs <;> norm_num
  · have : a ≠ c := fun h => ha (h ▸ hc)
    simp [this]

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- A game form in which chance never moves trivially has chance moves with full support. -/
theorem chanceFullSupport_of_noChance (h : ∀ g, F.base.form.player g ≠ none) :
    ChanceFullSupport F :=
  fun g hc => absurd hc.2 (h g)

omit [DecidableEq N] [DecidableEq A] [Fintype A] in
/-- In a game with perfect information the information sets are singletons, so the belief
system that is identically `1` is a belief system. -/
theorem ofChance_isBeliefs_one (B : OR.PerfectInformation.ChanceGameForm N A)
    (hfin : (ofChance B).base.form.H.Finite) :
    IsBeliefs (ofChance B) hfin fun _ _ _ => 1 := by
  intro j S
  refine ⟨fun _ _ => zero_le_one, ?_⟩
  obtain ⟨_, h, hm, rfl⟩ := S
  have e : infoFinset (ofChance B) hfin ((ofChance B).info h) = {h} := by
    ext g
    rw [mem_infoFinset (S := ⟨(ofChance B).info h, h, hm, rfl⟩), Finset.mem_singleton]
    exact Set.mem_singleton_iff
  rw [e, Finset.sum_singleton]

end OR.SequentialEquilibrium
