/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORKnowledgeEquilibrium.Agreement
import ORRationalizability.Dominance

/-!
# Knowledge and solution concepts (O&R §5.4, pp. 76-81)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 5, §5.4 "Knowledge and Solution
Concepts" (the example of Figure 79.1 is in a later module).

* **The epistemic model** (claim 5.4 (b)): `EpistemicModel ι Ω A` on an arbitrary set of states
  `Ω`, with fields `info` (player `i`'s partitional information function `Pᵢ`), `act`
  (`aᵢ(ω) ∈ Aᵢ`) and `belief` (`μᵢ(ω)`, a probability measure on `A₋ᵢ`: OR3's correlated
  `Belief A i`, a `PMF` on `OthersProfile A i`). The conditions of the section are predicates
  on a state: `KnowsOthersActions`, `IsConsistent` (the support of `μᵢ(ω)` lies in
  `{a₋ᵢ(ω') : ω' ∈ Pᵢ(ω)}`), `IsRational` (OR3's `IsBRToBelief`), `KnowsOwnAction`.
  `diracModel a` (one state, degenerate beliefs) and `EpistemicModel.ofPrior` (beliefs derived
  from a common prior) are reusable constructions.
* **Proposition 77.1** for any set of players in payoff form (`proposition_77_1`), and in
  preference form with rationality against every profile in the support
  (`proposition_77_1_pref`); the Dirac model shows the converse (`diracModel_conditions_iff`).
* **Proposition 78.1** for two players with finite action sets (`proposition_78_1`): the
  marginals of the beliefs (`beliefMixedProfile`, through OR3's `pmfToVec`) form a mixed
  strategy Nash equilibrium (OR2's `IsMixedNE`, via `lemma_33_2_pure`). The bridge
  `expectedPayoff_eq_beliefValue` identifies OR2's expected payoff with OR3's `beliefValue`.
* **Proposition 80.1** for any set of players (`claim_5_4_s`, with a self-evident event, and
  `proposition_80_1_commonKnowledge`, with Definition 73.2) and as printed for two players
  (`proposition_80_1`).
* **Beliefs from a common prior** (`IsDerivedFromPrior`, with the conditional probabilities
  `priorCondProb` of Agreement.lean): they are consistent with knowledge
  (`claim_5_4_i`, no positivity needed), and the prior gives every cell positive weight
  (`IsDerivedFromPrior.cell_pos`).
* **Exercise 81.1** (`exercise_81_1`, on a finite `Ω`): rationality in every state, beliefs
  derived from a common prior and knowledge of one's own action make
  `⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` (`toCorrelatedStructure`) a correlated equilibrium (OR2's `IsCE`);
  claim 5.4 (v) (`claim_5_4_v`) adds OR2's `proposition_47_1`.

Departures: Proposition 77.1 is stated for a preference-form game but uses best responses to
beliefs; we prove it in payoff form and in a preference form with degenerate beliefs.
Proposition 78.1 assumes finite action sets (mixed strategies of Chapter 3). Exercise 81.1
needs `Ω` finite (Definition 45.1); its hypothesis `ρ(Pᵢ(ω)) > 0` follows from the beliefs
being derived from the prior.
-/

namespace OR.KnowledgeEquilibrium

/-! ### The epistemic model (claim 5.4 (b), pp. 76-77) -/

/-- **Claim** (O&R, §5.4, pp. 76-77). The states of §5.4: each state `ω ∈ Ω` specifies for
each player `i` his knowledge `Pᵢ(ω) ⊆ Ω` (`Pᵢ` a partitional information function), his
action `aᵢ(ω) ∈ Aᵢ` and his belief `μᵢ(ω)`, a probability measure on `A₋ᵢ` (correlation
allowed: OR3's `Belief A i`). The set `Ω` is arbitrary. -/
structure EpistemicModel (ι Ω : Type*) (A : ι → Type*) where
  /-- Player `i`'s information function `Pᵢ`. -/
  info : ι → Ω → Set Ω
  /-- Each `Pᵢ` is partitional (Definition 68.2). -/
  partitional : ∀ i, IsPartitional (info i)
  /-- The action `aᵢ(ω)` chosen by player `i` in state `ω`. -/
  act : (i : ι) → Ω → A i
  /-- The belief `μᵢ(ω)` of player `i` in state `ω` about the other players' actions. -/
  belief : (i : ι) → Ω → Rationalizability.Belief A i

namespace EpistemicModel

variable {ι Ω : Type*} {A : ι → Type*}

/-- The action profile `(aᵢ(ω))_{i ∈ N}` chosen in state `ω`. -/
def profile (M : EpistemicModel ι Ω A) (ω : Ω) : StrategicGames.Profile A :=
  fun i => M.act i ω

@[simp]
theorem profile_apply (M : EpistemicModel ι Ω A) (ω : Ω) (i : ι) : M.profile ω i = M.act i ω :=
  rfl

/-- Condition (a) of Proposition 77.1 (O&R, p. 77): in state `ω` player `i` *knows the other
players' actions*, `Pᵢ(ω) ⊆ {ω' : a₋ᵢ(ω') = a₋ᵢ(ω)}`. -/
def KnowsOthersActions (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  M.info i ω ⊆
    {ω' | StrategicGames.others (M.profile ω') i = StrategicGames.others (M.profile ω) i}

/-- Condition (b) of Proposition 77.1 (O&R, p. 77): player `i`'s belief in state `ω` is
*consistent with his knowledge*: the support of `μᵢ(ω)` is a subset of
`{a₋ᵢ(ω') : ω' ∈ Pᵢ(ω)}`. -/
def IsConsistent (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  (M.belief i ω).support ⊆ (fun ω' => StrategicGames.others (M.profile ω') i) '' M.info i ω

/-- Condition (c) of Proposition 77.1 (O&R, p. 77): player `i` is *rational* in state `ω`:
`aᵢ(ω)` is a best response to `μᵢ(ω)` (OR3's `IsBRToBelief`, expected payoff). -/
def IsRational [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  Rationalizability.IsBRToBelief N i (M.belief i ω) (M.act i ω)

/-- Player `i` knows his own action in state `ω`: `aᵢ(ω') = aᵢ(ω)` for all `ω' ∈ Pᵢ(ω)`
(O&R, Exercise 81.1, p. 81). -/
def KnowsOwnAction (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  ∀ ω' ∈ M.info i ω, M.act i ω' = M.act i ω

/-- Under conditions (a) and (b) of Proposition 77.1 the belief `μᵢ(ω)` is the degenerate
belief on `a₋ᵢ(ω)` (the proof of Proposition 77.1, p. 77). -/
theorem belief_eq_pure {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (ha : M.KnowsOthersActions i ω) (hb : M.IsConsistent i ω) :
    M.belief i ω = PMF.pure (StrategicGames.others (M.profile ω) i) := by
  set b₀ := StrategicGames.others (M.profile ω) i
  have hsub : (M.belief i ω).support ⊆ {b₀} := by
    intro b hb'
    obtain ⟨ω', hω', rfl⟩ := hb hb'
    exact ha hω'
  have hsupp : (M.belief i ω).support = {b₀} := by
    obtain ⟨c, hc⟩ := (M.belief i ω).support_nonempty
    have hcb : c = b₀ := hsub hc
    subst hcb
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hc)
  refine PMF.ext fun b => ?_
  rw [PMF.pure_apply]
  split_ifs with h
  · subst h
    exact (PMF.apply_eq_one_iff _ _).mpr hsupp
  · refine (PMF.apply_eq_zero_iff _ _).mpr fun hb' => h ?_
    exact hsub hb'

end EpistemicModel

variable {ι Ω : Type*} {A : ι → Type*}

/-! ### Proposition 77.1 (p. 77) -/

/-- **Proposition 77.1** (O&R, p. 77). If in the state `ω` every player (a) knows the other
players' actions, (b) has a belief consistent with his knowledge and (c) is rational, then the
action profile `(aᵢ(ω))_{i ∈ N}` is a Nash equilibrium of the game. Any set of players and
action sets; partitionality of the `Pᵢ` is not used. -/
theorem proposition_77_1 [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (ω : Ω) (ha : ∀ i, M.KnowsOthersActions i ω)
    (hb : ∀ i, M.IsConsistent i ω) (hc : ∀ i, M.IsRational N i ω) :
    (StrategicGames.StrategicGame.ofPayoff N).IsNashEquilibrium (M.profile ω) := by
  rw [StrategicGames.StrategicGame.isNashEquilibrium_iff_update]
  intro i x
  have h := hc i x
  rw [EpistemicModel.belief_eq_pure (ha i) (hb i), Rationalizability.beliefValue_pure,
    Rationalizability.beliefValue_pure, StrategicGames.combine_others,
    StrategicGames.combine_others] at h
  have he : Function.update (M.profile ω) i (M.act i ω) = M.profile ω :=
    Function.update_eq_self i (M.profile ω)
  rw [he] at h
  exact h

/-- Rationality in a preference-form game (O&R, Definition 11.1): `aᵢ(ω)` is a best response
(`StrategicGame.bestResponse`) to every profile `a₋ᵢ` in the support of `μᵢ(ω)`. For a
degenerate belief this is O&R's "best response to the belief" without lotteries. -/
def EpistemicModel.IsRationalPref (G : StrategicGames.StrategicGame ι A)
    (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) : Prop :=
  ∀ b ∈ (M.belief i ω).support, M.act i ω ∈ G.bestResponse i b

/-- **Proposition 77.1** (O&R, p. 77), in the preference form of the printed statement (a game
`⟨N, (Aᵢ), (≿ᵢ)⟩`, Definition 11.1): under (a) and (b) the belief is degenerate, so
rationality is `aᵢ(ω) ∈ Bᵢ(a₋ᵢ(ω))` and `(aᵢ(ω))` is a Nash equilibrium. -/
theorem proposition_77_1_pref (G : StrategicGames.StrategicGame ι A) (M : EpistemicModel ι Ω A)
    (ω : Ω) (ha : ∀ i, M.KnowsOthersActions i ω) (hb : ∀ i, M.IsConsistent i ω)
    (hc : ∀ i, M.IsRationalPref G i ω) : G.IsNashEquilibrium (M.profile ω) := by
  rw [StrategicGames.StrategicGame.claim_2_2_b]
  intro i
  obtain ⟨c, hcs⟩ := (M.belief i ω).support_nonempty
  have hc' := hc i c hcs
  obtain ⟨ω', hω', rfl⟩ := hb i hcs
  have he : StrategicGames.others (M.profile ω') i = StrategicGames.others (M.profile ω) i :=
    ha i hω'
  simp only [he] at hc'
  exact hc'

/-- For a payoff game and a degenerate belief, preference-form rationality (`IsRationalPref`)
is rationality in expected payoff (`IsRational`): the two forms of Proposition 77.1 agree. -/
theorem isRationalPref_ofPayoff_iff [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (i : ι) (ω : Ω) (b₀ : StrategicGames.OthersProfile A i)
    (hμ : M.belief i ω = PMF.pure b₀) :
    M.IsRationalPref (StrategicGames.StrategicGame.ofPayoff N) i ω ↔ M.IsRational N i ω := by
  unfold EpistemicModel.IsRationalPref EpistemicModel.IsRational
    Rationalizability.IsBRToBelief
  rw [hμ, PMF.support_pure]
  simp only [Set.mem_singleton_iff, forall_eq, Rationalizability.beliefValue_pure]
  rw [StrategicGames.StrategicGame.claim_2_2_a]
  rfl

/-! ### The one-state model with degenerate beliefs -/

/-- The epistemic model with one state in which the players choose `a`, know everything and
hold the degenerate beliefs `μᵢ = δ_{a₋ᵢ}`. -/
noncomputable def diracModel (a : StrategicGames.Profile A) :
    EpistemicModel ι Unit A where
  info _ _ := Set.univ
  partitional _ := (isPartitional_iff _).mpr ⟨fun _ => trivial, fun _ _ _ => rfl⟩
  act i _ := a i
  belief i _ := PMF.pure (StrategicGames.others a i)

/-- In the one-state model the conditions (a)-(c) of Proposition 77.1 hold exactly when `a` is
a Nash equilibrium: the converse of Proposition 77.1, and the instances of its hypotheses. -/
theorem diracModel_conditions_iff [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (a : StrategicGames.Profile A) :
    (∀ i, (diracModel a).KnowsOthersActions i () ∧ (diracModel a).IsConsistent i () ∧
      (diracModel a).IsRational N i ()) ↔
      (StrategicGames.StrategicGame.ofPayoff N).IsNashEquilibrium a := by
  have hka : ∀ i, (diracModel a).KnowsOthersActions i () := fun i _ _ => rfl
  have hkb : ∀ i, (diracModel a).IsConsistent i () := by
    intro i b hb
    rw [show (diracModel a).belief i () = PMF.pure (StrategicGames.others a i) from rfl,
      PMF.support_pure] at hb
    exact ⟨(), trivial, hb.symm⟩
  constructor
  · intro h
    exact proposition_77_1 N (diracModel a) () hka hkb fun i => (h i).2.2
  · intro h i
    refine ⟨hka i, hkb i, fun y => ?_⟩
    change Rationalizability.beliefValue N i (PMF.pure (StrategicGames.others a i)) y ≤
      Rationalizability.beliefValue N i (PMF.pure (StrategicGames.others a i)) (a i)
    rw [Rationalizability.beliefValue_pure, Rationalizability.beliefValue_pure,
      StrategicGames.combine_others_self, StrategicGames.combine_others]
    exact (StrategicGames.StrategicGame.isNashEquilibrium_iff_update _ a).mp h i y

/-- A two-player game in which `true` is each player's dominant action: `uᵢ(a) = 1` if
`aᵢ = true` and `0` otherwise. -/
def soloGame : MWG.NoncooperativeGames.NormalForm (Fin 2) fun _ => Bool where
  payoff i a := if a i then 1 else 0

/-- The profile `(true, true)` of `soloGame`. -/
def soloNash : StrategicGames.Profile fun _ : Fin 2 => Bool := fun _ => true

/-- `(true, true)` is a Nash equilibrium of `soloGame`. -/
theorem soloGame_nash :
    (StrategicGames.StrategicGame.ofPayoff soloGame).IsNashEquilibrium soloNash := by
  rw [StrategicGames.StrategicGame.isNashEquilibrium_iff_update]
  intro i x
  change soloGame.payoff i (Function.update (fun _ => true) i x) ≤ soloGame.payoff i _
  simp only [soloGame, soloNash, Function.update_self]
  split_ifs <;> norm_num

/-- **Proposition 77.1** (O&R, p. 77), non-vacuity: the hypotheses (a)-(c) hold in the
one-state model of `soloGame` at `(true, true)`. -/
theorem proposition_77_1_instance :
    ∀ i, (diracModel soloNash).KnowsOthersActions i () ∧
      (diracModel soloNash).IsConsistent i () ∧ (diracModel soloNash).IsRational soloGame i () :=
  (diracModel_conditions_iff soloGame _).mpr soloGame_nash

/-! ### Proposition 80.1 (p. 80) -/

/-- **Claim** (O&R, §5.4, p. 80): Proposition 80.1 "does not depend essentially on the
assumption that there are two players". For any set of players: if `F ∋ ω` is self-evident and
in every state of `F` every player's belief is consistent with his knowledge and every player
is rational, then every action `aᵢ(ω)` is rationalizable (Definition 55.1, correlated beliefs);
the rationalizing sets are `Zⱼ = {aⱼ(ω') : ω' ∈ F}`. -/
theorem claim_5_4_s [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) {F : Set Ω} (hF : IsSelfEvident M.info F) {ω : Ω} (hω : ω ∈ F)
    (h : ∀ ω' ∈ F, ∀ i, M.IsConsistent i ω' ∧ M.IsRational N i ω') (i : ι) :
    Rationalizability.IsRationalizable N i (M.act i ω) := by
  refine ⟨fun j => M.act j '' F, fun j x hx => ?_, ⟨ω, hω, rfl⟩⟩
  obtain ⟨ω', hω', rfl⟩ := hx
  refine ⟨M.belief j ω', fun b hb => ?_, (h ω' hω' j).2⟩
  obtain ⟨ω'', hω'', rfl⟩ := (h ω' hω' j).1 hb
  exact fun k => ⟨ω'', hF j ω' hω' hω'', rfl⟩

/-- The event "each player's belief is consistent with his knowledge and each player is
rational" (O&R, §5.4, p. 80). -/
def EpistemicModel.rationalEvent [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) : Set Ω :=
  {ω | ∀ i, M.IsConsistent i ω ∧ M.IsRational N i ω}

/-- **Proposition 80.1** (O&R, p. 80), any set of players, with common knowledge as in
Definition 73.2: if in `ω` it is common knowledge that each player's belief is consistent with
his knowledge and that each player is rational, then each `aᵢ(ω)` is rationalizable. -/
theorem proposition_80_1_commonKnowledge [DecidableEq ι]
    (N : MWG.NoncooperativeGames.NormalForm ι A) (M : EpistemicModel ι Ω A) {ω : Ω}
    (hck : IsCommonKnowledge M.info (M.rationalEvent N) ω) (i : ι) :
    Rationalizability.IsRationalizable N i (M.act i ω) := by
  obtain ⟨F, hF, hω, hFE⟩ := hck
  exact claim_5_4_s N M hF hω (fun ω' hω' => hFE hω') i

/-- With two players, the other player of `i : Fin 2` is `i.rev`. -/
theorem fin2_ne_rev (i : Fin 2) : i ≠ i.rev := by
  fin_cases i <;> decide

/-- With two players, every `k ≠ i` is `i.rev`. -/
theorem fin2_eq_rev_of_ne : ∀ i k : Fin 2, k ≠ i → k = i.rev := by
  decide

/-- With two players, consistency of `μᵢ(ω)` with knowledge (condition (b), stated with
`A₋ᵢ`) is the printed condition with `Aⱼ`: every `aⱼ` in the support of `μᵢ(ω)` is `aⱼ(ω')`
for some `ω' ∈ Pᵢ(ω)`. -/
theorem isConsistent_two_iff {A : Fin 2 → Type*} (M : EpistemicModel (Fin 2) Ω A) (i : Fin 2)
    (ω : Ω) : M.IsConsistent i ω ↔ ∀ j (hji : j ≠ i), ∀ b ∈ (M.belief i ω).support,
      ∃ ω' ∈ M.info i ω, b ⟨j, hji⟩ = M.act j ω' := by
  constructor
  · intro h j hji b hb
    obtain ⟨ω', hω', rfl⟩ := h hb
    exact ⟨ω', hω', rfl⟩
  · intro h b hb
    obtain ⟨ω', hω', hb'⟩ := h i.rev (fin2_ne_rev i).symm b hb
    refine ⟨ω', hω', ?_⟩
    funext k
    obtain ⟨k, hk⟩ := k
    have e : k = i.rev := fin2_eq_rev_of_ne i k hk
    subst e
    exact hb'.symm

/-- **Proposition 80.1** (O&R, p. 80), as printed for two players: if `F ∋ ω` is self-evident
and for every `ω' ∈ F` and each `i` (with `j ≠ i`) (a) the support of `μᵢ(ω')` is a subset of
`{aⱼ(ω'') : ω'' ∈ Pᵢ(ω')}` and (b) `aᵢ(ω')` is a best response to `μᵢ(ω')`, then each `aᵢ(ω)`
is rationalizable. -/
theorem proposition_80_1 {A : Fin 2 → Type*} (N : MWG.NoncooperativeGames.NormalForm (Fin 2) A)
    (M : EpistemicModel (Fin 2) Ω A) {F : Set Ω} (hF : IsSelfEvident M.info F) {ω : Ω}
    (hω : ω ∈ F)
    (ha : ∀ ω' ∈ F, ∀ i j (hji : j ≠ i), ∀ b ∈ (M.belief i ω').support,
      ∃ ω'' ∈ M.info i ω', b ⟨j, hji⟩ = M.act j ω'')
    (hb : ∀ ω' ∈ F, ∀ i, M.IsRational N i ω') (i : Fin 2) :
    Rationalizability.IsRationalizable N i (M.act i ω) :=
  claim_5_4_s N M hF hω (fun ω' hω' k =>
    ⟨(isConsistent_two_iff M k ω').mpr (ha ω' hω' k), hb ω' hω' k⟩) i

/-- **Proposition 80.1** (O&R, p. 80), non-vacuity: in the one-state model of `soloGame` at
`(true, true)` the event `F = Ω` is self-evident and the hypotheses (a) and (b) hold in every
state of `F`. -/
theorem proposition_80_1_instance :
    IsSelfEvident (diracModel soloNash).info Set.univ ∧
      (∀ ω' ∈ (Set.univ : Set Unit), ∀ i j (hji : j ≠ i),
        ∀ b ∈ ((diracModel soloNash).belief i ω').support,
          ∃ ω'' ∈ (diracModel soloNash).info i ω', b ⟨j, hji⟩ = (diracModel soloNash).act j ω'') ∧
      ∀ ω' ∈ (Set.univ : Set Unit), ∀ i, (diracModel soloNash).IsRational soloGame i ω' := by
  refine ⟨isSelfEvident_univ _, fun ω' _ i => ?_, fun ω' _ i => ?_⟩
  · exact (isConsistent_two_iff _ i ω').mp ((proposition_77_1_instance i).2.1)
  · exact (proposition_77_1_instance i).2.2

/-! ### Proposition 78.1 (p. 78) -/

/-- The marginal on `Aⱼ` of a belief `μ` of player `i` about the other players' actions; with
two players it is `μ` itself read as a probability measure on `Aⱼ`. -/
noncomputable def beliefMarginal {i : ι} (μ : Rationalizability.Belief A i) (j : ι)
    (hji : j ≠ i) : PMF (A j) :=
  μ.map fun b => b ⟨j, hji⟩

/-- Change of variables for the probability vector of an image measure:
`Σ_y (f_*μ)(y) g(y) = Σ_x μ(x) g(f(x))` on finite sets. -/
theorem sum_pmfToVec_map_mul {X Y : Type*} [Fintype X] [Fintype Y] (μ : PMF X) (f : X → Y)
    (g : Y → ℝ) :
    ∑ y, Rationalizability.pmfToVec (μ.map f) y * g y = ∑ x, (μ x).toReal * g (f x) := by
  classical
  have h : ∀ y, Rationalizability.pmfToVec (μ.map f) y =
      ∑ x, if y = f x then (μ x).toReal else 0 := by
    intro y
    rw [Rationalizability.pmfToVec, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [μ.apply_ne_top]]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  simp only [h, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Bridge between OR2's expected payoffs and OR3's expected payoffs against a belief, for two
players: if player `j`'s mixed strategy is the belief `μ` of player `i` (read on `Aⱼ`), then
`Uᵢ(α₋ᵢ, e(y)) = Σ_{a₋ᵢ} μ(a₋ᵢ) uᵢ(a₋ᵢ, y)`. -/
theorem expectedPayoff_eq_beliefValue {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    [∀ k, DecidableEq (A k)] (N : MWG.NoncooperativeGames.NormalForm (Fin 2) A)
    (α : MixedCorrelatedEvolutionary.MixedProfile A) {i j : Fin 2} (hji : j ≠ i)
    (μ : Rationalizability.Belief A i)
    (hα : (α j).1 = Rationalizability.pmfToVec (beliefMarginal μ j hji)) (y : A i) :
    MixedCorrelatedEvolutionary.expectedPayoff N
        (Function.update α i (MixedCorrelatedEvolutionary.degenerate y)) i =
      Rationalizability.beliefValue N i μ y := by
  have hk : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k
    rcases eq_or_ne k i with h | h
    · exact Or.inl h
    · exact Or.inr ((fin2_eq_rev_of_ne i k h).trans (fin2_eq_rev_of_ne i j hji).symm)
  set α' := Function.update α i (MixedCorrelatedEvolutionary.degenerate y) with hα'
  have hα'j : α' j = α j := Function.update_of_ne hji _ _
  rw [← Function.update_eq_self j α', MixedCorrelatedEvolutionary.expectedPayoff_update_eq_sum,
    hα'j, hα, beliefMarginal, sum_pmfToVec_map_mul, Rationalizability.beliefValue_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hdeg : Function.update α' j (MixedCorrelatedEvolutionary.degenerate (b ⟨j, hji⟩)) =
      fun k => MixedCorrelatedEvolutionary.degenerate (StrategicGames.combine b y k) := by
    funext k
    rcases hk k with rfl | rfl
    · rw [Function.update_of_ne hji.symm, hα', Function.update_self,
        StrategicGames.combine_self]
    · rw [Function.update_self, StrategicGames.combine_of_ne b y hji]
  rw [hdeg, MixedCorrelatedEvolutionary.expectedPayoff_degenerate]

/-- The mixed strategy profile `(α₁, α₂) = (μ₂(ω), μ₁(ω))` of Proposition 78.1: player `j`'s
mixed strategy is the other player's belief `μ_{j.rev}(ω)`, read on `Aⱼ`. -/
noncomputable def EpistemicModel.beliefMixedProfile {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    (M : EpistemicModel (Fin 2) Ω A) (ω : Ω) : MixedCorrelatedEvolutionary.MixedProfile A :=
  fun j => ⟨Rationalizability.pmfToVec (beliefMarginal (M.belief j.rev ω) j (fin2_ne_rev j)),
    Rationalizability.isMixedStrategy_pmfToVec _⟩

/-- The mixed strategy of `i.rev` in `beliefMixedProfile` is player `i`'s belief. -/
theorem beliefMixedProfile_rev {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    (M : EpistemicModel (Fin 2) Ω A) (ω : Ω) (i : Fin 2) :
    (M.beliefMixedProfile ω i.rev).1 =
      Rationalizability.pmfToVec (beliefMarginal (M.belief i ω) i.rev (fin2_ne_rev i).symm) := by
  fin_cases i <;> rfl

/-- Condition (a) of Proposition 78.1 (O&R, p. 78), for any players `i`, `j`: in state `ω`
player `i` *knows player `j`'s belief*, `Pᵢ(ω) ⊆ {ω' : μⱼ(ω') = μⱼ(ω)}`. -/
def EpistemicModel.KnowsBelief (M : EpistemicModel ι Ω A) (i j : ι) (ω : Ω) : Prop :=
  M.info i ω ⊆ {ω' | M.belief j ω' = M.belief j ω}

/-- Condition (c) of Proposition 78.1 (O&R, p. 78), for any players `i`, `j`: in state `ω`
player `i` *knows that `j` is rational*: `aⱼ(ω')` is a best response to `μⱼ(ω')` for every
`ω' ∈ Pᵢ(ω)`. -/
def EpistemicModel.KnowsRational [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (i j : ι) (ω : Ω) : Prop :=
  ∀ ω' ∈ M.info i ω, M.IsRational N j ω'

/-- **Proposition 78.1** (O&R, p. 78). Two players, finite action sets (mixed strategies of
Chapter 3), payoff functions. If in the state `ω` each player `i` (with `j ≠ i`) (a) knows the
other player's belief, `Pᵢ(ω) ⊆ {ω' : μⱼ(ω') = μⱼ(ω)}`, (b) has a belief consistent with his
knowledge, the support of `μᵢ(ω)` is a subset of `{aⱼ(ω') : ω' ∈ Pᵢ(ω)}`, and (c) knows that
the other is rational, `aⱼ(ω')` is a best response to `μⱼ(ω')` for all `ω' ∈ Pᵢ(ω)`, then
`(α₁, α₂) = (μ₂(ω), μ₁(ω))` is a mixed strategy Nash equilibrium. Partitionality is not
used. -/
theorem proposition_78_1 {A : Fin 2 → Type*} [∀ k, Fintype (A k)]
    (N : MWG.NoncooperativeGames.NormalForm (Fin 2) A) (M : EpistemicModel (Fin 2) Ω A) (ω : Ω)
    (ha : ∀ i j, j ≠ i → M.KnowsBelief i j ω)
    (hb : ∀ i j (hji : j ≠ i), ∀ b ∈ (M.belief i ω).support,
      ∃ ω' ∈ M.info i ω, b ⟨j, hji⟩ = M.act j ω')
    (hc : ∀ i j, j ≠ i → M.KnowsRational N i j ω) :
    MixedCorrelatedEvolutionary.IsMixedNE N (M.beliefMixedProfile ω) := by
  classical
  rw [MixedCorrelatedEvolutionary.lemma_33_2_pure]
  intro i a ha0 y
  have hne : i ≠ i.rev := fin2_ne_rev i
  have hsupp : a ∈ (beliefMarginal (M.belief i.rev ω) i hne).support := by
    rw [PMF.mem_support_iff]
    intro h0
    have h1 : (M.beliefMixedProfile ω i).1 a = 0 := by
      change (beliefMarginal (M.belief i.rev ω) i hne a).toReal = 0
      rw [h0, ENNReal.toReal_zero]
    exact ha0.ne' h1
  rw [beliefMarginal, PMF.support_map] at hsupp
  obtain ⟨b, hb', rfl⟩ := hsupp
  obtain ⟨ω', hω', hbω'⟩ := hb i.rev i hne b hb'
  have hrat := hc i.rev i hne ω' hω'
  have hbel : M.belief i ω' = M.belief i ω := ha i.rev i hne hω'
  rw [expectedPayoff_eq_beliefValue N _ hne.symm (M.belief i ω) (beliefMixedProfile_rev M ω i),
    expectedPayoff_eq_beliefValue N _ hne.symm (M.belief i ω) (beliefMixedProfile_rev M ω i)]
  dsimp only
  rw [hbω', ← hbel]
  exact hrat y

/-- **Proposition 78.1** (O&R, p. 78), non-vacuity: in the one-state model of `soloGame` at
`(true, true)` the hypotheses (a)-(c) hold, and the conclusion is the degenerate equilibrium. -/
theorem proposition_78_1_instance :
    (∀ i j, j ≠ i → (diracModel soloNash).KnowsBelief i j ()) ∧
      (∀ i j (hji : j ≠ i), ∀ b ∈ ((diracModel soloNash).belief i ()).support,
        ∃ ω' ∈ (diracModel soloNash).info i (), b ⟨j, hji⟩ = (diracModel soloNash).act j ω') ∧
      (∀ i j, j ≠ i → (diracModel soloNash).KnowsRational soloGame i j ()) ∧
      MixedCorrelatedEvolutionary.IsMixedNE soloGame
        ((diracModel soloNash).beliefMixedProfile ()) := by
  have ha : ∀ i j, j ≠ i → (diracModel soloNash).KnowsBelief i j () :=
    fun _ _ _ _ _ => rfl
  have hb : ∀ i j (hji : j ≠ i), ∀ b ∈ ((diracModel soloNash).belief i ()).support,
      ∃ ω' ∈ (diracModel soloNash).info i (), b ⟨j, hji⟩ = (diracModel soloNash).act j ω' :=
    fun i => (isConsistent_two_iff _ i ()).mp (proposition_77_1_instance i).2.1
  have hc : ∀ i j, j ≠ i → (diracModel soloNash).KnowsRational soloGame i j () :=
    fun _ j _ _ _ => (proposition_77_1_instance j).2.2
  exact ⟨ha, hb, hc, proposition_78_1 soloGame _ () ha hb hc⟩

/-! ### Beliefs derived from a common prior (claim 5.4 (i), p. 78) -/

/-- Player `i`'s belief in state `ω` is *derived from the prior* `ρ` (a weight on the finite
set `Ω`; O&R, §5.4, pp. 78 and 81): `μᵢ(ω)` is the image under `a₋ᵢ` of `ρ(· | Pᵢ(ω))`, that
is, `μᵢ(ω)(b) = ρ({ω' : a₋ᵢ(ω') = b} | Pᵢ(ω))` for every `b ∈ A₋ᵢ`. -/
def EpistemicModel.IsBeliefFromPrior [Fintype Ω] (ρ : Ω → ℝ) (M : EpistemicModel ι Ω A)
    (i : ι) (ω : Ω) : Prop :=
  ∀ b, (M.belief i ω b).toReal =
    priorCondProb ρ {ω' | StrategicGames.others (M.profile ω') i = b} (M.info i ω)

/-- Every player's belief in every state is derived from the common prior `ρ`. -/
def EpistemicModel.IsDerivedFromPrior [Fintype Ω] (ρ : Ω → ℝ) (M : EpistemicModel ι Ω A) :
    Prop :=
  ∀ i ω, M.IsBeliefFromPrior ρ i ω

/-- **Claim** (O&R, §5.4, p. 78). Beliefs derived from a common prior are consistent with
knowledge (condition (b) of Propositions 77.1 and 78.1). The book adds `ρ(Pᵢ(ω)) > 0`; it is
not needed (and is implied, `IsBeliefFromPrior.cell_pos`). -/
theorem claim_5_4_i [Fintype Ω] (ρ : Ω → ℝ) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) : M.IsConsistent i ω := by
  intro b hb
  have hne : (M.belief i ω b).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hb, PMF.apply_ne_top _ _⟩
  rw [h b, priorCondProb] at hne
  have hnum : ∑ ω', ({ω' | StrategicGames.others (M.profile ω') i = b} ∩ M.info i ω).indicator
      ρ ω' ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hne
    exact hne rfl
  obtain ⟨ω', _, hω'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum
  have hmem := Set.mem_of_indicator_ne_zero hω'
  exact ⟨ω', hmem.2, hmem.1⟩

/-- **Claim** (O&R, §5.4, p. 81): if `μᵢ(ω)` is derived from a nonnegative prior `ρ`, then
`ρ(Pᵢ(ω)) > 0` (the hypothesis of Exercise 81.1 is implied). -/
theorem EpistemicModel.IsBeliefFromPrior.cell_pos [Fintype Ω] {ρ : Ω → ℝ}
    (hρ : ∀ ω, 0 ≤ ρ ω) {M : EpistemicModel ι Ω A} {i : ι} {ω : Ω}
    (h : M.IsBeliefFromPrior ρ i ω) : 0 < ∑ ω', (M.info i ω).indicator ρ ω' := by
  obtain ⟨b, hb⟩ := (M.belief i ω).support_nonempty
  have hne : (M.belief i ω b).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hb, PMF.apply_ne_top _ _⟩
  rw [h b, priorCondProb] at hne
  have hden : ∑ ω', (M.info i ω).indicator ρ ω' ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hne
    exact hne rfl
  exact lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ =>
    Set.indicator_nonneg (fun ω'' _ => hρ ω'') ω') (Ne.symm hden)

/-- The conditional probability `ρ(· | C)` as a probability mass function on the finite set
`Ω` (for a nonnegative weight `ρ` with `ρ(C) > 0`). -/
noncomputable def condPMF [Fintype Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (C : Set Ω)
    (hC : 0 < ∑ ω, C.indicator ρ ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (C.indicator ρ ω / ∑ ω', C.indicator ρ ω')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ =>
        div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) ω) hC.le,
      ← Finset.sum_div, div_self hC.ne', ENNReal.ofReal_one])

/-- The epistemic model in which the beliefs are derived from a common prior `ρ` with
`ρ(Pᵢ(ω)) > 0` for all `i` and `ω`: `μᵢ(ω)` is the image of `ρ(· | Pᵢ(ω))` under `a₋ᵢ`. -/
noncomputable def EpistemicModel.ofPrior [Fintype Ω] (info : ι → Ω → Set Ω)
    (hinfo : ∀ i, IsPartitional (info i)) (act : (i : ι) → Ω → A i) (ρ : Ω → ℝ)
    (hρ : ∀ ω, 0 ≤ ρ ω) (hpos : ∀ i ω, 0 < ∑ ω', (info i ω).indicator ρ ω') :
    EpistemicModel ι Ω A where
  info := info
  partitional := hinfo
  act := act
  belief i ω := (condPMF ρ hρ (info i ω) (hpos i ω)).map
    fun ω' => StrategicGames.others (fun k => act k ω') i

/-- The beliefs of `EpistemicModel.ofPrior` are derived from the prior (the bundle
`IsDerivedFromPrior` is satisfied by every such model). -/
theorem EpistemicModel.ofPrior_isDerivedFromPrior [Fintype Ω] (info : ι → Ω → Set Ω)
    (hinfo : ∀ i, IsPartitional (info i)) (act : (i : ι) → Ω → A i) (ρ : Ω → ℝ)
    (hρ : ∀ ω, 0 ≤ ρ ω) (hpos : ∀ i ω, 0 < ∑ ω', (info i ω).indicator ρ ω') :
    (EpistemicModel.ofPrior info hinfo act ρ hρ hpos).IsDerivedFromPrior ρ := by
  classical
  intro i ω b
  change ((condPMF ρ hρ (info i ω) (hpos i ω)).map
    (fun ω' => StrategicGames.others (fun k => act k ω') i) b).toReal = _
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top], priorCondProb,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have hnn : 0 ≤ (info i ω).indicator ρ ω' / ∑ ω'', (info i ω).indicator ρ ω'' :=
    div_nonneg (Set.indicator_nonneg (fun ω _ => hρ ω) ω') (hpos i ω).le
  split_ifs with hb
  · rw [condPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hnn]
    by_cases hC : ω' ∈ info i ω
    · have hmem : ω' ∈ {ω' | StrategicGames.others
          ((EpistemicModel.ofPrior info hinfo act ρ hρ hpos).profile ω') i = b} ∩
          (EpistemicModel.ofPrior info hinfo act ρ hρ hpos).info i ω := ⟨hb.symm, hC⟩
      rw [Set.indicator_of_mem hC, Set.indicator_of_mem hmem]
      rfl
    · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem fun h => hC h.2]
      rfl
  · rw [ENNReal.toReal_zero, Set.indicator_of_notMem fun h => hb h.1.symm, zero_div]

/-! ### Exercise 81.1 (p. 81) and claim 5.4 (v) -/

/-- Under beliefs derived from a prior, player `i`'s expected payoff from `y` against `μᵢ(ω)`
is the conditional expectation `E[uᵢ(a₋ᵢ(·), y) | Pᵢ(ω)]` (any action sets). -/
theorem beliefValue_eq_priorCondExp [Fintype Ω] [DecidableEq ι]
    (N : MWG.NoncooperativeGames.NormalForm ι A) {M : EpistemicModel ι Ω A} {ρ : Ω → ℝ}
    {i : ι} {ω : Ω} (h : M.IsBeliefFromPrior ρ i ω) (y : A i) :
    Rationalizability.beliefValue N i (M.belief i ω) y =
      priorCondExp ρ (fun ω' => N.payoff i (Function.update (M.profile ω') i y))
        (M.info i ω) := by
  classical
  set f : Ω → StrategicGames.OthersProfile A i :=
    fun ω' => StrategicGames.others (M.profile ω') i with hfdef
  set C := M.info i ω with hCdef
  set g : StrategicGames.OthersProfile A i → ℝ :=
    fun b => N.payoff i (StrategicGames.combine b y) with hgdef
  set s : Finset (StrategicGames.OthersProfile A i) := Finset.univ.image f with hsdef
  have hE : ∀ b ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω' =
      if f ω' = b then C.indicator ρ ω' else 0 := by
    intro b ω'
    by_cases hb : f ω' = b
    · by_cases hC : ω' ∈ C
      · rw [Set.indicator_of_mem (show ω' ∈ {ω' | f ω' = b} ∩ C from ⟨hb, hC⟩),
          Set.indicator_of_mem hC, ite_eq_left_of_eq_true _ _ (eq_true hb)]
      · rw [Set.indicator_of_notMem fun hm => hC hm.2, Set.indicator_of_notMem hC,
          ite_eq_left_of_eq_true _ _ (eq_true hb)]
    · rw [Set.indicator_of_notMem fun hm => hb hm.1, ite_eq_right_of_eq_false _ _ (eq_false hb)]
  have hμ : ∀ b, (M.belief i ω b).toReal =
      (∑ ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω') / ∑ ω', C.indicator ρ ω' := h
  have hzero : ∀ b ∉ s, (M.belief i ω b).toReal * g b = 0 := by
    intro b hb
    have hnum : ∑ ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω' = 0 :=
      Finset.sum_eq_zero fun ω' _ => Set.indicator_of_notMem
        (fun hm => hb (Finset.mem_image.mpr ⟨ω', Finset.mem_univ _, hm.1⟩)) ρ
    rw [hμ b, hnum, zero_div, zero_mul]
  unfold Rationalizability.beliefValue
  rw [tsum_eq_sum (s := s) hzero]
  unfold priorCondExp
  calc ∑ b ∈ s, (M.belief i ω b).toReal * g b
      = ∑ b ∈ s, (∑ ω', ({ω' | f ω' = b} ∩ C).indicator ρ ω' * g b) /
          ∑ ω', C.indicator ρ ω' :=
        Finset.sum_congr rfl fun b _ => by rw [hμ b, div_mul_eq_mul_div, Finset.sum_mul]
    _ = (∑ ω', ∑ b ∈ s, ({ω' | f ω' = b} ∩ C).indicator ρ ω' * g b) /
          ∑ ω', C.indicator ρ ω' := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ = (∑ ω', C.indicator (fun ω' => ρ ω' * N.payoff i (Function.update (M.profile ω') i y))
          ω') / ∑ ω', C.indicator ρ ω' := by
        congr 1
        refine Finset.sum_congr rfl fun ω' _ => ?_
        simp only [hE, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, ite_eq_left_of_eq_true _ _
          (eq_true (Finset.mem_image_of_mem f (Finset.mem_univ ω')))]
        by_cases hC : ω' ∈ C
        · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC, hgdef, hfdef]
          simp only [StrategicGames.combine_others]
        · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC, zero_mul]

/-- A conditional expectation depends only on the values of the random variable on the
conditioning event. -/
theorem priorCondExp_congr [Fintype Ω] (ρ : Ω → ℝ) {X Y : Ω → ℝ} {C : Set Ω}
    (h : ∀ ω ∈ C, X ω = Y ω) : priorCondExp ρ X C = priorCondExp ρ Y C := by
  unfold priorCondExp
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hC : ω ∈ C
  · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC, h ω hC]
  · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC]

/-- The correlated structure `⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` of Exercise 81.1 (Definition 45.1, OR2's
`CorrelatedStructure`): `𝒫ᵢ` is the partition induced by `Pᵢ` (its range) and player `i`'s
strategy is `aᵢ`, measurable because each player knows his own action. -/
def EpistemicModel.toCorrelatedStructure [Fintype Ω] (M : EpistemicModel ι Ω A)
    (ρ : MixedCorrelatedEvolutionary.MixedStrategy Ω) (hown : ∀ i ω, M.KnowsOwnAction i ω) :
    MixedCorrelatedEvolutionary.CorrelatedStructure ι Ω A where
  prob := ρ
  info i := Set.range (M.info i)
  isPartition i := (isPartitionOf_range (M.partitional i)).1
  strategy := M.act
  measurable i := by
    rintro _ ⟨ω₀, rfl⟩ ω hω ω' hω'
    rw [hown i ω₀ ω hω, hown i ω₀ ω' hω']

/-- **Exercise 81.1** (O&R, p. 81). On a finite set of states (Definition 45.1 needs it): if
every player is rational in every state, every player's belief in every state is derived from
the common prior `ρ`, and `aᵢ(ω') = aᵢ(ω)` for each `i` and each `ω' ∈ Pᵢ(ω)`, then
`⟨(Ω, ρ), (𝒫ᵢ), (aᵢ)⟩` (`𝒫ᵢ` the partition induced by `Pᵢ`) is a correlated equilibrium. The
printed hypothesis `ρ(Pᵢ(ω)) > 0` is implied (`IsBeliefFromPrior.cell_pos`). -/
theorem exercise_81_1 [Fintype Ω] [DecidableEq ι] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (ρ : MixedCorrelatedEvolutionary.MixedStrategy Ω)
    (hrat : ∀ i ω, M.IsRational N i ω) (hprior : M.IsDerivedFromPrior ρ.1)
    (hown : ∀ i ω, M.KnowsOwnAction i ω) :
    (M.toCorrelatedStructure ρ hown).IsCE N := by
  intro i τ hτ
  set S := M.toCorrelatedStructure ρ hown with hSdef
  have hρ : ∀ ω, 0 ≤ ρ.1 ω := ρ.2.1
  have key : ∀ σ : Ω → A i, MixedCorrelatedEvolutionary.IsInfoMeasurable (S.info i) σ →
      S.devPayoff N i σ =
        ∑ ω, ρ.1 ω * Rationalizability.beliefValue N i (M.belief i ω) (σ ω) := by
    intro σ hσ
    have htower := priorCondExp_tower hρ (M.partitional i)
      (fun ω => N.payoff i (Function.update (S.outcome ω) i (σ ω))) Set.univ
      (fun _ _ => Set.subset_univ _)
    simp only [Set.indicator_univ] at htower
    change ∑ ω, ρ.1 ω * N.payoff i (Function.update (S.outcome ω) i (σ ω)) = _
    rw [← htower]
    refine Finset.sum_congr rfl fun ω₀ _ => ?_
    congr 1
    rw [beliefValue_eq_priorCondExp N (hprior i ω₀)]
    refine priorCondExp_congr ρ.1 fun ω hω => ?_
    rw [hσ _ ⟨ω₀, rfl⟩ ω hω ω₀ ((M.partitional i).mem_self ω₀)]
    rfl
  rw [key τ hτ, ← S.devPayoff_self, key (S.strategy i) (S.measurable i)]
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hrat i ω (τ ω)) (hρ ω)

/-- **Claim** (O&R, §5.4, p. 81). Under the hypotheses of Exercise 81.1 (finite game), "the
distribution of the players' actions over `Ω` is a correlated equilibrium": the outcome
distribution `a_*ρ` satisfies the obedience constraints, and the canonical structure on it is a
correlated equilibrium with the same payoffs (OR2's `proposition_47_1`). -/
theorem claim_5_4_v [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (N : MWG.NoncooperativeGames.NormalForm ι A)
    (M : EpistemicModel ι Ω A) (ρ : MixedCorrelatedEvolutionary.MixedStrategy Ω)
    (hrat : ∀ i ω, M.IsRational N i ω) (hprior : M.IsDerivedFromPrior ρ.1)
    (hown : ∀ i ω, M.KnowsOwnAction i ω) :
    MixedCorrelatedEvolutionary.IsObedient N (M.toCorrelatedStructure ρ hown).outcomeDist ∧
      (MixedCorrelatedEvolutionary.canonical
        (M.toCorrelatedStructure ρ hown).outcomeDist).IsCE N ∧
      ∀ i, (MixedCorrelatedEvolutionary.canonical
        (M.toCorrelatedStructure ρ hown).outcomeDist).payoff N i =
          (M.toCorrelatedStructure ρ hown).payoff N i := by
  have hce := exercise_81_1 N M ρ hrat hprior hown
  exact ⟨MixedCorrelatedEvolutionary.obedient_outcomeDist hce,
    (MixedCorrelatedEvolutionary.proposition_47_1 hce).1,
    (MixedCorrelatedEvolutionary.proposition_47_1 hce).2.2⟩

/-- The point mass on the single state of `Unit`, as a probability vector. -/
def unitPrior : MixedCorrelatedEvolutionary.MixedStrategy Unit :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

/-- **Exercise 81.1** (O&R, p. 81), non-vacuity: the one-state model of `soloGame` at
`(true, true)` satisfies all hypotheses (rationality everywhere, beliefs derived from the prior
`unitPrior`, knowledge of one's own action), so its correlated structure is a correlated
equilibrium. -/
theorem exercise_81_1_instance :
    (∀ i ω, (diracModel soloNash).IsRational soloGame i ω) ∧
      (diracModel soloNash).IsDerivedFromPrior unitPrior.1 ∧
      ∃ hown : ∀ i ω, (diracModel soloNash).KnowsOwnAction i ω,
        ((diracModel soloNash).toCorrelatedStructure unitPrior hown).IsCE soloGame := by
  have hrat : ∀ i ω, (diracModel soloNash).IsRational soloGame i ω :=
    fun i _ => (proposition_77_1_instance i).2.2
  have hprior : (diracModel soloNash).IsDerivedFromPrior unitPrior.1 := by
    intro i ω b
    change (PMF.pure (StrategicGames.others soloNash i) b).toReal = _
    rw [PMF.pure_apply, priorCondProb]
    by_cases hb : b = StrategicGames.others soloNash i
    · subst hb
      have hmem : ∀ ω', ω' ∈ ({ω' | StrategicGames.others ((diracModel soloNash).profile ω') i =
          StrategicGames.others soloNash i} ∩ (diracModel soloNash).info i ω) :=
        fun _ => ⟨rfl, trivial⟩
      rw [Set.eq_univ_of_forall hmem]
      simp [unitPrior, diracModel]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ENNReal.toReal_zero]
      have : ({ω' | StrategicGames.others ((diracModel soloNash).profile ω') i = b} ∩
          (diracModel soloNash).info i ω) = ∅ := by
        ext ω'
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun h _ => hb h.symm
      rw [this, Set.indicator_empty]
      simp
  have hown : ∀ i ω, (diracModel soloNash).KnowsOwnAction i ω := fun _ _ _ _ => rfl
  exact ⟨hrat, hprior, hown, exercise_81_1 soloGame _ unitPrior hrat hprior hown⟩

end OR.KnowledgeEquilibrium
