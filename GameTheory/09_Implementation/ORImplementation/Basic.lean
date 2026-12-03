/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.AuctionsAttrition
import ORPerfectInformation.ExtensiveGame
import MWGMechanismDesign.NashImplementation

/-!
# The implementation problem

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.1 "Introduction" and §10.2
"The Implementation Problem" (pp. 177-180), and the definitions opening §10.3 "Implementation
in Dominant Strategies" (p. 181, up to Proposition 181.2).

This module is the reusable framework of the chapter.

* **Preference profiles and choice rules** (§10.2, p. 178). A profile is `PrefProfile ι C`
  (a relation `p i` for each player; `IsPrefProfile p` says each is an O&R preference relation,
  OR1 `IsPreference`). The set `P` of admissible profiles is an arbitrary
  `Set (PrefProfile ι C)`: it need not be a product of individual preference sets. A *choice
  rule* is `ChoiceRule ι C = PrefProfile ι C → Set C` (only its values on `P` matter; values may
  be empty), and a *choice function* is one that is singleton-valued on `P`
  (`IsChoiceFunction`, `claim_10_2_a`).
* **Game forms** (p. 178-179). A strategic game form `⟨N, (Aᵢ), g⟩` with consequences in `C` is
  exactly MWG's `Mechanism A C` (Definition 23.B.3: strategy sets and an outcome function), so
  `StrategicGameForm` is an abbreviation for it. Together with a profile it induces OR1's
  strategic game `StrategicGame.ofConsequences` (`inducedGame`, `claim_10_2_b`). An extensive
  game form with perfect information adds an outcome function `g : Z → C` to OR5's
  `ExtensiveGameForm` (`ExtGameForm`, `inducedExtGame`, `claim_10_2_c`).
* **Environments and solution concepts** (p. 179). `Environment` holds `N` (finite, `|N| ≥ 2`),
  `C` and `P`; the set `G` of game forms is a separate argument (`GameFormSet`, a set of game
  forms for every family of action types). A solution concept is a family
  `SolutionConcept ι C` of maps (game form, profile) ↦ set of action profiles, or for extensive
  forms `ExtSolutionConcept` with values in sets of terminal histories (`claim_10_2_d`). The
  concrete concepts are `dse` (dominant strategy equilibrium), `nash` (Nash equilibrium) and
  `spe` (outcomes of subgame perfect equilibria, extensive forms), defined directly from the
  profile and bridged to OR1/OR5 by `Iff.rfl` (`mem_dseSet_iff`, `mem_nashSet_iff`,
  `mem_speSet_iff`).
* **Implementation** (Definitions 179.1 and 179.2). `SImplements S P G f` (`g(S(G, ≿)) = f(≿)`
  for every `≿ ∈ P`), `SImplementable`, its extensive version `ExtSImplements`, and truthful
  implementation `TruthfullySImplements` with action sets `Aᵢ = P`. `claim_10_1_a`: a game form
  and a solution concept induce a correspondence, the only rule they implement.
  `claim_10_2_e`: neither notion implies the other.
* **Dominant strategy equilibrium** (Definition 181.1) `IsDSE`, equal to "every action is
  weakly dominant" (OR1 `StrategicGame.IsWeaklyDominantAction`); every DSE is a Nash equilibrium
  (`claim_10_3_a`), and a DSE action need not dominate the other actions (`claim_10_3_b`).
  Dictatorial choice rules (`IsDictatorial`, `claim_10_3_c`).
* **Bridges to MWG Chapter 23**: for types `θ` with Bernoulli utilities `u`, the profile
  `typeProfile u θ` of induced preferences; MWG's `IsNashAt` is membership in `nashSet`
  (`isNashAt_iff`), MWG's `FullyImplementsInNash` is O&R's Nash implementation over the
  induced profiles (`fullyImplementsInNash_iff`, `sImplements_nash_iff`), and MWG's
  `IsDominantStrategyEquilibrium` is "at every type profile the strategies played form an O&R
  DSE" (`isDominantStrategyEquilibrium_iff`).

Departures: O&R write `f : P → C` for set-valued rules; we use `PrefProfile ι C → Set C` and
quantify over `P`. The solution sets `dseSet`, `nashSet` are defined for every profile; they
agree with OR1's notions on preference profiles. The book's `|N| ≥ 2` and finiteness of `N`
are fields of `Environment` and are not assumed by the implementation notions.
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

/-! ### Preference profiles and choice rules (§10.2, p. 178) -/

/-- A preference profile `(≿ᵢ)_{i ∈ N}` over `C`: `p i a b` reads `a ≿ᵢ b` (O&R, §10.2,
p. 178). -/
abbrev PrefProfile (ι : Type u) (C : Type v) : Type (max u v) := ι → C → C → Prop

variable {ι : Type u} {C : Type v}

/-- Every component of the profile is a preference relation (complete, reflexive,
transitive; OR1 `IsPreference`). -/
def IsPrefProfile (p : PrefProfile ι C) : Prop := ∀ i, IsPreference (p i)

/-- The set of all preference profiles over `C`. -/
def allProfiles (ι : Type u) (C : Type v) : Set (PrefProfile ι C) := {p | IsPrefProfile p}

/-- A *choice rule* (O&R, §10.2, p. 178): a set of outcomes for every profile. Only the values
on the set `P` of admissible profiles are used. -/
abbrev ChoiceRule (ι : Type u) (C : Type v) : Type (max u v) := PrefProfile ι C → Set C

/-- A *choice function* (O&R, §10.2, p. 178): a choice rule that is singleton-valued on `P`. -/
def IsChoiceFunction (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  ∀ p ∈ P, ∃ c, f p = {c}

/-- **Claim** (O&R, §10.2, p. 178). A choice rule assigns a subset of `C` to each profile in
`P`; a choice function is a singleton-valued choice rule, i.e. one of the form
`≿ ↦ {g(≿)}` for a function `g : P → C`. -/
theorem claim_10_2_a (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) :
    IsChoiceFunction P f ↔ ∃ g : P → C, ∀ p : P, f p = {g p} := by
  constructor
  · intro h
    choose g hg using fun p : P => h p.1 p.2
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩ p hp
    exact ⟨g ⟨p, hp⟩, hg ⟨p, hp⟩⟩

/-! ### Strategic game forms (§10.2, pp. 178-179) -/

/-- A *strategic game form* `⟨N, (Aᵢ), g⟩` with consequences in `C` (O&R, §10.2, p. 178): action
sets `Aᵢ` and an outcome function `g : A → C`. This is MWG's `Mechanism A C` (Definition
23.B.3), whose field `outcome` is `g`. -/
abbrev StrategicGameForm {ι : Type u} (A : ι → Type w) (C : Type v) : Type (max u v w) :=
  MWG.MechanismDesign.Mechanism A C

variable {A : ι → Type w}

/-- The strategic game `⟨N, (Aᵢ), (≿'ᵢ)⟩` induced by a game form and a preference profile:
`a ≿'ᵢ b` iff `g(a) ≿ᵢ g(b)` (O&R, §10.2, p. 179); OR1's `StrategicGame.ofConsequences`. -/
def inducedGame (G : StrategicGameForm A C) (p : PrefProfile ι C) (hp : IsPrefProfile p) :
    StrategicGame ι A :=
  StrategicGame.ofConsequences G.outcome p hp

/-- **Claim** (O&R, §10.2, pp. 178-179). A strategic game form and a preference profile induce a
strategic game: `≿'ᵢ` defined by `a ≿'ᵢ b ↔ g(a) ≿ᵢ g(b)` is a preference relation. -/
theorem claim_10_2_b (G : StrategicGameForm A C) (p : PrefProfile ι C) (hp : IsPrefProfile p) :
    (∀ i a b, (inducedGame G p hp).pref i a b ↔ p i (G.outcome a) (G.outcome b)) ∧
      ∀ i, IsPreference fun a b => p i (G.outcome a) (G.outcome b) :=
  ⟨fun _ _ _ => Iff.rfl, fun i => (inducedGame G p hp).isPreference i⟩

/-! ### Extensive game forms with perfect information (§10.2, p. 179) -/

/-- An *extensive game form with perfect information* `⟨N, H, P, g⟩` with consequences in `C`
(O&R, §10.2, p. 179): OR5's game form `⟨N, H, P⟩` and an outcome function `g : Z → C` on
terminal histories. -/
structure ExtGameForm (N : Type u) (A : Type w) (C : Type v) where
  /-- The game form `⟨N, H, P⟩` (histories in book order, player function). -/
  form : ExtensiveGameForm N A
  /-- The outcome function `g : Z → C`. -/
  outcome : form.Terminal → C

/-- The extensive game induced by an extensive game form and a preference profile: terminal
histories are ranked by their outcomes (O&R, §10.2, p. 179). -/
def inducedExtGame {N : Type u} {A : Type w} (Γ : ExtGameForm N A C) (p : PrefProfile N C)
    (hp : IsPrefProfile p) : ExtensiveGame N A where
  form := Γ.form
  pref i := consequencePref Γ.outcome (p i)
  isPreference i := (claim_2_1_b Γ.outcome (hp i)).1

/-- **Claim** (O&R, §10.2, p. 179). An extensive game form and a preference profile induce an
extensive game with the same histories and player function, in which `z ≿ᵢ z'` iff
`g(z) ≿ᵢ g(z')`, a preference relation on terminal histories. -/
theorem claim_10_2_c {N : Type u} {A : Type w} (Γ : ExtGameForm N A C) (p : PrefProfile N C)
    (hp : IsPrefProfile p) :
    (inducedExtGame Γ p hp).form = Γ.form ∧
      (∀ i z z', (inducedExtGame Γ p hp).pref i z z' ↔ p i (Γ.outcome z) (Γ.outcome z')) ∧
      ∀ i, IsPreference fun z z' : Γ.form.Terminal => p i (Γ.outcome z) (Γ.outcome z') :=
  ⟨rfl, fun _ _ _ => Iff.rfl, fun i => (inducedExtGame Γ p hp).isPreference i⟩

/-! ### Environments and solution concepts (§10.2, p. 179) -/

/-- An *environment* `⟨N, C, P, G⟩` without its set of game forms (O&R, §10.2, p. 179): a
finite player set with at least two players, outcomes `C` and a set `P` of preference profiles
over `C`. The set `G` of game forms is passed separately to the implementation notions. -/
structure Environment (ι : Type u) (C : Type v) where
  /-- `N` is finite. -/
  finite_players : Finite ι
  /-- `|N| ≥ 2`. -/
  two_le_card : 2 ≤ Nat.card ι
  /-- The set `P` of preference profiles. -/
  profiles : Set (PrefProfile ι C)
  /-- Each member of `P` is a profile of preference relations. -/
  isPrefProfile : ∀ p ∈ profiles, IsPrefProfile p

/-- A *set of strategic game forms* with consequences in `C`: for every family of action types,
the admissible game forms with those action sets (O&R's `G`, §10.2, p. 179). -/
abbrev GameFormSet (ι : Type u) (C : Type v) : Type (max u v (w + 1)) :=
  (A : ι → Type w) → Set (StrategicGameForm A C)

/-- The set of all strategic game forms (action types in the universe `w`). -/
def allGameForms : GameFormSet.{u, v, w} ι C := fun _ => Set.univ

/-- A *solution concept* for strategic game forms (O&R, §10.2, p. 179): to each game form `G`
and profile `≿` a set `S(G, ≿)` of action profiles. -/
abbrev SolutionConcept (ι : Type u) (C : Type v) : Type (max u v (w + 1)) :=
  (A : ι → Type w) → StrategicGameForm A C → PrefProfile ι C → Set (Profile A)

/-- A *solution concept* for extensive game forms (O&R, §10.2, p. 179): to each game form `Γ`
and profile `≿` a set of terminal histories of `Γ`. -/
abbrev ExtSolutionConcept (N : Type u) (C : Type v) : Type (max u v (w + 1)) :=
  (A : Type w) → (Γ : ExtGameForm N A C) → PrefProfile N C → Set Γ.form.Terminal

/-! ### Dominant strategy equilibrium (Definition 181.1) and Nash equilibrium -/

/-- A *dominant strategy equilibrium* of a strategic game (O&R, Definition 181.1, p. 181): a
profile `a*` such that for every player `i`, `(a₋ᵢ, a*ᵢ) ≿ᵢ (a₋ᵢ, aᵢ)` for every `a ∈ A`. Stated
with profiles: `c ≿ᵢ b` whenever `c₋ᵢ = b₋ᵢ` and `cᵢ = a*ᵢ` (see `definition_181_1`). -/
def IsDSE (Γ : StrategicGame ι A) (a : Profile A) : Prop :=
  ∀ i (c b : Profile A), others c i = others b i → c i = a i → Γ.pref i c b

/-- **Definition 181.1** (O&R, p. 181), as printed: `a*` is a dominant strategy equilibrium iff
for every `i` and every `a ∈ A`, `(a₋ᵢ, a*ᵢ) ≿ᵢ (a₋ᵢ, aᵢ)`. -/
theorem definition_181_1 [DecidableEq ι] (Γ : StrategicGame ι A) (a : Profile A) :
    IsDSE Γ a ↔ ∀ i (b : Profile A),
      Γ.pref i (combine (others b i) (a i)) (combine (others b i) (b i)) := by
  constructor
  · intro h i b
    exact h i _ _ (by rw [others_combine, others_combine]) (combine_self _ _)
  · intro h i c b hcb hc
    have e1 : combine (others b i) (a i) = c := by
      rw [← hcb, ← hc, combine_others_self]
    have := h i b
    rwa [e1, combine_others_self] at this

/-- **Definition 181.1** (O&R, p. 181), bridge to OR1: `a*` is a dominant strategy equilibrium
iff every `a*ᵢ` is weakly dominant in the sense of `StrategicGame.IsWeaklyDominantAction`
("at least as good as any other action, whatever the others do"). -/
theorem isDSE_iff_isWeaklyDominantAction (Γ : StrategicGame ι A) (a : Profile A) :
    IsDSE Γ a ↔ ∀ i, Γ.IsWeaklyDominantAction i (a i) :=
  Iff.rfl

/-- Definition 181.1 with `Function.update`: `(b₋ᵢ, a*ᵢ) ≿ᵢ (b₋ᵢ, x)` for all `b` and `x`. -/
theorem isDSE_iff_update [DecidableEq ι] (Γ : StrategicGame ι A) (a : Profile A) :
    IsDSE Γ a ↔ ∀ i (b : Profile A) (x : A i), Γ.pref i (update b i (a i)) (update b i x) := by
  rw [isDSE_iff_isWeaklyDominantAction]
  exact forall_congr' fun i => Γ.isWeaklyDominantAction_iff_update i (a i)

/-- **Claim** (O&R, §10.3, p. 181). Every dominant strategy equilibrium is a Nash equilibrium
(Definition 14.1): the action of each player is a best response to every profile of the other
players' actions, in particular to the equilibrium actions. -/
theorem claim_10_3_a (Γ : StrategicGame ι A) (a : Profile A) (h : IsDSE Γ a) :
    Γ.IsNashEquilibrium a :=
  fun i b hb => h i a b hb.symm rfl

/-- The game with two players, actions `Bool`, in which every player is indifferent between all
profiles (used for `claim_10_3_b`). -/
def basicIndifferentGame : StrategicGame (Fin 2) fun _ => Bool where
  pref _ _ _ := True
  isPreference _ := ⟨fun _ _ => Or.inl trivial, fun _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- **Claim** (O&R, §10.3, p. 181). That `a*` is a dominant strategy equilibrium does not imply
that `a*ᵢ` dominates, even weakly, the other actions of `i`: in a game in which everyone is
indifferent among all profiles, every profile is a DSE, and for an action `x ≠ a*ᵢ` we have
`(a₋ᵢ, a*ᵢ) ∼ᵢ (a₋ᵢ, x)` for all `a₋ᵢ`, so `a*ᵢ` is never strictly better than `x`. -/
theorem claim_10_3_b :
    ∃ (Γ : StrategicGame (Fin 2) (fun _ => Bool)) (a : Profile fun _ : Fin 2 => Bool) (i : Fin 2)
      (x : Bool), IsDSE Γ a ∧ x ≠ a i ∧
      (∀ c b : Profile fun _ : Fin 2 => Bool, others c i = others b i → c i = a i → b i = x →
        Indifferent (Γ.pref i) c b) ∧
      ¬∃ c b : Profile fun _ : Fin 2 => Bool, others c i = others b i ∧ c i = a i ∧ b i = x ∧
        Strict (Γ.pref i) c b := by
  refine ⟨basicIndifferentGame, fun _ => true, 0, false, fun _ _ _ _ _ => trivial,
    Bool.false_ne_true, fun _ _ _ _ _ => ⟨trivial, trivial⟩, ?_⟩
  rintro ⟨c, b, -, -, -, -, h⟩
  exact h trivial

/-- The dominant strategy equilibria of the game induced by `G` at the profile `≿`, defined for
every profile (O&R, Definition 181.1, p. 181): `c ≿ᵢ b` in outcomes whenever `c₋ᵢ = b₋ᵢ` and
`cᵢ = aᵢ`. -/
def dseSet (G : StrategicGameForm A C) (p : PrefProfile ι C) : Set (Profile A) :=
  {a | ∀ i (c b : Profile A), others c i = others b i → c i = a i →
    p i (G.outcome c) (G.outcome b)}

/-- The Nash equilibria of the game induced by `G` at the profile `≿`, defined for every
profile (O&R, Definition 14.1, p. 14). -/
def nashSet (G : StrategicGameForm A C) (p : PrefProfile ι C) : Set (Profile A) :=
  {a | ∀ i (b : Profile A), others b i = others a i → p i (G.outcome a) (G.outcome b)}

/-- On a preference profile, `dseSet` is the set of dominant strategy equilibria of the induced
game. -/
theorem mem_dseSet_iff (G : StrategicGameForm A C) {p : PrefProfile ι C} (hp : IsPrefProfile p)
    (a : Profile A) : a ∈ dseSet G p ↔ IsDSE (inducedGame G p hp) a :=
  Iff.rfl

/-- On a preference profile, `nashSet` is the set of Nash equilibria (OR1) of the induced
game. -/
theorem mem_nashSet_iff (G : StrategicGameForm A C) {p : PrefProfile ι C} (hp : IsPrefProfile p)
    (a : Profile A) : a ∈ nashSet G p ↔ (inducedGame G p hp).IsNashEquilibrium a :=
  Iff.rfl

/-- `dseSet` with `Function.update`: `g(b₋ᵢ, aᵢ) ≿ᵢ g(b₋ᵢ, x)` for all `i`, `b` and `x`. -/
theorem mem_dseSet_iff_update [DecidableEq ι] (G : StrategicGameForm A C) (p : PrefProfile ι C)
    (a : Profile A) :
    a ∈ dseSet G p ↔ ∀ i (b : Profile A) (x : A i),
      p i (G.outcome (update b i (a i))) (G.outcome (update b i x)) := by
  constructor
  · intro h i b x
    exact h i _ _ (by rw [others_update, others_update]) (update_self i _ b)
  · intro h i c b hcb hc
    have := h i b (b i)
    rwa [← hc, update_eq_self, ← eq_update_of_others_eq hcb] at this

/-- `nashSet` with `Function.update`: `g(a) ≿ᵢ g(a₋ᵢ, x)` for all `i` and `x`. -/
theorem mem_nashSet_iff_update [DecidableEq ι] (G : StrategicGameForm A C) (p : PrefProfile ι C)
    (a : Profile A) :
    a ∈ nashSet G p ↔ ∀ i (x : A i), p i (G.outcome a) (G.outcome (update a i x)) := by
  constructor
  · intro h i x
    exact h i _ (others_update a i x)
  · intro h i b hb
    have := h i (b i)
    rwa [← eq_update_of_others_eq hb] at this

/-- **Claim** (O&R, §10.3, p. 181), for game forms: at every profile, every dominant strategy
equilibrium is a Nash equilibrium, `dseSet G ≿ ⊆ nashSet G ≿`. -/
theorem dseSet_subset_nashSet (G : StrategicGameForm A C) (p : PrefProfile ι C) :
    dseSet G p ⊆ nashSet G p :=
  fun a h i b hb => h i a b hb.symm rfl

/-- The solution concept *dominant strategy equilibrium* (DSE; O&R, §10.3, p. 180). -/
def dse : SolutionConcept.{u, v, w} ι C := fun _ G p => dseSet G p

/-- The solution concept *Nash equilibrium* (O&R, §10.4, p. 185). -/
def nash : SolutionConcept.{u, v, w} ι C := fun _ G p => nashSet G p

/-- The outcomes (terminal histories) of the subgame perfect equilibria (OR5, Definition 97.2)
of the extensive game induced by `Γ` at `≿`; empty unless `≿` is a preference profile. -/
def speSet {N : Type u} {A : Type w} (Γ : ExtGameForm N A C) (p : PrefProfile N C) :
    Set Γ.form.Terminal :=
  {z | ∃ hp : IsPrefProfile p, ∃ s : Profile Γ.form.Strategy,
    (inducedExtGame Γ p hp).IsSubgamePerfect s ∧ Γ.form.outcome s = z}

/-- The outcomes of the Nash equilibria (OR5, Definition 93.1) of the extensive game induced by
`Γ` at `≿`; empty unless `≿` is a preference profile. -/
def extNashSet {N : Type u} {A : Type w} (Γ : ExtGameForm N A C) (p : PrefProfile N C) :
    Set Γ.form.Terminal :=
  {z | ∃ hp : IsPrefProfile p, ∃ s : Profile Γ.form.Strategy,
    (inducedExtGame Γ p hp).IsNashEquilibrium s ∧ Γ.form.outcome s = z}

/-- On a preference profile, `speSet` is the set of outcomes of subgame perfect equilibria of the
induced extensive game. -/
theorem mem_speSet_iff {N : Type u} {A : Type w} (Γ : ExtGameForm N A C) {p : PrefProfile N C}
    (hp : IsPrefProfile p) (z : Γ.form.Terminal) :
    z ∈ speSet Γ p ↔ ∃ s : Profile Γ.form.Strategy,
      (inducedExtGame Γ p hp).IsSubgamePerfect s ∧ Γ.form.outcome s = z :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩

/-- On a preference profile, `extNashSet` is the set of outcomes of Nash equilibria of the
induced extensive game. -/
theorem mem_extNashSet_iff {N : Type u} {A : Type w} (Γ : ExtGameForm N A C)
    {p : PrefProfile N C} (hp : IsPrefProfile p) (z : Γ.form.Terminal) :
    z ∈ extNashSet Γ p ↔ ∃ s : Profile Γ.form.Strategy,
      (inducedExtGame Γ p hp).IsNashEquilibrium s ∧ Γ.form.outcome s = z :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp, h⟩⟩

/-- The solution concept *subgame perfect equilibrium* for extensive game forms (O&R, §10.5,
p. 191): the set of SPE outcomes. -/
def spe : ExtSolutionConcept.{u, v, w} ι C := fun _ Γ p => speSet Γ p

/-- The solution concept *Nash equilibrium* for extensive game forms: the set of Nash
equilibrium outcomes. -/
def extNash : ExtSolutionConcept.{u, v, w} ι C := fun _ Γ p => extNashSet Γ p

/-! ### Implementation (Definitions 179.1 and 179.2) -/

/-- The game form `G` *`S`-implements* the choice rule `f` on `P` (O&R, Definition 179.1,
p. 179): `g(S(G, ≿)) = f(≿)` for every `≿ ∈ P`. -/
def SImplements (S : SolutionConcept.{u, v, w} ι C) (P : Set (PrefProfile ι C))
    (G : StrategicGameForm A C) (f : ChoiceRule ι C) : Prop :=
  ∀ p ∈ P, G.outcome '' S A G p = f p

/-- `f` is *`S`-implementable* in `⟨N, C, P, G⟩` (O&R, Definition 179.1, p. 179): some game
form in `G` `S`-implements it. -/
def SImplementable (S : SolutionConcept.{u, v, w} ι C) (𝒢 : GameFormSet.{u, v, w} ι C)
    (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  ∃ (B : ι → Type w) (G : StrategicGameForm B C), G ∈ 𝒢 B ∧ SImplements S P G f

/-- **Definition 179.1** (O&R, p. 179). `f` is `S`-implementable in `⟨N, C, P, G⟩` iff there is
a game form `G ∈ G` with outcome function `g` such that `g(S(G, ≿)) = f(≿)` for all `≿ ∈ P`. -/
theorem definition_179_1 (S : SolutionConcept.{u, v, w} ι C) (𝒢 : GameFormSet.{u, v, w} ι C)
    (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) :
    SImplementable S 𝒢 P f ↔
      ∃ (B : ι → Type w) (G : StrategicGameForm B C), G ∈ 𝒢 B ∧
        ∀ p ∈ P, G.outcome '' S B G p = f p :=
  Iff.rfl

/-- The extensive game form `Γ` *`S`-implements* `f` on `P` (O&R, Definition 179.1, p. 179,
for extensive game forms): the outcomes of the `S`-solutions are `f(≿)` for every `≿ ∈ P`. -/
def ExtSImplements {N : Type u} {B : Type w} (S : ExtSolutionConcept.{u, v, w} N C)
    (P : Set (PrefProfile N C)) (Γ : ExtGameForm N B C) (f : ChoiceRule N C) : Prop :=
  ∀ p ∈ P, Γ.outcome '' S B Γ p = f p

/-- `f` is `S`-implementable by an extensive game form in the set `𝒢` (O&R, Definition 179.1,
p. 179). -/
def ExtSImplementable {N : Type u} (S : ExtSolutionConcept.{u, v, w} N C)
    (𝒢 : (B : Type w) → Set (ExtGameForm N B C)) (P : Set (PrefProfile N C))
    (f : ChoiceRule N C) : Prop :=
  ∃ (B : Type w) (Γ : ExtGameForm N B C), Γ ∈ 𝒢 B ∧ ExtSImplements S P Γ f

/-- **Definition 179.1** (O&R, p. 179), for extensive game forms: `Γ` `S`-implements `f` iff
`g(S(Γ, ≿)) = f(≿)` for every `≿ ∈ P`, `g` mapping terminal histories to outcomes. -/
theorem definition_179_1_ext {N : Type u} (S : ExtSolutionConcept.{u, v, w} N C)
    (𝒢 : (B : Type w) → Set (ExtGameForm N B C)) (P : Set (PrefProfile N C))
    (f : ChoiceRule N C) :
    ExtSImplementable S 𝒢 P f ↔
      ∃ (B : Type w) (Γ : ExtGameForm N B C), Γ ∈ 𝒢 B ∧ ∀ p ∈ P, Γ.outcome '' S B Γ p = f p :=
  Iff.rfl

/-- `f` is DSE-implementable by some strategic game form (actions in the universe `w`). -/
def IsDSEImplementable (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  SImplementable dse.{u, v, w} allGameForms.{u, v, w} P f

/-- `f` is Nash-implementable by some strategic game form (actions in the universe `w`). -/
def IsNashImplementable (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  SImplementable nash.{u, v, w} allGameForms.{u, v, w} P f

/-- The constant game form: every player has the single action `PUnit` and the outcome is
`c`. -/
def constForm (ι : Type u) (c : C) : StrategicGameForm (fun _ : ι => PUnit.{w + 1}) C :=
  ⟨fun _ => c⟩

/-- **Definition 179.1** (O&R, p. 179), an instance: on any set of preference profiles the
constant choice rule `≿ ↦ {c}` is DSE-implemented (and Nash-implemented) by the constant game
form, in which every action profile is a dominant strategy equilibrium. -/
theorem definition_179_1_const (P : Set (PrefProfile ι C)) (hP : ∀ p ∈ P, IsPrefProfile p)
    (c : C) :
    SImplements dse.{u, v, w} P (constForm ι c) (fun _ => {c}) ∧
      SImplements nash.{u, v, w} P (constForm ι c) (fun _ => {c}) ∧
      IsDSEImplementable.{u, v, w} P (fun _ => {c}) := by
  have hd : ∀ p ∈ P, (constForm.{u, v, w} ι c).outcome '' dseSet (constForm ι c) p = {c} := by
    intro p hp
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨a, -, rfl⟩
      rfl
    · intro hx
      exact ⟨fun _ => PUnit.unit, fun i _ _ _ _ => (hP p hp i).refl c, hx.symm⟩
  have hn : ∀ p ∈ P, (constForm.{u, v, w} ι c).outcome '' nashSet (constForm ι c) p = {c} := by
    intro p hp
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨a, -, rfl⟩
      rfl
    · intro hx
      exact ⟨fun _ => PUnit.unit, fun i _ _ => (hP p hp i).refl c, hx.symm⟩
  exact ⟨hd, hn, _, constForm ι c, Set.mem_univ _, hd⟩

/-- The truth-telling action profile `a*` with `a*ᵢ = ≿` for every `i`, in a game form whose
action sets are `Aᵢ = P` (O&R, Definition 179.2, p. 180). -/
def truthProfile (P : Set (PrefProfile ι C)) (p : PrefProfile ι C) (hp : p ∈ P) :
    Profile fun _ : ι => P :=
  fun _ => ⟨p, hp⟩

/-- The game form `G`, whose action sets are `Aᵢ = P`, *truthfully `S`-implements* `f` (O&R,
Definition 179.2, pp. 179-180): for every `≿ ∈ P`, the profile in which every player reports
`≿` is an `S`-solution of `⟨G, ≿⟩` and its outcome is in `f(≿)`. -/
def TruthfullySImplements (S : SolutionConcept.{u, v, max u v} ι C) (P : Set (PrefProfile ι C))
    (G : StrategicGameForm (fun _ : ι => P) C) (f : ChoiceRule ι C) : Prop :=
  ∀ p (hp : p ∈ P), truthProfile P p hp ∈ S _ G p ∧ G.outcome (truthProfile P p hp) ∈ f p

/-- `f` is *truthfully `S`-implementable* in `⟨N, C, P, G⟩` (O&R, Definition 179.2, p. 180),
`𝒢` being a set of game forms with action sets `P`. -/
def TruthfullySImplementable (S : SolutionConcept.{u, v, max u v} ι C)
    (P : Set (PrefProfile ι C)) (𝒢 : Set (StrategicGameForm (fun _ : ι => P) C))
    (f : ChoiceRule ι C) : Prop :=
  ∃ G ∈ 𝒢, TruthfullySImplements S P G f

/-- **Definition 179.2** (O&R, pp. 179-180). `f` is truthfully `S`-implementable iff some game
form `G ∈ G` with action sets `P` satisfies, for every `≿ ∈ P`: (i) `a* ∈ S(G, ≿)` where
`a*ᵢ = ≿` for every `i`, and (ii) `g(a*) ∈ f(≿)`. -/
theorem definition_179_2 (S : SolutionConcept.{u, v, max u v} ι C) (P : Set (PrefProfile ι C))
    (𝒢 : Set (StrategicGameForm (fun _ : ι => P) C)) (f : ChoiceRule ι C) :
    TruthfullySImplementable S P 𝒢 f ↔
      ∃ G ∈ 𝒢, ∀ p (hp : p ∈ P), (fun _ => ⟨p, hp⟩) ∈ S _ G p ∧
        G.outcome (fun _ => ⟨p, hp⟩) ∈ f p :=
  Iff.rfl

/-- `f` is truthfully DSE-implementable by some strategic game form with action sets `P`. -/
def IsTruthfullyDSEImplementable (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  TruthfullySImplementable dse.{u, v, max u v} P Set.univ f

/-- `f` is truthfully Nash-implementable by some strategic game form with action sets `P`. -/
def IsTruthfullyNashImplementable (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  TruthfullySImplementable nash.{u, v, max u v} P Set.univ f

/-! ### The correspondence induced by a game form (§10.1, p. 177) -/

/-- The correspondence from profiles to outcomes induced by a game form and a solution concept:
`≿ ↦ g(S(G, ≿))` (O&R, §10.1, p. 177). -/
def inducedRule (S : SolutionConcept.{u, v, w} ι C) (G : StrategicGameForm A C) :
    ChoiceRule ι C :=
  fun p => G.outcome '' S A G p

/-- **Claim** (O&R, §10.1, p. 177). Fixing a game form and a solution concept and varying the
preferences induces a correspondence from profiles to outcomes; the game form implements a
choice rule exactly when the rule agrees on `P` with this correspondence, and it always
implements the correspondence itself. -/
theorem claim_10_1_a (S : SolutionConcept.{u, v, w} ι C) (G : StrategicGameForm A C)
    (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) :
    (SImplements S P G f ↔ Set.EqOn (inducedRule S G) f P) ∧
      SImplements S P G (inducedRule S G) :=
  ⟨Iff.rfl, fun _ _ => rfl⟩

/-- A consequence of `claim_10_1_a`: the choice rule a game form implements on `P` is unique
on `P`. -/
theorem sImplements_unique {S : SolutionConcept.{u, v, w} ι C} {G : StrategicGameForm A C}
    {P : Set (PrefProfile ι C)} {f f' : ChoiceRule ι C} (hf : SImplements S P G f)
    (hf' : SImplements S P G f') : Set.EqOn f f' P :=
  fun p hp => (hf p hp).symm.trans (hf' p hp)

/-! ### Environments (§10.2, p. 179) -/

/-- The environment with every preference profile over `C` (`P` = all profiles), for a finite
player set with at least two players. -/
def Environment.full (ι : Type u) (C : Type v) [Finite ι] (h : 2 ≤ Nat.card ι) :
    Environment ι C :=
  ⟨inferInstance, h, allProfiles ι C, fun _ hp => hp⟩

/-- The profile in which every player is indifferent between all outcomes. -/
def indifferentProfile (ι : Type u) (C : Type v) : PrefProfile ι C := fun _ _ _ => True

/-- The indifferent profile is a preference profile. -/
theorem isPrefProfile_indifferentProfile : IsPrefProfile (indifferentProfile ι C) :=
  fun _ => ⟨fun _ _ => Or.inl trivial, fun _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- **Claim** (O&R, §10.2, p. 179). An environment consists of a finite set `N` of players with
`|N| ≥ 2`, a set `C` of outcomes and a set `P` of preference profiles over `C`; with two players
and any outcome set, all preference profiles form an environment, and `P` is nonempty. A
solution concept assigns to a strategic game form and a profile a set of action profiles
(`SolutionConcept`), and to an extensive game form and a profile a set of terminal histories
(`ExtSolutionConcept`); `dse`, `nash`, `spe` are such maps. -/
theorem claim_10_2_d (E : Environment ι C) :
    (Finite ι ∧ 2 ≤ Nat.card ι ∧ ∀ p ∈ E.profiles, IsPrefProfile p) ∧
      (Environment.full (Fin 2) C (by simp)).profiles = allProfiles (Fin 2) C ∧
      (allProfiles ι C).Nonempty :=
  ⟨⟨E.finite_players, E.two_le_card, E.isPrefProfile⟩, rfl,
    ⟨indifferentProfile ι C, isPrefProfile_indifferentProfile⟩⟩

/-! ### Truthful implementation versus implementation (§10.2, p. 180) -/

/-- Two players, outcomes `Bool`: player 0 strictly prefers `true` to `false`, player 1 is
indifferent (used for `claim_10_2_e`). -/
def basicPrefTrue : PrefProfile (Fin 2) Bool := fun i a b => i = 1 ∨ a = true ∨ b = false

/-- The set `P = {≿⁰, ≿¹}`: everyone indifferent, or player 0 prefers `true`. -/
def basicP : Set (PrefProfile (Fin 2) Bool) := {indifferentProfile (Fin 2) Bool, basicPrefTrue}

/-- The report "everyone is indifferent". -/
def basicI : basicP := ⟨indifferentProfile (Fin 2) Bool, Set.mem_insert _ _⟩

/-- The report "player 0 prefers `true`". -/
def basicT : basicP := ⟨basicPrefTrue, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩

/-- `basicPrefTrue` is a preference profile. -/
theorem basicPrefTrue_isPrefProfile : IsPrefProfile basicPrefTrue := fun i =>
  ⟨by revert i; unfold basicPrefTrue; decide, by revert i; unfold basicPrefTrue; decide,
    by revert i; unfold basicPrefTrue; decide⟩

/-- Every member of `basicP` is a preference profile. -/
theorem basicP_isPrefProfile : ∀ p ∈ basicP, IsPrefProfile p := by
  intro p hp
  simp only [basicP, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact isPrefProfile_indifferentProfile
  · exact basicPrefTrue_isPrefProfile

/-- Under `basicPrefTrue`, player 0 does not weakly prefer `false` to `true`. -/
theorem basicPrefTrue_false_true : ¬basicPrefTrue 0 false true := by
  unfold basicPrefTrue
  decide

open Classical in
/-- A game form with action sets `P`: the outcome is `false` exactly when player 0 reports
"indifferent" and player 1 reports "player 0 prefers `true`". -/
noncomputable def basicForm1 : StrategicGameForm (fun _ : Fin 2 => basicP) Bool :=
  ⟨fun a => if (a 0).1 0 false true ∧ ¬(a 1).1 0 false true then false else true⟩

open Classical in
/-- A game form with action sets `P`: the outcome is `true` exactly when player 0 reports
"indifferent". -/
noncomputable def basicForm2 : StrategicGameForm (fun _ : Fin 2 => basicP) Bool :=
  ⟨fun a => if (a 0).1 0 false true then true else false⟩

/-- The constant game form with action sets `P` and outcome `true`. -/
def basicForm3 : StrategicGameForm (fun _ : Fin 2 => basicP) Bool := ⟨fun _ => true⟩

/-- The rule `{true, false}` when everyone is indifferent and `{true}` otherwise. -/
def basicRule2 : ChoiceRule (Fin 2) Bool := fun p => {b | b = true ∨ p 0 false true}

/-- Truthful implementation without implementation: `basicForm1` truthfully DSE-implements
`≿ ↦ {true}` on `P`, but at the indifferent profile the non-truthful DSE
(indifferent, prefers-`true`) has outcome `false ∉ f(≿)`. -/
theorem claim_10_2_e_truthful_not_implements :
    TruthfullySImplements dse basicP basicForm1 (fun _ => {true}) ∧
      (∃ a ∈ dseSet basicForm1 (indifferentProfile (Fin 2) Bool),
        basicForm1.outcome a ∉ ({true} : Set Bool)) ∧
      ¬SImplements dse basicP basicForm1 (fun _ => {true}) := by
  have hbad : ![basicI, basicT] ∈ dseSet basicForm1 (indifferentProfile (Fin 2) Bool) :=
    fun _ _ _ _ _ => trivial
  have hout : basicForm1.outcome ![basicI, basicT] = false := by
    simp [basicForm1, basicI, basicT, indifferentProfile, basicPrefTrue_false_true]
  refine ⟨?_, ⟨_, hbad, by rw [hout]; decide⟩, ?_⟩
  · intro p hp
    have hp' := hp
    simp only [basicP, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · refine ⟨fun _ _ _ _ _ => trivial, ?_⟩
      simp [basicForm1, truthProfile, indifferentProfile]
    · have hg : ∀ c : Profile fun _ : Fin 2 => basicP, c 0 = ⟨basicPrefTrue, hp⟩ →
          basicForm1.outcome c = true := by
        intro c hc
        simp [basicForm1, hc, basicPrefTrue_false_true]
      refine ⟨fun i c b _ hc => ?_, hg _ rfl⟩
      fin_cases i
      · exact Or.inr (Or.inl (hg c hc))
      · exact Or.inl rfl
  · intro h
    have him := h _ (Set.mem_insert _ _)
    have hf : false ∈ basicForm1.outcome '' dse _ basicForm1 (indifferentProfile (Fin 2) Bool) :=
      ⟨_, hbad, hout⟩
    rw [him] at hf
    exact Bool.false_ne_true hf

/-- Implementation without truthful implementation: `basicForm2` (action sets `P`)
DSE-implements `basicRule2` on `P`, but at the profile in which player 0 prefers `true`, the
truthful report gives `false ∉ f(≿)`. -/
theorem claim_10_2_e_implements_not_truthful :
    SImplements dse basicP basicForm2 basicRule2 ∧
      ¬TruthfullySImplements dse basicP basicForm2 basicRule2 := by
  have hI : ∀ c : Profile fun _ : Fin 2 => basicP, c 0 = basicI →
      basicForm2.outcome c = true := by
    intro c hc
    simp [basicForm2, hc, basicI, indifferentProfile]
  have hT : ∀ c : Profile fun _ : Fin 2 => basicP, c 0 = basicT →
      basicForm2.outcome c = false := by
    intro c hc
    simp [basicForm2, hc, basicT, basicPrefTrue_false_true]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [basicP, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · refine Set.ext fun x => ⟨fun _ => Or.inr trivial, fun _ => ?_⟩
      cases x
      · exact ⟨fun _ => basicT, fun _ _ _ _ _ => trivial, hT _ rfl⟩
      · exact ⟨fun _ => basicI, fun _ _ _ _ _ => trivial, hI _ rfl⟩
    · refine Set.ext fun x => ⟨?_, ?_⟩
      · rintro ⟨a, ha, rfl⟩
        have h0 := ha 0 a (update a 0 basicI) (others_update a 0 basicI).symm rfl
        rw [hI _ (update_self 0 basicI a)] at h0
        rcases h0 with h | h | h
        · exact absurd h (by decide)
        · exact Or.inl h
        · exact absurd h (by decide)
      · rintro (rfl | h)
        · refine ⟨fun _ => basicI, fun i c b _ hc => ?_, hI _ rfl⟩
          fin_cases i
          · exact Or.inr (Or.inl (hI c hc))
          · exact Or.inl rfl
        · exact absurd h basicPrefTrue_false_true
  · intro h
    obtain ⟨-, h2⟩ := h basicPrefTrue (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hT _ rfl] at h2
    rcases h2 with h2 | h2
    · exact Bool.false_ne_true h2
    · exact basicPrefTrue_false_true h2

/-- Truthful implementation with an unattained outcome: the constant game form truthfully
DSE-implements `≿ ↦ {true, false}`, but `false` is never a DSE outcome. -/
theorem claim_10_2_e_unattained :
    TruthfullySImplements dse basicP basicForm3 (fun _ => Set.univ) ∧
      ∀ p, false ∉ basicForm3.outcome '' dseSet basicForm3 p := by
  refine ⟨fun p hp => ⟨fun i _ _ _ _ => ?_, Set.mem_univ _⟩, ?_⟩
  · exact (basicP_isPrefProfile p hp i).refl true
  · rintro p ⟨a, -, h⟩
    exact Bool.noConfusion h

/-- **Claim** (O&R, §10.2, p. 180). Truthful `S`-implementation (Definition 179.2) differs from
`S`-implementation (Definition 179.1): with `S` = DSE, two players and `P = {≿⁰, ≿¹}` of
preference profiles over `Bool`, (i)-(ii) a game form with actions `P` truthfully implements a
rule but has non-truthful solutions with outcomes outside the rule, so it does not implement
it; a game form with actions `P` implements a rule without truthfully implementing it; and
(iii) truthful implementation can leave outcomes prescribed by the rule unattained. -/
theorem claim_10_2_e :
    (∀ p ∈ basicP, IsPrefProfile p) ∧
      (TruthfullySImplements dse basicP basicForm1 (fun _ => {true}) ∧
        ¬SImplements dse basicP basicForm1 (fun _ => {true})) ∧
      (SImplements dse basicP basicForm2 basicRule2 ∧
        ¬TruthfullySImplements dse basicP basicForm2 basicRule2) ∧
      (TruthfullySImplements dse basicP basicForm3 (fun _ => Set.univ) ∧
        ¬SImplements dse basicP basicForm3 (fun _ => Set.univ)) := by
  refine ⟨basicP_isPrefProfile, ⟨claim_10_2_e_truthful_not_implements.1,
    claim_10_2_e_truthful_not_implements.2.2⟩, claim_10_2_e_implements_not_truthful,
    claim_10_2_e_unattained.1, fun h => ?_⟩
  have him := h _ (Set.mem_insert _ _)
  have hf : false ∈ basicForm3.outcome '' dse _ basicForm3 (indifferentProfile (Fin 2) Bool) := by
    rw [him]
    exact Set.mem_univ _
  exact claim_10_2_e_unattained.2 _ hf

/-! ### Dictatorial choice rules (§10.3, p. 181) -/

/-- A choice rule is *dictatorial* (O&R, §10.3, p. 181) if some player `j` weakly prefers every
selected outcome to every outcome: `∀ ≿ ∈ P, ∀ a ∈ f(≿), ∀ b ∈ C, a ≿ⱼ b`. -/
def IsDictatorial (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  ∃ j, ∀ p ∈ P, ∀ a ∈ f p, ∀ b, p j a b

/-- The rule selecting player `j`'s favourite outcomes. -/
def dictatorTop (j : ι) : ChoiceRule ι C := fun p => {c | ∀ b, p j c b}

/-- **Claim** (O&R, §10.3, p. 181). `f` is dictatorial iff there is `j` with `a ≿ⱼ b` for every
`≿ ∈ P`, `a ∈ f(≿)` and `b ∈ C`; the rule selecting the favourite outcomes of any fixed player
is dictatorial, and so is every subrule of a dictatorial rule. -/
theorem claim_10_3_c (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) :
    (IsDictatorial P f ↔ ∃ j, ∀ p ∈ P, ∀ a ∈ f p, ∀ b, p j a b) ∧
      (∀ j, IsDictatorial P (dictatorTop j)) ∧
      ∀ f' : ChoiceRule ι C, (∀ p ∈ P, f' p ⊆ f p) → IsDictatorial P f →
        IsDictatorial P f' :=
  ⟨Iff.rfl, fun j => ⟨j, fun _ _ _ ha => ha⟩, fun _ hsub ⟨j, hj⟩ =>
    ⟨j, fun p hp a ha => hj p hp a (hsub p hp ha)⟩⟩

/-! ### Bridges to MWG Chapter 23 -/

/-- The preference profile `(≿ᵢ(θᵢ))ᵢ` induced by types `θ` and Bernoulli utilities `u`
(MWG's `inducedPref`, Section 23.B). -/
def typeProfile {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ) (θ : (i : ι) → Θ i) :
    PrefProfile ι C :=
  fun i => MWG.MechanismDesign.inducedPref u i (θ i)

/-- Induced profiles are preference profiles. -/
theorem isPrefProfile_typeProfile {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (θ : (i : ι) → Θ i) : IsPrefProfile (typeProfile u θ) :=
  fun i => isPreference_iff_rational.mpr (MWG.MechanismDesign.inducedPref_rational u i (θ i))

/-- MWG's Nash equilibrium of the game induced by a mechanism at the type profile `θ`
(`IsNashAt`, Appendix B of Chapter 23) is O&R's Nash equilibrium at the induced profile. -/
theorem isNashAt_iff [DecidableEq ι] {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (G : StrategicGameForm A C) (θ : (i : ι) → Θ i) (σ : Profile A) :
    MWG.MechanismDesign.IsNashAt u G θ σ ↔ σ ∈ nashSet G (typeProfile u θ) := by
  rw [mem_nashSet_iff_update]
  exact Iff.rfl

/-- MWG's full Nash implementation of a correspondence (`FullyImplementsInNash`) is O&R's
Definition 179.1 with `S` = Nash at every induced profile. -/
theorem fullyImplementsInNash_iff [DecidableEq ι] {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (G : StrategicGameForm A C) (F : ((i : ι) → Θ i) → Set C) :
    MWG.MechanismDesign.FullyImplementsInNash u G F ↔
      ∀ θ, G.outcome '' nashSet G (typeProfile u θ) = F θ := by
  refine forall_congr' fun θ => ?_
  have : {x | ∃ σ, MWG.MechanismDesign.IsNashAt u G θ σ ∧ G.outcome σ = x} =
      G.outcome '' nashSet G (typeProfile u θ) :=
    Set.ext fun _ => ⟨fun ⟨σ, h1, h2⟩ => ⟨σ, (isNashAt_iff u G θ σ).mp h1, h2⟩,
      fun ⟨σ, h1, h2⟩ => ⟨σ, (isNashAt_iff u G θ σ).mpr h1, h2⟩⟩
  rw [this]

/-- **Definition 179.1** (O&R, p. 179), bridge to MWG: on the set `P` of profiles induced by
types, a game form Nash-implements `f` (O&R) iff it fully implements `θ ↦ f(≿(θ))` in Nash
equilibrium (MWG). -/
theorem sImplements_nash_iff [DecidableEq ι] {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (G : StrategicGameForm A C) (f : ChoiceRule ι C) :
    SImplements nash (Set.range (typeProfile u)) G f ↔
      MWG.MechanismDesign.FullyImplementsInNash u G fun θ => f (typeProfile u θ) := by
  rw [fullyImplementsInNash_iff, SImplements, Set.forall_mem_range]
  rfl

/-- **Definition 181.1** (O&R, p. 181), bridge to MWG: a strategy profile `s(·)` is a dominant
strategy equilibrium of a mechanism in MWG's sense (Definition 23.C.1) iff at every type
profile `θ` the actions `s(θ)` form an O&R dominant strategy equilibrium of the game induced
at `≿(θ)` (all type sets nonempty). -/
theorem isDominantStrategyEquilibrium_iff [DecidableEq ι] {Θ : ι → Type*}
    [∀ i, Nonempty (Θ i)] (u : (i : ι) → C → Θ i → ℝ) (G : StrategicGameForm A C)
    (s : (i : ι) → Θ i → A i) :
    MWG.MechanismDesign.IsDominantStrategyEquilibrium u G s ↔
      ∀ θ, MWG.MechanismDesign.play s θ ∈ dseSet G (typeProfile u θ) := by
  simp only [mem_dseSet_iff_update]
  constructor
  · intro h θ i b x
    exact h i (θ i) x b
  · intro h i θi s' σ
    have := h (update (fun j => Classical.arbitrary (Θ j)) i θi) i σ s'
    simp only [typeProfile, MWG.MechanismDesign.play, MWG.MechanismDesign.inducedPref,
      update_self] at this
    exact this

/-- **Claim** (O&R, §10.3, p. 181), bridge to MWG: for a choice function `F` whose value at
the profile induced by `θ` is `{f(θ)}`, O&R's dictatorship on the induced profiles is MWG's
Definition 23.C.4. -/
theorem isDictatorial_iff_dictatorial {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (f : ((i : ι) → Θ i) → C) (F : ChoiceRule ι C) (hF : ∀ θ, F (typeProfile u θ) = {f θ}) :
    IsDictatorial (Set.range (typeProfile u)) F ↔ MWG.MechanismDesign.Dictatorial u f := by
  refine exists_congr fun j => ?_
  rw [Set.forall_mem_range]
  refine forall_congr' fun θ => ?_
  rw [hF]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

end OR.Implementation
