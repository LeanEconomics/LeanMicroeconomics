import ORStrategicGames.AuctionsAttrition
import ORPerfectInformation.ExtensiveGame
import MWGMechanismDesign.NashImplementation
import MWGMechanismDesign.GibbardSatterthwaite
import MWGMechanismDesign.Quasilinear
import TIOGameTheoryManual.NashEquilibriumTwo
import MWGSocialChoice.SocialChoiceFunctions
import ORPerfectInformation.SubgamePerfect
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
set_option autoImplicit false

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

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

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Implementation in dominant strategies: the revelation principle

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.3 "Implementation in Dominant
Strategies", pp. 181-183: Lemma 181.4 (the revelation principle for DSE-implementation), the
claims after it, Exercise 182.1 and Exercise 183.1.

* **Dominant actions** (`domSet`): the dominant actions of player `j` in `⟨G, ≿⟩` depend only on
  `≿ⱼ`, and the dominant strategy equilibria are exactly the profiles of dominant actions
  (`claim_10_3_d`).
* **Lemma 181.4** (revelation principle). (a) A DSE-implementable choice rule is truthfully
  DSE-implementable (`lemma_181_4_a`): in the game form with actions `P`, the outcome is that of
  `G` when each player plays a dominant action for the preference relation he reports *about
  himself* (the book's `g'((≿(i))ᵢ) = g*((≿ᵢ(i))ᵢ)`). (b) There is a game form `G*` whose actions
  are the preference relations on `C` (`PrefRel C`) in which reporting one's own relation is a
  dominant strategy equilibrium with outcome in `f(≿)` (`lemma_181_4_b`). Both need the
  hypothesis that `f(≿)` is nonempty for every `≿ ∈ P` (the book uses it tacitly: otherwise there
  is no dominant action to report); without it both parts are false
  (`lemma_181_4_a_printed_false`, `lemma_181_4_b_printed_false`). Part (b) also needs `C ≠ ∅`
  (when `C = ∅` no game form with outcomes in `C` and nonempty action sets exists); with the
  nonemptiness hypothesis this only excludes the degenerate case `C = P = ∅`.
* **Claims** (p. 182): a rule that is not truthfully DSE-implementable is not DSE-implementable
  (`claim_10_3_e`); with strict preferences, the rule choosing player `j`'s second-ranked outcome
  is not DSE-implementable (`claim_10_3_f`, with an instance `claim_10_3_f_instance`); `G*` need
  not DSE-implement `f`, and truthful DSE-implementation does not imply DSE-implementation
  (`claim_10_3_g`).
* **Exercise 182.1**: with strict preferences, a choice function is truthfully DSE-implementable
  iff it is DSE-implementable (`exercise_182_1`), via the key step that all dominant strategy
  equilibria of a game with strict preferences have the same outcome (`dseSet_outcome_eq`;
  MWG's `dse_outcome_eq` is the same step for utility types).
* **Exercise 183.1**: the rule "the common strict favourite if there is one, otherwise `a*`" is
  not DSE-implementable when `|C| ≥ 3`, proved from Lemma 181.4(b) only (`exercise_183_1`).

Departures: nonemptiness of `f(≿)` added to Lemma 181.4 (inventory E2); `C ≠ ∅` added to (b);
Exercise 182.1 assumes `N` finite (part of the book's environment). In `claim_10_3_f` the book's
"most preferred action" is read as "most preferred outcome", and `P` is required to contain the
profile in which player `j` reports her favourite second.
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u} {C : Type v}

/-! ### Dominant actions (claim 10.3.d) -/

/-- The *dominant actions* of player `i` in a game induced by the game form `G` when `i`'s
preference relation is `r`: `g(c) ≿ᵢ g(b)` whenever `c₋ᵢ = b₋ᵢ` and `cᵢ` is the action. -/
def domSet {A : ι → Type w} (G : StrategicGameForm A C) (i : ι) (r : C → C → Prop) :
    Set (A i) :=
  {x | ∀ c b : Profile A, others c i = others b i → c i = x → r (G.outcome c) (G.outcome b)}

/-- A profile is a dominant strategy equilibrium iff every player plays a dominant action. -/
theorem mem_dseSet_iff_domSet {A : ι → Type w} (G : StrategicGameForm A C) (p : PrefProfile ι C)
    (a : Profile A) : a ∈ dseSet G p ↔ ∀ i, a i ∈ domSet G i (p i) :=
  Iff.rfl

/-- **Claim** (O&R, §10.3, p. 181, proof of Lemma 181.4). The set of dominant actions of player
`j` in `⟨G, (≿₋ⱼ, ≿ⱼ)⟩` depends only on `≿ⱼ`; consequently the dominant strategy equilibria of
`⟨G, ≿⟩` are the profiles `(aᵢ)` with each `aᵢ` dominant for `≿ᵢ`. -/
theorem claim_10_3_d {A : ι → Type w} (G : StrategicGameForm A C) (j : ι) :
    (∀ p q : PrefProfile ι C, p j = q j →
      {x : A j | ∀ c b : Profile A, others c j = others b j → c j = x →
        p j (G.outcome c) (G.outcome b)} =
      {x : A j | ∀ c b : Profile A, others c j = others b j → c j = x →
        q j (G.outcome c) (G.outcome b)}) ∧
    ∀ (p : PrefProfile ι C) (a : Profile A), a ∈ dseSet G p ↔ ∀ i, a i ∈ domSet G i (p i) :=
  ⟨fun _ _ h => by rw [h], fun _ _ => Iff.rfl⟩

/-- If `G` DSE-implements `f` on `P` and `f(≿) ≠ ∅`, every player has a dominant action at
`≿ ∈ P`. -/
theorem domSet_nonempty {A : ι → Type w} {P : Set (PrefProfile ι C)}
    {G : StrategicGameForm A C}
    {f : ChoiceRule ι C} (hG : SImplements dse P G f) (hne : ∀ p ∈ P, (f p).Nonempty)
    {p : PrefProfile ι C} (hp : p ∈ P) (i : ι) : (domSet G i (p i)).Nonempty := by
  obtain ⟨c, hc⟩ := hne p hp
  rw [← hG p hp] at hc
  obtain ⟨x, hx, -⟩ := hc
  exact ⟨x i, (hx : x ∈ dseSet G p) i⟩

/-- If `G` DSE-implements `f` on `P`, a profile of dominant actions at `≿ ∈ P` has an outcome in
`f(≿)`. -/
theorem outcome_mem_of_domSet {A : ι → Type w} {P : Set (PrefProfile ι C)}
    {G : StrategicGameForm A C} {f : ChoiceRule ι C} (hG : SImplements dse P G f)
    {p : PrefProfile ι C} (hp : p ∈ P) {x : Profile A} (hx : ∀ i, x i ∈ domSet G i (p i)) :
    G.outcome x ∈ f p := by
  rw [← hG p hp]
  exact ⟨x, hx, rfl⟩

/-- Two profiles that agree off player `i` still agree off `i` after applying an action map to
each coordinate. -/
theorem others_map_eq {A : ι → Type*} {B : ι → Type*} (a : (i : ι) → A i → B i)
    {c b : Profile A} {i : ι}
    (h : others c i = others b i) :
    others (fun k => a k (c k)) i = others (fun k => a k (b k)) i :=
  funext fun k => congrArg (a k) (congrFun h k)

/-! ### Lemma 181.4: the revelation principle -/

/-- **Lemma 181.4(a)** (O&R, pp. 181-182), corrected. If `f` is DSE-implementable and
`f(≿) ≠ ∅` for every `≿ ∈ P`, then `f` is truthfully DSE-implementable. The game form has
actions `P`; its outcome is `g((aᵢ(≿(i)ᵢ))ᵢ)` where `aᵢ(≿ᵢ)` is a dominant action of `i` in `G`
for the relation `≿(i)ᵢ` that `i` reports about himself (the book's `g'`). The nonemptiness
hypothesis is needed: `lemma_181_4_a_printed_false`. -/
theorem lemma_181_4_a (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C)
    (hne : ∀ p ∈ P, (f p).Nonempty) (hf : IsDSEImplementable.{u, v, w} P f) :
    IsTruthfullyDSEImplementable P f := by
  obtain ⟨B, G, -, hG⟩ := hf
  have hD : ∀ (s : P) i, (domSet G i (s.1 i)).Nonempty := fun s i =>
    domSet_nonempty hG hne s.2 i
  let δ : (i : ι) → P → B i := fun i s => (hD s i).some
  refine ⟨⟨fun q => G.outcome fun i => δ i (q i)⟩, Set.mem_univ _, fun p hp => ⟨?_, ?_⟩⟩
  · intro i c b hcb hc
    have hi : δ i (c i) ∈ domSet G i (p i) := by
      rw [hc]
      exact (hD ⟨p, hp⟩ i).some_mem
    exact hi _ _ (others_map_eq δ hcb) rfl
  · exact outcome_mem_of_domSet hG hp fun i => (hD ⟨p, hp⟩ i).some_mem

/-- The preference relations on `C`: the action set of every player in the revelation game form
of Lemma 181.4(b). -/
abbrev PrefRel (C : Type v) : Type v := {r : C → C → Prop // IsPreference r}

/-- The action profile in which each player reports his own preference relation. -/
def reportProfile (p : PrefProfile ι C) (hp : IsPrefProfile p) :
    Profile fun _ : ι => PrefRel C :=
  fun i => ⟨p i, hp i⟩

/-- **Lemma 181.4(b)** (O&R, pp. 181-182), corrected. If `f` is DSE-implementable and
`f(≿) ≠ ∅` for every `≿ ∈ P`, there is a game form `G*` in which every player's actions are the
preference relations on `C` such that for every `≿ ∈ P` the profile `≿` (each player reports his
own relation) is a dominant strategy equilibrium of `⟨G*, ≿⟩` and `g*(≿) ∈ f(≿)`. Here
`g*(≿) = g((aᵢ(≿ᵢ))ᵢ)`, `aᵢ(≿ᵢ)` a dominant action for `≿ᵢ` when one exists and arbitrary
otherwise. Hypotheses added: nonemptiness (`lemma_181_4_b_printed_false`) and `C ≠ ∅`. -/
theorem lemma_181_4_b [Nonempty C] (P : Set (PrefProfile ι C)) (hP : ∀ p ∈ P, IsPrefProfile p)
    (f : ChoiceRule ι C) (hne : ∀ p ∈ P, (f p).Nonempty)
    (hf : IsDSEImplementable.{u, v, w} P f) :
    ∃ G' : StrategicGameForm (fun _ : ι => PrefRel C) C, ∀ p (hp : p ∈ P),
      reportProfile p (hP p hp) ∈ dseSet G' p ∧ G'.outcome (reportProfile p (hP p hp)) ∈ f p := by
  classical
  obtain ⟨B, G, -, hG⟩ := hf
  by_cases hPn : P.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hPn
    obtain ⟨c₀, hc₀⟩ := hne p₀ hp₀
    rw [← hG p₀ hp₀] at hc₀
    obtain ⟨x₀, -, -⟩ := hc₀
    let a : (i : ι) → PrefRel C → B i := fun i r =>
      if h : (domSet G i r.1).Nonempty then h.some else x₀ i
    have ha : ∀ i (r : PrefRel C), (domSet G i r.1).Nonempty → a i r ∈ domSet G i r.1 := by
      intro i r h
      simp only [a, h, ↓reduceDIte]
      exact h.some_mem
    have hap : ∀ p (hp : p ∈ P) i, a i (reportProfile p (hP p hp) i) ∈ domSet G i (p i) :=
      fun p hp i => ha i _ (domSet_nonempty hG hne hp i)
    refine ⟨⟨fun q => G.outcome fun i => a i (q i)⟩, fun p hp => ⟨?_, ?_⟩⟩
    · intro i c b hcb hc
      have hi : a i (c i) ∈ domSet G i (p i) := by
        rw [hc]
        exact hap p hp i
      exact hi _ _ (others_map_eq a hcb) rfl
    · exact outcome_mem_of_domSet hG hp (hap p hp)
  · exact ⟨⟨fun _ => Classical.arbitrary C⟩, fun p hp => absurd ⟨p, hp⟩ hPn⟩

/-- The game form on two players with actions `Bool` whose outcome is the exclusive or of the
two actions: no player has a dominant action once he cares about the outcome. -/
def xorForm : StrategicGameForm (fun _ : Fin 2 => Bool) Bool :=
  ⟨fun a => xor (a 0) (a 1)⟩

/-- At the profile in which player `0` prefers `true` (`basicPrefTrue`), `xorForm` has no
dominant strategy equilibrium. -/
theorem dseSet_xorForm : dseSet xorForm basicPrefTrue = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  have h1 := (mem_dseSet_iff_update xorForm basicPrefTrue a).1 ha 0 a (!a 0)
  have h2 := (mem_dseSet_iff_update xorForm basicPrefTrue a).1 ha 0 (update a 1 (!a 1)) (!a 0)
  have key : ∀ a : Fin 2 → Bool,
      basicPrefTrue 0 (xor (update a 0 (a 0) 0) (update a 0 (a 0) 1))
        (xor (update a 0 (!a 0) 0) (update a 0 (!a 0) 1)) →
      basicPrefTrue 0
        (xor (update (update a 1 (!a 1)) 0 (a 0) 0) (update (update a 1 (!a 1)) 0 (a 0) 1))
        (xor (update (update a 1 (!a 1)) 0 (!a 0) 0) (update (update a 1 (!a 1)) 0 (!a 0) 1)) →
      False := by
    unfold basicPrefTrue
    decide
  exact key a h1 h2

/-- **Lemma 181.4(a)** (O&R, p. 181), as printed, is false: without `f(≿) ≠ ∅`. With two
players, `P = {≿}` where player `0` prefers `true` and player `1` is indifferent, the empty rule
is DSE-implemented by `xorForm` (no dominant strategy equilibrium exists), but no game form
truthfully DSE-implements it (the truthful outcome would have to lie in `∅`). -/
theorem lemma_181_4_a_printed_false :
    (∀ p ∈ ({basicPrefTrue} : Set (PrefProfile (Fin 2) Bool)), IsPrefProfile p) ∧
      IsDSEImplementable.{0, 0, 0} {basicPrefTrue} (fun _ => (∅ : Set Bool)) ∧
      ¬IsTruthfullyDSEImplementable {basicPrefTrue} (fun _ => (∅ : Set Bool)) := by
  refine ⟨fun p hp => by rw [Set.mem_singleton_iff.1 hp]; exact basicPrefTrue_isPrefProfile,
    ⟨_, xorForm, Set.mem_univ _, fun p hp => ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff.1 hp]
    change xorForm.outcome '' dseSet xorForm basicPrefTrue = ∅
    rw [dseSet_xorForm, Set.image_empty]
  · rintro ⟨G, -, hG⟩
    exact (hG basicPrefTrue (Set.mem_singleton _)).2

/-- **Lemma 181.4(b)** (O&R, p. 181), as printed, is false: without `f(≿) ≠ ∅`. In the setting
of `lemma_181_4_a_printed_false`, no game form with actions the preference relations has the
truthful profile's outcome in `f(≿) = ∅`. -/
theorem lemma_181_4_b_printed_false :
    IsDSEImplementable.{0, 0, 0} {basicPrefTrue} (fun _ => (∅ : Set Bool)) ∧
      ¬∃ G' : StrategicGameForm (fun _ : Fin 2 => PrefRel Bool) Bool,
        ∀ p (hp : p ∈ ({basicPrefTrue} : Set (PrefProfile (Fin 2) Bool))),
          reportProfile p (lemma_181_4_a_printed_false.1 p hp) ∈ dseSet G' p ∧
            G'.outcome (reportProfile p (lemma_181_4_a_printed_false.1 p hp)) ∈
              (∅ : Set Bool) := by
  refine ⟨lemma_181_4_a_printed_false.2.1, ?_⟩
  rintro ⟨G', hG'⟩
  exact (hG' basicPrefTrue (Set.mem_singleton _)).2

/-! ### Claims after Lemma 181.4 (p. 182) -/

/-- **Claim** (O&R, §10.3, p. 182). If `f` (with nonempty values on `P`) is not truthfully
DSE-implementable then it is not DSE-implementable (the contrapositive of Lemma 181.4(a)). -/
theorem claim_10_3_e (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C)
    (hne : ∀ p ∈ P, (f p).Nonempty) (h : ¬IsTruthfullyDSEImplementable P f) :
    ¬IsDSEImplementable.{u, v, w} P f :=
  fun hf => h (lemma_181_4_a P f hne hf)

/-- The rule choosing the outcome ranked second by player `j`: `c` is second if some `t ≠ c`
is weakly preferred to everything and `c` is weakly preferred to everything except `t`. -/
def secondRule (j : ι) : ChoiceRule ι C :=
  fun p => {c | ∃ t, t ≠ c ∧ (∀ y, p j t y) ∧ ∀ y, y ≠ t → p j c y}

/-- Under a strict preference relation, a most preferred outcome is unique. -/
theorem top_unique {r : C → C → Prop} (hr : r ∈ MWG.SocialChoice.StrictPrefs C) {t t' : C}
    (ht : ∀ y, r t y) (ht' : ∀ y, r t' y) : t = t' :=
  hr.2 t t' (ht t') (ht' t)

/-- Under a strict preference relation, the second-ranked outcome is unique, and it differs from
every most preferred outcome. -/
theorem second_unique {r : C → C → Prop} (hr : r ∈ MWG.SocialChoice.StrictPrefs C) {s s' : C}
    (hs : ∃ t, t ≠ s ∧ (∀ y, r t y) ∧ ∀ y, y ≠ t → r s y)
    (hs' : ∃ t, t ≠ s' ∧ (∀ y, r t y) ∧ ∀ y, y ≠ t → r s' y) : s = s' := by
  obtain ⟨t, hts, ht, hs⟩ := hs
  obtain ⟨t', hts', ht', hs'⟩ := hs'
  have e : t' = t := top_unique hr ht' ht
  subst e
  exact hr.2 s s' (hs s' (Ne.symm hts')) (hs' s (Ne.symm hts))

/-- **Claim** (O&R, §10.3, p. 182). If `P` contains only strict preference relations, the
choice function selecting the outcome ranked second by player `j` is not DSE-implementable:
in `G*` of Lemma 181.4(b), player `j` gains by reporting a relation in which her favourite `t`
is ranked second. Hypotheses: `f(≿) ≠ ∅` on `P`, and `P` contains, for some profile, the
profile in which `j` reports such a relation (the book's "rich" domain). -/
theorem claim_10_3_f [DecidableEq ι] (j : ι) (P : Set (PrefProfile ι C))
    (hstrict : ∀ p ∈ P, ∀ i, p i ∈ MWG.SocialChoice.StrictPrefs C)
    (hne : ∀ p ∈ P, (secondRule j p).Nonempty)
    (hrich : ∃ p ∈ P, ∃ r, update p j r ∈ P ∧ ∃ t, (∀ y, p j t y) ∧
      t ∈ secondRule j (update p j r)) :
    ¬IsDSEImplementable.{u, v, w} P (secondRule j) := by
  intro hf
  have hP : ∀ p ∈ P, IsPrefProfile p := fun p hp i =>
    isPreference_iff_rational.mpr (hstrict p hp i).1
  obtain ⟨p, hp, r, hq, t, ht, htr⟩ := hrich
  have : Nonempty C := ⟨t⟩
  obtain ⟨G', hG'⟩ := lemma_181_4_b P hP (secondRule j) hne hf
  set q := update p j r with hqdef
  obtain ⟨hdse, hs⟩ := hG' p hp
  have hs' := (hG' q hq).2
  have hqj : q j = r := by rw [hqdef, update_self]
  have hrs : r ∈ MWG.SocialChoice.StrictPrefs C := hqj ▸ hstrict q hq j
  -- the truthful outcome at `q` is `t`
  have e2 : G'.outcome (reportProfile q (hP q hq)) = t := by
    have h1 : G'.outcome (reportProfile q (hP q hq)) ∈ secondRule j q := hs'
    simp only [secondRule, Set.mem_ofPred_eq, hqj] at h1 htr
    exact second_unique hrs h1 htr
  -- the truthful outcome at `p` is not `t`
  obtain ⟨t', hts, ht', -⟩ := hs
  have e1 : t' = t := top_unique (hstrict p hp j) ht' ht
  have hoth : others (reportProfile p (hP p hp)) j = others (reportProfile q (hP q hq)) j := by
    funext k
    exact Subtype.ext (by simp [reportProfile, hqdef, update_of_ne k.2])
  have hdev := hdse j _ _ hoth rfl
  rw [e2] at hdev
  exact hts (e1.trans ((hstrict p hp j).2 _ _ (ht _) hdev))

/-- `claim_10_3_f`, non-vacuity: with outcomes `Bool` and `P` the set of all strict profiles,
the hypotheses hold (every strict relation on `Bool` ranks one outcome second, and player `j`
can swap the two outcomes), so the second-ranked rule is not DSE-implementable. -/
theorem claim_10_3_f_instance [DecidableEq ι] (j : ι) :
    (∀ p ∈ MWG.SocialChoice.StrictProfiles ι Bool, (secondRule j p).Nonempty) ∧
      (∃ p ∈ MWG.SocialChoice.StrictProfiles ι Bool, ∃ r,
        update p j r ∈ MWG.SocialChoice.StrictProfiles ι Bool ∧ ∃ t, (∀ y, p j t y) ∧
          t ∈ secondRule j (update p j r)) ∧
      ¬IsDSEImplementable.{u, 0, w} (MWG.SocialChoice.StrictProfiles ι Bool) (secondRule j) := by
  have hne : ∀ p ∈ MWG.SocialChoice.StrictProfiles ι Bool, (secondRule j p).Nonempty := by
    intro p hp
    have hc := (hp j).1.1 true false
    have hrefl : ∀ x, p j x x := fun x => complete_refl (hp j).1.1 x
    rcases hc with h | h
    · refine ⟨false, true, fun h => Bool.false_ne_true h.symm, fun y => ?_, fun y hy => ?_⟩
      · cases y
        · exact h
        · exact hrefl true
      · cases y
        · exact hrefl false
        · exact absurd rfl hy
    · refine ⟨true, false, Bool.false_ne_true, fun y => ?_, fun y hy => ?_⟩
      · cases y
        · exact hrefl false
        · exact h
      · cases y
        · exact absurd rfl hy
        · exact hrefl true
  -- `rT`: `true` first; `rF`: `false` first
  let rT : Bool → Bool → Prop := MWG.SocialChoice.natPref fun b => if b then 1 else 0
  let rF : Bool → Bool → Prop := MWG.SocialChoice.natPref fun b => if b then 0 else 1
  have hT : rT ∈ MWG.SocialChoice.StrictPrefs Bool :=
    MWG.SocialChoice.natPref_mem_strict (by intro a b; cases a <;> cases b <;> simp)
  have hF : rF ∈ MWG.SocialChoice.StrictPrefs Bool :=
    MWG.SocialChoice.natPref_mem_strict (by intro a b; cases a <;> cases b <;> simp)
  have hpT : (fun _ : ι => rT) ∈ MWG.SocialChoice.StrictProfiles ι Bool := fun _ => hT
  have hupd : update (fun _ : ι => rT) j rF ∈ MWG.SocialChoice.StrictProfiles ι Bool := by
    intro i
    by_cases hi : i = j
    · subst hi
      simpa using hF
    · simpa [update_of_ne hi] using hT
  have hrich : ∃ p ∈ MWG.SocialChoice.StrictProfiles ι Bool, ∃ r,
      update p j r ∈ MWG.SocialChoice.StrictProfiles ι Bool ∧ ∃ t, (∀ y, p j t y) ∧
        t ∈ secondRule j (update p j r) := by
    refine ⟨_, hpT, rF, hupd, true, fun y => ?_, false, Bool.false_ne_true, ?_, ?_⟩
    · cases y <;> simp [rT, MWG.SocialChoice.natPref]
    · intro y
      cases y <;> simp [rF, MWG.SocialChoice.natPref]
    · intro y hy
      cases y
      · exact absurd rfl hy
      · simp [rF, MWG.SocialChoice.natPref]
  exact ⟨hne, hrich, claim_10_3_f j _ (fun p hp i => hp i) hne hrich⟩

/-- The rule on `basicP` choosing `false` when everyone is indifferent and `true` when player
`0` prefers `true` (used for `claim_10_3_g`). -/
def basicRuleG : ChoiceRule (Fin 2) Bool := fun p => {b | b = true ↔ ¬p 0 false true}

open Classical in
/-- A truthful game form for `basicRuleG`: actions `P`, outcome `true` iff player `0` reports
the profile in which he prefers `true`. -/
noncomputable def basicFormG : StrategicGameForm (fun _ : Fin 2 => basicP) Bool :=
  ⟨fun a => if (a 0).1 0 false true then false else true⟩

open Classical in
/-- A revelation game form (actions: preference relations on `Bool`) for the constant rule
`{true}` on `basicP`: the outcome is `false` iff player `0` reports a relation with
`false ≿ true` and player `1` reports one with `true ≻ false`. -/
noncomputable def basicFormStar : StrategicGameForm (fun _ : Fin 2 => PrefRel Bool) Bool :=
  ⟨fun q => if (q 0).1 false true ∧ ¬(q 1).1 false true then false else true⟩

/-- The preference relation on `Bool` with `true ≻ false`. -/
def prefTrueRel : PrefRel Bool :=
  ⟨MWG.SocialChoice.natPref fun b => if b then 1 else 0,
    isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)⟩

/-- **Claim** (O&R, §10.3, p. 182). The game form `G*` of Lemma 181.4(b) need not DSE-implement
`f`: on `P = basicP` the constant rule `{true}` is DSE-implementable, and `basicFormStar` has the
properties of `G*` (truthful reports form a DSE with outcome `true`), but at the indifferent
profile a non-truthful DSE gives `false`. Moreover DSE-implementation is not equivalent to
truthful DSE-implementation: `basicRuleG` is truthfully DSE-implementable but not
DSE-implementable by any game form (at the indifferent profile every action profile is a DSE, so
the outcome function would be constant `false`). -/
theorem claim_10_3_g :
    IsDSEImplementable.{0, 0, w} basicP (fun _ => {true}) ∧
      (∀ p (hp : p ∈ basicP), reportProfile p (basicP_isPrefProfile p hp) ∈
          dseSet basicFormStar p ∧
        basicFormStar.outcome (reportProfile p (basicP_isPrefProfile p hp)) ∈ ({true} : Set Bool))
      ∧ ¬SImplements dse basicP basicFormStar (fun _ => {true}) ∧
      IsTruthfullyDSEImplementable basicP basicRuleG ∧
      ¬IsDSEImplementable.{0, 0, w} basicP basicRuleG := by
  refine ⟨(definition_179_1_const basicP basicP_isPrefProfile true).2.2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hp
    simp only [basicP, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · exact ⟨fun _ _ _ _ _ => trivial, by
        simp [basicFormStar, reportProfile, indifferentProfile]⟩
    · have hg : ∀ c : Profile fun _ : Fin 2 => PrefRel Bool, c 0 =
          reportProfile basicPrefTrue (basicP_isPrefProfile _ hp) 0 →
          basicFormStar.outcome c = true := by
        intro c hc
        simp [basicFormStar, hc, reportProfile, basicPrefTrue_false_true]
      refine ⟨fun i c b _ hc => ?_, Set.mem_singleton_iff.2 (hg _ rfl)⟩
      fin_cases i
      · exact Or.inr (Or.inl (hg c hc))
      · exact Or.inl rfl
  · intro h
    have him := h _ (Set.mem_insert _ _)
    let bad : Profile fun _ : Fin 2 => PrefRel Bool :=
      ![⟨indifferentProfile (Fin 2) Bool 0, isPrefProfile_indifferentProfile 0⟩, prefTrueRel]
    have hbad : bad ∈ dseSet basicFormStar (indifferentProfile (Fin 2) Bool) :=
      fun _ _ _ _ _ => trivial
    have hout : basicFormStar.outcome bad = false := by
      simp [basicFormStar, bad, prefTrueRel, indifferentProfile, MWG.SocialChoice.natPref]
    have hf : false ∈ basicFormStar.outcome '' dse _ basicFormStar
        (indifferentProfile (Fin 2) Bool) := ⟨bad, hbad, hout⟩
    rw [him] at hf
    exact Bool.false_ne_true hf
  · refine ⟨basicFormG, Set.mem_univ _, fun p hp => ?_⟩
    have hp' := hp
    simp only [basicP, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · refine ⟨fun _ _ _ _ _ => trivial, ?_⟩
      have hg : basicFormG.outcome (truthProfile basicP _ hp) = false := by
        unfold basicFormG
        dsimp only
        split_ifs with h
        · rfl
        · exact (h trivial).elim
      change basicFormG.outcome (truthProfile basicP _ hp) = true ↔ ¬True
      rw [hg]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd trivial h⟩
    · have hg : ∀ c : Profile fun _ : Fin 2 => basicP, c 0 = ⟨basicPrefTrue, hp⟩ →
          basicFormG.outcome c = true := by
        intro c hc
        simp [basicFormG, hc, basicPrefTrue_false_true]
      refine ⟨fun i c b _ hc => ?_, ?_⟩
      · fin_cases i
        · exact Or.inr (Or.inl (hg c hc))
        · exact Or.inl rfl
      · change basicFormG.outcome (truthProfile basicP basicPrefTrue hp) = true ↔
          ¬basicPrefTrue 0 false true
        rw [hg _ rfl]
        exact ⟨fun _ => basicPrefTrue_false_true, fun _ => rfl⟩
  · rintro ⟨B, G, -, hG⟩
    have hI' := hG _ (Set.mem_insert _ _)
    have hT' := hG basicPrefTrue (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    -- at the indifferent profile every action profile is a DSE, so `g ≡ false`
    have hall : ∀ x : Profile B, G.outcome x = false := by
      intro x
      have hx : G.outcome x ∈ G.outcome '' dse B G (indifferentProfile (Fin 2) Bool) :=
        ⟨x, fun _ _ _ _ _ => trivial, rfl⟩
      rw [hI'] at hx
      change G.outcome x = true ↔ ¬True at hx
      cases h : G.outcome x
      · rfl
      · rw [h] at hx
        exact (hx.1 rfl trivial).elim
    have htrue : true ∈ basicRuleG basicPrefTrue := by
      change true = true ↔ ¬basicPrefTrue 0 false true
      exact ⟨fun _ => basicPrefTrue_false_true, fun _ => rfl⟩
    rw [← hT'] at htrue
    obtain ⟨x, -, hx⟩ := htrue
    rw [hall x] at hx
    exact Bool.false_ne_true hx

/-! ### Exercise 182.1 -/

/-- With strict preferences (and finitely many players), all dominant strategy equilibria of a
game have the same outcome: replace the players' actions one at a time; both actions of the
changing player are dominant, so he is indifferent, hence the outcome does not change (MWG's
`dse_outcome_eq` is this step for utility types). -/
theorem dseSet_outcome_eq [Finite ι] {A : ι → Type w} (G : StrategicGameForm A C)
    {p : PrefProfile ι C} (hs : ∀ i, MWG.SocialChoice.NoIndifference (p i)) {x y : Profile A}
    (hx : x ∈ dseSet G p) (hy : y ∈ dseSet G p) : G.outcome x = G.outcome y := by
  classical
  have := Fintype.ofFinite ι
  let z : Finset ι → Profile A := fun T i => if i ∈ T then y i else x i
  have key : ∀ T, G.outcome (z T) = G.outcome x := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert k T hkT ih =>
      have hupd : z (insert k T) = update (z T) k (y k) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp [z]
        · simp [z, hi]
      have hzk : z T k = x k := by simp [z, hkT]
      have h1 := hx k (z T) (update (z T) k (y k)) (others_update _ _ _).symm hzk
      have h2 := hy k (update (z T) k (y k)) (z T) (others_update _ _ _) (update_self _ _ _)
      rw [hupd, ← ih]
      exact hs k _ _ h2 h1
  have huniv : z Finset.univ = y := by
    funext i
    simp [z]
  rw [← huniv]
  exact (key _).symm

/-- **Exercise 182.1** (O&R, p. 182). If every profile in `P` consists of strict preference
relations, a choice function is truthfully DSE-implementable iff it is DSE-implementable (`N`
finite, as in the book's environment). `⇐` is Lemma 181.4(a); `⇒`: the truthful game form
DSE-implements `f`, since all its dominant strategy equilibria have the truthful outcome
(`dseSet_outcome_eq`). -/
theorem exercise_182_1 [Finite ι] (P : Set (PrefProfile ι C))
    (hP : ∀ p ∈ P, ∀ i, p i ∈ MWG.SocialChoice.StrictPrefs C) (f : ChoiceRule ι C)
    (hf : IsChoiceFunction P f) :
    IsTruthfullyDSEImplementable P f ↔ IsDSEImplementable.{u, v, max u v} P f := by
  constructor
  · rintro ⟨G, -, hG⟩
    refine ⟨_, G, Set.mem_univ _, fun p hp => ?_⟩
    obtain ⟨hdse, hmem⟩ := hG p hp
    obtain ⟨c, hc⟩ := hf p hp
    rw [hc] at hmem ⊢
    refine Set.ext fun y => ⟨?_, fun hy => ⟨_, hdse, hmem.trans hy.symm⟩⟩
    rintro ⟨x, hx, rfl⟩
    rw [dseSet_outcome_eq G (fun i => (hP p hp i).2) hx hdse]
    exact hmem
  · exact lemma_181_4_a P f fun p hp => by
      obtain ⟨c, hc⟩ := hf p hp
      exact ⟨c, hc ▸ rfl⟩

/-! ### Exercise 183.1 -/

open Classical in
/-- The rule of Exercise 183.1: the common strict favourite `a` (`a ≻ᵢ b` for all `i` and all
`b ≠ a`) if there is one, and the fixed outcome `a*` otherwise. -/
noncomputable def unanimousTopRule (aStar : C) : ChoiceRule ι C := fun p =>
  if ∃ a, ∀ i, ∀ b, b ≠ a → Strict (p i) a b then {a | ∀ i, ∀ b, b ≠ a → Strict (p i) a b}
  else {aStar}

/-- **Exercise 183.1** (O&R, p. 183). With at least three outcomes and `P` the set of all
profiles, the rule "the common strict favourite if there is one, otherwise `a*`" is not
DSE-implementable. Without Gibbard-Satterthwaite: by Lemma 181.4(b) truth-telling would be
dominant in `G*`; but take `a ≠ a*` and `b ∉ {a, a*}`, let every player other than `j` rank `a`
strictly first, and let `j` rank `a` and `b` equal first; the outcome is `a*`, while `j` obtains
`a ≻ⱼ a*` by reporting `a` strictly first. -/
theorem exercise_183_1 [Nonempty ι] (hC : ∃ x y z : C, x ≠ y ∧ x ≠ z ∧ y ≠ z) (aStar : C) :
    ¬IsDSEImplementable.{u, v, w} (allProfiles ι C) (unanimousTopRule aStar) := by
  classical
  intro hf
  have : Nonempty C := ⟨aStar⟩
  have hne : ∀ p ∈ allProfiles ι C, (unanimousTopRule aStar p).Nonempty := by
    intro p _
    unfold unanimousTopRule
    split_ifs with h
    · exact h
    · exact ⟨aStar, rfl⟩
  obtain ⟨G', hG'⟩ := lemma_181_4_b (allProfiles ι C) (fun _ hp => hp) _ hne hf
  -- outcomes `a ≠ a*` and `b ∉ {a, a*}`
  have hab : ∃ a b : C, a ≠ aStar ∧ b ≠ a ∧ b ≠ aStar := by
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hC
    by_cases hx : x = aStar
    · subst hx
      exact ⟨y, z, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz⟩
    · by_cases hy : y = aStar
      · subst hy
        exact ⟨x, z, hx, Ne.symm hxz, Ne.symm hyz⟩
      · exact ⟨x, y, hx, Ne.symm hxy, hy⟩
  obtain ⟨a, b, haS, hba, hbS⟩ := hab
  let j : ι := Classical.arbitrary ι
  let ra : C → C → Prop := MWG.SocialChoice.natPref fun c => if c = a then 1 else 0
  let rab : C → C → Prop := MWG.SocialChoice.natPref fun c => if c = a ∨ c = b then 1 else 0
  let p : PrefProfile ι C := update (fun _ => ra) j rab
  let q : PrefProfile ι C := fun _ => ra
  have hp : p ∈ allProfiles ι C := by
    intro i
    by_cases hi : i = j
    · subst hi
      simpa [p] using isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    · simpa [p, update_of_ne hi] using
        isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
  have hq : q ∈ allProfiles ι C := fun _ =>
    isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
  have hpj : p j = rab := by simp [p]
  -- no common strict favourite at `p`
  have hnot : ¬∃ a', ∀ i, ∀ c, c ≠ a' → Strict (p i) a' c := by
    rintro ⟨a', ha'⟩
    have hj := ha' j
    rw [hpj] at hj
    by_cases e : a' = a
    · subst e
      exact (hj b hba).2 (by simp [rab, MWG.SocialChoice.natPref])
    · exact (hj a (Ne.symm e)).2 (by simp [rab, MWG.SocialChoice.natPref]; split_ifs <;> omega)
  have hfp : unanimousTopRule aStar p = {aStar} := by
    simp only [unanimousTopRule, hnot, ↓reduceIte]
  -- at `q` the outcome is `a`
  have hgq : G'.outcome (reportProfile q hq) = a := by
    have h := (hG' q hq).2
    unfold unanimousTopRule at h
    split_ifs at h with hex
    · by_contra hne'
      exact (h j a (Ne.symm hne')).2 (by simp [q, ra, MWG.SocialChoice.natPref, hne'])
    · exact absurd ⟨a, fun i c hc =>
        ⟨by simp [q, ra, MWG.SocialChoice.natPref]; split_ifs <;> omega,
        by simp [q, ra, MWG.SocialChoice.natPref, hc]⟩⟩ hex
  have hgp : G'.outcome (reportProfile p hp) = aStar := by
    have h := (hG' p hp).2
    rw [hfp] at h
    exact h
  have hoth : others (reportProfile p hp) j = others (reportProfile q hq) j := by
    funext k
    exact Subtype.ext (by simp [reportProfile, p, q, update_of_ne k.2])
  have hdev := (hG' p hp).1 j _ _ hoth rfl
  rw [hgp, hgq, hpj] at hdev
  simp [rab, MWG.SocialChoice.natPref, haS.symm, hbS.symm] at hdev

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# The Gibbard-Satterthwaite theorem for weak orders and choice rules

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.3, pp. 181-183:
Proposition 181.2 (Gibbard-Satterthwaite), Lemma 182.2 (whose proof the book omits) and the
proof of Proposition 181.2 on p. 183.

O&R's domain is the set of *all* profiles of weak orders (indifference allowed) on an arbitrary
set `C`, and the rule in Proposition 181.2 is set-valued. MWG prove the theorem for strict
preferences: Proposition 23.C.3 with real-valued types, whose core is the preference-form
Proposition 21.E.2 (a weakly Paretian social choice function on the strict domain `𝓟^I` with no
incentive to misrepresent is dictatorial). Weak orders on an arbitrary `C` need not have real
representations, so we bridge to the preference form `MWG.SocialChoice.proposition_21_E_2`
(with MWG 23's `topTwo` profiles) and prove the extensions:

* **Lemma 182.2** (`lemma_182_2`, via `gs_weak` for single-valued rules). A strategy-proof rule
  on all weak profiles is (i) strategy-proof on `𝓟^I` (`noIncentive_of_isStrategyProof`), hence
  monotonic there (MWG); (ii) onto `C` already on `𝓟^I` (move the chosen outcome strictly to the
  top of everyone's ranking, one player at a time: `sp_change_all`); (iii) weakly Paretian on
  `𝓟^I` (MWG's `topTwo` argument); so MWG 21.E.2 gives a dictator `d` on `𝓟^I`. (iv) The
  dictator extends to weak profiles: refine every `≿ᵢ` to a strict order that breaks ties in
  favour of the chosen outcome (`lexRefine`); the outcome does not change, and `d`'s top under
  the refinement is a top under `≿_d`.
* **Proposition 181.2** (`proposition_181_2`). The book's proof ("any selection `g*` of `f` is
  strategy-proof, hence dictatorial, so `f` is dictatorial") overclaims twice (inventory E1):
  an arbitrary selection of `f` need not be strategy-proof (`claim_10_3_h_printed_false`), and
  dictatorship of each selection gives `f` dictatorial only with one dictator for all
  selections. Repair: use *product selections* `g*(≿) = g((σᵢ(≿ᵢ))ᵢ)` with `σᵢ(≿ᵢ)` a dominant
  action (`IsProductSelection`, `selRule`); they are strategy-proof selections of `f` and every
  element of `f(≿)` is the value of one (`claim_10_3_h`); two product selections that differ in
  one player's choices have the same dictator (`dictator_eq_of_agree_off`), so all have the
  same dictator (change the players one at a time), and that player is a dictator for `f`.
* **Correction**: Proposition 181.2 needs `f(≿) ≠ ∅` for all `≿` (inventory E2). Without it
  the median game form (two players and a phantom voter on `{0, 1, 2}`) DSE-implements a
  non-dictatorial rule satisfying (181.3): `proposition_181_2_printed_false`.
* Non-vacuity: `lemma_182_2_instance`, `proposition_181_2_instance`.
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u} {C : Type v}

/-! ### Strategy-proofness and single changes -/

/-- A single-valued rule `φ` on all profiles is *strategy-proof* (O&R, Lemma 182.2, p. 182):
for every preference profile `≿`, player `j` and preference relation `≿'ⱼ`,
`φ(≿₋ⱼ, ≿ⱼ) ≿ⱼ φ(≿₋ⱼ, ≿'ⱼ)`. -/
def IsStrategyProof [DecidableEq ι] (φ : PrefProfile ι C → C) : Prop :=
  ∀ p, IsPrefProfile p → ∀ j r, IsPreference r → p j (φ p) (φ (update p j r))

/-- Changing one player's relation to a preference relation keeps a preference profile. -/
theorem isPrefProfile_update [DecidableEq ι] {p : PrefProfile ι C} (hp : IsPrefProfile p)
    (j : ι) {r : C → C → Prop} (hr : IsPreference r) : IsPrefProfile (update p j r) := by
  intro i
  by_cases hi : i = j
  · subst hi
    simpa using hr
  · simpa [update_of_ne hi] using hp i

/-- One player's change. If `φ` is strategy-proof, and player `j`'s new relation ranks
`φ(≿)` strictly above every other outcome it was weakly above, then `φ` does not change. -/
theorem sp_single_change [DecidableEq ι] {φ : PrefProfile ι C → C} (hφ : IsStrategyProof φ)
    {p : PrefProfile ι C} (hp : IsPrefProfile p) {j : ι} {r : C → C → Prop}
    (hr : IsPreference r) (h : ∀ c, p j (φ p) c → c ≠ φ p → Strict r (φ p) c) :
    φ (update p j r) = φ p := by
  by_contra hne
  have h1 := hφ p hp j r hr
  have h2 := hφ _ (isPrefProfile_update hp j hr) j (p j) (hp j)
  rw [update_idem, update_eq_self, update_self] at h2
  exact (h _ h1 hne).2 h2

/-- All players' changes (finitely many players). If `φ` is strategy-proof and every `≿'ᵢ`
ranks `φ(≿)` strictly above every other outcome that `≿ᵢ` ranks weakly below it, then
`φ(≿') = φ(≿)`. -/
theorem sp_change_all [Finite ι] [DecidableEq ι] {φ : PrefProfile ι C → C}
    (hφ : IsStrategyProof φ) {p q : PrefProfile ι C} (hp : IsPrefProfile p)
    (hq : IsPrefProfile q) (h : ∀ i c, p i (φ p) c → c ≠ φ p → Strict (q i) (φ p) c) :
    φ q = φ p := by
  have := Fintype.ofFinite ι
  let z : Finset ι → PrefProfile ι C := fun T i => if i ∈ T then q i else p i
  have hz : ∀ T, IsPrefProfile (z T) := fun T i => by
    by_cases hi : i ∈ T
    · simpa [z, hi] using hq i
    · simpa [z, hi] using hp i
  have key : ∀ T, φ (z T) = φ p := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert k T hkT ih =>
      have hupd : z (insert k T) = update (z T) k (q k) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp [z]
        · simp [z, hi]
      have hzk : z T k = p k := by simp [z, hkT]
      rw [hupd, ← ih]
      refine sp_single_change hφ (hz T) (hq k) ?_
      rw [hzk, ih]
      exact h k
  have huniv : z Finset.univ = q := by
    funext i
    simp [z]
  rw [← huniv]
  exact key _

/-! ### Strict orders on an arbitrary set -/

open Classical in
/-- A strict order on `C` ranking `a` first (ties among the rest broken by a well-ordering of
`C`; MWG's `scorePref`). -/
noncomputable def topStrict (a : C) : C → C → Prop :=
  MWG.SocialChoice.scorePref fun c => if c = a then 1 else 0

/-- `topStrict a` has no indifference. -/
theorem topStrict_mem (a : C) : topStrict a ∈ MWG.SocialChoice.StrictPrefs C :=
  MWG.SocialChoice.scorePref_mem _

/-- `topStrict a` is a preference relation. -/
theorem topStrict_isPreference (a : C) : IsPreference (topStrict a) :=
  isPreference_iff_rational.mpr (topStrict_mem a).1

/-- `a` is first under `topStrict a`. -/
theorem topStrict_top (a c : C) : topStrict a a c := by
  by_cases hc : c = a
  · subst hc
    exact (topStrict_isPreference c).refl c
  · unfold topStrict MWG.SocialChoice.scorePref
    left
    simp [hc]

/-- `a` is strictly above every other outcome under `topStrict a`. -/
theorem topStrict_strict {a c : C} (hc : c ≠ a) : Strict (topStrict a) a c :=
  ⟨topStrict_top a c, fun h => hc ((topStrict_mem a).2 c a h (topStrict_top a c))⟩

/-- The lexicographic refinement of a weak order `r` by a strict order `t`: `x` above `y` if
`x ≻ y` under `r`, or `x ∼ y` under `r` and `x` is above `y` under `t`. -/
def lexRefine (r t : C → C → Prop) : C → C → Prop :=
  fun x y => Strict r x y ∨ (r x y ∧ r y x ∧ t x y)

/-- The refinement implies the original weak order. -/
theorem lexRefine_le {r t : C → C → Prop} {x y : C} (h : lexRefine r t x y) : r x y := by
  rcases h with h | h
  · exact h.1
  · exact h.1

/-- The lexicographic refinement of a preference relation by a strict order is strict. -/
theorem lexRefine_mem {r t : C → C → Prop} (hr : IsPreference r)
    (ht : t ∈ MWG.SocialChoice.StrictPrefs C) : lexRefine r t ∈ MWG.SocialChoice.StrictPrefs C := by
  refine ⟨⟨fun x y => ?_, fun x y z hxy hyz => ?_⟩, fun x y hxy hyx => ?_⟩
  · rcases hr.strict_or_indifferent_or_strict x y with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases ht.1.1 x y with h' | h'
      · exact Or.inl (Or.inr ⟨h.1, h.2, h'⟩)
      · exact Or.inr (Or.inr ⟨h.2, h.1, h'⟩)
    · exact Or.inr (Or.inl h)
  · rcases hxy with h1 | ⟨a1, b1, c1⟩ <;> rcases hyz with h2 | ⟨a2, b2, c2⟩
    · exact Or.inl (hr.strict_trans h1 h2)
    · exact Or.inl (hr.strict_of_strict_of_pref h1 a2)
    · exact Or.inl (hr.strict_of_pref_of_strict a1 h2)
    · exact Or.inr ⟨hr.trans _ _ _ a1 a2, hr.trans _ _ _ b2 b1, ht.1.2 _ _ _ c1 c2⟩
  · rcases hxy with h1 | ⟨a1, -, c1⟩
    · exact absurd (lexRefine_le hyx) h1.2
    · rcases hyx with h2 | ⟨-, -, c2⟩
      · exact absurd a1 h2.2
      · exact ht.2 x y c1 c2

/-- Refining by `topStrict x` puts `x` strictly above everything `r` ranks weakly below `x`. -/
theorem lexRefine_top_strict {r : C → C → Prop} (hr : IsPreference r) {x c : C} (hxc : r x c)
    (hc : c ≠ x) : Strict (lexRefine r (topStrict x)) x c := by
  have hmem := lexRefine_mem hr (topStrict_mem x)
  have h : lexRefine r (topStrict x) x c := by
    by_cases hcx : r c x
    · exact Or.inr ⟨hxc, hcx, topStrict_top x c⟩
    · exact Or.inl ⟨hxc, hcx⟩
  exact ⟨h, fun h' => hc (hmem.2 c x h' h)⟩

/-! ### Lemma 182.2 -/

/-- Bridge to MWG Proposition 21.E.2: on the strict domain `𝓟^I`, O&R's strategy-proofness
gives MWG's no-incentive-to-misrepresent condition. -/
theorem noIncentive_of_isStrategyProof [DecidableEq ι] {φ : PrefProfile ι C → C}
    (hφ : IsStrategyProof φ) : MWG.SocialChoice.NoIncentiveToMisrepresent φ :=
  fun p hp h r hr => hφ p (fun i => isPreference_iff_rational.mpr (hp i).1) h r
    (isPreference_iff_rational.mpr hr.1)

/-- **Lemma 182.2** (O&R, p. 182), for single-valued rules on all profiles. With finitely many
players and at least three outcomes, a strategy-proof rule `φ` onto `C` has a dictator `d`:
`φ(≿) ≿_d b` for every preference profile `≿` and every `b`. Restriction to `𝓟^I` and MWG
Proposition 21.E.2 give a dictator on strict profiles; tie-breaking refinements extend it. -/
theorem gs_weak [Finite ι] [DecidableEq ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    {φ : PrefProfile ι C → C} (hon : ∀ a, ∃ p, IsPrefProfile p ∧ φ p = a)
    (hφ : IsStrategyProof φ) : ∃ d, ∀ p, IsPrefProfile p → ∀ b, p d (φ p) b := by
  have hSP : ∀ p ∈ MWG.SocialChoice.StrictProfiles ι C, IsPrefProfile p := fun p hp i =>
    isPreference_iff_rational.mpr (hp i).1
  have hNI := noIncentive_of_isStrategyProof hφ
  have hM := MWG.SocialChoice.monotonic_of_noIncentive hNI
  -- there is a player
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨a, b, -, hab, -, -⟩ := hC
    obtain ⟨p, -, rfl⟩ := hon a
    obtain ⟨p', -, hp'⟩ := hon b
    exact hab (by rw [show p = p' from funext fun i => isEmptyElim i]; exact hp')
  -- `φ` is onto `C` on strict profiles
  have honS : ∀ x, ∃ q ∈ MWG.SocialChoice.StrictProfiles ι C, φ q = x := by
    intro x
    obtain ⟨p, hp, rfl⟩ := hon x
    exact ⟨fun _ => topStrict (φ p), fun _ => topStrict_mem _,
      sp_change_all hφ hp (fun _ => topStrict_isPreference _) fun _ _ _ hc => topStrict_strict hc⟩
  -- `φ` is weakly Paretian on strict profiles
  have hW : MWG.SocialChoice.WeaklyParetian (MWG.SocialChoice.StrictProfiles ι C) φ := by
    intro p hp x y hxy hy
    obtain ⟨i₀⟩ := hne
    have hxy' : y ≠ x := fun e => by subst e; exact (hxy i₀).2 (hxy i₀).1
    obtain ⟨q, hq, hqx⟩ := honS x
    let p'' : PrefProfile ι C := fun i => MWG.MechanismDesign.topTwo x y (p i)
    have hp'' : p'' ∈ MWG.SocialChoice.StrictProfiles ι C := fun i =>
      MWG.MechanismDesign.topTwo_mem (hp i)
    have e1 : φ p'' = x := by
      rw [← hqx]
      refine hM q hq p'' hp'' fun i z _ => ?_
      rw [hqx]
      exact MWG.MechanismDesign.topTwo_first (hp i) z
    have e2 : φ p'' = y := by
      rw [hy]
      refine hM p hp p'' hp'' fun i z hz => ?_
      rw [← hy] at hz ⊢
      have hzx : z ≠ x := fun e => (hxy i).2 (e ▸ hz)
      exact MWG.MechanismDesign.topTwo_second (hp i) hxy' hzx
    exact hxy' (e2.symm.trans e1)
  obtain ⟨d, hd⟩ := MWG.SocialChoice.proposition_21_E_2 hC hW hNI
  refine ⟨d, fun p hp b => ?_⟩
  by_contra hnb
  let q : PrefProfile ι C := fun i => lexRefine (p i) (topStrict (φ p))
  have hq : q ∈ MWG.SocialChoice.StrictProfiles ι C := fun i =>
    lexRefine_mem (hp i) (topStrict_mem _)
  have hqφ : φ q = φ p :=
    sp_change_all hφ hp (hSP q hq) fun i _ hc hne' => lexRefine_top_strict (hp i) hc hne'
  have h := hd q hq b
  rw [hqφ] at h
  exact hnb (lexRefine_le h)

/-- **Lemma 182.2** (O&R, p. 182). Let `C` have at least three members and `P` be the set of all
profiles (finitely many players). If a choice function `f` satisfies (181.3) (every `a ∈ C` is
`f(≿) = {a}` for some `≿`) and is strategy-proof (`f(≿₋ⱼ, ≿ⱼ) ≿ⱼ f(≿₋ⱼ, ≿'ⱼ)` for every
preference relation `≿'ⱼ`), then `f` is dictatorial. The book omits the proof; ours bridges to
MWG Proposition 21.E.2 (`gs_weak`). -/
theorem lemma_182_2 [Finite ι] [DecidableEq ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : ChoiceRule ι C) (hf : IsChoiceFunction (allProfiles ι C) f)
    (h181_3 : ∀ a, ∃ p ∈ allProfiles ι C, f p = {a})
    (hsp : ∀ p ∈ allProfiles ι C, ∀ j r, IsPreference r → ∀ a ∈ f p,
      ∀ b ∈ f (update p j r), p j a b) :
    IsDictatorial (allProfiles ι C) f := by
  have : Nonempty C := by
    obtain ⟨c₀, -⟩ := hC
    exact ⟨c₀⟩
  let φ : PrefProfile ι C → C := fun p => Classical.epsilon fun c => c ∈ f p
  have hφ : ∀ p, IsPrefProfile p → f p = {φ p} := by
    intro p hp
    obtain ⟨c, hc⟩ := hf p hp
    have hmem : φ p ∈ f p := Classical.epsilon_spec (p := fun c => c ∈ f p) ⟨c, hc ▸ rfl⟩
    rw [hc] at hmem ⊢
    rw [hmem]
  have hsp' : IsStrategyProof φ := fun p hp j r hr => by
    have hq := isPrefProfile_update hp j hr
    exact hsp p hp j r hr _ ((hφ p hp).symm ▸ rfl) _ ((hφ _ hq).symm ▸ rfl)
  have hon : ∀ a, ∃ p, IsPrefProfile p ∧ φ p = a := by
    intro a
    obtain ⟨p, hp, hfa⟩ := h181_3 a
    refine ⟨p, hp, ?_⟩
    have h := hφ p hp
    rw [hfa] at h
    exact (Set.singleton_eq_singleton_iff.1 h).symm
  obtain ⟨d, hd⟩ := gs_weak hC hon hsp'
  refine ⟨d, fun p hp a ha b => ?_⟩
  rw [hφ p hp, Set.mem_singleton_iff] at ha
  rw [ha]
  exact hd p hp b

/-- `lemma_182_2`, non-vacuity: on three outcomes, the rule choosing the smallest label among
player `j`'s favourites (MWG's `smallestTopLabel`) is a choice function on all profiles,
satisfies (181.3), is strategy-proof and is dictatorial. -/
theorem lemma_182_2_instance [Finite ι] [DecidableEq ι] (j : ι) :
    IsChoiceFunction (allProfiles ι (Fin 3))
        (fun p => {MWG.SocialChoice.smallestTopLabel j p}) ∧
      (∀ a, ∃ p ∈ allProfiles ι (Fin 3),
        (fun p => {MWG.SocialChoice.smallestTopLabel j p} : ChoiceRule ι (Fin 3)) p = {a}) ∧
      (∀ p ∈ allProfiles ι (Fin 3), ∀ k r, IsPreference r →
        ∀ a ∈ ({MWG.SocialChoice.smallestTopLabel j p} : Set (Fin 3)),
        ∀ b ∈ ({MWG.SocialChoice.smallestTopLabel j (update p k r)} : Set (Fin 3)),
          p k a b) ∧
      IsDictatorial (allProfiles ι (Fin 3))
        (fun p => {MWG.SocialChoice.smallestTopLabel j p}) := by
  have hC : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨0, 1, 2, by decide, by decide, by decide⟩
  have hcf : IsChoiceFunction (allProfiles ι (Fin 3))
      (fun p => {MWG.SocialChoice.smallestTopLabel j p}) := fun p _ => ⟨_, rfl⟩
  have h3 : ∀ a, ∃ p ∈ allProfiles ι (Fin 3),
      (fun p => {MWG.SocialChoice.smallestTopLabel j p} : ChoiceRule ι (Fin 3)) p = {a} := by
    intro a
    refine ⟨fun _ => topStrict a, fun _ => topStrict_isPreference a, ?_⟩
    have hs := (MWG.SocialChoice.smallestTopLabel_spec j (p := fun _ => topStrict a)
      (topStrict_mem a).1).1 a
    have e : MWG.SocialChoice.smallestTopLabel j (fun _ => topStrict a) = a :=
      (topStrict_mem a).2 _ _ hs (topStrict_top a _)
    simp only [e]
  have hsp : ∀ p ∈ allProfiles ι (Fin 3), ∀ k r, IsPreference r →
      ∀ a ∈ ({MWG.SocialChoice.smallestTopLabel j p} : Set (Fin 3)),
      ∀ b ∈ ({MWG.SocialChoice.smallestTopLabel j (update p k r)} : Set (Fin 3)), p k a b := by
    intro p hp k r _ a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    by_cases hk : k = j
    · subst hk
      exact (MWG.SocialChoice.smallestTopLabel_spec k (isPreference_iff_rational.mp (hp k))).1 _
    · have e : MWG.SocialChoice.smallestTopLabel j (update p k r) =
          MWG.SocialChoice.smallestTopLabel j p := by
        unfold MWG.SocialChoice.smallestTopLabel
        rw [update_of_ne (Ne.symm hk)]
      rw [e]
      exact (hp k).refl _
  exact ⟨hcf, h3, hsp, lemma_182_2 hC _ hcf h3 hsp⟩

/-! ### Product selections (proof of Proposition 181.2) -/

/-- A *product selection* for the game form `G`: for each player and each preference relation
a dominant action of `G` for that relation (O&R, proof of Lemma 181.4, `aⱼ(≿ⱼ)`). -/
def IsProductSelection {B : ι → Type w} (G : StrategicGameForm B C)
    (σ : (i : ι) → (C → C → Prop) → B i) : Prop :=
  ∀ i r, IsPreference r → σ i r ∈ domSet G i r

/-- The rule `g*(≿) = g((σᵢ(≿ᵢ))ᵢ)` of a product selection. -/
def selRule {B : ι → Type w} (G : StrategicGameForm B C) (σ : (i : ι) → (C → C → Prop) → B i) :
    PrefProfile ι C → C :=
  fun p => G.outcome fun i => σ i (p i)

/-- A product selection is a selection of the rule that `G` DSE-implements. -/
theorem selRule_mem {B : ι → Type w} {G : StrategicGameForm B C} {f : ChoiceRule ι C}
    (hG : SImplements dse (allProfiles ι C) G f) {σ : (i : ι) → (C → C → Prop) → B i}
    (hσ : IsProductSelection G σ) {p : PrefProfile ι C} (hp : IsPrefProfile p) :
    selRule G σ p ∈ f p :=
  outcome_mem_of_domSet hG hp fun i => hσ i (p i) (hp i)

/-- A product selection is strategy-proof (O&R, proof of Lemma 181.4(b)). -/
theorem selRule_isStrategyProof [DecidableEq ι] {B : ι → Type w} {G : StrategicGameForm B C}
    {σ : (i : ι) → (C → C → Prop) → B i} (hσ : IsProductSelection G σ) :
    IsStrategyProof (selRule G σ) := by
  intro p hp j r _
  refine hσ j (p j) (hp j) _ _ (funext fun k => ?_) rfl
  simp [update_of_ne k.2]

/-- If `G` DSE-implements `f` on all profiles with nonempty values, product selections exist. -/
theorem exists_productSelection {B : ι → Type w} {G : StrategicGameForm B C}
    {f : ChoiceRule ι C} (hG : SImplements dse (allProfiles ι C) G f)
    (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty) :
    ∃ σ : (i : ι) → (C → C → Prop) → B i, IsProductSelection G σ := by
  classical
  have hD : ∀ i (r : C → C → Prop), IsPreference r → (domSet G i r).Nonempty := fun i r hr =>
    domSet_nonempty (p := fun _ => r) hG hne (fun _ => hr) i
  have hI : IsPreference fun _ _ : C => True := isPrefProfile_indifferentProfile (ι := Unit) ()
  refine ⟨fun i r => if h : IsPreference r then (hD i r h).some else (hD i _ hI).some,
    fun i r hr => ?_⟩
  simp only [hr, ↓reduceDIte]
  exact (hD i r hr).some_mem

/-- Every element of `f(≿)` is the value at `≿` of some product selection. -/
theorem exists_productSelection_eq {B : ι → Type w} {G : StrategicGameForm B C}
    {f : ChoiceRule ι C} (hG : SImplements dse (allProfiles ι C) G f)
    (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty) {p : PrefProfile ι C} (hp : IsPrefProfile p)
    {a : C} (ha : a ∈ f p) :
    ∃ σ : (i : ι) → (C → C → Prop) → B i, IsProductSelection G σ ∧ selRule G σ p = a := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_productSelection hG hne
  rw [← hG p hp] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  refine ⟨fun i r => if r = p i then x i else σ₀ i r, fun i r hr => ?_, ?_⟩
  · by_cases e : r = p i
    · simp only [e, ↓reduceIte]
      exact (hx : x ∈ dseSet G p) i
    · simp only [e, ↓reduceIte]
      exact hσ₀ i r hr
  · simp [selRule]

/-- **Claim** (O&R, §10.3, p. 183, proof of Proposition 181.2), corrected. If `G` DSE-implements
`f` on all profiles and `f(≿) ≠ ∅`, then product selections exist; each product selection
`g*(≿) = g((σᵢ(≿ᵢ))ᵢ)` is a selection of `f` and is strategy-proof; and every element of
`f(≿)` is the value at `≿` of a product selection. (The printed claim, that *every* selection
of `f` is strategy-proof, is false: `claim_10_3_h_printed_false`.) -/
theorem claim_10_3_h [DecidableEq ι] {B : ι → Type w} (G : StrategicGameForm B C)
    (f : ChoiceRule ι C) (hG : SImplements dse (allProfiles ι C) G f)
    (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty) :
    (∃ σ, IsProductSelection G σ) ∧
      (∀ σ, IsProductSelection G σ →
        (∀ p, IsPrefProfile p → selRule G σ p ∈ f p) ∧ IsStrategyProof (selRule G σ)) ∧
      ∀ p, IsPrefProfile p → ∀ a ∈ f p,
        ∃ σ, IsProductSelection G σ ∧ selRule G σ p = a :=
  ⟨exists_productSelection hG hne, fun _ hσ => ⟨fun _ hp => selRule_mem hG hσ hp,
    selRule_isStrategyProof hσ⟩, fun _ hp _ ha => exists_productSelection_eq hG hne hp ha⟩

/-- The game form in which player `j` chooses the outcome. -/
def dictatorForm (j : ι) : StrategicGameForm (fun _ : ι => C) C := ⟨fun a => a j⟩

/-- `dictatorForm j` DSE-implements the rule choosing `j`'s favourite outcomes on all
profiles. -/
theorem dictatorForm_implements (j : ι) :
    SImplements dse (allProfiles ι C) (dictatorForm j) (dictatorTop j) := by
  classical
  intro p hp
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩ b
    have h := (mem_dseSet_iff_update (dictatorForm j) p a).1 ha j a b
    simpa [dictatorForm] using h
  · intro hx
    refine ⟨fun _ => x, ?_, rfl⟩
    change (fun _ => x) ∈ dseSet (dictatorForm j) p
    rw [mem_dseSet_iff_update]
    intro i b y
    by_cases hi : i = j
    · subst hi
      simpa [dictatorForm] using hx y
    · simp only [dictatorForm, update_of_ne (Ne.symm hi)]
      exact (hp i).refl _

/-- The preference relation on `Bool` with `true ≻ false`. -/
def boolPrefTrue : Bool → Bool → Prop := MWG.SocialChoice.natPref fun b => if b then 1 else 0

/-- The preference relation on `Bool` with `false ≻ true`. -/
def boolPrefFalse : Bool → Bool → Prop := MWG.SocialChoice.natPref fun b => if b then 0 else 1

open Classical in
/-- A selection of "player `0`'s favourites" that, when player `0` is indifferent, picks player
`1`'s reported worst outcome. -/
noncomputable def badSelection (p : PrefProfile (Fin 2) Bool) : Bool :=
  if p 0 true false then (if p 0 false true then (if p 1 true false then false else true) else true)
  else false

/-- **Claim** (O&R, §10.3, p. 183, proof of Proposition 181.2), as printed, is false: "any
selection `g*` of `f` is strategy-proof". The rule "player `0`'s favourite outcomes" on `Bool` is
DSE-implemented (with nonempty values) by the game form in which player `0` chooses the outcome,
but its selection `badSelection` (player `1`'s worst reported outcome when player `0` is
indifferent) is not strategy-proof: player `1` gains by reversing his ranking. -/
theorem claim_10_3_h_printed_false :
    SImplements dse (allProfiles (Fin 2) Bool) (dictatorForm 0) (dictatorTop 0) ∧
      (∀ p ∈ allProfiles (Fin 2) Bool, (dictatorTop 0 p).Nonempty) ∧
      (∀ p, IsPrefProfile p → badSelection p ∈ dictatorTop 0 p) ∧
      ¬IsStrategyProof badSelection := by
  refine ⟨dictatorForm_implements 0, fun p hp => ?_, fun p hp => ?_, fun h => ?_⟩
  · rcases (hp 0).complete true false with h | h
    · refine ⟨true, fun b => ?_⟩
      cases b
      · exact h
      · exact (hp 0).refl true
    · refine ⟨false, fun b => ?_⟩
      cases b
      · exact (hp 0).refl false
      · exact h
  · intro b
    unfold badSelection
    split_ifs with h1 h2 h3
    · cases b
      · exact (hp 0).refl false
      · exact h2
    · cases b
      · exact h1
      · exact (hp 0).refl true
    · cases b
      · exact h1
      · exact (hp 0).refl true
    · cases b
      · exact (hp 0).refl false
      · exact ((hp 0).complete true false).resolve_left h1
  · let p : PrefProfile (Fin 2) Bool := ![fun _ _ => True, boolPrefTrue]
    have hp : IsPrefProfile p := by
      intro i
      fin_cases i
      · exact isPrefProfile_indifferentProfile (ι := Unit) ()
      · exact isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    have hr : IsPreference boolPrefFalse :=
      isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    have h1 : badSelection p = false := by
      unfold badSelection
      split_ifs with a1 a2 a3
      · rfl
      · exact absurd (by simp [p, boolPrefTrue, MWG.SocialChoice.natPref]) a3
      · exact absurd trivial a2
      · exact absurd trivial a1
    have h2 : badSelection (update p 1 boolPrefFalse) = true := by
      unfold badSelection
      split_ifs with a1 a2 a3
      · exact absurd a3 (by simp [boolPrefFalse, MWG.SocialChoice.natPref])
      · rfl
      · exact absurd (by simp [p]) a2
      · exact absurd (by simp [p]) a1
    have := h p hp 1 boolPrefFalse hr
    rw [h1, h2] at this
    simp [p, boolPrefTrue, MWG.SocialChoice.natPref] at this

/-! ### Proposition 181.2 -/

/-- A weak order with `x` strictly first and all other outcomes indifferent. -/
def topWeak (x : C) : C → C → Prop := fun c c' => c = x ∨ c' ≠ x

/-- `topWeak x` is a preference relation. -/
theorem topWeak_isPreference (x : C) : IsPreference (topWeak x) := by
  refine ⟨fun c c' => ?_, fun c => ?_, fun a b c hab hbc => ?_⟩
  · by_cases hc : c = x
    · exact Or.inl (Or.inl hc)
    · by_cases hc' : c' = x
      · exact Or.inr (Or.inl hc')
      · exact Or.inl (Or.inr hc')
  · by_cases hc : c = x
    · exact Or.inl hc
    · exact Or.inr hc
  · rcases hab with rfl | hb
    · exact Or.inl rfl
    · rcases hbc with rfl | hc
      · exact absurd rfl hb
      · exact Or.inr hc

/-- Two product selections that differ only in player `k`'s choices have the same dictator:
`k` is indifferent between their outcomes at every profile (both actions are dominant for him),
and at the profile where the two candidate dictators have different strict favourites this
forces the candidates to coincide. -/
theorem dictator_eq_of_agree_off {B : ι → Type w} {G : StrategicGameForm B C}
    {σ σ' : (i : ι) → (C → C → Prop) → B i} (hσ : IsProductSelection G σ)
    (hσ' : IsProductSelection G σ') (k : ι) (hagree : ∀ i, i ≠ k → σ i = σ' i)
    (hx : ∃ x y : C, x ≠ y) {d d' : ι}
    (hd : ∀ p, IsPrefProfile p → ∀ b, p d (selRule G σ p) b)
    (hd' : ∀ p, IsPrefProfile p → ∀ b, p d' (selRule G σ' p) b) : d = d' := by
  classical
  by_contra hdd
  obtain ⟨x, y, hxy⟩ := hx
  let p : PrefProfile ι C := fun i => if i = d' then topWeak y else topWeak x
  have hp : IsPrefProfile p := fun i => by
    by_cases hi : i = d'
    · simpa [p, hi] using topWeak_isPreference y
    · simpa [p, hi] using topWeak_isPreference x
  have e1 : selRule G σ p = x := by
    have h := hd p hp x
    simp only [p, hdd, ↓reduceIte, topWeak] at h
    exact h.resolve_right (fun h' => h' rfl)
  have e2 : selRule G σ' p = y := by
    have h := hd' p hp y
    simp only [p, ↓reduceIte, topWeak] at h
    exact h.resolve_right (fun h' => h' rfl)
  have hoth : others (fun i => σ i (p i)) k = others (fun i => σ' i (p i)) k :=
    funext fun i => by simp [hagree i i.2]
  have h1 : p k x y := by
    have h := hσ k (p k) (hp k) _ _ hoth rfl
    rwa [show G.outcome (fun i => σ i (p i)) = x from e1,
      show G.outcome (fun i => σ' i (p i)) = y from e2] at h
  have h2 : p k y x := by
    have h := hσ' k (p k) (hp k) _ _ hoth.symm rfl
    rwa [show G.outcome (fun i => σ i (p i)) = x from e1,
      show G.outcome (fun i => σ' i (p i)) = y from e2] at h
  by_cases hk : k = d'
  · simp only [p, hk, ↓reduceIte, topWeak] at h1
    exact hxy (h1.resolve_right (fun h' => h' rfl))
  · simp only [p, hk, ↓reduceIte, topWeak] at h2
    exact hxy (h2.resolve_right (fun h' => h' rfl)).symm

/-- **Proposition 181.2** (Gibbard-Satterthwaite; O&R, p. 181), corrected. Let `N` be finite,
`C` have at least three members and `P` be the set of all preference profiles. If the choice
rule `f` is DSE-implementable, has nonempty values, and satisfies (181.3), then `f` is
dictatorial. Proof (repairing the book's, inventory E1): every product selection is a
strategy-proof selection of `f` satisfying (181.3), hence has a dictator (Lemma 182.2,
`gs_weak`); all product selections have the same dictator (`dictator_eq_of_agree_off`, changing
one player's choices at a time); and every element of `f(≿)` is the value of a product
selection. The nonemptiness hypothesis is needed: `proposition_181_2_printed_false`. -/
theorem proposition_181_2 [Finite ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : ChoiceRule ι C) (hne : ∀ p ∈ allProfiles ι C, (f p).Nonempty)
    (hf : IsDSEImplementable.{u, v, w} (allProfiles ι C) f)
    (h181_3 : ∀ a, ∃ p ∈ allProfiles ι C, f p = {a}) :
    IsDictatorial (allProfiles ι C) f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨B, G, -, hG⟩ := hf
  have hxy : ∃ x y : C, x ≠ y := by
    obtain ⟨a, b, -, hab, -, -⟩ := hC
    exact ⟨a, b, hab⟩
  have hdict : ∀ σ, IsProductSelection G σ →
      ∃ d, ∀ p, IsPrefProfile p → ∀ b, p d (selRule G σ p) b := by
    intro σ hσ
    refine gs_weak hC (fun a => ?_) (selRule_isStrategyProof hσ)
    obtain ⟨p, hp, hfa⟩ := h181_3 a
    have h := selRule_mem hG hσ hp
    rw [hfa] at h
    exact ⟨p, hp, h⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_productSelection hG hne
  obtain ⟨d, hd⟩ := hdict σ₀ hσ₀
  have hall : ∀ σ, IsProductSelection G σ →
      ∀ p, IsPrefProfile p → ∀ b, p d (selRule G σ p) b := by
    intro σ hσ
    let mix : Finset ι → (i : ι) → (C → C → Prop) → B i :=
      fun T i => if i ∈ T then σ i else σ₀ i
    have hmix : ∀ T, IsProductSelection G (mix T) := fun T i r hr => by
      by_cases hi : i ∈ T
      · simpa [mix, hi] using hσ i r hr
      · simpa [mix, hi] using hσ₀ i r hr
    have key : ∀ T, ∀ p, IsPrefProfile p → ∀ b, p d (selRule G (mix T) p) b := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have e : mix ∅ = σ₀ := by
          funext i
          simp [mix]
        rw [e]
        exact hd
      | insert k T hkT ih =>
        obtain ⟨d', hd'⟩ := hdict _ (hmix (insert k T))
        have hagree : ∀ i, i ≠ k → mix (insert k T) i = mix T i := fun i hi => by
          simp [mix, hi]
        have e := dictator_eq_of_agree_off (hmix (insert k T)) (hmix T) k hagree hxy hd' ih
        rw [e] at hd'
        exact hd'
    have e : mix Finset.univ = σ := by
      funext i
      simp [mix]
    rw [← e]
    exact key _
  refine ⟨d, fun p hp a ha b => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := exists_productSelection_eq hG hne hp ha
  exact hall σ hσ p hp b

/-- `proposition_181_2`, non-vacuity: with two players and three outcomes, "player `0`'s
favourite outcomes" has nonempty values, is DSE-implemented by `dictatorForm 0`, satisfies
(181.3), and is dictatorial. -/
theorem proposition_181_2_instance :
    (∀ p ∈ allProfiles (Fin 2) (Fin 3), (dictatorTop 0 p).Nonempty) ∧
      IsDSEImplementable.{0, 0, 0} (allProfiles (Fin 2) (Fin 3)) (dictatorTop 0) ∧
      (∀ a, ∃ p ∈ allProfiles (Fin 2) (Fin 3), dictatorTop 0 p = {a}) ∧
      IsDictatorial (allProfiles (Fin 2) (Fin 3)) (dictatorTop 0) := by
  have hne : ∀ p ∈ allProfiles (Fin 2) (Fin 3), (dictatorTop 0 p).Nonempty := by
    intro p hp
    obtain ⟨x, -, hx⟩ := MWG.SocialChoice.rational_acyclic (isPreference_iff_rational.mp (hp 0))
      Finset.univ Finset.univ_nonempty
    exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩
  have hf : IsDSEImplementable.{0, 0, 0} (allProfiles (Fin 2) (Fin 3)) (dictatorTop 0) :=
    ⟨_, dictatorForm 0, Set.mem_univ _, dictatorForm_implements 0⟩
  have h3 : ∀ a, ∃ p ∈ allProfiles (Fin 2) (Fin 3), dictatorTop 0 p = {a} := by
    intro a
    refine ⟨fun _ => topStrict a, fun _ => topStrict_isPreference a, Set.ext fun c => ⟨?_, ?_⟩⟩
    · intro hc
      exact (topStrict_mem a).2 c a (hc a) (topStrict_top a c)
    · rintro rfl
      exact topStrict_top c
  exact ⟨hne, hf, h3, proposition_181_2 ⟨0, 1, 2, by decide, by decide, by decide⟩ _ hne hf h3⟩

/-! ### The median game form: Proposition 181.2 fails without nonempty values -/

/-- The median of `x`, `y` and the phantom vote `1` on `{0, 1, 2}`. -/
def med3 (x y : Fin 3) : Fin 3 := ![![0, 1, 1], ![1, 1, 1], ![1, 1, 2]] x y

/-- Two players vote on `{0, 1, 2}`; the outcome is the median of the two votes and `1`. -/
def medForm : StrategicGameForm (fun _ : Fin 2 => Fin 3) (Fin 3) := ⟨fun a => med3 (a 0) (a 1)⟩

/-- The rule DSE-implemented by `medForm`: the outcomes of its dominant strategy equilibria. -/
def medRule : ChoiceRule (Fin 2) (Fin 3) := inducedRule dse medForm

/-- The profile in which player `i` ranks outcomes by the score `u i`. -/
def natProfile (u : Fin 2 → Fin 3 → ℕ) : PrefProfile (Fin 2) (Fin 3) :=
  fun i => MWG.SocialChoice.natPref (u i)

/-- Score profiles are preference profiles. -/
theorem natProfile_mem (u : Fin 2 → Fin 3 → ℕ) : natProfile u ∈ allProfiles (Fin 2) (Fin 3) :=
  fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)

/-- Dominant strategy equilibria of `medForm` at a score profile, coordinate by coordinate. -/
theorem mem_dseSet_medForm (u : Fin 2 → Fin 3 → ℕ) (a : Fin 2 → Fin 3) :
    a ∈ dseSet medForm (natProfile u) ↔
      (∀ y x : Fin 3, u 0 (med3 x y) ≤ u 0 (med3 (a 0) y)) ∧
        ∀ y x : Fin 3, u 1 (med3 y x) ≤ u 1 (med3 y (a 1)) := by
  rw [mem_dseSet_iff_update]
  constructor
  · intro h
    refine ⟨fun y x => ?_, fun y x => ?_⟩
    · have := h 0 (fun _ => y) x
      simpa [medForm, natProfile, MWG.SocialChoice.natPref] using this
    · have := h 1 (fun _ => y) x
      simpa [medForm, natProfile, MWG.SocialChoice.natPref] using this
  · rintro ⟨h0, h1⟩ i b x
    fin_cases i
    · simpa [medForm, natProfile, MWG.SocialChoice.natPref] using h0 (b 1) x
    · simpa [medForm, natProfile, MWG.SocialChoice.natPref] using h1 (b 0) x

/-- `medRule` at a score profile, as the image of the pairs of dominant votes. -/
theorem medRule_natProfile (u : Fin 2 → Fin 3 → ℕ) (c : Fin 3) :
    c ∈ medRule (natProfile u) ↔ ∃ x0 x1 : Fin 3,
      ((∀ y x : Fin 3, u 0 (med3 x y) ≤ u 0 (med3 x0 y)) ∧
        ∀ y x : Fin 3, u 1 (med3 y x) ≤ u 1 (med3 y x1)) ∧ med3 x0 x1 = c := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a 0, a 1, (mem_dseSet_medForm u a).1 ha, rfl⟩
  · rintro ⟨x0, x1, h, rfl⟩
    refine ⟨![x0, x1], (mem_dseSet_medForm u _).2 ?_, rfl⟩
    simpa using h

/-- `medRule` takes the value `{a}` at the profile in which both players have the score
`u a`, the outcome `a` being each player's unique dominant vote. -/
theorem medRule_singleton (s : Fin 3 → ℕ) (a : Fin 3)
    (hdom : ∀ x0 x1 : Fin 3, ((∀ y x : Fin 3, s (med3 x y) ≤ s (med3 x0 y)) ∧
      ∀ y x : Fin 3, s (med3 y x) ≤ s (med3 y x1)) → med3 x0 x1 = a)
    (htop : (∀ y x : Fin 3, s (med3 x y) ≤ s (med3 a y)) ∧
      (∀ y x : Fin 3, s (med3 y x) ≤ s (med3 y a)) ∧ med3 a a = a) :
    medRule (natProfile fun _ => s) = {a} := by
  ext c
  rw [medRule_natProfile, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x0, x1, h, rfl⟩
    exact hdom x0 x1 h
  · rintro rfl
    exact ⟨c, c, ⟨htop.1, htop.2.1⟩, htop.2.2⟩

/-- **Proposition 181.2** (O&R, p. 181), as printed, is false: without `f(≿) ≠ ∅`. Two players
vote on `C = {0, 1, 2}` and the outcome is the median of the votes and `1` (`medForm`). The rule
it DSE-implements satisfies (181.3) (when both players rank `a` first with single-peaked
preferences, voting `a` is the only dominant vote), but is not dictatorial: at the profile
`0 ≻₀ 1 ≻₀ 2`, `2 ≻₁ 1 ≻₁ 0` the votes `(0, 2)` are dominant and give `1`, neither player's
favourite. Its values are empty at profiles such as `0 ≻ 2 ≻ 1` for both (no dominant vote). -/
theorem proposition_181_2_printed_false :
    (∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      IsDSEImplementable.{0, 0, 0} (allProfiles (Fin 2) (Fin 3)) medRule ∧
      (∀ a, ∃ p ∈ allProfiles (Fin 2) (Fin 3), medRule p = {a}) ∧
      ¬IsDictatorial (allProfiles (Fin 2) (Fin 3)) medRule ∧
      ∃ p ∈ allProfiles (Fin 2) (Fin 3), medRule p = ∅ := by
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide⟩,
    ⟨_, medForm, Set.mem_univ _, fun _ _ => rfl⟩, fun a => ?_, ?_, ?_⟩
  · fin_cases a
    · refine ⟨_, natProfile_mem _, medRule_singleton ![2, 1, 0] 0 ?_ ?_⟩ <;> decide
    · refine ⟨_, natProfile_mem _, medRule_singleton ![1, 2, 0] 1 ?_ ?_⟩ <;> decide
    · refine ⟨_, natProfile_mem _, medRule_singleton ![0, 1, 2] 2 ?_ ?_⟩ <;> decide
  · rintro ⟨d, hd⟩
    have h1 : (1 : Fin 3) ∈ medRule (natProfile ![![2, 1, 0], ![0, 1, 2]]) :=
      (medRule_natProfile _ _).2 ⟨0, 2, by decide, by decide⟩
    have h := hd _ (natProfile_mem _) 1 h1
    fin_cases d
    · exact absurd (h 0) (by simp [natProfile, MWG.SocialChoice.natPref])
    · exact absurd (h 2) (by simp [natProfile, MWG.SocialChoice.natPref])
  · refine ⟨_, natProfile_mem (fun _ => ![2, 0, 1]),
      Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_⟩
    obtain ⟨x0, x1, h, -⟩ := (medRule_natProfile _ c).1 hc
    revert h
    revert x0 x1
    decide

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Clarke-Groves mechanisms

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.3 "Implementation in Dominant
Strategies", pp. 183-185: the Clarke-Groves environment, the Groves mechanism (184.1),
Proposition 184.2, the remark after it (p. 185) and Exercise 185.1.

* **The environment** (p. 183). Outcomes `C = {(x, m) : x ∈ {0, 1}, m ∈ ℝᴺ}` are
  `GrovesOutcome ι = Bool × (ι → ℝ)` (`x = 1` is `true`); player `i` with value `θᵢ` ranks
  outcomes by `θᵢx − mᵢ` (`grovesUtil`), giving the profile `grovesProfile θ` (Basic's
  `typeProfile`). The set `P` is `grovesProfiles ι`, the range of `grovesProfile`; the map
  `θ ↦ ≿(θ)` is injective, so `P ≅ ℝᴺ` (`claim_10_3_i`).
* **The Groves mechanism** (184.1): `grovesForm γ h`, actions `Aᵢ = ℝ`, project iff
  `∑ᵢ aᵢ ≥ γ` (`grovesDecision`), payments
  `mⱼ(a) = x(a)(γ − ∑_{i≠j} aᵢ) + hⱼ(a₋ⱼ)` (`grovesPayment`, `hⱼ` independent of `aⱼ` in MWG's
  sense `IndepOwn`). `claim_10_3_k`: apart from the pivot term, `j`'s payment does not depend on
  `aⱼ`.
* **Proposition 184.2** is obtained through MWG's Groves theorem (MWG Proposition 23.C.4):
  O&R's environment is MWG's quasilinear one with projects `K = Bool`, valuations
  `vᵢ(1, θᵢ) = θᵢ − γ/n`, `vᵢ(0, θᵢ) = 0` (`grovesVal`) and transfers `tᵢ = x γ/n − mᵢ`
  (`grovesEncode`), under which the utilities agree (`qlU_grovesEncode`), O&R's project rule is
  efficient (`grovesVal_efficient`) and the Groves payments are MWG's Groves transfers
  (`grovesTransfer_eq`). `proposition_184_2_mwg` is the MWG statement, `proposition_184_2` the
  O&R one: truth-telling `aⱼ = θⱼ` is a dominant strategy equilibrium of the Groves mechanism with
  outcome `f(θ)`. The Tirole form (Tirole's Exercise 11.3 (ii), with the cost `C(1) = γ`) gives
  the same dominance: `proposition_184_2_tio`.
* **Reading of "truthfully DSE-implemented"** (inventory E4). Proposition 184.2 and Exercise
  185.1 use own-type announcements `Aᵢ = ℝ` (the identification `P ≅ ℝᴺ` of a *player's*
  preference with `θᵢ`), not Definition 179.2's profile announcements `Aᵢ = P`. We formalise the
  own-type reading as `OwnTypeTruthfullyDSE` (some game form with `Aᵢ = ℝ` in which truth is a
  DSE with outcome `f(θ)`), equivalent to strategy-proofness (`ownTypeTruthfullyDSE_iff`), and
  settle the literal reading too: Proposition 184.2 holds literally
  (`proposition_184_2_literal`, players report profiles and the outcome uses each player's report
  about himself), and also in the sense of Definition 179.1, since in the Groves mechanism truth
  is the only dominant action (`proposition_184_2_dse_implements`, `|N| ≥ 2`).
* **Exercise 185.1** (Green-Laffont) in the own-type reading (`exercise_185_1`), through MWG's
  Green-Laffont theorem (Proposition 23.C.5). That theorem needs every valuation `K → ℝ` to arise
  for some type, while O&R's valuations have `v(0) = 0`; we normalise by adding a type-dependent
  constant (types `ℝ × ℝ`, `grovesValExt`), which changes no incentives. In the literal
  Definition 179.2 reading the exercise is false (`exercise_185_1_printed_false`): with two
  players reporting whole profiles, player 1 can be charged `h₁` computed from player 2's report
  of player 1's value; truth stays dominant, but the induced choice function has
  `m₁(θ) = x(θ)(γ − θ₂) + θ₁`, not of the Groves form.
* **Claims**: truthful (own-type) DSE-implementability, and DSE-implementability in the sense of
  Definition 179.1 (`|N| ≥ 2`), are both equivalent to the Groves form of the payments, and the
  rule with no payments is not DSE-implementable (`claim_10_3_j`); the Groves mechanism does not
  Nash-implement such a rule: with `γ = 2`, `N = {1, 2}`, `θ = (1, 1)` the profile `(0, 0)` is a
  Nash equilibrium without the project (`claim_10_3_l`).

Departures: the book's `γ ≥ 0` is never used and is not assumed. The Groves payments carry
`+hⱼ` in Proposition 184.2 and `−hⱼ` in Exercise 185.1; both forms are stated. Results that
divide the cost among the players (the MWG encoding) assume `N ≠ ∅`.
-/

namespace OR.Implementation

universe u w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u}

/-! ### The Clarke-Groves environment (p. 183) -/

/-- The outcomes `C = {(x, m) : x ∈ {0, 1}, m ∈ ℝᴺ}` of the Clarke-Groves environment (O&R,
§10.3, p. 183): `x = true` when the project is carried out, `mᵢ` the payment of player `i`. -/
abbrev GrovesOutcome (ι : Type u) : Type u := Bool × (ι → ℝ)

/-- Player `i`'s utility `θᵢx − mᵢ` from the outcome `(x, m)` when his value is `θᵢ`. -/
def grovesUtil (i : ι) (c : GrovesOutcome ι) (θi : ℝ) : ℝ := (if c.1 then θi else 0) - c.2 i

/-- The preference profile represented by the utilities `θᵢx − mᵢ`. -/
def grovesProfile (θ : ι → ℝ) : PrefProfile ι (GrovesOutcome ι) :=
  typeProfile (Θ := fun _ => ℝ) grovesUtil θ

/-- The set `P` of the Clarke-Groves environment: the profiles in which each `≿ᵢ` is
represented by `θᵢx − mᵢ` for some `θᵢ ∈ ℝ`. -/
def grovesProfiles (ι : Type u) : Set (PrefProfile ι (GrovesOutcome ι)) :=
  Set.range grovesProfile

/-- `c ≿ᵢ c'` at `≿(θ)` iff `θᵢx − mᵢ` is at least as large at `c` as at `c'`. -/
theorem grovesProfile_apply (θ : ι → ℝ) (i : ι) (c c' : GrovesOutcome ι) :
    grovesProfile θ i c c' ↔ grovesUtil i c' (θ i) ≤ grovesUtil i c (θ i) :=
  Iff.rfl

/-- Every `≿(θ)` is a profile of preference relations. -/
theorem isPrefProfile_grovesProfile (θ : ι → ℝ) : IsPrefProfile (grovesProfile θ) :=
  isPrefProfile_typeProfile (Θ := fun _ => ℝ) grovesUtil θ

/-- Different values give different preference profiles. -/
theorem grovesProfile_injective : Injective (grovesProfile (ι := ι)) := by
  intro θ θ' heq
  funext i
  by_contra hne
  have key : ∀ s s' : ι → ℝ, grovesProfile s = grovesProfile s' → s i < s' i → False := by
    intro s s' hs hlt
    have h1 : grovesProfile s i (false, fun _ => 0) (true, fun _ => s i) := by
      rw [grovesProfile_apply]
      simp [grovesUtil]
    rw [hs, grovesProfile_apply] at h1
    simp only [grovesUtil, Bool.false_eq_true, ↓reduceIte, sub_zero] at h1
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key θ θ' heq hlt
  · exact key θ' θ heq.symm hlt

/-- **Claim** (O&R, §10.3, p. 183). `P` is the set of profiles in which each `≿ᵢ` is represented
by `θᵢx − mᵢ` for some `θᵢ ∈ ℝ`, every member of `P` is a preference profile, and
`θ ↦ ≿(θ)` is a bijection `ℝᴺ ≅ P` (so `P` may be identified with `ℝᴺ`). -/
theorem claim_10_3_i :
    (∀ p, p ∈ grovesProfiles ι ↔
      ∀ i, ∃ θi : ℝ, ∀ c c', p i c c' ↔ grovesUtil i c' θi ≤ grovesUtil i c θi) ∧
      (∀ p ∈ grovesProfiles ι, IsPrefProfile p) ∧ Injective (grovesProfile (ι := ι)) ∧
      Nonempty ((ι → ℝ) ≃ grovesProfiles ι) := by
  refine ⟨fun p => ⟨?_, fun hp => ?_⟩, ?_, grovesProfile_injective,
    ⟨Equiv.ofInjective _ grovesProfile_injective⟩⟩
  · rintro ⟨θ, rfl⟩ i
    exact ⟨θ i, fun _ _ => Iff.rfl⟩
  · choose θ hθ using hp
    refine ⟨θ, funext fun i => funext fun c => funext fun c' => propext ?_⟩
    exact (hθ i c c').symm
  · rintro p ⟨θ, rfl⟩
    exact isPrefProfile_grovesProfile θ

/-- The value profile reported by a member of `P` (its unique preimage under `grovesProfile`). -/
noncomputable def reportedType (q : grovesProfiles ι) : ι → ℝ :=
  (Set.mem_range.1 q.2).choose

/-- A member of `P` is the profile of its reported values. -/
theorem grovesProfile_reportedType (q : grovesProfiles ι) :
    grovesProfile (reportedType q) = q.1 :=
  (Set.mem_range.1 q.2).choose_spec

/-- The reported values of `≿(θ)` are `θ`. -/
theorem reportedType_grovesProfile (θ : ι → ℝ) (hθ : grovesProfile θ ∈ grovesProfiles ι) :
    reportedType ⟨grovesProfile θ, hθ⟩ = θ :=
  grovesProfile_injective (grovesProfile_reportedType _)

/-- The choice rule on `P` of a choice function `f : ℝᴺ → C` (through `P ≅ ℝᴺ`). -/
def grovesRule (f : (ι → ℝ) → GrovesOutcome ι) : ChoiceRule ι (GrovesOutcome ι) :=
  fun p => {c | ∃ θ, p = grovesProfile θ ∧ c = f θ}

/-- At `≿(θ)` the rule of `f` selects `{f(θ)}`. -/
theorem grovesRule_apply (f : (ι → ℝ) → GrovesOutcome ι) (θ : ι → ℝ) :
    grovesRule f (grovesProfile θ) = {f θ} := by
  ext c
  constructor
  · rintro ⟨θ', h1, rfl⟩
    rw [grovesProfile_injective h1]
    rfl
  · intro hc
    exact ⟨θ, rfl, hc⟩

/-- The rule of `f` is a choice function on `P` (O&R, §10.2, p. 178). -/
theorem grovesRule_isChoiceFunction (f : (ι → ℝ) → GrovesOutcome ι) :
    IsChoiceFunction (grovesProfiles ι) (grovesRule f) := by
  rintro p ⟨θ, rfl⟩
  exact ⟨f θ, grovesRule_apply f θ⟩

/-! ### The Groves mechanism (184.1) -/

/-- The project decision `x(a) = 1` iff `∑ᵢ aᵢ ≥ γ`. -/
noncomputable def grovesDecision [Fintype ι] (γ : ℝ) (a : ι → ℝ) : Bool := decide (γ ≤ ∑ i, a i)

/-- `∑_{i ∈ N \ {j}} aᵢ`. -/
def othersSum [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, a i

/-- The Groves payments (184.1): `mⱼ(a) = x(a)(γ − ∑_{i≠j} aᵢ) + hⱼ(a)`. -/
noncomputable def grovesPayment [Fintype ι] [DecidableEq ι] (γ : ℝ) (h : ι → (ι → ℝ) → ℝ)
    (a : ι → ℝ) : ι → ℝ :=
  fun j => (if grovesDecision γ a then γ - othersSum a j else 0) + h j a

/-- The *Groves mechanism* (184.1) (O&R, p. 184): `Aᵢ = ℝ` and `g(a) = (x(a), m(a))`. -/
noncomputable def grovesForm [Fintype ι] [DecidableEq ι] (γ : ℝ) (h : ι → (ι → ℝ) → ℝ) :
    StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι) :=
  ⟨fun a => (grovesDecision γ a, grovesPayment γ h a)⟩

/-- The project is carried out iff the announcements sum to at least `γ`. -/
theorem grovesDecision_eq_true_iff [Fintype ι] (γ : ℝ) (a : ι → ℝ) :
    grovesDecision γ a = true ↔ γ ≤ ∑ i, a i :=
  decide_eq_true_iff

/-- `∑_{i≠j} aᵢ` does not depend on `aⱼ`. -/
theorem othersSum_update [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) (x : ℝ) :
    othersSum (update a j x) j = othersSum a j :=
  Finset.sum_congr rfl fun _ hi => update_of_ne (Finset.ne_of_mem_erase hi) x a

/-- `∑ᵢ aᵢ = aⱼ + ∑_{i≠j} aᵢ`. -/
theorem sum_eq_add_othersSum [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) :
    ∑ i, a i = a j + othersSum a j :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm

/-- Player `j`'s utility in the Groves mechanism, when the others play `b₋ⱼ` and `j` plays `x`:
`x(θ) (t − γ + ∑_{i≠j} bᵢ) − hⱼ(b₋ⱼ)` with `x = 1` iff `x + ∑_{i≠j} bᵢ ≥ γ`. -/
theorem grovesUtil_update [Fintype ι] [DecidableEq ι] (γ : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : MWG.MechanismDesign.IndepOwn h) (b : ι → ℝ) (j : ι) (x t : ℝ) :
    grovesUtil j ((grovesForm γ h).outcome (update b j x)) t =
      (if γ ≤ x + othersSum b j then t - γ + othersSum b j else 0) - h j b := by
  have hs : ∑ i, update b j x i = x + othersSum b j := by
    rw [sum_eq_add_othersSum _ j, update_self, othersSum_update]
  simp only [grovesUtil, grovesForm, grovesPayment, grovesDecision, hs, othersSum_update,
    hh j b x, decide_eq_true_eq]
  split_ifs <;> ring

/-- **Claim** (O&R, §10.3, p. 184). In the Groves mechanism the payment of player `j` is
`hⱼ(a₋ⱼ)`, independent of his announcement, plus, if the project is carried out, the difference
between the cost and the sum of the others' announcements, which does not depend on `aⱼ`
either. -/
theorem claim_10_3_k [Fintype ι] [DecidableEq ι] (γ : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : MWG.MechanismDesign.IndepOwn h) (a : ι → ℝ) (j : ι) (x : ℝ) :
    ((grovesForm γ h).outcome (update a j x)).2 j =
      (if grovesDecision γ (update a j x) then γ - othersSum a j else 0) + h j a := by
  simp only [grovesForm, grovesPayment, othersSum_update, hh j a x]

/-- Player `i`'s relation in `≿(θ)` depends only on `θᵢ`. -/
theorem grovesProfile_apply_eq (θ : ι → ℝ) (i : ι) :
    grovesProfile θ i = MWG.MechanismDesign.inducedPref (Θ := fun _ => ℝ) grovesUtil i (θ i) :=
  rfl

/-- The others' sum of the profile with `v` at `k ≠ j` and `0` elsewhere is `v`. -/
theorem othersSum_single [Fintype ι] [DecidableEq ι] {j k : ι} (hk : k ≠ j) (v : ℝ) :
    othersSum (Pi.single k v) j = v := by
  have := sum_eq_add_othersSum (Pi.single k v) j
  rw [Finset.sum_pi_single', Pi.single_eq_of_ne hk.symm] at this
  simp only [Finset.mem_univ, ↓reduceIte, zero_add] at this
  exact this.symm

/-! ### Strategy-proofness and own-type truthful implementation -/

/-- A choice function `f : ℝᴺ → C` is *strategy-proof*: no player gains by announcing a value
`t` other than his own, whatever the others' values: `f(θ) ≿ⱼ f(θ₋ⱼ, t)` under `≿ⱼ(θⱼ)`. -/
def GrovesStrategyProof [DecidableEq ι] (f : (ι → ℝ) → GrovesOutcome ι) : Prop :=
  ∀ θ j t, grovesUtil j (f (update θ j t)) (θ j) ≤ grovesUtil j (f θ) (θ j)

/-- `f` is *truthfully DSE-implementable with own-type announcements* (the reading of O&R,
pp. 183-185, inventory E4): some game form with actions `Aᵢ = ℝ` has, for every `θ`, the
truthful profile `a = θ` as a dominant strategy equilibrium of the game at `≿(θ)`, with outcome
`f(θ)`. -/
def OwnTypeTruthfullyDSE [DecidableEq ι] (f : (ι → ℝ) → GrovesOutcome ι) : Prop :=
  ∃ G : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι),
    ∀ θ, θ ∈ dseSet G (grovesProfile θ) ∧ G.outcome θ = f θ

/-- The payments of `f` have the Groves form of Proposition 184.2: there are `hⱼ` depending only
on `θ₋ⱼ` with `mⱼ(θ) = x(θ)(γ − ∑_{i≠j} θᵢ) + hⱼ(θ₋ⱼ)`. -/
def IsGrovesRule [Fintype ι] [DecidableEq ι] (γ : ℝ) (f : (ι → ℝ) → GrovesOutcome ι) : Prop :=
  ∃ h : ι → (ι → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
    ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ

/-- In the direct mechanism of a strategy-proof `f`, truth is a dominant strategy equilibrium. -/
theorem mem_dseSet_of_grovesStrategyProof [DecidableEq ι] {f : (ι → ℝ) → GrovesOutcome ι}
    (hf : GrovesStrategyProof f) (θ : ι → ℝ) :
    θ ∈ dseSet (⟨f⟩ : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι)) (grovesProfile θ) := by
  rw [mem_dseSet_iff_update]
  intro j b x
  have := hf (update b j (θ j)) j x
  rw [update_idem, update_self] at this
  exact this

/-- Own-type truthful DSE-implementability is strategy-proofness. -/
theorem ownTypeTruthfullyDSE_iff [DecidableEq ι] (f : (ι → ℝ) → GrovesOutcome ι) :
    OwnTypeTruthfullyDSE f ↔ GrovesStrategyProof f := by
  constructor
  · rintro ⟨G, hG⟩ θ j t
    have hGf : G.outcome = f := funext fun θ => (hG θ).2
    have := (mem_dseSet_iff_update _ _ _).1 (hG θ).1 j θ t
    rw [hGf, update_eq_self] at this
    exact this
  · intro hf
    exact ⟨⟨f⟩, fun θ => ⟨mem_dseSet_of_grovesStrategyProof hf θ, rfl⟩⟩

/-! ### The MWG encoding (MWG, §23.C) -/

/-- MWG valuations for the O&R environment: `vᵢ(1, θᵢ) = θᵢ − γ/n`, `vᵢ(0, θᵢ) = 0`. -/
noncomputable def grovesVal [Fintype ι] (γ : ℝ) (_i : ι) (k : Bool) (θi : ℝ) : ℝ :=
  if k then θi - γ / Fintype.card ι else 0

/-- The O&R outcome `(x, m)` as the MWG alternative `(k, t)` with `tᵢ = x γ/n − mᵢ`. -/
noncomputable def grovesEncode [Fintype ι] (γ : ℝ) (c : GrovesOutcome ι) : Bool × (ι → ℝ) :=
  (c.1, fun i => (if c.1 then γ / Fintype.card ι else 0) - c.2 i)

/-- Under the encoding, MWG's quasilinear utility is O&R's `θᵢx − mᵢ`. -/
theorem qlU_grovesEncode [Fintype ι] (γ : ℝ) (i : ι) (c : GrovesOutcome ι) (t : ℝ) :
    MWG.MechanismDesign.qlU (Θ := fun _ => ℝ) (grovesVal γ) 0 i (grovesEncode γ c) t =
      grovesUtil i c t := by
  rcases c with ⟨x, m⟩
  cases x <;> simp [MWG.MechanismDesign.qlU, grovesVal, grovesEncode, grovesUtil]

/-- The total MWG valuation of a project decision: `x(∑ᵢ θᵢ − γ)`. -/
theorem sum_grovesVal [Fintype ι] [Nonempty ι] (γ : ℝ) (k : Bool) (θ : ι → ℝ) :
    ∑ i, grovesVal γ i k (θ i) = if k then ∑ i, θ i - γ else 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  cases k
  · simp [grovesVal]
  · simp [grovesVal, Finset.sum_sub_distrib]
    field_simp

/-- The others' MWG valuation: `x(∑_{i≠j} θᵢ − γ + γ/n)`. -/
theorem sum_erase_grovesVal [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ) (k : Bool)
    (θ : ι → ℝ) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, grovesVal γ i k (θ i) =
      if k then othersSum θ j - γ + γ / Fintype.card ι else 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : ((Finset.univ.erase j).card : ℝ) = Fintype.card ι - 1 := by
    have := Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.card_univ] at this
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  cases k
  · simp [grovesVal]
  · simp only [grovesVal, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      othersSum, hc]
    field_simp
    ring

/-- **(23.C.7)** for the encoding: O&R's project rule `x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` is efficient. -/
theorem grovesVal_efficient [Fintype ι] [Nonempty ι] (γ : ℝ) :
    MWG.MechanismDesign.EfficientProject (Θ := fun _ => ℝ) (grovesVal (ι := ι) γ)
      (grovesDecision γ) := by
  intro θ k'
  rw [sum_grovesVal, sum_grovesVal]
  simp only [grovesDecision, decide_eq_true_eq]
  split_ifs <;> linarith

/-- The Groves payments (184.1) are MWG's Groves transfers (23.C.8) with `hᵢ^{MWG} = −hᵢ`. -/
theorem grovesTransfer_eq [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (h : ι → (ι → ℝ) → ℝ) (a : ι → ℝ) :
    MWG.MechanismDesign.grovesTransfer (Θ := fun _ => ℝ) (grovesVal (ι := ι) γ)
        (grovesDecision γ) (fun i a => -h i a) a =
      (grovesEncode γ ((grovesForm γ h).outcome a)).2 := by
  funext j
  simp only [MWG.MechanismDesign.grovesTransfer, sum_erase_grovesVal, grovesEncode, grovesForm,
    grovesPayment]
  by_cases hd : grovesDecision γ a = true
  · simp only [hd, ↓reduceIte]
    ring
  · simp only [hd, ↓reduceIte, Bool.false_eq_true]
    ring

/-- **Proposition 184.2** (O&R, p. 184), MWG form. Under the encoding, O&R's project rule is
efficient (23.C.7) and the Groves mechanism (184.1) is MWG's Groves mechanism (23.C.8) (with
`hᵢ^{MWG} = −hᵢ`), so by MWG's Proposition 23.C.4 it is strategy-proof. -/
theorem proposition_184_2_mwg [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    {h : ι → (ι → ℝ) → ℝ} (hh : MWG.MechanismDesign.IndepOwn h) :
    MWG.MechanismDesign.EfficientProject (Θ := fun _ => ℝ) (grovesVal (ι := ι) γ)
      (grovesDecision γ) ∧
      (∀ a, (grovesDecision γ a, MWG.MechanismDesign.grovesTransfer (Θ := fun _ => ℝ)
        (grovesVal (ι := ι) γ) (grovesDecision γ) (fun i a => -h i a) a) =
          grovesEncode γ ((grovesForm γ h).outcome a)) ∧
      MWG.MechanismDesign.StrategyProof (Θ := fun _ => ℝ)
        (MWG.MechanismDesign.qlU (grovesVal γ) 0)
        (fun a => grovesEncode γ ((grovesForm γ h).outcome a)) := by
  have he : ∀ a, (grovesDecision γ a, MWG.MechanismDesign.grovesTransfer (Θ := fun _ => ℝ)
      (grovesVal (ι := ι) γ) (grovesDecision γ) (fun i a => -h i a) a) =
        grovesEncode γ ((grovesForm γ h).outcome a) :=
    fun a => Prod.ext rfl (grovesTransfer_eq γ h a)
  have hh' : MWG.MechanismDesign.IndepOwn (Θ := fun _ => ℝ) fun i a => -h i a := by
    intro i θ x
    simp only [hh i θ x]
  refine ⟨grovesVal_efficient γ, he, ?_⟩
  have := MWG.MechanismDesign.proposition_23_C_4 (Θ := fun _ => ℝ) 0 (grovesVal_efficient γ) hh'
  simp only [he] at this
  exact this

/-- O&R strategy-proofness is MWG strategy-proofness (Definition 23.C.3) of the encoded rule. -/
theorem grovesStrategyProof_iff_mwg [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) :
    GrovesStrategyProof f ↔ MWG.MechanismDesign.StrategyProof (Θ := fun _ => ℝ)
      (MWG.MechanismDesign.qlU (grovesVal γ) 0) (fun θ => grovesEncode γ (f θ)) := by
  simp only [GrovesStrategyProof, MWG.MechanismDesign.StrategyProof, qlU_grovesEncode]
  exact ⟨fun h i θ t => h θ i t, fun h θ i t => h i θ t⟩

/-- The project decision of `f` is `x(θ)` iff it is `1` exactly when `∑ᵢ θᵢ ≥ γ`. -/
theorem grovesDecision_eq_of_iff [Fintype ι] {γ : ℝ} {f : (ι → ℝ) → GrovesOutcome ι}
    (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i) (θ : ι → ℝ) : (f θ).1 = grovesDecision γ θ := by
  rw [Bool.eq_iff_iff, grovesDecision_eq_true_iff, hx]

/-- The Groves mechanism with the rule's own `hⱼ` has outcome `f(θ)` at the action profile `θ`. -/
theorem grovesForm_outcome_eq [Fintype ι] [DecidableEq ι] {γ : ℝ}
    {f : (ι → ℝ) → GrovesOutcome ι} (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    {h : ι → (ι → ℝ) → ℝ}
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    (grovesForm γ h).outcome = f := by
  funext θ
  have h1 := grovesDecision_eq_of_iff hx θ
  refine Prod.ext h1.symm (funext fun j => ?_)
  simp only [grovesForm, grovesPayment, hm θ j, h1]

/-- **Proposition 184.2** (O&R, p. 184; Groves). In the Clarke-Groves environment, let `f` have
`x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` and payments `mⱼ(θ) = x(θ)(γ − ∑_{i≠j} θᵢ) + hⱼ(θ₋ⱼ)`. Then `f` is
truthfully DSE-implemented by the Groves mechanism (184.1) (own-type announcements `Aᵢ = ℝ`):
for every `θ`, truth-telling `a = θ` is a dominant strategy equilibrium of the game at `≿(θ)`,
and its outcome is `f(θ)`. Obtained from MWG's Proposition 23.C.4 (`proposition_184_2_mwg`). -/
theorem proposition_184_2 [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (h : ι → (ι → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    ∀ θ, θ ∈ dseSet (grovesForm γ h) (grovesProfile θ) ∧ (grovesForm γ h).outcome θ = f θ := by
  have hsp : GrovesStrategyProof (grovesForm γ h).outcome := by
    rw [grovesStrategyProof_iff_mwg γ]
    exact (proposition_184_2_mwg γ hh).2.2
  intro θ
  exact ⟨mem_dseSet_of_grovesStrategyProof hsp θ, congrFun (grovesForm_outcome_eq hx hm) θ⟩

/-- **Proposition 184.2** (O&R, p. 184), in the notation of `OwnTypeTruthfullyDSE`. -/
theorem proposition_184_2_ownType [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (hf : IsGrovesRule γ f) : OwnTypeTruthfullyDSE f := by
  obtain ⟨h, hh, hm⟩ := hf
  exact ⟨grovesForm γ h, proposition_184_2 γ f hx h hh hm⟩

/-- **Proposition 184.2** (O&R, p. 184), non-vacuity: for every `γ`, the outcome function `f` of
the Groves mechanism with `hⱼ = 0` satisfies all the hypotheses of Proposition 184.2 (so also the
hypotheses of Exercise 185.1 and of `claim_10_3_l` with `γ = 2`), and is truthfully
DSE-implementable with own-type announcements. -/
theorem proposition_184_2_instance [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ) :
    MWG.MechanismDesign.IndepOwn (Θ := fun _ => ℝ) (fun (_ : ι) (_ : ι → ℝ) => (0 : ℝ)) ∧
      (∀ θ, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 = true ↔ γ ≤ ∑ i, θ i) ∧
      (∀ θ j, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).2 j =
        (if ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 then γ - othersSum θ j else 0) + 0) ∧
      IsGrovesRule γ (grovesForm (ι := ι) γ fun _ _ => 0).outcome ∧
      OwnTypeTruthfullyDSE (grovesForm (ι := ι) γ fun _ _ => 0).outcome := by
  have hh : MWG.MechanismDesign.IndepOwn (Θ := fun _ => ℝ)
      (fun (_ : ι) (_ : ι → ℝ) => (0 : ℝ)) := fun _ _ _ => rfl
  have hx : ∀ θ, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 = true ↔ γ ≤ ∑ i, θ i :=
    fun θ => grovesDecision_eq_true_iff γ θ
  have hm : ∀ θ j, ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).2 j =
      (if ((grovesForm (ι := ι) γ fun _ _ => 0).outcome θ).1 then γ - othersSum θ j else 0) + 0 :=
    fun _ _ => rfl
  exact ⟨hh, hx, hm, ⟨_, hh, hm⟩, proposition_184_2_ownType γ _ hx ⟨_, hh, hm⟩⟩

/-! ### The Tirole form (Tirole, Exercise 11.3) -/

/-- Tirole's valuations for the O&R environment: `gᵢ(1, θᵢ) = θᵢ`, `gᵢ(0, θᵢ) = 0`. -/
def grovesTIOVal (_i : ι) (d : Bool) (θi : ℝ) : ℝ := if d then θi else 0

/-- Tirole's cost of the decision: `C(1) = γ`, `C(0) = 0`. -/
def grovesTIOCost (γ : ℝ) (d : Bool) : ℝ := if d then γ else 0

/-- O&R's project rule is Tirole's optimal decision rule (maximises `∑ᵢ gᵢ(a, θᵢ) − C(a)`). -/
theorem grovesTIO_optimal [Fintype ι] (γ : ℝ) :
    TIO.GameTheoryManual.IsOptimalRule (grovesTIOVal (ι := ι)) (grovesTIOCost γ)
      (grovesDecision γ) := by
  intro θ a
  have hs : ∀ d : Bool, TIO.GameTheoryManual.grovesSurplus grovesTIOVal (grovesTIOCost γ) θ d =
      if d then ∑ i, θ i - γ else 0 := by
    intro d
    cases d <;> simp [TIO.GameTheoryManual.grovesSurplus, grovesTIOVal, grovesTIOCost]
  rw [hs, hs]
  simp only [grovesDecision, decide_eq_true_eq]
  split_ifs <;> linarith

/-- In the Groves mechanism, player `j`'s utility against `b₋ⱼ` is Tirole's Groves utility
with the constant `Kⱼ = −hⱼ(b₋ⱼ)`. -/
theorem grovesUtil_eq_grovesUtility [Fintype ι] [DecidableEq ι] (γ : ℝ)
    {h : ι → (ι → ℝ) → ℝ} (hh : MWG.MechanismDesign.IndepOwn h) (b : ι → ℝ) (j : ι)
    (x t : ℝ) :
    grovesUtil j ((grovesForm γ h).outcome (update b j x)) t =
      TIO.GameTheoryManual.grovesUtility grovesTIOVal (grovesTIOCost γ) (grovesDecision γ)
        (fun i => -h i b) j t (update b j x) := by
  have hd : grovesDecision γ (update b j x) = decide (γ ≤ x + othersSum b j) := by
    rw [grovesDecision, sum_eq_add_othersSum _ j, update_self, othersSum_update]
  have hs : ∀ d : Bool, ∑ i ∈ Finset.univ.erase j, grovesTIOVal i d (update b j x i) =
      if d then othersSum b j else 0 := by
    intro d
    cases d
    · simp [grovesTIOVal]
    · exact othersSum_update b j x
  rw [grovesUtil_update γ hh, TIO.GameTheoryManual.grovesUtility,
    TIO.GameTheoryManual.grovesTransfer, hs, hd]
  simp only [grovesTIOVal, grovesTIOCost, decide_eq_true_eq]
  split_ifs <;> ring

/-- **Proposition 184.2** (O&R, p. 184), Tirole form: by Tirole's Exercise 11.3 (ii), whatever
the others announce, announcing his value `t` is at least as good for player `j` as any other
announcement `x` (the three-case argument of O&R's proof). -/
theorem proposition_184_2_tio [Fintype ι] [DecidableEq ι] (γ : ℝ) {h : ι → (ι → ℝ) → ℝ}
    (hh : MWG.MechanismDesign.IndepOwn h) (b : ι → ℝ) (j : ι) (x t : ℝ) :
    grovesUtil j ((grovesForm γ h).outcome (update b j x)) t ≤
      grovesUtil j ((grovesForm γ h).outcome (update b j t)) t := by
  rw [grovesUtil_eq_grovesUtility γ hh, grovesUtil_eq_grovesUtility γ hh]
  exact TIO.GameTheoryManual.exercise_11_3_ii _ _ (grovesTIO_optimal γ) _ j t b x

/-! ### Proposition 184.2 in the senses of Definitions 179.1 and 179.2 -/

/-- In the Groves mechanism, truth is the only dominant action when there are at least two
players: an announcement `aⱼ ≠ θⱼ` is strictly worse than `θⱼ` when the others' announcements
sum to `γ − (aⱼ + θⱼ)/2`. -/
theorem grovesForm_dseSet_eq [Fintype ι] [DecidableEq ι] [Nontrivial ι] (γ : ℝ)
    {h : ι → (ι → ℝ) → ℝ} (hh : MWG.MechanismDesign.IndepOwn h) (θ a : ι → ℝ)
    (ha : a ∈ dseSet (grovesForm γ h) (grovesProfile θ)) : a = θ := by
  funext j
  by_contra hne
  obtain ⟨k, hk⟩ := exists_ne j
  have hdom := (mem_dseSet_iff_update _ _ _).1 ha j (Pi.single k (γ - (a j + θ j) / 2)) (θ j)
  rw [grovesProfile_apply, grovesUtil_update γ hh, grovesUtil_update γ hh,
    othersSum_single hk] at hdom
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : ¬γ ≤ a j + (γ - (a j + θ j) / 2) := by linarith
    have h2 : γ ≤ θ j + (γ - (a j + θ j) / 2) := by linarith
    simp only [h1, h2, ↓reduceIte] at hdom
    linarith
  · have h1 : γ ≤ a j + (γ - (a j + θ j) / 2) := by linarith
    have h2 : ¬γ ≤ θ j + (γ - (a j + θ j) / 2) := by linarith
    simp only [h1, h2, ↓reduceIte] at hdom
    linarith

/-- **Proposition 184.2** (O&R, p. 184), in the sense of Definition 179.1: with at least two
players the Groves mechanism DSE-implements `f` on `P` (its only dominant strategy equilibrium at
`≿(θ)` is truth-telling, with outcome `f(θ)`), so `f` is DSE-implementable. -/
theorem proposition_184_2_dse_implements [Fintype ι] [DecidableEq ι] [Nontrivial ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (h : ι → (ι → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    SImplements dse (grovesProfiles ι) (grovesForm γ h) (grovesRule f) ∧
      SImplementable.{u, u, 0} dse allGameForms (grovesProfiles ι) (grovesRule f) := by
  have hP := proposition_184_2 γ f hx h hh hm
  have hI : SImplements dse (grovesProfiles ι) (grovesForm γ h) (grovesRule f) := by
    rintro p ⟨θ, rfl⟩
    rw [grovesRule_apply]
    ext c
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [grovesForm_dseSet_eq γ hh θ a ha]
      exact (hP θ).2
    · intro hc
      exact ⟨θ, (hP θ).1, (hP θ).2.trans hc.symm⟩
  exact ⟨hI, _, grovesForm γ h, Set.mem_univ _, hI⟩

/-- The game form with actions `Aᵢ = P` in which the outcome is that of the own-type game form
`G` at the values the players report *about themselves*. -/
noncomputable def selfReportForm (G : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι)) :
    StrategicGameForm (fun _ : ι => grovesProfiles ι) (GrovesOutcome ι) :=
  ⟨fun r => G.outcome fun i => reportedType (r i) i⟩

/-- Own-type truthful implementation gives literal truthful implementation (Definition 179.2,
actions `Aᵢ = P`) through self-reports. -/
theorem truthfullySImplements_selfReportForm
    {G : StrategicGameForm (fun _ : ι => ℝ) (GrovesOutcome ι)} {f : (ι → ℝ) → GrovesOutcome ι}
    (hG : ∀ θ, θ ∈ dseSet G (grovesProfile θ) ∧ G.outcome θ = f θ) :
    TruthfullySImplements dse (grovesProfiles ι) (selfReportForm G) (grovesRule f) := by
  intro p hp
  obtain ⟨θ, rfl⟩ := id hp
  have hτ : ∀ q : grovesProfiles ι, q.1 = grovesProfile θ → reportedType q = θ :=
    fun q hq => grovesProfile_injective ((grovesProfile_reportedType q).trans hq)
  refine ⟨fun i c b hcb hc => ?_, ?_⟩
  · have hci : reportedType (c i) i = θ i := by rw [hτ (c i) (by rw [hc]; rfl)]
    have hob : others (fun k => reportedType (c k) k) i =
        others (fun k => reportedType (b k) k) i := by
      funext k
      have := congrFun hcb k
      simp only [others_apply] at this ⊢
      rw [this]
    have := (hG fun k => reportedType (c k) k).1 i _ _ hob rfl
    rw [grovesProfile_apply] at this
    simp only [hci] at this
    exact this
  · rw [grovesRule_apply]
    have : (selfReportForm G).outcome (truthProfile (grovesProfiles ι) (grovesProfile θ) hp) =
        G.outcome θ := by
      simp only [selfReportForm, truthProfile]
      rw [reportedType_grovesProfile θ hp]
    rw [this, (hG θ).2]
    rfl

/-- **Proposition 184.2** (O&R, p. 184), in the literal sense of Definition 179.2 (actions
`Aᵢ = P`, players report whole profiles): the game form in which the Groves outcome is computed
from each player's report about himself truthfully DSE-implements `f`. -/
theorem proposition_184_2_literal [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (h : ι → (ι → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (hm : ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) + h j θ) :
    TruthfullySImplements dse (grovesProfiles ι) (selfReportForm (grovesForm γ h)) (grovesRule f) ∧
      IsTruthfullyDSEImplementable (grovesProfiles ι) (grovesRule f) := by
  have := truthfullySImplements_selfReportForm (proposition_184_2 γ f hx h hh hm)
  exact ⟨this, _, Set.mem_univ _, this⟩

/-! ### Exercise 185.1 (Green-Laffont) -/

/-- Normalised MWG valuations on the extended types `(θᵢ, cᵢ) ∈ ℝ × ℝ`: `vᵢ(k, θᵢ) + cᵢ`. Every
valuation `Bool → ℝ` arises, as MWG's Proposition 23.C.5 requires. -/
noncomputable def grovesValExt [Fintype ι] (γ : ℝ) (i : ι) (k : Bool) (s : ℝ × ℝ) : ℝ :=
  grovesVal γ i k s.1 + s.2

/-- **Exercise 185.1** (O&R, p. 185; Green and Laffont), own-type reading. In the setting of
Proposition 184.2, if `f` with `x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` is truthfully DSE-implementable with
own-type announcements, then there are `hⱼ` depending only on `θ₋ⱼ` with
`mⱼ(θ) = x(θ)(γ − ∑_{i≠j} θᵢ) − hⱼ(θ₋ⱼ)`. Obtained from MWG's Proposition 23.C.5 on the
normalised type space `ℝ × ℝ` (`grovesValExt`). -/
theorem exercise_185_1 [Fintype ι] [DecidableEq ι] [Nonempty ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) (hx : ∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i)
    (hf : OwnTypeTruthfullyDSE f) :
    ∃ h : ι → (ι → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
      ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) - h j θ := by
  have hsp := (ownTypeTruthfullyDSE_iff f).1 hf
  have hxd := grovesDecision_eq_of_iff hx
  have hfst : ∀ (θ : ι → ℝ × ℝ) i (s : ℝ × ℝ),
      (fun j => (update θ i s j).1) = update (fun j => (θ j).1) i s.1 := by
    intro θ i s
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  have hrich : ∀ (i : ι) (w : Bool → ℝ), ∃ s : ℝ × ℝ, ∀ k, grovesValExt γ i k s = w k := by
    intro i w
    refine ⟨(w true - w false + γ / Fintype.card ι, w false), fun k => ?_⟩
    cases k <;> simp [grovesValExt, grovesVal]
  have hk : MWG.MechanismDesign.EfficientProject (Θ := fun _ => ℝ × ℝ) (grovesValExt (ι := ι) γ)
      (fun θ => grovesDecision γ fun j => (θ j).1) := by
    intro θ k'
    have e : ∀ k, ∑ i, grovesValExt γ i k (θ i) =
        ∑ i, grovesVal γ i k (θ i).1 + ∑ i, (θ i).2 := fun k => Finset.sum_add_distrib
    rw [e, e]
    linarith [grovesVal_efficient γ (fun j => (θ j).1) k']
  have e : ∀ (θ' : ι → ℝ × ℝ) i (s : ℝ × ℝ),
      MWG.MechanismDesign.qlU (grovesValExt (ι := ι) γ) 0 i (grovesDecision γ (fun j => (θ' j).1),
        (grovesEncode γ (f fun j => (θ' j).1)).2) s =
        grovesUtil i (f fun j => (θ' j).1) s.1 + s.2 := by
    intro θ' i s
    simp only [MWG.MechanismDesign.qlU, grovesValExt, grovesVal, grovesEncode, grovesUtil,
      ← hxd, Pi.zero_apply]
    split_ifs <;> ring
  have hSP : MWG.MechanismDesign.StrategyProof (Θ := fun _ => ℝ × ℝ)
      (MWG.MechanismDesign.qlU (grovesValExt γ) 0)
      (fun θ => (grovesDecision γ (fun j => (θ j).1),
        (grovesEncode γ (f fun j => (θ j).1)).2)) := by
    intro i θ s
    have := hsp (fun j => (θ j).1) i s.1
    rw [← hfst] at this
    dsimp only
    rw [e, e]
    linarith
  obtain ⟨H, hH, ht⟩ := MWG.MechanismDesign.proposition_23_C_5 (Θ := fun _ => ℝ × ℝ) 0 hrich hk hSP
  refine ⟨fun j θ => H j fun i => (θ i, 0), ?_, ?_⟩
  · intro j θ a
    have hemb : (fun i => (update θ j a i, (0 : ℝ))) =
        update (fun i => (θ i, (0 : ℝ))) j (a, 0) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    change H j (fun i => (update θ j a i, 0)) = H j fun i => (θ i, 0)
    rw [hemb, hH]
  · intro θ j
    have := congrFun (ht fun i => (θ i, 0)) j
    simp only [MWG.MechanismDesign.grovesTransfer, grovesEncode, grovesValExt, add_zero] at this
    rw [sum_erase_grovesVal, ← hxd θ] at this
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    change (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) - H j fun i => (θ i, 0)
    by_cases hb : (f θ).1 = true
    · simp only [hb, ↓reduceIte] at this ⊢
      linarith
    · simp only [hb, ↓reduceIte, Bool.false_eq_true] at this ⊢
      linarith

/-- The Groves form with `−hⱼ` (Exercise 185.1) is the Groves form with `+hⱼ` (Proposition
184.2): replace `hⱼ` by `−hⱼ`. -/
theorem isGrovesRule_iff_neg [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (f : (ι → ℝ) → GrovesOutcome ι) :
    IsGrovesRule γ f ↔ ∃ h : ι → (ι → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
      ∀ θ j, (f θ).2 j = (if (f θ).1 then γ - othersSum θ j else 0) - h j θ := by
  constructor
  · rintro ⟨h, hh, hm⟩
    refine ⟨fun j θ => -h j θ, fun i θ a => by simp only [hh i θ a], fun θ j => ?_⟩
    rw [hm θ j, sub_neg_eq_add]
  · rintro ⟨h, hh, hm⟩
    refine ⟨fun j θ => -h j θ, fun i θ a => by simp only [hh i θ a], fun θ j => ?_⟩
    rw [hm θ j, sub_eq_add_neg]

/-! ### The claims of pp. 183-185 -/

/-- A game form that DSE-implements `f` on `P` (Definition 179.1) makes `f` strategy-proof:
combine a dominant action of `j` at `θ` with dominant actions of the others at `(θ₋ⱼ, t)`. -/
theorem grovesStrategyProof_of_sImplements [DecidableEq ι] {B : ι → Type w}
    {G : StrategicGameForm B (GrovesOutcome ι)} {f : (ι → ℝ) → GrovesOutcome ι}
    (hG : SImplements dse (grovesProfiles ι) G (grovesRule f)) : GrovesStrategyProof f := by
  have himg : ∀ θ, G.outcome '' dseSet G (grovesProfile θ) = {f θ} := by
    intro θ
    rw [← grovesRule_apply]
    exact hG _ ⟨θ, rfl⟩
  intro θ j t
  obtain ⟨a, ha, -⟩ : f θ ∈ G.outcome '' dseSet G (grovesProfile θ) := by
    rw [himg]
    rfl
  obtain ⟨a', ha', haf'⟩ : f (update θ j t) ∈
      G.outcome '' dseSet G (grovesProfile (update θ j t)) := by
    rw [himg]
    rfl
  have hb : update a' j (a j) ∈ dseSet G (grovesProfile θ) := by
    intro i c b hcb hc
    by_cases hij : i = j
    · subst hij
      exact ha i c b hcb (by rw [hc, update_self])
    · have := ha' i c b hcb (by rw [hc, update_of_ne hij])
      rw [grovesProfile_apply_eq, update_of_ne hij, ← grovesProfile_apply_eq] at this
      exact this
  have hbo : G.outcome (update a' j (a j)) = f θ := by
    have h2 : G.outcome (update a' j (a j)) ∈ G.outcome '' dseSet G (grovesProfile θ) :=
      ⟨_, hb, rfl⟩
    rw [himg] at h2
    exact h2
  have := ha j (update a' j (a j)) a' (others_update a' j (a j)) (update_self j (a j) a')
  rw [hbo, haf'] at this
  exact this

/-- **Claim** (O&R, §10.3, p. 183). Not every `f` with `x(θ) = 1` iff `∑ᵢ θᵢ ≥ γ` is
DSE-implementable; such an `f` is truthfully DSE-implementable (own-type reading) iff its
payments have the Groves form (Proposition 184.2 and Exercise 185.1). With at least two players
this is also equivalent to DSE-implementability in the sense of Definition 179.1, and the rule
with no payments, `f(θ) = (x(θ), 0)`, is not DSE-implementable. -/
theorem claim_10_3_j [Fintype ι] [DecidableEq ι] [Nontrivial ι] (γ : ℝ) :
    (∀ f : (ι → ℝ) → GrovesOutcome ι, (∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i) →
      (OwnTypeTruthfullyDSE f ↔ IsGrovesRule γ f) ∧
        (SImplementable.{u, u, 0} dse allGameForms (grovesProfiles ι) (grovesRule f) ↔
          IsGrovesRule γ f)) ∧
      ¬SImplementable.{u, u, w} dse allGameForms (grovesProfiles ι)
        (grovesRule fun θ => (grovesDecision γ θ, 0)) := by
  have hGL : ∀ f : (ι → ℝ) → GrovesOutcome ι, (∀ θ, (f θ).1 = true ↔ γ ≤ ∑ i, θ i) →
      GrovesStrategyProof f → IsGrovesRule γ f := fun f hx hsp =>
    (isGrovesRule_iff_neg γ f).2
      (exercise_185_1 γ f hx ((ownTypeTruthfullyDSE_iff f).2 hsp))
  have hDSE : ∀ f : (ι → ℝ) → GrovesOutcome ι,
      SImplementable.{u, u, w} dse allGameForms (grovesProfiles ι) (grovesRule f) →
        GrovesStrategyProof f := by
    rintro f ⟨B, G, -, hG⟩
    exact grovesStrategyProof_of_sImplements hG
  have hDSE0 : ∀ f : (ι → ℝ) → GrovesOutcome ι,
      SImplementable.{u, u, 0} dse allGameForms (grovesProfiles ι) (grovesRule f) →
        GrovesStrategyProof f := by
    rintro f ⟨B, G, -, hG⟩
    exact grovesStrategyProof_of_sImplements hG
  refine ⟨fun f hx => ⟨⟨fun hf => hGL f hx ((ownTypeTruthfullyDSE_iff f).1 hf),
    proposition_184_2_ownType γ f hx⟩, ⟨fun hf => hGL f hx (hDSE0 f hf), ?_⟩⟩, ?_⟩
  · rintro ⟨h, hh, hm⟩
    exact (proposition_184_2_dse_implements γ f hx h hh hm).2
  · intro hf
    have hx0 : ∀ θ : ι → ℝ, ((grovesDecision γ θ, (0 : ι → ℝ)) : GrovesOutcome ι).1 = true ↔
        γ ≤ ∑ i, θ i := fun θ => grovesDecision_eq_true_iff γ θ
    obtain ⟨h, hh, hm⟩ := hGL _ hx0 (hDSE _ hf)
    obtain ⟨j⟩ := (inferInstance : Nonempty ι)
    obtain ⟨k, hk⟩ := exists_ne j
    have hval : ∀ t : ℝ,
        (if γ ≤ t + (γ - 1) then (1 : ℝ) else 0) + h j (Pi.single k (γ - 1)) = 0 := by
      intro t
      have := hm (update (Pi.single k (γ - 1)) j t) j
      simp only [Pi.zero_apply, othersSum_update, othersSum_single hk, hh j] at this
      rw [grovesDecision, sum_eq_add_othersSum _ j, update_self, othersSum_update,
        othersSum_single hk] at this
      by_cases ht : γ ≤ t + (γ - 1)
      · simp only [ht, decide_true, ↓reduceIte] at this ⊢
        linarith
      · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte] at this ⊢
        linarith
    have h1 := hval 1
    have h0 := hval 0
    simp only [show γ ≤ 1 + (γ - 1) by linarith, show ¬γ ≤ 0 + (γ - 1) by linarith,
      ↓reduceIte] at h1 h0
    linarith

/-- **Claim** (O&R, §10.3, p. 185). The Groves mechanism (184.1) does not Nash-implement a choice
function satisfying the conditions of Proposition 184.2: with `γ = 2`, two players and
`θ = (1, 1)`, both the truthful profile `(1, 1)` and the profile `(0, 0)` are Nash equilibria,
and at `(0, 0)` the project is not carried out although `f` requires it (`θ₁ + θ₂ = 2 ≥ γ`). -/
theorem claim_10_3_l (h : Fin 2 → (Fin 2 → ℝ) → ℝ) (hh : MWG.MechanismDesign.IndepOwn h)
    (f : (Fin 2 → ℝ) → GrovesOutcome (Fin 2)) (hx : ∀ θ, (f θ).1 = true ↔ 2 ≤ ∑ i, θ i) :
    (fun _ => 1) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) ∧
      (fun _ => 0) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) ∧
      ((grovesForm 2 h).outcome fun _ => 0).1 = false ∧ (f fun _ => 1).1 = true ∧
      ¬SImplements nash (grovesProfiles (Fin 2)) (grovesForm 2 h) (grovesRule f) := by
  have hT : (fun _ => (1 : ℝ)) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) := by
    have hsp : GrovesStrategyProof (grovesForm (2 : ℝ) h).outcome := by
      rw [grovesStrategyProof_iff_mwg 2]
      exact (proposition_184_2_mwg 2 hh).2.2
    exact dseSet_subset_nashSet _ _ (mem_dseSet_of_grovesStrategyProof hsp _)
  have hZ : (fun _ => (0 : ℝ)) ∈ nashSet (grovesForm 2 h) (grovesProfile fun _ => 1) := by
    rw [mem_nashSet_iff_update]
    intro i x
    rw [grovesProfile_apply]
    have e0 := grovesUtil_update 2 hh (fun _ => 0) i 0 1
    rw [update_eq_self_iff.2 rfl] at e0
    rw [grovesUtil_update 2 hh, e0]
    have hs : othersSum (fun _ : Fin 2 => (0 : ℝ)) i = 0 := by simp [othersSum]
    rw [hs]
    split_ifs <;> linarith
  have hZo : ((grovesForm 2 h).outcome fun _ => 0).1 = false := by
    simp [grovesForm, grovesDecision]
  have hf1 : (f fun _ => 1).1 = true := by
    rw [hx]
    simp only [Fin.sum_univ_two]
    norm_num
  refine ⟨hT, hZ, hZo, hf1, fun hI => ?_⟩
  have := hI _ ⟨fun _ => 1, rfl⟩
  rw [grovesRule_apply] at this
  have hmem : (grovesForm 2 h).outcome (fun _ => 0) ∈
      (grovesForm (2 : ℝ) h).outcome '' nash _ (grovesForm 2 h) (grovesProfile fun _ => 1) :=
    ⟨_, hZ, rfl⟩
  rw [this, Set.mem_singleton_iff] at hmem
  rw [hmem, hf1] at hZo
  exact Bool.noConfusion hZo

/-! ### Exercise 185.1 under the literal Definition 179.2 -/

/-- Two players, `γ = 0`: the outcome when player 0 reports the value `s₀` for himself, player
1 reports `s₁` for himself and `e` for player 0. Player 0 pays the Groves amount plus `e`. -/
noncomputable def literalOutcome (s₀ s₁ e : ℝ) : GrovesOutcome (Fin 2) :=
  (decide (0 ≤ s₀ + s₁), ![(if 0 ≤ s₀ + s₁ then -s₁ else 0) + e, if 0 ≤ s₀ + s₁ then -s₀ else 0])

/-- The game form with actions `Aᵢ = P` built from `literalOutcome`: player 0's charge `e` is
computed from player 1's report about player 0. -/
noncomputable def literalForm :
    StrategicGameForm (fun _ : Fin 2 => grovesProfiles (Fin 2)) (GrovesOutcome (Fin 2)) :=
  ⟨fun r => literalOutcome (reportedType (r 0) 0) (reportedType (r 1) 1) (reportedType (r 1) 0)⟩

/-- The choice function it implements truthfully: `m₀(θ) = x(θ)(0 − θ₁) + θ₀`. -/
noncomputable def literalRule (θ : Fin 2 → ℝ) : GrovesOutcome (Fin 2) :=
  literalOutcome (θ 0) (θ 1) (θ 0)

/-- Player 0's utility in `literalOutcome`. -/
theorem grovesUtil_literalOutcome_zero (s₀ s₁ e t : ℝ) :
    grovesUtil 0 (literalOutcome s₀ s₁ e) t = (if 0 ≤ s₀ + s₁ then t + s₁ else 0) - e := by
  simp only [grovesUtil, literalOutcome, decide_eq_true_eq, Matrix.cons_val_zero]
  split_ifs <;> ring

/-- Player 1's utility in `literalOutcome`. -/
theorem grovesUtil_literalOutcome_one (s₀ s₁ e t : ℝ) :
    grovesUtil 1 (literalOutcome s₀ s₁ e) t = if 0 ≤ s₀ + s₁ then t + s₀ else 0 := by
  simp only [grovesUtil, literalOutcome, decide_eq_true_eq, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  split_ifs <;> ring

/-- `literalRule` has no Groves payments for player 0. -/
theorem literalRule_not_groves (g : (Fin 2 → ℝ) → ℝ) (hg : ∀ θ a, g (update θ 0 a) = g θ)
    (hm : ∀ θ, (literalRule θ).2 0 =
      (if (literalRule θ).1 then 0 - othersSum θ 0 else 0) + g θ) : False := by
  have hs : othersSum (fun _ : Fin 2 => (0 : ℝ)) 0 = 0 := by simp [othersSum]
  have h0 := hm fun _ => 0
  have h1 := hm (update (fun _ => 0) 0 1)
  rw [othersSum_update, hs, hg] at h1
  simp only [literalRule, literalOutcome, Matrix.cons_val_zero, hs] at h0 h1
  simp at h0 h1
  linarith

/-- **Exercise 185.1** (O&R, p. 185) under the literal Definition 179.2 (actions `Aᵢ = P`):
FALSE. With two players and `γ = 0`, `literalRule` has `x(θ) = 1` iff `θ₀ + θ₁ ≥ 0` and is
truthfully DSE-implemented by `literalForm` in the sense of Definition 179.2, but its payments
have the Groves form neither with `+hⱼ` nor with `−hⱼ`. -/
theorem exercise_185_1_printed_false :
    (∀ θ : Fin 2 → ℝ, (literalRule θ).1 = true ↔ (0 : ℝ) ≤ ∑ i, θ i) ∧
      TruthfullySImplements dse (grovesProfiles (Fin 2)) literalForm (grovesRule literalRule) ∧
      IsTruthfullyDSEImplementable (grovesProfiles (Fin 2)) (grovesRule literalRule) ∧
      ¬IsGrovesRule 0 literalRule ∧
      ¬∃ h : Fin 2 → (Fin 2 → ℝ) → ℝ, MWG.MechanismDesign.IndepOwn h ∧
        ∀ θ j, (literalRule θ).2 j = (if (literalRule θ).1 then 0 - othersSum θ j else 0) -
          h j θ := by
  have hx : ∀ θ : Fin 2 → ℝ, (literalRule θ).1 = true ↔ (0 : ℝ) ≤ ∑ i, θ i := by
    intro θ
    simp [literalRule, literalOutcome, Fin.sum_univ_two]
  have hT : TruthfullySImplements dse (grovesProfiles (Fin 2)) literalForm
      (grovesRule literalRule) := by
    intro p hp
    obtain ⟨θ, rfl⟩ := id hp
    have hτ : ∀ q : grovesProfiles (Fin 2), q.1 = grovesProfile θ → reportedType q = θ :=
      fun q hq => grovesProfile_injective ((grovesProfile_reportedType q).trans hq)
    refine ⟨fun i c b hcb hc => ?_, ?_⟩
    · have hci : reportedType (c i) = θ := hτ (c i) (by rw [hc]; rfl)
      rw [grovesProfile_apply]
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl
      · have h1 : c 1 = b 1 := congrFun hcb ⟨1, by decide⟩
        simp only [literalForm, grovesUtil_literalOutcome_zero, hci, h1]
        split_ifs <;> linarith
      · have h0 : c 0 = b 0 := congrFun hcb ⟨0, by decide⟩
        simp only [literalForm, grovesUtil_literalOutcome_one, hci, h0]
        split_ifs <;> linarith
    · rw [grovesRule_apply]
      change literalOutcome _ _ _ = literalRule θ
      simp only [truthProfile]
      rw [reportedType_grovesProfile θ hp]
      rfl
  refine ⟨hx, hT, ⟨literalForm, Set.mem_univ _, hT⟩, ?_, ?_⟩
  · rintro ⟨h, hh, hm⟩
    exact literalRule_not_groves (h 0) (hh 0) fun θ => hm θ 0
  · rintro ⟨h, hh, hm⟩
    refine literalRule_not_groves (fun θ => -h 0 θ) (fun θ a => by simp only [hh 0 θ a])
      fun θ => ?_
    rw [hm θ 0, sub_eq_add_neg]

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash implementation: the revelation principle and monotonicity

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.4 "Nash Implementation",
pp. 185-187: Lemma 185.2, Definition 186.1, Proposition 186.2, Example 186.3, Definition 187.1
and the unnumbered claims of pp. 185-187.

* **Lemma 185.2** (revelation principle for Nash implementation, `lemma_185_2`). The game form
  `G*` of the proof (`nashRevForm`: players announce profiles, the outcome is
  `g((aᵢ(pᵢ))ᵢ)` for a selection `a(≿)` of Nash equilibria of `⟨G, ≿⟩` with outcome in
  `f(≿)`) makes truth-telling a Nash equilibrium with outcome in `f(≿)` (`claim_10_4_a`). The
  book tacitly needs `f(≿) ≠ ∅` for every `≿ ∈ P` (inventory E2): for a Nash-implementable rule
  truthful Nash-implementability is *equivalent* to nonemptiness (`lemma_185_2_iff`), and the
  printed statement is false (`lemma_185_2_printed_false`: matching pennies implements the empty
  rule). `G*` can have non-truthful equilibria with outcomes outside `f(≿)`
  (`claim_10_4_b`). The p. 186 claim that announcing one's own relation would not suffice is
  `claim_10_4_c` in `ORImplementation.Maskin` (it uses Proposition 187.2).
* **Definition 186.1** (`IsMonotonic`) and its reading via lower contour sets
  (`claim_10_4_d`), equivalent on type profiles to MWG's `MonotonicSCC`
  (`isMonotonic_range_iff`). The weak-Pareto rule and the "someone's favourite" rule are
  monotonic (`claim_10_4_e`, `claim_10_4_f`; the first bridged to MWG `weakParetoSet_monotonic`
  by `weakPareto_typeProfile`).
* **Proposition 186.2** (`proposition_186_2`): Nash-implementable rules are monotonic, through
  the step of the proof (`claim_10_4_g`); on type profiles also obtained from MWG
  Proposition 23.BB.1 for correspondences (`proposition_186_2_mwg`).
* **Example 186.3** (Solomon's predicament, `example_186_3`): on the two-profile, non-product
  set `P = {θ, θ'}` the rule `f(θ) = {a}`, `f(θ') = {b}` is not monotonic, hence not
  Nash-implementable.
* **Definition 187.1** (`HasNoVetoPower`, stated as "all players except possibly one `j`"),
  equal to the book's "at least `|N| − 1` players" form (`definition_187_1`, via MWG
  `nash_allBut_iff_card`) and to MWG's `NoVetoPowerSCC` on type profiles
  (`hasNoVetoPower_range_iff`).

Departures: Lemma 185.2 assumes `f(≿) ≠ ∅` on `P`. Proposition 186.2 assumes that the members
of `P` are preference profiles (part of the book's environment; only completeness is used).
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u} {C : Type v}

/-! ### Lemma 185.2: the revelation principle for Nash implementation -/

/-- The game form `G*` of the proof of Lemma 185.2 (O&R, pp. 185-186): every player announces a
profile in `P`, and the outcome of `(pᵢ)ᵢ` is `g((aᵢ(pᵢ))ᵢ)`, where `a(≿)` is an action profile
of `G` chosen for each `≿ ∈ P`. -/
def nashRevForm {B : ι → Type w} (P : Set (PrefProfile ι C)) (G : StrategicGameForm B C)
    (a : P → Profile B) : StrategicGameForm (fun _ : ι => P) C :=
  ⟨fun q => G.outcome fun i => a (q i) i⟩

/-- Changing one announcement in `G*` changes one action of the underlying profile of `G`. -/
theorem nashRevForm_update [DecidableEq ι] {B : ι → Type w} {P : Set (PrefProfile ι C)}
    (a : P → Profile B) (q : Profile fun _ : ι => P) (i : ι) (x : P) :
    (fun k => a (update q i x k) k) = update (fun k => a (q k) k) i (a x i) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [update_of_ne hk]

/-- **Claim** (O&R, §10.4, p. 185). In the game form `G*` of the proof of Lemma 185.2, built from
a selection `a(≿)` of Nash equilibria of `⟨G, ≿⟩` with outcomes in `f(≿)`, truth-telling is a
Nash equilibrium of `⟨G*, ≿⟩` and its outcome lies in `f(≿)`: `G*` truthfully Nash-implements
`f` (the formal content of the book's interpretation of the lemma). -/
theorem claim_10_4_a {B : ι → Type w} {P : Set (PrefProfile ι C)} {G : StrategicGameForm B C}
    {f : ChoiceRule ι C} (a : P → Profile B)
    (ha : ∀ s : P, a s ∈ nashSet G s.1 ∧ G.outcome (a s) ∈ f s.1) :
    TruthfullySImplements nash P (nashRevForm P G a) f := by
  intro p hp
  refine ⟨fun i b hb => ?_, (ha ⟨p, hp⟩).2⟩
  have h := (ha ⟨p, hp⟩).1 i (fun k => a (b k) k)
    (others_map_eq (fun k (s : P) => a s k) hb)
  exact h

/-- **Lemma 185.2** (O&R, p. 185), corrected. If `f` is Nash-implementable and `f(≿) ≠ ∅` for
every `≿ ∈ P`, then `f` is truthfully Nash-implementable (by the game form `G*` of the proof,
`claim_10_4_a`). The nonemptiness hypothesis is needed: `lemma_185_2_printed_false`. -/
theorem lemma_185_2 (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C)
    (hne : ∀ p ∈ P, (f p).Nonempty) (hf : IsNashImplementable.{u, v, w} P f) :
    IsTruthfullyNashImplementable P f := by
  obtain ⟨B, G, -, hG⟩ := hf
  have hsel : ∀ s : P, ∃ x : Profile B, x ∈ nashSet G s.1 ∧ G.outcome x ∈ f s.1 := by
    intro s
    obtain ⟨c, hc⟩ := hne s.1 s.2
    have hc' := hc
    rw [← hG s.1 s.2] at hc'
    obtain ⟨x, hx, rfl⟩ := hc'
    exact ⟨x, hx, hc⟩
  choose a ha using hsel
  exact ⟨nashRevForm P G a, Set.mem_univ _, claim_10_4_a a ha⟩

/-- **Lemma 185.2** (O&R, p. 185), sharpened. For a Nash-implementable rule, truthful
Nash-implementability is equivalent to `f(≿) ≠ ∅` for every `≿ ∈ P`. -/
theorem lemma_185_2_iff (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C)
    (hf : IsNashImplementable.{u, v, w} P f) :
    IsTruthfullyNashImplementable P f ↔ ∀ p ∈ P, (f p).Nonempty := by
  refine ⟨fun ⟨_, _, hG⟩ p hp => ⟨_, (hG p hp).2⟩, fun hne => lemma_185_2 P f hne hf⟩

/-- Matching pennies over outcomes: player `0` strictly prefers `true`, player `1` strictly
prefers `false`. -/
def nashPennies : PrefProfile (Fin 2) Bool :=
  fun i => MWG.SocialChoice.natPref fun b => if b = decide (i = 0) then 1 else 0

/-- `nashPennies` is a preference profile. -/
theorem nashPennies_isPrefProfile : IsPrefProfile nashPennies :=
  fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)

/-- At `nashPennies` the exclusive-or game form has no Nash equilibrium. -/
theorem nashSet_xorForm_pennies : nashSet xorForm nashPennies = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  have h0 := (mem_nashSet_iff_update xorForm nashPennies a).1 ha 0 (!a 0)
  have h1 := (mem_nashSet_iff_update xorForm nashPennies a).1 ha 1 (!a 1)
  have key : ∀ a : Fin 2 → Bool,
      nashPennies 0 (xorForm.outcome a) (xorForm.outcome (update a 0 (!a 0))) →
      nashPennies 1 (xorForm.outcome a) (xorForm.outcome (update a 1 (!a 1))) → False := by
    simp only [xorForm, nashPennies, MWG.SocialChoice.natPref]
    decide
  exact key a h0 h1

/-- **Lemma 185.2** (O&R, p. 185), as printed, is false: without `f(≿) ≠ ∅`. With two players
and `P = {≿}` where `≿` is matching pennies over outcomes, the empty rule is Nash-implemented by
the exclusive-or game form (which has no Nash equilibrium at `≿`), but it is not truthfully
Nash-implementable (the truthful outcome would have to lie in `∅`). -/
theorem lemma_185_2_printed_false :
    (∀ p ∈ ({nashPennies} : Set (PrefProfile (Fin 2) Bool)), IsPrefProfile p) ∧
      IsNashImplementable.{0, 0, 0} {nashPennies} (fun _ => (∅ : Set Bool)) ∧
      ¬IsTruthfullyNashImplementable {nashPennies} (fun _ => (∅ : Set Bool)) := by
  refine ⟨fun p hp => by rw [Set.mem_singleton_iff.1 hp]; exact nashPennies_isPrefProfile,
    ⟨_, xorForm, Set.mem_univ _, fun p hp => ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff.1 hp]
    change xorForm.outcome '' nashSet xorForm nashPennies = ∅
    rw [nashSet_xorForm_pennies, Set.image_empty]
  · rintro ⟨G, -, hG⟩
    exact (hG nashPennies (Set.mem_singleton _)).2

/-! ### Non-truthful equilibria of the revelation game form (claim 10.4.b) -/

/-- Two players with outcomes `Bool`, both strictly preferring `outcome = t`. -/
def nashBoth (t : Bool) : PrefProfile (Fin 2) Bool :=
  fun _ => MWG.SocialChoice.natPref fun b => if b = t then 1 else 0

/-- `nashBoth t` is a preference profile. -/
theorem nashBoth_isPrefProfile (t : Bool) : IsPrefProfile (nashBoth t) :=
  fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)

/-- The set `P = {≿ᵗʳᵘᵉ, ≿ᶠᵃˡˢᵉ}` of the two unanimous profiles. -/
def nashBothP : Set (PrefProfile (Fin 2) Bool) := {nashBoth true, nashBoth false}

/-- The rule choosing the common favourite: `f(≿ᵗ) = {t}`. -/
def nashBothRule : ChoiceRule (Fin 2) Bool := fun p => {b | p 0 b (!b)}

/-- `f(≿ᵗ) = {t}`. -/
theorem nashBothRule_eq (t : Bool) : nashBothRule (nashBoth t) = {t} := by
  ext b
  simp only [nashBothRule, nashBoth, MWG.SocialChoice.natPref, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  revert b t
  decide

/-- A game form with three actions `{0, 1, 2}` per player: the outcome is `true` iff both play
`1` or exactly one plays `2`. It Nash-implements `nashBothRule` on `nashBothP`. -/
def nashBothForm : StrategicGameForm (fun _ : Fin 2 => Fin 3) Bool :=
  ⟨fun a => (a 0 == 1 && a 1 == 1) || xor (a 0 == 2) (a 1 == 2)⟩

/-- The Nash equilibria of `nashBothForm` at `≿ᵗ`, as a decidable condition. -/
theorem mem_nashSet_nashBothForm (t : Bool) (a : Fin 2 → Fin 3) :
    a ∈ nashSet nashBothForm (nashBoth t) ↔ ∀ i x,
      (if nashBothForm.outcome (update a i x) = t then 1 else 0) ≤
        (if nashBothForm.outcome a = t then 1 else 0) :=
  mem_nashSet_iff_update _ _ a

/-- `nashBothForm` Nash-implements the common-favourite rule on `nashBothP`. -/
theorem nashBothForm_implements : SImplements nash nashBothP nashBothForm nashBothRule := by
  have key : ∀ t : Bool, nashBothForm.outcome '' nashSet nashBothForm (nashBoth t) = {t} := by
    intro t
    ext b
    simp only [Set.mem_image, Set.mem_singleton_iff, mem_nashSet_nashBothForm]
    constructor
    · rintro ⟨a, ha, rfl⟩
      revert ha a t
      simp only [nashBothForm]
      decide
    · rintro rfl
      refine ⟨fun _ => if b then 1 else 0, ?_, ?_⟩ <;> revert b <;> decide
  intro p hp
  rcases hp with rfl | hp
  · rw [nashBothRule_eq]
    exact key true
  · rw [Set.mem_singleton_iff.1 hp, nashBothRule_eq]
    exact key false

open Classical in
/-- The selection of Nash equilibria used to build `G*`: both play `1` at `≿ᵗʳᵘᵉ`, both play `0`
otherwise. -/
noncomputable def nashBothSel (s : nashBothP) : Fin 2 → Fin 3 :=
  if s.1 0 true false then fun _ => 1 else fun _ => 0

/-- At `≿ᵗʳᵘᵉ` player `0` weakly prefers `true` to `false`. -/
theorem nashBoth_true_cond : nashBoth true 0 true false := by
  simp only [nashBoth, MWG.SocialChoice.natPref]
  decide

/-- At `≿ᶠᵃˡˢᵉ` player `0` does not weakly prefer `true` to `false`. -/
theorem nashBoth_false_cond : ¬nashBoth false 0 true false := by
  simp only [nashBoth, MWG.SocialChoice.natPref]
  decide

/-- `nashBothSel` selects Nash equilibria with outcomes in the rule. -/
theorem nashBothSel_spec (s : nashBothP) :
    nashBothSel s ∈ nashSet nashBothForm s.1 ∧
      nashBothForm.outcome (nashBothSel s) ∈ nashBothRule s.1 := by
  obtain ⟨p, hp⟩ := s
  rcases hp with rfl | hp
  · simp only [nashBothSel, nashBoth_true_cond, ↓reduceIte]
    rw [nashBothRule_eq, mem_nashSet_nashBothForm]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    simp only [nashBothSel, nashBoth_false_cond, ↓reduceIte]
    rw [nashBothRule_eq, mem_nashSet_nashBothForm]
    decide

/-- **Claim** (O&R, §10.4, p. 186). The game form `G*` of Lemma 185.2, which truthfully
Nash-implements `f`, may have non-truthful Nash equilibria whose outcomes lie outside `f(≿)`:
with two players, the two unanimous profiles over `Bool` and the common-favourite rule `f`,
`nashBothForm` Nash-implements `f`, `G*` (built from it) truthfully Nash-implements `f`, but at
the profile where both prefer `true`, both announcing the other profile is a Nash equilibrium
of `⟨G*, ≿⟩` with outcome `false ∉ f(≿)`. So `G*` does not Nash-implement `f`. -/
theorem claim_10_4_b :
    (∀ p ∈ nashBothP, IsPrefProfile p) ∧
      SImplements nash nashBothP nashBothForm nashBothRule ∧
      TruthfullySImplements nash nashBothP (nashRevForm nashBothP nashBothForm nashBothSel)
        nashBothRule ∧
      ∃ q ∈ nashSet (nashRevForm nashBothP nashBothForm nashBothSel) (nashBoth true),
        (nashRevForm nashBothP nashBothForm nashBothSel).outcome q ∉
          nashBothRule (nashBoth true) := by
  have hT : nashBoth true ∈ nashBothP := Set.mem_insert _ _
  have hF : nashBoth false ∈ nashBothP := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hout : ∀ q : Profile fun _ : Fin 2 => nashBothP,
      (nashRevForm nashBothP nashBothForm nashBothSel).outcome q =
        nashBothForm.outcome fun k => nashBothSel (q k) k := fun _ => rfl
  refine ⟨fun p hp => ?_, nashBothForm_implements, claim_10_4_a _ nashBothSel_spec,
    fun _ => ⟨nashBoth false, hF⟩, ?_, ?_⟩
  · rcases hp with rfl | hp
    · exact nashBoth_isPrefProfile true
    · rw [Set.mem_singleton_iff.1 hp]
      exact nashBoth_isPrefProfile false
  · rw [mem_nashSet_iff_update]
    intro i x
    rw [hout, hout, nashRevForm_update]
    have e : (fun k => nashBothSel ((fun _ : Fin 2 => (⟨nashBoth false, hF⟩ : nashBothP)) k) k)
        = fun _ => 0 := by
      simp only [nashBothSel, nashBoth_false_cond, ↓reduceIte]
    rw [e]
    obtain ⟨x, hx⟩ := x
    rcases hx with rfl | hx
    · simp only [nashBothSel, nashBoth_true_cond, ↓reduceIte]
      simp only [nashBoth, MWG.SocialChoice.natPref]
      revert i
      decide
    · obtain rfl := Set.mem_singleton_iff.1 hx
      simp only [nashBothSel, nashBoth_false_cond, ↓reduceIte]
      simp only [nashBoth, MWG.SocialChoice.natPref]
      revert i
      decide
  · rw [hout, nashBothRule_eq]
    have e : (fun k => nashBothSel ((fun _ : Fin 2 => (⟨nashBoth false, hF⟩ : nashBothP)) k) k)
        = fun _ => 0 := by
      simp only [nashBothSel, nashBoth_false_cond, ↓reduceIte]
    rw [e]
    decide

/-! ### Definition 186.1: monotonicity -/

/-- A choice rule is *monotonic* on `P` (O&R, Definition 186.1, p. 186): whenever `c ∈ f(≿)`
and `c ∉ f(≿')` (`≿, ≿' ∈ P`) there are a player `i` and an outcome `b` with `c ≿ᵢ b` and
`b ≻'ᵢ c`. -/
def IsMonotonic (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, ∀ c ∈ f p, c ∉ f p' → ∃ i b, p i c b ∧ Strict (p' i) b c

/-- **Definition 186.1** (O&R, p. 186). `f` is monotonic iff whenever `c ∈ f(≿)` and
`c ∉ f(≿')` there are `i ∈ N` and `b ∈ C` with `c ≿ᵢ b` and `b ≻'ᵢ c`. -/
theorem definition_186_1 (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) :
    IsMonotonic P f ↔ ∀ p ∈ P, ∀ p' ∈ P, ∀ c, c ∈ f p → c ∉ f p' →
      ∃ i b, p i c b ∧ p' i b c ∧ ¬p' i c b :=
  Iff.rfl

/-- **Claim** (O&R, §10.4, p. 186). Reading of monotonicity: on preference profiles, `f` is
monotonic iff whenever `c ∈ f(≿)` and no player's ranking of `c` relative to another outcome
worsens from `≿` to `≿'` (every lower contour set `{b : c ≿ᵢ b}` is contained in
`{b : c ≿'ᵢ b}`), also `c ∈ f(≿')`. -/
theorem claim_10_4_d (P : Set (PrefProfile ι C)) (hP : ∀ p ∈ P, IsPrefProfile p)
    (f : ChoiceRule ι C) :
    IsMonotonic P f ↔ ∀ p ∈ P, ∀ p' ∈ P, ∀ c ∈ f p,
      (∀ i, {b | p i c b} ⊆ {b | p' i c b}) → c ∈ f p' := by
  constructor
  · intro hM p hp p' hp' c hc hL
    by_contra hc'
    obtain ⟨i, b, hib, hs⟩ := hM p hp p' hp' c hc hc'
    exact hs.2 (hL i hib)
  · intro h p hp p' hp' c hc hc'
    by_contra hno
    refine hc' (h p hp p' hp' c hc fun i b hb => ?_)
    by_contra hcb
    exact hno ⟨i, b, hb, ((hP p' hp' i).complete c b).resolve_left hcb, hcb⟩

/-- **Definition 186.1** (O&R, p. 186), bridge to MWG: on the profiles induced by types and
Bernoulli utilities, O&R's monotonicity is MWG's monotonicity of the correspondence
`θ ↦ f(≿(θ))` (`MonotonicSCC`, Appendix B of Chapter 23). -/
theorem isMonotonic_range_iff {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ) (f : ChoiceRule ι C) :
    IsMonotonic (Set.range (typeProfile u)) f ↔
      MWG.MechanismDesign.MonotonicSCC u fun θ => f (typeProfile u θ) := by
  rw [claim_10_4_d _ (by rintro _ ⟨θ, rfl⟩; exact isPrefProfile_typeProfile u θ)]
  simp only [Set.forall_mem_range]
  rfl

/-- The weak-Pareto rule: `f(≿) = {c : there is no b with b ≻ᵢ c for all i}`. -/
def weakPareto : ChoiceRule ι C := fun p => {c | ¬∃ b, ∀ i, Strict (p i) b c}

/-- **Claim** (O&R, §10.4, p. 186). The weak-Pareto rule is monotonic (on any set of
preference profiles). -/
theorem claim_10_4_e (P : Set (PrefProfile ι C)) (hP : ∀ p ∈ P, IsPrefProfile p) :
    IsMonotonic P (weakPareto (ι := ι)) := by
  intro p hp p' _ c hc hc'
  simp only [weakPareto, Set.mem_ofPred_eq, not_not] at hc hc'
  obtain ⟨b, hb⟩ := hc'
  by_contra hno
  refine hc ⟨b, fun i => ?_⟩
  by_contra hs
  have hcb : p i c b := by
    by_contra hcb
    exact hs ⟨((hP p hp i).complete c b).resolve_left hcb, hcb⟩
  exact hno ⟨i, b, hcb, hb i⟩

/-- **Claim** (O&R, §10.4, p. 186), bridge to MWG: at a type profile the weak-Pareto rule is
MWG's weak Pareto set, whose monotonicity is MWG's `weakParetoSet_monotonic`. -/
theorem weakPareto_typeProfile {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (θ : (i : ι) → Θ i) :
    weakPareto (typeProfile u θ) = MWG.MechanismDesign.WeakParetoSet u θ ∧
      IsMonotonic (Set.range (typeProfile u)) weakPareto := by
  refine ⟨?_, (isMonotonic_range_iff u _).2 ?_⟩
  · ext c
    simp only [weakPareto, MWG.MechanismDesign.WeakParetoSet, Set.mem_ofPred_eq, Strict,
      typeProfile, MWG.MechanismDesign.inducedPref, not_le]
    exact not_congr (exists_congr fun b => forall_congr' fun i => ⟨fun h => h.2, fun h =>
      ⟨h.le, h⟩⟩)
  · have e : (fun θ => weakPareto (typeProfile u θ)) = MWG.MechanismDesign.WeakParetoSet u := by
      funext θ'
      ext c
      simp only [weakPareto, MWG.MechanismDesign.WeakParetoSet, Set.mem_ofPred_eq, Strict,
        typeProfile, MWG.MechanismDesign.inducedPref, not_le]
      exact not_congr (exists_congr fun b => forall_congr' fun i => ⟨fun h => h.2, fun h =>
        ⟨h.le, h⟩⟩)
    rw [e]
    exact MWG.MechanismDesign.weakParetoSet_monotonic u

/-- The rule selecting every outcome that is a favourite of at least one player. -/
def someFavourite : ChoiceRule ι C := fun p => {c | ∃ i, ∀ b, p i c b}

/-- **Claim** (O&R, §10.4, p. 186). The rule `f(≿) = {c : c ≿ᵢ b for all b, for some i}` is
monotonic (on any set of preference profiles). -/
theorem claim_10_4_f (P : Set (PrefProfile ι C)) (hP : ∀ p ∈ P, IsPrefProfile p) :
    IsMonotonic P (someFavourite (ι := ι)) := by
  intro p _ p' hp' c hc hc'
  obtain ⟨i, hi⟩ := hc
  simp only [someFavourite, Set.mem_ofPred_eq, not_exists, not_forall] at hc'
  obtain ⟨b, hb⟩ := hc' i
  exact ⟨i, b, hi b, ((hP p' hp' i).complete c b).resolve_left hb, hb⟩

/-! ### Proposition 186.2: Nash-implementable rules are monotonic -/

/-- **Claim** (O&R, §10.4, p. 186, proof of Proposition 186.2). If `G` Nash-implements `f`,
`c ∈ f(≿)` and `c ∉ f(≿')`, there is a Nash equilibrium `a` of `⟨G, ≿⟩` with `g(a) = c` that
is not a Nash equilibrium of `⟨G, ≿'⟩`. -/
theorem claim_10_4_g {B : ι → Type w} {P : Set (PrefProfile ι C)} {G : StrategicGameForm B C}
    {f : ChoiceRule ι C} (hG : SImplements nash P G f) {p p' : PrefProfile ι C} (hp : p ∈ P)
    (hp' : p' ∈ P) {c : C} (hc : c ∈ f p) (hc' : c ∉ f p') :
    ∃ a ∈ nashSet G p, G.outcome a = c ∧ a ∉ nashSet G p' := by
  rw [← hG p hp] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  refine ⟨a, ha, rfl, fun ha' => hc' ?_⟩
  rw [← hG p' hp']
  exact ⟨a, ha', rfl⟩

/-- **Proposition 186.2** (O&R, p. 186). If `G` is the set of strategic game forms, every
Nash-implementable choice rule is monotonic. (The members of `P` are preference profiles, as in
the book's environment; only completeness of `≿'ᵢ` is used.) -/
theorem proposition_186_2 (P : Set (PrefProfile ι C)) (hP : ∀ p ∈ P, IsPrefProfile p)
    (f : ChoiceRule ι C) (hf : IsNashImplementable.{u, v, w} P f) : IsMonotonic P f := by
  obtain ⟨B, G, -, hG⟩ := hf
  intro p hp p' hp' c hc hc'
  obtain ⟨a, ha, rfl, ha'⟩ := claim_10_4_g hG hp hp' hc hc'
  simp only [nashSet, Set.mem_ofPred_eq, not_forall] at ha'
  obtain ⟨j, b, hb, hn⟩ := ha'
  exact ⟨j, G.outcome b, ha j b hb, ((hP p' hp' j).complete _ _).resolve_left hn, hn⟩

/-- **Proposition 186.2** (O&R, p. 186), bridge to MWG: on the profiles induced by types, a game
form that Nash-implements `f` gives the monotonicity of `θ ↦ f(≿(θ))` by MWG's Proposition
23.BB.1 for correspondences (`proposition_23_BB_1_correspondence`), which is O&R's
monotonicity (`isMonotonic_range_iff`). -/
theorem proposition_186_2_mwg {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ) {B : ι → Type w}
    (G : StrategicGameForm B C) (f : ChoiceRule ι C)
    (hG : SImplements nash (Set.range (typeProfile u)) G f) :
    IsMonotonic (Set.range (typeProfile u)) f := by
  classical
  exact (isMonotonic_range_iff u f).2
    (MWG.MechanismDesign.proposition_23_BB_1_correspondence ((sImplements_nash_iff u G f).1 hG))

/-! ### Example 186.3: Solomon's predicament -/

/-- A profile given by natural-number ranks: `x ≿ᵢ y` iff `uᵢ(y) ≤ uᵢ(x)`. -/
def rankProfile (r : ι → C → ℕ) : PrefProfile ι C := fun i => MWG.SocialChoice.natPref (r i)

/-- Rank profiles are preference profiles. -/
theorem rankProfile_isPrefProfile (r : ι → C → ℕ) : IsPrefProfile (rankProfile r) :=
  fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)

/-- Solomon's `θ` (1 is the real mother), outcomes `a = 0` (baby to 1), `b = 1` (baby to 2),
`d = 2` (cut): `a ≻₁ b ≻₁ d` and `b ≻₂ d ≻₂ a`. -/
def solomonTheta : PrefProfile (Fin 2) (Fin 3) := rankProfile ![![2, 1, 0], ![0, 2, 1]]

/-- Solomon's `θ'` (2 is the real mother): `a ≻'₁ d ≻'₁ b` and `b ≻'₂ a ≻'₂ d`. -/
def solomonTheta' : PrefProfile (Fin 2) (Fin 3) := rankProfile ![![2, 0, 1], ![1, 2, 0]]

/-- Solomon's set of profiles `P = {θ, θ'}` (not a product set). -/
def solomonP : Set (PrefProfile (Fin 2) (Fin 3)) := {solomonTheta, solomonTheta'}

/-- Solomon's rule: `a` when woman 2 prefers cutting to giving the baby to 1, else `b`. -/
def solomonRule : ChoiceRule (Fin 2) (Fin 3) :=
  fun p => {c | (c = 0 ∧ p 1 2 0) ∨ (c = 1 ∧ ¬p 1 2 0)}

/-- `f(θ) = {a}`. -/
theorem solomonRule_theta : solomonRule solomonTheta = {0} := by
  ext c
  simp only [solomonRule, solomonTheta, rankProfile, MWG.SocialChoice.natPref,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert c
  decide

/-- `f(θ') = {b}`. -/
theorem solomonRule_theta' : solomonRule solomonTheta' = {1} := by
  ext c
  simp only [solomonRule, solomonTheta', rankProfile, MWG.SocialChoice.natPref,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert c
  decide

/-- **Example 186.3** (Solomon's predicament; O&R, pp. 186-187). With two women, outcomes
`{a, b, d}` and `P = {θ, θ'}`, the rule `f(θ) = {a}`, `f(θ') = {b}`: `a ∈ f(θ)`, `a ∉ f(θ')`
and there are no player `i` and outcome `y` with `a ≿ᵢ y` and `y ≻'ᵢ a`; so `f` is not
monotonic, and by Proposition 186.2 it is not Nash-implementable. -/
theorem example_186_3 :
    (∀ p ∈ solomonP, IsPrefProfile p) ∧ solomonRule solomonTheta = {0} ∧
      solomonRule solomonTheta' = {1} ∧
      (¬∃ i y, solomonTheta i 0 y ∧ Strict (solomonTheta' i) y 0) ∧
      ¬IsMonotonic solomonP solomonRule ∧ ¬IsNashImplementable.{0, 0, w} solomonP solomonRule := by
  have hP : ∀ p ∈ solomonP, IsPrefProfile p := by
    intro p hp
    rcases hp with rfl | hp
    · exact rankProfile_isPrefProfile _
    · rw [Set.mem_singleton_iff.1 hp]
      exact rankProfile_isPrefProfile _
  have hno : ¬∃ i y, solomonTheta i 0 y ∧ Strict (solomonTheta' i) y 0 := by
    simp only [solomonTheta, solomonTheta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  have hM : ¬IsMonotonic solomonP solomonRule := by
    intro h
    refine hno (h solomonTheta (Set.mem_insert _ _) solomonTheta'
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)) 0 ?_ ?_)
    · rw [solomonRule_theta]
      rfl
    · rw [solomonRule_theta']
      decide
  exact ⟨hP, solomonRule_theta, solomonRule_theta', hno, hM,
    fun h => hM (proposition_186_2 solomonP hP solomonRule h)⟩

/-! ### Definition 187.1: no veto power -/

/-- A choice rule has *no veto power* on `P` (O&R, Definition 187.1, p. 187): `c ∈ f(≿)`
whenever all players except possibly one player `j` rank `c` at the top (`c ≿ᵢ y` for all
`y`). -/
def HasNoVetoPower (P : Set (PrefProfile ι C)) (f : ChoiceRule ι C) : Prop :=
  ∀ p ∈ P, ∀ c (j : ι), (∀ i, i ≠ j → ∀ y, p i c y) → c ∈ f p

open Classical in
/-- **Definition 187.1** (O&R, p. 187). `f` has no veto power iff `c ∈ f(≿)` whenever at least
`|N| − 1` players have `c ≿ᵢ y` for all `y ∈ C` (via MWG `nash_allBut_iff_card`). -/
theorem definition_187_1 [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) :
    HasNoVetoPower P f ↔ ∀ p ∈ P, ∀ c, Fintype.card ι - 1 ≤
      (Finset.univ.filter fun i => ∀ y, p i c y).card → c ∈ f p := by
  constructor
  · intro h p hp c hc
    obtain ⟨j, hj⟩ := (MWG.MechanismDesign.nash_allBut_iff_card _).2 hc
    exact h p hp c j hj
  · intro h p hp c j hj
    exact h p hp c ((MWG.MechanismDesign.nash_allBut_iff_card _).1 ⟨j, hj⟩)

/-- **Definition 187.1** (O&R, p. 187), bridge to MWG: on type profiles, no veto power is MWG's
`NoVetoPowerSCC` for `θ ↦ f(≿(θ))`. -/
theorem hasNoVetoPower_range_iff {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ)
    (f : ChoiceRule ι C) :
    HasNoVetoPower (Set.range (typeProfile u)) f ↔
      MWG.MechanismDesign.NoVetoPowerSCC u fun θ => f (typeProfile u θ) := by
  simp only [HasNoVetoPower, Set.forall_mem_range]
  rfl

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Maskin's theorem: sufficient conditions for Nash implementation

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.4 "Nash Implementation",
pp. 186-189: Proposition 187.2 (Maskin) with Repullo's game form, the claims in its proof, the
p. 186 claim on own-relation announcements and the p. 189 claims on choice functions with no
veto power (up to Example 189.1).

* **Repullo's game form** (`repulloForm`): actions `Aᵢ = P × C × ℕ`. Rule 1: if all players
  except `j` play `(≿, c, m)` with `c ∈ f(≿)`, the outcome is `cⱼ` if `c ≿ⱼ cⱼ` and `c`
  otherwise. Rule 2: otherwise the outcome is `cₖ` for a player `k` with the largest number (the
  tie-break is a fixed choice). Rule 1 is well defined when `|N| ≥ 3` and a largest number
  exists (`claim_10_4_h`).
* **Proposition 187.2** (`proposition_187_2`): with `|N| ≥ 3`, a monotonic choice rule with no
  veto power is Nash-implemented by Repullo's game form, for an arbitrary set `P` of profiles of
  weak orders (not necessarily a product set) and set-valued `f` (values may be empty). The two
  halves are `claim_10_4_i` (each `c ∈ f(≿)` is an equilibrium outcome) and `claim_10_4_j` (each
  equilibrium outcome lies in `f(≿)`). Bridge: on type profiles with Bernoulli utilities
  (MWG's product setting) the statement also follows from MWG's `maskin_fullyImplements`
  (`proposition_187_2_mwg`); MWG's messages range over type profiles and utilities need not
  exist for O&R's weak orders on an arbitrary `C`, so the general case is proved directly.
* **Correction (inventory E3).** The proof says a deviation from `((≿, c, 0))ᵢ` that affects the
  outcome yields `c' ≺ⱼ c`; rule 1 only gives `c ≿ⱼ c'` (`claim_10_4_i`), and the strict
  version is false (`claim_10_4_i_printed_false`). The equilibrium claim is unaffected. The
  undefined `≿'` in the third case's deviation `(≿', b, m'')` may be any profile in `P`.
* **Own-relation announcements** (`claim_10_4_c`, p. 186). Lemma 185.2 fails if each player
  announces only his own preference relation: three players, three outcomes and a two-profile
  set `P` on which a monotonic rule with no veto power (so Nash-implementable, and also
  truthfully Nash-implementable with profile announcements) has no game form with own-relation
  announcements in which truth is a Nash equilibrium with outcome in `f(≿)`. (Solomon's example
  is not a counterexample: it is not Nash-implementable at all.)
* **Choice functions** (p. 189). If `|C| ≥ 3` and `P` is all profiles, no monotonic choice
  function has no veto power (`claim_10_4_k`; via MWG Proposition 21.E.1, the Muller-Satterthwaite
  theorem: monotonic (SPA, `claim_10_4_l`) and weakly Paretian imply dictatorial).
-/

namespace OR.Implementation

universe u v

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {ι : Type u} {C : Type v}

/-! ### Repullo's game form -/

/-- An action in Repullo's game form: a profile in `P`, an outcome and a nonnegative integer. -/
abbrev RepulloMsg (P : Set (PrefProfile ι C)) (C : Type v) : Type (max u v) := P × C × ℕ

open Classical in
/-- The outcome function of Repullo's game form (O&R, proof of Proposition 187.2, pp. 187-188).
Rule 1: if for some `j` every player other than `j` plays `x = (≿, c, m)` with `c ∈ f(≿)`, the
outcome is `cⱼ` if `c ≿ⱼ cⱼ` and `c` otherwise. Rule 2: otherwise, the outcome announced by a
player with the largest number (a fixed choice among ties). -/
noncomputable def repulloOutcome [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) (m : ι → RepulloMsg P C) : C :=
  if h : ∃ x : ι × RepulloMsg P C, x.2.2.1 ∈ f x.2.1.1 ∧ ∀ i, i ≠ x.1 → m i = x.2 then
    if h.choose.2.1.1 h.choose.1 h.choose.2.2.1 (m h.choose.1).2.1 then (m h.choose.1).2.1
    else h.choose.2.2.1
  else (m (Finset.univ.exists_max_image (fun k => (m k).2.2) Finset.univ_nonempty).choose).2.1

/-- Repullo's game form: actions `P × C × ℕ` for every player. -/
noncomputable def repulloForm [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) : StrategicGameForm (fun _ : ι => RepulloMsg P C) C :=
  ⟨repulloOutcome P f⟩

open Classical in
/-- Rule 1 of Repullo's game form, with `|N| ≥ 3`: if every player other than `j` plays
`x = (≿, c, m)` with `c ∈ f(≿)`, the outcome is `cⱼ` if `c ≿ⱼ cⱼ` and `c` otherwise. -/
theorem repullo_rule1 [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C} {m : ι → RepulloMsg P C} {j : ι}
    {x : RepulloMsg P C} (hx : x.2.1 ∈ f x.1.1) (h : ∀ i, i ≠ j → m i = x) :
    repulloOutcome P f m = if x.1.1 j x.2.1 (m j).2.1 then (m j).2.1 else x.2.1 := by
  have hex : ∃ y : ι × RepulloMsg P C, y.2.2.1 ∈ f y.2.1.1 ∧ ∀ i, i ≠ y.1 → m i = y.2 :=
    ⟨(j, x), hx, h⟩
  unfold repulloOutcome
  rw [dite_eq_left hex]
  obtain ⟨-, hy⟩ := hex.choose_spec
  generalize hex.choose = y at hy ⊢
  obtain ⟨j0, x0⟩ := y
  simp only at hy ⊢
  obtain ⟨k, hkj, hkj0⟩ := MWG.MechanismDesign.nash_exists_third h3 j j0
  have e : x0 = x := (hy k hkj0).symm.trans (h k hkj)
  subst e
  by_cases hj : j0 = j
  · rw [hj]
  · have h1 : m j = x0 := hy j (Ne.symm hj)
    have h2 : m j0 = x0 := h j0 hj
    rw [h1, h2, ite_self, ite_self]

/-- The outcome function of `repulloForm`. -/
theorem repulloForm_outcome [Fintype ι] [Nonempty ι] (P : Set (PrefProfile ι C))
    (f : ChoiceRule ι C) (m : ι → RepulloMsg P C) :
    (repulloForm P f).outcome m = repulloOutcome P f m :=
  rfl

/-- Rule 2 of Repullo's game form: when rule 1 does not apply, a player announcing a strictly
largest number obtains the outcome he announces. -/
theorem repullo_rule2 [Fintype ι] [Nonempty ι] {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C}
    {m : ι → RepulloMsg P C} {k : ι}
    (hno : ¬∃ x : ι × RepulloMsg P C, x.2.2.1 ∈ f x.2.1.1 ∧ ∀ i, i ≠ x.1 → m i = x.2)
    (hwin : ∀ i, i ≠ k → (m i).2.2 < (m k).2.2) : repulloOutcome P f m = (m k).2.1 := by
  unfold repulloOutcome
  rw [dite_eq_right hno]
  have hw := (Finset.univ.exists_max_image (fun i => (m i).2.2) Finset.univ_nonempty).choose_spec
  generalize (Finset.univ.exists_max_image (fun i => (m i).2.2) Finset.univ_nonempty).choose
    = w at hw ⊢
  by_cases hwk : w = k
  · rw [hwk]
  · exact absurd (hw.2 k (Finset.mem_univ k)) (not_le.2 (hwin w hwk))

open Classical in
/-- **Claim** (O&R, §10.4, pp. 187-188). Repullo's outcome function is well defined when
`|N| ≥ 3`: (i) if rule 1 applies with two descriptions `(j, (≿, c, m))` and `(j', (≿', c', m'))`,
the two prescribed outcomes coincide; (ii) since the numbers are nonnegative integers and `N`
is finite, a largest number exists; (iii) if all players play the same `(≿, c, m)` with
`c ∈ f(≿)` the outcome is `c`. -/
theorem claim_10_4_h [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C} (m : ι → RepulloMsg P C) :
    (∀ (j j' : ι) (x x' : RepulloMsg P C), x.2.1 ∈ f x.1.1 → (∀ i, i ≠ j → m i = x) →
      x'.2.1 ∈ f x'.1.1 → (∀ i, i ≠ j' → m i = x') →
      (if x.1.1 j x.2.1 (m j).2.1 then (m j).2.1 else x.2.1) =
        if x'.1.1 j' x'.2.1 (m j').2.1 then (m j').2.1 else x'.2.1) ∧
      (∃ k, ∀ i, (m i).2.2 ≤ (m k).2.2) ∧
      ∀ x : RepulloMsg P C, x.2.1 ∈ f x.1.1 → (∀ i, m i = x) → repulloOutcome P f m = x.2.1 := by
  refine ⟨fun j j' x x' hx h hx' h' => ?_, ?_, fun x hx h => ?_⟩
  · rw [← repullo_rule1 h3 hx h, ← repullo_rule1 h3 hx' h']
  · obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun i => (m i).2.2) Finset.univ_nonempty
    exact ⟨k, fun i => hk i (Finset.mem_univ i)⟩
  · obtain ⟨j⟩ := ‹Nonempty ι›
    rw [repullo_rule1 h3 hx (j := j) fun i _ => h i, h j, ite_self]

/-- In Repullo's game form, a player `k` such that the other players do not all play a common
`(≿, c, m)` with `c ∈ f(≿)` obtains any outcome `b` by announcing it with a number larger than
everybody else's (rule 2; uses `|N| ≥ 3`). -/
theorem repullo_win [Fintype ι] [Nonempty ι] [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C} {m : ι → RepulloMsg P C} {k : ι}
    (hno : ¬∃ x : RepulloMsg P C, x.2.1 ∈ f x.1.1 ∧ ∀ i, i ≠ k → m i = x) (q : P) (b : C) :
    repulloOutcome P f (update m k (q, b, ∑ i, (m i).2.2 + 1)) = b := by
  have hle : ∀ i, (m i).2.2 < ∑ i, (m i).2.2 + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun i => (m i).2.2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  have h := repullo_rule2 (P := P) (f := f) (m := update m k (q, b, ∑ i, (m i).2.2 + 1))
    (k := k) ?_ ?_
  · rw [h, update_self]
  · rintro ⟨⟨j', x'⟩, hx', hall⟩
    simp only at hx' hall
    by_cases hj : j' = k
    · subst hj
      exact hno ⟨x', hx', fun i hi => by rw [← hall i hi, update_of_ne hi]⟩
    · obtain ⟨h0, h0j, h0k⟩ := MWG.MechanismDesign.nash_exists_third h3 j' k
      have e1 := hall k (Ne.symm hj)
      have e2 := hall h0 h0j
      rw [update_self] at e1
      rw [update_of_ne h0k, ← e1] at e2
      have := hle h0
      rw [e2] at this
      exact lt_irrefl _ this
  · intro i hi
    rw [update_of_ne hi, update_self]
    exact hle i

/-- **Claim** (O&R, §10.4, p. 188, proof of Proposition 187.2), corrected (inventory E3). If
`c ∈ f(≿)`, the profile in which every player plays `(≿, c, 0)` is a Nash equilibrium of
`⟨G, ≿⟩` with outcome `c`: any deviation of a player `j` yields an outcome `c'` with
`c ≿ⱼ c'` (weakly; the book's strict `c' ≺ⱼ c` is false, `claim_10_4_i_printed_false`). -/
theorem claim_10_4_i [Fintype ι] [Nonempty ι] [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} (hP : ∀ p ∈ P, IsPrefProfile p) (f : ChoiceRule ι C)
    {p : PrefProfile ι C} (hp : p ∈ P) {c : C} (hc : c ∈ f p) :
    (fun _ => (⟨p, hp⟩, c, 0)) ∈ nashSet (repulloForm P f) p ∧
      (repulloForm P f).outcome (fun _ => (⟨p, hp⟩, c, 0)) = c ∧
      ∀ j (y : RepulloMsg P C),
        p j c ((repulloForm P f).outcome (update (fun _ => (⟨p, hp⟩, c, 0)) j y)) := by
  classical
  have hout : (repulloForm P f).outcome (fun _ => (⟨p, hp⟩, c, 0)) = c :=
    (claim_10_4_h h3 _).2.2 (⟨p, hp⟩, c, 0) hc fun _ => rfl
  have hdev : ∀ j (y : RepulloMsg P C),
      p j c ((repulloForm P f).outcome (update (fun _ => (⟨p, hp⟩, c, 0)) j y)) := by
    intro j y
    change p j c (repulloOutcome P f _)
    rw [repullo_rule1 h3 (x := (⟨p, hp⟩, c, 0)) (j := j) hc
      fun i hi => by rw [update_of_ne hi], update_self]
    split_ifs with hcy
    · exact hcy
    · exact (hP p hp j).refl c
  refine ⟨?_, hout, hdev⟩
  rw [mem_nashSet_iff_update]
  intro j y
  rw [hout]
  exact hdev j y

/-- **Claim** (O&R, §10.4, p. 188, proof of Proposition 187.2). If `|N| ≥ 3` and `f` is
monotonic with no veto power, every Nash equilibrium outcome of `⟨G, ≿⟩` (Repullo's game form)
lies in `f(≿)`. The three cases of the book: (1) all players play `(≿', c*, m)` with
`c* ∈ f(≿')`: if `c* ∉ f(≿)`, monotonicity gives `i`, `b` with `c* ≿'ᵢ b` and `b ≻ᵢ c*`, and
`i` obtains `b` by deviating to `(≿', b, 0)`; (2) all players except one, `j`, play such an
action: every `k ≠ j` obtains any outcome by announcing it with a larger number, so `c*` is a
favourite of all players except `j`; (3) otherwise every player can do so, and `c*` is a
favourite of everybody. In cases (2) and (3) no veto power gives `c* ∈ f(≿)`. -/
theorem claim_10_4_j [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} {f : ChoiceRule ι C}
    (hM : IsMonotonic P f) (hV : HasNoVetoPower P f) {p : PrefProfile ι C} (hp : p ∈ P)
    {a : ι → RepulloMsg P C} (ha : a ∈ nashSet (repulloForm P f) p) :
    (repulloForm P f).outcome a ∈ f p := by
  classical
  rw [mem_nashSet_iff_update] at ha
  change repulloOutcome P f a ∈ f p
  have key : ∀ k, (¬∃ x : RepulloMsg P C, x.2.1 ∈ f x.1.1 ∧ ∀ i, i ≠ k → a i = x) →
      ∀ y, p k (repulloOutcome P f a) y := by
    intro k hno y
    have h := ha k (⟨p, hp⟩, y, ∑ i, (a i).2.2 + 1)
    change p k (repulloOutcome P f a) (repulloOutcome P f _) at h
    rwa [repullo_win h3 hno] at h
  by_cases A : ∃ x : ι × RepulloMsg P C, x.2.2.1 ∈ f x.2.1.1 ∧ ∀ i, i ≠ x.1 → a i = x.2
  · obtain ⟨⟨j, x⟩, hx, hA⟩ := A
    simp only at hx hA
    by_cases hj : a j = x
    · -- Case 1: consensus on `x = (≿', c*, m)` with `c* ∈ f(≿')`.
      have hout : repulloOutcome P f a = x.2.1 := by
        rw [repullo_rule1 h3 hx hA, hj, ite_self]
      rw [hout]
      by_contra hcf
      obtain ⟨i, b, hib, hs⟩ := hM x.1.1 x.1.2 p hp x.2.1 hx hcf
      have h := ha i (x.1, b, 0)
      change p i (repulloOutcome P f a) (repulloOutcome P f _) at h
      rw [hout, repullo_rule1 h3 (j := i) (x := x) hx (fun k hk => by
        rw [update_of_ne hk]
        by_cases hkj : k = j
        · rw [hkj, hj]
        · exact hA k hkj), update_self] at h
      simp only [hib, ↓reduceIte] at h
      exact hs.2 h
    · -- Case 2: all players except `j` agree on `x`; `j` does not.
      refine hV p hp _ j fun k hkj => key k ?_
      rintro ⟨x', -, hx'⟩
      obtain ⟨h0, h0j, h0k⟩ := MWG.MechanismDesign.nash_exists_third h3 j k
      have e : x' = x := (hx' h0 h0k).symm.trans (hA h0 h0j)
      exact hj (e ▸ hx' j (Ne.symm hkj))
  · -- Case 3: rule 1 does not apply.
    obtain ⟨j⟩ := ‹Nonempty ι›
    refine hV p hp _ j fun k _ => key k ?_
    rintro ⟨x, hx, hx'⟩
    exact A ⟨(k, x), hx, hx'⟩

/-- **Proposition 187.2** (Maskin; O&R, pp. 187-188, Repullo's proof). If `G` is the set of
strategic game forms and `|N| ≥ 3`, every monotonic choice rule with no veto power is
Nash-implementable: Repullo's game form Nash-implements it. `P` is any set of profiles of weak
orders and `f` is set-valued. -/
theorem proposition_187_2 [Fintype ι] (h3 : 3 ≤ Fintype.card ι) (P : Set (PrefProfile ι C))
    (hP : ∀ p ∈ P, IsPrefProfile p) (f : ChoiceRule ι C) (hM : IsMonotonic P f)
    (hV : HasNoVetoPower P f) : IsNashImplementable.{u, v, max u v} P f := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine ⟨_, repulloForm P f, Set.mem_univ _, fun p hp => Set.ext fun c => ⟨?_, fun hc => ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    exact claim_10_4_j h3 hM hV hp ha
  · obtain ⟨h1, h2, -⟩ := claim_10_4_i h3 hP f hp hc
    exact ⟨_, h1, h2⟩

/-- Repullo's game form itself Nash-implements `f` (the form of Proposition 187.2 used in the
bridge and instances). -/
theorem repulloForm_implements [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {P : Set (PrefProfile ι C)} (hP : ∀ p ∈ P, IsPrefProfile p) {f : ChoiceRule ι C}
    (hM : IsMonotonic P f) (hV : HasNoVetoPower P f) :
    SImplements nash P (repulloForm P f) f := by
  classical
  intro p hp
  refine Set.ext fun c => ⟨?_, fun hc => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact claim_10_4_j h3 hM hV hp ha
  · obtain ⟨h1, h2, -⟩ := claim_10_4_i h3 hP f hp hc
    exact ⟨_, h1, h2⟩

/-- **Proposition 187.2** (O&R, p. 187), bridge to MWG: on the profiles induced by types and
Bernoulli utilities (MWG's product setting), a monotonic choice rule with no veto power is
Nash-implemented by MWG's Maskin mechanism, by MWG's `maskin_fullyImplements`
(Proposition 23.BB.3 for correspondences). -/
theorem proposition_187_2_mwg [Fintype ι] [Nonempty ι] (h3 : 3 ≤ Fintype.card ι)
    {Θ : ι → Type*} (u : (i : ι) → C → Θ i → ℝ) (f : ChoiceRule ι C)
    (hM : IsMonotonic (Set.range (typeProfile u)) f)
    (hV : HasNoVetoPower (Set.range (typeProfile u)) f) :
    SImplements nash (Set.range (typeProfile u))
      (MWG.MechanismDesign.maskinMech u fun θ => f (typeProfile u θ)) f := by
  classical
  exact (sImplements_nash_iff u _ f).2 (MWG.MechanismDesign.maskin_fullyImplements h3
    ((isMonotonic_range_iff u f).1 hM) ((hasNoVetoPower_range_iff u f).1 hV))

/-- With three players, outcomes `Bool` and every player indifferent, all outcomes are chosen. -/
def maskinIndiffP : Set (PrefProfile (Fin 3) Bool) := {indifferentProfile (Fin 3) Bool}

/-- **Claim** (O&R, §10.4, p. 188), as printed, is false: "any deviation ... that affects the
outcome has the property that the outcome is `c' ≺ⱼ c`". With three players, outcomes `Bool`,
everyone indifferent and `f(≿) = {true, false}` (monotonic, no veto power), from
`((≿, true, 0))ᵢ` player `0`'s deviation to `(≿, false, 0)` changes the outcome to `false`,
which is not strictly worse for him. -/
theorem claim_10_4_i_printed_false :
    IsMonotonic maskinIndiffP (fun _ => Set.univ) ∧
      HasNoVetoPower maskinIndiffP (fun _ => Set.univ) ∧
      ∃ (hp : indifferentProfile (Fin 3) Bool ∈ maskinIndiffP) (j : Fin 3)
        (y : RepulloMsg maskinIndiffP Bool),
        (repulloForm maskinIndiffP (fun _ => Set.univ)).outcome
            (update (fun _ => (⟨_, hp⟩, true, 0)) j y) ≠ true ∧
          ¬Strict (indifferentProfile (Fin 3) Bool j) true
            ((repulloForm maskinIndiffP (fun _ => Set.univ)).outcome
              (update (fun _ => (⟨_, hp⟩, true, 0)) j y)) := by
  have hp : indifferentProfile (Fin 3) Bool ∈ maskinIndiffP := Set.mem_singleton _
  refine ⟨fun _ _ _ _ _ _ hc' => absurd (Set.mem_univ _) hc',
    fun _ _ _ _ _ => Set.mem_univ _, hp, 0, (⟨_, hp⟩, false, 0), ?_, fun h => h.2 trivial⟩
  rw [repulloForm_outcome]
  rw [repullo_rule1 (by simp) (x := (⟨_, hp⟩, true, 0)) (j := 0) (Set.mem_univ _)
    fun i hi => by rw [update_of_ne hi], update_self]
  simp [indifferentProfile]

/-! ### Own-relation announcements (claim 10.4.c) -/

/-- The profile `θ` of `claim_10_4_c` over outcomes `a = 0`, `b = 1`, `d = 2`:
`d ≻₀ b ≻₀ a`, `a ≻₁ d ≻₁ b`, `a ≻₂ b ≻₂ d`. -/
def ownTheta : PrefProfile (Fin 3) (Fin 3) := rankProfile ![![0, 1, 2], ![2, 0, 1], ![2, 1, 0]]

/-- The profile `θ'` of `claim_10_4_c`: `b ≻'₀ d ≻'₀ a`, `d ≻'₁ a ≻'₁ b`, `a ≻'₂ b ≻'₂ d`
(player `2`'s relation is the same as in `θ`). -/
def ownTheta' : PrefProfile (Fin 3) (Fin 3) := rankProfile ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

/-- The set `P = {θ, θ'}`. -/
def ownP : Set (PrefProfile (Fin 3) (Fin 3)) := {ownTheta, ownTheta'}

/-- The rule `f(θ) = {a}`, `f(θ') = {b}` (distinguished by player `1`'s ranking of `a` and `d`). -/
def ownRule : ChoiceRule (Fin 3) (Fin 3) := fun p => {c | (c = 0 ∧ p 1 0 2) ∨ (c = 1 ∧ ¬p 1 0 2)}

/-- `f(θ) = {a}`. -/
theorem ownRule_theta : ownRule ownTheta = {0} := by
  ext c
  simp only [ownRule, ownTheta, rankProfile, MWG.SocialChoice.natPref, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  revert c
  decide

/-- `f(θ') = {b}`. -/
theorem ownRule_theta' : ownRule ownTheta' = {1} := by
  ext c
  simp only [ownRule, ownTheta', rankProfile, MWG.SocialChoice.natPref, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  revert c
  decide

/-- Every member of `ownP` is a preference profile. -/
theorem ownP_isPrefProfile : ∀ p ∈ ownP, IsPrefProfile p := by
  intro p hp
  rcases hp with rfl | hp
  · exact rankProfile_isPrefProfile _
  · rw [Set.mem_singleton_iff.1 hp]
    exact rankProfile_isPrefProfile _

/-- `ownRule` is monotonic on `ownP`. -/
theorem ownRule_monotonic : IsMonotonic ownP ownRule := by
  intro p hp p' hp' c hc hc'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact absurd hc hc'
  · obtain rfl := Set.mem_singleton_iff.1 hp'
    rw [ownRule_theta, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨1, 2, ?_⟩
    simp only [ownTheta, ownTheta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [ownRule_theta', Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨0, 2, ?_⟩
    simp only [ownTheta, ownTheta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hp'
    exact absurd hc hc'

/-- `ownRule` has no veto power on `ownP`. -/
theorem ownRule_noVeto : HasNoVetoPower ownP ownRule := by
  intro p hp
  rcases hp with rfl | hp
  · rw [ownRule_theta]
    simp only [ownTheta, rankProfile, MWG.SocialChoice.natPref, Set.mem_singleton_iff]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [ownRule_theta']
    simp only [ownTheta', rankProfile, MWG.SocialChoice.natPref, Set.mem_singleton_iff]
    decide

/-- **Claim** (O&R, §10.4, p. 186). In Lemma 185.2 it is essential that each player announce a
preference *profile*, not only his own preference relation (unlike Lemma 181.4(b)). With three
players, outcomes `{a, b, d}` and `P = {θ, θ'}` (player `2`'s relation the same in both), the
rule `f(θ) = {a}`, `f(θ') = {b}` is monotonic with no veto power, hence Nash-implementable
(Proposition 187.2) and truthfully Nash-implementable (Lemma 185.2), but no game form whose
actions are the preference relations on `C` has, for every `≿ ∈ P`, the own-relation profile
`(≿ᵢ)ᵢ` as a Nash equilibrium of `⟨G*, ≿⟩` with outcome in `f(≿)`: at the announcement
`(θ'₀, θ₁, θ₂)`, a deviation from `θ` by player `0` and from `θ'` by player `1`, the outcome
would have to be `a` (player `0`'s strict worst under `θ`) and `b` (player `1`'s strict worst
under `θ'`). -/
theorem claim_10_4_c :
    IsNashImplementable.{0, 0, 0} ownP ownRule ∧ IsTruthfullyNashImplementable ownP ownRule ∧
      ¬∃ G' : StrategicGameForm (fun _ : Fin 3 => PrefRel (Fin 3)) (Fin 3),
        ∀ p (hp : p ∈ ownP), reportProfile p (ownP_isPrefProfile p hp) ∈ nashSet G' p ∧
          G'.outcome (reportProfile p (ownP_isPrefProfile p hp)) ∈ ownRule p := by
  have hN : IsNashImplementable.{0, 0, 0} ownP ownRule :=
    proposition_187_2 (by simp) ownP ownP_isPrefProfile ownRule ownRule_monotonic ownRule_noVeto
  refine ⟨hN, lemma_185_2 ownP ownRule (fun p hp => ?_) hN, ?_⟩
  · rcases hp with rfl | hp
    · rw [ownRule_theta]
      exact Set.singleton_nonempty _
    · rw [Set.mem_singleton_iff.1 hp, ownRule_theta']
      exact Set.singleton_nonempty _
  · rintro ⟨G', hG'⟩
    have hT : ownTheta ∈ ownP := Set.mem_insert _ _
    have hT' : ownTheta' ∈ ownP := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    obtain ⟨hn, ho⟩ := hG' ownTheta hT
    obtain ⟨hn', ho'⟩ := hG' ownTheta' hT'
    rw [ownRule_theta, Set.mem_singleton_iff] at ho
    rw [ownRule_theta', Set.mem_singleton_iff] at ho'
    set r := reportProfile ownTheta (ownP_isPrefProfile _ hT)
    set r' := reportProfile ownTheta' (ownP_isPrefProfile _ hT')
    have hm : update r 0 (r' 0) = update r' 1 (r 1) := by
      funext k
      fin_cases k
      · rfl
      · rfl
      · simp only [Fin.reduceFinMk, Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true,
          update_of_ne]
        rfl
    have h0 := (mem_nashSet_iff_update G' ownTheta r).1 hn 0 (r' 0)
    have h1 := (mem_nashSet_iff_update G' ownTheta' r').1 hn' 1 (r 1)
    rw [ho] at h0
    rw [ho', ← hm] at h1
    revert h0 h1
    generalize G'.outcome (update r 0 (r' 0)) = z
    simp only [ownTheta, ownTheta', rankProfile, MWG.SocialChoice.natPref]
    revert z
    decide

/-- **Proposition 187.2** (O&R, p. 187), non-vacuity: the rule of `claim_10_4_c` is monotonic
with no veto power on a set of preference profiles with three players, and Repullo's game form
Nash-implements it. -/
theorem proposition_187_2_instance :
    (∀ p ∈ ownP, IsPrefProfile p) ∧ IsMonotonic ownP ownRule ∧ HasNoVetoPower ownP ownRule ∧
      SImplements nash ownP (repulloForm ownP ownRule) ownRule :=
  ⟨ownP_isPrefProfile, ownRule_monotonic, ownRule_noVeto,
    repulloForm_implements (by simp) ownP_isPrefProfile ownRule_monotonic ownRule_noVeto⟩

/-! ### Choice functions with no veto power (p. 189) -/

/-- **Claim** (O&R, §10.4, p. 189). A monotonic choice function on all profiles satisfies Muller
and Satterthwaite's strong positive association (MWG's monotonicity, Definition 21.E.4, on the
domain `𝓡^I` of all rational profiles): if the chosen outcome maintains its position from `≿`
to `≿'`, it is still chosen at `≿'`. Conversely such a choice function is monotonic. -/
theorem claim_10_4_l (f : ChoiceRule ι C) (φ : PrefProfile ι C → C)
    (hφ : ∀ p ∈ allProfiles ι C, f p = {φ p}) :
    IsMonotonic (allProfiles ι C) f ↔
      MWG.SocialChoice.Monotonic (MWG.SocialChoice.RationalProfiles ι C) φ := by
  have hR : ∀ p, p ∈ MWG.SocialChoice.RationalProfiles ι C ↔ p ∈ allProfiles ι C :=
    fun p => ⟨fun h i => isPreference_iff_rational.mpr (h i),
      fun h i => isPreference_iff_rational.mp (h i)⟩
  rw [claim_10_4_d (allProfiles ι C) (fun _ hp => hp)]
  constructor
  · intro h p hp p' hp' hmain
    have := h p ((hR p).1 hp) p' ((hR p').1 hp') (φ p) (by rw [hφ p ((hR p).1 hp)]; rfl)
      fun i b hb => hmain i b hb
    rw [hφ p' ((hR p').1 hp')] at this
    exact (Set.mem_singleton_iff.1 this).symm
  · intro h p hp p' hp' c hc hL
    rw [hφ p hp, Set.mem_singleton_iff] at hc
    subst hc
    rw [hφ p' hp', h p ((hR p).2 hp) p' ((hR p').2 hp') fun i b hb => hL i hb]
    rfl

/-- **Claim** (O&R, §10.4, p. 189; Muller and Satterthwaite). If `|C| ≥ 3` and `P` is the set of
all preference profiles, no monotonic choice function has no veto power (for any finite
nonempty set of players). Proof: such a function is monotonic in MWG's sense (`claim_10_4_l`)
and, by no veto power and monotonicity, weakly Paretian, so MWG Proposition 21.E.1 gives a
dictator `h`; at a profile where `h` ranks `y` strictly first and everybody else ranks `x ≠ y`
first, no veto power forces `x` while the dictator forces `y`. -/
theorem claim_10_4_k [Finite ι] [Nonempty ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (f : ChoiceRule ι C) (hf : IsChoiceFunction (allProfiles ι C) f)
    (hM : IsMonotonic (allProfiles ι C) f) : ¬HasNoVetoPower (allProfiles ι C) f := by
  classical
  intro hV
  obtain ⟨x0, y0, z0, hxy0, hxz0, hyz0⟩ := hC
  let φ : PrefProfile ι C → C := fun p => if h : ∃ c, f p = {c} then h.choose else x0
  have hφ : ∀ p ∈ allProfiles ι C, f p = {φ p} := by
    intro p hp
    have h := hf p hp
    simp only [φ, h, ↓reduceDIte]
    exact h.choose_spec
  have hR : ∀ p, p ∈ MWG.SocialChoice.RationalProfiles ι C → p ∈ allProfiles ι C :=
    fun p h i => isPreference_iff_rational.mpr (h i)
  have hMW := (claim_10_4_l f φ hφ).1 hM
  -- a profile where every player has `x` as a favourite gives `φ = x`
  have hTop : ∀ q ∈ allProfiles ι C, ∀ x, (∀ i y, q i x y) → φ q = x := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    intro q hq x hx
    have := hV q hq x j fun i _ => hx i
    rw [hφ q hq, Set.mem_singleton_iff] at this
    exact this.symm
  have hW : MWG.SocialChoice.WeaklyParetian (MWG.SocialChoice.RationalProfiles ι C) φ := by
    intro p hp x y hxy hy
    let q : PrefProfile ι C := fun _ => MWG.SocialChoice.natPref fun z =>
      if z = x then 2 else if z = y then 1 else 0
    have hq : q ∈ allProfiles ι C :=
      fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hne : x ≠ y := fun e => (hxy i0).2 (e ▸ (hxy i0).1)
    have h1 : φ q = x := hTop q hq x fun i z => by
      simp only [q, MWG.SocialChoice.natPref]
      split_ifs <;> omega
    have h2 : φ q = φ p := hMW p hp q (fun i => isPreference_iff_rational.mp (hq i)) ?_
    · exact hne (h1.symm.trans (h2.trans hy.symm))
    · intro i z hz
      rw [← hy] at hz ⊢
      have hzx : z ≠ x := fun e => (hxy i).2 (e ▸ hz)
      simp only [q, MWG.SocialChoice.natPref, hne.symm, hzx, ↓reduceIte]
      split_ifs <;> omega
  obtain ⟨h, hh⟩ := MWG.SocialChoice.proposition_21_E_1 ⟨x0, y0, z0, hxy0, hxz0, hyz0⟩
    (Or.inl rfl) hW hMW
  let q : PrefProfile ι C := fun i => MWG.SocialChoice.natPref fun z =>
    if i = h then (if z = y0 then 1 else 0) else (if z = x0 then 1 else 0)
  have hq : q ∈ allProfiles ι C :=
    fun _ => isPreference_iff_rational.mpr (MWG.SocialChoice.natPref_rational _)
  have hx : x0 ∈ f q := hV q hq x0 h fun i hi z => by
    simp only [q, MWG.SocialChoice.natPref, hi, ↓reduceIte]
    split_ifs <;> omega
  rw [hφ q hq, Set.mem_singleton_iff] at hx
  have hd := hh q (fun i => isPreference_iff_rational.mp (hq i)) y0
  rw [← hx] at hd
  simp only [q, MWG.SocialChoice.natPref, ↓reduceIte, hxy0] at hd
  omega

/-- **Claim** (O&R, §10.4, p. 189), non-vacuity: monotonic choice functions on all profiles
exist (a constant rule `≿ ↦ {c₀}`), it agrees with MWG monotonicity (`claim_10_4_l`), and, as
`claim_10_4_k` says, with three outcomes it has veto power. -/
theorem claim_10_4_k_instance [Finite ι] [Nonempty ι] (hC : ∃ a b c : C, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (c₀ : C) :
    IsChoiceFunction (allProfiles ι C) (fun _ => {c₀}) ∧
      IsMonotonic (allProfiles ι C) (fun _ => {c₀}) ∧
      MWG.SocialChoice.Monotonic (MWG.SocialChoice.RationalProfiles ι C) (fun _ => c₀) ∧
      ¬HasNoVetoPower (allProfiles ι C) (fun _ => {c₀}) := by
  have hf : IsChoiceFunction (allProfiles ι C) (fun _ => {c₀}) := fun _ _ => ⟨c₀, rfl⟩
  have hM : IsMonotonic (allProfiles ι C) (fun _ => {c₀}) :=
    fun _ _ _ _ _ hc hc' => absurd hc hc'
  exact ⟨hf, hM, (claim_10_4_l _ (fun _ => c₀) fun _ _ => rfl).1 hM, claim_10_4_k hC _ hf hM⟩

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Nash implementation: examples

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.4 "Nash Implementation",
end of §10.4, pp. 189-191: Example 189.1, Example 190.1, Exercise 191.1 and the claims
`claim_10_4_m`, `claim_10_4_n`, `claim_10_4_o`.

* **Example 189.1** (an object to be assigned to one of the players; outcome `k` = "player `k`
  gets the object"). (i) The Yes/No game form (`yesNoForm`: the lowest index saying Yes gets
  it, else the last player). If player `i` prefers to have the object (`WantsObject`) and every
  other player strictly prefers not to have it (`ShunsObject`), the only Nash equilibrium
  outcome is that `i` gets it (`example_189_1`), so the form Nash-implements the rule
  (`example_189_1_implements`, instance `yesNoProfile_mem`). The book assumes only that `i` is
  the single player who prefers to have it; that is not enough
  (`example_189_1_printed_false`: an indifferent player `0` saying Yes gets the object in an
  equilibrium). (ii) With two privileged players the Yes/No game has no equilibrium giving the
  object to player `2` (`claim_10_4_m`), so it does not implement the rule
  (`claim_10_4_m_not_implements`). The name-and-number game form (`nameNumberForm`, `|N| ≥ 3`;
  a fixed choice among ties for the largest number) Nash-implements it (`example_189_1_ii`):
  every profile in which all players name the same privileged player is an equilibrium
  (`example_189_1_ii_equilibrium`) and every equilibrium gives the object to a privileged player
  (`example_189_1_ii_outcome`). The book's "any other action profile is not an equilibrium" is
  false (`example_189_1_ii_printed_false`: three players, `0` and `2` name `0`, `1` names `2`).
* **Example 190.1** (Solomon's predicament with fines). Outcomes `(x, m₁, m₂)`
  (`FineOutcome`), payoffs `finePay`, profiles `fineProfile` (`P = {≿, ≿'}`, not a product
  set), the game form of Figure 190.1 (`fineForm`). The unique Nash equilibria are (Mine, Hers)
  under `≿` and (His, Mine) under `≿'` (`example_190_1_nash`), the rule is monotonic
  (`example_190_1_monotonic`, with the witnesses `claim_10_4_n`) and Nash-implemented
  (`example_190_1`), for every `ε > 0`: the book's "`ε` small enough" is unnecessary.
  Proposition 187.2 does not apply only because `|N| = 2` (`claim_10_4_o`: the rule has no veto
  power, vacuously).
* **Exercise 191.1** (`exercise_191_1`): a monotonic choice function on a two-profile set that
  no strategic game form (any action sets, any universe) Nash-implements; the proof uses the
  strict-worst outcomes of the two players.

Departures: in Example 189.1 the players' preferences over the other players' receipt of the
object are left open by the book; the hypotheses `WantsObject` and `ShunsObject` fix only the
comparisons used. Players `1, …, n` are `0, …, n` (`Fin (n + 1)`) in (i), and an arbitrary
finite set with `|N| ≥ 3` in (ii) (the book's `n − 1` consensus is ambiguous for `n = 2`).
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

/-! ### Example 189.1: assigning an object -/

/-- Player `j` prefers to have the object than not to have it: the outcome `j` ("the object
goes to `j`") is strictly better for `j` than every outcome `k ≠ j` (O&R, Example 189.1). -/
def WantsObject {ι : Type u} (p : PrefProfile ι ι) (j : ι) : Prop :=
  ∀ k, k ≠ j → Strict (p j) j k

/-- Player `j` strictly prefers not to have the object: every outcome `k ≠ j` is strictly better
for `j` than `j` itself. -/
def ShunsObject {ι : Type u} (p : PrefProfile ι ι) (j : ι) : Prop :=
  ∀ k, k ≠ j → Strict (p j) k j

/-- The outcome of the Yes/No game form of Example 189.1 (players `0, …, n`; `true` = Yes): the
object goes to the player with the lowest index who announces Yes, and to the last player if
nobody does. -/
def yesNoOutcome {n : ℕ} (a : Fin (n + 1) → Bool) : Fin (n + 1) :=
  if h : (Finset.univ.filter fun j => a j = true).Nonempty then
    (Finset.univ.filter fun j => a j = true).min' h
  else Fin.last n

/-- The Yes/No game form of Example 189.1 (O&R, p. 189). -/
def yesNoForm (n : ℕ) : StrategicGameForm (fun _ : Fin (n + 1) => Bool) (Fin (n + 1)) :=
  ⟨yesNoOutcome⟩

/-- The outcome function of the Yes/No game form. -/
theorem yesNoForm_outcome (n : ℕ) : (yesNoForm n).outcome = yesNoOutcome := rfl

/-- If `k` says Yes and every player below `k` says No, the object goes to `k`. -/
theorem yesNoOutcome_eq {n : ℕ} (a : Fin (n + 1) → Bool) (k : Fin (n + 1)) (hk : a k = true)
    (hlt : ∀ j, j < k → a j = false) : yesNoOutcome a = k := by
  have hne : (Finset.univ.filter fun j => a j = true).Nonempty := ⟨k, by simp [hk]⟩
  simp only [yesNoOutcome, hne, ↓reduceDIte]
  apply le_antisymm (Finset.min'_le _ _ (by simp [hk]))
  by_contra hlt'
  have hm := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rw [hlt _ (lt_of_not_ge hlt')] at hm
  exact Bool.false_ne_true hm

/-- If everybody says No, the object goes to the last player. -/
theorem yesNoOutcome_all_false {n : ℕ} (a : Fin (n + 1) → Bool) (h : ∀ j, a j = false) :
    yesNoOutcome a = Fin.last n := by
  have hne : ¬(Finset.univ.filter fun j => a j = true).Nonempty := by
    rintro ⟨j, hj⟩
    simp [h j] at hj
  simp only [yesNoOutcome, hne, ↓reduceDIte]

/-- Every player below the recipient says No, and the recipient says Yes or is the last
player. -/
theorem yesNoOutcome_spec {n : ℕ} (a : Fin (n + 1) → Bool) :
    (∀ j, j < yesNoOutcome a → a j = false) ∧
      (a (yesNoOutcome a) = true ∨ yesNoOutcome a = Fin.last n) := by
  by_cases hne : (Finset.univ.filter fun j => a j = true).Nonempty
  · have hm := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    simp only [yesNoOutcome, hne, ↓reduceDIte]
    refine ⟨fun j hj => ?_, Or.inl hm⟩
    by_contra hj'
    have hjm : j ∈ Finset.univ.filter fun j => a j = true := by
      simpa using hj'
    exact absurd (Finset.min'_le _ _ hjm) (not_le.2 hj)
  · have hall : ∀ j, a j = false := by
      intro j
      by_contra hj
      exact hne ⟨j, by simpa using hj⟩
    exact ⟨fun j _ => hall j, Or.inr (yesNoOutcome_all_false a hall)⟩

/-- If `k` says Yes, the recipient has index at most `k`. -/
theorem yesNoOutcome_le {n : ℕ} (a : Fin (n + 1) → Bool) (k : Fin (n + 1)) (hk : a k = true) :
    yesNoOutcome a ≤ k := by
  by_contra h
  rw [(yesNoOutcome_spec a).1 k (lt_of_not_ge h)] at hk
  exact Bool.false_ne_true hk

/-- **Example 189.1 (i)** (O&R, p. 189), corrected. In the Yes/No game form, if player `i`
prefers to have the object than not and every other player strictly prefers not to have it,
the only Nash equilibrium outcome is that `i` gets the object. (The book assumes only that `i`
is the single player who prefers to have the object; that is not enough:
`example_189_1_printed_false`.) -/
theorem example_189_1 {n : ℕ} (p : PrefProfile (Fin (n + 1)) (Fin (n + 1)))
    (hp : IsPrefProfile p) (i : Fin (n + 1)) (hi : WantsObject p i)
    (hs : ∀ j, j ≠ i → ShunsObject p j) :
    (yesNoForm n).outcome '' nashSet (yesNoForm n) p = {i} := by
  ext o
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_nashSet_iff_update] at ha
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- the recipient is below `i`: he says Yes and prefers to say No
      set k := yesNoOutcome a with hk
      have hkl : k ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i))
      have hak : a k = true := ((yesNoOutcome_spec a).2.resolve_right hkl)
      have hdev := ha k false
      set k' := yesNoOutcome (update a k false) with hk'
      have hkk : k' ≠ k := by
        intro he
        rcases (yesNoOutcome_spec (update a k false)).2 with h | h
        · rw [← hk', he, update_self] at h
          exact Bool.false_ne_true h
        · rw [← hk', he] at h
          exact hkl h
      exact (hs k hne k' hkk).2 hdev
    · -- the recipient is above `i`: `i` says No and prefers to say Yes
      have hai : a i = false := (yesNoOutcome_spec a).1 i hlt
      have hdev := ha i true
      have e : yesNoOutcome (update a i true) = i := by
        refine yesNoOutcome_eq _ _ (update_self _ _ _) fun j hj => ?_
        rw [update_of_ne (ne_of_lt hj)]
        exact (yesNoOutcome_spec a).1 j (lt_trans hj hlt)
      change p i (yesNoOutcome a) (yesNoOutcome (update a i true)) at hdev
      rw [e] at hdev
      exact (hi _ (Ne.symm (ne_of_lt hlt))).2 hdev
  · intro ho
    rw [ho]
    refine ⟨fun j => decide (j = i), ?_, ?_⟩
    · rw [mem_nashSet_iff_update]
      intro j x
      have e0 : yesNoOutcome (fun j => decide (j = i)) = i :=
        yesNoOutcome_eq _ _ (by simp) fun j hj => by simp [ne_of_lt hj]
      change p j (yesNoOutcome _) (yesNoOutcome _)
      rw [e0]
      set o := yesNoOutcome (update (fun j => decide (j = i)) j x) with ho
      by_cases hoi : o = i
      · rw [hoi]
        exact (hp j).refl i
      by_cases hji : j = i
      · subst hji
        exact (hi o hoi).1
      · -- the deviation of `j ≠ i` can only give the object to `j`
        have hle : o ≤ i := yesNoOutcome_le _ _ (by simp [update_of_ne (Ne.symm hji)])
        have hol : o < i := lt_of_le_of_ne hle hoi
        have hoj : o = j := by
          rcases (yesNoOutcome_spec (update (fun j => decide (j = i)) j x)).2 with h | h
          · by_contra hoj
            rw [← ho, update_of_ne hoj] at h
            simp only [decide_eq_true_eq] at h
            exact hoi h
          · rw [← ho] at h
            exact absurd (h ▸ Fin.le_last i) (not_le.2 hol)
        rw [hoj]
        exact (hs j hji i (Ne.symm hji)).1
    · exact yesNoOutcome_eq _ _ (by simp) fun j hj => by simp [ne_of_lt hj]

/-- The profile of `example_189_1_printed_false` (two players, outcome `k` = the object goes to
`k`): player `0` is indifferent between all outcomes, player `1` prefers to have the object. -/
def yesNoIndiff : PrefProfile (Fin 2) (Fin 2) := rankProfile ![![0, 0], ![0, 1]]

/-- **Example 189.1 (i)** (O&R, p. 189), as printed, is false. "If player `i` is the one who
prefers to have the object than not to have it then the only equilibrium outcome is that `i`
gets the object": with two players, player `1` the only one who prefers to have the object and
player `0` indifferent between all outcomes, the profile (Yes, No) is a Nash equilibrium of the
Yes/No game in which player `0` gets the object. -/
theorem example_189_1_printed_false :
    IsPrefProfile yesNoIndiff ∧ WantsObject yesNoIndiff 1 ∧
      (∀ j, WantsObject yesNoIndiff j → j = 1) ∧
      (yesNoForm 1).outcome '' nashSet (yesNoForm 1) yesNoIndiff ≠ {1} := by
  refine ⟨rankProfile_isPrefProfile _, ?_, ?_, ?_⟩
  · simp only [WantsObject, yesNoIndiff, rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · simp only [WantsObject, yesNoIndiff, rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · intro h
    have e0 : yesNoOutcome ![true, false] = 0 :=
      yesNoOutcome_eq _ _ rfl fun j hj => absurd hj (Fin.not_lt_zero j)
    have h0 : (0 : Fin 2) ∈ (yesNoForm 1).outcome '' nashSet (yesNoForm 1) yesNoIndiff := by
      refine ⟨![true, false], ?_, e0⟩
      rw [mem_nashSet_iff_update, yesNoForm_outcome]
      intro j x
      fin_cases j
      · have hind : ∀ y z : Fin 2, yesNoIndiff 0 z y := by
          simp only [yesNoIndiff, rankProfile, MWG.SocialChoice.natPref]
          decide
        exact hind _ _
      · have e1 : yesNoOutcome (update ![true, false] (1 : Fin 2) x) = 0 :=
          yesNoOutcome_eq _ _ rfl fun j hj => absurd hj (Fin.not_lt_zero j)
        simp only [Fin.mk_one, Fin.isValue]
        rw [e0, e1]
        exact (rankProfile_isPrefProfile _ 1).refl 0
    rw [h] at h0
    exact absurd h0 (by decide)

/-- The set of profiles of Example 189.1 (i), corrected: one player prefers to have the object
and every other player strictly prefers not to have it. -/
def yesNoP (n : ℕ) : Set (PrefProfile (Fin (n + 1)) (Fin (n + 1))) :=
  {p | IsPrefProfile p ∧ ∃ i, WantsObject p i ∧ ∀ j, j ≠ i → ShunsObject p j}

/-- The choice rule of Example 189.1: the object goes to a player who prefers to have it. -/
def wantsRule {ι : Type u} : ChoiceRule ι ι := fun p => {i | WantsObject p i}

/-- If `i` prefers to have the object and everybody else prefers not to, the rule gives the
object to `i`. -/
theorem wantsRule_eq {ι : Type u} {p : PrefProfile ι ι} {i : ι} (hi : WantsObject p i)
    (hs : ∀ j, j ≠ i → ShunsObject p j) : wantsRule p = {i} := by
  ext j
  simp only [wantsRule, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hj
    by_contra hji
    exact (hs j hji i (Ne.symm hji)).2 (hj i (Ne.symm hji)).1
  · rintro rfl
    exact hi

/-- **Example 189.1 (i)** (O&R, p. 189), corrected: the Yes/No game form Nash-implements the
rule assigning the object to the player who prefers to have it, on the profiles in which every
other player strictly prefers not to have it. -/
theorem example_189_1_implements (n : ℕ) :
    SImplements nash (yesNoP n) (yesNoForm n) wantsRule := by
  rintro p ⟨hp, i, hi, hs⟩
  rw [wantsRule_eq hi hs]
  exact example_189_1 p hp i hi hs

/-- A profile of `yesNoP`: player `i` prefers to have the object, every other player prefers
that someone else has it, and is indifferent about who. -/
def yesNoProfile {n : ℕ} (i : Fin (n + 1)) : PrefProfile (Fin (n + 1)) (Fin (n + 1)) :=
  rankProfile fun j x => if j = i then (if x = i then 1 else 0) else (if x = j then 0 else 1)

/-- The hypotheses of `example_189_1` have an instance for every `n` and every `i`. -/
theorem yesNoProfile_mem {n : ℕ} (i : Fin (n + 1)) : yesNoProfile i ∈ yesNoP n := by
  refine ⟨rankProfile_isPrefProfile _, i, fun k hk => ?_, fun j hj k hk => ?_⟩
  · simp [yesNoProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  · simp [yesNoProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hj, hk]

/-- **Claim** (O&R, §10.4, p. 189, Example 189.1 (ii)). If players `1` and `2` (here `0` and
`1`) both prefer to have the object, the Yes/No game has no Nash equilibrium in which player `2`
gets it: player `1` says No there and would rather say Yes. (Only `0`'s preference is used.) -/
theorem claim_10_4_m {n : ℕ} (p : PrefProfile (Fin (n + 2)) (Fin (n + 2)))
    (h0 : WantsObject p 0) :
    ¬∃ a ∈ nashSet (yesNoForm (n + 1)) p, (yesNoForm (n + 1)).outcome a = 1 := by
  rintro ⟨a, ha, h1⟩
  change yesNoOutcome a = 1 at h1
  have hdev := (mem_nashSet_iff_update _ _ _).1 ha 0 true
  change p 0 (yesNoOutcome a) (yesNoOutcome (update a 0 true)) at hdev
  rw [h1, yesNoOutcome_eq _ 0 (update_self _ _ _)
    fun j hj => absurd hj (Fin.not_lt_zero j)] at hdev
  exact (h0 1 Fin.zero_lt_one.ne').2 hdev

/-- Every player except possibly `k` names `i` (the first component of an action `(name,
number)`). -/
def NamedByAllBut {ι : Type u} (a : ι → ι × ℕ) (i k : ι) : Prop :=
  ∀ l, l ≠ k → (a l).1 = i

open Classical in
/-- The outcome of the name-and-number game form of Example 189.1 (ii) (O&R, pp. 189-190).
If `|N| − 1` players name the same player `i`, the object goes to the player `i` names (to `i`
unless `i` is the odd player out and names `j ≠ i`, in which case `j` gets it); otherwise it
goes to a player who names the largest number (a fixed choice among ties). -/
noncomputable def nameNumberOutcome {ι : Type u} [Fintype ι] [Nonempty ι] (a : ι → ι × ℕ) : ι :=
  if h : ∃ i k, NamedByAllBut a i k then (a h.choose).1
  else (Finset.univ.exists_max_image (fun k => (a k).2) Finset.univ_nonempty).choose

/-- The name-and-number game form of Example 189.1 (ii): every player announces a player and a
number. -/
noncomputable def nameNumberForm (ι : Type u) [Fintype ι] [Nonempty ι] :
    StrategicGameForm (fun _ : ι => ι × ℕ) ι :=
  ⟨nameNumberOutcome⟩

/-- The outcome function of the name-and-number game form. -/
theorem nameNumberForm_outcome (ι : Type u) [Fintype ι] [Nonempty ι] :
    (nameNumberForm ι).outcome = nameNumberOutcome := rfl

/-- With `|N| ≥ 3` two groups of `|N| − 1` players overlap, so the commonly named player is
unique. -/
theorem namedByAllBut_unique {ι : Type u} [Fintype ι] (h3 : 3 ≤ Fintype.card ι)
    {a : ι → ι × ℕ} {i i' k k' : ι} (h : NamedByAllBut a i k) (h' : NamedByAllBut a i' k') :
    i = i' := by
  obtain ⟨l, hlk, hlk'⟩ := MWG.MechanismDesign.nash_exists_third h3 k k'
  exact (h l hlk).symm.trans (h' l hlk')

/-- If all players except possibly `k` name `i`, the object goes to the player named by `i`. -/
theorem nameNumberOutcome_consensus {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) {a : ι → ι × ℕ} {i k : ι} (hik : NamedByAllBut a i k) :
    nameNumberOutcome a = (a i).1 := by
  have hex : ∃ i k, NamedByAllBut a i k := ⟨i, k, hik⟩
  unfold nameNumberOutcome
  rw [dite_eq_left hex]
  obtain ⟨k0, hk0⟩ := hex.choose_spec
  rw [namedByAllBut_unique h3 hk0 hik]

/-- Without such a group, a player whose number is strictly the largest gets the object. -/
theorem nameNumberOutcome_number {ι : Type u} [Fintype ι] [Nonempty ι] {a : ι → ι × ℕ}
    (hno : ¬∃ i k, NamedByAllBut a i k) {j : ι} (hj : ∀ l, l ≠ j → (a l).2 < (a j).2) :
    nameNumberOutcome a = j := by
  unfold nameNumberOutcome
  rw [dite_eq_right hno]
  obtain ⟨-, hmax⟩ :=
    (Finset.univ.exists_max_image (fun k => (a k).2) Finset.univ_nonempty).choose_spec
  by_contra hne
  have h1 := hj _ hne
  have h2 := hmax j (Finset.mem_univ j)
  omega

/-- **Example 189.1 (ii)** (O&R, p. 190), first claim: with `|N| ≥ 3`, any action profile in
which all players name the same player `q` who prefers to have the object is a Nash equilibrium
of the name-and-number game, and `q` gets the object. -/
theorem example_189_1_ii_equilibrium {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) (p : PrefProfile ι ι) (hp : IsPrefProfile p) {q : ι}
    (hq : WantsObject p q) (a : ι → ι × ℕ) (ha : ∀ l, (a l).1 = q) :
    a ∈ nashSet (nameNumberForm ι) p ∧ (nameNumberForm ι).outcome a = q := by
  classical
  have hout : nameNumberOutcome a = q :=
    (nameNumberOutcome_consensus h3 (i := q) (k := q) fun l _ => ha l).trans (ha q)
  refine ⟨?_, hout⟩
  rw [mem_nashSet_iff_update, nameNumberForm_outcome]
  intro j x
  rw [hout, nameNumberOutcome_consensus h3 (i := q) (k := j)
    (fun l hl => by rw [update_of_ne hl]; exact ha l)]
  by_cases hjq : j = q
  · subst hjq
    rw [update_self]
    by_cases hx : x.1 = j
    · rw [hx]
      exact (hp j).refl j
    · exact (hq x.1 hx).1
  · rw [update_of_ne (Ne.symm hjq), ha q]
    exact (hp j).refl q

/-- In a Nash equilibrium of the name-and-number game in which a player `q` who prefers to have
the object does not get it, all players other than `q` name the same player `i ≠ q`: otherwise
`q` could get the object by naming himself with a number larger than everybody else's. -/
theorem nameNumber_grab {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) {p : PrefProfile ι ι} {q : ι} (hq : WantsObject p q)
    {a : ι → ι × ℕ} (ha : a ∈ nashSet (nameNumberForm ι) p) (hne : nameNumberOutcome a ≠ q) :
    ∃ i, i ≠ q ∧ NamedByAllBut a i q := by
  classical
  rw [mem_nashSet_iff_update, nameNumberForm_outcome] at ha
  have hdev := ha q (q, ∑ l, (a l).2 + 1)
  have key : nameNumberOutcome (update a q (q, ∑ l, (a l).2 + 1)) ≠ q := by
    intro h
    rw [h] at hdev
    exact (hq _ hne).2 hdev
  by_cases hc : ∃ i k, NamedByAllBut (update a q (q, ∑ l, (a l).2 + 1)) i k
  · obtain ⟨i, k, hik⟩ := hc
    have ho := nameNumberOutcome_consensus h3 hik
    by_cases hiq : i = q
    · subst hiq
      rw [update_self] at ho
      exact absurd ho key
    · have hkq : k = q := by
        by_contra hkq
        have := hik q (Ne.symm hkq)
        rw [update_self] at this
        exact hiq this.symm
      subst hkq
      refine ⟨i, hiq, fun l hl => ?_⟩
      have := hik l hl
      rwa [update_of_ne hl] at this
  · refine absurd (nameNumberOutcome_number hc fun l hl => ?_) key
    rw [update_of_ne hl, update_self]
    have := Finset.single_le_sum (f := fun l => (a l).2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
    exact Nat.lt_succ_of_le this

/-- **Example 189.1 (ii)** (O&R, p. 190), the surviving part of the second claim: with
`|N| ≥ 3`, if `q₁ ≠ q₂` prefer to have the object and every other player strictly prefers not to
have it, in every Nash equilibrium of the name-and-number game `q₁` or `q₂` gets the object. -/
theorem example_189_1_ii_outcome {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) {p : PrefProfile ι ι} {q₁ q₂ : ι} (hq : q₁ ≠ q₂)
    (h1 : WantsObject p q₁) (h2 : WantsObject p q₂)
    (hs : ∀ k, k ≠ q₁ → k ≠ q₂ → ShunsObject p k) {a : ι → ι × ℕ}
    (ha : a ∈ nashSet (nameNumberForm ι) p) :
    (nameNumberForm ι).outcome a = q₁ ∨ (nameNumberForm ι).outcome a = q₂ := by
  classical
  rw [nameNumberForm_outcome]
  by_contra hno
  obtain ⟨hn1, hn2⟩ := not_or.1 hno
  obtain ⟨i, hi1, hA⟩ := nameNumber_grab h3 h1 ha hn1
  obtain ⟨i', hi2, hB⟩ := nameNumber_grab h3 h2 ha hn2
  obtain rfl := namedByAllBut_unique h3 hA hB
  have hall : ∀ l, (a l).1 = i := by
    intro l
    by_cases hl : l = q₁
    · exact hB l (by rw [hl]; exact hq)
    · exact hA l hl
  have hout : nameNumberOutcome a = i :=
    (nameNumberOutcome_consensus h3 (i := i) (k := i) fun l _ => hall l).trans (hall i)
  rw [mem_nashSet_iff_update, nameNumberForm_outcome] at ha
  have hdev := ha i (q₁, 0)
  rw [hout, nameNumberOutcome_consensus h3 (i := i) (k := i)
    (fun l hl => by rw [update_of_ne hl]; exact hall l), update_self] at hdev
  exact (hs i hi1 hi2 q₁ (Ne.symm hi1)).2 hdev

/-- The set of profiles of Example 189.1 (ii): two players prefer to have the object and every
other player strictly prefers not to have it. -/
def privP (ι : Type u) : Set (PrefProfile ι ι) :=
  {p | IsPrefProfile p ∧ ∃ q₁ q₂, q₁ ≠ q₂ ∧ WantsObject p q₁ ∧ WantsObject p q₂ ∧
    ∀ k, k ≠ q₁ → k ≠ q₂ → ShunsObject p k}

/-- **Example 189.1 (ii)** (O&R, p. 190). With `|N| ≥ 3`, the name-and-number game form
Nash-implements the rule assigning the object to one of the two players who prefer to have it:
the Nash equilibrium outcomes are exactly "`q₁` gets it" and "`q₂` gets it". -/
theorem example_189_1_ii {ι : Type u} [Fintype ι] [Nonempty ι]
    (h3 : 3 ≤ Fintype.card ι) : SImplements nash (privP ι) (nameNumberForm ι) wantsRule := by
  classical
  rintro p ⟨hp, q₁, q₂, hq, h1, h2, hs⟩
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases example_189_1_ii_outcome h3 hq h1 h2 hs ha with h | h
    · rw [h]
      exact h1
    · rw [h]
      exact h2
  · intro hc
    obtain ⟨hn, ho⟩ := example_189_1_ii_equilibrium h3 p hp hc (fun _ => (c, 0)) fun _ => rfl
    exact ⟨_, hn, ho⟩

/-- The profile of `example_189_1_ii_printed_false`: players `0` and `1` prefer to have the
object, player `2` prefers not to have it and is indifferent about who gets it. -/
def privEx : PrefProfile (Fin 3) (Fin 3) := rankProfile ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]

/-- The action profile of `example_189_1_ii_printed_false`: players `0` and `2` name `0`,
player `1` names `2`. -/
def privExAction : Fin 3 → Fin 3 × ℕ := ![(0, 0), (2, 0), (0, 0)]

/-- `privEx` is a profile of Example 189.1 (ii), with privileged players `0` and `1`. -/
theorem privEx_mem : privEx ∈ privP (Fin 3) := by
  refine ⟨rankProfile_isPrefProfile _, 0, 1, by decide, ?_, ?_, ?_⟩ <;>
  · simp only [WantsObject, ShunsObject, privEx, rankProfile, MWG.SocialChoice.natPref, Strict]
    decide

/-- **Example 189.1 (ii)** (O&R, p. 190), as printed, is false: "Any other action profile is
not an equilibrium". With three players, privileged players `0` and `1`, and player `2`
preferring not to have the object (indifferent about who gets it), the profile in which `0` and
`2` name `0` and `1` names `2` is a Nash equilibrium of the name-and-number game (`0` gets the
object; `1` cannot break the consensus of `0` and `2`), although not all players name the same
privileged player. -/
theorem example_189_1_ii_printed_false :
    ¬∀ p ∈ privP (Fin 3), ∀ a ∈ nashSet (nameNumberForm (Fin 3)) p,
      ∃ q, WantsObject p q ∧ ∀ l, (a l).1 = q := by
  have h3 : 3 ≤ Fintype.card (Fin 3) := by simp
  have hout : nameNumberOutcome privExAction = 0 :=
    nameNumberOutcome_consensus h3 (i := 0) (k := 1)
      (by unfold NamedByAllBut privExAction; decide)
  have hNE : privExAction ∈ nashSet (nameNumberForm (Fin 3)) privEx := by
    rw [mem_nashSet_iff_update, nameNumberForm_outcome, hout]
    have htop : ∀ j : Fin 3, j ≠ 1 → ∀ y, privEx j 0 y := by
      simp only [privEx, rankProfile, MWG.SocialChoice.natPref]
      decide
    intro j x
    by_cases hj : j = 1
    · subst hj
      rw [nameNumberOutcome_consensus h3 (i := 0) (k := 1)
        (fun l hl => by rw [update_of_ne hl]; revert l; decide)]
      exact (rankProfile_isPrefProfile _ 1).refl 0
    · exact htop j hj _
  intro h
  obtain ⟨q, -, hq⟩ := h privEx privEx_mem privExAction hNE
  have e0 := hq 0
  have e1 := hq 1
  rw [← e0] at e1
  exact absurd e1 (by decide)

/-- A profile of `privP`: `q₁` and `q₂` prefer to have the object, every other player prefers
that someone else has it, and is indifferent about who. -/
def privProfile {ι : Type u} [DecidableEq ι] (q₁ q₂ : ι) : PrefProfile ι ι :=
  rankProfile fun j x =>
    if j = q₁ ∨ j = q₂ then (if x = j then 1 else 0) else (if x = j then 0 else 1)

/-- `privProfile q₁ q₂` belongs to `privP` when `q₁ ≠ q₂`. -/
theorem privProfile_mem {ι : Type u} [DecidableEq ι] {q₁ q₂ : ι} (hq : q₁ ≠ q₂) :
    privProfile q₁ q₂ ∈ privP ι := by
  refine ⟨rankProfile_isPrefProfile _, q₁, q₂, hq, fun k hk => ?_, fun k hk => ?_,
    fun j hj1 hj2 k hk => ?_⟩
  · simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  · simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  · simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hj1, hj2, hk]

/-- **Claim** (O&R, §10.4, p. 189, Example 189.1 (ii)): "the game form just described does not
work". On the profiles of Example 189.1 (ii) (here with at least two players) the Yes/No game
form does not Nash-implement the rule: at a profile in which `0` and `1` are the privileged
players, giving the object to `1` is chosen but is not an equilibrium outcome
(`claim_10_4_m`). -/
theorem claim_10_4_m_not_implements (n : ℕ) :
    ¬SImplements nash (privP (Fin (n + 2))) (yesNoForm (n + 1)) wantsRule := by
  intro h
  have hmem := privProfile_mem (ι := Fin (n + 2)) (q₁ := 0) (q₂ := 1) Fin.zero_lt_one.ne
  obtain ⟨-, q₁, q₂, -, -, -, -⟩ := hmem
  have h1 : (1 : Fin (n + 2)) ∈ wantsRule (privProfile (0 : Fin (n + 2)) 1) := by
    intro k hk
    simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]
  rw [← h _ (privProfile_mem Fin.zero_lt_one.ne)] at h1
  obtain ⟨a, ha, h1⟩ := h1
  refine claim_10_4_m _ (fun k hk => ?_) ⟨a, ha, h1⟩
  simp [privProfile, rankProfile, MWG.SocialChoice.natPref, Strict, hk]

/-! ### Example 190.1: Solomon's predicament with fines -/

/-- Outcomes `(x, m₁, m₂)` of Example 190.1: `x = 0` (nobody gets the object) or `x ∈ {1, 2}`
(player `x` gets it), and fines `m₁`, `m₂`. -/
abbrev FineOutcome : Type := Fin 3 × ℝ × ℝ

/-- Payoffs of Example 190.1 (O&R, p. 190); O&R's players `1`, `2` are `0`, `1` here, and
player `i` receives the object at `x = i + 1`. If `owner` is the legitimate owner, player `i`'s
payoff is `v_H − mᵢ` if he is the owner and gets the object, `v_L − mᵢ` if he is not the owner
and gets it, and `−mᵢ` if he does not get it. -/
def finePay (vH vL : ℝ) (i : Fin 2) (c : FineOutcome) (owner : Fin 2) : ℝ :=
  (if c.1 = i.succ then (if i = owner then vH else vL) else 0) - (if i = 0 then c.2.1 else c.2.2)

/-- The preference profile of Example 190.1 in which `owner` is the legitimate owner (`≿` for
`owner = 0`, `≿'` for `owner = 1`), represented by `finePay`. -/
def fineProfile (vH vL : ℝ) (owner : Fin 2) : PrefProfile (Fin 2) FineOutcome :=
  typeProfile (Θ := fun _ => Fin 2) (fun i c o => finePay vH vL i c o) fun _ => owner

/-- Figure 190.1 (O&R, p. 190): rows are player `1`'s actions Mine, His, Mine+ (`0`, `1`, `2`),
columns player `2`'s actions Mine, Hers, Mine+. -/
def fineTable (ε M : ℝ) : Fin 3 → Fin 3 → FineOutcome :=
  ![![(0, ε, ε), (1, 0, 0), (2, ε, M)],
    ![(2, 0, 0), (0, ε, ε), (0, 0, 0)],
    ![(1, M, ε), (0, 0, 0), (0, 2 * ε, 2 * ε)]]

/-- The game form of Figure 190.1 with `M = (v_H + v_L)/2`. -/
noncomputable def fineForm (vH vL ε : ℝ) : StrategicGameForm (fun _ : Fin 2 => Fin 3) FineOutcome :=
  ⟨fun a => fineTable ε ((vH + vL) / 2) (a 0) (a 1)⟩

/-- Nash equilibrium in a two-player game form: neither player gains by changing his action. -/
theorem mem_nashSet_fin_two {B : Fin 2 → Type w} {D : Type v} (G : StrategicGameForm B D)
    (p : PrefProfile (Fin 2) D) (a : Profile B) :
    a ∈ nashSet G p ↔ (∀ x, p 0 (G.outcome a) (G.outcome (update a 0 x))) ∧
      ∀ y, p 1 (G.outcome a) (G.outcome (update a 1 y)) := by
  rw [mem_nashSet_iff_update, Fin.forall_fin_two]

/-- The Nash equilibria of the game of Figure 190.1 at both profiles, for every `ε > 0`. -/
theorem fine_mem_nashSet_iff {vH vL ε : ℝ} (hL : 0 < vL) (hLH : vL < vH) (hε : 0 < ε)
    (o : Fin 2) (r s : Fin 3) :
    ![r, s] ∈ nashSet (fineForm vH vL ε) (fineProfile vH vL o) ↔
      (o = 0 ∧ r = 0 ∧ s = 1) ∨ (o = 1 ∧ r = 1 ∧ s = 0) := by
  rw [mem_nashSet_fin_two]
  constructor
  · rintro ⟨h1, h2⟩
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b0 := h2 0
    have b1 := h2 1
    have b2 := h2 2
    simp only [fineForm, fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay,
      update_self, Fin.isValue] at a0 a1 a2 b0 b1 b2
    fin_cases o <;> fin_cases r <;> fin_cases s <;>
      simp [fineTable] at a0 a1 a2 b0 b1 b2 ⊢ <;> linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> refine ⟨fun x => ?_, fun x => ?_⟩ <;>
      fin_cases x <;>
      simp [fineForm, fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay,
        fineTable] <;> linarith

/-- **Example 190.1** (O&R, p. 190), the equilibria: for every `ε > 0` (not only for `ε` small
enough), the game of Figure 190.1 has the unique Nash equilibrium (Mine, Hers) when player `1`
is the owner and the unique Nash equilibrium (His, Mine) when player `2` is. -/
theorem example_190_1_nash {vH vL ε : ℝ} (hL : 0 < vL) (hLH : vL < vH) (hε : 0 < ε) :
    nashSet (fineForm vH vL ε) (fineProfile vH vL 0) = {![0, 1]} ∧
      nashSet (fineForm vH vL ε) (fineProfile vH vL 1) = {![1, 0]} := by
  have hpair : ∀ r s r' s' : Fin 3, ![r, s] = ![r', s'] ↔ r = r' ∧ s = s' := by
    intro r s r' s'
    constructor
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have hrs : ∀ a : Fin 2 → Fin 3, a = ![a 0, a 1] := by
    intro a
    ext i
    fin_cases i <;> rfl
  constructor
  · ext a
    rw [hrs a, Set.mem_singleton_iff, fine_mem_nashSet_iff hL hLH hε, hpair]
    simp
  · ext a
    rw [hrs a, Set.mem_singleton_iff, fine_mem_nashSet_iff hL hLH hε, hpair]
    simp

/-- **Claim** (O&R, §10.4, p. 190, Example 190.1). With `M = (v_H + v_L)/2`:
`(1, 0, 0) ≻₂ (2, 0, M)` and `(2, 0, M) ≻'₂ (1, 0, 0)`; and (the witness for the other
direction, left implicit by the book) `(1, M, 0) ≻₁ (2, 0, 0)` and `(2, 0, 0) ≻'₁ (1, M, 0)`. -/
theorem claim_10_4_n {vH vL : ℝ} (hLH : vL < vH) :
    Strict (fineProfile vH vL 0 1) (1, 0, 0) (2, 0, (vH + vL) / 2) ∧
      Strict (fineProfile vH vL 1 1) (2, 0, (vH + vL) / 2) (1, 0, 0) ∧
      Strict (fineProfile vH vL 0 0) (1, (vH + vL) / 2, 0) (2, 0, 0) ∧
      Strict (fineProfile vH vL 1 0) (2, 0, 0) (1, (vH + vL) / 2, 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay] <;> linarith

/-- The two profiles of Example 190.1 are distinct. -/
theorem fineProfile_ne {vH vL : ℝ} (hLH : vL < vH) :
    fineProfile vH vL 0 ≠ fineProfile vH vL 1 := by
  intro h
  obtain ⟨h1, h2, -, -⟩ := claim_10_4_n hLH
  rw [h] at h1
  exact h1.2 h2.1

/-- The set `P = {≿, ≿'}` of Example 190.1 (not a product set). -/
def fineP (vH vL : ℝ) : Set (PrefProfile (Fin 2) FineOutcome) :=
  {fineProfile vH vL 0, fineProfile vH vL 1}

/-- Solomon's choice function of Example 190.1: `f(≿) = (1, 0, 0)` and `f(≿') = (2, 0, 0)`. -/
def fineRule (vH vL : ℝ) : ChoiceRule (Fin 2) FineOutcome :=
  fun p => {c | (p = fineProfile vH vL 0 ∧ c = (1, 0, 0)) ∨
    (p = fineProfile vH vL 1 ∧ c = (2, 0, 0))}

/-- `f(≿) = {(1, 0, 0)}`. -/
theorem fineRule_zero {vH vL : ℝ} (hLH : vL < vH) :
    fineRule vH vL (fineProfile vH vL 0) = {(1, 0, 0)} := by
  ext c
  simp [fineRule, fineProfile_ne hLH]

/-- `f(≿') = {(2, 0, 0)}`. -/
theorem fineRule_one {vH vL : ℝ} (hLH : vL < vH) :
    fineRule vH vL (fineProfile vH vL 1) = {(2, 0, 0)} := by
  ext c
  simp [fineRule, (fineProfile_ne hLH).symm]

/-- **Example 190.1** (O&R, p. 190), monotonicity: Solomon's choice function with fines is
monotonic, with the witnesses of `claim_10_4_n`. -/
theorem example_190_1_monotonic {vH vL : ℝ} (hLH : vL < vH) :
    IsMonotonic (fineP vH vL) (fineRule vH vL) := by
  obtain ⟨n1, n2, n3, n4⟩ := claim_10_4_n hLH
  intro p hp p' hp' c hc hc'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact absurd hc hc'
  · obtain rfl := Set.mem_singleton_iff.1 hp'
    rw [fineRule_zero hLH, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨1, _, n1.1, n2⟩
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [fineRule_one hLH, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨0, _, n4.1, n3⟩
  · obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hp'
    exact absurd hc hc'

/-- **Claim** (O&R, §10.4, p. 190, Example 190.1). "Proposition 187.2 does not apply since
there are only two players": its hypothesis `|N| ≥ 3` fails, and it is the only one that fails.
`f` is monotonic (`example_190_1_monotonic`) and has no veto power, vacuously: fines are
unbounded below, so no outcome is at the top of any player's ranking (lowering both fines by one
is strictly better for both players). -/
theorem claim_10_4_o (vH vL : ℝ) :
    ¬3 ≤ Fintype.card (Fin 2) ∧ HasNoVetoPower (fineP vH vL) (fineRule vH vL) := by
  refine ⟨by simp, ?_⟩
  rintro p hp c j h
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
  have hc := h i hij (c.1, c.2.1 - 1, c.2.2 - 1)
  have key : ∀ o : Fin 2, ¬fineProfile vH vL o i c (c.1, c.2.1 - 1, c.2.2 - 1) := by
    intro o ho
    simp only [fineProfile, typeProfile, MWG.MechanismDesign.inducedPref, finePay] at ho
    split_ifs at ho <;> linarith
  exfalso
  rcases hp with rfl | hp
  · exact key 0 hc
  · rw [Set.mem_singleton_iff.1 hp] at hc
    exact key 1 hc

/-- **Example 190.1** (Solomon's predicament with fines; O&R, p. 190). For `v_H > v_L > 0` and
every `ε > 0`, the game form of Figure 190.1 with `M = (v_H + v_L)/2` Nash-implements Solomon's
choice function `f(≿) = (1, 0, 0)`, `f(≿') = (2, 0, 0)` on `P = {≿, ≿'}`, and `f` is monotonic.
(The book asks for `ε` "small enough"; every `ε > 0` works.) -/
theorem example_190_1 {vH vL ε : ℝ} (hL : 0 < vL) (hLH : vL < vH) (hε : 0 < ε) :
    SImplements nash (fineP vH vL) (fineForm vH vL ε) (fineRule vH vL) ∧
      IsMonotonic (fineP vH vL) (fineRule vH vL) ∧
      IsNashImplementable.{0, 0, 0} (fineP vH vL) (fineRule vH vL) := by
  obtain ⟨e0, e1⟩ := example_190_1_nash hL hLH hε
  have hI : SImplements nash (fineP vH vL) (fineForm vH vL ε) (fineRule vH vL) := by
    intro p hp
    rcases hp with rfl | hp
    · change (fineForm vH vL ε).outcome '' nashSet _ _ = _
      rw [e0, Set.image_singleton, fineRule_zero hLH]
      rfl
    · obtain rfl := Set.mem_singleton_iff.1 hp
      change (fineForm vH vL ε).outcome '' nashSet _ _ = _
      rw [e1, Set.image_singleton, fineRule_one hLH]
      rfl
  exact ⟨hI, example_190_1_monotonic hLH, _, fineForm vH vL ε, Set.mem_univ _, hI⟩

/-! ### Exercise 191.1: a monotonic choice function that is not Nash-implementable -/

/-- The profile `≿` of Exercise 191.1 (outcomes `a, b, c` = `0, 1, 2`; O&R's players `1, 2` are
`0, 1`): `a ≻₁ c ≻₁ b` and `c ≻₂ b ≻₂ a`. -/
def ex191Theta : PrefProfile (Fin 2) (Fin 3) := rankProfile ![![2, 0, 1], ![0, 1, 2]]

/-- The profile `≿'` of Exercise 191.1: `c ≻'₁ a ≻'₁ b` and `b ≻'₂ c ≻'₂ a`. -/
def ex191Theta' : PrefProfile (Fin 2) (Fin 3) := rankProfile ![![1, 0, 2], ![0, 2, 1]]

/-- The set `P = {≿, ≿'}` of Exercise 191.1. -/
def ex191P : Set (PrefProfile (Fin 2) (Fin 3)) := {ex191Theta, ex191Theta'}

/-- The choice function of Exercise 191.1: `a` when player `2` prefers `c` to `b`, else `b`. -/
def ex191Rule : ChoiceRule (Fin 2) (Fin 3) :=
  fun p => {x | (x = 0 ∧ p 1 2 1) ∨ (x = 1 ∧ ¬p 1 2 1)}

/-- `f(≿) = {a}`. -/
theorem ex191Rule_theta : ex191Rule ex191Theta = {0} := by
  ext c
  simp only [ex191Rule, ex191Theta, rankProfile, MWG.SocialChoice.natPref,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert c
  decide

/-- `f(≿') = {b}`. -/
theorem ex191Rule_theta' : ex191Rule ex191Theta' = {1} := by
  ext c
  simp only [ex191Rule, ex191Theta', rankProfile, MWG.SocialChoice.natPref,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert c
  decide

/-- **Exercise 191.1** (O&R, p. 191), monotonicity: `a ∈ f(≿) \ f(≿')` with `a ≿₁ c` and
`c ≻'₁ a`; `b ∈ f(≿') \ f(≿)` with `b ≿'₂ c` and `c ≻₂ b`. -/
theorem exercise_191_1_monotonic : IsMonotonic ex191P ex191Rule := by
  intro p hp p' hp' c hc hc'
  rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
  · exact absurd hc hc'
  · obtain rfl := Set.mem_singleton_iff.1 hp'
    rw [ex191Rule_theta, Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨0, 2, ?_⟩
    simp only [ex191Theta, ex191Theta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    rw [ex191Rule_theta', Set.mem_singleton_iff] at hc
    subst hc
    refine ⟨1, 2, ?_⟩
    simp only [ex191Theta, ex191Theta', rankProfile, MWG.SocialChoice.natPref, Strict]
    decide
  · obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hp'
    exact absurd hc hc'

/-- **Exercise 191.1** (O&R, p. 191). The choice function `f(≿) = a`, `f(≿') = b` is monotonic
but not Nash-implementable by any strategic game form (arbitrary action sets in any universe).
Proof: if `G` implemented `f`, take a Nash equilibrium `a*` of `⟨G, ≿⟩` with outcome `a` and a
Nash equilibrium `b*` of `⟨G, ≿'⟩` with outcome `b`. Since `a` is player `2`'s strict worst
outcome under `≿`, every deviation of player `2` from `a*` yields `a`, so `g(a*₁, b*₂) = a`;
since `b` is player `1`'s strict worst outcome under `≿'`, every deviation of player `1` from
`b*` yields `b`, so `g(a*₁, b*₂) = b`; but `a ≠ b`. -/
theorem exercise_191_1 :
    IsMonotonic ex191P ex191Rule ∧ ¬IsNashImplementable.{0, 0, w} ex191P ex191Rule := by
  refine ⟨exercise_191_1_monotonic, ?_⟩
  rintro ⟨B, G, -, hG⟩
  have hT : ex191Theta ∈ ex191P := Set.mem_insert _ _
  have hT' : ex191Theta' ∈ ex191P := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have ha : (0 : Fin 3) ∈ G.outcome '' nashSet G ex191Theta := by
    change (0 : Fin 3) ∈ G.outcome '' nash B G ex191Theta
    rw [hG _ hT, ex191Rule_theta]
    rfl
  have hb : (1 : Fin 3) ∈ G.outcome '' nashSet G ex191Theta' := by
    change (1 : Fin 3) ∈ G.outcome '' nash B G ex191Theta'
    rw [hG _ hT', ex191Rule_theta']
    rfl
  obtain ⟨a, haN, hag⟩ := ha
  obtain ⟨b, hbN, hbg⟩ := hb
  -- the profile `(a*₁, b*₂)`
  have hz1 : others (update a 1 (b 1)) 1 = others a 1 := others_update a 1 (b 1)
  have hz0 : others (update a 1 (b 1)) 0 = others b 0 := by
    funext j
    obtain ⟨j, hj⟩ := j
    have hj1 : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    subst hj1
    simp
  have h0 := haN 1 _ hz1
  have h1 := hbN 0 _ hz0
  rw [hag] at h0
  rw [hbg] at h1
  generalize G.outcome (update a 1 (b 1)) = y at h0 h1
  revert y
  simp only [ex191Theta, ex191Theta', rankProfile, MWG.SocialChoice.natPref]
  decide

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Subgame perfect equilibrium implementation

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.5 "Subgame Perfect
Equilibrium Implementation", pp. 191-193 (up to Proposition 193.1 and the first paragraph of
its proof).

* **Example 191.2** (Solomon's predicament, SPE version). The game form of Figure 191.1
  (`solForm`, `solGameForm`): player 1 says "his" (outcome `(2, 0, 0)`) or "mine"; then player
  2 says "hers" (`(1, 0, 0)`) or "mine" (`(2, ε, M)`), with `v_L < M < v_H` and `ε > 0`. When
  player 1 is the owner the game has a unique SPE, (mine, hers), with outcome `(1, 0, 0)`; when
  player 2 is, a unique SPE, (his, mine), with outcome `(2, 0, 0)` (`example_191_2_spe`). So the
  form SPE-implements the choice function of Example 190.1 (`example_191_2`); Solomon's
  original rule (Example 186.3, no fines) is not Nash-implementable (`example_191_2_contrast`).
  O&R's players `1, 2` are `0, 1`, the action "mine" is `true`.
* **Lotteries and fines** (192.1). A lottery over `C*` is a finitely supported probability
  (`Lottery`: a nonnegative `X →₀ ℝ` of total mass one); the expected payoff `E_L u` is
  Mathlib's `Finsupp.linearCombination` (`Lottery.expect`). Outcomes are pairs `(L, m)` of a
  lottery and a profile of fines (`LFOutcome`), and the profile `u` of payoff functions induces
  the preferences represented by `E_L uᵢ − mᵢ` (`lfPay`, `lfProfile`, `claim_10_5_a`); the
  identification of profiles with payoff profiles is not injective (positive affine
  transformations give the same preferences, `lfProfile_affine`).
* **Virtual SPE implementation** (p. 192, `claim_10_5_b`): `VirtuallySPEImplementable U f`.
* **Separation** (p. 193, `claim_10_5_c`): for nonconstant `v, v'` neither a positive affine
  transformation of the other there are lotteries `L, L'` with `v(L) > v(L')` and
  `v'(L') > v'(L)`. As printed (only "distinct") it is false: `claim_10_5_c_printed_false`
  (`v' = v + 1`).
* **The lottery `L*`** (p. 193, `claim_10_5_d`): `Lstar sep u v v'` is the member of
  `{L(v, v'), L'(v, v')}` that `u` prefers, ties broken in favour of `L(v, v')`.

Departures: lotteries are finitely supported (all lotteries used by the book are). The
hypothesis "U excludes the constant function" is read as "no member of `U` is constant on
`C*`", and the separation needs the extra hypothesis that no two members of `U` are positive
affine transformations of each other (see `ORImplementation.VirtualSPE`).
-/

namespace OR.Implementation

universe u v w

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

/-! ### Example 191.2: Solomon's predicament, SPE implementation -/

/-- The histories of Figure 191.1: `[]`, `[his]`, `[mine]`, `[mine, hers]`, `[mine, mine]`
(`true` = "mine"). -/
def solHistories : Set (List Bool) :=
  {h | h.length ≤ 2 ∧ (h.length = 2 → h.head? = some true)}

/-- The game form `⟨N, H, P⟩` of Figure 191.1 (O&R, p. 191): player `1` (index `0`) moves at
`[]`, player `2` (index `1`) after `[mine]`. -/
def solForm : ExtensiveGameForm (Fin 2) Bool where
  H := solHistories
  nil_mem := by simp [solHistories]
  mem_of_append_mem h h' hh := by
    obtain ⟨h1, h2⟩ := hh
    rw [List.length_append] at h1 h2
    refine ⟨by omega, fun hl => ?_⟩
    have h0 : h' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    simpa using h2 (by simpa using hl)
  player h := if h = [] then 0 else 1

/-- The outcomes of Figure 191.1: `[his] ↦ (2, 0, 0)`, `[mine, hers] ↦ (1, 0, 0)`,
`[mine, mine] ↦ (2, ε, M)`. -/
def solOutcome (ε M : ℝ) : ActionSeq Bool → FineOutcome
  | Sum.inl [false] => (2, 0, 0)
  | Sum.inl [true, false] => (1, 0, 0)
  | _ => (2, ε, M)

/-- The extensive game form with outcomes of Figure 191.1 (O&R, Example 191.2). -/
def solGameForm (ε M : ℝ) : ExtGameForm (Fin 2) Bool FineOutcome :=
  ⟨solForm, fun z => solOutcome ε M z.1⟩

theorem sol_mem_H {h : List Bool} : h ∈ solForm.H ↔ h.length ≤ 2 ∧
    (h.length = 2 → h.head? = some true) := Iff.rfl

/-- `[his]` is terminal. -/
theorem sol_term_his : solForm.IsFiniteTerminal [false] :=
  ⟨by simp [sol_mem_H], fun a ha => by simp [sol_mem_H] at ha⟩

/-- `[mine, b]` is terminal. -/
theorem sol_term_mine (b : Bool) : solForm.IsFiniteTerminal [true, b] :=
  ⟨by simp [sol_mem_H], fun a ha => by simp [sol_mem_H] at ha⟩

/-- `[]` is nonterminal. -/
theorem sol_nt_nil : solForm.IsNonterminal [] :=
  ⟨solForm.nil_mem, true, by simp [sol_mem_H]⟩

/-- `[mine]` is nonterminal. -/
theorem sol_nt_mine : solForm.IsNonterminal [true] :=
  ⟨by simp [sol_mem_H], false, by simp [sol_mem_H]⟩

/-- Every history of length one or two is in `H` after `[]` or `[mine]`. -/
theorem sol_mem_nil_append (a : Bool) : [] ++ [a] ∈ solForm.H := by simp [sol_mem_H]

theorem sol_mem_mine_append (a : Bool) : [true] ++ [a] ∈ solForm.H := by simp [sol_mem_H]

/-- The nonterminal histories of Figure 191.1 are `[]` and `[mine]`. -/
theorem sol_nonterminal_cases {h : List Bool} (hh : solForm.IsNonterminal h) :
    h = [] ∨ h = [true] := by
  obtain ⟨-, a, ha⟩ := hh
  rw [sol_mem_H] at ha
  obtain ⟨h1, h2⟩ := ha
  match h, h1, h2 with
  | [], _, _ => exact Or.inl rfl
  | [b], _, h2 => cases b <;> simp_all
  | _ :: _ :: _, h1, _ => simp at h1

/-- The terminal histories of Figure 191.1: `[his]`, `[mine, hers]`, `[mine, mine]`. -/
theorem sol_terminal_cases (z : solForm.Terminal) :
    z.1 = Sum.inl [false] ∨ z.1 = Sum.inl [true, false] ∨ z.1 = Sum.inl [true, true] := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inr x =>
    exfalso
    have := hz 3
    simp [sol_mem_H, seqPrefix] at this
  | inl h =>
    obtain ⟨hH, hT⟩ := hz
    rw [sol_mem_H] at hH
    obtain ⟨h1, h2⟩ := hH
    match h, h1, h2, hT with
    | [], _, _, hT => exact absurd (sol_mem_nil_append true) (hT true)
    | [true], _, _, hT => exact absurd (sol_mem_mine_append false) (hT false)
    | [false], _, _, _ => exact Or.inl rfl
    | [true, false], _, _, _ => exact Or.inr (Or.inl rfl)
    | [true, true], _, _, _ => exact Or.inr (Or.inr rfl)
    | [false, _], _, h2, _ => simp at h2
    | _ :: _ :: _ :: _, h1, _, _ => simp at h1

/-- The induced game of Figure 191.1 at the profile in which `o` is the owner. -/
def solGame (vH vL ε M : ℝ) (o : Fin 2) : ExtensiveGame (Fin 2) Bool :=
  inducedExtGame (solGameForm ε M) (fineProfile vH vL o)
    (isPrefProfile_typeProfile (Θ := fun _ => Fin 2) _ _)

/-- The preferences of the induced game: payoffs `finePay` of the outcomes. -/
theorem solGame_pref (vH vL ε M : ℝ) (o i : Fin 2) (z z' : solForm.Terminal) :
    (solGame vH vL ε M o).pref i z z' ↔
      finePay vH vL i (solOutcome ε M z'.1) o ≤ finePay vH vL i (solOutcome ε M z.1) o :=
  Iff.rfl

/-- The terminal history `[his]`. -/
def solZhis : solForm.Terminal := ⟨Sum.inl [false], sol_term_his⟩

/-- The terminal history `[mine, b]`. -/
def solZmine (b : Bool) : solForm.Terminal := ⟨Sum.inl [true, b], sol_term_mine b⟩

/-- The terminal history reached from `[mine, b]`. -/
theorem sol_outcomeFrom_mine (s : Profile solForm.Strategy) (b : Bool) :
    solForm.outcomeFrom s [true, b] (sol_term_mine b).1 = solZmine b :=
  solForm.outcomeFrom_of_isFiniteTerminal s (sol_term_mine b)

/-- The terminal history reached from `[his]`. -/
theorem sol_outcomeFrom_his (s : Profile solForm.Strategy) :
    solForm.outcomeFrom s [false] sol_term_his.1 = solZhis :=
  solForm.outcomeFrom_of_isFiniteTerminal s sol_term_his

/-- The terminal history reached from `[mine]` is `[mine, s₂(mine)]`. -/
theorem sol_outcomeFrom_mineNode (s : Profile solForm.Strategy) :
    solForm.outcomeFrom s [true] sol_nt_mine.1 = solZmine (solForm.act s [true] sol_nt_mine) := by
  rw [solForm.outcomeFrom_eq_append_act s sol_nt_mine]
  exact sol_outcomeFrom_mine s _

/-- The terminal history reached from `[]`. -/
theorem sol_outcomeFrom_nil (s : Profile solForm.Strategy) :
    solForm.outcomeFrom s [] solForm.nil_mem =
      if solForm.act s [] sol_nt_nil then solZmine (solForm.act s [true] sol_nt_mine)
      else solZhis := by
  rw [solForm.outcomeFrom_eq_append_act s sol_nt_nil]
  obtain ⟨b, hb⟩ : ∃ b, solForm.act s [] sol_nt_nil = b := ⟨_, rfl⟩
  have e := solForm.outcomeFrom_congr s (show [] ++ [solForm.act s [] sol_nt_nil] = [] ++ [b]
    by rw [hb]) (solForm.act_mem s [] sol_nt_nil) (sol_mem_nil_append b)
  rw [e, hb]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    exact sol_outcomeFrom_his s
  · simp only [ite_true]
    exact sol_outcomeFrom_mineNode s

/-- The players are never indifferent between distinct terminal histories of Figure 191.1. -/
theorem sol_no_indiff {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH) (hε : 0 < ε)
    (o i : Fin 2) (z z' : solForm.Terminal) (h1 : (solGame vH vL ε M o).pref i z z')
    (h2 : (solGame vH vL ε M o).pref i z' z) : z = z' := by
  rw [solGame_pref] at h1 h2
  obtain ⟨z, hz⟩ := z
  obtain ⟨z', hz'⟩ := z'
  have c1 := sol_terminal_cases ⟨z, hz⟩
  have c2 := sol_terminal_cases ⟨z', hz'⟩
  apply Subtype.ext
  simp only at c1 c2 h1 h2 ⊢
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    first
    | rfl
    | (fin_cases o <;> fin_cases i <;> simp [solOutcome, finePay] at h1 h2 <;> linarith)

/-- The SPE outcome of Figure 191.1: `[mine, hers]` when player `1` is the owner, `[his]` when
player `2` is. -/
theorem sol_spe_outcome {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) (o : Fin 2) (s : Profile solForm.Strategy)
    (hs : (solGame vH vL ε M o).IsSubgamePerfect s) :
    solForm.outcome s = if o = 0 then solZmine false else solZhis := by
  have hd := hs.noProfitableOneDeviation
  have d1 := hd [true] sol_nt_mine
  have d0 := hd [] sol_nt_nil
  have hp1 : (solGame vH vL ε M o).form.player [true] = 1 := rfl
  have hp0 : (solGame vH vL ε M o).form.player [] = 0 := rfl
  rw [hp1] at d1
  rw [hp0] at d0
  have e1 : ∀ b, (solGame vH vL ε M o).form.outcomeFrom s ([true] ++ [b])
      (sol_mem_mine_append b) = solZmine b := fun b => sol_outcomeFrom_mine s b
  have e0 : (solGame vH vL ε M o).form.outcomeFrom s ([] ++ [false]) (sol_mem_nil_append false)
      = solZhis := sol_outcomeFrom_his s
  have e0' : (solGame vH vL ε M o).form.outcomeFrom s ([] ++ [true]) (sol_mem_nil_append true)
      = solZmine (solForm.act s [true] sol_nt_mine) := sol_outcomeFrom_mineNode s
  have m1 := sol_outcomeFrom_mineNode s
  have m0 := sol_outcomeFrom_nil s
  change solForm.outcomeFrom s [] solForm.nil_mem = _
  rw [m0]
  have da := d1 false (sol_mem_mine_append false)
  have db := d1 true (sol_mem_mine_append true)
  have dc := d0 false (sol_mem_nil_append false)
  have dd := d0 true (sol_mem_nil_append true)
  rw [e1] at da db
  rw [e0] at dc
  rw [e0'] at dd
  change (solGame vH vL ε M o).pref 1 (solForm.outcomeFrom s [true] sol_nt_mine.1) _ at da db
  change (solGame vH vL ε M o).pref 0 (solForm.outcomeFrom s [] solForm.nil_mem) _ at dc dd
  rw [m1] at da db
  rw [m0] at dc dd
  rw [solGame_pref] at da db dc dd
  cases h1 : solForm.act s [true] sol_nt_mine <;> cases h0 : solForm.act s [] sol_nt_nil <;>
    rw [h1] at da db <;> simp only [h0, h1, ite_true, ite_false, Bool.false_eq_true] at dc dd ⊢ <;>
    fin_cases o <;>
    simp [solOutcome, finePay, solZmine, solZhis] at da db dc dd ⊢ <;> linarith

/-- **Example 191.2** (Solomon's predicament; O&R, pp. 191-192), the equilibria. For
`0 < v_L < M < v_H` and `ε > 0`, the game of Figure 191.1 has a unique subgame perfect
equilibrium at each profile, with outcome `[mine, hers]` (outcome `(1, 0, 0)`) when player `1`
is the owner and `[his]` (outcome `(2, 0, 0)`) when player `2` is. -/
theorem example_191_2_spe {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) (o : Fin 2) :
    ∃! s, (solGame vH vL ε M o).IsSubgamePerfect s ∧
      solForm.outcome s = if o = 0 then solZmine false else solZhis := by
  have hF : (solGame vH vL ε M o).form.IsFinite := by
    rw [ExtensiveGameForm.isFinite_iff]
    refine (Set.toFinite ({[], [false], [true], [true, false], [true, true]} :
      Set (List Bool))).subset fun h hh => ?_
    change h ∈ solForm.H at hh
    rw [sol_mem_H] at hh
    obtain ⟨h1, h2⟩ := hh
    match h, h1, h2 with
    | [], _, _ => simp
    | [a], _, _ => cases a <;> simp
    | [a, b], _, h2 => cases a <;> cases b <;> simp_all
    | _ :: _ :: _ :: _, h1, _ => simp at h1
  obtain ⟨s, hs, hu⟩ := (solGame vH vL ε M o).claim_6_2_k hF
    (sol_no_indiff hL hLM hMH hε o)
  exact ⟨s, ⟨hs, sol_spe_outcome hL hLM hMH hε o s hs⟩, fun t ht => hu t ht.1⟩

/-- **Example 191.2** (Solomon's predicament; O&R, pp. 191-192). For `0 < v_L < M < v_H` and
`ε > 0`, the extensive game form of Figure 191.1 SPE-implements the choice function of Example
190.1 (`f(≿) = (1, 0, 0)`, `f(≿') = (2, 0, 0)`) on `P = {≿, ≿'}`. -/
theorem example_191_2 {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) :
    ExtSImplements spe (fineP vH vL) (solGameForm ε M) (fineRule vH vL) ∧
      ExtSImplementable.{0, 0, 0} spe (fun _ => Set.univ) (fineP vH vL) (fineRule vH vL) := by
  have hLH : vL < vH := hLM.trans hMH
  have key : ∀ o : Fin 2, (solGameForm ε M).outcome '' speSet (solGameForm ε M)
      (fineProfile vH vL o) = {if o = 0 then ((1, 0, 0) : FineOutcome) else (2, 0, 0)} := by
    intro o
    obtain ⟨s, ⟨hs, ho⟩, -⟩ := example_191_2_spe hL hLM hMH hε o
    have hp : IsPrefProfile (fineProfile vH vL o) :=
      isPrefProfile_typeProfile (Θ := fun _ => Fin 2) _ _
    ext c
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_speSet_iff _ hp z).1 hz
      have := sol_spe_outcome hL hLM hMH hε o t ht
      change solOutcome ε M (solForm.outcome t).1 = _
      rw [this]
      fin_cases o <;> rfl
    · rintro rfl
      refine ⟨solForm.outcome s, (mem_speSet_iff _ hp _).2 ⟨s, hs, rfl⟩, ?_⟩
      change solOutcome ε M (solForm.outcome s).1 = _
      rw [ho]
      fin_cases o <;> rfl
  have hI : ExtSImplements spe (fineP vH vL) (solGameForm ε M) (fineRule vH vL) := by
    intro p hp
    rcases hp with rfl | hp
    · change (solGameForm ε M).outcome '' speSet _ _ = _
      rw [key 0, fineRule_zero hLH]
      rfl
    · obtain rfl := Set.mem_singleton_iff.1 hp
      change (solGameForm ε M).outcome '' speSet _ _ = _
      rw [key 1, fineRule_one hLH]
      rfl
  exact ⟨hI, Bool, solGameForm ε M, Set.mem_univ _, hI⟩

/-- **Example 191.2** (O&R, pp. 191-192), the contrast drawn in §10.4-§10.5: Solomon's original
rule (Example 186.3, outcomes without fines) is not Nash-implementable, while the rule with fines
of Example 190.1 is SPE-implemented by the two-stage form of Figure 191.1. -/
theorem example_191_2_contrast {vH vL ε M : ℝ} (hL : 0 < vL) (hLM : vL < M) (hMH : M < vH)
    (hε : 0 < ε) :
    ¬IsNashImplementable.{0, 0, w} solomonP solomonRule ∧
      ExtSImplements spe (fineP vH vL) (solGameForm ε M) (fineRule vH vL) :=
  ⟨example_186_3.2.2.2.2.2, (example_191_2 hL hLM hMH hε).1⟩

/-! ### Lotteries and fines (192.1) -/

/-- A *lottery* over the set `C*` of deterministic consequences (O&R, p. 192): a finitely
supported probability distribution, i.e. a nonnegative `X →₀ ℝ` of total mass one. -/
structure Lottery (X : Type v) where
  /-- The probabilities. -/
  dist : X →₀ ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ x, 0 ≤ dist x
  /-- The total mass is one. -/
  mass : Finsupp.linearCombination ℝ (fun _ : X => (1 : ℝ)) dist = 1

namespace Lottery

variable {X : Type v}

/-- The expected payoff `E_L u = Σ_c L(c) u(c)` (O&R write `u(L)`). -/
noncomputable def expect (L : Lottery X) (u : X → ℝ) : ℝ := Finsupp.linearCombination ℝ u L.dist

/-- The expectation as a finite sum over the support. -/
theorem expect_eq_sum (L : Lottery X) (u : X → ℝ) :
    L.expect u = ∑ x ∈ L.dist.support, L.dist x * u x := by
  simp only [expect, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- Expected payoff is affine in the payoff function: `E_L (α u + β) = α E_L u + β`. -/
theorem expect_affine (L : Lottery X) (u : X → ℝ) (α β : ℝ) :
    L.expect (fun x => α * u x + β) = α * L.expect u + β := by
  have hm := L.mass
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_one] at hm
  rw [expect_eq_sum, expect_eq_sum, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hm, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Adding a constant to the payoff function adds it to the expected payoff. -/
theorem expect_add_const (L : Lottery X) (u : X → ℝ) (β : ℝ) :
    L.expect (fun x => u x + β) = L.expect u + β := by
  simpa using L.expect_affine u 1 β

/-- The degenerate lottery `[c]` that yields `c` with probability one. -/
noncomputable def pure (c : X) : Lottery X where
  dist := Finsupp.single c 1
  nonneg x := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  mass := by simp

/-- `E_[c] u = u(c)`. -/
theorem expect_pure (c : X) (u : X → ℝ) : (pure c).expect u = u c := by
  simp [expect, pure]

/-- The compound lottery `Σ_{k ∈ s} w_k L_k` (weights nonnegative, summing to one). -/
noncomputable def mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → Lottery X)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) : Lottery X where
  dist := ∑ k ∈ s, w k • (L k).dist
  nonneg x := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun k hk => by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hw k hk) ((L k).nonneg x)
  mass := by
    rw [map_sum]
    simp only [map_smul, (L _).mass, smul_eq_mul, mul_one]
    exact h1

/-- The expected payoff of a compound lottery: `E_{Σ w_k L_k} u = Σ w_k E_{L_k} u`. -/
theorem expect_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → Lottery X)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) (u : X → ℝ) :
    (mix s w L hw h1).expect u = ∑ k ∈ s, w k * (L k).expect u := by
  simp only [expect, mix, map_sum, map_smul, smul_eq_mul]

/-- The probability of `c` under a compound lottery. -/
theorem dist_mix {ι : Type*} (s : Finset ι) (w : ι → ℝ) (L : ι → Lottery X)
    (hw : ∀ k ∈ s, 0 ≤ w k) (h1 : ∑ k ∈ s, w k = 1) (c : X) :
    (mix s w L hw h1).dist c = ∑ k ∈ s, w k * (L k).dist c := by
  simp only [mix, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The probability of `c` under `[c]` is one. -/
theorem dist_pure_self (c : X) : (pure c).dist c = 1 := by
  simp [pure]

/-- A lottery on at most three points `x, a, b` with nonnegative weights summing to one. -/
noncomputable def three (x a b : X) (w₁ w₂ w₃ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hs : w₁ + w₂ + w₃ = 1) : Lottery X :=
  mix Finset.univ ![w₁, w₂, w₃] ![pure x, pure a, pure b]
    (fun k _ => by fin_cases k <;> simpa) (by simpa [Fin.sum_univ_three] using hs)

/-- The expected payoff of a three-point lottery. -/
theorem expect_three (x a b : X) (w₁ w₂ w₃ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃)
    (hs : w₁ + w₂ + w₃ = 1) (u : X → ℝ) :
    (three x a b w₁ w₂ w₃ h₁ h₂ h₃ hs).expect u = w₁ * u x + w₂ * u a + w₃ * u b := by
  simp [three, expect_mix, Fin.sum_univ_three, expect_pure]

end Lottery

/-- An outcome `(L, m)` of (192.1): a lottery `L` over `C*` and a profile `m ∈ ℝᴺ` of fines
(`mᵢ` is paid by player `i` and not transferred). -/
abbrev LFOutcome (N : Type u) (X : Type v) : Type (max u v) := Lottery X × (N → ℝ)

variable {N : Type u} {X : Type v}

/-- Player `i`'s payoff `E_L uᵢ − mᵢ` from the outcome `(L, m)` (O&R, p. 192). -/
noncomputable def lfPay (ui : X → ℝ) (i : N) (c : LFOutcome N X) : ℝ := c.1.expect ui - c.2 i

/-- The preference profile over `C` (192.1) induced by the profile `(uᵢ)` of payoff functions
on `C*`: `(L, m) ≿ᵢ (L', m')` iff `E_L uᵢ − mᵢ ≥ E_{L'} uᵢ − m'ᵢ`. -/
noncomputable def lfProfile (u : N → X → ℝ) : PrefProfile N (LFOutcome N X) :=
  typeProfile (Θ := fun _ => X → ℝ) (fun i c ui => lfPay ui i c) u

/-- Induced profiles are preference profiles. -/
theorem isPrefProfile_lfProfile (u : N → X → ℝ) : IsPrefProfile (lfProfile u) :=
  isPrefProfile_typeProfile (Θ := fun _ => X → ℝ) _ _

/-- The induced preferences, unfolded. -/
theorem lfProfile_iff (u : N → X → ℝ) (i : N) (c c' : LFOutcome N X) :
    lfProfile u i c c' ↔ lfPay (u i) i c' ≤ lfPay (u i) i c :=
  Iff.rfl

/-- Adding a constant to each payoff function does not change the induced preferences on `C`:
the identification of preference profiles with payoff profiles is not injective. -/
theorem lfProfile_add_const (u : N → X → ℝ) (β : N → ℝ) :
    lfProfile (fun j x => u j x + β j) = lfProfile u := by
  funext i c c'
  apply propext
  rw [lfProfile_iff, lfProfile_iff]
  simp only [lfPay, Lottery.expect_add_const]
  constructor <;> intro h <;> linarith

/-- **Claim** (O&R, §10.5, p. 192; definition (192.1)). With `C` the set of pairs `(L, m)` of a
lottery over `C*` and fines, the profile `(uᵢ)` of payoff functions on `C*` induces a preference
profile on `C` in which player `i`'s preference is represented by `E_L uᵢ − mᵢ`. Different payoff
profiles may induce the same preferences (`uᵢ` and `uᵢ + 1`), so identifying a preference
profile with a payoff profile is not injective. -/
theorem claim_10_5_a (u : N → X → ℝ) :
    IsPrefProfile (lfProfile u) ∧
      (∀ i, Represents (fun c => lfPay (u i) i c) (lfProfile u i)) ∧
      lfProfile (fun j x => u j x + 1) = lfProfile u := by
  refine ⟨isPrefProfile_lfProfile u, fun i c c' => Iff.rfl, ?_⟩
  simpa using lfProfile_add_const u fun _ => 1

/-- The identification is not injective whenever there is a player and a consequence. -/
theorem lfProfile_not_injective [Nonempty N] [Nonempty X] :
    ¬Injective (lfProfile : (N → X → ℝ) → PrefProfile N (LFOutcome N X)) := by
  intro h
  have e := h (claim_10_5_a (N := N) (X := X) (fun _ _ => 0)).2.2
  have := congrFun (congrFun e (Classical.arbitrary N)) (Classical.arbitrary X)
  norm_num at this

/-! ### Virtual SPE implementation (p. 192) -/

/-- The set `P = Uᴺ` of payoff profiles with every component in `U` (O&R, p. 192). -/
def profileSet (U : Set (X → ℝ)) : Set (N → X → ℝ) := {u | ∀ i, u i ∈ U}

/-- The extensive game form `Γ` (with outcomes in `C`, (192.1)) has, at the payoff profile `u`,
a unique subgame perfect equilibrium, and in it the outcome assigns probability at least
`1 − ε` to the consequence `c`. -/
def IsVirtualSPEOutcome {A : Type w} (Γ : ExtGameForm N A (LFOutcome N X)) (u : N → X → ℝ)
    (c : X) (ε : ℝ) : Prop :=
  ∃ s : Profile Γ.form.Strategy,
    (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect s ∧
      (∀ t, (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect t →
        t = s) ∧
      1 - ε ≤ (Γ.outcome (Γ.form.outcome s)).1.dist c

/-- `f : P → C*` is *virtually SPE-implementable* (O&R, p. 192): for every `ε > 0` there is an
extensive game form with perfect information (with consequences in `C`, (192.1)) such that for
every profile `u ∈ P = Uᴺ` the game `⟨Γ, u⟩` has a unique subgame perfect equilibrium, whose
outcome is `f(u)` with probability at least `1 − ε`. Action types live in `Type (max u v)`. -/
def VirtuallySPEImplementable (U : Set (X → ℝ)) (f : (N → X → ℝ) → X) : Prop :=
  ∀ ε > 0, ∃ (A : Type (max u v)) (Γ : ExtGameForm N A (LFOutcome N X)),
    ∀ u ∈ profileSet (N := N) U, IsVirtualSPEOutcome Γ u (f u) ε

/-- **Claim** (O&R, §10.5, p. 192; definition of virtual SPE implementation), unfolded. -/
theorem claim_10_5_b (U : Set (X → ℝ)) (f : (N → X → ℝ) → X) :
    VirtuallySPEImplementable U f ↔
      ∀ ε > 0, ∃ (A : Type (max u v)) (Γ : ExtGameForm N A (LFOutcome N X)),
        ∀ u, (∀ i, u i ∈ U) → ∃ s : Profile Γ.form.Strategy,
          (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect s ∧
          (∀ t, (inducedExtGame Γ (lfProfile u) (isPrefProfile_lfProfile u)).IsSubgamePerfect t
            → t = s) ∧
          1 - ε ≤ (Γ.outcome (Γ.form.outcome s)).1.dist (f u) :=
  Iff.rfl

/-! ### Separating lotteries (p. 193) -/

/-- `v` is constant on `C*`. -/
def IsConstantOn (v : X → ℝ) : Prop := ∀ x y, v x = v y

/-- `v'` is a positive affine transformation of `v`: `v' = α v + β` with `α > 0`. -/
def IsPosAffine (v v' : X → ℝ) : Prop := ∃ α > 0, ∃ β : ℝ, ∀ x, v' x = α * v x + β

/-- The arithmetic core of the separation step: if `v_b < v_a`, `w_a − w_b = α (v_a − v_b)` with
`α ≥ 0` and `w_x − w_b ≠ α (v_x − v_b)`, some lottery on `x, a, b` is better than the uniform one
under `v` and worse under `w`. -/
theorem sep_arith (vx va vb wx wa wb α : ℝ) (hab : vb < va) (hα : 0 ≤ α)
    (ha : wa = wb + α * (va - vb)) (he : wx - wb - α * (vx - vb) ≠ 0) :
    ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      1 / 3 * vx + 1 / 3 * va + 1 / 3 * vb < w₁ * vx + w₂ * va + w₃ * vb ∧
      w₁ * wx + w₂ * wa + w₃ * wb < 1 / 3 * wx + 1 / 3 * wa + 1 / 3 * wb := by
  generalize hE : wx - wb - α * (vx - vb) = e at he
  have hwx : wx = wb + α * (vx - vb) + e := by linarith
  subst hwx ha
  have he2 : 0 < e ^ 2 := by positivity
  obtain ⟨η, hη, hηp⟩ : ∃ η, (α + 1) * η = e ^ 2 ∧ 0 < η :=
    ⟨e ^ 2 / (α + 1), by field_simp, by positivity⟩
  have hΔ : va - vb ≠ 0 := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q * (va - vb) = η + e * (vx - vb) :=
    ⟨(η + e * (vx - vb)) / (va - vb), by field_simp⟩
  obtain ⟨t, ht0, h1, h2, h3⟩ : ∃ t : ℝ, 0 < t ∧ t * |e| ≤ 1 / 3 ∧ t * |q| ≤ 1 / 3 ∧
      t * |q - e| ≤ 1 / 3 := by
    have hS : 0 < 1 + |e| + |q| := by positivity
    refine ⟨1 / (3 * (1 + |e| + |q|)), by positivity, ?_, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    · linarith [abs_nonneg q]
    · linarith [abs_nonneg e]
    · linarith [abs_sub q e]
  refine ⟨1 / 3 - t * e, 1 / 3 + t * q, 1 / 3 - t * (q - e), ?_, ?_, ?_, by ring, ?_, ?_⟩
  · nlinarith [le_abs_self e]
  · nlinarith [neg_abs_le q]
  · nlinarith [le_abs_self (q - e)]
  · have key : (1 / 3 - t * e) * vx + (1 / 3 + t * q) * va + (1 / 3 - t * (q - e)) * vb -
        (1 / 3 * vx + 1 / 3 * va + 1 / 3 * vb) = t * η := by linear_combination t * hq
    have : 0 < t * η := mul_pos ht0 hηp
    linarith
  · have key : (1 / 3 - t * e) * (wb + α * (vx - vb) + e) + (1 / 3 + t * q) *
        (wb + α * (va - vb)) + (1 / 3 - t * (q - e)) * wb -
        (1 / 3 * (wb + α * (vx - vb) + e) + 1 / 3 * (wb + α * (va - vb)) + 1 / 3 * wb) =
        -(t * η) := by linear_combination t * α * hq + t * hη
    have : 0 < t * η := mul_pos ht0 hηp
    linarith

/-- **Claim** (O&R, §10.5, p. 193), corrected. If `v` and `v'` are not constant on `C*` and `v'`
is not a positive affine transformation of `v`, there are lotteries `L, L'` with
`v(L) > v(L')` and `v'(L') > v'(L)` (lotteries on at most three consequences suffice). The book
asks only that `v ≠ v'` (`claim_10_5_c_printed_false`). -/
theorem claim_10_5_c {v v' : X → ℝ} (hv : ¬IsConstantOn v) (hv' : ¬IsConstantOn v')
    (hvv : ¬IsPosAffine v v') :
    ∃ L L' : Lottery X, L'.expect v < L.expect v ∧ L.expect v' < L'.expect v' := by
  obtain ⟨a, b, hab⟩ : ∃ a b, v b < v a := by
    by_contra hc
    push Not at hc
    exact hv fun x y => le_antisymm (hc x y) (hc y x)
  by_cases hd : v' a < v' b
  · exact ⟨Lottery.pure a, Lottery.pure b, by simpa [Lottery.expect_pure] using hab,
      by simpa [Lottery.expect_pure] using hd⟩
  push Not at hd
  have hΔ : 0 < v a - v b := by linarith
  obtain ⟨α, hαdef⟩ : ∃ α, α * (v a - v b) = v' a - v' b :=
    ⟨(v' a - v' b) / (v a - v b), by field_simp⟩
  have hα0 : 0 ≤ α := by
    by_contra h
    push Not at h
    have : α * (v a - v b) < 0 := mul_neg_of_neg_of_pos h hΔ
    linarith
  obtain ⟨x, hx⟩ : ∃ x, v' x - v' b - α * (v x - v b) ≠ 0 := by
    by_contra hc
    push Not at hc
    rcases hα0.lt_or_eq with hpos | hzero
    · exact hvv ⟨α, hpos, v' b - α * v b, fun y => by linarith [hc y]⟩
    · exact hv' fun y z => by
        have h1 := hc y
        have h2 := hc z
        rw [← hzero] at h1 h2
        linarith
  obtain ⟨w₁, w₂, w₃, h₁, h₂, h₃, hs, hv1, hv2⟩ :=
    sep_arith (v x) (v a) (v b) (v' x) (v' a) (v' b) α hab hα0 (by linarith) hx
  have th : (0 : ℝ) ≤ 1 / 3 := by norm_num
  refine ⟨Lottery.three x a b w₁ w₂ w₃ h₁ h₂ h₃ hs,
    Lottery.three x a b _ _ _ th th th (by norm_num), ?_, ?_⟩ <;>
    rw [Lottery.expect_three, Lottery.expect_three] <;> assumption

/-- **Claim** (O&R, §10.5, p. 193), as printed: FALSE. For distinct nonconstant payoff
functions `v` and `v' = v + 1` on `C* = {false, true}` there are no lotteries `L, L'` with
`v(L) > v(L')` and `v'(L') > v'(L)`. -/
theorem claim_10_5_c_printed_false :
    ∃ v v' : Bool → ℝ, v ≠ v' ∧ ¬IsConstantOn v ∧ ¬IsConstantOn v' ∧
      ¬∃ L L' : Lottery Bool, L'.expect v < L.expect v ∧ L.expect v' < L'.expect v' := by
  refine ⟨fun b => if b then 1 else 0, fun b => (if b then 1 else 0) + 1, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h true
    norm_num at this
  · intro h
    have := h true false
    norm_num at this
  · intro h
    have := h true false
    norm_num at this
  · rintro ⟨L, L', h1, h2⟩
    rw [Lottery.expect_add_const, Lottery.expect_add_const] at h2
    linarith

/-! ### The lottery `L*` (p. 193) -/

/-- A family of separating lotteries for `U`: for distinct `v, v' ∈ U`, the pair
`(L(v, v'), L'(v, v')) = sep v v'` satisfies `v(L) > v(L')` and `v'(L') > v'(L)`. -/
def IsSeparating (U : Set (X → ℝ)) (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) : Prop :=
  ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' →
    (sep v v').2.expect v < (sep v v').1.expect v ∧ (sep v v').1.expect v' < (sep v v').2.expect v'

/-- Under the corrected hypotheses (no member of `U` constant on `C*`, no two distinct members
positive affine transformations of each other) a separating family exists (`claim_10_5_c`). -/
theorem exists_isSeparating [Nonempty X] (U : Set (X → ℝ)) (hc : ∀ v ∈ U, ¬IsConstantOn v)
    (ha : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬IsPosAffine v v') :
    ∃ sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X, IsSeparating U sep := by
  classical
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun v v' => if h : ∃ L L' : Lottery X, L'.expect v < L.expect v ∧
      L.expect v' < L'.expect v' then (h.choose, h.choose_spec.choose)
      else (Lottery.pure x₀, Lottery.pure x₀), ?_⟩
  intro v hv v' hv' hne
  have h := claim_10_5_c (hc v hv) (hc v' hv') (ha v hv v' hv' hne)
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

open Classical in
/-- `L*(u, v, v')` (O&R, p. 193): the member of `{L(v, v'), L'(v, v')}` preferred by `u`; ties
are broken in favour of `L(v, v')` (the book leaves ties open). -/
noncomputable def Lstar (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (u v v' : X → ℝ) :
    Lottery X :=
  if (sep v v').2.expect u ≤ (sep v v').1.expect u then (sep v v').1 else (sep v v').2

/-- `u(L*(u, v, v')) = max{u(L(v, v')), u(L'(v, v'))}`. -/
theorem expect_Lstar_self (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (u v v' : X → ℝ) :
    (Lstar sep u v v').expect u = max ((sep v v').1.expect u) ((sep v v').2.expect u) := by
  unfold Lstar
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (not_le.mp h))).symm

/-- **Claim** (O&R, §10.5, p. 193). `u(L*(u, v, v')) = max{u(L), u(L')} ≥ u(L*(u', v, v'))` for
every `u'`, and, for a separating family and distinct `u, u' ∈ U`,
`u(L*(u, u, u')) > u(L*(u', u, u'))`. -/
theorem claim_10_5_d (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (U : Set (X → ℝ))
    (hsep : IsSeparating U sep) :
    (∀ u v v' : X → ℝ,
      (Lstar sep u v v').expect u = max ((sep v v').1.expect u) ((sep v v').2.expect u)) ∧
    (∀ u u' v v' : X → ℝ, (Lstar sep u' v v').expect u ≤ (Lstar sep u v v').expect u) ∧
    ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → (Lstar sep u' u u').expect u < (Lstar sep u u u').expect u := by
  refine ⟨expect_Lstar_self sep, fun u u' v v' => ?_, fun u hu u' hu' hne => ?_⟩
  · rw [expect_Lstar_self]
    unfold Lstar
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · obtain ⟨h1, h2⟩ := hsep u hu u' hu' hne
    have e1 : Lstar sep u u u' = (sep u u').1 := by
      unfold Lstar; simp only [h1.le, ↓reduceIte]
    have e2 : Lstar sep u' u u' = (sep u u').2 := by
      unfold Lstar; simp only [not_le.mpr h2, ↓reduceIte]
    rw [e1, e2]
    exact h1

end OR.Implementation

/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/

/-!
# Virtual SPE implementation (Abreu-Matsushima, Glazer-Perry)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 10, §10.5, Proposition 193.1 and its
proof (pp. 193-195), and the Notes (pp. 195-196).

Setting (192.1): outcomes are pairs `(L, m)` of a finitely supported lottery over `C*` and
fines; the profile `u ∈ Uᴺ` of payoff functions induces the preferences `E_L uᵢ − mᵢ`
(`lfProfile`, module `SPEImplementation`).

* **The game form** (pp. 193-194; `VSPEData`, `VSPEData.form`, `VSPEData.gameForm`). Players are
  enumerated by `e : N ≃ Fin n`. There are `K + 1` stages of `n` substages: in substage `e j` of
  each of the first `K` stages player `j` announces a profile in `Uᴺ`, in stage `K + 1` a payoff
  function in `U` (actions `VAct N X = (N → X → ℝ) ⊕ (X → ℝ)`; a history is a list of at most
  `n (K + 1)` admissible actions). Outcome of a terminal history (`lottery`, `fine`): each of the
  first `K` stages contributes, with probability `(1 − ε)/K`, `f(p)` if all players but possibly
  one announce `p` and `c*` otherwise (`stageCons`); each substage `j` of stage `K + 1`
  contributes, with probability `ε/n`, the average over `W` of `L*(wⱼ, v, v')` (`vspePiece`);
  the last liar pays `δ` (`LastLiar`) and the odd player out of each stage pays `δ/K`
  (`OddOut`).
* **The constants** `B` (`vspeB`, `claim_10_5_e`), `D` (`vspeD`, the maximum over the finite set
  `range(f) ∪ {c*}` of possible stage consequences, §5 E7(c)), `δ` and `K` (`claim_10_5_g`),
  collected in `VSPEData.Calibrated`; `exists_calibrated` builds them. `claim_10_5_f`: with
  `|N| ≥ 3` the consensus profile and the odd player out are unique; with two players not.
* **The equilibrium analysis.** `pay_stageK1`: in stage `K + 1` announcing one's true payoff
  function gains at least `εB/n − δ > 0` whatever the other announcements (dominance). The "last
  liar" argument is made a backward induction over all histories (§5 E7(e)): `pay_firstK`, if
  all later moves are truthful, announcing the true profile is strictly better than any other
  profile (either the player avoids the odd-player-out fine without changing the lottery, or he
  avoids the last-liar fine `δ` at a cost of at most `(1 − ε)D/K + δ/K < δ`; the book's case
  split, applied at every history). Hence (`truth_better`, OR5's one-deviation property) the
  truthful profile is a subgame perfect equilibrium (`truthProfile_isSubgamePerfect`), every
  subgame perfect equilibrium is truthful after every history (`spe_truthful`,
  `claim_10_5_h`, `claim_10_5_i`), so it is unique (`eq_truthProfile`) and its outcome gives
  `f(u)` probability at least `1 − ε` (`truthProfile_prob`, `claim_10_5_j`); `claim_10_5_k`
  states the two ideas.
* **Proposition 193.1** (`proposition_193_1`), under the corrected hypotheses: `U` finite, no
  member constant on `C*`, no two distinct members positive affine transformations of each
  other, `C*` nonempty. A concrete instance: `proposition_193_1_instance`. As printed the
  proposition is false (`proposition_193_1_printed_false`: `U = {v, v + 1}`).
* **The sharp version** (beyond the book). `VSPEData` carries the stage-`K + 1` menu (a lottery
  `piece w` and a fine `sfine w` for the announcement `w`; the book's is `vspePiece`, no fine).
  With consequences with fines `O*(w, v, v')` instead of lotteries `L*(w, v, v')`
  (`vspe_exists_fineSep`) the proposition holds when no two distinct members of `U` differ by a
  constant (`proposition_193_1_sharp`); this cannot be weakened
  (`proposition_193_1_sharp_converse`), whence the characterisation `proposition_193_1_iff`.
* **Notes** (pp. 195-196): attributions only (listed as verbal in the source map).

Departures (docs/corrections.md): the affine-transformation hypothesis; `D` over
`range(f) ∪ {c*}`; the tie-break of `L*`; ties broken in `stageCons` by the uniqueness of the
consensus profile; the backward induction replacing the "last player not to announce the
truth" argument; existence of the equilibrium shown by verifying the truthful profile; the
construction uses `ε₀ = min(ε, 1/2)`.
-/

namespace OR.Implementation

universe u v

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

/-! ### List lemmas -/

/-- Changing the entry at position `|g|` of `g ++ x :: r` does not change the other entries. -/
theorem vspe_getD_mid {α : Type*} (g r : List α) (x y d : α) {t : ℕ} (ht : t ≠ g.length) :
    (g ++ x :: r).getD t d = (g ++ y :: r).getD t d := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne ht with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h.le, List.getElem?_append_right h.le]
    obtain ⟨m, hm⟩ : ∃ m, t - g.length = m + 1 := ⟨t - g.length - 1, by omega⟩
    rw [hm]
    simp

/-- The entry at position `|g|` of `g ++ x :: r` is `x`. -/
theorem vspe_getD_mid_self {α : Type*} (g r : List α) (x d : α) :
    (g ++ x :: r).getD g.length d = x := by
  simp

/-! ### The game form of the proof of Proposition 193.1 -/

/-- The actions of the game form: a preference profile `(uⱼ)ⱼ ∈ Uᴺ` (first `K` stages) or a
payoff function in `U` (stage `K + 1`). -/
abbrev VAct (N : Type u) (X : Type v) : Type (max u v) := (N → X → ℝ) ⊕ (X → ℝ)

/-- The data of the construction in the proof of Proposition 193.1 (O&R, pp. 193-194): the
enumeration `N ≅ {1, …, n}` of the players, the number `K` of profile-announcement stages, the
probability `ε`, the fine `δ`, the finite set `U`, the choice function `f`, the fixed
consequence `c*` and the menu of stage `K + 1`: a player announcing `w` there receives, with
probability `ε/n`, the lottery `piece w` and pays the fine `sfine w`. In the book's construction
`piece w` is the average over `W` of `L*(w, v, v')` (`vspePiece`) and `sfine = 0`
(`exists_calibrated`); `proposition_193_1_sharp` uses a menu of consequences with fines. -/
structure VSPEData (N : Type u) (X : Type v) where
  /-- The number `n = |N|` of players. -/
  n : ℕ
  /-- The enumeration of the players: player `j` moves in substage `e j` of each stage. -/
  e : N ≃ Fin n
  /-- `n > 0`. -/
  npos : 0 < n
  /-- The number `K` of stages of profile announcements. -/
  K : ℕ
  /-- `K > 0`. -/
  Kpos : 0 < K
  /-- The probability `ε` given to the payoff-announcement stage. -/
  ε : ℝ
  /-- `0 ≤ ε`. -/
  ε0 : 0 ≤ ε
  /-- `ε ≤ 1`. -/
  ε1 : ε ≤ 1
  /-- The fine `δ`. -/
  δ : ℝ
  /-- The finite set `U` of payoff functions. -/
  U : Finset (X → ℝ)
  /-- The choice function `f : Uᴺ → C*`. -/
  f : (N → X → ℝ) → X
  /-- The fixed consequence `c*`. -/
  cstar : X
  /-- The lottery of a player announcing `w` in stage `K + 1`. -/
  piece : (X → ℝ) → Lottery X
  /-- The fine of a player announcing `w` in stage `K + 1` (paid with weight `ε/n`). -/
  sfine : (X → ℝ) → ℝ

variable {N : Type u} {X : Type v}

/-- `W`, the set of ordered pairs of distinct members of `U` (O&R, p. 193); `M = |W|`. -/
noncomputable def vspeW (U : Finset (X → ℝ)) : Finset ((X → ℝ) × (X → ℝ)) := by
  classical exact U.offDiag

/-- Membership in `W`. -/
theorem mem_vspeW {U : Finset (X → ℝ)} {x : (X → ℝ) × (X → ℝ)} :
    x ∈ vspeW U ↔ x.1 ∈ U ∧ x.2 ∈ U ∧ x.1 ≠ x.2 := by
  classical
  simp only [vspeW]
  convert Finset.mem_offDiag using 2

/-- The lottery attributed to a player who announces `w` in stage `K + 1`: the average over
`(v, v') ∈ W` of `L*(w, v, v')` (each pair gets probability `1/M` of the player's share); if
`W = ∅` (at most one payoff function) it is `[c*]`. -/
noncomputable def vspePiece (U : Finset (X → ℝ))
    (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) (cstar : X) (w : X → ℝ) : Lottery X :=
  if hW : (vspeW U).Nonempty then
    Lottery.mix (vspeW U) (fun _ => 1 / ((vspeW U).card : ℝ)) (fun x => Lstar sep w x.1 x.2)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW.card_pos.ne'])
  else Lottery.pure cstar

/-- The expected payoff of `vspePiece` when `W ≠ ∅`. -/
theorem expect_vspePiece {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    {cstar : X} (hW : (vspeW U).Nonempty) (w u : X → ℝ) :
    (vspePiece U sep cstar w).expect u =
      (1 / ((vspeW U).card : ℝ)) * ∑ x ∈ vspeW U, (Lstar sep w x.1 x.2).expect u := by
  simp only [vspePiece, hW, ↓reduceDIte, Lottery.expect_mix, Finset.mul_sum]

namespace VSPEData

variable (D : VSPEData N X)

/-- The total number `n (K + 1)` of moves. -/
def T : ℕ := D.n * (D.K + 1)

/-- The action `a` is admissible at position `t` (`t = 0, 1, …`): a profile in `Uᴺ` in the first
`nK` positions, a payoff function in `U` in the last `n`. -/
def Valid (t : ℕ) : VAct N X → Prop :=
  Sum.elim (fun p => t < D.n * D.K ∧ ∀ i, p i ∈ D.U) (fun w => D.n * D.K ≤ t ∧ w ∈ D.U)

/-- The game form `⟨N, H, P⟩` of the proof of Proposition 193.1 (O&R, p. 193): `K + 1` stages
of `n` substages; in substage `j` of each stage player `e⁻¹ j` moves; a history is a list of at
most `n (K + 1)` admissible actions. -/
def form : ExtensiveGameForm N (VAct N X) where
  H := {h | h.length ≤ D.T ∧ ∀ t (ht : t < h.length), D.Valid t h[t]}
  nil_mem := ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  mem_of_append_mem h h' hh := by
    obtain ⟨h1, h2⟩ := hh
    refine ⟨le_trans (by simp) h1, fun t ht => ?_⟩
    have := h2 t (by simp; omega)
    rwa [List.getElem_append_left ht] at this
  player h := D.e.symm ⟨h.length % D.n, Nat.mod_lt _ D.npos⟩

theorem mem_H {h : List (VAct N X)} :
    h ∈ D.form.H ↔ h.length ≤ D.T ∧ ∀ t (ht : t < h.length), D.Valid t h[t] := Iff.rfl

theorem player_eq (h : List (VAct N X)) :
    D.form.player h = D.e.symm ⟨h.length % D.n, Nat.mod_lt _ D.npos⟩ := rfl

/-- `e (P(h)) = |h| mod n`. -/
theorem e_player (h : List (VAct N X)) : (D.e (D.form.player h) : ℕ) = h.length % D.n := by
  simp [player_eq]

/-- Extending a history by an admissible action. -/
theorem append_mem {h : List (VAct N X)} (hh : h ∈ D.form.H) (hl : h.length < D.T)
    {a : VAct N X} (ha : D.Valid h.length a) : h ++ [a] ∈ D.form.H := by
  refine ⟨by simp; omega, fun t ht => ?_⟩
  simp only [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_or_ge t h.length with h1 | h1
  · rw [List.getElem_append_left h1]
    exact hh.2 t h1
  · have e : t = h.length := by omega
    subst e
    simpa using ha

/-- An action after which the history stays in `H` is admissible and the history was short. -/
theorem valid_of_append_mem {h : List (VAct N X)} {a : VAct N X} (ha : h ++ [a] ∈ D.form.H) :
    D.Valid h.length a ∧ h.length < D.T := by
  obtain ⟨h1, h2⟩ := ha
  simp only [List.length_append, List.length_singleton] at h1 h2
  refine ⟨?_, by omega⟩
  have := h2 h.length (by omega)
  simpa using this

/-- With `U ≠ ∅`, the nonterminal histories are those of length `< n (K + 1)`. -/
theorem isNonterminal_iff (hU : D.U.Nonempty) {h : List (VAct N X)} :
    D.form.IsNonterminal h ↔ h ∈ D.form.H ∧ h.length < D.T := by
  constructor
  · rintro ⟨hh, a, ha⟩
    exact ⟨hh, (D.valid_of_append_mem ha).2⟩
  · rintro ⟨hh, hl⟩
    obtain ⟨w, hw⟩ := hU
    by_cases hk : h.length < D.n * D.K
    · exact ⟨hh, Sum.inl fun _ => w, D.append_mem hh hl ⟨hk, fun _ => hw⟩⟩
    · exact ⟨hh, Sum.inr w, D.append_mem hh hl ⟨not_lt.mp hk, hw⟩⟩

/-- A nonterminal history is shorter than `n (K + 1)`. -/
theorem length_lt_of_isNonterminal {h : List (VAct N X)} (hh : D.form.IsNonterminal h) :
    h.length < D.T := by
  obtain ⟨-, a, ha⟩ := hh
  exact (D.valid_of_append_mem ha).2

/-! #### Decoding the announcements of a history -/

/-- The profile announced at position `t` (positions `0, …, nK − 1`). -/
def annP (h : List (VAct N X)) (t : ℕ) : N → X → ℝ :=
  Sum.elim id (fun _ _ _ => 0) (h.getD t (Sum.inr 0))

/-- The payoff function announced by player `j` in stage `K + 1` (position `nK + e j`). -/
def annW (h : List (VAct N X)) (j : N) : X → ℝ :=
  Sum.elim (fun _ _ => 0) id (h.getD (D.n * D.K + D.e j) (Sum.inr 0))

/-- The announcements of stage `k` (`k = 0, …, K − 1`): player `j`'s at position `nk + e j`. -/
def stageProf (h : List (VAct N X)) (k : ℕ) (j : N) : N → X → ℝ :=
  annP h (D.n * k + D.e j)

end VSPEData

/-- All players except possibly `i₀` announce `p`. -/
def NearCons {N : Type u} {Y : Type v} (a : N → Y) (p : Y) : Prop := ∃ i₀, ∀ j, j ≠ i₀ → a j = p

/-- Player `i` is the odd player out: all the other players announce the same `p`, and `i`
announces something else. -/
def OddOut {N : Type u} {Y : Type v} (a : N → Y) (i : N) : Prop :=
  ∃ p, (∀ j, j ≠ i → a j = p) ∧ a i ≠ p

/-- **Claim** (O&R, §10.5, p. 194), the role of `|N| ≥ 3`. With at least three players a
"consensus up to one player" is unique and so is the odd player out; with two players both
fail: if `1` and `2` announce `p ≠ q`, both `p` and `q` are consensus profiles and both
players are odd players out. -/
theorem claim_10_5_f :
    (∀ {N : Type u} {Y : Type v} [Fintype N], 3 ≤ Fintype.card N →
      ∀ (a : N → Y) (p q : Y), NearCons a p → NearCons a q → p = q) ∧
    (∀ {N : Type u} {Y : Type v} [Fintype N], 3 ≤ Fintype.card N →
      ∀ (a : N → Y) (i i' : N), OddOut a i → OddOut a i' → i = i') ∧
    ∃ (a : Fin 2 → Bool), NearCons a true ∧ NearCons a false ∧ OddOut a 0 ∧ OddOut a 1 := by
  refine ⟨fun {N Y} _ hN a p q ⟨i₀, hp⟩ ⟨i₁, hq⟩ => ?_, fun {N Y} _ hN a i i' ⟨p, hp, hpi⟩
    ⟨q, hq, hqi⟩ => ?_, ![true, false], ⟨1, ?_⟩, ⟨0, ?_⟩, ⟨false, ?_, by simp⟩,
    ⟨true, ?_, by simp⟩⟩
  · classical
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ ∧ j ≠ i₁ := by
      by_contra hc
      push Not at hc
      have : (Finset.univ : Finset N) ⊆ {i₀, i₁} := fun j _ => by
        by_cases h : j = i₀
        · simp [h]
        · simp [hc j h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := this.trans Finset.card_le_two
      omega
    rw [← hp j hj.1, hq j hj.2]
  · classical
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i ∧ j ≠ i' := by
      by_contra hc
      push Not at hc
      have : (Finset.univ : Finset N) ⊆ {i, i'} := fun j _ => by
        by_cases h : j = i
        · simp [h]
        · simp [hc j h]
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this
      have := this.trans Finset.card_le_two
      omega
    -- `a i = q` (as `i ≠ i'`) and `a j = p = q`, contradicting `a i ≠ p`
    have h1 : a i = q := hq i hne
    have h2 : p = q := by rw [← hp j hj.1, hq j hj.2]
    exact hpi (h1.trans h2.symm)
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd rfl hj
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rfl
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rfl
  · intro j hj
    fin_cases j
    · rfl
    · exact absurd rfl hj

/-- The consequences that can appear as stage consequences: `c*` and the values `f(p)`,
`p ∈ Uᴺ` (the finite set `range(f) ∪ {c*}` over which the book's `D` should be taken). -/
def vspeConsSet (U : Set (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) : Set X :=
  {c | c = cstar ∨ ∃ p ∈ profileSet (N := N) U, c = f p}

namespace VSPEData

variable (D : VSPEData N X)

open Classical in
/-- The consequence contributed by stage `k` (O&R, p. 193): `f(p)` if all players except
possibly one announce the profile `p`, otherwise `c*`. -/
noncomputable def stageCons (h : List (VAct N X)) (k : ℕ) : X :=
  if hc : ∃ p, NearCons (D.stageProf h k) p then D.f hc.choose else D.cstar

/-- Player `i` is the last player in the first `K` stages to announce a profile different from
the profile of announcements of stage `K + 1` (O&R, p. 194). -/
def LastLiar (h : List (VAct N X)) (i : N) : Prop :=
  ∃ t, t < D.n * D.K ∧ t % D.n = D.e i ∧ annP h t ≠ D.annW h ∧
    ∀ t', t < t' → t' < D.n * D.K → annP h t' = D.annW h

open Classical in
/-- The fine of player `i` (O&R, p. 194): `δ` if he is the last liar, plus `δ/K` for every stage
of the first `K` in which he is the odd player out. -/
noncomputable def fine (h : List (VAct N X)) (i : N) : ℝ :=
  (if D.LastLiar h i then D.δ else 0) +
    ∑ k ∈ Finset.range D.K, (if OddOut (D.stageProf h k) i then D.δ / D.K else 0)

/-- The set of components of the outcome lottery: the `K` stages and the `n` substages of stage
`K + 1`. -/
def comps (N : Type u) [Fintype N] (K : ℕ) : Finset (ℕ ⊕ N) :=
  (Finset.range K).disjSum Finset.univ

/-- The probabilities of the components: `(1 − ε)/K` for each of the first `K` stages and `ε/n`
for each substage of stage `K + 1`. -/
noncomputable def compWeight : ℕ ⊕ N → ℝ :=
  Sum.elim (fun _ => (1 - D.ε) / D.K) (fun _ => D.ε / D.n)

/-- `|N| = n`. -/
theorem card_eq [Fintype N] : Fintype.card N = D.n := by
  rw [Fintype.card_congr D.e, Fintype.card_fin]

theorem compWeight_nonneg [Fintype N] : ∀ x ∈ comps N D.K, 0 ≤ D.compWeight x := by
  have := D.ε1
  have := D.ε0
  rintro (k | j) _
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact div_nonneg D.ε0 (Nat.cast_nonneg _)

theorem compWeight_sum [Fintype N] : ∑ x ∈ comps N D.K, D.compWeight x = 1 := by
  rw [comps, Finset.sum_disjSum]
  simp only [compWeight, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_range,
    Finset.card_univ, D.card_eq, nsmul_eq_mul]
  have hK : (D.K : ℝ) ≠ 0 := by exact_mod_cast D.Kpos.ne'
  have hn : (D.n : ℝ) ≠ 0 := by exact_mod_cast D.npos.ne'
  field_simp
  ring

/-- The lottery of a component. -/
noncomputable def compLottery (h : List (VAct N X)) : ℕ ⊕ N → Lottery X :=
  Sum.elim (fun k => Lottery.pure (D.stageCons h k))
    (fun j => D.piece (D.annW h j))

/-- The outcome lottery of the terminal history `h` (O&R, pp. 193-194). -/
noncomputable def lottery [Fintype N] (h : List (VAct N X)) : Lottery X :=
  Lottery.mix (comps N D.K) D.compWeight (D.compLottery h) D.compWeight_nonneg D.compWeight_sum

/-- The outcome function on (finite or infinite) sequences: `(lottery, fines)`, the fine of
`i` being `fine h i` plus `ε/n` times the stage-`K + 1` fine of his announcement; infinite
sequences do not occur. -/
noncomputable def outcomeFn [Fintype N] : ActionSeq (VAct N X) → LFOutcome N X :=
  Sum.elim (fun h => (D.lottery h, fun i => D.fine h i + D.ε / D.n * D.sfine (D.annW h i)))
    (fun _ => (Lottery.pure D.cstar, 0))

/-- The extensive game form with consequences in `C` (192.1) of the proof of Proposition
193.1. -/
noncomputable def gameForm [Fintype N] : ExtGameForm N (VAct N X) (LFOutcome N X) :=
  ⟨D.form, fun z => D.outcomeFn z.1⟩

/-- Player `i`'s payoff `E_L uᵢ − mᵢ` at the terminal history `h`. -/
noncomputable def pay [Fintype N] (u : N → X → ℝ) (i : N) (h : List (VAct N X)) : ℝ :=
  lfPay (u i) i (D.outcomeFn (Sum.inl h))

/-- The payoff, component by component. -/
theorem pay_eq [Fintype N] (u : N → X → ℝ) (i : N) (h : List (VAct N X)) :
    D.pay u i h = (1 - D.ε) / D.K * ∑ k ∈ Finset.range D.K, u i (D.stageCons h k) +
      D.ε / D.n * ∑ j, (D.piece (D.annW h j)).expect (u i) -
        D.ε / D.n * D.sfine (D.annW h i) - D.fine h i := by
  simp only [pay, lfPay, outcomeFn, Sum.elim_inl, lottery, Lottery.expect_mix, comps,
    Finset.sum_disjSum, compWeight, compLottery, Sum.elim_inr, Lottery.expect_pure,
    Finset.mul_sum]
  ring

end VSPEData

/-! #### Truthful play and its completions -/

namespace VSPEData

variable (D : VSPEData N X)

/-- The truthful action at position `t` under the true profile `u`: announce `u` in the first
`nK` positions, announce one's own payoff function `uⱼ` in stage `K + 1`. -/
def truthAct (u : N → X → ℝ) (t : ℕ) : VAct N X :=
  if t < D.n * D.K then Sum.inl u else Sum.inr (u (D.e.symm ⟨t % D.n, Nat.mod_lt _ D.npos⟩))

/-- Truthful actions are admissible. -/
theorem valid_truthAct {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (t : ℕ) : D.Valid t (D.truthAct u t) := by
  unfold truthAct
  split_ifs with h
  · exact ⟨h, hu⟩
  · exact ⟨not_lt.mp h, hu _⟩

/-- The truthful actions at positions `s, s + 1, …, n (K + 1) − 1`. -/
def tailFrom (u : N → X → ℝ) (s : ℕ) : List (VAct N X) :=
  (List.range' s (D.T - s)).map (D.truthAct u)

/-- The terminal history in which the history `h` is followed by truthful play. -/
def comp (u : N → X → ℝ) (h : List (VAct N X)) : List (VAct N X) := h ++ D.tailFrom u h.length

theorem length_comp (u : N → X → ℝ) {h : List (VAct N X)} (hh : h.length ≤ D.T) :
    (D.comp u h).length = D.T := by
  simp only [comp, tailFrom, List.length_append, List.length_map, List.length_range']
  omega

theorem getD_comp_ge (u : N → X → ℝ) {h : List (VAct N X)} {t : ℕ} (d : VAct N X)
    (h1 : h.length ≤ t) (h2 : t < D.T) : (D.comp u h).getD t d = D.truthAct u t := by
  rw [List.getD_eq_getElem?_getD, comp, List.getElem?_append_right h1, tailFrom,
    List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Nat.one_mul, Option.map_some, Option.getD_some]
  congr 1
  omega

theorem getD_comp_lt (u : N → X → ℝ) {h : List (VAct N X)} {t : ℕ} (d : VAct N X)
    (h1 : t < h.length) : (D.comp u h).getD t d = h.getD t d := by
  simp only [List.getD_eq_getElem?_getD, comp, List.getElem?_append_left h1]

theorem comp_append (u : N → X → ℝ) (g : List (VAct N X)) (x : VAct N X) :
    D.comp u (g ++ [x]) = g ++ x :: D.tailFrom u (g.length + 1) := by
  simp [comp]

theorem comp_eq_cons (u : N → X → ℝ) {g : List (VAct N X)} (hg : g.length < D.T) :
    D.comp u g = g ++ D.truthAct u g.length :: D.tailFrom u (g.length + 1) := by
  simp only [comp, tailFrom]
  obtain ⟨m, hm⟩ : ∃ m, D.T - g.length = m + 1 := ⟨D.T - g.length - 1, by omega⟩
  have hm' : D.T - (g.length + 1) = m := by omega
  rw [hm, hm', List.range'_succ, List.map_cons]

/-- Membership in `H` through `getD`. -/
theorem mem_H_iff_getD {h : List (VAct N X)} :
    h ∈ D.form.H ↔ h.length ≤ D.T ∧ ∀ t, t < h.length → D.Valid t (h.getD t (Sum.inr 0)) := by
  rw [mem_H]
  refine and_congr Iff.rfl (forall_congr' fun t => ⟨fun h1 ht => ?_, fun h1 ht => ?_⟩)
  · rw [List.getD_eq_getElem _ _ ht]; exact h1 ht
  · have := h1 ht; rwa [List.getD_eq_getElem _ _ ht] at this

/-- A history followed by truthful play is a terminal history. -/
theorem comp_mem {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    {h : List (VAct N X)} (hh : h ∈ D.form.H) : D.comp u h ∈ D.form.H := by
  rw [mem_H_iff_getD] at hh ⊢
  refine ⟨(D.length_comp u hh.1).le, fun t ht => ?_⟩
  rw [D.length_comp u hh.1] at ht
  rcases Nat.lt_or_ge t h.length with h1 | h1
  · rw [D.getD_comp_lt u _ h1]; exact hh.2 t h1
  · rw [D.getD_comp_ge u _ h1 ht]; exact D.valid_truthAct hu t

theorem comp_isFiniteTerminal {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) {h : List (VAct N X)}
    (hh : h ∈ D.form.H) : D.form.IsFiniteTerminal (D.comp u h) := by
  refine ⟨D.comp_mem hu hh, fun a ha => ?_⟩
  have := (D.valid_of_append_mem ha).2
  rw [D.length_comp u hh.1] at this
  exact lt_irrefl _ this

/-- An announced profile at an admissible position of a history in `H` lies in `Uᴺ`. -/
theorem annP_mem {c : List (VAct N X)} (hc : c ∈ D.form.H) {t : ℕ} (ht : t < c.length)
    (htK : t < D.n * D.K) : annP c t ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by
  rw [mem_H_iff_getD] at hc
  have hv := hc.2 t ht
  unfold annP
  revert hv
  rcases c.getD t (Sum.inr 0) with p | w
  · exact fun hv => hv.2
  · exact fun hv => absurd hv.1 (not_le.mpr htK)

/-! #### Stage consequences and the odd player out -/

/-- With `|N| ≥ 3`, a stage in which all players but possibly one announce `p` contributes
`f(p)`. -/
theorem stageCons_eq [Fintype N] (hN : 3 ≤ Fintype.card N) {h : List (VAct N X)} {k : ℕ}
    {p : N → X → ℝ} (hp : NearCons (D.stageProf h k) p) : D.stageCons h k = D.f p := by
  have hex : ∃ q, NearCons (D.stageProf h k) q := ⟨p, hp⟩
  simp only [stageCons, hex, ↓reduceDIte]
  rw [claim_10_5_f.1 hN _ _ _ hex.choose_spec hp]

/-- A stage consequence is `c*` or `f(p)` for some `p ∈ Uᴺ`. -/
theorem stageCons_mem [Fintype N] (hN : 3 ≤ Fintype.card N) {h : List (VAct N X)} {k : ℕ}
    (hval : ∀ j, D.stageProf h k j ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    D.stageCons h k ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar := by
  by_cases hex : ∃ q, NearCons (D.stageProf h k) q
  · obtain ⟨q, i₀, hq⟩ := hex
    rw [D.stageCons_eq hN ⟨i₀, hq⟩]
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i₀
    exact Or.inr ⟨q, by rw [← hq j hj]; exact hval j, rfl⟩
  · simp only [stageCons, hex, ↓reduceDIte]
    exact Or.inl rfl

/-- `NearCons` for a unanimous announcement vector. -/
theorem nearCons_of_forall_ne {Y : Type*} [Nonempty N] {a : N → Y} {p : Y} (i : N)
    (h : ∀ j, j ≠ i → a j = p) : NearCons a p := ⟨i, h⟩

/-- Two positions in the first `K` stages coincide iff stage and player coincide. -/
theorem pos_eq_iff {k k' : ℕ} {j j' : N} :
    D.n * k + D.e j = D.n * k' + D.e j' ↔ k = k' ∧ j = j' := by
  constructor
  · intro h
    have hj := (D.e j).2
    have hj' := (D.e j').2
    have h1 : (D.n * k + D.e j) / D.n = k := by
      rw [Nat.mul_add_div D.npos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have h2 : (D.n * k' + D.e j') / D.n = k' := by
      rw [Nat.mul_add_div D.npos, Nat.div_eq_of_lt hj', Nat.add_zero]
    have hk : k = k' := by rw [← h1, ← h2, h]
    subst hk
    exact ⟨rfl, D.e.injective (Fin.ext (by omega))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The position `nK + e j` of player `j` in stage `K + 1` decodes to player `j`. -/
theorem symm_mod_last (j : N) :
    D.e.symm ⟨(D.n * D.K + D.e j) % D.n, Nat.mod_lt _ D.npos⟩ = j := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (D.e j).2]

/-- The position `|h|` decodes, as `nk + e i`, to the mover `i = P(h)`. -/
theorem length_eq_pos (h : List (VAct N X)) :
    h.length = D.n * (h.length / D.n) + D.e (D.form.player h) := by
  rw [D.e_player]
  exact (Nat.div_add_mod _ _).symm

/-! #### The induced games and play -/

/-- The extensive game `⟨Γ, u⟩` induced by the profile `u` of payoff functions. -/
noncomputable def game [Fintype N] (u : N → X → ℝ) : ExtensiveGame N (VAct N X) :=
  inducedExtGame D.gameForm (lfProfile u) (isPrefProfile_lfProfile u)

theorem game_form [Fintype N] (u : N → X → ℝ) : (D.game u).form = D.form := rfl

theorem game_pref [Fintype N] (u : N → X → ℝ) (i : N) (z z' : D.form.Terminal) :
    (D.game u).pref i z z' ↔ lfPay (u i) i (D.outcomeFn z'.1) ≤ lfPay (u i) i (D.outcomeFn z.1) :=
  Iff.rfl

/-- If from the history `h` on every mover acts truthfully, the terminal history reached from `h`
is `h` followed by truthful play. -/
theorem outcomeFrom_eq_comp {u : N → X → ℝ} (hU : D.U.Nonempty)
    (s : Profile D.form.Strategy) :
    ∀ d h (hh : h ∈ D.form.H), D.T - h.length ≤ d →
      (∀ g (hg : D.form.IsNonterminal g), h.length ≤ g.length →
        D.form.act s g hg = D.truthAct u g.length) →
      (D.form.outcomeFrom s h hh).1 = Sum.inl (D.comp u h) := by
  have hfin : ∀ h (hh : h ∈ D.form.H), ¬D.form.IsNonterminal h →
      (D.form.outcomeFrom s h hh).1 = Sum.inl (D.comp u h) := by
    intro h hh hn
    rw [D.form.outcomeFrom_of_not_isNonterminal s hh hn]
    have hl : ¬h.length < D.T := fun hl => hn ((D.isNonterminal_iff hU).2 ⟨hh, hl⟩)
    have : D.T - h.length = 0 := by omega
    simp [comp, tailFrom, this]
  intro d
  induction d with
  | zero =>
    intro h hh hd _
    exact hfin h hh fun hnt => by have := D.length_lt_of_isNonterminal hnt; omega
  | succ d ih =>
    intro h hh hd hact
    by_cases hnt : D.form.IsNonterminal h
    · rw [D.form.outcomeFrom_eq_append_act s hnt]
      have ha := hact h hnt le_rfl
      have hmem : h ++ [D.truthAct u h.length] ∈ D.form.H := by
        rw [← ha]; exact D.form.act_mem s h hnt
      rw [D.form.outcomeFrom_congr s (by rw [ha]) (D.form.act_mem s h hnt) hmem,
        ih _ hmem (by simp; omega) (fun g hg hl => hact g hg (by simp at hl; omega)),
        D.comp_append, D.comp_eq_cons u (D.length_lt_of_isNonterminal hnt)]
    · exact hfin h hh hnt

end VSPEData

/-! #### Comparing two terminal histories that differ in one announcement -/

/-- Two sums over `s` that differ at most at the index `k`. -/
theorem vspe_sum_eq_add_single {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {k : ι} (hk : k ∈ s)
    (h : ∀ k' ∈ s, k' ≠ k → f k' = g k') :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x + (f k - g k) := by
  have : ∑ x ∈ s, (f x - g x) = f k - g k :=
    Finset.sum_eq_single k (fun b hb hbk => by rw [h b hb hbk, sub_self])
      (fun hks => absurd hk hks)
  rw [← this, Finset.sum_sub_distrib]
  ring

namespace VSPEData

variable (D : VSPEData N X)

theorem annP_mid_ne (g r : List (VAct N X)) (x y : VAct N X) {t : ℕ} (ht : t ≠ g.length) :
    annP (g ++ x :: r) t = annP (g ++ y :: r) t := by
  unfold annP
  rw [vspe_getD_mid g r x y _ ht]

theorem annP_mid_self (g r : List (VAct N X)) (p : N → X → ℝ) :
    annP (g ++ Sum.inl p :: r) g.length = p := by
  simp [annP]

theorem annW_mid_ne (g r : List (VAct N X)) (x y : VAct N X) {j : N}
    (hj : D.n * D.K + D.e j ≠ g.length) : D.annW (g ++ x :: r) j = D.annW (g ++ y :: r) j := by
  unfold annW
  rw [vspe_getD_mid g r x y _ hj]

theorem annW_mid_self (g r : List (VAct N X)) (w : X → ℝ) {j : N}
    (hj : D.n * D.K + D.e j = g.length) : D.annW (g ++ Sum.inr w :: r) j = w := by
  unfold annW
  rw [hj]
  simp

theorem stageCons_congr {c c' : List (VAct N X)} {k : ℕ} (h : D.stageProf c k = D.stageProf c' k) :
    D.stageCons c k = D.stageCons c' k := by
  unfold stageCons
  rw [h]

/-- A position `nk + e j` of the first `K` stages lies before `nK`. -/
theorem pos_lt {k : ℕ} (hk : k < D.K) (j : N) : D.n * k + D.e j < D.n * D.K := by
  have h1 := (D.e j).2
  have h2 := Nat.mul_le_mul_left D.n (show k + 1 ≤ D.K from hk)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

open Classical in
/-- **The payoff-announcement stage** (O&R, p. 194). Whatever the other announcements, player
`i` loses at least `ε/n` times his gain `uᵢ(piece(w)) − uᵢ(piece(v))` minus `δ` by announcing
`v` instead of `w` in stage `K + 1`: only his own lotteries `L*(·, v, v')` change, and at most
the fine `δ` of the last liar. -/
theorem pay_stageK1 [Fintype N] (u : N → X → ℝ) (i : N) (g r : List (VAct N X))
    (hg : g.length = D.n * D.K + D.e i) (hδ : 0 ≤ D.δ) (v w : X → ℝ) :
    D.ε / D.n * ((D.piece w).expect (u i) - D.sfine w -
        ((D.piece v).expect (u i) - D.sfine v)) - D.δ ≤
      D.pay u i (g ++ Sum.inr w :: r) - D.pay u i (g ++ Sum.inr v :: r) := by
  have hsp : ∀ k ∈ Finset.range D.K, D.stageProf (g ++ Sum.inr w :: r) k =
      D.stageProf (g ++ Sum.inr v :: r) k := by
    intro k hk
    funext j
    have := D.pos_lt (Finset.mem_range.mp hk) j
    exact annP_mid_ne g r _ _ (by omega)
  have hcons : ∑ k ∈ Finset.range D.K, u i (D.stageCons (g ++ Sum.inr w :: r) k) =
      ∑ k ∈ Finset.range D.K, u i (D.stageCons (g ++ Sum.inr v :: r) k) :=
    Finset.sum_congr rfl fun k hk => by rw [D.stageCons_congr (hsp k hk)]
  have hodd : ∑ k ∈ Finset.range D.K,
      (if OddOut (D.stageProf (g ++ Sum.inr w :: r) k) i then D.δ / D.K else 0) =
      ∑ k ∈ Finset.range D.K,
      (if OddOut (D.stageProf (g ++ Sum.inr v :: r) k) i then D.δ / D.K else 0) :=
    Finset.sum_congr rfl fun k hk => by rw [hsp k hk]
  have hpiece := vspe_sum_eq_add_single Finset.univ
    (fun j => (D.piece (D.annW (g ++ Sum.inr w :: r) j)).expect (u i))
    (fun j => (D.piece (D.annW (g ++ Sum.inr v :: r) j)).expect (u i))
    (Finset.mem_univ i) (fun j _ hj => by
      have : (D.e j : ℕ) ≠ D.e i := fun e => hj (D.e.injective (Fin.ext e))
      rw [D.annW_mid_ne g r _ _ (by omega)])
  simp only [D.annW_mid_self g r _ hg.symm] at hpiece
  rw [D.pay_eq, D.pay_eq, hcons, hpiece, D.annW_mid_self g r w hg.symm,
    D.annW_mid_self g r v hg.symm]
  unfold fine
  rw [hodd]
  rw [mul_add]
  split_ifs <;> linarith

open Classical in
/-- **The profile-announcement stages** (O&R, pp. 194-195; the "last liar" argument made local,
§5 E7(e)). Let `g` be a history in the first `K` stages, `i = P(g)` the mover and suppose all
later moves are truthful. Announcing the true profile `u` instead of any other `p ∈ Uᴺ` is
strictly better for `i`: if all other players of the stage announce `u` he avoids the
odd-player-out fine `δ/K` (and the last-liar fine does not increase); otherwise he avoids the
fine `δ` of the last liar, at a cost of at most `(1 − ε)D/K + δ/K < δ`. -/
theorem pay_firstK [Fintype N] (hN : 3 ≤ Fintype.card N) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) {g : List (VAct N X)}
    (hg : g ∈ D.form.H) (hgK : g.length < D.n * D.K) {p : N → X → ℝ}
    (hp : p ∈ profileSet (N := N) (D.U : Set (X → ℝ))) (hpu : p ≠ u) (hδ : 0 < D.δ) {Dm : ℝ}
    (hDm : ∀ w ∈ D.U, ∀ c ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar,
      ∀ c' ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar, w c - w c' ≤ Dm)
    (hK : (1 - D.ε) * Dm / D.K + D.δ / D.K < D.δ) :
    D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl p])) <
      D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl u])) := by
  set i := D.form.player g with hi
  set t := g.length with htdef
  set k := t / D.n with hkdef
  set r := D.tailFrom u (t + 1) with hr
  have hTK : D.n * D.K ≤ D.T := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hT : t < D.T := lt_of_lt_of_le hgK hTK
  have hm1 : g ++ [Sum.inl u] ∈ D.form.H := D.append_mem hg hT ⟨hgK, hu⟩
  have hm2 : g ++ [Sum.inl p] ∈ D.form.H := D.append_mem hg hT ⟨hgK, hp⟩
  have hc1H := D.comp_mem hu hm1
  have hc2H := D.comp_mem hu hm2
  have hl1 := D.length_comp u hm1.1
  have hl2 := D.length_comp u hm2.1
  have he1 : D.comp u (g ++ [Sum.inl u]) = g ++ Sum.inl u :: r := D.comp_append u g _
  have he2 : D.comp u (g ++ [Sum.inl p]) = g ++ Sum.inl p :: r := D.comp_append u g _
  have ht_eq : t = D.n * k + D.e i := D.length_eq_pos g
  have hkK : k < D.K := by
    rw [hkdef, Nat.div_lt_iff_lt_mul D.npos]
    rw [Nat.mul_comm]
    exact hgK
  have hei := (D.e i).2
  -- announcements after position `t` are truthful
  have hafter : ∀ x : N → X → ℝ, ∀ t', t < t' → t' < D.n * D.K →
      annP (D.comp u (g ++ [Sum.inl x])) t' = u := by
    intro x t' h1 h2
    unfold annP
    rw [D.getD_comp_ge u _ (by simp; omega) (by omega)]
    simp [truthAct, h2]
  have hW : ∀ x : N → X → ℝ, D.annW (D.comp u (g ++ [Sum.inl x])) = u := by
    intro x
    funext j
    have hj := (D.e j).2
    unfold annW
    rw [D.getD_comp_ge u _ (by simp; omega) (by unfold T; rw [Nat.mul_succ]; omega)]
    simp only [truthAct, show ¬(D.n * D.K + D.e j < D.n * D.K) by omega, ↓reduceIte,
      Sum.elim_inr, id, D.symm_mod_last]
  have hA1 := hafter u
  have hA2 := hafter p
  have hW1 := hW u
  have hW2 := hW p
  rw [he1] at hA1 hW1
  rw [he2] at hA2 hW2
  rw [he1] at hc1H hl1
  rw [he2] at hc2H hl2
  rw [he1, he2]
  have hP1t : annP (g ++ Sum.inl u :: r) t = u := annP_mid_self g r u
  have hP2t : annP (g ++ Sum.inl p :: r) t = p := annP_mid_self g r p
  -- stage profiles
  have hsp : ∀ k', k' ≠ k →
      D.stageProf (g ++ Sum.inl u :: r) k' = D.stageProf (g ++ Sum.inl p :: r) k' := by
    intro k' hk'
    funext j
    refine annP_mid_ne g r _ _ fun h => hk' ?_
    rw [← htdef, ht_eq] at h
    exact ((D.pos_eq_iff).1 h).1
  have hspj : ∀ j, j ≠ i →
      D.stageProf (g ++ Sum.inl u :: r) k j = D.stageProf (g ++ Sum.inl p :: r) k j := by
    intro j hj
    refine annP_mid_ne g r _ _ fun h => hj ?_
    rw [← htdef, ht_eq] at h
    exact ((D.pos_eq_iff).1 h).2
  have hsi1 : D.stageProf (g ++ Sum.inl u :: r) k i = u := by
    unfold stageProf; rw [← ht_eq]; exact hP1t
  have hsi2 : D.stageProf (g ++ Sum.inl p :: r) k i = p := by
    unfold stageProf; rw [← ht_eq]; exact hP2t
  have hval : ∀ c : List (VAct N X), c ∈ D.form.H → c.length = D.T → ∀ k' < D.K, ∀ j,
      D.stageProf c k' j ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by
    intro c hc hl k' hk' j
    have := D.pos_lt hk' j
    exact D.annP_mem hc (by omega) this
  -- the payoff sums
  have hkr : k ∈ Finset.range D.K := Finset.mem_range.mpr hkK
  have hcons := vspe_sum_eq_add_single (Finset.range D.K)
    (fun k' => u i (D.stageCons (g ++ Sum.inl u :: r) k'))
    (fun k' => u i (D.stageCons (g ++ Sum.inl p :: r) k')) hkr
    (fun k' _ hk' => by simp only [D.stageCons_congr (hsp k' hk')])
  have hodd := vspe_sum_eq_add_single (Finset.range D.K)
    (fun k' => if OddOut (D.stageProf (g ++ Sum.inl u :: r) k') i then D.δ / D.K else 0)
    (fun k' => if OddOut (D.stageProf (g ++ Sum.inl p :: r) k') i then D.δ / D.K else 0) hkr
    (fun k' _ hk' => by simp only [hsp k' hk'])
  have hLL2 : D.LastLiar (g ++ Sum.inl p :: r) i := by
    refine ⟨t, hgK, ?_, ?_, fun t' h1 h2 => ?_⟩
    · rw [D.e_player]
    · rw [hP2t, hW2]; exact hpu
    · rw [hA2 t' h1 h2, hW2]
  have hKpos : (0 : ℝ) < D.K := by exact_mod_cast D.Kpos
  have hδK : 0 < D.δ / D.K := div_pos hδ hKpos
  rw [D.pay_eq, D.pay_eq, hcons, hW1, hW2]
  unfold fine
  rw [hodd]
  simp only [hLL2, ↓reduceIte]
  by_cases hI : ∀ j, j ≠ i → D.stageProf (g ++ Sum.inl u :: r) k j = u
  · -- all the other players of stage `k` announce `u`
    have hc1 : D.stageCons (g ++ Sum.inl u :: r) k = D.f u := D.stageCons_eq hN ⟨i, hI⟩
    have hc2 : D.stageCons (g ++ Sum.inl p :: r) k = D.f u :=
      D.stageCons_eq hN ⟨i, fun j hj => by rw [← hspj j hj]; exact hI j hj⟩
    have ho2 : OddOut (D.stageProf (g ++ Sum.inl p :: r) k) i :=
      ⟨u, fun j hj => by rw [← hspj j hj]; exact hI j hj, by rw [hsi2]; exact hpu⟩
    have ho1 : ¬OddOut (D.stageProf (g ++ Sum.inl u :: r) k) i := by
      rintro ⟨q, hq, hqi⟩
      obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
      rw [hsi1, ← hq j hj, hI j hj] at hqi
      exact hqi rfl
    simp only [hc1, hc2, ho1, ho2, ↓reduceIte, sub_self, add_zero]
    split_ifs <;> linarith
  · -- some other player of stage `k` lies: `i` is not the last liar
    push Not at hI
    obtain ⟨j, hj, hju⟩ := hI
    have hLL1 : ¬D.LastLiar (g ++ Sum.inl u :: r) i := by
      rintro ⟨s', h1, h2, h3, h4⟩
      rw [hW1] at h3 h4
      have hej := (D.e j).2
      have htj : D.n * k + D.e j ≠ t := by
        intro h
        rw [ht_eq] at h
        exact hj ((D.pos_eq_iff).1 h).2
      have htjK := D.pos_lt hkK j
      have htj_lt : D.n * k + D.e j < t := by
        rcases Nat.lt_or_ge t (D.n * k + D.e j) with h | h
        · exact absurd (hA1 _ h htjK) hju
        · omega
      have hs_ne : s' ≠ t := fun h => h3 (by rw [h]; exact hP1t)
      have hs_lt : s' < t := by
        rcases Nat.lt_or_ge t s' with h | h
        · exact absurd (hA1 s' h h1) h3
        · omega
      have hs_ge : D.n * k + D.e j ≤ s' := by
        by_contra h
        exact hju (h4 _ (by omega) htjK)
      have hs_eq : s' = D.n * (s' / D.n) + D.e i := by
        rw [← h2]; exact (Nat.div_add_mod _ _).symm
      have hq1 : D.n * (s' / D.n) < D.n * k := by omega
      have hq2 : D.n * k < D.n * (s' / D.n + 1) := by rw [Nat.mul_succ]; omega
      have := Nat.lt_of_mul_lt_mul_left hq1
      have := Nat.lt_of_mul_lt_mul_left hq2
      omega
    have hcm1 := D.stageCons_mem hN (hval _ hc1H hl1 k hkK)
    have hcm2 := D.stageCons_mem hN (hval _ hc2H hl2 k hkK)
    have hD := hDm (u i) (hu i) _ hcm2 _ hcm1
    have hε1 : 0 ≤ 1 - D.ε := by linarith [D.ε1]
    have hmul : (1 - D.ε) / D.K * (-Dm) ≤ (1 - D.ε) / D.K *
        (u i (D.stageCons (g ++ Sum.inl u :: r) k) - u i (D.stageCons (g ++ Sum.inl p :: r) k)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε1 hKpos.le)
    have hrw : (1 - D.ε) / D.K * (-Dm) = -((1 - D.ε) * Dm / D.K) := by ring
    simp only [hLL1, ↓reduceIte, zero_add]
    rw [mul_add]
    split_ifs <;> linarith

end VSPEData

/-! #### Calibration and subgame perfect equilibrium -/

namespace VSPEData

variable (D : VSPEData N X)

/-- The calibration of the construction (O&R, pp. 193-194): `|N| ≥ 3`; `δ > 0`; a lower bound
`B` on the gain from announcing one's true payoff function in stage `K + 1`, with
`εB/|N| > δ`; a bound `D` (named `Dm`) on the payoff differences between stage consequences,
with `(1 − ε)D/K + δ/K < δ`. -/
structure Calibrated [Fintype N] (B Dm : ℝ) : Prop where
  /-- At least three players. -/
  three_le : 3 ≤ Fintype.card N
  /-- `δ > 0`. -/
  δ_pos : 0 < D.δ
  /-- `εB/n > δ`. -/
  δ_lt : D.δ < D.ε * B / D.n
  /-- `B` bounds the gain from the truthful payoff announcement. -/
  gain : ∀ w ∈ D.U, ∀ w' ∈ D.U, w ≠ w' →
    B ≤ (D.piece w).expect w - D.sfine w - ((D.piece w').expect w - D.sfine w')
  /-- `Dm` bounds the differences of payoffs of stage consequences. -/
  bound : ∀ w ∈ D.U, ∀ c ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar,
    ∀ c' ∈ vspeConsSet (N := N) (D.U : Set (X → ℝ)) D.f D.cstar, w c - w c' ≤ Dm
  /-- `(1 − ε)D/K + δ/K < δ`. -/
  K_large : (1 - D.ε) * Dm / D.K + D.δ / D.K < D.δ

/-- **Truth is strictly better at every history** (the two steps of O&R, pp. 194-195): if all
later moves are truthful, the mover at `g` strictly prefers the truthful action to any other
admissible action. -/
theorem truth_better [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) {g : List (VAct N X)}
    (hg : g ∈ D.form.H) (hlen : g.length < D.T) {b : VAct N X} (hb : D.Valid g.length b)
    (hne : b ≠ D.truthAct u g.length) :
    D.pay u (D.form.player g) (D.comp u (g ++ [b])) <
      D.pay u (D.form.player g) (D.comp u (g ++ [D.truthAct u g.length])) := by
  by_cases hk : g.length < D.n * D.K
  · rcases b with p | w
    · have hτ : D.truthAct u g.length = Sum.inl u := by simp [truthAct, hk]
      rw [hτ] at hne ⊢
      exact D.pay_firstK hC.three_le hu hg hk hb.2 (fun h => hne (by rw [h])) hC.δ_pos hC.bound
        hC.K_large
    · exact absurd hb.1 (not_le.mpr hk)
  · rcases b with p | w
    · exact absurd hb.1 hk
    · set i := D.form.player g with hi
      have hτ : D.truthAct u g.length = Sum.inr (u i) := by simp [truthAct, hk, hi, player_eq]
      rw [hτ] at hne ⊢
      have hwi : w ≠ u i := fun h => hne (by rw [h])
      have hgl : g.length = D.n * D.K + D.e i := by
        have h1 := D.length_eq_pos g
        have h2 : g.length / D.n = D.K := by
          have hT : g.length < D.n * (D.K + 1) := hlen
          refine le_antisymm ?_ ?_
          · have := (Nat.div_lt_iff_lt_mul D.npos).2 (by rw [Nat.mul_comm]; exact hT)
            omega
          · exact (Nat.le_div_iff_mul_le D.npos).2 (by rw [Nat.mul_comm]; omega)
        rw [h2] at h1
        exact h1
      rw [D.comp_append, D.comp_append]
      have hst := D.pay_stageK1 u i g (D.tailFrom u (g.length + 1)) hgl hC.δ_pos.le w (u i)
      have hgain := hC.gain (u i) (hu i) w hb.2 (Ne.symm hwi)
      have hn : (0 : ℝ) < D.n := by exact_mod_cast D.npos
      have h1 : D.ε / D.n * B ≤ D.ε / D.n * ((D.piece (u i)).expect (u i) - D.sfine (u i) -
          ((D.piece w).expect (u i) - D.sfine w)) :=
        mul_le_mul_of_nonneg_left hgain (div_nonneg D.ε0 hn.le)
      have h2 : D.ε / D.n * B = D.ε * B / D.n := by ring
      linarith [hC.δ_lt]

/-- The payoff of a terminal history in the induced game. -/
theorem lfPay_outcomeFn [Fintype N] (u : N → X → ℝ) (i : N) (c : List (VAct N X)) :
    lfPay (u i) i (D.outcomeFn (Sum.inl c)) = D.pay u i c := rfl

/-- `U ≠ ∅` when `Uᴺ` has a member and `N ≠ ∅`. -/
theorem U_nonempty [Fintype N] (hN : 3 ≤ Fintype.card N) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) : D.U.Nonempty := by
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  exact ⟨u (Classical.arbitrary N), hu _⟩

/-- **Claims h and i** (O&R, p. 194), combined: in every subgame perfect equilibrium of
`⟨Γ, u⟩`, after every history, the mover acts truthfully (backward induction over the length
of histories, using `truth_better`). -/
theorem spe_truthful [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) (s : Profile D.form.Strategy)
    (hs : (D.game u).IsSubgamePerfect s) :
    ∀ g (hg : D.form.IsNonterminal g), D.form.act s g hg = D.truthAct u g.length := by
  have hU := D.U_nonempty hC.three_le hu
  have hd : ∀ h (hh : D.form.IsNonterminal h) a (ha : h ++ [a] ∈ D.form.H),
      lfPay (u (D.form.player h)) (D.form.player h) (D.outcomeFn (D.form.outcomeFrom s
        (h ++ [a]) ha).1) ≤
      lfPay (u (D.form.player h)) (D.form.player h)
        (D.outcomeFn (D.form.outcomeFrom s h hh.1).1) :=
    fun h hh a ha => hs.noProfitableOneDeviation h hh a ha
  suffices key : ∀ d g (hg : D.form.IsNonterminal g), D.T - g.length ≤ d →
      D.form.act s g hg = D.truthAct u g.length from
    fun g hg => key _ g hg le_rfl
  intro d
  induction d with
  | zero =>
    intro g hg hd0
    have := D.length_lt_of_isNonterminal hg
    omega
  | succ d ih =>
    intro g hg hdg
    by_contra hne
    have hlen := D.length_lt_of_isNonterminal hg
    have hτ : g ++ [D.truthAct u g.length] ∈ D.form.H :=
      D.append_mem hg.1 hlen (D.valid_truthAct hu _)
    have hb := D.form.act_mem s g hg
    have hlater : ∀ x (hx : g ++ [x] ∈ D.form.H),
        (D.form.outcomeFrom s (g ++ [x]) hx).1 = Sum.inl (D.comp u (g ++ [x])) := by
      intro x hx
      refine D.outcomeFrom_eq_comp hU s d _ hx (by simp; omega) fun g' hg' hl => ?_
      exact ih g' hg' (by simp at hl; omega)
    have h1 := hd g hg _ hτ
    rw [D.form.outcomeFrom_eq_append_act s hg, hlater _ hτ, hlater _ hb, lfPay_outcomeFn,
      lfPay_outcomeFn] at h1
    have := D.truth_better hC hu hg.1 hlen (D.valid_of_append_mem hb).1 hne
    linarith

/-- The truthful strategy profile: after every history announce `u` (first `K` stages) or one's
own payoff function (stage `K + 1`). -/
def truthProfile {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    Profile D.form.Strategy :=
  fun _ g => ⟨D.truthAct u g.1.length,
    D.append_mem g.2.1.1 (D.length_lt_of_isNonterminal g.2.1) (D.valid_truthAct hu _)⟩

theorem act_truthProfile {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (g : List (VAct N X)) (hg : D.form.IsNonterminal g) :
    D.form.act (D.truthProfile hu) g hg = D.truthAct u g.length := rfl

/-- The game form has a finite horizon `n (K + 1)`. -/
theorem hasFiniteHorizon : D.form.HasFiniteHorizon := ⟨D.T, fun _ hh => hh.1⟩

/-- The truthful profile is a subgame perfect equilibrium (one deviation property, OR5
Lemma 98.2, and `truth_better`). -/
theorem truthProfile_isSubgamePerfect [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    (D.game u).IsSubgamePerfect (D.truthProfile hu) := by
  have hU := D.U_nonempty hC.three_le hu
  refine ((D.game u).isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon D.hasFiniteHorizon
    _).2 fun h hh a ha => ?_
  change lfPay (u (D.form.player h)) (D.form.player h) (D.outcomeFn (D.form.outcomeFrom
    (D.truthProfile hu) (h ++ [a]) ha).1) ≤ lfPay (u (D.form.player h)) (D.form.player h)
    (D.outcomeFn (D.form.outcomeFrom (D.truthProfile hu) h hh.1).1)
  have hall : ∀ g (hg : D.form.IsNonterminal g), 0 ≤ g.length →
      D.form.act (D.truthProfile hu) g hg = D.truthAct u g.length := fun _ _ _ => rfl
  rw [D.outcomeFrom_eq_comp hU _ _ _ ha le_rfl fun g hg _ => hall g hg (Nat.zero_le _),
    D.outcomeFrom_eq_comp hU _ _ _ hh.1 le_rfl fun g hg _ => hall g hg (Nat.zero_le _),
    lfPay_outcomeFn, lfPay_outcomeFn]
  have hlen := D.length_lt_of_isNonterminal hh
  have hceq : D.comp u h = D.comp u (h ++ [D.truthAct u h.length]) := by
    rw [D.comp_append, D.comp_eq_cons u hlen]
  rw [hceq]
  by_cases hat : a = D.truthAct u h.length
  · rw [hat]
  · exact (D.truth_better hC hu hh.1 hlen (D.valid_of_append_mem ha).1 hat).le

/-- Every subgame perfect equilibrium is the truthful profile. -/
theorem eq_truthProfile [Fintype N] {B Dm : ℝ} (hC : D.Calibrated B Dm) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) (s : Profile D.form.Strategy)
    (hs : (D.game u).IsSubgamePerfect s) : s = D.truthProfile hu := by
  have ht := D.spe_truthful hC hu s hs
  funext i
  refine D.form.strategy_ext fun k hk hp => ?_
  subst hp
  exact ht k hk

/-- The outcome of truthful play assigns probability at least `1 − ε` to `f(u)`: each of the
first `K` stages contributes `f(u)` with probability `(1 − ε)/K`. -/
theorem truthProfile_prob [Fintype N] (hN : 3 ≤ Fintype.card N) {u : N → X → ℝ}
    (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    1 - D.ε ≤ (D.gameForm.outcome (D.form.outcome (D.truthProfile hu))).1.dist (D.f u) := by
  have hU := D.U_nonempty hN hu
  have hne : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have ho : (D.form.outcome (D.truthProfile hu)).1 = Sum.inl (D.comp u []) :=
    D.outcomeFrom_eq_comp hU _ _ _ D.form.nil_mem le_rfl fun _ _ _ => rfl
  change 1 - D.ε ≤ (D.outcomeFn (D.form.outcome (D.truthProfile hu)).1).1.dist (D.f u)
  rw [ho]
  have hcons : ∀ k < D.K, D.stageCons (D.comp u []) k = D.f u := by
    intro k hk
    refine D.stageCons_eq hN ⟨Classical.arbitrary N, fun j _ => ?_⟩
    have hp := D.pos_lt hk j
    unfold stageProf annP
    rw [D.getD_comp_ge u _ (Nat.zero_le _) (lt_of_lt_of_le hp
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))]
    simp [truthAct, hp]
  simp only [outcomeFn, Sum.elim_inl, lottery, Lottery.dist_mix, comps, Finset.sum_disjSum,
    compWeight, compLottery, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ k ∈ Finset.range D.K,
      (1 - D.ε) / D.K * (Lottery.pure (D.stageCons (D.comp u []) k)).dist (D.f u) = 1 - D.ε := by
    rw [Finset.sum_congr rfl fun k hk => by
      rw [hcons k (Finset.mem_range.mp hk), Lottery.dist_pure_self, mul_one]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK : (D.K : ℝ) ≠ 0 := by exact_mod_cast D.Kpos.ne'
    field_simp
  have h2 : 0 ≤ ∑ j,
      D.ε / D.n * (D.piece (D.annW (D.comp u []) j)).dist (D.f u) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg D.ε0 (Nat.cast_nonneg _))
      ((D.piece _).nonneg _)
  linarith

end VSPEData

/-! ### The constants `B`, `D`, `δ`, `K` (pp. 193-194) -/

/-- The average gain `(1/M) Σ_{(v, v') ∈ W} [w(L*(w, v, v')) − w(L*(w', v, v'))]` of a player
with payoff function `w` from announcing `w` rather than `w'` in stage `K + 1`. -/
noncomputable def vspeGain (U : Finset (X → ℝ)) (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X)
    (w w' : X → ℝ) : ℝ :=
  1 / ((vspeW U).card : ℝ) *
    ∑ y ∈ vspeW U, ((Lstar sep w y.1 y.2).expect w - (Lstar sep w' y.1 y.2).expect w)

/-- The difference of expected payoffs of the stage-`K + 1` lotteries is the average gain. -/
theorem vspePiece_sub {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    {cstar : X} (hW : (vspeW U).Nonempty) (w w' : X → ℝ) :
    (vspePiece U sep cstar w).expect w - (vspePiece U sep cstar w').expect w =
      vspeGain U sep w w' := by
  rw [expect_vspePiece hW, expect_vspePiece hW, vspeGain, Finset.sum_sub_distrib, mul_sub]

/-- The average gain from announcing the true payoff function is positive. -/
theorem vspeGain_pos {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    (hsep : IsSeparating (U : Set (X → ℝ)) sep) {w w' : X → ℝ} (hw : w ∈ U) (hw' : w' ∈ U)
    (hne : w ≠ w') : 0 < vspeGain U sep w w' := by
  have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
  obtain ⟨-, hle, hlt⟩ := claim_10_5_d sep (U : Set (X → ℝ)) hsep
  have hc : (0 : ℝ) < (vspeW U).card := by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  unfold vspeGain
  refine mul_pos (by positivity) (Finset.sum_pos' (fun y _ => sub_nonneg.2 (hle w w' y.1 y.2))
    ⟨(w, w'), hmem, sub_pos.2 (hlt w hw w' hw' hne)⟩)

/-- `B`, the minimum over `(u, u') ∈ W` of the average gain (O&R, p. 193); `1` if `W = ∅`. -/
noncomputable def vspeB (U : Finset (X → ℝ)) (sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X) :
    ℝ :=
  if hW : (vspeW U).Nonempty then (vspeW U).inf' hW fun y => vspeGain U sep y.1 y.2 else 1

/-- **Claim** (O&R, §10.5, p. 193). `B > 0`, and `B` bounds the gain of every player from
announcing his true payoff function `w` rather than any other `w' ∈ U` in stage `K + 1`. -/
theorem claim_10_5_e {U : Finset (X → ℝ)} {sep : (X → ℝ) → (X → ℝ) → Lottery X × Lottery X}
    (cstar : X) (hsep : IsSeparating (U : Set (X → ℝ)) sep) :
    0 < vspeB U sep ∧ ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      vspeB U sep ≤ (vspePiece U sep cstar w).expect w - (vspePiece U sep cstar w').expect w := by
  refine ⟨?_, fun w hw w' hw' hne => ?_⟩
  · unfold vspeB
    split_ifs with hW
    · rw [Finset.lt_inf'_iff]
      intro y hy
      obtain ⟨h1, h2, h3⟩ := mem_vspeW.1 hy
      exact vspeGain_pos hsep h1 h2 h3
    · exact one_pos
  · have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
    have hW : (vspeW U).Nonempty := ⟨_, hmem⟩
    rw [vspePiece_sub hW]
    have hB : vspeB U sep = (vspeW U).inf' hW fun y => vspeGain U sep y.1 y.2 := by
      unfold vspeB
      simp only [hW, ↓reduceDIte]
    rw [hB]
    exact Finset.inf'_le _ hmem

/-- The finite set `range(f) ∪ {c*}` (over `Uᴺ`) of possible stage consequences. -/
noncomputable def vspeS [Fintype N] (U : Finset (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) :
    Finset X := by
  classical exact insert cstar ((Fintype.piFinset fun _ : N => U).image f)

/-- Every possible stage consequence lies in `vspeS`. -/
theorem mem_vspeS [Fintype N] {U : Finset (X → ℝ)} {f : (N → X → ℝ) → X} {cstar c : X}
    (hc : c ∈ vspeConsSet (N := N) (U : Set (X → ℝ)) f cstar) : c ∈ vspeS U f cstar := by
  classical
  unfold vspeS
  rcases hc with rfl | ⟨p, hp, rfl⟩
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p, ?_, rfl⟩)
    exact Fintype.mem_piFinset.2 fun i => hp i

/-- `range(f) ∪ {c*}` is nonempty. -/
theorem vspeS_nonempty [Fintype N] (U : Finset (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) :
    (vspeS U f cstar).Nonempty :=
  ⟨cstar, mem_vspeS (N := N) (Or.inl rfl)⟩

/-- `D = max{v(c) − v(c') : v ∈ U, c, c' ∈ range(f) ∪ {c*}}` (O&R, p. 194, with the maximum
over the finite set of possible stage consequences instead of all of `C*`, §5 E7(c)); `0` if
`U = ∅`. -/
noncomputable def vspeD [Fintype N] (U : Finset (X → ℝ)) (f : (N → X → ℝ) → X) (cstar : X) :
    ℝ := by
  classical
  exact if hU : U.Nonempty then
      Finset.sup' (U ×ˢ (vspeS U f cstar ×ˢ vspeS U f cstar))
        (hU.product ((vspeS_nonempty U f cstar).product (vspeS_nonempty U f cstar)))
        (fun x => x.1 x.2.1 - x.1 x.2.2)
    else 0

/-- `D` bounds the payoff differences between possible stage consequences. -/
theorem le_vspeD [Fintype N] {U : Finset (X → ℝ)} {f : (N → X → ℝ) → X} {cstar : X}
    {w : X → ℝ} (hw : w ∈ U) {c c' : X} (hc : c ∈ vspeConsSet (N := N) (U : Set (X → ℝ)) f cstar)
    (hc' : c' ∈ vspeConsSet (N := N) (U : Set (X → ℝ)) f cstar) :
    w c - w c' ≤ vspeD U f cstar := by
  classical
  have hU : U.Nonempty := ⟨w, hw⟩
  unfold vspeD
  simp only [hU, ↓reduceDIte]
  have hmem : (w, c, c') ∈ U ×ˢ (vspeS U f cstar ×ˢ vspeS U f cstar) :=
    Finset.mem_product.2 ⟨hw, Finset.mem_product.2 ⟨mem_vspeS (N := N) hc,
      mem_vspeS (N := N) hc'⟩⟩
  exact Finset.le_sup' (fun x : (X → ℝ) × X × X => x.1 x.2.1 - x.1 x.2.2) hmem

/-- **Claim** (O&R, §10.5, p. 194; the `ε` in `εB/|N|` is on the page image, pdftotext drops
it). For `ε > 0`, `B > 0` and `n > 0` there are `δ > 0` with `εB/n > δ` and `K ≥ 1` with
`(1 − ε)D/K + δ/K < δ`. -/
theorem claim_10_5_g {ε B Dm : ℝ} {n : ℕ} (hε : 0 < ε) (hB : 0 < B) (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε * B / n ∧ ∃ K : ℕ, 0 < K ∧ (1 - ε) * Dm / K + δ / K < δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set δ := ε * B / (2 * n) with hδ
  have hδp : 0 < δ := by positivity
  refine ⟨δ, hδp, ?_, ⌈((1 - ε) * Dm + δ) / δ⌉₊ + 1, Nat.succ_pos _, ?_⟩
  · rw [hδ, div_lt_div_iff₀ (by positivity) hn']
    nlinarith [mul_pos hε hB]
  · have hx := Nat.le_ceil (((1 - ε) * Dm + δ) / δ)
    have hK : ((1 - ε) * Dm + δ) / δ < ((⌈((1 - ε) * Dm + δ) / δ⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hKp : (0 : ℝ) < ((⌈((1 - ε) * Dm + δ) / δ⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [← add_div, div_lt_iff₀ hKp]
    rw [div_lt_iff₀ hδp] at hK
    linarith

/-! ### Proposition 193.1 -/

/-- **The construction of the proof of Proposition 193.1** (O&R, pp. 193-194). Under the
corrected hypotheses, for every `ε > 0` there are data `D` (with `U`, `f` the given ones and
`ε_D ≤ ε`) and constants `B`, `D` satisfying the calibration. In particular `Calibrated` has
instances. -/
theorem exists_calibrated [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Finset (X → ℝ)) (hc : ∀ v ∈ U, ¬IsConstantOn v)
    (ha : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬IsPosAffine v v') (f : (N → X → ℝ) → X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (D : VSPEData N X) (B Dm : ℝ), D.U = U ∧ D.f = f ∧ D.ε ≤ ε ∧ D.Calibrated B Dm := by
  obtain ⟨sep, hsep⟩ := exists_isSeparating (U : Set (X → ℝ)) hc ha
  set ε₀ := min ε (1 / 2) with hε₀
  have hε₀p : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set cstar : X := Classical.arbitrary X
  obtain ⟨hB, hgain⟩ := claim_10_5_e cstar hsep
  have hn : 0 < Fintype.card N := by omega
  obtain ⟨δ, hδ, hδB, K, hK, hKl⟩ := claim_10_5_g (Dm := vspeD U f cstar) hε₀p hB hn
  refine ⟨⟨Fintype.card N, Fintype.equivFin N, hn, K, hK, ε₀, hε₀p.le, hε₀1, δ, U, f, cstar,
    vspePiece U sep cstar, fun _ => 0⟩, vspeB U sep, vspeD U f cstar, rfl, rfl, min_le_left _ _,
    ⟨hN, hδ, hδB, fun w hw w' hw' hne => by simpa using hgain w hw w' hw' hne, ?_, hKl⟩⟩
  intro w hw c hcm c' hcm'
  exact le_vspeD hw hcm hcm'

/-- **Proposition 193.1** (O&R, p. 193; Abreu-Matsushima, Glazer-Perry), corrected. Let `C` be
given by (192.1), `|N| ≥ 3`, `P = Uᴺ` with `U` a finite set of payoff functions on `C*` none of
which is constant on `C*` and no two distinct members of which are positive affine
transformations of each other, and `G` the extensive game forms with perfect information. Then
every choice function `f : P → C*` is virtually SPE-implementable: for every `ε > 0` the game
form of the proof (`VSPEData.gameForm`) has, at every `u ∈ P`, a unique subgame perfect
equilibrium (truthful announcements after every history), whose outcome assigns probability
at least `1 − ε` to `f(u)`. (`C*` nonempty: the book's fixed `c* ∈ C*`.) The printed statement,
without the affine-transformation hypothesis, is false: `proposition_193_1_printed_false`. -/
theorem proposition_193_1 [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Set (X → ℝ)) (hUf : U.Finite) (hc : ∀ v ∈ U, ¬IsConstantOn v)
    (ha : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬IsPosAffine v v') (f : (N → X → ℝ) → X) :
    VirtuallySPEImplementable U f := by
  intro ε hε
  have hUe : ((hUf.toFinset : Finset (X → ℝ)) : Set (X → ℝ)) = U := hUf.coe_toFinset
  obtain ⟨D, B, Dm, hDU, hDf, hDε, hC⟩ := exists_calibrated hN hUf.toFinset
    (fun v hv => hc v (hUf.mem_toFinset.1 hv))
    (fun v hv v' hv' => ha v (hUf.mem_toFinset.1 hv) v' (hUf.mem_toFinset.1 hv')) f hε
  refine ⟨VAct N X, D.gameForm, fun u hu => ?_⟩
  have hu' : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by rw [hDU, hUe]; exact hu
  refine ⟨D.truthProfile hu', D.truthProfile_isSubgamePerfect hC hu',
    fun t ht => D.eq_truthProfile hC hu' t ht, ?_⟩
  have := D.truthProfile_prob hC.three_le hu'
  rw [hDf] at this
  exact le_trans (by linarith) this

/-! ### The proof-step claims (pp. 193-195) -/

/-- **Claim** (O&R, §10.5, p. 194). In every subgame perfect equilibrium, after every history
of stage `K + 1`, the mover announces his true payoff function. -/
theorem claim_10_5_h [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (s : Profile D.form.Strategy) (hs : (D.game u).IsSubgamePerfect s) (g : List (VAct N X))
    (hg : D.form.IsNonterminal g) (hgK : D.n * D.K ≤ g.length) :
    D.form.act s g hg = Sum.inr (u (D.form.player g)) := by
  rw [D.spe_truthful hC hu s hs g hg]
  simp [VSPEData.truthAct, not_lt.mpr hgK, VSPEData.player_eq]

/-- **Claim** (O&R, §10.5, pp. 194-195). In every subgame perfect equilibrium, after every
history of the first `K` stages, the mover announces the true profile `u`. -/
theorem claim_10_5_i [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)))
    (s : Profile D.form.Strategy) (hs : (D.game u).IsSubgamePerfect s) (g : List (VAct N X))
    (hg : D.form.IsNonterminal g) (hgK : g.length < D.n * D.K) :
    D.form.act s g hg = Sum.inl u := by
  rw [D.spe_truthful hC hu s hs g hg]
  simp [VSPEData.truthAct, hgK]

/-- **Claim** (O&R, §10.5, p. 195). Hence the game `⟨Γ, u⟩` has a unique subgame perfect
equilibrium, the truthful profile, and its outcome assigns probability at least `1 − ε` to
`f(u)`. -/
theorem claim_10_5_j [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    IsVirtualSPEOutcome D.gameForm u (D.f u) D.ε :=
  ⟨D.truthProfile hu, D.truthProfile_isSubgamePerfect hC hu,
    fun t ht => D.eq_truthProfile hC hu t ht, D.truthProfile_prob hC.three_le hu⟩

/-- **Claim** (O&R, §10.5, p. 195), the two ideas of the construction. (1) In stage `K + 1`
announcing one's true payoff function is strictly dominant: whatever the other announcements
(before and after), announcing `uᵢ` instead of any `v ≠ uᵢ` in `U` raises `i`'s payoff by at
least `εB/n − δ > 0`. (2) No player wants to be the last to lie in the first `K` stages: if all
later announcements are truthful, announcing the true profile is strictly better than any
other. -/
theorem claim_10_5_k [Fintype N] (D : VSPEData N X) {B Dm : ℝ} (hC : D.Calibrated B Dm)
    {u : N → X → ℝ} (hu : u ∈ profileSet (N := N) (D.U : Set (X → ℝ))) :
    (∀ (i : N) (g r : List (VAct N X)), g.length = D.n * D.K + D.e i → ∀ v ∈ D.U, v ≠ u i →
      0 < D.ε * B / D.n - D.δ ∧
      D.ε * B / D.n - D.δ ≤ D.pay u i (g ++ Sum.inr (u i) :: r) - D.pay u i (g ++ Sum.inr v :: r))
    ∧ ∀ (g : List (VAct N X)), g ∈ D.form.H → g.length < D.n * D.K → ∀ p,
      p ∈ profileSet (N := N) (D.U : Set (X → ℝ)) → p ≠ u →
      D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl p])) <
        D.pay u (D.form.player g) (D.comp u (g ++ [Sum.inl u])) := by
  refine ⟨fun i g r hg v hv hvu => ⟨by linarith [hC.δ_lt], ?_⟩,
    fun g hg hgK p hp hpu =>
      D.pay_firstK hC.three_le hu hg hgK hp hpu hC.δ_pos hC.bound hC.K_large⟩
  have hst := D.pay_stageK1 u i g r hg hC.δ_pos.le v (u i)
  have hgain := hC.gain (u i) (hu i) v hv (Ne.symm hvu)
  have hn : (0 : ℝ) < D.n := by exact_mod_cast D.npos
  have h1 : D.ε / D.n * B ≤ D.ε / D.n * ((D.piece (u i)).expect (u i) - D.sfine (u i) -
      ((D.piece v).expect (u i) - D.sfine v)) :=
    mul_le_mul_of_nonneg_left hgain (div_nonneg D.ε0 hn.le)
  have h2 : D.ε / D.n * B = D.ε * B / D.n := by ring
  linarith

/-! ### The printed statement is false (§5 E7(b)) -/

/-- The probabilities of `false` and `true` sum to one. -/
theorem Lottery.dist_false_add_true (L : Lottery Bool) : L.dist false + L.dist true = 1 := by
  have h := L.mass
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simpa [Fintype.sum_bool, add_comm] using h

/-- The payoff function `v = 1_{true}` on `C* = {false, true}`. -/
def vspeIndicator : Bool → ℝ := fun b => if b then 1 else 0

/-- **Proposition 193.1** (O&R, p. 193), as printed: FALSE. Take three players, `C* = {false,
true}`, `U = {v, v + 1}` with `v = 1_{true}` (finite, no member constant on `C*`) and `f(u) =
true` if `u₁ = v`, `false` otherwise. The profiles `(v, v, v)` and `(v + 1, v, v)` induce the
same preferences on `C` (192.1), hence the same games and the same subgame perfect
equilibria, but `f` differs on them; so for `ε < 1/2` no game form works. -/
theorem proposition_193_1_printed_false :
    ∃ (U : Set (Bool → ℝ)) (f : (Fin 3 → Bool → ℝ) → Bool), U.Finite ∧
      (∀ v ∈ U, ¬IsConstantOn v) ∧ ¬VirtuallySPEImplementable.{0, 0} U f := by
  classical
  set v := vspeIndicator
  set v' : Bool → ℝ := fun b => v b + 1
  have hvv : v ≠ v' := fun h => by
    have := congrFun h false
    simp [v', v, vspeIndicator] at this
  refine ⟨{v, v'}, fun u => if u 0 = v then true else false, Set.toFinite _, ?_, ?_⟩
  · rintro w (rfl | rfl) h
    · have := h true false
      simp [v, vspeIndicator] at this
    · have := h true false
      simp [v', v, vspeIndicator] at this
  · intro hI
    obtain ⟨A, Γ, hΓ⟩ := hI (1 / 4) (by norm_num)
    set u₁ : Fin 3 → Bool → ℝ := fun _ => v
    set u₂ : Fin 3 → Bool → ℝ := fun j => if j = 0 then v' else v
    have hu₁ : u₁ ∈ profileSet ({v, v'} : Set (Bool → ℝ)) := fun _ => Or.inl rfl
    have hu₂ : u₂ ∈ profileSet ({v, v'} : Set (Bool → ℝ)) := fun j => by
      by_cases hj : j = 0
      · simp [u₂, hj]
      · simp [u₂, hj]
    have heq : lfProfile u₂ = lfProfile u₁ := by
      rw [← lfProfile_add_const u₁ fun j => if j = 0 then 1 else 0]
      congr 1
      funext j x
      by_cases hj : j = 0 <;> simp [u₁, u₂, v', hj]
    have hgame : ∀ (p q : PrefProfile (Fin 3) (LFOutcome (Fin 3) Bool)) (hp : IsPrefProfile p)
        (hq : IsPrefProfile q), p = q → ∀ s : Profile Γ.form.Strategy,
        (inducedExtGame Γ p hp).IsSubgamePerfect s →
          (inducedExtGame Γ q hq).IsSubgamePerfect s := by
      rintro p q hp hq rfl s h
      exact h
    obtain ⟨s₁, -, hun₁, hp₁⟩ := hΓ u₁ hu₁
    obtain ⟨s₂, hs₂, -, hp₂⟩ := hΓ u₂ hu₂
    have e := hun₁ s₂ (hgame _ _ _ (isPrefProfile_lfProfile u₁) heq s₂ hs₂)
    rw [e] at hp₂
    have hf₁ : (if u₁ 0 = v then true else false) = true := by simp [u₁]
    have hf₂ : (if u₂ 0 = v then true else false) = false := by simp [u₂, Ne.symm hvv]
    beta_reduce at hp₁ hp₂
    rw [hf₁] at hp₁
    rw [hf₂] at hp₂
    have := Lottery.dist_false_add_true (Γ.outcome (Γ.form.outcome s₁)).1
    linarith

/-! ### A concrete instance of the hypotheses -/

/-- `1 − v`: the payoff function `1_{false}`. -/
def vspeIndicator' : Bool → ℝ := fun b => if b then 0 else 1

/-- **Proposition 193.1**, a concrete instance of its (corrected) hypotheses: `C* = {false,
true}`, `U = {1_{true}, 1_{false}}` (finite, no member constant, neither a positive affine
transformation of the other), so with three players every choice function is virtually
SPE-implementable. -/
theorem proposition_193_1_instance (f : (Fin 3 → Bool → ℝ) → Bool) :
    VirtuallySPEImplementable.{0, 0} ({vspeIndicator, vspeIndicator'} : Set (Bool → ℝ)) f := by
  refine proposition_193_1 (by simp) _ (Set.toFinite _) ?_ ?_ f
  · rintro w (rfl | rfl) h
    · have := h true false
      simp [vspeIndicator] at this
    · have := h true false
      simp [vspeIndicator'] at this
  · rintro w (rfl | rfl) w' (rfl | rfl) hne ⟨α, hα, β, h⟩
    · exact hne rfl
    · have h1 := h true
      have h2 := h false
      simp [vspeIndicator, vspeIndicator'] at h1 h2
      linarith
    · have h1 := h true
      have h2 := h false
      simp [vspeIndicator, vspeIndicator'] at h1 h2
      linarith
    · exact hne rfl

/-- Every probability of a lottery is at most one. -/
theorem Lottery.dist_le_one (L : Lottery X) (c : X) : L.dist c ≤ 1 := by
  classical
  have hm := L.mass
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
  simp only [smul_eq_mul, mul_one] at hm
  by_cases hc : c ∈ L.dist.support
  · rw [← hm]
    exact Finset.single_le_sum (fun x _ => L.nonneg x) hc
  · rw [Finsupp.notMem_support_iff.1 hc]
    norm_num

/-! ### Proposition 193.1 under the weaker hypothesis: separation with fines -/

/-- `v'` differs from `v` by a constant: `v' = v + β`. Then `v` and `v'` induce the same
preferences on `C` (192.1) (`lfProfile_add_const`). -/
def DiffersByConst (v v' : X → ℝ) : Prop := ∃ β : ℝ, ∀ x, v' x = v x + β

/-- Not differing by a constant is weaker than not being positive affine transformations of
each other (take `α = 1`). -/
theorem not_differsByConst_of_not_isPosAffine {v v' : X → ℝ} (h : ¬IsPosAffine v v') :
    ¬DiffersByConst v v' := fun ⟨β, hβ⟩ => h ⟨1, one_pos, β, fun x => by rw [hβ]; ring⟩

/-- The payoff `w(c) − m` of the consequence `c` together with the fine `m`. -/
def vspeFVal (w : X → ℝ) (o : X × ℝ) : ℝ := w o.1 - o.2

/-- **Separation with fines.** If `v'` does not differ from `v` by a constant (for instance
`v' = αv + β` with `α > 0`, `α ≠ 1`, or `v, v'` distinct constants), there are consequences
with fines `o₁, o₂ ∈ C* × ℝ` with `v(o₁) > v(o₂)` and `v'(o₂) > v'(o₁)`: take `x, y` with
`v(x) − v(y) ≠ v'(x) − v'(y)` and the fine halfway between the two differences. -/
theorem vspe_exists_fineSep {v v' : X → ℝ} (h : ¬DiffersByConst v v') :
    ∃ o₁ o₂ : X × ℝ, vspeFVal v o₂ < vspeFVal v o₁ ∧ vspeFVal v' o₁ < vspeFVal v' o₂ := by
  by_cases hX : Nonempty X
  swap
  · exact absurd ⟨0, fun x => absurd ⟨x⟩ hX⟩ h
  obtain ⟨x₀⟩ := hX
  obtain ⟨x, y, hxy⟩ : ∃ x y, v' x - v x ≠ v' y - v y := by
    by_contra hc
    push Not at hc
    exact h ⟨v' x₀ - v x₀, fun x => by linarith [hc x x₀]⟩
  have hab : v x - v y ≠ v' x - v' y := fun e => hxy (by linarith)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨(y, 0), (x, (v x - v y + (v' x - v' y)) / 2), ?_, ?_⟩ <;>
      simp only [vspeFVal] <;> linarith
  · refine ⟨(x, (v x - v y + (v' x - v' y)) / 2), (y, 0), ?_, ?_⟩ <;>
      simp only [vspeFVal] <;> linarith

/-- A family of separating consequences with fines for `U`: for distinct `v, v' ∈ U` the pair
`fsep v v' = (o₁, o₂)` satisfies `v(o₁) > v(o₂)` and `v'(o₂) > v'(o₁)`. -/
def IsFineSeparating (U : Set (X → ℝ)) (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) :
    Prop :=
  ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' →
    vspeFVal v (fsep v v').2 < vspeFVal v (fsep v v').1 ∧
      vspeFVal v' (fsep v v').1 < vspeFVal v' (fsep v v').2

/-- If no two distinct members of `U` differ by a constant, a separating family with fines
exists (`vspe_exists_fineSep`). -/
theorem exists_isFineSeparating [Nonempty X] (U : Set (X → ℝ))
    (hd : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v') :
    ∃ fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ), IsFineSeparating U fsep := by
  classical
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun v v' => if h : ∃ o₁ o₂ : X × ℝ, vspeFVal v o₂ < vspeFVal v o₁ ∧
      vspeFVal v' o₁ < vspeFVal v' o₂ then (h.choose, h.choose_spec.choose)
      else ((x₀, 0), (x₀, 0)), ?_⟩
  intro v hv v' hv' hne
  have h := vspe_exists_fineSep (hd v hv v' hv' hne)
  simp only [h, ↓reduceDIte]
  exact h.choose_spec.choose_spec

open Classical in
/-- `O*(w, v, v')`: the member of `fsep v v'` preferred by `w` (ties to the first), the analogue
of `L*` with fines. -/
noncomputable def vspeOstar (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w v v' : X → ℝ) :
    X × ℝ :=
  if vspeFVal w (fsep v v').2 ≤ vspeFVal w (fsep v v').1 then (fsep v v').1 else (fsep v v').2

/-- `w(O*(w, v, v')) ≥ w(O*(w', v, v'))`. -/
theorem vspeOstar_le (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w w' v v' : X → ℝ) :
    vspeFVal w (vspeOstar fsep w' v v') ≤ vspeFVal w (vspeOstar fsep w v v') := by
  unfold vspeOstar
  split_ifs <;> linarith

/-- For a separating family and distinct `w, w' ∈ U`, `w(O*(w, w, w')) > w(O*(w', w, w'))`. -/
theorem vspeOstar_lt {U : Set (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    (hs : IsFineSeparating U fsep) {w w' : X → ℝ} (hw : w ∈ U) (hw' : w' ∈ U) (hne : w ≠ w') :
    vspeFVal w (vspeOstar fsep w' w w') < vspeFVal w (vspeOstar fsep w w w') := by
  obtain ⟨h1, h2⟩ := hs w hw w' hw' hne
  unfold vspeOstar
  simp only [h1.le, not_le.mpr h2, ↓reduceIte]
  exact h1

/-- The stage-`K + 1` lottery with fines: the average over `W` of the consequence of
`O*(w, v, v')`; `[c*]` if `W = ∅`. -/
noncomputable def vspeFPiece (U : Finset (X → ℝ))
    (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (cstar : X) (w : X → ℝ) : Lottery X :=
  if hW : (vspeW U).Nonempty then
    Lottery.mix (vspeW U) (fun _ => 1 / ((vspeW U).card : ℝ))
      (fun x => Lottery.pure (vspeOstar fsep w x.1 x.2).1) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hW.card_pos.ne'])
  else Lottery.pure cstar

/-- The stage-`K + 1` fine: the average over `W` of the fine of `O*(w, v, v')`. -/
noncomputable def vspeFFine (U : Finset (X → ℝ))
    (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w : X → ℝ) : ℝ :=
  1 / ((vspeW U).card : ℝ) * ∑ x ∈ vspeW U, (vspeOstar fsep w x.1 x.2).2

/-- The average gain of a player with payoff function `w` from announcing `w` rather than `w'`
in stage `K + 1`, with fines. -/
noncomputable def vspeFGain (U : Finset (X → ℝ))
    (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) (w w' : X → ℝ) : ℝ :=
  1 / ((vspeW U).card : ℝ) * ∑ y ∈ vspeW U,
    (vspeFVal w (vspeOstar fsep w y.1 y.2) - vspeFVal w (vspeOstar fsep w' y.1 y.2))

/-- The payoff difference of the stage-`K + 1` menu is the average gain. -/
theorem vspeFPiece_sub {U : Finset (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    {cstar : X} (hW : (vspeW U).Nonempty) (w w' : X → ℝ) :
    (vspeFPiece U fsep cstar w).expect w - vspeFFine U fsep w -
        ((vspeFPiece U fsep cstar w').expect w - vspeFFine U fsep w') =
      vspeFGain U fsep w w' := by
  simp only [vspeFPiece, hW, ↓reduceDIte, Lottery.expect_mix, Lottery.expect_pure, vspeFFine,
    vspeFGain, vspeFVal, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The average gain from announcing the true payoff function is positive. -/
theorem vspeFGain_pos {U : Finset (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    (hs : IsFineSeparating (U : Set (X → ℝ)) fsep) {w w' : X → ℝ} (hw : w ∈ U) (hw' : w' ∈ U)
    (hne : w ≠ w') : 0 < vspeFGain U fsep w w' := by
  have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
  have hc : (0 : ℝ) < (vspeW U).card := by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  unfold vspeFGain
  refine mul_pos (by positivity) (Finset.sum_pos'
    (fun y _ => sub_nonneg.2 (vspeOstar_le fsep w w' y.1 y.2))
    ⟨(w, w'), hmem, sub_pos.2 (vspeOstar_lt hs (by exact_mod_cast hw) (by exact_mod_cast hw')
      hne)⟩)

/-- `B` with fines: the minimum over `W` of the average gain; `1` if `W = ∅`. -/
noncomputable def vspeFB (U : Finset (X → ℝ)) (fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)) :
    ℝ :=
  if hW : (vspeW U).Nonempty then (vspeW U).inf' hW fun y => vspeFGain U fsep y.1 y.2 else 1

/-- The analogue of `claim_10_5_e` with fines: `B > 0` bounds the gain of every player from
announcing his true payoff function rather than any other member of `U` in stage `K + 1`. -/
theorem vspeFB_spec {U : Finset (X → ℝ)} {fsep : (X → ℝ) → (X → ℝ) → (X × ℝ) × (X × ℝ)}
    (cstar : X) (hs : IsFineSeparating (U : Set (X → ℝ)) fsep) :
    0 < vspeFB U fsep ∧ ∀ w ∈ U, ∀ w' ∈ U, w ≠ w' →
      vspeFB U fsep ≤ (vspeFPiece U fsep cstar w).expect w - vspeFFine U fsep w -
        ((vspeFPiece U fsep cstar w').expect w - vspeFFine U fsep w') := by
  refine ⟨?_, fun w hw w' hw' hne => ?_⟩
  · unfold vspeFB
    split_ifs with hW
    · rw [Finset.lt_inf'_iff]
      intro y hy
      obtain ⟨h1, h2, h3⟩ := mem_vspeW.1 hy
      exact vspeFGain_pos hs h1 h2 h3
    · exact one_pos
  · have hmem : (w, w') ∈ vspeW U := mem_vspeW.2 ⟨hw, hw', hne⟩
    have hW : (vspeW U).Nonempty := ⟨_, hmem⟩
    rw [vspeFPiece_sub hW]
    have hB : vspeFB U fsep = (vspeW U).inf' hW fun y => vspeFGain U fsep y.1 y.2 := by
      unfold vspeFB
      simp only [hW, ↓reduceDIte]
    rw [hB]
    exact Finset.inf'_le _ hmem

/-- The construction of the proof of Proposition 193.1 with the stage-`K + 1` menu of
consequences with fines: if no two distinct members of `U` differ by a constant, for every
`ε > 0` there are calibrated data with `U`, `f` the given ones and `ε_D ≤ ε`. -/
theorem exists_calibrated_fines [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Finset (X → ℝ)) (hd : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v')
    (f : (N → X → ℝ) → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : VSPEData N X) (B Dm : ℝ), D.U = U ∧ D.f = f ∧ D.ε ≤ ε ∧ D.Calibrated B Dm := by
  obtain ⟨fsep, hs⟩ := exists_isFineSeparating (U : Set (X → ℝ)) hd
  set ε₀ := min ε (1 / 2) with hε₀
  have hε₀p : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set cstar : X := Classical.arbitrary X
  obtain ⟨hB, hgain⟩ := vspeFB_spec cstar hs
  have hn : 0 < Fintype.card N := by omega
  obtain ⟨δ, hδ, hδB, K, hK, hKl⟩ := claim_10_5_g (Dm := vspeD U f cstar) hε₀p hB hn
  refine ⟨⟨Fintype.card N, Fintype.equivFin N, hn, K, hK, ε₀, hε₀p.le, hε₀1, δ, U, f, cstar,
    vspeFPiece U fsep cstar, vspeFFine U fsep⟩, vspeFB U fsep, vspeD U f cstar, rfl, rfl,
    min_le_left _ _, ⟨hN, hδ, hδB, hgain, ?_, hKl⟩⟩
  intro w hw c hcm c' hcm'
  exact le_vspeD hw hcm hcm'

/-- **Proposition 193.1** (O&R, p. 193), under the sharp hypothesis. Let `C` be given by
(192.1), `|N| ≥ 3`, `P = Uᴺ` with `U` a finite set of payoff functions on `C*` no two distinct
members of which differ by a constant (members may be constant, and may be positive affine
transformations `αv + β`, `α ≠ 1`, of each other: fines enter `C` with weight one, so such
members induce different preferences on `C`). Then every choice function `f : P → C*` is
virtually SPE-implementable. The game form is that of the book's proof with the stage-`K + 1`
lotteries `L*` replaced by consequences with fines `O*` (`vspe_exists_fineSep`). The
hypothesis cannot be weakened: `proposition_193_1_sharp_converse`, `proposition_193_1_iff`. -/
theorem proposition_193_1_sharp [Fintype N] [Nonempty X] (hN : 3 ≤ Fintype.card N)
    (U : Set (X → ℝ)) (hUf : U.Finite) (hd : ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v')
    (f : (N → X → ℝ) → X) : VirtuallySPEImplementable U f := by
  intro ε hε
  have hUe : ((hUf.toFinset : Finset (X → ℝ)) : Set (X → ℝ)) = U := hUf.coe_toFinset
  obtain ⟨D, B, Dm, hDU, hDf, hDε, hC⟩ := exists_calibrated_fines hN hUf.toFinset
    (fun v hv v' hv' => hd v (hUf.mem_toFinset.1 hv) v' (hUf.mem_toFinset.1 hv')) f hε
  refine ⟨VAct N X, D.gameForm, fun u hu => ?_⟩
  have hu' : u ∈ profileSet (N := N) (D.U : Set (X → ℝ)) := by rw [hDU, hUe]; exact hu
  refine ⟨D.truthProfile hu', D.truthProfile_isSubgamePerfect hC hu',
    fun t ht => D.eq_truthProfile hC hu' t ht, ?_⟩
  have := D.truthProfile_prob hC.three_le hu'
  rw [hDf] at this
  exact le_trans (by linarith) this

/-- Two distinct consequences have total probability at most one. -/
theorem Lottery.dist_add_le_one (L : Lottery X) {x y : X} (hxy : x ≠ y) :
    L.dist x + L.dist y ≤ 1 := by
  classical
  have hm := L.mass
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
  simp only [smul_eq_mul, mul_one] at hm
  have hsub : L.dist.support ⊆ L.dist.support ∪ {x, y} := Finset.subset_union_left
  have h1 : ∑ c ∈ L.dist.support ∪ {x, y}, L.dist c = 1 := by
    rw [← hm]
    exact (Finset.sum_subset hsub fun c _ hc => Finsupp.notMem_support_iff.1 hc).symm
  have h2 : ∑ c ∈ ({x, y} : Finset X), L.dist c ≤ ∑ c ∈ L.dist.support ∪ {x, y}, L.dist c :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun c _ _ => L.nonneg c
  rw [Finset.sum_pair hxy] at h2
  linarith

/-- **Proposition 193.1**: the sharp hypothesis cannot be weakened. If `U` contains distinct
`v` and `v' = v + β` and `C*` has two distinct members `x, y`, the choice function `f(u) = x`
if `u_{i₀} = v` and `y` otherwise is not virtually SPE-implementable: the profiles `(v, …, v)`
and `(v', v, …, v)` induce the same preferences on `C`, hence the same subgame perfect
equilibria, but `f` differs on them (for `ε < 1/2`, whatever the game form). This generalises
`proposition_193_1_printed_false`. -/
theorem proposition_193_1_sharp_converse [Nonempty N] {x y : X} (hxy : x ≠ y)
    {U : Set (X → ℝ)} {v v' : X → ℝ} (hv : v ∈ U) (hv' : v' ∈ U) (hne : v ≠ v')
    (hd : DiffersByConst v v') :
    ∃ f : (N → X → ℝ) → X, ¬VirtuallySPEImplementable U f := by
  classical
  obtain ⟨β, hβ⟩ := hd
  set i₀ : N := Classical.arbitrary N
  refine ⟨fun u => if u i₀ = v then x else y, fun hI => ?_⟩
  obtain ⟨A, Γ, hΓ⟩ := hI (1 / 4) (by norm_num)
  set u₁ : N → X → ℝ := fun _ => v
  set u₂ : N → X → ℝ := fun j => if j = i₀ then v' else v
  have hu₁ : u₁ ∈ profileSet (N := N) U := fun _ => hv
  have hu₂ : u₂ ∈ profileSet (N := N) U := fun j => by
    by_cases hj : j = i₀
    · simp only [u₂, hj, ↓reduceIte]; exact hv'
    · simp only [u₂, hj, ↓reduceIte]; exact hv
  have heq : lfProfile u₂ = lfProfile u₁ := by
    rw [← lfProfile_add_const u₁ fun j => if j = i₀ then β else 0]
    congr 1
    funext j z
    by_cases hj : j = i₀
    · simp [u₁, u₂, hj, hβ]
    · simp [u₁, u₂, hj]
  have hgame : ∀ (p q : PrefProfile N (LFOutcome N X)) (hp : IsPrefProfile p)
      (hq : IsPrefProfile q), p = q → ∀ s : Profile Γ.form.Strategy,
      (inducedExtGame Γ p hp).IsSubgamePerfect s →
        (inducedExtGame Γ q hq).IsSubgamePerfect s := by
    rintro p q hp hq rfl s h
    exact h
  obtain ⟨s₁, -, hun₁, hp₁⟩ := hΓ u₁ hu₁
  obtain ⟨s₂, hs₂, -, hp₂⟩ := hΓ u₂ hu₂
  have e := hun₁ s₂ (hgame _ _ _ (isPrefProfile_lfProfile u₁) heq s₂ hs₂)
  rw [e] at hp₂
  have hf₁ : (if u₁ i₀ = v then x else y) = x := by simp [u₁]
  have hf₂ : (if u₂ i₀ = v then x else y) = y := by simp [u₂, Ne.symm hne]
  beta_reduce at hp₁ hp₂
  rw [hf₁] at hp₁
  rw [hf₂] at hp₂
  have := Lottery.dist_add_le_one (Γ.outcome (Γ.form.outcome s₁)).1 hxy
  linarith

/-- **Proposition 193.1**, the characterisation. With `|N| ≥ 3`, `U` finite and `C*` having two
distinct members, every choice function on `Uᴺ` is virtually SPE-implementable iff no two
distinct members of `U` differ by a constant. -/
theorem proposition_193_1_iff [Fintype N] (hN : 3 ≤ Fintype.card N) {x y : X} (hxy : x ≠ y)
    (U : Set (X → ℝ)) (hUf : U.Finite) :
    (∀ f : (N → X → ℝ) → X, VirtuallySPEImplementable U f) ↔
      ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → ¬DiffersByConst v v' := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun h v hv v' hv' hne hd => ?_, fun hd f => proposition_193_1_sharp hN U hUf hd f⟩
  obtain ⟨f, hf⟩ := proposition_193_1_sharp_converse (N := N) hxy hv hv' hne hd
  exact hf (h f)

/-- `2 · 1_{true}`, a positive affine transformation of `1_{true}` that does not differ from it
by a constant. -/
def vspeIndicatorTwo : Bool → ℝ := fun b => if b then 2 else 0

/-- **Proposition 193.1**, an instance covered by `proposition_193_1_sharp` but not by
`proposition_193_1`: `U = {1_{true}, 2 · 1_{true}}` on `C* = {false, true}`; the two members are
positive affine transformations of each other, yet with three players every choice function is
virtually SPE-implementable. -/
theorem proposition_193_1_sharp_instance (f : (Fin 3 → Bool → ℝ) → Bool) :
    IsPosAffine vspeIndicator vspeIndicatorTwo ∧
      VirtuallySPEImplementable.{0, 0} ({vspeIndicator, vspeIndicatorTwo} : Set (Bool → ℝ)) f := by
  refine ⟨⟨2, two_pos, 0, fun b => by cases b <;> simp [vspeIndicator, vspeIndicatorTwo]⟩,
    proposition_193_1_sharp (by simp) _ (Set.toFinite _) ?_ f⟩
  rintro w (rfl | rfl) w' (rfl | rfl) hne ⟨β, h⟩
  · exact hne rfl
  · have h1 := h true
    have h2 := h false
    simp [vspeIndicator, vspeIndicatorTwo] at h1 h2
    linarith
  · have h1 := h true
    have h2 := h false
    simp [vspeIndicator, vspeIndicatorTwo] at h1 h2
    linarith
  · exact hne rfl

end OR.Implementation

set_option linter.style.longLine false
#print axioms OR.Implementation.PrefProfile
#print axioms OR.Implementation.IsPrefProfile
#print axioms OR.Implementation.allProfiles
#print axioms OR.Implementation.ChoiceRule
#print axioms OR.Implementation.IsChoiceFunction
#print axioms OR.Implementation.claim_10_2_a
#print axioms OR.Implementation.StrategicGameForm
#print axioms OR.Implementation.inducedGame
#print axioms OR.Implementation.claim_10_2_b
#print axioms OR.Implementation.ExtGameForm
#print axioms OR.Implementation.ExtGameForm.mk
#print axioms OR.Implementation.ExtGameForm.form
#print axioms OR.Implementation.ExtGameForm.outcome
#print axioms OR.Implementation.inducedExtGame
#print axioms OR.Implementation.claim_10_2_c
#print axioms OR.Implementation.Environment
#print axioms OR.Implementation.Environment.mk
#print axioms OR.Implementation.Environment.finite_players
#print axioms OR.Implementation.Environment.two_le_card
#print axioms OR.Implementation.Environment.profiles
#print axioms OR.Implementation.Environment.isPrefProfile
#print axioms OR.Implementation.GameFormSet
#print axioms OR.Implementation.allGameForms
#print axioms OR.Implementation.SolutionConcept
#print axioms OR.Implementation.ExtSolutionConcept
#print axioms OR.Implementation.IsDSE
#print axioms OR.Implementation.definition_181_1
#print axioms OR.Implementation.isDSE_iff_isWeaklyDominantAction
#print axioms OR.Implementation.isDSE_iff_update
#print axioms OR.Implementation.claim_10_3_a
#print axioms OR.Implementation.basicIndifferentGame
#print axioms OR.Implementation.claim_10_3_b
#print axioms OR.Implementation.dseSet
#print axioms OR.Implementation.nashSet
#print axioms OR.Implementation.mem_dseSet_iff
#print axioms OR.Implementation.mem_nashSet_iff
#print axioms OR.Implementation.mem_dseSet_iff_update
#print axioms OR.Implementation.mem_nashSet_iff_update
#print axioms OR.Implementation.dseSet_subset_nashSet
#print axioms OR.Implementation.dse
#print axioms OR.Implementation.nash
#print axioms OR.Implementation.speSet
#print axioms OR.Implementation.extNashSet
#print axioms OR.Implementation.mem_speSet_iff
#print axioms OR.Implementation.mem_extNashSet_iff
#print axioms OR.Implementation.spe
#print axioms OR.Implementation.extNash
#print axioms OR.Implementation.SImplements
#print axioms OR.Implementation.SImplementable
#print axioms OR.Implementation.definition_179_1
#print axioms OR.Implementation.ExtSImplements
#print axioms OR.Implementation.ExtSImplementable
#print axioms OR.Implementation.definition_179_1_ext
#print axioms OR.Implementation.IsDSEImplementable
#print axioms OR.Implementation.IsNashImplementable
#print axioms OR.Implementation.constForm
#print axioms OR.Implementation.definition_179_1_const
#print axioms OR.Implementation.truthProfile
#print axioms OR.Implementation.TruthfullySImplements
#print axioms OR.Implementation.TruthfullySImplementable
#print axioms OR.Implementation.definition_179_2
#print axioms OR.Implementation.IsTruthfullyDSEImplementable
#print axioms OR.Implementation.IsTruthfullyNashImplementable
#print axioms OR.Implementation.inducedRule
#print axioms OR.Implementation.claim_10_1_a
#print axioms OR.Implementation.sImplements_unique
#print axioms OR.Implementation.Environment.full
#print axioms OR.Implementation.indifferentProfile
#print axioms OR.Implementation.isPrefProfile_indifferentProfile
#print axioms OR.Implementation.claim_10_2_d
#print axioms OR.Implementation.basicPrefTrue
#print axioms OR.Implementation.basicP
#print axioms OR.Implementation.basicI
#print axioms OR.Implementation.basicT
#print axioms OR.Implementation.basicPrefTrue_isPrefProfile
#print axioms OR.Implementation.basicP_isPrefProfile
#print axioms OR.Implementation.basicPrefTrue_false_true
#print axioms OR.Implementation.basicForm1
#print axioms OR.Implementation.basicForm2
#print axioms OR.Implementation.basicForm3
#print axioms OR.Implementation.basicRule2
#print axioms OR.Implementation.claim_10_2_e_truthful_not_implements
#print axioms OR.Implementation.claim_10_2_e_implements_not_truthful
#print axioms OR.Implementation.claim_10_2_e_unattained
#print axioms OR.Implementation.claim_10_2_e
#print axioms OR.Implementation.IsDictatorial
#print axioms OR.Implementation.dictatorTop
#print axioms OR.Implementation.claim_10_3_c
#print axioms OR.Implementation.typeProfile
#print axioms OR.Implementation.isPrefProfile_typeProfile
#print axioms OR.Implementation.isNashAt_iff
#print axioms OR.Implementation.fullyImplementsInNash_iff
#print axioms OR.Implementation.sImplements_nash_iff
#print axioms OR.Implementation.isDominantStrategyEquilibrium_iff
#print axioms OR.Implementation.isDictatorial_iff_dictatorial
#print axioms OR.Implementation.domSet
#print axioms OR.Implementation.mem_dseSet_iff_domSet
#print axioms OR.Implementation.claim_10_3_d
#print axioms OR.Implementation.domSet_nonempty
#print axioms OR.Implementation.outcome_mem_of_domSet
#print axioms OR.Implementation.others_map_eq
#print axioms OR.Implementation.lemma_181_4_a
#print axioms OR.Implementation.PrefRel
#print axioms OR.Implementation.reportProfile
#print axioms OR.Implementation.lemma_181_4_b
#print axioms OR.Implementation.xorForm
#print axioms OR.Implementation.dseSet_xorForm
#print axioms OR.Implementation.lemma_181_4_a_printed_false
#print axioms OR.Implementation.lemma_181_4_b_printed_false
#print axioms OR.Implementation.claim_10_3_e
#print axioms OR.Implementation.secondRule
#print axioms OR.Implementation.top_unique
#print axioms OR.Implementation.second_unique
#print axioms OR.Implementation.claim_10_3_f
#print axioms OR.Implementation.claim_10_3_f_instance
#print axioms OR.Implementation.basicRuleG
#print axioms OR.Implementation.basicFormG
#print axioms OR.Implementation.basicFormStar
#print axioms OR.Implementation.prefTrueRel
#print axioms OR.Implementation.claim_10_3_g
#print axioms OR.Implementation.dseSet_outcome_eq
#print axioms OR.Implementation.exercise_182_1
#print axioms OR.Implementation.unanimousTopRule
#print axioms OR.Implementation.exercise_183_1
#print axioms OR.Implementation.IsStrategyProof
#print axioms OR.Implementation.isPrefProfile_update
#print axioms OR.Implementation.sp_single_change
#print axioms OR.Implementation.sp_change_all
#print axioms OR.Implementation.topStrict
#print axioms OR.Implementation.topStrict_mem
#print axioms OR.Implementation.topStrict_isPreference
#print axioms OR.Implementation.topStrict_top
#print axioms OR.Implementation.topStrict_strict
#print axioms OR.Implementation.lexRefine
#print axioms OR.Implementation.lexRefine_le
#print axioms OR.Implementation.lexRefine_mem
#print axioms OR.Implementation.lexRefine_top_strict
#print axioms OR.Implementation.noIncentive_of_isStrategyProof
#print axioms OR.Implementation.gs_weak
#print axioms OR.Implementation.lemma_182_2
#print axioms OR.Implementation.lemma_182_2_instance
#print axioms OR.Implementation.IsProductSelection
#print axioms OR.Implementation.selRule
#print axioms OR.Implementation.selRule_mem
#print axioms OR.Implementation.selRule_isStrategyProof
#print axioms OR.Implementation.exists_productSelection
#print axioms OR.Implementation.exists_productSelection_eq
#print axioms OR.Implementation.claim_10_3_h
#print axioms OR.Implementation.dictatorForm
#print axioms OR.Implementation.dictatorForm_implements
#print axioms OR.Implementation.boolPrefTrue
#print axioms OR.Implementation.boolPrefFalse
#print axioms OR.Implementation.badSelection
#print axioms OR.Implementation.claim_10_3_h_printed_false
#print axioms OR.Implementation.topWeak
#print axioms OR.Implementation.topWeak_isPreference
#print axioms OR.Implementation.dictator_eq_of_agree_off
#print axioms OR.Implementation.proposition_181_2
#print axioms OR.Implementation.proposition_181_2_instance
#print axioms OR.Implementation.med3
#print axioms OR.Implementation.medForm
#print axioms OR.Implementation.medRule
#print axioms OR.Implementation.natProfile
#print axioms OR.Implementation.natProfile_mem
#print axioms OR.Implementation.mem_dseSet_medForm
#print axioms OR.Implementation.medRule_natProfile
#print axioms OR.Implementation.medRule_singleton
#print axioms OR.Implementation.proposition_181_2_printed_false
#print axioms OR.Implementation.GrovesOutcome
#print axioms OR.Implementation.grovesUtil
#print axioms OR.Implementation.grovesProfile
#print axioms OR.Implementation.grovesProfiles
#print axioms OR.Implementation.grovesProfile_apply
#print axioms OR.Implementation.isPrefProfile_grovesProfile
#print axioms OR.Implementation.grovesProfile_injective
#print axioms OR.Implementation.claim_10_3_i
#print axioms OR.Implementation.reportedType
#print axioms OR.Implementation.grovesProfile_reportedType
#print axioms OR.Implementation.reportedType_grovesProfile
#print axioms OR.Implementation.grovesRule
#print axioms OR.Implementation.grovesRule_apply
#print axioms OR.Implementation.grovesRule_isChoiceFunction
#print axioms OR.Implementation.grovesDecision
#print axioms OR.Implementation.othersSum
#print axioms OR.Implementation.grovesPayment
#print axioms OR.Implementation.grovesForm
#print axioms OR.Implementation.grovesDecision_eq_true_iff
#print axioms OR.Implementation.othersSum_update
#print axioms OR.Implementation.sum_eq_add_othersSum
#print axioms OR.Implementation.grovesUtil_update
#print axioms OR.Implementation.claim_10_3_k
#print axioms OR.Implementation.grovesProfile_apply_eq
#print axioms OR.Implementation.othersSum_single
#print axioms OR.Implementation.GrovesStrategyProof
#print axioms OR.Implementation.OwnTypeTruthfullyDSE
#print axioms OR.Implementation.IsGrovesRule
#print axioms OR.Implementation.mem_dseSet_of_grovesStrategyProof
#print axioms OR.Implementation.ownTypeTruthfullyDSE_iff
#print axioms OR.Implementation.grovesVal
#print axioms OR.Implementation.grovesEncode
#print axioms OR.Implementation.qlU_grovesEncode
#print axioms OR.Implementation.sum_grovesVal
#print axioms OR.Implementation.sum_erase_grovesVal
#print axioms OR.Implementation.grovesVal_efficient
#print axioms OR.Implementation.grovesTransfer_eq
#print axioms OR.Implementation.proposition_184_2_mwg
#print axioms OR.Implementation.grovesStrategyProof_iff_mwg
#print axioms OR.Implementation.grovesDecision_eq_of_iff
#print axioms OR.Implementation.grovesForm_outcome_eq
#print axioms OR.Implementation.proposition_184_2
#print axioms OR.Implementation.proposition_184_2_ownType
#print axioms OR.Implementation.proposition_184_2_instance
#print axioms OR.Implementation.grovesTIOVal
#print axioms OR.Implementation.grovesTIOCost
#print axioms OR.Implementation.grovesTIO_optimal
#print axioms OR.Implementation.grovesUtil_eq_grovesUtility
#print axioms OR.Implementation.proposition_184_2_tio
#print axioms OR.Implementation.grovesForm_dseSet_eq
#print axioms OR.Implementation.proposition_184_2_dse_implements
#print axioms OR.Implementation.selfReportForm
#print axioms OR.Implementation.truthfullySImplements_selfReportForm
#print axioms OR.Implementation.proposition_184_2_literal
#print axioms OR.Implementation.grovesValExt
#print axioms OR.Implementation.exercise_185_1
#print axioms OR.Implementation.isGrovesRule_iff_neg
#print axioms OR.Implementation.grovesStrategyProof_of_sImplements
#print axioms OR.Implementation.claim_10_3_j
#print axioms OR.Implementation.claim_10_3_l
#print axioms OR.Implementation.literalOutcome
#print axioms OR.Implementation.literalForm
#print axioms OR.Implementation.literalRule
#print axioms OR.Implementation.grovesUtil_literalOutcome_zero
#print axioms OR.Implementation.grovesUtil_literalOutcome_one
#print axioms OR.Implementation.literalRule_not_groves
#print axioms OR.Implementation.exercise_185_1_printed_false
#print axioms OR.Implementation.nashRevForm
#print axioms OR.Implementation.nashRevForm_update
#print axioms OR.Implementation.claim_10_4_a
#print axioms OR.Implementation.lemma_185_2
#print axioms OR.Implementation.lemma_185_2_iff
#print axioms OR.Implementation.nashPennies
#print axioms OR.Implementation.nashPennies_isPrefProfile
#print axioms OR.Implementation.nashSet_xorForm_pennies
#print axioms OR.Implementation.lemma_185_2_printed_false
#print axioms OR.Implementation.nashBoth
#print axioms OR.Implementation.nashBoth_isPrefProfile
#print axioms OR.Implementation.nashBothP
#print axioms OR.Implementation.nashBothRule
#print axioms OR.Implementation.nashBothRule_eq
#print axioms OR.Implementation.nashBothForm
#print axioms OR.Implementation.mem_nashSet_nashBothForm
#print axioms OR.Implementation.nashBothForm_implements
#print axioms OR.Implementation.nashBothSel
#print axioms OR.Implementation.nashBoth_true_cond
#print axioms OR.Implementation.nashBoth_false_cond
#print axioms OR.Implementation.nashBothSel_spec
#print axioms OR.Implementation.claim_10_4_b
#print axioms OR.Implementation.IsMonotonic
#print axioms OR.Implementation.definition_186_1
#print axioms OR.Implementation.claim_10_4_d
#print axioms OR.Implementation.isMonotonic_range_iff
#print axioms OR.Implementation.weakPareto
#print axioms OR.Implementation.claim_10_4_e
#print axioms OR.Implementation.weakPareto_typeProfile
#print axioms OR.Implementation.someFavourite
#print axioms OR.Implementation.claim_10_4_f
#print axioms OR.Implementation.claim_10_4_g
#print axioms OR.Implementation.proposition_186_2
#print axioms OR.Implementation.proposition_186_2_mwg
#print axioms OR.Implementation.rankProfile
#print axioms OR.Implementation.rankProfile_isPrefProfile
#print axioms OR.Implementation.solomonTheta
#print axioms OR.Implementation.solomonTheta'
#print axioms OR.Implementation.solomonP
#print axioms OR.Implementation.solomonRule
#print axioms OR.Implementation.solomonRule_theta
#print axioms OR.Implementation.solomonRule_theta'
#print axioms OR.Implementation.example_186_3
#print axioms OR.Implementation.HasNoVetoPower
#print axioms OR.Implementation.definition_187_1
#print axioms OR.Implementation.hasNoVetoPower_range_iff
#print axioms OR.Implementation.RepulloMsg
#print axioms OR.Implementation.repulloOutcome
#print axioms OR.Implementation.repulloForm
#print axioms OR.Implementation.repullo_rule1
#print axioms OR.Implementation.repulloForm_outcome
#print axioms OR.Implementation.repullo_rule2
#print axioms OR.Implementation.claim_10_4_h
#print axioms OR.Implementation.repullo_win
#print axioms OR.Implementation.claim_10_4_i
#print axioms OR.Implementation.claim_10_4_j
#print axioms OR.Implementation.proposition_187_2
#print axioms OR.Implementation.repulloForm_implements
#print axioms OR.Implementation.proposition_187_2_mwg
#print axioms OR.Implementation.maskinIndiffP
#print axioms OR.Implementation.claim_10_4_i_printed_false
#print axioms OR.Implementation.ownTheta
#print axioms OR.Implementation.ownTheta'
#print axioms OR.Implementation.ownP
#print axioms OR.Implementation.ownRule
#print axioms OR.Implementation.ownRule_theta
#print axioms OR.Implementation.ownRule_theta'
#print axioms OR.Implementation.ownP_isPrefProfile
#print axioms OR.Implementation.ownRule_monotonic
#print axioms OR.Implementation.ownRule_noVeto
#print axioms OR.Implementation.claim_10_4_c
#print axioms OR.Implementation.proposition_187_2_instance
#print axioms OR.Implementation.claim_10_4_l
#print axioms OR.Implementation.claim_10_4_k
#print axioms OR.Implementation.claim_10_4_k_instance
#print axioms OR.Implementation.WantsObject
#print axioms OR.Implementation.ShunsObject
#print axioms OR.Implementation.yesNoOutcome
#print axioms OR.Implementation.yesNoForm
#print axioms OR.Implementation.yesNoForm_outcome
#print axioms OR.Implementation.yesNoOutcome_eq
#print axioms OR.Implementation.yesNoOutcome_all_false
#print axioms OR.Implementation.yesNoOutcome_spec
#print axioms OR.Implementation.yesNoOutcome_le
#print axioms OR.Implementation.example_189_1
#print axioms OR.Implementation.yesNoIndiff
#print axioms OR.Implementation.example_189_1_printed_false
#print axioms OR.Implementation.yesNoP
#print axioms OR.Implementation.wantsRule
#print axioms OR.Implementation.wantsRule_eq
#print axioms OR.Implementation.example_189_1_implements
#print axioms OR.Implementation.yesNoProfile
#print axioms OR.Implementation.yesNoProfile_mem
#print axioms OR.Implementation.claim_10_4_m
#print axioms OR.Implementation.NamedByAllBut
#print axioms OR.Implementation.nameNumberOutcome
#print axioms OR.Implementation.nameNumberForm
#print axioms OR.Implementation.nameNumberForm_outcome
#print axioms OR.Implementation.namedByAllBut_unique
#print axioms OR.Implementation.nameNumberOutcome_consensus
#print axioms OR.Implementation.nameNumberOutcome_number
#print axioms OR.Implementation.example_189_1_ii_equilibrium
#print axioms OR.Implementation.nameNumber_grab
#print axioms OR.Implementation.example_189_1_ii_outcome
#print axioms OR.Implementation.privP
#print axioms OR.Implementation.example_189_1_ii
#print axioms OR.Implementation.privEx
#print axioms OR.Implementation.privExAction
#print axioms OR.Implementation.privEx_mem
#print axioms OR.Implementation.example_189_1_ii_printed_false
#print axioms OR.Implementation.privProfile
#print axioms OR.Implementation.privProfile_mem
#print axioms OR.Implementation.claim_10_4_m_not_implements
#print axioms OR.Implementation.FineOutcome
#print axioms OR.Implementation.finePay
#print axioms OR.Implementation.fineProfile
#print axioms OR.Implementation.fineTable
#print axioms OR.Implementation.fineForm
#print axioms OR.Implementation.mem_nashSet_fin_two
#print axioms OR.Implementation.fine_mem_nashSet_iff
#print axioms OR.Implementation.example_190_1_nash
#print axioms OR.Implementation.claim_10_4_n
#print axioms OR.Implementation.fineProfile_ne
#print axioms OR.Implementation.fineP
#print axioms OR.Implementation.fineRule
#print axioms OR.Implementation.fineRule_zero
#print axioms OR.Implementation.fineRule_one
#print axioms OR.Implementation.example_190_1_monotonic
#print axioms OR.Implementation.claim_10_4_o
#print axioms OR.Implementation.example_190_1
#print axioms OR.Implementation.ex191Theta
#print axioms OR.Implementation.ex191Theta'
#print axioms OR.Implementation.ex191P
#print axioms OR.Implementation.ex191Rule
#print axioms OR.Implementation.ex191Rule_theta
#print axioms OR.Implementation.ex191Rule_theta'
#print axioms OR.Implementation.exercise_191_1_monotonic
#print axioms OR.Implementation.exercise_191_1
#print axioms OR.Implementation.solHistories
#print axioms OR.Implementation.solForm
#print axioms OR.Implementation.solOutcome
#print axioms OR.Implementation.solGameForm
#print axioms OR.Implementation.sol_mem_H
#print axioms OR.Implementation.sol_term_his
#print axioms OR.Implementation.sol_term_mine
#print axioms OR.Implementation.sol_nt_nil
#print axioms OR.Implementation.sol_nt_mine
#print axioms OR.Implementation.sol_mem_nil_append
#print axioms OR.Implementation.sol_mem_mine_append
#print axioms OR.Implementation.sol_nonterminal_cases
#print axioms OR.Implementation.sol_terminal_cases
#print axioms OR.Implementation.solGame
#print axioms OR.Implementation.solGame_pref
#print axioms OR.Implementation.solZhis
#print axioms OR.Implementation.solZmine
#print axioms OR.Implementation.sol_outcomeFrom_mine
#print axioms OR.Implementation.sol_outcomeFrom_his
#print axioms OR.Implementation.sol_outcomeFrom_mineNode
#print axioms OR.Implementation.sol_outcomeFrom_nil
#print axioms OR.Implementation.sol_no_indiff
#print axioms OR.Implementation.sol_spe_outcome
#print axioms OR.Implementation.example_191_2_spe
#print axioms OR.Implementation.example_191_2
#print axioms OR.Implementation.example_191_2_contrast
#print axioms OR.Implementation.Lottery
#print axioms OR.Implementation.Lottery.mk
#print axioms OR.Implementation.Lottery.dist
#print axioms OR.Implementation.Lottery.nonneg
#print axioms OR.Implementation.Lottery.mass
#print axioms OR.Implementation.Lottery.expect
#print axioms OR.Implementation.Lottery.expect_eq_sum
#print axioms OR.Implementation.Lottery.expect_affine
#print axioms OR.Implementation.Lottery.expect_add_const
#print axioms OR.Implementation.Lottery.pure
#print axioms OR.Implementation.Lottery.expect_pure
#print axioms OR.Implementation.Lottery.mix
#print axioms OR.Implementation.Lottery.expect_mix
#print axioms OR.Implementation.Lottery.dist_mix
#print axioms OR.Implementation.Lottery.dist_pure_self
#print axioms OR.Implementation.Lottery.three
#print axioms OR.Implementation.Lottery.expect_three
#print axioms OR.Implementation.LFOutcome
#print axioms OR.Implementation.lfPay
#print axioms OR.Implementation.lfProfile
#print axioms OR.Implementation.isPrefProfile_lfProfile
#print axioms OR.Implementation.lfProfile_iff
#print axioms OR.Implementation.lfProfile_add_const
#print axioms OR.Implementation.claim_10_5_a
#print axioms OR.Implementation.lfProfile_not_injective
#print axioms OR.Implementation.profileSet
#print axioms OR.Implementation.IsVirtualSPEOutcome
#print axioms OR.Implementation.VirtuallySPEImplementable
#print axioms OR.Implementation.claim_10_5_b
#print axioms OR.Implementation.IsConstantOn
#print axioms OR.Implementation.IsPosAffine
#print axioms OR.Implementation.sep_arith
#print axioms OR.Implementation.claim_10_5_c
#print axioms OR.Implementation.claim_10_5_c_printed_false
#print axioms OR.Implementation.IsSeparating
#print axioms OR.Implementation.exists_isSeparating
#print axioms OR.Implementation.Lstar
#print axioms OR.Implementation.expect_Lstar_self
#print axioms OR.Implementation.claim_10_5_d
#print axioms OR.Implementation.vspe_getD_mid
#print axioms OR.Implementation.vspe_getD_mid_self
#print axioms OR.Implementation.VAct
#print axioms OR.Implementation.VSPEData
#print axioms OR.Implementation.VSPEData.mk
#print axioms OR.Implementation.VSPEData.n
#print axioms OR.Implementation.VSPEData.e
#print axioms OR.Implementation.VSPEData.npos
#print axioms OR.Implementation.VSPEData.K
#print axioms OR.Implementation.VSPEData.Kpos
#print axioms OR.Implementation.VSPEData.ε
#print axioms OR.Implementation.VSPEData.ε0
#print axioms OR.Implementation.VSPEData.ε1
#print axioms OR.Implementation.VSPEData.δ
#print axioms OR.Implementation.VSPEData.U
#print axioms OR.Implementation.VSPEData.f
#print axioms OR.Implementation.VSPEData.cstar
#print axioms OR.Implementation.VSPEData.piece
#print axioms OR.Implementation.VSPEData.sfine
#print axioms OR.Implementation.vspeW
#print axioms OR.Implementation.mem_vspeW
#print axioms OR.Implementation.vspePiece
#print axioms OR.Implementation.expect_vspePiece
#print axioms OR.Implementation.VSPEData.T
#print axioms OR.Implementation.VSPEData.Valid
#print axioms OR.Implementation.VSPEData.form
#print axioms OR.Implementation.VSPEData.mem_H
#print axioms OR.Implementation.VSPEData.player_eq
#print axioms OR.Implementation.VSPEData.e_player
#print axioms OR.Implementation.VSPEData.append_mem
#print axioms OR.Implementation.VSPEData.valid_of_append_mem
#print axioms OR.Implementation.VSPEData.isNonterminal_iff
#print axioms OR.Implementation.VSPEData.length_lt_of_isNonterminal
#print axioms OR.Implementation.VSPEData.annP
#print axioms OR.Implementation.VSPEData.annW
#print axioms OR.Implementation.VSPEData.stageProf
#print axioms OR.Implementation.NearCons
#print axioms OR.Implementation.OddOut
#print axioms OR.Implementation.claim_10_5_f
#print axioms OR.Implementation.vspeConsSet
#print axioms OR.Implementation.VSPEData.stageCons
#print axioms OR.Implementation.VSPEData.LastLiar
#print axioms OR.Implementation.VSPEData.fine
#print axioms OR.Implementation.VSPEData.comps
#print axioms OR.Implementation.VSPEData.compWeight
#print axioms OR.Implementation.VSPEData.card_eq
#print axioms OR.Implementation.VSPEData.compWeight_nonneg
#print axioms OR.Implementation.VSPEData.compWeight_sum
#print axioms OR.Implementation.VSPEData.compLottery
#print axioms OR.Implementation.VSPEData.lottery
#print axioms OR.Implementation.VSPEData.outcomeFn
#print axioms OR.Implementation.VSPEData.gameForm
#print axioms OR.Implementation.VSPEData.pay
#print axioms OR.Implementation.VSPEData.pay_eq
#print axioms OR.Implementation.VSPEData.truthAct
#print axioms OR.Implementation.VSPEData.valid_truthAct
#print axioms OR.Implementation.VSPEData.tailFrom
#print axioms OR.Implementation.VSPEData.comp
#print axioms OR.Implementation.VSPEData.length_comp
#print axioms OR.Implementation.VSPEData.getD_comp_ge
#print axioms OR.Implementation.VSPEData.getD_comp_lt
#print axioms OR.Implementation.VSPEData.comp_append
#print axioms OR.Implementation.VSPEData.comp_eq_cons
#print axioms OR.Implementation.VSPEData.mem_H_iff_getD
#print axioms OR.Implementation.VSPEData.comp_mem
#print axioms OR.Implementation.VSPEData.comp_isFiniteTerminal
#print axioms OR.Implementation.VSPEData.annP_mem
#print axioms OR.Implementation.VSPEData.stageCons_eq
#print axioms OR.Implementation.VSPEData.stageCons_mem
#print axioms OR.Implementation.VSPEData.nearCons_of_forall_ne
#print axioms OR.Implementation.VSPEData.pos_eq_iff
#print axioms OR.Implementation.VSPEData.symm_mod_last
#print axioms OR.Implementation.VSPEData.length_eq_pos
#print axioms OR.Implementation.VSPEData.game
#print axioms OR.Implementation.VSPEData.game_form
#print axioms OR.Implementation.VSPEData.game_pref
#print axioms OR.Implementation.VSPEData.outcomeFrom_eq_comp
#print axioms OR.Implementation.vspe_sum_eq_add_single
#print axioms OR.Implementation.VSPEData.annP_mid_ne
#print axioms OR.Implementation.VSPEData.annP_mid_self
#print axioms OR.Implementation.VSPEData.annW_mid_ne
#print axioms OR.Implementation.VSPEData.annW_mid_self
#print axioms OR.Implementation.VSPEData.stageCons_congr
#print axioms OR.Implementation.VSPEData.pos_lt
#print axioms OR.Implementation.VSPEData.pay_stageK1
#print axioms OR.Implementation.VSPEData.pay_firstK
#print axioms OR.Implementation.VSPEData.Calibrated
#print axioms OR.Implementation.VSPEData.Calibrated.mk
#print axioms OR.Implementation.VSPEData.Calibrated.three_le
#print axioms OR.Implementation.VSPEData.Calibrated.δ_pos
#print axioms OR.Implementation.VSPEData.Calibrated.δ_lt
#print axioms OR.Implementation.VSPEData.Calibrated.gain
#print axioms OR.Implementation.VSPEData.Calibrated.bound
#print axioms OR.Implementation.VSPEData.Calibrated.K_large
#print axioms OR.Implementation.VSPEData.truth_better
#print axioms OR.Implementation.VSPEData.lfPay_outcomeFn
#print axioms OR.Implementation.VSPEData.U_nonempty
#print axioms OR.Implementation.VSPEData.spe_truthful
#print axioms OR.Implementation.VSPEData.truthProfile
#print axioms OR.Implementation.VSPEData.act_truthProfile
#print axioms OR.Implementation.VSPEData.hasFiniteHorizon
#print axioms OR.Implementation.VSPEData.truthProfile_isSubgamePerfect
#print axioms OR.Implementation.VSPEData.eq_truthProfile
#print axioms OR.Implementation.VSPEData.truthProfile_prob
#print axioms OR.Implementation.vspeGain
#print axioms OR.Implementation.vspePiece_sub
#print axioms OR.Implementation.vspeGain_pos
#print axioms OR.Implementation.vspeB
#print axioms OR.Implementation.claim_10_5_e
#print axioms OR.Implementation.vspeS
#print axioms OR.Implementation.mem_vspeS
#print axioms OR.Implementation.vspeS_nonempty
#print axioms OR.Implementation.vspeD
#print axioms OR.Implementation.le_vspeD
#print axioms OR.Implementation.claim_10_5_g
#print axioms OR.Implementation.exists_calibrated
#print axioms OR.Implementation.proposition_193_1
#print axioms OR.Implementation.claim_10_5_h
#print axioms OR.Implementation.claim_10_5_i
#print axioms OR.Implementation.claim_10_5_j
#print axioms OR.Implementation.claim_10_5_k
#print axioms OR.Implementation.Lottery.dist_false_add_true
#print axioms OR.Implementation.vspeIndicator
#print axioms OR.Implementation.proposition_193_1_printed_false
#print axioms OR.Implementation.vspeIndicator'
#print axioms OR.Implementation.proposition_193_1_instance
#print axioms OR.Implementation.Lottery.dist_le_one
#print axioms OR.Implementation.DiffersByConst
#print axioms OR.Implementation.not_differsByConst_of_not_isPosAffine
#print axioms OR.Implementation.vspeFVal
#print axioms OR.Implementation.vspe_exists_fineSep
#print axioms OR.Implementation.IsFineSeparating
#print axioms OR.Implementation.exists_isFineSeparating
#print axioms OR.Implementation.vspeOstar
#print axioms OR.Implementation.vspeOstar_le
#print axioms OR.Implementation.vspeOstar_lt
#print axioms OR.Implementation.vspeFPiece
#print axioms OR.Implementation.vspeFFine
#print axioms OR.Implementation.vspeFGain
#print axioms OR.Implementation.vspeFPiece_sub
#print axioms OR.Implementation.vspeFGain_pos
#print axioms OR.Implementation.vspeFB
#print axioms OR.Implementation.vspeFB_spec
#print axioms OR.Implementation.exists_calibrated_fines
#print axioms OR.Implementation.proposition_193_1_sharp
#print axioms OR.Implementation.Lottery.dist_add_le_one
#print axioms OR.Implementation.proposition_193_1_sharp_converse
#print axioms OR.Implementation.proposition_193_1_iff
#print axioms OR.Implementation.vspeIndicatorTwo
#print axioms OR.Implementation.proposition_193_1_sharp_instance
