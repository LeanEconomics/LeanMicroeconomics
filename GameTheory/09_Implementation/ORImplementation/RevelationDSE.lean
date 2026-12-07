/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.Basic
import MWGMechanismDesign.GibbardSatterthwaite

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
