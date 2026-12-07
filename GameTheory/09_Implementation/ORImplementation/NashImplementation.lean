/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImplementation.RevelationDSE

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
