/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.SubgamePerfect

/-!
# Exercises on subgame perfect equilibrium (O&R §6.2, pp. 100-101)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, the exercises of §6.2 "Subgame
Perfect Equilibrium" (pp. 100-101): Exercises 100.2, 101.1, 101.2 and 101.3, and the claim of
p. 100 that announces Exercise 100.2.

## Reusable results

* `ExtensiveGame.NoIndifferenceCondition` (Exercise 100.2's condition) and, for finite horizon
  games, `indifferent_outcomeFrom_of_isSubgamePerfect` (all subgame perfect equilibria are
  mutually indifferent from every history) and `isSubgamePerfect_of_mix` (interchangeability).
* Deleting histories: a `HistoryFilter` (kept histories: `[]` kept, closed under initial
  segments; instances `HistoryFilter.cut h` and `HistoryFilter.avoidAfter h a'`),
  `ExtensiveGameForm.prune` (the smaller game form), `pruneCont s` (a terminal history of the
  smaller game is ranked as the terminal history `s` reaches from it), `pruneProfile` (the
  induced profile), `pruneLift`, the key identity `pruneCont_outcomeFrom`, and
  `ExtensiveGame.pruneGame`; `ExtensiveGame.isSubgamePerfect_pruneGame`: deleting histories
  preserves subgame perfection, for every game (no finiteness).

## Book items

* **Exercise 100.2**: `exercise_100_2_1`, `exercise_100_2_2` (finite games, as printed; the
  finite horizon versions above); `claim_6_2_l`; instance `exercise_100_2_instance` (a game with
  two subgame perfect equilibria satisfying the condition) and `exercise_100_2_condition_needed`
  (Figure 91.1: without the condition the conclusion fails).
* **Exercise 101.1**: `exercise_101_1` (any history `h`, reached or not; `h` becomes terminal,
  ranked as `(h, O_h(s|h))`, every other terminal history keeps its place) and
  `exercise_101_1_printed` (the subgame is not reached; then the outcome is also unchanged).
* **Exercise 101.2**: `exercise_101_2` (the induced profile is a subgame perfect equilibrium of
  the game without the histories `(h, a', h')`, whose terminal histories are ranked as in `Γ`).
* **Exercise 101.3** (armies): the game `armiesGame K L v` (histories: attack moves `true`,
  possibly ended by `false`; payoff: surviving battalions plus `v` for holding the island,
  `1 < v < 2`); `exercise_101_3`: a unique subgame perfect equilibrium, in which an attacker
  with `m` battalions against `n` attacks iff `m ≥ 2` and `n ≤ 2⌊m/2⌋`, no attack is answered by
  a counterattack, and army 1 wins iff `L < K` or `L = K` with `K` even;
  `exercise_101_3_excluding_occupier` (the reading in which army 2's `L` battalions exclude the
  occupying one: army 1 wins iff `L + 1 ≤ 2⌊K/2⌋`).

## Departures

* Exercise 100.2 is proved for finite horizon games (the book: finite games), Exercises 101.1
  and 101.2 for all games.
* Exercise 101.1: the hypothesis "not reached in the equilibrium" is not needed.
* Exercise 101.3: the book leaves open whether army 2's `L` battalions include the occupying one
  (both readings are proved) and what happens when an attack destroys the attacker's last
  battalion (here the island is left empty and the game ends; an attacker with one battalion
  never attacks, so this does not affect the equilibrium). "Wins" means holds the island at the
  end of the play.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### Exercise 100.2: the no indifference condition -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- **Exercise 100.2** (O&R, p. 100). The *no indifference condition*: `z ∼ⱼ z'` for all
`j ∈ N` whenever `z ∼ᵢ z'` for some `i ∈ N` (`z`, `z'` terminal histories). -/
def NoIndifferenceCondition : Prop :=
  ∀ (i : N) (z z' : G.form.Terminal), Indifferent (G.pref i) z z' →
    ∀ j, Indifferent (G.pref j) z z'

/-- A game in which no player is indifferent between two distinct terminal histories (the
hypothesis of `claim_6_2_k`) satisfies the no indifference condition. -/
theorem noIndifferenceCondition_of_injective
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') : G.NoIndifferenceCondition := by
  intro i z z' hz j
  obtain rfl := hni i z z' hz.1 hz.2
  exact (G.isPreference j).indifferent_refl z

/-- **Exercise 100.2 [1]**, general form (induction on the length of subgames). In a finite
horizon game satisfying the no indifference condition, any two subgame perfect equilibria reach,
from every history `h`, terminal histories between which every player is indifferent. -/
theorem indifferent_outcomeFrom_of_isSubgamePerfect (hF : G.form.HasFiniteHorizon)
    (hc : G.NoIndifferenceCondition) {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) :
    ∀ h (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  have hds := hs.noProfitableOneDeviation
  have hdt := ht.noProfitableOneDeviation
  suffices key : ∀ h ∈ G.form.H, ∀ (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) from
    fun h hh => key h hh hh
  refine G.form.hasFiniteHorizon_induction hF fun h _ ih => ?_
  intro hh' i
  by_cases hnt : G.form.IsNonterminal h
  · have hj : Indifferent (G.pref (G.form.player h)) (G.form.outcomeFrom s h hh')
        (G.form.outcomeFrom t h hh') := by
      have ha := G.form.act_mem s h hnt
      have hb := G.form.act_mem t h hnt
      have h1 := hds h hnt _ hb
      have h2 := hdt h hnt _ ha
      have i1 := (ih _ hb hb (G.form.player h)).1
      have i2 := (ih _ ha ha (G.form.player h)).2
      constructor
      · have := (G.isPreference _).trans _ _ _ h1 i1
        rwa [← G.form.outcomeFrom_eq_append_act t hnt] at this
      · have := (G.isPreference _).trans _ _ _ h2 i2
        rwa [← G.form.outcomeFrom_eq_append_act s hnt] at this
    exact hc _ _ _ hj i
  · rw [G.form.outcomeFrom_of_not_isNonterminal s hh' hnt,
      G.form.outcomeFrom_of_not_isNonterminal t hh' hnt]
    exact (G.isPreference i).indifferent_refl _

/-- **Exercise 100.2 [1]** (O&R, p. 100). In a finite extensive game with perfect information
satisfying the no indifference condition, every player is indifferent among all subgame perfect
equilibrium outcomes. -/
theorem exercise_100_2_1 (hF : G.form.IsFinite) (hc : G.NoIndifferenceCondition)
    {s t : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t)
    (i : N) : Indifferent (G.pref i) (G.form.outcome s) (G.form.outcome t) :=
  G.indifferent_outcomeFrom_of_isSubgamePerfect (G.form.hasFiniteHorizon_of_isFinite hF) hc hs
    ht [] G.form.nil_mem i

/-- **Claim** (O&R, §6.2, p. 100). If all players are indifferent between two outcomes whenever
any one player is, then, although there may be more than one subgame perfect equilibrium, all
players are indifferent between all subgame perfect equilibria (this is Exercise 100.2 [1]). -/
theorem claim_6_2_l (hF : G.form.IsFinite) (hc : G.NoIndifferenceCondition) :
    ∀ s t : Profile G.form.Strategy, G.IsSubgamePerfect s → G.IsSubgamePerfect t →
      ∀ i, Indifferent (G.pref i) (G.form.outcome s) (G.form.outcome t) :=
  fun _ _ hs ht i => G.exercise_100_2_1 hF hc hs ht i

/-- The profile `s''` mixing two subgame perfect equilibria `s`, `s'` reaches from every history
a terminal history between which and the one reached by `s` every player is indifferent
(induction on the length of subgames, using Exercise 100.2 [1] in every subgame). -/
theorem indifferent_outcomeFrom_of_mix (hF : G.form.HasFiniteHorizon)
    (hc : G.NoIndifferenceCondition) {s s' s'' : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (hs' : G.IsSubgamePerfect s')
    (hmix : ∀ i, s'' i = s i ∨ s'' i = s' i) :
    ∀ h (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s'' h hh) (G.form.outcomeFrom s h hh) := by
  have h1 := G.indifferent_outcomeFrom_of_isSubgamePerfect hF hc hs' hs
  suffices key : ∀ h ∈ G.form.H, ∀ (hh : h ∈ G.form.H) (i : N),
      Indifferent (G.pref i) (G.form.outcomeFrom s'' h hh) (G.form.outcomeFrom s h hh) from
    fun h hh => key h hh hh
  refine G.form.hasFiniteHorizon_induction hF fun h _ ih => ?_
  intro hh' i
  by_cases hnt : G.form.IsNonterminal h
  · rcases hmix (G.form.player h) with e | e
    · have hact : G.form.act s'' h hnt = G.form.act s h hnt := by
        simp only [ExtensiveGameForm.act, e]
      have ha := G.form.act_mem s h hnt
      have e1 : G.form.outcomeFrom s'' h hh' = G.form.outcomeFrom s'' (h ++ [G.form.act s h hnt])
          ha := by
        rw [G.form.outcomeFrom_eq_append_act s'' hnt]
        exact G.form.outcomeFrom_congr s'' (by rw [hact]) _ _
      rw [e1, G.form.outcomeFrom_eq_append_act s hnt]
      exact ih _ ha ha i
    · have hact : G.form.act s'' h hnt = G.form.act s' h hnt := by
        simp only [ExtensiveGameForm.act, e]
      have ha := G.form.act_mem s' h hnt
      have e1 : G.form.outcomeFrom s'' h hh' =
          G.form.outcomeFrom s'' (h ++ [G.form.act s' h hnt]) ha := by
        rw [G.form.outcomeFrom_eq_append_act s'' hnt]
        exact G.form.outcomeFrom_congr s'' (by rw [hact]) _ _
      rw [e1]
      refine (G.isPreference i).indifferent_trans (ih _ ha ha i) ?_
      refine (G.isPreference i).indifferent_trans (IsPreference.indifferent_symm (h1 _ ha i)) ?_
      rw [← G.form.outcomeFrom_eq_append_act s' hnt]
      exact h1 h hh' i
  · rw [G.form.outcomeFrom_of_not_isNonterminal s'' hh' hnt,
      G.form.outcomeFrom_of_not_isNonterminal s hh' hnt]
    exact (G.isPreference i).indifferent_refl _

/-- **Exercise 100.2 [2]**, general form: in a finite horizon game satisfying the no
indifference condition the subgame perfect equilibria are interchangeable. -/
theorem isSubgamePerfect_of_mix (hF : G.form.HasFiniteHorizon) (hc : G.NoIndifferenceCondition)
    {s s' s'' : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    (hs' : G.IsSubgamePerfect s') (hmix : ∀ i, s'' i = s i ∨ s'' i = s' i) :
    G.IsSubgamePerfect s'' := by
  have hm := G.indifferent_outcomeFrom_of_mix hF hc hs hs' hmix
  have hds := hs.noProfitableOneDeviation
  refine (G.one_deviation_property hF s'').mpr ?_
  intro h hh a ha
  have pr := G.isPreference (G.form.player h)
  exact pr.trans _ _ _ (hm h hh.1 _).1 (pr.trans _ _ _ (hds h hh a ha) (hm _ ha _).2)

/-- **Exercise 100.2 [2]** (O&R, pp. 100-101). In a finite extensive game with perfect
information satisfying the no indifference condition, if `s` and `s'` are subgame perfect
equilibria then so is every `s''` with `s''ᵢ ∈ {sᵢ, s'ᵢ}` for each player `i` (the equilibria
are interchangeable). -/
theorem exercise_100_2_2 (hF : G.form.IsFinite) (hc : G.NoIndifferenceCondition)
    {s s' s'' : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    (hs' : G.IsSubgamePerfect s') (hmix : ∀ i, s'' i = s i ∨ s'' i = s' i) :
    G.IsSubgamePerfect s'' :=
  G.isSubgamePerfect_of_mix (G.form.hasFiniteHorizon_of_isFinite hF) hc hs hs' hmix

end ExtensiveGame

/-- The one-move game in which the player is indifferent between his two actions (an instance
of the no indifference condition with several subgame perfect equilibria). -/
abbrev oneMoveIndiffGame : ExtensiveGame Unit Bool where
  form := oneMoveForm
  pref _ := UtilityPref fun _ => (0 : ℝ)
  isPreference _ := (claim_1_4_b _).1

/-- The profile of the one-move game form choosing `b`. -/
def oneMoveChoose (b : Bool) : Profile oneMoveForm.Strategy :=
  fun _ g => ⟨b, by
    have hg : g.1 = [] := oneMoveForm_isNonterminal.mp g.2.1
    have h1 : ([] ++ [b] : List Bool).length ≤ 1 := by simp
    rw [hg]
    exact h1⟩

/-- **Exercise 100.2**, an instance: the one-move game with an indifferent player is finite and
satisfies the no indifference condition, and it has two distinct subgame perfect equilibria
(choose `true`, choose `false`), between whose outcomes the player is indifferent. -/
theorem exercise_100_2_instance :
    oneMoveForm.IsFinite ∧ oneMoveIndiffGame.NoIndifferenceCondition ∧
      oneMoveIndiffGame.IsSubgamePerfect (oneMoveChoose true) ∧
      oneMoveIndiffGame.IsSubgamePerfect (oneMoveChoose false) ∧
      oneMoveChoose true ≠ oneMoveChoose false ∧
      Indifferent (oneMoveIndiffGame.pref ()) (oneMoveForm.outcome (oneMoveChoose true))
        (oneMoveForm.outcome (oneMoveChoose false)) := by
  have hfin : oneMoveForm.IsFinite :=
    oneMoveForm.isFinite_iff.mpr (List.finite_length_le Bool 1)
  have hspe : ∀ b, oneMoveIndiffGame.IsSubgamePerfect (oneMoveChoose b) :=
    fun _ _ _ _ _ _ _ => le_refl (0 : ℝ)
  refine ⟨hfin, fun i z z' _ j => ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩, hspe true, hspe false,
    fun e => ?_, ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩⟩
  have hn : oneMoveForm.IsNonterminal [] := oneMoveForm_isNonterminal.mpr rfl
  have := congrArg Subtype.val (congrFun (congrFun e ()) ⟨[], hn, rfl⟩)
  simp [oneMoveChoose] at this

/-- **Exercise 100.2**: the no indifference condition cannot be dropped. The finite game of
Figure 91.1 has two subgame perfect equilibria between whose outcomes player 1 is not
indifferent (`claim_6_2_j`); by Exercise 100.2 [1] it violates the condition. -/
theorem exercise_100_2_condition_needed :
    fig91_1Form.IsFinite ∧ ¬fig91_1Game.NoIndifferenceCondition ∧
      ∃ s t, fig91_1Game.IsSubgamePerfect s ∧ fig91_1Game.IsSubgamePerfect t ∧
        ¬Indifferent (fig91_1Game.pref 0) (fig91_1Form.outcome s) (fig91_1Form.outcome t) := by
  obtain ⟨hs, ht, hst, -⟩ := claim_6_2_j
  have hni : ¬Indifferent (fig91_1Game.pref 0) (fig91_1Form.outcome
      (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true])))
      (fig91_1Form.outcome (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true]))) :=
    fun h => hst.2 h.2
  exact ⟨fig91_1_isFinite, fun hc => hni (fig91_1Game.exercise_100_2_1 fig91_1_isFinite hc hs ht 0),
    _, _, hs, ht, hni⟩

/-! ### Exercises 101.1 and 101.2: deleting histories -/

/-- A rule for deleting histories (ours, for Exercises 101.1 and 101.2): the histories `k` with
`keep k` are kept. The empty history is kept and the kept histories are closed under initial
segments, so deleting the others from a game form gives a game form (`ExtensiveGameForm.prune`).
-/
structure HistoryFilter (A : Type*) where
  /-- The histories that are kept. -/
  keep : List A → Prop
  /-- The empty history is kept. -/
  keep_nil : keep []
  /-- An initial segment of a kept history is kept. -/
  keep_of_append : ∀ k k' : List A, keep (k ++ k') → keep k

/-- Exercise 101.1's rule: delete the histories that strictly extend `h` (the subgame `Γ(h)`
except its initial history), so that `h` becomes terminal. -/
def HistoryFilter.cut (h : List A) : HistoryFilter A where
  keep k := h <+: k → k = h
  keep_nil hp := (List.prefix_nil.mp hp).symm
  keep_of_append k k' hk hp := by
    have e := hk (hp.trans (List.prefix_append k k'))
    have hkh : k <+: h := e ▸ List.prefix_append k k'
    exact (hp.eq_of_length (le_antisymm hp.length_le hkh.length_le)).symm

/-- Exercise 101.2's rule: delete the histories `(p, h')` extending a nonempty list `p` (in the
exercise `p = (h, a')`). -/
def HistoryFilter.avoid (p : List A) (hp : p ≠ []) : HistoryFilter A where
  keep k := ¬p <+: k
  keep_nil h := hp (List.prefix_nil.mp h)
  keep_of_append k k' hk hpk := hk (hpk.trans (List.prefix_append k k'))

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A) (P : HistoryFilter A)

/-- The game form obtained from `F` by deleting the histories not kept by `P` (same player
function). -/
def prune : ExtensiveGameForm N A where
  H := {k | k ∈ F.H ∧ P.keep k}
  nil_mem := ⟨F.nil_mem, P.keep_nil⟩
  mem_of_append_mem k k' hk := ⟨F.mem_of_append_mem k k' hk.1, P.keep_of_append k k' hk.2⟩
  player := F.player

variable {F P}

theorem mem_prune {k : List A} : k ∈ (F.prune P).H ↔ k ∈ F.H ∧ P.keep k := Iff.rfl

theorem isNonterminal_of_prune {k : List A} (hk : (F.prune P).IsNonterminal k) :
    F.IsNonterminal k := by
  obtain ⟨h1, a, ha⟩ := hk
  exact ⟨h1.1, a, ha.1⟩

theorem isInfiniteHistory_of_prune {x : ℕ → A} (hx : (F.prune P).IsInfiniteHistory x) :
    F.IsInfiniteHistory x :=
  fun n => (hx n).1

variable (F P)

/-- The terminal history of `F` assigned by the profile `s` to a terminal history of the pruned
game form: a finite terminal history `k` is sent to the terminal history `(k, O_k(s|k))` reached
from `k` under `s` (`k` itself if `k` was already terminal), an infinite one to itself. -/
noncomputable def pruneCont (s : Profile F.Strategy) : (F.prune P).Terminal → F.Terminal
  | ⟨Sum.inl k, hk⟩ => F.outcomeFrom s k ((F.prune P).isTerminal_inl.mp hk).1.1
  | ⟨Sum.inr x, hx⟩ => ⟨Sum.inr x, F.isTerminal_inr.mpr
      (isInfiniteHistory_of_prune ((F.prune P).isTerminal_inr.mp hx))⟩

theorem pruneCont_inl (s : Profile F.Strategy) (z : (F.prune P).Terminal) {k : List A}
    (hz : z.1 = Sum.inl k) (hk : k ∈ F.H) : F.pruneCont P s z = F.outcomeFrom s k hk := by
  obtain ⟨w, hw⟩ := z
  change w = _ at hz
  subst hz
  rfl

theorem pruneCont_inr (s : Profile F.Strategy) (z : (F.prune P).Terminal) {x : ℕ → A}
    (hz : z.1 = Sum.inr x) : (F.pruneCont P s z).1 = Sum.inr x := by
  obtain ⟨w, hw⟩ := z
  change w = _ at hz
  subst hz
  rfl

/-- The profile of the pruned game form induced by `s`, when the actions `s` prescribes at the
remaining nonterminal histories are not deleted. -/
def pruneProfile (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)])) :
    Profile (F.prune P).Strategy :=
  fun i g => ⟨(s i ⟨g.1, isNonterminal_of_prune g.2.1, g.2.2⟩).1,
    (s i ⟨g.1, isNonterminal_of_prune g.2.1, g.2.2⟩).2, by
      obtain ⟨k, hk, rfl⟩ := g
      exact hs k hk⟩

theorem act_pruneProfile (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)]))
    {k : List A} (hk : (F.prune P).IsNonterminal k) :
    (F.prune P).act (F.pruneProfile P s hs) k hk = F.act s k (isNonterminal_of_prune hk) :=
  rfl

open Classical in
/-- The profile of `F` that plays the profile `t` of the pruned game form at its nonterminal
histories and `s` elsewhere. -/
noncomputable def pruneLift (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy) :
    Profile F.Strategy :=
  fun i g => if hg : (F.prune P).IsNonterminal g.1 then
      ⟨(t i ⟨g.1, hg, g.2.2⟩).1, (t i ⟨g.1, hg, g.2.2⟩).2.1⟩
    else s i g

variable {F P}

theorem act_pruneLift_of (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy)
    {k : List A} (hk : (F.prune P).IsNonterminal k) (hk' : F.IsNonterminal k) :
    F.act (F.pruneLift P s t) k hk' = (F.prune P).act t k hk := by
  simp only [act, pruneLift, hk, ↓reduceDIte]
  rfl

theorem act_pruneLift_of_not (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy)
    {k : List A} (hk : ¬(F.prune P).IsNonterminal k) (hk' : F.IsNonterminal k) :
    F.act (F.pruneLift P s t) k hk' = F.act s k hk' := by
  simp only [act, pruneLift, hk, ↓reduceDIte]

theorem pruneLift_pruneProfile (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)])) :
    F.pruneLift P s (F.pruneProfile P s hs) = s := by
  funext i
  refine F.strategy_ext fun k hk hp => ?_
  subst hp
  by_cases hk2 : (F.prune P).IsNonterminal k
  · exact F.act_pruneLift_of s _ hk2 hk
  · exact F.act_pruneLift_of_not s _ hk2 hk

theorem pruneLift_congr (s : Profile F.Strategy) {t t' : Profile (F.prune P).Strategy} {i : N}
    (h : t i = t' i) : F.pruneLift P s t i = F.pruneLift P s t' i := by
  funext g
  by_cases hg : (F.prune P).IsNonterminal g.1
  · apply Subtype.ext
    simp only [pruneLift, hg, ↓reduceDIte]
    rw [h]
  · simp only [pruneLift, hg, ↓reduceDIte]

theorem others_pruneLift (s : Profile F.Strategy)
    (hs : ∀ k (hk : (F.prune P).IsNonterminal k),
      P.keep (k ++ [F.act s k (isNonterminal_of_prune hk)]))
    {t : Profile (F.prune P).Strategy} {i : N}
    (ht : others t i = others (F.pruneProfile P s hs) i) :
    others (F.pruneLift P s t) i = others s i := by
  funext j
  have htj : t j.1 = F.pruneProfile P s hs j.1 := congrFun ht j
  have e : F.pruneLift P s t j.1 = F.pruneLift P s (F.pruneProfile P s hs) j.1 :=
    pruneLift_congr s htj
  simp only [others_apply]
  rw [e, pruneLift_pruneProfile]

/-- The key identity: the terminal history of `F` assigned (by `pruneCont`) to the terminal
history reached from `k` under a profile `t` of the pruned game form is the terminal history
reached from `k` in `F` when `t` is played at the remaining nonterminal histories and `s`
elsewhere. -/
theorem pruneCont_outcomeFrom (s : Profile F.Strategy) (t : Profile (F.prune P).Strategy)
    {k : List A} (hk : k ∈ (F.prune P).H) :
    F.pruneCont P s ((F.prune P).outcomeFrom t k hk) =
      F.outcomeFrom (F.pruneLift P s t) k hk.1 := by
  classical
  set u := F.pruneLift P s t with hu
  have hstep : ∀ g, (F.prune P).IsNonterminal g → F.step u g = (F.prune P).step t g := by
    intro g hg
    rw [F.step_of_isNonterminal u (isNonterminal_of_prune hg),
      (F.prune P).step_of_isNonterminal t hg, hu, act_pruneLift_of s t hg]
  by_cases hstop : ∃ n, ¬(F.prune P).IsNonterminal ((F.prune P).playFrom t k n)
  · set n0 := Nat.find hstop
    have hz : ¬(F.prune P).IsNonterminal ((F.prune P).playFrom t k n0) := Nat.find_spec hstop
    have hpl : ∀ m ≤ n0, F.playFrom u k m = (F.prune P).playFrom t k m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hnt : (F.prune P).IsNonterminal ((F.prune P).playFrom t k m) :=
          not_not.mp (Nat.find_min hstop (by omega))
        rw [F.playFrom_succ, (F.prune P).playFrom_succ, ih (by omega), hstep _ hnt]
    set z := (F.prune P).playFrom t k n0 with hzdef
    have hzH : z ∈ (F.prune P).H := (F.prune P).playFrom_mem t hk n0
    rw [← (F.prune P).outcomeFrom_playFrom t hk n0,
      (F.prune P).outcomeFrom_of_not_isNonterminal t hzH hz,
      F.pruneCont_inl P s _ rfl hzH.1, ← F.outcomeFrom_playFrom u hk.1 n0]
    rw [F.outcomeFrom_congr u (hpl n0 le_rfl) (F.playFrom_mem u hk.1 n0) hzH.1]
    refine F.outcomeFrom_eq_of_playFrom_eq hzH.1 (F.playFrom_eq_of_act_eq ?_)
    intro q hq hzq
    have hq' : ¬(F.prune P).IsNonterminal q := by
      intro hq2
      obtain ⟨r, rfl⟩ := hzq
      cases r with
      | nil => exact hz (by simpa using hq2)
      | cons b r =>
        refine hz ⟨hzH, b, (F.prune P).mem_of_append_mem (z ++ [b]) r ?_⟩
        simpa using hq2.1
    exact (act_pruneLift_of_not s t hq' hq).symm
  · have hall : ∀ n, (F.prune P).IsNonterminal ((F.prune P).playFrom t k n) :=
      fun n => not_not.mp fun hn => hstop ⟨n, hn⟩
    have hpl : ∀ n, F.playFrom u k n = (F.prune P).playFrom t k n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [F.playFrom_succ, (F.prune P).playFrom_succ, ih, hstep _ (hall n)]
    obtain ⟨x, hx, -⟩ := (F.prune P).exists_eq_inr_of_reaches t
      ((F.prune P).reaches_outcomeFrom t k hk) hall
    symm
    rw [F.outcomeFrom_eq_iff, F.pruneCont_inr P s _ hx]
    intro n
    rw [hpl n, ← hx]
    exact (F.prune P).reaches_outcomeFrom t k hk n

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- The game obtained from `G` by deleting the histories not kept by `P`, a terminal history `z`
of the new game being ranked as the terminal history `φ z` of `G`. -/
abbrev pruneGame (P : HistoryFilter A) (φ : (G.form.prune P).Terminal → G.form.Terminal) :
    ExtensiveGame N A where
  form := G.form.prune P
  pref i z z' := G.pref i (φ z) (φ z')
  isPreference i := (claim_2_1_b φ (G.isPreference i)).1

/-- **Deleting histories preserves subgame perfection** (the common core of Exercises 101.1
and 101.2; no finiteness assumption). Let `s` be a subgame perfect equilibrium of `G`, delete
histories by a rule `P` that keeps the actions `s` prescribes at the remaining nonterminal
histories, and rank each terminal history `z` of the new game as the terminal history of `G`
that `s` reaches from it. Then the profile induced by `s` is a subgame perfect equilibrium of the
new game. -/
theorem isSubgamePerfect_pruneGame {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    (P : HistoryFilter A)
    (hact : ∀ k (hk : (G.form.prune P).IsNonterminal k),
      P.keep (k ++ [G.form.act s k (ExtensiveGameForm.isNonterminal_of_prune hk)]))
    (φ : (G.form.prune P).Terminal → G.form.Terminal)
    (hφ : ∀ z, φ z = G.form.pruneCont P s z) :
    (G.pruneGame P φ).IsSubgamePerfect (G.form.pruneProfile P s hact) := by
  refine ((G.pruneGame P φ).isSubgamePerfect_iff_outcomeFrom _).mpr ?_
  intro k hk t ht
  change G.pref _ (φ _) (φ _)
  rw [hφ, hφ, ExtensiveGameForm.pruneCont_outcomeFrom, ExtensiveGameForm.pruneCont_outcomeFrom,
    ExtensiveGameForm.pruneLift_pruneProfile]
  exact G.pref_outcomeFrom_of_isSubgamePerfect hs hk.1.1
    (ExtensiveGameForm.others_pruneLift s hact ht)

end ExtensiveGame

/-- Exercise 101.2's rule: delete the histories `(h, a', h')` (those extending `(h, a')`). -/
def HistoryFilter.avoidAfter (h : List A) (a' : A) : HistoryFilter A where
  keep k := ¬(h ++ [a']) <+: k
  keep_nil hp := by simpa using List.prefix_nil.mp hp
  keep_of_append k k' hk hpk := hk (hpk.trans (List.prefix_append k k'))

namespace ExtensiveGameForm

variable {F : ExtensiveGameForm N A} {P : HistoryFilter A}

/-- A terminal history of the pruned game form that is already terminal in `F` is assigned to
itself. -/
theorem pruneCont_of_isTerminal (s : Profile F.Strategy) (z : (F.prune P).Terminal)
    (hz : F.IsTerminal z.1) : F.pruneCont P s z = ⟨z.1, hz⟩ := by
  obtain ⟨w, hw⟩ := z
  cases w with
  | inl k =>
    rw [F.pruneCont_inl P s _ rfl ((F.prune P).isTerminal_inl.mp hw).1.1]
    exact F.outcomeFrom_of_isFiniteTerminal s (F.isTerminal_inl.mp hz)
  | inr x => exact Subtype.ext (F.pruneCont_inr P s _ rfl)

/-- Deleting the subgame `Γ(h)`: the actions at the remaining nonterminal histories are kept. -/
theorem cut_keep_append {h k : List A} (hk : (F.prune (HistoryFilter.cut h)).IsNonterminal k)
    (b : A) : (HistoryFilter.cut h).keep (k ++ [b]) := by
  intro hp
  rcases List.prefix_concat_iff.mp hp with e | hpk
  · exact e.symm
  · have hkh : k = h := hk.1.2 hpk
    subst hkh
    obtain ⟨a, ha⟩ := hk.2
    have := ha.2 (List.prefix_append _ _)
    simp at this

/-- Deleting the subgame `Γ(h)` makes `h` a terminal history. -/
theorem cut_isFiniteTerminal {h : List A} (hh : h ∈ F.H) :
    (F.prune (HistoryFilter.cut h)).IsFiniteTerminal h :=
  ⟨⟨hh, fun _ => rfl⟩, fun a ha => by
    have := ha.2 (List.prefix_append _ _)
    simp at this⟩

/-- Deleting the subgame `Γ(h)`: every terminal history other than `h` was terminal in `F`. -/
theorem cut_isTerminal_of_ne {h : List A} (z : (F.prune (HistoryFilter.cut h)).Terminal)
    (hz : z.1 ≠ Sum.inl h) : F.IsTerminal z.1 := by
  obtain ⟨w, hw⟩ := z
  cases w with
  | inl k =>
    have hk := (F.prune _).isTerminal_inl.mp hw
    refine F.isTerminal_inl.mpr ⟨hk.1.1, fun b hb => ?_⟩
    have hkb : ¬(HistoryFilter.cut h).keep (k ++ [b]) := fun hkb => hk.2 b ⟨hb, hkb⟩
    apply hkb
    intro hp
    rcases List.prefix_concat_iff.mp hp with e | hpk
    · exact e.symm
    · exact absurd (congrArg Sum.inl (hk.1.2 hpk)) hz
  | inr x =>
    exact F.isTerminal_inr.mpr (isInfiniteHistory_of_prune ((F.prune _).isTerminal_inr.mp hw))

/-- Deleting the histories `(h, a', h')`: the actions that `s` prescribes are kept when
`s` does not choose `a'` at `h`. -/
theorem avoidAfter_keep_append {s : Profile F.Strategy} {h : List A} {a' : A}
    (hh : F.IsNonterminal h) (hsa : F.act s h hh ≠ a') {k : List A}
    (hk : (F.prune (HistoryFilter.avoidAfter h a')).IsNonterminal k) :
    (HistoryFilter.avoidAfter h a').keep (k ++ [F.act s k (isNonterminal_of_prune hk)]) := by
  intro hp
  rcases List.prefix_concat_iff.mp hp with e | hpk
  · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at e2
    exact hsa e2.symm
  · exact hk.1.2 hpk

/-- Deleting the histories `(h, a', h')` when another action `a ≠ a'` remains at `h`: every
terminal history of the new game form is a terminal history of `F`. -/
theorem avoidAfter_isTerminal {h : List A} {a a' : A} (hha : h ++ [a] ∈ F.H) (hne : a' ≠ a)
    (z : (F.prune (HistoryFilter.avoidAfter h a')).Terminal) : F.IsTerminal z.1 := by
  obtain ⟨w, hw⟩ := z
  cases w with
  | inl k =>
    have hk := (F.prune _).isTerminal_inl.mp hw
    refine F.isTerminal_inl.mpr ⟨hk.1.1, fun b hb => ?_⟩
    have hkb : ¬(HistoryFilter.avoidAfter h a').keep (k ++ [b]) := fun hkb => hk.2 b ⟨hb, hkb⟩
    have hp : (h ++ [a']) <+: k ++ [b] := not_not.mp hkb
    rcases List.prefix_concat_iff.mp hp with e | hpk
    · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
      refine hk.2 a ⟨hha, fun hpa => hne ?_⟩
      have := hpa.eq_of_length (by simp)
      simpa using this
    · exact hk.1.2 hpk
  | inr x =>
    exact F.isTerminal_inr.mpr (isInfiniteHistory_of_prune ((F.prune _).isTerminal_inr.mp hw))

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- **Exercise 101.1** (O&R, p. 101), general form. Let `s` be a subgame perfect equilibrium of
`Γ` and `h` a history. Delete the subgame `Γ(h)` (the histories strictly extending `h`), so that
`h` becomes terminal, and assign to `h` the outcome `(h, O_h(s|h))` of the equilibrium in the
deleted subgame (every other terminal history keeps its place in the preferences). Then the
profile induced by `s` is a subgame perfect equilibrium of the new game. The book's hypothesis
that the subgame is not reached in the equilibrium is not needed (see `exercise_101_1_printed`).
-/
theorem exercise_101_1 {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) (h : List A)
    (hh : h ∈ G.form.H) :
    (G.form.prune (HistoryFilter.cut h)).IsFiniteTerminal h ∧
      (∀ z : (G.form.prune (HistoryFilter.cut h)).Terminal, z.1 = Sum.inl h →
        G.form.pruneCont (HistoryFilter.cut h) s z =
          G.form.embed h hh ((G.form.subform h hh).outcome (G.form.restrictProfile h hh s))) ∧
      (∀ z : (G.form.prune (HistoryFilter.cut h)).Terminal, z.1 ≠ Sum.inl h →
        ∃ hz : G.form.IsTerminal z.1, G.form.pruneCont (HistoryFilter.cut h) s z = ⟨z.1, hz⟩) ∧
      (G.pruneGame (HistoryFilter.cut h)
        (G.form.pruneCont (HistoryFilter.cut h) s)).IsSubgamePerfect
        (G.form.pruneProfile (HistoryFilter.cut h) s
          fun _ hk => ExtensiveGameForm.cut_keep_append hk _) := by
  refine ⟨ExtensiveGameForm.cut_isFiniteTerminal hh, fun z hz => ?_, fun z hz => ?_,
    G.isSubgamePerfect_pruneGame hs _ _ _ fun _ => rfl⟩
  · rw [G.form.pruneCont_inl _ s z hz hh]
    exact G.form.outcomeFrom_eq_embed s h hh
  · exact ⟨_, G.form.pruneCont_of_isTerminal s z
      (ExtensiveGameForm.cut_isTerminal_of_ne z hz)⟩

/-- **Exercise 101.1** (O&R, p. 101), as printed: deleting a subgame `Γ(h)` not reached in the
subgame perfect equilibrium `s` (the history `h` is not an initial segment of `O(s)`), and
assigning to `h` the equilibrium outcome of the deleted subgame, the induced profile is a
subgame perfect equilibrium of the new game, with the same outcome as `s`. -/
theorem exercise_101_1_printed {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s)
    {h : List A} (hh : G.form.IsNonterminal h) (hnr : ¬IsSeqPrefix h (G.form.outcome s).1) :
    (G.pruneGame (HistoryFilter.cut h)
        (G.form.pruneCont (HistoryFilter.cut h) s)).IsSubgamePerfect
        (G.form.pruneProfile (HistoryFilter.cut h) s
          fun _ hk => ExtensiveGameForm.cut_keep_append hk _) ∧
      ((G.form.prune (HistoryFilter.cut h)).outcome (G.form.pruneProfile (HistoryFilter.cut h) s
          fun _ hk => ExtensiveGameForm.cut_keep_append hk _)).1 = (G.form.outcome s).1 := by
  refine ⟨(G.exercise_101_1 hs h hh.1).2.2.2, ?_⟩
  have e : G.form.pruneCont (HistoryFilter.cut h) s
      ((G.form.prune (HistoryFilter.cut h)).outcome (G.form.pruneProfile (HistoryFilter.cut h) s
        fun _ hk => ExtensiveGameForm.cut_keep_append hk _)) = G.form.outcome s := by
    have := G.form.pruneCont_outcomeFrom s (G.form.pruneProfile (HistoryFilter.cut h) s
      fun _ hk => ExtensiveGameForm.cut_keep_append hk _)
      (G.form.prune (HistoryFilter.cut h)).nil_mem
    rwa [ExtensiveGameForm.pruneLift_pruneProfile] at this
  generalize (G.form.prune (HistoryFilter.cut h)).outcome (G.form.pruneProfile
    (HistoryFilter.cut h) s fun _ hk => ExtensiveGameForm.cut_keep_append hk _) = z at e ⊢
  by_cases hz : z.1 = Sum.inl h
  · exfalso
    rw [G.form.pruneCont_inl _ s z hz hh.1] at e
    have := G.form.isSeqPrefix_outcomeFrom s hh.1
    rw [e] at this
    exact hnr this
  · rw [G.form.pruneCont_of_isTerminal s z (ExtensiveGameForm.cut_isTerminal_of_ne z hz)] at e
    exact congrArg Subtype.val e

/-- **Exercise 101.2** (O&R, p. 101). Let `s` be a subgame perfect equilibrium of `Γ`, `h` a
nonterminal history with `s_{P(h)}(h) = a`, and `a' ≠ a`. Let `Γ'` be the game obtained from `Γ`
by deleting all histories `(h, a', h')`; its terminal histories are terminal histories of `Γ`,
ranked as in `Γ`. Then the profile `s'` of `Γ'` induced by `s` is a subgame perfect equilibrium of
`Γ'`. (The book's `a' ∈ A(h)` is not needed: otherwise nothing is deleted.) -/
theorem exercise_101_2 {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) {h : List A}
    (hh : G.form.IsNonterminal h) {a a' : A} (hsa : G.form.act s h hh = a) (hne : a' ≠ a) :
    (∀ k, k ∈ (G.form.prune (HistoryFilter.avoidAfter h a')).H ↔
        k ∈ G.form.H ∧ ∀ h', k ≠ h ++ [a'] ++ h') ∧
      (G.pruneGame (HistoryFilter.avoidAfter h a') fun z =>
          ⟨z.1, ExtensiveGameForm.avoidAfter_isTerminal (hsa ▸ G.form.act_mem s h hh) hne z⟩
        ).IsSubgamePerfect (G.form.pruneProfile (HistoryFilter.avoidAfter h a') s
          fun _ hk => ExtensiveGameForm.avoidAfter_keep_append hh
            (fun e => hne (e.symm.trans hsa)) hk) := by
  refine ⟨fun k => ?_, G.isSubgamePerfect_pruneGame hs _ _ _ fun z =>
    (G.form.pruneCont_of_isTerminal s z _).symm⟩
  change k ∈ G.form.H ∧ ¬(h ++ [a']) <+: k ↔ _
  exact and_congr_right fun _ => ⟨fun hk t e => hk ⟨t, e.symm⟩, fun hk ⟨t, e⟩ => hk t e.symm⟩

end ExtensiveGame

/-! ### Exercise 101.3: the armies game -/

/-- Exercise 101.3: the battalions army `a` has at the start, army 1 (index `0`) `K`, army 2
(index `1`) `L` (counting the battalion that initially holds the island). -/
def armiesBase (K L : ℕ) (a : Fin 2) : ℕ := if a = 0 then K else L

/-- The army that may attack after `j` attacks (army 1 after an even number). -/
def armiesAttacker (j : ℕ) : Fin 2 := if j % 2 = 0 then 0 else 1

/-- The army that holds the island (if it has a battalion left) after `j` attacks: army 2 after
an even number. -/
def armiesOccupier (j : ℕ) : Fin 2 := if j % 2 = 0 then 1 else 0

/-- After `j` attacks each army has lost `j` battalions: the battalions of the attacker. -/
def armiesM (K L j : ℕ) : ℕ := armiesBase K L (armiesAttacker j) - j

/-- After `j` attacks: the battalions of the occupier (the occupying battalion included). -/
def armiesN (K L j : ℕ) : ℕ := armiesBase K L (armiesOccupier j) - j

/-- The closed form of the attack decision: an attacker with `m` battalions facing an occupier
with `n` battalions attacks iff `m ≥ 2` and `n ≤ 2⌊m/2⌋`. -/
def armiesAttacks (m n : ℕ) : Bool := decide (2 ≤ m ∧ n ≤ 2 * (m / 2))

/-- The attack decision after `j` attacks. -/
def armiesW (K L j : ℕ) : Bool := armiesAttacks (armiesM K L j) (armiesN K L j)

/-- The number of attacks after which the play ends if the attack decisions `armiesW` are
followed from `j` attacks on: one more attack, never answered by a counterattack. -/
def armiesTau (K L j : ℕ) : ℕ := if j < min K L ∧ armiesW K L j = true then j + 1 else j

/-- The payoff of army `a` at the end of the play after `j` attacks: its surviving battalions
`base - j`, plus `v` (`1 < v < 2`) if it holds the island. -/
noncomputable def armiesPay (K L : ℕ) (v : ℝ) (a : Fin 2) (j : ℕ) : ℝ :=
  (armiesBase K L a : ℝ) - j + if armiesOccupier j = a ∧ j < armiesBase K L a then v else 0

/-- Army `a` holds the island at the end of the play after `j` attacks. -/
def armiesHolds (K L : ℕ) (a : Fin 2) (j : ℕ) : Prop :=
  armiesOccupier j = a ∧ j < armiesBase K L a

theorem armiesOccupier_succ (j : ℕ) : armiesOccupier (j + 1) = armiesAttacker j := by
  unfold armiesOccupier armiesAttacker
  split_ifs <;> first | rfl | (exfalso; omega)

theorem armiesAttacker_succ (j : ℕ) : armiesAttacker (j + 1) = armiesOccupier j := by
  unfold armiesOccupier armiesAttacker
  split_ifs <;> first | rfl | (exfalso; omega)

theorem armiesOccupier_ne (j : ℕ) : armiesOccupier j ≠ armiesAttacker j := by
  unfold armiesOccupier armiesAttacker
  split_ifs <;> decide

theorem armiesOccupier_add_two (j : ℕ) : armiesOccupier (j + 1 + 1) = armiesOccupier j := by
  rw [armiesOccupier_succ, armiesAttacker_succ]

theorem armies_min_base (K L j : ℕ) :
    min (armiesBase K L (armiesAttacker j)) (armiesBase K L (armiesOccupier j)) = min K L := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [armiesBase, armiesAttacker, armiesOccupier, h, min_comm]

theorem armiesM_succ (K L j : ℕ) : armiesM K L (j + 1) = armiesN K L j - 1 := by
  unfold armiesM armiesN
  rw [armiesAttacker_succ]
  omega

theorem armiesN_succ (K L j : ℕ) : armiesN K L (j + 1) = armiesM K L j - 1 := by
  unfold armiesM armiesN
  rw [armiesOccupier_succ]
  omega

theorem armies_lt_min_iff (K L j : ℕ) :
    j < min K L ↔ 1 ≤ armiesM K L j ∧ 1 ≤ armiesN K L j := by
  have := armies_min_base K L j
  unfold armiesM armiesN
  omega

/-- The recursion behind the closed form: an attacker with `m` battalions attacks iff `m ≥ 2`
and the occupier, left with `n - 1` battalions against `m - 1`, would not counterattack. -/
theorem armiesAttacks_rec (m n : ℕ) :
    armiesAttacks m n = true ↔ 2 ≤ m ∧ armiesAttacks (n - 1) (m - 1) = false := by
  simp only [armiesAttacks, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem armiesW_iff (K L j : ℕ) :
    armiesW K L j = true ↔ 2 ≤ armiesM K L j ∧ armiesW K L (j + 1) = false := by
  unfold armiesW
  rw [armiesM_succ, armiesN_succ]
  exact armiesAttacks_rec _ _

theorem armiesPay_attacker_self {K L j : ℕ} (v : ℝ) (hj : j ≤ armiesBase K L (armiesAttacker j)) :
    armiesPay K L v (armiesAttacker j) j = (armiesM K L j : ℝ) := by
  unfold armiesPay armiesM
  simp only [armiesOccupier_ne j, false_and, ↓reduceIte]
  rw [Nat.cast_sub hj]
  ring

theorem armiesPay_attacker_succ {K L j : ℕ} (v : ℝ)
    (hj : j + 1 ≤ armiesBase K L (armiesAttacker j)) :
    armiesPay K L v (armiesAttacker j) (j + 1) =
      (armiesM K L j : ℝ) - 1 + if 2 ≤ armiesM K L j then v else 0 := by
  unfold armiesPay
  rw [armiesOccupier_succ]
  simp only [true_and]
  unfold armiesM
  rw [Nat.cast_sub (by omega)]
  push_cast
  split_ifs <;> first | (exfalso; omega) | ring

theorem armiesPay_attacker_add_two {K L j : ℕ} (v : ℝ)
    (hj : j + 1 + 1 ≤ armiesBase K L (armiesAttacker j)) :
    armiesPay K L v (armiesAttacker j) (j + 1 + 1) = (armiesM K L j : ℝ) - 2 := by
  unfold armiesPay armiesM
  rw [armiesOccupier_add_two]
  simp only [armiesOccupier_ne j, false_and, ↓reduceIte]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The attacker's comparison after `j < min K L` attacks, when the decisions `armiesW` are
followed afterwards: attacking is strictly better iff `armiesW` says attack. -/
theorem armiesPay_compare {K L j : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) (hj : j < min K L) :
    (armiesW K L j = true →
      armiesPay K L v (armiesAttacker j) j <
        armiesPay K L v (armiesAttacker j) (armiesTau K L (j + 1))) ∧
    (armiesW K L j = false →
      armiesPay K L v (armiesAttacker j) (armiesTau K L (j + 1)) <
        armiesPay K L v (armiesAttacker j) j) := by
  have hmn := (armies_lt_min_iff K L j).mp hj
  have hjb : j < armiesBase K L (armiesAttacker j) := by unfold armiesM at hmn; omega
  have hW := armiesW_iff K L j
  have h1 := armies_lt_min_iff K L (j + 1)
  rw [armiesM_succ, armiesN_succ] at h1
  rw [armiesPay_attacker_self v hjb.le]
  constructor
  · intro hw
    obtain ⟨h2, hw1⟩ := hW.mp hw
    have ht : armiesTau K L (j + 1) = j + 1 := by simp [armiesTau, hw1]
    rw [ht, armiesPay_attacker_succ v (by omega)]
    simp only [h2, ↓reduceIte]
    linarith
  · intro hw
    by_cases h2 : 2 ≤ armiesM K L j
    · have hw1 : armiesW K L (j + 1) = true := by
        by_contra hc
        rw [Bool.not_eq_true] at hc
        rw [hW.mpr ⟨h2, hc⟩] at hw
        exact Bool.noConfusion hw
      have hm1 : 2 ≤ armiesM K L (j + 1) := by
        have := (armiesW_iff K L (j + 1)).mp hw1
        exact this.1
      rw [armiesM_succ] at hm1
      have hj1 : j + 1 < min K L := h1.mpr ⟨by omega, by omega⟩
      have ht : armiesTau K L (j + 1) = j + 1 + 1 := by simp [armiesTau, hw1, hj1]
      have hjb2 : j + 1 + 1 ≤ armiesBase K L (armiesAttacker j) := by unfold armiesM at h2; omega
      rw [ht, armiesPay_attacker_add_two v hjb2]
      linarith
    · have hm : armiesM K L j = 1 := by omega
      have hj1 : ¬j + 1 < min K L := fun h => by have := h1.mp h; omega
      have ht : armiesTau K L (j + 1) = j + 1 := by simp [armiesTau, hj1]
      rw [ht, armiesPay_attacker_succ v (by unfold armiesM at hm; omega)]
      rw [hm]
      norm_num

/-- Exercise 101.3: the game form of the armies game. A history is a list of `true` (attack)
moves, possibly ended by `false` (no attack); the play ends when an army has no battalion left,
that is after `min K L` attacks. -/
def armiesForm (K L : ℕ) : ExtensiveGameForm (Fin 2) Bool where
  H := {h | false ∉ h.dropLast ∧ h.length ≤ min K L}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    refine ⟨stopForm.mem_of_append_mem h h' hm.1, ?_⟩
    have := hm.2
    rw [List.length_append] at this
    omega
  player h := armiesAttacker h.length

/-- The number of attacks in a (finite) sequence of moves. -/
def armiesIdx : ActionSeq Bool → ℕ := Sum.elim (fun h => h.count true) fun _ => 0

/-- The payoff of army `a` at a terminal history. -/
noncomputable def armiesU (K L : ℕ) (v : ℝ) (a : Fin 2) (z : (armiesForm K L).Terminal) : ℝ :=
  armiesPay K L v a (armiesIdx z.1)

/-- **Exercise 101.3** (O&R, p. 101): the armies game. Army 1 (`K` battalions) and army 2 (`L`
battalions, one of which holds the island) alternately decide whether to attack the island
(army 1 first); an attack destroys the occupying battalion and one attacking battalion, and the
attacker occupies the island if it has a battalion left. Each army's payoff is its number of
surviving battalions plus `v` if it holds the island, `1 < v < 2`. -/
abbrev armiesGame (K L : ℕ) (v : ℝ) : ExtensiveGame (Fin 2) Bool where
  form := armiesForm K L
  pref a := UtilityPref (armiesU K L v a)
  isPreference _ := (claim_1_4_b _).1

theorem armiesForm_mem_append_singleton {K L : ℕ} {h : List Bool} {b : Bool} :
    h ++ [b] ∈ (armiesForm K L).H ↔ false ∉ h ∧ h.length + 1 ≤ min K L := by
  change false ∉ (h ++ [b]).dropLast ∧ (h ++ [b]).length ≤ min K L ↔ _
  rw [List.dropLast_concat, List.length_append, List.length_singleton]

theorem armiesForm_isNonterminal_iff {K L : ℕ} {h : List Bool} :
    (armiesForm K L).IsNonterminal h ↔ false ∉ h ∧ h.length < min K L := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨b, hb⟩
    have := armiesForm_mem_append_singleton.mp hb
    exact ⟨this.1, by omega⟩
  · intro hh
    exact ⟨true, armiesForm_mem_append_singleton.mpr ⟨hh.1, by omega⟩⟩

theorem armies_isNonterminal_rep {K L j : ℕ} (hj : j < min K L) :
    (armiesForm K L).IsNonterminal (List.replicate j true) :=
  armiesForm_isNonterminal_iff.mpr ⟨by simp, by simpa using hj⟩

theorem armies_mem_rep {K L j : ℕ} (hj : j ≤ min K L) :
    List.replicate j true ∈ (armiesForm K L).H := by
  refine ⟨fun hf => ?_, by simpa using hj⟩
  have := List.dropLast_subset _ hf
  simp at this

theorem armies_mem_stop {K L j : ℕ} (hj : j < min K L) :
    List.replicate j true ++ [false] ∈ (armiesForm K L).H :=
  armiesForm_mem_append_singleton.mpr ⟨by simp, by simpa using hj⟩

theorem armies_mem_attack {K L j : ℕ} (hj : j < min K L) :
    List.replicate j true ++ [true] ∈ (armiesForm K L).H :=
  armiesForm_mem_append_singleton.mpr ⟨by simp, by simpa using hj⟩

theorem armies_eq_rep {K L : ℕ} {k : List Bool} (hk : (armiesForm K L).IsNonterminal k) :
    ∃ j, k = List.replicate j true ∧ j < min K L := by
  obtain ⟨hf, hl⟩ := armiesForm_isNonterminal_iff.mp hk
  refine ⟨k.length, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩, hl⟩
  cases b
  · exact absurd hb hf
  · rfl

theorem armies_player_rep (K L j : ℕ) :
    (armiesForm K L).player (List.replicate j true) = armiesAttacker j := by
  change armiesAttacker (List.replicate j true).length = _
  rw [List.length_replicate]

theorem armies_idx_stop {K L j : ℕ} (s : Profile (armiesForm K L).Strategy) (hj : j < min K L) :
    armiesIdx ((armiesForm K L).outcomeFrom s (List.replicate j true ++ [false])
      (armies_mem_stop hj)).1 = j := by
  have hn : ¬(armiesForm K L).IsNonterminal (List.replicate j true ++ [false]) := fun h =>
    (armiesForm_isNonterminal_iff.mp h).1 (by simp)
  rw [(armiesForm K L).outcomeFrom_of_not_isNonterminal s _ hn]
  simp [armiesIdx]

theorem armies_idx_end {K L : ℕ} (s : Profile (armiesForm K L).Strategy) :
    armiesIdx ((armiesForm K L).outcomeFrom s (List.replicate (min K L) true)
      (armies_mem_rep le_rfl)).1 = min K L := by
  have hn : ¬(armiesForm K L).IsNonterminal (List.replicate (min K L) true) := fun h => by
    have := (armiesForm_isNonterminal_iff.mp h).2
    simp at this
  rw [(armiesForm K L).outcomeFrom_of_not_isNonterminal s _ hn]
  simp [armiesIdx]

/-- If the attack decisions `armiesW` are taken from `j` attacks on, the play from `j` attacks
ends after `armiesTau K L j` attacks. -/
theorem armies_idx_outcomeFrom {K L j : ℕ} (s : Profile (armiesForm K L).Strategy)
    (hj : j ≤ min K L)
    (hact : ∀ k (hk : k < min K L), j ≤ k →
      (armiesForm K L).act s (List.replicate k true) (armies_isNonterminal_rep hk) =
        armiesW K L k) :
    armiesIdx ((armiesForm K L).outcomeFrom s (List.replicate j true) (armies_mem_rep hj)).1 =
      armiesTau K L j := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · have hnt := armies_isNonterminal_rep hlt
    rw [(armiesForm K L).outcomeFrom_eq_append_act s hnt]
    cases hW : armiesW K L j with
    | false =>
      have ha : (armiesForm K L).act s (List.replicate j true) hnt = false :=
        (hact j hlt le_rfl).trans hW
      rw [(armiesForm K L).outcomeFrom_congr s (by rw [ha]) _ (armies_mem_stop hlt),
        armies_idx_stop s hlt]
      simp [armiesTau, hW]
    | true =>
      have ha : (armiesForm K L).act s (List.replicate j true) hnt = true :=
        (hact j hlt le_rfl).trans hW
      have hτ : armiesTau K L j = j + 1 := by simp [armiesTau, hW, hlt]
      rw [hτ, (armiesForm K L).outcomeFrom_congr s
        (by rw [ha, ← List.replicate_succ']) _ (armies_mem_rep hlt)]
      by_cases h1 : j + 1 < min K L
      · have hnt1 := armies_isNonterminal_rep h1
        have hW1 : armiesW K L (j + 1) = false := ((armiesW_iff K L j).mp hW).2
        have ha1 : (armiesForm K L).act s (List.replicate (j + 1) true) hnt1 = false :=
          (hact (j + 1) h1 (by omega)).trans hW1
        rw [(armiesForm K L).outcomeFrom_eq_append_act s hnt1,
          (armiesForm K L).outcomeFrom_congr s (by rw [ha1]) _ (armies_mem_stop h1),
          armies_idx_stop s h1]
      · have he : j + 1 = min K L := by omega
        have := armies_idx_end s
        rw [(armiesForm K L).outcomeFrom_congr s (by rw [← he]) _ (armies_mem_rep le_rfl), this, he]
  · subst heq
    rw [armies_idx_end s]
    simp [armiesTau]

/-- In every subgame perfect equilibrium of the armies game the attacker after `j` attacks takes
the decision `armiesW K L j` (downward induction on `j`, by the one deviation property). -/
theorem armies_act_of_isSubgamePerfect {K L : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2)
    {s : Profile (armiesForm K L).Strategy} (hs : (armiesGame K L v).IsSubgamePerfect s) :
    ∀ j (hj : j < min K L),
      (armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) =
        armiesW K L j := by
  have hd := hs.noProfitableOneDeviation
  suffices key : ∀ d j (hj : j < min K L), min K L - j ≤ d →
      (armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) =
        armiesW K L j from
    fun j hj => key _ j hj le_rfl
  intro d
  induction d with
  | zero => intro j hj hd0; omega
  | succ d ih =>
    intro j hj hdj
    have hT := armies_idx_outcomeFrom s (j := j + 1) hj fun k hk hjk => ih k hk (by omega)
    have hnt := armies_isNonterminal_rep hj
    have hc := armiesPay_compare hv1 hv2 hj
    have e1 : (armiesForm K L).outcomeFrom s (List.replicate j true ++ [true])
        (armies_mem_attack hj) =
        (armiesForm K L).outcomeFrom s (List.replicate (j + 1) true) (armies_mem_rep hj) :=
      (armiesForm K L).outcomeFrom_congr s List.replicate_succ'.symm _ _
    have hdf : armiesU K L v (armiesAttacker j) ((armiesForm K L).outcomeFrom s
        (List.replicate j true ++ [false]) (armies_mem_stop hj)) ≤
        armiesU K L v (armiesAttacker j)
          ((armiesForm K L).outcomeFrom s (List.replicate j true) hnt.1) := by
      have := hd _ hnt false (armies_mem_stop hj)
      rw [armies_player_rep] at this
      exact this
    have hdt : armiesU K L v (armiesAttacker j) ((armiesForm K L).outcomeFrom s
        (List.replicate j true ++ [true]) (armies_mem_attack hj)) ≤
        armiesU K L v (armiesAttacker j)
          ((armiesForm K L).outcomeFrom s (List.replicate j true) hnt.1) := by
      have := hd _ hnt true (armies_mem_attack hj)
      rw [armies_player_rep] at this
      exact this
    unfold armiesU at hdf hdt
    rw [armies_idx_stop s hj] at hdf
    rw [e1, hT] at hdt
    rw [(armiesForm K L).outcomeFrom_eq_append_act s hnt] at hdf hdt
    have hgoal : ∀ b, (armiesForm K L).act s (List.replicate j true) hnt = b →
        b = armiesW K L j := by
      intro b hb
      cases b with
      | false =>
        rw [(armiesForm K L).outcomeFrom_congr s (by rw [hb]) _ (armies_mem_stop hj),
          armies_idx_stop s hj] at hdt
        cases hW : armiesW K L j with
        | false => rfl
        | true => exact absurd hdt (not_le.mpr (hc.1 hW))
      | true =>
        rw [(armiesForm K L).outcomeFrom_congr s (by rw [hb]) _ (armies_mem_attack hj), e1,
          hT] at hdf
        cases hW : armiesW K L j with
        | false => exact absurd hdf (not_le.mpr (hc.2 hW))
        | true => rfl
    exact hgoal _ rfl

/-- The profile in which the attacker after `j` attacks takes the decision `armiesW K L j`. -/
def armiesProfile (K L : ℕ) : Profile (armiesForm K L).Strategy :=
  (armiesForm K L).ofChoiceProfile (fun h => armiesW K L h.length) fun _ hh =>
    armiesForm_mem_append_singleton.mpr
      ⟨(armiesForm_isNonterminal_iff.mp hh).1, (armiesForm_isNonterminal_iff.mp hh).2⟩

theorem armiesProfile_act {K L j : ℕ} (hj : j < min K L) :
    (armiesForm K L).act (armiesProfile K L) (List.replicate j true)
      (armies_isNonterminal_rep hj) = armiesW K L j := by
  change armiesW K L (List.replicate j true).length = _
  rw [List.length_replicate]

theorem armiesForm_hasFiniteHorizon (K L : ℕ) : (armiesForm K L).HasFiniteHorizon :=
  ⟨min K L, fun _ hh => hh.2⟩

/-- `armiesProfile` is a subgame perfect equilibrium (one deviation property). -/
theorem armiesProfile_isSubgamePerfect {K L : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) :
    (armiesGame K L v).IsSubgamePerfect (armiesProfile K L) := by
  refine ((armiesGame K L v).one_deviation_property (armiesForm_hasFiniteHorizon K L)
    _).mpr ?_
  intro k hk b hb
  obtain ⟨j, rfl, hj⟩ := armies_eq_rep hk
  have hT0 := armies_idx_outcomeFrom (armiesProfile K L) hj.le fun i hi _ => armiesProfile_act hi
  have hT1 := armies_idx_outcomeFrom (armiesProfile K L) (j := j + 1) hj
    fun i hi _ => armiesProfile_act hi
  have hc := armiesPay_compare (v := v) hv1 hv2 hj
  change armiesU K L v _ _ ≤ armiesU K L v _ _
  rw [armies_player_rep]
  unfold armiesU
  rw [hT0]
  cases b with
  | false =>
    rw [armies_idx_stop _ hj]
    cases hW : armiesW K L j with
    | false => simp [armiesTau, hW]
    | true =>
      have hW1 : armiesW K L (j + 1) = false := ((armiesW_iff K L j).mp hW).2
      have := hc.1 hW
      have e : armiesTau K L j = armiesTau K L (j + 1) := by simp [armiesTau, hW, hW1, hj]
      rw [e]
      exact this.le
  | true =>
    rw [(armiesForm K L).outcomeFrom_congr _ List.replicate_succ'.symm hb (armies_mem_rep hj),
      hT1]
    cases hW : armiesW K L j with
    | false =>
      have e : armiesTau K L j = j := by simp [armiesTau, hW]
      rw [e]
      exact (hc.2 hW).le
    | true =>
      have hW1 : armiesW K L (j + 1) = false := ((armiesW_iff K L j).mp hW).2
      have e : armiesTau K L j = armiesTau K L (j + 1) := by simp [armiesTau, hW, hW1, hj]
      rw [e]

/-- The armies game has at most one subgame perfect equilibrium. -/
theorem armies_isSubgamePerfect_unique {K L : ℕ} {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2)
    {s t : Profile (armiesForm K L).Strategy} (hs : (armiesGame K L v).IsSubgamePerfect s)
    (ht : (armiesGame K L v).IsSubgamePerfect t) : s = t := by
  funext i
  refine (armiesForm K L).strategy_ext fun k hk hp => ?_
  subst hp
  obtain ⟨j, rfl, hj⟩ := armies_eq_rep hk
  exact (armies_act_of_isSubgamePerfect hv1 hv2 hs j hj).trans
    (armies_act_of_isSubgamePerfect hv1 hv2 ht j hj).symm

theorem armiesTau_zero {K L : ℕ} (hL : 1 ≤ L) :
    armiesTau K L 0 = if 2 ≤ K ∧ L ≤ 2 * (K / 2) then 1 else 0 := by
  have hM : armiesM K L 0 = K := by simp [armiesM, armiesBase, armiesAttacker]
  have hN : armiesN K L 0 = L := by simp [armiesN, armiesBase, armiesOccupier]
  unfold armiesTau armiesW armiesAttacks
  rw [hM, hN]
  by_cases hc : 2 ≤ K ∧ L ≤ 2 * (K / 2)
  · have h0 : 0 < min K L := by omega
    simp [hc, h0]
  · simp [hc]

/-- Army 1 holds the island at the end of the play of the subgame perfect equilibrium iff
`K ≥ 2` and `L ≤ 2⌊K/2⌋`; otherwise army 2 does. -/
theorem armiesHolds_tau_zero {K L : ℕ} (hL : 1 ≤ L) :
    (armiesHolds K L 0 (armiesTau K L 0) ↔ 2 ≤ K ∧ L ≤ 2 * (K / 2)) ∧
      (armiesHolds K L 1 (armiesTau K L 0) ↔ ¬(2 ≤ K ∧ L ≤ 2 * (K / 2))) := by
  rw [armiesTau_zero hL]
  by_cases hc : 2 ≤ K ∧ L ≤ 2 * (K / 2)
  · simp only [hc, and_self, ↓reduceIte, not_true_eq_false, iff_false, iff_true]
    simp [armiesHolds, armiesOccupier, armiesBase]
    omega
  · simp only [hc, ↓reduceIte, iff_false, not_false_eq_true, iff_true]
    simp [armiesHolds, armiesOccupier, armiesBase]
    omega

/-- The closed form of the winner condition: `K ≥ 2` and `L ≤ 2⌊K/2⌋` iff `L < K`, or `L = K`
with `K` even (when `L ≥ 1`). -/
theorem armies_win_iff {K L : ℕ} (hL : 1 ≤ L) :
    (2 ≤ K ∧ L ≤ 2 * (K / 2)) ↔ L < K ∨ (L = K ∧ K % 2 = 0) := by
  omega

/-- **Exercise 101.3** (O&R, p. 101). In the armies game (`armiesGame K L v`, army 2's `L`
battalions including the one holding the island, `L ≥ 1`, `1 < v < 2`):
* there is a unique subgame perfect equilibrium;
* in it the attacker, with `m` battalions against an occupier with `n`, attacks iff `m ≥ 2` and
  `n ≤ 2⌊m/2⌋`; an attack is never answered by a counterattack;
* army 1 wins (holds the island at the end) iff `K ≥ 2` and `L ≤ 2⌊K/2⌋`, that is iff `L < K`,
  or `L = K` with `K` even; otherwise army 2 keeps the island. -/
theorem exercise_101_3 (K L : ℕ) (hL : 1 ≤ L) {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) :
    (∃! s, (armiesGame K L v).IsSubgamePerfect s) ∧
    (∀ s, (armiesGame K L v).IsSubgamePerfect s → ∀ j (hj : j < min K L),
      ((armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) = true ↔
        2 ≤ armiesM K L j ∧ armiesN K L j ≤ 2 * (armiesM K L j / 2)) ∧
      ∀ hj1 : j + 1 < min K L,
        (armiesForm K L).act s (List.replicate j true) (armies_isNonterminal_rep hj) = true →
        (armiesForm K L).act s (List.replicate (j + 1) true) (armies_isNonterminal_rep hj1) =
          false) ∧
    (∀ s, (armiesGame K L v).IsSubgamePerfect s →
      (armiesHolds K L 0 (armiesIdx ((armiesForm K L).outcome s).1) ↔
        L < K ∨ (L = K ∧ K % 2 = 0)) ∧
      (armiesHolds K L 1 (armiesIdx ((armiesForm K L).outcome s).1) ↔
        ¬(L < K ∨ (L = K ∧ K % 2 = 0)))) := by
  refine ⟨⟨armiesProfile K L, armiesProfile_isSubgamePerfect hv1 hv2, fun t ht =>
    armies_isSubgamePerfect_unique hv1 hv2 ht (armiesProfile_isSubgamePerfect hv1 hv2)⟩,
    fun s hs j hj => ⟨?_, fun hj1 ha => ?_⟩, fun s hs => ?_⟩
  · rw [armies_act_of_isSubgamePerfect hv1 hv2 hs j hj]
    simp [armiesW, armiesAttacks]
  · rw [armies_act_of_isSubgamePerfect hv1 hv2 hs j hj] at ha
    rw [armies_act_of_isSubgamePerfect hv1 hv2 hs (j + 1) hj1]
    exact ((armiesW_iff K L j).mp ha).2
  · have hidx : armiesIdx ((armiesForm K L).outcome s).1 = armiesTau K L 0 :=
      armies_idx_outcomeFrom s (Nat.zero_le _) fun k hk _ =>
        armies_act_of_isSubgamePerfect hv1 hv2 hs k hk
    rw [hidx, ← armies_win_iff hL]
    exact armiesHolds_tau_zero hL

/-- **Exercise 101.3** (O&R, p. 101), the other reading of the data: if army 2's `L` battalions
do not include the one initially holding the island (so army 2 has `L + 1`), army 1 wins in the
unique subgame perfect equilibrium iff `K ≥ 2` and `L + 1 ≤ 2⌊K/2⌋`, that is iff `L + 1 < K`,
or `L + 1 = K` with `K` even. -/
theorem exercise_101_3_excluding_occupier (K L : ℕ) {v : ℝ} (hv1 : 1 < v) (hv2 : v < 2) :
    (∃! s, (armiesGame K (L + 1) v).IsSubgamePerfect s) ∧
    ∀ s, (armiesGame K (L + 1) v).IsSubgamePerfect s →
      (armiesHolds K (L + 1) 0 (armiesIdx ((armiesForm K (L + 1)).outcome s).1) ↔
        2 ≤ K ∧ L + 1 ≤ 2 * (K / 2)) := by
  obtain ⟨h1, -, h3⟩ := exercise_101_3 K (L + 1) (by omega) hv1 hv2
  refine ⟨h1, fun s hs => ?_⟩
  rw [(h3 s hs).1, armies_win_iff (by omega)]

end OR.PerfectInformation
