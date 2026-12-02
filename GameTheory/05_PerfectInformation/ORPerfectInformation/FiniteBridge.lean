/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.StrategicForm
import MWGDynamicGames.Zermelo
import MWGDynamicGames.StrictBI
import MWGDynamicGames.DominanceBI

/-!
# The bridge from finite O&R games to MWG's finite trees (O&R §6.1-6.2, pp. 89-100)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.1-6.2. This module connects a
FINITE extensive game with perfect information in O&R's form (`ExtensiveGame`, histories in
book order, preferences over terminal histories) to the finite game trees of Mas-Colell,
Whinston and Green, Chapters 7 and 9 (`MWG.NoncooperativeGames.ExtensiveForm`, histories stored
latest-first, real payoffs), so that MWG's results on backward induction transfer to O&R's
games: Kuhn's theorem (MWG `exists_backwardInduction`), the one-deviation property (MWG
`isSPNE_iff_oneShotOptimal`), uniqueness without indifference (MWG `proposition_9_B_2`) and
backward induction versus iterated weak dominance (MWG `exercise_9_D_1`).

## The bridge

Given a game form `F` whose set of finite histories `F.H` is finite (`hfin : F.H.Finite`), in
which the empty history is nonterminal (`h0`; otherwise the game has no move at all), a finite
type of actions (`[Fintype A]`, which MWG's trees require) and payoff functions
`u : N → F.Terminal → ℝ`, `F.toMWG hfin h0 u` is the MWG extensive form with

* nodes: the reversed histories `h.reverse` (`mem_toMWG_nodes`);
* information sets: the nonterminal histories themselves (`BridgeInfo`), one per decision node,
  so the tree has perfect information (`toMWG_perfectInformation`) and no moves of nature
  (`toMWG_player_ne_none`);
* `C(h) = A(h)` (`mem_toMWG_avail`), mover `P(h)`, and payoff `uᵢ(h)` at the terminal node
  `h.reverse` (`toMWG_payoff_reverse`).

Decision and terminal nodes are the reversed nonterminal and terminal histories
(`toMWG_isDecision_iff`, `toMWG_isTerminal_iff`).

## Transfer results

* Strategies: `toMWGStrategy i : F.Strategy i ≃ (F.toMWG hfin h0 u).PureStrategy i`, and on
  profiles `toMWGProfile`, which commutes with unilateral changes (`toMWGProfile_update`).
* Outcomes: the continuation payoff of the MWG tree from `h.reverse` under the induced pure
  profile is `uᵢ` of the terminal history reached from `h` (`toMWG_cont`); the outcome `O(s)`
  is a finite terminal history whose reverse is the terminal node reached with probability one
  (`toMWG_outcome_reach`), and the induced normal-form payoff is `uᵢ(O(s))`
  (`toMWG_toNormalForm_payoff`).
* Nash equilibrium: `toMWG_isNashEquilibrium_iff` (O&R Definition 93.1 ↔ MWG's Nash
  equilibrium of the induced normal form).
* Subgame perfection and one deviation: `NoProfitableOneDeviation` is the condition of Lemma
  98.2 (no player gains by changing only his action at a history `h`, written with the terminal
  histories reached from `h` and from `(h, a)`); `toMWG_oneShotOptimalAt_iff` identifies it,
  node by node, with MWG's one-shot optimality, `toMWG_isSPNE_iff_noProfitableOneDeviation`
  with MWG `IsSPNE` of the induced pure profile, and `toMWG_isSubgamePerfect_iff_isSPNE` proves
  O&R subgame perfection ⟺ MWG `IsSPNE`; `toMWG_isBackwardInduction_iff` adds MWG's
  `IsBackwardInduction`.
* Corollaries for every finite game with finitely many actions (no payoff representation in
  the statements: one exists by Kreps Proposition 1.8): `bridge_isSubgamePerfect_iff_oneDeviation`
  (Lemma 98.2 for finite games), `bridge_exists_isSubgamePerfect` (Kuhn's theorem, Proposition
  99.2), `bridge_exists_isNashEquilibrium`, `bridge_isSubgamePerfect_unique` and
  `bridge_existsUnique_isSubgamePerfect` (uniqueness when no player is indifferent between two
  terminal histories), `bridge_act_eq_of_strict` (MWG's strict backward induction below a
  history `h₀`) and `bridge_dominanceBI` (an order of iterated elimination of weakly dominated
  strategies, MWG's pure `WDDeletionStep`, in the strategic form `outcomeNormalForm u` leaving
  only the subgame perfect outcome).
* Instance: Figure 96.2 (`fig96_2Game`) through the bridge: `bridge_fig96_2` (`(A, R)` is the
  unique subgame perfect equilibrium; the bridge tree and the induced MWG SPNE),
  `bridge_fig96_2_strict`, `bridge_fig96_2_dominance`.

## Hypotheses

The transfer corollaries assume `F.H.Finite` and `[Finite A]` (MWG's trees need a finite type of
actions; every finite game of the chapter has one). A finite game whose action type is
infinite is not covered: it would need a further re-encoding of the actions that occur in `H`
(not done here).

General lemmas used by the bridge and valid in every game (no finiteness): `act_update_self`,
`act_update_of_ne`, `playFrom_eq_of_act_eq`, `deviateAt`, `outcomeFrom_update_of_agree` and
`IsSubgamePerfect.noProfitableOneDeviation`.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function
open MWG.NoncooperativeGames MWG.DynamicGames

variable {N A : Type*}

/-! ### General lemmas: unilateral changes and deviations at one history -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If player `i` moves at `h`, the action at `h` under `(s₋ᵢ, σ)` is the one `σ` prescribes. -/
theorem act_update_self [DecidableEq N] (s : Profile F.Strategy) {i : N} (σ : F.Strategy i)
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h = i) :
    F.act (update s i σ) h hh = (σ ⟨h, hh, hp⟩).1 := by
  subst hp
  simp only [act, update_self]

/-- If player `i` does not move at `h`, changing his strategy does not change the action
at `h`. -/
theorem act_update_of_ne [DecidableEq N] (s : Profile F.Strategy) {i : N} (σ : F.Strategy i)
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h ≠ i) :
    F.act (update s i σ) h hh = F.act s h hh := by
  simp only [act, update_of_ne hp]

/-- Two profiles prescribing the same actions at every nonterminal history extending `g` have
the same play from `g`. -/
theorem playFrom_eq_of_act_eq {s t : Profile F.Strategy} {g : List A}
    (hst : ∀ q (hq : F.IsNonterminal q), g <+: q → F.act s q hq = F.act t q hq) (n : ℕ) :
    F.playFrom s g n = F.playFrom t g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.playFrom_succ, F.playFrom_succ, ← ih]
    by_cases hq : F.IsNonterminal (F.playFrom s g n)
    · rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal t hq,
        hst _ hq (F.playFrom_prefix s g (Nat.zero_le n))]
    · rw [F.step_of_not_isNonterminal s hq, F.step_of_not_isNonterminal t hq]

/-- If the empty history is not nonterminal, no history is (the game has no move). -/
theorem not_isNonterminal_of_nil (h0 : ¬F.IsNonterminal []) (h : List A) :
    ¬F.IsNonterminal h := by
  rintro ⟨-, a, ha⟩
  apply h0
  cases h with
  | nil => exact ⟨F.nil_mem, a, ha⟩
  | cons b t => exact ⟨F.nil_mem, b, F.mem_of_append_mem [b] (t ++ [a]) ha⟩

/-- The strategy of player `i` that takes the action `a` at the history `h` and follows `σ`
at every other history (a deviation "at one history only", O&R Lemma 98.2, p. 98). -/
def deviateAt [DecidableEq A] {i : N} (σ : F.Strategy i) (h : List A) (a : A)
    (ha : h ++ [a] ∈ F.H) : F.Strategy i :=
  fun g => if hg : g.1 = h then ⟨a, by rw [mem_actionSet, hg]; exact ha⟩ else σ g

/-- A deviation by the mover `i = P(h)` at the history `h` only: the terminal history reached
from `h` under `(s₋ᵢ, σ)` is the one reached under `s` from `(h, σ(h))`. -/
theorem outcomeFrom_update_of_agree [DecidableEq N] (s : Profile F.Strategy) {i : N}
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h = i) (σ : F.Strategy i)
    (hσ : ∀ g : {g : List A // F.IsNonterminal g ∧ F.player g = i}, g.1 ≠ h → σ g = s i g) :
    F.outcomeFrom (update s i σ) h hh.1 =
      F.outcomeFrom s (h ++ [(σ ⟨h, hh, hp⟩).1]) (σ ⟨h, hh, hp⟩).2 := by
  have h1 : F.playFrom (update s i σ) h 1 = h ++ [(σ ⟨h, hh, hp⟩).1] := by
    rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal _ hh,
      F.act_update_self s σ hh hp]
  have hagree : ∀ q (hq : F.IsNonterminal q), h ++ [(σ ⟨h, hh, hp⟩).1] <+: q →
      F.act (update s i σ) q hq = F.act s q hq := by
    intro q hq hpre
    by_cases hqi : F.player q = i
    · rw [F.act_update_self s σ hq hqi]
      have hne : q ≠ h := by
        rintro rfl
        have := hpre.length_le
        simp at this
      rw [hσ ⟨q, hq, hqi⟩ hne]
      subst hqi
      rfl
    · exact F.act_update_of_ne s σ hq hqi
  rw [← F.outcomeFrom_playFrom (update s i σ) hh.1 1,
    F.outcomeFrom_congr (update s i σ) h1 _ (σ ⟨h, hh, hp⟩).2]
  exact F.outcomeFrom_eq_of_playFrom_eq _ (F.playFrom_eq_of_act_eq hagree)

/-- Deviating at `h` to `a` only: the terminal history reached from `h` is the one reached
under `s` from `(h, a)`. -/
theorem outcomeFrom_update_deviateAt [DecidableEq N] [DecidableEq A] (s : Profile F.Strategy)
    {h : List A} (hh : F.IsNonterminal h) {a : A} (ha : h ++ [a] ∈ F.H) :
    F.outcomeFrom (update s (F.player h) (F.deviateAt (s (F.player h)) h a ha)) h hh.1 =
      F.outcomeFrom s (h ++ [a]) ha := by
  rw [F.outcomeFrom_update_of_agree s hh rfl _ fun g hg => by simp [deviateAt, hg]]
  exact F.outcomeFrom_congr s (by simp [deviateAt]) _ ha

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- The condition of the one deviation property (O&R Lemma 98.2, p. 98): at every nonterminal
history `h`, the mover `P(h)` does not gain by changing only his action at `h`. With
`O_h(s)` the terminal history reached from `h`, this says that `O_h(s) ≿_{P(h)} O_{(h,a)}(s)`
for every `a ∈ A(h)` (`outcomeFrom_update_deviateAt` identifies `O_{(h,a)}(s)` with the
outcome from `h` of the deviation that plays `a` at `h` only). -/
def NoProfitableOneDeviation (s : Profile G.form.Strategy) : Prop :=
  ∀ (h : List A) (hh : G.form.IsNonterminal h) (a : A) (ha : h ++ [a] ∈ G.form.H),
    G.pref (G.form.player h) (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom s (h ++ [a]) ha)

/-- The one deviation condition, stated with deviant strategies: for every history `h` and
every strategy `σ` of the mover `i = P(h)` that differs from `sᵢ` at most at `h`,
`O_h(s) ≿ᵢ O_h(s₋ᵢ, σ)`. -/
theorem noProfitableOneDeviation_iff [DecidableEq N] (s : Profile G.form.Strategy) :
    G.NoProfitableOneDeviation s ↔
      ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
        ∀ σ : G.form.Strategy i,
          (∀ g : {g : List A // G.form.IsNonterminal g ∧ G.form.player g = i},
            g.1 ≠ h → σ g = s i g) →
          G.pref i (G.form.outcomeFrom s h hh.1) (G.form.outcomeFrom (update s i σ) h hh.1) := by
  classical
  constructor
  · intro hs i h hh hp σ hσ
    rw [G.form.outcomeFrom_update_of_agree s hh hp σ hσ]
    subst hp
    exact hs h hh _ _
  · intro hs h hh a ha
    have := hs _ h hh rfl (G.form.deviateAt (s (G.form.player h)) h a ha)
      fun g hg => by simp [ExtensiveGameForm.deviateAt, hg]
    rwa [G.form.outcomeFrom_update_deviateAt s hh ha] at this

/-- A subgame perfect equilibrium has no profitable deviation at a single history (the easy
half of O&R Lemma 98.2, valid in every game). -/
theorem IsSubgamePerfect.noProfitableOneDeviation {G : ExtensiveGame N A}
    {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) :
    G.NoProfitableOneDeviation s := by
  classical
  rw [isSubgamePerfect_iff_outcomeFrom] at hs
  intro h hh a ha
  have := hs h hh _ (others_update s _ (G.form.deviateAt (s (G.form.player h)) h a ha))
  rwa [G.form.outcomeFrom_update_deviateAt s hh ha] at this

end ExtensiveGame

/-! ### Finite game forms: plays end -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- In a game form with finitely many histories every play stops at a terminal history. -/
theorem exists_not_isNonterminal_playFrom (hfin : F.H.Finite) (s : Profile F.Strategy)
    (h : List A) : ∃ n, ¬F.IsNonterminal (F.playFrom s h n) := by
  obtain ⟨L, hL⟩ := F.hasFiniteHorizon_of_isFinite (F.isFinite_iff.mpr hfin)
  by_contra hc
  have hall : ∀ n, F.IsNonterminal (F.playFrom s h n) := fun n => not_not.mp fun hn => hc ⟨n, hn⟩
  have hlen := F.length_playFrom s h (n := L + 1) fun k _ => hall k
  have := hL _ (hall (L + 1)).1
  omega

/-- In a game form with finitely many histories the terminal history reached from `h` is the
finite history at which the play stops. -/
theorem exists_outcomeFrom_eq_inl (hfin : F.H.Finite) (s : Profile F.Strategy) {h : List A}
    (hh : h ∈ F.H) :
    ∃ n, ¬F.IsNonterminal (F.playFrom s h n) ∧
      (F.outcomeFrom s h hh).1 = Sum.inl (F.playFrom s h n) := by
  obtain ⟨n, hn⟩ := F.exists_not_isNonterminal_playFrom hfin s h
  exact ⟨n, hn, F.eq_inl_of_reaches s (F.outcomeFrom s h hh).2 (F.reaches_outcomeFrom s h hh) hn⟩

/-! ### The MWG tree of a finite game form -/

variable (hfin : F.H.Finite)

open Classical in
/-- The nonterminal histories of a finite game form, as a finite set (book order). -/
noncomputable def bridgeDecisions : Finset (List A) := hfin.toFinset.filter F.IsNonterminal

theorem mem_bridgeDecisions {h : List A} : h ∈ F.bridgeDecisions hfin ↔ F.IsNonterminal h := by
  classical
  simp only [bridgeDecisions, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun hh => hh.2, fun hh => ⟨hh.1, hh⟩⟩

/-- The information sets of the MWG tree of a finite game form: its nonterminal histories
(perfect information: one decision node per information set). -/
abbrev BridgeInfo : Type _ := {h : List A // h ∈ F.bridgeDecisions hfin}

theorem mem_image_reverse [DecidableEq A] {x : List A} :
    x ∈ hfin.toFinset.image List.reverse ↔ x.reverse ∈ F.H := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [List.reverse_reverse]
    exact hfin.mem_toFinset.mp hh
  · intro hx
    exact ⟨x.reverse, hfin.mem_toFinset.mpr hx, List.reverse_reverse x⟩

variable [DecidableEq A] [Fintype A] (h0 : F.IsNonterminal []) (u : N → F.Terminal → ℝ)

open Classical in
/-- **The bridge.** The MWG extensive form (MWG §7.C) of a finite O&R game form `F` with
payoffs `u`: nodes are the reversed histories (MWG stores the latest action first), the
information sets are the nonterminal histories (perfect information), `C(h) = A(h)`, player
`P(h)` moves at `h`, there are no moves of nature, and the payoff at the terminal node
`h.reverse` is `u(h)`. The hypothesis `h0` (the empty history is nonterminal) only supplies a
default information set; a game without it has no move. -/
noncomputable def toMWG : ExtensiveForm N A (F.BridgeInfo hfin) where
  nodes := hfin.toFinset.image List.reverse
  nil_mem := (F.mem_image_reverse hfin).mpr F.nil_mem
  tail_mem x hx := by
    rw [F.mem_image_reverse hfin] at hx ⊢
    cases x with
    | nil => exact hx
    | cons a t =>
      rw [List.reverse_cons] at hx
      exact F.mem_of_append_mem _ _ hx
  info x := if hx : x.reverse ∈ F.bridgeDecisions hfin then ⟨x.reverse, hx⟩
    else ⟨[], (F.mem_bridgeDecisions hfin).mpr h0⟩
  avail k := Finset.univ.filter fun a => k.1 ++ [a] ∈ F.H
  avail_spec x hx hb a := by
    obtain ⟨b, hb⟩ := hb
    rw [F.mem_image_reverse hfin, List.reverse_cons] at hb
    have hmem : x.reverse ∈ F.bridgeDecisions hfin :=
      (F.mem_bridgeDecisions hfin).mpr ⟨F.mem_of_append_mem _ _ hb, b, hb⟩
    rw [F.mem_image_reverse hfin, List.reverse_cons]
    simp [hmem]
  info_surj k := by
    have hk := (F.mem_bridgeDecisions hfin).mp k.2
    obtain ⟨b, hb⟩ := hk.2
    refine ⟨k.1.reverse, (F.mem_image_reverse hfin).mpr (by simpa using hk.1), ⟨b, ?_⟩, ?_⟩
    · rw [F.mem_image_reverse hfin, List.reverse_cons, List.reverse_reverse]
      exact hb
    · have hmem : k.1.reverse.reverse ∈ F.bridgeDecisions hfin := by
        rw [List.reverse_reverse]
        exact k.2
      simp only [hmem, ↓reduceDIte]
      exact Subtype.ext (List.reverse_reverse _)
  player k := some (F.player k.1)
  natureProb _ _ := 0
  nature_nonneg _ hk := absurd hk (Option.some_ne_none _)
  nature_zero _ hk := absurd hk (Option.some_ne_none _)
  nature_sum _ hk := absurd hk (Option.some_ne_none _)
  payoff i x := if hx : F.IsFiniteTerminal x.reverse then u i ⟨Sum.inl x.reverse, hx⟩ else 0

theorem mem_toMWG_nodes {x : List A} : x ∈ (F.toMWG hfin h0 u).nodes ↔ x.reverse ∈ F.H :=
  F.mem_image_reverse hfin

theorem toMWG_player (k : F.BridgeInfo hfin) : (F.toMWG hfin h0 u).player k = some (F.player k.1) :=
  rfl

theorem toMWG_player_ne_none (k : F.BridgeInfo hfin) : (F.toMWG hfin h0 u).player k ≠ none :=
  Option.some_ne_none _

theorem mem_toMWG_avail (k : F.BridgeInfo hfin) {a : A} :
    a ∈ (F.toMWG hfin h0 u).avail k ↔ k.1 ++ [a] ∈ F.H := by
  classical
  simp [toMWG]

theorem toMWG_info_reverse {h : List A} (hh : F.IsNonterminal h) :
    (F.toMWG hfin h0 u).info h.reverse = ⟨h, (F.mem_bridgeDecisions hfin).mpr hh⟩ := by
  have hmem : h.reverse.reverse ∈ F.bridgeDecisions hfin := by
    rw [List.reverse_reverse]
    exact (F.mem_bridgeDecisions hfin).mpr hh
  simp only [toMWG, hmem, ↓reduceDIte]
  exact Subtype.ext (List.reverse_reverse h)

theorem toMWG_payoff_reverse {z : List A} (hz : F.IsFiniteTerminal z) (i : N) :
    (F.toMWG hfin h0 u).payoff i z.reverse = u i ⟨Sum.inl z, hz⟩ := by
  have hz' : F.IsFiniteTerminal z.reverse.reverse := by rwa [List.reverse_reverse]
  simp only [toMWG, hz', ↓reduceDIte]
  exact congrArg (u i) (Subtype.ext (by simp))

theorem toMWG_isDecision_iff {x : List A} :
    (F.toMWG hfin h0 u).IsDecision x ↔ F.IsNonterminal x.reverse := by
  simp only [ExtensiveForm.IsDecision, mem_toMWG_nodes, List.reverse_cons, IsNonterminal]

theorem toMWG_isTerminal_iff {x : List A} :
    (F.toMWG hfin h0 u).IsTerminal x ↔ F.IsFiniteTerminal x.reverse := by
  simp only [ExtensiveForm.IsTerminal, mem_toMWG_nodes, List.reverse_cons, IsFiniteTerminal]

/-- The MWG tree of a finite O&R game has perfect information (MWG Definition 7.C.1). -/
theorem toMWG_perfectInformation : (F.toMWG hfin h0 u).PerfectInformation := by
  intro x hx x' hx' hb hb' he
  have hd : F.IsNonterminal x.reverse := (F.toMWG_isDecision_iff hfin h0 u).mp ⟨hx, hb⟩
  have hd' : F.IsNonterminal x'.reverse := (F.toMWG_isDecision_iff hfin h0 u).mp ⟨hx', hb'⟩
  have e := F.toMWG_info_reverse hfin h0 u hd
  have e' := F.toMWG_info_reverse hfin h0 u hd'
  rw [List.reverse_reverse] at e e'
  rw [e, e'] at he
  exact List.reverse_injective (congrArg Subtype.val he)

end ExtensiveGameForm

/-! ### Strategies, outcomes and payoffs through the bridge -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A) (hfin : F.H.Finite) [DecidableEq A] [Fintype A]
  (h0 : F.IsNonterminal []) (u : N → F.Terminal → ℝ)

/-- **Strategy equivalence.** O&R strategies of player `i` (Definition 92.1: an action in
`A(h)` at each nonterminal history `h` with `P(h) = i`) are exactly the MWG pure strategies
(Definition 7.D.1) of player `i` in the bridge tree. -/
def toMWGStrategy (i : N) : F.Strategy i ≃ (F.toMWG hfin h0 u).PureStrategy i where
  toFun σ k :=
    ⟨(σ ⟨k.1.1, (F.mem_bridgeDecisions hfin).mp k.1.2, Option.some_injective _ k.2⟩).1,
      (F.mem_toMWG_avail hfin h0 u k.1).mpr
        (σ ⟨k.1.1, (F.mem_bridgeDecisions hfin).mp k.1.2, Option.some_injective _ k.2⟩).2⟩
  invFun τ g :=
    ⟨(τ ⟨⟨g.1, (F.mem_bridgeDecisions hfin).mpr g.2.1⟩, congrArg some g.2.2⟩).1,
      (F.mem_toMWG_avail hfin h0 u ⟨g.1, (F.mem_bridgeDecisions hfin).mpr g.2.1⟩).mp
        (τ ⟨⟨g.1, (F.mem_bridgeDecisions hfin).mpr g.2.1⟩, congrArg some g.2.2⟩).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The MWG pure strategy profile induced by an O&R strategy profile. -/
def toMWGProfile (s : Profile F.Strategy) : (i : N) → (F.toMWG hfin h0 u).PureStrategy i :=
  fun i => F.toMWGStrategy hfin h0 u i (s i)

theorem toMWGProfile_bijective : Bijective (F.toMWGProfile hfin h0 u) := by
  constructor
  · intro s t hst
    funext i
    exact (F.toMWGStrategy hfin h0 u i).injective (congrFun hst i)
  · intro s'
    exact ⟨fun i => (F.toMWGStrategy hfin h0 u i).symm (s' i),
      funext fun i => (F.toMWGStrategy hfin h0 u i).apply_symm_apply (s' i)⟩

/-- Changing one player's strategy commutes with the bridge. -/
theorem toMWGProfile_update [DecidableEq N] (s : Profile F.Strategy) (i : N) (σ : F.Strategy i) :
    F.toMWGProfile hfin h0 u (update s i σ) =
      update (F.toMWGProfile hfin h0 u s) i (F.toMWGStrategy hfin h0 u i σ) := by
  funext j
  exact apply_update (fun j => F.toMWGStrategy hfin h0 u j) s i σ j

/-- The move probabilities of the induced pure profile at the decision node `h.reverse`: one
on the action `s` prescribes at `h`. -/
theorem toMWG_pureProfile_apply [DecidableEq N] (s : Profile F.Strategy) {h : List A}
    (hh : F.IsNonterminal h) (a : A) :
    (F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s)
        ((F.toMWG hfin h0 u).info h.reverse) a = if F.act s h hh = a then 1 else 0 := by
  rw [F.toMWG_info_reverse hfin h0 u hh,
    ExtensiveForm.pureProfile_apply _ _ (j := F.player h) rfl]
  rfl

/-- **Outcomes through the bridge.** The MWG continuation payoff (MWG §9.B) from the node
`h.reverse` under the induced pure profile is `uᵢ` of the terminal history reached from `h`
under `s`. -/
theorem toMWG_cont [DecidableEq N] (s : Profile F.Strategy) (i : N) {h : List A}
    (hh : h ∈ F.H) :
    cont (F.toMWG hfin h0 u) ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        h.reverse i = u i (F.outcomeFrom s h hh) := by
  obtain ⟨L, hL⟩ := F.hasFiniteHorizon_of_isFinite (F.isFinite_iff.mpr hfin)
  have hterm : ∀ h (hh : h ∈ F.H), ¬F.IsNonterminal h →
      cont (F.toMWG hfin h0 u) ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        h.reverse i = u i (F.outcomeFrom s h hh) := by
    intro h hh hnt
    have ht : F.IsFiniteTerminal h := ⟨hh, fun a ha => hnt ⟨hh, a, ha⟩⟩
    have ht' : (F.toMWG hfin h0 u).IsTerminal h.reverse :=
      (F.toMWG_isTerminal_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
    rw [cont_terminal _ _ ht' i, F.toMWG_payoff_reverse hfin h0 u ht,
      F.outcomeFrom_of_isFiniteTerminal s ht]
  suffices key : ∀ n, ∀ h (hh : h ∈ F.H), L - h.length ≤ n →
      cont (F.toMWG hfin h0 u) ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        h.reverse i = u i (F.outcomeFrom s h hh) from key _ h hh le_rfl
  intro n
  induction n with
  | zero =>
    intro h hh hn
    refine hterm h hh fun hnt => ?_
    obtain ⟨a, ha⟩ := hnt.2
    have := hL _ ha
    simp only [List.length_append, List.length_singleton] at this
    omega
  | succ n ih =>
    intro h hh hn
    by_cases hnt : F.IsNonterminal h
    · have hd : (F.toMWG hfin h0 u).IsDecision h.reverse :=
        (F.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
      have hmem := F.act_mem s h hnt
      have hav : F.act s h hnt ∈
          (F.toMWG hfin h0 u).avail ((F.toMWG hfin h0 u).info h.reverse) := by
        rw [F.toMWG_info_reverse hfin h0 u hnt, mem_toMWG_avail]
        exact hmem
      rw [cont_decision _ _ hd i, Finset.sum_eq_single (F.act s h hnt)]
      · rw [F.toMWG_pureProfile_apply hfin h0 u s hnt]
        simp only [↓reduceIte, one_mul]
        have e : F.act s h hnt :: h.reverse = (h ++ [F.act s h hnt]).reverse := by simp
        have hlen := hL _ hmem
        simp only [List.length_append, List.length_singleton] at hlen
        rw [e, ih _ hmem (by simp only [List.length_append, List.length_singleton]; omega)]
        have h1 : F.playFrom s h 1 = h ++ [F.act s h hnt] := by
          rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal s hnt]
        rw [← F.outcomeFrom_playFrom s hh 1, F.outcomeFrom_congr s h1 _ hmem]
      · intro b _ hb
        rw [F.toMWG_pureProfile_apply hfin h0 u s hnt]
        simp [Ne.symm hb]
      · intro hn'
        exact absurd hav hn'
    · exact hterm h hh hnt

/-- The induced pure profile reaches every history along the play of `s` with probability
one. -/
theorem toMWG_reach_playFrom [DecidableEq N] (s : Profile F.Strategy) (n : ℕ) :
    (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
      (F.playFrom s [] n).reverse = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [F.playFrom_succ]
    by_cases hq : F.IsNonterminal (F.playFrom s [] n)
    · rw [F.step_of_isNonterminal s hq, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ExtensiveForm.reach_cons, ih,
        F.toMWG_pureProfile_apply hfin h0 u s hq]
      simp
    · rw [F.step_of_not_isNonterminal s hq, ih]

/-- **Outcome ↔ terminal node reached.** In a finite game the outcome `O(s)` (Definition 93.1)
is a finite terminal history `z`; its reverse is a terminal node of the bridge tree, reached
with probability one by the induced pure profile (so it is MWG's unique terminal node reached,
`pureProfile_outcome_degenerate`), and the MWG payoff there is `uᵢ(O(s))`. -/
theorem toMWG_outcome_reach [DecidableEq N] (s : Profile F.Strategy) :
    ∃ z : List A, (F.outcome s).1 = Sum.inl z ∧ z.reverse ∈ (F.toMWG hfin h0 u).terminals ∧
      (F.toMWG hfin h0 u).reach ((F.toMWG hfin h0 u).pureProfile (F.toMWGProfile hfin h0 u s))
        z.reverse = 1 ∧
      ∀ i, (F.toMWG hfin h0 u).payoff i z.reverse = u i (F.outcome s) := by
  obtain ⟨n, hn, he⟩ := F.exists_outcomeFrom_eq_inl hfin s F.nil_mem
  have ht : F.IsFiniteTerminal (F.playFrom s [] n) :=
    ⟨F.playFrom_mem s F.nil_mem n, fun a ha => hn ⟨F.playFrom_mem s F.nil_mem n, a, ha⟩⟩
  have hout : F.outcome s = ⟨Sum.inl (F.playFrom s [] n), ht⟩ := Subtype.ext he
  refine ⟨F.playFrom s [] n, he, ?_, F.toMWG_reach_playFrom hfin h0 u s n, fun i => ?_⟩
  · rw [ExtensiveForm.mem_terminals, F.toMWG_isTerminal_iff hfin h0 u, List.reverse_reverse]
    exact ht
  · rw [hout, F.toMWG_payoff_reverse hfin h0 u ht]

/-- The payoff of the induced pure profile in MWG's induced normal form (MWG §7.D) is
`uᵢ(O(s))`. -/
theorem toMWG_toNormalForm_payoff [DecidableEq N] (s : Profile F.Strategy) (i : N) :
    (F.toMWG hfin h0 u).toNormalForm.payoff i (F.toMWGProfile hfin h0 u s) = u i (F.outcome s) := by
  rw [toNormalForm_payoff_eq_cont]
  exact F.toMWG_cont hfin h0 u s i F.nil_mem

/-- The induced pure profile is one-shot optimal (MWG §9.B) at the decision node `h.reverse`
iff no deviation of the mover at `h` alone raises his payoff `u`. -/
theorem toMWG_oneShotOptimalAt_iff [DecidableEq N] (s : Profile F.Strategy) {h : List A}
    (hh : F.IsNonterminal h) :
    OneShotOptimalAt (F.toMWG hfin h0 u) (pureB (F.toMWG hfin h0 u) (F.toMWGProfile hfin h0 u s))
        h.reverse ↔
      ∀ (a : A) (ha : h ++ [a] ∈ F.H),
        u (F.player h) (F.outcomeFrom s (h ++ [a]) ha) ≤
          u (F.player h) (F.outcomeFrom s h hh.1) := by
  have hinfo := F.toMWG_info_reverse hfin h0 u hh
  rw [OneShotOptimalAt, assemble_pureB, hinfo]
  constructor
  · intro hopt a ha
    have := hopt (F.player h) rfl a ((F.mem_toMWG_avail hfin h0 u _).mpr ha)
    have e : a :: h.reverse = (h ++ [a]).reverse := by simp
    rwa [e, F.toMWG_cont hfin h0 u s _ ha, F.toMWG_cont hfin h0 u s _ hh.1] at this
  · intro hdev j hj a ha
    have hj' : F.player h = j := Option.some_injective _ hj
    subst hj'
    have ha' := (F.mem_toMWG_avail hfin h0 u _).mp ha
    have e : a :: h.reverse = (h ++ [a]).reverse := by simp
    rw [e, F.toMWG_cont hfin h0 u s _ ha', F.toMWG_cont hfin h0 u s _ hh.1]
    exact hdev a ha'

end ExtensiveGameForm

/-! ### Nash equilibrium and subgame perfection through the bridge -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A) (hfin : G.form.H.Finite) [DecidableEq A] [Fintype A]
  (h0 : G.form.IsNonterminal []) {u : N → G.form.Terminal → ℝ}

/-- **Nash equilibrium through the bridge.** For a finite game with payoff representation `u`,
`s` is a Nash equilibrium (O&R Definition 93.1) iff the induced pure profile is a Nash
equilibrium (MWG Definition 8.D.2) of the normal form induced by the bridge tree. -/
theorem toMWG_isNashEquilibrium_iff [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    G.IsNashEquilibrium s ↔
      MWG.SimultaneousMoveGames.IsNashEquilibrium (G.form.toMWG hfin h0 u).toNormalForm
        (G.form.toMWGProfile hfin h0 u s) := by
  rw [G.definition_93_1]
  constructor
  · intro h i t
    have := (hu i _ _).mp (h i ((G.form.toMWGStrategy hfin h0 u i).symm t))
    have e := G.form.toMWG_toNormalForm_payoff hfin h0 u
      (update s i ((G.form.toMWGStrategy hfin h0 u i).symm t)) i
    rw [G.form.toMWGProfile_update, Equiv.apply_symm_apply] at e
    rw [e, G.form.toMWG_toNormalForm_payoff]
    exact this
  · intro h i si
    refine (hu i _ _).mpr ?_
    have := h i (G.form.toMWGStrategy hfin h0 u i si)
    rwa [← G.form.toMWGProfile_update, G.form.toMWG_toNormalForm_payoff,
      G.form.toMWG_toNormalForm_payoff] at this

/-- **One deviation ↔ one-shot optimality.** For a finite game with payoff representation `u`,
the one deviation condition of Lemma 98.2 holds for `s` iff the induced pure profile is a
subgame perfect Nash equilibrium of the bridge tree (MWG `isSPNE_iff_oneShotOptimal`: one-shot
optimality at every decision node). -/
theorem toMWG_isSPNE_iff_noProfitableOneDeviation [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    IsSPNE (G.form.toMWG hfin h0 u) (pureB _ (G.form.toMWGProfile hfin h0 u s)) ↔
      G.NoProfitableOneDeviation s := by
  rw [isSPNE_iff_oneShotOptimal _ (G.form.toMWG_perfectInformation hfin h0 u)
    (isBehaviorProfile_pureB _ _)]
  constructor
  · intro hopt h hh a ha
    have hd : (G.form.toMWG hfin h0 u).IsDecision h.reverse :=
      (G.form.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
    exact (hu _ _ _).mpr (((G.form.toMWG_oneShotOptimalAt_iff hfin h0 u s hh).mp
      (hopt _ hd)) a ha)
  · intro hs x hx
    have hh : G.form.IsNonterminal x.reverse := (G.form.toMWG_isDecision_iff hfin h0 u).mp hx
    have := (G.form.toMWG_oneShotOptimalAt_iff hfin h0 u s hh).mpr
      fun a ha => (hu _ _ _).mp (hs _ hh a ha)
    rwa [List.reverse_reverse] at this

/-- **Subgame perfection through the bridge.** For a finite game with payoff representation
`u`, `s` is a subgame perfect equilibrium (O&R Definition 97.2) iff the induced pure profile is a
subgame perfect Nash equilibrium (MWG Definition 9.B.2) of the bridge tree. -/
theorem toMWG_isSubgamePerfect_iff_isSPNE [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      IsSPNE (G.form.toMWG hfin h0 u) (pureB _ (G.form.toMWGProfile hfin h0 u s)) := by
  constructor
  · intro hs
    exact (G.toMWG_isSPNE_iff_noProfitableOneDeviation hfin h0 hu s).mpr
      hs.noProfitableOneDeviation
  · intro hspne
    rw [isSubgamePerfect_iff_outcomeFrom]
    intro h hh t ht
    have hd : (G.form.toMWG hfin h0 u).IsDecision h.reverse :=
      (G.form.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
    have hroot := isSubgameRoot_of_perfectInformation _
      (G.form.toMWG_perfectInformation hfin h0 u) hd
    have hdev := hspne.2 _ hroot (G.form.player h)
      ((G.form.toMWG hfin h0 u).pureBeh (G.form.toMWGStrategy hfin h0 u _ (t (G.form.player h))))
      ((G.form.toMWG hfin h0 u).isBehaviorStrategy_pureBeh _)
    rw [← pureB_update, ← G.form.toMWGProfile_update, assemble_pureB, assemble_pureB,
      G.form.toMWG_cont hfin h0 u _ _ hh.1, G.form.toMWG_cont hfin h0 u _ _ hh.1,
      ← eq_update_of_others_eq ht] at hdev
    exact (hu _ _ _).mpr hdev

/-- **Backward induction through the bridge.** The induced pure profile is derived by
backward induction in the bridge tree (MWG `IsBackwardInduction`) iff `s` satisfies the one
deviation condition, iff `s` is a subgame perfect equilibrium. -/
theorem toMWG_isBackwardInduction_iff [DecidableEq N] (hu : G.IsPayoffRep u)
    (s : Profile G.form.Strategy) :
    IsBackwardInduction (G.form.toMWG hfin h0 u) (G.form.toMWGProfile hfin h0 u s) ↔
      G.IsSubgamePerfect s := by
  rw [G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu,
    isSPNE_iff_oneShotOptimal _ (G.form.toMWG_perfectInformation hfin h0 u)
      (isBehaviorProfile_pureB _ _)]
  rfl

omit [DecidableEq A] [Fintype A] in
/-- A representation of preferences without indifference is injective. -/
theorem IsPayoffRep.injective {G : ExtensiveGame N A} {u : N → G.form.Terminal → ℝ}
    (hu : G.IsPayoffRep u) (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') (i : N) :
    Injective (u i) := fun z z' he =>
  hni i z z' ((hu i _ _).mpr he.ge) ((hu i _ _).mpr he.le)

/-- Without indifference (no player is indifferent between two terminal histories), no player
has equal payoffs at two terminal nodes of the bridge tree (MWG's hypothesis in Propositions
9.B.1 and 9.B.2). -/
theorem toMWG_payoff_injective (hu : G.IsPayoffRep u)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∀ i, ∀ z ∈ (G.form.toMWG hfin h0 u).terminals, ∀ z' ∈ (G.form.toMWG hfin h0 u).terminals,
      (G.form.toMWG hfin h0 u).payoff i z = (G.form.toMWG hfin h0 u).payoff i z' → z = z' := by
  intro i z hz z' hz' he
  rw [ExtensiveForm.mem_terminals, G.form.toMWG_isTerminal_iff hfin h0 u] at hz hz'
  have e := G.form.toMWG_payoff_reverse hfin h0 u hz i
  have e' := G.form.toMWG_payoff_reverse hfin h0 u hz' i
  rw [List.reverse_reverse] at e e'
  rw [e, e'] at he
  have := congrArg Subtype.val (hu.injective hni i he)
  exact List.reverse_injective (Sum.inl_injective this)

end ExtensiveGame

/-! ### Transfer corollaries for finite games -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A) (hfin : G.form.H.Finite) [Finite A]

include hfin in
/-- **Lemma 98.2 for finite games, through the bridge.** In a finite extensive game with
perfect information (finitely many histories, a finite type of actions), a strategy profile is a
subgame perfect equilibrium iff no player can gain by changing his action at a single history
(MWG `isSPNE_iff_oneShotOptimal`, with any payoff representation, which exists by Kreps
Proposition 1.8). -/
theorem bridge_isSubgamePerfect_iff_oneDeviation (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
    obtain ⟨u, hu⟩ := G.exists_isPayoffRep
    rw [G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu,
      G.toMWG_isSPNE_iff_noProfitableOneDeviation hfin h0 hu]
  · constructor
    · intro _ h hh
      exact absurd hh (G.form.not_isNonterminal_of_nil h0 h)
    · intro _ _ h hh
      exact absurd hh (G.form.not_isNonterminal_of_nil h0 h)

include hfin in
/-- **Kuhn's theorem (Proposition 99.2) for finite games, through the bridge.** Every finite
extensive game with perfect information (with a finite type of actions) has a subgame perfect
equilibrium (MWG `exists_backwardInduction`). -/
theorem bridge_exists_isSubgamePerfect : ∃ s, G.IsSubgamePerfect s := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
    obtain ⟨u, hu⟩ := G.exists_isPayoffRep
    obtain ⟨s', hs'⟩ := exists_backwardInduction _ (G.form.toMWG_perfectInformation hfin h0 u)
    obtain ⟨s, rfl⟩ := (G.form.toMWGProfile_bijective hfin h0 u).2 s'
    exact ⟨s, (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mpr
      (isSPNE_of_oneShotOptimal _ (isBehaviorProfile_pureB _ _) hs')⟩
  · exact ⟨fun _ g => absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1),
      fun _ h hh => absurd hh (G.form.not_isNonterminal_of_nil h0 h)⟩

include hfin in
/-- **Uniqueness without indifference, through the bridge.** In a finite extensive game with
perfect information in which no player is indifferent between two distinct terminal histories,
there is exactly one subgame perfect equilibrium (MWG `proposition_9_B_2`). -/
theorem bridge_isSubgamePerfect_unique
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) : s = t := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
    obtain ⟨u, hu⟩ := G.exists_isPayoffRep
    have hS := (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mp hs
    have hT := (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu t).mp ht
    have hk := (proposition_9_B_2 _ (G.form.toMWG_perfectInformation hfin h0 u)).2
      (G.form.toMWG_player_ne_none hfin h0 u) (G.toMWG_payoff_injective hfin h0 hu hni) _ _ hS hT
    exact (G.form.toMWGProfile_bijective hfin h0 u).1 (pure_eq_of_assemble_eq _ hk)
  · funext i
    funext g
    exact absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1)

include hfin in
/-- **Existence and uniqueness without indifference.** A finite game with perfect information
in which no player is indifferent between two distinct terminal histories has a unique subgame
perfect equilibrium. -/
theorem bridge_existsUnique_isSubgamePerfect
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃! s, G.IsSubgamePerfect s := by
  obtain ⟨s, hs⟩ := G.bridge_exists_isSubgamePerfect hfin
  exact ⟨s, hs, fun t ht => G.bridge_isSubgamePerfect_unique hfin hni ht hs⟩

include hfin in
/-- Every finite game with perfect information (with a finite type of actions) has a Nash
equilibrium (a subgame perfect equilibrium is one; MWG
`exists_pure_nash_of_perfectInformation`). -/
theorem bridge_exists_isNashEquilibrium : ∃ s, G.IsNashEquilibrium s := by
  obtain ⟨s, hs⟩ := G.bridge_exists_isSubgamePerfect hfin
  exact ⟨s, hs.isNashEquilibrium⟩

end ExtensiveGame


/-! ### Strict backward induction and iterated weak dominance through the bridge -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- At a nonterminal history the terminal history reached is the one reached after the action
prescribed there. -/
theorem outcomeFrom_eq_append_act (s : Profile F.Strategy) {h : List A}
    (hh : F.IsNonterminal h) :
    F.outcomeFrom s h hh.1 = F.outcomeFrom s (h ++ [F.act s h hh]) (F.act_mem s h hh) := by
  have h1 : F.playFrom s h 1 = h ++ [F.act s h hh] := by
    rw [F.playFrom_succ, F.playFrom_zero, F.step_of_isNonterminal s hh]
  rw [← F.outcomeFrom_playFrom s hh.1 1, F.outcomeFrom_congr s h1 _ (F.act_mem s h hh)]

/-- The profile in which every player takes the action `c h` at each of his nonterminal
histories `h`. -/
def ofChoiceProfile (c : List A → A) (hc : ∀ h, F.IsNonterminal h → h ++ [c h] ∈ F.H) :
    Profile F.Strategy :=
  fun _ => F.ofChoice c fun h hh _ => hc h hh

/-- O&R's strategic form with the payoffs `uᵢ(O(s))`, as an MWG normal form (Definition
7.D.2), on which MWG's iterated deletion of weakly dominated strategies (`WDDeletionStep`)
operates. -/
noncomputable def outcomeNormalForm (u : N → F.Terminal → ℝ) : NormalForm N F.Strategy :=
  ⟨fun i s => u i (F.outcome s)⟩

variable (hfin : F.H.Finite) [DecidableEq A] [Fintype A] (h0 : F.IsNonterminal [])
  (u : N → F.Terminal → ℝ)

/-- Weak dominance (within remaining sets) in the induced normal form of the bridge tree
transfers to the strategic form `outcomeNormalForm u`. -/
theorem toMWG_isWDominatedIn [DecidableEq N]
    (T : (i : N) → Set ((F.toMWG hfin h0 u).PureStrategy i)) (i : N) (σ : F.Strategy i)
    (hd : IsWDominatedIn (F.toMWG hfin h0 u).toNormalForm T i (F.toMWGStrategy hfin h0 u i σ)) :
    IsWDominatedIn (F.outcomeNormalForm u) (fun j => F.toMWGStrategy hfin h0 u j ⁻¹' T j) i σ := by
  obtain ⟨s', hs', hle, r, hr, hlt⟩ := hd
  have key : ∀ (r : Profile F.Strategy) (τ : F.Strategy i),
      (F.outcomeNormalForm u).payoff i (update r i τ) =
        (F.toMWG hfin h0 u).toNormalForm.payoff i
          (update (F.toMWGProfile hfin h0 u r) i (F.toMWGStrategy hfin h0 u i τ)) := by
    intro r τ
    rw [← F.toMWGProfile_update, F.toMWG_toNormalForm_payoff]
    rfl
  refine ⟨(F.toMWGStrategy hfin h0 u i).symm s', by simpa using hs', fun r' hr' => ?_, ?_⟩
  · rw [key, key, Equiv.apply_symm_apply]
    exact hle _ hr'
  · obtain ⟨r', rfl⟩ := (F.toMWGProfile_bijective hfin h0 u).2 r
    refine ⟨r', hr, ?_⟩
    rw [key, key, Equiv.apply_symm_apply]
    exact hlt

/-- A deletion step of MWG's iterated weak dominance in the bridge tree's normal form is one in
the strategic form `outcomeNormalForm u` (sets pulled back along `toMWGStrategy`). -/
theorem toMWG_wdDeletionStep [DecidableEq N]
    {T T' : (i : N) → Set ((F.toMWG hfin h0 u).PureStrategy i)}
    (h : WDDeletionStep (F.toMWG hfin h0 u).toNormalForm T T') :
    WDDeletionStep (F.outcomeNormalForm u) (fun j => F.toMWGStrategy hfin h0 u j ⁻¹' T j)
      (fun j => F.toMWGStrategy hfin h0 u j ⁻¹' T' j) :=
  ⟨fun i => Set.preimage_mono (h.1 i),
    fun i σ hσ hσ' => F.toMWG_isWDominatedIn hfin h0 u T i σ (h.2 i _ hσ hσ')⟩

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A) (hfin : G.form.H.Finite) [Finite A]

include hfin in
/-- **Strict backward induction, through the bridge** (MWG `eq_dirac_of_strict_bi`). In a
finite game, let `c` choose an action `c(h) ∈ A(h)` at every nonterminal history and let `sᶜ`
be the profile playing `c`. If at every nonterminal history `h` extending `h₀` the mover
`P(h)` strictly prefers the terminal history reached by `sᶜ` from `(h, c(h))` to the one reached
from `(h, a)`, for every other `a ∈ A(h)`, then every subgame perfect equilibrium takes the
action `c(h)` at every nonterminal history `h` extending `h₀`. -/
theorem bridge_act_eq_of_strict (c : List A → A)
    (hc : ∀ h, G.form.IsNonterminal h → h ++ [c h] ∈ G.form.H) {h₀ : List A}
    (hstrict : ∀ h (hh : G.form.IsNonterminal h), h₀ <+: h → ∀ a (ha : h ++ [a] ∈ G.form.H),
      a ≠ c h → Strict (G.pref (G.form.player h))
        (G.form.outcomeFrom (G.form.ofChoiceProfile c hc) (h ++ [c h]) (hc h hh))
        (G.form.outcomeFrom (G.form.ofChoiceProfile c hc) (h ++ [a]) ha))
    {s : Profile G.form.Strategy} (hs : G.IsSubgamePerfect s) :
    ∀ h (hh : G.form.IsNonterminal h), h₀ <+: h → G.form.act s h hh = c h := by
  classical
  have : Fintype A := Fintype.ofFinite A
  intro h hh hpre
  have h0 : G.form.IsNonterminal [] :=
    not_not.mp fun h0 => G.form.not_isNonterminal_of_nil h0 h hh
  have : Finite G.form.Terminal := G.form.finite_terminal (G.form.isFinite_iff.mpr hfin)
  obtain ⟨u, hu⟩ := G.exists_isPayoffRep
  set M := G.form.toMWG hfin h0 u with hM
  let c' : G.form.BridgeInfo hfin → A := fun k => c k.1
  have hc' : ∀ k, c' k ∈ M.avail k :=
    fun k => (G.form.mem_toMWG_avail hfin h0 u k).mpr
      (hc k.1 ((G.form.mem_bridgeDecisions hfin).mp k.2))
  have hdirac : (fun k => dirac (c' k)) =
      M.pureProfile (G.form.toMWGProfile hfin h0 u (G.form.ofChoiceProfile c hc)) := by
    funext k a
    rw [ExtensiveForm.pureProfile_apply _ _ (j := G.form.player k.1) rfl]
    change (if a = c k.1 then (1 : ℝ) else 0) = if c k.1 = a then 1 else 0
    simp only [eq_comm]
  have hstrict' : ∀ x, M.IsDecision x → h₀.reverse <:+ x → ∀ j, M.player (M.info x) = some j →
      ∀ a ∈ M.avail (M.info x), a ≠ c' (M.info x) →
        cont M (fun k => dirac (c' k)) (a :: x) j <
          cont M (fun k => dirac (c' k)) (c' (M.info x) :: x) j := by
    intro x hx hx₀ j hj a ha hne
    obtain ⟨g, rfl⟩ : ∃ g, x = g.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    have hg : G.form.IsNonterminal g := by
      have := (G.form.toMWG_isDecision_iff hfin h0 u).mp hx
      rwa [List.reverse_reverse] at this
    rw [List.reverse_suffix] at hx₀
    rw [G.form.toMWG_info_reverse hfin h0 u hg] at hj ha hne ⊢
    have hj' : G.form.player g = j := Option.some_injective _ hj
    subst hj'
    have ha' := (G.form.mem_toMWG_avail hfin h0 u _).mp ha
    have e1 : a :: g.reverse = (g ++ [a]).reverse := by simp
    have e2 : c g :: g.reverse = (g ++ [c g]).reverse := by simp
    change cont M (fun k => dirac (c' k)) (a :: g.reverse) (G.form.player g) <
      cont M (fun k => dirac (c' k)) (c g :: g.reverse) (G.form.player g)
    rw [hdirac, e1, e2, G.form.toMWG_cont hfin h0 u _ _ ha',
      G.form.toMWG_cont hfin h0 u _ _ (hc g hg)]
    obtain ⟨-, hnot⟩ := hstrict g hg hx₀ a ha' hne
    exact lt_of_not_ge fun hge => hnot ((hu _ _ _).mpr hge)
  have hF := (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mp hs
  have hd : M.IsDecision h.reverse :=
    (G.form.toMWG_isDecision_iff hfin h0 u).mpr (by rwa [List.reverse_reverse])
  have key := eq_dirac_of_strict_bi M (G.form.toMWG_perfectInformation hfin h0 u)
    (G.form.toMWG_player_ne_none hfin h0 u) hc' hstrict' hF h.reverse hd
    (List.reverse_suffix.mpr hpre)
  have e := congrFun key (G.form.act s h hh)
  rw [assemble_pureB, G.form.toMWG_pureProfile_apply hfin h0 u s hh,
    G.form.toMWG_info_reverse hfin h0 u hh] at e
  simp only [dirac, ↓reduceIte] at e
  split_ifs at e with hc
  · exact hc
  · exact absurd e one_ne_zero

include hfin in
/-- **Backward induction and iterated weak dominance, through the bridge** (MWG
`exercise_9_D_1`, O&R §6.6, p. 109). In a finite game in which no player is indifferent
between two distinct terminal histories, with payoff representation `u`, some subgame perfect
equilibrium `s` survives an order of iterated elimination of weakly dominated strategies (MWG's
`WDDeletionStep`, pure dominance within the remaining sets) in the strategic form with payoffs
`u`, and every profile surviving that order has the outcome `O(s)`. -/
theorem bridge_dominanceBI [DecidableEq N] (u : N → G.form.Terminal → ℝ) (hu : G.IsPayoffRep u)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') :
    ∃ s, G.IsSubgamePerfect s ∧ ∃ T : (i : N) → Set (G.form.Strategy i),
      Relation.ReflTransGen (WDDeletionStep (G.form.outcomeNormalForm u))
        (MWG.SimultaneousMoveGames.fullSets G.form.Strategy) T ∧ (∀ i, s i ∈ T i) ∧
      ∀ t : Profile G.form.Strategy, (∀ i, t i ∈ T i) → G.form.outcome t = G.form.outcome s := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_cases h0 : G.form.IsNonterminal []
  · obtain ⟨s', hs', T, hT, hsT, hall⟩ := exercise_9_D_1 (G.form.toMWG hfin h0 u)
      (G.form.toMWG_perfectInformation hfin h0 u) (G.form.toMWG_player_ne_none hfin h0 u)
      (G.toMWG_payoff_injective hfin h0 hu hni)
    obtain ⟨s, rfl⟩ := (G.form.toMWGProfile_bijective hfin h0 u).2 s'
    refine ⟨s, (G.toMWG_isSubgamePerfect_iff_isSPNE hfin h0 hu s).mpr hs',
      fun j => G.form.toMWGStrategy hfin h0 u j ⁻¹' T j, ?_, fun i => hsT i, fun t ht => ?_⟩
    · exact Relation.ReflTransGen.lift
        (fun (T' : (i : N) → Set ((G.form.toMWG hfin h0 u).PureStrategy i)) j =>
          G.form.toMWGStrategy hfin h0 u j ⁻¹' T' j)
        (fun _ _ h => G.form.toMWG_wdDeletionStep hfin h0 u h) _ _ hT
    · have he := (hall (G.form.toMWGProfile hfin h0 u t) ht).2 (G.form.player [])
      rw [G.form.toMWG_toNormalForm_payoff, G.form.toMWG_toNormalForm_payoff] at he
      exact hu.injective hni _ he
  · let s : Profile G.form.Strategy :=
      fun _ g => absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1)
    have hsub : ∀ t : Profile G.form.Strategy, t = s := fun t => by
      funext i
      funext g
      exact absurd g.2.1 (G.form.not_isNonterminal_of_nil h0 g.1)
    exact ⟨s, fun _ h hh => absurd hh (G.form.not_isNonterminal_of_nil h0 h), _,
      Relation.ReflTransGen.refl, fun _ => Set.mem_univ _, fun t _ => by rw [hsub t]⟩

end ExtensiveGame

/-! ### Figure 96.2 through the bridge -/

/-- The game of Figure 96.2 has finitely many histories. -/
theorem fig96_2_H_finite : fig96_2Form.H.Finite :=
  fig96_2Form.isFinite_iff.mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- The terminal histories of Figure 96.2 are `B`, `(A, L)` and `(A, R)`. -/
theorem fig96_2_terminal_cases (z : fig96_2Form.Terminal) :
    z.1 = Sum.inl [1] ∨ z.1 = Sum.inl [0, 2] ∨ z.1 = Sum.inl [0, 3] := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inl k =>
    have key : ∀ k ∈ fig96_2Histories, (∀ a : Fin 4, ¬∃ y ∈ fig96_2Histories, k ++ [a] = y) →
        k = [1] ∨ k = [0, 2] ∨ k = [0, 3] := by decide
    rcases key k (ExtensiveGameForm.mem_ofList.mp hz.1) hz.2 with h | h | h <;> simp [h]
  | inr x =>
    exact absurd hz (fig96_2Form.not_isInfiniteHistory_of_hasFiniteHorizon
      (fig96_2Form.hasFiniteHorizon_of_isFinite (fig96_2Form.isFinite_iff.mpr fig96_2_H_finite)) x)

/-- No player of Figure 96.2 is indifferent between two distinct terminal histories. -/
theorem fig96_2_no_indifference (i : Fin 2) (z z' : fig96_2Form.Terminal)
    (h1 : fig96_2Game.pref i z z') (h2 : fig96_2Game.pref i z' z) : z = z' := by
  have he : (fig96_2Payoff i z.1 : ℝ) = fig96_2Payoff i z'.1 := le_antisymm h2 h1
  have he' : fig96_2Payoff i z.1 = fig96_2Payoff i z'.1 := by exact_mod_cast he
  have key : ∀ i : Fin 2, ∀ k ∈ [[1], [0, 2], [0, 3]], ∀ k' ∈ [[1], [0, 2], [0, 3]],
      fig96_2Pay i k = fig96_2Pay i k' → k = k' := by decide
  apply Subtype.ext
  rcases fig96_2_terminal_cases z with hz | hz | hz <;>
    rcases fig96_2_terminal_cases z' with hz' | hz' | hz' <;>
    rw [hz, hz'] at he' ⊢ <;>
    exact congrArg Sum.inl (key i _ (by simp) _ (by simp) he')

/-- **Figure 96.2 through the bridge** (O&R, p. 97). The profile `(A, R)` is a subgame perfect
equilibrium (checked with the one deviation property for finite games,
`bridge_isSubgamePerfect_iff_oneDeviation`), and it is the only one (no player is indifferent
between two terminal histories, `bridge_isSubgamePerfect_unique`). The bridge tree has perfect
information and no moves of nature, and `(A, R)` induces a subgame perfect Nash equilibrium of
it (MWG Definition 9.B.2). -/
theorem bridge_fig96_2 :
    fig96_2Game.IsSubgamePerfect (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)) ∧
      (∀ s, fig96_2Game.IsSubgamePerfect s →
        s = prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)) ∧
      (fig96_2Form.toMWG fig96_2_H_finite fig96_2_nt_nil
        (fun i z => (fig96_2Payoff i z.1 : ℝ))).PerfectInformation ∧
      IsSPNE (fig96_2Form.toMWG fig96_2_H_finite fig96_2_nt_nil
          (fun i z => (fig96_2Payoff i z.1 : ℝ)))
        (pureB _ (fig96_2Form.toMWGProfile fig96_2_H_finite fig96_2_nt_nil
          (fun i z => (fig96_2Payoff i z.1 : ℝ))
          (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)))) := by
  set s := prof2 (fig96_2Strat1 true) (fig96_2Strat2 false) with hs_def
  have t1 : fig96_2Form.IsFiniteTerminal [1] := by
    refine ⟨⟨[1], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [1] ++ [a] = k
    revert a
    decide
  have t2 : fig96_2Form.IsFiniteTerminal [0, 2] := by
    refine ⟨⟨[0, 2], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 2] ++ [a] = k
    revert a
    decide
  have t3 : fig96_2Form.IsFiniteTerminal [0, 3] := by
    refine ⟨⟨[0, 3], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 3] ++ [a] = k
    revert a
    decide
  have eA : fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1 = ⟨Sum.inl [0, 3], t3⟩ := by
    rw [fig96_2Form.outcomeFrom_eq_append_act s fig96_2_nt_A]
    exact fig96_2Form.outcomeFrom_of_isFiniteTerminal s t3
  have eN : fig96_2Form.outcomeFrom s [] fig96_2_nt_nil.1 = ⟨Sum.inl [0, 3], t3⟩ := by
    rw [fig96_2Form.outcomeFrom_eq_append_act s fig96_2_nt_nil]
    exact eA
  have hspe : fig96_2Game.IsSubgamePerfect s := by
    refine (fig96_2Game.bridge_isSubgamePerfect_iff_oneDeviation fig96_2_H_finite s).mpr ?_
    intro h hh a ha
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
      rcases key a ha with rfl | rfl
      · change (fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1).1 : ℝ) ≤
          fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [] fig96_2_nt_nil.1).1
        rw [eA, eN]
      · change (fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [1] t1.1).1 : ℝ) ≤
          fig96_2Payoff 0 (fig96_2Form.outcomeFrom s [] fig96_2_nt_nil.1).1
        rw [eN, fig96_2Form.outcomeFrom_of_isFiniteTerminal s t1]
        norm_num [fig96_2Payoff, fig96_2Pay]
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
      rcases key a ha with rfl | rfl
      · change (fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0, 2] t2.1).1 : ℝ) ≤
          fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1).1
        rw [eA, fig96_2Form.outcomeFrom_of_isFiniteTerminal s t2]
        norm_num [fig96_2Payoff, fig96_2Pay]
      · change (fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0, 3] t3.1).1 : ℝ) ≤
          fig96_2Payoff 1 (fig96_2Form.outcomeFrom s [0] fig96_2_nt_A.1).1
        rw [eA, fig96_2Form.outcomeFrom_of_isFiniteTerminal s t3]
  have hu : fig96_2Game.IsPayoffRep fun i z => (fig96_2Payoff i z.1 : ℝ) := fun _ _ _ => Iff.rfl
  refine ⟨hspe, fun t ht => fig96_2Game.bridge_isSubgamePerfect_unique fig96_2_H_finite
    fig96_2_no_indifference ht hspe,
    fig96_2Form.toMWG_perfectInformation _ _ _, ?_⟩
  exact (fig96_2Game.toMWG_isSubgamePerfect_iff_isSPNE fig96_2_H_finite fig96_2_nt_nil hu s).mp
    hspe

/-- **Figure 96.2, strict backward induction through the bridge.** With `c` choosing `A` at
`∅` and `R` after `A`, the movers strictly prefer `c` at both nonterminal histories, so every
subgame perfect equilibrium plays `A` at `∅` and `R` after `A` (`bridge_act_eq_of_strict`,
with its strictness hypothesis verified). -/
theorem bridge_fig96_2_strict (s : Profile fig96_2Form.Strategy)
    (hs : fig96_2Game.IsSubgamePerfect s) :
    fig96_2Form.act s [] fig96_2_nt_nil = 0 ∧ fig96_2Form.act s [0] fig96_2_nt_A = 3 := by
  let c : List (Fin 4) → Fin 4 := fun h => if h = [] then 0 else 3
  have hc : ∀ h, fig96_2Form.IsNonterminal h → h ++ [c h] ∈ fig96_2Form.H := by
    intro h hh
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · exact ⟨[0], by decide, rfl⟩
    · exact ⟨[0, 3], by decide, rfl⟩
  have t1 : fig96_2Form.IsFiniteTerminal [1] := by
    refine ⟨⟨[1], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [1] ++ [a] = k
    revert a
    decide
  have t2 : fig96_2Form.IsFiniteTerminal [0, 2] := by
    refine ⟨⟨[0, 2], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 2] ++ [a] = k
    revert a
    decide
  have t3 : fig96_2Form.IsFiniteTerminal [0, 3] := by
    refine ⟨⟨[0, 3], by decide, rfl⟩, fun a => ?_⟩
    change ¬∃ k ∈ fig96_2Histories, [0, 3] ++ [a] = k
    revert a
    decide
  set sc := fig96_2Form.ofChoiceProfile c hc
  have eA : fig96_2Form.outcomeFrom sc [0] fig96_2_nt_A.1 = ⟨Sum.inl [0, 3], t3⟩ := by
    rw [fig96_2Form.outcomeFrom_eq_append_act sc fig96_2_nt_A]
    exact fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t3
  have hstrict : ∀ h (hh : fig96_2Form.IsNonterminal h), [] <+: h →
      ∀ a (ha : h ++ [a] ∈ fig96_2Form.H), a ≠ c h →
        Strict (fig96_2Game.pref (fig96_2Form.player h))
          (fig96_2Form.outcomeFrom sc (h ++ [c h]) (hc h hh))
          (fig96_2Form.outcomeFrom sc (h ++ [a]) ha) := by
    intro h hh _ a ha hne
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
      rcases key a ha with rfl | rfl
      · exact absurd rfl hne
      · change (fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [1] t1.1).1 : ℝ) ≤
            fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [0] fig96_2_nt_A.1).1 ∧
          ¬(fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [0] fig96_2_nt_A.1).1 : ℝ) ≤
            fig96_2Payoff 0 (fig96_2Form.outcomeFrom sc [1] t1.1).1
        rw [eA, fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t1]
        norm_num [fig96_2Payoff, fig96_2Pay]
    · have key : ∀ a, (∃ y ∈ fig96_2Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
      rcases key a ha with rfl | rfl
      · change (fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 2] t2.1).1 : ℝ) ≤
            fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 3] t3.1).1 ∧
          ¬(fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 3] t3.1).1 : ℝ) ≤
            fig96_2Payoff 1 (fig96_2Form.outcomeFrom sc [0, 2] t2.1).1
        rw [fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t2,
          fig96_2Form.outcomeFrom_of_isFiniteTerminal sc t3]
        norm_num [fig96_2Payoff, fig96_2Pay]
      · exact absurd rfl hne
  have key := fig96_2Game.bridge_act_eq_of_strict fig96_2_H_finite c hc hstrict hs
  exact ⟨key [] fig96_2_nt_nil List.nil_prefix, key [0] fig96_2_nt_A List.nil_prefix⟩

/-- **Figure 96.2, iterated weak dominance through the bridge** (an instance of
`bridge_dominanceBI`): some order of iterated elimination of weakly dominated strategies in the
strategic form of Figure 96.2 leaves only profiles with the subgame perfect outcome `(A, R)`. -/
theorem bridge_fig96_2_dominance :
    ∃ T : (i : Fin 2) → Set (fig96_2Form.Strategy i),
      Relation.ReflTransGen
        (WDDeletionStep (fig96_2Form.outcomeNormalForm fun i z => (fig96_2Payoff i z.1 : ℝ)))
        (MWG.SimultaneousMoveGames.fullSets fig96_2Form.Strategy) T ∧
      (∀ i, prof2 (fig96_2Strat1 true) (fig96_2Strat2 false) i ∈ T i) ∧
      ∀ t : Profile fig96_2Form.Strategy, (∀ i, t i ∈ T i) →
        fig96_2Form.outcome t = ⟨Sum.inl [0, 3], fig96_2Path_isFiniteTerminal true false⟩ := by
  obtain ⟨s, hs, T, hT, hsT, hall⟩ := fig96_2Game.bridge_dominanceBI fig96_2_H_finite
    (fun i z => (fig96_2Payoff i z.1 : ℝ)) (fun _ _ _ => Iff.rfl) fig96_2_no_indifference
  have e := bridge_fig96_2.2.1 s hs
  subst e
  refine ⟨T, hT, hsT, fun t ht => ?_⟩
  rw [hall t ht, fig96_2_outcome]
  rfl

end OR.PerfectInformation
