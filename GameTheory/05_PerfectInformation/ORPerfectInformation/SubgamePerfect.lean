/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.FiniteBridge
import ORStrategicGames.StrictlyCompetitive
import Mathlib.Topology.Order.Compact

/-!
# Subgame perfect equilibrium: one deviation property and Kuhn's theorem (O&R §6.2, pp. 97-100)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.2 "Subgame Perfect
Equilibrium" (pp. 97-100): the one deviation property (Lemma 98.2), Kuhn's theorem
(Proposition 99.2), backward induction as the set of subgame perfect equilibria, uniqueness
without indifference, Stackelberg games (Example 97.3, Exercise 98.1), Exercises 99.1 and 100.1,
the subgame perfect equilibria of Figures 96.2 and 91.1, and chess.

## Reusable results (for the later extensive-game projects)

* `ExtensiveGameForm.hasFiniteHorizon_induction`: induction on the length of subgames in a
  finite horizon game form; `existsUnique_isLength` (the length `ℓ(Γ)`, `IsLength`);
  `actionSet_finite` (finite games have finite `A(h)`); `outcomeFrom_of_not_isNonterminal`,
  `isSeqPrefix_outcomeFrom`, `exists_not_isNonterminal_playFrom_of_finite` (plays stop when
  there is no infinite history).
* `ExtensiveGame.isSubgamePerfect_iff_oneDeviation`: **one deviation property** for every game
  with no infinite history (all terminal histories finite), any action sets, preferences as the
  primitive; `isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon` / `one_deviation_property`
  for finite horizon games; the key step `pref_outcomeFrom_of_noProfitableOneDeviation` (an
  induction along the play of the deviating profile).
* `ExtensiveGame.exists_isSubgamePerfect_of_hasFiniteHorizon`: **backward induction** gives a
  subgame perfect equilibrium in every finite horizon game with finitely many actions after
  each history (any action type, preferences); built by well-founded recursion
  (`LongerHistory`, `biChoice`, `biProfile`, `biProfile_noProfitableOneDeviation`).
* `ExtensiveGame.outcomeFrom_eq_of_isSubgamePerfect`, `isSubgamePerfect_unique`: in a finite
  horizon game without indifference all subgame perfect equilibria coincide.
* `exists_pref_best`: a preference relation has a best element on a finite nonempty set.

## Book items

* **Lemma 98.2**: `lemma_98_2` (as printed, with subgames and deviations at the initial history
  only), `one_deviation_property`; the bridge cross-check `lemma_98_2_bridge` (MWG
  `isSPNE_iff_oneShotOptimal`).
* **Proposition 99.2** (Kuhn): `proposition_99_2` (direct, book hypotheses), alias
  `kuhn_theorem`, and `proposition_99_2_bridge` (MWG `exists_backwardInduction`, finite action
  type).
* **Example 97.3**: `stackelbergGame`, `IsStackelbergSolution`, `example_97_3_a` (with the
  needed best-reply hypothesis; `example_97_3_a_printed_false`), `example_97_3_c` (with the
  needed nonemptiness; `example_97_3_c_printed_false`), instances `example_97_3_instance`;
  **Exercise 98.1**: `exercise_98_1`.
* **Exercise 99.1**: `exercise_99_1` (stop-or-continue game, `stopForm`); **Exercise 100.1**:
  `exercise_100_1_1` (choose a number in `[0, 1)`), `exercise_100_1_2` (stop-or-continue with
  increasing payoffs).
* Claims: `claim_6_2_c` (Figures 96.2 and 91.1), `claim_6_1_u_spe`, `claim_6_2_e`,
  `claim_6_2_f` (backward induction = set of SPE), `claim_6_2_h` (chess; instance
  `claim_6_2_h_instance`), `claim_6_2_j`, `claim_6_2_k` (direct, any action type),
  `claim_6_2_k_bridge`, `claim_6_2_k_fig96_2`.

## Departures

* Lemma 98.2 is proved by induction along the deviating play instead of the book's minimal
  counterexample (whose first step is asserted without proof); it needs only that every terminal
  history is finite.
* Example 97.3: "some SPE correspond to solutions" needs a best reply of the follower to every
  action of the leader, and "compact action sets and continuous payoffs give a solution" needs
  nonempty action sets.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### General tools: plays that stop, induction on the remaining length -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- A history `h` is an initial segment of the terminal history reached from it. -/
theorem isSeqPrefix_outcomeFrom (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    IsSeqPrefix h (F.outcomeFrom s h hh).1 :=
  F.reaches_outcomeFrom s h hh 0

/-- The terminal history reached from a history that is not nonterminal is that history. -/
theorem outcomeFrom_of_not_isNonterminal (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H)
    (hn : ¬F.IsNonterminal h) :
    F.outcomeFrom s h hh = ⟨Sum.inl h, hh, fun a ha => hn ⟨hh, a, ha⟩⟩ :=
  F.outcomeFrom_of_isFiniteTerminal s ⟨hh, fun a ha => hn ⟨hh, a, ha⟩⟩

/-- If the game form has no infinite history (every terminal history is finite), every play
stops: from every history, some `playFrom s h n` is not nonterminal. -/
theorem exists_not_isNonterminal_playFrom_of_finite
    (hinf : ∀ x, ¬F.IsInfiniteHistory x) (s : Profile F.Strategy) {h : List A} (hh : h ∈ F.H) :
    ∃ n, ¬F.IsNonterminal (F.playFrom s h n) := by
  by_contra hc
  have hall : ∀ n, F.IsNonterminal (F.playFrom s h n) := fun n => not_not.mp fun hn => hc ⟨n, hn⟩
  obtain ⟨x, hx, -⟩ := F.exists_eq_inr_of_reaches s (F.reaches_outcomeFrom s h hh) hall
  have hz := (F.outcomeFrom s h hh).2
  rw [hx] at hz
  exact hinf x hz

/-- A game form with a finite horizon has no infinite history. -/
theorem not_isInfiniteHistory_of_finiteHorizon (hF : F.HasFiniteHorizon) :
    ∀ x, ¬F.IsInfiniteHistory x :=
  F.not_isInfiniteHistory_of_hasFiniteHorizon hF

/-- **Induction on the length of subgames** (the induction of O&R, Proposition 99.2 and
Exercise 100.2). In a game form with a finite horizon, a property of histories holds at every
history if it holds at `h` whenever it holds at every `(h, a) ∈ H`. -/
theorem hasFiniteHorizon_induction (hF : F.HasFiniteHorizon) {P : List A → Prop}
    (step : ∀ h ∈ F.H, (∀ a, h ++ [a] ∈ F.H → P (h ++ [a])) → P h) : ∀ h ∈ F.H, P h := by
  obtain ⟨L, hL⟩ := hF
  have key : ∀ k, ∀ h ∈ F.H, L - h.length ≤ k → P h := by
    intro k
    induction k with
    | zero =>
      intro h hh hk
      refine step h hh fun a ha => absurd (hL _ ha) ?_
      simp only [List.length_append, List.length_singleton]
      omega
    | succ k ih =>
      intro h hh hk
      refine step h hh fun a ha => ih _ ha ?_
      simp only [List.length_append, List.length_singleton]
      omega
  exact fun h hh => key _ h hh le_rfl

/-- In a game form with finitely many histories every set `A(h)` is finite. -/
theorem actionSet_finite (hF : F.H.Finite) (h : List A) : (F.actionSet h).Finite :=
  hF.preimage fun _ _ _ _ e => by simpa using e

/-- `ℓ(Γ) = L`: `L` is the length of the longest history (O&R, p. 98). -/
def IsLength (L : ℕ) : Prop := (∃ h ∈ F.H, h.length = L) ∧ ∀ h ∈ F.H, h.length ≤ L

/-- A game form with a finite horizon has a well-defined length `ℓ(Γ)` (O&R, p. 98). -/
theorem existsUnique_isLength (hF : F.HasFiniteHorizon) : ∃! L, F.IsLength L := by
  classical
  have hex : ∃ L, ∀ h ∈ F.H, h.length ≤ L := hF
  refine ⟨Nat.find hex, ⟨?_, Nat.find_spec hex⟩, fun L hL => ?_⟩
  · by_contra hc
    simp only [not_exists, not_and] at hc
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · exact hc [] F.nil_mem (by simp [h0])
    · have hle : ∀ h ∈ F.H, h.length ≤ Nat.find hex - 1 := fun h hh => by
        have h1 := Nat.find_spec hex h hh
        have h2 := hc h hh
        omega
      exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) hle
  · obtain ⟨⟨h, hh, rfl⟩, hL'⟩ := hL
    exact le_antisymm (Nat.find_spec hex h hh) (Nat.find_min' hex hL')

end ExtensiveGameForm

/-! ### Lemma 98.2: the one deviation property -/

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

/-- The step of the one deviation argument, along the play of the deviating profile `t`: if
`s` has no profitable one-shot deviation and `t` differs from `s` at most in player `i`'s
strategy, then `i` weakly prefers the terminal history reached by `s` from `h` to the one
reached by `t`, whenever the play of `t` from `h` stops (after `n` moves). -/
theorem pref_outcomeFrom_of_noProfitableOneDeviation {s : Profile G.form.Strategy}
    (hd : G.NoProfitableOneDeviation s) {i : N} {t : Profile G.form.Strategy}
    (ht : others t i = others s i) :
    ∀ (n : ℕ) (h : List A) (hh : h ∈ G.form.H), ¬G.form.IsNonterminal (G.form.playFrom t h n) →
      G.pref i (G.form.outcomeFrom s h hh) (G.form.outcomeFrom t h hh) := by
  intro n
  induction n with
  | zero =>
    intro h hh hn
    rw [G.form.outcomeFrom_of_not_isNonterminal s hh hn,
      G.form.outcomeFrom_of_not_isNonterminal t hh hn]
    exact (G.isPreference i).refl _
  | succ n ih =>
    intro h hh hn
    by_cases hnt : G.form.IsNonterminal h
    · set b := G.form.act t h hnt with hb
      have hb' : h ++ [b] ∈ G.form.H := G.form.act_mem t h hnt
      have h1 : G.form.playFrom t h 1 = h ++ [b] := by
        rw [G.form.playFrom_succ, G.form.playFrom_zero, G.form.step_of_isNonterminal t hnt]
      have hn' : ¬G.form.IsNonterminal (G.form.playFrom t (h ++ [b]) n) := by
        rw [← h1, G.form.playFrom_add]
        exact hn
      have hrec := ih (h ++ [b]) hb' hn'
      rw [G.form.outcomeFrom_eq_append_act t hnt]
      refine (G.isPreference i).trans _ _ _ ?_ hrec
      by_cases hpi : G.form.player h = i
      · subst hpi
        exact hd h hnt b hb'
      · have hts : t (G.form.player h) = s (G.form.player h) := congrFun ht ⟨_, hpi⟩
        have hab : G.form.act s h hnt = b := by
          simp only [hb, ExtensiveGameForm.act, hts]
        rw [G.form.outcomeFrom_eq_append_act s hnt]
        have e : G.form.outcomeFrom s (h ++ [G.form.act s h hnt]) (G.form.act_mem s h hnt) =
            G.form.outcomeFrom s (h ++ [b]) hb' :=
          G.form.outcomeFrom_congr s (by rw [hab]) _ _
        rw [e]
        exact (G.isPreference _).refl _
    · rw [G.form.outcomeFrom_of_not_isNonterminal s hh hnt,
        G.form.outcomeFrom_of_not_isNonterminal t hh hnt]
      exact (G.isPreference i).refl _

/-- **The one deviation property for games whose terminal histories are all finite** (general
form of O&R Lemma 98.2, p. 98). If the game has no infinite history, a strategy profile is a
subgame perfect equilibrium iff at every nonterminal history `h` the mover `P(h)` cannot gain
by changing only his action at `h`. No finiteness of the action sets is needed. -/
theorem isSubgamePerfect_iff_oneDeviation (hinf : ∀ x, ¬G.form.IsInfiniteHistory x)
    (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s := by
  refine ⟨IsSubgamePerfect.noProfitableOneDeviation, fun hd => ?_⟩
  rw [isSubgamePerfect_iff_outcomeFrom]
  intro h hh t ht
  obtain ⟨n, hn⟩ := G.form.exists_not_isNonterminal_playFrom_of_finite hinf t hh.1
  exact G.pref_outcomeFrom_of_noProfitableOneDeviation hd ht n h hh.1 hn

/-- **The one deviation property for finite horizon games** (O&R, Lemma 98.2, p. 98, in the
book's generality: any action sets, preference relations). A strategy profile of a finite
horizon game is a subgame perfect equilibrium iff no player can gain by changing his action at
a single history. -/
theorem isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon
    (hF : G.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  G.isSubgamePerfect_iff_oneDeviation (G.form.not_isInfiniteHistory_of_finiteHorizon hF) s

/-- Restricting a unilateral change commutes with restriction to a subgame. -/
theorem restrictProfile_update [DecidableEq N] (h : List A) (hh : h ∈ G.form.H)
    (s : Profile G.form.Strategy) (i : N) (σ : G.form.Strategy i) :
    G.form.restrictProfile h hh (update s i σ) =
      update (G.form.restrictProfile h hh s) i (G.form.restrict h hh σ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [ExtensiveGameForm.restrictProfile]
  · simp [ExtensiveGameForm.restrictProfile, update_of_ne hj]

/-- **Lemma 98.2** (O&R, p. 98), as printed. Let `Γ` be a finite horizon extensive game with
perfect information. `s*` is a subgame perfect equilibrium iff for every player `i` and every
(nonterminal) history `h` with `P(h) = i`, `O_h(s*₋ᵢ|h, s*ᵢ|h) ≿ᵢ|h O_h(s*₋ᵢ|h, sᵢ)` for every
strategy `sᵢ` of `i` in `Γ(h)` that differs from `s*ᵢ|h` only in the action it prescribes after
the initial history `∅` of `Γ(h)`. (Our proof is by induction along the deviating play,
`pref_outcomeFrom_of_noProfitableOneDeviation`, rather than the book's minimal counterexample;
it needs only that every terminal history is finite.) -/
theorem lemma_98_2 [DecidableEq N] (hF : G.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
        ∀ si : (G.form.subform h hh.1).Strategy i,
          (∀ g : {g : List A // (G.form.subform h hh.1).IsNonterminal g ∧
              (G.form.subform h hh.1).player g = i},
            g.1 ≠ [] → si g = G.form.restrict h hh.1 (s i) g) →
          (G.subgame h hh.1).pref i
            ((G.form.subform h hh.1).outcome (G.form.restrictProfile h hh.1 s))
            ((G.form.subform h hh.1).outcome
              (update (G.form.restrictProfile h hh.1 s) i si)) := by
  classical
  constructor
  · intro hs i h hh hp si _
    exact (G.definition_97_2 s).mp hs i h hh hp si
  · intro hp
    refine (G.isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon hF s).mpr ?_
    intro h hh a ha
    set σ := G.form.deviateAt (s (G.form.player h)) h a ha with hσ
    have hagree : ∀ g : {g : List A // (G.form.subform h hh.1).IsNonterminal g ∧
        (G.form.subform h hh.1).player g = G.form.player h},
        g.1 ≠ [] → G.form.restrict h hh.1 σ g = G.form.restrict h hh.1 (s _) g := by
      intro g hg
      apply Subtype.ext
      have hne : h ++ g.1 ≠ h := fun e => hg (by simpa using e)
      simp [ExtensiveGameForm.restrict, hσ, ExtensiveGameForm.deviateAt, hne]
    have := hp _ h hh rfl (G.form.restrict h hh.1 σ) hagree
    rw [← G.restrictProfile_update] at this
    change G.pref _ (G.form.embed h hh.1 _) (G.form.embed h hh.1 _) at this
    rw [← G.form.outcomeFrom_eq_embed, ← G.form.outcomeFrom_eq_embed,
      G.form.outcomeFrom_update_deviateAt s hh ha] at this
    exact this

/-- **Lemma 98.2** (O&R, p. 98), alias: the one deviation property. -/
theorem one_deviation_property (hF : G.form.HasFiniteHorizon) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s :=
  G.isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon hF s

/-- **Lemma 98.2 for finite games, cross-check through the bridge to MWG.** For a finite game
with a finite type of actions, the direct proof and MWG's `isSPNE_iff_oneShotOptimal` (through
`bridge_isSubgamePerfect_iff_oneDeviation`) give the same characterisation. -/
theorem lemma_98_2_bridge [Finite A] (hF : G.form.IsFinite) (s : Profile G.form.Strategy) :
    (G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s) ∧
      (G.IsSubgamePerfect s ↔ G.NoProfitableOneDeviation s) :=
  ⟨G.one_deviation_property (G.form.hasFiniteHorizon_of_isFinite hF) s,
    G.bridge_isSubgamePerfect_iff_oneDeviation (G.form.isFinite_iff.mp hF) s⟩

end ExtensiveGame

/-! ### Proposition 99.2: Kuhn's theorem, by backward induction with preferences -/

/-- A preference relation has a best element of `f` on every nonempty finite set: some
`a ∈ S` with `f a ≿ f b` for all `b ∈ S`. -/
theorem exists_pref_best {ι X : Type*} {r : X → X → Prop} (hr : IsPreference r) {S : Set ι}
    (hS : S.Finite) (hne : S.Nonempty) (f : ι → X) : ∃ a ∈ S, ∀ b ∈ S, r (f a) (f b) := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T : Finset ι, (T : Set ι) = S := ⟨hS.toFinset, hS.coe_toFinset⟩
  simp only [Finset.mem_coe] at *
  induction T using Finset.induction_on with
  | empty => simp at hne
  | insert x T hx ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨x, by simp, fun b hb => by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hr.refl _
      · simp at hb'⟩
    · obtain ⟨a, ha, hmax⟩ := ih (Finset.finite_toSet T) (Finset.coe_nonempty.mpr hT)
      rcases hr.complete (f a) (f x) with h | h
      · refine ⟨a, Finset.mem_insert_of_mem ha, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h
        · exact hmax b hb
      · refine ⟨x, Finset.mem_insert_self x T, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hr.refl _
        · exact hr.trans _ _ _ h (hmax b hb)

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- The relation "`h'` is a strictly longer history than `h`", well founded in a finite horizon
game form; backward induction recurses along it. -/
def LongerHistory (h' h : List A) : Prop := h' ∈ F.H ∧ h.length < h'.length

theorem longerHistory_wf (hF : F.HasFiniteHorizon) : WellFounded F.LongerHistory := by
  obtain ⟨L, hL⟩ := hF
  refine Subrelation.wf (r := InvImage (· < ·) fun h : List A => L - h.length) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  intro h' h hh'
  have := hL _ hh'.1
  change L - h'.length < L - h.length
  have := hh'.2
  omega

open Classical in
/-- The choice `c` made admissible: `c g` where `(g, c g)` is a history, the default `d g`
otherwise. -/
noncomputable def admissible (d c : List A → A) (g : List A) : A :=
  if g ++ [c g] ∈ F.H then c g else d g

theorem admissible_mem {d : List A → A} (hd : ∀ g, F.IsNonterminal g → g ++ [d g] ∈ F.H)
    (c : List A → A) {g : List A} (hg : F.IsNonterminal g) : g ++ [F.admissible d c g] ∈ F.H := by
  classical
  unfold admissible
  split_ifs with h
  · exact h
  · exact hd g hg

/-- The profile in which every mover takes the admissible version of the choice `c`. -/
noncomputable def choiceProfile {d : List A → A} (hd : ∀ g, F.IsNonterminal g → g ++ [d g] ∈ F.H)
    (c : List A → A) : Profile F.Strategy :=
  F.ofChoiceProfile (F.admissible d c) fun _ hg => F.admissible_mem hd c hg

end ExtensiveGameForm

namespace ExtensiveGame

variable (G : ExtensiveGame N A)

open Classical in
/-- The backward induction choice at `h` given the profile `s` on the longer histories: a
`≿_{P(h)}`-maximiser of the terminal histories `R(h, a)` reached from `(h, a)`, `a ∈ A(h)`
(O&R, proof of Proposition 99.2), if there is one; the default `d h` otherwise. -/
noncomputable def biBest (d : List A → A) (s : Profile G.form.Strategy) (h : List A) : A :=
  if hex : ∃ a, ∃ ha : h ++ [a] ∈ G.form.H, ∀ b (hb : h ++ [b] ∈ G.form.H),
      G.pref (G.form.player h) (G.form.outcomeFrom s (h ++ [a]) ha)
        (G.form.outcomeFrom s (h ++ [b]) hb)
  then hex.choose else d h

open Classical in
/-- One step of the backward induction recursion: the choice at `h` computed from the choices
`rec` at the longer histories. -/
noncomputable def biStep {d : List A → A} (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H)
    (h : List A) (rec : (h' : List A) → G.form.LongerHistory h' h → A) : A :=
  G.biBest d (G.form.choiceProfile hd fun g => if hg : G.form.LongerHistory g h then rec g hg
    else d g) h

/-- The backward induction choice function (O&R, proof of Proposition 99.2), defined by
well-founded recursion on the remaining length of the game. -/
noncomputable def biChoice (hwf : WellFounded G.form.LongerHistory) {d : List A → A}
    (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H) : List A → A :=
  hwf.fix (G.biStep hd)

/-- The backward induction profile. -/
noncomputable def biProfile (hwf : WellFounded G.form.LongerHistory) {d : List A → A}
    (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H) : Profile G.form.Strategy :=
  G.form.choiceProfile hd (G.biChoice hwf hd)

/-- **Backward induction** (O&R, proof of Proposition 99.2). In a finite horizon game in which
the set `A(h)` is finite after every nonterminal history, the backward induction profile has no
profitable one-shot deviation. -/
theorem biProfile_noProfitableOneDeviation (hwf : WellFounded G.form.LongerHistory)
    {d : List A → A} (hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H)
    (hA : ∀ h, G.form.IsNonterminal h → (G.form.actionSet h).Finite) :
    G.NoProfitableOneDeviation (G.biProfile hwf hd) := by
  classical
  intro h hh a ha
  set c := G.biChoice hwf hd with hc
  set s := G.biProfile hwf hd with hs
  set c' : List A → A := fun g => if hg : G.form.LongerHistory g h then c g else d g with hc'
  set s' := G.form.choiceProfile hd c' with hs'
  have hfix : c h = G.biBest d s' h := by
    rw [hc, biChoice, WellFounded.fix_eq]
    rfl
  -- the outcomes after `(h, b)` are the same under `s'` and `s`
  have hsame : ∀ b (hb : h ++ [b] ∈ G.form.H),
      G.form.outcomeFrom s' (h ++ [b]) hb = G.form.outcomeFrom s (h ++ [b]) hb := by
    intro b hb
    refine G.form.outcomeFrom_eq_of_playFrom_eq hb (G.form.playFrom_eq_of_act_eq ?_)
    intro q hq hpre
    have hlong : G.form.LongerHistory q h := by
      refine ⟨hq.1, ?_⟩
      have := hpre.length_le
      simp only [List.length_append, List.length_singleton] at this
      omega
    change G.form.admissible d c' q = G.form.admissible d c q
    simp only [ExtensiveGameForm.admissible, hc', hlong, ↓reduceDIte]
  -- a best action exists at `h`
  obtain ⟨a₀, ha₀, hbest⟩ := exists_pref_best (G.isPreference (G.form.player h)) (hA h hh)
    ⟨a, ha⟩ fun b => if hb : h ++ [b] ∈ G.form.H then G.form.outcomeFrom s' (h ++ [b]) hb
      else G.form.outcomeFrom s' h hh.1
  have hex : ∃ a, ∃ ha : h ++ [a] ∈ G.form.H, ∀ b (hb : h ++ [b] ∈ G.form.H),
      G.pref (G.form.player h) (G.form.outcomeFrom s' (h ++ [a]) ha)
        (G.form.outcomeFrom s' (h ++ [b]) hb) := by
    refine ⟨a₀, ha₀, fun b hb => ?_⟩
    have := hbest b hb
    simp only [ExtensiveGameForm.mem_actionSet] at ha₀ hb
    simpa [ha₀, hb] using this
  have hch : c h = hex.choose := by
    rw [hfix]
    simp only [biBest, hex, ↓reduceDIte]
  obtain ⟨hmem, hmax⟩ := hex.choose_spec
  -- the action of `s` at `h` is `c h`
  have hact : G.form.act s h hh = c h := by
    change G.form.admissible d c h = c h
    have hm : h ++ [c h] ∈ G.form.H := by rw [hch]; exact hmem
    simp only [ExtensiveGameForm.admissible, hm, ↓reduceIte]
  have e1 : G.form.outcomeFrom s h hh.1 = G.form.outcomeFrom s (h ++ [hex.choose]) hmem := by
    rw [G.form.outcomeFrom_eq_append_act s hh]
    exact G.form.outcomeFrom_congr s (by rw [hact, hch]) _ _
  rw [e1, ← hsame _ hmem, ← hsame a ha]
  exact hmax a ha

/-- **Backward induction gives a subgame perfect equilibrium** (general form of O&R,
Proposition 99.2, p. 99): a finite horizon extensive game with perfect information in which the
set `A(h)` of actions is finite after every nonterminal history has a subgame perfect
equilibrium. Preferences are the primitive; the action type may be infinite. -/
theorem exists_isSubgamePerfect_of_hasFiniteHorizon (hF : G.form.HasFiniteHorizon)
    (hA : ∀ h, G.form.IsNonterminal h → (G.form.actionSet h).Finite) :
    ∃ s, G.IsSubgamePerfect s := by
  classical
  by_cases hne : Nonempty A
  · obtain ⟨a₀⟩ := hne
    let d : List A → A := fun g => if hg : G.form.IsNonterminal g then hg.2.choose else a₀
    have hd : ∀ g, G.form.IsNonterminal g → g ++ [d g] ∈ G.form.H := by
      intro g hg
      simp only [d, hg, ↓reduceDIte]
      exact hg.2.choose_spec
    refine ⟨G.biProfile (G.form.longerHistory_wf hF) hd, ?_⟩
    exact (G.one_deviation_property hF _).mpr
      (G.biProfile_noProfitableOneDeviation _ hd hA)
  · have hno : ∀ h, ¬G.form.IsNonterminal h := fun h hh => hne ⟨hh.2.choose⟩
    exact ⟨fun _ g => absurd g.2.1 (hno g.1), fun _ h hh => absurd hh (hno h)⟩

/-- **Proposition 99.2** (O&R, p. 99; Kuhn's theorem). Every finite extensive game with perfect
information has a subgame perfect equilibrium. Proved directly by backward induction with the
preference relations (no payoff representation, any action type): a finite game has a finite
horizon and finitely many actions after each history. -/
theorem proposition_99_2 (hF : G.form.IsFinite) : ∃ s, G.IsSubgamePerfect s :=
  G.exists_isSubgamePerfect_of_hasFiniteHorizon (G.form.hasFiniteHorizon_of_isFinite hF)
    fun h _ => G.form.actionSet_finite (G.form.isFinite_iff.mp hF) h

/-- **Kuhn's theorem** (O&R, Proposition 99.2, p. 99), alias of `proposition_99_2`. -/
theorem kuhn_theorem (hF : G.form.IsFinite) : ∃ s, G.IsSubgamePerfect s :=
  G.proposition_99_2 hF

/-- **Proposition 99.2 through the bridge** (O&R, p. 99): for a finite game with a finite type
of actions, MWG's backward induction (`exists_backwardInduction`, via
`bridge_exists_isSubgamePerfect`) also gives a subgame perfect equilibrium. -/
theorem proposition_99_2_bridge [Finite A] (hF : G.form.IsFinite) :
    ∃ s, G.IsSubgamePerfect s :=
  G.bridge_exists_isSubgamePerfect (G.form.isFinite_iff.mp hF)

/-- **Claim** (O&R, §6.2, p. 99). Backward induction is an algorithm for the SET of subgame
perfect equilibria of a finite game: a profile is a subgame perfect equilibrium iff at every
nonterminal history `h` the action it prescribes is a `≿_{P(h)}`-maximiser of the terminal
histories `R(h, a)` reached (under the profile) after `(h, a)`, `a ∈ A(h)`. -/
theorem claim_6_2_f (hF : G.form.IsFinite) (s : Profile G.form.Strategy) :
    G.IsSubgamePerfect s ↔
      ∀ (h : List A) (hh : G.form.IsNonterminal h) (a : A) (ha : h ++ [a] ∈ G.form.H),
        G.pref (G.form.player h)
          (G.form.outcomeFrom s (h ++ [G.form.act s h hh]) (G.form.act_mem s h hh))
          (G.form.outcomeFrom s (h ++ [a]) ha) := by
  rw [G.one_deviation_property (G.form.hasFiniteHorizon_of_isFinite hF)]
  refine forall_congr' fun h => forall_congr' fun hh => ?_
  rw [G.form.outcomeFrom_eq_append_act s hh]

/-! ### Uniqueness without indifference -/

/-- In a finite horizon game in which no player is indifferent between two distinct terminal
histories, any two subgame perfect equilibria reach the same terminal history from every
history (induction on the length of subgames). -/
theorem outcomeFrom_eq_of_isSubgamePerfect (hF : G.form.HasFiniteHorizon)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) :
    ∀ h (hh : h ∈ G.form.H), G.form.outcomeFrom s h hh = G.form.outcomeFrom t h hh := by
  have hds := hs.noProfitableOneDeviation
  have hdt := ht.noProfitableOneDeviation
  suffices key : ∀ h ∈ G.form.H, ∀ hh : h ∈ G.form.H,
      G.form.outcomeFrom s h hh = G.form.outcomeFrom t h hh from fun h hh => key h hh hh
  refine G.form.hasFiniteHorizon_induction hF fun h _ ih => ?_
  intro hh'
  by_cases hnt : G.form.IsNonterminal h
  · rw [G.form.outcomeFrom_eq_append_act s hnt, G.form.outcomeFrom_eq_append_act t hnt]
    set a := G.form.act s h hnt
    set b := G.form.act t h hnt
    have ha := G.form.act_mem s h hnt
    have hb := G.form.act_mem t h hnt
    have h1 := hds h hnt b hb
    rw [G.form.outcomeFrom_eq_append_act s hnt] at h1
    have h2 := hdt h hnt a ha
    rw [G.form.outcomeFrom_eq_append_act t hnt, ← ih b hb hb, ← ih a ha ha] at h2
    exact (hni _ _ _ h1 h2).trans (ih b hb hb)
  · rw [G.form.outcomeFrom_of_not_isNonterminal s hh' hnt,
      G.form.outcomeFrom_of_not_isNonterminal t hh' hnt]

/-- In a finite horizon game in which no player is indifferent between two distinct terminal
histories, there is at most one subgame perfect equilibrium. -/
theorem isSubgamePerfect_unique (hF : G.form.HasFiniteHorizon)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') {s t : Profile G.form.Strategy}
    (hs : G.IsSubgamePerfect s) (ht : G.IsSubgamePerfect t) : s = t := by
  have ho := G.outcomeFrom_eq_of_isSubgamePerfect hF hni hs ht
  have hdt := ht.noProfitableOneDeviation
  have hds := hs.noProfitableOneDeviation
  -- the actions agree at every nonterminal history
  have hact : ∀ h (hh : G.form.IsNonterminal h), G.form.act s h hh = G.form.act t h hh := by
    intro h hh
    set a := G.form.act s h hh
    set b := G.form.act t h hh
    have ha := G.form.act_mem s h hh
    have hb := G.form.act_mem t h hh
    have h1 := hds h hh b hb
    have h2 := hdt h hh a ha
    rw [G.form.outcomeFrom_eq_append_act s hh] at h1
    rw [G.form.outcomeFrom_eq_append_act t hh, ← ho _ hb, ← ho _ ha] at h2
    have e := hni _ _ _ h1 h2
    have p1 := G.form.isSeqPrefix_outcomeFrom s ha
    have p2 := G.form.isSeqPrefix_outcomeFrom s hb
    rw [e] at p1
    have := IsSeqPrefix.eq_of_length p1 p2 (by simp)
    simpa using this
  funext i
  refine G.form.strategy_ext fun k hk hp => ?_
  subst hp
  exact hact k hk

/-- **Claim** (O&R, §6.2, p. 100). A finite game in which no player is indifferent between any
two (distinct) terminal histories has a unique subgame perfect equilibrium (existence by
Proposition 99.2, uniqueness by induction on the length of subgames; no finiteness of the
action type is needed). -/
theorem claim_6_2_k (hF : G.form.IsFinite)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') : ∃! s, G.IsSubgamePerfect s := by
  obtain ⟨s, hs⟩ := G.proposition_99_2 hF
  exact ⟨s, hs, fun t ht =>
    G.isSubgamePerfect_unique (G.form.hasFiniteHorizon_of_isFinite hF) hni ht hs⟩

/-- **Claim** (O&R, §6.2, p. 100), through the bridge (finite action type): MWG's
`proposition_9_B_2` gives the same uniqueness (`bridge_existsUnique_isSubgamePerfect`). -/
theorem claim_6_2_k_bridge [Finite A] (hF : G.form.IsFinite)
    (hni : ∀ i z z', G.pref i z z' → G.pref i z' z → z = z') : ∃! s, G.IsSubgamePerfect s :=
  G.bridge_existsUnique_isSubgamePerfect (G.form.isFinite_iff.mp hF) hni

end ExtensiveGame

/-! ### Exercises 99.1 and 100.1: infinite horizon and infinitely many actions -/

/-- The stop-or-continue game form (ours, for Exercises 99.1 and 100.1 [2]): one player, who
at each of the histories `C, CC, …` (`true` = continue) chooses to stop (`false`) or continue;
the histories are the lists with no `false` except possibly as the last entry, and the
infinite history `CCC…` is the only infinite one. -/
def stopForm : ExtensiveGameForm Unit Bool where
  H := {h | false ∉ h.dropLast}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    change false ∉ (h ++ h').dropLast at hm
    change false ∉ h.dropLast
    intro hf
    apply hm
    rcases eq_or_ne h' [] with rfl | hne
    · simpa using hf
    · rw [List.dropLast_append_of_ne_nil hne]
      exact List.mem_append_left _ (List.dropLast_subset _ hf)
  player _ := ()

theorem stopForm_mem_append_singleton {h : List Bool} {a : Bool} :
    h ++ [a] ∈ stopForm.H ↔ false ∉ h := by
  change false ∉ (h ++ [a]).dropLast ↔ _
  rw [List.dropLast_concat]

theorem stopForm_isNonterminal_iff {h : List Bool} : stopForm.IsNonterminal h ↔ false ∉ h := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  exact ⟨fun ⟨_, ha⟩ => stopForm_mem_append_singleton.mp ha,
    fun hh => ⟨true, stopForm_mem_append_singleton.mpr hh⟩⟩

/-- The infinite history `CCC…` of the stop-or-continue game form. -/
theorem stopForm_isInfiniteHistory_true : stopForm.IsInfiniteHistory fun _ => true := by
  intro n
  change false ∉ (seqPrefix (fun _ => true) n).dropLast
  intro hf
  have := List.dropLast_subset _ hf
  simp [seqPrefix] at this

theorem stopForm_not_hasFiniteHorizon : ¬stopForm.HasFiniteHorizon := fun hF =>
  stopForm.not_isInfiniteHistory_of_hasFiniteHorizon hF _ stopForm_isInfiniteHistory_true

/-- The profile that always chooses `b` (`false`: stop, `true`: continue). -/
def stopFormConst (b : Bool) : Profile stopForm.Strategy :=
  stopForm.ofChoiceProfile (fun _ => b) fun _ hh =>
    stopForm_mem_append_singleton.mpr (stopForm_isNonterminal_iff.mp hh)

/-- Under any profile, from a history without `false` the play reaches an infinite history if
every action is `true` after histories without `false`. -/
theorem stopForm_outcomeFrom_inr (s : Profile stopForm.Strategy)
    (hs : ∀ h (hh : stopForm.IsNonterminal h), stopForm.act s h hh = true) {g : List Bool}
    (hg : false ∉ g) (hgH : g ∈ stopForm.H) :
    ∃ x, (stopForm.outcomeFrom s g hgH).1 = Sum.inr x := by
  have hall : ∀ n, false ∉ stopForm.playFrom s g n := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih =>
      have hnt := stopForm_isNonterminal_iff.mpr ih
      rw [stopForm.playFrom_succ, stopForm.step_of_isNonterminal s hnt, hs _ hnt]
      simpa using ih
  obtain ⟨x, hx, -⟩ := stopForm.exists_eq_inr_of_reaches s (stopForm.reaches_outcomeFrom s g hgH)
    fun n => stopForm_isNonterminal_iff.mpr (hall n)
  exact ⟨x, hx⟩

/-- Under "always stop" the terminal history reached from any history is finite. -/
theorem stopForm_outcomeFrom_stop_inl {g : List Bool} (hgH : g ∈ stopForm.H) :
    ∃ k, (stopForm.outcomeFrom (stopFormConst false) g hgH).1 = Sum.inl k := by
  have hn : ¬stopForm.IsNonterminal (stopForm.playFrom (stopFormConst false) g 1) := by
    rw [stopForm.playFrom_succ, stopForm.playFrom_zero]
    by_cases hg : stopForm.IsNonterminal g
    · rw [stopForm.step_of_isNonterminal _ hg, stopForm_isNonterminal_iff]
      change ¬false ∉ g ++ [false]
      simp
    · rwa [stopForm.step_of_not_isNonterminal _ hg]
  exact ⟨_, stopForm.eq_inl_of_reaches _ (stopForm.outcomeFrom _ g hgH).2
    (stopForm.reaches_outcomeFrom _ g hgH) hn⟩

/-- The game of Exercise 99.1 (ours): the stop-or-continue game in which the player gets `1` at
the infinite history `CCC…` and `0` whenever he stops. -/
abbrev stopGameInf : ExtensiveGame Unit Bool where
  form := stopForm
  pref _ := UtilityPref fun z => Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) z.1
  isPreference _ := (claim_1_4_b _).1

/-- **Exercise 99.1** (O&R, p. 99). An infinite horizon game in which the one deviation property
fails: in `stopGameInf` (no finite horizon) the profile "always stop" has no profitable
deviation at a single history, but it is not a subgame perfect equilibrium ("always continue"
is better). -/
theorem exercise_99_1 :
    ¬stopForm.HasFiniteHorizon ∧ stopGameInf.NoProfitableOneDeviation (stopFormConst false) ∧
      ¬stopGameInf.IsSubgamePerfect (stopFormConst false) := by
  refine ⟨stopForm_not_hasFiniteHorizon, fun h hh a ha => ?_, fun hs => ?_⟩
  · obtain ⟨k, hk⟩ := stopForm_outcomeFrom_stop_inl hh.1
    obtain ⟨k', hk'⟩ := stopForm_outcomeFrom_stop_inl ha
    change Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ (h ++ [a]) ha).1 ≤
      Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ h hh.1).1
    rw [hk, hk']
    simp
  · have hne := ExtensiveGame.IsSubgamePerfect.isNashEquilibrium stopGameInf hs ()
      (stopFormConst true) (funext fun j : {j : Unit // j ≠ ()} =>
        absurd (Subsingleton.elim j.1 ()) j.2)
    obtain ⟨k, hk⟩ := stopForm_outcomeFrom_stop_inl stopForm.nil_mem
    obtain ⟨x, hx⟩ := stopForm_outcomeFrom_inr (stopFormConst true) (fun _ _ => rfl)
      (List.not_mem_nil) stopForm.nil_mem
    change Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ [] _).1 ≤
      Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (stopForm.outcomeFrom _ [] _).1 at hne
    rw [hk, hx] at hne
    norm_num at hne

/-- The game of Exercise 100.1 [2] (ours): the stop-or-continue game in which stopping at
`C(t)` (the terminal history `C…CS` of length `t + 1`) gives `t` and the infinite history gives
`0`. -/
abbrev stopGameIncreasing : ExtensiveGame Unit Bool where
  form := stopForm
  pref _ := UtilityPref fun z => Sum.elim (fun k : List Bool => (k.length : ℝ) - 1)
    (fun _ => 0) z.1
  isPreference _ := (claim_1_4_b _).1

/-- **Exercise 100.1 [2]** (O&R, p. 100). The finiteness requirement in Kuhn's theorem cannot be
replaced by the requirement that after every history the player has finitely many actions: in
`stopGameIncreasing` every `A(h)` is finite (at most two actions) but there is no subgame
perfect equilibrium. -/
theorem exercise_100_1_2 :
    (∀ h, (stopForm.actionSet h).Finite) ∧ ¬stopForm.HasFiniteHorizon ∧
      ¬∃ s, stopGameIncreasing.IsSubgamePerfect s := by
  refine ⟨fun h => Set.toFinite _, stopForm_not_hasFiniteHorizon, ?_⟩
  rintro ⟨s, hs⟩
  have hd := hs.noProfitableOneDeviation
  let u : stopForm.Terminal → ℝ := fun z => Sum.elim (fun k : List Bool => (k.length : ℝ) - 1)
    (fun _ => 0) z.1
  have hstop : ∀ (g : List Bool) (hg : false ∉ g),
      u (stopForm.outcomeFrom s (g ++ [false]) (stopForm_mem_append_singleton.mpr hg)) =
        g.length := by
    intro g hg
    have ht : stopForm.IsFiniteTerminal (g ++ [false]) :=
      ⟨stopForm_mem_append_singleton.mpr hg, fun a ha => by
        have := stopForm_mem_append_singleton.mp ha
        simp at this⟩
    rw [stopForm.outcomeFrom_of_isFiniteTerminal s ht]
    simp [u]
  -- every action is `continue`
  have hcont : ∀ h (hh : stopForm.IsNonterminal h), stopForm.act s h hh = true := by
    intro h hh
    by_contra hc
    have hf : stopForm.act s h hh = false := by simpa using hc
    have hg := stopForm_isNonterminal_iff.mp hh
    have hgt : false ∉ h ++ [true] := by simpa using hg
    have e1 : stopForm.outcomeFrom s h hh.1 =
        stopForm.outcomeFrom s (h ++ [false]) (stopForm_mem_append_singleton.mpr hg) := by
      rw [stopForm.outcomeFrom_eq_append_act s hh]
      exact stopForm.outcomeFrom_congr s (by rw [hf]) _ _
    have d1 := hd h hh true (stopForm_mem_append_singleton.mpr hg)
    have d2 := hd (h ++ [true]) (stopForm_isNonterminal_iff.mpr hgt) false
      (stopForm_mem_append_singleton.mpr hgt)
    change u _ ≤ u _ at d1 d2
    rw [e1, hstop h hg] at d1
    rw [hstop _ hgt] at d2
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at d2
    linarith
  have h1 : false ∉ [true] := by simp
  obtain ⟨x, hx⟩ := stopForm_outcomeFrom_inr s hcont h1 (stopForm_mem_append_singleton.mpr
    (List.not_mem_nil (a := false)))
  have d := hd [true] (stopForm_isNonterminal_iff.mpr h1) false
    (stopForm_mem_append_singleton.mpr h1)
  change u _ ≤ u _ at d
  rw [hstop _ h1] at d
  have hu : u (stopForm.outcomeFrom s [true] (stopForm_mem_append_singleton.mpr
      (List.not_mem_nil (a := false)))) = 0 := by
    simp [u, hx]
  rw [hu] at d
  norm_num at d

/-- The game form of Exercise 100.1 [1] (ours): one player chooses a number `a ∈ [0, 1)`. -/
def intervalForm : ExtensiveGameForm Unit ℝ where
  H := {h | h = [] ∨ ∃ a, 0 ≤ a ∧ a < 1 ∧ h = [a]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with e | ⟨a, ha0, ha1, e⟩
    · exact Or.inl (List.append_eq_nil_iff.mp e).1
    · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha0, ha1, rfl⟩
  player _ := ()

theorem intervalForm_singleton_mem {a : ℝ} : [a] ∈ intervalForm.H ↔ 0 ≤ a ∧ a < 1 := by
  constructor
  · rintro (e | ⟨b, hb0, hb1, e⟩)
    · simp at e
    · simp only [List.cons.injEq, and_true] at e
      exact e ▸ ⟨hb0, hb1⟩
  · exact fun h => Or.inr ⟨a, h.1, h.2, rfl⟩

theorem intervalForm_isFiniteTerminal {a : ℝ} (ha : [a] ∈ intervalForm.H) :
    intervalForm.IsFiniteTerminal [a] := by
  refine ⟨ha, fun b hb => ?_⟩
  rcases hb with e | ⟨c, -, -, e⟩ <;> simp at e

/-- The game of Exercise 100.1 [1]: the player's preference is represented by the number she
chooses. -/
abbrev intervalGame : ExtensiveGame Unit ℝ where
  form := intervalForm
  pref _ := UtilityPref fun z => Sum.elim (fun k : List ℝ => k.headD 0) (fun _ => 0) z.1
  isPreference _ := (claim_1_4_b _).1

/-- **Exercise 100.1 [1]** (O&R, p. 100). The finiteness requirement in Kuhn's theorem cannot be
replaced by the requirement of a finite horizon: `intervalGame` has horizon one but no subgame
perfect equilibrium (there is no best number in `[0, 1)`). -/
theorem exercise_100_1_1 :
    intervalForm.HasFiniteHorizon ∧ ¬∃ s, intervalGame.IsSubgamePerfect s := by
  refine ⟨⟨1, fun h hh => ?_⟩, ?_⟩
  · rcases hh with rfl | ⟨a, -, -, rfl⟩ <;> simp
  rintro ⟨s, hs⟩
  have hd := hs.noProfitableOneDeviation
  have h0 : intervalForm.IsNonterminal [] :=
    ⟨intervalForm.nil_mem, 0, intervalForm_singleton_mem.mpr ⟨le_rfl, one_pos⟩⟩
  set c := intervalForm.act s [] h0 with hc
  have hcm : [c] ∈ intervalForm.H := intervalForm.act_mem s [] h0
  obtain ⟨hc0, hc1⟩ := intervalForm_singleton_mem.mp hcm
  have hm : [(c + 1) / 2] ∈ intervalForm.H :=
    intervalForm_singleton_mem.mpr ⟨by linarith, by linarith⟩
  have d := hd [] h0 ((c + 1) / 2) hm
  have e1 : (intervalForm.outcomeFrom s [] intervalForm.nil_mem).1 = Sum.inl [c] := by
    rw [intervalForm.outcomeFrom_eq_append_act s h0]
    exact congrArg Subtype.val
      (intervalForm.outcomeFrom_of_isFiniteTerminal s (intervalForm_isFiniteTerminal hcm))
  have e2 : (intervalForm.outcomeFrom s ([] ++ [(c + 1) / 2]) hm).1 = Sum.inl [(c + 1) / 2] :=
    congrArg Subtype.val
      (intervalForm.outcomeFrom_of_isFiniteTerminal s (intervalForm_isFiniteTerminal hm))
  change Sum.elim (fun k : List ℝ => k.headD 0) (fun _ => 0)
      (intervalForm.outcomeFrom s ([] ++ [(c + 1) / 2]) hm).1 ≤
    Sum.elim (fun k : List ℝ => k.headD 0) (fun _ => 0)
      (intervalForm.outcomeFrom s [] intervalForm.nil_mem).1 at d
  rw [e1, e2] at d
  simp only [Sum.elim_inl, List.headD_cons] at d
  linarith

/-! ### Example 97.3 and Exercise 98.1: Stackelberg games -/

variable {A₁ A₂ : Type*}

/-- The game form of a Stackelberg game (O&R, Example 97.3, p. 97): the leader (player 1, `0`)
chooses `a₁ ∈ A₁`, then the follower (player 2, `1`), informed of it, chooses `a₂ ∈ A₂`. -/
def stackelbergForm (A₁ A₂ : Type*) : ExtensiveGameForm (Fin 2) (A₁ ⊕ A₂) where
  H := {h | h = [] ∨ (∃ a₁, h = [.inl a₁]) ∨ ∃ a₁ a₂, h = [.inl a₁, .inr a₂]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with e | ⟨a₁, e⟩ | ⟨a₁, a₂, e⟩
    · exact Or.inl (List.append_eq_nil_iff.mp e).1
    · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨a₁, rfl⟩)
    · rcases h with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inl ⟨a₁, by rw [e.1]⟩)
      · simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at e
        exact Or.inr (Or.inr ⟨a₁, a₂, by rw [e.1, e.2.1]⟩)
      · simp at e
  player h := match h with
    | [] => 0
    | _ :: _ => 1

/-- The payoff of player `i` at a terminal history `(a₁, a₂)` of the Stackelberg game with
payoff functions `u i : A₁ → A₂ → ℝ`. -/
def stackelbergPayoff (u : Fin 2 → A₁ → A₂ → ℝ) (i : Fin 2) : ActionSeq (A₁ ⊕ A₂) → ℝ
  | .inl [.inl a₁, .inr a₂] => u i a₁ a₂
  | _ => 0

/-- **Example 97.3** (O&R, p. 97). The Stackelberg game whose preferences are represented by the
payoff functions `uᵢ(a₁, a₂)`. -/
abbrev stackelbergGame (u : Fin 2 → A₁ → A₂ → ℝ) : ExtensiveGame (Fin 2) (A₁ ⊕ A₂) where
  form := stackelbergForm A₁ A₂
  pref i := UtilityPref fun z => stackelbergPayoff u i z.1
  isPreference _ := (claim_1_4_b _).1

/-- A solution of the leader's problem of Example 97.3: `max u₁(a₁, a₂)` subject to
`a₂ ∈ argmax_{a₂'} u₂(a₁, a₂')`. -/
def IsStackelbergSolution (u : Fin 2 → A₁ → A₂ → ℝ) (a₁ : A₁) (a₂ : A₂) : Prop :=
  (∀ b₂, u 1 a₁ b₂ ≤ u 1 a₁ a₂) ∧ ∀ b₁ b₂, (∀ b₂', u 1 b₁ b₂' ≤ u 1 b₁ b₂) → u 0 b₁ b₂ ≤ u 0 a₁ a₂

theorem stackelbergForm_hasFiniteHorizon : (stackelbergForm A₁ A₂).HasFiniteHorizon := by
  refine ⟨2, fun h hh => ?_⟩
  rcases hh with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem stackelbergForm_isFiniteTerminal (a₁ : A₁) (a₂ : A₂) :
    (stackelbergForm A₁ A₂).IsFiniteTerminal [.inl a₁, .inr a₂] := by
  refine ⟨Or.inr (Or.inr ⟨a₁, a₂, rfl⟩), fun b hb => ?_⟩
  rcases hb with e | ⟨_, e⟩ | ⟨_, _, e⟩ <;> simp at e

/-- The terminal history `(a₁, a₂)` of the Stackelberg game. -/
def stackelbergTerminal (a₁ : A₁) (a₂ : A₂) : (stackelbergForm A₁ A₂).Terminal :=
  ⟨.inl [.inl a₁, .inr a₂], stackelbergForm_isFiniteTerminal a₁ a₂⟩

theorem stackelbergForm_isNonterminal {h : List (A₁ ⊕ A₂)}
    (hh : (stackelbergForm A₁ A₂).IsNonterminal h) : h = [] ∨ ∃ a₁, h = [.inl a₁] := by
  obtain ⟨-, a, ha⟩ := hh
  rcases ha with e | ⟨a₁, e⟩ | ⟨a₁, a₂, e⟩
  · simp at e
  · exact Or.inl (List.append_eq_singleton_iff.mp e |>.elim (fun h => h.1) fun h => by simp at h)
  · have := List.append_inj' (s₂ := [Sum.inl a₁]) (t₂ := [Sum.inr a₂]) e rfl
    exact Or.inr ⟨a₁, this.1⟩

theorem stackelbergForm_mem_nil {a : A₁ ⊕ A₂} (ha : [] ++ [a] ∈ (stackelbergForm A₁ A₂).H) :
    ∃ a₁, a = .inl a₁ := by
  rcases ha with e | ⟨a₁, e⟩ | ⟨a₁, a₂, e⟩
  · simp at e
  · exact ⟨a₁, by simpa using e⟩
  · simp at e

theorem stackelbergForm_mem_single {a₁ : A₁} {a : A₁ ⊕ A₂}
    (ha : [.inl a₁] ++ [a] ∈ (stackelbergForm A₁ A₂).H) : ∃ a₂, a = .inr a₂ := by
  rcases ha with e | ⟨b, e⟩ | ⟨b, a₂, e⟩
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    exact ⟨a₂, e.2⟩

/-- The choice function of the profile in which the leader chooses `a₁` and the follower
answers `b₁` with `f b₁`. -/
def stackelbergChoice (a₁ : A₁) (f : A₁ → A₂) : List (A₁ ⊕ A₂) → A₁ ⊕ A₂
  | [.inl b₁] => .inr (f b₁)
  | _ => .inl a₁

/-- The Stackelberg profile: the leader chooses `a₁`, the follower answers `b₁` with `f b₁`. -/
def stackelbergProfile (a₁ : A₁) (f : A₁ → A₂) : Profile (stackelbergForm A₁ A₂).Strategy :=
  (stackelbergForm A₁ A₂).ofChoiceProfile (stackelbergChoice a₁ f) fun h hh => by
    rcases stackelbergForm_isNonterminal hh with rfl | ⟨b₁, rfl⟩
    · exact Or.inr (Or.inl ⟨a₁, rfl⟩)
    · exact Or.inr (Or.inr ⟨b₁, f b₁, rfl⟩)

theorem stackelbergProfile_outcomeFrom_single (a₁ : A₁) (f : A₁ → A₂) (b₁ : A₁)
    (hh : [.inl b₁] ∈ (stackelbergForm A₁ A₂).H) :
    (stackelbergForm A₁ A₂).outcomeFrom (stackelbergProfile a₁ f) [.inl b₁] hh =
      stackelbergTerminal b₁ (f b₁) := by
  have hnt : (stackelbergForm A₁ A₂).IsNonterminal [.inl b₁] :=
    ⟨hh, .inr (f b₁), Or.inr (Or.inr ⟨b₁, f b₁, rfl⟩)⟩
  rw [(stackelbergForm A₁ A₂).outcomeFrom_eq_append_act _ hnt]
  exact (stackelbergForm A₁ A₂).outcomeFrom_of_isFiniteTerminal _
    (stackelbergForm_isFiniteTerminal b₁ (f b₁))

theorem stackelbergProfile_outcomeFrom_nil (a₁ : A₁) (f : A₁ → A₂) :
    (stackelbergForm A₁ A₂).outcomeFrom (stackelbergProfile a₁ f) []
        (stackelbergForm A₁ A₂).nil_mem =
      stackelbergTerminal a₁ (f a₁) := by
  have hnt : (stackelbergForm A₁ A₂).IsNonterminal [] :=
    ⟨(stackelbergForm A₁ A₂).nil_mem, .inl a₁, Or.inr (Or.inl ⟨a₁, rfl⟩)⟩
  rw [(stackelbergForm A₁ A₂).outcomeFrom_eq_append_act _ hnt]
  exact stackelbergProfile_outcomeFrom_single a₁ f a₁ _

/-- The Stackelberg profile `(a₁, f)` is a subgame perfect equilibrium iff `f b₁` is a best
reply to every `b₁` and `a₁` is a best choice of the leader given `f` (one deviation property,
Lemma 98.2). -/
theorem stackelbergProfile_isSubgamePerfect_iff (u : Fin 2 → A₁ → A₂ → ℝ) (a₁ : A₁)
    (f : A₁ → A₂) :
    (stackelbergGame u).IsSubgamePerfect (stackelbergProfile a₁ f) ↔
      (∀ b₁ b₂, u 1 b₁ b₂ ≤ u 1 b₁ (f b₁)) ∧ ∀ b₁, u 0 b₁ (f b₁) ≤ u 0 a₁ (f a₁) := by
  rw [(stackelbergGame u).one_deviation_property stackelbergForm_hasFiniteHorizon]
  constructor
  · intro hd
    refine ⟨fun b₁ b₂ => ?_, fun b₁ => ?_⟩
    · have hnt : (stackelbergForm A₁ A₂).IsNonterminal [.inl b₁] :=
        ⟨Or.inr (Or.inl ⟨b₁, rfl⟩), .inr b₂, Or.inr (Or.inr ⟨b₁, b₂, rfl⟩)⟩
      have d := hd [.inl b₁] hnt (.inr b₂) (Or.inr (Or.inr ⟨b₁, b₂, rfl⟩))
      change stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) at d
      simp only [List.nil_append, List.cons_append] at d
      rw [stackelbergProfile_outcomeFrom_single,
        (stackelbergForm A₁ A₂).outcomeFrom_of_isFiniteTerminal _
          (stackelbergForm_isFiniteTerminal b₁ b₂)] at d
      exact d
    · have hnt : (stackelbergForm A₁ A₂).IsNonterminal [] :=
        ⟨(stackelbergForm A₁ A₂).nil_mem, .inl a₁, Or.inr (Or.inl ⟨a₁, rfl⟩)⟩
      have d := hd [] hnt (.inl b₁) (Or.inr (Or.inl ⟨b₁, rfl⟩))
      change stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) at d
      simp only [List.nil_append] at d
      rw [stackelbergProfile_outcomeFrom_nil] at d
      rw [stackelbergProfile_outcomeFrom_single] at d
      exact d
  · rintro ⟨hf, ha⟩ h hh a hmem
    rcases stackelbergForm_isNonterminal hh with rfl | ⟨b₁, rfl⟩
    · obtain ⟨c₁, rfl⟩ := stackelbergForm_mem_nil hmem
      change stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 0 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1)
      simp only [List.nil_append]
      rw [stackelbergProfile_outcomeFrom_nil]
      rw [stackelbergProfile_outcomeFrom_single]
      exact ha c₁
    · obtain ⟨c₂, rfl⟩ := stackelbergForm_mem_single hmem
      change stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1) ≤
        stackelbergPayoff u 1 (((stackelbergForm A₁ A₂).outcomeFrom _ _ _).1)
      simp only [List.nil_append, List.cons_append]
      rw [stackelbergProfile_outcomeFrom_single,
        (stackelbergForm A₁ A₂).outcomeFrom_of_isFiniteTerminal _
          (stackelbergForm_isFiniteTerminal b₁ c₂)]
      exact hf b₁ c₂

/-- **Example 97.3 (a)** (O&R, pp. 97-98). If the follower has a best reply to every action of
the leader, every solution `(a₁*, a₂*)` of the maximisation problem is the outcome of a subgame
perfect equilibrium of the Stackelberg game ("some subgame perfect equilibria correspond to
solutions"). -/
theorem example_97_3_a (u : Fin 2 → A₁ → A₂ → ℝ)
    (hbr : ∀ b₁, ∃ b₂, ∀ b₂', u 1 b₁ b₂' ≤ u 1 b₁ b₂) {a₁ : A₁} {a₂ : A₂}
    (hsol : IsStackelbergSolution u a₁ a₂) :
    ∃ s, (stackelbergGame u).IsSubgamePerfect s ∧
      (stackelbergForm A₁ A₂).outcome s = stackelbergTerminal a₁ a₂ := by
  classical
  let f : A₁ → A₂ := fun b₁ => if b₁ = a₁ then a₂ else (hbr b₁).choose
  have hf : ∀ b₁ b₂, u 1 b₁ b₂ ≤ u 1 b₁ (f b₁) := by
    intro b₁ b₂
    by_cases hb : b₁ = a₁
    · subst hb
      simp only [f, ↓reduceIte]
      exact hsol.1 b₂
    · simp only [f, hb, ↓reduceIte]
      exact (hbr b₁).choose_spec b₂
  have hfa : f a₁ = a₂ := by simp [f]
  refine ⟨stackelbergProfile a₁ f, (stackelbergProfile_isSubgamePerfect_iff u a₁ f).mpr
    ⟨hf, fun b₁ => ?_⟩, ?_⟩
  · rw [hfa]
    exact hsol.2 b₁ (f b₁) (hf b₁)
  · change (stackelbergForm A₁ A₂).outcomeFrom _ [] _ = _
    rw [stackelbergProfile_outcomeFrom_nil, hfa]

/-- **Example 97.3 (a)**, the hypothesis is needed (ours): if the follower has no best reply to
some action of the leader, the maximisation problem may have a solution while the game has no
subgame perfect equilibrium at all. Leader `A₁ = Bool`, follower `A₂ = ℝ`, `u₂(true, ·) = 0`,
`u₂(false, a₂) = a₂`, `u₁ = 0`: `(true, 0)` solves the problem, there is no SPE. -/
theorem example_97_3_a_printed_false :
    IsStackelbergSolution (fun i (b : Bool) (x : ℝ) => if i = 0 then 0 else if b then 0 else x)
        true 0 ∧
      ¬∃ s, (stackelbergGame fun i (b : Bool) (x : ℝ) =>
        if i = 0 then 0 else if b then 0 else x).IsSubgamePerfect s := by
  refine ⟨⟨fun _ => by simp, fun _ _ _ => by simp⟩, ?_⟩
  rintro ⟨s, hs⟩
  have hd := hs.noProfitableOneDeviation
  have hnt : (stackelbergForm Bool ℝ).IsNonterminal [.inl false] :=
    ⟨Or.inr (Or.inl ⟨false, rfl⟩), .inr 0, Or.inr (Or.inr ⟨false, 0, rfl⟩)⟩
  obtain ⟨c, hc⟩ := stackelbergForm_mem_single ((stackelbergForm Bool ℝ).act_mem s _ hnt)
  have d := hd [.inl false] hnt (.inr (c + 1)) (Or.inr (Or.inr ⟨false, c + 1, rfl⟩))
  have e1 : ((stackelbergForm Bool ℝ).outcomeFrom s [.inl false] hnt.1).1 =
      Sum.inl [.inl false, .inr c] := by
    rw [(stackelbergForm Bool ℝ).outcomeFrom_eq_append_act s hnt]
    exact congrArg Subtype.val (((stackelbergForm Bool ℝ).outcomeFrom_congr s (by rw [hc]; rfl) _
      (stackelbergForm_isFiniteTerminal false c).1).trans
      ((stackelbergForm Bool ℝ).outcomeFrom_of_isFiniteTerminal s
        (stackelbergForm_isFiniteTerminal false c)))
  have e2 := congrArg Subtype.val ((stackelbergForm Bool ℝ).outcomeFrom_of_isFiniteTerminal s
    (stackelbergForm_isFiniteTerminal false (c + 1)))
  change stackelbergPayoff _ 1 (((stackelbergForm Bool ℝ).outcomeFrom _ _ _).1) ≤
    stackelbergPayoff _ 1 (((stackelbergForm Bool ℝ).outcomeFrom _ _ _).1) at d
  rw [e1] at d
  erw [e2] at d
  simp [stackelbergPayoff] at d
  norm_num at d

/-- **Exercise 98.1** (O&R, p. 98). A subgame perfect equilibrium of a Stackelberg game that does
not correspond to a solution of the maximisation problem: `A₁ = A₂ = Bool`, `u₁(a₁, a₂) = 1`
if `a₂ = true` and `0` otherwise, `u₂ = 0`. The follower always choosing `false` (and the leader
`true`) is a subgame perfect equilibrium, with outcome `(true, false)`, which is not a solution;
`(true, true)` is one. -/
theorem exercise_98_1 :
    (stackelbergGame fun i (_ : Bool) (b : Bool) =>
        if i = 0 ∧ b then (1 : ℝ) else 0).IsSubgamePerfect
        (stackelbergProfile true fun _ => false) ∧
      (stackelbergForm Bool Bool).outcome (stackelbergProfile true fun _ => false) =
        stackelbergTerminal true false ∧
      ¬IsStackelbergSolution (fun i (_ : Bool) (b : Bool) => if i = 0 ∧ b then (1 : ℝ) else 0)
        true false ∧
      IsStackelbergSolution (fun i (_ : Bool) (b : Bool) => if i = 0 ∧ b then (1 : ℝ) else 0)
        true true := by
  refine ⟨(stackelbergProfile_isSubgamePerfect_iff _ _ _).mpr ⟨fun _ _ => by simp,
    fun _ => by simp⟩, stackelbergProfile_outcomeFrom_nil _ _, fun h => ?_,
    ⟨fun _ => by simp, fun b₁ b₂ _ => by cases b₂ <;> simp⟩⟩
  have := h.2 true true fun _ => by simp
  norm_num at this

/-- **Example 97.3 (c)** (O&R, p. 98). If the action sets are compact and NONEMPTY (the book omits
nonemptiness, see `example_97_3_c_printed_false`) and the payoff functions are continuous, the
maximisation problem of the Stackelberg leader has a solution. -/
theorem example_97_3_c [TopologicalSpace A₁] [TopologicalSpace A₂] [CompactSpace A₁]
    [CompactSpace A₂] [Nonempty A₁] [Nonempty A₂] (u : Fin 2 → A₁ → A₂ → ℝ)
    (hu0 : Continuous fun p : A₁ × A₂ => u 0 p.1 p.2)
    (hu1 : Continuous fun p : A₁ × A₂ => u 1 p.1 p.2) :
    ∃ a₁ a₂, IsStackelbergSolution u a₁ a₂ := by
  let S : Set (A₁ × A₂) := {p | ∀ b, u 1 p.1 b ≤ u 1 p.1 p.2}
  have hS : IsClosed S := by
    have : S = ⋂ b, {p : A₁ × A₂ | u 1 p.1 b ≤ u 1 p.1 p.2} := by
      ext p
      simp [S]
    rw [this]
    exact isClosed_iInter fun b =>
      isClosed_le (hu1.comp (continuous_fst.prodMk continuous_const)) hu1
  obtain ⟨a₁⟩ := ‹Nonempty A₁›
  obtain ⟨a₂, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hu1.comp (continuous_const.prodMk continuous_id) : Continuous fun b : A₂ =>
      u 1 a₁ b).continuousOn
  have hne : S.Nonempty := ⟨(a₁, a₂), fun b => hmax (Set.mem_univ b)⟩
  obtain ⟨p, hp, hpmax⟩ := hS.isCompact.exists_isMaxOn hne hu0.continuousOn
  exact ⟨p.1, p.2, hp, fun b₁ b₂ hb => hpmax (show (b₁, b₂) ∈ S from hb)⟩

/-- **Example 97.3 (a), (c)**, instances of the hypotheses (the game of Exercise 98.1, with the
discrete topologies on `Bool`): the problem has a solution (by (c)), and the solution
`(true, true)` is the outcome of a subgame perfect equilibrium (by (a)). -/
theorem example_97_3_instance :
    (∃ a₁ a₂, IsStackelbergSolution
      (fun i (_ : Bool) (b : Bool) => if i = 0 ∧ b then (1 : ℝ) else 0) a₁ a₂) ∧
    ∃ s, (stackelbergGame fun i (_ : Bool) (b : Bool) =>
        if i = 0 ∧ b then (1 : ℝ) else 0).IsSubgamePerfect s ∧
      (stackelbergForm Bool Bool).outcome s = stackelbergTerminal true true :=
  ⟨example_97_3_c _ continuous_of_discreteTopology continuous_of_discreteTopology,
    example_97_3_a _ (fun _ => ⟨true, fun _ => by simp⟩) exercise_98_1.2.2.2⟩

/-- **Example 97.3 (c)**, nonemptiness is needed (ours): with an empty (compact) set of leader
actions the maximisation problem has no solution. -/
theorem example_97_3_c_printed_false :
    CompactSpace Empty ∧ CompactSpace Unit ∧
      Continuous (fun _ : Empty × Unit => (0 : ℝ)) ∧
      ¬∃ (a₁ : Empty) (a₂ : Unit), IsStackelbergSolution (fun _ _ _ => (0 : ℝ)) a₁ a₂ :=
  ⟨inferInstance, inferInstance, continuous_const, fun ⟨a₁, _⟩ => a₁.elim⟩

/-! ### Subgame perfect equilibria of Figures 96.2 and 91.1 (claims 6.2.c, 6.2.j) -/

/-- The terminal history reached in Figure 91.1 after the proposal `(2 - k, k)` under
`(proposal j, answers r)`: `((2 - k, k), r k)`. -/
theorem fig91_1_outcomeFrom_single (j : Fin 3) (r : Fin 3 → Bool) (k : Fin 3) :
    fig91_1Form.outcomeFrom (prof2 (fig91_1Proposal j) (fig91_1Response r)) [.inl k]
      (fig91_1_nonterminal_single k).1 = fig91_1Terminal k (r k) := by
  rw [fig91_1Form.outcomeFrom_eq_append_act _ (fig91_1_nonterminal_single k)]
  exact fig91_1Form.outcomeFrom_of_isFiniteTerminal _ (fig91_1_isFiniteTerminal k (r k))

/-- The profile `(proposal j, answers r)` of Figure 91.1 is a subgame perfect equilibrium iff
player 2's answer to every proposal is a best one and the proposal `j` is a best one for
player 1 given the answers (Lemma 98.2). -/
theorem fig91_1_isSubgamePerfect_iff (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal j) (fig91_1Response r)) ↔
      (∀ k b, fig91_1Pay 1 k b ≤ fig91_1Pay 1 k (r k)) ∧
        ∀ k, fig91_1Pay 0 k (r k) ≤ fig91_1Pay 0 j (r j) := by
  set s := prof2 (fig91_1Proposal j) (fig91_1Response r) with hs
  have hnil : fig91_1Form.outcomeFrom s [] fig91_1_nonterminal_nil.1 = fig91_1Terminal j (r j) := by
    rw [fig91_1Form.outcomeFrom_eq_append_act _ fig91_1_nonterminal_nil]
    exact fig91_1_outcomeFrom_single j r j
  have hterm : ∀ k b (hm : [Sum.inl k] ++ [Sum.inr b] ∈ fig91_1Form.H),
      fig91_1Form.outcomeFrom s ([Sum.inl k] ++ [Sum.inr b]) hm = fig91_1Terminal k b :=
    fun k b _ => fig91_1Form.outcomeFrom_of_isFiniteTerminal _ (fig91_1_isFiniteTerminal k b)
  rw [fig91_1Game.one_deviation_property
    (fig91_1Form.hasFiniteHorizon_of_isFinite fig91_1_isFinite)]
  constructor
  · intro hd
    refine ⟨fun k b => ?_, fun k => ?_⟩
    · have d := hd [.inl k] (fig91_1_nonterminal_single k) (.inr b)
        (fig91_1_isFiniteTerminal k b).1
      change (fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1 at d
      rw [hterm, fig91_1_outcomeFrom_single, fig91_1Payoff_terminal,
        fig91_1Payoff_terminal, Nat.cast_le] at d
      exact d
    · have d := hd [] fig91_1_nonterminal_nil (.inl k) (fig91_1_nonterminal_single k).1
      change (fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1 at d
      rw [hnil] at d
      erw [fig91_1_outcomeFrom_single] at d
      rw [fig91_1Payoff_terminal, fig91_1Payoff_terminal, Nat.cast_le] at d
      exact d
  · rintro ⟨h1, h0⟩ h hh a ha
    rcases fig91_1_isNonterminal_iff.mp hh with rfl | ⟨k, rfl⟩
    · have key : ∀ a, (∃ y ∈ fig91_1Histories, [] ++ [a] = y) → ∃ k, a = Sum.inl k := by
        decide
      obtain ⟨k, rfl⟩ := key a ha
      change (fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 0 (fig91_1Form.outcomeFrom s _ _).1
      rw [hnil]
      erw [fig91_1_outcomeFrom_single]
      rw [fig91_1Payoff_terminal, fig91_1Payoff_terminal, Nat.cast_le]
      exact h0 k
    · have key : ∀ k a, (∃ y ∈ fig91_1Histories, [Sum.inl k] ++ [a] = y) →
          ∃ b, a = Sum.inr b := by decide
      obtain ⟨b, rfl⟩ := key k a ha
      change (fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1 : ℝ) ≤
        fig91_1Payoff 1 (fig91_1Form.outcomeFrom s _ _).1
      rw [hterm, fig91_1_outcomeFrom_single, fig91_1Payoff_terminal,
        fig91_1Payoff_terminal, Nat.cast_le]
      exact h1 k b

/-- The subgame perfect equilibria of Figure 91.1, as `(j, r)`: `((2, 0), yyy)` and
`((1, 1), nyy)`. -/
theorem fig91_1_isSubgamePerfect_iff_mem (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal j) (fig91_1Response r)) ↔
      (j, r) = (0, ![true, true, true]) ∨ (j, r) = (1, ![false, true, true]) := by
  rw [fig91_1_isSubgamePerfect_iff]
  revert j r
  decide

/-- **Claim** (O&R, §6.2, p. 97). The only subgame perfect equilibrium of the game of
Figure 96.2 is `(A, R)`, and the only subgame perfect equilibria of the game of Figure 91.1 are
`((2, 0), yyy)` and `((1, 1), nyy)`. -/
theorem claim_6_2_c :
    (∀ s, fig96_2Game.IsSubgamePerfect s ↔
      s = prof2 (fig96_2Strat1 true) (fig96_2Strat2 false)) ∧
    ∀ s, fig91_1Game.IsSubgamePerfect s ↔
      s = prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true]) ∨
        s = prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true]) := by
  refine ⟨fun s => ⟨bridge_fig96_2.2.1 s, fun e => e ▸ bridge_fig96_2.1⟩, fun s => ?_⟩
  obtain ⟨j, r, rfl⟩ := fig91_1_profile_cases s
  rw [fig91_1_isSubgamePerfect_iff_mem]
  have inj : ∀ j' r', prof2 (fig91_1Proposal j) (fig91_1Response r) =
      prof2 (fig91_1Proposal j') (fig91_1Response r') ↔ (j, r) = (j', r') := by
    intro j' r'
    constructor
    · intro e
      have hj : fig91_1Proposal j = fig91_1Proposal j' := by simpa using congrFun e 0
      have hr : fig91_1Response r = fig91_1Response r' := by simpa using congrFun e 1
      rw [fig91_1Proposal_bijective.1 hj, fig91_1Response_bijective.1 hr]
    · intro e
      simp only [Prod.mk.injEq] at e
      rw [e.1, e.2]
  rw [inj, inj]

/-- **Claim** (O&R, §6.1.3, pp. 96-97; the subgame perfection half of `claim_6_1_u`). Of the nine
Nash equilibria of Figure 91.1 (Example 96.1), all except `((2, 0), yyy)` and `((1, 1), nyy)`
are ruled out by subgame perfection, and those two are subgame perfect. -/
theorem claim_6_1_u_spe :
    ∀ p ∈ fig91_1NashList,
      (fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal p.1) (fig91_1Response p.2)) ↔
        p = (0, ![true, true, true]) ∨ p = (1, ![false, true, true])) := by
  rintro ⟨j, r⟩ -
  exact fig91_1_isSubgamePerfect_iff_mem j r

/-- **Claim** (O&R, §6.2, p. 100). Kuhn's theorem makes no claim of uniqueness: the game of
Figure 91.1 has the two subgame perfect equilibria `((2, 0), yyy)` and `((1, 1), nyy)`, and
they are not equivalent for either player: player 1 strictly prefers the outcome of the first,
player 2 that of the second. -/
theorem claim_6_2_j :
    fig91_1Game.IsSubgamePerfect (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true]))
      ∧ fig91_1Game.IsSubgamePerfect
        (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true])) ∧
      Strict (fig91_1Game.strategicForm.pref 0)
        (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true]))
        (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true])) ∧
      Strict (fig91_1Game.strategicForm.pref 1)
        (prof2 (fig91_1Proposal 1) (fig91_1Response ![false, true, true]))
        (prof2 (fig91_1Proposal 0) (fig91_1Response ![true, true, true])) := by
  refine ⟨(fig91_1_isSubgamePerfect_iff_mem _ _).mpr (Or.inl rfl),
    (fig91_1_isSubgamePerfect_iff_mem _ _).mpr (Or.inr rfl), ?_, ?_⟩ <;>
  · refine ⟨(fig91_1_pref_iff _ _ _ _ _).mpr (by decide), fun h => ?_⟩
    have := (fig91_1_pref_iff _ _ _ _ _).mp h
    revert this
    decide

/-- **Claim** (O&R, §6.2, p. 100), an instance: the game of Figure 96.2 has no indifference
between distinct terminal histories, so it has a unique subgame perfect equilibrium, obtained
here directly (`claim_6_2_k`) and through the bridge (`claim_6_2_k_bridge`). -/
theorem claim_6_2_k_fig96_2 :
    (∃! s, fig96_2Game.IsSubgamePerfect s) ∧ ∃! s, fig96_2Game.IsSubgamePerfect s :=
  ⟨fig96_2Game.claim_6_2_k (fig96_2Form.isFinite_iff.mpr fig96_2_H_finite) fig96_2_no_indifference,
    fig96_2Game.claim_6_2_k_bridge (fig96_2Form.isFinite_iff.mpr fig96_2_H_finite)
      fig96_2_no_indifference⟩

/-! ### Claim 6.2.e: the length of a game and the prose form of Lemma 98.2 -/

/-- **Claim** (O&R, §6.2, p. 98). A finite horizon game has a length `ℓ(Γ)`, the length of its
longest history; and (prose form of Lemma 98.2) a profile is a subgame perfect equilibrium iff in
every subgame the first mover cannot obtain a better outcome by changing only his initial
action (`lemma_98_2`). -/
theorem claim_6_2_e [DecidableEq N] (G : ExtensiveGame N A) (hF : G.form.HasFiniteHorizon)
    (s : Profile G.form.Strategy) :
    (∃! L, G.form.IsLength L) ∧
      (G.IsSubgamePerfect s ↔
        ∀ (i : N) (h : List A) (hh : G.form.IsNonterminal h), G.form.player h = i →
          ∀ si : (G.form.subform h hh.1).Strategy i,
            (∀ g : {g : List A // (G.form.subform h hh.1).IsNonterminal g ∧
                (G.form.subform h hh.1).player g = i},
              g.1 ≠ [] → si g = G.form.restrict h hh.1 (s i) g) →
            (G.subgame h hh.1).pref i
              ((G.form.subform h hh.1).outcome (G.form.restrictProfile h hh.1 s))
              ((G.form.subform h hh.1).outcome
                (update (G.form.restrictProfile h hh.1 s) i si))) :=
  ⟨G.form.existsUnique_isLength hF, G.lemma_98_2 hF s⟩

/-- The length of the game of Figure 91.1 is `2` (an instance of `IsLength`). -/
theorem fig91_1_isLength : fig91_1Form.IsLength 2 := by
  refine ⟨⟨[.inl 0, .inr true], (fig91_1_isFiniteTerminal 0 true).1, rfl⟩, fun h hh => ?_⟩
  have key : ∀ h ∈ fig91_1Histories, h.length ≤ 2 := by decide
  exact key h (ExtensiveGameForm.mem_ofList.mp hh)

/-! ### Claim 6.2.h: chess -/

/-- **Claim** (O&R, §6.2, p. 100): chess. Abstract form: a FINITE two-player extensive game with
perfect information whose terminal histories are wins for White (`v = 1`), draws (`v = 0`) or
wins for Black (`v = -1`), White (player 1) preferring higher `v` and Black lower `v` (strictly
competitive). Then (i) it has a subgame perfect equilibrium, hence a Nash equilibrium
(Proposition 99.2); (ii) the equilibrium payoff is unique (Proposition 22.2 (b), OR1
`proposition_22_2_b_pref`, on the strategic form); (iii) either White has a strategy that
guarantees a win, or Black has one, or each player has a strategy that guarantees at least a
draw. -/
theorem claim_6_2_h (G : ExtensiveGame (Fin 2) A) (hF : G.form.IsFinite)
    (v : G.form.Terminal → ℝ) (hv0 : ∀ z z', G.pref 0 z z' ↔ v z' ≤ v z)
    (hv1 : ∀ z z', G.pref 1 z z' ↔ v z ≤ v z') (hv : ∀ z, v z = 1 ∨ v z = 0 ∨ v z = -1) :
    (∃ s, G.IsSubgamePerfect s ∧ G.IsNashEquilibrium s) ∧
      (∀ s t, G.IsNashEquilibrium s → G.IsNashEquilibrium t →
        v (G.form.outcome s) = v (G.form.outcome t)) ∧
      ((∃ x : G.form.Strategy 0, ∀ y, v (G.form.outcome (prof2 x y)) = 1) ∨
        (∃ y : G.form.Strategy 1, ∀ x, v (G.form.outcome (prof2 x y)) = -1) ∨
        ((∃ x : G.form.Strategy 0, ∀ y, 0 ≤ v (G.form.outcome (prof2 x y))) ∧
          ∃ y : G.form.Strategy 1, ∀ x, v (G.form.outcome (prof2 x y)) ≤ 0)) := by
  obtain ⟨s, hs⟩ := G.proposition_99_2 hF
  have hne := hs.isNashEquilibrium
  have hSC : G.strategicForm.IsStrictlyCompetitive := fun a b => by
    change G.pref 0 _ _ ↔ G.pref 1 _ _
    rw [hv0, hv1]
  have hrep : Represents (fun p => v (G.form.outcome p)) (G.strategicForm.pref 0) :=
    fun a b => hv0 _ _
  have huniq : ∀ s t, G.IsNashEquilibrium s → G.IsNashEquilibrium t →
      v (G.form.outcome s) = v (G.form.outcome t) := by
    intro s t hs ht
    rw [eq_prof2 s] at hs ⊢
    rw [eq_prof2 t] at ht ⊢
    have := proposition_22_2_b_pref hSC hrep hs ht 0
    exact le_antisymm ((hv0 _ _).mp this.2) ((hv0 _ _).mp this.1)
  refine ⟨⟨s, hs, hne⟩, huniq, ?_⟩
  rw [eq_prof2 s] at hne
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff] at hne
  obtain ⟨hx, hy⟩ := hne
  have hle : ∀ z, v z ≤ 1 := fun z => by rcases hv z with h | h | h <;> rw [h] <;> norm_num
  have hge : ∀ z, -1 ≤ v z := fun z => by rcases hv z with h | h | h <;> rw [h] <;> norm_num
  have hx' : ∀ x, v (G.form.outcome (prof2 x (s 1))) ≤ v (G.form.outcome (prof2 (s 0) (s 1))) :=
    fun x => (hv0 _ _).mp (hx x)
  have hy' : ∀ y, v (G.form.outcome (prof2 (s 0) (s 1))) ≤ v (G.form.outcome (prof2 (s 0) y)) :=
    fun y => (hv1 _ _).mp (hy y)
  rcases hv (G.form.outcome (prof2 (s 0) (s 1))) with h | h | h
  · exact Or.inl ⟨s 0, fun y => le_antisymm (hle _) (h ▸ hy' y)⟩
  · exact Or.inr (Or.inr ⟨⟨s 0, fun y => h ▸ hy' y⟩, ⟨s 1, fun x => h ▸ hx' x⟩⟩)
  · exact Or.inr (Or.inl ⟨s 1, fun x => le_antisymm (h ▸ hx' x) (hge _)⟩)

/-- The outcome classes of the toy "chess" instance on the form of Figure 96.2 (ours): `(A, R)`
is a win for White, `B` a draw, `(A, L)` a win for Black. -/
def toyChessValue (z : fig96_2Form.Terminal) : ℝ :=
  Sum.elim (fun k : List (Fin 4) => if k = [0, 3] then 1 else if k = [1] then 0 else -1)
    (fun _ => 0) z.1

/-- The toy "chess" game: White maximises and Black minimises `toyChessValue`. -/
abbrev toyChessGame : ExtensiveGame (Fin 2) (Fin 4) where
  form := fig96_2Form
  pref i := UtilityPref fun z => if i = 0 then toyChessValue z else -toyChessValue z
  isPreference _ := (claim_1_4_b _).1

/-- **Claim** (O&R, §6.2, p. 100), an instance of the hypotheses of `claim_6_2_h`. -/
theorem claim_6_2_h_instance :
    toyChessGame.form.IsFinite ∧ (∀ z z', toyChessGame.pref 0 z z' ↔
      toyChessValue z' ≤ toyChessValue z) ∧
      (∀ z z', toyChessGame.pref 1 z z' ↔ toyChessValue z ≤ toyChessValue z') ∧
      ∀ z, toyChessValue z = 1 ∨ toyChessValue z = 0 ∨ toyChessValue z = -1 := by
  refine ⟨fig96_2Form.isFinite_iff.mpr fig96_2_H_finite, fun _ _ => Iff.rfl,
    fun z z' => ?_, fun z => ?_⟩
  · change -toyChessValue z' ≤ -toyChessValue z ↔ _
    exact neg_le_neg_iff
  · rcases fig96_2_terminal_cases z with h | h | h <;> simp [toyChessValue, h]

end OR.PerfectInformation
