/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.ExtensiveGame

/-!
# Strategic forms, reduced strategies and the examples of §6.1 (O&R, pp. 91-97)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.1 "Extensive Games with
Perfect Information": Example 91.1 (Figure 91.1), the strategies of Figures 91.1 and 93.1, the
reduced strategies and the outcome-equivalence claims of §6.1.3, Definition 95.1 (equivalent
strategies, reduced strategic form), Figure 96.1, Example 95.2 (Figure 96.2), Example 96.1 and
Exercise 94.2.

## Contents

* **Tools for concrete games.** `ExtensiveGameForm.ofList` builds a game form from an explicit
  list of histories (membership `∃ y ∈ L, h = y`, decidable with decidable equality of actions);
  `ofChoice` builds a strategy from a choice function; `outcome_eq_of_playFrom` and
  `outcome_eq_of_isOutcome` compute outcomes; `exists_first_divergence` locates the first
  history at which two plays differ.
* **Reduced strategies** (§6.1.3, p. 94). `IsConsistent σ h` (every action of `i` in `h` is
  the one `σ` prescribes), `IsReducedStrategy` (the book's conditions (i), (ii), with partial
  functions `List A → Option A`), `ReducedStrategy`, the reduction `reduce σ`. The outcome of a
  profile depends only on its reduced strategies (`outcome_eq_of_reduce_eq`); `claim_6_1_m`,
  `claim_6_1_n` and, with the reduced-strategy game `ExtensiveGame.reducedStrategyGame`, the
  Nash-equilibrium correspondence `claim_6_1_o`.
* **Definition 95.1** for any OR1 strategic game: `IsEquivalentStrategy` (an equivalence
  relation), `IsRepresentativeSet`, `reducedForm` (`definition_95_1` for extensive games),
  `exists_isRepresentativeSet`, `IsIsomorphic`; `claim_6_1_r` (independence of the choice of
  representatives up to isomorphism, finitely many players) and
  `claim_6_1_r_infinite_players` (it fails for strategic games with infinitely many players).
* **Figure 91.1** (`fig91_1Form`, `fig91_1Game`, players `0, 1` for the book's 1, 2, proposal
  `Sum.inl j` = `(2 - j, j)`, `Sum.inr true` = `y`): `example_91_1`, `claim_6_1_f` (the
  printed preference relations determine the preferences and the figure's payoffs represent
  them), `claim_6_1_h` (3 and 8 strategies), `example_96_1` (the nine Nash equilibria),
  `example_96_1_divisions`, `claim_6_1_u`.
* **Figure 93.1** (`fig93_1Form`, `fig93_1Game r hr` for arbitrary preferences `r` over the
  outcomes `a, b, c, d`): `claim_6_1_i` (four strategies), `figure_96_1` (the strategic form),
  `claim_6_1_p` (three reduced strategies), `claim_6_1_q`, `claim_6_1_s` (the reduced strategic
  form of Figure 96.1 and its variant when `a ∼ b`), `claim_6_1_s_instances`.
* **Figure 96.2** (`fig96_2Form`, `fig96_2Game`): `example_95_2` (exactly two Nash equilibria)
  and `claim_6_1_t`.
* **Exercise 94.2**: `exercise_94_2_1` (only if, any extensive game), `exercise_94_2_2` (if,
  via the three-terminal game `ex94_2Form`), `exercise_94_2` (the equivalence).

## Departures

* "`G` is the strategic form of an extensive game" (Exercise 94.2) is read up to renaming of
  the actions (`IsIsomorphic`), as the book itself allows on p. 95.
* `claim_6_1_r` assumes finitely many players; `claim_6_1_r_infinite_players` shows that the
  statement fails for strategic games with infinitely many players.
* `claim_6_1_q`: the book's "`a = b`" is read as "every player is indifferent between `a` and
  `b`"; `claim_6_1_s` states the genericity the reduced form of Figure 96.1 presupposes.
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

/-! ### Tools for concrete games -/

namespace ExtensiveGameForm

/-- The game form whose finite histories are the members of an explicit list `L` closed under
initial segments (all the games of §6.1 are of this kind). -/
abbrev ofList (L : List (List A)) (hnil : ∃ y ∈ L, [] = y)
    (hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y) (P : List A → N) :
    ExtensiveGameForm N A where
  H := {h | ∃ y ∈ L, h = y}
  nil_mem := hnil
  mem_of_append_mem h h' hm := by
    obtain ⟨y, hy, e⟩ := hm
    rw [← e] at hy
    exact hL _ hy h ((List.mem_inits _ _).mpr (List.prefix_append h h'))
  player := P

/-- The histories of `ofList L` are the members of `L` (membership is stated as `∃ y ∈ L, h = y`
so that it is decidable with only decidable equality of actions). -/
theorem mem_ofList {L : List (List A)} {hnil : ∃ y ∈ L, [] = y}
    {hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y} {P : List A → N} {h : List A} :
    h ∈ (ofList L hnil hL P).H ↔ h ∈ L :=
  ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hh => ⟨h, hh, rfl⟩⟩

/-- A game form given by a list of histories is finite. -/
theorem ofList_isFinite (L : List (List A)) (hnil : ∃ y ∈ L, [] = y)
    (hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y) (P : List A → N) :
    (ofList L hnil hL P).IsFinite :=
  (ofList L hnil hL P).isFinite_iff.mpr (L.finite_toSet.subset fun _ hh => mem_ofList.mp hh)

variable (F : ExtensiveGameForm N A)

/-- The strategy of player `i` that chooses `c h` after each nonterminal history `h` of `i`. -/
def ofChoice {i : N} (c : List A → A)
    (hc : ∀ h, F.IsNonterminal h → F.player h = i → h ++ [c h] ∈ F.H) : F.Strategy i :=
  fun g => ⟨c g.1, hc g.1 g.2.1 g.2.2⟩

/-- Two strategies are equal if they prescribe the same action at every history. -/
theorem strategy_ext {i : N} {σ σ' : F.Strategy i}
    (h : ∀ (k : List A) (hk : F.IsNonterminal k) (hp : F.player k = i),
      (σ ⟨k, hk, hp⟩).1 = (σ' ⟨k, hk, hp⟩).1) : σ = σ' :=
  funext fun g => Subtype.ext (h g.1 g.2.1 g.2.2)

/-- The terminal history reached from a finite terminal history is that history. -/
theorem outcomeFrom_of_isFiniteTerminal (s : Profile F.Strategy) {h : List A}
    (ht : F.IsFiniteTerminal h) : F.outcomeFrom s h ht.1 = ⟨Sum.inl h, ht⟩ := by
  rw [outcomeFrom_eq_iff]
  intro n
  have hn : ¬F.IsNonterminal (F.playFrom s h 0) := fun hnt => ht.2 _ hnt.2.choose_spec
  change F.playFrom s h n <+: h
  rw [F.playFrom_stable s h hn (Nat.zero_le n)]
  exact List.prefix_refl h

/-- If play under `s` reaches the finite terminal history `h`, then `O(s) = h`. -/
theorem outcome_eq_of_playFrom (s : Profile F.Strategy) {n : ℕ} {h : List A}
    (hp : F.playFrom s [] n = h) (ht : F.IsFiniteTerminal h) :
    F.outcome s = ⟨Sum.inl h, ht⟩ := by
  rw [← F.outcomeFrom_of_isFiniteTerminal s ht]
  change F.outcomeFrom s [] F.nil_mem = _
  rw [← F.outcomeFrom_playFrom s F.nil_mem n]
  exact F.outcomeFrom_congr s hp _ _

/-- `O(s) = h` for a finite terminal history `h` satisfying the printed condition of
Definition 93.1. -/
theorem outcome_eq_of_isOutcome (s : Profile F.Strategy) {k : List A}
    (hk : F.IsFiniteTerminal k) (ho : F.IsOutcome s (Sum.inl k)) :
    F.outcome s = ⟨Sum.inl k, hk⟩ :=
  ((F.definition_93_1_outcome s (⟨Sum.inl k, hk⟩ : F.Terminal)).mp ho).symm

/-- If two profiles have different outcomes, their plays agree up to a nonterminal history
after which they take different actions. -/
theorem exists_first_divergence {s t : Profile F.Strategy} (hst : F.outcome s ≠ F.outcome t) :
    ∃ m, (∀ k ≤ m, F.playFrom s [] k = F.playFrom t [] k) ∧
      F.IsNonterminal (F.playFrom s [] m) ∧
        F.step s (F.playFrom s [] m) ≠ F.step t (F.playFrom s [] m) := by
  classical
  have hex : ∃ n, F.playFrom s [] n ≠ F.playFrom t [] n := by
    by_contra hc
    exact hst (F.outcomeFrom_eq_of_playFrom_eq F.nil_mem fun n => not_not.mp
      fun hn => hc ⟨n, hn⟩)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex (by rw [h0]; rfl)
  have hle : ∀ k ≤ m, F.playFrom s [] k = F.playFrom t [] k :=
    fun k hk => not_not.mp (Nat.find_min hex (by omega))
  have hn := Nat.find_spec hex
  rw [hm, F.playFrom_succ, F.playFrom_succ, ← hle m le_rfl] at hn
  refine ⟨m, hle, ?_, hn⟩
  by_contra hc
  exact hn (by rw [F.step_of_not_isNonterminal s hc, F.step_of_not_isNonterminal t hc])

/-! ### Reduced strategies (§6.1.3, p. 94) -/

/-- The history `h` is *consistent* with the strategy `σ` of player `i` (O&R, §6.1.3, p. 94):
whenever `(p, a)` is an initial segment of `h` and `i` moves after `p`, `σ(p) = a`. -/
def IsConsistent {i : N} (σ : F.Strategy i) (h : List A) : Prop :=
  ∀ (p : List A) (a : A), p ++ [a] <+: h →
    ∀ (hp : F.IsNonterminal p) (hi : F.player p = i), (σ ⟨p, hp, hi⟩).1 = a

variable {F}

theorem IsConsistent.of_prefix {i : N} {σ : F.Strategy i} {h h' : List A} (hh : h' <+: h)
    (hc : F.IsConsistent σ h) : F.IsConsistent σ h' :=
  fun p a hp => hc p a (hp.trans hh)

theorem isConsistent_nil {i : N} (σ : F.Strategy i) : F.IsConsistent σ [] := by
  intro p a hp
  have := hp.length_le
  simp at this

theorem isConsistent_append_singleton {i : N} (σ : F.Strategy i) (h : List A) (b : A) :
    F.IsConsistent σ (h ++ [b]) ↔
      F.IsConsistent σ h ∧ ∀ (hp : F.IsNonterminal h) (hi : F.player h = i),
        (σ ⟨h, hp, hi⟩).1 = b := by
  constructor
  · intro hc
    exact ⟨hc.of_prefix (List.prefix_append h [b]),
      fun hp hi => hc h b (List.prefix_refl _) hp hi⟩
  · rintro ⟨hc, hb⟩ p a hpa hp hi
    rcases List.prefix_concat_iff.mp hpa with e | e
    · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
      cases e2
      exact hb hp hi
    · exact hc p a e hp hi

variable (F)

/-- A *reduced strategy* of player `i` (O&R, §6.1.3, p. 94): a partial function `f` (`f h =
none` off its domain) such that (i) every history `h` in the domain is a nonterminal history
of `i` and `f(h) ∈ A(h)`, and (ii) a nonterminal history `h` of `i` is in the domain iff all
of `i`'s actions in `h` are those dictated by `f` (for every initial segment `(p, a)` of `h`
with `P(p) = i`, `f(p) = a`). -/
def IsReducedStrategy (i : N) (f : List A → Option A) : Prop :=
  (∀ h a, f h = some a → F.IsNonterminal h ∧ F.player h = i ∧ a ∈ F.actionSet h) ∧
    ∀ h, F.IsNonterminal h → F.player h = i →
      (f h ≠ none ↔ ∀ p a, p ++ [a] <+: h → F.player p = i → f p = some a)

/-- The reduced strategies of player `i`. -/
abbrev ReducedStrategy (i : N) : Type _ := {f : List A → Option A // F.IsReducedStrategy i f}

open Classical in
/-- The function of the reduced strategy induced by `σ`: `σ` restricted to the nonterminal
histories of `i` consistent with `σ`. -/
noncomputable def reduceFn {i : N} (σ : F.Strategy i) (h : List A) : Option A :=
  if hh : F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h then
    some (σ ⟨h, hh.1, hh.2.1⟩).1 else none

theorem reduceFn_eq_some {i : N} (σ : F.Strategy i) {h : List A} {a : A} :
    F.reduceFn σ h = some a ↔ ∃ (hh : F.IsNonterminal h) (hi : F.player h = i),
      F.IsConsistent σ h ∧ (σ ⟨h, hh, hi⟩).1 = a := by
  unfold reduceFn
  split_ifs with hh
  · rw [Option.some.injEq]
    exact ⟨fun e => ⟨hh.1, hh.2.1, hh.2.2, e⟩, fun ⟨_, _, _, e⟩ => e⟩
  · refine ⟨fun e => (by simp at e), ?_⟩
    rintro ⟨h1, h2, h3, -⟩
    exact absurd ⟨h1, h2, h3⟩ hh

theorem reduceFn_ne_none {i : N} (σ : F.Strategy i) {h : List A} :
    F.reduceFn σ h ≠ none ↔ F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h := by
  rw [Option.ne_none_iff_exists']
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2, h3, -⟩ := (F.reduceFn_eq_some σ).mp ha
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, (F.reduceFn_eq_some σ).mpr ⟨h1, h2, h3, rfl⟩⟩

theorem isReducedStrategy_reduceFn {i : N} (σ : F.Strategy i) :
    F.IsReducedStrategy i (F.reduceFn σ) := by
  refine ⟨fun h a ha => ?_, fun h hh hi => ?_⟩
  · obtain ⟨h1, h2, -, rfl⟩ := (F.reduceFn_eq_some σ).mp ha
    exact ⟨h1, h2, (σ ⟨h, h1, h2⟩).2⟩
  · rw [F.reduceFn_ne_none σ]
    constructor
    · rintro ⟨-, -, hc⟩ p a hpa hpi
      have hpH : p ++ [a] ∈ F.H := F.mem_of_prefix_mem hpa hh.1
      have hpn : F.IsNonterminal p := ⟨F.mem_of_append_mem p [a] hpH, a, hpH⟩
      exact (F.reduceFn_eq_some σ).mpr ⟨hpn, hpi,
        hc.of_prefix ((List.prefix_append p [a]).trans hpa), hc p a hpa hpn hpi⟩
    · intro hall
      refine ⟨hh, hi, fun p a hpa hp hpi => ?_⟩
      obtain ⟨_, _, _, e⟩ := (F.reduceFn_eq_some σ).mp (hall p a hpa hpi)
      exact e

/-- The reduced strategy induced by the strategy `σ`. -/
noncomputable def reduce {i : N} (σ : F.Strategy i) : F.ReducedStrategy i :=
  ⟨F.reduceFn σ, F.isReducedStrategy_reduceFn σ⟩

/-- Two strategies induce the same reduced strategy iff they agree at every history of their
player that is consistent with the first. -/
theorem reduce_eq_reduce_iff {i : N} (σ σ' : F.Strategy i) :
    F.reduce σ = F.reduce σ' ↔
      ∀ (h : List A) (hh : F.IsNonterminal h) (hi : F.player h = i), F.IsConsistent σ h →
        (σ ⟨h, hh, hi⟩).1 = (σ' ⟨h, hh, hi⟩).1 := by
  constructor
  · intro e h hh hi hc
    have h1 : F.reduceFn σ h = some (σ ⟨h, hh, hi⟩).1 :=
      (F.reduceFn_eq_some σ).mpr ⟨hh, hi, hc, rfl⟩
    have h2 : F.reduceFn σ' h = some (σ ⟨h, hh, hi⟩).1 := by
      rw [← h1]
      exact (congrArg (fun ρ : F.ReducedStrategy i => ρ.1 h) e).symm
    obtain ⟨_, _, _, e'⟩ := (F.reduceFn_eq_some σ').mp h2
    exact e'.symm
  · intro hag
    have hcons : ∀ h, F.IsConsistent σ' h → F.IsConsistent σ h := by
      intro h
      induction h using List.reverseRecOn with
      | nil => exact fun _ => isConsistent_nil σ
      | append_singleton h b ih =>
        intro hc
        rw [isConsistent_append_singleton] at hc ⊢
        refine ⟨ih hc.1, fun hp hi => ?_⟩
        rw [hag h hp hi (ih hc.1)]
        exact hc.2 hp hi
    have hcons' : ∀ h, F.IsConsistent σ h → F.IsConsistent σ' h := by
      intro h hc p a hpa hp hi
      rw [← hag p hp hi (hc.of_prefix ((List.prefix_append p [a]).trans hpa))]
      exact hc p a hpa hp hi
    apply Subtype.ext
    funext h
    change F.reduceFn σ h = F.reduceFn σ' h
    by_cases hh : F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h
    · rw [(F.reduceFn_eq_some σ).mpr ⟨hh.1, hh.2.1, hh.2.2, rfl⟩, eq_comm,
        F.reduceFn_eq_some σ']
      exact ⟨hh.1, hh.2.1, hcons' h hh.2.2, (hag h hh.1 hh.2.1 hh.2.2).symm⟩
    · have h1 : F.reduceFn σ h = none := by
        by_contra hc
        exact hh ((F.reduceFn_ne_none σ).mp hc)
      have h2 : F.reduceFn σ' h = none := by
        by_contra hc
        obtain ⟨h1, h2, h3⟩ := (F.reduceFn_ne_none σ').mp hc
        exact hh ⟨h1, h2, hcons h h3⟩
      rw [h1, h2]

/-- The outcome of a profile depends only on the reduced strategies it induces: along the play
of `s` every player's moves follow his strategy, so the histories reached are consistent with
every strategy of `s`. -/
theorem outcome_eq_of_reduce_eq {s t : Profile F.Strategy}
    (hst : ∀ j, F.reduce (s j) = F.reduce (t j)) : F.outcome s = F.outcome t := by
  have key : ∀ n, F.playFrom s [] n = F.playFrom t [] n ∧
      ∀ j, F.IsConsistent (s j) (F.playFrom s [] n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, fun j => isConsistent_nil (s j)⟩
    | succ n ih =>
      obtain ⟨he, hc⟩ := ih
      rw [F.playFrom_succ, F.playFrom_succ, ← he]
      by_cases hq : F.IsNonterminal (F.playFrom s [] n)
      · rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal t hq]
        have hact : F.act s _ hq = F.act t _ hq :=
          (F.reduce_eq_reduce_iff _ _).mp (hst (F.player (F.playFrom s [] n))) _ hq rfl
            (hc _)
        refine ⟨by rw [hact], fun j => ?_⟩
        rw [isConsistent_append_singleton]
        refine ⟨hc j, fun hp hi => ?_⟩
        subst hi
        rfl
      · rw [F.step_of_not_isNonterminal s hq, F.step_of_not_isNonterminal t hq]
        exact ⟨rfl, hc⟩
  exact F.outcomeFrom_eq_of_playFrom_eq F.nil_mem fun n => (key n).1

/-- **Claim** (O&R, §6.1.3, p. 94). The outcome `O(s)` is not affected by the actions that the
strategy of player `i` prescribes after histories inconsistent with it: if `σ` and `σ'` agree
at every history of `i` consistent with `σ`, then `O(s₋ᵢ, σ) = O(s₋ᵢ, σ')` for every `s`. -/
theorem claim_6_1_m [DecidableEq N] {i : N} (σ σ' : F.Strategy i)
    (h : ∀ (k : List A) (hk : F.IsNonterminal k) (hi : F.player k = i), F.IsConsistent σ k →
      (σ ⟨k, hk, hi⟩).1 = (σ' ⟨k, hk, hi⟩).1) (s : Profile F.Strategy) :
    F.outcome (update s i σ) = F.outcome (update s i σ') := by
  apply F.outcome_eq_of_reduce_eq
  intro j
  by_cases hj : j = i
  · subst hj
    rw [update_self, update_self]
    exact (F.reduce_eq_reduce_iff σ σ').mpr h
  · rw [update_of_ne hj, update_of_ne hj]

/-- A reduced strategy takes the value of any strategy agreeing with it on its domain at every
history of `i` consistent with that strategy. -/
theorem reducedStrategy_eq_some {i : N} (ρ : F.ReducedStrategy i) (σ : F.Strategy i)
    (hag : ∀ h a, ρ.1 h = some a → ∀ hh hi, (σ ⟨h, hh, hi⟩).1 = a) :
    ∀ (h : List A) (hh : F.IsNonterminal h) (hi : F.player h = i), F.IsConsistent σ h →
      ρ.1 h = some (σ ⟨h, hh, hi⟩).1 := by
  have key : ∀ n (h : List A), h.length ≤ n → ∀ (hh : F.IsNonterminal h)
      (hi : F.player h = i), F.IsConsistent σ h → ρ.1 h = some (σ ⟨h, hh, hi⟩).1 := by
    intro n
    induction n with
    | zero =>
      intro h hl hh hi _
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((ρ.2.2 h hh hi).mpr
        fun p a hpa => absurd (hpa.length_le.trans hl) (by simp))
      rw [ha, hag h a ha hh hi]
    | succ n ih =>
      intro h hl hh hi hc
      have hdom : ρ.1 h ≠ none := (ρ.2.2 h hh hi).mpr fun p a hpa hpi => by
        have hpH : p ++ [a] ∈ F.H := F.mem_of_prefix_mem hpa hh.1
        have hpn : F.IsNonterminal p := ⟨F.mem_of_append_mem p [a] hpH, a, hpH⟩
        have hl' : p.length ≤ n := by
          have := hpa.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        rw [ih p hl' hpn hpi (hc.of_prefix ((List.prefix_append p [a]).trans hpa)),
          hc p a hpa hpn hpi]
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hdom
      rw [ha, hag h a ha hh hi]
  exact fun h => key h.length h le_rfl

/-- **Claim** (O&R, §6.1.3, p. 94). Each reduced strategy `ρ` of player `i` corresponds to the
set of strategies agreeing with it on its domain: these are exactly the strategies whose
reduction is `ρ`; the set is nonempty; and its members are outcome-equivalent (they give the
same outcome against every profile of the other players). -/
theorem claim_6_1_n [DecidableEq N] {i : N} (ρ : F.ReducedStrategy i) :
    (∀ σ : F.Strategy i, F.reduce σ = ρ ↔
      ∀ h a, ρ.1 h = some a → ∀ hh hi, (σ ⟨h, hh, hi⟩).1 = a) ∧
    (∃ σ : F.Strategy i, F.reduce σ = ρ) ∧
    ∀ σ σ' : F.Strategy i, F.reduce σ = ρ → F.reduce σ' = ρ →
      ∀ s : Profile F.Strategy, F.outcome (update s i σ) = F.outcome (update s i σ') := by
  have hchar : ∀ σ : F.Strategy i, F.reduce σ = ρ ↔
      ∀ h a, ρ.1 h = some a → ∀ hh hi, (σ ⟨h, hh, hi⟩).1 = a := by
    intro σ
    constructor
    · rintro rfl h a ha hh hi
      obtain ⟨_, _, _, e⟩ := (F.reduceFn_eq_some σ).mp ha
      exact e
    · intro hag
      apply Subtype.ext
      funext h
      change F.reduceFn σ h = ρ.1 h
      by_cases hh : F.IsNonterminal h ∧ F.player h = i ∧ F.IsConsistent σ h
      · rw [(F.reduceFn_eq_some σ).mpr ⟨hh.1, hh.2.1, hh.2.2, rfl⟩,
          F.reducedStrategy_eq_some ρ σ hag h hh.1 hh.2.1 hh.2.2]
      · have h1 : F.reduceFn σ h = none := by
          by_contra hc
          exact hh ((F.reduceFn_ne_none σ).mp hc)
        rw [h1, eq_comm]
        by_contra hc
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hc
        obtain ⟨h2, h3, -⟩ := ρ.2.1 h a ha
        refine hh ⟨h2, h3, fun p b hpb hp hpi => ?_⟩
        exact hag p b ((ρ.2.2 h h2 h3).mp hc p b hpb hpi) hp hpi
  refine ⟨hchar, ?_, fun σ σ' hσ hσ' s => ?_⟩
  · classical
    let σ : F.Strategy i := fun g =>
      ⟨(ρ.1 g.1).getD (Classical.choose g.2.1.2), by
        rcases hρ : ρ.1 g.1 with _ | a
        · exact Classical.choose_spec g.2.1.2
        · exact (ρ.2.1 g.1 a hρ).2.2⟩
    refine ⟨σ, (hchar σ).mpr fun h a ha hh hi => ?_⟩
    change (ρ.1 h).getD _ = a
    rw [ha]
    rfl
  · apply F.outcome_eq_of_reduce_eq
    intro j
    by_cases hj : j = i
    · subst hj
      rw [update_self, update_self, hσ, hσ']
    · rw [update_of_ne hj, update_of_ne hj]

theorem exists_reduce_eq {i : N} (ρ : F.ReducedStrategy i) : ∃ σ : F.Strategy i, F.reduce σ = ρ :=
  by classical exact (F.claim_6_1_n ρ).2.1

/-- A strategy whose reduction is the reduced strategy `ρ`. -/
noncomputable def liftReduced {i : N} (ρ : F.ReducedStrategy i) : F.Strategy i :=
  Classical.choose (F.exists_reduce_eq ρ)

@[simp] theorem reduce_liftReduced {i : N} (ρ : F.ReducedStrategy i) :
    F.reduce (F.liftReduced ρ) = ρ :=
  Classical.choose_spec (F.exists_reduce_eq ρ)

end ExtensiveGameForm

namespace ExtensiveGame

/-- The strategic game in which the actions of each player are his reduced strategies (O&R,
§6.1.3, p. 94): a profile of reduced strategies is ranked by the outcome of any profile of
strategies inducing it (well defined by `outcome_eq_of_reduce_eq`). -/
noncomputable def reducedStrategyGame (G : ExtensiveGame N A) :
    StrategicGame N G.form.ReducedStrategy where
  pref i ρ ρ' := G.pref i (G.form.outcome fun j => G.form.liftReduced (ρ j))
    (G.form.outcome fun j => G.form.liftReduced (ρ' j))
  isPreference i := (claim_2_1_b (fun ρ : Profile G.form.ReducedStrategy =>
    G.form.outcome fun j => G.form.liftReduced (ρ j)) (G.isPreference i)).1

/-- The ranking of a profile of reduced strategies is that of any profile inducing it. -/
theorem outcome_liftReduced (G : ExtensiveGame N A) (s : Profile G.form.Strategy) :
    (G.form.outcome fun j => G.form.liftReduced (G.form.reduce (s j))) = G.form.outcome s :=
  G.form.outcome_eq_of_reduce_eq fun _ => G.form.reduce_liftReduced _

open Classical in
/-- **Claim** (O&R, §6.1.3, p. 94). The Nash equilibria of an extensive game correspond to the
Nash equilibria of the strategic game whose actions are reduced strategies: `s` is a Nash
equilibrium iff its profile of reduced strategies is one, and every Nash equilibrium of the
reduced-strategy game is the reduction of a Nash equilibrium. -/
theorem claim_6_1_o (G : ExtensiveGame N A) :
    (∀ s : Profile G.form.Strategy, G.IsNashEquilibrium s ↔
      G.reducedStrategyGame.IsNashEquilibrium fun j => G.form.reduce (s j)) ∧
    ∀ ρ : Profile G.form.ReducedStrategy, G.reducedStrategyGame.IsNashEquilibrium ρ →
      ∃ s : Profile G.form.Strategy, G.IsNashEquilibrium s ∧
        (fun j => G.form.reduce (s j)) = ρ := by
  have hiff : ∀ s : Profile G.form.Strategy, G.IsNashEquilibrium s ↔
      G.reducedStrategyGame.IsNashEquilibrium fun j => G.form.reduce (s j) := by
    intro s
    constructor
    · intro hs i ρ' hρ'
      let t : Profile G.form.Strategy := update s i (G.form.liftReduced (ρ' i))
      have ht : others t i = others s i := others_update s i _
      have hout : G.form.outcome t = G.form.outcome fun j => G.form.liftReduced (ρ' j) := by
        apply G.form.outcome_eq_of_reduce_eq
        intro j
        rw [G.form.reduce_liftReduced]
        by_cases hj : j = i
        · subst hj
          simp only [t, update_self, G.form.reduce_liftReduced]
        · simp only [t, update_of_ne hj]
          exact (congrFun hρ' ⟨j, hj⟩).symm
      change G.pref i _ _
      rw [G.outcome_liftReduced s, ← hout]
      exact hs i t ht
    · intro hs i t ht
      have h1 := hs i (fun j => G.form.reduce (t j)) (by
        funext j
        have htj := congrFun ht j
        simp only [others_apply] at htj ⊢
        rw [htj])
      change G.pref i _ _ at h1
      rwa [G.outcome_liftReduced s, G.outcome_liftReduced t] at h1
  refine ⟨hiff, fun ρ hρ => ⟨fun j => G.form.liftReduced (ρ j), ?_, ?_⟩⟩
  · rw [hiff]
    convert hρ using 1
    funext j
    exact G.form.reduce_liftReduced (ρ j)
  · funext j
    exact G.form.reduce_liftReduced (ρ j)

end ExtensiveGame

/-! ### Payoff representations -/

theorem strict_utilityPref_iff {X : Type*} (u : X → ℝ) (x y : X) :
    Strict (UtilityPref u) x y ↔ u y < u x := by
  simp only [Strict, UtilityPref, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem indifferent_utilityPref_iff {X : Type*} (u : X → ℝ) (x y : X) :
    Indifferent (UtilityPref u) x y ↔ u x = u y := by
  simp only [Indifferent, UtilityPref]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-! ### Definition 95.1: equivalent strategies and the reduced strategic form -/

variable {ι : Type*} {S S' : ι → Type*}

/-- **Definition 95.1** (O&R, p. 95). The strategies `x` and `y` of player `i` in a strategic
game are *equivalent* if for every `s₋ᵢ` and every player `j`, `(s₋ᵢ, x) ∼ⱼ (s₋ᵢ, y)` (stated
with profiles `a`, `b` that agree except at `i`). -/
def IsEquivalentStrategy (G : StrategicGame ι S) (i : ι) (x y : S i) : Prop :=
  ∀ a b : Profile S, others a i = others b i → a i = x → b i = y →
    ∀ j, Indifferent (G.pref j) a b

/-- Equivalence of strategies (Definition 95.1) is an equivalence relation. -/
theorem isEquivalentStrategy_equivalence (G : StrategicGame ι S) (i : ι) :
    Equivalence (IsEquivalentStrategy G i) := by
  constructor
  · intro x a b hab ha hb j
    have : a = b := eq_of_others_eq_of_apply_eq hab (ha.trans hb.symm)
    subst this
    exact ⟨(G.isPreference j).refl a, (G.isPreference j).refl a⟩
  · intro x y hxy a b hab ha hb j
    have h := hxy b a hab.symm hb ha j
    exact ⟨h.2, h.1⟩
  · intro x y z hxy hyz a c hac ha hc j
    classical
    have h1 := hxy a (update a i y) (others_update a i y).symm ha (update_self i y a) j
    have h2 := hyz (update a i y) c ((others_update a i y).trans hac) (update_self i y a) hc j
    exact ⟨(G.isPreference j).trans _ _ _ h1.1 h2.1, (G.isPreference j).trans _ _ _ h2.2 h1.2⟩

/-- **Definition 95.1** (O&R, p. 95). The sets `T i ⊆ Sᵢ` contain exactly one member of each
set of equivalent strategies of player `i`. -/
def IsRepresentativeSet (G : StrategicGame ι S) (T : ∀ i, Set (S i)) : Prop :=
  ∀ i (x : S i), ∃! y, y ∈ T i ∧ IsEquivalentStrategy G i x y

/-- **Definition 95.1** (O&R, p. 95). The *reduced strategic form* determined by the sets `T`
of representatives: the strategic game with action sets `T i` and the preferences of `G`
restricted to `×ⱼ Tⱼ`. -/
def reducedForm (G : StrategicGame ι S) (T : ∀ i, Set (S i)) :
    StrategicGame ι fun i => ↥(T i) where
  pref i a b := G.pref i (fun j => (a j).1) (fun j => (b j).1)
  isPreference i := (claim_2_1_b (fun (a : Profile fun i => ↥(T i)) (j : ι) => (a j).1)
    (G.isPreference i)).1

/-- **Definition 95.1** (O&R, p. 95), for an extensive game: in the reduced strategic form of
`G`, built from representatives `T` for the equivalence of strategies in the strategic form,
`a ≿''ᵢ b` iff `O(a) ≿ᵢ O(b)`. -/
theorem definition_95_1 (G : ExtensiveGame N A) (T : ∀ i, Set (G.form.Strategy i)) (i : N)
    (a b : Profile fun i => ↥(T i)) :
    (reducedForm G.strategicForm T).pref i a b ↔
      G.pref i (G.form.outcome fun j => (a j).1) (G.form.outcome fun j => (b j).1) :=
  Iff.rfl

/-- Every strategic game has a reduced strategic form: representatives exist (choice). -/
theorem exists_isRepresentativeSet (G : StrategicGame ι S) : ∃ T, IsRepresentativeSet G T := by
  let st : ∀ i, Setoid (S i) := fun i =>
    ⟨IsEquivalentStrategy G i, isEquivalentStrategy_equivalence G i⟩
  refine ⟨fun i => Set.range fun q : Quotient (st i) => q.out, fun i x =>
    ⟨(Quotient.mk'' x : Quotient (st i)).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · exact (isEquivalentStrategy_equivalence G i).symm (Quotient.mk_out' (s₁ := st i) x)
  · rintro y ⟨⟨q, rfl⟩, hy⟩
    have hq : q = Quotient.mk'' x := by
      rw [← Quotient.out_eq' q]
      exact Quotient.sound ((isEquivalentStrategy_equivalence G i).symm hy)
    rw [hq]

/-- Representatives: every strategy is equivalent to a member of `T i`, and distinct members
of `T i` are not equivalent. -/
theorem isRepresentativeSet_of (G : StrategicGame ι S) (T : ∀ i, Set (S i))
    (hex : ∀ i (x : S i), ∃ y ∈ T i, IsEquivalentStrategy G i x y)
    (huniq : ∀ i (y y' : S i), y ∈ T i → y' ∈ T i → IsEquivalentStrategy G i y y' → y = y') :
    IsRepresentativeSet G T := fun i x => by
  have E := isEquivalentStrategy_equivalence G i
  obtain ⟨y, hy, hxy⟩ := hex i x
  exact ⟨y, ⟨hy, hxy⟩, fun y' hy' => huniq i y' y hy'.1 hy (E.trans (E.symm hy'.2) hxy)⟩

/-- Two strategic games with the same players are *isomorphic* if bijections between the action
sets carry the preferences of one onto those of the other (O&R, p. 95: "the names of the
actions do not matter"). -/
def IsIsomorphic (G : StrategicGame ι S) (G' : StrategicGame ι S') : Prop :=
  ∃ e : ∀ i, S i ≃ S' i, ∀ i a b,
    G.pref i a b ↔ G'.pref i (fun j => e j (a j)) (fun j => e j (b j))

/-- With finitely many players, replacing every player's strategy by an equivalent one gives
a profile that every player finds indifferent (one player at a time). -/
theorem indifferent_of_isEquivalentStrategy [Finite ι] (G : StrategicGame ι S)
    {a b : Profile S} (h : ∀ j, IsEquivalentStrategy G j (a j) (b j)) (k : ι) :
    Indifferent (G.pref k) a b := by
  classical
  have := Fintype.ofFinite ι
  let mix : Finset ι → Profile S := fun T j => if j ∈ T then b j else a j
  have hmix : ∀ T : Finset ι, Indifferent (G.pref k) a (mix T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : mix ∅ = a := funext fun j => by simp [mix]
      rw [e]
      exact ⟨(G.isPreference k).refl a, (G.isPreference k).refl a⟩
    | @insert j T hj ih =>
      have hoth : others (mix T) j = others (mix (insert j T)) j := by
        funext l
        simp only [others_apply, mix, Finset.mem_insert, l.2, false_or]
      have h1 := h j (mix T) (mix (insert j T)) hoth (by simp [mix, hj])
        (by simp [mix]) k
      exact ⟨(G.isPreference k).trans _ _ _ ih.1 h1.1,
        (G.isPreference k).trans _ _ _ h1.2 ih.2⟩
  have e : mix Finset.univ = b := funext fun j => by simp [mix]
  rw [← e]
  exact hmix _

/-- **Claim** (O&R, §6.1.3, p. 95). The reduced strategic form depends on the choice of
representatives only through the names of the actions: with finitely many players, any two
choices give isomorphic strategic games (each representative is renamed as the equivalent
representative of the other choice). -/
theorem claim_6_1_r [Finite ι] (G : StrategicGame ι S) {T₁ T₂ : ∀ i, Set (S i)}
    (h₁ : IsRepresentativeSet G T₁) (h₂ : IsRepresentativeSet G T₂) :
    IsIsomorphic (reducedForm G T₁) (reducedForm G T₂) := by
  have E := isEquivalentStrategy_equivalence G
  choose f hf using fun i (x : T₁ i) => (h₂ i x.1).exists
  choose g hg using fun i (y : T₂ i) => (h₁ i y.1).exists
  have fg : ∀ i (x : T₁ i), g i ⟨f i x, (hf i x).1⟩ = x.1 := fun i x =>
    (h₁ i (f i x)).unique (hg i ⟨f i x, (hf i x).1⟩) ⟨x.2, (E i).symm (hf i x).2⟩
  have gf : ∀ i (y : T₂ i), f i ⟨g i y, (hg i y).1⟩ = y.1 := fun i y =>
    (h₂ i (g i y)).unique (hf i ⟨g i y, (hg i y).1⟩) ⟨y.2, (E i).symm (hg i y).2⟩
  refine ⟨fun i => ⟨fun x => ⟨f i x, (hf i x).1⟩, fun y => ⟨g i y, (hg i y).1⟩,
    fun x => Subtype.ext (fg i x), fun y => Subtype.ext (gf i y)⟩, fun i a b => ?_⟩
  have ha := indifferent_of_isEquivalentStrategy G (a := fun j => (a j).1)
    (b := fun j => f j (a j)) (fun j => (hf j (a j)).2) i
  have hb := indifferent_of_isEquivalentStrategy G (a := fun j => (b j).1)
    (b := fun j => f j (b j)) (fun j => (hf j (b j)).2) i
  change G.pref i (fun j => (a j).1) (fun j => (b j).1) ↔
    G.pref i (fun j => f j (a j)) (fun j => f j (b j))
  have T := (G.isPreference i).trans
  exact ⟨fun h => T _ _ _ (T _ _ _ ha.2 h) hb.1, fun h => T _ _ _ (T _ _ _ ha.1 h) hb.2⟩

/-! #### Claim 6.1.r needs finitely many players -/

open Classical in
/-- The payoffs of the game behind `claim_6_1_r_infinite_players`: players `ℕ`, actions
`Bool`; player 0 gets 1 iff "`a 0 = true`" agrees with "infinitely many players choose
`true`", player 1 gets 1 iff `a 0 = true`, and the others get 0. -/
noncomputable def infPlayersPayoff (i : ℕ) (a : ℕ → Bool) : ℝ :=
  if i = 0 then (if (a 0 = true ↔ {n | a n = true}.Infinite) then 1 else 0)
  else if i = 1 then (if a 0 = true then 1 else 0) else 0

/-- The game behind `claim_6_1_r_infinite_players`. -/
noncomputable def infPlayersGame : StrategicGame ℕ fun _ => Bool where
  pref i := UtilityPref (infPlayersPayoff i)
  isPreference _ := (claim_1_4_b _).1

theorem infinite_iff_of_eq_off {a b : ℕ → Bool} {i : ℕ} (h : ∀ n, n ≠ i → a n = b n) :
    {n | a n = true}.Infinite ↔ {n | b n = true}.Infinite := by
  have key : ∀ {a b : ℕ → Bool}, (∀ n, n ≠ i → a n = b n) →
      {n | a n = true}.Infinite → {n | b n = true}.Infinite := by
    intro a b h ha
    have hsub : {n | a n = true} ⊆ {n | b n = true} ∪ {i} := by
      intro n hn
      by_cases hni : n = i
      · exact Or.inr hni
      · exact Or.inl (by change b n = true; rw [← h n hni]; exact hn)
    rcases Set.infinite_union.mp (ha.mono hsub) with h1 | h1
    · exact h1
    · exact absurd (Set.finite_singleton i) h1
  exact ⟨key h, key fun n hn => (h n hn).symm⟩

/-- **Claim** (O&R, §6.1.3, p. 95), correction: `claim_6_1_r` needs finitely many players. With
players `ℕ` there is a strategic game with two choices of representatives whose reduced
strategic forms are not isomorphic: every action of every player `i ≥ 1` is equivalent to every
other (changing one coordinate changes no payoff), but choosing `true` for all of them makes
players 0 and 1 agree, and choosing `false` makes them disagree. -/
theorem claim_6_1_r_infinite_players :
    ∃ (G : StrategicGame ℕ fun _ => Bool) (T₁ T₂ : ∀ _ : ℕ, Set Bool),
      IsRepresentativeSet G T₁ ∧ IsRepresentativeSet G T₂ ∧
        ¬IsIsomorphic (reducedForm G T₁) (reducedForm G T₂) := by
  classical
  let G := infPlayersGame
  have E := isEquivalentStrategy_equivalence G
  -- all actions of a player `i ≠ 0` are equivalent
  have heq : ∀ i, i ≠ 0 → ∀ x y, IsEquivalentStrategy G i x y := by
    intro i hi x y a b hab _ _ j
    have hoff : ∀ n, n ≠ i → a n = b n := fun n hn => congrFun hab ⟨n, hn⟩
    have h0 : a 0 = b 0 := hoff 0 (Ne.symm hi)
    have hinf := infinite_iff_of_eq_off hoff
    change Indifferent (UtilityPref (infPlayersPayoff j)) a b
    rw [indifferent_utilityPref_iff]
    simp only [infPlayersPayoff, h0, hinf]
  -- player 0's two actions are not equivalent (player 1 cares)
  have hne0 : ¬IsEquivalentStrategy G 0 true false := by
    intro h
    have := (h (fun n => decide (n = 0)) (fun _ => false) (by
      funext n
      simp only [others_apply, decide_eq_false_iff_not]
      exact n.2) rfl rfl 1).2
    change infPlayersPayoff 1 _ ≤ infPlayersPayoff 1 _ at this
    norm_num [infPlayersPayoff] at this
  have hrep : ∀ c : Bool, IsRepresentativeSet G fun i => if i = 0 then Set.univ else {c} := by
    intro c
    apply isRepresentativeSet_of
    · intro i x
      by_cases hi : i = 0
      · exact ⟨x, by simp [hi], E i |>.refl x⟩
      · exact ⟨c, by simp [hi], heq i hi x c⟩
    · intro i y y' hy hy' hyy'
      by_cases hi : i = 0
      · subst hi
        cases y <;> cases y'
        · rfl
        · exact absurd ((E 0).symm hyy') hne0
        · exact absurd hyy' hne0
        · rfl
      · simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hy hy'
        rw [hy, hy']
  refine ⟨G, _, _, hrep true, hrep false, fun ⟨e, he⟩ => ?_⟩
  -- in the first reduced form players 0 and 1 have the same preferences
  have hsame : ∀ a b : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {true} :
      ℕ → Set Bool) i),
      (reducedForm G _).pref 0 a b ↔ (reducedForm G _).pref 1 a b := by
    intro a b
    have hu : ∀ a : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {true} :
        ℕ → Set Bool) i), infPlayersPayoff 0 (fun j => (a j).1) =
          infPlayersPayoff 1 (fun j => (a j).1) := by
      intro a
      have hinf : {n | (a n).1 = true}.Infinite := by
        refine (Set.Ioi_infinite 0).mono fun n hn => ?_
        have := (a n).2
        simp only [Set.mem_Ioi] at hn
        simp only [Nat.ne_of_gt hn, ↓reduceIte, Set.mem_singleton_iff] at this
        exact this
      simp only [infPlayersPayoff, hinf, iff_true, ↓reduceIte, one_ne_zero]
    change infPlayersPayoff 0 _ ≤ infPlayersPayoff 0 _ ↔ infPlayersPayoff 1 _ ≤ infPlayersPayoff 1 _
    rw [hu a, hu b]
  -- in the second they disagree
  let p : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {false} : ℕ → Set Bool) i) :=
    fun i => ⟨false, by by_cases hi : i = 0 <;> simp [hi]⟩
  let q : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {false} : ℕ → Set Bool) i) :=
    fun i => ⟨decide (i = 0), by by_cases hi : i = 0 <;> simp [hi]⟩
  have hp0 : (reducedForm G _).pref 0 p q := by
    change infPlayersPayoff 0 _ ≤ infPlayersPayoff 0 _
    simp [infPlayersPayoff, p, q]
  have hp1 : ¬(reducedForm G _).pref 1 p q := by
    change ¬infPlayersPayoff 1 _ ≤ infPlayersPayoff 1 _
    simp [infPlayersPayoff, p, q]
  have hback : ∀ x : Profile fun i => ↥((fun i => if i = 0 then Set.univ else {false} :
      ℕ → Set Bool) i), (fun j => e j ((e j).symm (x j))) = x :=
    fun x => funext fun j => (e j).apply_symm_apply (x j)
  have h0 := he 0 (fun j => (e j).symm (p j)) (fun j => (e j).symm (q j))
  have h1 := he 1 (fun j => (e j).symm (p j)) (fun j => (e j).symm (q j))
  rw [hback, hback] at h0 h1
  exact hp1 (h1.mp ((hsame _ _).mp (h0.mpr hp0)))

/-- In a two-player game, `x` and `x'` are equivalent strategies of player 1 iff against every
strategy `y` of player 2 the profiles `(x, y)` and `(x', y)` are indifferent for both. -/
theorem isEquivalentStrategy_zero_iff {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (x x' : B 0) :
    IsEquivalentStrategy G 0 x x' ↔ ∀ y j, Indifferent (G.pref j) (prof2 x y) (prof2 x' y) := by
  constructor
  · intro h y j
    refine h _ _ ?_ rfl rfl j
    funext ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · rfl
  · intro h a b hab ha hb j
    have hb1 : b 1 = a 1 := (congrFun hab ⟨1, by decide⟩).symm
    rw [eq_prof2 a, eq_prof2 b, ha, hb, hb1]
    exact h (a 1) j

/-- In a two-player game, `y` and `y'` are equivalent strategies of player 2 iff against every
strategy `x` of player 1 the profiles `(x, y)` and `(x, y')` are indifferent for both. -/
theorem isEquivalentStrategy_one_iff {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (y y' : B 1) :
    IsEquivalentStrategy G 1 y y' ↔ ∀ x j, Indifferent (G.pref j) (prof2 x y) (prof2 x y') := by
  constructor
  · intro h x j
    refine h _ _ ?_ rfl rfl j
    funext ⟨k, hk⟩
    fin_cases k
    · rfl
    · exact absurd rfl hk
  · intro h a b hab ha hb j
    have hb0 : b 0 = a 0 := (congrFun hab ⟨0, by decide⟩).symm
    rw [eq_prof2 a, eq_prof2 b, ha, hb, hb0]
    exact h (a 0) j

/-! ### Example 91.1 and Figure 91.1 -/

/-- A preference relation that is indifferent between each `x` and a representative `c x`
with the same payoff, and is represented by `u` on representatives, is represented by `u`. -/
theorem represents_of_canon {X : Type*} {r : X → X → Prop} (hr : IsPreference r) (u : X → ℝ)
    (c : X → X) (hc : ∀ x, Indifferent r x (c x)) (hu : ∀ x, u (c x) = u x)
    (hrep : ∀ x y, r (c x) (c y) ↔ u (c y) ≤ u (c x)) : Represents u r := by
  intro x y
  rw [← hu x, ← hu y, ← hrep]
  exact ⟨fun h => hr.trans _ _ _ (hc x).2 (hr.trans _ _ _ h (hc y).1),
    fun h => hr.trans _ _ _ (hc x).1 (hr.trans _ _ _ h (hc y).2)⟩

/-- The histories of Example 91.1 (Figure 91.1), in book order. The action `Sum.inl j` is the
proposal `(2 - j, j)` (`j = 0, 1, 2` for the book's `(2, 0)`, `(1, 1)`, `(0, 2)`: `2 - j`
objects to player 1 and `j` to player 2); `Sum.inr true` is `y` (accept) and `Sum.inr false`
is `n` (reject). -/
def fig91_1Histories : List (List (Fin 3 ⊕ Bool)) :=
  [[], [.inl 0], [.inl 1], [.inl 2], [.inl 0, .inr true], [.inl 0, .inr false],
    [.inl 1, .inr true], [.inl 1, .inr false], [.inl 2, .inr true], [.inl 2, .inr false]]

/-- The player function of Example 91.1: player 1 (`0`) moves at `∅`, player 2 (`1`) after
every other history. -/
def fig91_1Player : List (Fin 3 ⊕ Bool) → Fin 2
  | [] => 0
  | _ :: _ => 1

/-- The game form of Example 91.1 (Figure 91.1). -/
abbrev fig91_1Form : ExtensiveGameForm (Fin 2) (Fin 3 ⊕ Bool) :=
  ExtensiveGameForm.ofList fig91_1Histories (by decide) (by decide) fig91_1Player

/-- The payoffs of Figure 91.1 (numbers of objects): an accepted proposal `(2 - j, j)` gives
`2 - j` to player 1 and `j` to player 2; a rejected one gives `0` to both. -/
def fig91_1Pay (i : Fin 2) (j : Fin 3) (b : Bool) : ℕ :=
  if b then (if i = 0 then 2 - j.val else j.val) else 0

/-- The payoff of player `i` at a terminal history of Figure 91.1. -/
def fig91_1Payoff (i : Fin 2) : ActionSeq (Fin 3 ⊕ Bool) → ℕ
  | .inl [.inl j, .inr b] => fig91_1Pay i j b
  | _ => 0

/-- **Example 91.1** (O&R, p. 91). The game of Figure 91.1: player 1 proposes a division of two
identical indivisible objects, player 2 accepts or rejects; the preferences are those
represented by the numbers of objects received (`claim_6_1_f`). -/
abbrev fig91_1Game : ExtensiveGame (Fin 2) (Fin 3 ⊕ Bool) where
  form := fig91_1Form
  pref i := UtilityPref fun z => (fig91_1Payoff i z.1 : ℝ)
  isPreference _ := (claim_1_4_b _).1

theorem fig91_1_isFiniteTerminal (j : Fin 3) (b : Bool) :
    fig91_1Form.IsFiniteTerminal [.inl j, .inr b] := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ y ∈ fig91_1Histories, [Sum.inl j, Sum.inr b] = y
    revert j b
    decide
  · change ¬∃ y ∈ fig91_1Histories, [Sum.inl j, Sum.inr b] ++ [a] = y
    revert j b a
    decide

/-- The terminal history `((2 - j, j), b)` of Figure 91.1 (`b = true` for `y`). -/
def fig91_1Terminal (j : Fin 3) (b : Bool) : fig91_1Form.Terminal :=
  ⟨.inl [.inl j, .inr b], fig91_1_isFiniteTerminal j b⟩

theorem fig91_1_isFinite : fig91_1Form.IsFinite := ExtensiveGameForm.ofList_isFinite _ _ _ _

/-- The six terminal histories of Figure 91.1 are `((2 - j, j), b)`. -/
theorem fig91_1_terminal_cases (z : fig91_1Form.Terminal) : ∃ j b, z = fig91_1Terminal j b := by
  obtain ⟨z, hz⟩ := z
  cases z with
  | inr x =>
    exact absurd hz (fig91_1Form.not_isInfiniteHistory_of_hasFiniteHorizon
      (fig91_1Form.hasFiniteHorizon_of_isFinite fig91_1_isFinite) x)
  | inl k =>
    have key : ∀ k ∈ fig91_1Histories, (∀ a, ¬∃ y ∈ fig91_1Histories, k ++ [a] = y) →
        ∃ j b, k = [Sum.inl j, Sum.inr b] := by decide
    obtain ⟨j, b, rfl⟩ := key k (ExtensiveGameForm.mem_ofList.mp hz.1) hz.2
    exact ⟨j, b, rfl⟩

theorem fig91_1Payoff_terminal (i : Fin 2) (j : Fin 3) (b : Bool) :
    fig91_1Payoff i (fig91_1Terminal j b).1 = fig91_1Pay i j b := rfl

/-- **Example 91.1** (O&R, p. 91). `N = {1, 2}`; `H` consists of the ten listed histories;
`P(∅) = 1` and `P(h) = 2` for every nonterminal `h ≠ ∅`; the game is finite and its terminal
histories are the six `((2 - j, j), b)`; and the preferences are as printed:
`((2,0),y) ≻₁ ((1,1),y) ≻₁ ((0,2),y) ∼₁ ((2,0),n) ∼₁ ((1,1),n) ∼₁ ((0,2),n)` and
`((0,2),y) ≻₂ ((1,1),y) ≻₂ ((2,0),y) ∼₂ ((0,2),n) ∼₂ ((1,1),n) ∼₂ ((2,0),n)`. -/
theorem example_91_1 :
    fig91_1Form.H = {h | h ∈ fig91_1Histories} ∧ fig91_1Histories.length = 10 ∧
    fig91_1Form.player [] = 0 ∧
    (∀ h, fig91_1Form.IsNonterminal h → h ≠ [] → fig91_1Form.player h = 1) ∧
    fig91_1Form.IsFinite ∧ (∀ z : fig91_1Form.Terminal, ∃ j b, z = fig91_1Terminal j b) ∧
    (Strict (fig91_1Game.pref 0) (fig91_1Terminal 0 true) (fig91_1Terminal 1 true) ∧
      Strict (fig91_1Game.pref 0) (fig91_1Terminal 1 true) (fig91_1Terminal 2 true) ∧
      Indifferent (fig91_1Game.pref 0) (fig91_1Terminal 2 true) (fig91_1Terminal 0 false) ∧
      Indifferent (fig91_1Game.pref 0) (fig91_1Terminal 0 false) (fig91_1Terminal 1 false) ∧
      Indifferent (fig91_1Game.pref 0) (fig91_1Terminal 1 false) (fig91_1Terminal 2 false)) ∧
    (Strict (fig91_1Game.pref 1) (fig91_1Terminal 2 true) (fig91_1Terminal 1 true) ∧
      Strict (fig91_1Game.pref 1) (fig91_1Terminal 1 true) (fig91_1Terminal 0 true) ∧
      Indifferent (fig91_1Game.pref 1) (fig91_1Terminal 0 true) (fig91_1Terminal 2 false) ∧
      Indifferent (fig91_1Game.pref 1) (fig91_1Terminal 2 false) (fig91_1Terminal 1 false) ∧
      Indifferent (fig91_1Game.pref 1) (fig91_1Terminal 1 false) (fig91_1Terminal 0 false)) := by
  refine ⟨Set.ext fun _ => ExtensiveGameForm.mem_ofList, rfl, rfl, fun h hh hne => ?_,
    fig91_1_isFinite, fig91_1_terminal_cases, ?_, ?_⟩
  · cases h with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  · simp only [strict_utilityPref_iff, indifferent_utilityPref_iff, Nat.cast_lt, Nat.cast_inj]
    decide
  · simp only [strict_utilityPref_iff, indifferent_utilityPref_iff, Nat.cast_lt, Nat.cast_inj]
    decide

/-- **Claim** (O&R, §6.1.1, p. 91). Figure 91.1 represents Example 91.1: the payoffs `(k, 2 - k)`
for an accepted proposal `(k, 2 - k)` and `(0, 0)` for a rejection represent the printed
preferences. Precisely, ANY preference relations on the terminal histories satisfying the
printed relations of Example 91.1 are represented by these payoffs (so the printed relations
determine the preferences, and they are those of `fig91_1Game`). -/
theorem claim_6_1_f (r : Fin 2 → fig91_1Form.Terminal → fig91_1Form.Terminal → Prop)
    (hr : ∀ i, IsPreference (r i))
    (h0 : Strict (r 0) (fig91_1Terminal 0 true) (fig91_1Terminal 1 true) ∧
      Strict (r 0) (fig91_1Terminal 1 true) (fig91_1Terminal 2 true) ∧
      Indifferent (r 0) (fig91_1Terminal 2 true) (fig91_1Terminal 0 false) ∧
      Indifferent (r 0) (fig91_1Terminal 0 false) (fig91_1Terminal 1 false) ∧
      Indifferent (r 0) (fig91_1Terminal 1 false) (fig91_1Terminal 2 false))
    (h1 : Strict (r 1) (fig91_1Terminal 2 true) (fig91_1Terminal 1 true) ∧
      Strict (r 1) (fig91_1Terminal 1 true) (fig91_1Terminal 0 true) ∧
      Indifferent (r 1) (fig91_1Terminal 0 true) (fig91_1Terminal 2 false) ∧
      Indifferent (r 1) (fig91_1Terminal 2 false) (fig91_1Terminal 1 false) ∧
      Indifferent (r 1) (fig91_1Terminal 1 false) (fig91_1Terminal 0 false)) :
    (∀ i, Represents (fun z => (fig91_1Payoff i z.1 : ℝ)) (r i)) ∧
      ∀ i, r i = fig91_1Game.pref i := by
  have hrepr : ∀ i, Represents (fun z => (fig91_1Payoff i z.1 : ℝ)) (r i) := by
    intro i
    -- the representative of each terminal history: itself if accepted, else the worst
    -- accepted proposal for `i`
    let w : Fin 3 := if i = 0 then 2 else 0
    let c : fig91_1Form.Terminal → fig91_1Form.Terminal := fun z =>
      Sum.elim (fun k => match k with
        | [.inl j, .inr true] => fig91_1Terminal j true
        | _ => fig91_1Terminal w true) (fun _ => fig91_1Terminal w true) z.1
    have hr' := hr i
    have ind : ∀ {x y z}, Indifferent (r i) x y → Indifferent (r i) y z →
        Indifferent (r i) x z := fun hxy hyz =>
      ⟨hr'.trans _ _ _ hxy.1 hyz.1, hr'.trans _ _ _ hyz.2 hxy.2⟩
    have isymm : ∀ {x y}, Indifferent (r i) x y → Indifferent (r i) y x := fun h => ⟨h.2, h.1⟩
    have irefl : ∀ x, Indifferent (r i) x x := fun x => ⟨hr'.refl x, hr'.refl x⟩
    -- every rejection is indifferent to the worst accepted proposal
    have hrej : ∀ j, Indifferent (r i) (fig91_1Terminal j false) (fig91_1Terminal w true) := by
      fin_cases i
      · obtain ⟨-, -, a, b, c'⟩ := h0
        intro j
        fin_cases j
        · exact isymm a
        · exact isymm (ind a b)
        · exact isymm (ind (ind a b) c')
      · obtain ⟨-, -, a, b, c'⟩ := h1
        intro j
        fin_cases j
        · exact isymm (ind (ind a b) c')
        · exact isymm (ind a b)
        · exact isymm a
    refine represents_of_canon hr' _ c (fun z => ?_) (fun z => ?_) (fun x y => ?_)
    · obtain ⟨j, b, rfl⟩ := fig91_1_terminal_cases z
      cases b
      · exact hrej j
      · exact irefl _
    · obtain ⟨j, b, rfl⟩ := fig91_1_terminal_cases z
      fin_cases i <;> cases b <;> fin_cases j <;> rfl
    · obtain ⟨j, b, rfl⟩ := fig91_1_terminal_cases x
      obtain ⟨j', b', rfl⟩ := fig91_1_terminal_cases y
      have key : ∀ k k' : Fin 3, r i (fig91_1Terminal k true) (fig91_1Terminal k' true) ↔
          (fig91_1Pay i k' true : ℝ) ≤ fig91_1Pay i k true := by
        intro k k'
        rw [Nat.cast_le]
        have st : ∀ {x y z}, Strict (r i) x y → Strict (r i) y z → Strict (r i) x z :=
          fun h1 h2 => ⟨hr'.trans _ _ _ h1.1 h2.1, fun h => h1.2 (hr'.trans _ _ _ h2.1 h)⟩
        fin_cases i
        · obtain ⟨s1, s2, -⟩ := h0
          have s3 := st s1 s2
          fin_cases k <;> fin_cases k' <;> first
            | exact iff_of_true (hr'.refl _) (by decide)
            | exact iff_of_true s1.1 (by decide)
            | exact iff_of_true s2.1 (by decide)
            | exact iff_of_true s3.1 (by decide)
            | exact iff_of_false s1.2 (by decide)
            | exact iff_of_false s2.2 (by decide)
            | exact iff_of_false s3.2 (by decide)
        · obtain ⟨s1, s2, -⟩ := h1
          have s3 := st s1 s2
          fin_cases k <;> fin_cases k' <;> first
            | exact iff_of_true (hr'.refl _) (by decide)
            | exact iff_of_true s1.1 (by decide)
            | exact iff_of_true s2.1 (by decide)
            | exact iff_of_true s3.1 (by decide)
            | exact iff_of_false s1.2 (by decide)
            | exact iff_of_false s2.2 (by decide)
            | exact iff_of_false s3.2 (by decide)
      cases b <;> cases b' <;> exact key _ _
  refine ⟨hrepr, fun i => ?_⟩
  funext z z'
  apply propext
  rw [hrepr i z z']
  rfl
/-! ### Strategies and Nash equilibria of Figure 91.1 (claim 6.1.h, Example 96.1) -/

theorem fig91_1_isNonterminal_iff {h : List (Fin 3 ⊕ Bool)} :
    fig91_1Form.IsNonterminal h ↔ h = [] ∨ ∃ j, h = [.inl j] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig91_1Histories, ∀ a, (∃ y ∈ fig91_1Histories, k ++ [a] = y) →
        k = [] ∨ ∃ j, k = [Sum.inl j] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig91_1Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨.inl 0, by decide⟩
    · refine ⟨.inr true, ?_⟩
      change ∃ y ∈ fig91_1Histories, [Sum.inl j, Sum.inr true] = y
      revert j
      decide

theorem fig91_1_nonterminal_nil : fig91_1Form.IsNonterminal [] :=
  fig91_1_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig91_1_nonterminal_single (j : Fin 3) : fig91_1Form.IsNonterminal [.inl j] :=
  fig91_1_isNonterminal_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Player 1's strategy in Figure 91.1 that proposes `(2 - j, j)`. -/
def fig91_1Proposal (j : Fin 3) : fig91_1Form.Strategy 0 :=
  fig91_1Form.ofChoice (fun _ => .inl j) fun h hh hp => by
    rcases fig91_1_isNonterminal_iff.mp hh with rfl | ⟨k, rfl⟩
    · change ∃ y ∈ fig91_1Histories, [Sum.inl j] = y
      revert j
      decide
    · exact absurd hp (by change (1 : Fin 2) ≠ 0; decide)

/-- The proposal `j` of a history `[(2 - j, j)]`. -/
def fig91_1Offer : List (Fin 3 ⊕ Bool) → Fin 3
  | [.inl j] => j
  | _ => 0

/-- Player 2's strategy in Figure 91.1 that answers the proposal `(2 - j, j)` with `r j`
(`true` = `y`). The book's triple `a₂b₂c₂` is `r = ![a₂, b₂, c₂]`. -/
def fig91_1Response (r : Fin 3 → Bool) : fig91_1Form.Strategy 1 :=
  fig91_1Form.ofChoice (fun h => .inr (r (fig91_1Offer h))) fun h hh hp => by
    rcases fig91_1_isNonterminal_iff.mp hh with rfl | ⟨k, rfl⟩
    · exact absurd hp (by change (0 : Fin 2) ≠ 1; decide)
    · change ∃ y ∈ fig91_1Histories, [Sum.inl k, Sum.inr (r k)] = y
      clear hh hp
      generalize r k = b
      revert k b
      decide

theorem fig91_1Proposal_bijective : Bijective fig91_1Proposal := by
  constructor
  · intro j j' h
    exact Sum.inl_injective (congrArg (fun σ : fig91_1Form.Strategy 0 =>
      (σ ⟨[], fig91_1_nonterminal_nil, rfl⟩).1) h)
  · intro σ
    have key : ∀ a, (∃ y ∈ fig91_1Histories, [a] = y) → ∃ j, a = Sum.inl j := by decide
    obtain ⟨j, hj⟩ := key _ (σ ⟨[], fig91_1_nonterminal_nil, rfl⟩).2
    refine ⟨j, fig91_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig91_1_isNonterminal_iff.mp hk with rfl | ⟨l, rfl⟩
    · exact hj.symm
    · exact absurd hp (by change (1 : Fin 2) ≠ 0; decide)

theorem fig91_1Response_bijective : Bijective fig91_1Response := by
  constructor
  · intro r r' h
    funext j
    exact Sum.inr_injective (congrArg (fun σ : fig91_1Form.Strategy 1 =>
      (σ ⟨[.inl j], fig91_1_nonterminal_single j, rfl⟩).1) h)
  · intro τ
    have key : ∀ j a, (∃ y ∈ fig91_1Histories, [Sum.inl j] ++ [a] = y) →
        ∃ b, a = Sum.inr b := by decide
    choose b hb using fun j => key j _ (τ ⟨[.inl j], fig91_1_nonterminal_single j, rfl⟩).2
    refine ⟨b, fig91_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig91_1_isNonterminal_iff.mp hk with rfl | ⟨l, rfl⟩
    · exact absurd hp (by change (0 : Fin 2) ≠ 1; decide)
    · exact (hb l).symm

/-- **Claim** (O&R, §6.1.2, p. 92). In Figure 91.1 player 1's strategies correspond to her
three proposals and player 2's strategies to the triples `a₂b₂c₂` of answers after `(2, 0)`,
`(1, 1)` and `(0, 2)`: both correspondences are bijections, so the players have 3 and 8
strategies. -/
theorem claim_6_1_h :
    Bijective fig91_1Proposal ∧ Bijective fig91_1Response ∧
      Nat.card (fig91_1Form.Strategy 0) = 3 ∧ Nat.card (fig91_1Form.Strategy 1) = 8 := by
  refine ⟨fig91_1Proposal_bijective, fig91_1Response_bijective, ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig91_1Proposal_bijective)]
    simp
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig91_1Response_bijective)]
    simp

/-- Every strategy profile of Figure 91.1 is `(proposal j, answers r)`. -/
theorem fig91_1_profile_cases (s : Profile fig91_1Form.Strategy) :
    ∃ j r, s = prof2 (fig91_1Proposal j) (fig91_1Response r) := by
  obtain ⟨j, hj⟩ := fig91_1Proposal_bijective.2 (s 0)
  obtain ⟨r, hr⟩ := fig91_1Response_bijective.2 (s 1)
  exact ⟨j, r, by rw [hj, hr]; exact eq_prof2 s⟩

/-- The outcome of `(proposal j, answers r)` is `((2 - j, j), r j)`. -/
theorem fig91_1_outcome (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Form.outcome (prof2 (fig91_1Proposal j) (fig91_1Response r)) =
      fig91_1Terminal j (r j) := by
  refine fig91_1Form.outcome_eq_of_playFrom _ (n := 2) ?_ _
  rw [ExtensiveGameForm.playFrom_succ, ExtensiveGameForm.playFrom_succ,
    ExtensiveGameForm.playFrom_zero, fig91_1Form.step_of_isNonterminal _ fig91_1_nonterminal_nil]
  change fig91_1Form.step _ [Sum.inl j] = _
  rw [fig91_1Form.step_of_isNonterminal _ (fig91_1_nonterminal_single j)]
  rfl

/-- The strategic form of Figure 91.1 in numbers: `(j, r) ≿'ᵢ (j', r')` iff player `i` receives
at least as many objects under `(j, r)`. -/
theorem fig91_1_pref_iff (i : Fin 2) (j j' : Fin 3) (r r' : Fin 3 → Bool) :
    fig91_1Game.strategicForm.pref i (prof2 (fig91_1Proposal j) (fig91_1Response r))
        (prof2 (fig91_1Proposal j') (fig91_1Response r')) ↔
      fig91_1Pay i j' (r' j') ≤ fig91_1Pay i j (r j) := by
  change ((fig91_1Payoff i (fig91_1Form.outcome _).1 : ℝ)) ≤
    fig91_1Payoff i (fig91_1Form.outcome _).1 ↔ _
  rw [fig91_1_outcome, fig91_1_outcome, Nat.cast_le]
  rfl

/-- The nine Nash equilibria of Example 96.1, as `(j, r)`: `((2,0),yyy)`, `((2,0),yyn)`,
`((2,0),yny)`, `((2,0),ynn)`, `((1,1),nyy)`, `((1,1),nyn)`, `((0,2),nny)`, `((2,0),nny)`,
`((2,0),nnn)`. -/
def fig91_1NashList : List (Fin 3 × (Fin 3 → Bool)) :=
  [(0, ![true, true, true]), (0, ![true, true, false]), (0, ![true, false, true]),
    (0, ![true, false, false]), (1, ![false, true, true]), (1, ![false, true, false]),
    (2, ![false, false, true]), (0, ![false, false, true]), (0, ![false, false, false])]

/-- **Example 96.1** (O&R, p. 96). The Nash equilibria of the game of Figure 91.1 are exactly
the nine profiles listed in the book. -/
theorem example_96_1 (j : Fin 3) (r : Fin 3 → Bool) :
    fig91_1Game.IsNashEquilibrium (prof2 (fig91_1Proposal j) (fig91_1Response r)) ↔
      (j, r) ∈ fig91_1NashList := by
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff]
  have e0 := (fig91_1Proposal_bijective.2.forall (p := fun x' =>
    fig91_1Game.strategicForm.pref 0 (prof2 (fig91_1Proposal j) (fig91_1Response r))
      (prof2 x' (fig91_1Response r))))
  have e1 := (fig91_1Response_bijective.2.forall (p := fun y' =>
    fig91_1Game.strategicForm.pref 1 (prof2 (fig91_1Proposal j) (fig91_1Response r))
      (prof2 (fig91_1Proposal j) y')))
  rw [e0, e1]
  simp only [fig91_1_pref_iff]
  clear e0 e1
  revert j r
  decide

/-- **Example 96.1** (O&R, p. 96), all profiles: a profile is a Nash equilibrium iff it is one
of the nine listed. -/
theorem example_96_1_profiles (s : Profile fig91_1Form.Strategy) :
    fig91_1Game.IsNashEquilibrium s ↔
      ∃ p ∈ fig91_1NashList, s = prof2 (fig91_1Proposal p.1) (fig91_1Response p.2) := by
  obtain ⟨j, r, rfl⟩ := fig91_1_profile_cases s
  rw [example_96_1]
  constructor
  · exact fun h => ⟨(j, r), h, rfl⟩
  · rintro ⟨⟨j', r'⟩, hp, e⟩
    have hj : fig91_1Proposal j = fig91_1Proposal j' := by
      simpa using congrFun e 0
    have hr : fig91_1Response r = fig91_1Response r' := by
      simpa using congrFun e 1
    rw [fig91_1Proposal_bijective.1 hj, fig91_1Response_bijective.1 hr]
    exact hp

/-- **Example 96.1** (O&R, p. 96). The divisions of the objects in the nine equilibria: the
first four give `(2, 0)`, the next two `(1, 1)`, the next one `(0, 2)` and the last two
`(0, 0)`. -/
theorem example_96_1_divisions :
    fig91_1NashList.map (fun p => (fig91_1Pay 0 p.1 (p.2 p.1), fig91_1Pay 1 p.1 (p.2 p.1))) =
      [(2, 0), (2, 0), (2, 0), (2, 0), (1, 1), (1, 1), (0, 2), (0, 0), (0, 0)] := by
  decide

/-- **Claim** (O&R, §6.1.3, pp. 96-97). All the Nash equilibria of Figure 91.1 except
`((2, 0), yyy)` and `((1, 1), nyy)` involve player 2 rejecting a proposal that gives him at
least one object, while those two accept every such proposal. (That these seven are not
subgame perfect is part of `claim_6_2_c`, §6.2.) -/
theorem claim_6_1_u :
    (∀ p ∈ fig91_1NashList, p ≠ (0, ![true, true, true]) → p ≠ (1, ![false, true, true]) →
      ∃ k : Fin 3, 1 ≤ k.val ∧ p.2 k = false) ∧
    (∀ k : Fin 3, 1 ≤ k.val → ![true, true, true] k = true ∧ ![false, true, true] k = true) := by
  decide

/-! ### Figure 93.1: strategies, reduced strategies and the strategic form (Figure 96.1) -/

/-- A condition on all initial segments `(p, a)` of `h` is a condition on the `(h₁…hₙ, hₙ₊₁)`
for `n < length h`. -/
theorem forall_prefix_concat_iff {h : List A} {Q : List A → A → Prop} :
    (∀ p a, p ++ [a] <+: h → Q p a) ↔ ∀ n (hn : n < h.length), Q (h.take n) h[n] := by
  constructor
  · intro H n hn
    refine H _ _ ?_
    rw [List.take_append_getElem hn]
    exact List.take_prefix _ _
  · rintro H p a ⟨t, rfl⟩
    have := H p.length (by simp)
    simpa using this

/-- The histories of Figure 93.1, with the actions coded `A = 0`, `B = 1`, `C = 2`, `D = 3`,
`E = 4`, `F = 5`. -/
def fig93_1Histories : List (List (Fin 6)) :=
  [[], [0], [1], [0, 2], [0, 3], [0, 2, 4], [0, 2, 5]]

/-- The player function of Figure 93.1: player 2 (`1`) moves after `A`, player 1 (`0`) at `∅`
and after `(A, C)`. -/
def fig93_1Player : List (Fin 6) → Fin 2
  | [_] => 1
  | _ => 0

/-- The game form of Figure 93.1 (player 1 moves both before and after player 2). -/
abbrev fig93_1Form : ExtensiveGameForm (Fin 2) (Fin 6) :=
  ExtensiveGameForm.ofList fig93_1Histories (by decide) (by decide) fig93_1Player

/-- The outcome labels of Figure 93.1: `a = 0` after `(A, C, E)`, `b = 1` after `(A, C, F)`,
`c = 2` after `(A, D)` and `d = 3` after `B`. -/
def fig93_1Label (z : ActionSeq (Fin 6)) : Fin 4 :=
  Sum.elim (fun k => if k = [0, 2, 4] then 0 else if k = [0, 2, 5] then 1 else
    if k = [0, 3] then 2 else 3) (fun _ => 3) z

/-- The game of Figure 93.1 in which the players' preferences over the outcomes `a, b, c, d`
are the arbitrary preference relations `r i` on `Fin 4`. -/
abbrev fig93_1Game (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i)) :
    ExtensiveGame (Fin 2) (Fin 6) where
  form := fig93_1Form
  pref i z z' := r i (fig93_1Label z.1) (fig93_1Label z'.1)
  isPreference i := (claim_2_1_b (fun z : fig93_1Form.Terminal => fig93_1Label z.1) (hr i)).1

theorem fig93_1_isNonterminal_iff {h : List (Fin 6)} :
    fig93_1Form.IsNonterminal h ↔ h = [] ∨ h = [0] ∨ h = [0, 2] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig93_1Histories, ∀ a, (∃ y ∈ fig93_1Histories, k ++ [a] = y) →
        k = [] ∨ k = [0] ∨ k = [0, 2] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig93_1Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

/-- Player 1's strategy in Figure 93.1 choosing `A` (if `x`) or `B` at `∅`, and `E` (if `y`)
or `F` after `(A, C)`: `AE, AF, BE, BF` are `(true, true), (true, false), (false, true),
(false, false)`. -/
def fig93_1Strat1 (x y : Bool) : fig93_1Form.Strategy 0 :=
  fig93_1Form.ofChoice (fun h => if h = [] then (if x then 0 else 1) else (if y then 4 else 5))
    fun h hh hp => by
      rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
      · revert x y
        decide
      · exact absurd hp (by decide)
      · revert x y
        decide

/-- Player 2's strategy in Figure 93.1 choosing `C` (if `c`) or `D` after `A`. -/
def fig93_1Strat2 (c : Bool) : fig93_1Form.Strategy 1 :=
  fig93_1Form.ofChoice (fun _ => if c then 2 else 3) fun h hh hp => by
    rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · revert c
      decide
    · exact absurd hp (by decide)

theorem fig93_1_mem_actionSet {h : List (Fin 6)} {a : Fin 6} :
    a ∈ fig93_1Form.actionSet h ↔ ∃ k ∈ fig93_1Histories, h ++ [a] = k := Iff.rfl

theorem fig93_1_nt_nil : fig93_1Form.IsNonterminal [] :=
  fig93_1_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig93_1_nt_A : fig93_1Form.IsNonterminal [0] :=
  fig93_1_isNonterminal_iff.mpr (Or.inr (Or.inl rfl))

theorem fig93_1_nt_AC : fig93_1Form.IsNonterminal [0, 2] :=
  fig93_1_isNonterminal_iff.mpr (Or.inr (Or.inr rfl))

theorem fig93_1Strat1_bijective : Bijective fun p : Bool × Bool => fig93_1Strat1 p.1 p.2 := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h1 := congrArg (fun σ : fig93_1Form.Strategy 0 => (σ ⟨[], fig93_1_nt_nil, rfl⟩).1) h
    have h2 := congrArg (fun σ : fig93_1Form.Strategy 0 => (σ ⟨[0, 2], fig93_1_nt_AC, rfl⟩).1) h
    clear h
    revert h1 h2
    simp only [fig93_1Strat1, ExtensiveGameForm.ofChoice]
    revert x y x' y'
    decide
  · intro σ
    have key0 : ∀ a, (∃ y ∈ fig93_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    have key1 : ∀ a, (∃ y ∈ fig93_1Histories, [0, 2] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
    obtain ⟨x, hx⟩ : ∃ x : Bool, (σ ⟨[], fig93_1_nt_nil, rfl⟩).1 = if x then 0 else 1 := by
      rcases key0 _ (σ ⟨[], fig93_1_nt_nil, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨y, hy⟩ : ∃ y : Bool, (σ ⟨[0, 2], fig93_1_nt_AC, rfl⟩).1 = if y then 4 else 5 := by
      rcases key1 _ (σ ⟨[0, 2], fig93_1_nt_AC, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨(x, y), fig93_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig93_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact hx.symm
    · exact absurd hp (by decide)
    · exact hy.symm

theorem fig93_1Strat2_bijective : Bijective fig93_1Strat2 := by
  constructor
  · intro c c' h
    have h1 := congrArg (fun σ : fig93_1Form.Strategy 1 => (σ ⟨[0], fig93_1_nt_A, rfl⟩).1) h
    clear h
    revert h1
    simp only [fig93_1Strat2, ExtensiveGameForm.ofChoice]
    revert c c'
    decide
  · intro τ
    have key : ∀ a, (∃ y ∈ fig93_1Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
    obtain ⟨c, hc⟩ : ∃ c : Bool, (τ ⟨[0], fig93_1_nt_A, rfl⟩).1 = if c then 2 else 3 := by
      rcases key _ (τ ⟨[0], fig93_1_nt_A, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨c, fig93_1Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig93_1_isNonterminal_iff.mp hk with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact hc.symm
    · exact absurd hp (by decide)

/-- **Claim** (O&R, §6.1.2, pp. 92-93). In Figure 93.1 player 1 has exactly four strategies,
`AE`, `AF`, `BE` and `BF`: a strategy specifies an action after `(A, C)` even when it chooses
`B` at the start (`BE ≠ BF`); player 2 has two, `C` and `D`. -/
theorem claim_6_1_i :
    Bijective (fun p : Bool × Bool => fig93_1Strat1 p.1 p.2) ∧
      Nat.card (fig93_1Form.Strategy 0) = 4 ∧ fig93_1Strat1 false true ≠ fig93_1Strat1 false false ∧
      Bijective fig93_1Strat2 ∧ Nat.card (fig93_1Form.Strategy 1) = 2 := by
  refine ⟨fig93_1Strat1_bijective, ?_, fun h => ?_, fig93_1Strat2_bijective, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig93_1Strat1_bijective)]
    simp
  · have := fig93_1Strat1_bijective.1 (a₁ := (false, true)) (a₂ := (false, false)) h
    simp at this
  · rw [← Nat.card_congr (Equiv.ofBijective _ fig93_1Strat2_bijective)]
    simp

/-- The terminal history reached under `(x y, c)` in Figure 93.1. -/
def fig93_1Path (x y c : Bool) : List (Fin 6) :=
  if x then (if c then [0, 2, if y then 4 else 5] else [0, 3]) else [1]

theorem fig93_1Path_isFiniteTerminal (x y c : Bool) :
    fig93_1Form.IsFiniteTerminal (fig93_1Path x y c) := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ k ∈ fig93_1Histories, fig93_1Path x y c = k
    revert x y c
    decide
  · change ¬∃ k ∈ fig93_1Histories, fig93_1Path x y c ++ [a] = k
    revert x y c a
    decide

/-- The outcome of `(x y, c)` in Figure 93.1. -/
theorem fig93_1_outcome (x y c : Bool) :
    fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c)) =
      ⟨.inl (fig93_1Path x y c), fig93_1Path_isFiniteTerminal x y c⟩ := by
  apply fig93_1Form.outcome_eq_of_isOutcome
  intro j hj
  cases x <;> cases y <;> cases c <;>
    simp only [fig93_1Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj <;> interval_cases j <;>
    exact ⟨fig93_1_isNonterminal_iff.mpr (by decide), rfl⟩

/-- The strategic form of Figure 93.1 in terms of the outcome labels: rows `AE, AF, BE, BF`,
columns `C, D` (`fig96_1Table x y c`). -/
def fig96_1Table (x y c : Bool) : Fin 4 :=
  if x then (if c then (if y then 0 else 1) else 2) else 3

/-- **Figure 96.1** (O&R, p. 96), left: the strategic form of Figure 93.1. `AE: a, c`;
`AF: b, c`; `BE: d, d`; `BF: d, d`. -/
theorem figure_96_1 (x y c : Bool) :
    fig93_1Label (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1 =
      fig96_1Table x y c := by
  rw [fig93_1_outcome]
  revert x y c
  decide

theorem fig93_1_pref_iff (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i))
    (i : Fin 2) (x y c x' y' c' : Bool) :
    (fig93_1Game r hr).strategicForm.pref i (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))
        (prof2 (fig93_1Strat1 x' y') (fig93_1Strat2 c')) ↔
      r i (fig96_1Table x y c) (fig96_1Table x' y' c') := by
  change r i (fig93_1Label (fig93_1Form.outcome _).1) (fig93_1Label (fig93_1Form.outcome _).1) ↔ _
  rw [figure_96_1, figure_96_1]

/-! #### Reduced strategies of Figure 93.1 (claim 6.1.p) -/

/-- The reduced strategy `{∅ ↦ B}` of player 1 in Figure 93.1. -/
def fig93_1RedB : List (Fin 6) → Option (Fin 6) := fun h => if h = [] then some 1 else none

/-- The reduced strategy `{∅ ↦ A, (A, C) ↦ e}` of player 1 in Figure 93.1 (`e = E` or `F`). -/
def fig93_1RedA (e : Fin 6) : List (Fin 6) → Option (Fin 6) := fun h =>
  if h = [] then some 0 else if h = [0, 2] then some e else none

theorem fig93_1_isReducedStrategy_redB : fig93_1Form.IsReducedStrategy 0 fig93_1RedB := by
  refine ⟨fun h a ha => ?_, fun h hh hp => ?_⟩
  · unfold fig93_1RedB at ha
    split_ifs at ha with h1
    cases ha
    subst h1
    exact ⟨fig93_1_nt_nil, rfl, fig93_1_mem_actionSet.mpr (by decide)⟩
  · rw [forall_prefix_concat_iff]
    rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · decide
    · exact absurd hp (by decide)
    · decide

theorem fig93_1_isReducedStrategy_redA {e : Fin 6} (he : e = 4 ∨ e = 5) :
    fig93_1Form.IsReducedStrategy 0 (fig93_1RedA e) := by
  refine ⟨fun h a ha => ?_, fun h hh hp => ?_⟩
  · unfold fig93_1RedA at ha
    split_ifs at ha with h1 h2
    · cases ha
      subst h1
      exact ⟨fig93_1_nt_nil, rfl, fig93_1_mem_actionSet.mpr (by decide)⟩
    · cases ha
      subst h2
      refine ⟨fig93_1_nt_AC, rfl, fig93_1_mem_actionSet.mpr ?_⟩
      rcases he with rfl | rfl <;> decide
  · rw [forall_prefix_concat_iff]
    rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
    · revert e
      decide
    · exact absurd hp (by decide)
    · revert e
      decide

/-- **Claim** (O&R, §6.1.3, p. 94). In Figure 93.1 player 1 has exactly three reduced
strategies: `{∅ ↦ B}` (domain `{∅}`), `{∅ ↦ A, (A, C) ↦ E}` and `{∅ ↦ A, (A, C) ↦ F}`
(domain `{∅, (A, C)}`). `BE` and `BF` both reduce to the first, `AE` and `AF` to the others. -/
theorem claim_6_1_p :
    (∀ ρ : fig93_1Form.ReducedStrategy 0,
      ρ.1 = fig93_1RedB ∨ ρ.1 = fig93_1RedA 4 ∨ ρ.1 = fig93_1RedA 5) ∧
    fig93_1Form.IsReducedStrategy 0 fig93_1RedB ∧ fig93_1Form.IsReducedStrategy 0 (fig93_1RedA 4) ∧
    fig93_1Form.IsReducedStrategy 0 (fig93_1RedA 5) ∧
    fig93_1RedB ≠ fig93_1RedA 4 ∧ fig93_1RedB ≠ fig93_1RedA 5 ∧ fig93_1RedA 4 ≠ fig93_1RedA 5 ∧
    (∀ y, (fig93_1Form.reduce (fig93_1Strat1 false y)).1 = fig93_1RedB) ∧
    (fig93_1Form.reduce (fig93_1Strat1 true true)).1 = fig93_1RedA 4 ∧
    (fig93_1Form.reduce (fig93_1Strat1 true false)).1 = fig93_1RedA 5 := by
  have hclass : ∀ ρ : fig93_1Form.ReducedStrategy 0,
      ρ.1 = fig93_1RedB ∨ ρ.1 = fig93_1RedA 4 ∨ ρ.1 = fig93_1RedA 5 := by
    intro ρ
    have hnone : ∀ h, h ≠ [] → h ≠ [0, 2] → ρ.1 h = none := by
      intro h h1 h2
      by_contra hc
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hc
      obtain ⟨hh, hp, -⟩ := ρ.2.1 h a ha
      rcases fig93_1_isNonterminal_iff.mp hh with rfl | rfl | rfl
      · exact h1 rfl
      · exact absurd hp (by decide)
      · exact h2 rfl
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((ρ.2.2 [] fig93_1_nt_nil rfl).mpr
      fun p b hpb => absurd hpb.length_le (by simp))
    have hAC := ρ.2.2 [0, 2] fig93_1_nt_AC rfl
    rw [forall_prefix_concat_iff] at hAC
    have hAC' : ρ.1 [0, 2] ≠ none ↔ ρ.1 [] = some 0 := by
      rw [hAC]
      constructor
      · intro H
        exact H 0 (by decide) rfl
      · intro H n hn hp
        simp only [List.length_cons, List.length_nil] at hn
        interval_cases n
        · exact H
        · exact absurd hp (by decide)
    have key0 : ∀ a, (∃ y ∈ fig93_1Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    have key1 : ∀ a, (∃ y ∈ fig93_1Histories, [0, 2] ++ [a] = y) → a = 4 ∨ a = 5 := by decide
    rcases key0 a (ρ.2.1 [] a ha).2.2 with rfl | rfl
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hAC'.mpr ha)
      have hval : ρ.1 = fig93_1RedA e := by
        funext h
        by_cases h1 : h = []
        · subst h1
          rw [ha]
          rfl
        · by_cases h2 : h = [0, 2]
          · subst h2
            rw [he]
            rfl
          · rw [hnone h h1 h2]
            simp [fig93_1RedA, h1, h2]
      rcases key1 e (ρ.2.1 [0, 2] e he).2.2 with rfl | rfl
      · exact Or.inr (Or.inl hval)
      · exact Or.inr (Or.inr hval)
    · have hAC0 : ρ.1 [0, 2] = none := by
        by_contra hc
        rw [hAC'.mp hc] at ha
        exact absurd ha (by decide)
      left
      funext h
      by_cases h1 : h = []
      · subst h1
        rw [ha]
        rfl
      · by_cases h2 : h = [0, 2]
        · subst h2
          rw [hAC0]
          rfl
        · rw [hnone h h1 h2]
          simp [fig93_1RedB, h1]
  have hnil : ∀ x y, (fig93_1Form.reduce (fig93_1Strat1 x y)).1 [] = some (if x then 0 else 1) :=
    fun x y => (fig93_1Form.reduceFn_eq_some _).mpr
      ⟨fig93_1_nt_nil, rfl, ExtensiveGameForm.isConsistent_nil _, rfl⟩
  have hAC : ∀ y, (fig93_1Form.reduce (fig93_1Strat1 true y)).1 [0, 2] =
      some (if y then 4 else 5) := by
    intro y
    refine (fig93_1Form.reduceFn_eq_some _).mpr ⟨fig93_1_nt_AC, rfl, ?_, rfl⟩
    unfold ExtensiveGameForm.IsConsistent
    rw [forall_prefix_concat_iff]
    intro n hn hp hi
    simp only [List.length_cons, List.length_nil] at hn
    interval_cases n
    · rfl
    · exact absurd hi (by decide)
  refine ⟨hclass, fig93_1_isReducedStrategy_redB, fig93_1_isReducedStrategy_redA (Or.inl rfl),
    fig93_1_isReducedStrategy_redA (Or.inr rfl), fun h => ?_, fun h => ?_, fun h => ?_,
    fun y => ?_, ?_, ?_⟩
  · exact absurd (congrFun h []) (by decide)
  · exact absurd (congrFun h []) (by decide)
  · exact absurd (congrFun h [0, 2]) (by decide)
  · rcases hclass (fig93_1Form.reduce (fig93_1Strat1 false y)) with h | h | h
    · exact h
    · exact absurd ((hnil false y).symm.trans (congrFun h [])) (by decide)
    · exact absurd ((hnil false y).symm.trans (congrFun h [])) (by decide)
  · rcases hclass (fig93_1Form.reduce (fig93_1Strat1 true true)) with h | h | h
    · exact absurd ((hnil true true).symm.trans (congrFun h [])) (by decide)
    · exact h
    · exact absurd ((hAC true).symm.trans (congrFun h [0, 2])) (by decide)
  · rcases hclass (fig93_1Form.reduce (fig93_1Strat1 true false)) with h | h | h
    · exact absurd ((hnil true false).symm.trans (congrFun h [])) (by decide)
    · exact absurd ((hAC false).symm.trans (congrFun h [0, 2])) (by decide)
    · exact h

/-! #### Equivalent strategies and the reduced strategic form of Figure 93.1 (claims 6.1.q, s) -/

/-- The strategic form of the game of Figure 93.1 with preferences `r` over `a, b, c, d`. -/
abbrev fig93_1Strategic (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i)) :
    StrategicGame (Fin 2) fig93_1Form.Strategy :=
  (fig93_1Game r hr).strategicForm

/-- Representative sets for Figure 93.1: `T₀` for player 1 and all strategies of player 2. -/
def fig93_1Reps (T₀ : Set (fig93_1Form.Strategy 0)) : ∀ i, Set (fig93_1Form.Strategy i) :=
  prof2 (B := fun i => Set (fig93_1Form.Strategy i)) T₀ Set.univ

variable (r : Fin 2 → Fin 4 → Fin 4 → Prop) (hr : ∀ i, IsPreference (r i))

/-- Player 1's strategies `x y` and `x' y'` in Figure 93.1 are equivalent iff the two rows of
Figure 96.1 are indifferent for both players in each column. -/
theorem fig93_1_equiv1_iff (x y x' y' : Bool) :
    IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 x y) (fig93_1Strat1 x' y') ↔
      ∀ c j, Indifferent (r j) (fig96_1Table x y c) (fig96_1Table x' y' c) := by
  rw [isEquivalentStrategy_zero_iff]
  constructor
  · intro h c j
    have h' := h (fig93_1Strat2 c) j
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.2⟩
  · intro h τ j
    obtain ⟨c, rfl⟩ := fig93_1Strat2_bijective.2 τ
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h c j).1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h c j).2⟩

/-- Player 2's strategies `c` and `c'` in Figure 93.1 are equivalent iff the two columns of
Figure 96.1 are indifferent for both players in each row. -/
theorem fig93_1_equiv2_iff (c c' : Bool) :
    IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 c) (fig93_1Strat2 c') ↔
      ∀ x y j, Indifferent (r j) (fig96_1Table x y c) (fig96_1Table x y c') := by
  rw [isEquivalentStrategy_one_iff]
  constructor
  · intro h x y j
    have h' := h (fig93_1Strat1 x y) j
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mp h'.2⟩
  · intro h σ j
    obtain ⟨⟨x, y⟩, rfl⟩ := fig93_1Strat1_bijective.2 σ
    exact ⟨(fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h x y j).1,
      (fig93_1_pref_iff r hr j _ _ _ _ _ _).mpr (h x y j).2⟩

/-- `BE` and `BF` are always equivalent (both give `d` against `C` and `D`). -/
theorem fig93_1_BE_equiv_BF :
    IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 false true)
      (fig93_1Strat1 false false) :=
  (fig93_1_equiv1_iff r hr _ _ _ _).mpr fun _ j => ⟨(hr j).refl 3, (hr j).refl 3⟩

/-- **Claim** (O&R, §6.1.3, p. 95). Reduced strategies may still be redundant: in Figure 93.1
the strategies `AE` and `AF` are equivalent (Definition 95.1: same payoffs for all players
against every strategy of player 2) iff every player is indifferent between `a` and `b`
(the book's "`a = b`"), although they are different reduced strategies and give different
outcomes against `C`. -/
theorem claim_6_1_q :
    (IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) ↔ ∀ j, Indifferent (r j) 0 1) ∧
      fig93_1Form.reduce (fig93_1Strat1 true true) ≠ fig93_1Form.reduce (fig93_1Strat1 true false) ∧
      fig93_1Form.outcome (prof2 (fig93_1Strat1 true true) (fig93_1Strat2 true)) ≠
        fig93_1Form.outcome (prof2 (fig93_1Strat1 true false) (fig93_1Strat2 true)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [fig93_1_equiv1_iff]
    constructor
    · intro h j
      exact h true j
    · intro h c j
      cases c
      · exact ⟨(hr j).refl 2, (hr j).refl 2⟩
      · exact h j
  · have h1 := congrArg Subtype.val h
    rw [claim_6_1_p.2.2.2.2.2.2.2.2.1, claim_6_1_p.2.2.2.2.2.2.2.2.2] at h1
    exact claim_6_1_p.2.2.2.2.2.2.1 h1
  · have h1 := congrArg (fun z : fig93_1Form.Terminal => fig93_1Label z.1) h
    simp only [figure_96_1] at h1
    exact absurd h1 (by decide)

/-- **Claim** (O&R, §6.1.3, pp. 95-96) with **Figure 96.1**. The strategic form of
Figure 93.1 is the table `fig96_1Table` (rows `AE, AF, BE, BF`, columns `C, D`); `BE` and `BF`
are always equivalent; when no two of `AE`, `AF`, `BE` are equivalent and `C`, `D` are not,
the rows `AE, AF, B` (with `B = BE`) and both columns form a reduced strategic form (Figure 96.1,
right); and if `AE` and `AF` are equivalent (`a ∼ⱼ b` for all `j`, `claim_6_1_q`) player 1 has
only two actions, `AE` and `B`. -/
theorem claim_6_1_s :
    (∀ x y c, fig93_1Label
      (fig93_1Form.outcome (prof2 (fig93_1Strat1 x y) (fig93_1Strat2 c))).1 =
        fig96_1Table x y c) ∧
    IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 false true)
      (fig93_1Strat1 false false) ∧
    (¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true false)
        (fig93_1Strat1 false true) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 true) (fig93_1Strat2 false) →
      IsRepresentativeSet (fig93_1Strategic r hr) (fig93_1Reps
        {fig93_1Strat1 true true, fig93_1Strat1 true false, fig93_1Strat1 false true})) ∧
    (IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) →
      ¬IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 true) (fig93_1Strat2 false) →
      IsRepresentativeSet (fig93_1Strategic r hr) (fig93_1Reps
        {fig93_1Strat1 true true, fig93_1Strat1 false true})) := by
  have E0 := isEquivalentStrategy_equivalence (fig93_1Strategic r hr) 0
  have E1 := isEquivalentStrategy_equivalence (fig93_1Strategic r hr) 1
  have hBF := fig93_1_BE_equiv_BF r hr
  -- player 2: all strategies are representatives when `C` and `D` are not equivalent
  have hp2 : ¬IsEquivalentStrategy (fig93_1Strategic r hr) 1 (fig93_1Strat2 true)
      (fig93_1Strat2 false) → ∀ y y' : fig93_1Form.Strategy 1,
      IsEquivalentStrategy (fig93_1Strategic r hr) 1 y y' → y = y' := by
    intro hCD y y' hyy'
    obtain ⟨c, rfl⟩ := fig93_1Strat2_bijective.2 y
    obtain ⟨c', rfl⟩ := fig93_1Strat2_bijective.2 y'
    cases c <;> cases c'
    · rfl
    · exact absurd (E1.symm hyy') hCD
    · exact absurd hyy' hCD
    · rfl
  refine ⟨figure_96_1, hBF, fun h1 h2 h3 hCD => ?_, fun h1 h2 hCD => ?_⟩
  · apply isRepresentativeSet_of
    · intro i x
      fin_cases i
      · obtain ⟨⟨a, b⟩, rfl⟩ := fig93_1Strat1_bijective.2 x
        cases a <;> cases b
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.symm hBF⟩
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.refl _⟩
        · exact ⟨fig93_1Strat1 true false, by simp [fig93_1Reps], E0.refl _⟩
        · exact ⟨fig93_1Strat1 true true, by simp [fig93_1Reps], E0.refl _⟩
      · exact ⟨x, Set.mem_univ x, E1.refl x⟩
    · intro i y y' hy hy'
      fin_cases i
      · change y ∈ ({fig93_1Strat1 true true, fig93_1Strat1 true false,
          fig93_1Strat1 false true} : Set _) at hy
        change y' ∈ ({fig93_1Strat1 true true, fig93_1Strat1 true false,
          fig93_1Strat1 false true} : Set _) at hy'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
        rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> first
          | exact fun _ => rfl
          | exact fun h => absurd h h1
          | exact fun h => absurd h h2
          | exact fun h => absurd h h3
          | exact fun h => absurd (E0.symm h) h1
          | exact fun h => absurd (E0.symm h) h2
          | exact fun h => absurd (E0.symm h) h3
      · exact hp2 hCD y y'
  · apply isRepresentativeSet_of
    · intro i x
      fin_cases i
      · obtain ⟨⟨a, b⟩, rfl⟩ := fig93_1Strat1_bijective.2 x
        cases a <;> cases b
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.symm hBF⟩
        · exact ⟨fig93_1Strat1 false true, by simp [fig93_1Reps], E0.refl _⟩
        · exact ⟨fig93_1Strat1 true true, by simp [fig93_1Reps], E0.symm h1⟩
        · exact ⟨fig93_1Strat1 true true, by simp [fig93_1Reps], E0.refl _⟩
      · exact ⟨x, Set.mem_univ x, E1.refl x⟩
    · intro i y y' hy hy'
      fin_cases i
      · change y ∈ ({fig93_1Strat1 true true, fig93_1Strat1 false true} : Set _) at hy
        change y' ∈ ({fig93_1Strat1 true true, fig93_1Strat1 false true} : Set _) at hy'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy hy'
        rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> first
          | exact fun _ => rfl
          | exact fun h => absurd h h2
          | exact fun h => absurd (E0.symm h) h2
      · exact hp2 hCD y y'

/-- Payoff profiles for the outcomes `a, b, c, d` of Figure 93.1: those of Figure 104.1
(`a = (0, 0)`, `b = (1, 2)`, `c = (0, 1)`, `d = (2, 1)`) and a variant with `a = b = (1, 1)`,
`c = (0, 0)`, `d = (2, 2)`. -/
def fig93_1ExamplePay (v : Bool) (i : Fin 2) (k : Fin 4) : ℕ :=
  if v then ![![0, 1, 0, 2], ![0, 2, 1, 1]] i k else ![![1, 1, 0, 2], ![1, 1, 0, 2]] i k

/-- The hypotheses of `claim_6_1_s` are satisfiable: with the payoffs of Figure 104.1 no two
of `AE`, `AF`, `BE` are equivalent and neither are `C`, `D`; with `a = b = (1, 1)`,
`c = (0, 0)`, `d = (2, 2)`, `AE ∼ AF` while `AE ≁ BE` and `C ≁ D`. -/
theorem claim_6_1_s_instances :
    (¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 0 (fig93_1Strat1 true false)
        (fig93_1Strat1 false true) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay true i k : ℝ)).1) 1 (fig93_1Strat2 true) (fig93_1Strat2 false)) ∧
    (IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay false i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 true false) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay false i k : ℝ)).1) 0 (fig93_1Strat1 true true)
        (fig93_1Strat1 false true) ∧
      ¬IsEquivalentStrategy (fig93_1Strategic _ fun i => (claim_1_4_b fun k =>
        (fig93_1ExamplePay false i k : ℝ)).1) 1 (fig93_1Strat2 true)
        (fig93_1Strat2 false)) := by
  simp only [fig93_1_equiv1_iff, fig93_1_equiv2_iff, indifferent_utilityPref_iff, Nat.cast_inj]
  decide

/-! ### Figure 96.2 and Example 95.2 -/

/-- The histories of Figure 96.2, with the actions coded `A = 0`, `B = 1`, `L = 2`, `R = 3`. -/
def fig96_2Histories : List (List (Fin 4)) :=
  [[], [0], [1], [0, 2], [0, 3]]

/-- The player function of Figure 96.2: player 1 (`0`) at `∅`, player 2 (`1`) after `A`. -/
def fig96_2Player : List (Fin 4) → Fin 2
  | [] => 0
  | _ :: _ => 1

/-- The game form of Figure 96.2. -/
abbrev fig96_2Form : ExtensiveGameForm (Fin 2) (Fin 4) :=
  ExtensiveGameForm.ofList fig96_2Histories (by decide) (by decide) fig96_2Player

/-- The payoffs of Figure 96.2: `(A, L) ↦ (0, 0)`, `(A, R) ↦ (2, 1)`, `B ↦ (1, 2)`. -/
def fig96_2Pay (i : Fin 2) (k : List (Fin 4)) : ℕ :=
  if k = [0, 3] then (if i = 0 then 2 else 1) else if k = [1] then (if i = 0 then 1 else 2) else 0

/-- The payoff of player `i` at a terminal history of Figure 96.2. -/
def fig96_2Payoff (i : Fin 2) : ActionSeq (Fin 4) → ℕ := Sum.elim (fig96_2Pay i) fun _ => 0

/-- **Example 95.2** (O&R, pp. 95-96). The two-player game of Figure 96.2: player 1 chooses `A`
or `B`; after `A` player 2 chooses `L` or `R`. -/
abbrev fig96_2Game : ExtensiveGame (Fin 2) (Fin 4) where
  form := fig96_2Form
  pref i := UtilityPref fun z => (fig96_2Payoff i z.1 : ℝ)
  isPreference _ := (claim_1_4_b _).1

theorem fig96_2_isNonterminal_iff {h : List (Fin 4)} :
    fig96_2Form.IsNonterminal h ↔ h = [] ∨ h = [0] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ fig96_2Histories, ∀ a, (∃ y ∈ fig96_2Histories, k ++ [a] = y) →
        k = [] ∨ k = [0] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp (fig96_2Form.mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

theorem fig96_2_nt_nil : fig96_2Form.IsNonterminal [] :=
  fig96_2_isNonterminal_iff.mpr (Or.inl rfl)

theorem fig96_2_nt_A : fig96_2Form.IsNonterminal [0] :=
  fig96_2_isNonterminal_iff.mpr (Or.inr rfl)

/-- Player 1's strategy in Figure 96.2: `A` if `x`, else `B`. -/
def fig96_2Strat1 (x : Bool) : fig96_2Form.Strategy 0 :=
  fig96_2Form.ofChoice (fun _ => if x then 0 else 1) fun h hh hp => by
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · revert x
      decide
    · exact absurd hp (by decide)

/-- Player 2's strategy in Figure 96.2: `L` if `y`, else `R`. -/
def fig96_2Strat2 (y : Bool) : fig96_2Form.Strategy 1 :=
  fig96_2Form.ofChoice (fun _ => if y then 2 else 3) fun h hh hp => by
    rcases fig96_2_isNonterminal_iff.mp hh with rfl | rfl
    · exact absurd hp (by decide)
    · revert y
      decide

theorem fig96_2Strat1_bijective : Bijective fig96_2Strat1 := by
  constructor
  · intro x x' h
    have h1 := congrArg (fun σ : fig96_2Form.Strategy 0 => (σ ⟨[], fig96_2_nt_nil, rfl⟩).1) h
    clear h
    revert h1
    simp only [fig96_2Strat1, ExtensiveGameForm.ofChoice]
    revert x x'
    decide
  · intro σ
    have key : ∀ a, (∃ y ∈ fig96_2Histories, [] ++ [a] = y) → a = 0 ∨ a = 1 := by decide
    obtain ⟨x, hx⟩ : ∃ x : Bool, (σ ⟨[], fig96_2_nt_nil, rfl⟩).1 = if x then 0 else 1 := by
      rcases key _ (σ ⟨[], fig96_2_nt_nil, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨x, fig96_2Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig96_2_isNonterminal_iff.mp hk with rfl | rfl
    · exact hx.symm
    · exact absurd hp (by decide)

theorem fig96_2Strat2_bijective : Bijective fig96_2Strat2 := by
  constructor
  · intro y y' h
    have h1 := congrArg (fun σ : fig96_2Form.Strategy 1 => (σ ⟨[0], fig96_2_nt_A, rfl⟩).1) h
    clear h
    revert h1
    simp only [fig96_2Strat2, ExtensiveGameForm.ofChoice]
    revert y y'
    decide
  · intro τ
    have key : ∀ a, (∃ y ∈ fig96_2Histories, [0] ++ [a] = y) → a = 2 ∨ a = 3 := by decide
    obtain ⟨y, hy⟩ : ∃ y : Bool, (τ ⟨[0], fig96_2_nt_A, rfl⟩).1 = if y then 2 else 3 := by
      rcases key _ (τ ⟨[0], fig96_2_nt_A, rfl⟩).2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    refine ⟨y, fig96_2Form.strategy_ext fun k hk hp => ?_⟩
    rcases fig96_2_isNonterminal_iff.mp hk with rfl | rfl
    · exact absurd hp (by decide)
    · exact hy.symm

/-- The terminal history reached under `(x, y)` in Figure 96.2. -/
def fig96_2Path (x y : Bool) : List (Fin 4) :=
  if x then [0, if y then 2 else 3] else [1]

theorem fig96_2Path_isFiniteTerminal (x y : Bool) :
    fig96_2Form.IsFiniteTerminal (fig96_2Path x y) := by
  refine ⟨?_, fun a => ?_⟩
  · change ∃ k ∈ fig96_2Histories, fig96_2Path x y = k
    revert x y
    decide
  · change ¬∃ k ∈ fig96_2Histories, fig96_2Path x y ++ [a] = k
    revert x y a
    decide

/-- The outcome of `(x, y)` in Figure 96.2. -/
theorem fig96_2_outcome (x y : Bool) :
    fig96_2Form.outcome (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y)) =
      ⟨.inl (fig96_2Path x y), fig96_2Path_isFiniteTerminal x y⟩ := by
  apply fig96_2Form.outcome_eq_of_isOutcome
  intro j hj
  cases x <;> cases y <;>
    simp only [fig96_2Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj <;> interval_cases j <;>
    exact ⟨fig96_2_isNonterminal_iff.mpr (by decide), rfl⟩

theorem fig96_2_pref_iff (i : Fin 2) (x y x' y' : Bool) :
    fig96_2Game.strategicForm.pref i (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y))
        (prof2 (fig96_2Strat1 x') (fig96_2Strat2 y')) ↔
      fig96_2Pay i (fig96_2Path x' y') ≤ fig96_2Pay i (fig96_2Path x y) := by
  change ((fig96_2Payoff i (fig96_2Form.outcome _).1 : ℕ) : ℝ) ≤
    (fig96_2Payoff i (fig96_2Form.outcome _).1 : ℕ) ↔ _
  rw [fig96_2_outcome, fig96_2_outcome, Nat.cast_le]
  rfl

/-- **Example 95.2** (O&R, pp. 95-96). The game of Figure 96.2 has exactly two Nash equilibria,
`(A, R)` and `(B, L)`, with payoff profiles `(2, 1)` and `(1, 2)`. -/
theorem example_95_2 :
    (∀ x y, fig96_2Game.IsNashEquilibrium (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y)) ↔
      (x = true ∧ y = false) ∨ (x = false ∧ y = true)) ∧
    (fig96_2Pay 0 (fig96_2Path true false), fig96_2Pay 1 (fig96_2Path true false)) = (2, 1) ∧
    (fig96_2Pay 0 (fig96_2Path false true), fig96_2Pay 1 (fig96_2Path false true)) = (1, 2) := by
  refine ⟨fun x y => ?_, by decide, by decide⟩
  rw [ExtensiveGame.claim_6_1_l, StrategicGame.isNashEquilibrium_prof2_iff]
  have e0 := (fig96_2Strat1_bijective.2.forall (p := fun x' =>
    fig96_2Game.strategicForm.pref 0 (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y))
      (prof2 x' (fig96_2Strat2 y))))
  have e1 := (fig96_2Strat2_bijective.2.forall (p := fun y' =>
    fig96_2Game.strategicForm.pref 1 (prof2 (fig96_2Strat1 x) (fig96_2Strat2 y))
      (prof2 (fig96_2Strat1 x) y')))
  rw [e0, e1]
  simp only [fig96_2_pref_iff]
  clear e0 e1
  revert x y
  decide

/-- **Claim** (O&R, §6.1.3, pp. 95-96). The discussion of Example 95.2: `(B, L)` is a Nash
equilibrium because player 1 obtains `0 < 1` from `A` against `L`, and player 2's choice makes
no difference to the outcome `B`; but after the history `A` player 2 strictly prefers `R` to
`L` (the "threat" `L` is not credible), and player 1 strictly prefers the outcome of `(A, R)`
to the equilibrium outcome `B`. -/
theorem claim_6_1_t :
    Strict (fig96_2Game.strategicForm.pref 0) (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true))
      (prof2 (fig96_2Strat1 true) (fig96_2Strat2 true)) ∧
    fig96_2Form.outcome (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true)) =
      fig96_2Form.outcome (prof2 (fig96_2Strat1 false) (fig96_2Strat2 false)) ∧
    Strict (fig96_2Game.strategicForm.pref 1) (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false))
      (prof2 (fig96_2Strat1 true) (fig96_2Strat2 true)) ∧
    Strict (fig96_2Game.strategicForm.pref 0) (prof2 (fig96_2Strat1 true) (fig96_2Strat2 false))
      (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true)) := by
  refine ⟨?_, by rw [fig96_2_outcome, fig96_2_outcome]; rfl, ?_, ?_⟩ <;>
  · simp only [Strict, fig96_2_pref_iff]
    decide

/-! ### Exercise 94.2: two-by-two strategic forms -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If replacing player `j`'s strategy by `τ` changes the step taken at the nonterminal
history `q`, then `j` moves at `q` and `τ` prescribes a different action there. -/
theorem exists_ne_of_step_update_ne [DecidableEq N] {s : Profile F.Strategy} {j : N}
    {τ : F.Strategy j} {q : List A} (hq : F.IsNonterminal q)
    (h : F.step s q ≠ F.step (update s j τ) q) :
    ∃ hj : F.player q = j, (s j ⟨q, hq, hj⟩).1 ≠ (τ ⟨q, hq, hj⟩).1 := by
  by_cases hj : F.player q = j
  · refine ⟨hj, fun he => h ?_⟩
    subst hj
    rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal _ hq]
    simp only [act, update_self]
    exact congrArg (fun a => q ++ [a]) he
  · exfalso
    apply h
    rw [F.step_of_isNonterminal s hq, F.step_of_isNonterminal _ hq]
    simp only [act, update_of_ne hj]

/-- The key step of Exercise 94.2 [1]. Let `s₁ = (s₋ᵢ, σ)` and `s₂ = (s₋ⱼ, τ)` (`i ≠ j`)
both change the outcome of `s`, the play of `s₁` first leaving that of `s` (at the `m₁`-th
history) before the play of `s₂` does (at the `m₂`-th). If replacing `j`'s strategy by `τ` also
changes the outcome of `s₁`, the history `q₃` where it does differs from the history `q₂` where
`τ` deviates on the play of `s`, so `j` has a third strategy (`τ` at `q₃`, `sⱼ` elsewhere). -/
theorem exists_third_strategy [DecidableEq N] {i j : N} (hij : i ≠ j) (s : Profile F.Strategy)
    (σ : F.Strategy i) (τ : F.Strategy j) {m₁ m₂ : ℕ} (hlt : m₁ < m₂)
    (hm₁ : (∀ k ≤ m₁, F.playFrom s [] k = F.playFrom (update s i σ) [] k) ∧
      F.IsNonterminal (F.playFrom s [] m₁) ∧
      F.step s (F.playFrom s [] m₁) ≠ F.step (update s i σ) (F.playFrom s [] m₁))
    (hm₂ : F.IsNonterminal (F.playFrom s [] m₂) ∧
      F.step s (F.playFrom s [] m₂) ≠ F.step (update s j τ) (F.playFrom s [] m₂))
    (h₃ : F.outcome (update s i σ) ≠ F.outcome (update (update s i σ) j τ)) :
    ∃ τ'' : F.Strategy j, τ'' ≠ s j ∧ τ'' ≠ τ := by
  classical
  obtain ⟨m₃, -, hq₃, hst₃⟩ := F.exists_first_divergence h₃
  obtain ⟨hj₂, hne₂⟩ := F.exists_ne_of_step_update_ne hm₂.1 hm₂.2
  obtain ⟨hj₃, hne₃⟩ := F.exists_ne_of_step_update_ne hq₃ hst₃
  have hsj : update s i σ j = s j := update_of_ne hij.symm σ s
  rw [hsj] at hne₃
  set s₁ := update s i σ with hs₁
  set q₁ := F.playFrom s [] m₁ with hq₁
  set q₂ := F.playFrom s [] m₂ with hq₂
  set q₃ := F.playFrom s₁ [] m₃ with hq₃'
  have hne : q₃ ≠ q₂ := by
    intro e
    have hrs : F.step s q₁ <+: q₂ := by
      rw [hq₁, ← F.playFrom_succ, hq₂]
      exact F.playFrom_prefix s [] (by omega)
    have hr1 : F.step s₁ q₁ = F.playFrom s₁ [] (m₁ + 1) := by
      rw [F.playFrom_succ, ← hm₁.1 m₁ le_rfl]
    have hnt₁ : F.IsNonterminal q₁ := hm₁.2.1
    have l1 : (F.step s q₁).length = q₁.length + 1 := by
      rw [F.step_of_isNonterminal s hnt₁]
      simp
    have l2 : (F.step s₁ q₁).length = q₁.length + 1 := by
      rw [F.step_of_isNonterminal s₁ hnt₁]
      simp
    have hlen : (F.step s q₁).length = (F.step s₁ q₁).length := l1.trans l2.symm
    apply hm₁.2.2
    rcases le_total (m₁ + 1) m₃ with hle | hle
    · have h1 : F.step s₁ q₁ <+: q₂ := by
        rw [← e, hr1]
        exact F.playFrom_prefix s₁ [] hle
      exact (List.prefix_of_prefix_length_le hrs h1 hlen.le).eq_of_length hlen
    · have h1 : q₂ <+: F.step s₁ q₁ := by
        rw [← e, hr1]
        exact F.playFrom_prefix s₁ [] hle
      exact (hrs.trans h1).eq_of_length hlen
  let τ'' : F.Strategy j := fun g => if g.1 = q₃ then τ g else s j g
  refine ⟨τ'', fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun f : F.Strategy j => (f ⟨q₃, hq₃, hj₃⟩).1) h
    simp only [τ'', ↓reduceIte] at h1
    exact hne₃ h1.symm
  · have h1 := congrArg (fun f : F.Strategy j => (f ⟨q₂, hm₂.1, hj₂⟩).1) h
    simp only [τ'', hne.symm, ↓reduceIte] at h1
    exact hne₂ h1

end ExtensiveGameForm

/-- **Exercise 94.2** [1] (O&R, p. 94), "only if". Let `G` be a two-player strategic game in
which each player has two actions, `A₁ = {x₁, x₂}` and `A₂ = {y₁, y₂}`. If `G` is (isomorphic
to) the strategic form of an extensive game with perfect information, then for some `a₁` the
profiles `(a₁, y₁)` and `(a₁, y₂)` are indifferent for both players, or for some `a₂` the
profiles `(x₁, a₂)` and `(x₂, a₂)` are. (The book's `aᵢ' ≠ aᵢ''` is not needed here.) -/
theorem exercise_94_2_1 {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B) (x₁ x₂ : B 0)
    (y₁ y₂ : B 1) (hB0 : ∀ x, x = x₁ ∨ x = x₂) (hB1 : ∀ y, y = y₁ ∨ y = y₂)
    (Γ : ExtensiveGame (Fin 2) A) (hiso : IsIsomorphic Γ.strategicForm G) :
    (∃ x, ∀ i, Indifferent (G.pref i) (prof2 x y₁) (prof2 x y₂)) ∨
      ∃ y, ∀ i, Indifferent (G.pref i) (prof2 x₁ y) (prof2 x₂ y) := by
  obtain ⟨e, he⟩ := hiso
  let F := Γ.form
  have hep : ∀ (σ : F.Strategy 0) (τ : F.Strategy 1),
      (fun j => e j (prof2 (B := F.Strategy) σ τ j)) = prof2 (e 0 σ) (e 1 τ) := by
    intro σ τ
    funext k
    fin_cases k <;> rfl
  have hO : ∀ (σ σ' : F.Strategy 0) (τ τ' : F.Strategy 1),
      F.outcome (prof2 σ τ) = F.outcome (prof2 σ' τ') →
        ∀ i, Indifferent (G.pref i) (prof2 (e 0 σ) (e 1 τ)) (prof2 (e 0 σ') (e 1 τ')) := by
    intro σ σ' τ τ' hst i
    rw [← hep, ← hep]
    refine ⟨(he i _ _).mp ?_, (he i _ _).mp ?_⟩ <;>
    · change Γ.pref i _ _
      rw [hst]
      exact (Γ.isPreference i).refl _
  by_contra hcon
  rw [not_or, not_exists, not_exists] at hcon
  obtain ⟨hrow, hcol⟩ := hcon
  let σ₁ := (e 0).symm x₁
  let σ₂ := (e 0).symm x₂
  let τ₁ := (e 1).symm y₁
  let τ₂ := (e 1).symm y₂
  have hrow' : ∀ σ : F.Strategy 0, F.outcome (prof2 σ τ₁) ≠ F.outcome (prof2 σ τ₂) := by
    intro σ hst
    have := hO σ σ τ₁ τ₂ hst
    simp only [τ₁, τ₂, Equiv.apply_symm_apply] at this
    exact hrow _ this
  have hcol' : ∀ τ : F.Strategy 1, F.outcome (prof2 σ₁ τ) ≠ F.outcome (prof2 σ₂ τ) := by
    intro τ hst
    have := hO σ₁ σ₂ τ τ hst
    simp only [σ₁, σ₂, Equiv.apply_symm_apply] at this
    exact hcol _ this
  -- two strategies only
  have two0 : ∀ σ'' : F.Strategy 0, σ'' = σ₁ ∨ σ'' = σ₂ := by
    intro σ''
    rcases hB0 (e 0 σ'') with h | h
    · exact Or.inl ((e 0).symm_apply_eq.mpr h.symm).symm
    · exact Or.inr ((e 0).symm_apply_eq.mpr h.symm).symm
  have two1 : ∀ τ'' : F.Strategy 1, τ'' = τ₁ ∨ τ'' = τ₂ := by
    intro τ''
    rcases hB1 (e 1 τ'') with h | h
    · exact Or.inl ((e 1).symm_apply_eq.mpr h.symm).symm
    · exact Or.inr ((e 1).symm_apply_eq.mpr h.symm).symm
  set s := prof2 (B := F.Strategy) σ₁ τ₁ with hs
  have hs1 : update s 0 σ₂ = prof2 σ₂ τ₁ := update_prof2_zero _ _ _
  have hs2 : update s 1 τ₂ = prof2 σ₁ τ₂ := update_prof2_one _ _ _
  have hs12 : update (update s 0 σ₂) 1 τ₂ = prof2 σ₂ τ₂ := by
    rw [hs1, update_prof2_one]
  have hs21 : update (update s 1 τ₂) 0 σ₂ = prof2 σ₂ τ₂ := by
    rw [hs2, update_prof2_zero]
  obtain ⟨m₁, hm₁⟩ := F.exists_first_divergence (s := s) (t := update s 0 σ₂)
    (by rw [hs1]; exact hcol' τ₁)
  obtain ⟨m₂, hm₂⟩ := F.exists_first_divergence (s := s) (t := update s 1 τ₂)
    (by rw [hs2]; exact hrow' σ₁)
  obtain ⟨hp₁, -⟩ := F.exists_ne_of_step_update_ne hm₁.2.1 hm₁.2.2
  obtain ⟨hp₂, -⟩ := F.exists_ne_of_step_update_ne hm₂.2.1 hm₂.2.2
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · obtain ⟨τ'', h1, h2⟩ := F.exists_third_strategy (by decide) s σ₂ τ₂ hlt hm₁ hm₂.2
      (by rw [hs12, hs1]; exact hrow' σ₂)
    rcases two1 τ'' with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  · subst heq
    rw [hp₁] at hp₂
    exact absurd hp₂ (by decide)
  · obtain ⟨σ'', h1, h2⟩ := F.exists_third_strategy (by decide) s τ₂ σ₂ hgt hm₂ hm₁.2
      (by rw [hs21, hs2]; exact hcol' τ₂)
    rcases two0 σ'' with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-! #### Exercise 94.2 [2]: the converse construction -/

/-- The histories of the game used in Exercise 94.2 [2]: the first mover chooses `true`
(ending the game) or `false`, after which the second mover chooses `true` or `false`. -/
def ex94_2Histories : List (List Bool) :=
  [[], [true], [false], [false, true], [false, false]]

/-- The player function of the game of Exercise 94.2 [2]: `p` at `∅`, `q` afterwards. -/
def ex94_2Player (p q : Fin 2) : List Bool → Fin 2
  | [] => p
  | _ :: _ => q

/-- The game form of Exercise 94.2 [2]. -/
abbrev ex94_2Form (p q : Fin 2) : ExtensiveGameForm (Fin 2) Bool :=
  ExtensiveGameForm.ofList ex94_2Histories (by decide) (by decide) (ex94_2Player p q)

theorem ex94_2_isNonterminal_iff {p q : Fin 2} {h : List Bool} :
    (ex94_2Form p q).IsNonterminal h ↔ h = [] ∨ h = [false] := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    have key : ∀ k ∈ ex94_2Histories, ∀ a, (∃ y ∈ ex94_2Histories, k ++ [a] = y) →
        k = [] ∨ k = [false] := by decide
    exact key h (ExtensiveGameForm.mem_ofList.mp
      ((ex94_2Form p q).mem_of_append_mem h [a] ha)) a ha
  · rintro (rfl | rfl)
    · exact ⟨true, by change ∃ y ∈ ex94_2Histories, [] ++ [true] = y; decide⟩
    · exact ⟨true, by change ∃ y ∈ ex94_2Histories, [false] ++ [true] = y; decide⟩

theorem ex94_2_nt_nil (p q : Fin 2) : (ex94_2Form p q).IsNonterminal [] :=
  ex94_2_isNonterminal_iff.mpr (Or.inl rfl)

theorem ex94_2_nt_false (p q : Fin 2) : (ex94_2Form p q).IsNonterminal [false] :=
  ex94_2_isNonterminal_iff.mpr (Or.inr rfl)

/-- The first mover's strategy choosing `b` at `∅`. -/
def ex94_2First {p q : Fin 2} (hpq : p ≠ q) (b : Bool) : (ex94_2Form p q).Strategy p :=
  (ex94_2Form p q).ofChoice (fun _ => b) fun h hh hp => by
    rcases ex94_2_isNonterminal_iff.mp hh with rfl | rfl
    · change ∃ y ∈ ex94_2Histories, [] ++ [b] = y
      revert b
      decide
    · exact absurd hp hpq.symm

/-- The second mover's strategy choosing `b` after `false`. -/
def ex94_2Second {p q : Fin 2} (hpq : p ≠ q) (b : Bool) : (ex94_2Form p q).Strategy q :=
  (ex94_2Form p q).ofChoice (fun _ => b) fun h hh hp => by
    rcases ex94_2_isNonterminal_iff.mp hh with rfl | rfl
    · exact absurd hp hpq
    · change ∃ y ∈ ex94_2Histories, [false] ++ [b] = y
      revert b
      decide

theorem ex94_2First_bijective {p q : Fin 2} (hpq : p ≠ q) : Bijective (ex94_2First hpq) := by
  constructor
  · intro b b' h
    exact congrArg (fun σ : (ex94_2Form p q).Strategy p =>
      (σ ⟨[], ex94_2_nt_nil p q, rfl⟩).1) h
  · intro σ
    refine ⟨(σ ⟨[], ex94_2_nt_nil p q, rfl⟩).1,
      (ex94_2Form p q).strategy_ext fun k hk hp => ?_⟩
    rcases ex94_2_isNonterminal_iff.mp hk with rfl | rfl
    · rfl
    · exact absurd hp hpq.symm

theorem ex94_2Second_bijective {p q : Fin 2} (hpq : p ≠ q) : Bijective (ex94_2Second hpq) := by
  constructor
  · intro b b' h
    exact congrArg (fun σ : (ex94_2Form p q).Strategy q =>
      (σ ⟨[false], ex94_2_nt_false p q, rfl⟩).1) h
  · intro σ
    refine ⟨(σ ⟨[false], ex94_2_nt_false p q, rfl⟩).1,
      (ex94_2Form p q).strategy_ext fun k hk hp => ?_⟩
    rcases ex94_2_isNonterminal_iff.mp hk with rfl | rfl
    · exact absurd hp hpq
    · rfl

/-- The terminal history reached when the first mover chooses `a` and the second `b`. -/
def ex94_2Path (a b : Bool) : List Bool := if a then [true] else [false, b]

theorem ex94_2Path_isFiniteTerminal (p q : Fin 2) (a b : Bool) :
    (ex94_2Form p q).IsFiniteTerminal (ex94_2Path a b) := by
  refine ⟨?_, fun c => ?_⟩
  · change ∃ k ∈ ex94_2Histories, ex94_2Path a b = k
    revert a b
    decide
  · change ¬∃ k ∈ ex94_2Histories, ex94_2Path a b ++ [c] = k
    revert a b c
    decide

theorem ex94_2_outcome {p q : Fin 2} (hpq : p ≠ q) (s : Profile (ex94_2Form p q).Strategy)
    {a b : Bool} (ha : s p = ex94_2First hpq a) (hb : s q = ex94_2Second hpq b) :
    (ex94_2Form p q).outcome s = ⟨.inl (ex94_2Path a b), ex94_2Path_isFiniteTerminal p q a b⟩ := by
  apply (ex94_2Form p q).outcome_eq_of_isOutcome
  have h0 : ∀ hn, (ex94_2Form p q).act s [] hn = a := fun hn => by
    change (s p ⟨[], hn, rfl⟩).1 = a
    rw [ha]
    rfl
  have h1 : ∀ hn, (ex94_2Form p q).act s [false] hn = b := fun hn => by
    change (s q ⟨[false], hn, rfl⟩).1 = b
    rw [hb]
    rfl
  intro j hj
  cases a
  · simp only [ex94_2Path, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] at hj
    interval_cases j
    · exact ⟨ex94_2_nt_nil p q, h0 _⟩
    · exact ⟨ex94_2_nt_false p q, h1 _⟩
  · simp only [ex94_2Path, ↓reduceIte, List.length_cons, List.length_nil] at hj
    interval_cases j
    exact ⟨ex94_2_nt_nil p q, h0 _⟩

/-- The profile of `G` attached to a terminal history of the game of Exercise 94.2 [2]: `u`
after `[true]`, `v b` after `[false, b]`. -/
def ex94_2Prof {B : Fin 2 → Type*} (u : Profile B) (v : Bool → Profile B) :
    ActionSeq Bool → Profile B
  | .inl [false, b] => v b
  | _ => u

/-- The extensive game whose terminal histories are ranked as the profiles of `G` they are
attached to by `g`. -/
abbrev gameOfProfiles {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (F : ExtensiveGameForm (Fin 2) A) (g : F.Terminal → Profile B) : ExtensiveGame (Fin 2) A where
  form := F
  pref i z z' := G.pref i (g z) (g z')
  isPreference i := (claim_2_1_b g (G.isPreference i)).1

/-- If the profile attached to the outcome of every `s` is indifferent, for every player, to
the image of `s` under bijections `e`, the strategic form of `gameOfProfiles G F g` is
isomorphic to `G`. -/
theorem isIsomorphic_gameOfProfiles {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B)
    (F : ExtensiveGameForm (Fin 2) A) (g : F.Terminal → Profile B) (e : ∀ i, F.Strategy i ≃ B i)
    (h : ∀ s k, Indifferent (G.pref k) (g (F.outcome s)) fun j => e j (s j)) :
    IsIsomorphic (gameOfProfiles G F g).strategicForm G := by
  refine ⟨e, fun i s t => ?_⟩
  change G.pref i (g (F.outcome s)) (g (F.outcome t)) ↔ _
  have T := (G.isPreference i).trans
  exact ⟨fun h' => T _ _ _ (T _ _ _ (h s i).2 h') (h t i).1,
    fun h' => T _ _ _ (T _ _ _ (h s i).1 h') (h t i).2⟩

/-- The bijection `Bool ≃ X` onto a two-element set `{x, y}` (`true ↦ x`). -/
noncomputable def boolEquivPair {X : Type*} (x y : X) (hxy : x ≠ y) (hall : ∀ z, z = x ∨ z = y) :
    Bool ≃ X :=
  Equiv.ofBijective (fun b => if b then x else y) ⟨fun b b' h => by
    cases b <;> cases b' <;> simp_all [eq_comm], fun z => by
    rcases hall z with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩⟩

/-- **Exercise 94.2** [2] (O&R, p. 94), "if". Let `G` be a two-player strategic game with
`A₁ = {x₁, x₂}`, `A₂ = {y₁, y₂}`, `x₁ ≠ x₂`, `y₁ ≠ y₂`. If for some `a₁` the profiles
`(a₁, y₁)`, `(a₁, y₂)` are indifferent for both players, or for some `a₂` the profiles
`(x₁, a₂)`, `(x₂, a₂)` are, then `G` is (isomorphic to) the strategic form of an extensive game
with perfect information: in the first case player 1 chooses `a₁` (ending the game) or the
other action (after which player 2 chooses); in the second the roles are exchanged. -/
theorem exercise_94_2_2 {B : Fin 2 → Type*} (G : StrategicGame (Fin 2) B) (x₁ x₂ : B 0)
    (y₁ y₂ : B 1) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (hB0 : ∀ x, x = x₁ ∨ x = x₂)
    (hB1 : ∀ y, y = y₁ ∨ y = y₂)
    (h : (∃ x, ∀ i, Indifferent (G.pref i) (prof2 x y₁) (prof2 x y₂)) ∨
      ∃ y, ∀ i, Indifferent (G.pref i) (prof2 x₁ y) (prof2 x₂ y)) :
    ∃ Γ : ExtensiveGame (Fin 2) Bool, IsIsomorphic Γ.strategicForm G := by
  have irefl : ∀ (a : Profile B) k, Indifferent (G.pref k) a a :=
    fun a k => ⟨(G.isPreference k).refl a, (G.isPreference k).refl a⟩
  rcases h with ⟨x, hxi⟩ | ⟨y, hyi⟩
  · -- player 1 moves first: `x` ends the game, the other action `x'` lets player 2 choose
    obtain ⟨x', hx', hall⟩ : ∃ x', x ≠ x' ∧ ∀ z, z = x ∨ z = x' := by
      rcases hB0 x with rfl | rfl
      · exact ⟨x₂, hx, hB0⟩
      · exact ⟨x₁, hx.symm, fun z => (hB0 z).symm⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let F := ex94_2Form 0 1
    let g : F.Terminal → Profile B := fun z =>
      ex94_2Prof (prof2 x y₁) (fun b => prof2 x' (if b then y₁ else y₂)) z.1
    let e₀ : F.Strategy 0 ≃ B 0 :=
      (Equiv.ofBijective _ (ex94_2First_bijective h01)).symm.trans (boolEquivPair x x' hx' hall)
    let e₁ : F.Strategy 1 ≃ B 1 :=
      (Equiv.ofBijective _ (ex94_2Second_bijective h01)).symm.trans
        (boolEquivPair y₁ y₂ hy hB1)
    refine ⟨gameOfProfiles G F g, isIsomorphic_gameOfProfiles G F g
      (prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁) fun s k => ?_⟩
    obtain ⟨a, ha⟩ := (ex94_2First_bijective h01).2 (s 0)
    obtain ⟨b, hb⟩ := (ex94_2Second_bijective h01).2 (s 1)
    have hes : (fun j => prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁ j (s j)) =
        prof2 (if a then x else x') (if b then y₁ else y₂) := by
      funext j
      fin_cases j
      · change e₀ (s 0) = _
        rw [← ha]
        simp only [e₀, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
      · change e₁ (s 1) = _
        rw [← hb]
        simp only [e₁, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
    rw [hes, show g (F.outcome s) = ex94_2Prof (prof2 x y₁)
      (fun b => prof2 x' (if b then y₁ else y₂)) (.inl (ex94_2Path a b)) by
        rw [ex94_2_outcome h01 s ha.symm hb.symm]]
    cases a <;> cases b
    · exact irefl _ k
    · exact irefl _ k
    · exact hxi k
    · exact irefl _ k
  · -- player 2 moves first: `y` ends the game, the other action `y'` lets player 1 choose
    obtain ⟨y', hy', hall⟩ : ∃ y', y ≠ y' ∧ ∀ z, z = y ∨ z = y' := by
      rcases hB1 y with rfl | rfl
      · exact ⟨y₂, hy, hB1⟩
      · exact ⟨y₁, hy.symm, fun z => (hB1 z).symm⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    let F := ex94_2Form 1 0
    let g : F.Terminal → Profile B := fun z =>
      ex94_2Prof (prof2 x₁ y) (fun b => prof2 (if b then x₁ else x₂) y') z.1
    let e₀ : F.Strategy 0 ≃ B 0 :=
      (Equiv.ofBijective _ (ex94_2Second_bijective h10)).symm.trans
        (boolEquivPair x₁ x₂ hx hB0)
    let e₁ : F.Strategy 1 ≃ B 1 :=
      (Equiv.ofBijective _ (ex94_2First_bijective h10)).symm.trans (boolEquivPair y y' hy' hall)
    refine ⟨gameOfProfiles G F g, isIsomorphic_gameOfProfiles G F g
      (prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁) fun s k => ?_⟩
    obtain ⟨a, ha⟩ := (ex94_2First_bijective h10).2 (s 1)
    obtain ⟨b, hb⟩ := (ex94_2Second_bijective h10).2 (s 0)
    have hes : (fun j => prof2 (B := fun i => F.Strategy i ≃ B i) e₀ e₁ j (s j)) =
        prof2 (if b then x₁ else x₂) (if a then y else y') := by
      funext j
      fin_cases j
      · change e₀ (s 0) = _
        rw [← hb]
        simp only [e₀, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
      · change e₁ (s 1) = _
        rw [← ha]
        simp only [e₁, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
        rfl
    rw [hes, show g (F.outcome s) = ex94_2Prof (prof2 x₁ y)
      (fun b => prof2 (if b then x₁ else x₂) y') (.inl (ex94_2Path a b)) by
        rw [ex94_2_outcome h10 s ha.symm hb.symm]]
    cases a <;> cases b
    · exact irefl _ k
    · exact irefl _ k
    · exact hyi k
    · exact irefl _ k

/-- **Exercise 94.2** (O&R, p. 94). A two-player strategic game in which each player has two
(distinct) actions is isomorphic to the strategic form of an extensive game with perfect
information iff one row or one column is indifferent for both players. -/
theorem exercise_94_2 {B : Fin 2 → Type} (G : StrategicGame (Fin 2) B) (x₁ x₂ : B 0)
    (y₁ y₂ : B 1) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) (hB0 : ∀ x, x = x₁ ∨ x = x₂)
    (hB1 : ∀ y, y = y₁ ∨ y = y₂) :
    (∃ (A : Type) (Γ : ExtensiveGame (Fin 2) A), IsIsomorphic Γ.strategicForm G) ↔
      (∃ x, ∀ i, Indifferent (G.pref i) (prof2 x y₁) (prof2 x y₂)) ∨
        ∃ y, ∀ i, Indifferent (G.pref i) (prof2 x₁ y) (prof2 x₂ y) := by
  constructor
  · rintro ⟨A, Γ, hΓ⟩
    exact exercise_94_2_1 G x₁ x₂ y₁ y₂ hB0 hB1 Γ hΓ
  · intro h
    obtain ⟨Γ, hΓ⟩ := exercise_94_2_2 G x₁ x₂ y₁ y₂ hx hy hB0 hB1 h
    exact ⟨Bool, Γ, hΓ⟩

/-- An instance of the hypotheses of Exercise 94.2 [1]: the strategic form of Figure 96.2 is
(isomorphic to) the strategic form of an extensive game, each player having two strategies;
the condition holds with the row `B`. -/
theorem exercise_94_2_instance :
    IsIsomorphic fig96_2Game.strategicForm fig96_2Game.strategicForm ∧
      ∀ i, Indifferent (fig96_2Game.strategicForm.pref i)
        (prof2 (fig96_2Strat1 false) (fig96_2Strat2 true))
        (prof2 (fig96_2Strat1 false) (fig96_2Strat2 false)) := by
  refine ⟨⟨fun i => Equiv.refl _, fun i a b => Iff.rfl⟩, fun i => ?_⟩
  simp only [Indifferent, fig96_2_pref_iff]
  revert i
  decide

end OR.PerfectInformation
