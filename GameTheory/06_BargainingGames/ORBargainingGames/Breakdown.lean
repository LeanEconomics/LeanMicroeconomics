/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORBargainingGames.SplitThePie
import ORPerfectInformation.Extensions

/-!
# A model in which there is a risk of breakdown (O&R §7.4.4, pp. 129-130)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 7, §7.4.4 "A Model in Which There Is
a Risk of Breakdown" (pp. 129-130).

* **The game** (pp. 129-130): actions `BkAct X` (the actions of the alternating offers game and
  chance's `C`, `B`), the histories of types I-III, V, VI (`IsBkHist`, `isBkHist_concat`) and IV
  (`bk_infinite_history`), the player function `bkPlayer` (`none` = chance), the game form with
  chance moves `bkForm X α` (project 05's `ChanceGameForm`; `α : BkProb = (0, 1)`).
* **The outcome lottery** (infinite horizon): project 05's `outcomeLottery` is defined through a
  finite horizon bound, so we construct the lottery over terminal histories reached from `g`
  directly: the number of continuations before the first breakdown is geometric (`bkGeom`), and
  given it the play is deterministic (`fillBk`); `bkLottery`. It agrees with project 05's step
  lotteries: `bkLottery_eq_bind_stepLottery`, `bkLottery_eq_bind_playLottery`. Infinite
  histories have probability `0` (`claim_7_4_k`), so `D` need not be ranked
  (`claim_7_4_k_rank`).
* **Preferences and SPE** (p. 130): von Neumann-Morgenstern utilities of the agreement reached,
  `uᵢ(B) = 0` (`bkPay`, `bkExpect`, `bkGame`, a project 05 `ChanceGame`); `BkIsSPE`.
* **The bridge** `bkIsSPE_iff`: `s` is an SPE iff `toAlt s` is an SPE of the bargaining game of
  alternating offers with preferences represented by `(1 − α)ᵗ uᵢ(x)` — the risk of breakdown
  is a common discount factor `δ = 1 − α`. Its proof computes expected payoffs from the outcome
  calculus `bkOutSpec_main` (`bkExpect_brounds`, `bkExpect_bpropose`).
* **Exercise 130.2**: `exercise_130_2` (via Proposition 122.1 through the bridge), instances
  `exercise_130_2_splitThePie`, `exercise_130_2_linear`.
* **The example** (p. 130): `claim_7_4_l` (split-the-pie with concave continuous `wᵢ`, via MWG
  Exercise 22.E.11(a) with `δ = 1 − α`), `claim_7_4_l_printed_false` (without continuity there
  may be no solution of (130.1)).
* **The limit `α → 0`** (forward reference to §15.4): `claim_7_4_m`, the solutions of (130.1)
  converge to the Nash bargaining solution (MWG Exercise 22.E.11(b) with `δ = 1 − α`).

## Departures

* `D` (type IV) is given utility `0`; this is irrelevant (`claim_7_4_k_rank`).
* Subgame perfection uses the infinite-horizon lottery `bkLottery` in place of project 05's
  finite-horizon `outcomeLottery` (otherwise it is project 05's `ChanceGame.IsSubgamePerfect`).
* Exercise 130.2 is proved under the analogs `BkHyp` of the corrected hypotheses of Proposition
  122.1 (`RubinsteinHyp`: continuity, `X` connected with two agreements, A2, A3 and the frontier
  hypothesis) together with the book's: `uᵢ ≥ 0`, `uᵢ(B) = 0` and a unique pair of efficient
  agreements satisfying (130.1).
* The example of p. 130 needs `wᵢ` continuous (`claim_7_4_l_printed_false`).
-/

namespace OR.BargainingGames

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation

variable {X : Type*}

/-! ### Histories of the game with a risk of breakdown -/

/-- The actions of the bargaining game with a risk of breakdown: `Sum.inl a` for an action `a`
of the bargaining game of alternating offers (a proposal `Sum.inl x`, `A = Sum.inr true`,
`R = Sum.inr false`), and chance's actions `C = Sum.inr false` (bargaining continues) and
`B = Sum.inr true` (breakdown). -/
abbrev BkAct (X : Type*) : Type _ := (X ⊕ Bool) ⊕ Bool

/-- The rounds `(x⁰, R, C, x¹, R, C, …, xᵗ, R, C)` of rejected proposals in the game with a
risk of breakdown (each `R` of `rounds` followed by chance's `C`). -/
def brounds : List X → List (BkAct X)
  | [] => []
  | x :: xs => Sum.inl (Sum.inl x) :: Sum.inl (Sum.inr false) :: Sum.inr false :: brounds xs

@[simp] theorem brounds_nil : brounds ([] : List X) = [] := rfl

@[simp] theorem brounds_cons (x : X) (xs : List X) :
    brounds (x :: xs) =
      Sum.inl (Sum.inl x) :: Sum.inl (Sum.inr false) :: Sum.inr false :: brounds xs := rfl

@[simp] theorem length_brounds (xs : List X) : (brounds xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [brounds_cons, List.length_cons, ih]; ring

theorem brounds_concat (xs : List X) (x : X) :
    brounds (xs ++ [x]) =
      brounds xs ++ [Sum.inl (Sum.inl x), Sum.inl (Sum.inr false), Sum.inr false] := by
  induction xs with
  | nil => rfl
  | cons y xs ih => simp [ih]

/-- **Definition** (O&R, §7.4.4, pp. 129-130), the finite histories: those of type I
`(x⁰, R, C, …, xᵗ⁻¹, R, C)`, type II `(…, xᵗ)`, type III `(…, xᵗ, A)`, type V `(…, xᵗ, R)`
(after which chance moves) and type VI `(…, xᵗ, R, B)` (breakdown). The infinite histories
(type IV) are project 05's `IsInfiniteHistory`. -/
def IsBkHist (g : List (BkAct X)) : Prop :=
  ∃ xs, g = brounds xs ∨ ∃ y, g = brounds xs ++ [Sum.inl (Sum.inl y)] ∨
    g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)] ∨
    g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ∨
    g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true]

theorem isBkHist_cons3 (x : X) {g : List (BkAct X)} (hg : IsBkHist g) :
    IsBkHist (Sum.inl (Sum.inl x) :: Sum.inl (Sum.inr false) :: Sum.inr false :: g) := by
  obtain ⟨xs, rfl | ⟨y, rfl | rfl | rfl | rfl⟩⟩ := hg
  · exact ⟨x :: xs, Or.inl rfl⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inl rfl⟩⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inr (Or.inl rfl)⟩⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · exact ⟨x :: xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inr rfl))⟩⟩

/-- The tails of the finite histories after `brounds xs`: prefixes of `(y, R, B)` or `(y, A)`. -/
def IsBkTail (t : List (BkAct X)) : Prop :=
  ∃ y, t <+: [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true] ∨
    t <+: [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)]

theorem isBkTail_prefix {p t : List (BkAct X)} (hp : p <+: t) (ht : IsBkTail t) :
    IsBkTail p := by
  obtain ⟨y, ht | ht⟩ := ht
  · exact ⟨y, Or.inl (hp.trans ht)⟩
  · exact ⟨y, Or.inr (hp.trans ht)⟩

/-- The tails are histories (with `xs = []`). -/
theorem isBkHist_of_isBkTail {t : List (BkAct X)} (ht : IsBkTail t) : IsBkHist t := by
  obtain ⟨y, ht | ht⟩ := ht
  · rcases List.prefix_cons_iff.mp ht with rfl | ⟨t₁, rfl, h₁⟩
    · exact ⟨[], Or.inl rfl⟩
    rcases List.prefix_cons_iff.mp h₁ with rfl | ⟨t₂, rfl, h₂⟩
    · exact ⟨[], Or.inr ⟨y, Or.inl rfl⟩⟩
    rcases List.prefix_cons_iff.mp h₂ with rfl | ⟨t₃, rfl, h₃⟩
    · exact ⟨[], Or.inr ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    rw [List.prefix_nil.mp h₃]
    exact ⟨[], Or.inr ⟨y, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  · rcases List.prefix_cons_iff.mp ht with rfl | ⟨t₁, rfl, h₁⟩
    · exact ⟨[], Or.inl rfl⟩
    rcases List.prefix_cons_iff.mp h₁ with rfl | ⟨t₂, rfl, h₂⟩
    · exact ⟨[], Or.inr ⟨y, Or.inl rfl⟩⟩
    rw [List.prefix_nil.mp h₂]
    exact ⟨[], Or.inr ⟨y, Or.inr (Or.inl rfl)⟩⟩

theorem isBkHist_of_prefix_brounds {t : List (BkAct X)} (ht : IsBkTail t) :
    ∀ (xs : List X) {p : List (BkAct X)}, p <+: brounds xs ++ t → IsBkHist p
  | [], _, hp => isBkHist_of_isBkTail (isBkTail_prefix hp ht)
  | x :: xs, p, hp => by
    simp only [brounds_cons, List.cons_append] at hp
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨p₁, rfl, hp₁⟩
    · exact ⟨[], Or.inl rfl⟩
    rcases List.prefix_cons_iff.mp hp₁ with rfl | ⟨p₂, rfl, hp₂⟩
    · exact ⟨[], Or.inr ⟨x, Or.inl rfl⟩⟩
    rcases List.prefix_cons_iff.mp hp₂ with rfl | ⟨p₃, rfl, hp₃⟩
    · exact ⟨[], Or.inr ⟨x, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    exact isBkHist_cons3 x (isBkHist_of_prefix_brounds ht xs hp₃)

theorem isBkHist_of_prefix {p g : List (BkAct X)} (hp : p <+: g) (hg : IsBkHist g) :
    IsBkHist p := by
  obtain ⟨xs, rfl | ⟨y, rfl | rfl | rfl | rfl⟩⟩ := hg
  · rcases xs with _ | ⟨x, xs⟩
    · rw [brounds_nil, List.prefix_nil] at hp
      exact ⟨[], Or.inl hp⟩
    · exact isBkHist_of_prefix_brounds (t := []) ⟨x, Or.inl List.nil_prefix⟩ _
        (by rw [List.append_nil]; exact hp)
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inl (by simp)⟩ xs hp
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inr (List.prefix_refl _)⟩ xs hp
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inl (by simp)⟩ xs hp
  · exact isBkHist_of_prefix_brounds ⟨y, Or.inl (List.prefix_refl _)⟩ xs hp

theorem brounds_injective : Function.Injective (brounds : List X → List (BkAct X)) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    rcases ys with _ | ⟨y, ys⟩
    · rfl
    · simp at h
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · simp at h
    · simp only [brounds_cons, List.cons.injEq, Sum.inl.injEq] at h
      rw [h.1, ih h.2.2.2]

/-- Two histories `brounds xs ++ l` and `brounds ys ++ l'` with the same number of rounds agree
in their rounds and their tails. -/
theorem brounds_append_eq {xs ys : List X} {l l' : List (BkAct X)}
    (h : brounds xs ++ l = brounds ys ++ l') (hlen : xs.length = ys.length) :
    xs = ys ∧ l = l' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
  exact ⟨brounds_injective h1, h2⟩

/-- The same with short tails: the number of rounds is determined by the length. -/
theorem brounds_append_eq_short {xs ys : List X} {l l' : List (BkAct X)}
    (h : brounds xs ++ l = brounds ys ++ l') (hl : l.length < 3) (hl' : l'.length < 3) :
    xs = ys ∧ l = l' := by
  have e := congrArg List.length h
  simp only [List.length_append, length_brounds] at e
  exact brounds_append_eq h (by omega)

/-! ### The game form (O&R §7.4.4, pp. 129-130) -/

/-- Chance's action `C` (bargaining continues), as an indicator. -/
def isCont : BkAct X → Bool
  | Sum.inr false => true
  | _ => false

/-- The number of `C`s in a history: the number of the current period. -/
def cntC (g : List (BkAct X)) : ℕ := g.countP isCont

theorem cntC_append (g g' : List (BkAct X)) : cntC (g ++ g') = cntC g + cntC g' :=
  List.countP_append

@[simp] theorem cntC_inl (a : X ⊕ Bool) : cntC [(Sum.inl a : BkAct X)] = 0 := rfl

@[simp] theorem cntC_cont : cntC [(Sum.inr false : BkAct X)] = 1 := rfl

@[simp] theorem cntC_break : cntC [(Sum.inr true : BkAct X)] = 0 := rfl

@[simp] theorem cntC_round (a b : X ⊕ Bool) :
    cntC [(Sum.inl a : BkAct X), Sum.inl b, Sum.inr false] = 1 := rfl

@[simp] theorem cntC_pair (a b : X ⊕ Bool) : cntC [(Sum.inl a : BkAct X), Sum.inl b] = 0 :=
  rfl

@[simp] theorem cntC_brounds (xs : List X) : cntC (brounds xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [brounds_cons, show ∀ (a b c : BkAct X) (l : List (BkAct X)), a :: b :: c :: l =
      [a] ++ [b] ++ [c] ++ l from fun _ _ _ _ => rfl, cntC_append, cntC_append, cntC_append, ih]
    simp only [cntC_inl, cntC_cont, List.length_cons]
    omega

/-- The player function of the game with a risk of breakdown (O&R, §7.4.4, p. 129; `none` is
chance): after a history of type I in period `t` (`t` = the number of `C`s) the proposer of
period `t`, after a type II history the responder of period `t`, and after a type V history
(ending in `R`) chance. -/
def bkPlayer (g : List (BkAct X)) : Option (Fin 2) :=
  match g.getLast? with
  | some (Sum.inl (Sum.inr false)) => none
  | some (Sum.inl (Sum.inl _)) => some (responderAt (cntC g))
  | _ => some (proposerAt (cntC g))

theorem bkPlayer_brounds (xs : List X) : bkPlayer (brounds xs) = some (proposerAt xs.length) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
  · rfl
  · simp [bkPlayer, List.concat_eq_append, brounds_concat, cntC_append]

theorem bkPlayer_propose (xs : List X) (y : X) :
    bkPlayer (brounds xs ++ [Sum.inl (Sum.inl y)]) = some (responderAt xs.length) := by
  simp [bkPlayer, cntC_append]

theorem bkPlayer_reject (xs : List X) (y : X) :
    bkPlayer (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)]) = none := by
  simp [bkPlayer]

/-- **Definition** (O&R, §7.4.4, pp. 129-130). The extensive game form (with perfect information
and chance moves) of the bargaining game of alternating offers in which, after each rejection,
chance ends the game (`B`) or lets bargaining continue (`C`): histories `IsBkHist`, player
function `bkPlayer` (`none` = chance). -/
def bkTree (X : Type*) : ExtensiveGameForm (Option (Fin 2)) (BkAct X) where
  H := {g | IsBkHist g}
  nil_mem := ⟨[], Or.inl rfl⟩
  mem_of_append_mem h h' hm := isBkHist_of_prefix (List.prefix_append h h') hm
  player := bkPlayer

@[simp] theorem bkTree_player (g : List (BkAct X)) : (bkTree X).player g = bkPlayer g := rfl

theorem mem_bkTree_H {g : List (BkAct X)} : g ∈ (bkTree X).H ↔ IsBkHist g := Iff.rfl

theorem brounds_mem (xs : List X) : brounds xs ∈ (bkTree X).H := ⟨xs, Or.inl rfl⟩

theorem bpropose_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y)] ∈ (bkTree X).H := ⟨xs, Or.inr ⟨y, Or.inl rfl⟩⟩

theorem baccept_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)] ∈ (bkTree X).H :=
  ⟨xs, Or.inr ⟨y, Or.inr (Or.inl rfl)⟩⟩

theorem breject_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ∈ (bkTree X).H :=
  ⟨xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩⟩

theorem bbreak_mem (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true] ∈ (bkTree X).H :=
  ⟨xs, Or.inr ⟨y, Or.inr (Or.inr (Or.inr rfl))⟩⟩

theorem brespond_mem (xs : List X) (y : X) (b : Bool) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr b)] ∈ (bkTree X).H := by
  cases b
  · exact breject_mem xs y
  · exact baccept_mem xs y

theorem bcont_eq (xs : List X) (y : X) :
    brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr false] =
      brounds (xs ++ [y]) :=
  (brounds_concat xs y).symm

/-- The one-step extensions of a history: after type V chance moves (`C` or `B`), after type I
a proposal, after type II a response. -/
theorem isBkHist_concat {g : List (BkAct X)} {a : BkAct X} (h : IsBkHist (g ++ [a])) :
    (∃ xs y, g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ∧
        (a = Sum.inr false ∨ a = Sum.inr true)) ∨
      (∃ xs y, g = brounds xs ∧ a = Sum.inl (Sum.inl y)) ∨
      ∃ xs y b, g = brounds xs ++ [Sum.inl (Sum.inl y)] ∧ a = Sum.inl (Sum.inr b) := by
  obtain ⟨xs, e | ⟨y, e | e | e | e⟩⟩ := h
  · rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, rfl⟩
    · simp at e
    · rw [List.concat_eq_append, brounds_concat, show ∀ (l : List (BkAct X)) (p q r : BkAct X),
        l ++ [p, q, r] = (l ++ [p, q]) ++ [r] from fun _ _ _ _ => by simp] at e
      obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
      exact Or.inl ⟨ys, y, rfl, Or.inl (List.singleton_inj.mp ha)⟩
  · obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inr (Or.inl ⟨xs, y, rfl, List.singleton_inj.mp ha⟩)
  · rw [show ∀ (l : List (BkAct X)) (p q : BkAct X), l ++ [p, q] = (l ++ [p]) ++ [q] from
      fun _ _ _ => by simp] at e
    obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inr (Or.inr ⟨xs, y, true, rfl, List.singleton_inj.mp ha⟩)
  · rw [show ∀ (l : List (BkAct X)) (p q : BkAct X), l ++ [p, q] = (l ++ [p]) ++ [q] from
      fun _ _ _ => by simp] at e
    obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inr (Or.inr ⟨xs, y, false, rfl, List.singleton_inj.mp ha⟩)
  · rw [show ∀ (l : List (BkAct X)) (p q r : BkAct X), l ++ [p, q, r] = (l ++ [p, q]) ++ [r]
      from fun _ _ _ _ => by simp] at e
    obtain ⟨rfl, ha⟩ := List.append_inj' e rfl
    exact Or.inl ⟨xs, y, rfl, Or.inr (List.singleton_inj.mp ha)⟩

/-- After a history of type I the mover proposes an agreement. -/
theorem brounds_ext {xs : List X} {a : BkAct X} (h : brounds xs ++ [a] ∈ (bkTree X).H) :
    ∃ y, a = Sum.inl (Sum.inl y) := by
  rcases isBkHist_concat h with ⟨ys, y, e, -⟩ | ⟨ys, y, -, rfl⟩ | ⟨ys, y, b, e, -⟩
  · have := (brounds_append_eq_short (l := []) (by simpa using e) (by simp) (by simp)).2
    simp at this
  · exact ⟨y, rfl⟩
  · have := (brounds_append_eq_short (l := []) (by simpa using e) (by simp) (by simp)).2
    simp at this

/-- After a history of type II the mover accepts or rejects. -/
theorem bpropose_ext {xs : List X} {y : X} {a : BkAct X}
    (h : brounds xs ++ [Sum.inl (Sum.inl y)] ++ [a] ∈ (bkTree X).H) :
    ∃ b, a = Sum.inl (Sum.inr b) := by
  rcases isBkHist_concat h with ⟨ys, y', e, -⟩ | ⟨ys, y', e, -⟩ | ⟨ys, y', b, -, rfl⟩
  · have := (brounds_append_eq_short e (by simp) (by simp)).2
    simp at this
  · have := (brounds_append_eq_short (l' := []) (by simpa using e) (by simp) (by simp)).2
    simp at this
  · exact ⟨b, rfl⟩

/-- A history of type III (an acceptance) is terminal. -/
theorem baccept_terminal (xs : List X) (y : X) :
    (bkTree X).IsFiniteTerminal (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)]) := by
  refine ⟨baccept_mem xs y, fun a h => ?_⟩
  rcases isBkHist_concat h with ⟨ys, y', e, -⟩ | ⟨ys, y', e, -⟩ | ⟨ys, y', b, e, -⟩
  · have := (brounds_append_eq_short e (by simp) (by simp)).2
    simp at this
  · have := (brounds_append_eq_short (l' := []) (by simpa using e) (by simp) (by simp)).2
    simp at this
  · have := (brounds_append_eq_short e (by simp) (by simp)).2
    simp at this

/-- A history of type VI (a breakdown) is terminal. -/
theorem bbreak_terminal (xs : List X) (y : X) :
    (bkTree X).IsFiniteTerminal
      (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true]) := by
  refine ⟨bbreak_mem xs y, fun a h => ?_⟩
  rcases isBkHist_concat h with ⟨ys, y', e, -⟩ | ⟨ys, y', e, -⟩ | ⟨ys, y', b, e, -⟩
  · have := congrArg List.length e
    simp only [List.length_append, length_brounds, List.length_cons, List.length_nil] at this
    omega
  · rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
    · simp at e
    · rw [List.concat_eq_append, brounds_concat] at e
      have hl := congrArg List.length e
      simp only [List.length_append, length_brounds, List.length_cons, List.length_nil] at hl
      have := (brounds_append_eq e (by omega)).2
      simp at this
  · have := congrArg List.length e
    simp only [List.length_append, length_brounds, List.length_cons, List.length_nil] at this
    omega

/-- The nonterminal histories at which a player moves are those of types I and II. -/
theorem bk_player_cases {g : List (BkAct X)} (hn : (bkTree X).IsNonterminal g) {i : Fin 2}
    (hp : bkPlayer g = some i) :
    (∃ xs, g = brounds xs ∧ i = proposerAt xs.length) ∨
      ∃ xs y, g = brounds xs ++ [Sum.inl (Sum.inl y)] ∧ i = responderAt xs.length := by
  obtain ⟨a, ha⟩ := hn.2
  rcases isBkHist_concat ha with ⟨ys, y, rfl, -⟩ | ⟨ys, y, rfl, -⟩ | ⟨ys, y, b, rfl, -⟩
  · rw [bkPlayer_reject] at hp
    exact absurd hp (by simp)
  · rw [bkPlayer_brounds, Option.some.injEq] at hp
    exact Or.inl ⟨ys, rfl, hp.symm⟩
  · rw [bkPlayer_propose, Option.some.injEq] at hp
    exact Or.inr ⟨ys, y, rfl, hp.symm⟩

/-- The nonterminal histories at which chance moves are those of type V. -/
theorem bk_chance_cases {g : List (BkAct X)} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = none) :
    ∃ xs y, g = brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] := by
  obtain ⟨a, ha⟩ := hn.2
  rcases isBkHist_concat ha with ⟨ys, y, rfl, -⟩ | ⟨ys, y, rfl, -⟩ | ⟨ys, y, b, rfl, -⟩
  · exact ⟨ys, y, rfl⟩
  · rw [bkPlayer_brounds] at hp
    exact absurd hp (by simp)
  · rw [bkPlayer_propose] at hp
    exact absurd hp (by simp)

theorem isNonterminal_brounds (xs : List X) (y : X) : (bkTree X).IsNonterminal (brounds xs) :=
  ⟨brounds_mem xs, _, bpropose_mem xs y⟩

theorem isNonterminal_bpropose (xs : List X) (y : X) :
    (bkTree X).IsNonterminal (brounds xs ++ [Sum.inl (Sum.inl y)]) :=
  ⟨bpropose_mem xs y, _, by simpa using baccept_mem xs y⟩

theorem isNonterminal_breject (xs : List X) (y : X) :
    (bkTree X).IsNonterminal (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)]) :=
  ⟨breject_mem xs y, _, by simpa using bbreak_mem xs y⟩

/-- **Definition** (O&R, §7.4.4, p. 129), the histories of type IV: an infinite history is an
endless sequence of rejected proposals, each followed by chance's `C` (every initial segment of
length `3n` is `brounds ys` for some `n` proposals `ys`). -/
theorem bk_infinite_history (x : ℕ → BkAct X) (hx : (bkTree X).IsInfiniteHistory x) (n : ℕ) :
    ∃ ys : List X, ys.length = n ∧ seqPrefix x (3 * n) = brounds ys := by
  obtain ⟨ys, e | ⟨y, e | e | e | e⟩⟩ := hx (3 * n)
  all_goals have hl := congrArg List.length e
  all_goals simp only [length_seqPrefix, List.length_append, length_brounds, List.length_cons,
    List.length_nil] at hl
  · exact ⟨ys, by omega, e⟩
  · omega
  · omega
  · omega
  · have h1 := hx (3 * n + 1)
    rw [seqPrefix_succ, e] at h1
    exact absurd h1 ((bbreak_terminal ys y).2 _)

/-! ### Chance moves and strategy profiles -/

/-- The probability of breakdown, a number `α ∈ (0, 1)` (O&R, p. 129). -/
abbrev BkProb : Type := Set.Ioo (0 : ℝ) 1

theorem BkProb.pos (α : BkProb) : 0 < (α : ℝ) := α.2.1

theorem BkProb.lt_one (α : BkProb) : (α : ℝ) < 1 := α.2.2

/-- Chance's lottery after each rejection (O&R, p. 129): breakdown `B` with probability `α`,
continuation `C` with probability `1 − α`. -/
noncomputable def bkChance (X : Type*) (α : BkProb) : PMF (BkAct X) :=
  (PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal α else ENNReal.ofReal (1 - α))
    (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add α.pos.le (by linarith [α.lt_one]), add_sub_cancel,
        ENNReal.ofReal_one])).map Sum.inr

theorem bkChance_apply_break (α : BkProb) :
    bkChance X α (Sum.inr true) = ENNReal.ofReal α := by
  rw [bkChance, PMF.map_apply, tsum_eq_single true fun b hb => by simp [hb]]
  simp

theorem bkChance_apply_cont (α : BkProb) :
    bkChance X α (Sum.inr false) = ENNReal.ofReal (1 - α) := by
  rw [bkChance, PMF.map_apply, tsum_eq_single false fun b hb => by simp [hb]]
  simp

theorem bkChance_apply_inl (α : BkProb) (a : X ⊕ Bool) : bkChance X α (Sum.inl a) = 0 := by
  rw [bkChance, PMF.map_apply]
  simp

/-- **Definition** (O&R, §7.4.4, pp. 129-130). The bargaining game of alternating offers with a
risk of breakdown as an extensive game form with perfect information and chance moves (project
05's `ChanceGameForm`): the form `bkTree X`, and after each history of type V chance's lottery
`bkChance X α` over `{B, C}`. -/
noncomputable abbrev bkForm (X : Type*) (α : BkProb) : ChanceGameForm (Fin 2) (BkAct X) where
  form := bkTree X
  chance _ _ := bkChance X α
  chance_mem h hc a ha := by
    obtain ⟨xs, y, rfl⟩ := bk_chance_cases hc.1 hc.2
    rcases a with a | c
    · exact absurd (bkChance_apply_inl α a) ha
    · cases c
      · simpa [bcont_eq] using brounds_mem (xs ++ [y])
      · simpa using bbreak_mem xs y

/-- A strategy profile of the game with a risk of breakdown (one strategy per player; chance's
moves are not part of a profile). It is a profile of `bkForm X α` for every `α`. -/
abbrev BkProfile (X : Type*) : Type _ := Profile fun i : Fin 2 => (bkTree X).Strategy (some i)

open Classical in
/-- The profile of the underlying form in which the players follow `s` and chance plays `B` at
the history of type V of period `m` and `C` at every other one: following it from a history
`h` of period at most `m` is the play in which bargaining breaks down after the rejection in
period `m` (if it lasts that long). -/
noncomputable def fillBk (s : BkProfile X) (m : ℕ) : Profile (bkTree X).Strategy
  | none => fun g => ⟨if cntC g.1 = m then Sum.inr true else Sum.inr false, by
      obtain ⟨xs, y, e⟩ := bk_chance_cases g.2.1 g.2.2
      change g.1 ++ [_] ∈ (bkTree X).H
      rw [e]
      split_ifs
      · simpa using bbreak_mem xs y
      · simpa [bcont_eq] using brounds_mem (xs ++ [y])⟩
  | some i => s i

theorem act_fillBk_player (s : BkProfile X) (m : ℕ) {g : List (BkAct X)}
    (hn : (bkTree X).IsNonterminal g) {i : Fin 2} (hp : bkPlayer g = some i) :
    (bkTree X).act (fillBk s m) g hn = (s i ⟨g, hn, hp⟩).1 := by
  have key : ∀ (j : Option (Fin 2)) (hj : (bkTree X).player g = j), j = some i →
      (fillBk s m j ⟨g, hn, hj⟩).1 = (s i ⟨g, hn, hp⟩).1 := by
    rintro _ hj rfl
    rfl
  exact key _ rfl hp

open Classical in
theorem act_fillBk_chance (s : BkProfile X) (m : ℕ) (xs : List X) (y : X)
    (hn : (bkTree X).IsNonterminal
      (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)])) :
    (bkTree X).act (fillBk s m) _ hn =
      if xs.length = m then Sum.inr true else Sum.inr false := by
  have key : ∀ (j : Option (Fin 2))
      (hj : (bkTree X).player (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)]) = j),
      j = none → (fillBk s m j ⟨_, hn, hj⟩).1 =
        if xs.length = m then Sum.inr true else Sum.inr false := by
    rintro _ hj rfl
    simp [fillBk, cntC_append]
  exact key _ rfl (bkPlayer_reject xs y)

/-! ### The bridge to the bargaining game of alternating offers -/

/-- The history of the game with a risk of breakdown corresponding to a history of the bargaining
game of alternating offers: every `R` is followed by chance's `C`. -/
def bkEmbed (h : List (X ⊕ Bool)) : List (BkAct X) :=
  h.flatMap fun a => match a with
    | Sum.inr false => [Sum.inl (Sum.inr false), Sum.inr false]
    | a => [Sum.inl a]

theorem bkEmbed_append (h h' : List (X ⊕ Bool)) : bkEmbed (h ++ h') = bkEmbed h ++ bkEmbed h' :=
  List.flatMap_append

theorem bkEmbed_rounds (xs : List X) : bkEmbed (rounds xs) = brounds xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rounds_cons, brounds_cons, ← ih]
    rfl

theorem bkEmbed_rounds_propose (xs : List X) (y : X) :
    bkEmbed (rounds xs ++ [Sum.inl y]) = brounds xs ++ [Sum.inl (Sum.inl y)] := by
  rw [bkEmbed_append, bkEmbed_rounds]
  rfl

/-- The history of the bargaining game of alternating offers underlying a history of the game
with a risk of breakdown: chance's moves deleted. -/
def bkStrip (g : List (BkAct X)) : List (X ⊕ Bool) := g.filterMap Sum.getLeft?

theorem bkStrip_bkEmbed (h : List (X ⊕ Bool)) : bkStrip (bkEmbed h) = h := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [show a :: h = [a] ++ h from rfl, bkEmbed_append, bkStrip, List.filterMap_append,
      show List.filterMap Sum.getLeft? (bkEmbed h) = h from ih]
    rcases a with x | (_ | _) <;> rfl

theorem bkStrip_brounds (xs : List X) : bkStrip (brounds xs) = rounds xs := by
  rw [← bkEmbed_rounds, bkStrip_bkEmbed]

theorem bkStrip_bpropose (xs : List X) (y : X) :
    bkStrip (brounds xs ++ [Sum.inl (Sum.inl y)]) = rounds xs ++ [Sum.inl y] := by
  rw [← bkEmbed_rounds_propose, bkStrip_bkEmbed]

/-- The nonterminal histories of the bargaining game of alternating offers are of types I
and II. -/
theorem alt_nonterminal_cases {h : List (X ⊕ Bool)} (hn : (altOffersForm X).IsNonterminal h) :
    (∃ xs, h = rounds xs) ∨ ∃ xs y, h = rounds xs ++ [Sum.inl y] := by
  rcases isAltHist_cases h hn.1 with hI | hII | ⟨xs, x, rfl⟩
  · exact Or.inl hI
  · exact Or.inr hII
  · obtain ⟨a, ha⟩ := hn.2
    exact absurd ha ((isFiniteTerminal_accept xs x).2 a)

theorem nonempty_of_rounds {xs : List X} (hn : (altOffersForm X).IsNonterminal (rounds xs)) :
    Nonempty X := by
  obtain ⟨a, ha⟩ := hn.2
  have : a ∈ Set.range Sum.inl := by
    rw [← actionSet_rounds xs]
    exact ha
  obtain ⟨y, -⟩ := this
  exact ⟨y⟩

/-- A player's history of the alternating offers game gives a player's history of the game
with a risk of breakdown, with the same mover. -/
theorem bk_of_alt {h : List (X ⊕ Bool)} {i : Fin 2} (hn : (altOffersForm X).IsNonterminal h)
    (hp : altPlayer h = i) :
    (bkTree X).IsNonterminal (bkEmbed h) ∧ bkPlayer (bkEmbed h) = some i := by
  rcases alt_nonterminal_cases hn with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · obtain ⟨y⟩ := nonempty_of_rounds hn
    rw [bkEmbed_rounds, bkPlayer_brounds, ← hp, altPlayer_rounds]
    exact ⟨isNonterminal_brounds xs y, rfl⟩
  · rw [bkEmbed_rounds_propose, bkPlayer_propose, ← hp, altPlayer_rounds_propose]
    exact ⟨isNonterminal_bpropose xs y, rfl⟩

/-- At a player's history of the game with a risk of breakdown every available action is an
action of the alternating offers game available at the underlying history. -/
theorem bk_act_of_alt {h : List (X ⊕ Bool)} (hn : (altOffersForm X).IsNonterminal h)
    {a : BkAct X} (ha : bkEmbed h ++ [a] ∈ (bkTree X).H) :
    ∃ a', a = Sum.inl a' ∧ h ++ [a'] ∈ (altOffersForm X).H := by
  rcases alt_nonterminal_cases hn with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · rw [bkEmbed_rounds] at ha
    obtain ⟨y, rfl⟩ := brounds_ext ha
    exact ⟨Sum.inl y, rfl, rounds_propose_mem xs y⟩
  · rw [bkEmbed_rounds_propose] at ha
    obtain ⟨b, rfl⟩ := bpropose_ext ha
    exact ⟨Sum.inr b, rfl, by simpa using rounds_respond_mem xs y b⟩

/-- Conversely, a player's history of the game with a risk of breakdown gives a player's
history of the alternating offers game. -/
theorem alt_of_bk {g : List (BkAct X)} {i : Fin 2} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = some i) :
    (altOffersForm X).IsNonterminal (bkStrip g) ∧ altPlayer (bkStrip g) = i := by
  rcases bk_player_cases hn hp with ⟨xs, rfl, rfl⟩ | ⟨xs, y, rfl, rfl⟩
  · obtain ⟨a, ha⟩ := hn.2
    obtain ⟨y, -⟩ := brounds_ext ha
    rw [bkStrip_brounds, altPlayer_rounds]
    exact ⟨isNonterminal_rounds_of xs y, rfl⟩
  · rw [bkStrip_bpropose, altPlayer_rounds_propose]
    exact ⟨isNonterminal_rounds_propose xs y, rfl⟩

theorem bkEmbed_bkStrip {g : List (BkAct X)} {i : Fin 2} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = some i) : bkEmbed (bkStrip g) = g := by
  rcases bk_player_cases hn hp with ⟨xs, rfl, -⟩ | ⟨xs, y, rfl, -⟩
  · rw [bkStrip_brounds, bkEmbed_rounds]
  · rw [bkStrip_bpropose, bkEmbed_rounds_propose]

theorem bk_mem_of_alt {g : List (BkAct X)} {i : Fin 2} (hn : (bkTree X).IsNonterminal g)
    (hp : bkPlayer g = some i) {a : X ⊕ Bool} (ha : bkStrip g ++ [a] ∈ (altOffersForm X).H) :
    g ++ [Sum.inl a] ∈ (bkTree X).H := by
  rcases bk_player_cases hn hp with ⟨xs, rfl, -⟩ | ⟨xs, y, rfl, -⟩
  · rw [bkStrip_brounds] at ha
    have : a ∈ Set.range Sum.inl := by
      rw [← actionSet_rounds xs]
      exact ha
    obtain ⟨y, rfl⟩ := this
    exact bpropose_mem xs y
  · rw [bkStrip_bpropose] at ha
    have : a ∈ Set.range Sum.inr := by
      rw [← actionSet_rounds_propose xs y]
      exact ha
    obtain ⟨b, rfl⟩ := this
    simpa using brespond_mem xs y b

/-- The action of the alternating offers game encoded by an action of the game with a risk of
breakdown (chance's actions, never taken by a player, are sent to `R`). -/
def bkUnwrap : BkAct X → X ⊕ Bool := Sum.elim id fun _ => Sum.inr false

/-- A strategy of player `i` in the game with a risk of breakdown read as a strategy in the
bargaining game of alternating offers: at `h` it takes the action prescribed at the history
`bkEmbed h` (the same rejected proposals, each followed by `C`). -/
def toAltStrat {i : Fin 2} (σ : (bkTree X).Strategy (some i)) : (altOffersForm X).Strategy i :=
  fun g => ⟨bkUnwrap (σ ⟨bkEmbed g.1, bk_of_alt g.2.1 g.2.2⟩).1, by
    obtain ⟨a', ha, hm⟩ := bk_act_of_alt g.2.1 (σ ⟨bkEmbed g.1, bk_of_alt g.2.1 g.2.2⟩).2
    rw [ha]
    exact hm⟩

/-- A strategy of the bargaining game of alternating offers read as a strategy in the game with a
risk of breakdown (the inverse of `toAltStrat`, `toAltStrat_ofAltStrat`). -/
def ofAltStrat {i : Fin 2} (τ : (altOffersForm X).Strategy i) : (bkTree X).Strategy (some i) :=
  fun g => ⟨Sum.inl (τ ⟨bkStrip g.1, alt_of_bk g.2.1 g.2.2⟩).1,
    bk_mem_of_alt g.2.1 g.2.2 (τ ⟨bkStrip g.1, alt_of_bk g.2.1 g.2.2⟩).2⟩

/-- The profile of the bargaining game of alternating offers corresponding to `s`. -/
def toAlt (s : BkProfile X) : Profile (altOffersForm X).Strategy := fun i => toAltStrat (s i)

/-- The profile of the game with a risk of breakdown corresponding to `σ`. -/
def ofAlt (σ : Profile (altOffersForm X).Strategy) : BkProfile X := fun i => ofAltStrat (σ i)

theorem toAltStrat_ofAltStrat {i : Fin 2} (τ : (altOffersForm X).Strategy i) :
    toAltStrat (ofAltStrat τ) = τ := by
  refine (altOffersForm X).strategy_ext fun k hk hp => ?_
  change (τ ⟨bkStrip (bkEmbed k), alt_of_bk (bk_of_alt hk hp).1 (bk_of_alt hk hp).2⟩).1 =
    (τ ⟨k, hk, hp⟩).1
  exact (altOffersForm X).strategy_congr τ (bkStrip_bkEmbed k)

theorem toAlt_ofAlt (σ : Profile (altOffersForm X).Strategy) : toAlt (ofAlt σ) = σ :=
  funext fun i => toAltStrat_ofAltStrat (σ i)

theorem act_toAlt (s : BkProfile X) {h : List (X ⊕ Bool)} (hn : (altOffersForm X).IsNonterminal h) :
    (altOffersForm X).act (toAlt s) h hn =
      bkUnwrap (s (altPlayer h) ⟨bkEmbed h, bk_of_alt hn rfl⟩).1 := rfl

/-- At the history `bkEmbed h` the players move as in the alternating offers game at `h`. -/
theorem act_fillBk_embed (s : BkProfile X) (m : ℕ) {h : List (X ⊕ Bool)}
    (hn : (altOffersForm X).IsNonterminal h) :
    (bkTree X).act (fillBk s m) (bkEmbed h) (bk_of_alt hn rfl).1 =
      Sum.inl ((altOffersForm X).act (toAlt s) h hn) := by
  rw [act_fillBk_player s m _ (bk_of_alt hn rfl).2, act_toAlt]
  obtain ⟨a', ha, -⟩ := bk_act_of_alt hn (s (altPlayer h) ⟨bkEmbed h, bk_of_alt hn rfl⟩).2
  rw [ha]
  rfl

theorem bkAct_congr (t : Profile (bkTree X).Strategy) {g g' : List (BkAct X)} (e : g = g')
    (hg : (bkTree X).IsNonterminal g) (hg' : (bkTree X).IsNonterminal g') :
    (bkTree X).act t g hg = (bkTree X).act t g' hg' := by
  subst e
  rfl

theorem act_fillBk_brounds (s : BkProfile X) (m : ℕ) (xs : List X)
    (hn : (bkTree X).IsNonterminal (brounds xs))
    (hn' : (altOffersForm X).IsNonterminal (rounds xs)) :
    (bkTree X).act (fillBk s m) (brounds xs) hn =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs) hn') := by
  rw [bkAct_congr _ (bkEmbed_rounds xs).symm hn (bk_of_alt hn' rfl).1, act_fillBk_embed]

theorem act_fillBk_bpropose (s : BkProfile X) (m : ℕ) (xs : List X) (y : X)
    (hn : (bkTree X).IsNonterminal (brounds xs ++ [Sum.inl (Sum.inl y)])) :
    (bkTree X).act (fillBk s m) (brounds xs ++ [Sum.inl (Sum.inl y)]) hn =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y)) := by
  rw [bkAct_congr _ (bkEmbed_rounds_propose xs y).symm hn
    (bk_of_alt (isNonterminal_rounds_propose xs y) rfl).1, act_fillBk_embed]

/-! ### The play when bargaining breaks down after the rejection of period `m` -/

/-- The agreement reached in a terminal history: `some x` for a history of type III ending in
the acceptance of `x`, and `none` for a breakdown (type VI) or an infinite history (type IV). -/
def bkAgr : ActionSeq (BkAct X) → Option X
  | Sum.inl g =>
    match g.reverse with
    | Sum.inl (Sum.inr true) :: Sum.inl (Sum.inl x) :: _ => some x
    | _ => none
  | Sum.inr _ => none

theorem bkAgr_accept (xs : List X) (y : X) :
    bkAgr (Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)])) = some y := by
  simp [bkAgr]

theorem bkAgr_break (xs : List X) (y : X) :
    bkAgr (Sum.inl (brounds xs ++
      [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true])) = none := by
  simp [bkAgr]

/-- The terminal history reached from `g` when the players follow `s` and bargaining breaks
down after the rejection in period `m` (`fillBk s m`). -/
noncomputable def bkOut (s : BkProfile X) (m : ℕ) (g : List (BkAct X))
    (hg : g ∈ (bkTree X).H) : ActionSeq (BkAct X) :=
  ((bkTree X).outcomeFrom (fillBk s m) g hg).1

theorem bkOut_congr (s : BkProfile X) (m : ℕ) {g g' : List (BkAct X)} (e : g = g')
    (hg : g ∈ (bkTree X).H) (hg' : g' ∈ (bkTree X).H) : bkOut s m g hg = bkOut s m g' hg' := by
  subst e
  rfl

theorem bkOut_step (s : BkProfile X) (m : ℕ) {g : List (BkAct X)}
    (hn : (bkTree X).IsNonterminal g) {a : BkAct X} (ha : (bkTree X).act (fillBk s m) g hn = a)
    (hm : g ++ [a] ∈ (bkTree X).H) : bkOut s m g hn.1 = bkOut s m (g ++ [a]) hm := by
  unfold bkOut
  rw [(bkTree X).outcomeFrom_eq_append_act _ hn]
  subst ha
  rfl

theorem bkOut_terminal (s : BkProfile X) (m : ℕ) {g : List (BkAct X)}
    (ht : (bkTree X).IsFiniteTerminal g) : bkOut s m g ht.1 = Sum.inl g := by
  unfold bkOut
  rw [(bkTree X).outcomeFrom_of_isFiniteTerminal _ ht]

/-- At a history of type I the proposal is the one of `toAlt s`. -/
theorem bkOut_rounds (s : BkProfile X) (m : ℕ) (xs : List X) {y : X}
    (hn' : (altOffersForm X).IsNonterminal (rounds xs))
    (hy : (altOffersForm X).act (toAlt s) (rounds xs) hn' = Sum.inl y) :
    bkOut s m (brounds xs) (brounds_mem xs) =
      bkOut s m (brounds xs ++ [Sum.inl (Sum.inl y)]) (bpropose_mem xs y) :=
  bkOut_step s m (isNonterminal_brounds xs y)
    (by rw [act_fillBk_brounds s m xs _ hn', hy]) _

/-- At a history of type II the response is the one of `toAlt s`. -/
theorem bkOut_propose_cases (s : BkProfile X) (m : ℕ) (xs : List X) (y : X) :
    ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y) = Sum.inr true ∧
      bkOut s m _ (bpropose_mem xs y) =
        Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr true)])) ∨
    ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y) = Sum.inr false ∧
      bkOut s m _ (bpropose_mem xs y) = bkOut s m _ (breject_mem xs y)) := by
  have hm := (altOffersForm X).act_mem (toAlt s) _ (isNonterminal_rounds_propose xs y)
  have ha : (altOffersForm X).act (toAlt s) _ (isNonterminal_rounds_propose xs y) ∈
      Set.range Sum.inr := by
    rw [← actionSet_rounds_propose xs y]
    exact hm
  obtain ⟨b, hb⟩ := ha
  have hstep := bkOut_step s m (isNonterminal_bpropose xs y) (a := Sum.inl (Sum.inr b))
    (by rw [act_fillBk_bpropose, ← hb]) (by simpa using brespond_mem xs y b)
  cases b
  · refine Or.inr ⟨hb.symm, hstep.trans (bkOut_congr s m (by simp) _ _)⟩
  · refine Or.inl ⟨hb.symm, hstep.trans ?_⟩
    rw [bkOut_congr s m (by simp) _ (baccept_terminal xs y).1,
      bkOut_terminal s m (baccept_terminal xs y)]

open Classical in
/-- At a history of type V of period `|xs|` chance plays `B` iff `|xs| = m`. -/
theorem bkOut_chance (s : BkProfile X) (m : ℕ) (xs : List X) (y : X) :
    bkOut s m _ (breject_mem xs y) = if xs.length = m then
      Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true])
      else bkOut s m (brounds (xs ++ [y])) (brounds_mem _) := by
  have hn := isNonterminal_breject xs y
  split_ifs with h
  · rw [bkOut_step s m hn (a := Sum.inr true) (by rw [act_fillBk_chance]; simp [h])
      (by simpa using bbreak_mem xs y), bkOut_congr s m (by simp) _ (bbreak_terminal xs y).1,
      bkOut_terminal s m (bbreak_terminal xs y)]
  · rw [bkOut_step s m hn (a := Sum.inr false) (by rw [act_fillBk_chance]; simp [h])
      (by simpa [bcont_eq] using brounds_mem (xs ++ [y]))]
    exact bkOut_congr s m (by simp [bcont_eq]) _ _

/-- The agreement reached when bargaining breaks down after the rejection of period `m`, given
the cell `c` of the bargaining game of alternating offers: the agreement `x` if `c = (x, t)`
with `t ≤ m`, and none otherwise. -/
def bkCut (c : Option (X × ℕ)) (m : ℕ) : Option X :=
  match c with
  | some (x, t) => if t ≤ m then some x else none
  | none => none

/-- The play from `g` with breakdown after period `m` ends in a finite history `l` whose
agreement is `bkCut c m`; when `c = (x, t)` with `t ≤ m` the same `l` is reached for every
breakdown period `m' ≥ t`. -/
def BkOutSpec (s : BkProfile X) (m : ℕ) (g : List (BkAct X)) (hg : g ∈ (bkTree X).H)
    (c : Option (X × ℕ)) : Prop :=
  ∃ l, bkOut s m g hg = Sum.inl l ∧ bkAgr (Sum.inl l) = bkCut c m ∧
    ∀ x t, c = some (x, t) → t ≤ m → ∀ m', t ≤ m' → bkOut s m' g hg = Sum.inl l

theorem bkOutSpec_propose (s : BkProfile X) {m : ℕ} {xs : List X} (y : X) (hle : xs.length ≤ m)
    (hrec : xs.length < m → BkOutSpec s m (brounds (xs ++ [y])) (brounds_mem _)
      (cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _))) :
    BkOutSpec s m _ (bpropose_mem xs y)
      (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  have hcases := cellFrom_propose_cases (toAlt s) xs y
  rcases bkOut_propose_cases s m xs y with ⟨hA, hout⟩ | ⟨hR, hout⟩
  · have hc : cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
        some (y, xs.length) := by
      rcases hcases with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [hA] at h
        exact absurd h (by simp)
    refine ⟨_, hout, ?_, fun x t _ _ m' _ => ?_⟩
    · rw [hc, bkAgr_accept]
      simp [bkCut, hle]
    · rcases bkOut_propose_cases s m' xs y with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [hA] at h
        exact absurd h (by simp)
  · have hc : cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y) =
        cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _) := by
      rcases hcases with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hR] at h
        exact absurd h (by simp)
      · exact h
    have hge : ∀ x t, cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _) = some (x, t) →
        xs.length + 1 ≤ t := fun x t h => by
      have := le_of_cellFrom_rounds (toAlt s) (xs ++ [y]) h
      simpa using this
    have hout' : ∀ m', xs.length ≠ m' → bkOut s m' _ (bpropose_mem xs y) =
        bkOut s m' (brounds (xs ++ [y])) (brounds_mem _) := fun m' hm' => by
      rcases bkOut_propose_cases s m' xs y with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hR] at h
        exact absurd h (by simp)
      · rw [h, bkOut_chance]
        simp only [hm', ↓reduceIte]
    rw [hc]
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨l, hl, hagr, hsame⟩ := hrec hlt
      refine ⟨l, (hout' m hlt.ne).trans hl, hagr, fun x t hxt htm m' hm' => ?_⟩
      rw [hout' m' (by have := hge x t hxt; omega)]
      exact hsame x t hxt htm m' hm'
    · refine ⟨brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false), Sum.inr true],
        by rw [hout, bkOut_chance]; simp only [heq, ↓reduceIte], ?_, fun x t hxt htm => ?_⟩
      · rw [bkAgr_break]
        rcases hcx : cellFrom (toAlt s) (rounds (xs ++ [y])) (rounds_mem _) with _ | ⟨x, t⟩
        · rfl
        · have := hge x t hcx
          simp only [bkCut, show ¬t ≤ m by omega, ↓reduceIte]
      · have := hge x t hxt
        omega

theorem bkOutSpec_rounds [Nonempty X] (s : BkProfile X) {m : ℕ} {xs : List X}
    (h : ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
      (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))) :
    BkOutSpec s m (brounds xs) (brounds_mem xs)
      (cellFrom (toAlt s) (rounds xs) (rounds_mem xs)) := by
  obtain ⟨y, hy, hc⟩ := cellFrom_rounds_eq (toAlt s) xs (isNonterminal_rounds xs)
  rw [hc]
  obtain ⟨l, hl, hagr, hsame⟩ := h y
  refine ⟨l, (bkOut_rounds s m xs _ hy).trans hl, hagr, fun x t hxt htm m' hm' => ?_⟩
  rw [bkOut_rounds s m' xs _ hy]
  exact hsame x t hxt htm m' hm'

/-- The play with breakdown after period `m`, from the histories of types I and II of periods at
most `m`, follows the play of `toAlt s` in the alternating offers game until agreement or
breakdown. -/
theorem bkOutSpec_main [Nonempty X] (s : BkProfile X) (m : ℕ) :
    ∀ d (xs : List X), xs.length + d = m →
      BkOutSpec s m (brounds xs) (brounds_mem xs)
          (cellFrom (toAlt s) (rounds xs) (rounds_mem xs)) ∧
        ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
          (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) := by
  intro d
  induction d with
  | zero =>
    intro xs hxs
    have hy : ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
        (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) :=
      fun y => bkOutSpec_propose s y (by omega) fun h => by omega
    exact ⟨bkOutSpec_rounds s hy, hy⟩
  | succ d ih =>
    intro xs hxs
    have hy : ∀ y, BkOutSpec s m _ (bpropose_mem xs y)
        (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y)) :=
      fun y => bkOutSpec_propose s y (by omega) fun _ => (ih (xs ++ [y]) (by simp; omega)).1
    exact ⟨bkOutSpec_rounds s hy, hy⟩

/-! ### The outcome lottery and expected payoffs (infinite horizon) -/

theorem bkGeom_real_hasSum (α : BkProb) : HasSum (fun k : ℕ => (1 - (α : ℝ)) ^ k * α) 1 := by
  have h0 : 0 ≤ 1 - (α : ℝ) := by linarith [α.lt_one]
  have h1 : 1 - (α : ℝ) < 1 := by linarith [α.pos]
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right (α : ℝ)
  rwa [sub_sub_cancel, inv_mul_cancel₀ α.pos.ne'] at this

theorem bkGeom_real_nonneg (α : BkProb) (k : ℕ) : 0 ≤ (1 - (α : ℝ)) ^ k * α :=
  mul_nonneg (pow_nonneg (by linarith [α.lt_one]) k) α.pos.le

/-- The number `k` of continuation draws `C` before the first breakdown `B`: the geometric
distribution `(1 − α)ᵏ α` on `ℕ` (chance's draws after successive rejections are independent). -/
noncomputable def bkGeom (α : BkProb) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal ((1 - (α : ℝ)) ^ k * α), (Summable.hasSum_iff ENNReal.summable).mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (bkGeom_real_nonneg α) (bkGeom_real_hasSum α).summable,
      (bkGeom_real_hasSum α).tsum_eq, ENNReal.ofReal_one])⟩

theorem bkGeom_apply (α : BkProb) (k : ℕ) :
    bkGeom α k = ENNReal.ofReal ((1 - (α : ℝ)) ^ k * α) := rfl

/-- The probability that the first `K` draws are all `C`: `(1 − α)ᴷ`. -/
theorem bkGeom_tail (α : BkProb) (K : ℕ) :
    (∑' k, if K ≤ k then bkGeom α k else 0).toReal = (1 - (α : ℝ)) ^ K := by
  set f : ℕ → ℝ := fun k => if K ≤ k then (1 - (α : ℝ)) ^ k * α else 0 with hf
  have hnn : ∀ k, 0 ≤ f k := fun k => by
    simp only [hf]
    split_ifs
    · exact bkGeom_real_nonneg α k
    · exact le_rfl
  have hsum : Summable f := (bkGeom_real_hasSum α).summable.of_nonneg_of_le hnn fun k => by
    simp only [hf]
    split_ifs
    · exact le_rfl
    · exact bkGeom_real_nonneg α k
  have e : ∀ k, (if K ≤ k then bkGeom α k else 0) = ENNReal.ofReal (f k) := fun k => by
    simp only [hf, bkGeom_apply]
    split_ifs <;> simp
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn),
    ← hsum.sum_add_tsum_nat_add K]
  have h1 : ∑ i ∈ Finset.range K, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [hf, show ¬K ≤ i from by simp at hi; omega, ↓reduceIte]
  have h2 : ∀ i, f (i + K) = (1 - (α : ℝ)) ^ K * ((1 - (α : ℝ)) ^ i * α) := fun i => by
    simp only [hf, show K ≤ i + K by omega, ↓reduceIte]
    ring
  simp_rw [h1, h2, zero_add]
  rw [tsum_mul_left, (bkGeom_real_hasSum α).tsum_eq, mul_one]

/-- The expected value of `w` under the image of a lottery on `ℕ` by `f` when `f` is constant
(`= z₀`) from `K` on and `w ∘ f` vanishes before `K`. -/
theorem lotteryExpect_map_eventually {β : Type*} (p : PMF ℕ) (f : ℕ → β) (w : β → ℝ) (K : ℕ)
    (z₀ : β) (h1 : ∀ k, K ≤ k → f k = z₀) (h2 : ∀ k, k < K → w (f k) = 0 ∧ f k ≠ z₀) :
    lotteryExpect (p.map f) w = (∑' k, if K ≤ k then p k else 0).toReal * w z₀ := by
  unfold lotteryExpect
  rw [tsum_eq_single z₀]
  · congr 2
    rw [PMF.map_apply]
    refine tsum_congr fun k => ?_
    by_cases hk : K ≤ k
    · simp [hk, h1 k hk]
    · have := (h2 k (by omega)).2
      simp [hk, Ne.symm this]
  · intro z hz
    by_cases hs : z ∈ (p.map f).support
    · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff f p z).mp hs
      by_cases hk : K ≤ k
      · exact absurd (h1 k hk) hz
      · rw [(h2 k (by omega)).1, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ z).mpr hs, ENNReal.toReal_zero, zero_mul]

/-- The expected value of `w` under the image of a lottery by `f` vanishes when `w ∘ f` does. -/
theorem lotteryExpect_map_zero {α β : Type*} (p : PMF α) (f : α → β) (w : β → ℝ)
    (h : ∀ k, w (f k) = 0) : lotteryExpect (p.map f) w = 0 := by
  unfold lotteryExpect
  refine (tsum_congr fun z => ?_).trans tsum_zero
  by_cases hs : z ∈ (p.map f).support
  · obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff f p z).mp hs
    rw [h k, mul_zero]
  · rw [(PMF.apply_eq_zero_iff _ z).mpr hs, ENNReal.toReal_zero, zero_mul]

/-- **Claim** (O&R, §7.4.4, p. 129), the outcome of a profile: the probability distribution over
terminal histories reached from the history `g`. Chance's draws are independent, so the number
`k` of continuations `C` before the first breakdown `B` (counted from `g`) is geometric
(`bkGeom`), and given `k` the play is that of `fillBk s (t + k)` (`t` the period of `g`): it
breaks down after the rejection of period `t + k` unless agreement comes first. Project 05's
`ChanceGameForm.outcomeLottery` is defined through a finite horizon bound; this is its
infinite-horizon counterpart for the present game (`bkLottery_eq_bind_stepLottery` shows that it
is consistent with project 05's one-step lottery `stepLottery`). -/
noncomputable def bkLottery (α : BkProb) (s : BkProfile X) (g : List (BkAct X))
    (hg : g ∈ (bkTree X).H) : PMF (bkTree X).Terminal :=
  (bkGeom α).map fun k => (bkTree X).outcomeFrom (fillBk s (cntC g + k)) g hg

/-- The von Neumann-Morgenstern utility of a terminal history (O&R, p. 130): `u(x)` for an
agreement `x`, and `u(B) = 0` for a breakdown (an infinite history, which has probability `0`,
`claim_7_4_k`, also gets `0`). -/
def bkPay (u : X → ℝ) (z : (bkTree X).Terminal) : ℝ :=
  match bkAgr z.1 with
  | some x => u x
  | none => 0

/-- The expected utility from `g` under `s`. -/
noncomputable def bkExpect (α : BkProb) (u : X → ℝ) (s : BkProfile X) (g : List (BkAct X))
    (hg : g ∈ (bkTree X).H) : ℝ :=
  lotteryExpect (bkLottery α s g hg) (bkPay u)

/-- The expected utility from a history of period `n` at which the play of the alternating
offers game reaches the cell `c`: `(1 − α)ⁿ E = (1 − α)ᵗ u(x)` if `c = (x, t)`, `0` if `c = D`. -/
theorem bkExpect_of_spec (α : BkProb) (u : X → ℝ) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) {c : Option (X × ℕ)} (hspec : ∀ m, cntC g ≤ m → BkOutSpec s m g hg c)
    (hge : ∀ x t, c = some (x, t) → cntC g ≤ t) :
    (1 - (α : ℝ)) ^ cntC g * bkExpect α u s g hg = discVal (1 - α) u c := by
  unfold bkExpect bkLottery
  have hpay : ∀ m (hm : cntC g ≤ m), bkPay u ((bkTree X).outcomeFrom (fillBk s m) g hg) =
      match bkCut c m with | some x => u x | none => 0 := fun m hm => by
    obtain ⟨l, hl, hagr, -⟩ := hspec m hm
    unfold bkPay
    change (match bkAgr (bkOut s m g hg) with | some x => u x | none => 0) = _
    rw [hl, hagr]
  rcases c with _ | ⟨x, t⟩
  · rw [lotteryExpect_map_zero _ _ _ fun k => by rw [hpay _ (by omega)]; rfl, mul_zero]
    rfl
  · have ht := hge x t rfl
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨l, hl, hagr, hsame⟩ := hspec t ht
    rw [lotteryExpect_map_eventually _ _ _ K ((bkTree X).outcomeFrom (fillBk s t) g hg)
      (fun k hk => Subtype.ext ?_) (fun k hk => ⟨?_, fun e => ?_⟩), bkGeom_tail,
      hpay t ht]
    · simp only [bkCut, le_refl, ↓reduceIte, discVal_some]
      rw [hK, pow_add]
      ring
    · change bkOut s _ g hg = bkOut s t g hg
      rw [hsame x t rfl le_rfl _ (by omega), hl]
    · rw [hpay _ (by omega)]
      simp only [bkCut, show ¬t ≤ cntC g + k by omega, ↓reduceIte]
    · have h1 := hpay (cntC g + k) (by omega)
      have h2 := hpay t ht
      rw [e] at h1
      rw [h1] at h2
      simp only [bkCut, show ¬t ≤ cntC g + k by omega, le_refl, ↓reduceIte] at h2
      have hagr1 := (hspec (cntC g + k) (by omega))
      obtain ⟨l', hl', hagr', -⟩ := hagr1
      have : bkOut s (cntC g + k) g hg = bkOut s t g hg := congrArg Subtype.val e
      rw [hl', hl] at this
      cases this
      rw [hagr] at hagr'
      simp [bkCut, show ¬t ≤ cntC g + k by omega] at hagr'

theorem bkExpect_congr (α : BkProb) (u : X → ℝ) (s : BkProfile X) {g g' : List (BkAct X)}
    (e : g = g') (hg : g ∈ (bkTree X).H) (hg' : g' ∈ (bkTree X).H) :
    bkExpect α u s g hg = bkExpect α u s g' hg' := by
  subst e
  rfl

/-- The expected utility from a history of type I in period `n = |xs|`:
`(1 − α)ⁿ E = (1 − α)ᵗ u(x)` where `(x, t)` is the outcome of `toAlt s` from `rounds xs` in the
bargaining game of alternating offers (and `0` for disagreement). -/
theorem bkExpect_brounds [Nonempty X] (α : BkProb) (u : X → ℝ) (s : BkProfile X)
    (xs : List X) :
    (1 - (α : ℝ)) ^ xs.length * bkExpect α u s (brounds xs) (brounds_mem xs) =
      discVal (1 - α) u (cellFrom (toAlt s) (rounds xs) (rounds_mem xs)) := by
  have := bkExpect_of_spec α u s (brounds_mem xs)
    (c := cellFrom (toAlt s) (rounds xs) (rounds_mem xs))
    (fun m hm => (bkOutSpec_main s m (m - xs.length) xs (by simp at hm; omega)).1)
    (fun x t h => by simpa using le_of_cellFrom_rounds (toAlt s) xs h)
  rwa [cntC_brounds] at this

/-- The expected utility from a history of type II in period `n = |xs|`. -/
theorem bkExpect_bpropose [Nonempty X] (α : BkProb) (u : X → ℝ) (s : BkProfile X)
    (xs : List X) (y : X) :
    (1 - (α : ℝ)) ^ xs.length * bkExpect α u s _ (bpropose_mem xs y) =
      discVal (1 - α) u (cellFrom (toAlt s) (rounds xs ++ [Sum.inl y])
        (rounds_propose_mem xs y)) := by
  have hc : cntC (brounds xs ++ [(Sum.inl (Sum.inl y) : BkAct X)]) = xs.length := by
    rw [cntC_append, cntC_brounds, cntC_inl, add_zero]
  have := bkExpect_of_spec α u s (bpropose_mem xs y)
    (c := cellFrom (toAlt s) (rounds xs ++ [Sum.inl y]) (rounds_propose_mem xs y))
    (fun m hm => (bkOutSpec_main s m (m - xs.length) xs (by omega)).2 y)
    (fun x t h => by
      rw [hc]
      rcases cellFrom_propose_cases (toAlt s) xs y with ⟨-, h'⟩ | ⟨-, h'⟩
      · rw [h'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · rw [h'] at h
        have := le_of_cellFrom_rounds (toAlt s) (xs ++ [y]) h
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega)
  rwa [hc] at this

/-- The expected utility from the history `bkEmbed h` corresponding to a nonterminal history `h`
of the alternating offers game: with `n` the period of `h`,
`(1 − α)ⁿ E = discVal (1 − α) u (cell of toAlt s from h)` for every profile `s`. -/
theorem bkExpect_embed [Nonempty X] (α : BkProb) (u : X → ℝ) {h : List (X ⊕ Bool)}
    (hn : (altOffersForm X).IsNonterminal h) : ∃ n : ℕ, ∀ s : BkProfile X,
      (1 - (α : ℝ)) ^ n * bkExpect α u s (bkEmbed h) (bk_of_alt hn rfl).1.1 =
        discVal (1 - α) u (cellFrom (toAlt s) h hn.1) := by
  rcases alt_nonterminal_cases hn with ⟨xs, rfl⟩ | ⟨xs, y, rfl⟩
  · refine ⟨xs.length, fun s => ?_⟩
    rw [bkExpect_congr α u s (bkEmbed_rounds xs) _ (brounds_mem xs), bkExpect_brounds]
  · refine ⟨xs.length, fun s => ?_⟩
    rw [bkExpect_congr α u s (bkEmbed_rounds_propose xs y) _ (bpropose_mem xs y),
      bkExpect_bpropose]

/-! ### Subgame perfect equilibrium of the game with a risk of breakdown -/

/-- **Definition** (O&R, §7.4.4, p. 130). The bargaining game with a risk of breakdown as a
project 05 `ChanceGame`: each player `i` compares lotteries over terminal histories by the
expected value of the von Neumann-Morgenstern utility `uᵢ` of the agreement reached
(`uᵢ(B) = 0`; preferences depend only on the agreement finally reached, not on time or on the
path of rejected proposals). -/
noncomputable def bkGame (X : Type*) (α : BkProb) (u : Fin 2 → X → ℝ) :
    ChanceGame (Fin 2) (BkAct X) :=
  ChanceGame.ofExpectedPayoff (bkForm X α) fun i => bkPay (u i)

/-- **Definition** (O&R, §7.4.4, p. 130; Definition 97.2 with chance moves, §6.3.1). A subgame
perfect equilibrium of the game with a risk of breakdown: at every history `g` at which a
player `i` moves, `i` prefers the outcome lottery from `g` under `s` to the one under any profile
that differs from `s` only in `i`'s strategy. This is project 05's
`ChanceGame.IsSubgamePerfect` with the infinite-horizon outcome lottery `bkLottery` in place of
the finite-horizon `outcomeLottery`. -/
def BkIsSPE (α : BkProb) (u : Fin 2 → X → ℝ) (s : BkProfile X) : Prop :=
  ∀ (g : List (BkAct X)) (hg : (bkTree X).IsNonterminal g) (i : Fin 2), bkPlayer g = some i →
    ∀ t : BkProfile X, others t i = others s i →
      (bkGame X α u).pref i (bkLottery α s g hg.1) (bkLottery α t g hg.1)

theorem bkIsSPE_iff_expect (α : BkProb) (u : Fin 2 → X → ℝ) (s : BkProfile X) :
    BkIsSPE α u s ↔ ∀ (g : List (BkAct X)) (hg : (bkTree X).IsNonterminal g) (i : Fin 2),
      bkPlayer g = some i → ∀ t : BkProfile X, others t i = others s i →
        bkExpect α (u i) t g hg.1 ≤ bkExpect α (u i) s g hg.1 :=
  Iff.rfl

/-- **The bridge**: a profile of the game with a risk of breakdown is a subgame perfect
equilibrium iff the corresponding profile `toAlt s` is a subgame perfect equilibrium of the
bargaining game of alternating offers whose preferences are represented by `(1 − α)ᵗ uᵢ(x)`
(`D` valued `0`): the risk of breakdown acts exactly as a common discount factor `δ = 1 − α`. -/
theorem bkIsSPE_iff [Nonempty X] [TopologicalSpace X] (α : BkProb) {u : Fin 2 → X → ℝ}
    {G : AlternatingOffersGame X} (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i))
    (s : BkProfile X) : BkIsSPE α u s ↔ G.toExtensiveGame.IsSubgamePerfect (toAlt s) := by
  have hpos : ∀ n : ℕ, 0 < (1 - (α : ℝ)) ^ n := fun n => pow_pos (by linarith [α.lt_one]) n
  refine (bkIsSPE_iff_expect α u s).trans (Iff.trans ?_
    (ExtensiveGame.isSubgamePerfect_iff_outcomeFrom (G := G.toExtensiveGame) (toAlt s)).symm)
  constructor
  · intro hs h hh t' ht'
    set i := altPlayer h with hi
    obtain ⟨n, hE⟩ := bkExpect_embed α (u i) hh
    classical
    let t : BkProfile X := Function.update s i (ofAltStrat (t' i))
    have htt : toAlt t = t' := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [toAlt, t, Function.update_self]
        exact toAltStrat_ofAltStrat (X := X) (t' _)
      · have := congrFun ht' ⟨j, hj⟩
        simp only [others_apply] at this
        simp only [toAlt, t, Function.update_of_ne hj]
        exact this.symm
    have hot : others t i = others s i := by
      funext ⟨j, hj⟩
      simp only [others_apply, t, Function.update_of_ne hj]
    have := hs (bkEmbed h) (bk_of_alt hh rfl).1 i (bk_of_alt hh rfl).2 t hot
    have h1 := hE t
    have h2 := hE s
    rw [htt] at h1
    change G.pref i (cellFrom (toAlt s) h hh.1) (cellFrom t' h hh.1)
    rw [hrep i, ← h1, ← h2]
    exact mul_le_mul_of_nonneg_left this (hpos n).le
  · intro hs g hg i hp t ht
    obtain ⟨hn, hpi⟩ := alt_of_bk hg hp
    have hge := bkEmbed_bkStrip hg hp
    have hot : others (toAlt t) (altPlayer (bkStrip g)) =
        others (toAlt s) (altPlayer (bkStrip g)) := by
      funext ⟨j, hj⟩
      have := congrFun ht ⟨j, by rw [← hpi]; exact hj⟩
      simp only [others_apply] at this ⊢
      simp only [toAlt, this]
    have := hs (bkStrip g) hn (toAlt t) hot
    change G.pref (altPlayer (bkStrip g)) (cellFrom (toAlt s) _ hn.1)
      (cellFrom (toAlt t) _ hn.1) at this
    rw [hpi, hrep i] at this
    obtain ⟨n, hE⟩ := bkExpect_embed α (u i) hn
    rw [← hE t, ← hE s] at this
    rw [bkExpect_congr α (u i) t hge.symm hg.1 (bk_of_alt hn rfl).1.1,
      bkExpect_congr α (u i) s hge.symm hg.1 (bk_of_alt hn rfl).1.1]
    exact le_of_mul_le_mul_left this (hpos n)

/-! ### Claim 7.4.k and the consistency of the outcome lottery -/

/-- Every play with breakdown after a period `m` at least the current one is finite. -/
theorem bkOut_finite (s : BkProfile X) {g : List (BkAct X)} (hg : g ∈ (bkTree X).H) {m : ℕ}
    (hm : cntC g ≤ m) : ∃ l, bkOut s m g hg = Sum.inl l := by
  by_cases hn : (bkTree X).IsNonterminal g
  · obtain ⟨a, ha⟩ := hn.2
    rcases isBkHist_concat ha with ⟨xs, y, rfl, -⟩ | ⟨xs, y, rfl, -⟩ | ⟨xs, y, b, rfl, -⟩
    · have : Nonempty X := ⟨y⟩
      have hc : cntC (brounds xs ++ [Sum.inl (Sum.inl y), (Sum.inl (Sum.inr false) : BkAct X)]) =
          xs.length := by rw [cntC_append, cntC_brounds, cntC_pair, add_zero]
      rw [hc] at hm
      rw [bkOut_chance]
      split_ifs with h
      · exact ⟨_, rfl⟩
      · obtain ⟨l, hl, -⟩ := (bkOutSpec_main s m (m - (xs.length + 1)) (xs ++ [y])
          (by simp; omega)).1
        exact ⟨l, hl⟩
    · have : Nonempty X := ⟨y⟩
      rw [cntC_brounds] at hm
      obtain ⟨l, hl, -⟩ := (bkOutSpec_main s m (m - xs.length) xs (by omega)).1
      exact ⟨l, hl⟩
    · have : Nonempty X := ⟨y⟩
      rw [cntC_append, cntC_brounds, cntC_inl, add_zero] at hm
      obtain ⟨l, hl, -⟩ := (bkOutSpec_main s m (m - xs.length) xs (by omega)).2 y
      exact ⟨l, hl⟩
  · exact ⟨g, bkOut_terminal s m ⟨hg, fun a ha => hn ⟨hg, a, ha⟩⟩⟩

/-- **Claim** (O&R, §7.4.4, p. 130): "histories of type IV do not occur with positive
probability, whatever strategies the players employ": under every profile, from every history,
every infinite history has probability `0`. -/
theorem claim_7_4_k (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) (x : ℕ → BkAct X) (hx : (bkTree X).IsTerminal (Sum.inr x)) :
    bkLottery α s g hg ⟨Sum.inr x, hx⟩ = 0 := by
  rw [bkLottery, PMF.map_apply]
  refine ENNReal.tsum_eq_zero.mpr fun k => ?_
  obtain ⟨l, hl⟩ := bkOut_finite s hg (m := cntC g + k) (by omega)
  have : (⟨Sum.inr x, hx⟩ : (bkTree X).Terminal) ≠
      (bkTree X).outcomeFrom (fillBk s (cntC g + k)) g hg := fun e => by
    have := congrArg Subtype.val e
    change Sum.inr x = bkOut s _ g hg at this
    rw [hl] at this
    exact absurd this (by simp)
  simp [this]

/-- **Claim** (O&R, §7.4.4, p. 130): "the players' preference relations do not have to rank
`D`": expected payoffs do not depend on the values assigned to the infinite histories. -/
theorem claim_7_4_k_rank (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) {w w' : (bkTree X).Terminal → ℝ}
    (hw : ∀ z : (bkTree X).Terminal, (∃ l, z.1 = Sum.inl l) → w z = w' z) :
    lotteryExpect (bkLottery α s g hg) w = lotteryExpect (bkLottery α s g hg) w' := by
  refine lotteryExpect_congr fun z hz => hw z ?_
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ z).mp hz
  exact bkOut_finite s hg (m := cntC g + k) (by omega)

open Classical in
/-- `bkLottery` on all lists (off the histories its value is irrelevant). -/
noncomputable def bkLotteryT (α : BkProb) (s : BkProfile X) (g : List (BkAct X)) :
    PMF (bkTree X).Terminal :=
  if hg : g ∈ (bkTree X).H then bkLottery α s g hg else bkLottery α s [] (bkTree X).nil_mem

theorem bkLotteryT_of_mem (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) : bkLotteryT α s g = bkLottery α s g hg := by
  simp [bkLotteryT, hg]

/-- From a finite terminal history the outcome is that history for sure. -/
theorem bkLottery_terminal (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (ht : (bkTree X).IsFiniteTerminal g) : bkLottery α s g ht.1 = PMF.pure ⟨Sum.inl g, ht⟩ := by
  rw [bkLottery, ← PMF.map_const (bkGeom α)]
  congr 1
  funext k
  exact (bkTree X).outcomeFrom_of_isFiniteTerminal _ ht

/-- **Consistency of the outcome lottery** with project 05's chance moves: the outcome lottery
from `g` is obtained by first making one step of play under `s` (project 05's `stepLottery`:
chance draws `B` with probability `α` and `C` with probability `1 − α` after a rejection, the
players follow `s`) and then taking the outcome lottery from the history reached. -/
theorem bkLottery_eq_bind_stepLottery (α : BkProb) (s : BkProfile X) {g : List (BkAct X)}
    (hg : g ∈ (bkTree X).H) :
    bkLotteryT α s g = ((bkForm X α).stepLottery s g).bind (bkLotteryT α s) := by
  by_cases hn : (bkTree X).IsNonterminal g
  · rcases hp : bkPlayer g with _ | i
    · -- chance moves
      have hc : (bkForm X α).IsChanceHistory g := ⟨hn, hp⟩
      obtain ⟨xs, y, rfl⟩ := bk_chance_cases hn hp
      have hcnt : cntC (brounds xs ++ [Sum.inl (Sum.inl y), (Sum.inl (Sum.inr false) : BkAct X)])
          = xs.length := by rw [cntC_append, cntC_brounds, cntC_pair, add_zero]
      have hB := bbreak_terminal xs y
      have hBm : brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ++
          [(Sum.inr true : BkAct X)] ∈ (bkTree X).H := by simpa using hB.1
      have hCm : brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ++
          [(Sum.inr false : BkAct X)] ∈ (bkTree X).H := by
        simpa [bcont_eq] using brounds_mem (xs ++ [y])
      rw [(bkForm X α).stepLottery_of_chance s hc, PMF.bind_map]
      change bkLotteryT α s _ = (bkChance X α).bind _
      rw [bkChance, PMF.bind_map]
      ext z
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.ofFintype_apply,
        PMF.ofFintype_apply]
      simp only [↓reduceIte, Bool.false_eq_true, Function.comp_apply]
      rw [bkLotteryT_of_mem α s hg, bkLotteryT_of_mem α s hBm, bkLotteryT_of_mem α s hCm,
        bkLottery_terminal α s (g := _ ++ [Sum.inr true]) (by simpa using hB)]
      simp only [bkLottery, PMF.map_apply, hcnt]
      rw [tsum_eq_zero_add' ENNReal.summable]
      have e0 : (bkTree X).outcomeFrom (fillBk s (xs.length + 0)) _ hg =
          ⟨Sum.inl (brounds xs ++ [Sum.inl (Sum.inl y), Sum.inl (Sum.inr false)] ++
            [Sum.inr true]), (bkTree X).isTerminal_inl.mpr (by simpa using hB)⟩ := by
        apply Subtype.ext
        change bkOut s _ _ hg = _
        rw [bkOut_chance]
        simp
      have e1 : ∀ b : ℕ, (bkTree X).outcomeFrom (fillBk s (xs.length + (b + 1))) _ hg =
          (bkTree X).outcomeFrom (fillBk s (cntC (brounds xs ++ [Sum.inl (Sum.inl y),
            Sum.inl (Sum.inr false)] ++ [(Sum.inr false : BkAct X)]) + b)) _ hCm := fun b => by
        apply Subtype.ext
        change bkOut s _ _ hg = bkOut s _ _ hCm
        rw [bkOut_chance, cntC_append, hcnt, cntC_cont]
        simp only [show ¬xs.length = xs.length + (b + 1) by omega, ↓reduceIte]
        rw [show xs.length + (b + 1) = xs.length + 1 + b by ring]
        exact bkOut_congr s _ (by simp [bcont_eq]) _ _
      have g0 : bkGeom α 0 = ENNReal.ofReal α := by simp [bkGeom_apply]
      have g1 : ∀ b, bkGeom α (b + 1) = ENNReal.ofReal (1 - α) * bkGeom α b := fun b => by
        rw [bkGeom_apply, bkGeom_apply, ← ENNReal.ofReal_mul (by linarith [α.lt_one])]
        congr 1
        ring
      rw [e0, g0, PMF.pure_apply, ← ENNReal.tsum_mul_left]
      congr 1
      · split_ifs <;> simp
      · refine tsum_congr fun b => ?_
        rw [e1 b, g1 b]
        split_ifs <;> simp
    · -- a player moves
      have hnc : ¬(bkForm X α).IsChanceHistory g := fun h => by
        have : bkPlayer g = none := h.2
        rw [hp] at this
        exact absurd this (by simp)
      rw [(bkForm X α).stepLottery_of_not_chance s hnc, PMF.pure_bind]
      change bkLotteryT α s g = bkLotteryT α s ((bkTree X).step ((bkForm X α).fillChance s) g)
      refine Eq.trans ?_ (congrArg (bkLotteryT α s)
        ((bkTree X).step_of_isNonterminal ((bkForm X α).fillChance s) hn)).symm
      have ha : (bkTree X).act ((bkForm X α).fillChance s) g hn = (s i ⟨g, hn, hp⟩).1 :=
        (bkForm X α).act_fillChance s hn hp
      have hm := (bkTree X).act_mem ((bkForm X α).fillChance s) g hn
      rw [bkLotteryT_of_mem α s hg, bkLotteryT_of_mem α s hm]
      have hinl : ∃ a', (bkTree X).act ((bkForm X α).fillChance s) g hn = Sum.inl a' := by
        rcases bk_player_cases hn hp with ⟨xs, rfl, -⟩ | ⟨xs, y, rfl, -⟩
        · obtain ⟨y, hy⟩ := brounds_ext hm
          exact ⟨_, hy⟩
        · obtain ⟨b, hb⟩ := bpropose_ext hm
          exact ⟨_, hb⟩
      obtain ⟨a', ha'⟩ := hinl
      have hc : cntC (g ++ [(bkTree X).act ((bkForm X α).fillChance s) g hn]) = cntC g := by
        rw [cntC_append, ha', cntC_inl, add_zero]
      unfold bkLottery
      congr 1
      funext k
      rw [(bkTree X).outcomeFrom_eq_append_act _ hn]
      have e : (bkTree X).act (fillBk s (cntC g + k)) g hn =
          (bkTree X).act ((bkForm X α).fillChance s) g hn := by
        rw [act_fillBk_player s _ hn hp, ha]
      rw [(bkTree X).outcomeFrom_congr _ (h' := g ++ [(bkTree X).act ((bkForm X α).fillChance s)
        g hn]) (by rw [e]) _ hm, hc]
  · rw [(bkForm X α).stepLottery_of_not_isNonterminal s hn, PMF.pure_bind]

/-- **Consistency of the outcome lottery**, `n` steps: for every `n`, the outcome lottery from `g`
is the lottery over the histories reached after `n` steps of play (project 05's `playLottery`,
with chance's independent draws) followed by the outcome lottery from there. -/
theorem bkLottery_eq_bind_playLottery (α : BkProb) (s : BkProfile X) (n : ℕ) :
    ∀ {g : List (BkAct X)}, g ∈ (bkTree X).H →
      bkLotteryT α s g = ((bkForm X α).playLottery s n g).bind (bkLotteryT α s) := by
  induction n with
  | zero =>
    intro g _
    rw [(bkForm X α).playLottery_zero, PMF.pure_bind]
  | succ n ih =>
    intro g hg
    rw [(bkForm X α).playLottery_succ, PMF.bind_bind, bkLottery_eq_bind_stepLottery α s hg]
    exact lottery_bind_congr _ fun g' hg' =>
      ih ((bkForm X α).mem_support_stepLottery s hg hg').1

/-! ### Exercise 130.2: the analog of Proposition 122.1 -/

/-- Equations (130.1) (O&R, p. 130): `u₁(y*) = (1 − α) u₁(x*)` and `u₂(x*) = (1 − α) u₂(y*)`. -/
def BkEq130 (α : BkProb) (u : Fin 2 → X → ℝ) (x y : X) : Prop :=
  u 0 y = (1 - α) * u 0 x ∧ u 1 x = (1 - α) * u 1 y

/-- An agreement is efficient (O&R, p. 130, as on p. 122 with the utilities `uᵢ` of the game
with a risk of breakdown): no agreement is better for both players. -/
def BkEfficient (u : Fin 2 → X → ℝ) (x : X) : Prop := ¬∃ y, ∀ i, u i x < u i y

variable [TopologicalSpace X] in
/-- The standing hypotheses of Exercise 130.2 besides (130.1), the analogs of those of
Proposition 122.1 (`RubinsteinHyp`) for utilities over agreements alone: `uᵢ ≥ 0` (O&R, p. 130)
and continuous; best agreements `bⁱ` with `uⱼ(bⁱ) = 0` for `j ≠ i` (A2); a strictly monotone
Pareto frontier (A3); and every utility level of each player attained on the Pareto frontier
(the corrected frontier hypothesis, see `claim_7_3_j`). -/
structure BkHyp (u : Fin 2 → X → ℝ) (b : Fin 2 → X) : Prop where
  /-- `uᵢ(x) ≥ 0`. -/
  nonneg : ∀ i x, 0 ≤ u i x
  /-- The utilities are continuous. -/
  cont : ∀ i, Continuous (u i)
  /-- `bⁱ` is a best agreement for `i`. -/
  best : ∀ i x, u i x ≤ u i (b i)
  /-- `u₂(b¹) = 0`. -/
  best0 : u 1 (b 0) = 0
  /-- `u₁(b²) = 0`. -/
  best1 : u 0 (b 1) = 0
  /-- The Pareto frontier is strictly monotone (A3). -/
  a3 : ∀ x, BkEfficient u x → ∀ y, y ≠ x → ¬∀ i, u i x ≤ u i y
  /-- Every utility level is attained on the Pareto frontier. -/
  frontier : ∀ i z, ∃ x, BkEfficient u x ∧ u i x = u i z

/-- The bargaining game of alternating offers with preferences represented by `(1 − α)ᵗ uᵢ(x)`
(`D` valued `0`): the game the risk of breakdown is equivalent to (`bkIsSPE_iff`). -/
noncomputable def bkAltGame [TopologicalSpace X] (α : BkProb) (u : Fin 2 → X → ℝ)
    (hu : ∀ i, Continuous (u i)) (hu0 : ∀ i x, 0 ≤ u i x) : AlternatingOffersGame X where
  pref i := UtilityPref (discVal (1 - α) (u i))
  isBargainingPref i := claim_7_2_f (by linarith [α.lt_one]) (by linarith [α.pos]) (hu i)
    (hu0 i) fun _ _ => Iff.rfl

theorem bkAltGame_rep [TopologicalSpace X] (α : BkProb) (u : Fin 2 → X → ℝ)
    (hu : ∀ i, Continuous (u i)) (hu0 : ∀ i x, 0 ≤ u i x) (i : Fin 2) :
    IsDiscountedRepD (1 - α) (u i) ((bkAltGame α u hu hu0).pref i) :=
  fun _ _ => Iff.rfl

variable [TopologicalSpace X] {α : BkProb} {u : Fin 2 → X → ℝ} {G : AlternatingOffersGame X}

theorem bk_isEfficient_iff (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i)) (x : X) :
    IsEfficient G x ↔ BkEfficient u x := by
  unfold IsEfficient BkEfficient
  simp only [strict_zero_iff hrep]

/-- The solutions of (122.2) for the equivalent game are the solutions of (130.1). -/
theorem bk_isRubinsteinPair_iff (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i))
    (x y : X) :
    IsRubinsteinPair G x y ↔ BkEq130 α u x y ∧ BkEfficient u x ∧ BkEfficient u y := by
  unfold IsRubinsteinPair BkEq130
  rw [indifferent_iff_of_represents (hrep 0), indifferent_iff_of_represents (hrep 1),
    bk_isEfficient_iff hrep, bk_isEfficient_iff hrep]
  simp only [discVal_some, pow_one, pow_zero, one_mul]
  constructor
  · rintro ⟨h0, h1, hx, hy⟩
    exact ⟨⟨h0.symm, h1.symm⟩, hx, hy⟩
  · rintro ⟨⟨h0, h1⟩, hx, hy⟩
    exact ⟨h0.symm, h1.symm, hx, hy⟩

omit [TopologicalSpace X] in
/-- (130.1) has at most one solution in a pair of efficient agreements iff A4 holds for the
equivalent game. -/
theorem bk_assumptionA4_iff [TopologicalSpace X] {G : AlternatingOffersGame X}
    (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i)) :
    AssumptionA4 G ↔ ∃! p : X × X, BkEq130 α u p.1 p.2 ∧ BkEfficient u p.1 ∧ BkEfficient u p.2 := by
  unfold AssumptionA4
  simp only [bk_isRubinsteinPair_iff hrep]

/-- The standing hypotheses `BkHyp` give A2, A3 and the frontier hypothesis for the equivalent
game. -/
theorem BkHyp.assumptions {b : Fin 2 → X} (H : BkHyp u b)
    (hrep : ∀ i, IsDiscountedRepD (1 - α) (u i) (G.pref i)) :
    AssumptionA2 G ∧ AssumptionA3 G ∧ FrontierAttains G := by
  refine ⟨fun i => ⟨b i, fun x => (pref_zero_iff hrep i _ _).mpr (H.best i x), fun j hji => ?_⟩,
    fun x hx y hyx h => H.a3 x ((bk_isEfficient_iff hrep x).mp hx) y hyx
      fun i => (pref_zero_iff hrep i _ _).mp (h i),
    fun i z => ?_⟩
  · have hz : u j (b i) = 0 := by
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
      · exact absurd rfl hji
      · exact H.best0
      · exact H.best1
      · exact absurd rfl hji
    rw [indifferent_iff_of_represents (hrep j), indifferent_iff_of_represents (hrep j)]
    simp [hz]
  · obtain ⟨x, hx, hxz⟩ := H.frontier i z
    refine ⟨x, (bk_isEfficient_iff hrep x).mpr hx, ?_⟩
    rw [indifferent_iff_of_represents (hrep i)]
    simp [hxz]

/-- Conversely the standing hypotheses of Proposition 122.1 for a game represented by
`(1 − α)ᵗ uᵢ(x)` give `BkHyp`. -/
theorem bkHyp_of_rubinsteinHyp {b : Fin 2 → X} (H : RubinsteinHyp G (1 - α) u b) :
    BkHyp u b where
  nonneg i x := u_nonneg H.delta_lt_one H.rep i x
  cont := H.cont
  best i x := (pref_zero_iff H.rep i _ _).mp (H.best i x)
  best0 := H.best0
  best1 := H.best1
  a3 x hx y hyx h := H.a3 x ((bk_isEfficient_iff H.rep x).mpr hx) y hyx
    fun i => (pref_zero_iff H.rep i _ _).mpr (h i)
  frontier i z := by
    obtain ⟨x, hx, hxz⟩ := H.frontier i z
    refine ⟨x, (bk_isEfficient_iff H.rep x).mp hx, ?_⟩
    rw [indifferent_iff_of_represents (H.rep i)] at hxz
    simpa using hxz

omit [TopologicalSpace X] in
/-- The move of a player at a history of type I is the move of `toAlt s`. -/
theorem bk_move_brounds (s : BkProfile X) (xs : List X)
    (hn : (bkTree X).IsNonterminal (brounds xs))
    (hn' : (altOffersForm X).IsNonterminal (rounds xs)) :
    (s (proposerAt xs.length) ⟨brounds xs, hn, bkPlayer_brounds xs⟩).1 =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs) hn') :=
  (act_fillBk_player s 0 hn (bkPlayer_brounds xs)).symm.trans (act_fillBk_brounds s 0 xs hn hn')

omit [TopologicalSpace X] in
/-- The move of a player at a history of type II is the move of `toAlt s`. -/
theorem bk_move_bpropose (s : BkProfile X) (xs : List X) (y : X) :
    (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl y)], isNonterminal_bpropose xs y,
      bkPlayer_propose xs y⟩).1 =
      Sum.inl ((altOffersForm X).act (toAlt s) (rounds xs ++ [Sum.inl y])
        (isNonterminal_rounds_propose xs y)) :=
  (act_fillBk_player s 0 (isNonterminal_bpropose xs y) (bkPlayer_propose xs y)).symm.trans
    (act_fillBk_bpropose s 0 xs y _)

/-- The stationary profile of Exercise 130.2: player 1 always proposes `x*` and accepts `y` iff
`u₁(y) ≥ u₁(y*)`; player 2 always proposes `y*` and accepts `x` iff `u₂(x) ≥ u₂(x*)` (the
profile of Proposition 122.1 for the equivalent game, read in the game with a risk of
breakdown). -/
noncomputable def bkRubProfile (α : BkProb) (u : Fin 2 → X → ℝ) (hu : ∀ i, Continuous (u i))
    (hu0 : ∀ i x, 0 ≤ u i x) (xstar ystar : X) : BkProfile X :=
  ofAlt (rubinsteinProfile (bkAltGame α u hu hu0) xstar ystar)

/-- **Exercise 130.2** (O&R, p. 130), the analog of Proposition 122.1 for the bargaining game
with a risk of breakdown. Let `uᵢ ≥ 0` (with `uᵢ(B) = 0`) satisfy the analogs `BkHyp` of the
hypotheses of Proposition 122.1, `X` connected with two distinct agreements, and let `(x*, y*)` be
the unique pair of efficient agreements satisfying (130.1). Then the stationary profile
`bkRubProfile` is a subgame perfect equilibrium, and in every subgame perfect equilibrium, after
every history of type I of period `t` (with `zₜ = x*` when player 1 proposes, `zₜ = y*` when
player 2 proposes): the proposer proposes `zₜ`, and the responder accepts `zₜ`, accepts every `y`
with `u(y) > u(zₜ)` and rejects every `y` with `u(y) < u(zₜ)` (for him). -/
theorem exercise_130_2 [Nontrivial X] [PreconnectedSpace X] (α : BkProb) {b : Fin 2 → X}
    (H : BkHyp u b)
    (hA4 : ∃! p : X × X, BkEq130 α u p.1 p.2 ∧ BkEfficient u p.1 ∧ BkEfficient u p.2)
    {xstar ystar : X} (hp : BkEq130 α u xstar ystar ∧ BkEfficient u xstar ∧ BkEfficient u ystar) :
    BkIsSPE α u (bkRubProfile α u H.cont H.nonneg xstar ystar) ∧
    ∀ s : BkProfile X, BkIsSPE α u s → ∀ xs : List X,
      (s (proposerAt xs.length) ⟨brounds xs, isNonterminal_brounds xs xstar,
          bkPlayer_brounds xs⟩).1 = Sum.inl (Sum.inl (eqProposal xstar ystar xs.length)) ∧
      (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl (eqProposal xstar ystar
          xs.length))], isNonterminal_bpropose xs _, bkPlayer_propose xs _⟩).1 =
        Sum.inl (Sum.inr true) ∧
      (∀ y, u (responderAt xs.length) (eqProposal xstar ystar xs.length) <
          u (responderAt xs.length) y →
        (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl y)],
          isNonterminal_bpropose xs y, bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr true)) ∧
      (∀ y, u (responderAt xs.length) y <
          u (responderAt xs.length) (eqProposal xstar ystar xs.length) →
        (s (responderAt xs.length) ⟨brounds xs ++ [Sum.inl (Sum.inl y)],
          isNonterminal_bpropose xs y, bkPlayer_propose xs y⟩).1 = Sum.inl (Sum.inr false)) := by
  have : Nonempty X := ⟨xstar⟩
  set G := bkAltGame α u H.cont H.nonneg
  have hrep := bkAltGame_rep α u H.cont H.nonneg
  obtain ⟨hA2, hA3, hFA⟩ := H.assumptions hrep
  have hA4' := (bk_assumptionA4_iff hrep).mpr hA4
  have hp' := (bk_isRubinsteinPair_iff hrep xstar ystar).mpr hp
  obtain ⟨hex, hall⟩ := proposition_122_1 (G := G) (by linarith [α.lt_one]) (by linarith [α.pos])
    hrep H.cont hA2 hA3 hA4' hFA hp'
  refine ⟨(bkIsSPE_iff α hrep _).mpr (by rw [bkRubProfile, toAlt_ofAlt]; exact hex),
    fun s hs xs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall (toAlt s) ((bkIsSPE_iff α hrep s).mp hs) xs
  refine ⟨by rw [bk_move_brounds s xs (isNonterminal_brounds xs xstar)
      (isNonterminal_rounds_of xs xstar), h1],
    by rw [bk_move_bpropose, h2], fun y hy => ?_, fun y hy => ?_⟩
  · rw [bk_move_bpropose, h3 y ((strict_zero_iff hrep _ _ _).mpr hy)]
  · rw [bk_move_bpropose, h4 y ((strict_zero_iff hrep _ _ _).mpr hy)]

/-! ### Split-the-pie with concave utilities (claim 7.4.l) and the Nash limit (claim 7.4.m) -/

/-- The utilities `uᵢ(x₁, x₂) = wᵢ(xᵢ)` of a split-the-pie game (O&R, p. 130). -/
def pieU (w : Fin 2 → ℝ → ℝ) (i : Fin 2) (x : Pie) : ℝ := w i (x.1 i)

theorem continuous_pieU {w : Fin 2 → ℝ → ℝ} (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1))
    (i : Fin 2) : Continuous (pieU w i) :=
  (hwc i).comp_continuous ((continuous_apply i).comp continuous_subtype_val)
    fun x => ⟨x.nonneg i, x.le_one i⟩

/-- **Claim** (O&R, §7.4.4, p. 130), corrected: if the players split a pie with
`uᵢ(x₁, x₂) = wᵢ(xᵢ)`, `wᵢ` increasing, concave and CONTINUOUS on `[0, 1]` with `wᵢ(0) = 0`, there
is a unique pair `(x*, y*)` of efficient agreements satisfying (130.1). This is MWG Exercise
22.E.11(a) (`exercise_22_E_11a`, `exercise_22_E_11a_exists`) with the common discount factor
`δ = 1 − α`. Continuity is needed: `claim_7_4_l_printed_false`. -/
theorem claim_7_4_l (α : BkProb) (w : Fin 2 → ℝ → ℝ)
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) :
    ∃! p : Pie × Pie, BkEq130 α (pieU w) p.1 p.2 ∧ BkEfficient (pieU w) p.1 ∧
      BkEfficient (pieU w) p.2 :=
  (bk_assumptionA4_iff (u := pieU w) (G := concPieGame w hD hwc)
    (concPieGame_rep hD hwc)).mp (concPieGame_assumptionA4 hD hwc)

/-- The standing hypotheses `BkHyp` of Exercise 130.2 hold for split-the-pie with utilities
`wᵢ(xᵢ)` as in `claim_7_4_l` (best agreements `bⁱ = pieOf i 1`, the whole pie to `i`). -/
theorem splitThePie_bkHyp (α : BkProb) (w : Fin 2 → ℝ → ℝ)
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) : BkHyp (pieU w) (fun i => pieOf i 1) :=
  bkHyp_of_rubinsteinHyp (G := concPieGame w hD hwc)
    (splitThePie_rubinsteinHyp (splitThePieGame_isSplitThePiePref _ _ _ _ _ _ _)
      (by linarith [α.lt_one]) (by linarith [α.pos]) (concPieGame_rep hD hwc)
      (continuous_pieU hwc))

/-- **Exercise 130.2** (O&R, p. 130) for split-the-pie with concave utilities: the hypotheses of
`exercise_130_2` hold (an instance of the hypothesis bundle), so its conclusion holds with the
unique solution of (130.1). -/
theorem exercise_130_2_splitThePie (α : BkProb) (w : Fin 2 → ℝ → ℝ)
    (hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α))
    (hwc : ∀ i, ContinuousOn (w i) (Set.Icc 0 1)) :
    ∃ xstar ystar : Pie, (BkEq130 α (pieU w) xstar ystar ∧ BkEfficient (pieU w) xstar ∧
      BkEfficient (pieU w) ystar) ∧
      BkIsSPE α (pieU w) (bkRubProfile α (pieU w) (splitThePie_bkHyp α w hD hwc).cont
        (splitThePie_bkHyp α w hD hwc).nonneg xstar ystar) ∧
      ∀ s : BkProfile Pie, BkIsSPE α (pieU w) s → ∀ xs : List Pie,
        (s (proposerAt xs.length) ⟨brounds xs, isNonterminal_brounds xs xstar,
          bkPlayer_brounds xs⟩).1 = Sum.inl (Sum.inl (eqProposal xstar ystar xs.length)) := by
  have := nontrivial_pie
  have := preconnectedSpace_pie
  obtain ⟨⟨xstar, ystar⟩, hp, -⟩ := claim_7_4_l α w hD hwc
  obtain ⟨h1, h2⟩ := exercise_130_2 α (splitThePie_bkHyp α w hD hwc) (claim_7_4_l α w hD hwc) hp
  exact ⟨xstar, ystar, hp, h1, fun s hs xs => (h2 s hs xs).1⟩

/-- The linear case `uᵢ(x) = xᵢ` (O&R, p. 130 with `wᵢ = id`): the unique solution of (130.1) is
`x* = (1/(2 − α), (1 − α)/(2 − α))`, `y* = ((1 − α)/(2 − α), 1/(2 − α))`, so in every subgame
perfect equilibrium player 1 obtains `1/(2 − α)` immediately (Example 125.1 with `δ = 1 − α`). -/
theorem exercise_130_2_linear (α : BkProb) :
    BkEq130 α (pieU fun _ => id) (pieOf 0 (1 / (2 - α))) (pieOf 0 ((1 - α) / (2 - α))) ∧
      BkEfficient (pieU fun _ => id) (pieOf 0 (1 / (2 - α))) ∧
      BkEfficient (pieU fun _ => id) (pieOf 0 ((1 - α) / (2 - α))) ∧
      ∀ x y : Pie, BkEq130 α (pieU fun _ => id) x y →
        x = pieOf 0 (1 / (2 - α)) ∧ y = pieOf 0 ((1 - α) / (2 - α)) := by
  have h0 := α.pos
  have h1 := α.lt_one
  have h2 : (0 : ℝ) < 2 - α := by linarith
  have ha0 : (0 : ℝ) ≤ 1 / (2 - α) := by positivity
  have ha1 : 1 / (2 - α) ≤ (1 : ℝ) := by rw [div_le_one h2]; linarith
  have hb0 : (0 : ℝ) ≤ (1 - α) / (2 - α) := div_nonneg (by linarith) h2.le
  have hb1 : (1 - α) / (2 - α) ≤ (1 : ℝ) := by rw [div_le_one h2]; linarith
  obtain ⟨ex0, ex1⟩ := pieOf_zero_apply ha0 ha1
  obtain ⟨ey0, ey1⟩ := pieOf_zero_apply hb0 hb1
  have heff : ∀ x : Pie, BkEfficient (pieU fun _ => id) x := fun x ⟨y, hy⟩ => by
    have := hy 0
    have := hy 1
    simp only [pieU, id] at *
    linarith [x.add_eq_one, y.add_eq_one]
  refine ⟨⟨?_, ?_⟩, heff _, heff _, fun x y ⟨e0, e1⟩ => ?_⟩
  · simp only [pieU, id, ex0, ey0]
    field_simp
  · simp only [pieU, id, ex1, ey1]
    field_simp
    ring
  · simp only [pieU, id] at e0 e1
    rw [pie_other_share x, pie_other_share y] at e1
    have hx : x.1 0 = 1 / (2 - α) := by
      field_simp
      nlinarith
    have hy : y.1 0 = (1 - α) / (2 - α) := by
      rw [e0, hx]
      field_simp
    exact ⟨by rw [← hx, pieOf_share], by rw [← hy, pieOf_share]⟩

/-- **Claim** (O&R, §7.4.4, p. 130), as printed, is false: an increasing concave `w` with
`w(0) = 0` need not give a solution of (130.1). With `w(0) = 0`, `w(t) = 1 + t` for `t > 0` (both
players) and `α = 3/4` there is no pair of agreements satisfying (130.1) at all: `w` jumps at `0`
(concave functions on `[0, 1]` may be discontinuous at the endpoints). -/
theorem claim_7_4_l_printed_false :
    ∃ (α : BkProb) (w : ℝ → ℝ), StrictMonoOn w (Set.Icc 0 1) ∧ ConcaveOn ℝ (Set.Icc 0 1) w ∧
      w 0 = 0 ∧ ¬∃ x y : Pie, BkEq130 α (pieU fun _ => w) x y := by
  classical
  let w : ℝ → ℝ := fun t => if t = 0 then 0 else 1 + t
  have hw0 : w 0 = 0 := by simp [w]
  have hwpos : ∀ t, 0 < t → w t = 1 + t := fun t ht => by simp [w, ht.ne']
  refine ⟨⟨3 / 4, by norm_num, by norm_num⟩, w, ?_, ⟨convex_Icc 0 1, ?_⟩, hw0, ?_⟩
  · intro a ha c hc hac
    rw [hwpos c (lt_of_le_of_lt ha.1 hac)]
    rcases ha.1.lt_or_eq with ha0 | ha0
    · rw [hwpos a ha0]
      linarith
    · rw [← ha0, hw0]
      linarith [hc.1]
  · intro a ha c hc p q hp hq hpq
    have hle : ∀ t, 0 ≤ t → w t ≤ 1 + t := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · rw [hwpos t h]
      · rw [← h, hw0]
        norm_num
    simp only [smul_eq_mul]
    by_cases hz : p * a + q * c = 0
    · have hpa : p * a = 0 := by nlinarith [mul_nonneg hp ha.1, mul_nonneg hq hc.1]
      have hqc : q * c = 0 := by nlinarith [mul_nonneg hp ha.1, mul_nonneg hq hc.1]
      have t1 : p * w a = 0 := by
        rcases mul_eq_zero.mp hpa with h | h
        · rw [h, zero_mul]
        · rw [h, hw0, mul_zero]
      have t2 : q * w c = 0 := by
        rcases mul_eq_zero.mp hqc with h | h
        · rw [h, zero_mul]
        · rw [h, hw0, mul_zero]
      rw [t1, t2, hz, hw0, add_zero]
    · have hpos : 0 < p * a + q * c :=
        lt_of_le_of_ne (add_nonneg (mul_nonneg hp ha.1) (mul_nonneg hq hc.1)) (Ne.symm hz)
      rw [hwpos _ hpos]
      nlinarith [mul_le_mul_of_nonneg_left (hle a ha.1) hp,
        mul_le_mul_of_nonneg_left (hle c hc.1) hq]
  · rintro ⟨x, y, e0, e1⟩
    simp only [pieU] at e0 e1
    have hle : ∀ t, 0 ≤ t → w t ≤ 1 + t := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · rw [hwpos t h]
      · rw [← h, hw0]
        norm_num
    change w (y.1 0) = (1 - 3 / 4) * w (x.1 0) at e0
    change w (x.1 1) = (1 - 3 / 4) * w (y.1 1) at e1
    by_cases hx0 : x.1 0 = 0
    · have hx1 : x.1 1 = 1 := by linarith [x.add_eq_one]
      rw [hx1, hwpos 1 one_pos] at e1
      have := hle _ (y.nonneg 1)
      linarith [y.le_one 1]
    · have hxp : 0 < x.1 0 := lt_of_le_of_ne (x.nonneg 0) (Ne.symm hx0)
      rw [hwpos _ hxp] at e0
      by_cases hy0 : y.1 0 = 0
      · rw [hy0, hw0] at e0
        linarith
      · rw [hwpos _ (lt_of_le_of_ne (y.nonneg 0) (Ne.symm hy0))] at e0
        linarith [y.nonneg 0, x.le_one 0]

/-- The solutions of (130.1) for split-the-pie are MWG's stationary configurations with
`δ = 1 − α` (`x*` gives player 1 the share `x`, `y*` the share `w`). -/
theorem bkEq130_isStationary {α : BkProb} {w : Fin 2 → ℝ → ℝ} {x y : Pie}
    (h : BkEq130 α (pieU w) x y) :
    MWG.WelfareBargaining.IsStationary (w 0) (w 1) 1 (1 - α) (x.1 0) (y.1 0) := by
  obtain ⟨e0, e1⟩ := h
  simp only [pieU] at e0 e1
  rw [pie_other_share x, pie_other_share y] at e1
  exact ⟨y.nonneg 0, y.le_one 0, x.nonneg 0, x.le_one 0, e1, e0⟩

/-- **Claim** (O&R, §7.4.4, p. 129; forward reference to §15.4): as the probability of breakdown
`α` tends to `0`, the agreements `x*`, `y*` of the subgame perfect equilibria of the
split-the-pie game with a risk of breakdown (the solutions of (130.1), `exercise_130_2`) converge
to the Nash bargaining solution: if `z` maximises the Nash product `w₁(z) w₂(1 − z)` on `[0, 1]`,
then for every `ε > 0` there is `α₀ > 0` such that for every `α < α₀` every solution `(x*, y*)`
of (130.1) gives player 1 shares within `ε` of `z`. This is MWG Exercise 22.E.11(b)
(`exercise_22_E_11b`) with `δ = 1 − α`, stated for reuse in O&R Chapter 15. -/
theorem claim_7_4_m (w : Fin 2 → ℝ → ℝ) (hmono : ∀ i, StrictMonoOn (w i) (Set.Icc 0 1))
    (hconc : ∀ i, ConcaveOn ℝ (Set.Icc 0 1) (w i)) (hw0 : ∀ i, w i 0 = 0)
    (hwc : ContinuousOn (w 0) (Set.Icc 0 1)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) 1, w 0 y * w 1 (1 - y) ≤ w 0 z * w 1 (1 - z)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : BkProb, (α : ℝ) < α₀ → ∀ x y : Pie, BkEq130 α (pieU w) x y →
      |x.1 0 - z| < ε ∧ |y.1 0 - z| < ε := by
  obtain ⟨δ₀, hδ₀, H⟩ := MWG.WelfareBargaining.exercise_22_E_11b one_pos (hmono 0) hwc hz hmax hε
  refine ⟨min 1 (1 - δ₀), lt_min one_pos (by linarith), fun α hα x y h => ?_⟩
  have hα1 : (α : ℝ) < 1 - δ₀ := lt_of_lt_of_le hα (min_le_right _ _)
  have hD : MWG.WelfareBargaining.RubinsteinData (w 0) (w 1) 1 (1 - α) :=
    ⟨one_pos, by linarith [α.lt_one], by linarith [α.pos], hmono 0, hmono 1, hconc 0, hconc 1,
      hw0 0, hw0 1⟩
  exact H (1 - α) (by linarith) _ _ hD (bkEq130_isStationary h)

/-- A concrete instance of the hypotheses of `claim_7_4_m`: linear utilities `wᵢ = id`, whose
Nash bargaining solution is `z = 1/2`. -/
theorem claim_7_4_m_instance :
    (∀ i : Fin 2, StrictMonoOn ((fun _ => id : Fin 2 → ℝ → ℝ) i) (Set.Icc 0 1)) ∧
      (∀ i : Fin 2, ConcaveOn ℝ (Set.Icc 0 1) ((fun _ => id : Fin 2 → ℝ → ℝ) i)) ∧
      (∀ i : Fin 2, (fun _ => id : Fin 2 → ℝ → ℝ) i 0 = 0) ∧
      ContinuousOn (id : ℝ → ℝ) (Set.Icc 0 1) ∧ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, id y * id (1 - y) ≤ id (1 / 2 : ℝ) * id (1 - 1 / 2 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := MWG.WelfareBargaining.exercise_22_E_11b_instance (m := 1) one_pos
  exact ⟨fun _ => h1, fun _ => concaveOn_id (convex_Icc 0 1), fun _ => rfl, h2, h3, h4⟩

end OR.BargainingGames
