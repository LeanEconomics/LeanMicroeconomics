/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectInformation.SPEExercises

/-!
# Two notable finite horizon games (O&R §6.5, pp. 105-108)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 6, §6.5 "Two Notable Finite Horizon
Games": §6.5.1 the chain-store game, §6.5.2 the centipede game, and Exercise 108.1.

## The centipede game (§6.5.2)

`centipedeForm T` is the game form of p. 107 for any horizon `T`: actions `Bool` (`true` = `C`
continue, `false` = `S` stop), histories `C(t) = replicate t true` (`t ≤ T`) and
`S(m + 1) = replicate m true ++ [false]` (`m < T`), player `centipedeMover t` (player `0` = the
book's player 1 for even `t`, player `1` = the book's player 2 for odd `t`) after `C(t)`.
`centC T` and `centS T m` (the book's `S(m + 1)`) are its terminal histories. The book specifies
the preferences only by ranked triples, so the centipede game is a FAMILY:
`IsCentipedePref T pref` collects the printed strict rankings, and `centipedeGame T pref hp`
is any member. `centipedePayGame T` is the member with the payoffs of Figure 107.1 extended to
every even `T` (`figure_107_1`, `centipedePay_isCentipedePref`). For every member with `T` even
and `T ≥ 2`:
* `claim_6_5_h`: the unique subgame perfect equilibrium is "stop always" (through the finite
  bridge: `bridge_isSubgamePerfect_iff_oneDeviation`, `bridge_act_eq_of_strict`);
* `claim_6_5_i`: every Nash equilibrium has outcome `S(1)` and player 2 stops in period 2;
* `claim_6_5_j`: a profile is a Nash equilibrium iff player 1 stops in period 1 and player 2
  stops in period 2;
* `claim_6_5_k`: the reduced strategic form (Definition 95.1, any choice of representatives)
  has a unique Nash equilibrium.
The general tool is `centipede_outcomeFrom_spec`: the terminal history reached from `C(m)` is
`S(q + 1)` for the first `q ≥ m` at which the mover stops, or `C(T)`.

## Exercise 108.1

`IsEpsEquilibrium u ε a` (no player gains more than `ε` by a unilateral change). The book gives
payoffs only for `T = 6`; we use the extension of Figure 107.1 in which the stopper at `S(t)`
gets `t` and the other player `max(t - 2, 0)`, with `C(T) = (T, T - 1)` (a departure, recorded).
`exercise_108_1`: for every `k ≥ 1` and `ε > 0` there is an even `T ≥ k` such that the strategic
form with payoffs divided by `T` has an `ε`-equilibrium whose first stop is in period `k`
(`exercise_108_1_of_le`: every even `T ≥ max(k, 3/ε)` works).

## The chain-store game (§6.5.1)

The book writes histories as sequences of per-period outcomes `Q = {Out, (In, C), (In, F)}`;
histories are sequences of ACTIONS, so we flatten: `Out ↦ [false]`, `(In, c) ↦ [true, c]`
(`true` = `C`). `chainStoreFlatten q` flattens a list `q : List (Option Bool)` of per-period
outcomes (`none` = `Out`, `some c` = `(In, c)`). `chainStorePos h` is (completed periods,
pending `In`), `chainStoreForm K` the game form, with players `Option (Fin K)` (`none` = `CS`,
`some k` = the book's player `k + 1`). Payoffs: the chain-store's is the sum of its Figure
105.1 payoffs over the cities; player `k`'s preferences are not stated in the book, and we take
its Figure 105.1 payoff in its own city (a departure, recorded).
* `claim_6_5_b_histories`, `claim_6_5_b_player`, `claim_6_5_b_payoff`, `figure_105_1`: the
  printed histories, player function and payoffs;
* `claim_6_5_c`: every terminal history whose outcome in every period is `Out` or `(In, C)` is
  a Nash equilibrium outcome;
* `claim_6_5_d`: in a Nash equilibrium in which player `k` stays out, the chain-store's
  strategy fights if `k` enters;
* `claim_6_5_e`: the unique subgame perfect equilibrium is "every challenger enters, the
  chain-store always cooperates".

Tools: `chainStore_value_le`/`chainStore_value_ge` bound a player's payoff from any history by
backward induction over the state `(completed periods, pending entry)`;
`chainStore_outcome_of_follow` computes the outcome of a profile following given per-period
outcomes; general path lemmas `outcome_eq_outcomeFrom_of_acts`, `acts_of_prefix_outcome`.

Verbal: claims 6_5_a (time is a descriptive device), 6_5_f (reputation), 6_5_l (beliefs).
-/

namespace OR.PerfectInformation

open Kreps.ChoicePreferenceUtility OR.StrategicGames Function

variable {N A : Type*}

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If along the finite history `h` every action is the one `t` prescribes, the terminal history
reached by `t` from `∅` is the one reached from `h`. -/
theorem outcome_eq_outcomeFrom_of_acts (t : Profile F.Strategy) {h : List A} (hh : h ∈ F.H)
    (hact : ∀ j (hj : j < h.length),
      ∃ hn : F.IsNonterminal (h.take j), F.act t (h.take j) hn = h[j]) :
    F.outcome t = F.outcomeFrom t h hh := by
  have key : ∀ m, m ≤ h.length → F.outcomeFrom t (h.take (h.length - m))
      (F.mem_of_prefix_mem (List.take_prefix _ _) hh) = F.outcomeFrom t h hh := by
    intro m
    induction m with
    | zero => intro _; exact F.outcomeFrom_congr t (by simp) _ _
    | succ m ih =>
      intro hm
      obtain ⟨hn, he⟩ := hact (h.length - (m + 1)) (by omega)
      rw [F.outcomeFrom_eq_append_act t hn, ← ih (by omega)]
      refine F.outcomeFrom_congr t ?_ _ _
      have e : h.length - m = h.length - (m + 1) + 1 := by omega
      rw [he, e, List.take_succ_eq_append_getElem (by omega)]
  have := key h.length le_rfl
  simp only [Nat.sub_self, List.take_zero] at this
  exact this

theorem act_congr_hist (s : Profile F.Strategy) {h h' : List A} (e : h = h')
    (hh : F.IsNonterminal h) (hh' : F.IsNonterminal h') : F.act s h hh = F.act s h' hh' := by
  subst e
  rfl

/-- On the path: if the finite history `h` is an initial segment of the (finite) outcome `z` of
`s`, each action along `h` is the one `s` prescribes. -/
theorem acts_of_prefix_outcome (s : Profile F.Strategy) {h z : List A}
    (hz : (F.outcome s).1 = Sum.inl z) (hp : h <+: z) :
    ∀ j (hj : j < h.length), ∃ hn : F.IsNonterminal (h.take j), F.act s (h.take j) hn = h[j] := by
  have ho := (F.definition_93_1_outcome s (F.outcome s)).mpr rfl
  rw [hz] at ho
  obtain ⟨w, rfl⟩ := hp
  intro j hj
  have e1 : (h ++ w).take j = h.take j := List.take_append_of_le_length hj.le
  obtain ⟨hn, he⟩ := ho j (by simp; omega)
  refine ⟨e1 ▸ hn, ?_⟩
  rw [F.act_congr_hist s e1.symm _ hn, he]
  simp [List.getElem_append_left hj]

/-- The action at `h` is the one `sᵢ` prescribes, for any name `i` of the mover. -/
theorem act_eq_strat (s : Profile F.Strategy) {h : List A} (hh : F.IsNonterminal h) {i : N}
    (hp : F.player h = i) : F.act s h hh = (s i ⟨h, hh, hp⟩).1 := by
  subst hp
  rfl

end ExtensiveGameForm

/-! ### The centipede game (§6.5.2): game form -/

/-- The mover after `C(t)`: player `0` (the book's player 1) if `t` is even, player `1` (the
book's player 2) if `t` is odd (O&R, p. 107). -/
def centipedeMover (t : ℕ) : Fin 2 := if t % 2 = 0 then 0 else 1

theorem centipedeMover_succ_ne (t : ℕ) : centipedeMover (t + 1) ≠ centipedeMover t := by
  unfold centipedeMover
  split_ifs with h1 h2 h2 <;> omega

theorem centipedeMover_add_two (t : ℕ) : centipedeMover (t + 2) = centipedeMover t := by
  unfold centipedeMover
  have : (t + 2) % 2 = t % 2 := by omega
  rw [this]

theorem centipedeMover_eq_zero_iff (t : ℕ) : centipedeMover t = 0 ↔ t % 2 = 0 := by
  unfold centipedeMover
  split_ifs with h <;> simp [h]

theorem centipedeMover_eq_one_iff (t : ℕ) : centipedeMover t = 1 ↔ t % 2 = 1 := by
  unfold centipedeMover
  split_ifs with h <;> simp <;> omega

/-- **Claim** (O&R, §6.5.2, p. 107). The game form of the centipede game with horizon `T`:
actions `true` (= `C`, continue) and `false` (= `S`, stop); the histories are
`C(t) = (C, …, C)` of length `t ≤ T` and `S(t) = (C, …, C, S)` of length `t ≤ T`, i.e. the
lists of length at most `T` all of whose entries except the last are `C`; the mover after
`C(t)` is `centipedeMover t`. -/
def centipedeForm (T : ℕ) : ExtensiveGameForm (Fin 2) Bool where
  H := {h | h.length ≤ T ∧ ∀ b ∈ h.dropLast, b = true}
  nil_mem := by simp
  mem_of_append_mem h h' hm := by
    obtain ⟨hl, hd⟩ := hm
    refine ⟨by simp only [List.length_append] at hl; omega, fun b hb => ?_⟩
    by_cases h0 : h' = []
    · subst h0
      exact hd b (by simpa using hb)
    · exact hd b (by
        rw [List.dropLast_append_of_ne_nil h0]
        exact List.mem_append_left _ (List.dropLast_subset _ hb))
  player h := centipedeMover h.length

variable {T : ℕ}

theorem centipede_mem_iff {h : List Bool} :
    h ∈ (centipedeForm T).H ↔ h.length ≤ T ∧ ∀ b ∈ h.dropLast, b = true :=
  Iff.rfl

theorem centipede_mem_append_singleton {h : List Bool} {a : Bool} :
    h ++ [a] ∈ (centipedeForm T).H ↔ h.length < T ∧ ∀ b ∈ h, b = true := by
  rw [centipede_mem_iff, List.dropLast_concat]
  simp only [List.length_append, List.length_singleton]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem centipede_player (h : List Bool) : (centipedeForm T).player h = centipedeMover h.length :=
  rfl

theorem centipede_player_replicate (t : ℕ) :
    (centipedeForm T).player (List.replicate t true) = centipedeMover t := by
  rw [centipede_player, List.length_replicate]

theorem centipede_isNonterminal_iff {h : List Bool} :
    (centipedeForm T).IsNonterminal h ↔ h.length < T ∧ h = List.replicate h.length true := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := centipede_mem_append_singleton.mp ha
    exact ⟨h1, List.eq_replicate_iff.mpr ⟨rfl, h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨true, centipede_mem_append_singleton.mpr ⟨h1, (List.eq_replicate_iff.mp h2).2⟩⟩

theorem centipede_isNonterminal_replicate {t : ℕ} (ht : t < T) :
    (centipedeForm T).IsNonterminal (List.replicate t true) :=
  centipede_isNonterminal_iff.mpr ⟨by simpa using ht, by simp⟩

theorem centipede_replicate_mem {t : ℕ} (ht : t ≤ T) :
    List.replicate t true ∈ (centipedeForm T).H :=
  ⟨by simpa using ht, fun b hb => List.eq_of_mem_replicate (List.dropLast_subset _ hb)⟩

/-- Every action is available after a nonterminal history. -/
theorem centipede_mem_of_isNonterminal {h : List Bool} (hh : (centipedeForm T).IsNonterminal h)
    (a : Bool) : h ++ [a] ∈ (centipedeForm T).H := by
  obtain ⟨h1, h2⟩ := centipede_isNonterminal_iff.mp hh
  exact centipede_mem_append_singleton.mpr ⟨h1, (List.eq_replicate_iff.mp h2).2⟩

theorem centipede_isFiniteTerminal_C (T : ℕ) :
    (centipedeForm T).IsFiniteTerminal (List.replicate T true) :=
  ⟨centipede_replicate_mem le_rfl, fun a ha => by
    have := (centipede_mem_append_singleton.mp ha).1
    simp at this⟩

theorem centipede_isFiniteTerminal_S {m : ℕ} (hm : m < T) :
    (centipedeForm T).IsFiniteTerminal (List.replicate m true ++ [false]) :=
  ⟨centipede_mem_of_isNonterminal (centipede_isNonterminal_replicate hm) false, fun a ha => by
    have := (centipede_mem_append_singleton.mp ha).2 false (by simp)
    simp at this⟩

/-- The terminal history `C(T)` (nobody stops). -/
def centC (T : ℕ) : (centipedeForm T).Terminal :=
  ⟨Sum.inl (List.replicate T true), centipede_isFiniteTerminal_C T⟩

/-- The terminal history `S(m + 1)`: the mover after `C(m)` stops (for `m < T`; `C(T)`
otherwise). -/
def centS (T m : ℕ) : (centipedeForm T).Terminal :=
  if hm : m < T then ⟨Sum.inl (List.replicate m true ++ [false]), centipede_isFiniteTerminal_S hm⟩
  else centC T

theorem centS_val {m : ℕ} (hm : m < T) :
    (centS T m).1 = Sum.inl (List.replicate m true ++ [false]) := by
  simp [centS, hm]

theorem centS_eq {m : ℕ} (hm : m < T) :
    centS T m = ⟨Sum.inl (List.replicate m true ++ [false]), centipede_isFiniteTerminal_S hm⟩ :=
  Subtype.ext (centS_val hm)

theorem centS_ne_centC {m : ℕ} (hm : m < T) : centS T m ≠ centC T := by
  intro he
  have := congrArg Subtype.val he
  rw [centS_val hm] at this
  have h2 := congrArg (fun z => Sum.elim (fun l => false ∈ l) (fun _ => False) z) this
  simp [centC] at h2

theorem centipede_isFinite (T : ℕ) : (centipedeForm T).H.Finite :=
  (List.finite_length_le Bool T).subset fun _ hh => hh.1

/-- The action taken after `C(t)` under `s` (`true` = continue; `true` for `t ≥ T`, where no
action is taken). -/
noncomputable def centipedeAct (T : ℕ) (s : Profile (centipedeForm T).Strategy) (t : ℕ) : Bool :=
  if ht : t < T then (centipedeForm T).act s _ (centipede_isNonterminal_replicate ht) else true

theorem centipedeAct_eq (s : Profile (centipedeForm T).Strategy) {t : ℕ} (ht : t < T) :
    centipedeAct T s t =
      (centipedeForm T).act s (List.replicate t true) (centipede_isNonterminal_replicate ht) := by
  simp [centipedeAct, ht]

/-- The action after `C(t)` depends only on the strategy of the mover. -/
theorem centipedeAct_congr {s s' : Profile (centipedeForm T).Strategy} {t : ℕ}
    (h : s (centipedeMover t) = s' (centipedeMover t)) :
    centipedeAct T s t = centipedeAct T s' t := by
  unfold centipedeAct
  split_ifs with ht
  · rw [(centipedeForm T).act_eq_strat s _ (centipede_player_replicate t),
      (centipedeForm T).act_eq_strat s' _ (centipede_player_replicate t), h]
  · rfl

theorem centipedeAct_of_others {s s' : Profile (centipedeForm T).Strategy} {i : Fin 2}
    (h : others s i = others s' i) {t : ℕ} (hp : centipedeMover t ≠ i) :
    centipedeAct T s t = centipedeAct T s' t :=
  centipedeAct_congr (others_eq_others_iff.mp h _ hp)

/-- The strategy of player `i` that plays `f t` after `C(t)`. -/
def centipedeStrat (T : ℕ) (i : Fin 2) (f : ℕ → Bool) : (centipedeForm T).Strategy i :=
  fun g => ⟨f g.1.length, centipede_mem_of_isNonterminal g.2.1 _⟩

/-- The profile in which player `i` plays `f i t` after `C(t)`. -/
def centipedeProfile (T : ℕ) (f : Fin 2 → ℕ → Bool) : Profile (centipedeForm T).Strategy :=
  fun i => centipedeStrat T i (f i)

theorem centipedeAct_of_strat {s : Profile (centipedeForm T).Strategy} {t : ℕ} (ht : t < T)
    {f : ℕ → Bool} (h : s (centipedeMover t) = centipedeStrat T (centipedeMover t) f) :
    centipedeAct T s t = f t := by
  rw [centipedeAct_eq s ht, (centipedeForm T).act_eq_strat s _ (centipede_player_replicate t), h]
  simp [centipedeStrat]

theorem centipedeAct_profile (f : Fin 2 → ℕ → Bool) {t : ℕ} (ht : t < T) :
    centipedeAct T (centipedeProfile T f) t = f (centipedeMover t) t :=
  centipedeAct_of_strat ht rfl

theorem centipedeAct_update (s : Profile (centipedeForm T).Strategy) (i : Fin 2) (f : ℕ → Bool)
    {t : ℕ} (ht : t < T) :
    centipedeAct T (update s i (centipedeStrat T i f)) t =
      if centipedeMover t = i then f t else centipedeAct T s t := by
  split_ifs with hp
  · subst hp
    exact centipedeAct_of_strat ht (update_self _ _ _)
  · exact centipedeAct_congr (update_of_ne hp _ _)

/-- **The centipede outcome.** The terminal history reached from `C(m)` is `S(q + 1)` for the
first `q ≥ m` after which the mover stops, or `C(T)` if nobody stops. -/
theorem centipede_outcomeFrom_spec (s : Profile (centipedeForm T).Strategy) :
    ∀ m (hm : m ≤ T),
      (∃ q, m ≤ q ∧ q < T ∧ (∀ r, m ≤ r → r < q → centipedeAct T s r = true) ∧
        centipedeAct T s q = false ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centS T q) ∨
      ((∀ r, m ≤ r → r < T → centipedeAct T s r = true) ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centC T) := by
  have key : ∀ d m (hm : m ≤ T), T - m = d →
      (∃ q, m ≤ q ∧ q < T ∧ (∀ r, m ≤ r → r < q → centipedeAct T s r = true) ∧
        centipedeAct T s q = false ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centS T q) ∨
      ((∀ r, m ≤ r → r < T → centipedeAct T s r = true) ∧
        (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centC T) := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hmT : m = T := by omega
      subst hmT
      exact Or.inr ⟨fun r h1 h2 => absurd h2 (by omega),
        (centipedeForm m).outcomeFrom_of_isFiniteTerminal s (centipede_isFiniteTerminal_C m)⟩
    | succ d ih =>
      intro m hm hd
      have hmT : m < T := by omega
      have hnt := centipede_isNonterminal_replicate hmT
      have hstep := (centipedeForm T).outcomeFrom_eq_append_act s hnt
      have hact := centipedeAct_eq s hmT
      cases ha : centipedeAct T s m with
      | false =>
        refine Or.inl ⟨m, le_rfl, hmT, fun r h1 h2 => absurd h2 (by omega), ha, ?_⟩
        rw [hstep, centS_eq hmT]
        refine Eq.trans ((centipedeForm T).outcomeFrom_congr s (by rw [← hact, ha]) _
          (centipede_isFiniteTerminal_S hmT).1) ?_
        exact (centipedeForm T).outcomeFrom_of_isFiniteTerminal s _
      | true =>
        have e : List.replicate m true ++ [(centipedeForm T).act s _ hnt] =
            List.replicate (m + 1) true := by
          rw [← hact, ha, List.replicate_succ']
        have hrw : (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) =
            (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem (Nat.succ_le_of_lt hmT)) :=
          hstep.trans ((centipedeForm T).outcomeFrom_congr s e _ _)
        rcases ih (m + 1) (Nat.succ_le_of_lt hmT) (by omega) with
          ⟨q, hq1, hq2, hq3, hq4, hq5⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨q, by omega, hq2, fun r hr1 hr2 => ?_, hq4, hrw.trans hq5⟩
          rcases Nat.eq_or_lt_of_le hr1 with rfl | hr
          · exact ha
          · exact hq3 r hr hr2
        · refine Or.inr ⟨fun r hr1 hr2 => ?_, hrw.trans h2⟩
          rcases Nat.eq_or_lt_of_le hr1 with rfl | hr
          · exact ha
          · exact h1 r hr hr2
  exact fun m hm => key _ m hm rfl

theorem centipede_outcomeFrom_eq_S (s : Profile (centipedeForm T).Strategy) {m q : ℕ}
    (hm : m ≤ T) (hmq : m ≤ q) (hq : q < T) (hpre : ∀ r, m ≤ r → r < q → centipedeAct T s r = true)
    (hstop : centipedeAct T s q = false) :
    (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centS T q := by
  rcases centipede_outcomeFrom_spec s m hm with ⟨q', h1, h2, h3, h4, h5⟩ | ⟨h1, _⟩
  · rcases lt_trichotomy q' q with hlt | rfl | hgt
    · rw [hpre q' h1 hlt] at h4
      exact absurd h4 (by decide)
    · exact h5
    · rw [h3 q hmq hgt] at hstop
      exact absurd hstop (by decide)
  · rw [h1 q hmq hq] at hstop
    exact absurd hstop (by decide)

theorem centipede_outcomeFrom_eq_C (s : Profile (centipedeForm T).Strategy) {m : ℕ}
    (hm : m ≤ T) (hall : ∀ r, m ≤ r → r < T → centipedeAct T s r = true) :
    (centipedeForm T).outcomeFrom s _ (centipede_replicate_mem hm) = centC T := by
  rcases centipede_outcomeFrom_spec s m hm with ⟨q', h1, h2, _, h4, _⟩ | ⟨_, h2⟩
  · rw [hall q' h1 h2] at h4
    exact absurd h4 (by decide)
  · exact h2

theorem centipede_outcome_eq_S (s : Profile (centipedeForm T).Strategy) {q : ℕ} (hq : q < T)
    (hpre : ∀ r, r < q → centipedeAct T s r = true) (hstop : centipedeAct T s q = false) :
    (centipedeForm T).outcome s = centS T q :=
  centipede_outcomeFrom_eq_S s (Nat.zero_le T) (Nat.zero_le q) hq (fun r _ hr => hpre r hr) hstop

theorem centipede_outcome_eq_C (s : Profile (centipedeForm T).Strategy)
    (hall : ∀ r, r < T → centipedeAct T s r = true) : (centipedeForm T).outcome s = centC T :=
  centipede_outcomeFrom_eq_C s (Nat.zero_le T) (fun r _ hr => hall r hr)

theorem centipede_outcome_spec (s : Profile (centipedeForm T).Strategy) :
    (∃ q, q < T ∧ (∀ r, r < q → centipedeAct T s r = true) ∧ centipedeAct T s q = false ∧
      (centipedeForm T).outcome s = centS T q) ∨
    ((∀ r, r < T → centipedeAct T s r = true) ∧ (centipedeForm T).outcome s = centC T) := by
  rcases centipede_outcomeFrom_spec s 0 (Nat.zero_le T) with ⟨q, _, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨q, h2, fun r hr => h3 r (Nat.zero_le r) hr, h4, h5⟩
  · exact Or.inr ⟨fun r hr => h1 r (Nat.zero_le r) hr, h2⟩


/-! ### The centipede game: preferences -/

/-- Preference relations of the two players over the terminal histories of `centipedeForm T`. -/
abbrev CentipedePrefs (T : ℕ) : Type :=
  Fin 2 → (centipedeForm T).Terminal → (centipedeForm T).Terminal → Prop

/-- **Claim** (O&R, §6.5.2, p. 107). The preferences of the centipede game, as printed (only
ranked triples, so the centipede game is a family): for `t ≤ T - 3` the mover `P(C(t))` prefers
`S(t + 3)` to `S(t + 1)` to `S(t + 2)`; player 1 prefers `C(T)` to `S(T - 1)` to `S(T)`; player 2
prefers `S(T)` to `C(T)`. (`centS T m` is the book's `S(m + 1)`.) -/
structure IsCentipedePref (T : ℕ) (pref : CentipedePrefs T) : Prop where
  /-- `S(t + 3) ≻ S(t + 1) ≻ S(t + 2)` for the mover after `C(t)`, `t ≤ T - 3`. -/
  mid : ∀ t, t + 3 ≤ T →
    Strict (pref (centipedeMover t)) (centS T (t + 2)) (centS T t) ∧
      Strict (pref (centipedeMover t)) (centS T t) (centS T (t + 1))
  /-- Player 1: `C(T) ≻ S(T - 1) ≻ S(T)`. -/
  last_one : Strict (pref 0) (centC T) (centS T (T - 2)) ∧
    Strict (pref 0) (centS T (T - 2)) (centS T (T - 1))
  /-- Player 2: `S(T) ≻ C(T)`. -/
  last_two : Strict (pref 1) (centS T (T - 1)) (centC T)

/-- **Claim** (O&R, §6.5.2, p. 107). A centipede game: the game form `centipedeForm T` with any
preference relations `pref` (members of the family satisfy `IsCentipedePref T pref`). -/
abbrev centipedeGame (T : ℕ) (pref : CentipedePrefs T) (hp : ∀ i, IsPreference (pref i)) :
    ExtensiveGame (Fin 2) Bool where
  form := centipedeForm T
  pref := pref
  isPreference := hp

theorem centipedeMover_sub_two (hT : Even T) (h2 : 2 ≤ T) : centipedeMover (T - 2) = 0 := by
  obtain ⟨r, rfl⟩ := hT
  rw [centipedeMover_eq_zero_iff]
  omega

theorem centipedeMover_sub_one (hT : Even T) (h2 : 2 ≤ T) : centipedeMover (T - 1) = 1 := by
  obtain ⟨r, rfl⟩ := hT
  rw [centipedeMover_eq_one_iff]
  omega

variable {pref : CentipedePrefs T}

/-- The mover after `C(m)` strictly prefers stopping, `S(m + 1)`, to the stop of the other
player in the next period, `S(m + 2)` (for `m + 1 < T`). -/
theorem IsCentipedePref.strict_stop (hc : IsCentipedePref T pref) (hT : Even T) (h2 : 2 ≤ T)
    {m : ℕ} (hm : m + 1 < T) :
    Strict (pref (centipedeMover m)) (centS T m) (centS T (m + 1)) := by
  by_cases h3 : m + 3 ≤ T
  · exact (hc.mid m h3).2
  · have hm2 : m = T - 2 := by
      obtain ⟨r, rfl⟩ := hT
      omega
    have e : m + 1 = T - 1 := by omega
    rw [e, hm2, centipedeMover_sub_two hT h2]
    exact hc.last_one.2

/-- The mover after `C(T - 1)` (player 2) strictly prefers `S(T)` to `C(T)`. -/
theorem IsCentipedePref.strict_last (hc : IsCentipedePref T pref) (hT : Even T) (h2 : 2 ≤ T) :
    Strict (pref (centipedeMover (T - 1))) (centS T (T - 1)) (centC T) := by
  rw [centipedeMover_sub_one hT h2]
  exact hc.last_two

/-! ### The centipede game: subgame perfect equilibrium (claim 6_5_h) -/

/-- The profile in which each player stops at every history. -/
def centipedeStopAll (T : ℕ) : Profile (centipedeForm T).Strategy :=
  (centipedeForm T).ofChoiceProfile (fun _ => false)
    fun _ hh => centipede_mem_of_isNonterminal hh false

theorem centipedeStopAll_eq : centipedeStopAll T = centipedeProfile T fun _ _ => false :=
  rfl

theorem centipede_outcomeFrom_stop (s : Profile (centipedeForm T).Strategy) {h : List Bool}
    (hh : (centipedeForm T).IsNonterminal h) :
    (centipedeForm T).outcomeFrom s (h ++ [false]) (centipede_mem_of_isNonterminal hh false) =
      centS T h.length := by
  obtain ⟨h1, h2⟩ := centipede_isNonterminal_iff.mp hh
  rw [centS_eq h1]
  refine Eq.trans ((centipedeForm T).outcomeFrom_congr s (by rw [← h2]) _
    (centipede_isFiniteTerminal_S h1).1) ?_
  exact (centipedeForm T).outcomeFrom_of_isFiniteTerminal s _

theorem centipede_outcomeFrom_stopAll_continue {h : List Bool}
    (hh : (centipedeForm T).IsNonterminal h) :
    (centipedeForm T).outcomeFrom (centipedeStopAll T) (h ++ [true])
        (centipede_mem_of_isNonterminal hh true) =
      centS T (h.length + 1) := by
  obtain ⟨h1, h2⟩ := centipede_isNonterminal_iff.mp hh
  have e : h ++ [true] = List.replicate (h.length + 1) true := by
    rw [List.replicate_succ', ← h2]
  rw [(centipedeForm T).outcomeFrom_congr _ e _ (centipede_replicate_mem (by omega))]
  by_cases h3 : h.length + 1 < T
  · exact centipede_outcomeFrom_eq_S _ (by omega) le_rfl h3 (fun r h4 h5 => absurd h5 (by omega))
      (by rw [centipedeStopAll_eq, centipedeAct_profile _ h3])
  · have e2 : h.length + 1 = T := by omega
    have : centS T (h.length + 1) = centC T := by simp [centS, h3]
    rw [this]
    exact centipede_outcomeFrom_eq_C _ (by omega) fun r h4 h5 => absurd h5 (by omega)

/-- Under "stop always", the mover at every nonterminal history strictly prefers stopping. -/
theorem centipede_stopAll_strict (hc : IsCentipedePref T pref) (hT : Even T) (h2 : 2 ≤ T)
    {h : List Bool} (hh : (centipedeForm T).IsNonterminal h) :
    Strict (pref ((centipedeForm T).player h))
      ((centipedeForm T).outcomeFrom (centipedeStopAll T) (h ++ [false])
        (centipede_mem_of_isNonterminal hh false))
      ((centipedeForm T).outcomeFrom (centipedeStopAll T) (h ++ [true])
        (centipede_mem_of_isNonterminal hh true)) := by
  rw [centipede_outcomeFrom_stop _ hh, centipede_outcomeFrom_stopAll_continue hh,
    centipede_player]
  obtain ⟨h1, _⟩ := centipede_isNonterminal_iff.mp hh
  by_cases h3 : h.length + 1 < T
  · exact hc.strict_stop hT h2 h3
  · have e : h.length = T - 1 := by omega
    have : centS T (h.length + 1) = centC T := by simp [centS, h3]
    rw [this, e]
    exact hc.strict_last hT h2

/-- **Claim** (O&R, §6.5.2, p. 107). Every centipede game (`T` even, `T ≥ 2`, any preferences
with the printed rankings) has a unique subgame perfect equilibrium, in which each player stops
in every period; its outcome is `S(1)`. Existence uses the one deviation property and
uniqueness strict backward induction, both through the finite bridge to MWG. -/
theorem claim_6_5_h (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) (s : Profile (centipedeForm T).Strategy) :
    ((centipedeGame T pref hp).IsSubgamePerfect s ↔ s = centipedeStopAll T) ∧
      (centipedeForm T).outcome (centipedeStopAll T) = centS T 0 := by
  have hfin := centipede_isFinite T
  have hout : (centipedeForm T).outcome (centipedeStopAll T) = centS T 0 :=
    centipede_outcome_eq_S _ (by omega) (fun r hr => absurd hr (by omega))
      (by rw [centipedeStopAll_eq, centipedeAct_profile _ (by omega)])
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, hout⟩
  · have hact := (centipedeGame T pref hp).bridge_act_eq_of_strict hfin (fun _ => false)
      (fun _ hh => centipede_mem_of_isNonterminal hh false) (h₀ := [])
      (fun h hh _ a ha hne => by
        have ha' : a = true := by simpa using hne
        subst ha'
        exact centipede_stopAll_strict hc hT h2 hh) hs
    funext i
    refine (centipedeForm T).strategy_ext fun k hk hpk => ?_
    subst hpk
    exact ((centipedeForm T).act_eq_strat s hk rfl).symm.trans (hact k hk List.nil_prefix)
  · subst hs
    refine ((centipedeGame T pref hp).bridge_isSubgamePerfect_iff_oneDeviation hfin _).mpr ?_
    intro h hh a ha
    have hst := (centipedeForm T).outcomeFrom_eq_append_act (centipedeStopAll T) hh
    have hf : (centipedeForm T).act (centipedeStopAll T) h hh = false := rfl
    change pref _ _ _
    rw [hst, (centipedeForm T).outcomeFrom_congr _ (by rw [hf]) _
      (centipede_mem_of_isNonterminal hh false)]
    cases a with
    | false => exact (hp _).refl _
    | true => exact (centipede_stopAll_strict hc hT h2 hh).1

/-! ### The centipede game: Nash equilibria (claims 6_5_i, 6_5_j) -/

/-- **Claim** (O&R, §6.5.2, p. 107). In every Nash equilibrium of a centipede game the outcome
is `S(1)` (player 1 stops in the first period; in particular no equilibrium has outcome `C(T)`),
and player 2 stops in period 2. (The book's argument: if the outcome is `C(T)` player 2 gains
by stopping in period `T`; if the play ends with a stop in period `t ≥ 2`, the other player
gains by stopping in period `t - 1`; if player 2 continued in period 2, player 1 would gain by
continuing in period 1 and stopping in period 3, or reaching `C(2)` when `T = 2`.) -/
theorem claim_6_5_i (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) {s : Profile (centipedeForm T).Strategy}
    (hs : (centipedeGame T pref hp).IsNashEquilibrium s) :
    (centipedeForm T).outcome s = centS T 0 ∧ (centipedeForm T).outcome s ≠ centC T ∧
      centipedeAct T s 0 = false ∧ centipedeAct T s 1 = false := by
  have hT1 := centipedeMover_sub_one hT h2
  -- the outcome stops at period 1
  have hq0 : ∃ hq : 0 < T, centipedeAct T s 0 = false ∧
      (centipedeForm T).outcome s = centS T 0 := by
    rcases centipede_outcome_spec s with ⟨q, hq, hpre, hstop, hout⟩ | ⟨hall, hout⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · exact ⟨hq, hstop, hout⟩
      · exfalso
        set j := centipedeMover (q - 1)
        let t := update s j (centipedeStrat T j fun r => decide (r ≠ q - 1))
        have hout' : (centipedeForm T).outcome t = centS T (q - 1) := by
          refine centipede_outcome_eq_S t (by omega) (fun r hr => ?_) ?_
          · rw [centipedeAct_update _ _ _ (by omega)]
            split_ifs
            · simp; omega
            · exact hpre r (by omega)
          · rw [centipedeAct_update _ _ _ (by omega)]
            simp [j]
        have hne := hs j t (others_update s j _)
        change pref j _ _ at hne
        rw [hout, hout'] at hne
        have hstr := hc.strict_stop hT h2 (m := q - 1) (by omega)
        rw [Nat.sub_add_cancel hqpos] at hstr
        exact hstr.2 hne
    · exfalso
      let t := update s 1 (centipedeStrat T 1 fun r => decide (r ≠ T - 1))
      have hout' : (centipedeForm T).outcome t = centS T (T - 1) := by
        refine centipede_outcome_eq_S t (by omega) (fun r hr => ?_) ?_
        · rw [centipedeAct_update _ _ _ (by omega)]
          split_ifs
          · simp; omega
          · exact hall r (by omega)
        · rw [centipedeAct_update _ _ _ (by omega)]
          simp [hT1]
      have hne := hs 1 t (others_update s 1 _)
      change pref 1 _ _ at hne
      rw [hout, hout'] at hne
      have hstr := hc.strict_last hT h2
      rw [hT1] at hstr
      exact hstr.2 hne
  obtain ⟨hq, h0, hout⟩ := hq0
  refine ⟨hout, hout ▸ centS_ne_centC hq, h0, ?_⟩
  -- player 2 stops in period 2
  by_contra h1
  rw [Bool.not_eq_false] at h1
  let t := update s 0 (centipedeStrat T 0 fun r => decide (r ≠ 2))
  have ht0 : centipedeAct T t 0 = true := by
    rw [centipedeAct_update _ _ _ hq]; simp [centipedeMover]
  have ht1 : centipedeAct T t 1 = true := by
    rw [centipedeAct_update _ _ _ (by omega)]; simp [centipedeMover, h1]
  have hne := hs 0 t (others_update s 0 _)
  change pref 0 _ _ at hne
  rw [hout] at hne
  by_cases h4 : 2 < T
  · have hout' : (centipedeForm T).outcome t = centS T 2 := by
      refine centipede_outcome_eq_S t h4 (fun r hr => ?_) ?_
      · interval_cases r
        · exact ht0
        · exact ht1
      · rw [centipedeAct_update _ _ _ h4]; simp [centipedeMover]
    rw [hout'] at hne
    have hstr := (hc.mid 0 (by obtain ⟨r, rfl⟩ := hT; omega)).1
    exact hstr.2 hne
  · have hT2 : T = 2 := by omega
    have hout' : (centipedeForm T).outcome t = centC T :=
      centipede_outcome_eq_C t fun r hr => by
        have hr2 : r < 2 := hT2 ▸ hr
        interval_cases r
        · exact ht0
        · exact ht1
    rw [hout'] at hne
    have hstr := hc.last_one.1
    have e : T - 2 = 0 := by omega
    rw [e] at hstr
    exact hstr.2 hne

/-- **Claim** (O&R, §6.5.2, p. 107). Any pair of strategies in which player 1 stops in period 1
and player 2 stops in period 2 is a Nash equilibrium; with `claim_6_5_i`, these are exactly the
Nash equilibria. -/
theorem claim_6_5_j (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) (s : Profile (centipedeForm T).Strategy) :
    (centipedeGame T pref hp).IsNashEquilibrium s ↔
      centipedeAct T s 0 = false ∧ centipedeAct T s 1 = false := by
  refine ⟨fun hs => ⟨(claim_6_5_i hp hc hT h2 hs).2.2.1, (claim_6_5_i hp hc hT h2 hs).2.2.2⟩,
    fun ⟨h0, h1⟩ => ?_⟩
  have hout : (centipedeForm T).outcome s = centS T 0 :=
    centipede_outcome_eq_S s (by omega) (fun r hr => absurd hr (by omega)) h0
  intro i t ht
  change pref i _ _
  rw [hout]
  fin_cases i
  · have ht1 : centipedeAct T t 1 = false := by
      rw [centipedeAct_of_others ht (t := 1) (by decide), h1]
    cases ht0 : centipedeAct T t 0 with
    | false =>
      rw [centipede_outcome_eq_S t (by omega) (fun r hr => absurd hr (by omega)) ht0]
      exact (hp _).refl _
    | true =>
      rw [centipede_outcome_eq_S t (q := 1) (by omega) (fun r hr => by
        obtain rfl : r = 0 := by omega
        exact ht0) ht1]
      exact (hc.strict_stop hT h2 (m := 0) (by omega)).1
  · have ht0 : centipedeAct T t 0 = false := by
      rw [centipedeAct_of_others ht (t := 0) (by decide), h0]
    rw [centipede_outcome_eq_S t (by omega) (fun r hr => absurd hr (by omega)) ht0]
    exact (hp _).refl _

/-! ### The centipede game: the reduced strategic form (claim 6_5_k) -/

/-- In any strategic game, a Nash equilibrium of a reduced strategic form (Definition 95.1,
representatives `R`) is a Nash equilibrium of the game. -/
theorem reducedForm_isNashEquilibrium_lift {ι : Type*} {S : ι → Type*}
    (G : StrategicGame ι S) {R : ∀ i, Set (S i)} (hR : IsRepresentativeSet G R)
    {r : Profile fun i => ↥(R i)} (hr : (reducedForm G R).IsNashEquilibrium r) :
    G.IsNashEquilibrium fun i => (r i).1 := by
  classical
  intro i b hb
  obtain ⟨y, ⟨hy, hxy⟩, _⟩ := hR i (b i)
  have h1 := hr i (update r i ⟨y, hy⟩) (others_update r i _)
  have e : (fun j => (update r i ⟨y, hy⟩ j).1) = update (fun j => (r j).1) i y := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [update_of_ne hj]
  change G.pref i (fun j => (r j).1) (fun j => (update r i ⟨y, hy⟩ j).1) at h1
  rw [e] at h1
  have h2 := hxy b (update (fun j => (r j).1) i y) (by rw [others_update]; exact hb) rfl
    (update_self _ _ _) i
  exact (G.isPreference i).trans _ _ _ h1 h2.2

/-- In any strategic game, a Nash equilibrium of the game all of whose strategies are
representatives is a Nash equilibrium of the reduced strategic form. -/
theorem reducedForm_isNashEquilibrium_of {ι : Type*} {S : ι → Type*} (G : StrategicGame ι S)
    {R : ∀ i, Set (S i)} {r : Profile fun i => ↥(R i)}
    (hs : G.IsNashEquilibrium fun i => (r i).1) : (reducedForm G R).IsNashEquilibrium r := by
  intro i r' hr'
  exact hs i _ (funext fun j => congrArg Subtype.val (congrFun hr' j))

theorem centipedeAct_congr_of {s s' : Profile (centipedeForm T).Strategy} {t : ℕ} {i : Fin 2}
    (hp : centipedeMover t = i) (h : s i = s' i) : centipedeAct T s t = centipedeAct T s' t := by
  subst hp
  exact centipedeAct_congr h

/-- Two strategies of player 1 that stop in period 1 are equivalent (Definition 95.1). -/
theorem centipede_isEquivalent_zero (hp : ∀ i, IsPreference (pref i)) (hT : 0 < T)
    {x y : (centipedeForm T).Strategy 0}
    (hx : ∀ a : Profile (centipedeForm T).Strategy, a 0 = x → centipedeAct T a 0 = false)
    (hy : ∀ a : Profile (centipedeForm T).Strategy, a 0 = y → centipedeAct T a 0 = false) :
    IsEquivalentStrategy (centipedeGame T pref hp).strategicForm 0 x y := by
  intro a b _ ha hb j
  change Indifferent (pref j) ((centipedeForm T).outcome a) ((centipedeForm T).outcome b)
  rw [centipede_outcome_eq_S a hT (fun r hr => absurd hr (by omega)) (hx a ha),
    centipede_outcome_eq_S b hT (fun r hr => absurd hr (by omega)) (hy b hb)]
  exact ⟨(hp j).refl _, (hp j).refl _⟩

/-- Two strategies of player 2 that stop in period 2 are equivalent (Definition 95.1). -/
theorem centipede_isEquivalent_one (hp : ∀ i, IsPreference (pref i)) (hT : 1 < T)
    {x y : (centipedeForm T).Strategy 1}
    (hx : ∀ a : Profile (centipedeForm T).Strategy, a 1 = x → centipedeAct T a 1 = false)
    (hy : ∀ a : Profile (centipedeForm T).Strategy, a 1 = y → centipedeAct T a 1 = false) :
    IsEquivalentStrategy (centipedeGame T pref hp).strategicForm 1 x y := by
  intro a b hab ha hb j
  change Indifferent (pref j) ((centipedeForm T).outcome a) ((centipedeForm T).outcome b)
  have h0 : centipedeAct T a 0 = centipedeAct T b 0 :=
    centipedeAct_of_others hab (t := 0) (by decide)
  have hout : (centipedeForm T).outcome a = (centipedeForm T).outcome b := by
    cases ha0 : centipedeAct T a 0 with
    | false =>
      rw [centipede_outcome_eq_S a (by omega) (fun r hr => absurd hr (by omega)) ha0,
        centipede_outcome_eq_S b (by omega) (fun r hr => absurd hr (by omega)) (h0 ▸ ha0)]
    | true =>
      have hb0 : centipedeAct T b 0 = true := h0 ▸ ha0
      rw [centipede_outcome_eq_S a (q := 1) hT (fun r hr => by
          obtain rfl : r = 0 := by omega
          exact ha0) (hx a ha),
        centipede_outcome_eq_S b (q := 1) hT (fun r hr => by
          obtain rfl : r = 0 := by omega
          exact hb0) (hy b hb)]
  rw [hout]
  exact ⟨(hp j).refl _, (hp j).refl _⟩

/-- **Claim** (O&R, §6.5.2, p. 107). The reduced strategic form of a centipede game (Definition
95.1, for every choice `R` of representatives) has a unique Nash equilibrium: the class of
player 1's strategies stopping in period 1 against the class of player 2's strategies stopping
in period 2. -/
theorem claim_6_5_k (hp : ∀ i, IsPreference (pref i)) (hc : IsCentipedePref T pref)
    (hT : Even T) (h2 : 2 ≤ T) {R : ∀ i, Set ((centipedeForm T).Strategy i)}
    (hR : IsRepresentativeSet (centipedeGame T pref hp).strategicForm R) :
    ∃! r : Profile fun i => ↥(R i),
      (reducedForm (centipedeGame T pref hp).strategicForm R).IsNashEquilibrium r := by
  set G := centipedeGame T pref hp with hG
  -- the NE of the reduced form stop in periods 1 and 2
  have hstops : ∀ r : Profile fun i => ↥(R i), (reducedForm G.strategicForm R).IsNashEquilibrium r →
      centipedeAct T (fun i => (r i).1) 0 = false ∧ centipedeAct T (fun i => (r i).1) 1 = false :=
    fun r hr => (claim_6_5_j hp hc hT h2 _).mp
      (reducedForm_isNashEquilibrium_lift G.strategicForm hR hr)
  -- any two NE of the reduced form have equivalent, hence equal, representatives
  have key : ∀ r r' : Profile fun i => ↥(R i),
      (reducedForm G.strategicForm R).IsNashEquilibrium r →
      (reducedForm G.strategicForm R).IsNashEquilibrium r' → r' = r := by
    intro r r' hr hr'
    obtain ⟨h0, h1⟩ := hstops r hr
    obtain ⟨h0', h1'⟩ := hstops r' hr'
    funext i
    apply Subtype.ext
    have heq : IsEquivalentStrategy G.strategicForm i (r i).1 (r' i).1 := by
      fin_cases i
      · exact centipede_isEquivalent_zero hp (by omega)
          (fun a ha => (centipedeAct_congr_of (t := 0) (by decide) ha).trans h0)
          (fun a ha => (centipedeAct_congr_of (t := 0) (by decide) ha).trans h0')
      · exact centipede_isEquivalent_one hp (by omega)
          (fun a ha => (centipedeAct_congr_of (t := 1) (by decide) ha).trans h1)
          (fun a ha => (centipedeAct_congr_of (t := 1) (by decide) ha).trans h1')
    exact ((hR i (r i).1).unique ⟨(r' i).2, heq⟩
      ⟨(r i).2, (isEquivalentStrategy_equivalence _ i).refl _⟩)
  have hex : (reducedForm G.strategicForm R).IsNashEquilibrium fun i =>
      ⟨(hR i (centipedeStopAll T i)).exists.choose,
        (hR i (centipedeStopAll T i)).exists.choose_spec.1⟩ := by
    set y : Profile (centipedeForm T).Strategy := fun i =>
      (hR i (centipedeStopAll T i)).exists.choose with hy
    have hyR : ∀ i, IsEquivalentStrategy G.strategicForm i (centipedeStopAll T i) (y i) :=
      fun i => (hR i (centipedeStopAll T i)).exists.choose_spec.2
    refine reducedForm_isNashEquilibrium_of G.strategicForm
      ((claim_6_5_j hp hc hT h2 y).mpr ⟨?_, ?_⟩)
    · by_contra hne
      rw [Bool.not_eq_false] at hne
      have hind := hyR 0 (centipedeStopAll T) (update (centipedeStopAll T) 0 (y 0))
        (others_update _ _ _).symm rfl (update_self _ _ _) 0
      change Indifferent (pref 0) ((centipedeForm T).outcome _) ((centipedeForm T).outcome _)
        at hind
      have ha : (centipedeForm T).outcome (centipedeStopAll T) = centS T 0 :=
        (claim_6_5_h hp hc hT h2 (centipedeStopAll T)).2
      have hb : (centipedeForm T).outcome (update (centipedeStopAll T) 0 (y 0)) = centS T 1 := by
        refine centipede_outcome_eq_S _ (by omega) (fun r hr => ?_) ?_
        · obtain rfl : r = 0 := by omega
          rw [← hne]
          exact centipedeAct_congr_of (by decide) (update_self _ _ _)
        · rw [centipedeAct_congr_of (t := 1) (i := 1) (by decide)
            (update_of_ne (by decide) _ _), centipedeStopAll_eq,
            centipedeAct_profile _ (by omega)]
      rw [ha, hb] at hind
      exact (hc.strict_stop hT h2 (m := 0) (by omega)).2 hind.2
    · by_contra hne
      rw [Bool.not_eq_false] at hne
      set a := update (centipedeStopAll T) 0 (centipedeStrat T 0 fun r => decide (r ≠ 2)) with ha
      have ha1 : a 1 = centipedeStopAll T 1 := update_of_ne (by decide) _ _
      have hind := hyR 1 a (update a 1 (y 1)) (others_update _ _ _).symm ha1
        (update_self _ _ _) 1
      change Indifferent (pref 1) ((centipedeForm T).outcome _) ((centipedeForm T).outcome _)
        at hind
      have ha0 : centipedeAct T a 0 = true := by
        rw [ha, centipedeAct_update _ _ _ (by omega)]
        simp [centipedeMover]
      have hb0 : centipedeAct T (update a 1 (y 1)) 0 = true := by
        rw [centipedeAct_congr_of (t := 0) (i := 0) (by decide) (update_of_ne (by decide) _ _)]
        exact ha0
      have hb1 : centipedeAct T (update a 1 (y 1)) 1 = true := by
        rw [← hne]
        exact centipedeAct_congr_of (by decide) (update_self _ _ _)
      have hoa : (centipedeForm T).outcome a = centS T 1 := by
        refine centipede_outcome_eq_S _ (by omega) (fun r hr => ?_) ?_
        · obtain rfl : r = 0 := by omega
          exact ha0
        · rw [centipedeAct_congr_of (t := 1) (i := 1) (by decide) ha1, centipedeStopAll_eq,
            centipedeAct_profile _ (by omega)]
      rw [hoa] at hind
      by_cases h4 : 2 < T
      · have hob : (centipedeForm T).outcome (update a 1 (y 1)) = centS T 2 := by
          refine centipede_outcome_eq_S _ h4 (fun r hr => ?_) ?_
          · interval_cases r
            · exact hb0
            · exact hb1
          · rw [centipedeAct_congr_of (t := 2) (i := 0) (by decide)
              (update_of_ne (by decide) _ _), ha, centipedeAct_update _ _ _ h4]
            simp [centipedeMover]
        rw [hob] at hind
        exact (hc.strict_stop hT h2 (m := 1) (by obtain ⟨r, rfl⟩ := hT; omega)).2 hind.2
      · have hT2 : T = 2 := by omega
        have hob : (centipedeForm T).outcome (update a 1 (y 1)) = centC T :=
          centipede_outcome_eq_C _ fun r hr => by
            have hr2 : r < 2 := hT2 ▸ hr
            interval_cases r
            · exact hb0
            · exact hb1
        rw [hob] at hind
        have hstr := hc.strict_last hT h2
        have e : T - 1 = 1 := by omega
        rw [e] at hstr
        exact hstr.2 hind.2
  exact ⟨_, hex, fun r' hr' => key _ r' hex hr'⟩

/-! ### Payoffs: Figure 107.1 and its extension to every even horizon -/

/-- Payoffs on a finite history of the centipede game, extending Figure 107.1 to every `T`: at
a history ending with a stop in period `t` the stopper gets `t` and the other player
`max(t - 2, 0)`; at `C(T)` player 1 gets `T` and player 2 gets `T - 1`. -/
noncomputable def centipedePayList (T : ℕ) (i : Fin 2) (h : List Bool) : ℝ :=
  if false ∈ h then
    (if centipedeMover (h.length - 1) = i then (h.length : ℝ) else max ((h.length : ℝ) - 2) 0)
  else if i = 0 then (T : ℝ) else (T : ℝ) - 1

/-- The payoffs of Figure 107.1, extended to every horizon, on terminal histories. -/
noncomputable def centipedePay (T : ℕ) (i : Fin 2) (z : (centipedeForm T).Terminal) : ℝ :=
  Sum.elim (centipedePayList T i) (fun _ => 0) z.1

theorem centipedePay_S {m : ℕ} (hm : m < T) (i : Fin 2) :
    centipedePay T i (centS T m) =
      if centipedeMover m = i then (m : ℝ) + 1 else max ((m : ℝ) - 1) 0 := by
  simp only [centipedePay, centS_val hm, Sum.elim_inl, centipedePayList, List.mem_append,
    List.mem_singleton, or_true, ↓reduceIte, List.length_append, List.length_replicate,
    List.length_singleton, Nat.add_sub_cancel]
  push_cast
  ring_nf

theorem centipedePay_C (i : Fin 2) :
    centipedePay T i (centC T) = if i = 0 then (T : ℝ) else (T : ℝ) - 1 := by
  simp [centipedePay, centC, centipedePayList, List.mem_replicate]

/-- **Figure 107.1** (O&R, p. 107). The six-period centipede game: `S(1) = (1, 0)`,
`S(2) = (0, 2)`, `S(3) = (3, 1)`, `S(4) = (2, 4)`, `S(5) = (5, 3)`, `S(6) = (4, 6)`,
`C(6) = (6, 5)` (`centS 6 m` is `S(m + 1)`). -/
theorem figure_107_1 :
    (centipedePay 6 0 (centS 6 0) = 1 ∧ centipedePay 6 1 (centS 6 0) = 0) ∧
    (centipedePay 6 0 (centS 6 1) = 0 ∧ centipedePay 6 1 (centS 6 1) = 2) ∧
    (centipedePay 6 0 (centS 6 2) = 3 ∧ centipedePay 6 1 (centS 6 2) = 1) ∧
    (centipedePay 6 0 (centS 6 3) = 2 ∧ centipedePay 6 1 (centS 6 3) = 4) ∧
    (centipedePay 6 0 (centS 6 4) = 5 ∧ centipedePay 6 1 (centS 6 4) = 3) ∧
    (centipedePay 6 0 (centS 6 5) = 4 ∧ centipedePay 6 1 (centS 6 5) = 6) ∧
    (centipedePay 6 0 (centC 6) = 6 ∧ centipedePay 6 1 (centC 6) = 5) := by
  simp only [centipedePay_S (T := 6) (by norm_num : (0 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (1 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (2 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (3 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (4 : ℕ) < 6),
    centipedePay_S (T := 6) (by norm_num : (5 : ℕ) < 6), centipedePay_C, centipedeMover]
  norm_num

/-- **Claim** (O&R, §6.5.2, p. 107). The payoffs of Figure 107.1 (extended to every even
`T ≥ 2`) satisfy the printed rankings. -/
theorem centipedePay_isCentipedePref (hT : Even T) (h2 : 2 ≤ T) :
    IsCentipedePref T fun i => UtilityPref (centipedePay T i) := by
  have hc2 : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by rw [Nat.cast_sub h2]; norm_num
  have hc1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  refine ⟨fun t ht => ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [strict_utilityPref_iff]
    rw [centipedePay_S (by omega), centipedePay_S (by omega), centipedePay_S (by omega),
      centipedeMover_add_two]
    simp only [centipedeMover_succ_ne t, ↓reduceIte]
    push_cast
    constructor
    · linarith
    · rw [max_eq_left (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])]
      linarith
  · rw [strict_utilityPref_iff, centipedePay_S (by omega), centipedePay_C,
      centipedeMover_sub_two hT h2]
    simp only [↓reduceIte]
    rw [hc2]
    linarith
  · rw [strict_utilityPref_iff, centipedePay_S (by omega), centipedePay_S (by omega),
      centipedeMover_sub_two hT h2, centipedeMover_sub_one hT h2]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hc2, hc1, max_eq_left (by linarith [(by exact_mod_cast h2 : (2 : ℝ) ≤ T)])]
    linarith
  · rw [strict_utilityPref_iff, centipedePay_S (by omega), centipedePay_C,
      centipedeMover_sub_one hT h2]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [hc1]
    linarith

/-- The centipede game with the payoffs of Figure 107.1 (extended to every horizon). -/
abbrev centipedePayGame (T : ℕ) : ExtensiveGame (Fin 2) Bool :=
  centipedeGame T (fun i => UtilityPref (centipedePay T i)) fun _ => (claim_1_4_b _).1

/-- The game of Figure 107.1 (and every even horizon) is a member of the centipede family, so
its unique subgame perfect equilibrium is "stop always", and its Nash equilibria are the
profiles in which player 1 stops in period 1 and player 2 in period 2. -/
theorem centipedePayGame_equilibria (hT : Even T) (h2 : 2 ≤ T)
    (s : Profile (centipedeForm T).Strategy) :
    ((centipedePayGame T).IsSubgamePerfect s ↔ s = centipedeStopAll T) ∧
      ((centipedePayGame T).IsNashEquilibrium s ↔
        centipedeAct T s 0 = false ∧ centipedeAct T s 1 = false) :=
  ⟨(claim_6_5_h _ (centipedePay_isCentipedePref hT h2) hT h2 s).1,
    claim_6_5_j _ (centipedePay_isCentipedePref hT h2) hT h2 s⟩

/-! ### Exercise 108.1: ε-equilibria of the centipede game -/

/-- **Exercise 108.1** (O&R, p. 108). An `ε`-equilibrium of a strategic game with payoffs `u`:
a profile `a` such that no player has an alternative strategy that increases his payoff by
more than `ε`. -/
def IsEpsEquilibrium {ι : Type*} {S : ι → Type*} (u : ι → Profile S → ℝ) (ε : ℝ)
    (a : Profile S) : Prop :=
  ∀ i (b : Profile S), others b i = others a i → u i b ≤ u i a + ε

theorem centipedePay_S_le {m : ℕ} (hm : m < T) (i : Fin 2) :
    centipedePay T i (centS T m) ≤ (m : ℝ) + 1 := by
  rw [centipedePay_S hm]
  split_ifs
  · exact le_rfl
  · exact max_le (by linarith) (by positivity)

theorem centipedePay_S_ge {m : ℕ} (hm : m < T) (i : Fin 2) :
    (m : ℝ) - 1 ≤ centipedePay T i (centS T m) := by
  rw [centipedePay_S hm]
  split_ifs
  · linarith
  · exact le_max_left _ _

theorem centipedePay_C_le (i : Fin 2) : centipedePay T i (centC T) ≤ T := by
  rw [centipedePay_C]
  split_ifs <;> linarith

/-- **Exercise 108.1** (O&R, p. 108), with an explicit horizon: for `1 ≤ k ≤ T` and
`T ≥ 3/ε`, in the strategic form of the centipede game with the payoffs of Figure 107.1
(extended to horizon `T`) divided by `T`, the profile in which both players continue before
period `k` and stop from period `k` on is an `ε`-equilibrium, and the first player to stop does
so in period `k` (outcome `S(k)`). A deviation can only move the first stop to some period
`≤ k + 1`, which gains at most `3` before scaling. -/
theorem exercise_108_1_of_le {k : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T) {ε : ℝ} (hε : 0 < ε)
    (hTε : 3 / ε ≤ T) :
    IsEpsEquilibrium (fun i s => centipedePay T i ((centipedeForm T).outcome s) / T) ε
        (centipedeProfile T fun _ r => decide (r + 1 < k)) ∧
      (centipedeForm T).outcome (centipedeProfile T fun _ r => decide (r + 1 < k)) =
        centS T (k - 1) := by
  set s := centipedeProfile T fun _ r => decide (r + 1 < k) with hs
  have hact : ∀ r, r < T → centipedeAct T s r = decide (r + 1 < k) :=
    fun r hr => centipedeAct_profile _ hr
  have hout : (centipedeForm T).outcome s = centS T (k - 1) :=
    centipede_outcome_eq_S s (by omega) (fun r hr => by rw [hact r (by omega)]; simp; omega)
      (by rw [hact _ (by omega)]; simp; omega)
  refine ⟨fun i b hb => ?_, hout⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hbact : ∀ r, r < T → centipedeMover r ≠ i → centipedeAct T b r = decide (r + 1 < k) :=
    fun r hr hp => (centipedeAct_of_others hb hp).trans (hact r hr)
  -- the deviation payoff is at most `k + 1`
  have hb : centipedePay T i ((centipedeForm T).outcome b) ≤ (k : ℝ) + 1 := by
    rcases centipede_outcome_spec b with ⟨q, hq, hpre, hstop, houtb⟩ | ⟨hall, houtb⟩
    · rw [houtb]
      have hqk : q ≤ k := by
        by_contra hqk
        by_cases hp : centipedeMover (k - 1) = i
        · have hpk : centipedeMover k ≠ i := by
            have := centipedeMover_succ_ne (k - 1)
            rwa [Nat.sub_add_cancel hk, hp] at this
          have := hpre k (by omega)
          rw [hbact k (by omega) hpk] at this
          simp at this
        · have := hpre (k - 1) (by omega)
          rw [hbact (k - 1) (by omega) hp] at this
          simp at this
          omega
      have : (q : ℝ) ≤ k := by exact_mod_cast hqk
      linarith [centipedePay_S_le hq i]
    · rw [houtb]
      have hkT' : k = T := by
        by_contra hkT'
        by_cases hp : centipedeMover (k - 1) = i
        · have hpk : centipedeMover k ≠ i := by
            have := centipedeMover_succ_ne (k - 1)
            rwa [Nat.sub_add_cancel hk, hp] at this
          have := hall k (by omega)
          rw [hbact k (by omega) hpk] at this
          simp at this
        · have := hall (k - 1) (by omega)
          rw [hbact (k - 1) (by omega) hp] at this
          simp at this
          omega
      have e : (T : ℝ) = k := by exact_mod_cast hkT'.symm
      linarith [centipedePay_C_le (T := T) i]
  have hsb : (k : ℝ) - 2 ≤ centipedePay T i ((centipedeForm T).outcome s) := by
    rw [hout]
    have := centipedePay_S_ge (T := T) (m := k - 1) (by omega) i
    rw [Nat.cast_sub hk] at this
    push_cast at this
    linarith
  have h3 : 3 ≤ ε * T := by
    rw [div_le_iff₀ hε] at hTε
    linarith
  change centipedePay T i ((centipedeForm T).outcome b) / T ≤
    centipedePay T i ((centipedeForm T).outcome s) / T + ε
  rw [div_le_iff₀ hTpos, add_mul, div_mul_cancel₀ _ hTpos.ne']
  linarith

/-- **Exercise 108.1** (O&R, p. 108). For every positive integer `k` and every `ε > 0` there is
a horizon `T` (even, `T ≥ k`) such that the strategic form of the centipede game with all payoffs
divided by `T` has an `ε`-equilibrium in which the first player to stop the game does so in
period `k`. (Payoffs: Figure 107.1 extended to horizon `T`; see `centipedePay`.) -/
theorem exercise_108_1 {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Even T ∧ k ≤ T ∧ ∃ s : Profile (centipedeForm T).Strategy,
      IsEpsEquilibrium (fun i s => centipedePay T i ((centipedeForm T).outcome s) / T) ε s ∧
        (centipedeForm T).outcome s = centS T (k - 1) := by
  refine ⟨2 * (k + ⌈3 / ε⌉₊), ⟨k + ⌈3 / ε⌉₊, two_mul _⟩, by omega, _,
    exercise_108_1_of_le hk (by omega) hε ?_⟩
  have := Nat.le_ceil (3 / ε)
  push_cast
  have : (0 : ℝ) ≤ k := by positivity
  linarith

/-! ### The chain-store game (§6.5.1): game form -/

namespace ExtensiveGameForm

variable (F : ExtensiveGameForm N A)

/-- If player `i` does not move at `h`, a profile with the same strategies for the others takes
the same action at `h`. -/
theorem act_of_others {s t : Profile F.Strategy} {i : N} (hst : others t i = others s i)
    {h : List A} (hh : F.IsNonterminal h) (hp : F.player h ≠ i) : F.act t h hh = F.act s h hh := by
  unfold act
  rw [others_eq_others_iff.mp hst _ hp]

/-- A deviation at `h` (`deviateAt`) does not change the action at any other history. -/
theorem act_update_deviateAt_of_ne [DecidableEq N] [DecidableEq A] (s : Profile F.Strategy)
    {h : List A} {a : A} (ha : h ++ [a] ∈ F.H) {g : List A} (hg : F.IsNonterminal g)
    (hne : g ≠ h) :
    F.act (update s (F.player h) (F.deviateAt (s (F.player h)) h a ha)) g hg = F.act s g hg := by
  by_cases hp : F.player g = F.player h
  · rw [F.act_update_self s _ hg hp, F.act_eq_strat s hg hp]
    simp [deviateAt, hne]
  · exact F.act_update_of_ne s _ hg hp

end ExtensiveGameForm

/-- One step of the chain-store's state: `(j, p)` means `j` periods completed and, if `p`, the
challenger of period `j + 1` has entered and the chain-store has not yet responded. -/
def chainStoreNext (st : ℕ × Bool) (b : Bool) : ℕ × Bool :=
  if st.2 then (st.1 + 1, false) else if b then (st.1, true) else (st.1 + 1, false)

/-- The state after a history (read in book order). -/
def chainStorePos (h : List Bool) : ℕ × Bool := h.foldl chainStoreNext (0, false)

/-- The number of periods begun after a history. -/
def chainStoreCount (h : List Bool) : ℕ :=
  (chainStorePos h).1 + if (chainStorePos h).2 then 1 else 0

@[simp] theorem chainStorePos_nil : chainStorePos [] = (0, false) := rfl

theorem chainStorePos_append_singleton (h : List Bool) (b : Bool) :
    chainStorePos (h ++ [b]) = chainStoreNext (chainStorePos h) b := by
  simp [chainStorePos, List.foldl_append]

theorem chainStoreCount_append_singleton (h : List Bool) (b : Bool) :
    chainStoreCount (h ++ [b]) = chainStoreCount h + if (chainStorePos h).2 then 0 else 1 := by
  unfold chainStoreCount
  rw [chainStorePos_append_singleton]
  unfold chainStoreNext
  rcases (chainStorePos h) with ⟨j, p⟩
  cases p <;> cases b <;> simp

theorem chainStoreCount_le_append (h h' : List Bool) :
    chainStoreCount h ≤ chainStoreCount (h ++ h') := by
  induction h' using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [← List.append_assoc, chainStoreCount_append_singleton]
    omega

/-- **Claim** (O&R, §6.5.1, pp. 105-106). The game form of the chain-store game with `K`
cities, with the per-period outcomes flattened into actions (`Out ↦ [false]`,
`(In, c) ↦ [true, c]`, `c = true` meaning `C`): the histories are those in which at most `K`
periods have begun; the player function gives `CS` (`none`) after an entry and challenger `k`
(`some k`, the book's player `k + 1`) after `k` completed periods. -/
def chainStoreForm (K : ℕ) : ExtensiveGameForm (Option (Fin K)) Bool where
  H := {h | chainStoreCount h ≤ K}
  nil_mem := by simp [chainStoreCount]
  mem_of_append_mem h h' hm := le_trans (chainStoreCount_le_append h h') hm
  player h := if (chainStorePos h).2 then none
    else if hk : (chainStorePos h).1 < K then some ⟨(chainStorePos h).1, hk⟩ else none

variable {K : ℕ}

theorem chainStore_mem_iff {h : List Bool} :
    h ∈ (chainStoreForm K).H ↔ chainStoreCount h ≤ K :=
  Iff.rfl

theorem chainStore_mem_append_singleton {h : List Bool} {b : Bool} :
    h ++ [b] ∈ (chainStoreForm K).H ↔
      chainStoreCount h + (if (chainStorePos h).2 then 0 else 1) ≤ K := by
  rw [chainStore_mem_iff, chainStoreCount_append_singleton]

theorem chainStore_isNonterminal_iff {h : List Bool} :
    (chainStoreForm K).IsNonterminal h ↔
      chainStoreCount h ≤ K ∧ ((chainStorePos h).2 = true ∨ chainStoreCount h < K) := by
  rw [ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨b, hb⟩
    rw [chainStore_mem_append_singleton] at hb
    by_cases hp : (chainStorePos h).2 = true
    · simp only [hp, ↓reduceIte] at hb
      exact ⟨by omega, Or.inl hp⟩
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hb
      exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨true, chainStore_mem_append_singleton.mpr ?_⟩
    rcases h2 with h2 | h2
    · simp [h2, h1]
    · split_ifs <;> omega

/-- Every action is available after a nonterminal history. -/
theorem chainStore_mem_of_isNonterminal {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) (b : Bool) : h ++ [b] ∈ (chainStoreForm K).H := by
  obtain ⟨h1, h2⟩ := chainStore_isNonterminal_iff.mp hh
  rw [chainStore_mem_append_singleton]
  rcases h2 with h2 | h2
  · simp [h2, h1]
  · split_ifs <;> omega

/-- After a valid history with a pending entry, fewer than `K` periods are completed. -/
theorem chainStore_lt_of_pending {h : List Bool} (hh : h ∈ (chainStoreForm K).H)
    (hp : (chainStorePos h).2 = true) : (chainStorePos h).1 < K := by
  have : chainStoreCount h ≤ K := hh
  unfold chainStoreCount at this
  simp only [hp, ↓reduceIte] at this
  omega

/-- The terminal (non-nonterminal) histories are those after which all `K` periods are
completed. -/
theorem chainStorePos_of_not_isNonterminal {h : List Bool} (hh : h ∈ (chainStoreForm K).H)
    (hn : ¬(chainStoreForm K).IsNonterminal h) : chainStorePos h = (K, false) := by
  have hc : chainStoreCount h ≤ K := hh
  rw [chainStore_isNonterminal_iff] at hn
  simp only [not_and, not_or, not_lt] at hn
  have h2 := (hn hc).1
  have h3 := (hn hc).2
  simp only [Bool.not_eq_true] at h2
  unfold chainStoreCount at hc h3
  simp only [h2, Bool.false_eq_true, ↓reduceIte, add_zero] at hc h3
  exact Prod.ext (by omega) h2

theorem chainStore_player_of_pending {h : List Bool} (hp : (chainStorePos h).2 = true) :
    (chainStoreForm K).player h = none := by
  simp [chainStoreForm, hp]

theorem chainStore_player_of_not_pending {h : List Bool} (hp : (chainStorePos h).2 = false)
    (hk : (chainStorePos h).1 < K) :
    (chainStoreForm K).player h = some ⟨(chainStorePos h).1, hk⟩ := by
  simp [chainStoreForm, hp, hk]

theorem chainStore_length_le (h : List Bool) :
    h.length ≤ 2 * (chainStorePos h).1 + if (chainStorePos h).2 then 1 else 0 := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih =>
    rw [chainStorePos_append_singleton]
    unfold chainStoreNext
    rcases hl : chainStorePos l with ⟨j, p⟩
    rw [hl] at ih
    cases p <;> cases b <;> simp at ih ⊢ <;> omega

theorem chainStore_hasFiniteHorizon (K : ℕ) : (chainStoreForm K).HasFiniteHorizon :=
  ⟨2 * K, fun h hh => by
    have h1 := chainStore_length_le h
    have h2 : chainStoreCount h ≤ K := hh
    unfold chainStoreCount at h2
    split_ifs at h1 h2 <;> omega⟩

theorem chainStore_isFinite (K : ℕ) : (chainStoreForm K).H.Finite := by
  obtain ⟨L, hL⟩ := chainStore_hasFiniteHorizon K
  exact (List.finite_length_le Bool L).subset fun h hh => hL h hh

/-! ### The chain-store game: flattening per-period outcomes -/

/-- The actions of one period: `Out ↦ [false]`, `(In, c) ↦ [true, c]` (`none` = `Out`,
`some c` = `(In, c)`, `c = true` meaning `C`). -/
def chainStoreChunk : Option Bool → List Bool
  | none => [false]
  | some c => [true, c]

/-- The history of a sequence of per-period outcomes (an element of the book's `Qᵏ`). -/
def chainStoreFlatten (q : List (Option Bool)) : List Bool := q.flatMap chainStoreChunk

theorem chainStoreFlatten_append_singleton (q : List (Option Bool)) (x : Option Bool) :
    chainStoreFlatten (q ++ [x]) = chainStoreFlatten q ++ chainStoreChunk x := by
  simp [chainStoreFlatten, List.flatMap_append]

theorem chainStorePos_flatten (q : List (Option Bool)) :
    chainStorePos (chainStoreFlatten q) = (q.length, false) := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton]
    cases x with
    | none =>
      rw [chainStoreChunk, chainStorePos_append_singleton, ih]
      simp [chainStoreNext]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        chainStorePos_append_singleton, chainStorePos_append_singleton, ih]
      simp [chainStoreNext]

theorem chainStorePos_flatten_in (q : List (Option Bool)) :
    chainStorePos (chainStoreFlatten q ++ [true]) = (q.length, true) := by
  rw [chainStorePos_append_singleton, chainStorePos_flatten]
  simp [chainStoreNext]

/-- Every history is either a sequence of completed periods or such a sequence followed by an
entry. -/
theorem chainStore_parse (h : List Bool) :
    ∃ q, h = chainStoreFlatten q ∨ h = chainStoreFlatten q ++ [true] := by
  induction h using List.reverseRecOn with
  | nil => exact ⟨[], Or.inl rfl⟩
  | append_singleton l b ih =>
    obtain ⟨q, rfl | rfl⟩ := ih
    · cases b with
      | false => exact ⟨q ++ [none], Or.inl (by rw [chainStoreFlatten_append_singleton]; rfl)⟩
      | true => exact ⟨q, Or.inr rfl⟩
    · exact ⟨q ++ [some b], Or.inl (by
        rw [chainStoreFlatten_append_singleton, List.append_assoc]; rfl)⟩

theorem chainStoreCount_flatten (q : List (Option Bool)) :
    chainStoreCount (chainStoreFlatten q) = q.length := by
  simp [chainStoreCount, chainStorePos_flatten]

theorem chainStoreCount_flatten_in (q : List (Option Bool)) :
    chainStoreCount (chainStoreFlatten q ++ [true]) = q.length + 1 := by
  simp [chainStoreCount, chainStorePos_flatten_in]

/-- **Claim** (O&R, §6.5.1, p. 106). The histories of the chain-store game, as printed:
`H = (∪_{k=0}^{K} Qᵏ) ∪ (∪_{k=0}^{K-1} Qᵏ × {In})`, with the player function `P(h) = k + 1` on
`Qᵏ` (`k < K`) and `P(h) = CS` on `Qᵏ × {In}` (sequences of per-period outcomes flattened into
actions by `chainStoreFlatten`). -/
theorem claim_6_5_b_histories (h : List Bool) :
    h ∈ (chainStoreForm K).H ↔
      ∃ q : List (Option Bool), (h = chainStoreFlatten q ∧ q.length ≤ K) ∨
        (h = chainStoreFlatten q ++ [true] ∧ q.length < K) := by
  constructor
  · intro hh
    obtain ⟨q, rfl | rfl⟩ := chainStore_parse h
    · exact ⟨q, Or.inl ⟨rfl, by
        have : chainStoreCount (chainStoreFlatten q) ≤ K := hh
        rwa [chainStoreCount_flatten] at this⟩⟩
    · exact ⟨q, Or.inr ⟨rfl, by
        have : chainStoreCount (chainStoreFlatten q ++ [true]) ≤ K := hh
        rw [chainStoreCount_flatten_in] at this
        omega⟩⟩
  · rintro ⟨q, ⟨rfl, hq⟩ | ⟨rfl, hq⟩⟩
    · change chainStoreCount _ ≤ K
      rw [chainStoreCount_flatten]
      exact hq
    · change chainStoreCount _ ≤ K
      rw [chainStoreCount_flatten_in]
      omega

/-- **Claim** (O&R, §6.5.1, p. 106). The player function: challenger `k + 1` (`some k`) moves
after `k < K` completed periods, the chain-store (`none`) after an entry. -/
theorem claim_6_5_b_player (q : List (Option Bool)) (hq : q.length < K) :
    (chainStoreForm K).player (chainStoreFlatten q) = some ⟨q.length, hq⟩ ∧
      (chainStoreForm K).player (chainStoreFlatten q ++ [true]) = none := by
  constructor
  · simp [chainStoreForm, chainStorePos_flatten, hq]
  · exact chainStore_player_of_pending (by rw [chainStorePos_flatten_in])

/-! ### The chain-store game: payoffs -/

/-- The chain-store's payoff in one city (Figure 105.1): `Out ↦ 5`, `(In, C) ↦ 2`,
`(In, F) ↦ 0`. -/
noncomputable def chainStoreCityCS : Option Bool → ℝ
  | none => 5
  | some true => 2
  | some false => 0

/-- A challenger's payoff in its city (Figure 105.1): `Out ↦ 1`, `(In, C) ↦ 2`,
`(In, F) ↦ 0`. -/
noncomputable def chainStoreCityEnt : Option Bool → ℝ
  | none => 1
  | some true => 2
  | some false => 0

/-- **Figure 105.1** (O&R, p. 105). The payoffs in city `k`: the chain-store prefers `Out` to
`(In, C)` to `(In, F)`; challenger `k` prefers `(In, C)` to `Out` to `(In, F)`. -/
theorem figure_105_1 :
    chainStoreCityCS (some true) < chainStoreCityCS none ∧
      chainStoreCityCS (some false) < chainStoreCityCS (some true) ∧
      chainStoreCityEnt none < chainStoreCityEnt (some true) ∧
      chainStoreCityEnt (some false) < chainStoreCityEnt none := by
  simp only [chainStoreCityCS, chainStoreCityEnt]
  norm_num

/-- The payoff to player `i` of the action `b` taken in the state `st`: the chain-store gets
its city payoff when an entrant stays out (`5`) or when it responds to an entry (`2` for `C`,
`0` for `F`); challenger `k` gets its city payoff in period `k + 1` only. -/
noncomputable def chainStoreEvent (K : ℕ) (i : Option (Fin K)) (st : ℕ × Bool) (b : Bool) :
    ℝ :=
  match i with
  | none => if st.2 then (if b then 2 else 0) else (if b then 0 else 5)
  | some k => if st.1 = k.1 then
      (if st.2 then (if b then 2 else 0) else (if b then 0 else 1)) else 0

/-- Accumulated payoffs along a list of actions from the state `st`. -/
noncomputable def chainStorePayAux (K : ℕ) (i : Option (Fin K)) :
    ℕ × Bool → List Bool → ℝ
  | _, [] => 0
  | st, b :: r => chainStoreEvent K i st b + chainStorePayAux K i (chainStoreNext st b) r

/-- The payoff of player `i` along a finite history. -/
noncomputable def chainStorePayList (K : ℕ) (i : Option (Fin K)) (h : List Bool) : ℝ :=
  chainStorePayAux K i (0, false) h

theorem chainStorePayAux_append (i : Option (Fin K)) (h w : List Bool) (st : ℕ × Bool) :
    chainStorePayAux K i st (h ++ w) =
      chainStorePayAux K i st h + chainStorePayAux K i (h.foldl chainStoreNext st) w := by
  induction h generalizing st with
  | nil => simp [chainStorePayAux]
  | cons b r ih =>
    simp only [List.cons_append, chainStorePayAux, ih, List.foldl_cons]
    ring

@[simp] theorem chainStorePayList_nil (i : Option (Fin K)) : chainStorePayList K i [] = 0 :=
  rfl

theorem chainStorePayList_append_singleton (i : Option (Fin K)) (h : List Bool) (b : Bool) :
    chainStorePayList K i (h ++ [b]) =
      chainStorePayList K i h + chainStoreEvent K i (chainStorePos h) b := by
  simp [chainStorePayList, chainStorePayAux_append, chainStorePayAux, chainStorePos]

/-- The payoffs in the chain-store game on terminal histories: the chain-store's is the sum of
its city payoffs, challenger `k`'s its payoff in its own city (Figure 105.1). -/
noncomputable def chainStorePay (K : ℕ) (i : Option (Fin K)) (z : (chainStoreForm K).Terminal) :
    ℝ :=
  Sum.elim (chainStorePayList K i) (fun _ => 0) z.1

/-- **Claim** (O&R, §6.5.1, pp. 105-106). The chain-store game with `K` cities: the game form
`chainStoreForm K` with the payoffs `chainStorePay K`. -/
abbrev chainStoreGame (K : ℕ) : ExtensiveGame (Option (Fin K)) Bool where
  form := chainStoreForm K
  pref i := UtilityPref (chainStorePay K i)
  isPreference _ := (claim_1_4_b _).1

theorem chainStorePayList_flatten_cs (q : List (Option Bool)) :
    chainStorePayList K none (chainStoreFlatten q) = (q.map chainStoreCityCS).sum := by
  induction q using List.reverseRecOn with
  | nil => rfl
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton, List.map_append, List.sum_append, ← ih]
    cases x with
    | none =>
      simp [chainStoreChunk, chainStorePayList_append_singleton, chainStorePos_flatten,
        chainStoreEvent, chainStoreCityCS]
    | some c =>
      rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
        chainStorePayList_append_singleton, chainStorePayList_append_singleton,
        chainStorePos_flatten_in, chainStorePos_flatten]
      cases c <;> simp [chainStoreEvent, chainStoreCityCS]

theorem chainStorePayList_flatten_ent (q : List (Option Bool)) (k : Fin K) :
    chainStorePayList K (some k) (chainStoreFlatten q) =
      if hk : k.1 < q.length then chainStoreCityEnt q[k.1] else 0 := by
  induction q using List.reverseRecOn with
  | nil => simp [chainStoreFlatten]
  | append_singleton q x ih =>
    rw [chainStoreFlatten_append_singleton]
    have hev : ∀ (p b : Bool), chainStoreEvent K (some k) (q.length, p) b =
        if q.length = k.1 then
          (if p then (if b then 2 else 0) else (if b then 0 else 1)) else 0 := fun _ _ => rfl
    have hval : chainStorePayList K (some k) (chainStoreFlatten q ++ chainStoreChunk x) =
        chainStorePayList K (some k) (chainStoreFlatten q) +
          if q.length = k.1 then chainStoreCityEnt x else 0 := by
      cases x with
      | none =>
        rw [chainStoreChunk, chainStorePayList_append_singleton, chainStorePos_flatten, hev]
        by_cases hq : q.length = k.1 <;> simp [hq, chainStoreCityEnt]
      | some c =>
        rw [chainStoreChunk, show [true, c] = [true] ++ [c] from rfl, ← List.append_assoc,
          chainStorePayList_append_singleton, chainStorePayList_append_singleton,
          chainStorePos_flatten_in, chainStorePos_flatten, hev, hev]
        cases c <;> by_cases hq : q.length = k.1 <;> simp [hq, chainStoreCityEnt]
    rw [hval, ih]
    simp only [List.length_append, List.length_singleton]
    by_cases h1 : k.1 < q.length
    · have h1' : k.1 < q.length + 1 := by omega
      have h1'' : q.length ≠ k.1 := by omega
      simp only [h1, h1', h1'', ↓reduceDIte, ↓reduceIte, List.getElem_append_left h1]
      ring
    · by_cases h2 : k.1 = q.length
      · simp [h2]
      · have h2' : ¬k.1 < q.length + 1 := by omega
        simp only [h1, h2', Ne.symm h2, ↓reduceDIte, ↓reduceIte]
        ring

/-- **Claim** (O&R, §6.5.1, p. 106). Payoffs: at a terminal history with per-period outcomes
`q` (`|q| = K`), the chain-store's payoff is the sum of its payoffs in the `K` cities and
challenger `k`'s is its payoff in city `k` (Figure 105.1). -/
theorem claim_6_5_b_payoff (q : List (Option Bool)) (hq : q.length = K)
    (hz : (chainStoreForm K).IsTerminal (Sum.inl (chainStoreFlatten q))) :
    chainStorePay K none ⟨_, hz⟩ = (q.map chainStoreCityCS).sum ∧
      ∀ k : Fin K, chainStorePay K (some k) ⟨_, hz⟩ = chainStoreCityEnt (q[k.1]'(hq ▸ k.2)) := by
  refine ⟨chainStorePayList_flatten_cs q, fun k => ?_⟩
  change chainStorePayList K (some k) _ = _
  have hk : k.1 < q.length := hq ▸ k.2
  simp only [chainStorePayList_flatten_ent, hk, ↓reduceDIte]

/-! ### The chain-store game: values of profiles -/

theorem chainStorePay_outcomeFrom_step (s : Profile (chainStoreForm K).Strategy)
    (i : Option (Fin K)) {h : List Bool} (hh : (chainStoreForm K).IsNonterminal h) :
    chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh.1) =
      chainStorePay K i ((chainStoreForm K).outcomeFrom s (h ++ [(chainStoreForm K).act s h hh])
        ((chainStoreForm K).act_mem s h hh)) := by
  rw [(chainStoreForm K).outcomeFrom_eq_append_act s hh]

theorem chainStorePay_outcomeFrom_terminal (s : Profile (chainStoreForm K).Strategy)
    (i : Option (Fin K)) {h : List Bool} (hh : h ∈ (chainStoreForm K).H)
    (hn : ¬(chainStoreForm K).IsNonterminal h) :
    chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) = chainStorePayList K i h := by
  rw [(chainStoreForm K).outcomeFrom_of_not_isNonterminal s hh hn]
  rfl

/-- Bounding the payoff from a history by backward induction: if a function `B` of the state
dominates, at every nonterminal history (in a region `R` closed under play), the payoff of the
action `s` takes there plus `B` of the next state, and is nonnegative at the end, then the
payoff from `h` under `s` is at most the payoff of `h` plus `B` of its state. -/
theorem chainStore_value_le (s : Profile (chainStoreForm K).Strategy) (i : Option (Fin K))
    (B : ℕ × Bool → ℝ) (R : ℕ × Bool → Prop) (hR : ∀ st b, R st → R (chainStoreNext st b))
    (hstep : ∀ h (hh : (chainStoreForm K).IsNonterminal h), R (chainStorePos h) →
      chainStoreEvent K i (chainStorePos h) ((chainStoreForm K).act s h hh) +
        B (chainStoreNext (chainStorePos h) ((chainStoreForm K).act s h hh)) ≤
          B (chainStorePos h))
    (hend : R (K, false) → 0 ≤ B (K, false)) :
    ∀ h (hh : h ∈ (chainStoreForm K).H), R (chainStorePos h) →
      chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) ≤
        chainStorePayList K i h + B (chainStorePos h) := by
  have key := (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => ∀ hh : h ∈ (chainStoreForm K).H, R (chainStorePos h) →
      chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) ≤
        chainStorePayList K i h + B (chainStorePos h)) fun h _ ih hh' hRh => by
    by_cases hn : (chainStoreForm K).IsNonterminal h
    · rw [chainStorePay_outcomeFrom_step s i hn]
      have := ih _ ((chainStoreForm K).act_mem s h hn) ((chainStoreForm K).act_mem s h hn)
        (by rw [chainStorePos_append_singleton]; exact hR _ _ hRh)
      rw [chainStorePayList_append_singleton, chainStorePos_append_singleton] at this
      linarith [hstep h hn hRh]
    · rw [chainStorePay_outcomeFrom_terminal s i hh' hn]
      have hp := chainStorePos_of_not_isNonterminal hh' hn
      rw [hp] at hRh ⊢
      linarith [hend hRh]
  exact fun h hh hRh => key h hh hh hRh

/-- The lower-bound version of `chainStore_value_le`. -/
theorem chainStore_value_ge (s : Profile (chainStoreForm K).Strategy) (i : Option (Fin K))
    (B : ℕ × Bool → ℝ) (R : ℕ × Bool → Prop) (hR : ∀ st b, R st → R (chainStoreNext st b))
    (hstep : ∀ h (hh : (chainStoreForm K).IsNonterminal h), R (chainStorePos h) →
      B (chainStorePos h) ≤
        chainStoreEvent K i (chainStorePos h) ((chainStoreForm K).act s h hh) +
          B (chainStoreNext (chainStorePos h) ((chainStoreForm K).act s h hh)))
    (hend : R (K, false) → B (K, false) ≤ 0) :
    ∀ h (hh : h ∈ (chainStoreForm K).H), R (chainStorePos h) →
      chainStorePayList K i h + B (chainStorePos h) ≤
        chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh) := by
  have key := (chainStoreForm K).hasFiniteHorizon_induction (chainStore_hasFiniteHorizon K)
    (P := fun h => ∀ hh : h ∈ (chainStoreForm K).H, R (chainStorePos h) →
      chainStorePayList K i h + B (chainStorePos h) ≤
        chainStorePay K i ((chainStoreForm K).outcomeFrom s h hh)) fun h _ ih hh' hRh => by
    by_cases hn : (chainStoreForm K).IsNonterminal h
    · rw [chainStorePay_outcomeFrom_step s i hn]
      have := ih _ ((chainStoreForm K).act_mem s h hn) ((chainStoreForm K).act_mem s h hn)
        (by rw [chainStorePos_append_singleton]; exact hR _ _ hRh)
      rw [chainStorePayList_append_singleton, chainStorePos_append_singleton] at this
      linarith [hstep h hn hRh]
    · rw [chainStorePay_outcomeFrom_terminal s i hh' hn]
      have hp := chainStorePos_of_not_isNonterminal hh' hn
      rw [hp] at hRh ⊢
      linarith [hend hRh]
  exact fun h hh hRh => key h hh hh hRh

/-- Challenger `k`'s payoff is settled once period `k + 1` is over: from any history after which
more than `k` periods are completed, its payoff is its payoff along that history. -/
theorem chainStore_value_settled (s : Profile (chainStoreForm K).Strategy) (k : Fin K)
    {h : List Bool} (hh : h ∈ (chainStoreForm K).H) (hk : k.1 < (chainStorePos h).1) :
    chainStorePay K (some k) ((chainStoreForm K).outcomeFrom s h hh) =
      chainStorePayList K (some k) h := by
  have hR : ∀ st b, k.1 < st.1 → k.1 < (chainStoreNext st b).1 := by
    intro st b hst
    unfold chainStoreNext
    split_ifs <;> simp <;> omega
  have hev : ∀ st b, k.1 < st.1 → chainStoreEvent K (some k) st b = 0 := by
    intro st b hst
    have : st.1 ≠ k.1 := by omega
    simp only [chainStoreEvent, this, ↓reduceIte]
  have h1 := chainStore_value_le s (some k) (fun _ => 0) (fun st => k.1 < st.1) hR
    (fun h' _ hR' => by rw [hev _ _ hR']; simp) (fun _ => le_rfl) h hh hk
  have h2 := chainStore_value_ge s (some k) (fun _ => 0) (fun st => k.1 < st.1) hR
    (fun h' _ hR' => by rw [hev _ _ hR']; simp) (fun _ => le_rfl) h hh hk
  simp only [add_zero] at h1 h2
  exact le_antisymm h1 h2

/-! ### The chain-store game: plays along a sequence of per-period outcomes -/

theorem chainStore_flatten_mem {q : List (Option Bool)} (hq : q.length ≤ K) :
    chainStoreFlatten q ∈ (chainStoreForm K).H := by
  change chainStoreCount _ ≤ K
  rw [chainStoreCount_flatten]
  exact hq

theorem chainStore_flatten_isNonterminal {q : List (Option Bool)} (hq : q.length < K) :
    (chainStoreForm K).IsNonterminal (chainStoreFlatten q) :=
  chainStore_isNonterminal_iff.mpr ⟨by rw [chainStoreCount_flatten]; omega,
    Or.inr (by rw [chainStoreCount_flatten]; exact hq)⟩

theorem chainStore_flatten_in_isNonterminal {q : List (Option Bool)} (hq : q.length < K) :
    (chainStoreForm K).IsNonterminal (chainStoreFlatten q ++ [true]) :=
  chainStore_isNonterminal_iff.mpr ⟨by rw [chainStoreCount_flatten_in]; omega,
    Or.inl (by rw [chainStorePos_flatten_in])⟩

/-- A profile that, in every period `m + 1`, lets the challenger enter iff the target outcome
`q[m]` is an entry, and then lets the chain-store respond as in `q[m]`, has the terminal history
`chainStoreFlatten q` as outcome. -/
theorem chainStore_outcome_of_follow (t : Profile (chainStoreForm K).Strategy)
    (q : List (Option Bool)) (hq : q.length = K)
    (hin : ∀ m (hm : m < K), (chainStoreForm K).act t (chainStoreFlatten (q.take m))
      (chainStore_flatten_isNonterminal (by simp; omega)) = (q.getD m none).isSome)
    (hresp : ∀ m (hm : m < K) c, q.getD m none = some c →
      (chainStoreForm K).act t (chainStoreFlatten (q.take m) ++ [true])
        (chainStore_flatten_in_isNonterminal (by simp; omega)) = c) :
    ((chainStoreForm K).outcome t).1 = Sum.inl (chainStoreFlatten q) := by
  have key : ∀ d m (hm : m ≤ K), K - m = d →
      (chainStoreForm K).outcomeFrom t _ (chainStore_flatten_mem (q := q.take m) (by simp; omega)) =
        (chainStoreForm K).outcomeFrom t _ (chainStore_flatten_mem (q := q) hq.le) := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hmK : m = K := by omega
      exact (chainStoreForm K).outcomeFrom_congr t (by rw [hmK, ← hq, List.take_length]) _ _
    | succ d ih =>
      intro m hm hd
      have hmK : m < K := by omega
      have hml : m < q.length := by omega
      have hnt := chainStore_flatten_isNonterminal (K := K) (q := q.take m) (by simp; omega)
      rw [(chainStoreForm K).outcomeFrom_eq_append_act t hnt,
        ← ih (m + 1) (by omega) (by omega)]
      have hact := hin m hmK
      have htake : q.take (m + 1) = q.take m ++ [q[m]] := List.take_succ_eq_append_getElem hml
      have hget : q.getD m none = q[m] := by simp [hml]
      rcases hx : q[m] with _ | c
      · refine (chainStoreForm K).outcomeFrom_congr t ?_ _ _
        rw [hact, htake, chainStoreFlatten_append_singleton, hget, hx]
        rfl
      · have hnt' := chainStore_flatten_in_isNonterminal (K := K) (q := q.take m)
          (by simp; omega)
        have e1 : chainStoreFlatten (q.take m) ++ [(chainStoreForm K).act t _ hnt] =
            chainStoreFlatten (q.take m) ++ [true] := by rw [hact, hget, hx]; rfl
        rw [(chainStoreForm K).outcomeFrom_congr t e1 _ hnt'.1,
          (chainStoreForm K).outcomeFrom_eq_append_act t hnt']
        refine (chainStoreForm K).outcomeFrom_congr t ?_ _ _
        rw [hresp m hmK c (by rw [hget, hx]), htake, chainStoreFlatten_append_singleton, hx,
          List.append_assoc]
        rfl
  have h0 := key K 0 (Nat.zero_le K) (by omega)
  have hterm : ¬(chainStoreForm K).IsNonterminal (chainStoreFlatten q) := by
    rw [chainStore_isNonterminal_iff, chainStoreCount_flatten, chainStorePos_flatten]
    simp [hq]
  change ((chainStoreForm K).outcomeFrom t [] _).1 = _
  have e0 : (chainStoreForm K).outcomeFrom t [] (chainStoreForm K).nil_mem =
      (chainStoreForm K).outcomeFrom t _ (chainStore_flatten_mem (q := q.take 0) (by simp)) :=
    (chainStoreForm K).outcomeFrom_congr t (by simp [chainStoreFlatten]) _ _
  rw [e0, h0, (chainStoreForm K).outcomeFrom_of_not_isNonterminal t _ hterm]

/-- The strategy of player `i` that plays `f h` after every history `h` at which it moves. -/
def chainStoreStrat (K : ℕ) (i : Option (Fin K)) (f : List Bool → Bool) :
    (chainStoreForm K).Strategy i :=
  fun g => ⟨f g.1, chainStore_mem_of_isNonterminal g.2.1 _⟩

/-- The profile in which the mover at every history `h` plays `f h`. -/
def chainStoreProfile (K : ℕ) (f : List Bool → Bool) : Profile (chainStoreForm K).Strategy :=
  fun i => chainStoreStrat K i f

theorem chainStore_act_profile (f : List Bool → Bool) {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) :
    (chainStoreForm K).act (chainStoreProfile K f) h hh = f h :=
  rfl

theorem chainStore_pos_of_player_some {h : List Bool} {k : Fin K}
    (hk : (chainStoreForm K).player h = some k) :
    (chainStorePos h).2 = false ∧ (chainStorePos h).1 = k.1 := by
  by_cases h1 : (chainStorePos h).2 = true
  · rw [chainStore_player_of_pending h1] at hk
    cases hk
  · have h1' : (chainStorePos h).2 = false := by simpa using h1
    by_cases h2 : (chainStorePos h).1 < K
    · rw [chainStore_player_of_not_pending h1' h2] at hk
      simp only [Option.some.injEq] at hk
      exact ⟨h1', by rw [← hk]⟩
    · have : (chainStoreForm K).player h = none := by simp [chainStoreForm, h1', h2]
      rw [this] at hk
      cases hk

theorem chainStore_player_of_isNonterminal {h : List Bool}
    (hh : (chainStoreForm K).IsNonterminal h) (hp : (chainStorePos h).2 = false) :
    ∃ hk : (chainStorePos h).1 < K,
      (chainStoreForm K).player h = some ⟨(chainStorePos h).1, hk⟩ := by
  obtain ⟨_, h2⟩ := chainStore_isNonterminal_iff.mp hh
  have hk : (chainStorePos h).1 < K := by
    rcases h2 with h2 | h2
    · rw [hp] at h2
      exact absurd h2 (by decide)
    · unfold chainStoreCount at h2
      simpa [hp] using h2
  exact ⟨hk, chainStore_player_of_not_pending hp hk⟩

/-! ### The chain-store game: Nash equilibria (claims 6_5_c, 6_5_d) -/

/-- **Claim** (O&R, §6.5.1, p. 106). Every terminal history in which the outcome in every period
is `Out` or `(In, C)` is the outcome of a Nash equilibrium. The equilibrium: every challenger
enters iff the target outcome in its period is `(In, C)`; the chain-store cooperates exactly in
those periods and fights elsewhere (its strategy depends only on the period). -/
theorem claim_6_5_c (q : List (Option Bool)) (hq : q.length = K)
    (hno : ∀ x ∈ q, x ≠ some false) :
    ∃ s, (chainStoreGame K).IsNashEquilibrium s ∧
      ((chainStoreForm K).outcome s).1 = Sum.inl (chainStoreFlatten q) := by
  set f : List Bool → Bool := fun h => decide (q.getD (chainStorePos h).1 none = some true)
    with hf
  set s := chainStoreProfile K f with hs
  have hget : ∀ m, q.getD m none = none ∨ q.getD m none = some true := by
    intro m
    by_cases hm : m < q.length
    · have hmem : q.getD m none ∈ q := by simp [hm]
      rcases hx : q.getD m none with _ | c
      · exact Or.inl rfl
      · cases c
        · exact absurd hx (hno _ hmem)
        · exact Or.inr rfl
    · left
      simp [hm]
  have hout : ((chainStoreForm K).outcome s).1 = Sum.inl (chainStoreFlatten q) := by
    refine chainStore_outcome_of_follow s q hq (fun m hm => ?_) (fun m hm c hc => ?_)
    · rw [chainStore_act_profile]
      change decide (q.getD (chainStorePos (chainStoreFlatten (q.take m))).1 none = some true) = _
      rw [chainStorePos_flatten, List.length_take, min_eq_left (by omega)]
      rcases hget m with h1 | h1 <;> rw [h1] <;> rfl
    · rw [chainStore_act_profile]
      change decide (q.getD (chainStorePos (chainStoreFlatten (q.take m) ++ [true])).1 none =
        some true) = _
      rw [chainStorePos_flatten_in, List.length_take, min_eq_left (by omega), hc]
      rcases hget m with h1 | h1
      · rw [h1] at hc
        cases hc
      · rw [h1] at hc
        cases hc
        rfl
  refine ⟨s, fun i t ht => ?_, hout⟩
  change chainStorePay K i _ ≤ chainStorePay K i _
  have hpays : chainStorePay K i ((chainStoreForm K).outcome s) =
      chainStorePayList K i (chainStoreFlatten q) := by
    unfold chainStorePay
    rw [hout]
    rfl
  rw [hpays]
  -- the actions of the players other than `i` are those of `s`
  have hother : ∀ h (hh : (chainStoreForm K).IsNonterminal h), (chainStoreForm K).player h ≠ i →
      (chainStoreForm K).act t h hh = f h :=
    fun h hh hp => (chainStoreForm K).act_of_others ht hh hp
  cases i with
  | none =>
    -- the chain-store
    let B : ℕ × Bool → ℝ := fun st =>
      if st.2 then 2 + ((q.drop (st.1 + 1)).map chainStoreCityCS).sum
      else ((q.drop st.1).map chainStoreCityCS).sum
    have hle := chainStore_value_le t none B (fun _ => True) (fun _ _ _ => trivial)
      (fun h hh _ => ?_) (fun _ => ?_) [] (chainStoreForm K).nil_mem trivial
    · exact hle.trans (le_of_eq (by
        simp [-List.getD_eq_getElem?_getD, B, chainStorePayList_flatten_cs]))
    · rcases hpos : chainStorePos h with ⟨j, p⟩
      cases p with
      | false =>
        obtain ⟨hk, hpl⟩ := chainStore_player_of_isNonterminal hh (by rw [hpos])
        have hjK : j < K := by simpa [hpos] using hk
        rw [hother h hh (by rw [hpl]; simp)]
        have hdrop : q.drop j = q.getD j none :: q.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp [show j < q.length by omega]
        simp only [hf, hpos, B, hdrop, List.map_cons, List.sum_cons]
        rcases hget j with h1 | h1 <;>
          simp [-List.getD_eq_getElem?_getD, h1, chainStoreEvent, chainStoreNext, chainStoreCityCS]
      | true =>
        simp only [B, chainStoreNext, chainStoreEvent, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    · have : (q.map chainStoreCityCS).drop K = [] := List.drop_eq_nil_of_le (by simp [hq])
      simp [-List.getD_eq_getElem?_getD, B, this]
  | some k =>
    -- challenger `k`
    set g := chainStoreCityEnt (q.getD k.1 none) with hg
    have hg1 : 1 ≤ g := by
      rcases hget k.1 with h1 | h1 <;>
        simp [-List.getD_eq_getElem?_getD, hg, h1, chainStoreCityEnt]
    let B : ℕ × Bool → ℝ := fun st => if st.2 then
        (if st.1 < k.1 then g else if st.1 = k.1 then
          (if q.getD k.1 none = some true then 2 else 0) else 0)
      else (if st.1 ≤ k.1 then g else 0)
    have hle := chainStore_value_le t (some k) B (fun _ => True) (fun _ _ _ => trivial)
      (fun h hh _ => ?_) (fun _ => ?_) [] (chainStoreForm K).nil_mem trivial
    · have hk : k.1 < q.length := hq ▸ k.2
      refine hle.trans (le_of_eq ?_)
      simp only [chainStorePayList_nil, chainStorePos_nil, B, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_le, zero_add, chainStorePayList_flatten_ent, hk, ↓reduceDIte, hg]
      simp [hk]
    · rcases hpos : chainStorePos h with ⟨j, p⟩
      cases p with
      | false =>
        obtain ⟨hk, hpl⟩ := chainStore_player_of_isNonterminal hh (by rw [hpos])
        by_cases hjk : j = k.1
        · simp only [B, chainStoreNext, chainStoreEvent, hjk, ↓reduceIte]
          cases (chainStoreForm K).act t h hh
          · simp [-List.getD_eq_getElem?_getD, hg1]
          · rcases hget k.1 with h1 | h1 <;>
              simp [-List.getD_eq_getElem?_getD, h1, hg, chainStoreCityEnt]
        · have hne : (chainStoreForm K).player h ≠ some k := by
            rw [hpl]
            intro he
            apply hjk
            have := congrArg (fun o => Option.map Fin.val o) he
            simpa [hpos] using this
          rw [hother h hh hne]
          simp only [hf, hpos, B, chainStoreNext, chainStoreEvent, hjk, ↓reduceIte]
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · have h1 : j ≤ k.1 := hlt.le
            have h2 : j + 1 ≤ k.1 := hlt
            split_ifs <;> simp_all [-List.getD_eq_getElem?_getD]
          · have h1 : ¬j ≤ k.1 := by omega
            have h2 : ¬j + 1 ≤ k.1 := by omega
            have h3 : ¬j < k.1 := by omega
            split_ifs <;> simp_all [-List.getD_eq_getElem?_getD]
      | true =>
        rw [hother h hh (by rw [chainStore_player_of_pending (by rw [hpos])]; simp)]
        simp only [hf, hpos, B, chainStoreNext, chainStoreEvent, ↓reduceIte]
        rcases lt_trichotomy j k.1 with hlt | rfl | hgt
        · have h1 : j ≠ k.1 := by omega
          have h2 : j + 1 ≤ k.1 := hlt
          simp [-List.getD_eq_getElem?_getD, h1, h2, hlt]
        · rcases hget k.1 with h1 | h1 <;> simp [-List.getD_eq_getElem?_getD, h1]
        · have h1 : j ≠ k.1 := by omega
          have h2 : ¬j + 1 ≤ k.1 := by omega
          have h3 : ¬j < k.1 := by omega
          simp [-List.getD_eq_getElem?_getD, h1, h2, h3]
    · have : ¬K ≤ k.1 := by omega
      simp [-List.getD_eq_getElem?_getD, B, this]

/-- **Claim** (O&R, §6.5.1, p. 106). In any Nash equilibrium in which challenger `k` chooses
`Out` (on the equilibrium path: `(h, Out)` is an initial segment of the outcome, where `h` is a
history after which `k` moves), the chain-store's strategy specifies that it fights if `k`
enters. (Otherwise `k` would gain by entering: `2 > 1`.) -/
theorem claim_6_5_d {s : Profile (chainStoreForm K).Strategy}
    (hs : (chainStoreGame K).IsNashEquilibrium s) {h : List Bool} {k : Fin K}
    (hk : (chainStoreForm K).player h = some k) {z : List Bool}
    (hz : ((chainStoreForm K).outcome s).1 = Sum.inl z) (hpre : h ++ [false] <+: z)
    (hin : (chainStoreForm K).IsNonterminal (h ++ [true])) :
    (chainStoreForm K).act s (h ++ [true]) hin = false := by
  classical
  obtain ⟨hp2, hp1⟩ := chainStore_pos_of_player_some hk
  have hacts := (chainStoreForm K).acts_of_prefix_outcome s hz hpre
  obtain ⟨hnt, hout⟩ := hacts h.length (by simp)
  have e0 : (h ++ [false]).take h.length = h := by simp
  have hh : (chainStoreForm K).IsNonterminal h := e0 ▸ hnt
  have hsh : (chainStoreForm K).act s h hh = false := by
    rw [(chainStoreForm K).act_congr_hist s e0.symm hh hnt, hout]
    simp
  -- the outcome of `s` is reached through `h`, and gives `k` its payoff for `Out`
  have hpath : ∀ (t : Profile (chainStoreForm K).Strategy),
      (∀ j (hj : j < h.length) (hn : (chainStoreForm K).IsNonterminal (h.take j)),
        (chainStoreForm K).act t (h.take j) hn = (chainStoreForm K).act s (h.take j) hn) →
      (chainStoreForm K).outcome t = (chainStoreForm K).outcomeFrom t h hh.1 := by
    intro t ht
    refine (chainStoreForm K).outcome_eq_outcomeFrom_of_acts t hh.1 fun j hj => ?_
    have hj' : j < (h ++ [false]).length := by simp; omega
    obtain ⟨hn, he⟩ := hacts j hj'
    have e1 : (h ++ [false]).take j = h.take j := List.take_append_of_le_length hj.le
    refine ⟨e1 ▸ hn, ?_⟩
    rw [ht j hj, (chainStoreForm K).act_congr_hist s e1.symm _ hn, he]
    simp [List.getElem_append_left hj]
  have hvs : chainStorePay K (some k) ((chainStoreForm K).outcome s) =
      chainStorePayList K (some k) h + 1 := by
    rw [hpath s fun _ _ _ => rfl, chainStorePay_outcomeFrom_step s _ hh]
    have hm : h ++ [(chainStoreForm K).act s h hh] ∈ (chainStoreForm K).H :=
      (chainStoreForm K).act_mem s h hh
    rw [chainStore_value_settled s k hm (by
      rw [chainStorePos_append_singleton, hsh]
      simp [chainStoreNext, hp2, hp1]), chainStorePayList_append_singleton, hsh]
    simp [chainStoreEvent, hp2, hp1]
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have hmem : h ++ [true] ∈ (chainStoreForm K).H := chainStore_mem_of_isNonterminal hh true
  set t := update s ((chainStoreForm K).player h)
    ((chainStoreForm K).deviateAt (s ((chainStoreForm K).player h)) h true hmem) with ht
  have hvt : chainStorePay K (some k) ((chainStoreForm K).outcome t) =
      chainStorePayList K (some k) h + 2 := by
    rw [hpath t fun j hj hn => (chainStoreForm K).act_update_deviateAt_of_ne s hmem hn (by
      intro he
      have := congrArg List.length he
      simp at this
      omega), ht, (chainStoreForm K).outcomeFrom_update_deviateAt s hh hmem,
      chainStorePay_outcomeFrom_step s _ hin]
    have hm : h ++ [true] ++ [(chainStoreForm K).act s (h ++ [true]) hin] ∈ (chainStoreForm K).H :=
      (chainStoreForm K).act_mem s _ hin
    have hpos1 : chainStorePos (h ++ [true]) = (k.1, true) := by
      rw [chainStorePos_append_singleton]
      simp [chainStoreNext, hp2, hp1]
    rw [chainStore_value_settled s k hm (by
      rw [chainStorePos_append_singleton, hpos1]
      simp [chainStoreNext]), chainStorePayList_append_singleton,
      chainStorePayList_append_singleton, hpos1, hc]
    simp [chainStoreEvent, hp2, hp1]
  have hne := hs _ t (others_update _ _ _)
  rw [hk] at hne
  change chainStorePay K (some k) _ ≤ chainStorePay K (some k) _ at hne
  rw [hvs, hvt] at hne
  linarith

/-! ### The chain-store game: the subgame perfect equilibrium (claim 6_5_e) -/

/-- The profile in which every challenger enters and the chain-store always cooperates. -/
def chainStoreSPE (K : ℕ) : Profile (chainStoreForm K).Strategy :=
  (chainStoreForm K).ofChoiceProfile (fun _ => true)
    fun _ hh => chainStore_mem_of_isNonterminal hh true

theorem chainStoreSPE_value_cs {h : List Bool} (hh : h ∈ (chainStoreForm K).H) :
    chainStorePay K none ((chainStoreForm K).outcomeFrom (chainStoreSPE K) h hh) =
      chainStorePayList K none h + 2 * ((K : ℝ) - (chainStorePos h).1) := by
  have hstep : ∀ st : ℕ × Bool, chainStoreEvent K none st true +
      2 * ((K : ℝ) - (chainStoreNext st true).1) = 2 * ((K : ℝ) - st.1) := by
    rintro ⟨j, p⟩
    cases p
    · simp [chainStoreEvent, chainStoreNext]
    · simp [chainStoreEvent, chainStoreNext]
      ring
  have h1 := chainStore_value_le (chainStoreSPE K) none (fun st => 2 * ((K : ℝ) - st.1))
    (fun _ => True) (fun _ _ _ => trivial) (fun h' _ _ => (hstep _).le) (fun _ => by simp) h hh
    trivial
  have h2 := chainStore_value_ge (chainStoreSPE K) none (fun st => 2 * ((K : ℝ) - st.1))
    (fun _ => True) (fun _ _ _ => trivial) (fun h' _ _ => (hstep _).ge) (fun _ => by simp) h hh
    trivial
  exact le_antisymm h1 h2

theorem chainStoreSPE_value_ent (k : Fin K) {h : List Bool} (hh : h ∈ (chainStoreForm K).H) :
    chainStorePay K (some k) ((chainStoreForm K).outcomeFrom (chainStoreSPE K) h hh) =
      chainStorePayList K (some k) h + if (chainStorePos h).1 ≤ k.1 then 2 else 0 := by
  have hstep : ∀ st : ℕ × Bool, chainStoreEvent K (some k) st true +
      (if (chainStoreNext st true).1 ≤ k.1 then (2 : ℝ) else 0) =
        if st.1 ≤ k.1 then 2 else 0 := by
    rintro ⟨j, p⟩
    rcases lt_trichotomy j k.1 with hlt | rfl | hgt
    · have h1 : j ≠ k.1 := by omega
      have h2 : j + 1 ≤ k.1 := hlt
      cases p <;> simp [chainStoreEvent, chainStoreNext, h1, h2, hlt.le]
    · cases p <;> simp [chainStoreEvent, chainStoreNext]
    · have h1 : j ≠ k.1 := by omega
      have h2 : ¬j + 1 ≤ k.1 := by omega
      have h3 : ¬j ≤ k.1 := by omega
      cases p <;> simp [chainStoreEvent, chainStoreNext, h1, h2, h3]
  have hend : ¬K ≤ k.1 := by omega
  have h1 := chainStore_value_le (chainStoreSPE K) (some k)
    (fun st => if st.1 ≤ k.1 then (2 : ℝ) else 0) (fun _ => True) (fun _ _ _ => trivial)
    (fun h' _ _ => (hstep _).le) (fun _ => by simp [hend]) h hh trivial
  have h2 := chainStore_value_ge (chainStoreSPE K) (some k)
    (fun st => if st.1 ≤ k.1 then (2 : ℝ) else 0) (fun _ => True) (fun _ _ _ => trivial)
    (fun h' _ _ => (hstep _).ge) (fun _ => by simp [hend]) h hh trivial
  exact le_antisymm h1 h2

/-- Under "always enter, always cooperate", the mover at every nonterminal history strictly
prefers its action (`In`, respectively `C`) to the alternative. -/
theorem chainStoreSPE_strict {h : List Bool} (hh : (chainStoreForm K).IsNonterminal h) :
    Strict ((chainStoreGame K).pref ((chainStoreForm K).player h))
      ((chainStoreForm K).outcomeFrom (chainStoreSPE K) (h ++ [true])
        (chainStore_mem_of_isNonterminal hh true))
      ((chainStoreForm K).outcomeFrom (chainStoreSPE K) (h ++ [false])
        (chainStore_mem_of_isNonterminal hh false)) := by
  rw [strict_utilityPref_iff]
  rcases hpos : chainStorePos h with ⟨j, p⟩
  cases p with
  | false =>
    obtain ⟨hk, hpl⟩ := chainStore_player_of_isNonterminal hh (by rw [hpos])
    have hk' : j < K := by rw [hpos] at hk; exact hk
    have hpl' : (chainStoreForm K).player h = some ⟨j, hk'⟩ := by
      rw [hpl]
      congr 1
      ext
      simp [hpos]
    rw [hpl', chainStoreSPE_value_ent, chainStoreSPE_value_ent, chainStorePayList_append_singleton,
      chainStorePayList_append_singleton, chainStorePos_append_singleton,
      chainStorePos_append_singleton, hpos]
    simp [chainStoreEvent, chainStoreNext]
  | true =>
    rw [chainStore_player_of_pending (by rw [hpos]), chainStoreSPE_value_cs,
      chainStoreSPE_value_cs, chainStorePayList_append_singleton,
      chainStorePayList_append_singleton, chainStorePos_append_singleton,
      chainStorePos_append_singleton, hpos]
    simp [chainStoreEvent, chainStoreNext]

/-- **Claim** (O&R, §6.5.1, p. 106). The chain-store game has a unique subgame perfect
equilibrium: every challenger chooses `In` and the chain-store always chooses `C`; its outcome
is `(In, C)` in every period. (The book's argument is backward induction from city `K`; here
existence is the one deviation property and uniqueness strict backward induction, both through
the finite bridge to MWG.) -/
theorem claim_6_5_e (s : Profile (chainStoreForm K).Strategy) :
    ((chainStoreGame K).IsSubgamePerfect s ↔ s = chainStoreSPE K) ∧
      ((chainStoreForm K).outcome (chainStoreSPE K)).1 =
        Sum.inl (chainStoreFlatten (List.replicate K (some true))) := by
  have hfin := chainStore_isFinite K
  refine ⟨⟨fun hs => ?_, fun hs => ?_⟩, ?_⟩
  · have hact := (chainStoreGame K).bridge_act_eq_of_strict hfin (fun _ => true)
      (fun _ hh => chainStore_mem_of_isNonterminal hh true) (h₀ := [])
      (fun h hh _ a ha hne => by
        have ha' : a = false := by simpa using hne
        subst ha'
        exact chainStoreSPE_strict hh) hs
    funext i
    refine (chainStoreForm K).strategy_ext fun k hk hpk => ?_
    subst hpk
    exact ((chainStoreForm K).act_eq_strat s hk rfl).symm.trans (hact k hk List.nil_prefix)
  · subst hs
    refine ((chainStoreGame K).bridge_isSubgamePerfect_iff_oneDeviation hfin _).mpr ?_
    intro h hh a ha
    have hst := (chainStoreForm K).outcomeFrom_eq_append_act (chainStoreSPE K) hh
    have hf : (chainStoreForm K).act (chainStoreSPE K) h hh = true := rfl
    rw [hst, (chainStoreForm K).outcomeFrom_congr _ (by rw [hf]) _
      (chainStore_mem_of_isNonterminal hh true)]
    cases a with
    | false => exact (chainStoreSPE_strict hh).1
    | true => exact ((chainStoreGame K).isPreference _).refl _
  · have hget : ∀ m, m < K → (List.replicate K (some true)).getD m none = some true :=
      fun m hm => by simp [hm]
    refine chainStore_outcome_of_follow _ _ (by simp) (fun m hm => by rw [hget m hm]; rfl)
      (fun m hm c hc => ?_)
    rw [hget m hm] at hc
    cases hc
    rfl

end OR.PerfectInformation
