/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import IncentivesNonVerifiability.Monotonicity
import ORPerfectInformation.SubgamePerfect

/-!
# Three-stage challenge games

Laffont and Martimort, Section 6.5 (pp. 246-249): subgame perfect implementation and the extensive
form of Figure 6.8.

* `speProfile`, `SPEUniquelyImplements`: a mechanism is an extensive game form in the sense of
  Osborne and Rubinstein (`ORImplementation`), and an allocation rule is uniquely implemented in
  subgame perfect equilibrium if in every state there is one subgame perfect equilibrium, with the
  right allocation.
* `challengeForm`: the agent announces some `φ`. For some announcements the game ends with
  allocation `a φ`. For the others the principal agrees, which gives `a φ`, or challenges; then the
  agent chooses `x φ` or `y φ`. Figure 6.8 has two announcements, one of which ends the game.
* `challenge_spe_iff`: the subgame perfect equilibria are given by backward induction. This is
  proved from the definition with the one deviation property of `ORPerfectInformation`.
* `challenge_unique`: strict inequalities at the three stages give a unique subgame perfect
  equilibrium.
-/

namespace Incentives.NonVerifiability

open OR.StrategicGames OR.PerfectInformation OR.Implementation

/-! ### Unique implementation in subgame perfect equilibrium -/

/-- `s` is a subgame perfect equilibrium of the game that the extensive form `Γ` induces in state
`θ`. -/
def IsSPE {Θ A X : Type*} (E : Env Θ A) (Γ : ExtGameForm Bool X A) (θ : Θ)
    (s : Profile Γ.form.Strategy) : Prop :=
  (inducedExtGame Γ (stateProfile E θ) (stateProfile_isPref E θ)).IsSubgamePerfect s

/-- **Section 6.5** (Laffont-Martimort, p. 246). The extensive form `Γ` implements `a` uniquely in
subgame perfect equilibrium: in every state `θ` it has a unique subgame perfect equilibrium, and
this yields `a θ`. -/
def SPEUniquelyImplements {Θ A X : Type*} (E : Env Θ A) (Γ : ExtGameForm Bool X A) (a : Θ → A) :
    Prop :=
  ∀ θ, ∃ s, IsSPE E Γ θ s ∧ Γ.outcome (Γ.form.outcome s) = a θ ∧ ∀ s', IsSPE E Γ θ s' → s' = s

/-- Unique implementation in subgame perfect equilibrium is implementation of the corresponding
choice rule in the sense of Osborne and Rubinstein (Definition 179.1 with the concept of Section
10.5). -/
theorem SPEUniquelyImplements.extSImplements {Θ A X : Type*} {E : Env Θ A}
    {Γ : ExtGameForm Bool X A} {a : Θ → A} (h : SPEUniquelyImplements E Γ a) :
    ExtSImplements spe (Set.range (stateProfile E)) Γ (ruleOf E a) := by
  rintro _ ⟨θ, rfl⟩
  ext c
  constructor
  · rintro ⟨z, ⟨_, s, hs, rfl⟩, rfl⟩
    obtain ⟨t, -, h2, h3⟩ := h θ
    exact ⟨θ, rfl, by rw [h3 s hs, h2]⟩
  · rintro ⟨θ', h1, rfl⟩
    obtain ⟨t, h0, h2, -⟩ := h θ'
    have h3 : ∀ p hp, stateProfile E θ' = p → (inducedExtGame Γ p hp).IsSubgamePerfect t := by
      rintro p hp rfl
      exact h0
    exact ⟨Γ.form.outcome t, ⟨stateProfile_isPref E θ, t, h3 _ _ h1, rfl⟩, h2⟩

/-! ### The game form -/

variable {Ann : Type*}

/-- The histories: announcement `inl φ`; then, unless `φ` ends the game, the principal agrees
(`inr false`) or challenges (`inr true`); after a challenge the agent chooses. -/
def challengeHist (final : Ann → Bool) : List (Ann ⊕ Bool) → Prop
  | [] => True
  | [Sum.inl _] => True
  | [Sum.inl φ, Sum.inr _] => final φ = false
  | [Sum.inl φ, Sum.inr true, Sum.inr _] => final φ = false
  | _ => False

theorem challengeHist_of_append {final : Ann → Bool} {h : List (Ann ⊕ Bool)} {b : Ann ⊕ Bool}
    (hh : challengeHist final (h ++ [b])) : challengeHist final h := by
  rcases h with _ | ⟨a1 | a1, _ | ⟨a2 | a2 | a2, _ | ⟨a3 | a3, _ | ⟨a4, t⟩⟩⟩⟩ <;>
    rcases b with b | b <;> first
      | exact trivial
      | exact hh
      | exact hh.elim

/-- The player who moves: agent, principal, agent. -/
def challengeMover : List (Ann ⊕ Bool) → Bool
  | [_] => false
  | _ => true

/-- The histories, with the agent moving at stages 1 and 3 and the principal at stage 2. -/
def challengeForm (final : Ann → Bool) : ExtensiveGameForm Bool (Ann ⊕ Bool) where
  H := {h | challengeHist final h}
  nil_mem := trivial
  mem_of_append_mem h h' hh := by
    induction h' using List.reverseRecOn with
    | nil => simpa using hh
    | append_singleton t b ih =>
      rw [← List.append_assoc] at hh
      exact ih (challengeHist_of_append hh)
  player := challengeMover

/-- The allocation at a terminal history. -/
def challengeOutcome {A : Type*} [Inhabited A] (a x y : Ann → A) : ActionSeq (Ann ⊕ Bool) → A
  | Sum.inl [Sum.inl φ] => a φ
  | Sum.inl [Sum.inl φ, Sum.inr false] => a φ
  | Sum.inl [Sum.inl φ, Sum.inr true, Sum.inr true] => x φ
  | Sum.inl [Sum.inl φ, Sum.inr true, Sum.inr false] => y φ
  | _ => default

/-- The three-stage mechanism. -/
def challengeGame {A : Type*} [Inhabited A] (final : Ann → Bool) (a x y : Ann → A) :
    ExtGameForm Bool (Ann ⊕ Bool) A :=
  ⟨challengeForm final, fun z => challengeOutcome a x y z.1⟩

namespace Challenge

variable {final : Ann → Bool}

theorem mem_H {h : List (Ann ⊕ Bool)} : h ∈ (challengeForm final).H ↔ challengeHist final h :=
  Iff.rfl

theorem nt_nil (φ : Ann) : (challengeForm final).IsNonterminal [] :=
  ⟨trivial, Sum.inl φ, trivial⟩

theorem nt_one {φ : Ann} (h : final φ = false) : (challengeForm final).IsNonterminal [Sum.inl φ] :=
  ⟨trivial, Sum.inr true, h⟩

theorem nt_two {φ : Ann} (h : final φ = false) :
    (challengeForm final).IsNonterminal [Sum.inl φ, Sum.inr true] :=
  ⟨h, Sum.inr true, h⟩

theorem t_final {φ : Ann} (h : final φ = true) :
    (challengeForm final).IsFiniteTerminal [Sum.inl φ] := by
  refine ⟨trivial, ?_⟩
  rintro (b | b) hb <;> simp [mem_H, challengeHist, h] at hb

theorem t_agree {φ : Ann} (h : final φ = false) :
    (challengeForm final).IsFiniteTerminal [Sum.inl φ, Sum.inr false] := by
  refine ⟨h, ?_⟩
  rintro (b | b) hb <;> simp [mem_H, challengeHist] at hb

theorem t_choice {φ : Ann} (h : final φ = false) (b : Bool) :
    (challengeForm final).IsFiniteTerminal [Sum.inl φ, Sum.inr true, Sum.inr b] := by
  refine ⟨h, ?_⟩
  rintro (b | b) hb <;> simp [mem_H, challengeHist] at hb

theorem nt_cases {h : List (Ann ⊕ Bool)} (hh : (challengeForm final).IsNonterminal h) :
    h = [] ∨ ∃ φ, final φ = false ∧ (h = [Sum.inl φ] ∨ h = [Sum.inl φ, Sum.inr true]) := by
  obtain ⟨-, a, ha⟩ := hh
  rcases h with _ | ⟨a1 | a1, _ | ⟨a2 | a2 | a2, _ | ⟨a3 | a3, _ | ⟨a4, t⟩⟩⟩⟩ <;>
    rcases a with a | a <;> first
      | exact Or.inl rfl
      | exact ha.elim
      | exact Or.inr ⟨a1, ha, Or.inl rfl⟩
      | exact Or.inr ⟨a1, ha, Or.inr rfl⟩

theorem finiteHorizon : (challengeForm final).HasFiniteHorizon := by
  refine ⟨3, fun h hh => ?_⟩
  rw [mem_H] at hh
  rcases h with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, t⟩⟩⟩⟩
  · exact Nat.zero_le 3
  · exact Nat.le_add_left 1 2
  · exact Nat.le_add_left 2 1
  · exact le_refl 3
  · rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 | a2 <;> rcases a3 with a3 | a3 <;>
      exact hh.elim

/-- The strategy profiles of the game form. -/
abbrev Strategies (final : Ann → Bool) : Type _ := Profile (challengeForm final).Strategy

/-- `s` announces `m`, challenges the announcement `φ` iff `p φ`, and after a challenge chooses `x
φ` iff `c φ`. -/
structure Plays (s : Strategies final) (m : Ann) (p c : Ann → Bool) : Prop where
  ann : ∀ h, (challengeForm final).act s [] h = Sum.inl m
  chal : ∀ φ h, (challengeForm final).act s [Sum.inl φ] h = Sum.inr (p φ)
  choice : ∀ φ h, (challengeForm final).act s [Sum.inl φ, Sum.inr true] h = Sum.inr (c φ)

/-- Every profile is described by `m`, `p`, `c`. -/
theorem exists_plays [Nonempty Ann] (s : Profile (challengeForm final).Strategy) :
    ∃ m p c, Plays s m p c := by
  classical
  obtain ⟨φ0⟩ := ‹Nonempty Ann›
  have h0 := (challengeForm final).act_mem s [] (nt_nil φ0)
  have h1 : ∀ φ, ∃ b, ∀ h, (challengeForm final).act s [Sum.inl φ] h = Sum.inr b := by
    intro φ
    by_cases hf : (challengeForm final).IsNonterminal [Sum.inl φ]
    · have h := (challengeForm final).act_mem s _ hf
      cases e : (challengeForm final).act s [Sum.inl φ] hf with
      | inl b => rw [e] at h; simp [mem_H, challengeHist] at h
      | inr b => exact ⟨b, fun _ => e⟩
    · exact ⟨true, fun h => absurd h hf⟩
  have h2 : ∀ φ, ∃ b, ∀ h,
      (challengeForm final).act s [Sum.inl φ, Sum.inr true] h = Sum.inr b := by
    intro φ
    by_cases hf : (challengeForm final).IsNonterminal [Sum.inl φ, Sum.inr true]
    · have h := (challengeForm final).act_mem s _ hf
      cases e : (challengeForm final).act s [Sum.inl φ, Sum.inr true] hf with
      | inl b => rw [e] at h; simp [mem_H, challengeHist] at h
      | inr b => exact ⟨b, fun _ => e⟩
    · exact ⟨true, fun h => absurd h hf⟩
  choose p hp using h1
  choose c hc using h2
  cases e : (challengeForm final).act s [] (nt_nil φ0) with
  | inl m => exact ⟨m, p, c, fun _ => e, hp, hc⟩
  | inr b => rw [e] at h0; simp [mem_H, challengeHist] at h0

/-- The action prescribed by `m`, `p`, `c` at each history. -/
def planAct (m : Ann) (p c : Ann → Bool) : List (Ann ⊕ Bool) → Ann ⊕ Bool
  | [] => Sum.inl m
  | [Sum.inl φ] => Sum.inr (p φ)
  | Sum.inl φ :: _ :: _ => Sum.inr (c φ)
  | Sum.inr _ :: _ => Sum.inl m

/-- The profile given by `m`, `p`, `c`. -/
def plan (final : Ann → Bool) (m : Ann) (p c : Ann → Bool) :
    Profile (challengeForm final).Strategy :=
  (challengeForm final).ofChoiceProfile (planAct m p c) fun h hh => by
    rcases nt_cases hh with rfl | ⟨φ, hf, rfl | rfl⟩
    · trivial
    · exact hf
    · exact hf

theorem plan_plays (m : Ann) (p c : Ann → Bool) : Plays (plan final m p c) m p c :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Two profiles with the same description on the announcements that do not end the game are equal.
-/
theorem plays_unique {s s' : Profile (challengeForm final).Strategy} {m : Ann}
    {p c p' c' : Ann → Bool} (h : Plays s m p c) (h' : Plays s' m p' c')
    (hp : ∀ φ, final φ = false → p φ = p' φ) (hc : ∀ φ, final φ = false → c φ = c' φ) : s = s' := by
  funext i
  refine (challengeForm final).strategy_ext fun k hk hi => ?_
  subst hi
  change (challengeForm final).act s k hk = (challengeForm final).act s' k hk
  rcases nt_cases hk with rfl | ⟨φ, hf, rfl | rfl⟩
  · rw [h.ann, h'.ann]
  · rw [h.chal, h'.chal, hp φ hf]
  · rw [h.choice, h'.choice, hc φ hf]

variable {A : Type*} [Inhabited A] {a x y : Ann → A}

/-- The allocation the agent gets by choosing `b` after a challenge of `φ`. -/
def pick (x y : Ann → A) (φ : Ann) (b : Bool) : A := bif b then x φ else y φ

/-- The allocation that follows the principal's decision `b` on the announcement `φ`. -/
def branch (a x y : Ann → A) (c : Ann → Bool) (φ : Ann) (b : Bool) : A :=
  bif b then pick x y φ (c φ) else a φ

/-- The allocation that follows the announcement `φ`. -/
def result (final : Ann → Bool) (a x y : Ann → A) (p c : Ann → Bool) (φ : Ann) : A :=
  bif final φ then a φ else branch a x y c φ (p φ)

/-- The allocation reached from the history `h`. -/
noncomputable def reach (a x y : Ann → A) (s : Profile (challengeForm final).Strategy)
    (h : List (Ann ⊕ Bool)) (hh : h ∈ (challengeForm final).H) : A :=
  challengeOutcome a x y ((challengeForm final).outcomeFrom s h hh).1

theorem reach_terminal (s : Profile (challengeForm final).Strategy) {h : List (Ann ⊕ Bool)}
    (ht : (challengeForm final).IsFiniteTerminal h) (hh : h ∈ (challengeForm final).H) :
    reach a x y s h hh = challengeOutcome a x y (Sum.inl h) := by
  unfold reach
  rw [(challengeForm final).outcomeFrom_of_isFiniteTerminal s ht]

theorem reach_step (s : Profile (challengeForm final).Strategy) {h : List (Ann ⊕ Bool)}
    (hn : (challengeForm final).IsNonterminal h) (hh : h ∈ (challengeForm final).H)
    {b : Ann ⊕ Bool} (hb : (challengeForm final).act s h hn = b)
    (hh' : h ++ [b] ∈ (challengeForm final).H) :
    reach a x y s h hh = reach a x y s (h ++ [b]) hh' := by
  subst hb
  unfold reach
  rw [(challengeForm final).outcomeFrom_eq_append_act s hn]

theorem reach_choice (s : Profile (challengeForm final).Strategy) {φ : Ann} (hf : final φ = false)
    (b : Bool) (hh : [Sum.inl φ, Sum.inr true, Sum.inr b] ∈ (challengeForm final).H) :
    reach a x y s [Sum.inl φ, Sum.inr true, Sum.inr b] hh = pick x y φ b := by
  rw [reach_terminal s (t_choice hf b)]
  cases b <;> rfl

theorem reach_challenge {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool}
    (h : Plays s m p c) {φ : Ann} (hf : final φ = false) (b : Bool)
    (hh : [Sum.inl φ, Sum.inr b] ∈ (challengeForm final).H) :
    reach a x y s [Sum.inl φ, Sum.inr b] hh = branch a x y c φ b := by
  cases b
  · rw [reach_terminal s (t_agree hf)]
    rfl
  · rw [reach_step s (nt_two hf) hh (h.choice φ _) hf]
    exact reach_choice s hf _ _

theorem reach_announce {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool}
    (h : Plays s m p c) (φ : Ann) (hh : [Sum.inl φ] ∈ (challengeForm final).H) :
    reach a x y s [Sum.inl φ] hh = result final a x y p c φ := by
  cases hf : final φ
  · rw [reach_step s (nt_one hf) hh (h.chal φ _) hf]
    simp only [result, hf, Bool.cond_false]
    exact reach_challenge h hf _ _
  · rw [reach_terminal s (t_final hf)]
    simp only [result, hf, Bool.cond_true]
    rfl

theorem reach_root {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool}
    (h : Plays s m p c) (hh : [] ∈ (challengeForm final).H) :
    reach a x y s [] hh = result final a x y p c m := by
  rw [reach_step s (nt_nil m) hh (h.ann _) trivial]
  exact reach_announce h m _

/-- **Backward induction for the three-stage mechanism** (Laffont-Martimort, p. 249). A profile
described by `m`, `p`, `c` is a subgame perfect equilibrium in state `θ` iff the agent's choices `c`
are optimal at stage 3, the principal's decisions `p` are optimal at stage 2 given `c`, and the
announcement `m` is optimal at stage 1 given both. -/
theorem challenge_spe_iff {Θ : Type*} {E : Env Θ A} {θ : Θ}
    {s : Profile (challengeForm final).Strategy} {m : Ann} {p c : Ann → Bool} (h : Plays s m p c) :
    IsSPE E (challengeGame final a x y) θ s ↔
      (∀ φ, final φ = false → ∀ b, E.U θ (pick x y φ b) ≤ E.U θ (pick x y φ (c φ))) ∧
      (∀ φ, final φ = false →
        ∀ b, E.V θ (branch a x y c φ b) ≤ E.V θ (branch a x y c φ (p φ))) ∧
      ∀ φ, E.U θ (result final a x y p c φ) ≤ E.U θ (result final a x y p c m) := by
  have key : IsSPE E (challengeGame final a x y) θ s ↔
      ∀ (k : List (Ann ⊕ Bool)) (hk : (challengeForm final).IsNonterminal k) (b : Ann ⊕ Bool)
        (hb : k ++ [b] ∈ (challengeForm final).H),
        E.pay θ (challengeMover k) (reach a x y s (k ++ [b]) hb) ≤
          E.pay θ (challengeMover k) (reach a x y s k hk.1) :=
    (inducedExtGame (challengeGame final a x y) (stateProfile E θ)
      (stateProfile_isPref E θ)).isSubgamePerfect_iff_oneDeviation_of_hasFiniteHorizon
      finiteHorizon s
  rw [key]
  constructor
  · intro hd
    refine ⟨fun φ hf b => ?_, fun φ hf b => ?_, fun φ => ?_⟩
    · have := hd _ (nt_two hf) (Sum.inr b) hf
      rw [reach_challenge h hf] at this
      have e := reach_choice (a := a) (x := x) (y := y) s hf b hf
      exact (congrArg (E.U θ) e).symm.trans_le this
    · have := hd _ (nt_one hf) (Sum.inr b) hf
      rw [reach_announce h] at this
      have e := reach_challenge (a := a) (x := x) (y := y) h hf b hf
      refine (congrArg (E.V θ) e).symm.trans_le (this.trans_eq ?_)
      simp only [result, hf, Bool.cond_false]
      rfl
    · have := hd _ (nt_nil m) (Sum.inl φ) trivial
      rw [reach_root h] at this
      exact (congrArg (E.U θ) (reach_announce h φ trivial)).symm.trans_le this
  · rintro ⟨h3, h2, h1⟩ k hk b hb
    rcases nt_cases hk with rfl | ⟨φ, hf, rfl | rfl⟩
    · rcases b with φ | b
      · rw [reach_root h]
        exact (congrArg (E.U θ) (reach_announce h φ trivial)).trans_le (h1 φ)
      · simp [mem_H, challengeHist] at hb
    · rcases b with ψ | b
      · simp [mem_H, challengeHist] at hb
      · rw [reach_announce h]
        refine (congrArg (E.V θ) (reach_challenge h hf b hf)).trans_le ((h2 φ hf b).trans_eq ?_)
        simp only [result, hf, Bool.cond_false]
        rfl
    · rcases b with ψ | b
      · simp [mem_H, challengeHist] at hb
      · rw [reach_challenge h hf]
        exact (congrArg (E.U θ) (reach_choice s hf b hf)).trans_le (h3 φ hf b)

/-- If in state `θ` the choices `c`, the decisions `p` and the announcement `m` are strictly optimal
at their stages, there is exactly one subgame perfect equilibrium, and it yields the allocation that
follows the announcement `m`. -/
theorem challenge_unique {Θ : Type*} {E : Env Θ A} {θ : Θ} {m : Ann} {p c : Ann → Bool}
    (h3 : ∀ φ, final φ = false → E.U θ (pick x y φ (!c φ)) < E.U θ (pick x y φ (c φ)))
    (h2 : ∀ φ, final φ = false →
      E.V θ (branch a x y c φ (!p φ)) < E.V θ (branch a x y c φ (p φ)))
    (h1 : ∀ φ, φ ≠ m → E.U θ (result final a x y p c φ) < E.U θ (result final a x y p c m)) :
    ∃ s, IsSPE E (challengeGame final a x y) θ s ∧
      (challengeGame final a x y).outcome ((challengeForm final).outcome s) =
        result final a x y p c m ∧
      ∀ s', IsSPE E (challengeGame final a x y) θ s' → s' = s := by
  classical
  have hP := plan_plays (final := final) m p c
  refine ⟨plan final m p c,
    (challenge_spe_iff hP).2 ⟨fun φ hf b => ?_, fun φ hf b => ?_, fun φ => ?_⟩,
    reach_root hP _, fun s' hs' => ?_⟩
  · rcases Bool.eq_or_eq_not b (c φ) with e | e <;> rw [e]
    exact (h3 φ hf).le
  · rcases Bool.eq_or_eq_not b (p φ) with e | e <;> rw [e]
    exact (h2 φ hf).le
  · by_cases e : φ = m
    · rw [e]
    · exact (h1 φ e).le
  · have : Nonempty Ann := ⟨m⟩
    obtain ⟨m', p', c', h'⟩ := exists_plays s'
    obtain ⟨g3, g2, g1⟩ := (challenge_spe_iff h').1 hs'
    have ec : ∀ φ, final φ = false → c' φ = c φ := fun φ hf => by
      rcases Bool.eq_or_eq_not (c' φ) (c φ) with e | e
      · exact e
      · have := g3 φ hf (c φ)
        rw [e] at this
        exact absurd this (not_le.2 (h3 φ hf))
    have eb : ∀ φ, final φ = false → ∀ b, branch a x y c' φ b = branch a x y c φ b :=
      fun φ hf b => by unfold branch; rw [ec φ hf]
    have ep : ∀ φ, final φ = false → p' φ = p φ := fun φ hf => by
      rcases Bool.eq_or_eq_not (p' φ) (p φ) with e | e
      · exact e
      · have := g2 φ hf (p φ)
        rw [e, eb φ hf, eb φ hf] at this
        exact absurd this (not_le.2 (h2 φ hf))
    have er : ∀ φ, result final a x y p' c' φ = result final a x y p c φ := fun φ => by
      unfold result
      cases hf : final φ
      · rw [ep φ hf, eb φ hf]
      · rfl
    have em : m' = m := by
      by_contra e
      have := g1 m
      rw [er, er] at this
      exact absurd this (not_le.2 (h1 m' e))
    subst em
    exact plays_unique h' hP ep ec

end Challenge

end Incentives.NonVerifiability
