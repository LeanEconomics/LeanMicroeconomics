/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.Axioms
import ORImplementation.Basic
import ORPerfectInformation.SubgamePerfect

/-!
# An exact implementation of the Nash solution (O&R, §15.5, pp. 311–312)

Howard's game form: player 1 chooses `y ∈ X`; player 2 chooses `x ∈ X` and `p ∈ [0, 1]`; with
probability `1 − p` the game ends with the outcome `D`, with probability `p` it continues; player
1 chooses either `x` or the lottery `p · y`. We use the reading in which the chance move comes
before player 1's last choice (book point E12), so the outcome lotteries are `p · x` and
`p · (p · y) = p² · y`.

**Relation to project 09.** Project 09's extensive game forms (`OR.Implementation.ExtGameForm`)
have perfect information without chance moves and deterministic consequences. The chance move of
Howard's game is folded into the consequences: the consequences are the lotteries `q · z`
(`q · z ⊕ (1 − q) · D`), written as pairs `(q, z)` and put in canonical form by `lotCanon`
(`(1, D)` for the sure outcome `D`; two canonical pairs are equal iff they are the same lottery,
`lotCanon_eq_iff`), and player 1 makes his last choice at the history `(y, (x, p))` itself. The
folding changes no outcome: when `p > 0` player 1's comparison of `x` and `p · y` after the
chance move is his comparison of `p · x` and `p² · y`, and when `p = 0` both choices give `D`.
The game form is `howardForm D` (on the tree `howardTree X`); the preference profiles are those
of bargaining problems with disagreement outcome `D` (`howardProfiles`, preferences by expected
utility, `howardPrefs`); the Nash solution is the choice rule `nashRule D` (condition (301.3)
stated in the consequences' preferences), equal to `{x*}` on every such profile
(`nashRule_howardPrefs`).

* **Exercise 312.2** (`exercise_312_2`): if `x*` is the Nash solution, the game has a subgame
  perfect equilibrium and every subgame perfect equilibrium has outcome `x*`. The backward
  induction over the continuum of actions is done directly: one deviation property (project 05)
  gives the three stage conditions (`howard_isSPE_iff`); the continuation after any `y` gives
  player 1 at most his utility at `x*`, with equality only if the outcome is `x*`
  (`howard_continuation`), and after `y = x*` exactly that (`howard_continuation_nash`).
* **Proposition 312.1** (`proposition_312_1`): Howard's game form SPE-implements the Nash
  solution, in project 09's sense (`OR.Implementation.ExtSImplements` with the solution concept
  `OR.Implementation.spe`), on all profiles for which `⟨X, D, ≿₁, ≿₂⟩` is a bargaining problem.
* **Point E12**: under the other reading (the chance move only inside the lottery `p · y`, so the
  outcomes are `x` and `p · y`), the implementation fails: player 2 can offer `(B₂, 0)`, leaving
  player 1 indifferent between `B₂` and `D`, and there is a subgame perfect equilibrium with
  outcome `B₂ ≠ x*` (`howardAlt_spe_outcome`, `howardAlt_not_implements`).
-/

namespace OR.NashSolution

universe u v

variable {X : Type u}

/-! ### Lotteries `q · z` as consequences -/

open Classical in
/-- The canonical pair for the lottery `q · z = q · z ⊕ (1 − q) · D`: `(1, D)` when the lottery
is `D` for sure (`q = 0` or `z = D`), `(q, z)` otherwise. -/
noncomputable def lotCanon (D : X) (q : unitInterval) (z : X) : unitInterval × X :=
  if (q : ℝ) = 0 ∨ z = D then (1, D) else (q, z)

/-- The probability that the lottery `q · z` gives the prize `w`. -/
noncomputable def lotProb (D : X) (c : unitInterval × X) (w : X) : ℝ := by
  classical
  exact (if w = c.2 then (c.1 : ℝ) else 0) + (if w = D then 1 - (c.1 : ℝ) else 0)

/-- Canonical pairs are equal exactly when they describe the same lottery. -/
theorem lotCanon_eq_iff (D : X) (q q' : unitInterval) (z z' : X) :
    lotCanon D q z = lotCanon D q' z' ↔ lotProb D (q, z) = lotProb D (q', z') := by
  classical
  have key : ∀ (q : unitInterval) (z : X), lotProb D (lotCanon D q z) = lotProb D (q, z) := by
    intro q z
    funext w
    unfold lotCanon lotProb
    by_cases h : (q : ℝ) = 0 ∨ z = D
    · simp only [h, ↓reduceIte, Set.Icc.coe_one, sub_self]
      rcases h with h | rfl
      · by_cases hw : w = z <;> by_cases hwD : w = D <;> simp [hw, hwD, h]
      · by_cases hw : w = z <;> simp [hw]
    · simp only [h, ↓reduceIte]
  constructor
  · intro h
    rw [← key q z, ← key q' z', h]
  · intro h
    rw [← key q z, ← key q' z'] at h
    unfold lotCanon at h ⊢
    by_cases h1 : (q : ℝ) = 0 ∨ z = D <;> by_cases h2 : (q' : ℝ) = 0 ∨ z' = D
    · simp only [h1, h2, ↓reduceIte]
    · exfalso
      simp only [h1, h2, ↓reduceIte] at h
      push Not at h2
      have hz := congrFun h z'
      have e1 : lotProb D (1, D) z' = 0 := by simp [lotProb, h2.2]
      have e2 : lotProb D (q', z') z' = q' := by simp [lotProb, h2.2]
      exact h2.1 (by linarith)
    · exfalso
      simp only [h1, h2, ↓reduceIte] at h
      push Not at h1
      have hz := congrFun h z
      have e1 : lotProb D (1, D) z = 0 := by simp [lotProb, h1.2]
      have e2 : lotProb D (q, z) z = q := by simp [lotProb, h1.2]
      exact h1.1 (by linarith)
    · simp only [h1, h2, ↓reduceIte] at h ⊢
      push Not at h1 h2
      have hz := congrFun h z
      simp only [lotProb, ↓reduceIte, h1.2, add_zero] at hz
      by_cases hzz : z = z'
      · subst hzz
        simp only [↓reduceIte] at hz
        exact Prod.ext (Subtype.ext hz) rfl
      · simp only [hzz, ↓reduceIte] at hz
        exact absurd hz h1.1

theorem lotCanon_one (D x : X) (hx : x ≠ D) : lotCanon D 1 x = (1, x) := by
  simp [lotCanon, hx]

/-- The expected utility of the lottery `q · z` under player `i`'s preferences in `P`. -/
noncomputable def lotEU [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2)
    (c : unitInterval × X) : ℝ :=
  (P.pD c.1 c.2).eu (P.u i)

theorem lotEU_eq [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2)
    (c : unitInterval × X) : lotEU P i c = c.1 * P.gain i c.2 + P.u i P.D := by
  simp only [lotEU, BargainingProblem.eu_pD, BargainingProblem.gain]
  ring

theorem lotEU_canon [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2) (q : unitInterval)
    (z : X) : lotEU P i (lotCanon P.D q z) = lotEU P i (q, z) := by
  classical
  rw [lotEU_eq, lotEU_eq]
  unfold lotCanon
  by_cases h : (q : ℝ) = 0 ∨ z = P.D
  · simp only [h, ↓reduceIte, Set.Icc.coe_one, one_mul]
    rcases h with h | rfl
    · simp [h, BargainingProblem.gain]
    · simp [BargainingProblem.gain]
  · simp only [h, ↓reduceIte]

/-- The preference profile on the lotteries `q · z` of a bargaining problem: expected utility. -/
def howardPrefs [TopologicalSpace X] (P : BargainingProblem X) :
    Implementation.PrefProfile (Fin 2) (unitInterval × X) :=
  fun i => Kreps.ChoicePreferenceUtility.UtilityPref (lotEU P i)

theorem howardPrefs_iff [TopologicalSpace X] (P : BargainingProblem X) (i : Fin 2)
    (c c' : unitInterval × X) :
    howardPrefs P i c c' ↔ c'.1 * P.gain i c'.2 ≤ c.1 * P.gain i c.2 := by
  change lotEU P i c' ≤ lotEU P i c ↔ _
  rw [lotEU_eq, lotEU_eq, add_le_add_iff_right]

theorem howardPrefs_isPrefProfile [TopologicalSpace X] (P : BargainingProblem X) :
    Implementation.IsPrefProfile (howardPrefs P) :=
  fun i => (StrategicGames.claim_1_4_b (lotEU P i)).1

/-- The profiles `(≿₁, ≿₂)` (on lotteries `q · z`) for which `⟨X, D, ≿₁, ≿₂⟩` is a bargaining
problem. -/
def howardProfiles [TopologicalSpace X] (D : X) :
    Set (Implementation.PrefProfile (Fin 2) (unitInterval × X)) :=
  {p | ∃ P : BargainingProblem X, P.D = D ∧ p = howardPrefs P}

/-- The Nash solution as a choice rule on the lotteries `q · z` (`(q, z)` stands for
`q · z ⊕ (1 − q) · D`): the agreements `x*` (as the sure lottery `(1, x*)`) satisfying (301.3),
`p · x ≻ᵢ x* ⇒ p · x* ≿ⱼ x`, stated in the profile `≿`. -/
def nashRule (_D : X) : Implementation.ChoiceRule (Fin 2) (unitInterval × X) :=
  fun p => {c | ∃ xs : X, c = (1, xs) ∧ ∀ i j : Fin 2, j ≠ i → ∀ (q : unitInterval) (x : X),
    (p i (q, x) (1, xs) ∧ ¬ p i (1, xs) (q, x)) → p j (q, xs) (1, x)}

/-- On the profile of a bargaining problem the choice rule `nashRule` is `{x*}`. -/
theorem nashRule_howardPrefs [TopologicalSpace X] (P : BargainingProblem X) :
    nashRule P.D (howardPrefs P) = {((1 : unitInterval), P.nashSolution)} := by
  have key : ∀ xs, (∀ i j : Fin 2, j ≠ i → ∀ (q : unitInterval) (x : X),
      (howardPrefs P i (q, x) (1, xs) ∧ ¬ howardPrefs P i (1, xs) (q, x)) →
        howardPrefs P j (q, xs) (1, x)) ↔ IsNashSolution P xs := by
    intro xs
    rw [isNashSolution_iff_gain]
    simp only [howardPrefs_iff, Set.Icc.coe_one, one_mul, not_le]
    exact ⟨fun h i j hji q x hlt => h i j hji q x ⟨hlt.le, hlt⟩,
      fun h i j hji q x hlt => h i j hji q x hlt.2⟩
  ext c
  simp only [nashRule, Set.mem_ofPred_eq, Set.mem_singleton_iff, key]
  constructor
  · rintro ⟨xs, rfl, hxs⟩
    rw [P.eq_nashSolution hxs]
  · rintro rfl
    exact ⟨_, rfl, P.nashSolution_spec⟩

/-! ### Howard's game form -/

/-- The actions of Howard's game form: `Sum.inl y` (player 1 chooses `y`), `Sum.inr (Sum.inl
(x, p))` (player 2 chooses `x` and `p`), `Sum.inr (Sum.inr b)` (player 1 chooses `x` if
`b = true`, the lottery `p · y` if `b = false`). -/
abbrev HowardAct (X : Type u) : Type u := X ⊕ ((X × unitInterval) ⊕ Bool)

/-- The histories and player function of Howard's game form (chance folded into the
consequences): `∅`, `(y)`, `(y, (x, p))` and the terminal `(y, (x, p), b)`; player 1 (`0`)
moves at `∅` and `(y, (x, p))`, player 2 (`1`) at `(y)`. -/
def howardTree (X : Type u) : PerfectInformation.ExtensiveGameForm (Fin 2) (HowardAct X) where
  H := {h | h = [] ∨ (∃ y, h = [Sum.inl y]) ∨ (∃ y xp, h = [Sum.inl y, Sum.inr (Sum.inl xp)]) ∨
    ∃ y xp b, h = [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)]}
  nil_mem := Or.inl rfl
  mem_of_append_mem h h' hm := by
    rcases hm with e | ⟨y, e⟩ | ⟨y, xp, e⟩ | ⟨y, xp, b, e⟩
    · exact Or.inl (List.append_eq_nil_iff.mp e).1
    · rcases List.append_eq_singleton_iff.mp e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨y, rfl⟩)
    · rcases h with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inl ⟨y, by rw [e.1]⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inr (Or.inl ⟨y, xp, by rw [e.1, e.2.1]⟩))
      · simp at e
    · rcases h with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨k, t⟩⟩⟩⟩
      · exact Or.inl rfl
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inl ⟨y, by rw [e.1]⟩)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inr (Or.inl ⟨y, xp, by rw [e.1, e.2.1]⟩))
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        exact Or.inr (Or.inr (Or.inr ⟨y, xp, b, by rw [e.1, e.2.1, e.2.2.1]⟩))
      · simp at e
  player h := if h.length = 1 then 1 else 0

theorem howardTree_mem0 : ([] : List (HowardAct X)) ∈ (howardTree X).H :=
  Or.inl rfl

theorem howardTree_mem1 (y : X) : [Sum.inl y] ∈ (howardTree X).H :=
  Or.inr (Or.inl ⟨y, rfl⟩)

theorem howardTree_mem2 (y : X) (xp : X × unitInterval) :
    [Sum.inl y, Sum.inr (Sum.inl xp)] ∈ (howardTree X).H :=
  Or.inr (Or.inr (Or.inl ⟨y, xp, rfl⟩))

theorem howardTree_mem3 (y : X) (xp : X × unitInterval) (b : Bool) :
    [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] ∈ (howardTree X).H :=
  Or.inr (Or.inr (Or.inr ⟨y, xp, b, rfl⟩))

theorem howardTree_nt0 (d : X) : (howardTree X).IsNonterminal [] :=
  (howardTree X).isNonterminal_iff.2 ⟨Sum.inl d, howardTree_mem1 d⟩

theorem howardTree_nt1 (y : X) : (howardTree X).IsNonterminal [Sum.inl y] :=
  ⟨howardTree_mem1 y, Sum.inr (Sum.inl (y, 0)), howardTree_mem2 y _⟩

theorem howardTree_nt2 (y : X) (xp : X × unitInterval) :
    (howardTree X).IsNonterminal [Sum.inl y, Sum.inr (Sum.inl xp)] :=
  ⟨howardTree_mem2 y xp, Sum.inr (Sum.inr true), howardTree_mem3 y xp true⟩

theorem howardTree_terminal (y : X) (xp : X × unitInterval) (b : Bool) :
    (howardTree X).IsFiniteTerminal [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] := by
  refine ⟨howardTree_mem3 y xp b, fun a ha => ?_⟩
  rcases ha with e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ <;> simp at e

theorem howardTree_act0 {a : HowardAct X} (ha : [] ++ [a] ∈ (howardTree X).H) :
    ∃ y, a = Sum.inl y := by
  rcases ha with e | ⟨y, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩
  · simp at e
  · exact ⟨y, by simpa using e⟩
  · simp at e
  · simp at e

theorem howardTree_act1 {y : X} {a : HowardAct X}
    (ha : [Sum.inl y] ++ [a] ∈ (howardTree X).H) : ∃ xp, a = Sum.inr (Sum.inl xp) := by
  rcases ha with e | ⟨_, e⟩ | ⟨_, xp, e⟩ | ⟨_, _, _, e⟩
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    exact ⟨xp, e.2⟩
  · simp at e

theorem howardTree_act2 {y : X} {xp : X × unitInterval} {a : HowardAct X}
    (ha : [Sum.inl y, Sum.inr (Sum.inl xp)] ++ [a] ∈ (howardTree X).H) :
    ∃ b, a = Sum.inr (Sum.inr b) := by
  rcases ha with e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, b, e⟩
  · simp at e
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
    exact ⟨b, e.2.2⟩

theorem howardTree_nonterminal {h : List (HowardAct X)} (hh : (howardTree X).IsNonterminal h) :
    h = [] ∨ (∃ y, h = [Sum.inl y]) ∨ ∃ y xp, h = [Sum.inl y, Sum.inr (Sum.inl xp)] := by
  obtain ⟨hm, a, ha⟩ := hh
  rcases hm with rfl | ⟨y, rfl⟩ | ⟨y, xp, rfl⟩ | ⟨y, xp, b, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨y, rfl⟩)
  · exact Or.inr (Or.inr ⟨y, xp, rfl⟩)
  · exact absurd ha ((howardTree_terminal y xp b).2 a)

theorem howardTree_hasFiniteHorizon : (howardTree X).HasFiniteHorizon := by
  refine ⟨3, fun h hh => ?_⟩
  rcases hh with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

/-- The outcome function of Howard's game form, given the consequence `o y (x, p) b` of each
terminal history `(y, (x, p), b)` (and a value `c₀` on the other action sequences, which are
not terminal histories). -/
def howardOutcome {C : Type v} (c₀ : C) (o : X → X × unitInterval → Bool → C) :
    PerfectInformation.ActionSeq (HowardAct X) → C
  | Sum.inl [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] => o y xp b
  | _ => c₀

/-- Howard's game form with consequences `o y (x, p) b`, as a project 09 extensive game form. -/
def howardGameForm {C : Type v} (c₀ : C) (o : X → X × unitInterval → Bool → C) :
    Implementation.ExtGameForm (Fin 2) (HowardAct X) C :=
  ⟨howardTree X, fun z => howardOutcome c₀ o z.1⟩

/-- The square `p²` of a probability. -/
def sqProb (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * p, unitInterval.mul_mem p.2 p.2⟩

/-- The consequences of Howard's game (O&R, pp. 311–312, chance before player 1's last
choice): choosing `x` gives `p · x`, choosing `p · y` gives `p · (p · y) = p² · y`. -/
noncomputable def howardOut (D : X) (y : X) (xp : X × unitInterval) (b : Bool) :
    unitInterval × X :=
  if b then lotCanon D xp.2 xp.1 else lotCanon D (sqProb xp.2) y

/-- **Howard's game form** (O&R, pp. 311–312) with disagreement outcome `D`. -/
noncomputable def howardForm (D : X) :
    Implementation.ExtGameForm (Fin 2) (HowardAct X) (unitInterval × X) :=
  howardGameForm (1, D) (howardOut D)

/-! ### Strategies and the one deviation property -/

/-- Reading player 1's first choice off an action. -/
def decY (d : X) : HowardAct X → X :=
  Sum.elim id fun _ => d

/-- Reading player 2's choice off an action. -/
def decXP (d : X) : HowardAct X → X × unitInterval :=
  Sum.elim (fun _ => (d, 0)) (Sum.elim id fun _ => (d, 0))

/-- Reading player 1's last choice off an action. -/
def decB : HowardAct X → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) id)

variable (d : X) (s : StrategicGames.Profile (howardTree X).Strategy)

/-- Player 1's first choice `y` under `s`. -/
def howardY : X :=
  decY d ((howardTree X).act s [] (howardTree_nt0 d))

/-- Player 2's choice `(x, p)` after `y` under `s`. -/
def howardR (y : X) : X × unitInterval :=
  decXP d ((howardTree X).act s [Sum.inl y] (howardTree_nt1 y))

/-- Player 1's last choice after `(y, (x, p))` under `s`. -/
def howardC (y : X) (xp : X × unitInterval) : Bool :=
  decB ((howardTree X).act s [Sum.inl y, Sum.inr (Sum.inl xp)] (howardTree_nt2 y xp))

theorem howard_act0 : (howardTree X).act s [] (howardTree_nt0 d) = Sum.inl (howardY d s) := by
  obtain ⟨y, hy⟩ := howardTree_act0 ((howardTree X).act_mem s [] (howardTree_nt0 d))
  rw [howardY, hy]
  rfl

theorem howard_act1 (y : X) :
    (howardTree X).act s [Sum.inl y] (howardTree_nt1 y) = Sum.inr (Sum.inl (howardR d s y)) := by
  obtain ⟨xp, hxp⟩ := howardTree_act1 ((howardTree X).act_mem s [Sum.inl y] (howardTree_nt1 y))
  rw [howardR, hxp]
  rfl

theorem howard_act2 (y : X) (xp : X × unitInterval) :
    (howardTree X).act s [Sum.inl y, Sum.inr (Sum.inl xp)] (howardTree_nt2 y xp) =
      Sum.inr (Sum.inr (howardC s y xp)) := by
  obtain ⟨b, hb⟩ := howardTree_act2 ((howardTree X).act_mem s _ (howardTree_nt2 y xp))
  rw [howardC, hb]
  rfl

variable {C : Type v} (c₀ : C) (o : X → X × unitInterval → Bool → C)

theorem howard_outcome3 (y : X) (xp : X × unitInterval) (b : Bool)
    (hh : [Sum.inl y, Sum.inr (Sum.inl xp), Sum.inr (Sum.inr b)] ∈ (howardTree X).H) :
    (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ hh) = o y xp b := by
  rw [(howardTree X).outcomeFrom_of_isFiniteTerminal s (howardTree_terminal y xp b)]
  rfl

theorem howard_outcome2 (y : X) (xp : X × unitInterval)
    (hh : [Sum.inl y, Sum.inr (Sum.inl xp)] ∈ (howardTree X).H) :
    (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ hh) =
      o y xp (howardC s y xp) := by
  rw [(howardTree X).outcomeFrom_eq_append_act s (howardTree_nt2 y xp)]
  rw [(howardTree X).outcomeFrom_congr s (by rw [howard_act2]; rfl) _
    (howardTree_mem3 y xp (howardC s y xp))]
  exact howard_outcome3 s c₀ o y xp _ _

theorem howard_outcome1 (y : X) (hh : [Sum.inl y] ∈ (howardTree X).H) :
    (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ hh) =
      o y (howardR d s y) (howardC s y (howardR d s y)) := by
  rw [(howardTree X).outcomeFrom_eq_append_act s (howardTree_nt1 y)]
  rw [(howardTree X).outcomeFrom_congr s (by rw [howard_act1 d]; rfl) _
    (howardTree_mem2 y (howardR d s y))]
  exact howard_outcome2 s c₀ o y _ _

theorem howard_outcome0 :
    (howardGameForm c₀ o).outcome ((howardTree X).outcome s) =
      o (howardY d s) (howardR d s (howardY d s)) (howardC s (howardY d s)
        (howardR d s (howardY d s))) := by
  change (howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s [] _) = _
  rw [(howardTree X).outcomeFrom_eq_append_act s (howardTree_nt0 d)]
  rw [(howardTree X).outcomeFrom_congr s (by rw [howard_act0 d]; rfl) _
    (howardTree_mem1 (howardY d s))]
  exact howard_outcome1 d s c₀ o _ _

/-- **Backward induction in Howard's game form** (one deviation property, project 05's
`one_deviation_property`): a profile is a subgame perfect equilibrium iff (3) player 1's last
choice is optimal after every `(y, (x, p))`, (2) player 2's choice is optimal after every `y`,
and (1) player 1's first choice is optimal. -/
theorem howard_isSPE_iff (p : Implementation.PrefProfile (Fin 2) C)
    (hp : Implementation.IsPrefProfile p) :
    (Implementation.inducedExtGame (howardGameForm c₀ o) p hp).IsSubgamePerfect s ↔
      (∀ y xp b, p 0 (o y xp (howardC s y xp)) (o y xp b)) ∧
      (∀ y xp, p 1 (o y (howardR d s y) (howardC s y (howardR d s y)))
        (o y xp (howardC s y xp))) ∧
      ∀ y, p 0 (o (howardY d s) (howardR d s (howardY d s))
          (howardC s (howardY d s) (howardR d s (howardY d s))))
        (o y (howardR d s y) (howardC s y (howardR d s y))) := by
  rw [(Implementation.inducedExtGame (howardGameForm c₀ o) p hp).one_deviation_property
    howardTree_hasFiniteHorizon s]
  constructor
  · intro hd
    refine ⟨fun y xp b => ?_, fun y xp => ?_, fun y => ?_⟩
    · have h := hd _ (howardTree_nt2 y xp) (Sum.inr (Sum.inr b)) (howardTree_mem3 y xp b)
      change p ((howardTree X).player [Sum.inl y, Sum.inr (Sum.inl xp)])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem3 y xp b))) at h
      rw [howard_outcome2, howard_outcome3] at h
      exact h
    · have h := hd _ (howardTree_nt1 y) (Sum.inr (Sum.inl xp)) (howardTree_mem2 y xp)
      change p ((howardTree X).player [Sum.inl y])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem1 y)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp))) at h
      rw [howard_outcome1 d, howard_outcome2] at h
      exact h
    · have h := hd _ (howardTree_nt0 d) (Sum.inl y) (howardTree_mem1 y)
      change p ((howardTree X).player [])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcome s))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem1 y))) at h
      rw [howard_outcome0 d, howard_outcome1 d] at h
      exact h
  · rintro ⟨h3, h2, h1⟩ h hh a ha
    rcases howardTree_nonterminal hh with rfl | ⟨y, rfl⟩ | ⟨y, xp, rfl⟩
    · obtain ⟨y, rfl⟩ := howardTree_act0 ha
      change p ((howardTree X).player [])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcome s))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem1 y)))
      rw [howard_outcome0 d, howard_outcome1 d]
      exact h1 y
    · obtain ⟨xp, rfl⟩ := howardTree_act1 ha
      change p ((howardTree X).player [Sum.inl y])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem1 y)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp)))
      rw [howard_outcome1 d, howard_outcome2]
      exact h2 y xp
    · obtain ⟨b, rfl⟩ := howardTree_act2 ha
      change p ((howardTree X).player [Sum.inl y, Sum.inr (Sum.inl xp)])
        ((howardGameForm c₀ o).outcome ((howardTree X).outcomeFrom s _ (howardTree_mem2 y xp)))
        ((howardGameForm c₀ o).outcome
          ((howardTree X).outcomeFrom s _ (howardTree_mem3 y xp b)))
      rw [howard_outcome2, howard_outcome3]
      exact h3 y xp b

/-- Howard's game form with expected-utility preferences of a bargaining problem, in gains:
if the consequences have gains `W i y (x, p) b` (`q · uᵢ(z) − q · uᵢ(D)` for the lottery
`q · z`), the stage conditions of `howard_isSPE_iff` are inequalities between gains. -/
theorem howard_isSPE_iff_gain [TopologicalSpace X] (P : BargainingProblem X)
    (o : X → X × unitInterval → Bool → unitInterval × X)
    (W : Fin 2 → X → X × unitInterval → Bool → ℝ)
    (hW : ∀ i y xp b, ((o y xp b).1 : ℝ) * P.gain i (o y xp b).2 = W i y xp b)
    (s : StrategicGames.Profile (howardTree X).Strategy) :
    (Implementation.inducedExtGame (howardGameForm (1, P.D) o) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s ↔
      (∀ y xp b, W 0 y xp b ≤ W 0 y xp (howardC s y xp)) ∧
      (∀ y xp, W 1 y xp (howardC s y xp) ≤
        W 1 y (howardR P.D s y) (howardC s y (howardR P.D s y))) ∧
      ∀ y, W 0 y (howardR P.D s y) (howardC s y (howardR P.D s y)) ≤
        W 0 (howardY P.D s) (howardR P.D s (howardY P.D s))
          (howardC s (howardY P.D s) (howardR P.D s (howardY P.D s))) := by
  rw [howard_isSPE_iff P.D s (1, P.D) o]
  simp only [howardPrefs_iff, hW]

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Player `i`'s gain from the end `(y, (x, p), b)` of Howard's game: `p (uᵢ(x) − uᵢ(D))` if
player 1 chooses `x`, `p² (uᵢ(y) − uᵢ(D))` if he chooses `p · y`. -/
def howardGain (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) : ℝ :=
  if b then (xp.2 : ℝ) * P.gain i xp.1 else (xp.2 : ℝ) * xp.2 * P.gain i y

theorem lotCanon_gain (i : Fin 2) (q : unitInterval) (z : X) :
    ((lotCanon P.D q z).1 : ℝ) * P.gain i (lotCanon P.D q z).2 = q * P.gain i z := by
  have h := lotEU_canon P i q z
  rw [lotEU_eq, lotEU_eq] at h
  linarith

theorem howardOut_gain (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) :
    ((howardOut P.D y xp b).1 : ℝ) * P.gain i (howardOut P.D y xp b).2 =
      P.howardGain i y xp b := by
  cases b
  · simp only [howardOut, Bool.false_eq_true, ↓reduceIte, howardGain]
    rw [P.lotCanon_gain]
    rfl
  · simp only [howardOut, ↓reduceIte, howardGain]
    rw [P.lotCanon_gain]

theorem howardGain_nonneg (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) :
    0 ≤ P.howardGain i y xp b := by
  have h0 := unitInterval.nonneg xp.2
  have g1 := P.gain_nonneg i xp.1
  have g2 := P.gain_nonneg i y
  unfold howardGain
  split_ifs <;> positivity

theorem nashSolution_ne_D : P.nashSolution ≠ P.D := by
  intro h
  have := P.gain_nash_pos 0
  rw [h, gain, sub_self] at this
  exact lt_irrefl 0 this

/-- A supremum bound: if `q K ≤ bnd` for all `q ∈ [0, t)`, then `t K ≤ bnd`. -/
theorem howard_sup_le {K t bnd : ℝ} (hK : 0 ≤ K) (ht0 : 0 < t)
    (h : ∀ q : ℝ, 0 ≤ q → q < t → q * K ≤ bnd) : t * K ≤ bnd := by
  by_contra hlt
  push Not at hlt
  have hbnd : 0 ≤ bnd := by simpa using h 0 le_rfl ht0
  have hKp : 0 < K := by
    rcases hK.lt_or_eq with hK | hK
    · exact hK
    · rw [← hK, mul_zero] at hlt
      linarith
  have hbndK : bnd / K < t := (div_lt_iff₀ hKp).2 hlt
  have hq := h ((bnd / K + t) / 2) (by positivity) (by linarith)
  have e : (bnd / K + t) / 2 * K = (bnd + t * K) / 2 := by
    field_simp
  rw [e] at hq
  linarith

variable {P}

/-- Player 2's gain after `y` is at least `q (u₂(x*) − u₂(D))` whenever `q · y ≺₁ x*` (player 2
can offer `(x*, q)`, which player 1 then accepts). -/
theorem howard_offer_nash (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q * P.gain 0 y < P.gain 0 P.nashSolution) :
    q * P.gain 1 P.nashSolution ≤ P.howardGain 1 y r (c r) := by
  rcases hq0.lt_or_eq with hq0 | rfl
  · have hc : c (P.nashSolution, ⟨q, hq0.le, hq1⟩) = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      have h := hS3 (P.nashSolution, ⟨q, hq0.le, hq1⟩) true
      simp only [howardGain, hc, ↓reduceIte, Bool.false_eq_true] at h
      nlinarith
    have h := hS2 (P.nashSolution, ⟨q, hq0.le, hq1⟩)
    simp only [howardGain, hc, ↓reduceIte] at h
    exact h
  · rw [zero_mul]
    exact P.howardGain_nonneg 1 y r (c r)

/-- If `y ≾₁ x*`, player 2's gain after `y` is at least `u₂(x*) − u₂(D)`. -/
theorem howard_bound_le (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    (hy : P.gain 0 y ≤ P.gain 0 P.nashSolution) :
    P.gain 1 P.nashSolution ≤ P.howardGain 1 y r (c r) := by
  have hz0 := P.gain_nash_pos 0
  have h := howard_sup_le (P.gain_nonneg 1 P.nashSolution) one_pos fun q hq0 hq1 =>
    howard_offer_nash y hS3 hS2 hq0 hq1.le (by
      calc q * P.gain 0 y ≤ q * P.gain 0 P.nashSolution := mul_le_mul_of_nonneg_left hy hq0
        _ < P.gain 0 P.nashSolution := by nlinarith)
  linarith

/-- If `y ≻₁ x*`, player 2's gain after `y` times `u₁(y) − u₁(D)` is at least the Nash
product of `x*`. -/
theorem howard_bound_gt (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    (hy : P.gain 0 P.nashSolution < P.gain 0 y) :
    P.nashProduct P.nashSolution ≤ P.howardGain 1 y r (c r) * P.gain 0 y := by
  have hz0 := P.gain_nash_pos 0
  have hy0 : 0 < P.gain 0 y := hz0.trans hy
  have h := howard_sup_le (P.gain_nonneg 1 P.nashSolution)
    (div_pos hz0 hy0) fun q hq0 hq1 =>
    howard_offer_nash y hS3 hS2 hq0
      (hq1.le.trans ((div_le_one hy0).2 hy.le)) (by rwa [lt_div_iff₀ hy0] at hq1)
  rw [div_mul_eq_mul_div, div_le_iff₀ hy0] at h
  simp only [nashProduct]
  linarith

/-- An agreement whose Nash product is at least that of `x*` is `x*`. -/
theorem eq_nash_of_le_nashProduct {x : X} (h : P.nashProduct P.nashSolution ≤ P.nashProduct x) :
    x = P.nashSolution :=
  P.eq_of_isMax P.nashProduct_le_nashSolution fun w => (P.nashProduct_le_nashSolution w).trans h

/-- **The continuation after `y`** (backward induction, stages 2 and 3). If player 1's last
choices are optimal after `y` and player 2's choice `r` is optimal, then player 1 obtains at
most `u₁(x*)`; if he obtains at least `u₁(x*)`, he obtains exactly that and the outcome is the
sure lottery `x*`. -/
theorem howard_continuation (y : X) {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 y xp (c xp) ≤ P.howardGain 1 y r (c r))
    (h1 : P.gain 0 P.nashSolution ≤ P.howardGain 0 y r (c r)) :
    P.howardGain 0 y r (c r) = P.gain 0 P.nashSolution ∧
      howardOut P.D y r (c r) = (1, P.nashSolution) := by
  have hz0 := P.gain_nash_pos 0
  have hz1 := P.gain_nash_pos 1
  have hmax := P.nashProduct_le_nashSolution
  obtain ⟨x, p⟩ := r
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have gx0 := P.gain_nonneg 0 x
  have gx1 := P.gain_nonneg 1 x
  have gy0 := P.gain_nonneg 0 y
  have gy1 := P.gain_nonneg 1 y
  have hS3r := hS3 (x, p)
  have hne := P.nashSolution_ne_D
  have hone : ∀ {q : unitInterval}, (q : ℝ) = 1 → q = 1 := fun h => Subtype.ext h
  rcases le_or_gt (P.gain 0 y) (P.gain 0 P.nashSolution) with hy | hy
  · have h2 := howard_bound_le y hS3 hS2 hy
    cases hc : c (x, p)
    · simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      have hpp : (p : ℝ) * p ≤ 1 := by nlinarith
      have hgy : P.gain 0 y = P.gain 0 P.nashSolution := by nlinarith
      have hpp1 : (p : ℝ) * p = 1 := by nlinarith
      have hp : (p : ℝ) = 1 := by nlinarith
      have hg1 : P.gain 1 y = P.gain 1 P.nashSolution := by
        rw [hp, one_mul, one_mul] at h2
        by_contra hne1
        refine P.nashSolution_isStronglyEfficient ⟨y, fun k => ?_, 1, ?_⟩
        · fin_cases k
          · simp only [gain] at hgy
            simp only [Fin.zero_eta, Fin.isValue]
            linarith
          · simp only [gain] at h2
            simp only [Fin.mk_one, Fin.isValue]
            linarith
        · have := lt_of_le_of_ne h2 (Ne.symm hne1)
          simp only [gain] at this
          linarith
      have hyz : y = P.nashSolution := by
        refine (P.nonredundant P.nashSolution y fun k => ?_)
        fin_cases k
        · simp only [gain] at hgy
          simp only [Fin.zero_eta, Fin.isValue]
          linarith
        · simp only [gain] at hg1
          simp only [Fin.mk_one, Fin.isValue]
          linarith
      refine ⟨by rw [hpp1, one_mul, hgy], ?_⟩
      simp only [howardOut, Bool.false_eq_true, ↓reduceIte]
      rw [hyz, show sqProb p = 1 from hone (by simp [sqProb, hp]), lotCanon_one _ _ hne]
    · simp only [howardGain, hc, ↓reduceIte] at h1 h2 ⊢
      have hN : P.nashProduct P.nashSolution ≤ P.nashProduct x := by
        simp only [nashProduct]
        have hm := hmax x
        simp only [nashProduct] at hm
        have hm1 := mul_le_mul h1 h2 hz1.le (mul_nonneg hp0 gx0)
        have hpp : (p : ℝ) * p ≤ 1 := by nlinarith
        have hxx := mul_le_of_le_one_left (mul_nonneg gx0 gx1) hpp
        linarith
      have hxz := eq_nash_of_le_nashProduct hN
      subst hxz
      have hp : (p : ℝ) = 1 := by nlinarith
      refine ⟨by rw [hp, one_mul], ?_⟩
      simp only [howardOut, ↓reduceIte]
      rw [hone hp, lotCanon_one _ _ hne]
  · have h2 := howard_bound_gt y hS3 hS2 hy
    have hNz : P.nashProduct P.nashSolution = P.gain 0 P.nashSolution * P.gain 1 P.nashSolution :=
      rfl
    exfalso
    cases hc : c (x, p)
    · simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hN : P.nashProduct P.nashSolution ≤ P.nashProduct y := by
        simp only [nashProduct] at h2 ⊢
        have hpp : (p : ℝ) * p ≤ 1 := by nlinarith
        have hyy := mul_le_of_le_one_left (mul_nonneg gy1 gy0) hpp
        linarith
      have hyz := eq_nash_of_le_nashProduct hN
      rw [hyz] at hy
      exact lt_irrefl _ hy
    · have h3 := hS3r false
      simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
      have hpos : 0 < (p : ℝ) := by
        rcases hp0.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at h1
          linarith
      have h4 : (p : ℝ) * P.gain 0 y ≤ P.gain 0 x := by nlinarith
      have hN : P.nashProduct P.nashSolution ≤ P.nashProduct x := by
        simp only [nashProduct] at h2 ⊢
        have h5 := mul_le_mul_of_nonneg_left h4 gx1
        linarith
      have hxz := eq_nash_of_le_nashProduct hN
      subst hxz
      simp only [nashProduct] at hNz h2
      have h5 : (p : ℝ) * P.gain 0 y = P.gain 0 P.nashSolution := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hz1.le]
      nlinarith

/-- **The continuation after `y = x*`**: player 1 obtains at least `u₁(x*)`. -/
theorem howard_continuation_nash {c : X × unitInterval → Bool} {r : X × unitInterval}
    (hS3 : ∀ xp b, P.howardGain 0 P.nashSolution xp b ≤ P.howardGain 0 P.nashSolution xp (c xp))
    (hS2 : ∀ xp, P.howardGain 1 P.nashSolution xp (c xp) ≤
      P.howardGain 1 P.nashSolution r (c r)) :
    P.gain 0 P.nashSolution ≤ P.howardGain 0 P.nashSolution r (c r) := by
  have hz0 := P.gain_nash_pos 0
  have hz1 := P.gain_nash_pos 1
  have h2 := howard_bound_le P.nashSolution hS3 hS2 le_rfl
  obtain ⟨x, p⟩ := r
  have hp0 := unitInterval.nonneg p
  have hp1 := unitInterval.le_one p
  have gx0 := P.gain_nonneg 0 x
  have gx1 := P.gain_nonneg 1 x
  cases hc : c (x, p)
  · simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    have hpp : (p : ℝ) * p = 1 := by nlinarith
    rw [hpp, one_mul]
  · have h3 := hS3 (x, p) false
    simp only [howardGain, hc, Bool.false_eq_true, ↓reduceIte] at h2 h3 ⊢
    have hpos : 0 < (p : ℝ) := by
      rcases hp0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at h2
        linarith
    have h4 : (p : ℝ) * P.gain 0 P.nashSolution ≤ P.gain 0 x := by nlinarith
    have hN : P.nashProduct P.nashSolution ≤ P.nashProduct x := by
      simp only [nashProduct]
      nlinarith [mul_le_mul h4 h2 hz1.le gx0]
    have hxz := eq_nash_of_le_nashProduct hN
    subst hxz
    have hp : (p : ℝ) = 1 := by nlinarith
    rw [hp, one_mul]

end BargainingProblem

/-! ### Profiles given by choice functions -/

/-- The choice function of the profile in which player 1 chooses `y₀`, player 2 answers `y`
with `r y`, and player 1 then chooses `c y (x, p)`. -/
def howardChoice (y₀ : X) (r : X → X × unitInterval) (c : X → X × unitInterval → Bool) :
    List (HowardAct X) → HowardAct X
  | [Sum.inl y] => Sum.inr (Sum.inl (r y))
  | [Sum.inl y, Sum.inr (Sum.inl xp)] => Sum.inr (Sum.inr (c y xp))
  | _ => Sum.inl y₀

/-- The profile `(y₀, r, c)` of Howard's game form. -/
def howardProfile (y₀ : X) (r : X → X × unitInterval) (c : X → X × unitInterval → Bool) :
    StrategicGames.Profile (howardTree X).Strategy :=
  (howardTree X).ofChoiceProfile (howardChoice y₀ r c) fun h hh => by
    rcases howardTree_nonterminal hh with rfl | ⟨y, rfl⟩ | ⟨y, xp, rfl⟩
    · exact howardTree_mem1 y₀
    · exact howardTree_mem2 y (r y)
    · exact howardTree_mem3 y xp (c y xp)

theorem howardY_profile (d y₀ : X) (r : X → X × unitInterval)
    (c : X → X × unitInterval → Bool) : howardY d (howardProfile y₀ r c) = y₀ :=
  rfl

theorem howardR_profile (d y₀ : X) (r : X → X × unitInterval)
    (c : X → X × unitInterval → Bool) (y : X) : howardR d (howardProfile y₀ r c) y = r y :=
  rfl

theorem howardC_profile (y₀ : X) (r : X → X × unitInterval)
    (c : X → X × unitInterval → Bool) (y : X) (xp : X × unitInterval) :
    howardC (howardProfile y₀ r c) y xp = c y xp :=
  rfl

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- The largest probability `p ≤ 1` with `p · y ≾₁ x` (player 1 then accepts `x`). -/
noncomputable def acceptProb (y x : X) : ℝ :=
  if P.gain 0 y ≤ P.gain 0 x then 1 else P.gain 0 x / P.gain 0 y

theorem acceptProb_nonneg (y x : X) : 0 ≤ P.acceptProb y x := by
  unfold acceptProb
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (P.gain_nonneg 0 x) (P.gain_nonneg 0 y)

theorem acceptProb_le_one (y x : X) : P.acceptProb y x ≤ 1 := by
  unfold acceptProb
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact (div_le_one ((P.gain_nonneg 0 x).trans_lt h)).2 h.le

theorem acceptProb_mul_le (y x : X) : P.acceptProb y x * P.gain 0 y ≤ P.gain 0 x := by
  unfold acceptProb
  split_ifs with h
  · rw [one_mul]
    exact h
  · push Not at h
    rw [div_mul_cancel₀ _ ((P.gain_nonneg 0 x).trans_lt h).ne']

theorem le_acceptProb (y x : X) {q : ℝ} (hq1 : q ≤ 1) (hq : q * P.gain 0 y ≤ P.gain 0 x) :
    q ≤ P.acceptProb y x := by
  unfold acceptProb
  split_ifs with h
  · exact hq1
  · push Not at h
    rw [le_div_iff₀ ((P.gain_nonneg 0 x).trans_lt h)]
    exact hq

theorem continuous_acceptProb (y : X) : Continuous (P.acceptProb y) := by
  rcases (P.gain_nonneg 0 y).lt_or_eq with hy | hy
  · have e : P.acceptProb y = fun x => min 1 (P.gain 0 x / P.gain 0 y) := by
      funext x
      unfold acceptProb
      split_ifs with h
      · exact (min_eq_left ((le_div_iff₀ hy).2 (by rwa [one_mul]))).symm
      · push Not at h
        exact (min_eq_right ((div_le_one hy).2 h.le)).symm
    rw [e]
    exact continuous_const.min (((P.continuous 0).sub continuous_const).div_const _)
  · have e : P.acceptProb y = fun _ => 1 := by
      funext x
      unfold acceptProb
      have h0 : P.gain 0 y ≤ P.gain 0 x := hy ▸ P.gain_nonneg 0 x
      simp only [h0, ↓reduceIte]
    rw [e]
    exact continuous_const

/-- Player 2's best offer after `y` against the acceptance rule `p · y ≾₁ x`: an agreement `x`
maximising `acceptProb y x · (u₂(x) − u₂(D))` (compactness). -/
theorem exists_bestOffer (y : X) :
    ∃ x, ∀ x', P.acceptProb y x' * P.gain 1 x' ≤ P.acceptProb y x * P.gain 1 x := by
  have := P.compact
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨P.D, Set.mem_univ _⟩
    ((P.continuous_acceptProb y).mul ((P.continuous 1).sub continuous_const)).continuousOn
  exact ⟨x, fun x' => hx (Set.mem_univ x')⟩

/-- The agreement player 2 offers after `y` in the equilibrium of Exercise 312.2. -/
noncomputable def bestOffer (y : X) : X :=
  (P.exists_bestOffer y).choose

/-- Player 2's choice after `y`: `(x, acceptProb y x)` with `x` the best offer. -/
noncomputable def howardR₀ (y : X) : X × unitInterval :=
  (P.bestOffer y, ⟨P.acceptProb y (P.bestOffer y), P.acceptProb_nonneg _ _,
    P.acceptProb_le_one _ _⟩)

/-- Player 1's last choice: `x` iff `p · y ≾₁ x`. -/
noncomputable def howardC₀ (y : X) (xp : X × unitInterval) : Bool := by
  classical
  exact decide ((xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1)

theorem howardC₀_eq_true_iff (y : X) (xp : X × unitInterval) :
    P.howardC₀ y xp = true ↔ (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1 := by
  unfold howardC₀
  simp

theorem howardC₀_stage3 (y : X) (xp : X × unitInterval) (b : Bool) :
    P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (P.howardC₀ y xp) := by
  have hp0 := unitInterval.nonneg xp.2
  by_cases h : (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1
  · rw [(P.howardC₀_eq_true_iff y xp).2 h]
    cases b
    · simp only [howardGain, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · exact le_rfl
  · have hc : P.howardC₀ y xp = false := by
      rw [← Bool.not_eq_true, P.howardC₀_eq_true_iff]
      exact h
    rw [hc]
    push Not at h
    cases b
    · exact le_rfl
    · simp only [howardGain, Bool.false_eq_true, ↓reduceIte]
      nlinarith

theorem howardC₀_stage2 (y : X) (xp : X × unitInterval) :
    P.howardGain 1 y xp (P.howardC₀ y xp) ≤
      P.howardGain 1 y (P.howardR₀ y) (P.howardC₀ y (P.howardR₀ y)) := by
  have hbest := (P.exists_bestOffer y).choose_spec
  have hacc : P.howardC₀ y (P.howardR₀ y) = true :=
    (P.howardC₀_eq_true_iff _ _).2 (P.acceptProb_mul_le y _)
  rw [hacc]
  simp only [howardGain, ↓reduceIte, howardR₀]
  have hp0 := unitInterval.nonneg xp.2
  have hp1 := unitInterval.le_one xp.2
  by_cases h : (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1
  · rw [(P.howardC₀_eq_true_iff y xp).2 h]
    simp only [↓reduceIte]
    have hle := P.le_acceptProb y xp.1 hp1 h
    calc (xp.2 : ℝ) * P.gain 1 xp.1 ≤ P.acceptProb y xp.1 * P.gain 1 xp.1 :=
          mul_le_mul_of_nonneg_right hle (P.gain_nonneg 1 _)
      _ ≤ _ := hbest xp.1
  · have hc : P.howardC₀ y xp = false := by
      rw [← Bool.not_eq_true, P.howardC₀_eq_true_iff]
      exact h
    rw [hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hyy : P.acceptProb y y = 1 := by simp [acceptProb]
    have h1 := hbest y
    rw [hyy, one_mul] at h1
    have hpp : (xp.2 : ℝ) * xp.2 ≤ 1 := by nlinarith
    calc (xp.2 : ℝ) * xp.2 * P.gain 1 y ≤ P.gain 1 y := by
          nlinarith [P.gain_nonneg 1 y]
      _ ≤ _ := h1

/-- The subgame perfect equilibrium of Exercise 312.2: player 1 demands `x*`, player 2 makes
his best offer, player 1 takes `x` iff `p · y ≾₁ x`. -/
noncomputable def howardSPE : StrategicGames.Profile (howardTree X).Strategy :=
  howardProfile P.nashSolution P.howardR₀ P.howardC₀

end BargainingProblem

/-- Subgame perfection in Howard's game form with the preferences of `P`, in gains. -/
theorem howardForm_isSPE_iff [TopologicalSpace X] (P : BargainingProblem X)
    (s : StrategicGames.Profile (howardTree X).Strategy) :
    (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s ↔
      (∀ y xp b, P.howardGain 0 y xp b ≤ P.howardGain 0 y xp (howardC s y xp)) ∧
      (∀ y xp, P.howardGain 1 y xp (howardC s y xp) ≤
        P.howardGain 1 y (howardR P.D s y) (howardC s y (howardR P.D s y))) ∧
      ∀ y, P.howardGain 0 y (howardR P.D s y) (howardC s y (howardR P.D s y)) ≤
        P.howardGain 0 (howardY P.D s) (howardR P.D s (howardY P.D s))
          (howardC s (howardY P.D s) (howardR P.D s (howardY P.D s))) :=
  howard_isSPE_iff_gain P (howardOut P.D) P.howardGain P.howardOut_gain s

/-- **Exercise 312.2** (O&R, p. 312). Let `x*` be the Nash solution of `⟨X, D, ≿₁, ≿₂⟩`. Then
`x*` is the unique subgame perfect equilibrium outcome of Howard's game form when the players'
preferences are `(≿₁, ≿₂)`: a subgame perfect equilibrium exists, and every subgame perfect
equilibrium has the outcome `x*` (the sure lottery `(1, x*)`). -/
theorem exercise_312_2 [TopologicalSpace X] (P : BargainingProblem X) :
    (∃ s, (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s ∧
      (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = (1, P.nashSolution)) ∧
    ∀ s, (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s →
      (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = (1, P.nashSolution) := by
  have hcont : ∀ s : StrategicGames.Profile (howardTree X).Strategy,
      (Implementation.inducedExtGame (howardForm P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect s →
      (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = (1, P.nashSolution) := by
    intro s hs
    obtain ⟨h3, h2, h1⟩ := (howardForm_isSPE_iff P s).1 hs
    have hz := BargainingProblem.howard_continuation_nash (h3 P.nashSolution)
      (h2 P.nashSolution)
    have hy := (h1 P.nashSolution).trans' hz
    have hc := BargainingProblem.howard_continuation (howardY P.D s) (h3 _) (h2 _) hy
    rw [show (howardForm P.D).outcome ((howardForm P.D).form.outcome s) = _ from
      howard_outcome0 P.D s (1, P.D) (howardOut P.D)]
    exact hc.2
  refine ⟨⟨P.howardSPE, ?_, hcont _ ?_⟩, hcont⟩ <;>
  · rw [howardForm_isSPE_iff]
    refine ⟨fun y xp b => P.howardC₀_stage3 y xp b, fun y xp => P.howardC₀_stage2 y xp,
      fun y => ?_⟩
    change P.howardGain 0 y (P.howardR₀ y) (P.howardC₀ y (P.howardR₀ y)) ≤
      P.howardGain 0 P.nashSolution (P.howardR₀ P.nashSolution)
        (P.howardC₀ P.nashSolution (P.howardR₀ P.nashSolution))
    have hz := BargainingProblem.howard_continuation_nash (P.howardC₀_stage3 P.nashSolution)
      (P.howardC₀_stage2 P.nashSolution)
    refine le_trans ?_ hz
    by_contra hlt
    push Not at hlt
    have hc := BargainingProblem.howard_continuation y (P.howardC₀_stage3 y)
      (P.howardC₀_stage2 y) hlt.le
    rw [hc.1] at hlt
    exact lt_irrefl _ hlt

/-- **Proposition 312.1** (O&R, p. 312). Howard's game form SPE-implements the Nash solution on
all preference profiles `(≿₁, ≿₂)` for which `⟨X, D, ≿₁, ≿₂⟩` is a bargaining problem (project
09's `ExtSImplements` with the solution concept `spe`). Stated without proof in the book; the
proof is Exercise 312.2. -/
theorem proposition_312_1 [TopologicalSpace X] (D : X) :
    Implementation.ExtSImplements Implementation.spe (howardProfiles D) (howardForm D)
      (nashRule D) := by
  rintro _ ⟨P, rfl, rfl⟩
  rw [nashRule_howardPrefs]
  ext c
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨hp, s, hs, rfl⟩, rfl⟩
    exact (exercise_312_2 P).2 s hs
  · rintro rfl
    obtain ⟨s, hs, ho⟩ := (exercise_312_2 P).1
    exact ⟨_, ⟨howardPrefs_isPrefProfile P, s, hs, rfl⟩, ho⟩

/-! ### Point E12: the other reading of the last stage -/

/-- The consequences under the reading in which there is no chance move before player 1's last
choice (chance only inside the lottery): choosing `x` gives `x`, choosing `p · y` gives
`p · y`. -/
noncomputable def howardOutAlt (D : X) (y : X) (xp : X × unitInterval) (b : Bool) :
    unitInterval × X :=
  if b then lotCanon D 1 xp.1 else lotCanon D xp.2 y

/-- Howard's game form under the other reading. -/
noncomputable def howardFormAlt (D : X) :
    Implementation.ExtGameForm (Fin 2) (HowardAct X) (unitInterval × X) :=
  howardGameForm (1, D) (howardOutAlt D)

namespace BargainingProblem

variable [TopologicalSpace X] (P : BargainingProblem X)

/-- Gains under the other reading. -/
def howardGainAlt (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) : ℝ :=
  if b then P.gain i xp.1 else (xp.2 : ℝ) * P.gain i y

theorem howardOutAlt_gain (i : Fin 2) (y : X) (xp : X × unitInterval) (b : Bool) :
    ((howardOutAlt P.D y xp b).1 : ℝ) * P.gain i (howardOutAlt P.D y xp b).2 =
      P.howardGainAlt i y xp b := by
  cases b
  · simp only [howardOutAlt, Bool.false_eq_true, ↓reduceIte, howardGainAlt]
    rw [P.lotCanon_gain]
  · simp only [howardOutAlt, ↓reduceIte, howardGainAlt]
    rw [P.lotCanon_gain, Set.Icc.coe_one, one_mul]

/-- The profile of the counterexample: player 1 demands `D`, player 2 always offers `(B₂, 0)`,
player 1 takes `x` iff `p · y ≾₁ x`. -/
noncomputable def howardAltSPE : StrategicGames.Profile (howardTree X).Strategy :=
  howardProfile P.D (fun _ => (P.B 1, 0)) P.howardC₀

end BargainingProblem

/-- **Point E12** (O&R, pp. 311–312). Under the reading without a chance move before player 1's
last choice there is a subgame perfect equilibrium whose outcome is `B₂`, not the Nash
solution: player 2 offers `(B₂, 0)`, and player 1, indifferent between `B₂` and `0 · y = D`,
takes `B₂`. -/
theorem howardAlt_spe_outcome [TopologicalSpace X] (P : BargainingProblem X) :
    (Implementation.inducedExtGame (howardFormAlt P.D) (howardPrefs P)
        (howardPrefs_isPrefProfile P)).IsSubgamePerfect P.howardAltSPE ∧
      (howardFormAlt P.D).outcome ((howardFormAlt P.D).form.outcome P.howardAltSPE) =
        (1, P.B 1) ∧ P.B 1 ≠ P.nashSolution := by
  have hB0 : P.gain 0 (P.B 1) = 0 := by
    simp [BargainingProblem.gain, P.u_B_other (show (0 : Fin 2) ≠ 1 by decide)]
  have hBD : P.B 1 ≠ P.D := by
    intro h
    obtain ⟨x, hx⟩ := P.exists_gt
    have := P.u_le_B 1 x
    rw [h] at this
    linarith [hx 1]
  have hacc : ∀ y, P.howardC₀ y (P.B 1, 0) = true := fun y =>
    (P.howardC₀_eq_true_iff _ _).2 (by simp [P.gain_nonneg 0 (P.B 1)])
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine (howard_isSPE_iff_gain P (howardOutAlt P.D) P.howardGainAlt P.howardOutAlt_gain
      P.howardAltSPE).2 ?_
    refine ⟨fun y xp b => ?_, fun y xp => ?_, fun y => ?_⟩
    · change P.howardGainAlt 0 y xp b ≤ P.howardGainAlt 0 y xp (P.howardC₀ y xp)
      by_cases hc : (xp.2 : ℝ) * P.gain 0 y ≤ P.gain 0 xp.1
      · rw [(P.howardC₀_eq_true_iff y xp).2 hc]
        cases b
        · exact hc
        · exact le_rfl
      · have hc' : P.howardC₀ y xp = false := by
          rw [← Bool.not_eq_true, P.howardC₀_eq_true_iff]
          exact hc
        rw [hc']
        push Not at hc
        cases b
        · exact le_rfl
        · exact hc.le
    · change P.howardGainAlt 1 y xp (P.howardC₀ y xp) ≤
        P.howardGainAlt 1 y (P.B 1, 0) (P.howardC₀ y (P.B 1, 0))
      rw [hacc]
      simp only [BargainingProblem.howardGainAlt, ↓reduceIte]
      have hB := P.u_le_B 1
      cases P.howardC₀ y xp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := unitInterval.le_one xp.2
        have := P.gain_nonneg 1 y
        have : P.gain 1 y ≤ P.gain 1 (P.B 1) := by
          simp only [BargainingProblem.gain]
          linarith [hB y]
        nlinarith
      · simp only [↓reduceIte, BargainingProblem.gain]
        linarith [hB xp.1]
    · change P.howardGainAlt 0 y (P.B 1, 0) (P.howardC₀ y (P.B 1, 0)) ≤
        P.howardGainAlt 0 P.D (P.B 1, 0) (P.howardC₀ P.D (P.B 1, 0))
      rw [hacc, hacc]
      exact le_rfl
  · rw [show (howardFormAlt P.D).outcome ((howardFormAlt P.D).form.outcome P.howardAltSPE) = _
      from howard_outcome0 P.D P.howardAltSPE (1, P.D) (howardOutAlt P.D)]
    change howardOutAlt P.D P.D (P.B 1, 0) (P.howardC₀ P.D (P.B 1, 0)) = _
    rw [hacc]
    simp only [howardOutAlt, ↓reduceIte]
    exact lotCanon_one _ _ hBD
  · have := P.gain_nash_pos 0
    rw [← h, hB0] at this
    exact lt_irrefl 0 this

/-- **Point E12** (O&R, pp. 311–312). Under the other reading Howard's game form does not
SPE-implement the Nash solution (whenever some bargaining problem has disagreement outcome
`D`). -/
theorem howardAlt_not_implements [TopologicalSpace X] (D : X)
    (hP : ∃ P : BargainingProblem X, P.D = D) :
    ¬ Implementation.ExtSImplements Implementation.spe (howardProfiles D) (howardFormAlt D)
      (nashRule D) := by
  obtain ⟨P, rfl⟩ := hP
  intro himp
  have h := himp (howardPrefs P) ⟨P, rfl, rfl⟩
  rw [nashRule_howardPrefs] at h
  obtain ⟨hspe, hout, hne⟩ := howardAlt_spe_outcome P
  have hmem : (1, P.B 1) ∈ (howardFormAlt P.D).outcome ''
      Implementation.spe _ (howardFormAlt P.D) (howardPrefs P) :=
    ⟨_, ⟨howardPrefs_isPrefProfile P, P.howardAltSPE, hspe, rfl⟩, hout⟩
  rw [h, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  exact hne hmem.2

/-- The other reading fails on the triangle pie (an instance of `howardAlt_not_implements`). -/
theorem howardAlt_not_implements_trianglePie :
    ¬ Implementation.ExtSImplements Implementation.spe (howardProfiles trianglePie.D)
      (howardFormAlt trianglePie.D) (nashRule trianglePie.D) :=
  howardAlt_not_implements _ ⟨trianglePie, rfl⟩

end OR.NashSolution
