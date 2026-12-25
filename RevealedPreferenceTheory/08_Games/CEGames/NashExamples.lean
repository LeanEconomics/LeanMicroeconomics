/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CEGames.ParetoTeam
import CEGames.ZeroSum

/-!
# Examples of joint choice functions

Chambers and Echenique, *Revealed Preference Theory*, §10.1 (pp. 143-147): concrete choice functions
on all game forms.

* `coordChoice`: player 1 is indifferent, player 2 wants to match. It satisfies the hypotheses of
  Theorems 10.1 and 10.5, its values are not products, it is not interchangeable, and the order
  pair printed in the proof of Theorem 10.5 is not acyclic.
* `teamChoice`: Pareto and team rationalizable, not Nash rationalizable, so persistence under
  contraction does not imply persistence under expansion.
* `cubeChoice`: three players with two strategies each: Nash rationalizable, single-valued, not
  Pareto rationalizable. Theorem 10.4 needs `|N| = 2`.
* `squareChoice`: two players with three strategies each: Nash rationalizable, multi-valued, not
  Pareto rationalizable. Theorem 10.4 needs single-valued choice.
* `sumChoice`: an instance of Theorems 10.4 and 10.6.
-/

namespace CE.Games

open CE.Foundations CE.AbstractChoice Relation

/-- The joint choice function on all game forms with values `F`. -/
def formChoice {ι : Type*} {A : ι → Type*} (F : Set (∀ i, A i) → Set (∀ i, A i))
    (h : ∀ B, IsGameForm B → (F B).Nonempty ∧ F B ⊆ B) : ChoiceFunction (∀ i, A i) where
  budgets := {B | IsGameForm B}
  choice := F
  budget_nonempty _ hB := hB.nonempty
  choice_nonempty B hB := (h B hB).1
  choice_subset B hB := (h B hB).2

/-- The choice of all Nash equilibria, when every game form has one. -/
def nashChoice {ι : Type*} {A : ι → Type*} (R : ι → (∀ i, A i) → (∀ i, A i) → Prop)
    (h : ∀ B, IsGameForm B → ∃ s, IsNash R B s) : ChoiceFunction (∀ i, A i) :=
  formChoice (fun B => {s | IsNash R B s}) fun B hB => ⟨h B hB, fun _ hs => hs.1⟩

theorem nashChoice_all {ι : Type*} {A : ι → Type*} {R : ι → (∀ i, A i) → (∀ i, A i) → Prop}
    (h : ∀ B, IsGameForm B → ∃ s, IsNash R B s) :
    ObservesAllForms (nashChoice R h) ∧ StronglyNash R (nashChoice R h) :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩

/-- Preferences given by a payoff function. -/
def payoffPref {X : Type*} (w : X → ℕ) (s t : X) : Prop := w t ≤ w s

theorem payoffPref_isPreference {X : Type*} (w : X → ℕ) : IsPreference (payoffPref w) :=
  ⟨fun _ _ => le_total _ _, fun _ _ _ h h' => le_trans h' h⟩

theorem isGameForm_univ {ι : Type*} {A : ι → Type*} [∀ i, Nonempty (A i)] :
    IsGameForm (Set.univ : Set (∀ i, A i)) :=
  ⟨fun _ => Set.univ, fun _ => Set.univ_nonempty, by simp⟩

/-- Game forms with finite strategy sets, by finite sets. -/
theorem IsGameForm.exists_finset {n m : ℕ} {B : Set (Fin n → Fin m)} (hB : IsGameForm B) :
    ∃ S : Fin n → Finset (Fin m), (∀ i, (S i).Nonempty) ∧ ∀ s, s ∈ B ↔ ∀ i, s i ∈ S i := by
  classical
  obtain ⟨S, hS, rfl⟩ := hB
  exact ⟨fun i => (S i).toFinset, fun i => by simpa using hS i, fun s => by simp⟩

/-! ### One indifferent player -/

/-- Player 0 is indifferent, player 1 wants to choose the same strategy as player 0. -/
def coordPayoff (i : Fin 2) (s : Fin 2 → Fin 2) : ℕ := if i = 1 ∧ s 0 = s 1 then 1 else 0

theorem coord_exists (B : Set (Fin 2 → Fin 2)) (hB : IsGameForm B) :
    ∃ s, IsNash (fun i => payoffPref (coordPayoff i)) B s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have key : ∀ S0 S1 : Finset (Fin 2), S0.Nonempty → S1.Nonempty → ∃ a ∈ S0, ∃ b ∈ S1,
      ∀ b' ∈ S1, coordPayoff 1 ![a, b'] ≤ coordPayoff 1 ![a, b] := by decide
  obtain ⟨a, ha, b, hb, h⟩ := key _ _ (hS 0) (hS 1)
  refine ⟨![a, b], (hm _).2 (Fin.forall_fin_two.2 ⟨ha, hb⟩), fun i t ht hd => ?_⟩
  fin_cases i
  · simp [payoffPref, coordPayoff]
  · have e : t = ![a, t 1] := by
      funext j
      fin_cases j
      exacts [hd 0 (by decide), rfl]
    have := h (t 1) ((hm t).1 ht 1)
    rw [← e] at this
    exact this

/-- All Nash equilibria of the matching game with an indifferent player. -/
def coordChoice : ChoiceFunction (Fin 2 → Fin 2) := nashChoice _ coord_exists

theorem coordChoice_univ (s : Fin 2 → Fin 2) : s ∈ coordChoice.choice Set.univ ↔ s 0 = s 1 := by
  change IsNash _ _ _ ↔ _
  simp only [IsNash, Set.mem_univ, true_and, forall_const, Deviates, payoffPref]
  revert s
  decide

/-- An instance of the hypotheses of Theorems 10.1 and 10.5, with multi-valued choice. -/
theorem theorem_10_1_instance : ObservesAllForms coordChoice ∧ LineClosed coordChoice ∧
    PersistentExpansion coordChoice ∧ PersistentContraction coordChoice ∧
      NCongruent coordChoice ∧ ¬ coordChoice.SingleValued := by
  obtain ⟨h1, h2⟩ := nashChoice_all coord_exists
  have hR := fun i => payoffPref_isPreference (coordPayoff i)
  have h3 := (theorem_10_1 (c := coordChoice) h1).1 ⟨_, hR, h2⟩
  refine ⟨h1, h1.lineClosed, h3.1, h3.2, (theorem_10_5 h1.lineClosed).1 ⟨_, hR, h2⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h _ ((h1 _).2 isGameForm_univ)
  have e0 : ![0, 0] = x := hx.subset ((coordChoice_univ ![0, 0]).2 rfl)
  have e1 : ![1, 1] = x := hx.subset ((coordChoice_univ ![1, 1]).2 rfl)
  exact absurd (e0.trans e1.symm) (by decide)

/-- "`c(S)` need not have a product structure" (p. 143). -/
theorem claim_10_1_choice_not_product :
    ¬ IsGameForm (coordChoice.choice Set.univ) := by
  rintro ⟨S, -, h⟩
  have h0 := h.subset ((coordChoice_univ ![0, 0]).2 rfl)
  have h1 := h.subset ((coordChoice_univ ![1, 1]).2 rfl)
  have : (![0, 1] : Fin 2 → Fin 2) ∈ Set.univ.pi S :=
    Set.mem_univ_pi.2 (Fin.forall_fin_two.2 ⟨h0 0 trivial, h1 1 trivial⟩)
  exact absurd ((coordChoice_univ _).1 (h.symm.subset this)) (by decide)

/-- Interchangeability is an additional restriction (p. 147): it does not follow from the
persistence axioms. -/
theorem theorem_10_6_interchangeable_needed : PersistentExpansion coordChoice ∧
    PersistentContraction coordChoice ∧ ¬ Interchangeable coordChoice := by
  obtain ⟨h1, -, h2, h3, -⟩ := theorem_10_1_instance
  refine ⟨h2, h3, fun h => ?_⟩
  have := h _ ((h1 _).2 isGameForm_univ) _ ((coordChoice_univ ![0, 0]).2 rfl) _
    ((coordChoice_univ ![1, 1]).2 rfl) (a := ![0, 1])
    (Set.mem_univ_pi.2 (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))
  exact absurd ((coordChoice_univ _).1 this) (by decide)

/-- **The proof of Theorem 10.5 as printed fails** (p. 146): N-congruence holds, but with the strict
revealed relation defined from arbitrary game forms the order pair is not acyclic.
Theorem 10.5 itself is true (`theorem_10_5`), with the relation restricted to lines. -/
theorem theorem_10_5_printed_pair_not_acyclic : NCongruent coordChoice ∧
    ¬ AcyclicPair (NashRevealed coordChoice 0) (NashStrictlyRevealed coordChoice 0) := by
  obtain ⟨h1, -, -, -, h2, -⟩ := theorem_10_1_instance
  have hd : Deviates (A := fun _ : Fin 2 => Fin 2) 0 ![0, 0] ![1, 0] := by
    unfold Deviates
    decide
  refine ⟨h2, fun h => h ![1, 0] ![0, 0] (ReflTransGen.single ⟨hd.symm, {![1, 0], ![0, 0]},
    (h1 _).2 (isGameForm_pair hd.symm), by simp, by simp, ?_⟩)
    ⟨hd, Set.univ, (h1 _).2 isGameForm_univ, trivial, trivial, (coordChoice_univ _).2 rfl,
      fun h => absurd ((coordChoice_univ _).1 h) (by decide)⟩⟩
  refine ⟨by simp, fun i t ht hd' => ?_⟩
  rcases ht with rfl | rfl
  · exact le_rfl
  · fin_cases i
    · simp [payoffPref, coordPayoff]
    · exact absurd (hd' 0 (by decide)) (by decide)

/-! ### Team choice -/

/-- Choice of the best profiles for a payoff function on finitely many profiles. -/
theorem best_exists {n m : ℕ} (w : (Fin n → Fin m) → ℕ) (B : Set (Fin n → Fin m))
    (hB : IsGameForm B) :
    {s | s ∈ B ∧ ∀ t ∈ B, w t ≤ w s}.Nonempty ∧ {s | s ∈ B ∧ ∀ t ∈ B, w t ≤ w s} ⊆ B :=
  ⟨Set.exists_max_image B w (Set.toFinite B) hB.nonempty, fun _ hs => hs.1⟩

/-- A joint team ranking with a second local optimum at `(1, 1)`. -/
def teamPayoff (s : Fin 2 → Fin 2) : ℕ :=
  if s 0 = 0 then (if s 1 = 0 then 3 else 1) else if s 1 = 1 then 2 else 0

/-- The team chooses the best profile of `teamPayoff`. -/
def teamChoice : ChoiceFunction (Fin 2 → Fin 2) := formChoice _ (best_exists teamPayoff)

/-- Team rationalizable choice satisfies persistence under contraction, on every domain. -/
theorem claim_10_1_team_contraction {ι : Type*} {A : ι → Type*} {c : ChoiceFunction (∀ i, A i)}
    (h : TeamRationalizable c) : PersistentContraction c := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨fun B hB B' hB' hsub s ⟨hs, hsB⟩ => ?_, fun B hB B' hB' _ hsub ⟨t, ht, htB⟩ s hs => ?_⟩
  · rw [h B' hB'] at hs
    rw [h B hB]
    exact ⟨hsB, fun t ht => hs.2 t (hsub ht)⟩
  · rw [h B' hB'] at ht ⊢
    rw [h B hB] at hs
    exact ⟨hsub hs.1, fun u hu => hR.trans _ _ _ (hs.2 t htB) (ht.2 u hu)⟩

theorem teamPayoff_injective : ∀ s t, teamPayoff s = teamPayoff t → s = t := by decide

/-- The implications of Nash rationalizability are strictly stronger than those of Pareto
rationalizability (p. 146): a single-valued choice function of two players that is team and Pareto
rationalizable but not Nash rationalizable. It satisfies persistence under contraction and not
persistence under expansion, so the latter cannot be dropped from Theorem 10.1. -/
theorem claim_10_1_pareto_not_nash : ObservesAllForms teamChoice ∧ teamChoice.SingleValued ∧
    TeamRationalizable teamChoice ∧ ParetoRationalizable (Fin 2) teamChoice ∧
    PersistentContraction teamChoice ∧ ¬ PersistentExpansion teamChoice ∧
    ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R teamChoice := by
  have hall : ObservesAllForms teamChoice := fun _ => Iff.rfl
  have ht : TeamRationalizable teamChoice :=
    ⟨payoffPref teamPayoff, payoffPref_isPreference _, fun _ _ => rfl⟩
  have hn : ¬ ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R teamChoice := by
    rintro ⟨R, hR, h⟩
    have pair : ∀ {i t}, Deviates i ![1, 1] t → teamPayoff t ≤ teamPayoff ![1, 1] →
        R i ![1, 1] t := by
      intro i t hd hw
      have hm : (![1, 1] : Fin 2 → Fin 2) ∈ teamChoice.choice {![1, 1], t} := by
        refine ⟨by simp, ?_⟩
        rintro u (rfl | rfl)
        exacts [le_rfl, hw]
      rw [h _ (isGameForm_pair hd)] at hm
      exact hm.2 i t (by simp) hd
    have hbig : (![1, 1] : Fin 2 → Fin 2) ∈ teamChoice.choice Set.univ := by
      rw [h _ isGameForm_univ]
      refine ⟨trivial, fun i t _ hd => pair hd ?_⟩
      revert i t
      unfold Deviates
      decide
    exact absurd (hbig.2 ![0, 0] trivial) (by decide)
  refine ⟨hall, fun B hB => ?_, ht, claim_10_1_team_pareto ht, claim_10_1_team_contraction ht,
    fun hE => hn ((theorem_10_1 hall).2 ⟨hE, claim_10_1_team_contraction ht⟩), hn⟩
  obtain ⟨s, hs⟩ := teamChoice.choice_nonempty B hB
  exact ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, fun t ht =>
    teamPayoff_injective _ _ (le_antisymm (hs.2 t ht.1) (ht.2 s hs.1))⟩⟩

/-- An instance of Theorem 10.2: `teamChoice` is weakly Nash rationalizable by strict preference
relations, although it is not strongly Nash rationalizable. -/
theorem theorem_10_2_instance : ObservesAllForms teamChoice ∧
    ∃ R : Fin 2 → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Prop,
      (∀ i, IsStrictPreference (R i)) ∧ WeaklyNash R teamChoice :=
  ⟨fun _ => Iff.rfl, fun _ => payoffPref teamPayoff, fun _ =>
    ⟨(payoffPref_isPreference _).complete, (payoffPref_isPreference _).trans, fun s t hne h h' =>
      hne (teamPayoff_injective s t (le_antisymm h' h))⟩, fun _ _ _ hs =>
        ⟨hs.1, fun _ t ht _ => hs.2 t ht⟩⟩

/-! ### Nash rationalizable, not Pareto rationalizable -/

/-- If a profile is rejected from a pair, Pareto rationalization makes the other one dominate. -/
theorem paretoRationalizes_pair {ι X : Type*} {R : ι → X → X → Prop} {c : ChoiceFunction X}
    (h : ParetoRationalizes R c) {s t : X} (hB : {s, t} ∈ c.budgets) (ht : t ∉ c.choice {s, t}) :
    ParetoDominates R s t := by
  rw [h _ hB] at ht
  by_contra hn
  refine ht ⟨by simp, ?_⟩
  rintro ⟨u, rfl | rfl, hu⟩
  exacts [hn hu, hu.2.elim fun i hi => hi.2 hi.1]

/-- A cycle of strict improvements of single players excludes Pareto rationalization of the choice
of all Nash equilibria. -/
theorem not_pareto_of_cycle {ι κ : Type*} {A : ι → Type*} {w : ι → (∀ i, A i) → ℕ}
    (hex : ∀ B, IsGameForm B → ∃ s, IsNash (fun i => payoffPref (w i)) B s) {s : ∀ i, A i}
    (h : TransGen (fun s t => ∃ i, Deviates i s t ∧ w i t < w i s) s s) :
    ¬ ParetoRationalizable κ (nashChoice _ hex) := by
  rintro ⟨R, hR, hP⟩
  have hq := (claim_10_1_pareto_relation hR).2.2
  have : ParetoDominates R s s := by
    refine claim_1_3_transGen_eq_inter.1 h _ (fun a b d h1 h2 => ?_) ?_
    · rw [← hq] at h1 h2 ⊢
      exact (claim_10_1_pareto_relation hR).2.1 _ _ _ h1 h2
    · rintro a b ⟨i, hd, hw⟩
      refine paretoRationalizes_pair hP (isGameForm_pair hd) fun hb => ?_
      exact absurd (hb.2 i a (by simp) hd.symm) (not_le.2 hw)
  exact this.2.elim fun i hi => hi.2 hi.1

/-- Three players with two strategies: player `i` gets 1 when choosing 1 exactly if player `i + 1`
chooses 1 and player `i + 2` chooses 0. -/
def cubePayoff (i : Fin 3) (s : Fin 3 → Fin 2) : ℕ :=
  if (s i = 1 ↔ s (i + 1) = 1 ∧ s (i + 2) = 0) then 1 else 0

theorem cube_exists (B : Set (Fin 3 → Fin 2)) (hB : IsGameForm B) :
    ∃ s, IsNash (fun i => payoffPref (cubePayoff i)) B s ∧
      ∀ t, IsNash (fun i => payoffPref (cubePayoff i)) B t → t = s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have key : ∀ S0 S1 S2 : Finset (Fin 2), S0.Nonempty → S1.Nonempty → S2.Nonempty →
      ∃ a ∈ S0, ∃ b ∈ S1, ∃ d ∈ S2, (∀ x ∈ S0, cubePayoff 0 ![x, b, d] ≤ cubePayoff 0 ![a, b, d]) ∧
        (∀ x ∈ S1, cubePayoff 1 ![a, x, d] ≤ cubePayoff 1 ![a, b, d]) ∧
        ∀ x ∈ S2, cubePayoff 2 ![a, b, x] ≤ cubePayoff 2 ![a, b, d] := by decide
  -- two equilibria of the same form agree
  have uniq : ∀ a b d a' b' d' : Fin 2,
      cubePayoff 0 ![a', b, d] ≤ cubePayoff 0 ![a, b, d] →
      cubePayoff 1 ![a, b', d] ≤ cubePayoff 1 ![a, b, d] →
      cubePayoff 2 ![a, b, d'] ≤ cubePayoff 2 ![a, b, d] →
      cubePayoff 0 ![a, b', d'] ≤ cubePayoff 0 ![a', b', d'] →
      cubePayoff 1 ![a', b, d'] ≤ cubePayoff 1 ![a', b', d'] →
      cubePayoff 2 ![a', b', d] ≤ cubePayoff 2 ![a', b', d'] →
      a' = a ∧ b' = b ∧ d' = d := by decide
  have eta : ∀ t : Fin 3 → Fin 2, t = ![t 0, t 1, t 2] := fun t => by
    funext j
    fin_cases j <;> rfl
  have mem : ∀ {x y z}, x ∈ S 0 → y ∈ S 1 → z ∈ S 2 → ![x, y, z] ∈ B := fun hx hy hz =>
    (hm _).2 fun i => by fin_cases i <;> assumption
  obtain ⟨a, ha, b, hb, d, hd, h0, h1, h2⟩ := key _ _ _ (hS 0) (hS 1) (hS 2)
  refine ⟨![a, b, d], ⟨mem ha hb hd, fun i t ht hdev => ?_⟩, fun t ht => ?_⟩
  · have ht' := (hm t).1 ht
    fin_cases i
    · have e : t = ![t 0, b, d] := by
        funext j
        fin_cases j
        exacts [rfl, hdev 1 (by decide), hdev 2 (by decide)]
      have := h0 _ (ht' 0)
      rw [← e] at this
      exact this
    · have e : t = ![a, t 1, d] := by
        funext j
        fin_cases j
        exacts [hdev 0 (by decide), rfl, hdev 2 (by decide)]
      have := h1 _ (ht' 1)
      rw [← e] at this
      exact this
    · have e : t = ![a, b, t 2] := by
        funext j
        fin_cases j
        exacts [hdev 0 (by decide), hdev 1 (by decide), rfl]
      have := h2 _ (ht' 2)
      rw [← e] at this
      exact this
  · have ht' := (hm t).1 ht.1
    have dev : ∀ (i : Fin 3) (v : Fin 3 → Fin 2), v ∈ B → Deviates i t v →
        cubePayoff i v ≤ cubePayoff i ![t 0, t 1, t 2] := fun i v hv hdv => by
      rw [← eta t]
      exact ht.2 i v hv hdv
    obtain ⟨e0, e1, e2⟩ := uniq a b d (t 0) (t 1) (t 2) (h0 _ (ht' 0)) (h1 _ (ht' 1))
      (h2 _ (ht' 2))
      (dev 0 _ (mem ha (ht' 1) (ht' 2)) fun j hj => by
        fin_cases j
        exacts [absurd rfl hj, rfl, rfl])
      (dev 1 _ (mem (ht' 0) hb (ht' 2)) fun j hj => by
        fin_cases j
        exacts [rfl, absurd rfl hj, rfl])
      (dev 2 _ (mem (ht' 0) (ht' 1) hd) fun j hj => by
        fin_cases j
        exacts [rfl, rfl, absurd rfl hj])
    rw [eta t, e0, e1, e2]

/-- The unique Nash equilibrium of every form of the three-player game. -/
def cubeChoice : ChoiceFunction (Fin 3 → Fin 2) :=
  nashChoice _ fun B hB => (cube_exists B hB).imp fun _ h => h.1

/-- **Theorem 10.4 fails for three players**: this choice function is single-valued and strongly
Nash rationalizable by preferences, but not Pareto rationalizable, for any set of agents, nor team
rationalizable. -/
theorem theorem_10_4_three_players_false : ObservesAllForms cubeChoice ∧
    cubeChoice.SingleValued ∧
    (∃ R : Fin 3 → (Fin 3 → Fin 2) → (Fin 3 → Fin 2) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R cubeChoice) ∧
    ¬ ParetoRationalizable (Fin 3) cubeChoice ∧ ¬ TeamRationalizable cubeChoice := by
  have hall := nashChoice_all fun B hB => (cube_exists B hB).imp fun _ h => h.1
  have hP : ¬ ParetoRationalizable (Fin 3) cubeChoice := by
    refine not_pareto_of_cycle (s := ![0, 0, 1]) _ ?_
    refine TransGen.head (b := ![1, 0, 1]) ⟨0, ?_⟩ <| TransGen.head (b := ![1, 0, 0]) ⟨2, ?_⟩ <|
      TransGen.head (b := ![1, 1, 0]) ⟨1, ?_⟩ <| TransGen.head (b := ![0, 1, 0]) ⟨0, ?_⟩ <|
      TransGen.head (b := ![0, 1, 1]) ⟨2, ?_⟩ <| TransGen.single ⟨1, ?_⟩ <;>
      unfold Deviates <;> decide
  refine ⟨hall.1, fun B hB => ?_, ⟨_, fun i => payoffPref_isPreference _, hall.2⟩, hP,
    fun h => hP (claim_10_1_team_pareto h)⟩
  obtain ⟨s, hs, hu⟩ := cube_exists B hB
  exact ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, hu⟩⟩

/-- Two players with three strategies: the payoffs `s_0 - s_1 + 1` and `s_1 - s_0` modulo 3. -/
def squarePayoff (i : Fin 2) (s : Fin 2 → Fin 3) : ℕ :=
  if i = 0 then (s 0 - s 1 + 1).val else (s 1 - s 0).val

theorem square_exists (B : Set (Fin 2 → Fin 3)) (hB : IsGameForm B) :
    ∃ s, IsNash (fun i => payoffPref (squarePayoff i)) B s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have key : ∀ S0 S1 : Finset (Fin 3), S0.Nonempty → S1.Nonempty → ∃ a ∈ S0, ∃ b ∈ S1,
      (∀ x ∈ S0, squarePayoff 0 ![x, b] ≤ squarePayoff 0 ![a, b]) ∧
      ∀ x ∈ S1, squarePayoff 1 ![a, x] ≤ squarePayoff 1 ![a, b] := by decide
  obtain ⟨a, ha, b, hb, h0, h1⟩ := key _ _ (hS 0) (hS 1)
  refine ⟨![a, b], (hm _).2 (Fin.forall_fin_two.2 ⟨ha, hb⟩), fun i t ht hd => ?_⟩
  fin_cases i
  · have e : t = ![t 0, b] := by
      funext j
      fin_cases j
      exacts [rfl, hd 1 (by decide)]
    have := h0 (t 0) ((hm t).1 ht 0)
    rw [← e] at this
    exact this
  · have e : t = ![a, t 1] := by
      funext j
      fin_cases j
      exacts [hd 0 (by decide), rfl]
    have := h1 (t 1) ((hm t).1 ht 1)
    rw [← e] at this
    exact this

/-- All Nash equilibria of the `3 × 3` game. -/
def squareChoice : ChoiceFunction (Fin 2 → Fin 3) := nashChoice _ square_exists

/-- **Theorem 10.4 needs single-valued choice**: with two players, a strongly Nash rationalizable
choice function (necessarily multi-valued) that is not Pareto rationalizable. -/
theorem theorem_10_4_single_valued_needed : ObservesAllForms squareChoice ∧
    (∃ R : Fin 2 → (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R squareChoice) ∧
    ¬ ParetoRationalizable (Fin 2) squareChoice ∧ ¬ squareChoice.SingleValued := by
  have hall := nashChoice_all square_exists
  have hN : ∃ R : Fin 2 → (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Prop, (∀ i, IsPreference (R i)) ∧
      StronglyNash R squareChoice := ⟨_, fun i => payoffPref_isPreference _, hall.2⟩
  have hP : ¬ ParetoRationalizable (Fin 2) squareChoice := by
    refine not_pareto_of_cycle (s := ![0, 0]) _ ?_
    refine TransGen.head (b := ![2, 0]) ⟨0, ?_⟩ <| TransGen.head (b := ![2, 2]) ⟨1, ?_⟩ <|
      TransGen.head (b := ![1, 2]) ⟨0, ?_⟩ <| TransGen.head (b := ![1, 1]) ⟨1, ?_⟩ <|
      TransGen.head (b := ![0, 1]) ⟨0, ?_⟩ <| TransGen.single ⟨1, ?_⟩ <;>
      unfold Deviates <;> decide
  exact ⟨hall.1, hN, hP, fun h => hP (theorem_10_4 (by simp) hall.1 h hN)⟩

/-! ### An instance of Theorems 10.4 and 10.6 -/

/-- Each player likes larger own strategies and the opponent's smaller ones: the preference of
player 0 in the zero-sum game with payoff `s_0 - s_1`. -/
def sumPref (s t : Fin 2 → Fin 3) : Prop := (t 0).val + (s 1).val ≤ (s 0).val + (t 1).val

theorem sumPref_isPreference : IsPreference sumPref :=
  ⟨fun s t => by unfold sumPref; lia, fun s t u h h' => by unfold sumPref at *; lia⟩

theorem sum_exists (B : Set (Fin 2 → Fin 3)) (hB : IsGameForm B) :
    ∃ s, IsNash (zeroSum sumPref) B s ∧ ∀ t, IsNash (zeroSum sumPref) B t → t = s := by
  obtain ⟨S, hS, hm⟩ := hB.exists_finset
  have hle : ∀ i : Fin 2, ∀ x ∈ S i, x ≤ (S i).max' (hS i) := fun i x hx => Finset.le_max' _ x hx
  have hmem : (fun i => (S i).max' (hS i)) ∈ B := (hm _).2 fun i => Finset.max'_mem _ _
  refine ⟨fun i => (S i).max' (hS i), ⟨hmem, fun i t ht hd => ?_⟩, fun t ht => ?_⟩
  · have ht' := (hm t).1 ht
    fin_cases i
    · have h1 := hd 1 (by decide)
      have h0 := hle 0 _ (ht' 0)
      change sumPref (fun i => (S i).max' (hS i)) t
      unfold sumPref
      rw [h1]
      exact Nat.add_le_add_right h0 _
    · have h0 := hd 0 (by decide)
      have h1 := hle 1 _ (ht' 1)
      change sumPref t (fun i => (S i).max' (hS i))
      unfold sumPref
      rw [h0]
      exact Nat.add_le_add_left h1 _
  · have ht' := (hm t).1 ht.1
    have h0 := ht.2 0 (Function.update t 0 ((S 0).max' (hS 0))) ((hm _).2 (Fin.forall_fin_two.2
      ⟨by simpa using Finset.max'_mem _ _, by simpa using ht' 1⟩))
      fun j hj => Function.update_of_ne hj _ _
    have h1 := ht.2 1 (Function.update t 1 ((S 1).max' (hS 1))) ((hm _).2 (Fin.forall_fin_two.2
      ⟨by simpa using ht' 0, by simpa using Finset.max'_mem _ _⟩))
      fun j hj => Function.update_of_ne hj _ _
    change sumPref _ _ at h0
    change sumPref _ _ at h1
    simp only [sumPref, Function.update_self, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
      Function.update_of_ne] at h0 h1
    funext i
    fin_cases i
    · exact le_antisymm (hle 0 _ (ht' 0)) (Fin.le_def.2 (by lia))
    · exact le_antisymm (hle 1 _ (ht' 1)) (Fin.le_def.2 (by lia))

/-- The equilibria of the zero-sum game with payoff `s_0 - s_1`. -/
def sumChoice : ChoiceFunction (Fin 2 → Fin 3) :=
  nashChoice (zeroSum sumPref) fun B hB => (sum_exists B hB).imp fun _ h => h.1

/-- An instance of all hypotheses of Theorems 10.4 and 10.6. -/
theorem theorem_10_6_instance : ObservesAllForms sumChoice ∧ sumChoice.SingleValued ∧
    PersistentExpansion sumChoice ∧ PersistentContraction sumChoice ∧ Interchangeable sumChoice ∧
    TeamRationalizable sumChoice := by
  have hall := nashChoice_all fun B hB => (sum_exists B hB).imp fun _ h => h.1
  have hs : sumChoice.SingleValued := fun B hB => by
    obtain ⟨s, hs, hu⟩ := sum_exists B hB
    exact ⟨s, Set.eq_singleton_iff_unique_mem.2 ⟨hs, hu⟩⟩
  obtain ⟨h1, h2, h3⟩ := (theorem_10_6 hall.1).1 ⟨_, sumPref_isPreference, hall.2⟩
  exact ⟨hall.1, hs, h1, h2, h3, theorem_10_4_team (by simp) hall.1 hs
    ⟨_, zeroSum_isPreference sumPref_isPreference, hall.2⟩⟩

/-- Footnote 3, p. 147: when each of two players cares about the difference of the material
payoffs, the payoffs add up to zero, and the game is a zero-sum game in the sense of the text. -/
theorem claim_10_1_footnote_3 {A : Fin 2 → Type*} (p : Fin 2 → (∀ i, A i) → ℝ) :
    (∀ s, (p 0 s - p 1 s) + (p 1 s - p 0 s) = 0) ∧
      zeroSum (fun s t => p 0 t - p 1 t ≤ p 0 s - p 1 s) =
        fun i s t => p i t - p (1 - i) t ≤ p i s - p (1 - i) s := by
  refine ⟨fun s => by ring, ?_⟩
  funext i s t
  fin_cases i
  · rfl
  · refine propext ⟨fun h => ?_, fun h => ?_⟩
    · change p 0 s - p 1 s ≤ p 0 t - p 1 t at h
      change p 1 t - p 0 t ≤ p 1 s - p 0 s
      linarith
    · change p 1 t - p 0 t ≤ p 1 s - p 0 s at h
      change p 0 s - p 1 s ≤ p 0 t - p 1 t
      linarith

end CE.Games
