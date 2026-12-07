/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMachineGames.Structure

/-!
# The structure of machine-game equilibria for arbitrary action sets (O&R §9.3, pp. 168-172)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 9, §9.3 (pp. 168-172). Lemma 168.2,
Lemma 170.1, Proposition 171.1 and claims 9.3.k, 9.3.l, 9.3.n were proved in the previous modules
for finite action sets. Here they are proved for ARBITRARY action sets `A₁, A₂`, by reduction to
the finite case. (O&R's standing assumption, §8.3 pp. 137-138, is compact action sets with
continuous preferences and payoffs in a bounded set; only the boundedness of the payoffs is used,
and only for the repeated-game part of Lemma 168.2.)

## The reduction

* Restriction (`arbRestrict`): a profile `P` of finite machines uses only the finitely many
  actions in the ranges of its output functions. For sets `S k ⊇ range fₖ` the machines are
  machines of the game with action sets `S k` (`arbB S`) and payoffs `arbU S u`.
* Extension (`arbExt`): a machine over `S` is a machine over `A` (inputs outside `S` leave the
  state unchanged), with the same number of states.
* Simulation (`arbSim`, `arb_run`, `arb_sim`): machines related by a map of states compatible with
  the initial states, the outputs and the transitions on `S` produce the same outcome path
  (through `Subtype.val`) and the same payoffs.
* An equilibrium of a machine game is undominated (`arbUndominated`: the conclusion of
  `IsMachineGame.no_better_simpler`); the restriction of an undominated profile is undominated
  (`arbUndominated_restrict`); and an undominated profile is a Nash equilibrium of the machine
  game `arbGame` (`arbGame_isMachineGame`, `arbGame_nash`), whose preferences rank first whether
  a profile dominates `P` weakly in payoff and complexity and then lexicographically. Hence the
  restricted profile is a Nash equilibrium of a machine game with FINITE action sets
  (`arb_reduce`), to which the finite theorems apply; states, complexities and (through the
  injective `Subtype.val`) actions transfer back (`arb_restrict_run`).

## Results

* `lemma_168_2_arbitrary_complexity` (`0 ≤ δ < 1`, no bound on payoffs) and
  `lemma_168_2_arbitrary` (bounded payoffs): `c(M₁*) = c(M₂*)` and the executed strategies form a
  Nash equilibrium of the δ-discounted repeated game. A deviation `τ` of player `j` is compared
  with the finite machine that copies the first `T + 1` actions of `τ`'s outcome path
  (`arbCount`); a best response over the finitely many actions involved does at least as well
  and, by the equilibrium property, no better than `Mⱼ*`; the discounted payoffs differ by at
  most `2 M δᵀ` (`arb_discPayoff_le_of_eq`), and `T → ∞`.
* `lemma_170_1_arbitrary`, `proposition_171_1_arbitrary`, `claim_9_3_k_arbitrary`,
  `claim_9_3_l_arbitrary`, `claim_9_3_n_arbitrary`.
* `arb_hyp_instance`: the hypotheses have an instance with the infinite action sets `ℝ`.
-/

namespace OR.MachineGames

open OR.StrategicGames OR.PerfectInformation OR.RepeatedGames Kreps.ChoicePreferenceUtility

variable {A : Fin 2 → Type*}

/-! ## Restricted action sets -/

/-- The action sets `S k ⊆ A k` as types. -/
abbrev arbB (S : (k : Fin 2) → Set (A k)) : Fin 2 → Type _ := fun k => S k

/-- The payoffs of the game with action sets `S k`: `u` restricted. -/
def arbU (S : (k : Fin 2) → Set (A k)) (u : Fin 2 → Profile A → ℝ) :
    Fin 2 → Profile (arbB S) → ℝ :=
  fun k b => u k (fun l => (b l).val)

/-- A machine `M` over `A` simulates the machine `N` over `S` through a map `g` of states:
`g` maps the initial state to the initial state, `M` plays the action `N` plays at the image
state, and transitions on inputs in `S` commute with `g`. -/
def arbSim (S : (k : Fin 2) → Set (A k)) {k : Fin 2} (M : FinMachine A k)
    (N : FinMachine (arbB S) k) : Prop :=
  ∃ g : Fin M.1 → Fin N.1, g M.2.init = N.2.init ∧ (∀ q, M.2.out q = (N.2.out (g q)).val) ∧
    ∀ q (x : arbB S (opp k)), g (M.2.trans q x.val) = N.2.trans (g q) x

/-- Simulation of machine pairs: the image of the states of the machines over `A` are the states
of the machines over `S`, and the outcome paths agree (through `Subtype.val`). -/
theorem arb_run {S : (k : Fin 2) → Set (A k)} {QA QB : Fin 2 → Type*}
    (MA : (k : Fin 2) → MMachine A k (QA k)) (MB : (k : Fin 2) → MMachine (arbB S) k (QB k))
    (g : (k : Fin 2) → QA k → QB k) (hi : ∀ k, g k (MA k).init = (MB k).init)
    (ho : ∀ k q, (MA k).out q = ((MB k).out (g k q)).val)
    (ht : ∀ k q (x : arbB S (opp k)), g k ((MA k).trans q x.val) = (MB k).trans (g k q) x)
    (t : ℕ) :
    (∀ k, g k (mState MA t k) = mState MB t k) ∧ ∀ k, mPath MA t k = (mPath MB t k).val := by
  have hp : ∀ t, (∀ k, g k (mState MA t k) = mState MB t k) →
      ∀ k, mPath MA t k = (mPath MB t k).val := by
    intro t ih k
    rw [(def_9_2_b MA).2.1, (def_9_2_b MB).2.1, ho, ih]
  have hs : ∀ t k, g k (mState MA t k) = mState MB t k := by
    intro t
    induction t with
    | zero => intro k; rw [(def_9_2_b MA).1, (def_9_2_b MB).1]; exact hi k
    | succ t ih =>
      intro k
      rw [(def_9_2_b MA).2.2.1, (def_9_2_b MB).2.2.1, hp t ih (opp k), ht, ih]
  exact ⟨hs t, hp t (hs t)⟩

/-- Profiles related by simulation have the same outcome paths (through `Subtype.val`) and the
same payoffs. -/
theorem arb_sim {S : (k : Fin 2) → Set (A k)} {PA : MProfile A} {PB : MProfile (arbB S)}
    (h : ∀ k, arbSim S (PA k) (PB k)) :
    (∀ t k, mPath (machinesOf PA) t k = (mPath (machinesOf PB) t k).val) ∧
      ∀ (δ : ℝ) (u : Fin 2 → Profile A → ℝ) k, mgU δ u PA k = mgU δ (arbU S u) PB k := by
  choose g hg using h
  have hr := arb_run (machinesOf PA) (machinesOf PB) g (fun k => (hg k).1)
    (fun k => (hg k).2.1) (fun k => (hg k).2.2)
  refine ⟨fun t => (hr t).2, fun δ u k => ?_⟩
  unfold mgU payoffU
  congr 1
  funext t
  unfold arbU
  congr 1
  funext l
  exact (hr t).2 l

/-- Replacing player `j`'s machines by simulating machines keeps simulation. -/
theorem arbSim_update {S : (k : Fin 2) → Set (A k)} {PA : MProfile A} {PB : MProfile (arbB S)}
    (h : ∀ k, arbSim S (PA k) (PB k)) (j : Fin 2) {X : FinMachine A j}
    {Y : FinMachine (arbB S) j} (hXY : arbSim S X Y) (k : Fin 2) :
    arbSim S (Function.update PA j X k) (Function.update PB j Y k) := by
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Function.update_self]
    exact hXY
  · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    exact h k

/-- The profile `P` as a profile of machines over sets `S k` containing the actions its machines
play: same states and transitions. -/
def arbRestrict (P : MProfile A) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) : MProfile (arbB S) :=
  fun k => ⟨(P k).1, ⟨(P k).2.init, fun q => ⟨(P k).2.out q, hS k ⟨q, rfl⟩⟩,
    fun q x => (P k).2.trans q x.val⟩⟩

/-- A profile simulates its restriction (identity on states). -/
theorem arbSim_restrict (P : MProfile A) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) (k : Fin 2) : arbSim S (P k) (arbRestrict P S hS k) :=
  ⟨id, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The restriction runs through the same states, plays the same actions (through
`Subtype.val`), has the same complexities and gives the same payoffs. -/
theorem arb_restrict_run (P : MProfile A) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) :
    (∀ t k, mState (machinesOf (arbRestrict P S hS)) t k = mState (machinesOf P) t k) ∧
    (∀ t k, mPath (machinesOf P) t k = (mPath (machinesOf (arbRestrict P S hS)) t k).val) ∧
    (∀ k, complexity (arbRestrict P S hS k) = complexity (P k)) ∧
    ∀ (δ : ℝ) (u : Fin 2 → Profile A → ℝ) k,
      mgU δ u P k = mgU δ (arbU S u) (arbRestrict P S hS) k :=
  ⟨fun t k => ((arb_run (machinesOf P) (machinesOf (arbRestrict P S hS)) (fun _ => id)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) t).1 k).symm,
    (arb_sim (arbSim_restrict P S hS)).1, fun _ => rfl, (arb_sim (arbSim_restrict P S hS)).2⟩

open Classical in
/-- A machine over `S` as a machine over `A`: same states and outputs; an input outside `S` leaves
the state unchanged. -/
noncomputable def arbExt {S : (k : Fin 2) → Set (A k)} {k : Fin 2} (N : FinMachine (arbB S) k) :
    FinMachine A k :=
  ⟨N.1, ⟨N.2.init, fun q => (N.2.out q).val,
    fun q a => if h : a ∈ S (opp k) then N.2.trans q ⟨a, h⟩ else q⟩⟩

/-- The extension of `N` simulates `N` and has the same complexity. -/
theorem arbSim_ext {S : (k : Fin 2) → Set (A k)} {k : Fin 2} (N : FinMachine (arbB S) k) :
    arbSim S (arbExt N) N ∧ complexity (arbExt N) = complexity N := by
  refine ⟨⟨id, rfl, fun _ => rfl, fun q x => ?_⟩, rfl⟩
  simp [arbExt, x.2]
  rfl

/-! ## Undominated profiles and an auxiliary machine game -/

/-- No player has a machine that is at most as complex and gives at least the same payoff, one of
the two strictly (the conclusion of `IsMachineGame.no_better_simpler`). -/
def arbUndominated (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P : MProfile A) : Prop :=
  ∀ j (N : FinMachine A j), ¬ (mgU δ u P j ≤ mgU δ u (Function.update P j N) j ∧
    complexity N ≤ complexity (P j) ∧
      (mgU δ u P j < mgU δ u (Function.update P j N) j ∨ complexity N < complexity (P j)))

/-- A Nash equilibrium of a machine game is undominated. -/
theorem arbUndominated_of_nash {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) : arbUndominated δ u P :=
  fun j N => hG.no_better_simpler hP j N

/-- The restriction of an undominated profile is undominated (a deviation over `S` extends to a
deviation over `A` with the same complexity and payoffs). -/
theorem arbUndominated_restrict {δ : ℝ} {u : Fin 2 → Profile A → ℝ} {P : MProfile A}
    (hU : arbUndominated δ u P) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) :
    arbUndominated δ (arbU S u) (arbRestrict P S hS) := by
  intro j N h
  have hs := arbSim_restrict P S hS
  have e1 := (arb_sim hs).2 δ u j
  have e2 := (arb_sim (arbSim_update hs j (arbSim_ext N).1)).2 δ u j
  refine hU j (arbExt N) ?_
  rw [e1, e2]
  exact h

/-- `Q` weakly dominates `P₀` for player `i`: `Uᵢ` at least as high and `c(Qᵢ)` at most
`c(P₀ᵢ)`. -/
def arbDom (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) (i : Fin 2) (Q : MProfile A) :
    Prop :=
  mgU δ u P0 i ≤ mgU δ u Q i ∧ complexity (Q i) ≤ complexity (P0 i)

/-- The preference of player `i` in `arbGame`: profiles that weakly dominate `P₀` are ranked above
those that do not; within each class the ranking is lexicographic. -/
def arbPref (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) (i : Fin 2)
    (Q R : MProfile A) : Prop :=
  (arbDom δ u P0 i Q ∧ ¬ arbDom δ u P0 i R) ∨
    ((arbDom δ u P0 i Q ↔ arbDom δ u P0 i R) ∧ lexMachinePref δ u i Q R)

/-- `arbPref` is a preference ordering. -/
theorem isPreference_arbPref (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A)
    (i : Fin 2) : IsPreference (arbPref δ u P0 i) where
  complete Q R := by
    have hl := (isPreference_lexMachinePref δ u i).complete Q R
    by_cases hQ : arbDom δ u P0 i Q <;> by_cases hR : arbDom δ u P0 i R
    · rcases hl with h | h
      · exact Or.inl (Or.inr ⟨iff_of_true hQ hR, h⟩)
      · exact Or.inr (Or.inr ⟨iff_of_true hR hQ, h⟩)
    · exact Or.inl (Or.inl ⟨hQ, hR⟩)
    · exact Or.inr (Or.inl ⟨hR, hQ⟩)
    · rcases hl with h | h
      · exact Or.inl (Or.inr ⟨iff_of_false hQ hR, h⟩)
      · exact Or.inr (Or.inr ⟨iff_of_false hR hQ, h⟩)
  refl Q := Or.inr ⟨Iff.rfl, (isPreference_lexMachinePref δ u i).refl Q⟩
  trans Q R W h1 h2 := by
    rcases h1 with ⟨hQ, hR⟩ | ⟨e1, l1⟩ <;> rcases h2 with ⟨hR', hW⟩ | ⟨e2, l2⟩
    · exact absurd hR' hR
    · exact Or.inl ⟨hQ, fun hW => hR (e2.2 hW)⟩
    · exact Or.inl ⟨e1.2 hR', hW⟩
    · exact Or.inr ⟨e1.trans e2, (isPreference_lexMachinePref δ u i).trans Q R W l1 l2⟩

/-- The machine game with the preferences `arbPref` (relative to the profile `P₀`). -/
def arbGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) :
    StrategicGame (Fin 2) (FinMachine A) :=
  ⟨arbPref δ u P0, isPreference_arbPref δ u P0⟩

/-- `arbGame` is a machine game (Definition 165.1): weak domination of `P₀` is monotone, and the
lexicographic part is strict whenever the printed clause applies. -/
theorem arbGame_isMachineGame (δ : ℝ) (u : Fin 2 → Profile A → ℝ) (P0 : MProfile A) :
    IsMachineGame δ u (arbGame δ u P0) := by
  intro i P P' h
  have hlex : Strict (lexMachinePref δ u i) P P' := definition_165_1_lex δ u i P P' h
  have hmono : arbDom δ u P0 i P' → arbDom δ u P0 i P := by
    rintro ⟨hU, hc⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hU.trans h1.le, h2.le.trans hc⟩
    · exact ⟨hU.trans h1.ge, h2.le.trans hc⟩
  change Strict (arbPref δ u P0 i) P P'
  by_cases hP : arbDom δ u P0 i P <;> by_cases hP' : arbDom δ u P0 i P'
  · refine ⟨Or.inr ⟨iff_of_true hP hP', hlex.1⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact h hP
    · exact hlex.2 h
  · refine ⟨Or.inl ⟨hP, hP'⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hP' h
    · exact hP' (h.2 hP)
  · exact absurd (hmono hP') hP
  · refine ⟨Or.inr ⟨iff_of_false hP hP', hlex.1⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hP' h
    · exact hlex.2 h

/-- An undominated profile `P₀` is a Nash equilibrium of `arbGame δ u P₀`. -/
theorem arbGame_nash {δ : ℝ} {u : Fin 2 → Profile A → ℝ} {P0 : MProfile A}
    (hU : arbUndominated δ u P0) : (arbGame δ u P0).IsNashEquilibrium P0 := by
  rw [definition_165_1_nash]
  intro i N hs
  change Strict (arbPref δ u P0 i) (Function.update P0 i N) P0 at hs
  have hd0 : arbDom δ u P0 i P0 := ⟨le_rfl, le_rfl⟩
  rcases hs.1 with ⟨-, h⟩ | ⟨e, hl⟩
  · exact h hd0
  · obtain ⟨hU1, hc1⟩ := e.2 hd0
    have hsl : Strict (lexMachinePref δ u i) (Function.update P0 i N) P0 :=
      ⟨hl, fun h' => hs.2 (Or.inr ⟨e.symm, h'⟩)⟩
    rw [strict_lexMachinePref_iff] at hsl
    rw [Function.update_self] at hc1
    refine hU i N ⟨hU1, hc1, ?_⟩
    rcases hsl with h | ⟨-, h'⟩
    · exact Or.inl h
    · rw [Function.update_self] at h'
      exact Or.inr h'

/-- The reduction: the restriction of a Nash equilibrium of a machine game to sets `S k`
containing the actions its machines play is a Nash equilibrium of a machine game with action
sets `S k` (finite when the `S k` are). -/
theorem arb_reduce {δ : ℝ} {u : Fin 2 → Profile A → ℝ}
    {G : StrategicGame (Fin 2) (FinMachine A)} (hG : IsMachineGame δ u G) {P : MProfile A}
    (hP : G.IsNashEquilibrium P) (S : (k : Fin 2) → Set (A k))
    (hS : ∀ k, Set.range (P k).2.out ⊆ S k) :
    IsMachineGame δ (arbU S u) (arbGame δ (arbU S u) (arbRestrict P S hS)) ∧
      (arbGame δ (arbU S u) (arbRestrict P S hS)).IsNashEquilibrium (arbRestrict P S hS) :=
  ⟨arbGame_isMachineGame _ _ _,
    arbGame_nash (arbUndominated_restrict (arbUndominated_of_nash hG hP) S hS)⟩

/-- The ranges of the output functions of a profile, finite sets containing all actions played. -/
def arbRanges (P : MProfile A) : (k : Fin 2) → Set (A k) := fun k => Set.range (P k).2.out

/-- The ranges are finite (machines have finitely many states). -/
theorem arbRanges_finite (P : MProfile A) (k : Fin 2) : Finite (arbB (arbRanges P) k) :=
  (Set.finite_range (P k).2.out).to_subtype

/-! ## Lemma 170.1 and Proposition 171.1 -/

/-- **Lemma 170.1** (O&R, p. 170), for arbitrary action sets. If `(M₁*, M₂*)` is a Nash
equilibrium of a machine game (`0 < δ < 1`) and `aᵢᵗ = aᵢˢ` then `aⱼᵗ = aⱼˢ`. -/
theorem lemma_170_1_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    (t s : ℕ) (h : mPath (machinesOf P) t i = mPath (machinesOf P) s i) :
    mPath (machinesOf P) t (opp i) = mPath (machinesOf P) s (opp i) := by
  have hfin := arbRanges_finite P
  have hS : ∀ k, Set.range (P k).2.out ⊆ arbRanges P k := fun _ => subset_rfl
  obtain ⟨hG', hP'⟩ := arb_reduce hG hP (arbRanges P) hS
  have hp := (arb_restrict_run P (arbRanges P) hS).2.1
  have e := lemma_170_1 hδ h1 hG' hP' i t s (Subtype.val_injective (by rw [← hp, ← hp]; exact h))
  rw [hp, hp, e]

/-- **Proposition 171.1** (O&R, pp. 171-172), for arbitrary action sets (with `ℓ ≥ 1` stated, as
in `proposition_171_1`). In a Nash equilibrium of a machine game (`0 < δ < 1`) there are `T`
(O&R's `t* − 1`) and `1 ≤ ℓ ≤ T` such that, for both players, the states of Lean periods
`0, …, T − 1` are distinct, `qᵢᵗ = qᵢᵗ⁻ℓ` from period `T` on, and `c(Mᵢ*) = T`. -/
theorem proposition_171_1_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    ∃ T ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ T ∧ ∀ k : Fin 2, complexity (P k) = T ∧
      (∀ t t', t < T → t' < T →
        mState (machinesOf P) t k = mState (machinesOf P) t' k → t = t') ∧
      ∀ t, T ≤ t → mState (machinesOf P) t k = mState (machinesOf P) (t - ℓ) k := by
  have hfin := arbRanges_finite P
  have hS : ∀ k, Set.range (P k).2.out ⊆ arbRanges P k := fun _ => subset_rfl
  obtain ⟨hG', hP'⟩ := arb_reduce hG hP (arbRanges P) hS
  have hst := (arb_restrict_run P (arbRanges P) hS).1
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1 hδ h1 hG' hP'
  refine ⟨T, ℓ, hℓ1, hℓ, fun k => ⟨(h k).1, fun t t' ht ht' he => ?_, fun t ht => ?_⟩⟩
  · refine (h k).2.1 t t' ht ht' ?_
    rw [hst, hst]
    exact he
  · rw [← hst, ← hst]
    exact (h k).2.2 t ht

/-- **Claim** (O&R, §9.3, p. 171), first part for arbitrary action sets, second part for two
actions per player (`0 < δ < 1`): in a Nash equilibrium of a machine game, two different outcomes
on the path differ in both players' actions; if each player has two actions, at most two
different outcomes appear on the path. -/
theorem claim_9_3_k_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    (∀ t s, mPath (machinesOf P) t ≠ mPath (machinesOf P) s →
      ∀ k, mPath (machinesOf P) t k ≠ mPath (machinesOf P) s k) ∧
    ((∀ k, Nat.card (A k) = 2) → ∀ t s r, mPath (machinesOf P) t = mPath (machinesOf P) s ∨
      mPath (machinesOf P) s = mPath (machinesOf P) r ∨
      mPath (machinesOf P) t = mPath (machinesOf P) r) := by
  refine ⟨fun t s hne k hk => hne (pd_ext k hk (lemma_170_1_arbitrary hδ h1 hG hP k t s hk)),
    fun h2 => ?_⟩
  have hfin : ∀ k, Finite (A k) := fun k => Nat.finite_of_card_ne_zero (by rw [h2 k]; norm_num)
  let _ : ∀ k, Fintype (A k) := fun k => Fintype.ofFinite _
  exact (claim_9_3_k hδ h1 hG hP).2 fun k => by rw [← Nat.card_eq_fintype_card]; exact h2 k

/-- **Claim** (O&R, §9.3, p. 171), the consequences of Proposition 171.1, for arbitrary action
sets (`0 < δ < 1`). In a Nash equilibrium of a machine game, for each player: each state of the
introductory phase is entered only once (so the states of the introductory and cycling phases
are disjoint); each state of the cycling phase appears once in each cycle; `c(Mᵢ*)` is the number
of periods before `t*`; and there is a one-to-one correspondence between the states of the two
machines matching the states in each period. -/
theorem claim_9_3_l_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    (∀ k t t', t < cycleStart P → t' ≠ t →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k) ∧
    (∀ k t t', t < cycleStart P → cycleStart P ≤ t' →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k) ∧
    (∀ k t t', cycleStart P ≤ t → t < t' → t' < t + (cycleEnd P - cycleStart P) →
      mState (machinesOf P) t k ≠ mState (machinesOf P) t' k) ∧
    (∀ k, complexity (P k) = cycleEnd P) ∧
    ∃ e : Fin (P 0).1 ≃ Fin (P 1).1, ∀ t,
      e (mState (machinesOf P) t 0) = mState (machinesOf P) t 1 := by
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1_arbitrary hδ h1 hG hP
  obtain ⟨hs, he⟩ := str_cycle_eq hℓ1 hℓ fun k => (h k).2
  have hintro : ∀ k t t', t < cycleStart P → t' ≠ t →
      mState (machinesOf P) t' k ≠ mState (machinesOf P) t k := fun k t t' ht =>
    str_intro_once (fun t => mState (machinesOf P) t k) hℓ1 (h k).2.1 (h k).2.2 t t'
      (by omega)
  refine ⟨hintro, fun k t t' ht ht' => hintro k t t' ht (by omega), fun k t t' ht htt' ht' =>
    str_cycle_once (fun t => mState (machinesOf P) t k) hℓ1 hℓ (h k).2.1 (h k).2.2 t t'
      (by omega) htt' (by omega), fun k => by rw [he]; exact (h k).1, ?_⟩
  have hbij : ∀ k : Fin 2, Function.Bijective fun x : Fin T => mState (machinesOf P) x k := by
    intro k
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => Fin.ext ((h k).2.1 x y x.2 y.2 hxy), ?_⟩
    simp only [Fintype.card_fin]
    exact ((h k).1).symm
  refine ⟨(Equiv.ofBijective _ (hbij 0)).symm.trans (Equiv.ofBijective _ (hbij 1)),
    fun t => ?_⟩
  obtain ⟨s, hsT, e0, e1⟩ := str_reduce2 (fun t => mState (machinesOf P) t 0)
    (fun t => mState (machinesOf P) t 1) hℓ1 hℓ (h 0).2.2 (h 1).2.2 t
  simp only [Equiv.trans_apply]
  rw [e0, e1]
  have : (Equiv.ofBijective _ (hbij 0)).symm (mState (machinesOf P) s 0) = ⟨s, hsT⟩ :=
    (Equiv.ofBijective _ (hbij 0)).symm_apply_eq.2 rfl
  rw [this]
  rfl

/-- **Claim** (O&R, §9.3, p. 172), for arbitrary action sets (`0 < δ < 1`). If the pair of
machines is a Nash equilibrium of the machine game after every history, then there is no
introductory phase: `t₀` is the first period and the state pairs cycle from the start. -/
theorem claim_9_3_n_arbitrary {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hPh : IsNashAfterEveryHistory G P) :
    cycleStart P = 0 ∧ ∀ t, mState (machinesOf P) (t + cycleEnd P) = mState (machinesOf P) t := by
  have hP : G.IsNashEquilibrium P := hPh []
  obtain ⟨T, ℓ, hℓ1, hℓ, h⟩ := proposition_171_1_arbitrary hδ h1 hG hP
  obtain ⟨hs, he⟩ := str_cycle_eq hℓ1 hℓ fun k => (h k).2
  have h0 : T - ℓ = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := lemma_168_1 hG (hPh (seqPrefix (mPath (machinesOf P)) T)) 0
      (mState (machinesOf P) 0 0)
    rw [mState_restartAt] at ht
    exact str_intro_once (fun t => mState (machinesOf P) t 0) hℓ1 (h 0).2.1 (h 0).2.2 0 (T + t)
      (by omega) (by omega) ht
  refine ⟨by rw [hs, h0], fun t => funext fun k => ?_⟩
  rw [he, (h k).2.2 (t + T) (by omega), show t + T - ℓ = t + (T - ℓ) by omega, h0, Nat.add_zero]

/-! ## Lemma 168.2 -/

/-- **Lemma 168.2** (O&R, pp. 168-169), first part, for arbitrary action sets (`0 ≤ δ < 1`, no
bound on payoffs): in a Nash equilibrium of a machine game `c(M₁*) = c(M₂*)`. -/
theorem lemma_168_2_arbitrary_complexity {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    {u : Fin 2 → Profile A → ℝ} {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    complexity (P 0) = complexity (P 1) := by
  have hfin := arbRanges_finite P
  have hS : ∀ k, Set.range (P k).2.out ⊆ arbRanges P k := fun _ => subset_rfl
  obtain ⟨hG', hP'⟩ := arb_reduce hG hP (arbRanges P) hS
  exact (lemma_168_2 h0 h1 hG' hP').1

/-- Discounted payoffs of two streams bounded by `M` that agree in the first `T` periods differ
by at most `2 M δᵀ`. -/
theorem arb_discPayoff_le_of_eq {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {M : ℝ} (T : ℕ) :
    ∀ {v w : ℕ → ℝ}, (∀ t, |v t| ≤ M) → (∀ t, |w t| ≤ M) → (∀ t < T, v t = w t) →
      discPayoff δ v ≤ discPayoff δ w + 2 * M * δ ^ T := by
  induction T with
  | zero =>
    intro v w hv hw _
    have e1 : discPayoff δ v ≤ discPayoff δ (fun _ => M) :=
      discPayoff_mono h0 h1 ⟨M, hv⟩ (boundedStream_const M) fun t => (le_abs_self _).trans (hv t)
    have e2 : discPayoff δ (fun _ => -M) ≤ discPayoff δ w :=
      discPayoff_mono h0 h1 (boundedStream_const _) ⟨M, hw⟩ fun t => neg_le_of_abs_le (hw t)
    rw [discPayoff_const h0 h1] at e1 e2
    rw [pow_zero]
    linarith
  | succ T ih =>
    intro v w hv hw hvw
    have e := ih (v := fun t => v (t + 1)) (w := fun t => w (t + 1)) (fun t => hv (t + 1))
      (fun t => hw (t + 1)) fun t ht => hvw (t + 1) (by omega)
    rw [discPayoff_head h0 h1 ⟨M, hv⟩, discPayoff_head h0 h1 ⟨M, hw⟩, hvw 0 (by omega), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left e h0]

/-- A change of player `i`'s strategy that agrees with it at the histories of the outcome path of
the first `T + 1` periods does not change the outcomes of these periods. -/
theorem arb_outcome_update_of_le (s : RProfile A) (i : Fin 2) (f : RStrategy A i) (T : ℕ)
    (hf : ∀ t ≤ T, f (seqPrefix (outcome s) t) = s i (seqPrefix (outcome s) t)) :
    ∀ t ≤ T, outcome (Function.update s i f) t = outcome s t := by
  have hp : ∀ t ≤ T, play (Function.update s i f) (seqPrefix (outcome s) t) = outcome s t := by
    intro t ht
    have e : outcome s t = play s (seqPrefix (outcome s) t) := by
      change play s (histFrom s [] t) = _
      rw [histFrom_eq, List.nil_append]
      rfl
    rw [e]
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [play, Function.update_self]
      exact hf t ht
    · simp only [play, Function.update_of_ne hk]
  have hh : ∀ t ≤ T, histFrom (Function.update s i f) [] t = seqPrefix (outcome s) t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hq : pathFrom (Function.update s i f) [] t = outcome s t := by
        unfold pathFrom
        rw [ih (by omega), hp t (by omega)]
      rw [histFrom_succ', ih (by omega), seqPrefix_succ, hq]
  intro t ht
  change play _ (histFrom _ [] t) = _
  rw [hh t ht, hp t ht]

/-- The machine with states `0, …, T` that ignores its input, moves from `q` to `min (q + 1) T`
and plays `f q`: it plays `f 0, f 1, …, f T, f T, …`. -/
def arbCount {I O : Type*} (T : ℕ) (f : Fin (T + 1) → O) : Machine (Fin (T + 1)) I O :=
  ⟨0, f, fun q _ => ⟨min (q.val + 1) T, by omega⟩⟩

/-- After a history of length `n` the counting machine is in state `min n T`. -/
theorem arbCount_state {I O : Type*} (T : ℕ) (f : Fin (T + 1) → O) (l : List I) :
    ((arbCount T f).state l).val = min l.length T := by
  have key : ∀ (l : List I) (q : Fin (T + 1)),
      (l.foldl (arbCount T f).trans q).val = min (q.val + l.length) T := by
    intro l
    induction l with
    | nil =>
      intro q
      have := q.isLt
      simp only [List.foldl_nil, List.length_nil]
      omega
    | cons x l ih =>
      intro q
      rw [List.foldl_cons, ih]
      simp only [arbCount, List.length_cons]
      omega
  rw [Machine.state, key]
  simp [arbCount]

/-- After a history of length `n` the counting machine plays `f (min n T)`. -/
theorem arbCount_act {I O : Type*} (T : ℕ) (f : Fin (T + 1) → O) (l : List I) :
    (arbCount T f).act l = f ⟨min l.length T, by omega⟩ := by
  change f ((arbCount T f).state l) = _
  congr 1
  exact Fin.ext (arbCount_state T f l)

/-- The key estimate of Lemma 168.2 for arbitrary action sets: a deviation `τ` of player `j`
from a Nash equilibrium of a machine game (with `c(Mᵢ*) = c(Mⱼ*)`) gains at most `2 M δᵀ`.
The machine copying the first `T + 1` actions of `τ`'s path uses finitely many actions; over them
a best response with `c(Mᵢ*)` states does at least as well, and its extension to `A` does no
better than `Mⱼ*`. -/
theorem arb_dev_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ} {M : ℝ}
    (hu : ∀ k a, |u k a| ≤ M) {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) (i : Fin 2)
    (hci : complexity (P i) = complexity (P (opp i))) (τ : RStrategy A (opp i)) (T : ℕ) :
    discValue δ u (Function.update (mStrategies (machinesOf P)) (opp i) τ) (opp i) ≤
      mgU δ u P (opp i) + 2 * M * δ ^ T := by
  set s := mStrategies (machinesOf P) with hs
  set o := outcome (Function.update s (opp i) τ) with ho
  let S : (k : Fin 2) → Set (A k) := fun k =>
    Set.range (P k).2.out ∪ Set.range (fun t : Fin (T + 1) => o t k)
  have hS : ∀ k, Set.range (P k).2.out ⊆ S k := fun _ => Set.subset_union_left
  have hfin : ∀ k, Finite (arbB S k) := fun k =>
    ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have hsim := arbSim_restrict P S hS
  let NA : FinMachine A (opp i) := ⟨T + 1, arbCount T fun q => o q (opp i)⟩
  let NB : FinMachine (arbB S) (opp i) :=
    ⟨T + 1, arbCount T fun q => ⟨o q (opp i), Set.mem_union_right _ ⟨q, rfl⟩⟩⟩
  have hN : arbSim S NA NB := ⟨id, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨N, hNc, hbr⟩ :=
    exists_brFinMachine (A := arbB S) h0 h1 (arbU S u) (arbRestrict P S hS) i
  have hf : ∀ t ≤ T, (fun h : RHist A => NA.2.act (h.map fun a => a (opp (opp i))))
      (seqPrefix o t) = Function.update s (opp i) τ (opp i) (seqPrefix o t) := by
    intro t ht
    have e : o t = play (Function.update s (opp i) τ) (seqPrefix o t) := by
      change play _ (histFrom _ [] t) = _
      rw [histFrom_eq, List.nil_append]
      rfl
    change (arbCount T fun q => o q (opp i)).act _ = _
    rw [arbCount_act]
    change o (min ((seqPrefix o t).map fun a => a (opp (opp i))).length T) (opp i) =
      play (Function.update s (opp i) τ) (seqPrefix o t) (opp i)
    rw [← e, List.length_map, length_seqPrefix, Nat.min_eq_left ht]
  have hpath : ∀ t ≤ T, mPath (machinesOf (Function.update P (opp i) NA)) t = o t := by
    intro t ht
    have e := arb_outcome_update_of_le (Function.update s (opp i) τ) (opp i)
      (fun h : RHist A => NA.2.act (h.map fun a => a (opp (opp i)))) T hf t ht
    rw [Function.update_idem] at e
    rw [mPath_eq_outcome, mStrategies_update]
    exact e
  have hstep1 : discValue δ u (Function.update s (opp i) τ) (opp i) ≤
      mgU δ u (Function.update P (opp i) NA) (opp i) + 2 * M * δ ^ T := by
    rw [discValue_eq_discPayoff]
    change discPayoff δ (fun t => u (opp i) (o t)) ≤ discPayoff δ
      (fun t => u (opp i) (mPath (machinesOf (Function.update P (opp i) NA)) t)) + _
    exact arb_discPayoff_le_of_eq h0 h1 T (fun t => hu _ _) (fun t => hu _ _)
      fun t ht => congrArg (u (opp i)) (hpath t ht.le).symm
  have h3 : mgU δ (arbU S u) (Function.update (arbRestrict P S hS) (opp i) NB) (opp i) ≤
      mgU δ (arbU S u) (Function.update (arbRestrict P S hS) (opp i) N) (opp i) := by
    rw [mgU_update]
    exact hbr _
  have h5 : mgU δ u (Function.update P (opp i) (arbExt N)) (opp i) ≤ mgU δ u P (opp i) := by
    refine not_lt.1 fun hlt => hG.no_better_simpler hP (opp i) (arbExt N) ⟨hlt.le, ?_, Or.inl hlt⟩
    rw [(arbSim_ext N).2, hNc]
    exact hci.le
  rw [(arb_sim (arbSim_update hsim (opp i) hN)).2 δ u (opp i)] at hstep1
  rw [(arb_sim (arbSim_update hsim (opp i) (arbSim_ext N).1)).2 δ u (opp i)] at h5
  linarith

/-- **Lemma 168.2** (O&R, pp. 168-169), for arbitrary action sets with bounded payoffs (O&R's
standing assumption, §8.3, pp. 137-138). If `(M₁*, M₂*)` is a Nash equilibrium of a machine game
(`0 ≤ δ < 1`) then `c(M₁*) = c(M₂*)`, and the pair of strategies of the repeated game executed by
`(M₁*, M₂*)` is a Nash equilibrium of the δ-discounted repeated game. -/
theorem lemma_168_2_arbitrary {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {u : Fin 2 → Profile A → ℝ}
    {M : ℝ} (hu : ∀ k a, |u k a| ≤ M) {G : StrategicGame (Fin 2) (FinMachine A)}
    (hG : IsMachineGame δ u G) {P : MProfile A} (hP : G.IsNashEquilibrium P) :
    complexity (P 0) = complexity (P 1) ∧ IsNE (discPrefers δ) u (mStrategies (machinesOf P)) := by
  have hc := lemma_168_2_arbitrary_complexity h0 h1 hG hP
  refine ⟨hc, ?_⟩
  rw [isNE_disc_iff_discValue hu h0 h1]
  intro k τ
  obtain ⟨i, rfl⟩ : ∃ i, k = opp i := ⟨opp k, (opp_opp k).symm⟩
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hci : complexity (P i) = complexity (P (opp i)) := by
    rcases h01 i with rfl | rfl
    · rw [opp_zero]
      exact hc
    · rw [opp_one]
      exact hc.symm
  have hlim : Filter.Tendsto (fun T : ℕ => mgU δ u P (opp i) + 2 * M * δ ^ T) Filter.atTop
      (nhds (mgU δ u P (opp i))) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (2 * M)).const_add
      (mgU δ u P (opp i))
    simpa using this
  rw [← mgU_eq_discValue]
  exact ge_of_tendsto' hlim fun T => arb_dev_le h0 h1 hu hG hP i hci τ T

/-! ## An instance with infinite action sets -/

/-- Zero payoffs in the game with action sets `ℝ`. -/
def arbZeroU : Fin 2 → Profile (fun _ : Fin 2 => ℝ) → ℝ := fun _ _ => 0

/-- Both players use a one-state machine that always plays `0`. -/
def arbConstP : MProfile (fun _ : Fin 2 => ℝ) := fun _ => ⟨1, ⟨0, fun _ => 0, fun _ _ => 0⟩⟩

/-- The hypotheses of the theorems of this module have an instance with infinite action sets: in
the lexicographic machine game with action sets `ℝ` and zero (bounded) payoffs, the pair of
one-state machines playing `0` is a Nash equilibrium (every `δ`). -/
theorem arb_hyp_instance (δ : ℝ) : Infinite ℝ ∧ (∀ k a, |arbZeroU k a| ≤ 0) ∧
    IsMachineGame δ arbZeroU (lexGame δ arbZeroU) ∧
      (lexGame δ arbZeroU).IsNashEquilibrium arbConstP := by
  have hU : ∀ Q k, mgU δ arbZeroU Q k = 0 := fun Q k => by
    simp [mgU, payoffU, discPayoff, arbZeroU]
  refine ⟨inferInstance, fun _ _ => by simp [arbZeroU], definition_165_1_lex δ arbZeroU, ?_⟩
  rw [lexGame_isNE_iff]
  intro i N
  refine ⟨by rw [hU, hU], fun _ => (def_9_2_c N N.2).2.1⟩

end OR.MachineGames
