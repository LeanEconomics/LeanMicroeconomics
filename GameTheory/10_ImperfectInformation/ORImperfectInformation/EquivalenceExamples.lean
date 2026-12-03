/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.Equivalence

/-!
# Equivalence of extensive games: one-player games and examples (O&R §11.2, pp. 204-209)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.2, continued.

## Exercise 208.1

* (a) For one-player games, inflation-deflation and coalescing of moves are the relations
  `OneInflation` and `OneCoalescing` (the principles with `N = Unit`). Without chance moves the
  separation condition of inflation-deflation is automatic: every refinement of an information
  set that contains no history together with a subhistory is an inflation-deflation
  (`exercise_208_1_a`).
* (b) `exercise_208_1_b`: every finite one-player game without chance moves in which no
  information set contains a history and a subhistory is equivalent, by a finite sequence of
  inflations-deflations and coalescings of moves, to a game with (at most) one nonterminal
  history, the empty history; hence it has the same reduced strategic form
  (`exercise_208_1_b_sameReducedForm`). The proof splits the information sets into singletons
  (`splitInfo`) and then coalesces the moves at the root one at a time (`rootCoalForm`), by
  induction on the number of histories.

## The examples of §11.2

* `claim_11_2_a`: Figure 204.1, the left-hand game coalesced at the root is the right-hand game
  (three actions `o¹, o², o³`); same reduced strategic form.
* `claim_11_2_c`: `Γ₁` (Figure 205.1, `gam1Form`) from `Γ₂` (Figure 205.2, `gam2Form`) by
  inflation-deflation.
* `claim_11_2_e`: `Γ₁` from `Γ₃` (Figure 206.1, `gam3Form`) by removing a superfluous move.
* `claim_11_2_g`: `Γ₄` (Figure 207.1, `gam4Form`) from `Γ₁` by coalescing of moves.
* `claim_11_2_i`: `Γ₅` (Figure 208.1, `gam5Form`) from `Γ₁` by interchange of moves.

Each example checks every condition of the principle on the explicit lists of histories and
information sets of the figures, and concludes the equality of the reduced strategic forms from
`claim_11_2_j`-`claim_11_2_m`. Actions are numbered: in `Γ₁` `ℓ = 0`, `r = 1`, `ℓ' = 2`, `r' = 3`,
and player 1's actions `A`, `B` after `ℓ` are named `2`, `3` (so that `Γ₂` can merge the
information sets); players 1, 2 are `0`, `1`; the letters `o¹, …, o⁶` are `0, …, 5`.
-/

namespace OR.ImperfectInformation

universe u

open Kreps.ChoicePreferenceUtility OR.StrategicGames OR.PerfectInformation Function

variable {N A O : Type*}

/-- No chance moves. -/
def NoChance (F : ImperfectGameForm N A) : Prop := ∀ h, ¬ F.base.IsChanceHistory h

/-- Perfect information: every information set is a singleton. -/
def PerfectInfo (F : ImperfectGameForm N A) : Prop := ∀ i h, MovesAt F.base i h → F.info h = {h}

/-! ### Exercise 208.1(a) -/

/-- **Exercise 208.1(a)** (O&R, p. 208). Inflation-deflation for one-player games: `Γ'` differs
from `Γ` only in that an information set `I` of `Γ` is a union of information sets of `Γ'`, any
two histories in different members having initial segments in one information set of `Γ'` at
which the player's actions differ. -/
abbrev OneInflation (F F' : ImperfectGameForm Unit A) (I : Set (List A)) : Prop :=
  IsInflation F F' () I

/-- **Exercise 208.1(a)** (O&R, p. 208). Coalescing of moves for one-player games: `I` is an
information set, `a ∈ A(I)` and `{(h, a) : h ∈ I}` is an information set; `Γ'` replaces the two
moves `a`, `b` by the single move `ab` (`Sum.inr b`). -/
abbrev OneCoalescing (F : ImperfectGameForm Unit A) (F' : ImperfectGameForm Unit (A ⊕ A))
    (lab : List A → O) (lab' : List (A ⊕ A) → O) (I : Set (List A)) (a : A) : Prop :=
  IsCoalescing F F' lab lab' () I a

/-- Two lists neither of which is an initial segment of the other fork: they agree up to some
point and then take different actions. -/
theorem exists_fork : ∀ {h h' : List A}, ¬ h <+: h' → ¬ h' <+: h →
    ∃ p c c', p ++ [c] <+: h ∧ p ++ [c'] <+: h' ∧ c ≠ c'
  | [], _, h1, _ => absurd (List.nil_prefix) h1
  | _ :: _, [], _, h2 => absurd (List.nil_prefix) h2
  | x :: r, y :: r', h1, h2 => by
    by_cases hxy : x = y
    · subst hxy
      have h1' : ¬ r <+: r' := fun h => h1 (List.prefix_cons_inj x |>.mpr h)
      have h2' : ¬ r' <+: r := fun h => h2 (List.prefix_cons_inj x |>.mpr h)
      obtain ⟨p, c, c', hp, hp', hne⟩ := exists_fork h1' h2'
      exact ⟨x :: p, c, c', (List.prefix_cons_inj x).mpr hp, (List.prefix_cons_inj x).mpr hp',
        hne⟩
    · exact ⟨[], x, y, by simp, by simp, hxy⟩

/-- **Exercise 208.1(a)** (O&R, p. 208). In a one-player game without chance moves, the
separation condition of inflation-deflation holds automatically: if `Γ'` differs from `Γ` only
in that an information set `I` (containing no history together with a subhistory) is a union of
information sets of `Γ'`, then `Γ'` is obtained from `Γ` by inflation-deflation. (Two
different histories of `I` fork after a common initial segment `p`, a history of the player at
which they take different actions.) -/
theorem exercise_208_1_a {F F' : ImperfectGameForm Unit A} {I : Set (List A)}
    (hnc : NoChance F) (hI : I ∈ F.infoSets ())
    (hns : ∀ h ∈ I, ∀ t, t ≠ [] → h ++ t ∉ I) (hb : F'.base = F.base)
    (heq : ∀ h, MovesAt F.base () h → h ∉ I → F'.info h = F.info h)
    (hsub : ∀ h ∈ I, F'.info h ⊆ I) : OneInflation F F' I := by
  refine ⟨hb, hI, fun j h hm hh => ?_, hsub, fun h hh h' hh' hn => ?_⟩
  · exact heq h hm hh
  have hmov : ∀ {g}, MovesAt F'.base () g ↔ MovesAt F.base () g := by rw [hb]
  have hne : h ≠ h' := by
    rintro rfl
    exact hn (F'.mem_info () h (hmov.mpr (F.movesAt_of_mem hI hh)))
  have h1 : ¬ h <+: h' := by
    rintro ⟨t, rfl⟩
    exact hns h hh t (by rintro rfl; simp at hne) hh'
  have h2 : ¬ h' <+: h := by
    rintro ⟨t, rfl⟩
    exact hns h' hh' t (by rintro rfl; simp at hne) hh
  obtain ⟨p, c, c', hp, hp', hcc⟩ := exists_fork h1 h2
  have hpH : p ++ [c] ∈ F.base.form.H :=
    F.base.form.mem_of_prefix_mem hp (F.movesAt_of_mem hI hh).mem
  have hmp : MovesAt F.base () p := by
    have hn : F.base.form.IsNonterminal p := ⟨F.base.form.mem_of_append_mem p _ hpH, c, hpH⟩
    refine ⟨hn, ?_⟩
    cases hpl : F.base.form.player p with
    | none => exact absurd ⟨hn, hpl⟩ (hnc p)
    | some u => rfl
  exact ⟨p, c, p, c', hp, hp', hmp, F'.mem_info () p (hmov.mpr hmp), hcc⟩

/-- **Exercise 208.1(a)** (O&R, p. 208): coalescing of moves for one-player games is the general
principle with a single player. -/
theorem exercise_208_1_a_coalescing (F : ImperfectGameForm Unit A)
    (F' : ImperfectGameForm Unit (A ⊕ A)) (lab : List A → O) (lab' : List (A ⊕ A) → O)
    (I : Set (List A)) (a : A) :
    OneCoalescing F F' lab lab' I a ↔ IsCoalescing F F' lab lab' () I a :=
  Iff.rfl

/-! ### Splitting an information set into singletons -/

open Classical in
/-- The game form in which the information set `I` of `F` is split into singletons. -/
noncomputable def splitInfo (F : ImperfectGameForm N A) {i : N} (I : Set (List A))
    (hI : I ∈ F.infoSets i) : ImperfectGameForm N A where
  base := F.base
  info g := if g ∈ I then {g} else F.info g
  mem_info j h hm := by
    by_cases hh : h ∈ I
    · simp [hh]
    · simp only [hh, ↓reduceIte]
      exact F.mem_info j h hm
  info_movesAt j h hm h' hh' := by
    by_cases hh : h ∈ I
    · simp only [hh, ↓reduceIte, Set.mem_singleton_iff] at hh'
      rw [hh']
      exact hm
    · simp only [hh, ↓reduceIte] at hh'
      exact F.info_movesAt j h hm h' hh'
  info_eq j h hm h' hh' := by
    by_cases hh : h ∈ I
    · simp only [hh, ↓reduceIte, Set.mem_singleton_iff] at hh'
      rw [hh']
    · simp only [hh, ↓reduceIte] at hh' ⊢
      have hh'I : h' ∉ I := fun h'I => hh (by
        rw [← F.info_eq_of_mem hI h'I, F.info_eq j h hm h' hh']
        exact F.mem_info j h hm)
      simp only [hh'I, ↓reduceIte]
      exact F.info_eq j h hm h' hh'
  info_actions j h hm h' hh' a := by
    by_cases hh : h ∈ I
    · simp only [hh, ↓reduceIte, Set.mem_singleton_iff] at hh'
      rw [hh']
    · simp only [hh, ↓reduceIte] at hh'
      exact F.info_actions j h hm h' hh' a

theorem splitInfo_info_of_mem (F : ImperfectGameForm N A) {i : N} {I : Set (List A)}
    (hI : I ∈ F.infoSets i) {g : List A} (hg : g ∈ I) : (splitInfo F I hI).info g = {g} := by
  simp [splitInfo, hg]

theorem splitInfo_info_of_not (F : ImperfectGameForm N A) {i : N} {I : Set (List A)}
    (hI : I ∈ F.infoSets i) {g : List A} (hg : g ∉ I) :
    (splitInfo F I hI).info g = F.info g := by
  simp [splitInfo, hg]

/-- The histories whose information set is not a singleton. -/
def nonSingletons (F : ImperfectGameForm N A) : Set (List A) :=
  {g | ∃ i, MovesAt F.base i g ∧ F.info g ≠ {g}}

/-- One step of inflation-deflation or of coalescing of moves. -/
def InflCoalStep (X Y : LabeledForm.{u} N O) : Prop :=
  (∃ (A : Type u) (F F' : ImperfectGameForm N A) (lab : List A → O)
    (hF : F.base.form.H.Finite) (hF' : F'.base.form.H.Finite) (i : N) (I : Set (List A)),
    IsInflation F F' i I ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A, F', lab, hF'⟩) ∨
  (∃ (A : Type u) (F : ImperfectGameForm N A) (F' : ImperfectGameForm N (A ⊕ A))
    (lab : List A → O) (lab' : List (A ⊕ A) → O) (hF : F.base.form.H.Finite)
    (hF' : F'.base.form.H.Finite) (i : N) (I : Set (List A)) (a : A),
    IsCoalescing F F' lab lab' i I a ∧ X = ⟨A, F, lab, hF⟩ ∧ Y = ⟨A ⊕ A, F', lab', hF'⟩)

/-- Equivalence by inflation-deflation and coalescing of moves only. -/
def EquivalentIC (X Y : LabeledForm.{u} N O) : Prop := Relation.EqvGen InflCoalStep X Y

theorem EquivalentIC.equivalent {X Y : LabeledForm.{u} N O} (h : EquivalentIC X Y) :
    Equivalent X Y :=
  Relation.EqvGen.mono (r := InflCoalStep) (p := PrincipleStep)
    (fun _ _ (h : InflCoalStep _ _) => h.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h))) X Y h

/-- Splitting the information sets of a one-player game without chance moves (no information
set containing a history and a subhistory) into singletons, by inflations-deflations. -/
theorem deflate_exists {A : Type u} : ∀ n, ∀ (F : ImperfectGameForm Unit A) (lab : List A → O)
    (hF : F.base.form.H.Finite), NoChance F → NoSubhistoryInfo F →
    (nonSingletons F).ncard = n → ∃ (F' : ImperfectGameForm Unit A)
      (hF' : F'.base.form.H.Finite), F'.base = F.base ∧ PerfectInfo F' ∧
        EquivalentIC (⟨A, F, lab, hF⟩ : LabeledForm.{u} Unit O) ⟨A, F', lab, hF'⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F lab hF hnc hns hn
    by_cases hps : PerfectInfo F
    · exact ⟨F, hF, rfl, hps, Relation.EqvGen.refl _⟩
    · have hex : ∃ g, MovesAt F.base () g ∧ F.info g ≠ {g} := by
        by_contra hno
        apply hps
        intro i g hm
        by_contra hne
        exact hno ⟨g, hm, hne⟩
      obtain ⟨g0, hm0, hne0⟩ := hex
      set I := F.info g0 with hIdef
      have hI : I ∈ F.infoSets () := F.info_mem_infoSets hm0
      set F1 := splitInfo F I hI with hF1
      have hns1 : NoSubhistoryInfo F1 := by
        intro i h t ht hm hmem
        by_cases hh : h ∈ I
        · rw [splitInfo_info_of_mem F hI hh] at hmem
          have := congrArg List.length hmem
          simp only [List.length_append] at this
          exact ht (List.eq_nil_of_length_eq_zero (by omega))
        · rw [splitInfo_info_of_not F hI hh] at hmem
          exact hns i h t ht hm hmem
      have hinf : IsInflation F F1 () I := by
        refine exercise_208_1_a hnc hI (fun h hh t ht hht => ?_) rfl (fun h _ hh => ?_)
          (fun h hh => ?_)
        · have hmh := F.movesAt_of_mem hI hh
          rw [← F.info_eq_of_mem hI hh] at hht
          exact hns () h t ht hmh hht
        · exact splitInfo_info_of_not F hI hh
        · rw [splitInfo_info_of_mem F hI hh]
          exact Set.singleton_subset_iff.mpr hh
      have hsub : nonSingletons F1 ⊆ nonSingletons F \ {g0} := by
        rintro g ⟨i, hm, hne⟩
        have hgI : g ∉ I := fun hg => hne (splitInfo_info_of_mem F hI hg)
        rw [splitInfo_info_of_not F hI hgI] at hne
        refine ⟨⟨i, hm, hne⟩, fun e => hgI ?_⟩
        rw [Set.mem_singleton_iff.mp e]
        exact F.mem_info () g0 hm0
      have hfinNS : (nonSingletons F).Finite := hF.subset fun g ⟨_, hm, _⟩ => hm.mem
      have hlt : (nonSingletons F1).ncard < n := by
        rw [← hn]
        calc (nonSingletons F1).ncard ≤ (nonSingletons F \ {g0}).ncard :=
              Set.ncard_le_ncard hsub (hfinNS.subset Set.sdiff_subset)
          _ < (nonSingletons F).ncard :=
              Set.ncard_sdiff_singleton_lt_of_mem ⟨(), hm0, hne0⟩ hfinNS
      obtain ⟨F', hF', hb, hpi, heq⟩ := ih _ hlt F1 lab hF hnc hns1 rfl
      refine ⟨F', hF', hb, hpi, Relation.EqvGen.trans _ _ _ ?_ heq⟩
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨A, F, F1, lab, hF, hF, (), I, hinf, rfl, rfl⟩)

/-! ### Coalescing the moves at the root of a one-player game with perfect information -/

theorem coalExp_append (a : A) (g g' : List (A ⊕ A)) :
    coalExp a (g ++ g') = coalExp a g ++ coalExp a g' := by
  simp [coalExp]

theorem coalExp_eq_nil {a : A} {g : List (A ⊕ A)} : coalExp a g = [] ↔ g = [] := by
  constructor
  · intro h
    cases g with
    | nil => rfl
    | cons x r => cases x <;> simp [coalExp, coalDec] at h
  · rintro rfl
    rfl

theorem CoalWF.of_append {I : Set (List A)} {a : A} {g g' : List (A ⊕ A)}
    (hw : CoalWF I a (g ++ g')) : CoalWF I a g :=
  fun p x hp => hw p x (hp.trans (List.prefix_append _ _))

theorem CoalWF.head_ne {a c : A} {r : List (A ⊕ A)} (hw : CoalWF {[]} a (Sum.inl c :: r)) :
    c ≠ a := by
  intro e
  exact (hw [] (Sum.inl c) (by simp)).1 rfl (by rw [e])

theorem CoalWF.tail_inl {a : A} {x : A ⊕ A} {r : List (A ⊕ A)} (hw : CoalWF {[]} a (x :: r)) :
    ∀ y ∈ r, ∃ c, y = Sum.inl c := by
  intro y hy
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
  rcases y with c | b
  · exact ⟨c, rfl⟩
  · have := (hw (x :: s) (Sum.inr b) (by simp)).2 b rfl
    rw [Set.mem_singleton_iff, coalExp_eq_nil] at this
    simp at this

theorem eq_map_inl_coalExp (a : A) :
    ∀ {r : List (A ⊕ A)}, (∀ y ∈ r, ∃ c, y = Sum.inl c) → r = (coalExp a r).map Sum.inl
  | [], _ => rfl
  | y :: r, h => by
    obtain ⟨c, rfl⟩ := h y (by simp)
    have := eq_map_inl_coalExp a (r := r) fun y hy => h y (by simp [hy])
    change Sum.inl c :: r = (c :: coalExp a r).map Sum.inl
    rw [List.map_cons, ← this]

/-- On well-formed histories the corresponding history of `Γ` determines the history. -/
theorem coalExp_injective_root {a : A} {g g' : List (A ⊕ A)} (hw : CoalWF {[]} a g)
    (hw' : CoalWF {[]} a g') (e : coalExp a g = coalExp a g') : g = g' := by
  cases g with
  | nil => exact (coalExp_eq_nil.mp e.symm).symm
  | cons x r =>
    cases g' with
    | nil => exact absurd (coalExp_eq_nil.mp e) (by simp)
    | cons x' r' =>
      have hr := eq_map_inl_coalExp a hw.tail_inl
      have hr' := eq_map_inl_coalExp a hw'.tail_inl
      have e' : coalDec a x ++ coalExp a r = coalDec a x' ++ coalExp a r' := by
        simpa [coalExp] using e
      rcases x with c | b <;> rcases x' with c' | b'
      · simp only [coalDec_inl, List.singleton_append, List.cons.injEq] at e'
        rw [hr, hr', e'.1, e'.2]
      · simp only [coalDec_inl, coalDec_inr, List.cons_append, List.cons.injEq] at e'
        exact absurd e'.1 hw.head_ne
      · simp only [coalDec_inl, coalDec_inr, List.cons_append, List.cons.injEq] at e'
        exact absurd e'.1.symm hw'.head_ne
      · simp only [coalDec_inr, List.cons_append, List.cons.injEq, List.nil_append] at e'
        rw [hr, hr', e'.2.1, e'.2.2]

/-- The game form with perfect information obtained by coalescing the move `a` at the root with
the move that follows it. -/
def rootCoalBase (B : ChanceGameForm Unit A) (a : A) : ChanceGameForm Unit (A ⊕ A) where
  form :=
    { H := {g | coalExp a g ∈ B.form.H ∧ CoalWF {[]} a g}
      nil_mem := ⟨B.form.nil_mem, fun p x hp => absurd (List.prefix_nil.mp hp) (by simp)⟩
      mem_of_append_mem := fun g g' hg =>
        ⟨B.form.mem_of_append_mem _ _ (by rw [← coalExp_append]; exact hg.1), hg.2.of_append⟩
      player := fun _ => some () }
  chance _ hc := (Option.some_ne_none () hc.2).elim
  chance_mem _ hc := (Option.some_ne_none () hc.2).elim

/-- The coalesced game form (perfect information). -/
def rootCoalForm (F : ImperfectGameForm Unit A) (a : A) : ImperfectGameForm Unit (A ⊕ A) :=
  ofChance (rootCoalBase F.base a)

theorem player_eq_some {F : ImperfectGameForm Unit A} (hnc : NoChance F) {h : List A}
    (hn : F.base.form.IsNonterminal h) : F.base.form.player h = some () := by
  cases hp : F.base.form.player h with
  | none => exact absurd ⟨hn, hp⟩ (hnc h)
  | some u => rfl

theorem movesAt_of_nonterminal {F : ImperfectGameForm Unit A} (hnc : NoChance F) {h : List A}
    (hn : F.base.form.IsNonterminal h) : MovesAt F.base () h :=
  ⟨hn, player_eq_some hnc hn⟩

theorem rootCoal_nonterminal {F : ImperfectGameForm Unit A} {a : A} {g : List (A ⊕ A)}
    (hn : (rootCoalForm F a).base.form.IsNonterminal g) :
    F.base.form.IsNonterminal (coalExp a g) := by
  obtain ⟨hg, x, hx⟩ := hn
  have h1 : coalExp a g ++ coalDec a x ∈ F.base.form.H := by
    have := hx.1
    rwa [coalExp_concat] at this
  refine ⟨hg.1, ?_⟩
  rcases x with c | b
  · exact ⟨c, h1⟩
  · exact ⟨a, F.base.form.mem_of_append_mem _ [b] (by simpa using h1)⟩

/-- Coalescing at the root is a case of the principle of coalescing of moves. -/
theorem rootCoal_isCoalescing {F : ImperfectGameForm Unit A} (lab : List A → O)
    (hnc : NoChance F) (hpi : PerfectInfo F) {a : A} (ha : F.base.form.IsNonterminal [a]) :
    IsCoalescing F (rootCoalForm F a) lab (fun g => lab (coalExp a g)) () {[]} a := by
  have hnil : F.base.form.IsNonterminal [] := ⟨F.base.form.nil_mem, a, ha.1⟩
  have hm0 := movesAt_of_nonterminal hnc hnil
  refine ⟨⟨[], hm0, hpi () [] hm0⟩, fun h hh => ?_, ?_, fun g => Iff.rfl, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => ?_, fun g _ => rfl⟩
  · rw [Set.mem_singleton_iff.mp hh]
    exact ha.1
  · rw [Set.image_singleton]
    have hma := movesAt_of_nonterminal hnc ha
    exact ⟨[a], hma, by simpa using hpi () [a] hma⟩
  · exact (player_eq_some hnc (rootCoal_nonterminal hn)).symm
  · have hmg := movesAt_of_nonterminal hnc (rootCoal_nonterminal hm.1)
    change g' ∈ ({g} : Set _) ↔ _
    rw [hpi () _ hmg, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨hm, rfl⟩
    · rintro ⟨hm', e⟩
      exact coalExp_injective_root hm'.mem.2 hm.mem.2 e
  · exact (Option.some_ne_none () hc'.2).elim

theorem rootCoal_finite {F : ImperfectGameForm Unit A} (hF : F.base.form.H.Finite) (a : A) :
    (rootCoalForm F a).base.form.H.Finite := by
  refine Set.Finite.of_finite_image (f := coalExp a) (hF.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.1
  · intro g hg g' hg' e
    exact coalExp_injective_root hg.2 hg'.2 e

theorem rootCoal_ncard_lt {F : ImperfectGameForm Unit A} (hF : F.base.form.H.Finite) {a : A}
    (ha : F.base.form.IsNonterminal [a]) :
    (rootCoalForm F a).base.form.H.ncard < F.base.form.H.ncard := by
  calc (rootCoalForm F a).base.form.H.ncard ≤ (F.base.form.H \ {[a]}).ncard := by
        refine Set.ncard_le_ncard_of_injOn (coalExp a) (fun g hg => ⟨hg.1, ?_⟩)
          (fun g hg g' hg' e => coalExp_injective_root hg.2 hg'.2 e) (hF.subset Set.sdiff_subset)
        intro e
        have e' : coalExp a g = [a] := e
        obtain ⟨hgH, hw⟩ := hg
        cases g with
        | nil => simp at e'
        | cons x r =>
          rcases x with c | b
          · simp only [coalExp, List.flatMap_cons, coalDec_inl, List.singleton_append,
              List.cons.injEq] at e'
            exact hw.head_ne e'.1
          · simp [coalExp, coalDec] at e'
    _ < F.base.form.H.ncard := Set.ncard_sdiff_singleton_lt_of_mem ha.1 hF

/-- A nonterminal history `(c, r)` makes `(c)` nonterminal. -/
theorem nonterminal_head {B : ChanceGameForm N A} {c : A} {r : List A}
    (hn : B.form.IsNonterminal (c :: r)) : B.form.IsNonterminal [c] := by
  obtain ⟨hH, d, hd⟩ := hn
  obtain ⟨e, t, he⟩ : ∃ e t, r ++ [d] = e :: t := List.exists_cons_of_ne_nil (by simp)
  have h2 : [c] ++ [e] ++ t ∈ B.form.H := by
    have : c :: r ++ [d] = [c] ++ [e] ++ t := by simp [he]
    rw [← this]
    exact hd
  exact ⟨B.form.mem_of_append_mem _ [e] (B.form.mem_of_append_mem _ t h2), e,
    B.form.mem_of_append_mem _ t h2⟩

/-- Coalescing the moves at the root of a one-player game with perfect information and no
chance moves, until the root is the only nonterminal history. -/
theorem coalesce_exists : ∀ n, ∀ (A : Type u) (F : ImperfectGameForm Unit A) (lab : List A → O)
    (hF : F.base.form.H.Finite), NoChance F → PerfectInfo F → F.base.form.H.ncard = n →
    ∃ Y : LabeledForm.{u} Unit O, EquivalentIC (⟨A, F, lab, hF⟩ : LabeledForm.{u} Unit O) Y ∧
      ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A F lab hF hnc hpi hn
    by_cases hex : ∃ a, F.base.form.IsNonterminal [a]
    · obtain ⟨a, ha⟩ := hex
      have hlt := rootCoal_ncard_lt hF ha
      rw [hn] at hlt
      have hnc' : NoChance (rootCoalForm F a) := fun h hc => Option.some_ne_none () hc.2
      have hpi' : PerfectInfo (rootCoalForm F a) := fun _ _ _ => rfl
      obtain ⟨Y, hY, hY'⟩ := ih _ hlt (A ⊕ A) (rootCoalForm F a) (fun g => lab (coalExp a g))
        (rootCoal_finite hF a) hnc' hpi' rfl
      refine ⟨Y, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_)) hY, hY'⟩
      exact ⟨A, F, rootCoalForm F a, lab, fun g => lab (coalExp a g), hF,
        rootCoal_finite hF a, (), {[]}, a, rootCoal_isCoalescing lab hnc hpi ha, rfl, rfl⟩
    · refine ⟨⟨A, F, lab, hF⟩, Relation.EqvGen.refl _, fun g hg => ?_⟩
      cases g with
      | nil => rfl
      | cons c r => exact absurd ⟨c, nonterminal_head hg⟩ hex

/-- **Exercise 208.1(b)** (O&R, pp. 208-209). Every finite one-player game without chance moves
in which no information set contains a history and a subhistory (imperfect recall allowed) is
equivalent, by a finite sequence of inflations-deflations and coalescings of moves, to a
decision problem whose only nonterminal history (if any) is the empty history. -/
theorem exercise_208_1_b (X : LabeledForm.{u} Unit O) (hnc : NoChance X.form)
    (hns : NoSubhistoryInfo X.form) :
    ∃ Y : LabeledForm.{u} Unit O, EquivalentIC X Y ∧
      ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  obtain ⟨A, F, lab, hF⟩ := X
  obtain ⟨F', hF', hb, hpi, h1⟩ := deflate_exists _ F lab hF hnc hns rfl
  have hnc' : NoChance F' := fun h hc => hnc h (by rw [← hb]; exact hc)
  obtain ⟨Y, h2, hY⟩ := coalesce_exists _ A F' lab hF' hnc' hpi rfl
  exact ⟨Y, Relation.EqvGen.trans _ _ _ h1 h2, hY⟩

/-- **Exercise 208.1(b)** (O&R, pp. 208-209): the game and the decision problem have the same
reduced strategic form. -/
theorem exercise_208_1_b_sameReducedForm (X : LabeledForm.{u} Unit O) (hnc : NoChance X.form)
    (hns : NoSubhistoryInfo X.form) :
    ∃ Y : LabeledForm.{u} Unit O, Equivalent X Y ∧ SameReducedForm X Y ∧
      ∀ g, Y.form.base.form.IsNonterminal g → g = [] := by
  obtain ⟨Y, h, hY⟩ := exercise_208_1_b X hnc hns
  exact ⟨Y, h.equivalent, h.equivalent.sameReducedForm, hY⟩

/-! ### The games `Γ₁` and `Γ₂` of Figures 205.1 and 205.2 -/

/-- The histories of `Γ₁` (Figure 205.1): actions `ℓ = 0`, `r = 1`, `ℓ' = 2`, `r' = 3`; after
`ℓ` player 1 chooses `A = 2` or `B = 3` (named like `ℓ'`, `r'` so that `Γ₂` can merge the
information sets). -/
def gam1Hist : List (List (Fin 4)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 0], [1, 1], [1, 0, 2], [1, 0, 3], [1, 1, 2], [1, 1, 3]]

/-- The player function of `Γ₁` (player 1 is `0`, player 2 is `1`). -/
def gam1Player : List (Fin 4) → Fin 2
  | [1] => 1
  | _ => 0

/-- The histories and player function of `Γ₁`. -/
noncomputable abbrev gam1Base : ChanceGameForm (Fin 2) (Fin 4) :=
  ofListNoChance gam1Hist (by decide) (by decide) gam1Player

/-- The information sets of `Γ₁`: `{∅}`, `{ℓ}`, `{r}`, `{(r, ℓ), (r, r)}`. -/
def gam1Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0]]
  | [1] => [[1]]
  | [1, 0] => [[1, 0], [1, 1]]
  | [1, 1] => [[1, 0], [1, 1]]
  | _ => []

/-- **Figure 205.1** (O&R, p. 205): the game form `Γ₁`. -/
noncomputable abbrev gam1Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam1Base gam1Hist (fun h => some (gam1Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam1Info (by decide)

/-- The letters `o¹, …, o⁶` (as `0, …, 5`) of the terminal histories of `Γ₁`. -/
def gam1Lab : List (Fin 4) → Fin 6
  | [0, 2] => 0
  | [0, 3] => 1
  | [1, 0, 2] => 2
  | [1, 0, 3] => 3
  | [1, 1, 2] => 4
  | [1, 1, 3] => 5
  | _ => 0

/-- The information sets of `Γ₂`: player 1's second information set is
`{ℓ, (r, ℓ), (r, r)}`. -/
def gam2Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0], [1, 0], [1, 1]]
  | [1] => [[1]]
  | [1, 0] => [[0], [1, 0], [1, 1]]
  | [1, 1] => [[0], [1, 0], [1, 1]]
  | _ => []

/-- **Figure 205.2** (O&R, p. 205): the game form `Γ₂`. -/
noncomputable abbrev gam2Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam1Base gam1Hist (fun h => some (gam1Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam2Info (by decide)

theorem gam1_movesAt_iff {j : Fin 2} {h : List (Fin 4)} :
    MovesAt gam1Base j h ↔ h ∈ [[], [0], [1], [1, 0], [1, 1]] ∧ gam1Player h = j := by
  rw [movesAt_iff_list (L := gam1Hist) (P := fun h => some (gam1Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, e⟩, ha, hp⟩
    subst e
    have key : ∀ h ∈ gam1Hist, ∀ j : Fin 2, (∃ a, ∃ y ∈ gam1Hist, h ++ [a] = y) →
        some (gam1Player h) = some j → h ∈ [[], [0], [1], [1, 0], [1, 1]] ∧ gam1Player h = j := by
      decide
    exact key _ hy j ha hp
  · rintro ⟨hh, rfl⟩
    revert hh
    revert h
    decide

theorem gam1_finite : gam1Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam1Hist (by decide) (by decide) _)

/-- The labelled game `Γ₁`. -/
noncomputable abbrev gam1 : LabeledForm (Fin 2) (Fin 6) := ⟨Fin 4, gam1Form, gam1Lab, gam1_finite⟩

/-- The labelled game `Γ₂`. -/
noncomputable abbrev gam2 : LabeledForm (Fin 2) (Fin 6) := ⟨Fin 4, gam2Form, gam1Lab, gam1_finite⟩

/-- Player 1's information set `{ℓ, (r, ℓ), (r, r)}` of `Γ₂`. -/
def gam2I : Set (List (Fin 4)) := {g | g ∈ [[0], [1, 0], [1, 1]]}

/-- **Claim** (O&R, §11.2, pp. 205-206). `Γ₁` is obtained from `Γ₂` by inflation-deflation
(`Γ = Γ₂`, `Γ' = Γ₁`, `i = 1`), so the two games have the same reduced strategic form. -/
theorem claim_11_2_c : IsInflation gam2Form gam1Form 0 gam2I ∧ SameReducedForm gam2 gam1 := by
  have hinf : IsInflation gam2Form gam1Form 0 gam2I := by
    refine ⟨rfl, ⟨[0], gam1_movesAt_iff.mpr (by decide), ?_⟩, fun j h hm hh => ?_,
      fun h hh => ?_, fun h hh h' hh' hn => ?_⟩
    · ext x
      simp [mem_info_ofLists, gam2Info, gam2I]
    · obtain ⟨hl, -⟩ := gam1_movesAt_iff.mp hm
      have key : ∀ y ∈ [[], [0], [1], [1, 0], [1, 1]], y ∉ [[0], [1, 0], [1, 1]] →
          gam1Info y = gam2Info y := by decide
      ext x
      simp only [mem_info_ofLists, key h hl hh]
    · have key : ∀ y ∈ [[0], [1, 0], [1, 1]], ∀ x ∈ gam1Info y,
          x ∈ ([[0], [1, 0], [1, 1]] : List (List (Fin 4))) := by decide
      intro x hx
      exact key h hh x (mem_info_ofLists.mp hx)
    · have h1 : h ∈ ([[0], [1, 0], [1, 1]] : List (List (Fin 4))) := hh
      have h2 : h' ∈ ([[0], [1, 0], [1, 1]] : List (List (Fin 4))) := hh'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      have hn' : h' ∉ gam1Info h := fun hx => hn (mem_info_ofLists.mpr hx)
      have hm0 : MovesAt gam1Base 0 [] := gam1_movesAt_iff.mpr (by decide)
      have hnil : ([] : List (Fin 4)) ∈ gam1Form.info [] := mem_info_ofLists.mpr (by decide)
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first
        | exact absurd (by decide) hn'
        | exact ⟨[], 0, [], 1, by decide, by decide, hm0, hnil, by decide⟩
        | exact ⟨[], 1, [], 0, by decide, by decide, hm0, hnil, by decide⟩
  exact ⟨hinf, claim_11_2_j hinf gam1Lab gam1_finite gam1_finite⟩

/-! ### Coalescing at the root: decidable descriptions -/

/-- A history of a game coalesced at the root is well formed iff it does not start with the old
action `a` and every action after the first is an old one. -/
theorem coalWF_root_iff {a : A} {g : List (A ⊕ A)} :
    CoalWF {[]} a g ↔ (∀ c, g.head? = some (Sum.inl c) → c ≠ a) ∧
      ∀ y ∈ g.tail, y.isLeft = true := by
  constructor
  · intro hw
    cases g with
    | nil => simp
    | cons x r =>
      refine ⟨fun c hc => ?_, fun y hy => ?_⟩
      · simp only [List.head?_cons, Option.some.injEq] at hc
        subst hc
        exact hw.head_ne
      · obtain ⟨c, rfl⟩ := hw.tail_inl y hy
        rfl
  · rintro ⟨h1, h2⟩ p x hp
    by_cases hp0 : p = []
    · subst hp0
      refine ⟨fun _ e => ?_, fun _ _ => rfl⟩
      subst e
      obtain ⟨t, rfl⟩ := hp
      exact h1 a (by simp) rfl
    · have hne : coalExp a p ∉ ({[]} : Set (List A)) := by
        rw [Set.mem_singleton_iff, coalExp_eq_nil]
        exact hp0
      refine ⟨fun h => absurd h hne, fun b e => ?_⟩
      subst e
      obtain ⟨t, rfl⟩ := hp
      obtain ⟨p0, p', rfl⟩ := List.exists_cons_of_ne_nil hp0
      have := h2 (Sum.inr b) (by simp)
      simp at this

/-- Decoding a history of `Γ` into the coalesced game (at the root, with the move `a`). -/
def rootDec [DecidableEq A] (a : A) : List A → List (A ⊕ A)
  | [] => []
  | c :: t => if c = a then
      (match t with
        | b :: t' => Sum.inr b :: t'.map Sum.inl
        | [] => [Sum.inl a])
    else Sum.inl c :: t.map Sum.inl

theorem rootDec_coalExp [DecidableEq A] {a : A} {g : List (A ⊕ A)} (hw : CoalWF {[]} a g) :
    rootDec a (coalExp a g) = g := by
  cases g with
  | nil => rfl
  | cons x r =>
    have hr := eq_map_inl_coalExp a hw.tail_inl
    rcases x with c | b
    · have hc := hw.head_ne
      change rootDec a (c :: coalExp a r) = _
      simp only [rootDec, hc, ↓reduceIte]
      rw [← hr]
    · change rootDec a (a :: b :: coalExp a r) = _
      simp only [rootDec, ↓reduceIte]
      rw [← hr]

/-- The histories of a game coalesced at the root, from finite lists. -/
theorem mem_iff_rootDec [DecidableEq A] {a : A} {L : List (List A)} {L' : List (List (A ⊕ A))}
    (h1 : ∀ y ∈ L', coalExp a y ∈ L ∧ (∀ c, y.head? = some (Sum.inl c) → c ≠ a) ∧
      ∀ z ∈ y.tail, z.isLeft = true)
    (h2 : ∀ y ∈ L, ((∀ c, (rootDec a y).head? = some (Sum.inl c) → c ≠ a) ∧
      ∀ z ∈ (rootDec a y).tail, z.isLeft = true) → coalExp a (rootDec a y) = y →
        rootDec a y ∈ L') (g : List (A ⊕ A)) :
    g ∈ L' ↔ coalExp a g ∈ L ∧ CoalWF {[]} a g := by
  constructor
  · intro hg
    obtain ⟨hL, hw⟩ := h1 g hg
    exact ⟨hL, coalWF_root_iff.mpr hw⟩
  · rintro ⟨hL, hw⟩
    have e := rootDec_coalExp hw
    have := h2 _ hL (by rw [e]; exact coalWF_root_iff.mp hw) (by rw [e])
    rwa [e] at this

/-! ### Figure 204.1 -/

/-- The histories of the left-hand game of Figure 204.1: `0` leads to a second decision
(`0 ↦ o¹`, `1 ↦ o²`), `1` ends the game (`o³`). -/
def fig204Hist : List (List (Fin 2)) := [[], [0], [1], [0, 0], [0, 1]]

/-- **Figure 204.1, left** (O&R, p. 204): a one-player game with perfect information. -/
noncomputable abbrev fig204Left : ImperfectGameForm Unit (Fin 2) :=
  ofChance (ofListNoChance fig204Hist (by decide) (by decide) fun _ => ())

/-- The letters of the left-hand game of Figure 204.1. -/
def fig204Lab : List (Fin 2) → Fin 3
  | [0, 0] => 0
  | [0, 1] => 1
  | _ => 2

theorem fig204_finite : fig204Left.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite fig204Hist (by decide) (by decide) _)

theorem fig204_noChance : NoChance fig204Left := fun _ hc => Option.some_ne_none () hc.2

/-- **Claim** (O&R, §11.2, p. 204). The two games of Figure 204.1 model the same situation:
coalescing the two moves of the left-hand game (`Γ = left`, `h = ∅`, `a = 0`) gives the
right-hand game, whose histories are `∅` and the three actions `o¹ = 0·0`, `o² = 0·1`, `o³ = 1`
(so `∅` is its only nonterminal history), and the two games have the same reduced strategic
form. -/
theorem claim_11_2_a :
    IsCoalescing fig204Left (rootCoalForm fig204Left 0) fig204Lab
      (fun g => fig204Lab (coalExp 0 g)) () {[]} 0 ∧
    (∀ g, g ∈ (rootCoalForm fig204Left 0).base.form.H ↔
      g ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2)))) ∧
    (∀ g, (rootCoalForm fig204Left 0).base.form.IsNonterminal g → g = []) ∧
    SameReducedForm (⟨Fin 2, fig204Left, fig204Lab, fig204_finite⟩ : LabeledForm Unit (Fin 3))
      ⟨Fin 2 ⊕ Fin 2, rootCoalForm fig204Left 0, fun g => fig204Lab (coalExp 0 g),
        rootCoal_finite fig204_finite 0⟩ := by
  have ha : fig204Left.base.form.IsNonterminal [0] :=
    ⟨⟨[0], by decide, rfl⟩, 0, ⟨[0, 0], by decide, rfl⟩⟩
  have hc := rootCoal_isCoalescing fig204Lab fig204_noChance (fun _ _ _ => rfl) ha
  have hH : ∀ g, g ∈ (rootCoalForm fig204Left 0).base.form.H ↔
      g ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2))) := by
    intro g
    let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
    rw [mem_iff_rootDec (a := (0 : Fin 2)) (L := fig204Hist) (by decide) (by decide) g]
    exact ⟨fun ⟨⟨y, hy, e⟩, h2⟩ => ⟨e ▸ hy, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨_, h1, rfl⟩, h2⟩⟩
  refine ⟨hc, hH, fun g hg => ?_, claim_11_2_l hc fig204_finite _⟩
  obtain ⟨hg, x, hx⟩ := hg
  rw [hH] at hg hx
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  have key : ∀ g ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2))),
      ∀ x : Fin 2 ⊕ Fin 2,
        g ++ [x] ∈ ([[], [Sum.inr 0], [Sum.inr 1], [Sum.inl 1]] : List (List (Fin 2 ⊕ Fin 2))) →
          g = [] := by decide
  exact key g hg x hx

/-! ### `Γ₄` (Figure 207.1): coalescing of moves -/

theorem movesAt_ofListNoChance [Inhabited A] {L : List (List A)} {hnil : ∃ y ∈ L, [] = y}
    {hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y} {P : List A → N} {j : N} {h : List A} :
    MovesAt (ofListNoChance L hnil hL P) j h ↔
      (∃ y ∈ L, h = y) ∧ (∃ a, ∃ y ∈ L, h ++ [a] = y) ∧ some (P h) = some j :=
  movesAt_iff_list (fun _ => Iff.rfl) (fun _ => rfl)

theorem not_isChance_ofListNoChance [Inhabited A] {L : List (List A)} {hnil : ∃ y ∈ L, [] = y}
    {hL : ∀ x ∈ L, ∀ p ∈ x.inits, ∃ y ∈ L, p = y} {P : List A → N} (h : List A) :
    ¬ (ofListNoChance L hnil hL P).IsChanceHistory h :=
  fun hc => Option.some_ne_none _ hc.2

/-- The histories of `Γ₄` (Figure 207.1): `ℓA = Sum.inr 2`, `ℓB = Sum.inr 3`, and the old actions
`r`, `ℓ`, `ℓ'`, `r'` as `Sum.inl`. -/
def gam4Hist : List (List (Fin 4 ⊕ Fin 4)) :=
  [[], [.inr 2], [.inr 3], [.inl 1], [.inl 1, .inl 0], [.inl 1, .inl 1],
    [.inl 1, .inl 0, .inl 2], [.inl 1, .inl 0, .inl 3], [.inl 1, .inl 1, .inl 2],
    [.inl 1, .inl 1, .inl 3]]

/-- The player function of `Γ₄`. -/
def gam4Player : List (Fin 4 ⊕ Fin 4) → Fin 2
  | [.inl 1] => 1
  | _ => 0

/-- The histories and player function of `Γ₄`. -/
noncomputable abbrev gam4Base : ChanceGameForm (Fin 2) (Fin 4 ⊕ Fin 4) :=
  ofListNoChance gam4Hist (by decide) (by decide) gam4Player

/-- The information sets of `Γ₄`. -/
def gam4Info : List (Fin 4 ⊕ Fin 4) → List (List (Fin 4 ⊕ Fin 4))
  | [] => [[]]
  | [.inl 1] => [[.inl 1]]
  | [.inl 1, .inl 0] => [[.inl 1, .inl 0], [.inl 1, .inl 1]]
  | [.inl 1, .inl 1] => [[.inl 1, .inl 0], [.inl 1, .inl 1]]
  | _ => []

/-- **Figure 207.1** (O&R, p. 207): the game form `Γ₄`. -/
noncomputable abbrev gam4Form : ImperfectGameForm (Fin 2) (Fin 4 ⊕ Fin 4) :=
  ofLists gam4Base gam4Hist (fun h => some (gam4Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam4Info (by let _ : BEq (Fin 4 ⊕ Fin 4) := instBEqOfDecidableEq; decide)

/-- The letters of `Γ₄` (Figure 207.1). -/
def gam4Lab : List (Fin 4 ⊕ Fin 4) → Fin 6
  | [.inr 2] => 0
  | [.inr 3] => 1
  | [.inl 1, .inl 0, .inl 2] => 2
  | [.inl 1, .inl 0, .inl 3] => 3
  | [.inl 1, .inl 1, .inl 2] => 4
  | [.inl 1, .inl 1, .inl 3] => 5
  | _ => 0

theorem gam4_finite : gam4Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam4Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.2, pp. 207-208). `Γ₄` is obtained from `Γ₁` by coalescing of moves
(`Γ = Γ₁`, `Γ' = Γ₄`, `h = ∅`, `i = 1`, `a = ℓ`), so the two games have the same reduced
strategic form. -/
theorem claim_11_2_g : IsCoalescing gam1Form gam4Form gam1Lab gam4Lab 0 {[]} 0 ∧
    SameReducedForm gam1 ⟨Fin 4 ⊕ Fin 4, gam4Form, gam4Lab, gam4_finite⟩ := by
  let _ : BEq (Fin 4 ⊕ Fin 4) := instBEqOfDecidableEq
  have hm0 : MovesAt gam1Base 0 [] := gam1_movesAt_iff.mpr (by decide)
  have hmA : MovesAt gam1Base 0 [0] := gam1_movesAt_iff.mpr (by decide)
  have hc : IsCoalescing gam1Form gam4Form gam1Lab gam4Lab 0 {[]} 0 := by
    refine ⟨⟨[], hm0, ?_⟩, fun h hh => ?_, ?_, fun g => ?_, fun g hn => ?_,
      fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
      fun g hg => ?_⟩
    · ext x
      simp [mem_info_ofLists, gam1Info]
    · rw [Set.mem_singleton_iff.mp hh]
      exact ⟨[0], by decide, rfl⟩
    · rw [Set.image_singleton]
      refine ⟨[0], hmA, ?_⟩
      ext x
      simp [mem_info_ofLists, gam1Info]
    · change (∃ y ∈ gam4Hist, g = y) ↔ (∃ y ∈ gam1Hist, coalExp 0 g = y) ∧ _
      simp only [exists_eq_right']
      exact mem_iff_rootDec (by decide) (by decide) g
    · obtain ⟨⟨y, hy, e⟩, -⟩ := hn
      have key : ∀ y ∈ gam4Hist, some (gam4Player y) = some (gam1Player (coalExp 0 y)) := by
        decide
      rw [e]
      exact key y hy
    · have hmv : ∀ j g', MovesAt gam4Form.base j g' ↔ (∃ y ∈ gam4Hist, g' = y) ∧
          (∃ a, ∃ y ∈ gam4Hist, g' ++ [a] = y) ∧ some (gam4Player g') = some j :=
        fun _ _ => movesAt_ofListNoChance
      obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv j g).mp hm
      rw [e] at ha hp ⊢
      rw [mem_info_ofLists, hmv, mem_info_ofLists]
      constructor
      · intro hg'
        have k1 : ∀ y ∈ gam4Hist, ∀ g' ∈ gam4Info y,
            (∃ z ∈ gam4Hist, g' = z) ∧ (∃ a, ∃ z ∈ gam4Hist, g' ++ [a] = z) := by decide
        have k2 : ∀ y ∈ gam4Hist, ∀ g' ∈ gam4Info y, gam4Player g' = gam4Player y := by decide
        have k3 : ∀ y ∈ gam4Hist, ∀ g' ∈ gam4Info y, coalExp 0 g' ∈ gam1Info (coalExp 0 y) := by
          decide
        exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
          k3 y hy g' hg'⟩
      · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
        rw [e'] at ha' hp' hin ⊢
        have key : ∀ y ∈ gam4Hist, ∀ z ∈ gam4Hist, (∃ a, ∃ w ∈ gam4Hist, y ++ [a] = w) →
            (∃ a, ∃ w ∈ gam4Hist, z ++ [a] = w) → gam4Player z = gam4Player y →
            coalExp 0 z ∈ gam1Info (coalExp 0 y) → z ∈ gam4Info y := by
          decide
        exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
    · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
      have key : ∀ y ∈ gam4Hist, (∀ a, ¬ ∃ z ∈ gam4Hist, y ++ [a] = z) →
          gam4Lab y = gam1Lab (coalExp 0 y) := by
        decide
      rw [e] at hy' ⊢
      exact key y hy hy'
  exact ⟨hc, claim_11_2_l hc gam1_finite gam4_finite⟩

/-! ### `Γ₃` (Figure 206.1): addition of a superfluous move -/

/-- The continuations of `q` in the list `L`. -/
def contsIn [DecidableEq A] (q : List A) (L : List (List A)) : List (List A) :=
  L.filterMap fun y => if q <+: y then some (y.drop q.length) else none

theorem mem_contsIn [DecidableEq A] {q t : List A} {L : List (List A)} :
    t ∈ contsIn q L ↔ q ++ t ∈ L := by
  simp only [contsIn, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨y, hy, hq, rfl⟩
    rwa [List.prefix_iff_eq_append.mp hq]
  · intro h
    exact ⟨_, h, List.prefix_append q t, by simp⟩

/-- The inverse of `superIns`. -/
def superDel [DecidableEq A] (h : List A) (a : A) (k : List A) : List A :=
  if h ++ [a] <+: k then h ++ k.drop (h.length + 1) else k

theorem superDel_superIns [DecidableEq A] (h : List A) (a : A) (g : List A) :
    superDel h a (superIns h a g) = g := by
  by_cases hg : h <+: g
  · obtain ⟨t, rfl⟩ := hg
    rw [superIns_append]
    simp [superDel]
  · rw [superIns_of_not hg]
    have : ¬ h ++ [a] <+: g := fun h' => hg ((List.prefix_append h [a]).trans h')
    simp [superDel, this]

/-- Membership in the histories of a game given by a list, through a map with a left inverse. -/
theorem mem_iff_of_leftInv {X Y : Type*} {L : List (List X)} {L' : List (List Y)}
    (φ : List Y → List X) (ψ : List X → List Y) (hψ : ∀ g, ψ (φ g) = g)
    (h1 : ∀ y ∈ L', φ y ∈ L) (h2 : ∀ y ∈ L, φ (ψ y) = y → ψ y ∈ L') (g : List Y) :
    g ∈ L' ↔ φ g ∈ L := by
  refine ⟨h1 g, fun hg => ?_⟩
  have := h2 _ hg (by rw [hψ])
  rwa [hψ] at this

/-- The histories of `Γ₃` (Figure 206.1). -/
def gam3Hist : List (List (Fin 4)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1], [0, 0, 2], [0, 0, 3], [0, 1, 2], [0, 1, 3],
    [1, 0, 2], [1, 0, 3], [1, 1, 2], [1, 1, 3]]

/-- The player function of `Γ₃`: player 2 moves after `ℓ` and after `r`. -/
def gam3Player : List (Fin 4) → Fin 2
  | [0] => 1
  | [1] => 1
  | _ => 0

/-- The histories and player function of `Γ₃`. -/
noncomputable abbrev gam3Base : ChanceGameForm (Fin 2) (Fin 4) :=
  ofListNoChance gam3Hist (by decide) (by decide) gam3Player

/-- The information sets of `Γ₃`: player 2 is not informed of player 1's first move. -/
def gam3Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0], [1]]
  | [1] => [[0], [1]]
  | [0, 0] => [[0, 0], [0, 1]]
  | [0, 1] => [[0, 0], [0, 1]]
  | [1, 0] => [[1, 0], [1, 1]]
  | [1, 1] => [[1, 0], [1, 1]]
  | _ => []

/-- **Figure 206.1** (O&R, p. 206): the game form `Γ₃`. -/
noncomputable abbrev gam3Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam3Base gam3Hist (fun h => some (gam3Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam3Info (by decide)

/-- The letters of `Γ₃` (Figure 206.1): after `ℓ` the move of player 2 does not matter. -/
def gam3Lab : List (Fin 4) → Fin 6
  | [0, _, 2] => 0
  | [0, _, 3] => 1
  | [1, 0, 2] => 2
  | [1, 0, 3] => 3
  | [1, 1, 2] => 4
  | [1, 1, 3] => 5
  | _ => 0

theorem gam3_finite : gam3Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam3Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.2, pp. 206-207). `Γ₁` is obtained from `Γ₃` by removing the superfluous
move of player 2 after `ℓ` (`Γ = Γ₃`, `Γ' = Γ₁`, `i = 2`, `h = ℓ`, `a = ℓ`), so the two games
have the same reduced strategic form. -/
theorem claim_11_2_e : IsSuperfluous gam3Form gam1Form gam3Lab gam1Lab 1 [0] 0 ∧
    SameReducedForm ⟨Fin 4, gam3Form, gam3Lab, gam3_finite⟩ gam1 := by
  have hmv3 : ∀ j g, MovesAt gam3Form.base j g ↔ (∃ y ∈ gam3Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam3Hist, g ++ [a] = y) ∧ some (gam3Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmv1 : ∀ j g, MovesAt gam1Form.base j g ↔ (∃ y ∈ gam1Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam1Hist, g ++ [a] = y) ∧ some (gam1Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hH3 : ∀ g, g ∈ gam3Form.base.form.H ↔ g ∈ gam3Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hH1 : ∀ g, g ∈ gam1Form.base.form.H ↔ g ∈ gam1Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hc0 : ∀ t : List (Fin 4), [0] ++ (0 : Fin 4) :: t = [0, 0] ++ t := fun _ => rfl
  have hcb : ∀ (b : Fin 4) (t : List (Fin 4)), [0] ++ b :: t = [0, b] ++ t := fun _ _ => rfl
  have hs : IsSuperfluous gam3Form gam1Form gam3Lab gam1Lab 1 [0] 0 := by
    refine ⟨(hmv3 1 [0]).mpr (by decide), (hH3 _).mpr (by decide), fun b t hb => ?_,
      fun b t hb ht => ?_, fun b t j hb hm => ?_,
      fun b t hb hc => (not_isChance_ofListNoChance _ hc).elim, fun g => ?_, fun g hn => ?_,
      fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
      fun g hg => ?_⟩
    · rw [hH3, hH3, hc0, hcb, ← mem_contsIn, ← mem_contsIn]
      rw [hH3] at hb
      have key : ∀ b : Fin 4, [0] ++ [b] ∈ gam3Hist → contsIn [0, 0] gam3Hist =
          contsIn [0, b] gam3Hist := by decide
      rw [key b hb]
    · rw [hH3] at hb
      have hmem := (hH3 _).mp ht.1
      rw [hc0, ← mem_contsIn] at hmem
      rw [hc0, hcb]
      have key : ∀ t ∈ contsIn [0, 0] gam3Hist, ∀ b : Fin 4, [0] ++ [b] ∈ gam3Hist →
          gam3Lab ([0, 0] ++ t) = gam3Lab ([0, b] ++ t) := by decide
      exact key t hmem b hb
    · rw [hH3] at hb
      obtain ⟨⟨y, hy, e⟩, -, -⟩ := (hmv3 j _).mp hm
      have hmem : [0, 0] ++ t ∈ gam3Hist := by rw [← hc0, e]; exact hy
      rw [← mem_contsIn] at hmem
      rw [mem_info_ofLists, hc0, hcb]
      have key : ∀ t ∈ contsIn [0, 0] gam3Hist, ∀ b : Fin 4, [0] ++ [b] ∈ gam3Hist →
          (∃ a, ∃ y ∈ gam3Hist, [0, 0] ++ t ++ [a] = y) →
            [0, b] ++ t ∈ gam3Info ([0, 0] ++ t) := by decide
      exact key t hmem b hb (by simpa [hc0] using (hmv3 j _).mp hm |>.2.1)
    · rw [hH1, hH3]
      exact mem_iff_of_leftInv (superIns [0] 0) (superDel [0] 0) (superDel_superIns [0] 0)
        (by decide) (by decide) g
    · obtain ⟨hg, -⟩ := hn
      rw [hH1] at hg
      have key : ∀ y ∈ gam1Hist, some (gam1Player y) = some (gam3Player (superIns [0] 0 y)) := by
        decide
      exact key g hg
    · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv1 j g).mp hm
      rw [e] at ha hp ⊢
      rw [mem_info_ofLists, hmv1, mem_info_ofLists]
      constructor
      · intro hg'
        have k1 : ∀ y ∈ gam1Hist, ∀ g' ∈ gam1Info y,
            (∃ z ∈ gam1Hist, g' = z) ∧ (∃ a, ∃ z ∈ gam1Hist, g' ++ [a] = z) := by decide
        have k2 : ∀ y ∈ gam1Hist, ∀ g' ∈ gam1Info y, gam1Player g' = gam1Player y := by decide
        have k3 : ∀ y ∈ gam1Hist, ∀ g' ∈ gam1Info y,
            superIns [0] 0 g' ∈ gam3Info (superIns [0] 0 y) := by decide
        exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
          k3 y hy g' hg'⟩
      · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
        rw [e'] at ha' hp' hin ⊢
        have key : ∀ y ∈ gam1Hist, ∀ z ∈ gam1Hist, (∃ a, ∃ w ∈ gam1Hist, y ++ [a] = w) →
            (∃ a, ∃ w ∈ gam1Hist, z ++ [a] = w) → gam1Player z = gam1Player y →
            superIns [0] 0 z ∈ gam3Info (superIns [0] 0 y) → z ∈ gam1Info y := by
          decide
        exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
    · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
      have key : ∀ y ∈ gam1Hist, (∀ a, ¬ ∃ z ∈ gam1Hist, y ++ [a] = z) →
          gam1Lab y = gam3Lab (superIns [0] 0 y) := by
        decide
      rw [e] at hy' ⊢
      exact key y hy hy'
  exact ⟨hs, claim_11_2_k hs gam3_finite gam1_finite⟩

/-! ### `Γ₅` (Figure 208.1): interchange of moves -/

theorem interSw_interSw [DecidableEq A] {H0 : List (List A)} (hpf : PrefixFree H0)
    (g : List A) : interSw H0 (interSw H0 g) = g := by
  by_cases hex : ∃ h0 ∈ H0, h0 <+: g
  · obtain ⟨h0, hh0, r, rfl⟩ := hex
    rw [interSw_of_mem hpf hh0, interSw_of_mem hpf hh0, swap2_swap2]
  · simp only [not_exists, not_and] at hex
    rw [interSw_of_not hex, interSw_of_not hex]

/-- The histories of `Γ₅` (Figure 208.1): after `r` player 1 chooses `ℓ'`/`r'` first, then
player 2 chooses `ℓ`/`r` without knowing it. -/
def gam5Hist : List (List (Fin 4)) :=
  [[], [0], [1], [0, 2], [0, 3], [1, 2], [1, 3], [1, 2, 0], [1, 2, 1], [1, 3, 0], [1, 3, 1]]

/-- The player function of `Γ₅`. -/
def gam5Player : List (Fin 4) → Fin 2
  | [1, 2] => 1
  | [1, 3] => 1
  | _ => 0

/-- The histories and player function of `Γ₅`. -/
noncomputable abbrev gam5Base : ChanceGameForm (Fin 2) (Fin 4) :=
  ofListNoChance gam5Hist (by decide) (by decide) gam5Player

/-- The information sets of `Γ₅`. -/
def gam5Info : List (Fin 4) → List (List (Fin 4))
  | [] => [[]]
  | [0] => [[0]]
  | [1] => [[1]]
  | [1, 2] => [[1, 2], [1, 3]]
  | [1, 3] => [[1, 2], [1, 3]]
  | _ => []

/-- **Figure 208.1** (O&R, p. 208): the game form `Γ₅`. -/
noncomputable abbrev gam5Form : ImperfectGameForm (Fin 2) (Fin 4) :=
  ofLists gam5Base gam5Hist (fun h => some (gam5Player h)) (fun _ => Iff.rfl) (fun _ => rfl)
    gam5Info (by decide)

/-- The letters of `Γ₅` (Figure 208.1): `(r, ℓ', ℓ) = o³`, `(r, ℓ', r) = o⁵`, `(r, r', ℓ) = o⁴`,
`(r, r', r) = o⁶`. -/
def gam5Lab : List (Fin 4) → Fin 6
  | [0, 2] => 0
  | [0, 3] => 1
  | [1, 2, 0] => 2
  | [1, 3, 0] => 3
  | [1, 2, 1] => 4
  | [1, 3, 1] => 5
  | _ => 0

theorem gam5_finite : gam5Base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite gam5Hist (by decide) (by decide) _)

/-- **Claim** (O&R, §11.2, p. 208). `Γ₅` is obtained from `Γ₁` by interchange of moves
(`Γ = Γ₁`, `Γ' = Γ₅`, `h = r`, `i = 2`, `j = 1`, `H' = I₂ = {r}`,
`H'' = I₁ = {(r, ℓ), (r, r)}`), so the two games have the same reduced strategic form. -/
theorem claim_11_2_i : IsInterchange gam1Form gam5Form gam1Lab gam5Lab 1 0 [1] [1, 0] [[1]] ∧
    SameReducedForm gam1 ⟨Fin 4, gam5Form, gam5Lab, gam5_finite⟩ := by
  have hmv5 : ∀ j g, MovesAt gam5Form.base j g ↔ (∃ y ∈ gam5Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam5Hist, g ++ [a] = y) ∧ some (gam5Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hmv1 : ∀ j g, MovesAt gam1Form.base j g ↔ (∃ y ∈ gam1Hist, g = y) ∧
      (∃ a, ∃ y ∈ gam1Hist, g ++ [a] = y) ∧ some (gam1Player g) = some j :=
    fun _ _ => movesAt_ofListNoChance
  have hH5 : ∀ g, g ∈ gam5Form.base.form.H ↔ g ∈ gam5Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hH1 : ∀ g, g ∈ gam1Form.base.form.H ↔ g ∈ gam1Hist :=
    fun _ => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  have hpf : PrefixFree ([[1]] : List (List (Fin 4))) := by
    unfold PrefixFree
    decide
  have hx : IsInterchange gam1Form gam5Form gam1Lab gam5Lab 1 0 [1] [1, 0] [[1]] := by
    refine ⟨by decide, (hmv1 1 [1]).mpr (by decide), (hmv1 0 [1, 0]).mpr (by decide),
      fun h0 hh0 => ?_, fun h0 hh0 c hc => ?_, hpf, fun g => ?_, fun g hn => ?_,
      fun k g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
      fun g hg => ?_⟩
    · rw [mem_info_ofLists]
      revert h0
      decide
    · rw [hH1] at hc
      rw [mem_info_ofLists]
      revert hc c
      revert h0
      decide
    · rw [hH5, hH1]
      constructor
      · intro hg
        have key : ∀ y ∈ gam5Hist, (¬ InterMid [[1]] y ∧ interSw [[1]] y ∈ gam1Hist) ∨
            ∃ h0 ∈ ([[1]] : List (List (Fin 4))), ∃ b c : Fin 4, y = h0 ++ [b] ∧
              h0 ++ [c, b] ∈ gam1Form.base.form.H := by
          simp only [hH1]
          decide
        exact key g hg
      · rintro (⟨hm, hg⟩ | ⟨h0, hh0, b, c, rfl, hc⟩)
        · have key : ∀ y ∈ gam1Hist, ¬ InterMid [[1]] (interSw [[1]] y) →
              interSw [[1]] y ∈ gam5Hist := by decide
          have := key _ hg (by rw [interSw_interSw hpf]; exact hm)
          rwa [interSw_interSw hpf] at this
        · rw [hH1] at hc
          revert hc c b
          revert h0
          decide
    · obtain ⟨hg, -⟩ := hn
      rw [hH5] at hg
      have key : ∀ y ∈ gam5Hist, some (gam5Player y) = if y ∈ ([[1]] : List (List (Fin 4)))
          then some 0 else if InterMid [[1]] y then some 1 else
            some (gam1Player (interSw [[1]] y)) := by decide
      exact key g hg
    · obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv5 k g).mp hm
      rw [e] at ha hp ⊢
      rw [mem_info_ofLists, hmv5, mem_info_ofLists]
      constructor
      · intro hg'
        have k1 : ∀ y ∈ gam5Hist, ∀ g' ∈ gam5Info y,
            (∃ z ∈ gam5Hist, g' = z) ∧ (∃ a, ∃ z ∈ gam5Hist, g' ++ [a] = z) := by decide
        have k2 : ∀ y ∈ gam5Hist, ∀ g' ∈ gam5Info y, gam5Player g' = gam5Player y := by decide
        have k3 : ∀ y ∈ gam5Hist, ∀ g' ∈ gam5Info y,
            interRep [[1]] [1] [1, 0] g' ∈ gam1Info (interRep [[1]] [1] [1, 0] y) := by
          decide
        exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
          k3 y hy g' hg'⟩
      · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
        rw [e'] at ha' hp' hin ⊢
        have key : ∀ y ∈ gam5Hist, ∀ z ∈ gam5Hist, (∃ a, ∃ w ∈ gam5Hist, y ++ [a] = w) →
            (∃ a, ∃ w ∈ gam5Hist, z ++ [a] = w) → gam5Player z = gam5Player y →
            interRep [[1]] [1] [1, 0] z ∈ gam1Info (interRep [[1]] [1] [1, 0] y) →
              z ∈ gam5Info y := by
          decide
        exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
    · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
      have key : ∀ y ∈ gam5Hist, (∀ a, ¬ ∃ z ∈ gam5Hist, y ++ [a] = z) →
          gam5Lab y = gam1Lab (interSw [[1]] y) := by
        decide
      rw [e] at hy' ⊢
      exact key y hy hy'
  exact ⟨hx, claim_11_2_m hx gam1_finite gam5_finite⟩

end OR.ImperfectInformation
