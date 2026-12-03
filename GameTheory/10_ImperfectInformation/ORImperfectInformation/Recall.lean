/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORImperfectInformation.Basic

/-!
# Perfect and imperfect recall; the bridge to MWG's extensive forms (O&R §11.1.3, pp. 203-204)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 11, §11.1.3.

## Experience records and perfect recall

* **Exercise 203.2.** `experience i h`, the record `Xᵢ(h)` of player `i`'s experience along `h`:
  the information sets of `i` met along `h` (including that of `h` itself) and the actions `i`
  took at them, in order, as a list of `Sum.inl Iᵢ` and `Sum.inr a`. It is built from
  `past i h`, the list of pairs `(Iᵢ, a)` for the moves of `i` strictly before the end of `h`.
  `exercise_203_2` gives the defining recursion `Xᵢ(∅)`, `Xᵢ(h, a)`; `mem_past_iff`,
  `past_append_prefix` and `past_last` describe `past`.
* **Definition 203.3.** `HasPerfectRecall` (`definition_203_3` in the printed form "for any
  `h, h'` in one information set of `i`, `Xᵢ(h) = Xᵢ(h')`").
* **Characterisation.** `hasPerfectRecall_iff`: perfect recall holds iff no information set
  contains a history and a proper continuation of it (`NoAbsentMindedness`) and, for every
  player `i`, whenever `h, h'` lie in one information set of `i` and `i` took action `a` at a
  history `p` before `h`, `i` took `a` at some history in the information set of `p` before
  `h'` (`RecallFor i`). The direction `⇐` needs both conditions; it is proved by induction on
  the length of `h`, the information sets of `i` necessarily occurring in the same order along
  `h` and `h'`.
* **Claim 11.4.f.** `claim_11_4_f`: with perfect recall no information set contains `h` and
  `(h, h')` with `h' ≠ ∅`.

## The bridge to MWG (finite games)

For a finite game form (`hfin : H` finite), with a finite type of actions and the empty history
nonterminal, `F.toMWG hfin h0 u` is the MWG extensive form (MWG §7.C,
`MWG.NoncooperativeGames.ExtensiveForm`) with nodes the reversed histories, information sets the
cells `cell h` (the information set of a history of a player, `{h}` at a history of chance),
labelled by a representative history (`BridgeLabel`), chance's probabilities `f_c` as nature's,
and payoffs `u`. Lemmas: `mem_toMWG_nodes`, `toMWG_isDecision_iff`, `toMWG_isTerminal_iff`,
`toMWG_info_eq_iff`, `toMWG_player_info`, `mem_toMWG_avail`, `toMWG_natureProb`,
`toMWG_payoff_reverse`.

* Pure strategies: `toMWGInfoSet i : F.InfoSet i ≃ (F.toMWG hfin h0 u).InfoSetOf i` and
  `toMWGStrategy i : F.PureStrategy i ≃ (F.toMWG hfin h0 u).PureStrategy i`, which prescribes the
  same action at every history (`toMWGStrategy_info`).
* Perfect recall: `toMWG_noAbsentMindedness_iff`, `toMWG_recallFor_iff` and
  `hasPerfectRecall_iff_toMWG`: O&R perfect recall (Definition 203.3) ⟺ MWG `PerfectRecall`,
  with no extra condition (MWG's condition (ii) compares the SETS of earlier moves; together
  with condition (i) it forces the same order, `past_eq_of_recall`).
* Kuhn's theorem through the bridge: `toMWG_kuhn` (MWG `kuhn_theorem`, not re-proved), for use
  by Proposition 214.1.

## Examples

`claim_11_1_f` (`X₁((L, A)) = ({∅}, L, {(L, A), (L, B)})` in Figure 202.1; the book prints `∅`
for `{∅}`), `claim_11_1_g` (Figure 202.1 has perfect recall), `claim_11_1_h`, `claim_11_1_i`,
`claim_11_1_j` (the three game forms of Figure 203.1 do not).
-/

namespace OR.ImperfectInformation

open OR.StrategicGames OR.PerfectInformation Function

variable {N A : Type*}

/-- `flatMap` of a pair list into alternating entries is injective. -/
theorem flatMap_pair_injective {α β : Type*} :
    Injective fun l : List (α × β) => l.flatMap fun p => [Sum.inl p.1, Sum.inr p.2] := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ e
    cases l₂ with
    | nil => rfl
    | cons q l₂ => simp at e
  | cons p l₁ ih =>
    intro l₂ e
    cases l₂ with
    | nil => simp at e
    | cons q l₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        Sum.inl.injEq, Sum.inr.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [Prod.ext e1 e2, ih e3]

namespace ImperfectGameForm

variable (F : ImperfectGameForm N A)

open Classical in
/-- The moves of player `i` along a history, read from its REVERSE (latest action first): the
pairs `(Iᵢ, a)` of an information set of `i` met and the action `i` took there. -/
noncomputable def pastRev (i : N) : List A → List (Set (List A) × A)
  | [] => []
  | a :: x => pastRev i x ++ if MovesAt F.base i x.reverse then [(F.info x.reverse, a)] else []

/-- The moves of player `i` strictly before the end of the history `h`, in order: the pairs
`(Iᵢ, a)` with `(p, a)` an initial segment of `h`, `P(p) = i` and `Iᵢ` the information set of
`p`. -/
noncomputable def past (i : N) (h : List A) : List (Set (List A) × A) := F.pastRev i h.reverse

open Classical in
/-- **Exercise 203.2** (O&R, p. 203). The *experience record* `Xᵢ(h)`: the sequence of the
information sets of player `i` met along `h` and the actions `i` took at them, in the order of
occurrence (`Sum.inl Iᵢ` for an information set, `Sum.inr a` for an action); the information
set of `h` itself is included when `i` moves after `h`. -/
noncomputable def experience (i : N) (h : List A) : List (Set (List A) ⊕ A) :=
  ((F.past i h).flatMap fun p => [Sum.inl p.1, Sum.inr p.2]) ++
    if MovesAt F.base i h then [Sum.inl (F.info h)] else []

@[simp] theorem past_nil (i : N) : F.past i [] = [] := rfl

open Classical in
theorem past_append_singleton (i : N) (h : List A) (a : A) :
    F.past i (h ++ [a]) =
      F.past i h ++ if MovesAt F.base i h then [(F.info h, a)] else [] := by
  simp [past, pastRev]

theorem past_append_singleton_of_movesAt {i : N} {h : List A} (hm : MovesAt F.base i h)
    (a : A) : F.past i (h ++ [a]) = F.past i h ++ [(F.info h, a)] := by
  classical
  simp [F.past_append_singleton, hm]

theorem past_append_singleton_of_not {i : N} {h : List A} (hm : ¬ MovesAt F.base i h)
    (a : A) : F.past i (h ++ [a]) = F.past i h := by
  classical
  simp [F.past_append_singleton, hm]

open Classical in
/-- **Exercise 203.2** (O&R, p. 203). The experience record is given by the recursion
`Xᵢ(∅) = (Iᵢ(∅))` if `i` moves at the start (`()` otherwise) and
`Xᵢ(h, a) = (Xᵢ(h), a, Iᵢ(h, a))`, where the action `a` is recorded only if `i` moved after `h`
and the information set `Iᵢ(h, a)` only if `i` moves after `(h, a)`. -/
theorem exercise_203_2 (i : N) (h : List A) (a : A) :
    F.experience i [] = (if MovesAt F.base i [] then [Sum.inl (F.info [])] else []) ∧
    F.experience i (h ++ [a]) =
      F.experience i h ++ (if MovesAt F.base i h then [Sum.inr a] else []) ++
        (if MovesAt F.base i (h ++ [a]) then [Sum.inl (F.info (h ++ [a]))] else []) := by
  refine ⟨by simp [experience], ?_⟩
  unfold experience
  rw [F.past_append_singleton]
  by_cases hm : MovesAt F.base i h <;> simp [hm]

/-- `(Iᵢ, a)` is recorded in `past i h` iff `i` took `a` at some `p` with `(p, a)` an initial
segment of `h` and `Iᵢ` the information set of `p`. -/
theorem mem_past_iff {i : N} {h : List A} {S : Set (List A)} {a : A} :
    (S, a) ∈ F.past i h ↔ ∃ p, p ++ [a] <+: h ∧ MovesAt F.base i p ∧ F.info p = S := by
  induction h using List.reverseRecOn with
  | nil =>
    simp only [past_nil, List.not_mem_nil, false_iff]
    rintro ⟨p, hp, -⟩
    have := hp.length_le
    simp at this
  | append_singleton h b ih =>
    by_cases hm : MovesAt F.base i h
    · rw [F.past_append_singleton_of_movesAt hm, List.mem_append, ih, List.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro (⟨p, hp, hpm, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨p, hp.trans (List.prefix_append h [b]), hpm, rfl⟩
        · exact ⟨h, List.prefix_refl _, hm, rfl⟩
      · rintro ⟨p, hp, hpm, rfl⟩
        rcases List.prefix_concat_iff.mp hp with e | e
        · obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
          cases e2
          exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨p, e, hpm, rfl⟩
    · rw [F.past_append_singleton_of_not hm, ih]
      constructor
      · rintro ⟨p, hp, hpm, rfl⟩
        exact ⟨p, hp.trans (List.prefix_append h [b]), hpm, rfl⟩
      · rintro ⟨p, hp, hpm, rfl⟩
        rcases List.prefix_concat_iff.mp hp with e | e
        · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
          exact absurd hpm hm
        · exact ⟨p, e, hpm, rfl⟩

/-- The record of `i`'s moves grows along a history. -/
theorem past_prefix (i : N) {p h : List A} (hp : p <+: h) : F.past i p <+: F.past i h := by
  obtain ⟨t, rfl⟩ := hp
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc, F.past_append_singleton]
    exact ih.trans (List.prefix_append _ _)

/-- If `i` took `a` after `p` along `h`, the record of `h` extends that of `(p, a)`. -/
theorem past_append_prefix {i : N} {p h : List A} {a : A} (hpa : p ++ [a] <+: h)
    (hm : MovesAt F.base i p) : F.past i p ++ [(F.info p, a)] <+: F.past i h := by
  rw [← F.past_append_singleton_of_movesAt hm]
  exact F.past_prefix i hpa

/-- The last move of `i` along `h`: either `i` never moved before the end of `h`, or there is
a last history `p` of `i` with `(p, a)` an initial segment of `h`, and then
`past i h = (past i p, (Iᵢ(p), a))`. -/
theorem past_last (i : N) (h : List A) :
    F.past i h = [] ∨ ∃ p a, p ++ [a] <+: h ∧ MovesAt F.base i p ∧
      F.past i h = F.past i p ++ [(F.info p, a)] ∧
      ∀ q b, q ++ [b] <+: h → MovesAt F.base i q → q <+: p := by
  induction h using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton h b ih =>
    by_cases hm : MovesAt F.base i h
    · refine Or.inr ⟨h, b, List.prefix_refl _, hm, F.past_append_singleton_of_movesAt hm b,
        fun q c hq _ => ?_⟩
      rcases List.prefix_concat_iff.mp hq with e | e
      · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
        exact List.prefix_refl _
      · exact (List.prefix_append q [c]).trans e
    · rw [F.past_append_singleton_of_not hm]
      rcases ih with e | ⟨p, a, hpa, hp, e, hlast⟩
      · exact Or.inl e
      · refine Or.inr ⟨p, a, hpa.trans (List.prefix_append h [b]), hp, e, fun q c hq hqm => ?_⟩
        rcases List.prefix_concat_iff.mp hq with e' | e'
        · obtain ⟨rfl, -⟩ := List.append_inj' e' rfl
          exact absurd hqm hm
        · exact hlast q c e' hqm

/-- **Definition 203.3** (O&R, p. 203). The game form has *perfect recall* if for each player
`i`, `Xᵢ(h) = Xᵢ(h')` whenever `h` and `h'` are in the same information set of `i`. -/
def HasPerfectRecall : Prop :=
  ∀ i h h', MovesAt F.base i h → h' ∈ F.info h → F.experience i h = F.experience i h'

/-- **Definition 203.3** (O&R, p. 203), as printed: for every player `i`, every member `Iᵢ` of
`𝓘ᵢ` and all `h, h' ∈ Iᵢ`, `Xᵢ(h) = Xᵢ(h')`. -/
theorem definition_203_3 :
    F.HasPerfectRecall ↔
      ∀ i, ∀ S ∈ F.infoSets i, ∀ h ∈ S, ∀ h' ∈ S, F.experience i h = F.experience i h' := by
  constructor
  · rintro hPR i S ⟨g, hg, rfl⟩ h hh h' hh'
    have hm := F.info_movesAt i g hg h hh
    exact hPR i h h' hm (by rw [F.info_eq i g hg h hh]; exact hh')
  · intro hPR i h h' hm hh'
    exact hPR i _ (F.info_mem_infoSets hm) h (F.mem_info i h hm) h' hh'

/-- For `h, h'` in one information set of `i`, the experience records agree iff the records of
`i`'s earlier moves agree. -/
theorem experience_eq_iff_past {i : N} {h h' : List A} (hm : MovesAt F.base i h)
    (hh' : h' ∈ F.info h) :
    F.experience i h = F.experience i h' ↔ F.past i h = F.past i h' := by
  classical
  have hm' := F.info_movesAt i h hm h' hh'
  have he := F.info_eq i h hm h' hh'
  unfold experience
  simp only [hm, hm', ↓reduceIte, he, List.append_cancel_right_eq]
  exact flatMap_pair_injective.eq_iff

/-- No information set contains a history and a proper continuation of it (O&R, p. 214: "no
information set contains both some history `h` and a history of the form `(h, h')` for some
`h' ≠ ∅`"; MWG's perfect recall condition (i)). -/
def NoAbsentMindedness : Prop :=
  ∀ i h, MovesAt F.base i h → ∀ h' ∈ F.info h, h <+: h' → h = h'

/-- Player `i` remembers his information sets and actions (as sets, MWG's perfect recall
condition (ii)): if `h, h'` lie in one information set of `i` and `i` took the action `a` at a
history `p` along `h`, then `i` took `a` at some history `p'` along `h'` in the information set
of `p`. -/
def RecallFor (i : N) : Prop :=
  ∀ h, MovesAt F.base i h → ∀ h' ∈ F.info h, ∀ p a, p ++ [a] <+: h → MovesAt F.base i p →
    ∃ p', p' ++ [a] <+: h' ∧ p' ∈ F.info p

/-- A strict initial segment `h` of `h'` is followed along `h'` by some action. -/
theorem exists_append_prefix {h h' : List A} (hp : h <+: h') (hne : h ≠ h') :
    ∃ b, h ++ [b] <+: h' := by
  obtain ⟨t, rfl⟩ := hp
  cases t with
  | nil => exact absurd (List.append_nil h).symm hne
  | cons b t => exact ⟨b, t, by simp⟩

/-- Perfect recall excludes absent-mindedness. -/
theorem HasPerfectRecall.noAbsentMindedness (hPR : F.HasPerfectRecall) :
    F.NoAbsentMindedness := by
  intro i h hm h' hh' hp
  by_contra hne
  obtain ⟨b, hb⟩ := exists_append_prefix hp hne
  have e := (F.experience_eq_iff_past hm hh').mp (hPR i h h' hm hh')
  have := (F.past_append_prefix hb hm).length_le
  rw [← e, List.length_append] at this
  simp at this

/-- Perfect recall gives MWG's condition (ii) for every player. -/
theorem HasPerfectRecall.recallFor (hPR : F.HasPerfectRecall) (i : N) : F.RecallFor i := by
  intro h hm h' hh' p a hpa hp
  have e := (F.experience_eq_iff_past hm hh').mp (hPR i h h' hm hh')
  have hmem : (F.info p, a) ∈ F.past i h' := by
    rw [← e]
    exact F.mem_past_iff.mpr ⟨p, hpa, hp, rfl⟩
  obtain ⟨p', hp', hpm', he⟩ := F.mem_past_iff.mp hmem
  refine ⟨p', hp', ?_⟩
  rw [← he]
  exact F.mem_info i p' hpm'

/-- Under no absent-mindedness and `RecallFor i`, histories in one information set of `i` have
the same record of `i`'s earlier moves (induction on the length of `h`). -/
theorem past_eq_of_recall (hNA : F.NoAbsentMindedness) {i : N} (hR : F.RecallFor i) :
    ∀ n, ∀ h h', h.length < n → MovesAt F.base i h → h' ∈ F.info h →
      F.past i h = F.past i h' := by
  -- if `i` never moved before `g`, he never moved before any `g'` in the information set of `g`
  have nil_of : ∀ g g', MovesAt F.base i g → g' ∈ F.info g → F.past i g = [] →
      F.past i g' = [] := by
    intro g g' hg hg' h0
    rcases F.past_last i g' with e | ⟨p', a', hpa', hp', -, -⟩
    · exact e
    · exfalso
      have hg'm := F.info_movesAt i g hg g' hg'
      obtain ⟨q, hq, hqi⟩ := hR g' hg'm g (F.info_symm hg hg') p' a' hpa' hp'
      have hqm := F.info_movesAt i p' hp' q hqi
      have hmem : (F.info q, a') ∈ F.past i g := F.mem_past_iff.mpr ⟨q, hq, hqm, rfl⟩
      rw [h0] at hmem
      simp at hmem
  intro n
  induction n with
  | zero => intro h _ hl; simp at hl
  | succ n ih =>
    intro h h' hl hm hh'
    have hm' := F.info_movesAt i h hm h' hh'
    have hh := F.info_symm hm hh'
    rcases F.past_last i h with e | ⟨p, a, hpa, hp, e, hlast⟩
    · rw [e, nil_of h h' hm hh' e]
    obtain ⟨q, hq, hqi⟩ := hR h hm h' hh' p a hpa hp
    have hqm := F.info_movesAt i p hp q hqi
    rcases F.past_last i h' with e' | ⟨p', a', hpa', hp', e', hlast'⟩
    · have := nil_of h' h hm' hh e'
      rw [e] at this
      simp at this
    have hqp' : q <+: p' := hlast' q a hq hqm
    have hpq : p' = q := by
      by_contra hne
      have hlt : q.length < p'.length := by
        rcases Nat.lt_or_ge q.length p'.length with hl | hl
        · exact hl
        · exact absurd (hqp'.eq_of_length (le_antisymm hqp'.length_le hl)).symm hne
      obtain ⟨r, hr, hri⟩ := hR h' hm' h hh p' a' hpa' hp'
      have hrm := F.info_movesAt i p' hp' r hri
      have hrp : r <+: p := hlast r a' hr hrm
      by_cases hre : r = p
      · subst hre
        have hq' : q ∈ F.info p' := by
          rw [← F.info_eq i p' hp' r hri]
          exact hqi
        have hp'q : p' ∈ F.info q := by
          rw [F.info_eq i p' hp' q hq']
          exact F.mem_info i p' hp'
        exact hne (hNA i q hqm p' hp'q hqp').symm
      · have hqa : q ++ [a] <+: p' :=
          List.prefix_of_prefix_length_le hq ((List.prefix_append p' [a']).trans hpa')
            (by simpa using hlt)
        obtain ⟨w, hw, hwi⟩ := hR p' hp' r hri q a hqa hqm
        have hwm := F.info_movesAt i q hqm w hwi
        have hpw : p ∈ F.info w := by
          rw [F.info_eq i q hqm w hwi, F.info_eq i p hp q hqi]
          exact F.mem_info i p hp
        have hwr : w <+: r := (List.prefix_append w [a]).trans hw
        have hwl : w.length < r.length := by
          have := hw.length_le
          simp at this
          omega
        have hrl : r.length < p.length := by
          rcases Nat.lt_or_ge r.length p.length with hl | hl
          · exact hl
          · exact absurd (hrp.eq_of_length (le_antisymm hrp.length_le hl)) hre
        have := hNA i w hwm p hpw (hwr.trans hrp)
        subst this
        omega
    subst hpq
    have haa : p' ++ [a'] = p' ++ [a] :=
      List.IsPrefix.eq_of_length
        (List.prefix_of_prefix_length_le hpa' hq (by simp)) (by simp)
    have ha : a' = a := by simpa using haa
    have hpl : p.length < n := by
      have := hpa.length_le
      simp at this
      omega
    rw [e, e', ih p p' hpl hp hqi, F.info_eq i p hp p' hqi, ha]

/-- **Definition 203.3** (O&R, p. 203), characterised: a game form has perfect recall iff no
information set contains a history and a proper continuation of it and every player recalls
his information sets and actions (MWG's conditions (i) and (ii)). -/
theorem hasPerfectRecall_iff :
    F.HasPerfectRecall ↔ F.NoAbsentMindedness ∧ ∀ i, F.RecallFor i := by
  refine ⟨fun hPR => ⟨HasPerfectRecall.noAbsentMindedness F hPR,
    HasPerfectRecall.recallFor F hPR⟩, fun ⟨hNA, hR⟩ i h h' hm hh' => ?_⟩
  exact (F.experience_eq_iff_past hm hh').mpr
    (F.past_eq_of_recall hNA (hR i) (h.length + 1) h h' (Nat.lt_succ_self _) hm hh')

/-- **Claim** (O&R, §11.4, p. 214). In a game with perfect recall no information set contains
both a history `h` and a history `(h, h')` with `h' ≠ ∅`. -/
theorem claim_11_4_f (hPR : F.HasPerfectRecall) {i : N} {h : List A}
    (hm : MovesAt F.base i h) (h' : List A) (hh' : h ++ h' ∈ F.info h) : h' = [] := by
  have e := HasPerfectRecall.noAbsentMindedness F hPR i h hm (h ++ h') hh' (List.prefix_append h h')
  have := congrArg List.length e
  simp only [List.length_append, left_eq_add] at this
  exact List.length_eq_zero_iff.mp this

/-! ### Cells: information sets of players and singletons of chance -/

open Classical in
/-- The cell of a history in the partition of all nonterminal histories used by MWG: the
information set of a history of a player, the singleton `{h}` at a history of chance. -/
noncomputable def cell (h : List A) : Set (List A) :=
  if ∃ i, MovesAt F.base i h then F.info h else {h}

theorem cell_of_movesAt {i : N} {h : List A} (hm : MovesAt F.base i h) :
    F.cell h = F.info h := by
  classical
  have : ∃ i, MovesAt F.base i h := ⟨i, hm⟩
  simp [cell, this]

theorem cell_of_chance {h : List A} (hc : F.base.IsChanceHistory h) : F.cell h = {h} := by
  classical
  have : ¬ ∃ i, MovesAt F.base i h := fun ⟨_, hm⟩ => hm.not_chance hc
  simp [cell, this]

/-- A nonterminal history is a history of a player or of chance. -/
theorem nonterminal_cases {h : List A} (hn : F.base.form.IsNonterminal h) :
    (∃ i, MovesAt F.base i h) ∨ F.base.IsChanceHistory h := by
  rcases e : F.base.form.player h with _ | i
  · exact Or.inr ⟨hn, e⟩
  · exact Or.inl ⟨i, hn, e⟩

theorem mem_cell {h : List A} (hn : F.base.form.IsNonterminal h) : h ∈ F.cell h := by
  rcases F.nonterminal_cases hn with ⟨i, hm⟩ | hc
  · rw [F.cell_of_movesAt hm]
    exact F.mem_info i h hm
  · rw [F.cell_of_chance hc]
    rfl

/-- The members of a cell are nonterminal histories with the same mover, the same cell and the
same available actions. -/
theorem cell_spec {h : List A} (hn : F.base.form.IsNonterminal h) {h' : List A}
    (hh' : h' ∈ F.cell h) :
    F.base.form.IsNonterminal h' ∧ F.base.form.player h' = F.base.form.player h ∧
      F.cell h' = F.cell h ∧ ∀ a, (h ++ [a] ∈ F.base.form.H ↔ h' ++ [a] ∈ F.base.form.H) := by
  rcases F.nonterminal_cases hn with ⟨i, hm⟩ | hc
  · rw [F.cell_of_movesAt hm] at hh' ⊢
    have hm' := F.info_movesAt i h hm h' hh'
    refine ⟨hm'.1, hm'.2.trans hm.2.symm, ?_, F.info_actions i h hm h' hh'⟩
    rw [F.cell_of_movesAt hm', F.info_eq i h hm h' hh']
  · rw [F.cell_of_chance hc] at hh'
    rw [Set.mem_singleton_iff.mp hh']
    exact ⟨hn, rfl, rfl, fun _ => Iff.rfl⟩

open Classical in
/-- A representative of a set of histories (a member if it is nonempty). -/
noncomputable def rep (S : Set (List A)) : List A := if hS : S.Nonempty then hS.some else []

omit F in
theorem rep_mem {S : Set (List A)} (hS : S.Nonempty) : rep S ∈ S := by
  classical
  simp only [rep, hS, ↓reduceDIte]
  exact hS.some_mem

theorem rep_cell {h : List A} (hn : F.base.form.IsNonterminal h) : rep (F.cell h) ∈ F.cell h :=
  rep_mem ⟨h, F.mem_cell hn⟩

/-! ### The bridge to MWG -/

variable (hfin : F.base.form.H.Finite)

open Classical in
/-- The labels of the information sets of the MWG tree: the representatives of the cells. -/
noncomputable def bridgeLabels : Finset (List A) :=
  (F.base.form.bridgeDecisions hfin).filter fun h => rep (F.cell h) = h

theorem mem_bridgeLabels {h : List A} :
    h ∈ F.bridgeLabels hfin ↔ F.base.form.IsNonterminal h ∧ rep (F.cell h) = h := by
  classical
  simp only [bridgeLabels, Finset.mem_filter, F.base.form.mem_bridgeDecisions hfin]

/-- The information-set labels of the MWG tree of `F`. -/
abbrev BridgeLabel : Type _ := {h : List A // h ∈ F.bridgeLabels hfin}

theorem rep_cell_mem_bridgeLabels {h : List A} (hn : F.base.form.IsNonterminal h) :
    rep (F.cell h) ∈ F.bridgeLabels hfin := by
  have hs := F.cell_spec hn (F.rep_cell hn)
  exact (F.mem_bridgeLabels hfin).mpr ⟨hs.1, by rw [hs.2.2.1]⟩

/-- The label of the cell of a nonterminal history. -/
noncomputable def labelOf {h : List A} (hn : F.base.form.IsNonterminal h) : F.BridgeLabel hfin :=
  ⟨rep (F.cell h), F.rep_cell_mem_bridgeLabels hfin hn⟩

theorem labelOf_eq_iff {h h' : List A} (hn : F.base.form.IsNonterminal h)
    (hn' : F.base.form.IsNonterminal h') :
    F.labelOf hfin hn = F.labelOf hfin hn' ↔ F.cell h = F.cell h' := by
  constructor
  · intro e
    have e' : rep (F.cell h) = rep (F.cell h') := congrArg Subtype.val e
    rw [← (F.cell_spec hn (F.rep_cell hn)).2.2.1, ← (F.cell_spec hn' (F.rep_cell hn')).2.2.1, e']
  · intro e
    exact Subtype.ext (congrArg rep e)

theorem chance_congr {h₁ h₂ : List A} (e : h₁ = h₂) (hc₁ : F.base.IsChanceHistory h₁)
    (hc₂ : F.base.IsChanceHistory h₂) : F.base.chance h₁ hc₁ = F.base.chance h₂ hc₂ := by
  subst e
  rfl

variable [DecidableEq A] [Fintype A] (h0 : F.base.form.IsNonterminal [])
  (u : N → F.base.form.Terminal → ℝ)

open Classical in
/-- **The bridge** (finite games). The MWG extensive form (MWG §7.C) of a finite game form with
imperfect information `F` and payoffs `u`: nodes are the reversed histories (MWG stores the
latest action first), the information set of a decision node is the label of the cell of its
history (the information set for a player, a singleton for chance), `C(k) = A(h)` for `h` in
the cell, player `P(h)` moves there (`none` is nature), nature's probabilities are `f_c(·|h)`,
and the payoff at the terminal node `z.reverse` is `u(z)`. The hypothesis `h0` only supplies a
default label. -/
noncomputable def toMWG : MWG.NoncooperativeGames.ExtensiveForm N A (F.BridgeLabel hfin) where
  nodes := hfin.toFinset.image List.reverse
  nil_mem := (F.base.form.mem_image_reverse hfin).mpr F.base.form.nil_mem
  tail_mem x hx := by
    rw [F.base.form.mem_image_reverse hfin] at hx ⊢
    cases x with
    | nil => exact hx
    | cons a t =>
      rw [List.reverse_cons] at hx
      exact F.base.form.mem_of_append_mem _ _ hx
  info x := if hx : F.base.form.IsNonterminal x.reverse then F.labelOf hfin hx
    else F.labelOf hfin h0
  avail k := Finset.univ.filter fun a => k.1 ++ [a] ∈ F.base.form.H
  avail_spec x hx hb a := by
    obtain ⟨b, hb⟩ := hb
    rw [F.base.form.mem_image_reverse hfin, List.reverse_cons] at hb
    have hn : F.base.form.IsNonterminal x.reverse := ⟨F.base.form.mem_of_append_mem _ _ hb, b, hb⟩
    rw [F.base.form.mem_image_reverse hfin, List.reverse_cons]
    simp only [hn, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (F.cell_spec hn (F.rep_cell hn)).2.2.2 a
  info_surj k := by
    have hk := (F.mem_bridgeLabels hfin).mp k.2
    obtain ⟨b, hb⟩ := hk.1.2
    refine ⟨k.1.reverse, (F.base.form.mem_image_reverse hfin).mpr (by simpa using hk.1.1),
      ⟨b, ?_⟩, ?_⟩
    · rw [F.base.form.mem_image_reverse hfin, List.reverse_cons, List.reverse_reverse]
      exact hb
    · have hn : F.base.form.IsNonterminal k.1.reverse.reverse := by
        rw [List.reverse_reverse]
        exact hk.1
      simp only [hn, ↓reduceDIte]
      exact Subtype.ext (by simp [labelOf, hk.2])
  player k := F.base.form.player k.1
  natureProb k a := if hc : F.base.form.player k.1 = none then
      (F.base.chance k.1 ⟨((F.mem_bridgeLabels hfin).mp k.2).1, hc⟩ a).toReal else 0
  nature_nonneg k hk a := by
    have hc : F.base.form.player k.1 = none := hk
    simp only [hc, ↓reduceDIte]
    exact ENNReal.toReal_nonneg
  nature_zero k hk a ha := by
    have hc : F.base.form.player k.1 = none := hk
    simp only [hc, ↓reduceDIte]
    rw [ENNReal.toReal_eq_zero_iff]
    left
    by_contra hne
    exact ha (by simpa using F.base.chance_mem _ _ a hne)
  nature_sum k hk := by
    have hc : F.base.form.player k.1 = none := hk
    simp only [hc, ↓reduceDIte]
    have hs : ∀ a ∉ Finset.univ.filter (fun a => k.1 ++ [a] ∈ F.base.form.H),
        F.base.chance k.1 ⟨((F.mem_bridgeLabels hfin).mp k.2).1, hc⟩ a = 0 := by
      intro a ha
      by_contra hne
      exact ha (by simpa using F.base.chance_mem _ _ a hne)
    have ht := tsum_eq_sum (L := SummationFilter.unconditional A) hs
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ a), ← ht, PMF.tsum_coe,
      ENNReal.toReal_one]
  payoff i x := if hx : F.base.form.IsFiniteTerminal x.reverse then
      u i ⟨Sum.inl x.reverse, hx⟩ else 0

theorem mem_toMWG_nodes {x : List A} :
    x ∈ (F.toMWG hfin h0 u).nodes ↔ x.reverse ∈ F.base.form.H :=
  F.base.form.mem_image_reverse hfin

theorem toMWG_isDecision_iff {x : List A} :
    (F.toMWG hfin h0 u).IsDecision x ↔ F.base.form.IsNonterminal x.reverse := by
  simp only [MWG.NoncooperativeGames.ExtensiveForm.IsDecision, mem_toMWG_nodes,
    List.reverse_cons, ExtensiveGameForm.IsNonterminal]

theorem toMWG_isDecision_reverse {h : List A} :
    (F.toMWG hfin h0 u).IsDecision h.reverse ↔ F.base.form.IsNonterminal h := by
  rw [toMWG_isDecision_iff, List.reverse_reverse]

theorem toMWG_isTerminal_iff {x : List A} :
    (F.toMWG hfin h0 u).IsTerminal x ↔ F.base.form.IsFiniteTerminal x.reverse := by
  simp only [MWG.NoncooperativeGames.ExtensiveForm.IsTerminal, mem_toMWG_nodes,
    List.reverse_cons, ExtensiveGameForm.IsFiniteTerminal]

theorem toMWG_info_reverse {h : List A} (hn : F.base.form.IsNonterminal h) :
    (F.toMWG hfin h0 u).info h.reverse = F.labelOf hfin hn := by
  have hn' : F.base.form.IsNonterminal h.reverse.reverse := by rwa [List.reverse_reverse]
  simp only [toMWG, hn', ↓reduceDIte]
  exact Subtype.ext (by simp [labelOf])

/-- Two decision nodes have the same MWG information set iff their histories have the same
cell. -/
theorem toMWG_info_eq_iff {h h' : List A} (hn : F.base.form.IsNonterminal h)
    (hn' : F.base.form.IsNonterminal h') :
    (F.toMWG hfin h0 u).info h.reverse = (F.toMWG hfin h0 u).info h'.reverse ↔
      F.cell h = F.cell h' := by
  rw [F.toMWG_info_reverse hfin h0 u hn, F.toMWG_info_reverse hfin h0 u hn', labelOf_eq_iff]

/-- The mover at the information set of a decision node is `P(h)`. -/
theorem toMWG_player_info {h : List A} (hn : F.base.form.IsNonterminal h) :
    (F.toMWG hfin h0 u).player ((F.toMWG hfin h0 u).info h.reverse) = F.base.form.player h := by
  rw [F.toMWG_info_reverse hfin h0 u hn]
  exact (F.cell_spec hn (F.rep_cell hn)).2.1

theorem mem_toMWG_avail (k : F.BridgeLabel hfin) {a : A} :
    a ∈ (F.toMWG hfin h0 u).avail k ↔ k.1 ++ [a] ∈ F.base.form.H := by
  classical
  simp [toMWG]

/-- Nature's probabilities at the node of a history of chance are `f_c(·|h)`. -/
theorem toMWG_natureProb {h : List A} (hc : F.base.IsChanceHistory h) (a : A) :
    (F.toMWG hfin h0 u).natureProb ((F.toMWG hfin h0 u).info h.reverse) a =
      (F.base.chance h hc a).toReal := by
  rw [F.toMWG_info_reverse hfin h0 u hc.1]
  have e : (F.labelOf hfin hc.1).1 = h := by
    change rep (F.cell h) = h
    rw [F.cell_of_chance hc]
    exact rep_mem (Set.singleton_nonempty h)
  have key : ∀ k : F.BridgeLabel hfin, k.1 = h →
      (F.toMWG hfin h0 u).natureProb k a = (F.base.chance h hc a).toReal := by
    rintro ⟨k, hk⟩ rfl
    simp only [toMWG, hc.2, ↓reduceDIte]
  exact key _ e

theorem toMWG_payoff_reverse {z : List A} (hz : F.base.form.IsFiniteTerminal z) (i : N) :
    (F.toMWG hfin h0 u).payoff i z.reverse = u i ⟨Sum.inl z, hz⟩ := by
  have hz' : F.base.form.IsFiniteTerminal z.reverse.reverse := by rwa [List.reverse_reverse]
  simp only [toMWG, hz', ↓reduceDIte]
  exact congrArg (u i) (Subtype.ext (by simp))

/-! ### Pure strategies through the bridge -/

omit [DecidableEq A] [Fintype A] in
/-- An information set of `i` is the information set of its representative, a history of `i`. -/
theorem infoSet_rep {i : N} (S : F.InfoSet i) : MovesAt F.base i (rep S.1) ∧
    F.info (rep S.1) = S.1 := by
  obtain ⟨S, g, hg, rfl⟩ := S
  have hr : rep (F.info g) ∈ F.info g := rep_mem ⟨g, F.mem_info i g hg⟩
  exact ⟨F.info_movesAt i g hg _ hr, F.info_eq i g hg _ hr⟩

/-- The information sets of player `i` correspond to MWG's `ℋᵢ`. -/
noncomputable def toMWGInfoSet (i : N) :
    F.InfoSet i ≃ (F.toMWG hfin h0 u).InfoSetOf i where
  toFun S := ⟨⟨rep S.1, (F.mem_bridgeLabels hfin).mpr ⟨(F.infoSet_rep S).1.1, by
      rw [F.cell_of_movesAt (F.infoSet_rep S).1, (F.infoSet_rep S).2]⟩⟩,
    (F.infoSet_rep S).1.2⟩
  invFun k := ⟨F.cell k.1.1, k.1.1, ⟨((F.mem_bridgeLabels hfin).mp k.1.2).1, k.2⟩,
    (F.cell_of_movesAt ⟨((F.mem_bridgeLabels hfin).mp k.1.2).1, k.2⟩).symm⟩
  left_inv S := Subtype.ext (by
    change F.cell (rep S.1) = S.1
    rw [F.cell_of_movesAt (F.infoSet_rep S).1, (F.infoSet_rep S).2])
  right_inv k := Subtype.ext (Subtype.ext ((F.mem_bridgeLabels hfin).mp k.1.2).2)

theorem toMWGInfoSet_val {i : N} (S : F.InfoSet i) :
    (F.toMWGInfoSet hfin h0 u i S).1.1 = rep S.1 :=
  rfl

/-- `A(Iᵢ)` is MWG's choice set `C(Iᵢ)`. -/
theorem actionsAt_iff_avail {i : N} (S : F.InfoSet i) (a : A) :
    a ∈ F.actionsAt S.1 ↔ a ∈ (F.toMWG hfin h0 u).avail (F.toMWGInfoSet hfin h0 u i S).1 := by
  have e := F.actionsAt_info (F.infoSet_rep S).1
  rw [(F.infoSet_rep S).2] at e
  rw [e, mem_toMWG_avail, toMWGInfoSet_val]
  rfl

/-- **Definition 203.1** (O&R, p. 203) and MWG's Definition 7.D.1 agree: the pure strategies of
`i` correspond to the pure strategies of the MWG tree. -/
noncomputable def toMWGStrategy (i : N) :
    F.PureStrategy i ≃ (F.toMWG hfin h0 u).PureStrategy i :=
  Equiv.piCongr (F.toMWGInfoSet hfin h0 u i) fun S =>
    Equiv.subtypeEquivRight fun a => F.actionsAt_iff_avail hfin h0 u S a

/-- The MWG pure strategy corresponding to `s` takes, at the information set of the node of a
history `h` of `i`, the action `s` prescribes after `h`. -/
theorem toMWGStrategy_info {i : N} (s : F.PureStrategy i) {h : List A}
    (hm : MovesAt F.base i h) (k : (F.toMWG hfin h0 u).InfoSetOf i)
    (hk : k.1 = (F.toMWG hfin h0 u).info h.reverse) :
    (F.toMWGStrategy hfin h0 u i s k).1 = (F.toHistStrategy s ⟨h, hm⟩).1 := by
  have e : k = F.toMWGInfoSet hfin h0 u i (F.infoOf hm) := by
    apply Subtype.ext
    rw [hk, F.toMWG_info_reverse hfin h0 u hm.1]
    apply Subtype.ext
    change rep (F.cell h) = rep (F.info h)
    rw [F.cell_of_movesAt hm]
  subst e
  simp only [toMWGStrategy, Equiv.piCongr_apply_apply, Equiv.subtypeEquivRight_apply_coe]
  rfl

/-! ### Perfect recall through the bridge -/

theorem toMWG_noAbsentMindedness_iff :
    (F.toMWG hfin h0 u).NoAbsentMindedness ↔ F.NoAbsentMindedness := by
  constructor
  · intro hM i h hm h' hh' hp
    by_contra hne
    have hm' := F.info_movesAt i h hm h' hh'
    have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    have hd' := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm'.1
    refine hM _ hd.1 _ hd'.1 hd.2 hd'.2 ?_ ⟨List.reverse_suffix.mpr hp, fun e => hne ?_⟩
    · rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hm'.1, F.cell_of_movesAt hm, F.cell_of_movesAt hm',
        F.info_eq i h hm h' hh']
    · simpa using e
  · intro hNA x hx x' hx' hb hb' he ⟨hs, hne⟩
    obtain ⟨h, rfl⟩ : ∃ h, x = h.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    obtain ⟨h', rfl⟩ : ∃ h', x' = h'.reverse := ⟨x'.reverse, (List.reverse_reverse x').symm⟩
    have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx, hb⟩
    have hn' := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx', hb'⟩
    rw [F.toMWG_info_eq_iff hfin h0 u hn hn'] at he
    have hmem : h' ∈ F.cell h := by
      rw [he]
      exact F.mem_cell hn'
    rcases F.nonterminal_cases hn with ⟨i, hm⟩ | hc
    · rw [F.cell_of_movesAt hm] at hmem
      exact hne (congrArg List.reverse (hNA i h hm h' hmem (List.reverse_suffix.mp hs)))
    · rw [F.cell_of_chance hc] at hmem
      exact hne (congrArg List.reverse (Set.mem_singleton_iff.mp hmem).symm)

theorem toMWG_recallFor_iff (i : N) :
    (F.toMWG hfin h0 u).RecallFor i ↔ F.RecallFor i := by
  constructor
  · intro hM h hm h' hh' p a hpa hp
    have hm' := F.info_movesAt i h hm h' hh'
    have hd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm.1
    have hd' := (F.toMWG_isDecision_reverse hfin h0 u).mpr hm'.1
    have hpd := (F.toMWG_isDecision_reverse hfin h0 u).mpr hp.1
    have hsuf : a :: p.reverse <:+ h.reverse := by
      rw [← List.reverse_concat']
      exact List.reverse_suffix.mpr hpa
    obtain ⟨y', hy', hsuf', hinfo⟩ := hM _ hd.1 _ hd'.1 hd.2 hd'.2
      (by rw [F.toMWG_player_info hfin h0 u hm.1]; exact hm.2)
      (by rw [F.toMWG_info_eq_iff hfin h0 u hm.1 hm'.1, F.cell_of_movesAt hm,
        F.cell_of_movesAt hm', F.info_eq i h hm h' hh'])
      _ hpd.1 a hsuf (by rw [F.toMWG_player_info hfin h0 u hp.1]; exact hp.2)
    obtain ⟨p', rfl⟩ : ∃ p', y' = p'.reverse := ⟨y'.reverse, (List.reverse_reverse y').symm⟩
    have hp'a : p' ++ [a] <+: h' := by
      rw [← List.reverse_concat'] at hsuf'
      exact List.reverse_suffix.mp hsuf'
    have hp'n : F.base.form.IsNonterminal p' :=
      (F.toMWG_isDecision_reverse hfin h0 u).mp
        ((F.toMWG hfin h0 u).isDecision_of_cons_mem
          ((F.toMWG hfin h0 u).mem_of_suffix hsuf' hd'.1))
    rw [F.toMWG_info_eq_iff hfin h0 u hp'n hp.1, F.cell_of_movesAt hp] at hinfo
    refine ⟨p', hp'a, ?_⟩
    rw [← hinfo]
    exact F.mem_cell hp'n
  · intro hR x hx x' hx' hb hb' hpl he y hy a hya hpy
    obtain ⟨h, rfl⟩ : ∃ h, x = h.reverse := ⟨x.reverse, (List.reverse_reverse x).symm⟩
    obtain ⟨h', rfl⟩ : ∃ h', x' = h'.reverse := ⟨x'.reverse, (List.reverse_reverse x').symm⟩
    obtain ⟨p, rfl⟩ : ∃ p, y = p.reverse := ⟨y.reverse, (List.reverse_reverse y).symm⟩
    have hn := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx, hb⟩
    have hn' := (F.toMWG_isDecision_reverse hfin h0 u).mp ⟨hx', hb'⟩
    have hm : MovesAt F.base i h := ⟨hn, by rw [← F.toMWG_player_info hfin h0 u hn]; exact hpl⟩
    rw [F.toMWG_info_eq_iff hfin h0 u hn hn', F.cell_of_movesAt hm] at he
    have hh' : h' ∈ F.info h := by
      rw [he]
      exact F.mem_cell hn'
    have hpa : p ++ [a] <+: h := by
      rw [← List.reverse_concat'] at hya
      exact List.reverse_suffix.mp hya
    have hpH : p ++ [a] ∈ F.base.form.H := F.base.form.mem_of_prefix_mem hpa hn.1
    have hpn : F.base.form.IsNonterminal p := ⟨F.base.form.mem_of_append_mem _ _ hpH, a, hpH⟩
    have hp : MovesAt F.base i p :=
      ⟨hpn, by rw [← F.toMWG_player_info hfin h0 u hpn]; exact hpy⟩
    obtain ⟨p', hp'a, hp'i⟩ := hR h hm h' hh' p a hpa hp
    have hp'm := F.info_movesAt i p hp p' hp'i
    refine ⟨p'.reverse, (F.mem_toMWG_nodes hfin h0 u).mpr (by simpa using hp'm.1.1), ?_, ?_⟩
    · rw [← List.reverse_concat']
      exact List.reverse_suffix.mpr hp'a
    · rw [F.toMWG_info_eq_iff hfin h0 u hp'm.1 hpn, F.cell_of_movesAt hp'm, F.cell_of_movesAt hp,
        F.info_eq i p hp p' hp'i]

/-- **Definition 203.3** (O&R, p. 203) and MWG's perfect recall (footnote 1, p. 224) agree: a
finite game form has perfect recall in O&R's sense (equal experience records) iff its MWG tree
satisfies MWG's `PerfectRecall` (no information set crossed twice, and condition (ii) for every
player). -/
theorem hasPerfectRecall_iff_toMWG :
    F.HasPerfectRecall ↔ (F.toMWG hfin h0 u).PerfectRecall := by
  rw [hasPerfectRecall_iff, MWG.NoncooperativeGames.ExtensiveForm.PerfectRecall,
    toMWG_noAbsentMindedness_iff]
  simp only [toMWG_recallFor_iff]

/-- Kuhn's theorem through the bridge (MWG `kuhn_theorem`, not re-proved): in a finite game form
with perfect recall (Definition 203.3), for every player `i` of the MWG tree of `F` every
behaviour strategy has a realization-equivalent mixed strategy and every mixed strategy has a
realization-equivalent behaviour strategy. -/
theorem toMWG_kuhn [DecidableEq N] [Finite N] (hPR : F.HasPerfectRecall) (i : N) :
    (∀ β : F.BridgeLabel hfin → A → ℝ, (F.toMWG hfin h0 u).IsBehaviorStrategy i β →
      ∃ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ,
        MWG.NoncooperativeGames.IsMixedStrategy σ ∧
          (F.toMWG hfin h0 u).RealizationEquivalent i σ β) ∧
    (∀ σ : (F.toMWG hfin h0 u).PureStrategy i → ℝ, MWG.NoncooperativeGames.IsMixedStrategy σ →
      ∃ β : F.BridgeLabel hfin → A → ℝ, (F.toMWG hfin h0 u).IsBehaviorStrategy i β ∧
        (F.toMWG hfin h0 u).RealizationEquivalent i σ β) :=
  (F.toMWG hfin h0 u).kuhn_theorem ((F.hasPerfectRecall_iff_toMWG hfin h0 u).mp hPR) i

end ImperfectGameForm

/-! ### Examples: Figures 202.1 and 203.1 -/


theorem fig202_1_info_nil : fig202_1Form.info [] = {[]} := by
  ext x
  simp [mem_info_ofLists, fig202_1Info]

theorem fig202_1_info_LA : fig202_1Form.info [0, 2] = {[0, 2], [0, 3]} := by
  ext x
  simp [mem_info_ofLists, fig202_1Info]

theorem fig202_1_info_LB : fig202_1Form.info [0, 3] = {[0, 2], [0, 3]} := by
  ext x
  simp [mem_info_ofLists, fig202_1Info]

/-- Player 1's experience record after `(L, a)`, for `a = A` (`2`) or `B` (`3`). -/
theorem fig202_1_experience_L {a : Fin 6} (ha : a = 2 ∨ a = 3) :
    fig202_1Form.experience 0 [0, a] = [Sum.inl {[]}, Sum.inr 0, Sum.inl {[0, 2], [0, 3]}] := by
  classical
  have m0 : MovesAt fig202_1Form.base 0 [] := fig202_1_movesAt_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have m1 : ¬ MovesAt fig202_1Form.base 0 [0] := fun h => by
    rcases fig202_1_movesAt_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp_all
  have m2 : MovesAt fig202_1Form.base 0 [0, a] := by
    rcases ha with rfl | rfl
    · exact fig202_1_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact fig202_1_movesAt_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have e2 : fig202_1Form.info [0, a] = {[0, 2], [0, 3]} := by
    rcases ha with rfl | rfl
    · exact fig202_1_info_LA
    · exact fig202_1_info_LB
  obtain ⟨-, e1⟩ := fig202_1Form.exercise_203_2 0 [] 0
  obtain ⟨ex0, e2'⟩ := fig202_1Form.exercise_203_2 0 [0] a
  simp only [List.nil_append, List.cons_append] at e1 e2'
  rw [e2', e1, ex0]
  simp [m0, m1, m2, fig202_1_info_nil, e2]

/-- **Claim** (O&R, §11.1.3, p. 203). In the game of Figure 202.1,
`X₁((L, A)) = ({∅}, L, {(L, A), (L, B)})`. (The book prints `∅` for the first entry, which is
the information set `{∅}` of player 1.) -/
theorem claim_11_1_f :
    fig202_1Form.experience 0 [0, 2] = [Sum.inl {[]}, Sum.inr 0, Sum.inl {[0, 2], [0, 3]}] :=
  fig202_1_experience_L (Or.inl rfl)

/-- **Claim** (O&R, §11.1.3, p. 203). The game of Figure 202.1 has perfect recall. -/
theorem claim_11_1_g : fig202_1Form.HasPerfectRecall := by
  intro i h h' hm hh'
  rw [mem_info_ofLists] at hh'
  rcases fig202_1_movesAt_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : h' = [] := by simpa [fig202_1Info] using hh'
    rfl
  · obtain rfl : h' = [0] := by simpa [fig202_1Info] using hh'
    rfl
  · rcases (by simpa [fig202_1Info] using hh' : h' = [0, 2] ∨ h' = [0, 3]) with rfl | rfl
    · rfl
    · rw [fig202_1_experience_L (Or.inl rfl), fig202_1_experience_L (Or.inr rfl)]
  · rcases (by simpa [fig202_1Info] using hh' : h' = [0, 2] ∨ h' = [0, 3]) with rfl | rfl
    · rw [fig202_1_experience_L (Or.inl rfl), fig202_1_experience_L (Or.inr rfl)]
    · rfl

/-- **Claim** (O&R, §11.1.3, pp. 203-204). The left game form of Figure 203.1 (= Figure 214.1)
does not have perfect recall: the empty history and `(a)` lie in one information set, so the
player does not know whether she has already made a choice. -/
theorem claim_11_1_h :
    [0] ∈ fig214_1Form.info [] ∧ ¬ fig214_1Form.HasPerfectRecall := by
  have hmem : [0] ∈ fig214_1Form.info [] := mem_info_ofLists.mpr (by decide)
  refine ⟨hmem, fun hPR => ?_⟩
  have := ImperfectGameForm.HasPerfectRecall.noAbsentMindedness _ hPR () []
    (fig214_1_movesAt_iff.mpr (Or.inl rfl)) [0] hmem List.nil_prefix
  simp at this

/-- **Claim** (O&R, §11.1.3, pp. 203-204). The middle game form of Figure 203.1 does not have
perfect recall: after chance's move `0` the player is informed (`{(0)}` is an information set)
and chooses `1`, but at her information set `{(0, 1), (1, 0)}` she no longer knows chance's
move. -/
theorem claim_11_1_i :
    fig203_1MidForm.info [0] = {[0]} ∧ [1, 0] ∈ fig203_1MidForm.info [0, 1] ∧
      ¬ fig203_1MidForm.HasPerfectRecall := by
  have e0 : fig203_1MidForm.info [0] = {[0]} := by
    ext x
    simp [mem_info_ofLists, fig203_1MidInfo]
  have hmem : [1, 0] ∈ fig203_1MidForm.info [0, 1] := mem_info_ofLists.mpr (by decide)
  refine ⟨e0, hmem, fun hPR => ?_⟩
  obtain ⟨p', hp', hpi⟩ := ImperfectGameForm.HasPerfectRecall.recallFor _ hPR () [0, 1]
    (fig203_1Mid_movesAt_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) [1, 0] hmem [0] 1
    (List.prefix_refl _) (fig203_1Mid_movesAt_iff.mpr (Or.inl rfl))
  rw [e0, Set.mem_singleton_iff] at hpi
  subst hpi
  exact absurd hp' (by decide)

/-- **Claim** (O&R, §11.1.3, pp. 203-204). The right game form of Figure 203.1 does not have
perfect recall: at her information set `{(0), (1)}` the player does not remember the action
she took at the start. -/
theorem claim_11_1_j :
    [1] ∈ fig203_1RightForm.info [0] ∧ ¬ fig203_1RightForm.HasPerfectRecall := by
  have hmem : [1] ∈ fig203_1RightForm.info [0] := mem_info_ofLists.mpr (by decide)
  refine ⟨hmem, fun hPR => ?_⟩
  obtain ⟨p', hp', hpi⟩ := ImperfectGameForm.HasPerfectRecall.recallFor _ hPR () [0]
    (fig203_1Right_movesAt_iff.mpr (Or.inr (Or.inl rfl))) [1] hmem [] 0
    (List.prefix_refl _) (fig203_1Right_movesAt_iff.mpr (Or.inl rfl))
  have : p' = [] := by simpa [mem_info_ofLists, fig203_1RightInfo] using hpi
  subst this
  exact absurd hp' (by decide)

end OR.ImperfectInformation
