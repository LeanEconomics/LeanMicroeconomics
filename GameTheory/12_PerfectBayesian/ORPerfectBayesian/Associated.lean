/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Basic
import ORSequentialEquilibrium.Assessment

/-!
# The extensive game associated with a Bayesian extensive game with observable actions

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 232: the extensive
game with imperfect information associated with a Bayesian extensive game with observable
actions (claim 12.3.b) and the relation between a candidate `((σᵢ), (µᵢ))` and an assessment
(claim 12.3.c).

## API notes

* The associated game is built for a BEGOA `G : BEGOA E.toSimultaneous Θ` whose game form has
  one mover per history (`E : ExtensiveGameForm N A`), as in every game of the chapter. Its
  actions are `AssocAct Θ A = (type profiles) ⊕ A`; its histories are `∅` and
  `assocHist θ h = (θ, h)` (`mem_assocExt`); chance moves at `∅` and draws `θ` with probability
  `∏ᵢ pᵢ(θᵢ)` (`assocBase`, `assocBase_chance`); the information set of `(θ, h)` for the mover
  `i = P(h)` is `I(θᵢ, h) = {(θ', h) : θ'ᵢ = θᵢ}` (`assocForm`, `info_assocHist`).
  `movesAt_assoc_iff`, `isChanceHistory_assoc_iff`, `assoc_append_mem` describe the game form;
  `assoc_finite`, `assoc_chanceFullSupport`, `assoc_hasPerfectRecall` give the hypotheses of
  project 11's results.
* `assocBehav G σ i` is the behavioral strategy `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` of the associated
  game (`behavAt_assocBehav`); `prodBelief G μ` is the belief system
  `µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µⱼ(h)(θⱼ)` (`prodBelief_assocHist`).

## Departures

* O&R's associated game has "imperfect information and simultaneous moves", which no
  definition of the book covers (Definition 200.1 has one mover per history). We build it for
  game forms with one mover per history; with simultaneous moves the movers would have to be
  sequentialised inside information sets (as project 11's `fig248sForm` does for one game).
  That general construction is OPEN (docs/corrections.md); no game of the chapter needs it.
* The perfect recall and the full support of chance (needed for sequential equilibria, project
  11) are not stated by O&R; they are proved here (`assoc_hasPerfectRecall`,
  `assoc_chanceFullSupport`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N A : Type*} {Θ : N → Type*}

/-- The actions of the associated game: chance's draw of a type profile, or an action of
`Γ`. -/
abbrev AssocAct (Θ : N → Type*) (A : Type*) : Type _ := ((i : N) → Θ i) ⊕ A

/-- The history `(θ, h)` of the associated game: chance draws `θ`, then `h` is played. -/
def assocHist (θ : (i : N) → Θ i) (h : List A) : List (AssocAct Θ A) :=
  Sum.inl θ :: h.map Sum.inr

theorem assocHist_inj {θ θ' : (i : N) → Θ i} {h h' : List A} :
    assocHist θ h = assocHist θ' h' ↔ θ = θ' ∧ h = h' := by
  simp only [assocHist, List.cons.injEq, Sum.inl.injEq,
    (List.map_injective_iff.mpr Sum.inr_injective).eq_iff]

theorem assocHist_append (θ : (i : N) → Θ i) (h : List A) (x : A) :
    assocHist θ h ++ [Sum.inr x] = assocHist θ (h ++ [x]) := by
  simp [assocHist]

theorem assocHist_nil (θ : (i : N) → Θ i) : assocHist θ ([] : List A) = [] ++ [Sum.inl θ] :=
  rfl

theorem filterMap_getRight_map (h : List A) :
    (h.map (Sum.inr : A → AssocAct Θ A)).filterMap Sum.getRight? = h := by
  induction h with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.filterMap_cons, Sum.getRight?_inr, ih]

/-! ### Claim 12.3.b: the associated extensive game -/

variable (E : ExtensiveGameForm N A) (Θ)

/-- The histories `{∅} ∪ (Θ × H)` of the associated game and its player function: chance
(`none`) at `∅`, `P(h)` after `(θ, h)`. -/
def assocExt : ExtensiveGameForm (Option N) (AssocAct Θ A) where
  H := {l | l = [] ∨ ∃ θ h, h ∈ E.H ∧ l = assocHist θ h}
  nil_mem := Or.inl rfl
  mem_of_append_mem l l' hm := by
    rcases hm with hm | ⟨θ, h, hh, hm⟩
    · exact Or.inl (List.append_eq_nil_iff.mp hm).1
    · rcases l with _ | ⟨a, l0⟩
      · exact Or.inl rfl
      · simp only [assocHist, List.cons_append, List.cons.injEq] at hm
        obtain ⟨rfl, hm⟩ := hm
        obtain ⟨h1, h2, rfl, e1, -⟩ := List.map_eq_append_iff.mp hm.symm
        exact Or.inr ⟨θ, h1, E.mem_of_append_mem h1 h2 hh, by rw [assocHist, e1]⟩
  player l := match l with
    | [] => none
    | _ :: t => some (E.player (t.filterMap Sum.getRight?))

variable {E Θ}

theorem mem_assocExt {l : List (AssocAct Θ A)} :
    l ∈ (assocExt Θ E).H ↔ l = [] ∨ ∃ θ h, h ∈ E.H ∧ l = assocHist θ h :=
  Iff.rfl

theorem assocHist_mem {θ : (i : N) → Θ i} {h : List A} :
    assocHist θ h ∈ (assocExt Θ E).H ↔ h ∈ E.H := by
  refine ⟨fun hm => ?_, fun hh => Or.inr ⟨θ, h, hh, rfl⟩⟩
  rcases hm with hm | ⟨θ', h', hh', hm⟩
  · simp [assocHist] at hm
  · rw [(assocHist_inj.mp hm).2]
    exact hh'

theorem assocExt_player (θ : (i : N) → Θ i) (h : List A) :
    (assocExt Θ E).player (assocHist θ h) = some (E.player h) := by
  change some (E.player ((h.map Sum.inr).filterMap Sum.getRight?)) = _
  rw [filterMap_getRight_map]

theorem assocExt_player_nil : (assocExt Θ E).player [] = none := rfl

/-- One more move after `(θ, h)` is a move `x` of `Γ` with `(h, x) ∈ H`. -/
theorem assoc_append_mem {θ : (i : N) → Θ i} {h : List A} {a : AssocAct Θ A} :
    assocHist θ h ++ [a] ∈ (assocExt Θ E).H ↔ ∃ x, a = Sum.inr x ∧ h ++ [x] ∈ E.H := by
  constructor
  · rintro (hm | ⟨θ', h', hh', hm⟩)
    · simp [assocHist] at hm
    · simp only [assocHist, List.cons_append, List.cons.injEq] at hm
      obtain ⟨-, hm⟩ := hm
      obtain ⟨h1, h2, rfl, e1, e2⟩ := List.map_eq_append_iff.mp hm.symm
      have e1' : h1 = h := (List.map_injective_iff.mpr Sum.inr_injective) e1
      subst e1'
      obtain ⟨x, rfl, rfl⟩ := List.map_eq_singleton_iff.mp e2
      exact ⟨x, rfl, hh'⟩
  · rintro ⟨x, rfl, hx⟩
    exact Or.inr ⟨θ, h ++ [x], hx, assocHist_append θ h x⟩

theorem assoc_isNonterminal_iff {θ : (i : N) → Θ i} {h : List A} :
    (assocExt Θ E).IsNonterminal (assocHist θ h) ↔ E.IsNonterminal h := by
  rw [ExtensiveGameForm.isNonterminal_iff, ExtensiveGameForm.isNonterminal_iff]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨x, -, hx⟩ := assoc_append_mem.mp ha
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨Sum.inr x, assoc_append_mem.mpr ⟨x, rfl, hx⟩⟩

theorem assoc_isFiniteTerminal_iff {θ : (i : N) → Θ i} {h : List A} :
    (assocExt Θ E).IsFiniteTerminal (assocHist θ h) ↔ E.IsFiniteTerminal h := by
  constructor
  · rintro ⟨hm, hno⟩
    exact ⟨assocHist_mem.mp hm, fun x hx => hno (Sum.inr x) (assoc_append_mem.mpr ⟨x, rfl, hx⟩)⟩
  · rintro ⟨hm, hno⟩
    refine ⟨assocHist_mem.mpr hm, fun a ha => ?_⟩
    obtain ⟨x, -, hx⟩ := assoc_append_mem.mp ha
    exact hno x hx

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]

/-- The joint prior `∏ᵢ pᵢ(θᵢ)` as a probability mass function on the type profiles. -/
noncomputable def priorPMF {X : Type*} {B : N → Type*} {F : SimultaneousGameForm N X B}
    (G : BEGOA F Θ) : PMF ((i : N) → Θ i) :=
  PMF.ofFintype (fun θ => ENNReal.ofReal (G.jointPrior θ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ => (G.jointPrior_pos θ).le, G.jointPrior_sum,
      ENNReal.ofReal_one])

/-- The associated game form with chance moves: chance draws the type profile `θ` at `∅` with
probability `∏ᵢ pᵢ(θᵢ)`. -/
noncomputable def assocBase (G : BEGOA E.toSimultaneous Θ) : ChanceGameForm N (AssocAct Θ A) where
  form := assocExt Θ E
  chance _ _ := (priorPMF G).map Sum.inl
  chance_mem h hc a ha := by
    have hh : h = [] := by
      rcases hc.1.1 with rfl | ⟨θ, g, -, rfl⟩
      · rfl
      · have := hc.2
        rw [assocExt_player] at this
        exact absurd this (Option.some_ne_none _)
    subst hh
    obtain ⟨θ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr ha)
    exact Or.inr ⟨θ, [], E.nil_mem, rfl⟩

variable (G : BEGOA E.toSimultaneous Θ)

omit [Fintype N] [DecidableEq N] in
include G in
/-- Every type profile exists (the type sets are nonempty). -/
theorem nonempty_profiles : Nonempty ((i : N) → Θ i) :=
  ⟨fun i => Classical.choice (Fintype.card_pos_iff.mp (G.card_types_pos i))⟩

/-- Player `i` moves after the history `l` of the associated game iff `l = (θ, h)` with `h` a
nonterminal history of `Γ` and `P(h) = i`. -/
theorem movesAt_assoc_iff {i : N} {l : List (AssocAct Θ A)} :
    MovesAt (assocBase G) i l ↔
      ∃ θ h, l = assocHist θ h ∧ E.IsNonterminal h ∧ E.player h = i := by
  constructor
  · rintro ⟨hn, hp⟩
    rcases hn.1 with rfl | ⟨θ, h, -, rfl⟩
    · have h2 : (none : Option N) = some i := hp
      exact absurd h2.symm (Option.some_ne_none i)
    · refine ⟨θ, h, rfl, assoc_isNonterminal_iff.mp hn, ?_⟩
      have hp' : (assocExt Θ E).player (assocHist θ h) = some i := hp
      rw [assocExt_player] at hp'
      exact Option.some_injective _ hp'
  · rintro ⟨θ, h, rfl, hn, rfl⟩
    exact ⟨assoc_isNonterminal_iff.mpr hn, assocExt_player θ h⟩

/-- Chance moves exactly at `∅`. -/
theorem isChanceHistory_assoc_iff {l : List (AssocAct Θ A)} :
    (assocBase G).IsChanceHistory l ↔ l = [] := by
  constructor
  · rintro ⟨hn, hp⟩
    rcases hn.1 with rfl | ⟨θ, h, -, rfl⟩
    · rfl
    · have hp' : (assocExt Θ E).player (assocHist θ h) = none := hp
      rw [assocExt_player] at hp'
      exact absurd hp' (Option.some_ne_none _)
  · rintro rfl
    obtain ⟨θ⟩ := nonempty_profiles G
    exact ⟨⟨Or.inl rfl, Sum.inl θ, Or.inr ⟨θ, [], E.nil_mem, rfl⟩⟩, rfl⟩

/-- **Claim** (O&R, §12.3, p. 232). The *extensive game associated with* the Bayesian
extensive game with observable actions `G`: histories `{∅} ∪ (Θ × H)`, chance draws `θ` at `∅`
with probability `∏ᵢ pᵢ(θᵢ)`, and the information set of `(θ, h)` for the player `i = P(h)` is
`I(θᵢ, h) = {((θᵢ, θ'₋ᵢ), h) : θ'₋ᵢ ∈ Θ₋ᵢ}`. -/
noncomputable def assocForm : ImperfectGameForm N (AssocAct Θ A) where
  base := assocBase G
  info l := {l' | ∃ θ θ' h, l = assocHist θ h ∧ l' = assocHist θ' h ∧
    θ' (E.player h) = θ (E.player h)}
  mem_info i l hm := by
    obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
    exact ⟨θ, θ, h, rfl, rfl, rfl⟩
  info_movesAt i l hm l' hl' := by
    obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨θa, θb, g, e, rfl, -⟩ := hl'
    obtain ⟨-, rfl⟩ := assocHist_inj.mp e
    exact (movesAt_assoc_iff G).mpr ⟨θb, h, rfl, hn, hp⟩
  info_eq i l hm l' hl' := by
    obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨θa, θb, g, e, rfl, hb⟩ := hl'
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    ext l''
    constructor
    · rintro ⟨θc, θd, g', e', rfl, hd⟩
      obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e'
      exact ⟨θ, θd, h, rfl, rfl, hd.trans hb⟩
    · rintro ⟨θc, θd, g', e', rfl, hd⟩
      obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e'
      exact ⟨θb, θd, h, rfl, rfl, hd.trans hb.symm⟩
  info_actions i l hm l' hl' a := by
    obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨θa, θb, g, e, rfl, -⟩ := hl'
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    exact assoc_append_mem.trans assoc_append_mem.symm

theorem assocForm_base : (assocForm G).base = assocBase G := rfl

theorem mem_info_assoc {θ θ' : (i : N) → Θ i} {h : List A} :
    assocHist θ' h ∈ (assocForm G).info (assocHist θ h) ↔ θ' (E.player h) = θ (E.player h) := by
  constructor
  · rintro ⟨θa, θb, g, e, e', hb⟩
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    obtain ⟨rfl, -⟩ := assocHist_inj.mp e'
    exact hb
  · intro hb
    exact ⟨θ, θ', h, rfl, rfl, hb⟩

/-- The information set `I(θᵢ, h)`: the histories `(θ', h)` with `θ'ᵢ = θᵢ`, `i = P(h)`. -/
theorem info_assocHist (θ : (i : N) → Θ i) (h : List A) :
    (assocForm G).info (assocHist θ h) =
      (fun θ' => assocHist θ' h) '' {θ' | θ' (E.player h) = θ (E.player h)} := by
  ext l
  constructor
  · rintro ⟨θa, θb, g, e, rfl, hb⟩
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    exact ⟨θb, hb, rfl⟩
  · rintro ⟨θ', hb, rfl⟩
    exact (mem_info_assoc G).mpr hb

open Classical in
/-- `|I(θᵢ, h)| = |Θ₋ᵢ| = ∏_{j ≠ i} |Θⱼ|`. -/
theorem ncard_info_assoc (θ : (i : N) → Θ i) (h : List A) :
    ((assocForm G).info (assocHist θ h)).ncard =
      ∏ j ∈ Finset.univ.erase (E.player h), Fintype.card (Θ j) := by
  rw [info_assocHist, Set.ncard_image_of_injective _ fun θ₁ θ₂ e => (assocHist_inj.mp e).1]
  have hs : {θ' : (j : N) → Θ j | θ' (E.player h) = θ (E.player h)} =
      ↑(Finset.univ.filter fun θ' : (j : N) → Θ j => θ' (E.player h) = θ (E.player h)) := by
    ext
    simp
  rw [hs, Set.ncard_coe_finset]
  have key : ((Finset.univ.filter fun θ' : (j : N) → Θ j =>
      θ' (E.player h) = θ (E.player h)).card : ℝ) =
      ∏ j ∈ Finset.univ.erase (E.player h), (Fintype.card (Θ j) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have := sum_ite_prod_erase (fun j (_ : Θ j) => (1 : ℝ)) (E.player h) (θ (E.player h))
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun θ' _ => by split_ifs <;> simp
  exact_mod_cast key

/-- The chance move at `∅` draws `θ` with probability `∏ᵢ pᵢ(θᵢ)`. -/
theorem assocBase_chance (hc : (assocBase G).IsChanceHistory []) (θ : (i : N) → Θ i) :
    (assocBase G).chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ) := by
  change ((priorPMF G).map Sum.inl) (Sum.inl θ) = _
  rw [PMF.map_apply, tsum_eq_single θ]
  · simp [priorPMF]
  · intro θ' hne
    simp [Ne.symm hne]

/-- **Claim** (O&R, §12.3, p. 232). The associated extensive game: its histories are
`{∅} ∪ (Θ × H)`; chance draws the type profile `θ` at `∅` with probability `∏ᵢ pᵢ(θᵢ)`; player
`i` moves after `(θ, h)` iff `P(h) = i`; the information set containing `(θ, h)` is
`I(θᵢ, h) = {((θᵢ, θ'₋ᵢ), h)}`, which has `|Θ₋ᵢ| = ∏_{j ≠ i} |Θⱼ|` members. -/
theorem claim_12_3_b :
    (∀ l, l ∈ (assocForm G).base.form.H ↔ l = [] ∨ ∃ θ h, h ∈ E.H ∧ l = assocHist θ h) ∧
    (∀ hc θ, (assocForm G).base.chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ)) ∧
    (∀ i l, MovesAt (assocForm G).base i l ↔
      ∃ θ h, l = assocHist θ h ∧ E.IsNonterminal h ∧ E.player h = i) ∧
    (∀ θ h, (assocForm G).info (assocHist θ h) =
      (fun θ' => assocHist θ' h) '' {θ' | θ' (E.player h) = θ (E.player h)}) ∧
    ∀ θ h, ((assocForm G).info (assocHist θ h)).ncard =
      ∏ j ∈ Finset.univ.erase (E.player h), Fintype.card (Θ j) :=
  ⟨fun _ => Iff.rfl, assocBase_chance G, fun _ _ => movesAt_assoc_iff G, info_assocHist G,
    ncard_info_assoc G⟩

/-- The associated game is finite when `Γ` is. -/
theorem assoc_finite (hfin : E.H.Finite) : (assocForm G).base.form.H.Finite := by
  refine ((Set.finite_singleton []).union
    ((Set.finite_univ.prod hfin).image fun p : ((i : N) → Θ i) × List A =>
      assocHist p.1 p.2)).subset ?_
  rintro l (rfl | ⟨θ, h, hh, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨(θ, h), ⟨Set.mem_univ _, hh⟩, rfl⟩

/-- Chance moves of the associated game have full support (`pᵢ(θᵢ) > 0`; a hypothesis of
consistency in project 11). -/
theorem assoc_chanceFullSupport : ChanceFullSupport (assocForm G) := by
  intro h hc a ha
  have hh : h = [] := (isChanceHistory_assoc_iff G).mp hc
  subst hh
  rcases ha with ha | ⟨θ, g, -, e⟩
  · simp at ha
  · have e' : [a] = assocHist θ g := e
    rcases g with _ | ⟨x, g⟩
    · simp only [assocHist, List.map_nil, List.cons.injEq, and_true] at e'
      subst e'
      change (assocBase G).chance [] hc (Sum.inl θ) ≠ 0
      rw [assocBase_chance G hc θ]
      exact (ENNReal.ofReal_pos.mpr (G.jointPrior_pos θ)).ne'
    · simp [assocHist] at e'

/-- The record of a player's past moves along `(θ, h)` depends on `θ` only through the
player's own type. -/
theorem past_assocHist {i : N} {θ θ' : (j : N) → Θ j} (hθ : θ i = θ' i) (h : List A) :
    (assocForm G).past i (assocHist θ h) = (assocForm G).past i (assocHist θ' h) := by
  induction h using List.reverseRecOn with
  | nil =>
    have hn : ¬ MovesAt (assocForm G).base i [] := fun hm => by
      have h2 : (none : Option N) = some i := hm.2
      exact absurd h2.symm (Option.some_ne_none i)
    rw [assocHist_nil, assocHist_nil, (assocForm G).past_append_singleton_of_not hn,
      (assocForm G).past_append_singleton_of_not hn]
  | append_singleton h x ih =>
    rw [← assocHist_append, ← assocHist_append]
    by_cases hm : MovesAt (assocForm G).base i (assocHist θ h)
    · obtain ⟨θa, g, e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
      have eg : h = g := (assocHist_inj.mp e).2
      subst eg
      have hm' : MovesAt (assocForm G).base i (assocHist θ' h) :=
        (movesAt_assoc_iff G).mpr ⟨θ', h, rfl, hn, hp⟩
      rw [(assocForm G).past_append_singleton_of_movesAt hm,
        (assocForm G).past_append_singleton_of_movesAt hm', ih]
      have hmem : assocHist θ' h ∈ (assocForm G).info (assocHist θ h) :=
        (mem_info_assoc G).mpr (by rw [hp]; exact hθ.symm)
      rw [(assocForm G).info_eq i _ hm _ hmem]
    · have hm' : ¬ MovesAt (assocForm G).base i (assocHist θ' h) := fun hm' => by
        obtain ⟨θa, g, e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm'
        have eg : h = g := (assocHist_inj.mp e).2
        subst eg
        exact hm ((movesAt_assoc_iff G).mpr ⟨θ, h, rfl, hn, hp⟩)
      rw [(assocForm G).past_append_singleton_of_not hm,
        (assocForm G).past_append_singleton_of_not hm', ih]

/-- The associated game has perfect recall (Definition 203.3): the histories `(θ, h)` and
`(θ', h)` of `I(θᵢ, h)` give player `i` the same experience. Not stated by O&R; needed for
project 11's results. -/
theorem assoc_hasPerfectRecall : (assocForm G).HasPerfectRecall := by
  intro i l l' hm hl'
  rw [(assocForm G).experience_eq_iff_past hm hl']
  obtain ⟨θ, h, rfl, -, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨θa, θb, g, e, rfl, hb⟩ := hl'
  obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
  rw [hp] at hb
  exact past_assocHist G hb.symm h

/-! ### Claim 12.3.c: candidates and assessments -/

/-- A representative `(θ, h)` of an information set of the associated game. -/
noncomputable def infoRep {i : N} (S : (assocForm G).InfoSet i) : ((j : N) → Θ j) × List A :=
  (((movesAt_assoc_iff G).mp S.2.choose_spec.1).choose,
    ((movesAt_assoc_iff G).mp S.2.choose_spec.1).choose_spec.choose)

/-- The representative of `I(θᵢ, h)` has history `h` and `i`'s type `θᵢ`. -/
theorem infoRep_infoOf {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    (infoRep G ((assocForm G).infoOf hm)).2 = h ∧
      (infoRep G ((assocForm G).infoOf hm)).1 i = θ i := by
  have hp : E.player h = i := by
    obtain ⟨θa, g, e, -, hp⟩ := (movesAt_assoc_iff G).mp hm
    rw [(assocHist_inj.mp e).2]
    exact hp
  have hspec := ((assocForm G).infoOf hm).2.choose_spec
  have hrep := ((movesAt_assoc_iff G).mp hspec.1).choose_spec.choose_spec
  have hmem := (assocForm G).mem_info i _ hspec.1
  rw [hspec.2, hrep.1] at hmem
  change _ ∈ (assocForm G).info (assocHist θ h) at hmem
  rw [info_assocHist] at hmem
  obtain ⟨θ', hθ', e'⟩ := hmem
  obtain ⟨e1, e2⟩ := assocHist_inj.mp e'
  have h3 : θ' i = θ i := by
    have h4 : θ' (E.player h) = θ (E.player h) := hθ'
    rw [← hp]
    exact h4
  refine ⟨e2.symm, ?_⟩
  have h5 : (infoRep G ((assocForm G).infoOf hm)).1 =
      ((movesAt_assoc_iff G).mp hspec.1).choose := rfl
  rw [h5, ← e1]
  exact h3

/-- The behavioral strategy of player `i` in the associated game given by the type-indexed
strategies `σᵢ`: `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` (O&R, p. 232). -/
noncomputable def assocBehav (σ : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    (assocForm G).InfoSet i → AssocAct Θ A → ℝ :=
  fun S a => Sum.elim (fun _ => 0) (fun b => σ i ((infoRep G S).1 i) (infoRep G S).2 b) a

/-- `βᵢ(θ, h)(x) = σᵢ(θᵢ)(h)(x)`. -/
theorem behavAt_assocBehav (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {θ : (j : N) → Θ j} {h : List A} (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (x : A) : (assocForm G).behavAt (assocBehav G σ i) hm (Sum.inr x) = σ i (θ i) h x := by
  obtain ⟨h1, h2⟩ := infoRep_infoOf G hm
  simp only [ImperfectGameForm.behavAt, assocBehav, Sum.elim_inr, h1, h2]

theorem behavAt_assocBehav_inl (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    {l : List (AssocAct Θ A)} (hm : MovesAt (assocForm G).base i l) (θ' : (j : N) → Θ j) :
    (assocForm G).behavAt (assocBehav G σ i) hm (Sum.inl θ') = 0 :=
  rfl

/-- `A(I(θᵢ, h))` consists of the moves `x ∈ A(h)` of `Γ`. -/
theorem mem_actionsAt_assoc {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) {a : AssocAct Θ A} :
    a ∈ (assocForm G).actionsAt ((assocForm G).info (assocHist θ h)) ↔
      ∃ x, a = Sum.inr x ∧ h ++ [x] ∈ E.H := by
  rw [(assocForm G).actionsAt_info hm]
  exact assoc_append_mem

/-- Every information set of `i` is `I(θᵢ, h)` for a nonterminal `h` with `P(h) = i`. -/
theorem exists_infoSet_assoc {i : N} (S : (assocForm G).InfoSet i) :
    ∃ θ h, ∃ hm : MovesAt (assocForm G).base i (assocHist θ h),
      S = (assocForm G).infoOf hm ∧ E.IsNonterminal h ∧ E.player h = i := by
  obtain ⟨l, hl, rfl⟩ := exists_eq_infoOf S
  obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hl
  exact ⟨θ, h, hl, rfl, hn, hp⟩

/-- **Claim** (O&R, §12.3, p. 232), strategies. `assocBehav G σ i` is a behavioral strategy of
the associated game iff every `σᵢ(θᵢ)` is a behavioral strategy of `i` in `Γ`. -/
theorem isBehavioral_assocBehav [Fintype A] (σ : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    (assocForm G).IsBehavioral i (assocBehav G σ i) ↔
      ∀ t, IsBehavStrategy E.toSimultaneous i (σ i t) := by
  constructor
  · intro hβ t h hn hi
    have hi' : i = E.player h := hi
    obtain ⟨θ0⟩ := nonempty_profiles G
    have hm : MovesAt (assocForm G).base i (assocHist (update θ0 i t) h) :=
      (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hi'.symm⟩
    obtain ⟨h0, h1, h2⟩ := hβ ((assocForm G).infoOf hm)
    have hv : ∀ x, assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inr x) = σ i t h x := by
      intro x
      have := behavAt_assocBehav G σ hm x
      rw [update_self] at this
      exact this
    have h3 : ∀ θ', assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inl θ') = 0 := fun _ => rfl
    refine ⟨fun x => by rw [← hv x]; exact h0 _, fun x hx => ?_, ?_⟩
    · rw [← hv x]
      refine h1 _ fun hmem => hx ?_
      obtain ⟨y, e, hy⟩ := (mem_actionsAt_assoc G hm).mp hmem
      obtain rfl := Sum.inr_injective e
      exact ⟨x, hy, rfl⟩
    · rw [Fintype.sum_sum_type] at h2
      simpa only [h3, hv, Finset.sum_const_zero, zero_add] using h2
  · intro hσ S
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    obtain ⟨h0, h1, h2⟩ := hσ (θ i) h hn hp.symm
    have hv : ∀ x, assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inr x) = σ i (θ i) h x :=
      fun x => behavAt_assocBehav G σ hm x
    have h3 : ∀ θ', assocBehav G σ i ((assocForm G).infoOf hm) (Sum.inl θ') = 0 := fun _ => rfl
    refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
    · rcases a with θ' | x
      · exact le_rfl
      · rw [hv]
        exact h0 x
    · rcases a with θ' | x
      · rfl
      · rw [hv]
        refine h1 x fun hx => ha ?_
        obtain ⟨y, hy, e⟩ := hx
        subst e
        exact (mem_actionsAt_assoc G hm).mpr ⟨y, rfl, hy⟩
    · rw [Fintype.sum_sum_type]
      simpa only [h3, hv, Finset.sum_const_zero, zero_add] using h2

open Classical in
/-- **Claim** (O&R, §12.3, p. 232), strategies. Every behavioral strategy of `i` in the
associated game is `assocBehav G σ i` for some type-indexed strategies `σᵢ`. -/
theorem exists_assocBehav [Fintype A] {i : N} (β : (assocForm G).InfoSet i → AssocAct Θ A → ℝ)
    (hβ : (assocForm G).IsBehavioral i β) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, assocBehav G σ i = β := by
  obtain ⟨θ0⟩ := nonempty_profiles G
  have hmk : ∀ (t : Θ i) (h : List A), E.IsNonterminal h ∧ E.player h = i →
      MovesAt (assocForm G).base i (assocHist (update θ0 i t) h) := fun t h hh =>
    (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hh.1, hh.2⟩
  let σi : Θ i → List A → A → ℝ := fun t h x =>
    if hh : E.IsNonterminal h ∧ E.player h = i then β ((assocForm G).infoOf (hmk t h hh))
      (Sum.inr x) else 0
  refine ⟨update (fun _ _ _ _ => 0) i σi, ?_⟩
  funext S a
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  rcases a with θ' | x
  · refine ((hβ ((assocForm G).infoOf hm)).2.1 _ fun hmem => ?_).symm
    obtain ⟨y, e, -⟩ := (mem_actionsAt_assoc G hm).mp hmem
    exact Sum.inl_ne_inr e
  · have e1 := behavAt_assocBehav G (update (fun _ _ _ _ => 0) i σi) hm x
    rw [update_self] at e1
    unfold ImperfectGameForm.behavAt at e1
    rw [e1]
    have hc : E.IsNonterminal h ∧ E.player h = i := ⟨hn, hp⟩
    simp only [σi, hc, and_self, ↓reduceDIte]
    congr 1
    apply Subtype.ext
    change (assocForm G).info _ = (assocForm G).info _
    refine (assocForm G).info_eq i _ hm _ ((mem_info_assoc G).mpr ?_)
    rw [hp, update_self]

/-- **Claim** (O&R, §12.3, p. 232), strategies. Two type-indexed profiles give player `i` the
same behavioral strategy of the associated game iff they agree at the nonterminal histories
of `Γ` after which `i` moves. -/
theorem assocBehav_eq_iff (σ σ' : (j : N) → Θ j → List A → A → ℝ) (i : N) :
    assocBehav G σ i = assocBehav G σ' i ↔
      ∀ t h, E.IsNonterminal h → E.player h = i → σ i t h = σ' i t h := by
  constructor
  · intro e t h hn hp
    obtain ⟨θ0⟩ := nonempty_profiles G
    have hm : MovesAt (assocForm G).base i (assocHist (update θ0 i t) h) :=
      (movesAt_assoc_iff G).mpr ⟨_, h, rfl, hn, hp⟩
    funext x
    have h1 := behavAt_assocBehav G σ hm x
    have h2 := behavAt_assocBehav G σ' hm x
    rw [update_self] at h1 h2
    rw [← h1, ← h2]
    unfold ImperfectGameForm.behavAt
    rw [e]
  · intro e
    funext S a
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    rcases a with θ' | x
    · rfl
    · have h1 := behavAt_assocBehav G σ hm x
      have h2 := behavAt_assocBehav G σ' hm x
      unfold ImperfectGameForm.behavAt at h1 h2
      rw [h1, h2, e (θ i) h hn hp]

/-- The belief system of the associated game given by the common beliefs `µ`:
`µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µⱼ(h)(θⱼ)` (O&R, p. 232). -/
noncomputable def prodBelief (μ : (j : N) → List A → Θ j → ℝ) :
    (i : N) → (assocForm G).InfoSet i → List (AssocAct Θ A) → ℝ :=
  fun i _ l => match l with
    | Sum.inl θ :: t => ∏ j ∈ Finset.univ.erase i, μ j (t.filterMap Sum.getRight?) (θ j)
    | _ => 0

theorem prodBelief_assocHist (μ : (j : N) → List A → Θ j → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List A) :
    prodBelief G μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ j h (θ j) := by
  simp only [prodBelief, assocHist, filterMap_getRight_map]

open Classical in
/-- The histories of `I(θᵢ, h)`, as a finite set. -/
theorem infoFinset_assoc [DecidableEq (List (AssocAct Θ A))] (hfin : E.H.Finite) {i : N}
    {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    infoFinset (assocForm G) (assoc_finite G hfin) ((assocForm G).info (assocHist θ h)) =
      (Finset.univ.filter fun θ' : (j : N) → Θ j => θ' i = θ i).image
        fun θ' => assocHist θ' h := by
  obtain ⟨θa, g, e, -, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
  ext l
  refine (mem_infoFinset (hfin := assoc_finite G hfin) ((assocForm G).infoOf hm)).trans ?_
  change l ∈ (assocForm G).info (assocHist θ h) ↔ _
  rw [info_assocHist, hp, Finset.mem_image]
  simp

/-- **Claim** (O&R, §12.3, p. 232), beliefs. The common beliefs `µⱼ(h)` (probability measures
at the nonterminal histories) give the belief system `∏_{j ≠ i} µⱼ(h)(θⱼ)` of the associated
game (Definition 222.1). -/
theorem isBeliefs_prodBelief (hfin : E.H.Finite) (μ : (j : N) → List A → Θ j → ℝ)
    (hμ : ∀ j h, E.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) :
    IsBeliefs (assocForm G) (assoc_finite G hfin) (prodBelief G μ) := by
  classical
  intro i S
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  refine ⟨fun l hl => ?_, ?_⟩
  · change l ∈ (assocForm G).info (assocHist θ h) at hl
    rw [info_assocHist] at hl
    obtain ⟨θ', -, rfl⟩ := hl
    rw [prodBelief_assocHist]
    exact Finset.prod_nonneg fun j _ => (hμ j h hn).1 _
  · change ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), prodBelief G μ i _ l = 1
    rw [infoFinset_assoc G hfin hm,
      Finset.sum_image fun θ₁ _ θ₂ _ e => (assocHist_inj.mp e).1]
    simp only [prodBelief_assocHist]
    rw [Finset.sum_filter, sum_ite_prod_erase (fun j => μ j h) i (θ i)]
    exact Finset.prod_eq_one fun j _ => (hμ j h hn).2

/-- **Claim** (O&R, §12.3, p. 232). A candidate `((σᵢ), (µᵢ))` for an equilibrium "is closely
related to an assessment" of the associated game: `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` (`assocBehav`) is a
behavioral strategy iff every `σᵢ(θᵢ)` is one; every behavioral strategy of the associated game
arises so; two candidates give the same `βᵢ` iff they agree where `i` moves; and the common
beliefs give the belief system `µ(I(θᵢ, h))((θ, h)) = ∏_{j ≠ i} µⱼ(h)(θⱼ)` (`prodBelief`). -/
theorem claim_12_3_c [Fintype A] (hfin : E.H.Finite) :
    (∀ (σ : (j : N) → Θ j → List A → A → ℝ) i, (assocForm G).IsBehavioral i (assocBehav G σ i) ↔
      ∀ t, IsBehavStrategy E.toSimultaneous i (σ i t)) ∧
    (∀ i (β : (assocForm G).InfoSet i → AssocAct Θ A → ℝ), (assocForm G).IsBehavioral i β →
      ∃ σ : (j : N) → Θ j → List A → A → ℝ, assocBehav G σ i = β) ∧
    (∀ (σ σ' : (j : N) → Θ j → List A → A → ℝ) i, assocBehav G σ i = assocBehav G σ' i ↔
      ∀ t h, E.IsNonterminal h → E.player h = i → σ i t h = σ' i t h) ∧
    (∀ μ : (j : N) → List A → Θ j → ℝ,
      (∀ j h, E.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1) →
        IsBeliefs (assocForm G) (assoc_finite G hfin) (prodBelief G μ)) ∧
    ∀ (μ : (j : N) → List A → Θ j → ℝ) i (S : (assocForm G).InfoSet i) θ h,
      prodBelief G μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ j h (θ j) :=
  ⟨isBehavioral_assocBehav G, fun _ β hβ => exists_assocBehav G β hβ, assocBehav_eq_iff G,
    isBeliefs_prodBelief G hfin, fun μ _ S θ h => prodBelief_assocHist G μ S θ h⟩

end OR.PerfectBayesian
