/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.SEtoPBEGeneral
import ORPerfectBayesian.BridgesGeneral
import ORPerfectBayesian.SEtoPBE

/-!
# The general associated game agrees with the one-mover associated game

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, pp. 231-234. For a
Bayesian extensive game with observable actions whose game form has one mover per history
(`G : BEGOA E.toSimultaneous Θ`, `|P(h)| = 1`), the sequentialised associated game `sqForm G`
of `ORPerfectBayesian.AssociatedGeneral` and O&R's associated game `assocForm G` of
`ORPerfectBayesian.Associated` describe the same game: the block of moves at `h` has one move,
followed by a deterministic (Dirac) assembly step of chance.

* `sqMovers_toSimultaneous` (`P(h)` is listed as `[P(h)]`), `sqHist_toSimultaneous_append`.
* The embedding `sqOfAssoc E` of the histories (`sqOfAssoc_assocHist`, `sqOfAssoc_mem`,
  `sqOfAssoc_injOn`), terminal histories (`isFiniteTerminal_sqOfAssoc_iff`,
  `sq_termSet_eq_image`), movers (`movesAt_sqOfAssoc_iff`); every other nonempty history of
  `sqForm G` is an assembly node with a Dirac chance move (`sq_mem_cases_toSimultaneous`).
* Information sets: `image_info_sqOfAssoc`, the bijection `sqInfoOfAssoc`
  (`sqInfoOfAssoc_bijective`, `sqInfoEquivAssoc`).
* Payoffs, strategies, beliefs: `liftPayoff_sqOfAssoc`, `sqProfile_sqInfoOfAssoc`,
  `sqBelief_sqOfAssoc`; outcomes and conditional expected payoffs: `behavOutcome_sqOfAssoc`,
  `condExpPayoff_sqOfAssoc`. `sq_agrees_assoc` collects them.
* The general results specialise: `isWeakPBE_of_isPBE_toSimultaneous`,
  `proposition_234_1_general_toSimultaneous`.
* Arbitrary assessments: `sqBehOfAssoc`/`assocBehOfSq` (strategies), `sqBelOfAssoc` (beliefs)
  transport behavioral strategies, completely mixed profiles, belief systems, path
  probabilities, outcomes, Bayes beliefs and conditional expected payoffs
  (`condExpPayoff_sqBehOfAssoc`); `isSeqEquilibrium_assoc_iff_sq`: `(β, µ)` is a sequential
  equilibrium of `assocForm G` iff its transport is one of `sqForm G`. Hence O&R's
  Proposition 234.1 for one mover per history (`proposition_234_1`) is a corollary of the
  general one (`proposition_234_1_of_general`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N A : Type*} {Θ : N → Type*} [Fintype N] {E : ExtensiveGameForm N A}

/-! ### One mover per history -/

/-- With one mover per history, the movers at `h` are the list `[P(h)]`. -/
theorem sqMovers_toSimultaneous (h : List A) : sqMovers E.toSimultaneous h = [E.player h] := by
  classical
  have e : movers E.toSimultaneous h = {E.player h} := by
    ext j
    rw [mem_movers, Finset.mem_singleton]
    rfl
  rw [sqMovers, e, Finset.toList_singleton]

theorem sqBlock_toSimultaneous (h : List A) (x : A) :
    (sqBlock E.toSimultaneous h x : List (SqAct Θ A fun _ => A)) =
      [Sum.inr (Sum.inl ⟨E.player h, x⟩)] := by
  rw [sqBlock_eq, sqMovers_toSimultaneous]
  rfl

/-- With one mover per history, the move `x` after `h` is played as `P(h)`'s choice of `x`
followed by the assembly step recording `x`. -/
theorem sqHist_toSimultaneous_append (θ : (i : N) → Θ i) (h : List A) (x : A) :
    sqHist E.toSimultaneous θ (h ++ [x]) =
      sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩), Sum.inr (Sum.inr x)] := by
  rw [sqHist_append, sqBlock_toSimultaneous]
  simp

theorem sqPos_one_toSimultaneous (θ : (i : N) → Θ i) (h : List A) (x : A) :
    sqPos E.toSimultaneous θ h x 1 =
      sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] := by
  rw [sqPos, sqBlock_toSimultaneous]
  rfl

theorem sqMovers_toSimultaneous_getElem_opt {h : List A} {r : ℕ} {i : N}
    (hr : (sqMovers E.toSimultaneous h)[r]? = some i) : r = 0 ∧ E.player h = i := by
  rw [sqMovers_toSimultaneous] at hr
  rcases r with _ | r
  · exact ⟨rfl, Option.some_injective _ hr⟩
  · simp at hr

theorem sqMovers_toSimultaneous_zero (h : List A) :
    (sqMovers E.toSimultaneous h)[0]? = some (E.player h) := by
  rw [sqMovers_toSimultaneous]
  rfl

/-! ### The embedding of the histories -/

variable (E) in
/-- The embedding of the histories of O&R's associated game into the sequentialised one:
`(θ, h) ↦ sqHist θ h` (and `∅ ↦ ∅`). -/
noncomputable def sqOfAssoc : List (AssocAct Θ A) → List (SqAct Θ A fun _ => A)
  | Sum.inl θ :: t => sqHist E.toSimultaneous θ (t.filterMap Sum.getRight?)
  | _ => []

theorem sqOfAssoc_nil : sqOfAssoc E ([] : List (AssocAct Θ A)) = [] := rfl

theorem sqOfAssoc_assocHist (θ : (i : N) → Θ i) (h : List A) :
    sqOfAssoc E (assocHist θ h) = sqHist E.toSimultaneous θ h := by
  change sqHist E.toSimultaneous θ ((h.map Sum.inr).filterMap Sum.getRight?) = _
  rw [filterMap_getRight_map]

/-- `sqOfAssoc` maps histories to histories. -/
theorem sqOfAssoc_mem {l : List (AssocAct Θ A)} (hl : l ∈ (assocExt Θ E).H) :
    sqOfAssoc E l ∈ (sqExt Θ E.toSimultaneous).H := by
  rcases hl with rfl | ⟨θ, h, hh, rfl⟩
  · exact Or.inl rfl
  · rw [sqOfAssoc_assocHist]
    exact (sqHist_mem _).mpr hh

/-- `sqOfAssoc` is injective on the histories. -/
theorem sqOfAssoc_injOn : Set.InjOn (sqOfAssoc E) (assocExt Θ E).H := by
  rintro l (rfl | ⟨θ, h, -, rfl⟩) l' (rfl | ⟨θ', h', -, rfl⟩) e
  · rfl
  · rw [sqOfAssoc_nil, sqOfAssoc_assocHist] at e
    simp [sqHist] at e
  · rw [sqOfAssoc_nil, sqOfAssoc_assocHist] at e
    simp [sqHist] at e
  · rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist, sqHist_inj] at e
    rw [e.1, e.2]

/-- `sqOfAssoc` maps terminal histories to terminal histories (and only those). -/
theorem isFiniteTerminal_sqOfAssoc_iff {θ : (i : N) → Θ i} {h : List A} :
    (sqExt Θ E.toSimultaneous).IsFiniteTerminal (sqOfAssoc E (assocHist θ h)) ↔
      (assocExt Θ E).IsFiniteTerminal (assocHist θ h) := by
  rw [sqOfAssoc_assocHist, sq_isFiniteTerminal_iff, assoc_isFiniteTerminal_iff]
  rfl

variable [DecidableEq N] [∀ i, Fintype (Θ i)] (G : BEGOA E.toSimultaneous Θ)

/-- Every terminal history of `sqForm G` is the image of a terminal history of `assocForm G`. -/
theorem sq_isFiniteTerminal_sqOfAssoc {l : List (SqAct Θ A fun _ => A)}
    (hl : (sqForm G).base.form.IsFiniteTerminal l) :
    ∃ l', (assocForm G).base.form.IsFiniteTerminal l' ∧ l = sqOfAssoc E l' := by
  obtain ⟨θ, z, hz, rfl⟩ := sq_isFiniteTerminal_cases G hl
  exact ⟨assocHist θ z, assoc_isFiniteTerminal_iff.mpr hz, (sqOfAssoc_assocHist θ z).symm⟩

/-- Player `i` moves after `(θ, h)` in `assocForm G` iff she moves after `sqHist θ h` in
`sqForm G`. -/
theorem movesAt_sqOfAssoc_iff {i : N} {θ : (j : N) → Θ j} {h : List A} :
    MovesAt (sqForm G).base i (sqOfAssoc E (assocHist θ h)) ↔
      MovesAt (assocForm G).base i (assocHist θ h) := by
  rw [sqOfAssoc_assocHist]
  constructor
  · intro hm
    obtain ⟨θ', h', x, r, hx, hr, e⟩ := (movesAt_sq_iff G).mp hm
    obtain ⟨rfl, hp⟩ := sqMovers_toSimultaneous_getElem_opt hr
    rw [sqPos_zero, sqHist_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, E.isNonterminal_iff.mpr ⟨x, hx⟩, hp⟩
  · intro hm
    obtain ⟨θ', h', e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
    obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
    obtain ⟨x, hx⟩ := E.isNonterminal_iff.mp hn
    refine (movesAt_sq_iff G).mpr ⟨θ, h, x, 0, hx, ?_, (sqPos_zero _ θ h x).symm⟩
    rw [sqMovers_toSimultaneous_zero, hp]

theorem movesAt_sqOfAssoc {i : N} {l : List (AssocAct Θ A)}
    (hm : MovesAt (assocForm G).base i l) : MovesAt (sqForm G).base i (sqOfAssoc E l) := by
  obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp hm
  exact (movesAt_sqOfAssoc_iff G).mpr hm

/-- Every nonempty history of `sqForm G` is the image `sqOfAssoc (θ, h)` of a history of
`assocForm G`, or an assembly node `sqHist θ h ++ [P(h)'s choice of x]` at which chance records
`x` with probability one. -/
theorem sq_mem_cases_toSimultaneous {l : List (SqAct Θ A fun _ => A)}
    (hl : l ∈ (sqForm G).base.form.H) :
    l = [] ∨ (∃ θ h, h ∈ E.H ∧ l = sqOfAssoc E (assocHist θ h)) ∨
      ∃ θ h x, h ++ [x] ∈ E.H ∧
        l = sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] ∧
        ∃ hc : (sqForm G).base.IsChanceHistory l,
          (sqForm G).base.chance l hc = PMF.pure (Sum.inr (Sum.inr x)) := by
  rcases hl with rfl | ⟨θ, h, hh, rfl⟩ | ⟨θ, h, x, r, hx, hr, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨θ, h, hh, (sqOfAssoc_assocHist θ h).symm⟩)
  · rw [sqMovers_toSimultaneous, List.length_singleton] at hr
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · refine Or.inr (Or.inl ⟨θ, h, E.mem_of_append_mem h [x] hx, ?_⟩)
      rw [sqPos_zero, sqOfAssoc_assocHist]
    · refine Or.inr (Or.inr ⟨θ, h, x, hx, sqPos_one_toSimultaneous θ h x, ?_⟩)
      have e : sqPos E.toSimultaneous θ h x 1 =
          sqHist E.toSimultaneous θ h ++ sqBlock E.toSimultaneous h x := by
        rw [sqPos_one_toSimultaneous, sqBlock_toSimultaneous]
      rw [e]
      have hc : (sqBase G).IsChanceHistory
          (sqHist E.toSimultaneous θ h ++ sqBlock E.toSimultaneous h x) :=
        (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, h, x, hx, rfl⟩)
      exact ⟨hc, sqBase_chance_assembly G hx hc⟩

/-- Chance's draw of types at `∅` is the same in both games. -/
theorem sq_chance_nil_eq_assoc (hc : (sqForm G).base.IsChanceHistory [])
    (hc' : (assocForm G).base.IsChanceHistory []) (θ : (i : N) → Θ i) :
    (sqForm G).base.chance [] hc (Sum.inl θ) = (assocForm G).base.chance [] hc' (Sum.inl θ) := by
  exact (sqBase_chance_nil G hc θ).trans (assocBase_chance G hc' θ).symm

/-! ### Information sets -/

/-- The image of the information set `I(θᵢ, h)` of `assocForm G` is the information set
`I(θᵢ, h, 0)` of `sqForm G`. -/
theorem image_info_sqOfAssoc {i : N} {l : List (AssocAct Θ A)}
    (hm : MovesAt (assocForm G).base i l) :
    sqOfAssoc E '' (assocForm G).info l = (sqForm G).info (sqOfAssoc E l) := by
  obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨x, hx⟩ := E.isNonterminal_iff.mp hn
  rw [info_assocHist, Set.image_image, sqOfAssoc_assocHist θ h,
    ← sqPos_zero E.toSimultaneous θ h x, info_sqPos G (sqMovers_toSimultaneous_zero h)]
  ext l'
  simp only [Set.mem_image, sqOfAssoc_assocHist, sqPos_zero]
  constructor
  · rintro ⟨θ', hθ', rfl⟩
    exact ⟨θ', x, hx, hθ', rfl⟩
  · rintro ⟨θ', x', -, hθ', rfl⟩
    exact ⟨θ', hθ', rfl⟩

/-- The information set of `sqForm G` corresponding to an information set of `assocForm G`: its
image under `sqOfAssoc`. -/
noncomputable def sqInfoOfAssoc {i : N} (S : (assocForm G).InfoSet i) : (sqForm G).InfoSet i :=
  ⟨sqOfAssoc E '' S.1, by
    obtain ⟨l, hm, e⟩ := S.2
    refine ⟨sqOfAssoc E l, movesAt_sqOfAssoc G hm, ?_⟩
    rw [← e, image_info_sqOfAssoc G hm]⟩

theorem sqInfoOfAssoc_val {i : N} (S : (assocForm G).InfoSet i) :
    (sqInfoOfAssoc G S).1 = sqOfAssoc E '' S.1 := rfl

theorem sqInfoOfAssoc_infoOf {i : N} {l : List (AssocAct Θ A)}
    (hm : MovesAt (assocForm G).base i l) :
    sqInfoOfAssoc G ((assocForm G).infoOf hm) = (sqForm G).infoOf (movesAt_sqOfAssoc G hm) :=
  Subtype.ext (image_info_sqOfAssoc G hm)

/-- The information set `I(θᵢ, h)` corresponds to `I(θᵢ, h, 0)`, the information set of
`sqPos θ h x 0 = sqHist θ h` (for any `x ∈ A(h)`). -/
theorem sqInfoOfAssoc_infoOf_sqPos {i : N} {θ : (j : N) → Θ j} {h : List A} {x : A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x 0)) :
    sqInfoOfAssoc G ((assocForm G).infoOf hm) = (sqForm G).infoOf hm' := by
  rw [sqInfoOfAssoc_infoOf]
  exact Subtype.ext (by
    change (sqForm G).info (sqOfAssoc E (assocHist θ h)) =
      (sqForm G).info (sqPos E.toSimultaneous θ h x 0)
    rw [sqOfAssoc_assocHist, sqPos_zero])

theorem mem_sqInfoOfAssoc_iff {i : N} (S : (assocForm G).InfoSet i) {l : List (AssocAct Θ A)}
    (hl : l ∈ (assocExt Θ E).H) : sqOfAssoc E l ∈ (sqInfoOfAssoc G S).1 ↔ l ∈ S.1 := by
  refine ⟨fun ⟨l', hl', e⟩ => ?_, fun h => Set.mem_image_of_mem _ h⟩
  rw [← sqOfAssoc_injOn (movesAt_of_mem S hl').1.1 hl e]
  exact hl'

/-- The information sets of player `i` in the two games correspond bijectively. -/
theorem sqInfoOfAssoc_bijective (i : N) : Bijective (sqInfoOfAssoc G (i := i)) := by
  refine ⟨fun S S' e => ?_, fun T => ?_⟩
  · obtain ⟨l, hl⟩ : ∃ l, l ∈ S.1 := by
      obtain ⟨l, hm, e'⟩ := S.2
      exact ⟨l, e' ▸ (assocForm G).mem_info i l hm⟩
    have h1 : sqOfAssoc E l ∈ (sqInfoOfAssoc G S').1 := e ▸ Set.mem_image_of_mem _ hl
    obtain ⟨l', hl', e2⟩ := h1
    obtain rfl := sqOfAssoc_injOn (movesAt_of_mem S' hl').1.1 (movesAt_of_mem S hl).1.1 e2
    exact (infoOf_eq_of_mem S hl).symm.trans (infoOf_eq_of_mem S' hl')
  · obtain ⟨g, hg, rfl⟩ := exists_eq_infoOf T
    obtain ⟨θ, h, x, r, hx, hr, rfl⟩ := (movesAt_sq_iff G).mp hg
    obtain ⟨rfl, hp⟩ := sqMovers_toSimultaneous_getElem_opt hr
    have hm : MovesAt (assocForm G).base i (assocHist θ h) :=
      (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, E.isNonterminal_iff.mpr ⟨x, hx⟩, hp⟩
    exact ⟨_, sqInfoOfAssoc_infoOf_sqPos G hm hg⟩

/-- The bijection between the information sets of `i` in `assocForm G` and in `sqForm G`. -/
noncomputable def sqInfoEquivAssoc (i : N) : (assocForm G).InfoSet i ≃ (sqForm G).InfoSet i :=
  Equiv.ofBijective _ (sqInfoOfAssoc_bijective G i)

/-! ### Payoffs, strategies and beliefs -/

/-- The payoffs agree on corresponding terminal histories. -/
theorem liftPayoff_sqOfAssoc (j : N) {θ : (i : N) → Θ i} {z : List A}
    (hz : E.IsFiniteTerminal z) :
    (sqForm G).base.liftPayoff (sqPayoff G j) (sqOfAssoc E (assocHist θ z)) =
      (assocForm G).base.liftPayoff (assocPayoff G j) (assocHist θ z) := by
  rw [sqOfAssoc_assocHist, liftPayoff_sq G j hz, liftPayoff_assoc G j hz]

/-- At the corresponding information set, `sqProfile G σ` gives the component `x` of the mover
`i` the probability `assocProfile G σ` gives `x`. -/
theorem sqProfile_sqInfoOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) (x : A) :
    sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) =
      assocProfile G σ i S (Sum.inr x) := by
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hk : (sqMovers E.toSimultaneous h)[0]? = some i := by
    rw [sqMovers_toSimultaneous_zero, hp]
  have hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x0 0) :=
    (movesAt_sq_iff G).mpr ⟨θ, h, x0, 0, hx0, hk, rfl⟩
  rw [sqInfoOfAssoc_infoOf_sqPos G hm hm']
  have h1 := behavAt_sqProfile G σ hk hm' x
  have h2 := behavAt_assocBehav G σ hm x
  unfold ImperfectGameForm.behavAt at h1 h2
  rw [h1]
  exact h2.symm

/-- Both profiles vanish off the mover's own actions. -/
theorem sqProfile_sqInfoOfAssoc_zero (σ : (j : N) → Θ j → List A → A → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) :
    (∀ θ, sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inl θ) = 0 ∧
      assocProfile G σ i S (Sum.inl θ) = 0) ∧
    (∀ x, sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inr x)) = 0) ∧
    ∀ k x, k ≠ i → sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨k, x⟩)) = 0 := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun k x hk => ?_⟩
  simp [sqProfile, hk]

/-- The beliefs agree: at `sqHist θ h` the belief `sqBelief G σ µ` is the product
`∏_{j ≠ i} µⱼ(h)(θⱼ)` of `prodBelief G µ` (the trailing product of components is empty). -/
theorem sqBelief_sqOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) {i : N} (T : (sqForm G).InfoSet i)
    (S : (assocForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List A) :
    sqBelief G σ μ i T (sqOfAssoc E (assocHist θ h)) = prodBelief G μ i S (assocHist θ h) := by
  have e := sqBelief_sqHist_append G σ μ T θ h []
  simp only [List.map_nil, List.append_nil, List.prod_nil, mul_one] at e
  rw [sqOfAssoc_assocHist, e, prodBelief_assocHist]

/-! ### Outcomes and conditional expected payoffs -/

variable [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] (hfin : E.H.Finite)

omit [Fintype A] in
/-- The terminal histories of `sqForm G` are the images of those of `assocForm G`. -/
theorem sq_termSet_eq_image :
    (sqForm G).termSet (sq_finite G hfin) =
      ((assocForm G).termSet (assoc_finite G hfin)).image (sqOfAssoc E) := by
  rw [sq_termSet G hfin, assoc_termSet G hfin, Finset.image_image]
  refine Finset.image_congr fun p _ => ?_
  exact (sqOfAssoc_assocHist p.1 p.2).symm

/-- The probability of `(θ, h)` under `assocProfile G σ` is the probability of `sqHist θ h`
under `sqProfile G σ` (both `∏ᵢ pᵢ(θᵢ) · P(h | σ(θ))`). -/
theorem behavOutcome_sqOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ) (θ : (i : N) → Θ i)
    {h : List A} (hh : h ∈ E.H) :
    (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqOfAssoc E (assocHist θ h)) =
      (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ) (assocHist θ h) := by
  rw [sqOfAssoc_assocHist, behavOutcome_sq G hfin σ θ h hh, behavOutcome_assoc G hfin σ θ h hh]

/-- The conditional expected payoffs at corresponding information sets agree (both are type
`θᵢ`'s expected payoff `typePayoff` at `h`). -/
theorem condExpPayoff_sqOfAssoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) {i : N} (S : (assocForm G).InfoSet i) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqBelief G σ μ) (sqInfoOfAssoc G S) i =
      condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ) (prodBelief G μ) S i := by
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hk : (sqMovers E.toSimultaneous h)[0]? = some i := by
    rw [sqMovers_toSimultaneous_zero, hp]
  have hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x0 0) :=
    (movesAt_sq_iff G).mpr ⟨θ, h, x0, 0, hx0, hk, rfl⟩
  rw [sqInfoOfAssoc_infoOf_sqPos G hm hm', condExpPayoff_sq G hfin σ μ hk hm',
    condExpPayoff_assoc G hfin σ μ hm]

/-- **The general associated game reduces to O&R's one-mover associated game when
`|P(h)| = 1`** (O&R, §12.3, pp. 231-234). For `G : BEGOA E.toSimultaneous Θ`: the movers at
`h` are `[P(h)]`; `sqOfAssoc` embeds the histories of `assocForm G` into those of `sqForm G`
(injectively, terminal onto terminal, movers to movers), every other nonempty history of
`sqForm G` being an assembly node with a Dirac chance move; it maps every information set onto
an information set (a bijection of the information sets of each player); payoffs, the profiles
`sqProfile G σ`/`assocProfile G σ`, the beliefs `sqBelief G σ µ`/`prodBelief G µ`, the
probabilities of histories and the conditional expected payoffs correspond. -/
theorem sq_agrees_assoc :
    (∀ h : List A, sqMovers E.toSimultaneous h = [E.player h]) ∧
    (∀ (θ : (i : N) → Θ i) (h : List A),
      sqOfAssoc E (assocHist θ h) = sqHist E.toSimultaneous θ h) ∧
    (∀ l, l ∈ (assocForm G).base.form.H → sqOfAssoc E l ∈ (sqForm G).base.form.H) ∧
    Set.InjOn (sqOfAssoc E) (assocForm G).base.form.H ∧
    (sqForm G).termSet (sq_finite G hfin) =
      ((assocForm G).termSet (assoc_finite G hfin)).image (sqOfAssoc E) ∧
    (∀ i (θ : (j : N) → Θ j) h, MovesAt (sqForm G).base i (sqOfAssoc E (assocHist θ h)) ↔
      MovesAt (assocForm G).base i (assocHist θ h)) ∧
    (∀ l, l ∈ (sqForm G).base.form.H → l = [] ∨
      (∃ θ h, h ∈ E.H ∧ l = sqOfAssoc E (assocHist θ h)) ∨
      ∃ θ h x, h ++ [x] ∈ E.H ∧
        l = sqHist E.toSimultaneous θ h ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] ∧
        ∃ hc : (sqForm G).base.IsChanceHistory l,
          (sqForm G).base.chance l hc = PMF.pure (Sum.inr (Sum.inr x))) ∧
    (∀ i l, MovesAt (assocForm G).base i l →
      sqOfAssoc E '' (assocForm G).info l = (sqForm G).info (sqOfAssoc E l)) ∧
    (∀ i, Bijective (sqInfoOfAssoc G (i := i))) ∧
    (∀ j (θ : (i : N) → Θ i) z, E.IsFiniteTerminal z →
      (sqForm G).base.liftPayoff (sqPayoff G j) (sqOfAssoc E (assocHist θ z)) =
        (assocForm G).base.liftPayoff (assocPayoff G j) (assocHist θ z)) ∧
    (∀ σ i (S : (assocForm G).InfoSet i) x,
      sqProfile G σ i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) =
        assocProfile G σ i S (Sum.inr x)) ∧
    (∀ σ μ i (S : (assocForm G).InfoSet i) θ h,
      sqBelief G σ μ i (sqInfoOfAssoc G S) (sqOfAssoc E (assocHist θ h)) =
        prodBelief G μ i S (assocHist θ h)) ∧
    (∀ σ θ h, h ∈ E.H →
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqOfAssoc E (assocHist θ h)) =
        (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ h)) ∧
    ∀ σ μ i (S : (assocForm G).InfoSet i),
      condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqBelief G σ μ) (sqInfoOfAssoc G S) i =
        condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (prodBelief G μ) S i :=
  ⟨sqMovers_toSimultaneous, sqOfAssoc_assocHist, fun _ hl => sqOfAssoc_mem hl,
    sqOfAssoc_injOn, sq_termSet_eq_image G hfin, fun _ _ _ => movesAt_sqOfAssoc_iff G,
    fun _ hl => sq_mem_cases_toSimultaneous G hl, fun _ _ hm => image_info_sqOfAssoc G hm,
    sqInfoOfAssoc_bijective G, fun j _ _ hz => liftPayoff_sqOfAssoc G j hz,
    fun σ _ S x => sqProfile_sqInfoOfAssoc G σ S x,
    fun σ μ _ S θ h => sqBelief_sqOfAssoc G σ μ _ S θ h,
    fun σ θ _ hh => behavOutcome_sqOfAssoc G hfin σ θ hh,
    fun σ μ _ S => condExpPayoff_sqOfAssoc G hfin σ μ S⟩

/-! ### The general results specialise -/

set_option synthInstance.maxSize 256 in
/-- With one mover per history, a perfect Bayesian equilibrium `((σᵢ), (µᵢ))` (Definition
232.1) gives a weak perfect Bayesian equilibrium (MWG Definition 9.C.3) both of the
sequentialised associated game, with `(sqProfile G σ, sqBelief G σ µ)`
(`isWeakPBE_of_isPBE_general`), and of O&R's associated game, with
`(assocProfile G σ, prodBelief G µ)` (`isWeakPBE_of_isPBE`); the two assessments correspond
(`sq_agrees_assoc`). -/
theorem isWeakPBE_of_isPBE_toSimultaneous {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    MWG.DynamicGames.IsWeakPBE
      ((sqForm G).toMWG (sq_finite G hfin) (sq_h0 G) (sqPayoff G))
      (fun j => (sqForm G).toMWGBeh (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G σ j))
      (toMWGBelief (sqForm G) (sqBelief G σ μ)) ∧
    MWG.DynamicGames.IsWeakPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) :=
  ⟨isWeakPBE_of_isPBE_general G hfin hP, isWeakPBE_of_isPBE G hfin hP⟩

/-- **Proposition 234.1** (O&R, p. 234), the general version specialised to one mover per
history. If `(β, µ)` is a sequential equilibrium of the sequentialised associated game
`sqForm G` of `G : BEGOA E.toSimultaneous Θ`, then there are type-indexed strategies `σ` and
common beliefs `µ'` (probability measures) such that `((σᵢ), (µ'ᵢ))` is a perfect Bayesian
equilibrium, `β` gives the action `x` at the information set corresponding to `I(θᵢ, h)` the
probability `assocProfile G σ` gives it, and the beliefs at the images `sqHist θ h` of the
histories `(θ, h)` are `prodBelief G µ'` (`∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`). -/
theorem proposition_234_1_general_toSimultaneous
    {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ A (fun _ => A) → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ A fun _ => A) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ,
      (∀ i (S : (assocForm G).InfoSet i) x,
        β i (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) = assocProfile G σ i S (Sum.inr x)) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i), ∀ l ∈ S.1,
          μ i (sqInfoOfAssoc G S) (sqOfAssoc E l) = prodBelief G μ' i S l) ∧
        IsPBE G hfin σ μ' := by
  obtain ⟨σ, hσ, μ', hμ', hbel, -, -, hP⟩ := proposition_234_1_general G hfin hSE
  refine ⟨σ, fun i S x => ?_, μ', hμ', fun i S l hl => ?_, hP⟩
  · rw [← hσ i, sqProfile_sqInfoOfAssoc]
  · obtain ⟨θ, h, rfl, -, -⟩ := (movesAt_assoc_iff G).mp (movesAt_of_mem S hl)
    rw [hbel i _ _ (Set.mem_image_of_mem _ hl), sqBelief_sqOfAssoc G σ μ' _ S θ h]

/-! ### Transport of assessments; sequential equilibria agree -/

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- Every history of an information set of `assocForm G` is a `(θ, h)` with `h ∈ H`. -/
theorem assocHist_of_mem {i : N} (S : (assocForm G).InfoSet i) {l : List (AssocAct Θ A)}
    (hl : l ∈ S.1) : ∃ θ h, h ∈ E.H ∧ l = assocHist θ h := by
  obtain ⟨θ, h, rfl, hn, -⟩ := (movesAt_assoc_iff G).mp (movesAt_of_mem S hl)
  exact ⟨θ, h, hn.1, rfl⟩

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem inl_not_mem_actionsAt_assoc {i : N} (S : (assocForm G).InfoSet i)
    (θ : (j : N) → Θ j) : (Sum.inl θ : AssocAct Θ A) ∉ (assocForm G).actionsAt S.1 := by
  obtain ⟨θ', h, hm, rfl, -, -⟩ := exists_infoSet_assoc G S
  intro ha
  obtain ⟨x, e, -⟩ := (mem_actionsAt_assoc G hm).mp ha
  exact Sum.inl_ne_inr e

omit [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)] [Fintype A] [DecidableEq A]
  [∀ i, DecidableEq (Θ i)] in
theorem sqComp_inj {k k' : N} {x x' : A} :
    (Sum.inr (Sum.inl ⟨k, x⟩) : SqAct Θ A fun _ => A) = Sum.inr (Sum.inl ⟨k', x'⟩) ↔
      k = k' ∧ x = x' := by
  constructor
  · intro e
    have e' := congrArg (fun a : SqAct Θ A (fun _ => A) =>
      Sum.elim (fun _ => none) (Sum.elim (fun e => some (e.1, e.2)) fun _ => none) a) e
    simpa using e'
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- The actions at the information set corresponding to `I(θᵢ, h)` are the choices
`⟨i, x⟩` of the actions `x ∈ A(I(θᵢ, h))`. -/
theorem mem_actionsAt_sqInfoOfAssoc_iff {i : N} (S : (assocForm G).InfoSet i)
    (a : SqAct Θ A fun _ => A) :
    a ∈ (sqForm G).actionsAt (sqInfoOfAssoc G S).1 ↔
      ∃ x, Sum.inr x ∈ (assocForm G).actionsAt S.1 ∧ a = Sum.inr (Sum.inl ⟨i, x⟩) := by
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hk : (sqMovers E.toSimultaneous h)[0]? = some i := by
    rw [sqMovers_toSimultaneous_zero, hp]
  have hm' : MovesAt (sqForm G).base i (sqPos E.toSimultaneous θ h x0 0) :=
    (movesAt_sq_iff G).mpr ⟨θ, h, x0, 0, hx0, hk, rfl⟩
  rw [sqInfoOfAssoc_infoOf_sqPos G hm hm', mem_actionsAt_sq G hx0 hk hm']
  change _ ↔ ∃ x, Sum.inr x ∈ (assocForm G).actionsAt ((assocForm G).info (assocHist θ h)) ∧ _
  constructor
  · rintro ⟨b, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨a', (mem_actionsAt_assoc G hm).mpr ⟨a', rfl, ha'⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', e, hx'⟩ := (mem_actionsAt_assoc G hm).mp hx
    obtain rfl := Sum.inr_injective e
    exact ⟨x, ⟨x, hx', rfl⟩, rfl⟩

/-- A strategy of player `i` in `assocForm G` as a strategy in `sqForm G`: at the information
set corresponding to `S`, the component `⟨i, x⟩` gets the probability `bᵢ(S)(x)`, every other
action probability `0`. -/
noncomputable def sqBehOfAssoc {i : N} (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ) :
    (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ :=
  fun T a => Sum.elim (fun _ => 0) (Sum.elim (fun e => if e.1 = i then
    b ((sqInfoEquivAssoc G i).symm T) (Sum.inr e.2) else 0) (fun _ => 0)) a

/-- A strategy of player `i` in `sqForm G` as a strategy in `assocForm G`. -/
noncomputable def assocBehOfSq {i : N} (b : (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ) :
    (assocForm G).InfoSet i → AssocAct Θ A → ℝ :=
  fun S a => Sum.elim (fun _ => 0) (fun x => b (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩))) a

/-- The history `(θ, h)` of `assocForm G` read from a history of `sqForm G` (the left inverse of
`sqOfAssoc` on the histories). -/
def assocOfSq (l : List (SqAct Θ A fun _ => A)) : List (AssocAct Θ A) :=
  match sqHead l with
  | some θ => assocHist θ (sqX l)
  | none => []

/-- A belief system of `assocForm G` as one of `sqForm G`. -/
noncomputable def sqBelOfAssoc (μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ) :
    (j : N) → (sqForm G).InfoSet j → List (SqAct Θ A fun _ => A) → ℝ :=
  fun j T l => μ j ((sqInfoEquivAssoc G j).symm T) (assocOfSq l)

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqInfoEquivAssoc_symm_apply {i : N} (S : (assocForm G).InfoSet i) :
    (sqInfoEquivAssoc G i).symm (sqInfoOfAssoc G S) = S :=
  (sqInfoEquivAssoc G i).symm_apply_apply S

omit [DecidableEq N] [∀ i, Fintype (Θ i)] [Fintype A] [DecidableEq A]
  [∀ i, DecidableEq (Θ i)] in
theorem assocOfSq_sqOfAssoc {l : List (AssocAct Θ A)} (hl : l ∈ (assocExt Θ E).H) :
    assocOfSq (sqOfAssoc E l) = l := by
  rcases hl with rfl | ⟨θ, h, -, rfl⟩
  · rfl
  · rw [sqOfAssoc_assocHist]
    have e1 : sqHead (sqHist E.toSimultaneous θ h) = some θ := rfl
    simp only [assocOfSq, e1, sqX_sqHist]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBehOfAssoc_self {i : N} (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ)
    (S : (assocForm G).InfoSet i) (x : A) :
    sqBehOfAssoc G b (sqInfoOfAssoc G S) (Sum.inr (Sum.inl ⟨i, x⟩)) = b S (Sum.inr x) := by
  simp only [sqBehOfAssoc, Sum.elim_inr, Sum.elim_inl, ↓reduceIte, sqInfoEquivAssoc_symm_apply]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBehOfAssoc_ne {i : N} (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ)
    (T : (sqForm G).InfoSet i) {k : N} (hk : k ≠ i) (x : A) :
    sqBehOfAssoc G b T (Sum.inr (Sum.inl ⟨k, x⟩)) = 0 := by
  simp only [sqBehOfAssoc, Sum.elim_inr, Sum.elim_inl, hk, ↓reduceIte]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBelOfAssoc_sqOfAssoc
    (μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ) {j : N}
    (S : (assocForm G).InfoSet j) {l : List (AssocAct Θ A)} (hl : l ∈ (assocExt Θ E).H) :
    sqBelOfAssoc G μ j (sqInfoOfAssoc G S) (sqOfAssoc E l) = μ j S l := by
  simp only [sqBelOfAssoc, sqInfoEquivAssoc_symm_apply, assocOfSq_sqOfAssoc hl]

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sqBehOfAssoc_update (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ) (i : N)
    (b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ) :
    update (fun j => sqBehOfAssoc G (β j)) i (sqBehOfAssoc G b) =
      fun j => sqBehOfAssoc G (update β i b j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [update_of_ne hj]

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- The transport of a behavioral strategy is a behavioral strategy. -/
theorem isBehavioral_sqBehOfAssoc {i : N} {b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ}
    (hb : (assocForm G).IsBehavioral i b) : (sqForm G).IsBehavioral i (sqBehOfAssoc G b) := by
  intro T
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G i).2 T
  have hS := hb S
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · rcases a with θ | (⟨k, x⟩ | x)
    · exact le_rfl
    · by_cases hk : k = i
      · subst hk
        rw [sqBehOfAssoc_self]
        exact hS.1 _
      · rw [sqBehOfAssoc_ne G b _ hk]
    · exact le_rfl
  · rcases a with θ | (⟨k, x⟩ | x)
    · rfl
    · by_cases hk : k = i
      · subst hk
        rw [sqBehOfAssoc_self]
        exact hS.2.1 _ fun hx => ha ((mem_actionsAt_sqInfoOfAssoc_iff G S _).mpr ⟨x, hx, rfl⟩)
      · exact sqBehOfAssoc_ne G b _ hk x
    · rfl
  · rw [sum_sqAct _ i (fun _ => rfl) (fun _ => rfl) fun k x hk => sqBehOfAssoc_ne G b _ hk x,
      ← hS.2.2, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun θ _ => hS.2.1 _ (inl_not_mem_actionsAt_assoc G S θ), zero_add]
    exact Finset.sum_congr rfl fun x _ => sqBehOfAssoc_self G b S x

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- The transport of a behavioral strategy of `sqForm G` is a behavioral strategy. -/
theorem isBehavioral_assocBehOfSq {i : N}
    {b : (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ}
    (hb : (sqForm G).IsBehavioral i b) : (assocForm G).IsBehavioral i (assocBehOfSq G b) := by
  intro S
  have hT := hb (sqInfoOfAssoc G S)
  have hoff : ∀ a, (¬ ∃ x, Sum.inr x ∈ (assocForm G).actionsAt S.1 ∧
      a = Sum.inr (Sum.inl ⟨i, x⟩)) → b (sqInfoOfAssoc G S) a = 0 := fun a ha =>
    hT.2.1 a fun h => ha ((mem_actionsAt_sqInfoOfAssoc_iff G S a).mp h)
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · rcases a with θ | x
    · exact le_rfl
    · exact hT.1 _
  · rcases a with θ | x
    · rfl
    · refine hoff _ fun ⟨x', hx', e⟩ => ha ?_
      rw [(sqComp_inj.mp e).2]
      exact hx'
  · rw [Fintype.sum_sum_type, ← hT.2.2,
      sum_sqAct _ i (fun θ => hoff _ (by rintro ⟨x, -, e⟩; exact Sum.inl_ne_inr e))
        (fun x => hoff _ (by rintro ⟨x', -, e⟩; simp at e))
        (fun k x hk => hoff _ (by rintro ⟨x', -, e⟩; exact hk (sqComp_inj.mp e).1))]
    simp only [assocBehOfSq, Sum.elim_inl, Finset.sum_const_zero, zero_add, Sum.elim_inr]

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- Transporting a behavioral strategy of `sqForm G` back and forth gives it back. -/
theorem sqBehOfAssoc_assocBehOfSq {i : N}
    {b : (sqForm G).InfoSet i → (SqAct Θ A fun _ => A) → ℝ}
    (hb : (sqForm G).IsBehavioral i b) : sqBehOfAssoc G (assocBehOfSq G b) = b := by
  funext T a
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G i).2 T
  have hoff : ∀ a, (¬ ∃ x, Sum.inr x ∈ (assocForm G).actionsAt S.1 ∧
      a = Sum.inr (Sum.inl ⟨i, x⟩)) → b (sqInfoOfAssoc G S) a = 0 := fun a ha =>
    (hb _).2.1 a fun h => ha ((mem_actionsAt_sqInfoOfAssoc_iff G S a).mp h)
  rcases a with θ | (⟨k, x⟩ | x)
  · exact (hoff _ (by rintro ⟨x, -, e⟩; exact Sum.inl_ne_inr e)).symm
  · by_cases hk : k = i
    · subst hk
      rw [sqBehOfAssoc_self]
      rfl
    · rw [sqBehOfAssoc_ne G _ _ hk]
      exact (hoff _ (by rintro ⟨x', -, e⟩; exact hk (sqComp_inj.mp e).1)).symm
  · exact (hoff _ (by rintro ⟨x', -, e⟩; simp at e)).symm

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
/-- Transporting a strategy of `assocForm G` that vanishes on the draws of types back and
forth gives it back. -/
theorem assocBehOfSq_sqBehOfAssoc {i : N} {b : (assocForm G).InfoSet i → AssocAct Θ A → ℝ}
    (hb : ∀ S θ, b S (Sum.inl θ) = 0) : assocBehOfSq G (sqBehOfAssoc G b) = b := by
  funext S a
  rcases a with θ | x
  · exact (hb S θ).symm
  · exact sqBehOfAssoc_self G b S x

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem isCompletelyMixed_sqBehOfAssoc
    {α : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    (h : IsCompletelyMixed (assocForm G) α) :
    IsCompletelyMixed (sqForm G) fun j => sqBehOfAssoc G (α j) := by
  refine ⟨fun j => isBehavioral_sqBehOfAssoc G (h.1 j), fun j T a ha => ?_⟩
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G j).2 T
  obtain ⟨x, hx, rfl⟩ := (mem_actionsAt_sqInfoOfAssoc_iff G S a).mp ha
  change 0 < sqBehOfAssoc G (α j) _ _
  rw [sqBehOfAssoc_self]
  exact h.2 j S _ hx

omit [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem isCompletelyMixed_assocBehOfSq
    {β : (j : N) → (sqForm G).InfoSet j → (SqAct Θ A fun _ => A) → ℝ}
    (h : IsCompletelyMixed (sqForm G) β) :
    IsCompletelyMixed (assocForm G) fun j => assocBehOfSq G (β j) := by
  refine ⟨fun j => isBehavioral_assocBehOfSq G (h.1 j), fun j S a ha => ?_⟩
  rcases a with θ | x
  · exact absurd ha (inl_not_mem_actionsAt_assoc G S θ)
  · exact h.2 j _ _ ((mem_actionsAt_sqInfoOfAssoc_iff G S _).mpr ⟨x, ha, rfl⟩)

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem tendsto_sqBehOfAssoc {βs : ℕ → (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    (h : Filter.Tendsto βs Filter.atTop (nhds β)) :
    Filter.Tendsto (fun n j => sqBehOfAssoc G (βs n j)) Filter.atTop
      (nhds fun j => sqBehOfAssoc G (β j)) := by
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro T
  rw [tendsto_pi_nhds]
  intro a
  rcases a with θ | (⟨k, x⟩ | x)
  · exact tendsto_const_nhds
  · simp only [sqBehOfAssoc, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) _) _
    · exact tendsto_const_nhds
  · exact tendsto_const_nhds

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem tendsto_assocBehOfSq
    {βs : ℕ → (j : N) → (sqForm G).InfoSet j → (SqAct Θ A fun _ => A) → ℝ}
    {β : (j : N) → (sqForm G).InfoSet j → (SqAct Θ A fun _ => A) → ℝ}
    (h : Filter.Tendsto βs Filter.atTop (nhds β)) :
    Filter.Tendsto (fun n j => assocBehOfSq G (βs n j)) Filter.atTop
      (nhds fun j => assocBehOfSq G (β j)) := by
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro S
  rw [tendsto_pi_nhds]
  intro a
  rcases a with θ | x
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) _) _

omit [Fintype A] in
/-- The histories of the information set corresponding to `S`, as a finite set. -/
theorem infoFinset_sqInfoOfAssoc {i : N} (S : (assocForm G).InfoSet i) :
    infoFinset (sqForm G) (sq_finite G hfin) (sqInfoOfAssoc G S).1 =
      (infoFinset (assocForm G) (assoc_finite G hfin) S.1).image (sqOfAssoc E) := by
  ext l'
  rw [mem_infoFinset, Finset.mem_image]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (mem_infoFinset S).mpr hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (mem_infoFinset S).mp hl, rfl⟩

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem sum_infoFinset_sqInfoOfAssoc {i : N} (S : (assocForm G).InfoSet i)
    (f : List (SqAct Θ A fun _ => A) → ℝ) :
    ∑ l' ∈ infoFinset (sqForm G) (sq_finite G hfin) (sqInfoOfAssoc G S).1, f l' =
      ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin) S.1, f (sqOfAssoc E l) := by
  classical
  rw [infoFinset_sqInfoOfAssoc G hfin, Finset.sum_image fun l hl l' hl' e =>
    sqOfAssoc_injOn (movesAt_of_mem S ((mem_infoFinset S).mp hl)).1.1
      (movesAt_of_mem S ((mem_infoFinset S).mp hl')).1.1 e]

/-- The probability of the moves from `(θ, h)` to `(θ, (h, y))` under `β` equals that of the
moves from `sqHist θ h` to `sqHist θ (h, y)` under the transported profile. -/
theorem pathProb_sqBehOfAssoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    (θ : (i : N) → Θ i) (h : List A) :
    ∀ y, h ++ y ∈ E.H →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
          (fun j => sqBehOfAssoc G (β j)) (sqOfAssoc E (assocHist θ h))
          (sqOfAssoc E (assocHist θ (h ++ y))) =
        pathProb (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β
          (assocHist θ h) (assocHist θ (h ++ y)) := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil, pathProb_self, pathProb_self]
  | append_singleton y x ih =>
    intro hy
    rw [← List.append_assoc] at hy
    have hy' : h ++ y ∈ E.H := E.mem_of_append_mem _ [x] hy
    have hn : E.IsNonterminal (h ++ y) := E.isNonterminal_iff.mpr ⟨x, hy⟩
    have hm : MovesAt (assocForm G).base (E.player (h ++ y)) (assocHist θ (h ++ y)) :=
      (movesAt_assoc_iff G).mpr ⟨θ, _, rfl, hn, rfl⟩
    have hm' := movesAt_sqOfAssoc G hm
    have hpre : assocHist θ h <+: assocHist θ (h ++ y) :=
      assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩
    have hpre' : sqOfAssoc E (assocHist θ h) <+: sqOfAssoc E (assocHist θ (h ++ y)) := by
      rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist]
      exact sqHist_prefix _ θ h y
    set L := sqHist E.toSimultaneous θ (h ++ y) ++ sqBlock E.toSimultaneous (h ++ y) x with hL
    have e : sqOfAssoc E (assocHist θ (h ++ y) ++ [Sum.inr x]) = L ++ [Sum.inr (Sum.inr x)] := by
      rw [assocHist_append, sqOfAssoc_assocHist, sqHist_append]
    have hc : (sqForm G).base.IsChanceHistory L :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, _, x, hy, rfl⟩)
    have hch : ((sqForm G).base.chance L hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hy hc]
      simp
    have hpreL : sqOfAssoc E (assocHist θ h) <+: L := by
      rw [hL, sqOfAssoc_assocHist]
      exact (sqHist_prefix _ θ h y).trans (List.prefix_append _ _)
    have eL : L = sqOfAssoc E (assocHist θ (h ++ y)) ++
        [Sum.inr (Sum.inl ⟨E.player (h ++ y), x⟩)] := by
      rw [hL, sqBlock_toSimultaneous, sqOfAssoc_assocHist]
    rw [← List.append_assoc, ← assocHist_append, pathProb_append_movesAt _ _ _ _ _ hpre hm,
      ← ih hy', e, pathProb_append_chance _ _ _ _ _ hpreL hc, hch, mul_one, eL,
      pathProb_append_movesAt _ _ _ _ _ hpre' hm']
    congr 1
    unfold ImperfectGameForm.behavAt
    rw [← sqInfoOfAssoc_infoOf G hm, sqBehOfAssoc_self]

/-- The probability of `(θ, h)` under `β` equals that of `sqHist θ h` under the transported
profile. -/
theorem behavOutcome_sqBehOfAssoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    (θ : (i : N) → Θ i) :
    ∀ h, h ∈ E.H →
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
          (fun j => sqBehOfAssoc G (β j)) (sqOfAssoc E (assocHist θ h)) =
        (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β
          (assocHist θ h) := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    have hc : (sqForm G).base.IsChanceHistory [] := (isChanceHistory_sq_iff G).mpr (Or.inl rfl)
    have hc' : (assocForm G).base.IsChanceHistory [] := (isChanceHistory_assoc_iff G).mpr rfl
    rw [sqOfAssoc_assocHist, sqHist_nil, assocHist_nil,
      (sqForm G).behavOutcome_append_chance _ _ _ _ hc,
      (assocForm G).behavOutcome_append_chance _ _ _ _ hc', ImperfectGameForm.behavOutcome_nil,
      ImperfectGameForm.behavOutcome_nil, sq_chance_nil_eq_assoc G hc hc']
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨x, hx⟩
    have hm : MovesAt (assocForm G).base (E.player h) (assocHist θ h) :=
      (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, hn, rfl⟩
    have hm' := movesAt_sqOfAssoc G hm
    set L := sqHist E.toSimultaneous θ h ++ sqBlock E.toSimultaneous h x with hL
    have e : sqOfAssoc E (assocHist θ (h ++ [x])) = L ++ [Sum.inr (Sum.inr x)] := by
      rw [sqOfAssoc_assocHist, sqHist_append]
    have hc : (sqForm G).base.IsChanceHistory L :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, h, x, hx, rfl⟩)
    have hch : ((sqForm G).base.chance L hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hx hc]
      simp
    have eL : L = sqOfAssoc E (assocHist θ h) ++ [Sum.inr (Sum.inl ⟨E.player h, x⟩)] := by
      rw [hL, sqBlock_toSimultaneous, sqOfAssoc_assocHist]
    rw [e, (sqForm G).behavOutcome_append_chance _ _ _ _ hc, hch, mul_one, eL,
      (sqForm G).behavOutcome_append_movesAt _ _ _ _ hm', ih hh, ← assocHist_append,
      (assocForm G).behavOutcome_append_movesAt _ _ _ _ hm]
    congr 1
    unfold ImperfectGameForm.behavAt
    rw [← sqInfoOfAssoc_infoOf G hm, sqBehOfAssoc_self]

/-- The Bayes beliefs agree at corresponding histories. -/
theorem bayesBeliefs_sqBehOfAssoc (α : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    {j : N} (S : (assocForm G).InfoSet j) {l : List (AssocAct Θ A)} (hl : l ∈ S.1) :
    bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (fun k => sqBehOfAssoc G (α k)) j (sqInfoOfAssoc G S) (sqOfAssoc E l) =
      bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) α j S l := by
  obtain ⟨θ, h, hh, rfl⟩ := assocHist_of_mem G S hl
  simp only [bayesBeliefs]
  rw [behavOutcome_sqBehOfAssoc G hfin α θ h hh, sum_infoFinset_sqInfoOfAssoc G hfin]
  congr 1
  refine Finset.sum_congr rfl fun l' hl' => ?_
  obtain ⟨θ', h', hh', rfl⟩ := assocHist_of_mem G S ((mem_infoFinset S).mp hl')
  exact behavOutcome_sqBehOfAssoc G hfin α θ' h' hh'

/-- The conditional expected payoffs of the transported assessment at the corresponding
information sets agree with those of `(β, µ)`. -/
theorem condExpPayoff_sqBehOfAssoc (β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ)
    (μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ) {i : N}
    (S : (assocForm G).InfoSet i) (j : N) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (fun k => sqBehOfAssoc G (β k)) (sqBelOfAssoc G μ) (sqInfoOfAssoc G S) j =
      condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ S j := by
  have hNA := (assoc_hasPerfectRecall G).noAbsentMindedness
  have hNA' := (sq_hasPerfectRecall G).noAbsentMindedness
  unfold condExpPayoff
  rw [sq_termSet_eq_image G hfin, Finset.sum_image fun z hz z' hz' e => sqOfAssoc_injOn
    (((assocForm G).mem_termSet (assoc_finite G hfin)).mp hz).1
    (((assocForm G).mem_termSet (assoc_finite G hfin)).mp hz').1 e]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzT := ((assocForm G).mem_termSet (assoc_finite G hfin)).mp hz
  obtain ⟨θ', z', rfl⟩ : ∃ θ' z', z = assocHist θ' z' := by
    rcases hzT.1 with rfl | ⟨θ', z', -, rfl⟩
    · obtain ⟨a, ha⟩ := (assoc_h0 G).2
      exact absurd ha (hzT.2 a)
    · exact ⟨θ', z', rfl⟩
  have hz' : E.IsFiniteTerminal z' := assoc_isFiniteTerminal_iff.mp hzT
  rw [liftPayoff_sqOfAssoc G j hz']
  congr 1
  obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
  obtain ⟨x0, hx0⟩ := E.isNonterminal_iff.mp hn
  have hmemS : ∀ θ'', assocHist θ'' h ∈ ((assocForm G).infoOf hm).1 ↔ θ'' i = θ i := by
    intro θ''
    change _ ∈ (assocForm G).info (assocHist θ h) ↔ _
    rw [mem_info_assoc, hp]
  by_cases hc : θ' i = θ i ∧ h <+: z'
  · obtain ⟨hθ, y, rfl⟩ := hc
    have hmem := (hmemS θ').mpr hθ
    have hmem' : sqOfAssoc E (assocHist θ' h) ∈
        (sqInfoOfAssoc G ((assocForm G).infoOf hm)).1 := Set.mem_image_of_mem _ hmem
    have hpre' : sqOfAssoc E (assocHist θ' h) <+: sqOfAssoc E (assocHist θ' (h ++ y)) := by
      rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist]
      exact sqHist_prefix _ θ' h y
    rw [condOutcome_of_prefix _ _ _ _ hNA _ _ _ hmem
      (assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩),
      condOutcome_of_prefix _ _ _ _ hNA' _ _ _ hmem' hpre',
      sqBelOfAssoc_sqOfAssoc G μ _ (movesAt_of_mem _ hmem).1.1,
      pathProb_sqBehOfAssoc G hfin β θ' h y hz'.1]
  · refine (condOutcome_of_no_prefix _ _ _ _ _ _ _ ?_).trans
      (condOutcome_of_no_prefix _ _ _ _ _ _ _ ?_).symm
    · rintro l' ⟨l, hl, rfl⟩ hpre
      obtain ⟨θ'', h'', -, rfl⟩ := assocHist_of_mem G _ hl
      have hθ'' := hl
      change assocHist θ'' h'' ∈ (assocForm G).info (assocHist θ h) at hθ''
      rw [info_assocHist, hp] at hθ''
      obtain ⟨θ₃, hθ₃, e⟩ := hθ''
      obtain ⟨rfl, rfl⟩ := assocHist_inj.mp e
      rw [sqOfAssoc_assocHist, sqOfAssoc_assocHist, ← sqPos_zero _ θ₃ h x0] at hpre
      obtain ⟨rfl, hpz⟩ := sqPos_prefix_sqHist _ hpre
      exact hc ⟨hθ₃, hpz⟩
    · intro l hl hpre
      change l ∈ (assocForm G).info (assocHist θ h) at hl
      rw [info_assocHist, hp] at hl
      obtain ⟨θ'', hθ'', rfl⟩ := hl
      obtain ⟨rfl, hpz⟩ := assocHist_prefix_iff.mp hpre
      exact hc ⟨hθ'', hpz⟩

omit [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] in
theorem isBeliefs_sqBelOfAssoc
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hμ : IsBeliefs (assocForm G) (assoc_finite G hfin) μ) :
    IsBeliefs (sqForm G) (sq_finite G hfin) (sqBelOfAssoc G μ) := by
  classical
  intro j T
  obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G j).2 T
  refine ⟨fun l' hl' => ?_, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := hl'
    rw [sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1]
    exact (hμ j S).1 l hl
  · rw [sum_infoFinset_sqInfoOfAssoc G hfin, ← (hμ j S).2]
    exact Finset.sum_congr rfl fun l hl =>
      sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S ((mem_infoFinset S).mp hl)).1.1

/-- **Sequential equilibria of the two associated games agree** (O&R, §12.3, p. 234, one mover
per history). An assessment `(β, µ)` of O&R's associated game `assocForm G` is a sequential
equilibrium (Definition 225.1) iff its transport `(sqBehOfAssoc β, sqBelOfAssoc µ)` is a
sequential equilibrium of the sequentialised associated game `sqForm G` (for `β` vanishing on
the draws of types, as every behavioral strategy does). -/
theorem isSeqEquilibrium_assoc_iff_sq
    {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hb0 : ∀ j S θ, β j S (Sum.inl θ) = 0) :
    IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ ↔
      IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (fun j => sqBehOfAssoc G (β j)) (sqBelOfAssoc G μ) := by
  constructor
  · rintro ⟨⟨hβ, hμ⟩, hSR, βs, hcm, hlim, hbel⟩
    refine ⟨⟨fun j => isBehavioral_sqBehOfAssoc G (hβ j), isBeliefs_sqBelOfAssoc G hfin hμ⟩,
      fun i T b' hb' => ?_, fun n j => sqBehOfAssoc G (βs n j),
      fun n => isCompletelyMixed_sqBehOfAssoc G (hcm n), tendsto_sqBehOfAssoc G hlim,
      fun j T l' hl' => ?_⟩
    · obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G i).2 T
      rw [← sqBehOfAssoc_assocBehOfSq G hb', sqBehOfAssoc_update, condExpPayoff_sqBehOfAssoc G hfin,
        condExpPayoff_sqBehOfAssoc G hfin]
      exact hSR i S _ (isBehavioral_assocBehOfSq G hb')
    · obtain ⟨S, rfl⟩ := (sqInfoOfAssoc_bijective G j).2 T
      obtain ⟨l, hl, rfl⟩ := hl'
      have e : (fun n => bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
          (fun k => sqBehOfAssoc G (βs n k)) j (sqInfoOfAssoc G S) (sqOfAssoc E l)) =
          fun n => bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G)
            (assocPayoff G) (βs n) j S l :=
        funext fun n => bayesBeliefs_sqBehOfAssoc G hfin (βs n) S hl
      rw [e, sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1]
      exact hbel j S l hl
  · rintro ⟨⟨hβ, hμ⟩, hSR, βs, hcm, hlim, hbel⟩
    have hβa : ∀ j, (assocForm G).IsBehavioral j (β j) := fun j => by
      have := isBehavioral_assocBehOfSq G (hβ j)
      rwa [assocBehOfSq_sqBehOfAssoc G (hb0 j)] at this
    have hμa : IsBeliefs (assocForm G) (assoc_finite G hfin) μ := by
      intro j S
      refine ⟨fun l hl => ?_, ?_⟩
      · have := (hμ j (sqInfoOfAssoc G S)).1 _ (Set.mem_image_of_mem _ hl)
        rwa [sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1] at this
      · rw [← (hμ j (sqInfoOfAssoc G S)).2, sum_infoFinset_sqInfoOfAssoc G hfin]
        exact Finset.sum_congr rfl fun l hl =>
          (sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S ((mem_infoFinset S).mp hl)).1.1).symm
    refine ⟨⟨hβa, hμa⟩, fun i S b hb => ?_, fun n j => assocBehOfSq G (βs n j),
      fun n => isCompletelyMixed_assocBehOfSq G (hcm n), ?_, fun j S l hl => ?_⟩
    · have := hSR i (sqInfoOfAssoc G S) _ (isBehavioral_sqBehOfAssoc G hb)
      rwa [sqBehOfAssoc_update, condExpPayoff_sqBehOfAssoc G hfin,
        condExpPayoff_sqBehOfAssoc G hfin] at this
    · have := tendsto_assocBehOfSq G hlim
      rwa [show (fun j => assocBehOfSq G (sqBehOfAssoc G (β j))) = β from
        funext fun j => assocBehOfSq_sqBehOfAssoc G (hb0 j)] at this
    · have e : ∀ n, bayesBeliefs (assocForm G) (assoc_finite G hfin) (assoc_h0 G)
          (assocPayoff G) (fun k => assocBehOfSq G (βs n k)) j S l =
          bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (βs n) j
            (sqInfoOfAssoc G S) (sqOfAssoc E l) := by
        intro n
        have e2 : (fun k => sqBehOfAssoc G (assocBehOfSq G (βs n k))) = βs n :=
          funext fun k => sqBehOfAssoc_assocBehOfSq G ((hcm n).1 k)
        rw [← bayesBeliefs_sqBehOfAssoc G hfin _ S hl, e2]
      rw [funext e, ← sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hl).1.1]
      exact hbel j _ _ (Set.mem_image_of_mem _ hl)

/-- **Proposition 234.1** (O&R, p. 234), one mover per history, obtained from the general
version `proposition_234_1_general` through `isSeqEquilibrium_assoc_iff_sq`: the conclusion of
`proposition_234_1`. If `(β, µ)` is a sequential equilibrium of the associated game, there are
`σ` and common beliefs `µ'` (probability measures) with `β = assocBehav G σ`,
`µ(I(θᵢ, h))(θ, h) = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`, and `((σᵢ), (µ'ᵢ))` a perfect Bayesian
equilibrium. -/
theorem proposition_234_1_of_general
    {β : (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ}
    {μ : (j : N) → (assocForm G).InfoSet j → List (AssocAct Θ A) → ℝ}
    (hSE : IsSeqEquilibrium (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List A → A → ℝ, (∀ i, assocBehav G σ i = β i) ∧
      ∃ μ' : (j : N) → List A → Θ j → ℝ,
        (∀ j h, h ∈ E.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (assocForm G).InfoSet i) θ h, assocHist θ h ∈ S.1 →
          μ i S (assocHist θ h) = ∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) ∧
        IsPBE G hfin σ μ' := by
  have hβ := hSE.1.1
  have hb0 : ∀ j S θ, β j S (Sum.inl θ) = 0 := fun j S θ =>
    (hβ j S).2.1 _ (inl_not_mem_actionsAt_assoc G S θ)
  obtain ⟨σ, hσ, μ', hμ', hbel, hP⟩ := proposition_234_1_general_toSimultaneous G hfin
    ((isSeqEquilibrium_assoc_iff_sq G hfin hb0).mp hSE)
  refine ⟨σ, fun i => funext fun S => funext fun a => ?_, μ', hμ', fun i S θ h hm => ?_, hP⟩
  · rcases a with θ | x
    · exact (hb0 i S θ).symm
    · have e := hσ i S x
      rw [sqBehOfAssoc_self] at e
      exact e.symm
  · have e := hbel i S _ hm
    rwa [sqBelOfAssoc_sqOfAssoc G μ S (movesAt_of_mem S hm).1.1, prodBelief_assocHist] at e

end OR.PerfectBayesian
