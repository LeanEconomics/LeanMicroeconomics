/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Associated
import TIOGameTheoryManual.PerfectBayesian
import MWGAdverseSelection.Refinements

/-!
# Perfect Bayesian equilibrium versus MWG's weak PBE and Tirole's PBE

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, Definition 232.1 (pp. 232-233),
compared with MWG's weak perfect Bayesian equilibrium (Definition 9.C.3, `IsWeakPBE`, project
MWG 9) and Tirole's perfect Bayesian equilibrium ((11.1)-(11.2), `IsTPBE`, Tirole 11), both
stated on MWG extensive forms.

* **Expected payoffs in the associated game.** `condExpPayoff_assoc`: at the information set
  `I(θᵢ, h)` of the associated game (claim 12.3.b), with the beliefs
  `∏_{j ≠ i} µⱼ(h)(θⱼ)` (claim 12.3.c), project 11's conditional expected payoff of the profile
  `βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` is type `θᵢ`'s payoff `typePayoff` of Definition 232.1.
  `behavOutcome_assoc`: the probability of `(θ, h)` is `∏ᵢ pᵢ(θᵢ) × P(h | σ(θ))`, which factors
  into the players' likelihoods (`stepsProb_eq_prod_likelihood`).
* **O&R's PBE is a weak PBE** (`isWeakPBE_of_isPBE`) and a Tirole PBE (`isTPBE_of_isPBE`) of
  the associated game (through project 10's MWG tree `toMWG`), for every finite Bayesian
  extensive game with observable actions with one mover per history. Under the weaker
  conditions (`isWeakPBE_of_conditions`) the beliefs need only be Bayes posteriors at the
  histories reached with positive probability.
* **The converse fails** (`isWeakPBE_not_isPBE`, `isTPBE_not_isPBE`): in a game in which
  player 2 moves twice and player 1 (two types) never moves, the profile in which player 2 ends
  the game and would answer `U` after his own deviation is a weak PBE and a Tirole PBE (with the
  belief that player 1 is of the first type after the deviation) but is the strategy profile of
  no PBE of O&R: action-determined beliefs keep the prior after player 2's own move, under
  which `D` is strictly better.

## Departures

* As for the associated game (`ORPerfectBayesian.Associated`), the comparison is made for game
  forms with one mover per history; for simultaneous moves it is OPEN with the associated game.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N A : Type*} {Θ : N → Type*}

/-- The probability of the moves `y ++ [x]` after `h`. -/
theorem stepsProb_append {X : Type*} {B : N → Type*} [Fintype N]
    (F : SimultaneousGameForm N X B) (s : (j : N) → List X → B j → ℝ) (x : X) :
    ∀ (y h : List X), stepsProb F s h (y ++ [x]) = stepsProb F s h y * moveProb F s (h ++ y) x
  | [], h => by simp [stepsProb_nil, stepsProb_cons]
  | z :: y, h => by
    rw [List.cons_append, stepsProb_cons, stepsProb_cons, stepsProb_append F s x y (h ++ [z])]
    simp only [List.append_assoc, List.singleton_append, mul_assoc]

theorem assocHist_prefix_iff {θ θ' : (i : N) → Θ i} {h z : List A} :
    assocHist θ h <+: assocHist θ' z ↔ θ = θ' ∧ h <+: z := by
  simp only [assocHist, List.cons_prefix_cons, Sum.inl.injEq,
    List.prefix_map_iff_of_injective Sum.inr_injective]

/-- `devProfile` ignores `σᵢ`. -/
theorem devProfile_update_self [DecidableEq N] (σ : (j : N) → Θ j → List A → A → ℝ)
    (θ : (j : N) → Θ j)
    (i : N) (x : Θ i → List A → A → ℝ) (s : List A → A → ℝ) :
    devProfile (update σ i x) θ i s = devProfile σ θ i s := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [devProfile_self]
  · rw [devProfile_of_ne (update σ i x) θ s hj, devProfile_of_ne σ θ s hj, update_of_ne hj]

/-- With one mover per history, the probability of `h` under `(σⱼ(θⱼ))ⱼ` is the product of the
players' likelihoods `Lⱼ(θⱼ, h)`. -/
theorem stepsProb_eq_prod_likelihood [Fintype N] {E : ExtensiveGameForm N A}
    (σ : (j : N) → Θ j → List A → A → ℝ)
    (θ : (j : N) → Θ j) (h : List A) :
    stepsProb E.toSimultaneous (fun j => σ j (θ j)) [] h =
      ∏ j, typeLikelihood E.toSimultaneous σ j (θ j) h := by
  induction h using List.reverseRecOn with
  | nil => simp [stepsProb_nil, typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    rw [stepsProb_append, List.nil_append, ih, moveProb_toSimultaneous]
    simp only [typeLikelihood_append, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single (E.player h)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

variable {E : ExtensiveGameForm N A} [Fintype N] [DecidableEq N] [∀ i, Fintype (Θ i)]

variable (G : BEGOA E.toSimultaneous Θ)

theorem assoc_h0 : (assocForm G).base.form.IsNonterminal [] :=
  ((isChanceHistory_assoc_iff G).mpr rfl).1

/-- The payoffs of the associated game: `uᵢ(θ, z)` at the terminal history `(θ, z)`. -/
noncomputable def assocPayoff : N → (assocForm G).base.form.Terminal → ℝ := fun j zz =>
  Sum.elim (fun l => match l with
    | Sum.inl θ :: t => G.payoff j θ (t.filterMap Sum.getRight?)
    | _ => 0) (fun _ => 0) zz.1

theorem liftPayoff_assoc (j : N) {θ : (i : N) → Θ i} {z : List A} (hz : E.IsFiniteTerminal z) :
    (assocForm G).base.liftPayoff (assocPayoff G j) (assocHist θ z) = G.payoff j θ z := by
  have hz' : (assocForm G).base.form.IsFiniteTerminal (assocHist θ z) :=
    assoc_isFiniteTerminal_iff.mpr hz
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte]
  simp only [assocPayoff, Sum.elim_inl, assocHist, filterMap_getRight_map]

/-- The profile of behavioral strategies of the associated game given by `σ`. -/
noncomputable abbrev assocProfile (σ : (j : N) → Θ j → List A → A → ℝ) :
    (j : N) → (assocForm G).InfoSet j → AssocAct Θ A → ℝ :=
  fun j => assocBehav G σ j

theorem assocForm_chance (hc : (assocForm G).base.IsChanceHistory []) (θ : (i : N) → Θ i) :
    (assocForm G).base.chance [] hc (Sum.inl θ) = ENNReal.ofReal (G.jointPrior θ) :=
  assocBase_chance G hc θ

/-- The weight `pⱼ(t) Lⱼ(t, h)` of type `t` of player `j` after `h`. -/
noncomputable def typeWeight (σ : (j : N) → Θ j → List A → A → ℝ) (j : N) (h : List A)
    (t : Θ j) : ℝ :=
  G.prior j t * typeLikelihood E.toSimultaneous σ j t h

omit [Fintype N] [DecidableEq N] in
theorem typeWeight_nonneg [Fintype A] (σ : (j : N) → Θ j → List A → A → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t)) (j : N) {h : List A}
    (hh : h ∈ E.H) (t : Θ j) : 0 ≤ typeWeight G σ j h t :=
  mul_nonneg (G.prior_pos j t).le (typeLikelihood_nonneg _ σ j (hσ j) t h hh)

/-- `typePayoff` ignores `σᵢ`. -/
theorem typePayoff_update_self (hfin : E.H.Finite) (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) (i : N) (x : Θ i → List A → A → ℝ)
    (s : List A → A → ℝ) (t : Θ i) (h : List A) :
    typePayoff G hfin (update σ i x) μ i s t h = typePayoff G hfin σ μ i s t h := by
  unfold typePayoff
  simp only [devProfile_update_self]

variable [Fintype A] [DecidableEq A] [∀ i, DecidableEq (Θ i)] (hfin : E.H.Finite)

omit [Fintype A] in
/-- The terminal histories of the associated game are the `(θ, z)`, `z ∈ Z`. -/
theorem assoc_termSet :
    (assocForm G).termSet (assoc_finite G hfin) =
      (Finset.univ ×ˢ termSet E.toSimultaneous hfin).image fun p => assocHist p.1 p.2 := by
  ext zz
  rw [(assocForm G).mem_termSet (assoc_finite G hfin), Finset.mem_image]
  constructor
  · intro hz
    rcases hz.1 with rfl | ⟨θ, z, -, rfl⟩
    · obtain ⟨a, ha⟩ := (assoc_h0 G).2
      exact absurd ha (hz.2 a)
    · exact ⟨(θ, z), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        (mem_termSet _ hfin).mpr ((assoc_isFiniteTerminal_iff (E := E)).mp hz)⟩, rfl⟩
  · rintro ⟨⟨θ, z⟩, hp, rfl⟩
    exact (assoc_isFiniteTerminal_iff (E := E)).mpr
      ((mem_termSet _ hfin).mp (Finset.mem_product.mp hp).2)

/-- The probability of the moves from `(θ, h)` to `(θ, (h, y))` in the associated game is the
probability of `y` after `h` under `(σⱼ(θⱼ))ⱼ`. -/
theorem pathProb_assoc (σ : (j : N) → Θ j → List A → A → ℝ) (θ : (i : N) → Θ i) (h : List A) :
    ∀ y, h ++ y ∈ E.H →
      pathProb (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ h) (assocHist θ (h ++ y)) =
        stepsProb E.toSimultaneous (fun j => σ j (θ j)) h y := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil, pathProb_self, stepsProb_nil]
  | append_singleton y x ih =>
    intro hy
    rw [← List.append_assoc] at hy
    have hy' : h ++ y ∈ E.H := E.mem_of_append_mem _ [x] hy
    have hn : E.IsNonterminal (h ++ y) := E.isNonterminal_iff.mpr ⟨x, hy⟩
    have hm : MovesAt (assocForm G).base (E.player (h ++ y)) (assocHist θ (h ++ y)) :=
      (movesAt_assoc_iff G).mpr ⟨θ, _, rfl, hn, rfl⟩
    have hpre : assocHist θ h <+: assocHist θ (h ++ y) :=
      assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩
    rw [← List.append_assoc, ← assocHist_append, pathProb_append_movesAt _ _ _ _ _ hpre hm,
      ih hy', behavAt_assocBehav, stepsProb_append, moveProb_toSimultaneous]

/-- **Expected payoffs in the associated game.** At `I(θᵢ, h)`, with the beliefs
`∏_{j ≠ i} µⱼ(h)(θⱼ)`, player `i`'s conditional expected payoff (project 11's
`condExpPayoff`, O&R p. 223) from the profile `βⱼ(I(θⱼ, h')) = σⱼ(θⱼ)(h')` is type `θᵢ`'s
expected payoff `typePayoff` from `O(σ₋ᵢ, σᵢ(θᵢ), µ₋ᵢ | h)` (Definition 232.1). -/
theorem condExpPayoff_assoc (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h)) :
    condExpPayoff (assocForm G) (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ) (prodBelief G μ) ((assocForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ i (θ i)) (θ i) h := by
  have hNA := (assoc_hasPerfectRecall G).noAbsentMindedness
  have hp : E.player h = i := by
    obtain ⟨θa, g, e, -, hp⟩ := (movesAt_assoc_iff G).mp hm
    rw [(assocHist_inj.mp e).2]
    exact hp
  have hmemS : ∀ θ', assocHist θ' h ∈ ((assocForm G).infoOf hm).1 ↔ θ' i = θ i := by
    intro θ'
    change _ ∈ (assocForm G).info (assocHist θ h) ↔ _
    rw [mem_info_assoc, hp]
  unfold condExpPayoff typePayoff
  rw [assoc_termSet G hfin, Finset.sum_image fun p _ q _ e => by
    obtain ⟨e1, e2⟩ := assocHist_inj.mp e
    exact Prod.ext e1 e2, Finset.sum_product]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  unfold expectFrom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzT := (mem_termSet _ hfin).mp hz
  rw [liftPayoff_assoc G i hzT]
  by_cases hc : θ' i = θ i ∧ h <+: z
  · obtain ⟨hθ, y, rfl⟩ := hc
    rw [condOutcome_of_prefix _ _ _ _ hNA _ _ _ ((hmemS θ').mpr hθ)
      (assocHist_prefix_iff.mpr ⟨rfl, List.prefix_append h y⟩), prodBelief_assocHist,
      pathProb_assoc G hfin σ θ' h y hzT.1, outcomeAt_append]
    have hdev : devProfile σ θ' i (σ i (θ i)) = fun j => σ j (θ' j) := by
      rw [← hθ]
      exact devProfile_eq σ θ' i
    simp only [othersWeight, hθ, ↓reduceIte, hdev]
    ring
  · rw [condOutcome_of_no_prefix]
    · by_cases hθ : θ' i = θ i
      · have hz' : ¬ h <+: z := fun hz' => hc ⟨hθ, hz'⟩
        rw [outcomeAt_of_not_prefix _ _ hz']
        simp
      · simp [othersWeight, hθ]
    · intro l hl hpre
      change l ∈ (assocForm G).info (assocHist θ h) at hl
      rw [info_assocHist, hp] at hl
      obtain ⟨θ'', hθ'', rfl⟩ := hl
      obtain ⟨rfl, hpz⟩ := assocHist_prefix_iff.mp hpre
      exact hc ⟨hθ'', hpz⟩

/-- **Probability of a history of the associated game**: `O(β)((θ, h)) = ∏ᵢ pᵢ(θᵢ) ×
P(h | (σⱼ(θⱼ))ⱼ)`. -/
theorem behavOutcome_assoc (σ : (j : N) → Θ j → List A → A → ℝ) (θ : (i : N) → Θ i) :
    ∀ h, h ∈ E.H →
      (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ h) =
        G.jointPrior θ * stepsProb E.toSimultaneous (fun j => σ j (θ j)) [] h := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    have hc : (assocForm G).base.IsChanceHistory [] := (isChanceHistory_assoc_iff G).mpr rfl
    rw [assocHist_nil, (assocForm G).behavOutcome_append_chance _ _ _ _ hc,
      ImperfectGameForm.behavOutcome_nil, assocForm_chance G hc θ,
      ENNReal.toReal_ofReal (G.jointPrior_pos θ).le, stepsProb_nil]
    ring
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ E.H := E.mem_of_append_mem h [x] hx
    have hn : E.IsNonterminal h := E.isNonterminal_iff.mpr ⟨x, hx⟩
    have hm : MovesAt (assocForm G).base (E.player h) (assocHist θ h) :=
      (movesAt_assoc_iff G).mpr ⟨θ, h, rfl, hn, rfl⟩
    rw [← assocHist_append, (assocForm G).behavOutcome_append_movesAt _ _ _ _ hm, ih hh,
      behavAt_assocBehav, stepsProb_append, List.nil_append, moveProb_toSimultaneous]
    ring

/-- **Bayes' rule in the associated game.** If the beliefs are the Bayes posteriors
`pⱼ(t) Lⱼ(t, h) / ∑ pⱼ Lⱼ` at every history reached with positive probability, then at every
information set `I(θᵢ, h)` reached with positive probability the beliefs `∏_{j ≠ i} µⱼ(h)(θⱼ)`
are the Bayes beliefs `O(β)((θ', h)) / ∑_{(θ'', h) ∈ I(θᵢ, h)} O(β)((θ'', h))`. -/
theorem prodBelief_eq_bayes (σ : (j : N) → Θ j → List A → A → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t)) (μ : (j : N) → List A → Θ j → ℝ)
    (hB : ∀ h ∈ E.H, (∀ j, 0 < ∑ t, typeWeight G σ j h t) →
      ∀ j t, μ j h t = typeWeight G σ j h t / ∑ t', typeWeight G σ j h t')
    {i : N} {θ : (j : N) → Θ j} {h : List A}
    (hm : MovesAt (assocForm G).base i (assocHist θ h))
    (hpos : 0 < ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome (assoc_finite G hfin)
        (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l)
    {θ' : (j : N) → Θ j} (hθ' : θ' i = θ i) :
    prodBelief G μ i ((assocForm G).infoOf hm) (assocHist θ' h) =
      (assocForm G).behavOutcome (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
          (assocProfile G σ) (assocHist θ' h) /
        ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
          ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome
            (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l := by
  obtain ⟨θa, g, e, hn, hp⟩ := (movesAt_assoc_iff G).mp hm
  obtain ⟨e1, e2⟩ := assocHist_inj.mp e
  subst e1 e2
  have hh : h ∈ E.H := hn.1
  set w := fun j t => typeWeight G σ j h t with hw
  have hJ : ∀ θ'' : (j : N) → Θ j, (assocForm G).behavOutcome (assoc_finite G hfin)
      (assoc_h0 G) (assocPayoff G) (assocProfile G σ) (assocHist θ'' h) =
      ∏ j, w j (θ'' j) := by
    intro θ''
    rw [behavOutcome_assoc G hfin σ θ'' h hh, stepsProb_eq_prod_likelihood, BEGOA.jointPrior,
      ← Finset.prod_mul_distrib]
    rfl
  have hsplit : ∀ θ'' : (j : N) → Θ j, θ'' i = θ i →
      ∏ j, w j (θ'' j) = w i (θ i) * ∏ j ∈ Finset.univ.erase i, w j (θ'' j) := by
    intro θ'' h''
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h'']
  have hsum : ∑ l ∈ infoFinset (assocForm G) (assoc_finite G hfin)
      ((assocForm G).info (assocHist θ h)), (assocForm G).behavOutcome (assoc_finite G hfin)
        (assoc_h0 G) (assocPayoff G) (assocProfile G σ) l =
      w i (θ i) * ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rw [infoFinset_assoc G hfin hm, Finset.sum_image fun θ₁ _ θ₂ _ e => (assocHist_inj.mp e).1,
      Finset.sum_filter]
    simp only [hJ]
    rw [← sum_ite_prod_erase w i (θ i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ'' _ => ?_
    by_cases h'' : θ'' i = θ i
    · simp only [h'', ↓reduceIte]
      exact hsplit θ'' h''
    · simp [h'']
  rw [hsum] at hpos ⊢
  have hw0 : ∀ j t, 0 ≤ w j t := fun j t => typeWeight_nonneg G σ hσ j hh t
  have hWnn : ∀ j, 0 ≤ ∑ t, w j t := fun j => Finset.sum_nonneg fun t _ => hw0 j t
  have hwi : 0 < w i (θ i) := by
    rcases (hw0 i (θ i)).lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hprod : 0 < ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rcases (Finset.prod_nonneg fun j _ => hWnn j :
        0 ≤ ∏ j ∈ Finset.univ.erase i, ∑ t, w j t).lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hWpos : ∀ j, 0 < ∑ t, w j t := by
    intro j
    by_cases hj : j = i
    · subst hj
      exact lt_of_lt_of_le hwi (Finset.single_le_sum (f := w j) (fun t _ => hw0 j t)
        (Finset.mem_univ _))
    · rcases (hWnn j).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have : ∏ j ∈ Finset.univ.erase i, ∑ t, w j t = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) heq.symm
        rw [this] at hprod
        exact lt_irrefl 0 hprod
  rw [prodBelief_assocHist, hJ, hsplit θ' hθ']
  have hμ : ∀ j ∈ Finset.univ.erase i, μ j h (θ' j) = w j (θ' j) / ∑ t, w j t :=
    fun j _ => hB h hh hWpos j (θ' j)
  rw [Finset.prod_congr rfl hμ, Finset.prod_div_distrib, mul_div_mul_left _ _ hwi.ne']

/-- **Weak PBE from the PBE conditions.** In a finite Bayesian extensive game with observable
actions with one mover per history, a profile of behavioral strategies `σ` with beliefs `µ`
that are probability measures, sequentially rational in the sense of Definition 232.1 and
Bayes posteriors at every history reached with positive probability, is a weak perfect
Bayesian equilibrium (MWG Definition 9.C.3) of the associated game. -/
theorem isWeakPBE_of_conditions (σ : (j : N) → Θ j → List A → A → ℝ)
    (μ : (j : N) → List A → Θ j → ℝ)
    (hσ : ∀ j t, IsBehavStrategy E.toSimultaneous j (σ j t))
    (hμ : ∀ j h, E.IsNonterminal h → (∀ t, 0 ≤ μ j h t) ∧ ∑ t, μ j h t = 1)
    (hSR : ∀ h, E.IsNonterminal h → ∀ i ∈ E.toSimultaneous.players h, ∀ (t : Θ i)
      (s : List A → A → ℝ), IsBehavStrategy E.toSimultaneous i s →
        typePayoff G hfin σ μ i s t h ≤ typePayoff G hfin σ μ i (σ i t) t h)
    (hB : ∀ h ∈ E.H, (∀ j, 0 < ∑ t, typeWeight G σ j h t) →
      ∀ j t, μ j h t = typeWeight G σ j h t / ∑ t', typeWeight G σ j h t') :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) := by
  set F := assocForm G with hF
  set hfA := assoc_finite G hfin
  set h0A := assoc_h0 G
  set uA := assocPayoff G
  have hAss : IsAssessment F hfA (assocProfile G σ) (prodBelief G μ) :=
    ⟨fun j => (isBehavioral_assocBehav G σ j).mpr (hσ j), isBeliefs_prodBelief G hfin μ hμ⟩
  obtain ⟨hBP, hBS⟩ := (definition_222_1 F hfA h0A uA _ _).mp hAss
  refine ⟨hBP, hBS, (definition_224_1 F hfA h0A uA _ _).mp ?_, ?_⟩
  · intro i S β' hβ'
    obtain ⟨θ, h, hm, rfl, hn, hp⟩ := exists_infoSet_assoc G S
    obtain ⟨σ', rfl⟩ := exists_assocBehav G β' hβ'
    have hupd : update (assocProfile G σ) i (assocBehav G σ' i) =
        assocProfile G (update σ i (σ' i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [update_self, assocProfile]
        unfold assocBehav
        simp only [update_self]
      · simp only [update_of_ne hj, assocProfile]
        unfold assocBehav
        simp only [update_of_ne hj]
    rw [hupd, condExpPayoff_assoc G hfin, condExpPayoff_assoc G hfin, update_self,
      typePayoff_update_self]
    have hs : IsBehavStrategy E.toSimultaneous i (σ' i (θ i)) :=
      (isBehavioral_assocBehav G σ' i).mp hβ' (θ i)
    exact hSR h hn i hp.symm (θ i) _ hs
  · intro k hk x hx
    obtain ⟨g, hg, rfl⟩ := exists_info_eq F hfA h0A uA k
    rcases F.nonterminal_cases hg with ⟨j, hmj⟩ | hc
    · obtain ⟨θ, h, rfl, hn, hp⟩ := (movesAt_assoc_iff G).mp hmj
      set S := F.infoOf hmj
      have hk' : (F.toMWG hfA h0A uA).info (assocHist θ h).reverse =
          (F.toMWGInfoSet hfA h0A uA j S).1 :=
        (F.toMWGInfoSet_infoOf hfA h0A uA hmj).symm
      rw [hk'] at hx hk ⊢
      have hxS : x.reverse ∈ S.1 := (mem_toMWG_infoSet F hfA h0A uA S).mp hx
      have hprob : MWG.DynamicGames.probInfo (F.toMWG hfA h0A uA)
          ((F.toMWG hfA h0A uA).assemble fun j => F.toMWGBeh hfA h0A uA (assocProfile G σ j))
          (F.toMWGInfoSet hfA h0A uA j S).1 =
          ∑ l ∈ infoFinset F hfA S.1, F.behavOutcome hfA h0A uA (assocProfile G σ) l := by
        rw [MWG.DynamicGames.probInfo, sum_toMWG_infoSet]
        rfl
      rw [hprob] at hk ⊢
      have hxS' : x.reverse ∈ F.info (assocHist θ h) := hxS
      rw [info_assocHist, hp] at hxS'
      obtain ⟨θ', hθ', hxe⟩ := hxS'
      have hxe2 : assocHist θ' h = x.reverse := hxe
      have hxe' : x = (assocHist θ' h).reverse := by rw [hxe2, List.reverse_reverse]
      subst hxe'
      have hmemS : assocHist θ' h ∈ S.1 := by
        rw [← List.reverse_reverse (assocHist θ' h)]
        exact hxS
      rw [toMWGBelief_of_mem F (prodBelief G μ) S hmemS]
      have hθ'' : θ' j = θ j := hθ'
      exact prodBelief_eq_bayes G hfin σ hσ μ hB hmj hk hθ''
    · have hx' : x = g.reverse := by
        rw [toMWG_infoSet_of_chance F hfA h0A uA hc, Finset.mem_singleton] at hx
        exact hx
      subst hx'
      rw [toMWGBelief_of_chance F _ hc]
      rw [MWG.DynamicGames.probInfo, toMWG_infoSet_of_chance F hfA h0A uA hc,
        Finset.sum_singleton] at hk ⊢
      exact (div_self hk.ne').symm

/-- **O&R's perfect Bayesian equilibrium is a weak PBE** (MWG Definition 9.C.3): for a finite
Bayesian extensive game with observable actions with one mover per history, if `((σᵢ), (µᵢ))`
is a perfect Bayesian equilibrium (Definition 232.1), then the profile
`βᵢ(I(θᵢ, h)) = σᵢ(θᵢ)(h)` with the beliefs `∏_{j ≠ i} µⱼ(h)(θⱼ)` (claim 12.3.c) is a weak
perfect Bayesian equilibrium of the associated game (on project 10's MWG tree). -/
theorem isWeakPBE_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) :=
  isWeakPBE_of_conditions G hfin σ μ hP.behav hP.beliefs hP.seqRational
    fun h hh hW j t => claim_12_3_h hP j h hh (hW j) t

/-- **O&R's perfect Bayesian equilibrium is a Tirole PBE** ((11.1)-(11.2), Tirole p. 438) of
the associated game, through `isTPBE_iff_isWeakPBE`. -/
theorem isTPBE_of_isPBE {σ : (j : N) → Θ j → List A → A → ℝ}
    {μ : (j : N) → List A → Θ j → ℝ} (hP : IsPBE G hfin σ μ) :
    TIO.GameTheoryManual.IsTPBE
      ((assocForm G).toMWG (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G))
      (fun j => (assocForm G).toMWGBeh (assoc_finite G hfin) (assoc_h0 G) (assocPayoff G)
        (assocProfile G σ j))
      (toMWGBelief (assocForm G) (prodBelief G μ)) :=
  (TIO.GameTheoryManual.isTPBE_iff_isWeakPBE _ _ _).mpr (isWeakPBE_of_isPBE G hfin hP)

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

/-! ### The converse fails: a weak PBE (and Tirole PBE) that is not a PBE of O&R

Player 1 (`0`) has two types (`0` with probability `1/3`, `1` with probability `2/3`) and never
moves. Player 2 (`1`, one type) chooses `L = 0` (payoff `2`, end) or `R = 1`; after `R` he
chooses `U = 0` (payoff `1` iff player 1 is of type `0`) or `D = 1` (payoff `1` iff player 1 is
of type `1`). Player 2 plays `L` and would play `U`; after his own deviation `R` he believes
that player 1 is of type `0`. -/

/-- The histories of the counterexample. -/
def cxHist : List (List (Fin 2)) := [[], [0], [1], [1, 0], [1, 1]]

/-- The game form of the counterexample: player 2 (`1`) moves at every nonterminal history. -/
abbrev cxForm : ExtensiveGameForm (Fin 2) (Fin 2) :=
  ExtensiveGameForm.ofList cxHist (by decide) (by decide) fun _ => 1

theorem cx_mem {h : List (Fin 2)} : h ∈ cxForm.H ↔ h ∈ cxHist :=
  ExtensiveGameForm.mem_ofList

theorem cx_finite : cxForm.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp (ExtensiveGameForm.ofList_isFinite _ _ _ _)

/-- The priors: player 1 is of type `0` with probability `1/3`. -/
noncomputable def cxPrior : (i : Fin 2) → exTypes i → ℝ := fun i t =>
  if i = 0 then (if (t : ℕ) = 0 then 1 / 3 else 2 / 3) else 1

theorem cxPrior_pos : ∀ i t, 0 < cxPrior i t := by
  intro i t
  unfold cxPrior
  split
  · split <;> norm_num
  · norm_num

theorem cxPrior_sum : ∀ i, ∑ t, cxPrior i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_exTypes0]
    simp [cxPrior]
    norm_num
  · rw [sum_exTypes1]
    simp [cxPrior]

/-- Player 2's payoffs (player 1's are zero). -/
def cxPay2 (t : ℕ) : List (Fin 2) → ℝ
  | [0] => 2
  | [1, 0] => if t = 0 then 1 else 0
  | [1, 1] => if t = 1 then 1 else 0
  | _ => 0

/-- The counterexample game. -/
noncomputable def cxGame : BEGOA cxForm.toSimultaneous exTypes where
  prior := cxPrior
  prior_pos := cxPrior_pos
  prior_sum := cxPrior_sum
  payoff i θ z := if i = 1 then cxPay2 (θ 0) z else 0

/-- Player 2 chooses `L` and would choose `U`; player 1 has no moves. -/
def cxσ : (j : Fin 2) → exTypes j → List (Fin 2) → Fin 2 → ℝ :=
  fun j _ _ x => if j = 1 ∧ x = 0 then 1 else 0

/-- Player 2's belief about player 1: the prior, except that after his own deviation `R` he is
sure that player 1 is of type `0`. -/
noncomputable def cxBelief : List (Fin 2) → ℕ → ℝ
  | 1 :: _, t => if t = 0 then 1 else 0
  | _, t => if t = 0 then 1 / 3 else 2 / 3

/-- The beliefs of the weak PBE. -/
noncomputable def cxμ : (j : Fin 2) → List (Fin 2) → exTypes j → ℝ :=
  fun j h t => if j = 0 then cxBelief h t else 1

theorem cx_terminal0 : cxForm.IsFiniteTerminal [0] :=
  ⟨cx_mem.mpr (by decide), fun a => by rw [cx_mem]; fin_cases a <;> decide⟩

theorem cx_terminal10 : cxForm.IsFiniteTerminal [1, 0] :=
  ⟨cx_mem.mpr (by decide), fun a => by rw [cx_mem]; fin_cases a <;> decide⟩

theorem cx_terminal11 : cxForm.IsFiniteTerminal [1, 1] :=
  ⟨cx_mem.mpr (by decide), fun a => by rw [cx_mem]; fin_cases a <;> decide⟩

theorem cx_nonterminal_nil : cxForm.IsNonterminal [] :=
  ⟨cx_mem.mpr (by decide), 0, cx_mem.mpr (by decide)⟩

theorem cx_nonterminal_one : cxForm.IsNonterminal [1] :=
  ⟨cx_mem.mpr (by decide), 0, cx_mem.mpr (by decide)⟩

theorem cx_nonterminal_iff {h : List (Fin 2)} : cxForm.IsNonterminal h ↔ h = [] ∨ h = [1] := by
  constructor
  · rintro ⟨hh, a, ha⟩
    rw [cx_mem] at hh ha
    revert hh ha
    fin_cases a <;> rcases h with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [cxHist]
  · rintro (rfl | rfl)
    · exact cx_nonterminal_nil
    · exact cx_nonterminal_one

/-- Expected values after `(R)`. -/
theorem cx_expect_one (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom cxForm.toSimultaneous cx_finite s [1] g =
      s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * g [1, 1] := by
  rw [expectFrom_of_nonterminal _ _ _ cx_nonterminal_one, Fin.sum_univ_two]
  simp only [moveProb_toSimultaneous, List.cons_append, List.nil_append]
  rw [expectFrom_of_terminal _ _ _ cx_terminal10, expectFrom_of_terminal _ _ _ cx_terminal11]

/-- Expected values at the start. -/
theorem cx_expect_nil (s : (j : Fin 2) → List (Fin 2) → Fin 2 → ℝ) (g : List (Fin 2) → ℝ) :
    expectFrom cxForm.toSimultaneous cx_finite s [] g =
      s 1 [] 0 * g [0] + s 1 [] 1 * (s 1 [1] 0 * g [1, 0] + s 1 [1] 1 * g [1, 1]) := by
  rw [expectFrom_of_nonterminal _ _ _ cx_nonterminal_nil, Fin.sum_univ_two]
  simp only [moveProb_toSimultaneous, List.nil_append]
  rw [expectFrom_of_terminal _ _ _ cx_terminal0, cx_expect_one]

/-- Player 2's payoff after `(R)` when he believes that player 1 is of type `0` with
probability `q`, as a function of his strategy. -/
theorem cx_typePayoff_one (μ : (j : Fin 2) → List (Fin 2) → exTypes j → ℝ)
    (s : List (Fin 2) → Fin 2 → ℝ) (w : exTypes 1) :
    typePayoff cxGame cx_finite cxσ μ 1 s w [1] =
      μ 0 [1] ⟨0, by decide⟩ * s [1] 0 + μ 0 [1] ⟨1, by decide⟩ * s [1] 1 := by
  unfold typePayoff
  rw [sum_types_fin_two, sum_exTypes0, sum_exTypes1, sum_exTypes1]
  have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [othersWeight, he, Finset.prod_singleton, cx_expect_one, devProfile_self,
    piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, exTypes1_eq w]
  simp [cxGame, cxPay2]

/-- Player 2's behavioral strategies in the counterexample. -/
theorem cx_behav_of (s : List (Fin 2) → Fin 2 → ℝ) (hs0 : ∀ h x, 0 ≤ s h x)
    (hs1 : ∀ h, s h 0 + s h 1 = 1) : IsBehavStrategy cxForm.toSimultaneous 1 s := by
  intro h hn _
  refine ⟨hs0 h, fun b hb => ?_, by rw [Fin.sum_univ_two]; exact hs1 h⟩
  exfalso
  apply hb
  refine ⟨b, ?_, rfl⟩
  rw [cx_mem]
  rcases cx_nonterminal_iff.mp hn with rfl | rfl <;> fin_cases b <;> decide

theorem cxσ_behav : ∀ j t, IsBehavStrategy cxForm.toSimultaneous j (cxσ j t) := by
  intro j t h hn hj
  rw [mem_players_toSimultaneous] at hj
  have hj1 : j = 1 := hj
  subst hj1
  exact cx_behav_of _ (fun _ x => by unfold cxσ; split_ifs <;> norm_num)
    (fun _ => by simp [cxσ]) h hn rfl

theorem cx_isWeakPBE :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm cxGame).toMWG (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame))
      (fun j => (assocForm cxGame).toMWGBeh (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame) (assocProfile cxGame cxσ j))
      (toMWGBelief (assocForm cxGame) (prodBelief cxGame cxμ)) := by
  refine isWeakPBE_of_conditions cxGame cx_finite cxσ cxμ cxσ_behav ?_ ?_ ?_
  · intro j h hn
    rcases cx_nonterminal_iff.mp hn with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · refine ⟨fun t => by simp only [cxμ, ↓reduceIte, cxBelief]; split <;> norm_num, ?_⟩
      rw [sum_exTypes0]
      simp [cxμ, cxBelief]
      norm_num
    · exact ⟨fun t => by simp [cxμ], by rw [sum_exTypes1]; simp [cxμ]⟩
    · refine ⟨fun t => by simp only [cxμ, ↓reduceIte, cxBelief]; split <;> norm_num, ?_⟩
      rw [sum_exTypes0]
      simp [cxμ, cxBelief]
    · exact ⟨fun t => by simp [cxμ], by rw [sum_exTypes1]; simp [cxμ]⟩
  · intro h hn i hi t s hs
    rw [mem_players_toSimultaneous] at hi
    have hi1 : i = 1 := hi
    subst hi1
    obtain ⟨hs0n, -, hs1n⟩ := hs [] (cx_nonterminal_iff.mpr (Or.inl rfl)) rfl
    obtain ⟨hs0o, -, hs1o⟩ := hs [1] (cx_nonterminal_iff.mpr (Or.inr rfl)) rfl
    rw [Fin.sum_univ_two] at hs1n hs1o
    rcases cx_nonterminal_iff.mp hn with rfl | rfl
    · -- at the start: `L` gives 2, the best possible
      have hle : ∀ θ : (j : Fin 2) → exTypes j,
          expectFrom cxForm.toSimultaneous cx_finite (devProfile cxσ θ 1 s) []
            (cxGame.payoff 1 θ) ≤ 2 := by
        intro θ
        rw [cx_expect_nil, devProfile_self]
        have h1 : cxGame.payoff 1 θ [0] = 2 := by simp [cxGame, cxPay2]
        have h2 : cxGame.payoff 1 θ [1, 0] ≤ 1 := by
          simp only [cxGame, ↓reduceIte, cxPay2]
          split <;> norm_num
        have h3 : cxGame.payoff 1 θ [1, 1] ≤ 1 := by
          simp only [cxGame, ↓reduceIte, cxPay2]
          split <;> norm_num
        rw [h1]
        nlinarith [hs0n 0, hs0n 1, hs0o 0, hs0o 1, mul_le_mul_of_nonneg_left h2 (hs0o 0),
          mul_le_mul_of_nonneg_left h3 (hs0o 1)]
      have heq : ∀ θ : (j : Fin 2) → exTypes j,
          expectFrom cxForm.toSimultaneous cx_finite (devProfile cxσ θ 1 (cxσ 1 t)) []
            (cxGame.payoff 1 θ) = 2 := by
        intro θ
        rw [cx_expect_nil, devProfile_self]
        simp [cxσ, cxGame, cxPay2]
      have hw := sum_othersWeight (μ := cxμ) (h := []) 1 (fun j hj => by
        rcases fin_two_cases j with rfl | rfl
        · rw [sum_exTypes0]
          simp [cxμ, cxBelief]
          norm_num
        · exact absurd rfl hj) t
      unfold typePayoff
      simp only [heq]
      rw [← Finset.sum_mul, hw, one_mul]
      calc ∑ θ, othersWeight cxμ 1 t [] θ * expectFrom cxForm.toSimultaneous cx_finite
            (devProfile cxσ θ 1 s) [] (cxGame.payoff 1 θ)
          ≤ ∑ θ, othersWeight cxμ 1 t [] θ * 2 := Finset.sum_le_sum fun θ _ =>
            mul_le_mul_of_nonneg_left (hle θ) (othersWeight_nonneg (fun j t' => by
              rcases fin_two_cases j with rfl | rfl
              · simp only [cxμ, ↓reduceIte, cxBelief]
                split <;> norm_num
              · simp [cxμ]) 1 t θ)
        _ = 2 := by rw [← Finset.sum_mul, hw, one_mul]
    · -- after `(R)`: player 2 is sure that player 1 is of type `0`, so `U` is best
      rw [cx_typePayoff_one, cx_typePayoff_one]
      simp [cxμ, cxBelief, cxσ]
      linarith [hs0o 1]
  · intro h hh hW j t
    have hl0 : ∀ (t : exTypes 0) (y p : List (Fin 2)),
        likeFrom cxForm.toSimultaneous cxσ 0 t p y = 1 := by
      intro t y
      induction y with
      | nil => intro p; rfl
      | cons x y ih =>
        intro p
        have hn : (0 : Fin 2) ∉ cxForm.toSimultaneous.players p := by
          rw [mem_players_toSimultaneous]
          exact fun h => (by decide : (0 : Fin 2) ≠ 1) h
        simp only [likeFrom, hn, ↓reduceIte, ih, one_mul]
    rcases fin_two_cases j with rfl | rfl
    · have hW0 : ∑ t', typeWeight cxGame cxσ 0 h t' = 1 := by
        simp only [typeWeight, typeLikelihood, hl0, mul_one]
        exact cxPrior_sum 0
      rw [hW0, div_one]
      simp only [typeWeight, typeLikelihood, hl0, mul_one]
      have hW1 := hW 1
      rw [sum_exTypes1] at hW1
      rw [cx_mem] at hh
      simp only [cxHist, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl
      · simp [cxμ, cxBelief, cxGame, cxPrior]
      · simp [cxμ, cxBelief, cxGame, cxPrior]
      · simp [typeWeight, typeLikelihood, likeFrom, cxσ] at hW1
      · simp [typeWeight, typeLikelihood, likeFrom, cxσ] at hW1
      · simp [typeWeight, typeLikelihood, likeFrom, cxσ] at hW1
    · have hW1 := hW 1
      rw [sum_exTypes1] at hW1 ⊢
      rw [exTypes1_eq t, div_self hW1.ne']
      simp [cxμ]

/-- No perfect Bayesian equilibrium (Definition 232.1) of the counterexample has the strategy
profile `cxσ`: by action-determined beliefs player 2 keeps the prior after his own move `R`,
and then `D` (expected payoff `2/3`) is strictly better than `U` (`1/3`). -/
theorem cx_not_isPBE : ¬ ∃ μ, IsPBE cxGame cx_finite cxσ μ := by
  rintro ⟨μ, hP⟩
  have h1 : μ 0 [1] = μ 0 [] :=
    (hP.actionDetermined [] 1 (cx_mem.mpr (by decide))).1 0
      (by rw [mem_players_toSimultaneous]; decide)
  have h2 : μ 0 [] = cxPrior 0 := hP.correctInitial 0
  have hsD : IsBehavStrategy cxForm.toSimultaneous 1 fun _ x => if x = 1 then 1 else 0 :=
    cx_behav_of _ (fun _ x => by split_ifs <;> norm_num) fun _ => by simp
  have hSR := hP.seqRational [1] cx_nonterminal_one 1 rfl ⟨0, by decide⟩ _ hsD
  rw [cx_typePayoff_one, cx_typePayoff_one, h1, h2] at hSR
  simp [cxσ, cxPrior] at hSR
  norm_num at hSR

/-- **The converse fails** (MWG). A weak perfect Bayesian equilibrium (MWG Definition 9.C.3) of
the associated game of a finite Bayesian extensive game with observable actions need not come
from a perfect Bayesian equilibrium of O&R: `cxσ` with the beliefs `cxμ` is a weak PBE, but no
PBE has the strategies `cxσ`. -/
theorem isWeakPBE_not_isPBE :
    MWG.DynamicGames.IsWeakPBE
      ((assocForm cxGame).toMWG (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame))
      (fun j => (assocForm cxGame).toMWGBeh (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame) (assocProfile cxGame cxσ j))
      (toMWGBelief (assocForm cxGame) (prodBelief cxGame cxμ)) ∧
    ¬ ∃ μ, IsPBE cxGame cx_finite cxσ μ :=
  ⟨cx_isWeakPBE, cx_not_isPBE⟩

/-- **The converse fails** (Tirole): the same profile is a Tirole PBE ((11.1)-(11.2)) of the
associated game and the strategy profile of no PBE of O&R. -/
theorem isTPBE_not_isPBE :
    TIO.GameTheoryManual.IsTPBE
      ((assocForm cxGame).toMWG (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame))
      (fun j => (assocForm cxGame).toMWGBeh (assoc_finite cxGame cx_finite) (assoc_h0 cxGame)
        (assocPayoff cxGame) (assocProfile cxGame cxσ j))
      (toMWGBelief (assocForm cxGame) (prodBelief cxGame cxμ)) ∧
    ¬ ∃ μ, IsPBE cxGame cx_finite cxσ μ :=
  ⟨(TIO.GameTheoryManual.isTPBE_iff_isWeakPBE _ _ _).mpr cx_isWeakPBE, cx_not_isPBE⟩

end OR.PerfectBayesian

namespace OR.PerfectBayesian

open OR.PerfectInformation Function

/-! ### Signaling games: O&R's PBE and MWG's signaling PBE (claim 12.3.p) -/

variable {M R : Type*} [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M]
  [DecidableEq R] {Θ : Fin 2 → Type*} [∀ i, Fintype (Θ i)]

/-- **Claim** (O&R, §12.3.1, p. 237), bridge. The signaling game of MWG's Appendix A to
Chapter 13 (`MWG.AdverseSelection.SignalingGame`, one responder) with the payoffs of the
signaling game `sigBEGOA`: player 1's payoff `u₁(a, s, θ) = u₁(θ, a, s₂)`, player 2's
`u₂(θ, a, s₂)`. -/
def toMWG13 (u : Fin 2 → Θ 0 → M → R → ℝ) :
    MWG.AdverseSelection.SignalingGame (Θ 0) M Unit (fun _ => R) where
  u1 m s θ := u 0 θ m (s ())
  u _ m s θ := u 1 θ m (s ())

/-- The pure strategy profile of a signaling game in which type `t` of player 1 sends the
message `aS t` and player 2 answers the message `m` by `sS m`. -/
def sigPure (aS : Θ 0 → M) (sS : M → R) : (j : Fin 2) → Θ j → List (M ⊕ R) → M ⊕ R → ℝ :=
  Fin.cons (fun t _ x => if x = Sum.inl (aS t) then 1 else 0)
    (fun _ _ h x => match h with
      | Sum.inl m :: _ => if x = Sum.inr (sS m) then 1 else 0
      | _ => 0)

/-- The beliefs of a signaling game given MWG's beliefs `µ(m)` after each message: player 2
believes `µ(m)` after `(m)` and `(m, r)`, the prior at `∅`; player 2's type is known. -/
def sigBel (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) :
    (j : Fin 2) → List (M ⊕ R) → Θ j → ℝ :=
  Fin.cons (fun h t => match h with
      | Sum.inl m :: _ => μ' m t
      | _ => p 0 t)
    (fun i _ t => p i.succ t)

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [∀ i, Fintype (Θ i)] in
theorem sigPure_zero (aS : Θ 0 → M) (sS : M → R) (t : Θ 0) (h : List (M ⊕ R)) (x : M ⊕ R) :
    sigPure aS sS 0 t h x = if x = Sum.inl (aS t) then 1 else 0 :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [∀ i, Fintype (Θ i)] in
theorem sigPure_one (aS : Θ 0 → M) (sS : M → R) (w : Θ 1) (m : M) (h : List (M ⊕ R))
    (x : M ⊕ R) : sigPure aS sS 1 w (Sum.inl m :: h) x = if x = Sum.inr (sS m) then 1 else 0 :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sigBel_zero_msg (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) (m : M)
    (h : List (M ⊕ R)) (t : Θ 0) : sigBel p μ' 0 (Sum.inl m :: h) t = μ' m t :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sigBel_zero_nil (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) (t : Θ 0) :
    sigBel (R := R) p μ' 0 [] t = p 0 t :=
  rfl

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sigBel_one (p : (i : Fin 2) → Θ i → ℝ) (μ' : M → Θ 0 → ℝ) (h : List (M ⊕ R))
    (t : Θ 1) : sigBel p μ' 1 h t = p 1 t :=
  rfl

variable (p : (i : Fin 2) → Θ i → ℝ) (hp : ∀ i t, 0 < p i t) (hp1 : ∀ i, ∑ t, p i t = 1)
  (u : Fin 2 → Θ 0 → M → R → ℝ) (aS : Θ 0 → M) (sS : M → R) (μ' : M → Θ 0 → ℝ)

omit [Fintype R] in
/-- Player 1's expected payoff against `sS`: `∑ₘ s(∅)(m) u₁(t, m, sS(m))`. -/
theorem sig_pure_sender [Finite R] (s : List (M ⊕ R) → M ⊕ R → ℝ) (t : Θ 0) :
    typePayoff (sigBEGOA M R p hp hp1 u) sigForm_finite (sigPure aS sS) (sigBel p μ') 0 s t [] =
      ∑ m, s [] (Sum.inl m) * u 0 t m (sS m) := by
  have := Fintype.ofFinite R
  rw [sig_typePayoff_sender]
  have hin : ∀ (b : Θ 1) (m : M),
      ∑ r, sigPure aS sS 1 b [Sum.inl m] (Sum.inr r) * u 0 t m r = u 0 t m (sS m) := by
    intro b m
    simp only [sigPure_one, Sum.inr.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  simp only [sigBel_one, hin]
  rw [← Finset.sum_mul, hp1 1, one_mul]

omit [Fintype M] in
/-- Player 2's expected payoff after `(m)`: `∑_θ µ(m)(θ) ∑ᵣ s((m))(r) u₂(θ, m, r)`. -/
theorem sig_pure_receiver [Finite M] (s : List (M ⊕ R) → M ⊕ R → ℝ) (w : Θ 1) (m : M) :
    typePayoff (sigBEGOA M R p hp hp1 u) sigForm_finite (sigPure aS sS) (sigBel p μ') 1 s w
        [Sum.inl m] =
      ∑ a, μ' m a * ∑ r, s [Sum.inl m] (Sum.inr r) * u 1 a m r :=
  sig_typePayoff_receiver p hp hp1 u _ _ s w m

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq M] [DecidableEq R]
  [∀ i, Fintype (Θ i)] in
theorem sig_comp {j : Fin 2} {a a' : M ⊕ R}
    (e : (sigForm M R).toSimultaneous.comp j a = (sigForm M R).toSimultaneous.comp j a') :
    a = a' :=
  e

omit [DecidableEq M] [DecidableEq R] in
/-- A behavioral strategy of player 1 in a signaling game puts probability one on messages. -/
theorem sig_sum_inl {s : List (M ⊕ R) → M ⊕ R → ℝ}
    (hs : IsBehavStrategy (sigForm M R).toSimultaneous 0 s) : ∑ m, s [] (Sum.inl m) = 1 := by
  obtain ⟨-, h0, h1⟩ := hs [] (sigForm_isNonterminal_iff.mpr (Or.inl rfl)) rfl
  rw [Fintype.sum_sum_type] at h1
  have hz : ∑ r : R, s [] (Sum.inr r) = 0 := Finset.sum_eq_zero fun r _ => h0 _ fun hr =>
    sigForm_not_mem_inr r ((mem_actionSetOf_toSimultaneous _).mp hr)
  rw [hz, add_zero] at h1
  exact h1

omit [DecidableEq M] [DecidableEq R] in
/-- A behavioral strategy of player 2 in a signaling game puts probability one on
responses. -/
theorem sig_sum_inr {s : List (M ⊕ R) → M ⊕ R → ℝ}
    (hs : IsBehavStrategy (sigForm M R).toSimultaneous 1 s) (m : M) :
    ∑ r, s [Sum.inl m] (Sum.inr r) = 1 := by
  obtain ⟨-, h0, h1⟩ := hs [Sum.inl m] (sigForm_isNonterminal_iff.mpr (Or.inr ⟨m, rfl⟩)) rfl
  rw [Fintype.sum_sum_type] at h1
  have hz : ∑ m' : M, s [Sum.inl m] (Sum.inl m') = 0 := Finset.sum_eq_zero fun m' _ => h0 _
    fun hr => sigForm_not_mem_inl_inl m m' ((mem_actionSetOf_toSimultaneous _).mp hr)
  rw [hz, zero_add] at h1
  exact h1

omit [∀ i, Fintype (Θ i)] in
/-- The pure profile is a profile of behavioral strategies. -/
theorem sigPure_behav :
    ∀ j t, IsBehavStrategy (sigForm M R).toSimultaneous j (sigPure aS sS j t) := by
  intro j t h hn hj
  rw [mem_players_toSimultaneous] at hj
  rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rw [sigPure_zero]
      split <;> norm_num
    · rw [sigPure_zero]
      split
      · rename_i hxe
        subst hxe
        exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, _, rfl⟩))) hx
      · rfl
    · simp [sigPure_zero]
  · rw [sigForm_player_cons] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rw [sigPure_one]
      split <;> norm_num
    · rw [sigPure_one]
      split
      · rename_i hxe
        subst hxe
        exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, _, rfl, rfl⟩))) hx
      · rfl
    · simp [sigPure_one]

omit [Fintype M] [Fintype R] [Nonempty M] [Nonempty R] [DecidableEq R] [∀ i, Fintype (Θ i)] in
/-- The indicator of `aS t = a`, whatever the proof of decidability used. -/
theorem sig_ite_eq (a : M) (t : Θ 0) (inst : Decidable (aS t = a)) :
    @ite ℝ (aS t = a) inst (p 0 t) 0 = (if a = aS t then (1 : ℝ) else 0) * p 0 t := by
  by_cases h : aS t = a
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Claim** (O&R, §12.3.1, p. 237), bridge to MWG. In a finite signaling game, the pure
strategy profile `(aS, sS)` with the beliefs `µ(m)` after the message `m` (`sigBel`) is a
perfect Bayesian equilibrium of O&R (Definition 232.1) iff `(aS, sS, µ)` is a perfect Bayesian
equilibrium of MWG's signaling game (Appendix A to Chapter 13, p. 468, `IsPBE`). In signaling
games action-determined beliefs and Bayesian updating off the path add nothing. -/
theorem sig_isPBE_iff :
    IsPBE (sigBEGOA M R p hp hp1 u) sigForm_finite (sigPure aS sS) (sigBel p μ') ↔
      (toMWG13 u).IsPBE (p 0) aS (fun m _ => sS m) μ' := by
  constructor
  · intro hP
    refine ⟨fun θ a => ?_, fun a θ ⟨θ', hθ'⟩ => ?_, fun a => ⟨?_, fun j r => ?_⟩⟩
    · -- (i): a pure deviation of type `θ`
      have hs : IsBehavStrategy (sigForm M R).toSimultaneous 0
          (fun _ x => if x = Sum.inl a then 1 else 0) := by
        have := sigPure_behav (fun _ => a) sS 0 θ
        exact this
      have := hP.seqRational [] (sigForm_isNonterminal_iff.mpr (Or.inl rfl)) 0 rfl θ _ hs
      rw [sig_pure_sender, sig_pure_sender] at this
      simpa [sigPure_zero, toMWG13] using this
    · -- (ii): Bayes' rule on the path
      have hbu := hP.bayes [] (Sum.inl a) (sigForm_append_mem.mpr (Or.inl ⟨rfl, a, rfl⟩)) 0 rfl
        ⟨θ', by rw [sigBel_zero_nil]; exact hp 0 θ', by simp [sigPure_zero, hθ']⟩ θ
      simp only [List.nil_append, sigBel_zero_msg, sigBel_zero_nil, sigPure_zero,
        Sum.inl.injEq] at hbu
      have hS : 0 < ∑ t, (if a = aS t then (1 : ℝ) else 0) * p 0 t :=
        lt_of_lt_of_le (by simpa [hθ'] using hp 0 θ') (Finset.single_le_sum
          (f := fun t => (if a = aS t then (1 : ℝ) else 0) * p 0 t)
          (fun t _ => mul_nonneg (by split <;> norm_num) (hp 0 t).le) (Finset.mem_univ θ'))
      rw [Finset.sum_filter]
      simp only [sig_ite_eq p aS]
      rw [hbu, div_mul_cancel₀ _ hS.ne']
    · -- (iii) beliefs
      obtain ⟨h0, h1⟩ := hP.beliefs 0 [Sum.inl a] (sigForm_isNonterminal_iff.mpr (Or.inr ⟨a, rfl⟩))
      exact ⟨fun t => h0 t, h1, fun _ _ => Set.mem_univ _⟩
    · -- (iii) player 2's response is a best reply
      obtain ⟨w⟩ : Nonempty (Θ 1) := Fintype.card_pos_iff.mp
        ((sigBEGOA M R p hp hp1 u).card_types_pos 1)
      have hs : IsBehavStrategy (sigForm M R).toSimultaneous 1
          (sigPure aS (fun _ => r) 1 w) := sigPure_behav aS _ 1 w
      have := hP.seqRational [Sum.inl a] (sigForm_isNonterminal_iff.mpr (Or.inr ⟨a, rfl⟩)) 1
        rfl w _ hs
      rw [sig_pure_receiver, sig_pure_receiver] at this
      simp only [sigPure_one, Sum.inr.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at this
      simpa [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13] using this
  · rintro ⟨hi, hii, hiii⟩
    refine ⟨sigPure_behav aS sS, fun i h hh => ?_, fun h hh i hi' t s hs => ?_, fun i => ?_,
      fun h a ha => ?_, fun h a ha i hi' hex t' => ?_⟩
    · -- beliefs
      rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩ <;>
        rcases fin_two_cases i with rfl | rfl
      · exact ⟨fun t => (hp 0 t).le, hp1 0⟩
      · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
      · exact ⟨fun t => (hiii m).1.1 t, (hiii m).1.2.1⟩
      · exact ⟨fun t => (hp 1 t).le, hp1 1⟩
    · -- sequential rationality
      rw [mem_players_toSimultaneous] at hi'
      rcases sigForm_isNonterminal_iff.mp hh with rfl | ⟨m, rfl⟩
      · rw [sigForm_player_nil] at hi'
        subst hi'
        rw [sig_pure_sender, sig_pure_sender]
        have hown : ∑ m, sigPure aS sS 0 t [] (Sum.inl m) * u 0 t m (sS m) =
            u 0 t (aS t) (sS (aS t)) := by
          simp [sigPure_zero]
        rw [hown]
        calc ∑ m, s [] (Sum.inl m) * u 0 t m (sS m)
            ≤ ∑ m, s [] (Sum.inl m) * u 0 t (aS t) (sS (aS t)) :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hi t m)
                ((hs [] hh rfl).1 _)
          _ = u 0 t (aS t) (sS (aS t)) := by rw [← Finset.sum_mul, sig_sum_inl hs, one_mul]
      · rw [sigForm_player_cons] at hi'
        subst hi'
        rw [sig_pure_receiver, sig_pure_receiver]
        have hne := (hiii m).2 ()
        have hbr : ∀ r, ∑ a, μ' m a * u 1 a m r ≤ ∑ a, μ' m a * u 1 a m (sS m) := by
          intro r
          have := hne r
          simpa [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13] using this
        simp only [sigPure_one, Sum.inr.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ r, ∑ a, μ' m a * (s [Sum.inl m] (Sum.inr r) * u 1 a m r)
            = ∑ r, s [Sum.inl m] (Sum.inr r) * ∑ a, μ' m a * u 1 a m r :=
              Finset.sum_congr rfl fun r _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => by ring
          _ ≤ ∑ r, s [Sum.inl m] (Sum.inr r) * ∑ a, μ' m a * u 1 a m (sS m) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbr r)
                ((hs [Sum.inl m] hh rfl).1 _)
          _ = ∑ a, μ' m a * u 1 a m (sS m) := by rw [← Finset.sum_mul, sig_sum_inr hs, one_mul]
    · -- correct initial beliefs
      funext t
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · rfl
    · -- action-determined beliefs
      rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
      · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
        rw [mem_players_toSimultaneous, sigForm_player_nil] at hi
        rcases fin_two_cases i with rfl | rfl
        · exact absurd rfl hi
        · rfl
      · refine ⟨fun i hi => ?_, fun i _ a' _ e => by rw [sig_comp e]⟩
        rw [mem_players_toSimultaneous, sigForm_player_cons] at hi
        rcases fin_two_cases i with rfl | rfl
        · rfl
        · exact absurd rfl hi
    · -- Bayesian updating
      rw [mem_players_toSimultaneous] at hi'
      rcases sigForm_append_mem.mp ha with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
      · rw [sigForm_player_nil] at hi'
        subst hi'
        obtain ⟨θ', -, hσ⟩ := hex
        have hθ' : aS θ' = m := by
          by_contra hne
          simp [sigPure_zero, Ne.symm hne] at hσ
        have h2 := hii m t' ⟨θ', hθ'⟩
        rw [Finset.sum_filter] at h2
        simp only [sig_ite_eq p aS] at h2
        have hS : 0 < ∑ t, (if m = aS t then (1 : ℝ) else 0) * p 0 t :=
          lt_of_lt_of_le (by simpa [hθ'] using hp 0 θ') (Finset.single_le_sum
            (f := fun t => (if m = aS t then (1 : ℝ) else 0) * p 0 t)
            (fun t _ => mul_nonneg (by split <;> norm_num) (hp 0 t).le) (Finset.mem_univ θ'))
        simp only [List.nil_append, sigBel_zero_msg, sigBel_zero_nil, sigPure_zero,
          Sum.inl.injEq]
        rw [eq_div_iff hS.ne', h2]
      · rw [sigForm_player_cons] at hi'
        subst hi'
        obtain ⟨θ', -, hσ⟩ := hex
        simp only [sigBel_one] at hσ ⊢
        simp only [sigPure_one] at hσ ⊢
        have hr : r = sS m := by
          by_contra hne
          simp [hne] at hσ
        subst hr
        simp [hp1 1]

end OR.PerfectBayesian
