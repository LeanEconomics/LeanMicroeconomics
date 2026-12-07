/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.PayoffGeneral
import Mathlib.Topology.Sequences

/-!
# Sequential equilibria of the associated game are perfect Bayesian equilibria (general form)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3, p. 234: Proposition 234.1,
Exercise 234.2 (prove the proposition) and the claim preceding it (claim 12.3.i), for a finite
Bayesian extensive game with observable actions whose game form `Γ = F` may have several movers
after a history (O&R's general `SimultaneousGameForm`), with the sequentialised associated game
`sqForm G` of `ORPerfectBayesian.AssociatedGeneral`.

## The proof

Let `(β, µ)` be a sequential equilibrium of `sqForm G` and `βⁿ → β` completely mixed profiles
whose Bayes beliefs converge to `µ`. Every `βⁿ` is `sqProfile G σⁿ` for type-indexed strategies
`σⁿ` (`exists_sqProfile`), which give every available component positive probability, so every
history of `Γ` has positive likelihood for every type (`sqTypeLikelihood_pos`) and every
information set is reached (`infoReach_pos_sq`). Let `νⁿⱼ(h)` be the Bayes posterior of the type
of `j` after `h` (`sqTypePosterior`). By Bayes' rule in the associated game
(`sqBelief_eq_bayes_of_mem`) the Bayes belief of `βⁿ` at the history `sqPos θ h x r` of
`I(θᵢ, h, r)` is `∏_{j ≠ i} νⁿⱼ(h)(θⱼ)` times the earlier movers' probabilities
`σⁿₖ(θₖ)(h)(xₖ)`. A subsequence of the posteriors converges to some `µ'` (compactness); the
trembles converge to `σ` at every component that matters; hence
* the SE beliefs are `sqBelief G σ µ'`: `µ(I(θᵢ, h, r))(sqPos θ h x r) =
  ∏_{j ≠ i} µ'ⱼ(h)(θⱼ) · ∏_{s < r} σₖₛ(θₖₛ)(h)(xₖₛ)`, and summed over the members with the type
  profile `θ` they give the book's `∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`;
* correct initial beliefs, action-determined beliefs (a posterior about `i` depends only on
  `i`'s own component) and Bayesian updating hold for every `νⁿ` and pass to the limit;
* sequential rationality of `(σ, µ')` is that of `(β, µ)` (`condExpPayoff_sq_dev`).

## Departures

* The associated game with several movers after `h` is the sequentialised game of
  `ORPerfectBayesian.AssociatedGeneral` (the book does not define an extensive game with
  imperfect information and simultaneous moves; docs/corrections.md, item 6). Its beliefs at the
  information set of the `r`-th mover at `h` carry, besides the product of the type beliefs, the
  probabilities of the components already chosen by the earlier movers at `h`; the book's product
  formula is the marginal of these beliefs on the type profiles.
* As in `ORPerfectBayesian.SEtoPBE`, the printed product formula "for all `θ ∈ Θ` and `h ∈ H`" is
  read for the histories of the information sets; the `µ'ⱼ(h)` are probability measures at every
  `h ∈ H`, as printed.
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-- If every available component of player `j` has positive probability under `σⱼ(t)`, then
every history of `Γ` has positive likelihood `Lⱼ(t, h)` for type `t` of `j`. -/
theorem sqTypeLikelihood_pos {F : SimultaneousGameForm N X B}
    (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) (t : Θ j)
    (hσ : ∀ h x, h ++ [x] ∈ F.form.H → j ∈ F.players h → 0 < σ j t h (F.comp j x)) :
    ∀ h, h ∈ F.form.H → 0 < typeLikelihood F σ j t h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simp [typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
    rw [typeLikelihood_append]
    refine mul_pos (ih hh) ?_
    split_ifs with hj
    · exact hσ h x hx hj
    · exact zero_lt_one

variable [∀ i, Fintype (Θ i)] {F : SimultaneousGameForm N X B} (G : BEGOA F Θ)

/-- One more move of a mover `i ∈ P(h)` multiplies the weight `pᵢ(t) Lᵢ(t, h)` by the
probability `σᵢ(t)(h)(xᵢ)` of `i`'s component. -/
theorem sqTypeWeight_append_of_mem (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} (x : X) (hi : i ∈ F.players h) (t : Θ i) :
    sqTypeWeight G σ i (h ++ [x]) t = sqTypeWeight G σ i h t * σ i t h (F.comp i x) := by
  unfold sqTypeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte]
  ring

/-- A move in which `i` does not take part does not change the weight `pᵢ(t) Lᵢ(t, h)`. -/
theorem sqTypeWeight_append_of_not (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} (x : X) (hi : i ∉ F.players h) (t : Θ i) :
    sqTypeWeight G σ i (h ++ [x]) t = sqTypeWeight G σ i h t := by
  unfold sqTypeWeight
  rw [typeLikelihood_append]
  simp only [hi, ↓reduceIte, mul_one]

open Classical in
/-- The Bayes posterior `νⱼ(h)(t) = pⱼ(t) Lⱼ(t, h) / ∑ₜ' pⱼ(t') Lⱼ(t', h)` of the type of `j`
after the history `h` of `Γ` under the type-indexed profile `σ` (zero off `H`). -/
noncomputable def sqTypePosterior (σ : (k : N) → Θ k → List X → B k → ℝ) :
    (j : N) → List X → Θ j → ℝ :=
  fun j h t => if h ∈ F.form.H then sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t'
    else 0

theorem sqTypePosterior_of_mem (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N} {h : List X}
    (hh : h ∈ F.form.H) (t : Θ j) :
    sqTypePosterior G σ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t' := by
  simp [sqTypePosterior, hh]

theorem sqTypePosterior_of_not_mem (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N}
    {h : List X} (hh : h ∉ F.form.H) (t : Θ j) : sqTypePosterior G σ j h t = 0 := by
  simp [sqTypePosterior, hh]

/-- The posteriors sum to one where the weights are not all zero. -/
theorem sum_sqTypePosterior (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N} {h : List X}
    (hh : h ∈ F.form.H) (hpos : 0 < ∑ t, sqTypeWeight G σ j h t) :
    ∑ t, sqTypePosterior G σ j h t = 1 := by
  simp only [sqTypePosterior_of_mem G σ hh]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- The posterior at `∅` is the prior. -/
theorem sqTypePosterior_nil (σ : (k : N) → Θ k → List X → B k → ℝ) (i : N) :
    sqTypePosterior G σ i [] = G.prior i := by
  funext t
  rw [sqTypePosterior_of_mem G σ F.form.nil_mem]
  simp [sqTypeWeight, typeLikelihood, likeFrom, G.prior_sum]

/-- A move in which `i` does not take part does not change the posterior about `i`. -/
theorem sqTypePosterior_append_of_not (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) (hi : i ∉ F.players h) :
    sqTypePosterior G σ i (h ++ [x]) = sqTypePosterior G σ i h := by
  funext t
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
  simp only [sqTypePosterior_of_mem G σ hx, sqTypePosterior_of_mem G σ hh,
    sqTypeWeight_append_of_not G σ x hi]

/-- After `h` the posterior about a mover `i ∈ P(h)` depends only on `i`'s own component. -/
theorem sqTypePosterior_append_congr (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    {h : List X} {x x' : X} (hx : h ++ [x] ∈ F.form.H) (hx' : h ++ [x'] ∈ F.form.H)
    (hi : i ∈ F.players h) (e : F.comp i x = F.comp i x') :
    sqTypePosterior G σ i (h ++ [x]) = sqTypePosterior G σ i (h ++ [x']) := by
  funext t
  simp only [sqTypePosterior_of_mem G σ hx, sqTypePosterior_of_mem G σ hx',
    sqTypeWeight_append_of_mem G σ _ hi, e]

/-- Bayes' rule for the posteriors: after an action `x` at `h`, for a mover `i ∈ P(h)`,
`νᵢ(h, x)(t') = σᵢ(t')(h)(xᵢ) νᵢ(h)(t') / ∑ₜ σᵢ(t)(h)(xᵢ) νᵢ(h)(t)`. -/
theorem sqTypePosterior_append (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N} {h : List X}
    {x : X} (hx : h ++ [x] ∈ F.form.H) (hi : i ∈ F.players h)
    (hpos : 0 < ∑ t, sqTypeWeight G σ i h t) (t' : Θ i) :
    sqTypePosterior G σ i (h ++ [x]) t' =
      σ i t' h (F.comp i x) * sqTypePosterior G σ i h t' /
        ∑ t, σ i t h (F.comp i x) * sqTypePosterior G σ i h t := by
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
  simp only [sqTypePosterior_of_mem G σ hx, sqTypePosterior_of_mem G σ hh,
    sqTypeWeight_append_of_mem G σ x hi]
  set S := ∑ t, sqTypeWeight G σ i h t
  have e : ∑ t, σ i t h (F.comp i x) * (sqTypeWeight G σ i h t / S) =
      (∑ t, sqTypeWeight G σ i h t * σ i t h (F.comp i x)) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [e, show σ i t' h (F.comp i x) * (sqTypeWeight G σ i h t' / S) =
      sqTypeWeight G σ i h t' * σ i t' h (F.comp i x) / S by ring,
    div_div_div_cancel_right₀ hpos.ne']

/-- The weights `pⱼ(t) Lⱼ(t, h)` have a positive sum when every likelihood is positive. -/
theorem sum_sqTypeWeight_pos (σ : (k : N) → Θ k → List X → B k → ℝ) {j : N} {h : List X}
    (hL : ∀ t, 0 < typeLikelihood F σ j t h) : 0 < ∑ t, sqTypeWeight G σ j h t := by
  obtain ⟨t0⟩ : Nonempty (Θ j) := Fintype.card_pos_iff.mp (G.card_types_pos j)
  exact Finset.sum_pos (fun t _ => mul_pos (G.prior_pos j t) (hL t)) ⟨t0, Finset.mem_univ t0⟩

/-- The posteriors lie in `[0, 1]`. -/
theorem sqTypePosterior_mem_Icc [∀ k, Fintype (B k)] (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (j : N) (h : List X) (t : Θ j) :
    sqTypePosterior G σ j h t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hh : h ∈ F.form.H
  · rw [sqTypePosterior_of_mem G σ hh]
    have h0 : ∀ t, 0 ≤ sqTypeWeight G σ j h t := sqTypeWeight_nonneg G σ hσ j hh
    exact ⟨div_nonneg (h0 t) (Finset.sum_nonneg fun t _ => h0 t),
      div_le_one_of_le₀ (Finset.single_le_sum (f := fun t => sqTypeWeight G σ j h t)
        (fun t _ => h0 t) (Finset.mem_univ t)) (Finset.sum_nonneg fun t _ => h0 t)⟩
  · rw [sqTypePosterior_of_not_mem G σ hh]
    exact ⟨le_rfl, zero_le_one⟩

variable [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)]
  [∀ k, DecidableEq (B k)] [∀ i, DecidableEq (Θ i)] (hfin : F.form.H.Finite)

/-- Every information set `I(θᵢ, h, r)` is reached with positive probability when every
available component has positive probability. -/
theorem infoReach_pos_sq (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t h x, h ++ [x] ∈ F.form.H → k ∈ F.players h → 0 < σ k t h (F.comp k x))
    {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ} (hx : h ++ [x] ∈ F.form.H)
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    0 < ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l := by
  have hr : r ≤ (sqMovers F h).length := (sq_lt_of_getElem_opt_eq_some hi).le
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
  rw [infoFinset_sq G hfin hi hm]
  refine Finset.sum_pos (fun l hl => ?_) ⟨sqPos F θ h x r,
    (mem_sqLayer G hfin hr).mpr ⟨θ, x, hx, rfl, rfl⟩⟩
  obtain ⟨θ', x', hx', -, rfl⟩ := (mem_sqLayer G hfin hr).mp hl
  rw [behavOutcome_sqPos G hfin σ θ' hx' hr, stepsProb_eq_prod_typeLikelihood]
  refine mul_pos (mul_pos (G.jointPrior_pos θ') (Finset.prod_pos fun j _ =>
    sqTypeLikelihood_pos σ j (θ' j) (fun g y hy hj => hσ j _ g y hy hj) h hh))
    (List.prod_pos fun a ha => ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  exact hσ k (θ' k) h x' hx' ((mem_sqMovers F).mp (List.mem_of_mem_take hk))

/-- Project 11's conditional expected payoff at `S` depends on the beliefs only through their
values on `S`. -/
theorem condExpPayoff_congr_sq (β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ)
    {μ μ' : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ} {i : N}
    (S : (sqForm G).InfoSet i) (hμ : ∀ l ∈ S.1, μ i S l = μ' i S l) (j : N) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ S j =
      condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ' S j := by
  unfold condExpPayoff condOutcome
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hμ l ((mem_infoFinset S).mp hl)]

open Classical in
/-- **Proposition 234.1** (O&R, p. 234), for a general game form `Γ` (several movers after a
history). Let `(β, µ)` be a sequential equilibrium of the (sequentialised) extensive game
associated with the finite Bayesian extensive game with observable actions `G`, and let
`σᵢ(θᵢ)(h) = βᵢ(I(θᵢ, h, r))` (`sqProfile G σ i = β i`). Then there are probability measures
`µ'ⱼ(h)` on `Θⱼ` (`h ∈ H`) such that
* at every history of every information set the beliefs `µ` are `sqBelief G σ µ'`: at the history
  `sqPos θ h x r` of the information set of the `r`-th mover `i` at `h`,
  `µ = ∏_{j ≠ i} µ'ⱼ(h)(θⱼ) · ∏_{s < r} σₖₛ(θₖₛ)(h)(xₖₛ)` (the types of the others and the
  components already chosen by the earlier movers at `h`);
* the book's formula: the total belief of the histories of `I(θᵢ, h, r)` with type profile `θ`
  is `∏_{j ≠ i} µ'ⱼ(h)(θⱼ)`;
* `((σᵢ), (µ'ᵢ))` is a perfect Bayesian equilibrium of `G`. -/
theorem proposition_234_1_general
    {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List X → B j → ℝ, (∀ i, sqProfile G σ i = β i) ∧
      ∃ μ' : (j : N) → List X → Θ j → ℝ,
        (∀ j h, h ∈ F.form.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ μ' i S l) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          sqPos F θ h x r ∈ S.1 →
          μ i S (sqPos F θ h x r) = (∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) *
            (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          h ++ [x] ∈ F.form.H →
          (sqMovers F h)[r]? = some i → sqPos F θ h x r ∈ S.1 →
          ∀ θ' : (j : N) → Θ j, θ' i = θ i →
            ∑ l ∈ (infoFinset (sqForm G) (sq_finite G hfin) S.1).filter
              (fun l => sqHead l = some θ'), μ i S l =
              ∏ j ∈ Finset.univ.erase i, μ' j h (θ' j)) ∧
        IsPBE G hfin σ μ' := by
  obtain ⟨⟨hβ, -⟩, hSR, βs, hcm, hlim, hbel⟩ := hSE
  -- the type-indexed strategies of `β` and of the trembles `βⁿ`
  have hex : ∀ j, ∃ τ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G τ j = β j :=
    fun j => exists_sqProfile G (β j) (hβ j)
  choose τ hτ using hex
  obtain ⟨σ, hσβ⟩ : ∃ σ : (j : N) → Θ j → List X → B j → ℝ, ∀ j, sqProfile G σ j = β j :=
    ⟨fun j => τ j j, hτ⟩
  have hexs : ∀ n j, ∃ τ : (k : N) → Θ k → List X → B k → ℝ, sqProfile G τ j = βs n j :=
    fun n j => exists_sqProfile G (βs n j) ((hcm n).1 j)
  choose τs hτs using hexs
  obtain ⟨σs, hσs⟩ : ∃ σs : ℕ → (j : N) → Θ j → List X → B j → ℝ,
      ∀ n j, sqProfile G (σs n) j = βs n j := ⟨fun n j => τs n j j, hτs⟩
  have hprof : β = sqProfile G σ := funext fun j => (hσβ j).symm
  have hprofs : ∀ n, βs n = sqProfile G (σs n) := fun n => funext fun j => (hσs n j).symm
  have hσb : ∀ j t, IsBehavStrategy F j (σ j t) := fun j =>
    (isBehavioral_sqProfile G σ j).mp (by rw [hσβ j]; exact hβ j)
  have hσsb : ∀ n j t, IsBehavStrategy F j (σs n j t) := fun n j =>
    (isBehavioral_sqProfile G (σs n) j).mp (by rw [hσs n j]; exact (hcm n).1 j)
  obtain ⟨θ0⟩ := sq_nonempty_profiles G
  have hidx : ∀ {j : N} {h : List X}, j ∈ F.players h → ∃ r : ℕ, (sqMovers F h)[r]? = some j := by
    intro j h hj
    obtain ⟨r, hr, e⟩ := List.getElem_of_mem ((mem_sqMovers F).mpr hj)
    exact ⟨r, List.getElem?_eq_some_iff.mpr ⟨hr, e⟩⟩
  have hmk : ∀ j (t : Θ j) h x r, h ++ [x] ∈ F.form.H → (sqMovers F h)[r]? = some j →
      MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h x r) :=
    fun j t h x r hx hr => (movesAt_sq_iff G).mpr ⟨_, h, x, r, hx, hr, rfl⟩
  have hval : ∀ (τ : (k : N) → Θ k → List X → B k → ℝ) (j : N) (t : Θ j) (h : List X) (x : X)
      (r : ℕ) (hj : (sqMovers F h)[r]? = some j)
      (hm : MovesAt (sqForm G).base j (sqPos F (update θ0 j t) h x r)) (b : B j),
      sqProfile G τ j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, b⟩)) = τ j t h b := by
    intro τ j t h x r hj hm b
    have e := behavAt_sqProfile G τ hj hm b
    rw [update_self] at e
    exact e
  -- the trembles give every available component positive probability
  have hσspos : ∀ n j (t : Θ j) h x, h ++ [x] ∈ F.form.H → j ∈ F.players h →
      0 < σs n j t h (F.comp j x) := by
    intro n j t h x hx hj
    obtain ⟨r, hr⟩ := hidx hj
    have hm := hmk j t h x r hx hr
    have hc := (hcm n).2 j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, F.comp j x⟩))
      ((mem_actionsAt_sq G hx hr hm).mpr ⟨F.comp j x, ⟨x, hx, rfl⟩, rfl⟩)
    rw [← hσs n j, hval _ j t h x r hr hm] at hc
    exact hc
  have hL : ∀ n j t h, h ∈ F.form.H → 0 < typeLikelihood F (σs n) j t h :=
    fun n j t => sqTypeLikelihood_pos (σs n) j t fun h x hx hj => hσspos n j t h x hx hj
  have hWpos : ∀ n j h, h ∈ F.form.H → 0 < ∑ t, sqTypeWeight G (σs n) j h t :=
    fun n j h hh => sum_sqTypeWeight_pos G (σs n) fun t => hL n j t h hh
  -- the trembles converge to `σ` at every component that matters
  have hσconv : ∀ j (t : Θ j) h x (b : B j), h ++ [x] ∈ F.form.H → j ∈ F.players h →
      Tendsto (fun n => σs n j t h b) atTop (𝓝 (σ j t h b)) := by
    intro j t h x b hx hj
    obtain ⟨r, hr⟩ := hidx hj
    have hm := hmk j t h x r hx hr
    have hc := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim j)
      ((sqForm G).infoOf hm)) (Sum.inr (Sum.inl ⟨j, b⟩))
    have e : β j ((sqForm G).infoOf hm) (Sum.inr (Sum.inl ⟨j, b⟩)) = σ j t h b := by
      rw [← hσβ j, hval _ j t h x r hr hm]
    rw [e] at hc
    exact hc.congr fun n => by rw [← hσs n j, hval _ j t h x r hr hm]
  -- a convergent subsequence of the posteriors
  have hνK : ∀ n, sqTypePosterior G (σs n) ∈ Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List X => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1 := fun n =>
    Set.mem_univ_pi.mpr fun j => Set.mem_univ_pi.mpr fun h => Set.mem_univ_pi.mpr fun t =>
      sqTypePosterior_mem_Icc G (σs n) (hσsb n) j h t
  have hK : IsCompact (Set.univ.pi fun j : N =>
      Set.univ.pi fun _ : List X => Set.univ.pi fun _ : Θ j => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc
  obtain ⟨ν', hν'K, φ, hφ, hconv⟩ := hK.tendsto_subseq hνK
  have hco : ∀ j h t, Tendsto (fun n => sqTypePosterior G (σs (φ n)) j h t) atTop
      (𝓝 (ν' j h t)) :=
    fun j h t => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv j) h) t
  have hν'01 : ∀ j h t, ν' j h t ∈ Set.Icc (0 : ℝ) 1 := fun j h t =>
    Set.mem_univ_pi.mp (Set.mem_univ_pi.mp (Set.mem_univ_pi.mp hν'K j) h) t
  have hν'sum : ∀ j h, h ∈ F.form.H → ∑ t, ν' j h t = 1 := by
    intro j h hh
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun t _ => hco j h t) ?_
    exact tendsto_const_nhds.congr fun n =>
      (sum_sqTypePosterior G (σs (φ n)) hh (hWpos _ j h hh)).symm
  -- the SE beliefs are the beliefs `sqBelief G σ ν'`
  have hprod : ∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ ν' i S l := by
    intro i S l hl
    obtain ⟨θ, h, x, r, hx, hi, rfl⟩ := (movesAt_sq_iff G).mp (movesAt_of_mem S hl)
    have hm : MovesAt (sqForm G).base i (sqPos F θ h x r) := movesAt_of_mem S hl
    have hS : (sqForm G).infoOf hm = S := infoOf_eq_of_mem S hl
    subst hS
    have hbel' := (hbel i _ _ hl).comp hφ.tendsto_atTop
    have hlimP : Tendsto (fun n => (∏ j ∈ Finset.univ.erase i,
        sqTypePosterior G (σs (φ n)) j h (θ j)) *
          (((sqMovers F h).take r).map fun k => σs (φ n) k (θ k) h (F.comp k x)).prod) atTop
        (𝓝 ((∏ j ∈ Finset.univ.erase i, ν' j h (θ j)) *
          (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod)) :=
      (tendsto_finsetProd _ fun j _ => hco j h (θ j)).mul (tendsto_list_prod _ fun k hk =>
        (hσconv k (θ k) h x (F.comp k x) hx
          ((mem_sqMovers F).mp (List.mem_of_mem_take hk))).comp hφ.tendsto_atTop)
    rw [sqBelief_sqPos]
    refine tendsto_nhds_unique hbel' (hlimP.congr fun n => ?_)
    change _ = bayesBeliefs (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
      (βs (φ n)) i ((sqForm G).infoOf hm) (sqPos F θ h x r)
    rw [hprofs (φ n), ← sqBelief_sqPos G (σs (φ n)) (sqTypePosterior G (σs (φ n)))
      ((sqForm G).infoOf hm)]
    exact sqBelief_eq_bayes_of_mem G hfin (σs (φ n)) (hσsb (φ n)) _
      (fun h' hh' _ j t => sqTypePosterior_of_mem G _ hh' t) hm
      (infoReach_pos_sq G hfin (σs (φ n)) (hσspos (φ n)) hx hi hm) hl
  -- correct initial beliefs
  have hinit : ∀ i, ν' i [] = G.prior i := by
    intro i
    funext t
    refine tendsto_nhds_unique (hco i [] t) ?_
    exact tendsto_const_nhds.congr fun n => by rw [sqTypePosterior_nil]
  refine ⟨σ, hσβ, ν', fun j h hh => ⟨fun t => (hν'01 j h t).1, hν'sum j h hh⟩, hprod,
    fun i S θ h x r hl => by rw [hprod i S _ hl, sqBelief_sqPos], ?_, ?_⟩
  · -- the book's product formula, as the marginal of the beliefs on the type profiles
    intro i S θ h x r hx hi hl θ' hθ'
    have hm : MovesAt (sqForm G).base i (sqPos F θ h x r) := movesAt_of_mem S hl
    have hS : (sqForm G).infoOf hm = S := infoOf_eq_of_mem S hl
    subst hS
    rw [Finset.sum_congr rfl fun l hl' =>
      hprod i _ l ((mem_infoFinset _).mp (Finset.mem_filter.mp hl').1)]
    convert sum_sqBelief_type G hfin σ hσb ν' hx hi hm hθ'
  refine
    { behav := hσb
      beliefs := fun j h hn => ⟨fun t => (hν'01 j h t).1, hν'sum j h hn.1⟩
      seqRational := ?_
      correctInitial := hinit
      actionDetermined := ?_
      bayes := ?_ }
  · -- sequential rationality, from that of the sequential equilibrium
    intro h hn i hi t s hs
    obtain ⟨x, hx⟩ := hn.2
    obtain ⟨r, hr⟩ := hidx hi
    have hm := hmk i t h x r hx hr
    have hβ' : (sqForm G).IsBehavioral i (sqProfile G (update σ i fun _ => s) i) :=
      (isBehavioral_sqProfile G _ i).mpr fun _ => by rw [update_self]; exact hs
    have hcongr : ∀ β'' : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ,
        condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β'' μ
          ((sqForm G).infoOf hm) i =
        condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β''
          (sqBelief G σ ν') ((sqForm G).infoOf hm) i :=
      fun β'' => condExpPayoff_congr_sq G hfin β'' _ (fun l hl => hprod i _ l hl) i
    have key := hSR i ((sqForm G).infoOf hm) _ hβ'
    rw [hprof, hcongr, hcongr, condExpPayoff_sq_dev G hfin σ _ ν' hr hm,
      condExpPayoff_sq G hfin σ ν' hr hm] at key
    simp only [update_self] at key
    exact key
  · -- action-determined beliefs
    intro h a ha
    refine ⟨fun i hi => ?_, fun i hi a' ha' e => ?_⟩
    · funext t
      refine tendsto_nhds_unique (hco i (h ++ [a]) t) ?_
      exact (hco i h t).congr fun n => by rw [sqTypePosterior_append_of_not G _ ha hi]
    · funext t
      refine tendsto_nhds_unique (hco i (h ++ [a]) t) ?_
      exact (hco i (h ++ [a']) t).congr fun n => by
        rw [sqTypePosterior_append_congr G _ ha ha' hi e]
  · -- Bayesian updating
    intro h a ha i hi ⟨t0, ht0μ, ht0σ⟩ t'
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [a] ha
    have hn : F.form.IsNonterminal h := F.form.isNonterminal_iff.mpr ⟨a, ha⟩
    have hconvσ : ∀ t, Tendsto (fun n => σs (φ n) i t h (F.comp i a)) atTop
        (𝓝 (σ i t h (F.comp i a))) :=
      fun t => (hσconv i t h a (F.comp i a) ha hi).comp hφ.tendsto_atTop
    have hden : 0 < ∑ t, σ i t h (F.comp i a) * ν' i h t :=
      Finset.sum_pos' (fun t _ => mul_nonneg ((hσb i t h hn hi).1 _) (hν'01 i h t).1)
        ⟨t0, Finset.mem_univ _, mul_pos ht0σ ht0μ⟩
    refine tendsto_nhds_unique (hco i (h ++ [a]) t') ?_
    refine (((hconvσ t').mul (hco i h t')).div (tendsto_finsetSum _ fun t _ =>
      (hconvσ t).mul (hco i h t)) hden.ne').congr fun n => ?_
    exact (sqTypePosterior_append G _ ha hi (hWpos _ i h hh) t').symm

open Classical in
/-- **Exercise 234.2** (O&R, p. 234), for a general game form `Γ`. "Prove the proposition":
Proposition 234.1, with the main difficulty that the beliefs of the sequential equilibrium are
reproduced by common independent beliefs `µ'ⱼ(h)` about the players' types (together with the
earlier movers' strategies at `h`, inside the block of simultaneous moves at `h`). -/
theorem exercise_234_2_general
    {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ σ : (j : N) → Θ j → List X → B j → ℝ, (∀ i, sqProfile G σ i = β i) ∧
      ∃ μ' : (j : N) → List X → Θ j → ℝ,
        (∀ j h, h ∈ F.form.H → (∀ t, 0 ≤ μ' j h t) ∧ ∑ t, μ' j h t = 1) ∧
        (∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ μ' i S l) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          sqPos F θ h x r ∈ S.1 →
          μ i S (sqPos F θ h x r) = (∏ j ∈ Finset.univ.erase i, μ' j h (θ j)) *
            (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod) ∧
        (∀ i (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j) (h : List X) (x : X) (r : ℕ),
          h ++ [x] ∈ F.form.H →
          (sqMovers F h)[r]? = some i → sqPos F θ h x r ∈ S.1 →
          ∀ θ' : (j : N) → Θ j, θ' i = θ i →
            ∑ l ∈ (infoFinset (sqForm G) (sq_finite G hfin) S.1).filter
              (fun l => sqHead l = some θ'), μ i S l =
              ∏ j ∈ Finset.univ.erase i, μ' j h (θ' j)) ∧
        IsPBE G hfin σ μ' :=
  proposition_234_1_general G hfin hSE

/-- **Claim** (O&R, §12.3, p. 234), for a general game form `Γ`. Every sequential equilibrium
`(β, µ)` of the (sequentialised) extensive game associated with a finite Bayesian extensive game
with observable actions is equivalent to a perfect Bayesian equilibrium `((σᵢ), (µ'ᵢ))`: the
same behaviour (`βᵢ(I(θᵢ, h, r)) = σᵢ(θᵢ)(h)`) and the same beliefs (`µ` agrees on every
information set with the beliefs `sqBelief G σ µ'` induced by the PBE, claim 12.3.c). -/
theorem claim_12_3_i_general {β : (j : N) → (sqForm G).InfoSet j → SqAct Θ X B → ℝ}
    {μ : (j : N) → (sqForm G).InfoSet j → List (SqAct Θ X B) → ℝ}
    (hSE : IsSeqEquilibrium (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) β μ) :
    ∃ (σ : (j : N) → Θ j → List X → B j → ℝ) (μ' : (j : N) → List X → Θ j → ℝ),
      IsPBE G hfin σ μ' ∧ sqProfile G σ = β ∧
        ∀ i (S : (sqForm G).InfoSet i), ∀ l ∈ S.1, μ i S l = sqBelief G σ μ' i S l := by
  obtain ⟨σ, hσ, μ', -, hμ, -, -, hP⟩ := proposition_234_1_general G hfin hSE
  exact ⟨σ, μ', hP, funext hσ, hμ⟩

end OR.PerfectBayesian
