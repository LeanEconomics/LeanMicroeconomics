/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.AssociatedGeneral
import ORPerfectBayesian.Bridges

/-!
# Payoffs, outcomes and Bayes' rule in the associated game with simultaneous moves

Osborne and Rubinstein, *A Course in Game Theory*, §12.3, pp. 232-233, for a general game form
`Γ = F : SimultaneousGameForm N X B` (several movers after a history), with the sequentialised
associated game `sqForm G` of `ORPerfectBayesian.AssociatedGeneral`.

* **Payoffs.** `sqPayoff G`: `uⱼ(θ, z)` at the terminal history `sqHist θ z` (`liftPayoff_sq`);
  the terminal histories of `sqForm G` are the `sqHist θ z`, `z ∈ Z` (`sq_termSet`).
* **Path probabilities.** `pathProb_sq`: under `sqProfile G σ` the probability of the moves from
  `sqHist θ h` to `sqHist θ (h, y)` is the probability `stepsProb` of `y` after `h` under
  `(σⱼ(θⱼ))ⱼ`; `pathProb_sqPos`: to the node at which the first `r` movers at `(h, y)` have
  chosen their components of `x`, times their probabilities.
* **Outcomes.** `behavOutcome_sq`: `O(β)(sqHist θ h) = ∏ᵢ pᵢ(θᵢ) · P(h | σ(θ))`;
  `behavOutcome_sqPos` inside the block of moves at `h`.
* **Conditional expected payoffs.** `condExpPayoff_sq`: at every information set `I(θᵢ, h, r)`,
  with the beliefs `sqBelief G σ µ`, player `i`'s conditional expected payoff (project 11's
  `condExpPayoff`) is type `θᵢ`'s payoff `typePayoff` of Definition 232.1;
  `condExpPayoff_sq_dev`: the same after `i` switches to `σ'ᵢ` (the value is `typePayoff` of
  `σ'ᵢ(θᵢ)`).
* **Bayes' rule.** `sqBelief_eq_bayes`: on an information set reached with positive probability,
  if `µ` is the Bayes posterior of the types (`sqTypeWeight`), the beliefs `sqBelief G σ µ` are
  the Bayes beliefs `O(β)(l) / ∑_{l' ∈ I} O(β)(l')`.

## Assumptions

The action set `X`, the component sets `B k` and the type sets are finite and have decidable
equality (`Fintype`/`DecidableEq`), so that the actions `SqAct Θ X B` of the associated game are
(project 11's results need `[Fintype A] [DecidableEq A]`); `N` is finite with decidable
equality; `Γ` is finite (`hfin : F.form.H.Finite`).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function

variable {N X : Type*} {B : N → Type*} {Θ : N → Type*}

/-! ### Encoding lemmas -/

variable [Fintype N] (F : SimultaneousGameForm N X B)

/-- The moves playing `h ++ y` after `g`: those playing `h`, then those playing `y`. -/
theorem sqSteps_append_list :
    ∀ (g h y : List X), (sqSteps F g (h ++ y) : List (SqAct Θ X B)) =
      sqSteps F g h ++ sqSteps F (g ++ h) y
  | g, [], y => by simp [sqSteps]
  | g, x :: t, y => by
    simp [sqSteps, sqSteps_append_list (g ++ [x]) t y, List.append_assoc]

theorem sqHist_append_list (θ : (i : N) → Θ i) (h y : List X) :
    sqHist F θ (h ++ y) = sqHist F θ h ++ sqSteps F h y := by
  simp [sqHist, sqSteps_append_list]

theorem sqHist_prefix (θ : (i : N) → Θ i) (h y : List X) :
    sqHist F θ h <+: sqHist F θ (h ++ y) :=
  ⟨_, (sqHist_append_list F θ h y).symm⟩

theorem sqHist_prefix_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqHist F θ h <+: sqPos F θ h x r :=
  List.prefix_append _ _

theorem sqPos_prefix_sqPos (θ : (i : N) → Θ i) (h : List X) (x : X) {r r' : ℕ} (hr : r ≤ r') :
    sqPos F θ h x r <+: sqPos F θ h x r' := by
  rw [sqPos, sqPos, List.prefix_append_right_inj]
  have e : (sqBlock F h x : List (SqAct Θ X B)).take r =
      ((sqBlock F h x).take r').take r := by
    rw [List.take_take, min_eq_left hr]
  rw [e]
  exact List.take_prefix _ _

theorem sqPos_prefix_sqHist_append (θ : (i : N) → Θ i) (h : List X) (x : X) (r : ℕ) :
    sqPos F θ h x r <+: sqHist F θ (h ++ [x]) := by
  rw [sqHist_append]
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  rw [sqPos, List.prefix_append_right_inj]
  exact List.take_prefix _ _

/-- A history `sqPos θ'' h x r` that is an initial segment of `sqHist θ' z` has the type profile
`θ'` and `h` is an initial segment of `z`. -/
theorem sqPos_prefix_sqHist {θ'' θ' : (i : N) → Θ i} {h z : List X} {x : X} {r : ℕ}
    (hp : sqPos F θ'' h x r <+: sqHist F θ' z) : θ'' = θ' ∧ h <+: z := by
  refine ⟨?_, ?_⟩
  · have hp' := hp
    simp only [sqPos, sqHist, List.cons_append, List.cons_prefix_cons, Sum.inl.injEq] at hp'
    exact hp'.1
  · have hp' := hp.filterMap sqXOf
    have e1 : (sqPos F θ'' h x r).filterMap sqXOf = h := sqX_sqPos F θ'' h x r
    have e2 : (sqHist F θ' z).filterMap sqXOf = z := sqX_sqHist F θ' z
    rw [e1, e2] at hp'
    exact hp'

/-- Every node `sqPos θ h x r` (`(h, x) ∈ H`, `r ≤ |P(h)|`) has a successor. -/
theorem exists_sqPos_append {θ : (i : N) → Θ i} {h : List X} {x : X} {r : ℕ}
    (hx : h ++ [x] ∈ F.form.H) (hr : r ≤ (sqMovers F h).length) :
    ∃ a, sqPos F θ h x r ++ [a] ∈ sqH Θ F := by
  rcases hk : (sqMovers F h)[r]? with _ | k
  · have e : r = (sqMovers F h).length := le_antisymm hr (List.getElem?_eq_none_iff.mp hk)
    subst e
    exact ⟨_, (sqPos_full_append_mem F hx).mpr rfl⟩
  · exact ⟨_, (sq_append_mem F).mpr (Or.inr (Or.inl ⟨θ, h, x, r, k, hx, hk, rfl, rfl⟩))⟩

/-- `sqHist θ h` is terminal in the associated game iff `h` is terminal in `Γ`. -/
theorem sq_isFiniteTerminal_iff {θ : (i : N) → Θ i} {h : List X} :
    (sqExt Θ F).IsFiniteTerminal (sqHist F θ h) ↔ F.form.IsFiniteTerminal h := by
  constructor
  · rintro ⟨hm, hno⟩
    refine ⟨(sqHist_mem F).mp hm, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := exists_sqPos_append F (θ := θ) hx (Nat.zero_le _)
    rw [sqPos_zero] at ha
    exact hno a ha
  · rintro ⟨hm, hno⟩
    refine ⟨(sqHist_mem F).mpr hm, fun a ha => ?_⟩
    rcases (sq_append_mem F).mp ha with ⟨e, -⟩ | ⟨θ', g, x, r, k, hx, -, e, -⟩ |
      ⟨θ', g, x, hx, e, -⟩
    · simp [sqHist] at e
    · have e2 := congrArg sqX e
      rw [sqX_sqHist, sqX_sqPos] at e2
      subst e2
      exact hno x hx
    · have e2 := congrArg sqX e
      rw [sqX_sqHist, sqX_sqPos] at e2
      subst e2
      exact hno x hx

/-- The product of the movers' probabilities of their components, in mover order, is
`moveProb`. -/
theorem prod_sqMovers (s : (j : N) → List X → B j → ℝ) (h : List X) (x : X) :
    ((sqMovers F h).map fun k => s k h (F.comp k x)).prod = moveProb F s h x := by
  rw [sqMovers, Finset.prod_map_toList]
  rfl

/-! ### Payoffs and terminal histories -/

variable [DecidableEq N] [∀ i, Fintype (Θ i)] {F} (G : BEGOA F Θ)

theorem sq_h0 : (sqForm G).base.form.IsNonterminal [] :=
  ((isChanceHistory_sq_iff G).mpr (Or.inl rfl)).1

/-- The payoffs of the associated game: `uⱼ(θ, z)` at the terminal history `sqHist θ z` (read
from the history: the type profile `sqHead` and the history `sqX` of `Γ`). -/
noncomputable def sqPayoff : N → (sqForm G).base.form.Terminal → ℝ := fun j zz =>
  Sum.elim (fun l => match sqHead l with
    | some θ => G.payoff j θ (sqX l)
    | none => 0) (fun _ => 0) zz.1

theorem liftPayoff_sq (j : N) {θ : (i : N) → Θ i} {z : List X}
    (hz : F.form.IsFiniteTerminal z) :
    (sqForm G).base.liftPayoff (sqPayoff G j) (sqHist F θ z) = G.payoff j θ z := by
  have hz' : (sqForm G).base.form.IsFiniteTerminal (sqHist F θ z) :=
    (sq_isFiniteTerminal_iff F).mpr hz
  have e1 : sqHead (sqHist F θ z) = some θ := rfl
  simp only [ChanceGameForm.liftPayoff, hz', ↓reduceDIte]
  simp only [sqPayoff, Sum.elim_inl, e1, sqX_sqHist]

/-- The terminal histories of the associated game are the `sqHist θ z`, `z` terminal in `Γ`. -/
theorem sq_isFiniteTerminal_cases {l : List (SqAct Θ X B)}
    (hl : (sqForm G).base.form.IsFiniteTerminal l) :
    ∃ θ z, F.form.IsFiniteTerminal z ∧ l = sqHist F θ z := by
  rcases hl.1 with rfl | ⟨θ, z, -, rfl⟩ | ⟨θ, h, x, r, hx, hr, rfl⟩
  · obtain ⟨a, ha⟩ := (sq_h0 G).2
    exact absurd ha (hl.2 a)
  · exact ⟨θ, z, (sq_isFiniteTerminal_iff F).mp hl, rfl⟩
  · obtain ⟨a, ha⟩ := exists_sqPos_append F (θ := θ) hx hr
    exact absurd ha (hl.2 a)

variable [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] (hfin : F.form.H.Finite)

omit [Fintype X] [∀ k, Fintype (B k)] in
/-- The terminal histories of the associated game are the `sqHist θ z`, `z ∈ Z`. -/
theorem sq_termSet :
    (sqForm G).termSet (sq_finite G hfin) =
      (Finset.univ ×ˢ termSet F hfin).image fun p => sqHist F p.1 p.2 := by
  ext zz
  rw [(sqForm G).mem_termSet (sq_finite G hfin), Finset.mem_image]
  constructor
  · intro hz
    obtain ⟨θ, z, hz', rfl⟩ := sq_isFiniteTerminal_cases G hz
    exact ⟨(θ, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_termSet _ hfin).mpr hz'⟩,
      rfl⟩
  · rintro ⟨⟨θ, z⟩, hp, rfl⟩
    exact (sq_isFiniteTerminal_iff F).mpr ((mem_termSet _ hfin).mp (Finset.mem_product.mp hp).2)

/-! ### Path probabilities -/

/-- Inside the block of moves at `g`: from any `l₀` before the node of the `r₀`-th mover, the
probability of reaching the node of the `r`-th mover gains the factors `σₖ(θₖ)(g)(xₖ)` of the
movers `k` in positions `r₀, …, r - 1`. -/
theorem pathProb_sqPos_of (σ : (k : N) → Θ k → List X → B k → ℝ) {l₀ : List (SqAct Θ X B)}
    (θ : (i : N) → Θ i) {g : List X} {x : X} (hx : g ++ [x] ∈ F.form.H) {r₀ : ℕ}
    (hl₀ : l₀ <+: sqPos F θ g x r₀) :
    ∀ r, r₀ ≤ r → r ≤ (sqMovers F g).length →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
          (sqPos F θ g x r) =
        pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
            (sqPos F θ g x r₀) *
          ((((sqMovers F g).take r).drop r₀).map fun k => σ k (θ k) g (F.comp k x)).prod := by
  intro r hr₀
  induction r, hr₀ using Nat.le_induction with
  | base =>
    intro _
    rw [List.drop_eq_nil_of_le (List.length_take_le _ _), List.map_nil, List.prod_nil,
      mul_one]
  | succ r hr₀ ih =>
    intro hr
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F g)[r]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm : MovesAt (sqForm G).base k (sqPos F θ g x r) :=
      (movesAt_sq_iff G).mpr ⟨θ, g, x, r, hx, hk, rfl⟩
    have hpre : l₀ <+: sqPos F θ g x r := hl₀.trans (sqPos_prefix_sqPos F θ g x hr₀)
    have hlen : r₀ ≤ ((sqMovers F g).take r).length := by
      rw [List.length_take]
      omega
    rw [sqPos_succ F θ x hk, pathProb_append_movesAt _ _ _ _ _ hpre hm,
      behavAt_sqProfile G σ hk hm, ih (by omega), List.take_add_one, hk, Option.toList_some,
      List.drop_append_of_le_length hlen, List.map_append, List.prod_append, mul_assoc]
    simp

/-- From any `l₀` before `sqHist θ g`, the moves playing `y` after `g` have the probability
`stepsProb` of `y` after `g` under `(σⱼ(θⱼ))ⱼ`. -/
theorem pathProb_sqHist_of (σ : (k : N) → Θ k → List X → B k → ℝ) {l₀ : List (SqAct Θ X B)}
    (θ : (i : N) → Θ i) {g : List X} (hl₀ : l₀ <+: sqHist F θ g) :
    ∀ y, g ++ y ∈ F.form.H →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
          (sqHist F θ (g ++ y)) =
        pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l₀
            (sqHist F θ g) * stepsProb F (fun j => σ j (θ j)) g y := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    rw [List.append_nil, stepsProb_nil, mul_one]
  | append_singleton y x ih =>
    intro hy
    rw [← List.append_assoc] at hy
    have hy' : g ++ y ∈ F.form.H := F.form.mem_of_append_mem _ [x] hy
    have hpre0 : l₀ <+: sqHist F θ (g ++ y) := hl₀.trans (sqHist_prefix F θ g y)
    have hpre : l₀ <+: sqHist F θ (g ++ y) ++ sqBlock F (g ++ y) x :=
      hpre0.trans (List.prefix_append _ _)
    have hc : (sqForm G).base.IsChanceHistory (sqHist F θ (g ++ y) ++ sqBlock F (g ++ y) x) :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, g ++ y, x, hy, rfl⟩)
    have hch : ((sqForm G).base.chance _ hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hy hc]
      simp
    rw [← List.append_assoc, sqHist_append, pathProb_append_chance _ _ _ _ _ hpre hc, hch,
      mul_one, ← sqPos_full, pathProb_sqPos_of G hfin σ θ hy (r₀ := 0)
        (by rw [sqPos_zero]; exact hpre0) _ (Nat.zero_le _) le_rfl, sqPos_zero, ih hy',
      List.drop_zero, List.take_length, prod_sqMovers, stepsProb_append, mul_assoc]

/-- **Path probabilities in the associated game.** Under `sqProfile G σ`, the probability of
the moves from `sqHist θ h` to `sqHist θ (h, y)` is the probability of `y` after `h` under
`(σⱼ(θⱼ))ⱼ`. -/
theorem pathProb_sq (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i) (h : List X) :
    ∀ y, h ++ y ∈ F.form.H →
      pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqHist F θ h) (sqHist F θ (h ++ y)) =
        stepsProb F (fun j => σ j (θ j)) h y := by
  intro y hy
  rw [pathProb_sqHist_of G hfin σ θ (List.prefix_refl _) y hy, pathProb_self, one_mul]

/-- **Path probabilities in the associated game**, inside a block: the probability of the moves
from `sqHist θ h` to the node at which the first `r` movers at `(h, y)` have chosen their
components of `x` is `P(y | h) · ∏_{s < r} σₖₛ(θₖₛ)(h, y)(xₖₛ)`. -/
theorem pathProb_sqPos (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    (h y : List X) (x : X) (hx : h ++ y ++ [x] ∈ F.form.H) {r : ℕ}
    (hr : r ≤ (sqMovers F (h ++ y)).length) :
    pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqHist F θ h) (sqPos F θ (h ++ y) x r) =
      stepsProb F (fun j => σ j (θ j)) h y *
        (((sqMovers F (h ++ y)).take r).map fun k => σ k (θ k) (h ++ y) (F.comp k x)).prod := by
  have hpre : sqHist F θ h <+: sqPos F θ (h ++ y) x 0 := by
    rw [sqPos_zero]
    exact sqHist_prefix F θ h y
  rw [pathProb_sqPos_of G hfin σ θ hx hpre r (Nat.zero_le _) hr, sqPos_zero,
    pathProb_sq G hfin σ θ h y (F.form.mem_of_append_mem _ [x] hx), List.drop_zero]

/-- From the node of the `r`-th mover at `g` to `sqHist θ (g, x)`: the probabilities of the
components of `x` of the movers in positions `r, r + 1, …`. -/
theorem pathProb_sqPos_sqHist (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    {g : List X} {x : X} (hx : g ++ [x] ∈ F.form.H) {r : ℕ}
    (hr : r ≤ (sqMovers F g).length) :
    pathProb (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqPos F θ g x r) (sqHist F θ (g ++ [x])) =
      (((sqMovers F g).drop r).map fun k => σ k (θ k) g (F.comp k x)).prod := by
  have hpre : sqPos F θ g x r <+: sqHist F θ g ++ sqBlock F g x := by
    rw [← sqPos_full]
    exact sqPos_prefix_sqPos F θ g x hr
  have hc : (sqForm G).base.IsChanceHistory (sqHist F θ g ++ sqBlock F g x) :=
    (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, g, x, hx, rfl⟩)
  have hch : ((sqForm G).base.chance _ hc (Sum.inr (Sum.inr x))).toReal = 1 := by
    change ((sqBase G).chance _ hc _).toReal = 1
    rw [sqBase_chance_assembly G hx hc]
    simp
  rw [sqHist_append, pathProb_append_chance _ _ _ _ _ hpre hc, hch, mul_one, ← sqPos_full,
    pathProb_sqPos_of G hfin σ θ hx (List.prefix_refl _) _ hr le_rfl, pathProb_self, one_mul,
    List.take_length]

/-! ### Outcomes -/

/-- Inside the block of moves at `g`: `O(β)` gains the factors `σₖ(θₖ)(g)(xₖ)` of the first `r`
movers. -/
theorem behavOutcome_sqPos_of (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    {g : List X} {x : X} (hx : g ++ [x] ∈ F.form.H) :
    ∀ r ≤ (sqMovers F g).length,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqPos F θ g x r) =
        (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
            (sqHist F θ g) *
          (((sqMovers F g).take r).map fun k => σ k (θ k) g (F.comp k x)).prod := by
  intro r hr
  induction r with
  | zero => rw [sqPos_zero, List.take_zero, List.map_nil, List.prod_nil, mul_one]
  | succ r ih =>
    obtain ⟨k, hk⟩ : ∃ k, (sqMovers F g)[r]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm : MovesAt (sqForm G).base k (sqPos F θ g x r) :=
      (movesAt_sq_iff G).mpr ⟨θ, g, x, r, hx, hk, rfl⟩
    rw [sqPos_succ F θ x hk, (sqForm G).behavOutcome_append_movesAt _ _ _ _ hm,
      behavAt_sqProfile G σ hk hm, ih (by omega), List.take_add_one, hk, Option.toList_some,
      List.map_append, List.prod_append, mul_assoc]
    simp

/-- **Probability of a history of the associated game**: `O(β)(sqHist θ h) = ∏ᵢ pᵢ(θᵢ) ×
P(h | (σⱼ(θⱼ))ⱼ)` for `β = sqProfile G σ`. -/
theorem behavOutcome_sq (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i) :
    ∀ h, h ∈ F.form.H →
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqHist F θ h) =
        G.jointPrior θ * stepsProb F (fun j => σ j (θ j)) [] h := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro _
    have hc : (sqForm G).base.IsChanceHistory [] := (isChanceHistory_sq_iff G).mpr (Or.inl rfl)
    have hch : ((sqForm G).base.chance [] hc (Sum.inl θ)).toReal = G.jointPrior θ := by
      change ((sqBase G).chance [] hc _).toReal = _
      rw [sqBase_chance_nil G hc θ, ENNReal.toReal_ofReal (G.jointPrior_pos θ).le]
    rw [sqHist_nil, (sqForm G).behavOutcome_append_chance _ _ _ _ hc,
      ImperfectGameForm.behavOutcome_nil, hch, stepsProb_nil]
    ring
  | append_singleton h x ih =>
    intro hx
    have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x] hx
    have hc : (sqForm G).base.IsChanceHistory (sqHist F θ h ++ sqBlock F h x) :=
      (isChanceHistory_sq_iff G).mpr (Or.inr ⟨θ, h, x, hx, rfl⟩)
    have hch : ((sqForm G).base.chance _ hc (Sum.inr (Sum.inr x))).toReal = 1 := by
      change ((sqBase G).chance _ hc _).toReal = 1
      rw [sqBase_chance_assembly G hx hc]
      simp
    rw [sqHist_append, (sqForm G).behavOutcome_append_chance _ _ _ _ hc, hch, mul_one,
      ← sqPos_full, behavOutcome_sqPos_of G hfin σ θ hx _ le_rfl, ih hh, List.take_length,
      prod_sqMovers, stepsProb_append, List.nil_append, mul_assoc]

/-- **Probability of a history of the associated game**, inside a block:
`O(β)(sqPos θ h x r) = ∏ᵢ pᵢ(θᵢ) · P(h | σ(θ)) · ∏_{s < r} σₖₛ(θₖₛ)(h)(xₖₛ)`. -/
theorem behavOutcome_sqPos (σ : (k : N) → Θ k → List X → B k → ℝ) (θ : (i : N) → Θ i)
    {h : List X} {x : X} (hx : h ++ [x] ∈ F.form.H) {r : ℕ}
    (hr : r ≤ (sqMovers F h).length) :
    (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqPos F θ h x r) =
      G.jointPrior θ * stepsProb F (fun j => σ j (θ j)) [] h *
        (((sqMovers F h).take r).map fun k => σ k (θ k) h (F.comp k x)).prod := by
  rw [behavOutcome_sqPos_of G hfin σ θ hx r hr,
    behavOutcome_sq G hfin σ θ h (F.form.mem_of_append_mem h [x] hx)]

/-! ### Conditional expected payoffs -/

omit [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] in
/-- Replacing `σᵢ` by `σ'ᵢ` replaces `i`'s strategy in `sqProfile G σ` by `sqProfile G σ' i`. -/
theorem sqProfile_update (σ σ' : (k : N) → Θ k → List X → B k → ℝ) (i : N) :
    update (sqProfile G σ) i (sqProfile G σ' i) = sqProfile G (update σ i (σ' i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    unfold sqProfile
    simp only [update_self]
  · simp only [update_of_ne hj]
    unfold sqProfile
    simp only [update_of_ne hj]

omit [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] in
/-- The beliefs at the histories of `I(θᵢ, h, r)` do not involve `σᵢ` (only the earlier movers at
`h` have chosen components). -/
theorem sqBelief_update (σ : (k : N) → Θ k → List X → B k → ℝ) (μ : (k : N) → List X → Θ k → ℝ)
    {i : N} (τ : Θ i → List X → B i → ℝ) (S : (sqForm G).InfoSet i) (θ : (j : N) → Θ j)
    {h : List X} (x : X) {r : ℕ} (hi : (sqMovers F h)[r]? = some i) :
    sqBelief G (update σ i τ) μ i S (sqPos F θ h x r) = sqBelief G σ μ i S (sqPos F θ h x r) := by
  rw [sqBelief_sqPos, sqBelief_sqPos]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have hki : k ≠ i := fun e => sq_not_mem_take_of_getElem_opt (nodup_sqMovers F h) hi (e ▸ hk)
  rw [update_of_ne hki]

/-- **Expected payoffs in the associated game**, with a deviation. At `I(θᵢ, h, r)`, with the
beliefs `sqBelief G σ µ`, player `i`'s conditional expected payoff (project 11's
`condExpPayoff`, O&R p. 223) from the profile `sqProfile G σ` in which `i` uses `σ'ᵢ` instead of
`σᵢ` is type `θᵢ`'s expected payoff `typePayoff` from `O(σ₋ᵢ, σ'ᵢ(θᵢ), µ₋ᵢ | h)`
(Definition 232.1). -/
theorem condExpPayoff_sq_update (σ σ' : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (sqProfile G (update σ i (σ' i))) (sqBelief G σ μ) ((sqForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ' i (θ i)) (θ i) h := by
  have hNA := (sq_hasPerfectRecall G).noAbsentMindedness
  set σ'' := update σ i (σ' i) with hσ''
  obtain ⟨xh, hxh⟩ : ∃ y, h ++ [y] ∈ F.form.H := by
    obtain ⟨θa, h', x', r', hx', -, e⟩ := (movesAt_sq_iff G).mp hm
    have e2 := congrArg sqX e
    rw [sqX_sqPos, sqX_sqPos] at e2
    exact ⟨x', e2 ▸ hx'⟩
  have hS : ∀ l, l ∈ ((sqForm G).infoOf hm).1 ↔
      ∃ θ' x', h ++ [x'] ∈ F.form.H ∧ θ' i = θ i ∧ l = sqPos F θ' h x' r := by
    intro l
    change l ∈ (sqForm G).info (sqPos F θ h x r) ↔ _
    rw [info_sqPos G hi]
    rfl
  have hr : r ≤ (sqMovers F h).length := (sq_lt_of_getElem_opt_eq_some hi).le
  unfold condExpPayoff typePayoff
  rw [sq_termSet G hfin, Finset.sum_image fun p _ q _ e => by
    obtain ⟨e1, e2⟩ := (sqHist_inj F).mp e
    exact Prod.ext e1 e2, Finset.sum_product]
  refine Finset.sum_congr rfl fun θ' _ => ?_
  unfold expectFrom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzT := (mem_termSet _ hfin).mp hz
  rw [liftPayoff_sq G i hzT]
  by_cases hc : θ' i = θ i ∧ h <+: z
  · obtain ⟨hθ, y, rfl⟩ := hc
    rcases y with _ | ⟨w, rest⟩
    · rw [List.append_nil] at hzT
      exact absurd hxh (hzT.2 xh)
    have ez : h ++ w :: rest = h ++ [w] ++ rest := by simp
    have hzH : h ++ [w] ++ rest ∈ F.form.H := ez ▸ hzT.1
    have hw : h ++ [w] ∈ F.form.H := F.form.mem_of_append_mem _ rest hzH
    have hmem : sqPos F θ' h w r ∈ ((sqForm G).infoOf hm).1 :=
      (hS _).mpr ⟨θ', w, hw, hθ, rfl⟩
    have hpre : sqPos F θ' h w r <+: sqHist F θ' (h ++ w :: rest) := by
      rw [ez]
      exact (sqPos_prefix_sqHist_append F θ' h w r).trans (sqHist_prefix F θ' _ rest)
    have hdev : devProfile σ θ' i (σ' i (θ i)) = fun j => σ'' j (θ' j) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [devProfile_self, hσ'', update_self, hθ]
      · rw [devProfile_of_ne σ θ' _ hj, hσ'', update_of_ne hj]
    have hsplit : ((sqMovers F h).map fun k => σ'' k (θ' k) h (F.comp k w)).prod =
        (((sqMovers F h).take r).map fun k => σ'' k (θ' k) h (F.comp k w)).prod *
          (((sqMovers F h).drop r).map fun k => σ'' k (θ' k) h (F.comp k w)).prod := by
      rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    rw [condOutcome_of_prefix _ _ _ _ hNA _ _ _ hmem hpre, ← sqBelief_update G σ μ (σ' i) _ θ' w hi,
      sqBelief_sqPos, ez, pathProb_sqHist_of G hfin σ'' θ'
        (sqPos_prefix_sqHist_append F θ' h w r) rest hzH,
      pathProb_sqPos_sqHist G hfin σ'' θ' hw hr, ← ez, outcomeAt_append, hdev, stepsProb_cons,
      ← prod_sqMovers F _ h w, hsplit]
    simp only [othersWeight, hθ, ↓reduceIte]
    ring
  · rw [condOutcome_of_no_prefix]
    · by_cases hθ : θ' i = θ i
      · have hz' : ¬ h <+: z := fun hz' => hc ⟨hθ, hz'⟩
        rw [outcomeAt_of_not_prefix _ _ hz']
        simp
      · simp [othersWeight, hθ]
    · intro l hl hpre
      obtain ⟨θ'', x'', -, hθ'', rfl⟩ := (hS l).mp hl
      obtain ⟨rfl, hpz⟩ := sqPos_prefix_sqHist F hpre
      exact hc ⟨hθ'', hpz⟩

/-- **Expected payoffs in the associated game.** At every information set `I(θᵢ, h, r)` of the
`r`-th mover `i` at `h`, with the beliefs `sqBelief G σ µ` (claim 12.3.c), player `i`'s
conditional expected payoff (project 11's `condExpPayoff`, O&R p. 223) from the profile
`sqProfile G σ` is type `θᵢ`'s expected payoff `typePayoff` from `O(σ₋ᵢ, σᵢ(θᵢ), µ₋ᵢ | h)`
(Definition 232.1). -/
theorem condExpPayoff_sq (σ : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqBelief G σ μ) ((sqForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ i (θ i)) (θ i) h := by
  have e := condExpPayoff_sq_update G hfin σ σ μ hi hm
  rwa [update_eq_self] at e

/-- **Expected payoffs in the associated game**, after a deviation of `i` to the strategy
`sqProfile G σ' i` (any type-indexed `σ'ᵢ`): the value at `I(θᵢ, h, r)` is type `θᵢ`'s payoff
`typePayoff` of `σ'ᵢ(θᵢ)` (what sequential rationality compares). -/
theorem condExpPayoff_sq_dev (σ σ' : (k : N) → Θ k → List X → B k → ℝ)
    (μ : (k : N) → List X → Θ k → ℝ) {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r)) :
    condExpPayoff (sqForm G) (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
        (update (sqProfile G σ) i (sqProfile G σ' i)) (sqBelief G σ μ) ((sqForm G).infoOf hm) i =
      typePayoff G hfin σ μ i (σ' i (θ i)) (θ i) h := by
  rw [sqProfile_update]
  exact condExpPayoff_sq_update G hfin σ σ' μ hi hm

/-! ### Bayes' rule -/

omit [Fintype X] [DecidableEq X] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ i, DecidableEq (Θ i)] [DecidableEq N] [∀ i, Fintype (Θ i)] in
/-- The probability of `h` under `(σⱼ(θⱼ))ⱼ` is the product of the players' likelihoods
`Lⱼ(θⱼ, h)` (the movers randomise independently). -/
theorem stepsProb_eq_prod_typeLikelihood (σ : (k : N) → Θ k → List X → B k → ℝ)
    (θ : (j : N) → Θ j) (h : List X) :
    stepsProb F (fun j => σ j (θ j)) [] h = ∏ j, typeLikelihood F σ j (θ j) h := by
  classical
  induction h using List.reverseRecOn with
  | nil => simp [stepsProb_nil, typeLikelihood, likeFrom]
  | append_singleton h x ih =>
    rw [stepsProb_append, List.nil_append, ih]
    simp only [typeLikelihood_append, Finset.prod_mul_distrib]
    congr 1
    unfold moveProb movers
    rw [Finset.prod_filter]

/-- The weight `pⱼ(t) Lⱼ(t, h)` of type `t` of player `j` after `h` (the numerator of the
Bayes posterior). -/
noncomputable def sqTypeWeight (σ : (k : N) → Θ k → List X → B k → ℝ) (j : N) (h : List X)
    (t : Θ j) : ℝ :=
  G.prior j t * typeLikelihood F σ j t h

omit [Fintype X] [DecidableEq X] [∀ k, DecidableEq (B k)] [∀ i, DecidableEq (Θ i)]
  [DecidableEq N] [Fintype N] in
theorem sqTypeWeight_nonneg (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (j : N) {h : List X} (hh : h ∈ F.form.H)
    (t : Θ j) : 0 ≤ sqTypeWeight G σ j h t :=
  mul_nonneg (G.prior_pos j t).le (typeLikelihood_nonneg _ σ j (hσ j) t h hh)

/-- `O(β)(sqPos θ' h x' r) = wᵢ(θ'ᵢ) · sqBelief(w)`: the probability of a history of
`I(θᵢ, h, r)` is `i`'s type weight times the belief formula with the type weights in place of
`µ`. -/
theorem behavOutcome_sqPos_eq_weight (σ : (k : N) → Θ k → List X → B k → ℝ) {i : N}
    (S : (sqForm G).InfoSet i) (θ' : (j : N) → Θ j) {h : List X} {x' : X}
    (hx' : h ++ [x'] ∈ F.form.H) {r : ℕ} (hr : r ≤ (sqMovers F h).length) :
    (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
        (sqPos F θ' h x' r) =
      sqTypeWeight G σ i h (θ' i) *
        sqBelief G σ (fun k g t => sqTypeWeight G σ k g t) i S (sqPos F θ' h x' r) := by
  rw [behavOutcome_sqPos G hfin σ θ' hx' hr, sqBelief_sqPos, stepsProb_eq_prod_typeLikelihood,
    BEGOA.jointPrior, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [sqTypeWeight]
  ring

/-- **Bayes' rule in the associated game.** If the `σⱼ` are behavioral strategies and the beliefs
are the Bayes posteriors `pⱼ(t) Lⱼ(t, h) / ∑ pⱼ Lⱼ` at every history reached with positive
probability, then at every information set `I(θᵢ, h, r)` reached with positive probability the
beliefs `sqBelief G σ µ` (`∏_{j ≠ i} µⱼ(h)(θ'ⱼ)` times the earlier movers' probabilities of
their components) are the Bayes beliefs `O(β)(l) / ∑_{l' ∈ I(θᵢ, h, r)} O(β)(l')`. -/
theorem sqBelief_eq_bayes (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (μ : (k : N) → List X → Θ k → ℝ)
    (hB : ∀ h ∈ F.form.H, (∀ j, 0 < ∑ t, sqTypeWeight G σ j h t) →
      ∀ j t, μ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t')
    {i : N} {θ : (j : N) → Θ j} {h : List X} {x : X} {r : ℕ}
    (hi : (sqMovers F h)[r]? = some i) (hm : MovesAt (sqForm G).base i (sqPos F θ h x r))
    (hpos : 0 < ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l)
    {θ' : (j : N) → Θ j} {x' : X} (hx' : h ++ [x'] ∈ F.form.H) (hθ' : θ' i = θ i) :
    sqBelief G σ μ i ((sqForm G).infoOf hm) (sqPos F θ' h x' r) =
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ)
          (sqPos F θ' h x' r) /
        ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
          (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
            (sqProfile G σ) l := by
  classical
  have hr : r ≤ (sqMovers F h).length := (sq_lt_of_getElem_opt_eq_some hi).le
  have hh : h ∈ F.form.H := F.form.mem_of_append_mem h [x'] hx'
  set w := fun j t => sqTypeWeight G σ j h t with hw
  set W : (k : N) → List X → Θ k → ℝ := fun k g t => sqTypeWeight G σ k g t with hW
  have hsum : ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l =
      w i (θ i) * ∏ j ∈ Finset.univ.erase i, ∑ t, w j t := by
    rw [infoFinset_sq G hfin hi hm]
    have e : ∀ l ∈ sqLayer G hfin (fun θ'' => θ'' i = θ i) h r,
        (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l =
          w i (θ i) * sqBelief G σ W i ((sqForm G).infoOf hm) l := by
      intro l hl
      obtain ⟨θ'', x'', hx'', hθ'', rfl⟩ := (mem_sqLayer G hfin hr).mp hl
      rw [behavOutcome_sqPos_eq_weight G hfin σ ((sqForm G).infoOf hm) θ'' hx'' hr, hθ'']
    obtain ⟨xh, hxh⟩ : ∃ y, h ++ [y] ∈ F.form.H := ⟨x', hx'⟩
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, sum_sqLayer G hfin σ hσ W _ _ hxh r hr,
      Finset.sum_filter, sum_ite_prod_erase (fun j => W j h) i (θ i)]
  rw [hsum] at hpos ⊢
  have hw0 : ∀ j t, 0 ≤ w j t := fun j t => sqTypeWeight_nonneg G σ hσ j hh t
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
  have hμ : ∀ j ∈ Finset.univ.erase i, μ j h (θ' j) = w j (θ' j) / ∑ t, w j t :=
    fun j _ => hB h hh hWpos j (θ' j)
  rw [behavOutcome_sqPos_eq_weight G hfin σ ((sqForm G).infoOf hm) θ' hx' hr, hθ',
    sqBelief_sqPos, sqBelief_sqPos, Finset.prod_congr rfl hμ, Finset.prod_div_distrib,
    mul_div_mul_left _ _ hwi.ne', div_mul_eq_mul_div]

/-- **Bayes' rule in the associated game**, for every history `l` of the information set. -/
theorem sqBelief_eq_bayes_of_mem (σ : (k : N) → Θ k → List X → B k → ℝ)
    (hσ : ∀ k t, IsBehavStrategy F k (σ k t)) (μ : (k : N) → List X → Θ k → ℝ)
    (hB : ∀ h ∈ F.form.H, (∀ j, 0 < ∑ t, sqTypeWeight G σ j h t) →
      ∀ j t, μ j h t = sqTypeWeight G σ j h t / ∑ t', sqTypeWeight G σ j h t')
    {i : N} {l₀ : List (SqAct Θ X B)} (hm : MovesAt (sqForm G).base i l₀)
    (hpos : 0 < ∑ l ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l)
    {l : List (SqAct Θ X B)} (hl : l ∈ ((sqForm G).infoOf hm).1) :
    sqBelief G σ μ i ((sqForm G).infoOf hm) l =
      (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G) (sqProfile G σ) l /
        ∑ l' ∈ infoFinset (sqForm G) (sq_finite G hfin) ((sqForm G).infoOf hm).1,
          (sqForm G).behavOutcome (sq_finite G hfin) (sq_h0 G) (sqPayoff G)
            (sqProfile G σ) l' := by
  obtain ⟨θ, h, x, r, -, hi, rfl⟩ := (movesAt_sq_iff G).mp hm
  have hl' : l ∈ (sqForm G).info (sqPos F θ h x r) := hl
  rw [info_sqPos G hi] at hl'
  obtain ⟨θ', x', hx', hθ', rfl⟩ := hl'
  exact sqBelief_eq_bayes G hfin σ hσ μ hB hi hm hpos hx' hθ'

end OR.PerfectBayesian
