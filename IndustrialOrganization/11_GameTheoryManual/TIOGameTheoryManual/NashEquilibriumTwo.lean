/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TIOGameTheoryManual.NashEquilibrium

/-!
# Exercises 11.3, 11.5 and 11.6

Tirole, §11.2, Exercises 11.3, 11.5, 11.6 (pp. 426-428), their Answers and footnote 39
(pp. 453-454). MWG Chapter 23 (mechanism design) is not a dependency, so the Groves mechanism is
proved directly.

* **Exercise 11.3** (Groves mechanism): the Samuelson rule under the budget constraint
  (`exercise_11_3_i`); truth-telling is a dominant strategy and implements the first-best
  decision (`exercise_11_3_ii`, `exercise_11_3_ii_firstBest`); the budget is not balanced in
  general (`exercise_11_3_budget_not_balanced`).
* **Exercise 11.5** (location without prices): market areas of the nearest-firm rule
  (`hotShare_area`); with two firms the unique pure equilibrium is `(1/2, 1/2)`
  (`exercise_11_5_i`); with three firms there is none (`exercise_11_5_ii`).
* **Exercise 11.6** (voluntary provision of a public good): best replies
  `max(X* − P_{−i}, 0)` (`PGHyp.bestReply_iff`), equilibria are exactly the nonnegative profiles
  with total `X*`, `g'(X*) = 1` (`exercise_11_6`, `exercise_11_6_multiplicity`), and expenditure
  is too low (`exercise_11_6_too_little`, `answer_11_6_optimum`); the optimum `P*` of the Answer
  need not exist (`answer_11_6_no_optimum`).
* **Footnote 39**: with convex contribution costs equilibria are characterised by the supply
  fixed point `p_i = φ_i(g'(P))` (`footnote_11_39_i`) and are unique
  (`footnote_11_39_i_unique`), and an equilibrium exists (`footnote_11_39_i_exists`, a potential
  maximiser on a large box; instance `footnote_11_39_i_exists_instance`); with different `g_i`
  the total is `max_i X_i` and only the consumers with the largest `X_i` contribute
  (`footnote_11_39_ii`, `footnote_11_39_ii_total`).

Departures: nonnegative contributions throughout Exercise 11.6 (Tirole's FOC ignores the corner);
existence in footnote 39 (i) is proved without `C_i' > 0` and `C_i'(0) ≤ 1`.
-/

namespace TIO.GameTheoryManual

open MWG.SimultaneousMoveGames MWG.NoncooperativeGames Function

/-! ### Exercise 11.3: the Groves (Clarke-Groves) mechanism

Consumers `I` (finite), public decisions `D`, utility parameters `Θ`. Consumer `i`'s utility is
`Π^i = t_i + g_i(a, θ_i)`; decision `a` costs `C(a)`. -/

variable {I D Θ : Type*} [Fintype I] [DecidableEq I]

/-- The net social surplus of decision `a` at parameters `θ`: `∑_i g_i(a, θ_i) − C(a)`. -/
def grovesSurplus (g : I → D → Θ → ℝ) (C : D → ℝ) (θ : I → Θ) (a : D) : ℝ :=
  ∑ i, g i a (θ i) - C a

omit [DecidableEq I] in
/-- **Exercise 11.3 (i)** (Tirole, p. 426; Answer, p. 453). With the government's budget
constraint `∑_i t_i = T − C(a)` (`T` a constant), social welfare `∑_i Π^i` equals
`T + ∑_i g_i(a, θ_i) − C(a)`; hence a decision is socially optimal (maximises welfare over all
budget-feasible allocations) iff it maximises `∑_i g_i(a, θ_i) − C(a)` (the Samuelson rule). -/
theorem exercise_11_3_i [Nonempty I] (g : I → D → Θ → ℝ) (C : D → ℝ) (θ : I → Θ) (T : ℝ)
    (aStar : D) :
    (∀ (a : D) (t : I → ℝ), ∑ i, t i = T - C a →
        ∑ i, (t i + g i a (θ i)) = T + grovesSurplus g C θ a) ∧
      ((∀ a, grovesSurplus g C θ a ≤ grovesSurplus g C θ aStar) ↔
        ∀ (a : D) (t tStar : I → ℝ), ∑ i, t i = T - C a → ∑ i, tStar i = T - C aStar →
          ∑ i, (t i + g i a (θ i)) ≤ ∑ i, (tStar i + g i aStar (θ i))) := by
  have hw : ∀ (a : D) (t : I → ℝ), ∑ i, t i = T - C a →
      ∑ i, (t i + g i a (θ i)) = T + grovesSurplus g C θ a := by
    intro a t ht
    rw [Finset.sum_add_distrib, ht, grovesSurplus]
    ring
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hbud : ∀ a : D, ∑ _i : I, (T - C a) / Fintype.card I = T - C a := fun a => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨hw, ⟨fun h a t tStar ht htS => ?_, fun h a => ?_⟩⟩
  · rw [hw a t ht, hw aStar tStar htS]
    linarith [h a]
  · have := h a _ _ (hbud a) (hbud aStar)
    rw [hw a _ (hbud a), hw aStar _ (hbud aStar)] at this
    linarith

/-- An optimal decision rule: `a*(θ)` maximises `∑_i g_i(a, θ_i) − C(a)` for every `θ`. -/
def IsOptimalRule (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) : Prop :=
  ∀ (θ : I → Θ) (a : D), grovesSurplus g C θ a ≤ grovesSurplus g C θ (aStar θ)

omit [DecidableEq I] in
/-- With finitely many (and some) decisions an optimal decision rule exists. -/
theorem exists_isOptimalRule [Finite D] [Nonempty D] (g : I → D → Θ → ℝ) (C : D → ℝ) :
    ∃ aStar : (I → Θ) → D, IsOptimalRule g C aStar :=
  have := Fintype.ofFinite D
  ⟨fun θ => (Finset.exists_max_image Finset.univ (grovesSurplus g C θ)
      Finset.univ_nonempty).choose,
    fun θ a => (Finset.exists_max_image Finset.univ (grovesSurplus g C θ)
      Finset.univ_nonempty).choose_spec.2 a (Finset.mem_univ a)⟩

/-- **Exercise 11.3 (ii)** (Tirole, p. 427). The Groves transfer
`t_i(θ̃) = K_i + ∑_{j≠i} g_j(a*(θ̃), θ̃_j) − C(a*(θ̃))`. -/
def grovesTransfer (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) (K : I → ℝ)
    (i : I) (θt : I → Θ) : ℝ :=
  K i + ∑ j ∈ Finset.univ.erase i, g j (aStar θt) (θt j) - C (aStar θt)

/-- Consumer `i`'s utility in the Groves mechanism when his true parameter is `θi` and the
announcements are `θt`: `t_i(θ̃) + g_i(a*(θ̃), θ_i)`. -/
def grovesUtility (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) (K : I → ℝ)
    (i : I) (θi : Θ) (θt : I → Θ) : ℝ :=
  grovesTransfer g C aStar K i θt + g i (aStar θt) θi

/-- Consumer `i`'s Groves utility equals `K_i` plus the net surplus of the implemented decision
evaluated at the announcements of the others and at `i`'s TRUE parameter. -/
theorem grovesUtility_eq (g : I → D → Θ → ℝ) (C : D → ℝ) (aStar : (I → Θ) → D) (K : I → ℝ)
    (i : I) (θi : Θ) (θt : I → Θ) (x : Θ) :
    grovesUtility g C aStar K i θi (update θt i x) =
      K i + grovesSurplus g C (update θt i θi) (aStar (update θt i x)) := by
  unfold grovesUtility grovesTransfer grovesSurplus
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  have : ∀ j ∈ Finset.univ.erase i, g j (aStar (update θt i x)) (update θt i x j) =
      g j (aStar (update θt i x)) (update θt i θi j) := fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this]
  ring

/-- **Exercise 11.3 (ii)** (Tirole, p. 427; Answer, pp. 453-454). Telling the truth is a
dominant strategy for consumer `i`: whatever the others announce, announcing `θ̃_i = θ_i` gives
him at least as much utility as any other announcement `x`. -/
theorem exercise_11_3_ii (g : I → D → Θ → ℝ) (C : D → ℝ) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) (K : I → ℝ) (i : I) (θi : Θ) (θt : I → Θ) (x : Θ) :
    grovesUtility g C aStar K i θi (update θt i x) ≤
      grovesUtility g C aStar K i θi (update θt i θi) := by
  rw [grovesUtility_eq, grovesUtility_eq]
  linarith [hopt (update θt i θi) (aStar (update θt i x))]

/-- **Exercise 11.3 (ii)** (Tirole, p. 427), conclusion. Truth-telling is a Nash equilibrium
(indeed in dominant strategies) of the announcement game, and it implements the first-best
decision `a*(θ)`, which maximises `∑_i g_i(a, θ_i) − C(a)` (budget balance is not claimed:
`exercise_11_3_budget_not_balanced`). -/
theorem exercise_11_3_ii_firstBest (g : I → D → Θ → ℝ) (C : D → ℝ) {aStar : (I → Θ) → D}
    (hopt : IsOptimalRule g C aStar) (K : I → ℝ) (θ : I → Θ) :
    IsNashEquilibrium (⟨fun i θt => grovesUtility g C aStar K i (θ i) θt⟩ :
      NormalForm I (fun _ => Θ)) θ ∧
      ∀ a, grovesSurplus g C θ a ≤ grovesSurplus g C θ (aStar θ) := by
  refine ⟨fun i x => ?_, hopt θ⟩
  have := exercise_11_3_ii g C hopt K i (θ i) θ x
  rwa [update_eq_self] at this

/-- **Answer 11.3** (Tirole, p. 454). The government's budget `∑_i t_i − C(a)` under the Groves
mechanism is not balanced in general: with two consumers, decisions `{0, 1}`, no cost and
`g_i(a, θ_i) = a θ_i`, the optimal rule `a*(θ) = 1` iff `θ₁ + θ₂ ≥ 0`, truthful announcements
`(1, 1)` and `(−1, −1)` give budgets differing by `2`, whatever the constants `K_i`. (Green and
Laffont's general impossibility theorem: `answer_11_3_green_laffont`, bridged to MWG Ch 23.) -/
theorem exercise_11_3_budget_not_balanced (K : Fin 2 → ℝ) :
    let g : Fin 2 → Fin 2 → ℝ → ℝ := fun _ a th => (a : ℝ) * th
    let aStar : (Fin 2 → ℝ) → Fin 2 := fun th => if 0 ≤ th 0 + th 1 then 1 else 0
    IsOptimalRule g (fun _ => 0) aStar ∧
      (∑ i, grovesTransfer g (fun _ => 0) aStar K i (fun _ => 1) - 0) -
        (∑ i, grovesTransfer g (fun _ => 0) aStar K i (fun _ => -1) - 0) = 2 := by
  intro g aStar
  refine ⟨fun th a => ?_, ?_⟩
  · simp only [grovesSurplus, Fin.sum_univ_two, g, aStar]
    split_ifs with h <;> fin_cases a <;> simp <;> linarith
  · simp only [grovesTransfer, Fin.sum_univ_two, g, aStar]
    norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_two]
    ring

/-! ### One-variable calculus lemmas for Exercise 11.6 and footnote 39 -/

/-- If `g' = dg` is strictly decreasing, then for `A < B` the chord lies above the tangent at
`B`: `g(B) − g(A) > g'(B)(B − A)`. -/
theorem ne_chord_gt_of_strictAnti {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAnti dg) {A B : ℝ} (hAB : A < B) : dg B * (B - A) < g B - g A := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g dg hAB
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have hpos : 0 < B - A := by linarith
  rw [eq_div_iff hpos.ne'] at hcd
  have := hdg hc.2
  nlinarith

/-- If `g' = dg` is strictly decreasing, then for `A < B`: `g(B) − g(A) < g'(A)(B − A)`. -/
theorem ne_chord_lt_of_strictAnti {g dg : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (dg x) x)
    (hdg : StrictAnti dg) {A B : ℝ} (hAB : A < B) : g B - g A < dg A * (B - A) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g dg hAB
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  have hpos : 0 < B - A := by linarith
  rw [eq_div_iff hpos.ne'] at hcd
  have := hdg hc.1
  nlinarith

/-- The hypotheses of Exercise 11.6 on `g` (Tirole, p. 428): `g(0) = 0`, `g' > 0`, `g'' < 0`,
`g'(0) > 1`, `lim_{x→∞} g'(x) < 1`, with `g'` and `g''` given as functions. -/
structure PGHyp (g dg ddg : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  deriv : ∀ x, HasDerivAt g (dg x) x
  deriv2 : ∀ x, HasDerivAt dg (ddg x) x
  dg_pos : ∀ x, 0 < dg x
  ddg_neg : ∀ x, ddg x < 0
  dg_zero : 1 < dg 0
  limit : ∃ L < 1, Filter.Tendsto dg Filter.atTop (nhds L)

variable {g dg ddg : ℝ → ℝ}

theorem PGHyp.strictAnti (h : PGHyp g dg ddg) : StrictAnti dg :=
  strictAnti_of_deriv_neg fun x => by rw [(h.deriv2 x).deriv]; exact h.ddg_neg x

theorem PGHyp.continuous (h : PGHyp g dg ddg) : Continuous dg :=
  continuous_iff_continuousAt.2 fun x => (h.deriv2 x).continuousAt

/-- Under the hypotheses of Exercise 11.6 there is `x` with `g'(x) < m` for every `m` above the
limit; in particular for `m = 1`. -/
theorem PGHyp.exists_lt (h : PGHyp g dg ddg) : ∃ x, 0 < x ∧ dg x < 1 := by
  obtain ⟨L, hL, hT⟩ := h.limit
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hT.eventually_lt_const hL)
  exact ⟨max N 1, by positivity, hN _ (le_max_left _ _)⟩

/-- The equilibrium total `X*`: the unique solution of `g'(X) = 1`; it is positive. -/
theorem PGHyp.existsUnique_root (h : PGHyp g dg ddg) : ∃! X, 0 < X ∧ dg X = 1 := by
  obtain ⟨x1, hx1, hlt⟩ := h.exists_lt
  obtain ⟨X, hX, hXv⟩ := intermediate_value_Icc' hx1.le h.continuous.continuousOn
    ⟨hlt.le, h.dg_zero.le⟩
  refine ⟨X, ⟨?_, hXv⟩, fun Y hY => h.strictAnti.injective (hY.2.trans hXv.symm)⟩
  rcases eq_or_lt_of_le hX.1 with h0 | h0
  · subst h0; linarith [h.dg_zero]
  · exact h0

/-- `X ↦ g(X) − X` is uniquely maximised at the root of `g'(X) = 1`. -/
theorem PGHyp.sub_id_lt (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {X : ℝ} (hX : X ≠ Xs) :
    g X - X < g Xs - Xs := by
  rcases lt_or_gt_of_ne hX with hlt | hlt
  · have := ne_chord_gt_of_strictAnti h.deriv h.strictAnti hlt
    rw [hXs] at this
    linarith
  · have := ne_chord_lt_of_strictAnti h.deriv h.strictAnti hlt
    rw [hXs] at this
    linarith

/-- **Answer 11.6** (Tirole, p. 454), with the nonnegativity constraint. Facing contributions
`P_{−i} = R ≥ 0` of the others, consumer `i`'s unique best reply is
`p_i = max(X* − R, 0)` (the first-order condition `g'(P_{−i} + p_i) = 1` holds only when
`R < X*`). -/
theorem PGHyp.bestReply_iff (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {R x : ℝ}
    (hx : 0 ≤ x) :
    (∀ y, 0 ≤ y → g (R + y) - y ≤ g (R + x) - x) ↔ x = max (Xs - R) 0 := by
  -- the unique maximiser
  have hmax : ∀ y, 0 ≤ y → y ≠ max (Xs - R) 0 →
      g (R + y) - y < g (R + max (Xs - R) 0) - max (Xs - R) 0 := by
    intro y hy hne
    rcases le_or_gt R Xs with hR | hR
    · rw [max_eq_left (by linarith)] at hne ⊢
      have := h.sub_id_lt hXs (X := R + y) (fun e => hne (by linarith))
      rw [show R + (Xs - R) = Xs by ring]
      linarith
    · rw [max_eq_right (by linarith)] at hne ⊢
      have hy0 : 0 < y := lt_of_le_of_ne hy (Ne.symm hne)
      have := ne_chord_lt_of_strictAnti h.deriv h.strictAnti (show R < R + y by linarith)
      have hdR : dg R < 1 := hXs ▸ h.strictAnti hR
      rw [add_zero]
      nlinarith
  constructor
  · intro hbr
    by_contra hne
    have := hmax x hx hne
    linarith [hbr (max (Xs - R) 0) (le_max_right _ _)]
  · rintro rfl y hy
    by_cases hye : y = max (Xs - R) 0
    · rw [hye]
    · exact (hmax y hy hye).le

/-! ### Exercise 11.6: voluntary provision of a public good -/

/-- The contribution game of Exercise 11.6: consumer `i` chooses `p_i ≥ 0` and gets
`U_i = g(∑_j p_j) − p_i`. -/
def pgGame (n : ℕ) (g : ℝ → ℝ) : NormalForm (Fin n) (fun _ => {x : ℝ // 0 ≤ x}) where
  payoff i p := g (∑ j, (p j : ℝ)) - p i

theorem pg_sum_update_coe {n : ℕ} (p : Fin n → {x : ℝ // 0 ≤ x}) (i : Fin n)
    (x : {x : ℝ // 0 ≤ x}) :
    ∑ j, ((update p i x j : {x : ℝ // 0 ≤ x}) : ℝ) = (∑ j, (p j : ℝ)) - p i + x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  have : ∀ j ∈ Finset.univ.erase i, ((update p i x j : {x : ℝ // 0 ≤ x}) : ℝ) = p j :=
    fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this]
  ring

/-- **Exercise 11.6** (Tirole, p. 428; Answer, p. 454). The Nash equilibria of the contribution
game are exactly the profiles of nonnegative contributions whose total is `X*`, the solution of
`g'(X*) = 1`: the total is determinate, the individual contributions are not. -/
theorem exercise_11_6 {n : ℕ} (hn : 1 ≤ n) (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1)
    (p : Fin n → {x : ℝ // 0 ≤ x}) :
    IsNashEquilibrium (pgGame n g) p ↔ ∑ j, (p j : ℝ) = Xs := by
  set P := ∑ j, (p j : ℝ) with hP
  have hbr : ∀ i, (∀ y : {x : ℝ // 0 ≤ x}, (pgGame n g).payoff i (update p i y) ≤
      (pgGame n g).payoff i p) ↔ (p i : ℝ) = max (Xs - (P - p i)) 0 := by
    intro i
    rw [← h.bestReply_iff hXs (R := P - p i) (p i).2]
    simp only [pgGame, pg_sum_update_coe, update_self]
    rw [← hP]
    constructor
    · intro H y hy
      have := H ⟨y, hy⟩
      rw [sub_add_cancel]
      exact this
    · intro H y
      have := H y y.2
      rw [sub_add_cancel] at this
      exact this
  unfold IsNashEquilibrium
  simp only [hbr]
  have hXs0 : 0 < Xs := by
    by_contra hc
    have := h.strictAnti.antitone (not_lt.1 hc)
    linarith [h.dg_zero]
  constructor
  · intro H
    by_cases hall : ∀ i, (p i : ℝ) = 0
    · exfalso
      have hP0 : P = 0 := by rw [hP]; exact Finset.sum_eq_zero fun i _ => hall i
      have := H ⟨0, by omega⟩
      rw [hall, hP0] at this
      have : (0 : ℝ) < max (Xs - (0 - 0)) 0 := lt_max_of_lt_left (by linarith)
      linarith
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have hpi := H i
      have hpos : 0 < (p i : ℝ) := lt_of_le_of_ne (p i).2 (Ne.symm hi)
      rcases le_or_gt (Xs - (P - p i)) 0 with hle | hgt
      · rw [max_eq_right hle] at hpi; exact absurd hpi hi
      · rw [max_eq_left hgt.le] at hpi; linarith
  · intro hPX i
    have hle : 0 ≤ Xs - (P - p i) := by rw [hPX]; linarith [(p i).2]
    rw [max_eq_left hle, hPX]
    ring

/-- **Exercise 11.6** (Tirole, p. 428), "discuss the multiplicity". With at least two consumers
there are many equilibria: each consumer contributing `X*` alone is an equilibrium, and these
are distinct profiles. -/
theorem exercise_11_6_multiplicity {n : ℕ} (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1)
    (hXs0 : 0 ≤ Xs) (i : Fin n) :
    IsNashEquilibrium (pgGame n g) (fun j => if j = i then ⟨Xs, hXs0⟩ else ⟨0, le_rfl⟩) ∧
      ∀ k : Fin n, k ≠ i → 0 < Xs →
        (fun j : Fin n => if j = i then (⟨Xs, hXs0⟩ : {x : ℝ // 0 ≤ x}) else ⟨0, le_rfl⟩) ≠
          (fun j => if j = k then ⟨Xs, hXs0⟩ else ⟨0, le_rfl⟩) := by
  refine ⟨(exercise_11_6 (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne') h hXs _).2 ?_,
    fun k hk hpos he => ?_⟩
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · have := congrArg Subtype.val (congrFun he i)
    simp [Ne.symm hk] at this
    linarith

/-- Total welfare `∑_i U_i = n g(P) − P` as a function of the total contribution. -/
def pgWelfare (n : ℕ) (g : ℝ → ℝ) (P : ℝ) : ℝ := n * g P - P

/-- If `g'(X) > 1/n` at `X`, total welfare strictly increases a little to the right of `X`. -/
theorem PGHyp.welfare_increases (h : PGHyp g dg ddg) {n : ℕ} (hn : 1 ≤ n) {X : ℝ}
    (hX : 1 / (n : ℝ) < dg X) : ∃ B, X < B ∧ pgWelfare n g X < pgWelfare n g B := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((h.continuous.tendsto X).eventually_const_lt hX)
  refine ⟨X + ε / 2, by linarith, ?_⟩
  have hB : 1 / (n : ℝ) < dg (X + ε / 2) := hball (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hc := ne_chord_gt_of_strictAnti h.deriv h.strictAnti (show X < X + ε / 2 by linarith)
  unfold pgWelfare
  have h1 : 1 < n * dg (X + ε / 2) := by
    rw [div_lt_iff₀ hnpos] at hB; linarith
  nlinarith

/-- **Exercise 11.6** (Tirole, p. 428; Answer, p. 454), "too little public expenditure". With
`n ≥ 2` consumers, total welfare `n g(P) − P` can be raised by spending more than the equilibrium
total `X*`, and every welfare-maximising total exceeds `X*`. -/
theorem exercise_11_6_too_little (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {n : ℕ}
    (hn : 2 ≤ n) :
    (∃ B, Xs < B ∧ pgWelfare n g Xs < pgWelfare n g B) ∧
      ∀ Xo, (∀ X, 0 ≤ X → pgWelfare n g X ≤ pgWelfare n g Xo) → 0 ≤ Xo → Xs < Xo := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨h.welfare_increases (by omega) (hXs ▸ hlt), fun Xo hmax hXo => ?_⟩
  by_contra hle
  have hd : 1 / (n : ℝ) < dg Xo := by
    rcases eq_or_lt_of_le (not_lt.1 hle) with he | he
    · rw [he, hXs]; exact hlt
    · exact hlt.trans (hXs ▸ h.strictAnti he)
  obtain ⟨B, hB, hW⟩ := h.welfare_increases (by omega) hd
  linarith [hmax B (by linarith)]

/-- **Answer 11.6** (Tirole, p. 454). When some `x` has `g'(x) < 1/n`, the optimal public
expenditure `P*` (the root of `g'(P*) = 1/n`) maximises total welfare, and `P* > X*` for
`n ≥ 2`. -/
theorem answer_11_6_optimum (h : PGHyp g dg ddg) {Xs : ℝ} (hXs : dg Xs = 1) {n : ℕ}
    (hn : 2 ≤ n) {Po : ℝ} (hPo : dg Po = 1 / n) :
    (∀ X, pgWelfare n g X ≤ pgWelfare n g Po) ∧ Xs < Po := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlt : 1 / (n : ℝ) < 1 := by rw [div_lt_one hnpos]; linarith
  refine ⟨fun X => ?_, h.strictAnti.lt_iff_gt.1 (by rw [hXs, hPo]; exact hlt)⟩
  unfold pgWelfare
  have hk : (n : ℝ) * dg Po = 1 := by rw [hPo]; field_simp
  rcases lt_trichotomy X Po with hX | rfl | hX
  · have := ne_chord_gt_of_strictAnti h.deriv h.strictAnti hX
    nlinarith
  · exact le_rfl
  · have := ne_chord_lt_of_strictAnti h.deriv h.strictAnti hX
    nlinarith

/-- **Answer 11.6** (Tirole, p. 454), departure: the optimum `P*` need not exist under the
stated hypotheses. For `g(x) = x/2 + 1 − e^{−x}` (so `g(0) = 0`, `g' = 1/2 + e^{−x} > 0`,
`g'' < 0`, `g'(0) = 3/2 > 1`, `g'(∞) = 1/2 < 1`) and `n = 2`, total welfare
`2g(P) − P = 2(1 − e^{−P})` is strictly increasing, so no total maximises it. -/
theorem answer_11_6_no_optimum :
    PGHyp (fun x => x / 2 + 1 - Real.exp (-x)) (fun x => 1 / 2 + Real.exp (-x))
        (fun x => -Real.exp (-x)) ∧
      ∀ Xo, ∃ B, pgWelfare 2 (fun x => x / 2 + 1 - Real.exp (-x)) Xo <
        pgWelfare 2 (fun x => x / 2 + 1 - Real.exp (-x)) B := by
  have hexp : ∀ x, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := fun x => by
    have := (hasDerivAt_neg x).exp
    simpa using this
  refine ⟨⟨by simp, fun x => ?_, fun x => ?_, fun x => by positivity,
    fun x => by simp [Real.exp_pos], by norm_num, ⟨1 / 2, by norm_num, ?_⟩⟩, fun Xo => ?_⟩
  · have := (((hasDerivAt_id x).div_const 2).add_const 1).sub (hexp x)
    convert this using 1
    · funext y; simp
    · ring
  · have := (hexp x).const_add (1 / 2)
    simpa using this
  · have : Filter.Tendsto (fun x => Real.exp (-x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 := this.const_add (1 / 2)
    rwa [add_zero] at h2
  · refine ⟨Xo + 1, ?_⟩
    unfold pgWelfare
    have : Real.exp (-(Xo + 1)) < Real.exp (-Xo) := Real.exp_lt_exp.2 (by linarith)
    push_cast
    linarith

/-! ### Footnote 39: convex contribution costs and heterogeneous valuations -/

/-- First-order (Kuhn-Tucker) conditions on the half-line: if `h` has a continuous, strictly
decreasing derivative `dh`, then `x ≥ 0` maximises `h` on `[0, ∞)` iff `dh(x) ≤ 0`, with equality
when `x > 0`. -/
theorem ne_kkt_halfLine {h dh : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (dh x) x) (hc : Continuous dh)
    (ha : StrictAnti dh) {x : ℝ} (hx : 0 ≤ x) :
    (∀ y, 0 ≤ y → h y ≤ h x) ↔ dh x ≤ 0 ∧ (0 < x → dh x = 0) := by
  constructor
  · intro hmax
    have hle : dh x ≤ 0 := by
      by_contra hpos
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((hc.tendsto x).eventually_const_lt (not_le.1 hpos))
      have hB : 0 < dh (x + ε / 2) := hball (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      have := ne_chord_gt_of_strictAnti hd ha (show x < x + ε / 2 by linarith)
      have := hmax (x + ε / 2) (by linarith)
      nlinarith
    refine ⟨hle, fun hx0 => le_antisymm hle ?_⟩
    by_contra hneg
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto x).eventually_lt_const (not_le.1 hneg))
    set A := x - min ε x / 2
    have hmin : 0 < min ε x := lt_min hε hx0
    have hmin' : min ε x ≤ x := min_le_right _ _
    have hmin'' : min ε x ≤ ε := min_le_left _ _
    have hA : dh A < 0 := hball (by
      rw [Real.dist_eq, abs_of_neg (by simp only [A]; linarith)]; simp only [A]; linarith)
    have := ne_chord_lt_of_strictAnti hd ha (show A < x by simp only [A]; linarith)
    have := hmax A (by simp only [A]; linarith)
    have hxA : 0 < x - A := by simp only [A]; linarith
    have := mul_neg_of_neg_of_pos hA hxA
    linarith
  · rintro ⟨hle, heq⟩ y hy
    rcases lt_trichotomy y x with hyx | rfl | hyx
    · have := ne_chord_gt_of_strictAnti hd ha hyx
      rw [heq (by linarith)] at this
      linarith
    · exact le_rfl
    · have := ne_chord_lt_of_strictAnti hd ha hyx
      nlinarith

/-- **Footnote 39** (Tirole, p. 454). The contribution game with convex contribution costs:
consumer `i` chooses `p_i ≥ 0` and gets `g(∑_j p_j) − C_i(p_i)`. -/
def fcGame (n : ℕ) (g : ℝ → ℝ) (C : Fin n → ℝ → ℝ) :
    NormalForm (Fin n) (fun _ => {x : ℝ // 0 ≤ x}) where
  payoff i p := g (∑ j, (p j : ℝ)) - C i (p i)

/-- Consumer `i`'s contribution `p` is his supply at marginal value `y`: `p ≥ 0`, `y ≤ C_i'(p)`,
with equality if `p > 0` (that is, `p = (C_i')^{-1}(y)` or the corner `p = 0`). -/
def IsSupply (dC : ℝ → ℝ) (y p : ℝ) : Prop := 0 ≤ p ∧ y ≤ dC p ∧ (0 < p → dC p = y)

/-- Each consumer's supply at a given marginal value is unique (`C_i'` strictly increasing). -/
theorem isSupply_unique {dC : ℝ → ℝ} (hC : StrictMono dC) {y p q : ℝ} (hp : IsSupply dC y p)
    (hq : IsSupply dC y q) : p = q := by
  rcases eq_or_lt_of_le hp.1 with h0 | h0 <;> rcases eq_or_lt_of_le hq.1 with h1 | h1
  · rw [← h0, ← h1]
  · have := hq.2.2 h1; have := hp.2.1; rw [← h0] at this
    have := hC h1; linarith
  · have := hp.2.2 h0; have := hq.2.1; rw [← h1] at this
    have := hC h0; linarith
  · exact hC.injective ((hp.2.2 h0).trans (hq.2.2 h1).symm)

/-- **Footnote 39 (i)** (Tirole, p. 454). With convex contribution costs (`C_i'` continuous and
strictly increasing) and `g'` continuous and strictly decreasing, a profile is a Nash equilibrium
iff every contribution is the consumer's supply at the marginal value `g'(P)` of the total
`P = ∑_j p_j`: `P` is a fixed point of `P ↦ ∑_i φ_i(g'(P))`, `φ_i` the supply of consumer `i`. -/
theorem footnote_11_39_i {n : ℕ} {g dg : ℝ → ℝ} {C dC : Fin n → ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hgc : Continuous dg) (hga : StrictAnti dg)
    (hC : ∀ i x, HasDerivAt (C i) (dC i x) x) (hCc : ∀ i, Continuous (dC i))
    (hCm : ∀ i, StrictMono (dC i)) (p : Fin n → {x : ℝ // 0 ≤ x}) :
    IsNashEquilibrium (fcGame n g C) p ↔
      ∀ i, IsSupply (dC i) (dg (∑ j, (p j : ℝ))) (p i) := by
  refine forall_congr' fun i => ?_
  set P := ∑ j, (p j : ℝ) with hP
  have hd : ∀ x, HasDerivAt (fun x => g (P - p i + x) - C i x) (dg (P - p i + x) - dC i x) x :=
    fun x => by
      have h1 := (hg (P - p i + x)).comp x ((hasDerivAt_id x).const_add (P - p i))
      simp only [mul_one] at h1
      exact h1.sub (hC i x)
  have hcont : Continuous fun x => dg (P - p i + x) - dC i x :=
    (hgc.comp (continuous_const.add continuous_id)).sub (hCc i)
  have hanti : StrictAnti fun x => dg (P - p i + x) - dC i x := fun a b hab => by
    have h1 := hga.antitone (show P - p i + a ≤ P - p i + b by linarith)
    have h2 := hCm i hab
    simp only
    linarith
  have key := ne_kkt_halfLine hd hcont hanti (p i).2
  simp only [sub_add_cancel] at key
  have hNi : (∀ y : {x : ℝ // 0 ≤ x}, (fcGame n g C).payoff i (update p i y) ≤
      (fcGame n g C).payoff i p) ↔ ∀ y, 0 ≤ y → g (P - p i + y) - C i y ≤ g P - C i (p i) := by
    simp only [fcGame, pg_sum_update_coe, update_self, ← hP]
    exact ⟨fun H y hy => H ⟨y, hy⟩, fun H y => H y y.2⟩
  rw [hNi, key]
  unfold IsSupply
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(p i).2, by linarith, fun hp => by linarith [h2 hp]⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨by linarith, fun hp => by linarith [h2 hp]⟩

/-- **Footnote 39 (i)** (Tirole, p. 454). The fixed point is unique: there is at most one Nash
equilibrium, so both the total `P` and the individual contributions are determinate (in contrast
with the linear-cost case of Exercise 11.6). -/
theorem footnote_11_39_i_unique {n : ℕ} {g dg : ℝ → ℝ} {C dC : Fin n → ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hgc : Continuous dg) (hga : StrictAnti dg)
    (hC : ∀ i x, HasDerivAt (C i) (dC i x) x) (hCc : ∀ i, Continuous (dC i))
    (hCm : ∀ i, StrictMono (dC i)) {p q : Fin n → {x : ℝ // 0 ≤ x}}
    (hp : IsNashEquilibrium (fcGame n g C) p) (hq : IsNashEquilibrium (fcGame n g C) q) :
    p = q := by
  rw [footnote_11_39_i hg hgc hga hC hCc hCm] at hp hq
  set P := ∑ j, (p j : ℝ)
  set Q := ∑ j, (q j : ℝ)
  -- if `P < Q` every contribution under `q` is at most that under `p`
  have mono : ∀ {p q : Fin n → {x : ℝ // 0 ≤ x}},
      (∀ i, IsSupply (dC i) (dg (∑ j, (p j : ℝ))) (p i)) →
      (∀ i, IsSupply (dC i) (dg (∑ j, (q j : ℝ))) (q i)) →
      ∑ j, (p j : ℝ) < ∑ j, (q j : ℝ) → False := by
    intro p q hp hq hlt
    have hdg := hga hlt
    have hle : ∀ i, (q i : ℝ) ≤ p i := by
      intro i
      rcases eq_or_lt_of_le (q i).2 with h0 | h0
      · rw [← h0]; exact (p i).2
      · have e := (hq i).2.2 h0
        have f := (hp i).2.1
        by_contra hc
        have := (hCm i) (not_le.1 hc)
        linarith
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
    linarith
  have hPQ : P = Q := by
    rcases lt_trichotomy P Q with h | h | h
    · exact (mono hp hq h).elim
    · exact h
    · exact (mono hq hp h).elim
  funext i
  apply Subtype.ext
  have hq' := hq i
  rw [← show P = Q from hPQ] at hq'
  exact isSupply_unique (hCm i) (hp i) hq'

/-- Changing one coordinate `i` of `q` to `x` changes `∑_j F_j(q_j)` by `F_i(x) − F_i(q_i)`. -/
theorem fc_sum_update {n : ℕ} (F : Fin n → ℝ → ℝ) (q : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    ∑ j, F j (update q i x j) = (∑ j, F j (q j)) - F i (q i) + F i x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  have : ∀ j ∈ Finset.univ.erase i, F j (update q i x j) = F j (q j) :=
    fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl this]
  ring

/-- **Footnote 39 (i)** (Tirole, p. 454), existence ("show how `P` can be computed as a fixed
point"). With `g'` continuous and strictly decreasing and eventually below `1`
(`g'(+∞) < 1`), and convex costs (`C_i'` continuous, strictly increasing, `C_i'(+∞) ≥ 1`, i.e.
`C_i'` eventually exceeds every `m < 1`), the contribution game has a Nash equilibrium. The
equilibrium maximises the potential `g(∑_j p_j) − ∑_j C_j(p_j)` over a large box `[0, R]^n`;
`C_i' > 0` and `C_i'(0) ≤ 1` are not needed. -/
theorem footnote_11_39_i_exists {n : ℕ} {g dg : ℝ → ℝ} {C dC : Fin n → ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (dg x) x) (hga : StrictAnti dg) (hg1 : ∃ x, dg x < 1)
    (hC : ∀ i x, HasDerivAt (C i) (dC i x) x) (hCm : ∀ i, StrictMono (dC i))
    (hCinf : ∀ i m, m < 1 → ∃ x, m < dC i x) :
    ∃ p : Fin n → {x : ℝ // 0 ≤ x}, IsNashEquilibrium (fcGame n g C) p := by
  obtain ⟨x0, hx0⟩ := hg1
  choose xi hxi using fun i => hCinf i (dg x0) hx0
  set R := |x0| + ∑ i, |xi i| with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hRx0 : x0 ≤ R := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (xi i)
    linarith [le_abs_self x0]
  have hRxi : ∀ i, xi i ≤ R := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (xi j))
      (Finset.mem_univ i)
    linarith [le_abs_self (xi i), abs_nonneg x0]
  have hR : ∀ i, dg R < dC i R := fun i =>
    lt_of_le_of_lt (hga.antitone hRx0) ((hxi i).trans_le ((hCm i).monotone (hRxi i)))
  have hgcont : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hCcont : ∀ i, Continuous (C i) :=
    fun i => continuous_iff_continuousAt.2 fun x => (hC i x).continuousAt
  set Φ : (Fin n → ℝ) → ℝ := fun q => g (∑ j, q j) - ∑ j, C j (q j) with hΦ
  have hΦc : Continuous Φ :=
    (hgcont.comp (continuous_finsetSum _ fun j _ => continuous_apply j)).sub
      (continuous_finsetSum _ fun j _ => (hCcont j).comp (continuous_apply j))
  obtain ⟨q, hqK, hqmax⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => R)).exists_isMaxOn
    ⟨0, le_rfl, fun _ => hR0⟩ hΦc.continuousOn
  have hq0 : ∀ i, 0 ≤ q i := fun i => hqK.1 i
  have hqR : ∀ i, q i ≤ R := fun i => hqK.2 i
  refine ⟨fun i => ⟨q i, hq0 i⟩, fun i y => ?_⟩
  simp only [fcGame, pg_sum_update_coe, update_self]
  set P := ∑ j, q j with hP
  set h : ℝ → ℝ := fun x => g (P - q i + x) - C i x with hh
  set dh : ℝ → ℝ := fun x => dg (P - q i + x) - dC i x with hdh
  have hd : ∀ x, HasDerivAt h (dh x) x := fun x => by
    have h1 := (hg (P - q i + x)).comp x ((hasDerivAt_id x).const_add (P - q i))
    simp only [mul_one] at h1
    exact h1.sub (hC i x)
  have hanti : StrictAnti dh := fun a b hab => by
    have h1 := hga.antitone (show P - q i + a ≤ P - q i + b by linarith)
    have h2 := hCm i hab
    simp only [hdh]
    linarith
  -- on the box, `q_i` maximises `h`
  have hbox : ∀ x, 0 ≤ x → x ≤ R → h x ≤ h (q i) := by
    intro x hx0 hxR
    have hmem : update q i x ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => R) := by
      refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
      · simpa using hx0
      · simpa [update_of_ne hj] using hq0 j
      · simpa using hxR
      · simpa [update_of_ne hj] using hqR j
    have : Φ (update q i x) ≤ Φ q := hqmax hmem
    simp only [hΦ] at this
    rw [fc_sum_update C q i x, fc_sum_update (fun _ t => t) q i x] at this
    simp only [hh, sub_add_cancel]
    linarith
  -- `h` is decreasing beyond `R`
  have hdR : dh R < 0 := by
    rcases eq_or_lt_of_le (hqR i) with heq | hlt
    · have hPq : q i ≤ P := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hq0 j)
        (Finset.mem_univ i)
      have := hga.antitone (show R ≤ P by linarith)
      simp only [hdh]
      rw [show P - q i + R = P by rw [heq]; ring]
      linarith [hR i]
    · have h1 := ne_chord_gt_of_strictAnti hd hanti hlt
      have h2 := hbox R hR0 le_rfl
      by_contra hc
      have : 0 ≤ dh R * (R - q i) := mul_nonneg (not_lt.1 hc) (by linarith)
      linarith
  suffices key : h y ≤ h (q i) by simpa [hh] using key
  rcases le_or_gt (y : ℝ) R with hyR | hyR
  · exact hbox y y.2 hyR
  · have := ne_chord_lt_of_strictAnti hd hanti hyR
    have := mul_neg_of_neg_of_pos hdR (show 0 < (y : ℝ) - R by linarith)
    linarith [hbox R hR0 le_rfl]

/-- **Footnote 39 (i)** (Tirole, p. 454), a concrete instance of the existence hypotheses:
`g(P) = 2P − P²/2` (`g'(P) = 2 − P`, `g'(0) = 2 > 1`, `g'(+∞) < 1`) and costs
`C_i(p) = p²/2 + p/2` (`C_i' = p + 1/2 > 0`, `C_i'' > 0`, `C_i'(0) ≤ 1`, `C_i'(+∞) ≥ 1`) for two
consumers: the contribution game has a Nash equilibrium. -/
theorem footnote_11_39_i_exists_instance : ∃ p : Fin 2 → {x : ℝ // 0 ≤ x},
    IsNashEquilibrium (fcGame 2 (fun x => 2 * x - x ^ 2 / 2) (fun _ x => x ^ 2 / 2 + x / 2)) p := by
  refine footnote_11_39_i_exists (dg := fun x => 2 - x) (dC := fun _ x => x + 1 / 2)
    (fun x => ?_) (fun a b hab => by linarith) ⟨2, by norm_num⟩ (fun _ x => ?_)
    (fun _ a b hab => by linarith) (fun _ m _ => ⟨m, by linarith⟩)
  · have := ((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 2 x).div_const 2)
    convert this using 1
    · funext y
      simp [id]
    · norm_num
  · have := ((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).div_const 2)
    convert this using 1
    · funext y
      simp [id]
    · norm_num

/-- **Footnote 39 (ii)** (Tirole, p. 454). Different valuations `g_i` and linear costs: consumer
`i` gets `g_i(∑_j p_j) − p_i`. -/
def hvGame (n : ℕ) (g : Fin n → ℝ → ℝ) : NormalForm (Fin n) (fun _ => {x : ℝ // 0 ≤ x}) where
  payoff i p := g i (∑ j, (p j : ℝ)) - p i

/-- **Footnote 39 (ii)** (Tirole, p. 454). With different `g_i` (each satisfying the hypotheses
of Exercise 11.6, `X_i` the root of `g_i'(X_i) = 1`), a profile is a Nash equilibrium iff the
total `P` satisfies `P ≥ X_i` for all `i`, with `P = X_i` for every contributor. Hence in
equilibrium `P = max_i X_i`, only consumers with the largest `X_i` contribute, and
`i` contributing `X_i` alone is an equilibrium when `X_i` is largest. -/
theorem footnote_11_39_ii {n : ℕ} {g dg ddg : Fin n → ℝ → ℝ}
    (h : ∀ i, PGHyp (g i) (dg i) (ddg i)) {X : Fin n → ℝ} (hX : ∀ i, dg i (X i) = 1)
    (p : Fin n → {x : ℝ // 0 ≤ x}) :
    IsNashEquilibrium (hvGame n g) p ↔
      ∀ i, X i ≤ ∑ j, (p j : ℝ) ∧ (0 < (p i : ℝ) → ∑ j, (p j : ℝ) = X i) := by
  refine forall_congr' fun i => ?_
  set P := ∑ j, (p j : ℝ) with hP
  have hd : ∀ x, HasDerivAt (fun x => g i (P - p i + x) - x) (dg i (P - p i + x) - 1) x :=
    fun x => by
      have h1 := ((h i).deriv (P - p i + x)).comp x ((hasDerivAt_id x).const_add (P - p i))
      simp only [mul_one] at h1
      exact h1.sub (hasDerivAt_id x)
  have hcont : Continuous fun x => dg i (P - p i + x) - 1 :=
    ((h i).continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  have hanti : StrictAnti fun x => dg i (P - p i + x) - 1 := fun a b hab => by
    have := (h i).strictAnti (show P - p i + a < P - p i + b by linarith)
    simp only
    linarith
  have key := ne_kkt_halfLine hd hcont hanti (p i).2
  simp only [sub_add_cancel] at key
  have hNi : (∀ y : {x : ℝ // 0 ≤ x}, (hvGame n g).payoff i (update p i y) ≤
      (hvGame n g).payoff i p) ↔ ∀ y, 0 ≤ y → g i (P - p i + y) - y ≤ g i P - p i := by
    simp only [hvGame, pg_sum_update_coe, update_self, ← hP]
    exact ⟨fun H y hy => H ⟨y, hy⟩, fun H y => H y y.2⟩
  rw [hNi, key]
  have e1 : dg i P - 1 ≤ 0 ↔ X i ≤ P := by
    rw [sub_nonpos, ← hX i]
    exact (h i).strictAnti.le_iff_ge
  have e2 : dg i P - 1 = 0 ↔ P = X i := by
    rw [sub_eq_zero, ← hX i]
    exact (h i).strictAnti.injective.eq_iff
  rw [e1, e2]

/-- **Footnote 39 (ii)** (Tirole, p. 454), consequences: in every equilibrium the total is
`max_i X_i` (when someone contributes) and only consumers with `X_i = P` contribute; the
consumer with the largest `X_i` contributing `X_i` alone is an equilibrium. -/
theorem footnote_11_39_ii_total {n : ℕ} {g dg ddg : Fin n → ℝ → ℝ}
    (h : ∀ i, PGHyp (g i) (dg i) (ddg i)) {X : Fin n → ℝ} (hX : ∀ i, dg i (X i) = 1)
    (hXpos : ∀ i, 0 < X i) (k : Fin n) (hk : ∀ i, X i ≤ X k) :
    IsNashEquilibrium (hvGame n g)
      (fun j => if j = k then ⟨X k, (hXpos k).le⟩ else ⟨0, le_rfl⟩) ∧
      ∀ p : Fin n → {x : ℝ // 0 ≤ x}, IsNashEquilibrium (hvGame n g) p →
        ∑ j, (p j : ℝ) = X k := by
  have hsum : ∑ j, ((if j = k then (⟨X k, (hXpos k).le⟩ : {x : ℝ // 0 ≤ x}) else ⟨0, le_rfl⟩ :
      {x : ℝ // 0 ≤ x}) : ℝ) = X k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine ⟨(footnote_11_39_ii h hX _).2 fun i => ⟨by rw [hsum]; exact hk i, fun hpos => ?_⟩,
    fun p hp => ?_⟩
  · rw [hsum]
    by_cases hik : i = k
    · rw [hik]
    · simp [hik] at hpos
  · rw [footnote_11_39_ii h hX] at hp
    refine le_antisymm ?_ (hp k).1
    by_cases hall : ∀ i, (p i : ℝ) = 0
    · have : ∑ j, (p j : ℝ) = 0 := Finset.sum_eq_zero fun i _ => hall i
      rw [this]; exact (hXpos k).le
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      rw [(hp i).2 (lt_of_le_of_ne (p i).2 (Ne.symm hi))]
      exact hk i

/-! ### Exercise 11.5: location on a linear city without prices

Firms at locations `y_i ∈ [0, 1]`; consumers uniform on `[0, 1]` buy from the nearest firm.
Firm `i`'s market area is the interval of consumers for whom it is nearest,
`[(y_i + ℓ_i)/2, (y_i + r_i)/2]`, where `ℓ_i` is the nearest location strictly to its left (or
`−y_i`, giving the left end `0`, if there is none) and `r_i` the nearest location strictly to its
right (or `2 − y_i`, giving the right end `1`); firms at the same location share it equally. -/

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The nearest location strictly left of firm `i` (`−y_i` if there is none). -/
noncomputable def leftNb (y : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => if y j < y i then y j else -y i

/-- The nearest location strictly right of firm `i` (`2 − y_i` if there is none). -/
noncomputable def rightNb (y : ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => if y i < y j then y j else 2 - y i

/-- The number of firms at firm `i`'s location (including `i`). -/
noncomputable def coLocated (y : ι → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => y j = y i).card

/-- **Exercise 11.5** (Tirole, p. 428). Firm `i`'s market share (number of customers): the length
of its market area divided equally among the firms at its location. -/
noncomputable def hotShare (y : ι → ℝ) (i : ι) : ℝ :=
  ((y i + rightNb y i) / 2 - (y i + leftNb y i) / 2) / coLocated y i

/-- For `y_j < y_i`, a consumer at `z` is (weakly) nearer `y_i` than `y_j` iff `z` lies right of
the midpoint. -/
theorem nearer_iff_of_lt {a b z : ℝ} (h : b < a) : |z - a| ≤ |z - b| ↔ (a + b) / 2 ≤ z := by
  rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  constructor <;> intro hz <;> nlinarith

/-- **Exercise 11.5** (Tirole, p. 428), the market area. For locations in `[0, 1]`, a consumer
`z ∈ [0, 1]` is (weakly) nearer firm `i` than every other firm iff
`(y_i + ℓ_i)/2 ≤ z ≤ (y_i + r_i)/2` (for any locations): `hotShare` is the length of the set
of consumers for whom firm `i` is nearest, shared among the firms at its location. -/
theorem hotShare_area (y : ι → ℝ) (i : ι) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∀ j, |z - y i| ≤ |z - y j|) ↔
      (y i + leftNb y i) / 2 ≤ z ∧ z ≤ (y i + rightNb y i) / 2 := by
  have hl : (y i + leftNb y i) / 2 ≤ z ↔ ∀ j, y j < y i → (y i + y j) / 2 ≤ z := by
    rw [show (y i + leftNb y i) / 2 ≤ z ↔ leftNb y i ≤ 2 * z - y i by
      constructor <;> intro h <;> linarith, leftNb, Finset.sup'_le_iff]
    refine ⟨fun H j hj => ?_, fun H j _ => ?_⟩
    · have := H j (Finset.mem_univ j); simp only [hj, ↓reduceIte] at this; linarith
    · split_ifs with hj
      · linarith [H j hj]
      · linarith [hz.1]
  have hr : z ≤ (y i + rightNb y i) / 2 ↔ ∀ j, y i < y j → z ≤ (y i + y j) / 2 := by
    rw [show z ≤ (y i + rightNb y i) / 2 ↔ 2 * z - y i ≤ rightNb y i by
      constructor <;> intro h <;> linarith, rightNb, Finset.le_inf'_iff]
    refine ⟨fun H j hj => ?_, fun H j _ => ?_⟩
    · have := H j (Finset.mem_univ j); simp only [hj, ↓reduceIte] at this; linarith
    · split_ifs with hj
      · linarith [H j hj]
      · linarith [hz.2]
  rw [hl, hr]
  constructor
  · intro H
    refine ⟨fun j hj => (nearer_iff_of_lt hj).1 (H j), fun j hj => ?_⟩
    have := (nearer_iff_of_lt (z := -z) (show -y j < -y i by linarith)).1
    rw [show |-z - -y i| = |z - y i| by rw [← abs_neg]; ring_nf,
      show |-z - -y j| = |z - y j| by rw [← abs_neg]; ring_nf] at this
    linarith [this (H j)]
  · rintro ⟨H1, H2⟩ j
    rcases lt_trichotomy (y j) (y i) with hj | hj | hj
    · exact (nearer_iff_of_lt hj).2 (H1 j hj)
    · rw [hj]
    · have := (nearer_iff_of_lt (z := -z) (show -y j < -y i by linarith)).2
        (by linarith [H2 j hj])
      rwa [show |-z - -y i| = |z - y i| by rw [← abs_neg]; ring_nf,
        show |-z - -y j| = |z - y j| by rw [← abs_neg]; ring_nf] at this

theorem hot_sup'_univ_eq {f : ι → ℝ} {a : ℝ} (h1 : ∀ j, f j ≤ a) (h2 : ∃ j, f j = a) :
    Finset.univ.sup' Finset.univ_nonempty f = a := by
  obtain ⟨j, hj⟩ := h2
  exact le_antisymm (Finset.sup'_le _ _ fun k _ => h1 k)
    (hj ▸ Finset.le_sup' f (Finset.mem_univ j))

theorem hot_inf'_univ_eq {f : ι → ℝ} {a : ℝ} (h1 : ∀ j, a ≤ f j) (h2 : ∃ j, f j = a) :
    Finset.univ.inf' Finset.univ_nonempty f = a := by
  obtain ⟨j, hj⟩ := h2
  exact le_antisymm (hj ▸ Finset.inf'_le f (Finset.mem_univ j))
    (Finset.le_inf' _ _ fun k _ => h1 k)

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A firm alone strictly left of all others, whose nearest neighbour is at `y_k`, has market
share `(y_i + y_k)/2`. -/
theorem hotShare_leftmost (y : ι → ℝ) (hy : ∀ j, y j ≤ 1) (i k : ι) (hki : k ≠ i)
    (hleft : ∀ j, j ≠ i → y i < y j) (hk : ∀ j, j ≠ i → y k ≤ y j) :
    hotShare y i = (y i + y k) / 2 := by
  have hl : leftNb y i = -y i := hot_sup'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [not_lt.2 (hleft j hj).le]) ⟨i, by simp⟩
  have hr : rightNb y i = y k := hot_inf'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp only [lt_self_iff_false, ↓reduceIte]; linarith [hy k, hleft k hki]
      · simp only [hleft j hj, ↓reduceIte]; exact hk j hj) ⟨k, by simp [hleft k hki]⟩
  have hc : coLocated y i = 1 := by
    rw [coLocated, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hj => (hleft j hj).ne' h, fun h => h ▸ rfl⟩
  rw [hotShare, hl, hr, hc]
  push_cast
  ring

omit [DecidableEq ι] in
/-- A firm alone strictly right of all others, whose nearest neighbour is at `y_k`, has market
share `1 − (y_i + y_k)/2`. -/
theorem hotShare_rightmost (y : ι → ℝ) (hy : ∀ j, 0 ≤ y j) (i k : ι) (hki : k ≠ i)
    (hright : ∀ j, j ≠ i → y j < y i) (hk : ∀ j, j ≠ i → y j ≤ y k) :
    hotShare y i = 1 - (y i + y k) / 2 := by
  have hl : leftNb y i = y k := hot_sup'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp only [lt_self_iff_false, ↓reduceIte]; linarith [hy k, hright k hki]
      · simp only [hright j hj, ↓reduceIte]; exact hk j hj) ⟨k, by simp [hright k hki]⟩
  have hr : rightNb y i = 2 - y i := hot_inf'_univ_eq (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [not_lt.2 (hright j hj).le]) ⟨i, by simp⟩
  have hc : coLocated y i = 1 := by
    rw [coLocated, Finset.card_eq_one]
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by_contra fun hj => (hright j hj).ne h, fun h => h ▸ rfl⟩
  rw [hotShare, hl, hr, hc]
  push_cast
  ring

omit [DecidableEq ι] in
/-- When all firms are at the same location, each gets `1/n` of the market. -/
theorem hotShare_cluster (c : ℝ) (i : ι) :
    hotShare (fun _ => c) i = 1 / Fintype.card ι := by
  have hl : leftNb (fun _ : ι => c) i = -c := hot_sup'_univ_eq (fun j => by simp) ⟨i, by simp⟩
  have hr : rightNb (fun _ : ι => c) i = 2 - c := hot_inf'_univ_eq (fun j => by simp) ⟨i, by simp⟩
  have hc : coLocated (fun _ : ι => c) i = Fintype.card ι := by
    simp [coLocated, Finset.card_univ]
  rw [hotShare, hl, hr, hc]
  ring

/-- The location game of Exercise 11.5: `n` firms choose locations in `[0, 1]`; payoffs are
market shares. -/
noncomputable def hotGame (n : ℕ) [NeZero n] :
    NormalForm (Fin n) (fun _ => Set.Icc (0 : ℝ) 1) where
  payoff i x := hotShare (fun j => (x j : ℝ)) i

theorem hot_coe_update_icc {n : ℕ} (x : Fin n → Set.Icc (0 : ℝ) 1) (i : Fin n)
    (t : Set.Icc (0 : ℝ) 1) :
    (fun j => ((update x i t j : Set.Icc (0 : ℝ) 1) : ℝ)) = update (fun j => (x j : ℝ)) i t := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [update_of_ne hj]

/-- A firm alone strictly left of all others gains by moving halfway towards its nearest
neighbour ("moving toward one's rival increases one's market share", Answer 11.5). -/
theorem hot_leftmost_deviation (y : ι → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (i : ι)
    (hne : ∃ j, j ≠ i) (hleft : ∀ j, j ≠ i → y i < y j) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, hotShare y i < hotShare (update y i t) i := by
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image (Finset.univ.erase i) y
    (by obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hkm : ∀ j, j ≠ i → y k ≤ y j := fun j hj =>
    hkmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hik := hleft k hki
  refine ⟨(y i + y k) / 2, ⟨by linarith [(hy i).1, (hy k).1], by linarith [(hy i).2, (hy k).2]⟩,
    ?_⟩
  rw [hotShare_leftmost y (fun j => (hy j).2) i k hki hleft hkm,
    hotShare_leftmost (update y i ((y i + y k) / 2)) (fun j => ?_) i k hki (fun j hj => ?_)
      (fun j hj => ?_)]
  · rw [update_self, update_of_ne hki]; linarith
  · by_cases hj : j = i
    · subst hj; rw [update_self]; linarith [(hy k).2]
    · rw [update_of_ne hj]; exact (hy j).2
  · rw [update_self, update_of_ne hj]; linarith [hkm j hj]
  · rw [update_of_ne hj, update_of_ne hki]; exact hkm j hj

/-- A firm alone strictly right of all others gains by moving halfway towards its nearest
neighbour. -/
theorem hot_rightmost_deviation (y : ι → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (i : ι)
    (hne : ∃ j, j ≠ i) (hright : ∀ j, j ≠ i → y j < y i) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, hotShare y i < hotShare (update y i t) i := by
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image (Finset.univ.erase i) y
    (by obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩)
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hkm : ∀ j, j ≠ i → y j ≤ y k := fun j hj =>
    hkmax j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hik := hright k hki
  refine ⟨(y i + y k) / 2, ⟨by linarith [(hy i).1, (hy k).1], by linarith [(hy i).2, (hy k).2]⟩,
    ?_⟩
  rw [hotShare_rightmost y (fun j => (hy j).1) i k hki hright hkm,
    hotShare_rightmost (update y i ((y i + y k) / 2)) (fun j => ?_) i k hki (fun j hj => ?_)
      (fun j hj => ?_)]
  · rw [update_self, update_of_ne hki]; linarith
  · by_cases hj : j = i
    · subst hj; rw [update_self]; linarith [(hy k).1]
    · rw [update_of_ne hj]; exact (hy j).1
  · rw [update_self, update_of_ne hj]; linarith [hkm j hj]
  · rw [update_of_ne hj, update_of_ne hki]; exact hkm j hj

/-- A firm leaving a common location `c` for `t > c` gets `1 − (t + c)/2`; for `t < c` it gets
`(t + c)/2`. -/
theorem hot_leave_cluster (c t : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) (hne : ∃ j, j ≠ i) :
    (c < t → hotShare (update (fun _ => c) i t) i = 1 - (t + c) / 2) ∧
      (t < c → hotShare (update (fun _ => c) i t) i = (t + c) / 2) := by
  obtain ⟨k, hk⟩ := hne
  refine ⟨fun hct => ?_, fun htc => ?_⟩
  · rw [hotShare_rightmost _ (fun j => ?_) i k hk (fun j hj => ?_) (fun j hj => ?_)]
    · rw [update_self, update_of_ne hk]
    · by_cases hj : j = i
      · subst hj; rw [update_self]; exact ht.1
      · rw [update_of_ne hj]; exact hc.1
    · rw [update_self, update_of_ne hj]; exact hct
    · rw [update_of_ne hj, update_of_ne hk]
  · rw [hotShare_leftmost _ (fun j => ?_) i k hk (fun j hj => ?_) (fun j hj => ?_)]
    · rw [update_self, update_of_ne hk]
    · by_cases hj : j = i
      · subst hj; rw [update_self]; exact ht.2
      · rw [update_of_ne hj]; exact hc.2
    · rw [update_self, update_of_ne hj]; exact htc
    · rw [update_of_ne hj, update_of_ne hk]

/-- The market share of firm `i` in a two-firm configuration (other firm `o`), in closed form:
`(y_i + y_o)/2` left of the rival, `1 − (y_i + y_o)/2` right of it, `1/2` at the same place. -/
theorem hot_two_share (y : Fin 2 → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (i o : Fin 2)
    (hoi : o ≠ i) :
    hotShare y i = if y i < y o then (y i + y o) / 2 else if y o < y i then
      1 - (y i + y o) / 2 else 1 / 2 := by
  have hother : ∀ j, j ≠ i → j = o := by
    intro j hj; fin_cases i <;> fin_cases o <;> fin_cases j <;> simp_all
  split_ifs with h1 h2
  · exact hotShare_leftmost y (fun j => (hy j).2) i o hoi
      (fun j hj => hother j hj ▸ h1) (fun j hj => (hother j hj).symm ▸ le_rfl)
  · exact hotShare_rightmost y (fun j => (hy j).1) i o hoi
      (fun j hj => hother j hj ▸ h2) (fun j hj => (hother j hj) ▸ le_rfl)
  · have heq : y = fun _ => y i := by
      funext j
      by_cases hj : j = i
      · rw [hj]
      · rw [hother j hj]; linarith [not_lt.1 h1, not_lt.1 h2]
    rw [heq, hotShare_cluster]
    norm_num

/-- **Exercise 11.5 (i)** (Tirole, p. 428; Answer, p. 454). With two firms there is a unique
pure-strategy Nash equilibrium: both firms locate in the middle of the segment. -/
theorem exercise_11_5_i (x : Fin 2 → Set.Icc (0 : ℝ) 1) :
    IsNashEquilibrium (hotGame 2) x ↔ (x 0 : ℝ) = 1 / 2 ∧ (x 1 : ℝ) = 1 / 2 := by
  have hy : ∀ (z : Fin 2 → Set.Icc (0 : ℝ) 1) j, (fun j => (z j : ℝ)) j ∈ Set.Icc (0 : ℝ) 1 :=
    fun z j => (z j).2
  -- payoff of firm `i` when it moves to `t`, the other firm `o` staying at `x o`
  have hdev : ∀ (i o : Fin 2), o ≠ i → ∀ t : Set.Icc (0 : ℝ) 1,
      (hotGame 2).payoff i (update x i t) =
        if (t : ℝ) < x o then ((t : ℝ) + x o) / 2 else if (x o : ℝ) < t then
          1 - ((t : ℝ) + x o) / 2 else 1 / 2 := by
    intro i o hoi t
    change hotShare (fun j => ((update x i t j : Set.Icc (0 : ℝ) 1) : ℝ)) i = _
    rw [hot_two_share _ (hy _) i o hoi, update_self, update_of_ne hoi]
  have hpay : ∀ (i o : Fin 2), o ≠ i → (hotGame 2).payoff i x =
      if (x i : ℝ) < x o then ((x i : ℝ) + x o) / 2 else if (x o : ℝ) < x i then
        1 - ((x i : ℝ) + x o) / 2 else 1 / 2 := by
    intro i o hoi
    have := hdev i o hoi (x i)
    rwa [update_eq_self] at this
  constructor
  · intro h
    -- the firms are not at different places
    have hsame : (x 0 : ℝ) = x 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := h 0 ⟨((x 0 : ℝ) + x 1) / 2, by constructor <;> linarith [(x 0).2.1, (x 1).2.2,
          (x 0).2.2, (x 1).2.1]⟩
        rw [hdev 0 1 (by decide), hpay 0 1 (by decide)] at this
        simp only [show ((x 0 : ℝ) + x 1) / 2 < x 1 by linarith, hlt, ↓reduceIte] at this
        linarith
      · have := h 1 ⟨((x 0 : ℝ) + x 1) / 2, by constructor <;> linarith [(x 0).2.1, (x 1).2.2,
          (x 0).2.2, (x 1).2.1]⟩
        rw [hdev 1 0 (by decide), hpay 1 0 (by decide)] at this
        simp only [show ((x 0 : ℝ) + x 1) / 2 < x 0 by linarith, hlt, ↓reduceIte] at this
        linarith
    have hhalf : (x 0 : ℝ) = 1 / 2 := by
      have hp := hpay 0 1 (by decide)
      simp only [hsame, lt_self_iff_false, ↓reduceIte] at hp
      have := h 0 ⟨1 / 2, by norm_num, by norm_num⟩
      rw [hdev 0 1 (by decide), hp] at this
      rcases lt_trichotomy (x 1 : ℝ) (1 / 2) with hl | hl | hl
      · simp only [show ¬ ((1 / 2 : ℝ) < x 1) by linarith, hl, ↓reduceIte] at this
        linarith
      · rw [hsame, hl]
      · simp only [hl, ↓reduceIte] at this
        linarith
    exact ⟨hhalf, hsame ▸ hhalf⟩
  · rintro ⟨h0, h1⟩ i t
    have hoi : (1 - i) ≠ i := by fin_cases i <;> decide
    rw [hdev i (1 - i) hoi, hpay i (1 - i) hoi]
    have hxi : (x i : ℝ) = 1 / 2 := by fin_cases i; exacts [h0, h1]
    have hxo : (x (1 - i) : ℝ) = 1 / 2 := by fin_cases i; exacts [h1, h0]
    rw [hxi, hxo]
    simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs with ha hb <;> linarith

/-- Among three firms, any two distinct ones leave a third. -/
theorem hot_fin3_third :
    ∀ a b : Fin 3, a ≠ b → ∃ l, l ≠ a ∧ l ≠ b ∧ ∀ m, m = a ∨ m = b ∨ m = l := by
  decide

/-- **Exercise 11.5 (ii)** (Tirole, p. 428; Answer, p. 454). With three firms there is no
pure-strategy Nash equilibrium. -/
theorem exercise_11_5_ii (x : Fin 3 → Set.Icc (0 : ℝ) 1) : ¬ IsNashEquilibrium (hotGame 3) x := by
  intro h
  set y : Fin 3 → ℝ := fun j => (x j : ℝ) with hydef
  have hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1 := fun j => (x j).2
  -- a profitable deviation of firm `i` contradicts equilibrium
  have hno : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, hotShare y i < hotShare (update y i t) i → False := by
    intro i t ht hlt
    have := h i ⟨t, ht⟩
    change hotShare (fun j => ((update x i ⟨t, ht⟩ j : Set.Icc (0 : ℝ) 1) : ℝ)) i ≤
      hotShare y i at this
    rw [hot_coe_update_icc] at this
    exact absurd hlt (not_lt.2 this)
  have hne : ∀ i : Fin 3, ∃ j, j ≠ i := fun i => ⟨i + 1, by fin_cases i <;> decide⟩
  by_cases hall : ∀ j, y j = y 0
  · -- all firms together at `c`: each has `1/3`; moving away yields at least `3/8`
    set c := y 0
    have hyc : y = fun _ => c := funext hall
    have hc := hy 0
    have h13 : hotShare y 0 = 1 / 3 := by rw [hyc, hotShare_cluster]; norm_num
    rcases le_or_gt c (1 / 2) with hc2 | hc2
    · have ht : (c + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
      refine hno 0 _ ht ?_
      rw [h13, hyc, (hot_leave_cluster c _ hc ht 0 (hne 0)).1 (by linarith [hc.2])]
      linarith
    · have ht : c / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hc.2]⟩
      refine hno 0 _ ht ?_
      rw [h13, hyc, (hot_leave_cluster c _ hc ht 0 (hne 0)).2 (by linarith)]
      linarith
  · obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    have hmin' : ∀ j, y i0 ≤ y j := fun j => hmin j (Finset.mem_univ j)
    by_cases halone : ∀ j, j ≠ i0 → y i0 < y j
    · obtain ⟨t, ht, hlt⟩ := hot_leftmost_deviation y hy i0 (hne i0) halone
      exact hno i0 t ht hlt
    · obtain ⟨j, hj, hjv⟩ : ∃ j, j ≠ i0 ∧ y j = y i0 := by
        obtain ⟨j, hj⟩ := not_forall.1 halone
        obtain ⟨hji, hle⟩ := not_imp.1 hj
        exact ⟨j, hji, le_antisymm (not_lt.1 hle) (hmin' j)⟩
      obtain ⟨l, hl0, hlj, hcover⟩ := hot_fin3_third i0 j (Ne.symm hj)
      have hlgt : y i0 < y l := by
        by_contra hc
        have hl : y l = y i0 := le_antisymm (not_lt.1 hc) (hmin' l)
        have hallv : ∀ m, y m = y i0 := by
          intro m
          rcases hcover m with rfl | rfl | rfl
          · rfl
          · exact hjv
          · exact hl
        exact hall fun m => (hallv m).trans (hallv 0).symm
      have hright : ∀ m, m ≠ l → y m < y l := by
        intro m hm
        rcases hcover m with rfl | rfl | rfl
        · exact hlgt
        · rw [hjv]; exact hlgt
        · exact absurd rfl hm
      obtain ⟨t, ht, hlt⟩ := hot_rightmost_deviation y hy l (hne l) hright
      exact hno l t ht hlt

end TIO.GameTheoryManual
