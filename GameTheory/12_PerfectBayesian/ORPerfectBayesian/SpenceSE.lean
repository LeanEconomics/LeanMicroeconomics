/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORPerfectBayesian.Spence
import ORPerfectBayesian.Bargaining

/-!
# Spence's model on a finite grid: Definition 232.1 and Exercise 238.1

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.3.1, pp. 237-238
(Example 237.2 and Exercise 238.1).

Sequential equilibrium (Definitions 224.2 and 225.1) is defined only for finite games, and
Definition 232.1 (`IsPBE`) only for finite game forms, while Spence's game has a continuum of
educations and wages. We therefore discretise: finitely many education levels `Ed` (values
`ev`) and wages `Wg` (values `wv`).

* `gridGame D hD ev wv`: the discretised Spence game as a signaling game (`sigBEGOA`, two types
  of the worker, `tl` = `θᴸ` and `tr` = `θᴴ`, one type of the employer). `IsGridPBE` states the
  conditions of `IsSpencePBE` on the grid, and `grid_isPBE_iff` proves that, for pure strategies,
  they are exactly Definition 232.1 (`IsPBE`) for `gridGame` (through `sig_isPBE_iff`).
* `isGridPBE_of_isSpencePBE`: a PBE of the continuum game restricts to a PBE of every grid that
  contains its educations and the wages it pays on the grid.
* `grid_isSE`: a pure PBE of the grid game whose beliefs after educations chosen by no type are
  "type `θᴸ`" is a sequential equilibrium of the associated extensive game (Definition 225.1),
  along trembles in which type `θᴸ` and the employer tremble with probability `εₙ`, type `θᴴ`
  with `εₙ²` (uniformly over the alternatives): `isSeqEquilibrium_of_isPBE`.
* **Exercise 238.1** (`exercise_238_1`, `exercise_238_1_pooling`,
  `exercise_238_1_separating`, an instance `exercise_238_1_ex` on `exGrid`): the pooling and
  separating PBE of Example 237.2 (whose off-path beliefs are "type `θᴸ`") are sequential
  equilibria of every finite discretisation containing their education levels and wages.

## Departures

* The printed exercise asks for sequential equilibria of the continuum game, where they are
  not defined; we prove the statement on every finite grid containing the equilibrium values
  (docs/corrections.md).
-/

namespace OR.PerfectBayesian

open OR.PerfectInformation OR.ImperfectInformation OR.SequentialEquilibrium Function Filter
  Topology SpenceGame

/-! ### The discretised game -/

/-- The worker's type `t` as a Boolean (`tr` = `θᴴ` is `true`). -/
def ofT (t : exTypes 0) : Bool := decide ((t : ℕ) = 1)

/-- The worker's type with Boolean label `b`. -/
def toT (b : Bool) : exTypes 0 := if b then tr else tl

theorem ofT_tl : ofT tl = false := rfl

theorem ofT_tr : ofT tr = true := rfl

theorem ofT_toT (b : Bool) : ofT (toT b) = b := by
  cases b <;> rfl

/-- The priors of the discretised game: `pᴸ`, `pᴴ` for the worker, `1` for the employer. -/
noncomputable def spPrior (D : SpenceGame) : (i : Fin 2) → exTypes i → ℝ :=
  fun i t => if (i : ℕ) = 0 then (if (t : ℕ) = 1 then D.pH else D.pL) else 1

theorem spPrior_tl (D : SpenceGame) : spPrior D 0 tl = D.pL := rfl

theorem spPrior_tr (D : SpenceGame) : spPrior D 0 tr = D.pH := rfl

theorem spPrior_one (D : SpenceGame) (t : exTypes 1) : spPrior D 1 t = 1 := rfl

theorem spPrior_pos {D : SpenceGame} (hD : D.Valid) : ∀ i t, 0 < spPrior D i t := by
  intro i t
  unfold spPrior
  by_cases hi : (i : ℕ) = 0
  · by_cases ht : (t : ℕ) = 1
    · simp only [hi, ht, ↓reduceIte]
      exact hD.pH_pos
    · simp only [hi, ht, ↓reduceIte]
      exact hD.pL_pos
  · simp only [hi, ↓reduceIte]
    exact one_pos

theorem spPrior_sum {D : SpenceGame} (hD : D.Valid) : ∀ i, ∑ t, spPrior D i t = 1 := by
  intro i
  rcases fin_two_cases i with rfl | rfl
  · rw [sum_ex0, spPrior_tl, spPrior_tr]
    exact hD.sum
  · rw [sum_ex1]
    rfl

variable {Ed Wg : Type*}

/-- The payoffs of the discretised game: the worker's `w − e/θ`, the employer's `−(w − θ)²`. -/
noncomputable def gridU (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) :
    Fin 2 → exTypes 0 → Ed → Wg → ℝ :=
  fun i t m r => if (i : ℕ) = 0 then D.workerPay (ofT t) (ev m) (wv r)
    else D.empPay (ofT t) (wv r)

theorem gridU_zero (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) (t : exTypes 0) (m : Ed)
    (r : Wg) : gridU D ev wv 0 t m r = D.workerPay (ofT t) (ev m) (wv r) := rfl

theorem gridU_one (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) (t : exTypes 0) (m : Ed)
    (r : Wg) : gridU D ev wv 1 t m r = D.empPay (ofT t) (wv r) := rfl

/-- **Example 237.2** on a grid (O&R, pp. 237-238): the signaling game (claim 12.3.p) in which
the worker chooses an education level in `Ed` (value `ev m`) and the employer a wage in `Wg`
(value `wv r`). -/
noncomputable def gridGame (D : SpenceGame) (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ) :
    BEGOA (sigForm Ed Wg).toSimultaneous exTypes :=
  sigBEGOA Ed Wg (spPrior D) (spPrior_pos hD) (spPrior_sum hD) (gridU D ev wv)

theorem gridGame_prior (D : SpenceGame) (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ) :
    (gridGame D hD ev wv).prior = spPrior D := rfl

/-- The employer's belief after `m` as a distribution on the worker's types (`µ(m)` on `θᴴ`). -/
def gridBel (μ : Ed → ℝ) : Ed → exTypes 0 → ℝ :=
  fun m t => if (t : ℕ) = 1 then μ m else 1 - μ m

theorem gridBel_tl (μ : Ed → ℝ) (m : Ed) : gridBel μ m tl = 1 - μ m := rfl

theorem gridBel_tr (μ : Ed → ℝ) (m : Ed) : gridBel μ m tr = μ m := rfl

variable [DecidableEq Ed] (D : SpenceGame) (ev : Ed → ℝ) (wv : Wg → ℝ) (eS : Bool → Ed)
  (wS : Ed → Wg) (μ : Ed → ℝ) in
/-- **Example 237.2** with **Definition 232.1** (O&R, pp. 232-233, 237-238) on a grid: the
conditions of `IsSpencePBE` with educations in `Ed` and wages in `Wg`. -/
structure SpenceGame.IsGridPBE : Prop where
  belief : ∀ m, 0 ≤ μ m ∧ μ m ≤ 1
  sender : ∀ b m, D.workerPay b (ev m) (wv (wS m)) ≤ D.workerPay b (ev (eS b)) (wv (wS (eS b)))
  receiver : ∀ m r, D.expPay (μ m) (wv r) ≤ D.expPay (μ m) (wv (wS m))
  bayes : ∀ m, (∃ b, eS b = m) →
    μ m * ((if eS false = m then D.pL else 0) + (if eS true = m then D.pH else 0)) =
      if eS true = m then D.pH else 0

theorem expPay_gridBel (D : SpenceGame) (μ : Ed → ℝ) (m : Ed) (w : ℝ) :
    ∑ t, gridBel μ m t * D.empPay (ofT t) w = D.expPay (μ m) w := by
  rw [sum_ex0, gridBel_tl, gridBel_tr, ofT_tl, ofT_tr]
  unfold expPay
  ring

variable [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg]

/-- **Definition 232.1 on the grid** (O&R, pp. 232-233). For pure strategies (the education
`eS(θ)` of each type, the wage `wS(m)` after each education) with the beliefs `µ(m)` after each
education, the conditions `IsGridPBE` are exactly O&R's perfect Bayesian equilibrium (`IsPBE`)
of the discretised Spence game. -/
theorem grid_isPBE_iff {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    (eS : Bool → Ed) (wS : Ed → Wg) (μ : Ed → ℝ) :
    IsPBE (gridGame D hD ev wv) sigForm_finite (sigPure (fun t => eS (ofT t)) wS)
        (sigBel (spPrior D) (gridBel μ)) ↔ D.IsGridPBE ev wv eS wS μ := by
  refine (sig_isPBE_iff (spPrior D) (spPrior_pos hD) (spPrior_sum hD) (gridU D ev wv)
    (fun t => eS (ofT t)) wS (gridBel μ)).trans ?_
  unfold MWG.AdverseSelection.SignalingGame.IsPBE
  constructor
  · rintro ⟨hs, hb, hr⟩
    refine ⟨fun m => ?_, fun b m => ?_, fun m r => ?_, fun m ⟨b, hbm⟩ => ?_⟩
    · obtain ⟨h0, -, -⟩ := (hr m).1
      have h1 := h0 tl
      have h2 := h0 tr
      rw [gridBel_tl] at h1
      rw [gridBel_tr] at h2
      exact ⟨h2, by linarith⟩
    · have h1 := hs (toT b) m
      simp only [toMWG13, gridU_zero, ofT_toT] at h1
      exact h1
    · have h1 := (hr m).2 () r
      simp only [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13, gridU_one,
        update_self] at h1
      rw [expPay_gridBel, expPay_gridBel] at h1
      exact h1
    · have h1 := hb m tr ⟨toT b, by simp only [ofT_toT]; exact hbm⟩
      rw [Finset.sum_filter, sum_ex0] at h1
      by_cases hF : eS false = m <;> by_cases hT : eS true = m <;>
        simp only [hF, hT, ofT_tl, ofT_tr, gridBel_tr, spPrior_tl, spPrior_tr, ↓reduceIte]
          at h1 ⊢ <;> linarith
  · rintro ⟨hμ, hs, hr, hb⟩
    refine ⟨fun t m => ?_, fun a t ⟨t', ht'⟩ => ?_, fun m => ⟨⟨fun t => ?_, ?_,
      fun _ _ => Set.mem_univ _⟩, fun j r => ?_⟩⟩
    · simp only [toMWG13, gridU_zero]
      exact hs (ofT t) m
    · have hB := hb a ⟨ofT t', ht'⟩
      rw [Finset.sum_filter, sum_ex0]
      rcases ex0_cases t with rfl | rfl <;>
        by_cases hF : eS false = a <;> by_cases hT : eS true = a <;>
        simp only [hF, hT, ofT_tl, ofT_tr, gridBel_tl, gridBel_tr, spPrior_tl, spPrior_tr,
          ↓reduceIte] at hB ⊢ <;> linarith [hD.sum]
    · rcases ex0_cases t with rfl | rfl
      · rw [gridBel_tl]
        linarith [(hμ m).2]
      · rw [gridBel_tr]
        exact (hμ m).1
    · rw [sum_ex0, gridBel_tl, gridBel_tr]
      ring
    · cases j
      simp only [MWG.AdverseSelection.SignalingGame.responseGame, toMWG13, gridU_one,
        update_self]
      rw [expPay_gridBel, expPay_gridBel]
      exact hr m r

omit [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Wg] in
/-- **Example 237.2 on a grid**: a PBE of the continuum game (`IsSpencePBE`) restricts to a PBE of
every grid whose education values (`ev`, injective, nonnegative) contain the two educations
chosen and whose wages contain the wage paid after every education of the grid. -/
theorem isGridPBE_of_isSpencePBE {D : SpenceGame} {eS : Bool → ℝ} {wS : ℝ → ℝ} {μ : ℝ → ℝ}
    (h : D.IsSpencePBE eS wS μ) {ev : Ed → ℝ} (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m)
    (hinj : Injective ev) (eG : Bool → Ed) (heG : ∀ b, ev (eG b) = eS b) (wG : Ed → Wg)
    (hwG : ∀ m, wv (wG m) = wS (ev m)) : D.IsGridPBE ev wv eG wG fun m => μ (ev m) := by
  refine ⟨fun m => h.belief (ev m), fun b m => ?_, fun m r => ?_, fun m ⟨b, hb⟩ => ?_⟩
  · rw [hwG, hwG, heG]
    exact h.sender b (ev m) (hev m)
  · rw [hwG]
    exact h.receiver (ev m) (hev m) (wv r)
  · have hiff : ∀ b', eG b' = m ↔ eS b' = ev m := fun b' => by
      rw [← heG b']
      exact hinj.eq_iff.symm
    have h1 := h.bayes (ev m) ⟨b, by rw [← heG b, hb]⟩
    by_cases hF : eG false = m <;> by_cases hT : eG true = m
    · have hF' := (hiff false).mp hF
      have hT' := (hiff true).mp hT
      simp only [hF, hT, hF', hT', ↓reduceIte] at h1 ⊢
      exact h1
    · have hF' := (hiff false).mp hF
      have hT' : ¬ eS true = ev m := fun e => hT ((hiff true).mpr e)
      simp only [hF, hT, hF', hT', ↓reduceIte] at h1 ⊢
      exact h1
    · have hF' : ¬ eS false = ev m := fun e => hF ((hiff false).mpr e)
      have hT' := (hiff true).mp hT
      simp only [hF, hT, hF', hT', ↓reduceIte] at h1 ⊢
      exact h1
    · exact absurd hb (by cases b <;> assumption)

/-! ### Trembles -/

/-- The tremble weight: `ε²` for type `θᴴ` of the worker, `ε` for type `θᴸ` and the employer. -/
noncomputable def trW (ε : ℝ) (j : Fin 2) (t : exTypes j) : ℝ :=
  if (t : ℕ) = 1 then ε ^ 2 else ε

theorem trW_tl (ε : ℝ) : trW ε 0 tl = ε := rfl

theorem trW_tr (ε : ℝ) : trW ε 0 tr = ε ^ 2 := rfl

theorem trW_pos {ε : ℝ} (hε : 0 < ε) (j : Fin 2) (t : exTypes j) : 0 < trW ε j t := by
  by_cases ht : (t : ℕ) = 1
  · simp only [trW, ht, ↓reduceIte]
    positivity
  · simp only [trW, ht, ↓reduceIte]
    exact hε

theorem trW_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (j : Fin 2) (t : exTypes j) :
    trW ε j t ≤ 1 := by
  by_cases ht : (t : ℕ) = 1
  · simp only [trW, ht, ↓reduceIte]
    nlinarith
  · simp only [trW, ht, ↓reduceIte]
    exact hε1

theorem trW_tendsto (j : Fin 2) (t : exTypes j) :
    Tendsto (fun n => trW (barEps n) j t) atTop (𝓝 0) := by
  by_cases hc : (t : ℕ) = 1
  · simp only [trW, hc, ↓reduceIte]
    simpa using barEps_tendsto.pow 2
  · simp only [trW, hc, ↓reduceIte]
    exact barEps_tendsto

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The uniform distribution over the worker's educations (`j = 0`) or the employer's wages. -/
noncomputable def trU (j : Fin 2) (x : Ed ⊕ Wg) : ℝ :=
  if (j : ℕ) = 0 then Sum.elim (fun _ => 1 / (Fintype.card Ed : ℝ)) (fun _ => 0) x
  else Sum.elim (fun _ => 0) (fun _ => 1 / (Fintype.card Wg : ℝ)) x

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_zero_inl (m : Ed) :
    trU (Wg := Wg) 0 (Sum.inl m) = 1 / (Fintype.card Ed : ℝ) := rfl

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_zero_inr (r : Wg) : trU (Ed := Ed) 0 (Sum.inr r) = 0 := rfl

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_one_inl (m : Ed) : trU (Wg := Wg) 1 (Sum.inl m) = 0 := rfl

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem trU_one_inr (r : Wg) :
    trU (Ed := Ed) 1 (Sum.inr r) = 1 / (Fintype.card Wg : ℝ) := rfl

/-- A mixture `(1 − d)s + dg` of behavioral strategies is a behavioral strategy. -/
theorem isBehav_mix {N X : Type*} {B : N → Type*} [∀ j, Fintype (B j)]
    {F : SimultaneousGameForm N X B} {i : N} {s g : List X → B i → ℝ}
    (hs : IsBehavStrategy F i s) (hg : IsBehavStrategy F i g) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : IsBehavStrategy F i (fun h b => (1 - d) * s h b + d * g h b) := by
  intro h hn hi
  dsimp only
  obtain ⟨s0, s1, s2⟩ := hs h hn hi
  obtain ⟨g0, g1, g2⟩ := hg h hn hi
  refine ⟨fun b => add_nonneg (mul_nonneg (by linarith) (s0 b)) (mul_nonneg hd0 (g0 b)),
    fun b hb => by rw [s1 b hb, g1 b hb]; ring, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s2, g2]
  ring

omit [DecidableEq Ed] [DecidableEq Wg] in
/-- The uniform trembles are behavioral strategies. -/
theorem trU_behav (j : Fin 2) :
    IsBehavStrategy (sigForm Ed Wg).toSimultaneous j (fun _ x => trU j x) := by
  intro h hn hj
  dsimp only
  rw [mem_players_toSimultaneous] at hj
  have hE : (Fintype.card Ed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW : (Fintype.card Wg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
  · rw [sigForm_player_nil] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rcases x with m | r
      · rw [trU_zero_inl]
        positivity
      · exact le_of_eq (trU_zero_inr r).symm
    · rcases x with m | r
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inl ⟨rfl, m, rfl⟩))) hx
      · exact trU_zero_inr r
    · rw [Fintype.sum_sum_type]
      simp only [trU_zero_inl, trU_zero_inr, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hE
  · rw [sigForm_player_cons] at hj
    subst hj
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · rcases x with m' | r
      · exact le_of_eq (trU_one_inl m').symm
      · rw [trU_one_inr]
        positivity
    · rcases x with m' | r
      · exact trU_one_inl m'
      · exact absurd ((mem_actionSetOf_toSimultaneous _).mpr
          (sigForm_append_mem.mpr (Or.inr ⟨m, r, rfl, rfl⟩))) hx
    · rw [Fintype.sum_sum_type]
      simp only [trU_one_inl, trU_one_inr, Finset.sum_const_zero, zero_add,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hW

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The trembles `σⁿ = (1 − δₙ)σ + δₙ·uniform` with `δₙ = εₙ²` for type `θᴴ` and `εₙ`
otherwise (`εₙ = barEps n`). -/
noncomputable def gridTr (σ : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ) (n : ℕ) :
    (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ :=
  fun j t h x => (1 - trW (barEps n) j t) * σ j t h x + trW (barEps n) j t * trU j x

theorem gridTr_behav (aS : exTypes 0 → Ed) (wS : Ed → Wg) (n : ℕ) (j : Fin 2)
    (t : exTypes j) :
    IsBehavStrategy (sigForm Ed Wg).toSimultaneous j (gridTr (sigPure aS wS) n j t) := by
  exact isBehav_mix (sigPure_behav aS wS j t) (trU_behav j) (trW_pos (barEps_pos n) j t).le
    (trW_le_one (barEps_pos n) (by linarith [barEps_le n]) j t)

theorem gridTr_pos (aS : exTypes 0 → Ed) (wS : Ed → Wg) (n : ℕ) (j : Fin 2) (t : exTypes j)
    (h : List (Ed ⊕ Wg)) (x : Ed ⊕ Wg) (hn : (sigForm Ed Wg).IsNonterminal h)
    (hp : (sigForm Ed Wg).player h = j) (hx : h ++ [x] ∈ (sigForm Ed Wg).H) :
    0 < gridTr (sigPure aS wS) n j t h x := by
  have hσ := sigPure_behav aS wS j t h hn ((mem_players_toSimultaneous _).mpr hp.symm)
  have hE : (0 : ℝ) < Fintype.card Ed := Nat.cast_pos.mpr Fintype.card_pos
  have hW : (0 : ℝ) < Fintype.card Wg := Nat.cast_pos.mpr Fintype.card_pos
  have hU : 0 < trU j x := by
    rcases sigForm_append_mem.mp hx with ⟨rfl, m, rfl⟩ | ⟨m, r, rfl, rfl⟩
    · rw [sigForm_player_nil] at hp
      subst hp
      rw [trU_zero_inl]
      positivity
    · rw [sigForm_player_cons] at hp
      subst hp
      rw [trU_one_inr]
      positivity
  have hw := trW_pos (barEps_pos n) j t
  have hw1 := trW_le_one (barEps_pos n) (by linarith [barEps_le n]) j t
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hσ.1 x)) (mul_pos hw hU)

omit [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
theorem gridTr_conv (σ : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ)
    (j : Fin 2) (t : exTypes j) (h : List (Ed ⊕ Wg)) (x : Ed ⊕ Wg) :
    Tendsto (fun n => gridTr σ n j t h x) atTop (𝓝 (σ j t h x)) := by
  have hd := trW_tendsto j t
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hd).mul
    (tendsto_const_nhds (x := σ j t h x))).add
    (hd.mul (tendsto_const_nhds (x := trU j x)))
  rw [sub_zero, one_mul, zero_mul, add_zero] at this
  exact this

omit [Nonempty Ed] [Nonempty Wg] in
/-- The trembled probability of the message `m` for type `t`. -/
theorem gridTr_msg (aS : exTypes 0 → Ed) (wS : Ed → Wg) (n : ℕ) (t : exTypes 0) (m : Ed) :
    gridTr (sigPure aS wS) n 0 t [] (Sum.inl m) =
      (1 - trW (barEps n) 0 t) * (if aS t = m then 1 else 0) +
        trW (barEps n) 0 t * (1 / (Fintype.card Ed : ℝ)) := by
  unfold gridTr
  rw [sigPure_zero, trU_zero_inl]
  by_cases hm : aS t = m
  · simp only [hm, ↓reduceIte]
  · have : ¬ (Sum.inl m : Ed ⊕ Wg) = Sum.inl (aS t) := fun e => hm (Sum.inl_injective e).symm
    simp only [hm, this, ↓reduceIte]

omit [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The likelihood of the history `(m)` for type `t` of the worker. -/
theorem grid_like (σ' : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ)
    (t : exTypes 0) (m : Ed) :
    typeLikelihood (sigForm Ed Wg).toSimultaneous σ' 0 t [Sum.inl m] = σ' 0 t [] (Sum.inl m) := by
  have hp : (0 : Fin 2) ∈ (sigForm Ed Wg).toSimultaneous.players [] :=
    (mem_players_toSimultaneous _).mpr rfl
  have h1 := typeLikelihood_append (sigForm Ed Wg).toSimultaneous σ' 0 t [] (Sum.inl m)
  rw [List.nil_append] at h1
  have h0 : typeLikelihood (sigForm Ed Wg).toSimultaneous σ' 0 t [] = 1 := by
    simp only [typeLikelihood, likeFrom]
  rw [h1, h0, one_mul]
  exact ite_eq_left_of_eq_true _ _ (eq_true hp)

omit [Fintype Ed] [Fintype Wg] [Nonempty Ed] [Nonempty Wg] [DecidableEq Ed] [DecidableEq Wg] in
/-- The posterior about the worker after `(m)`: `pₜLₜ / (pᴸL_L + pᴴL_H)`. -/
theorem grid_post {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    (σ' : (j : Fin 2) → exTypes j → List (Ed ⊕ Wg) → Ed ⊕ Wg → ℝ) (m : Ed) (t : exTypes 0) :
    typePosterior (gridGame D hD ev wv) σ' 0 [Sum.inl m] t =
      spPrior D 0 t * σ' 0 t [] (Sum.inl m) /
        (D.pL * σ' 0 tl [] (Sum.inl m) + D.pH * σ' 0 tr [] (Sum.inl m)) := by
  have hmem : [Sum.inl m] ∈ (sigForm Ed Wg).H := Or.inr (Or.inl ⟨m, rfl⟩)
  rw [typePosterior_of_mem _ _ hmem, sum_ex0]
  simp only [typeWeight, grid_like, gridGame_prior, spPrior_tl, spPrior_tr]

/-- A sequence `(1 − dₙ)I + dₙc` with `dₙ → 0` tends to `I`. -/
theorem trem_tendsto {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (I c : ℝ) :
    Tendsto (fun n => (1 - d n) * I + d n * c) atTop (𝓝 I) := by
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hd).mul (tendsto_const_nhds (x := I))).add
    (hd.mul (tendsto_const_nhds (x := c)))
  rw [sub_zero, one_mul, zero_mul, add_zero] at this
  exact this

/-- Limits of posteriors `q aₙ / (q aₙ + r bₙ)`. -/
theorem post_lim_L {a b : ℕ → ℝ} {A B q r v : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hne : q * A + r * B ≠ 0) (hv : q * A / (q * A + r * B) = v) :
    Tendsto (fun n => q * a n / (q * a n + r * b n)) atTop (𝓝 v) :=
  hv ▸ (tendsto_const_nhds.mul ha).div ((tendsto_const_nhds.mul ha).add
    (tendsto_const_nhds.mul hb)) hne

/-- Limits of posteriors `r bₙ / (q aₙ + r bₙ)`. -/
theorem post_lim_H {a b : ℕ → ℝ} {A B q r v : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hne : q * A + r * B ≠ 0) (hv : r * B / (q * A + r * B) = v) :
    Tendsto (fun n => r * b n / (q * a n + r * b n)) atTop (𝓝 v) :=
  hv ▸ (tendsto_const_nhds.mul hb).div ((tendsto_const_nhds.mul ha).add
    (tendsto_const_nhds.mul hb)) hne

/-- The posteriors of the trembles converge to the equilibrium beliefs, when every education
chosen by no type is believed to come from type `θᴸ`. -/
theorem grid_post_tendsto {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    {eS : Bool → Ed} {wS : Ed → Wg} {μ : Ed → ℝ} (hP : D.IsGridPBE ev wv eS wS μ)
    (hoff : ∀ m, (∀ b, eS b ≠ m) → μ m = 0) :
    ∀ (j : Fin 2) (h : List (Ed ⊕ Wg)) (t : exTypes j), (sigForm Ed Wg).IsNonterminal h →
      Tendsto (fun n => typePosterior (gridGame D hD ev wv)
        (gridTr (sigPure (fun t => eS (ofT t)) wS) n) j h t) atTop
        (𝓝 (sigBel (spPrior D) (gridBel μ) j h t)) := by
  have hpL := hD.pL_pos
  have hpH := hD.pH_pos
  have hs := hD.sum
  intro j h t hn
  rcases fin_two_cases j with rfl | rfl
  · rcases sigForm_isNonterminal_iff.mp hn with rfl | ⟨m, rfl⟩
    · simp only [typePosterior_nil, sigBel_zero_nil]
      exact tendsto_const_nhds
    · rw [sigBel_zero_msg]
      have hε := barEps_tendsto
      have hε2 : Tendsto (fun n => barEps n ^ 2) atTop (𝓝 0) := by
        simpa using barEps_tendsto.pow 2
      simp only [grid_post, gridTr_msg, trW_tl, trW_tr, ofT_tl, ofT_tr]
      set c : ℝ := 1 / (Fintype.card Ed : ℝ) with hc
      have hc0 : 0 < c := by
        rw [hc]
        exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      by_cases hL : eS false = m <;> by_cases hH : eS true = m
      · have hb := hP.bayes m ⟨true, hH⟩
        simp only [hL, hH, ↓reduceIte, hs, mul_one] at hb
        have hne : D.pL * 1 + D.pH * 1 ≠ 0 := by
          rw [mul_one, mul_one, hs]
          exact one_ne_zero
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte]
          exact post_lim_L (trem_tendsto hε 1 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tl, hb, mul_one, mul_one, hs, div_one]; linarith)
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte]
          exact post_lim_H (trem_tendsto hε 1 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tr, hb, mul_one, mul_one, hs, div_one])
      · have hb := hP.bayes m ⟨false, hL⟩
        simp only [hL, hH, ↓reduceIte, add_zero] at hb
        have hμ : μ m = 0 := by
          rcases mul_eq_zero.mp hb with h0 | h0
          · exact h0
          · linarith
        have hne : D.pL * 1 + D.pH * 0 ≠ 0 := by
          rw [mul_one, mul_zero, add_zero]
          exact hpL.ne'
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte]
          exact post_lim_L (trem_tendsto hε 1 c) (trem_tendsto hε2 0 c) hne
            (by rw [gridBel_tl, hμ, mul_one, mul_zero, add_zero, div_self hpL.ne', sub_zero])
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte]
          exact post_lim_H (trem_tendsto hε 1 c) (trem_tendsto hε2 0 c) hne
            (by rw [gridBel_tr, hμ, mul_zero, zero_div])
      · have hb := hP.bayes m ⟨true, hH⟩
        simp only [hL, hH, ↓reduceIte, zero_add] at hb
        have hμ : μ m = 1 := by
          have h2 : (μ m - 1) * D.pH = 0 := by linarith
          rcases mul_eq_zero.mp h2 with h3 | h3
          · linarith
          · linarith
        have hne : D.pL * 0 + D.pH * 1 ≠ 0 := by
          rw [mul_one, mul_zero, zero_add]
          exact hpH.ne'
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte]
          exact post_lim_L (trem_tendsto hε 0 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tl, hμ, mul_zero, zero_div, sub_self])
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte]
          exact post_lim_H (trem_tendsto hε 0 c) (trem_tendsto hε2 1 c) hne
            (by rw [gridBel_tr, hμ, mul_one, mul_zero, zero_add, div_self hpH.ne'])
      · have hμ : μ m = 0 := hoff m fun b => by cases b <;> assumption
        have hε0 := barEps_pos
        have hne : D.pL * 1 + D.pH * 0 ≠ 0 := by
          rw [mul_one, mul_zero, add_zero]
          exact hpL.ne'
        have h1 : ∀ n, D.pL * 1 + D.pH * barEps n ≠ 0 := fun n =>
          (show (0 : ℝ) < D.pL * 1 + D.pH * barEps n by nlinarith [hε0 n]).ne'
        have h2 : ∀ n, D.pL * (barEps n * c) + D.pH * (barEps n ^ 2 * c) ≠ 0 := fun n =>
          (show (0 : ℝ) < D.pL * (barEps n * c) + D.pH * (barEps n ^ 2 * c) by
            nlinarith [mul_pos (hε0 n) hc0, mul_pos (pow_pos (hε0 n) 2) hc0]).ne'
        rcases ex0_cases t with rfl | rfl
        · simp only [trW_tl, ofT_tl, spPrior_tl, hL, hH, ↓reduceIte, mul_zero, zero_add]
          refine Tendsto.congr (fun n => ?_)
            (post_lim_L (a := fun _ => 1) (b := barEps) tendsto_const_nhds hε hne
              (show D.pL * 1 / (D.pL * 1 + D.pH * 0) = gridBel μ m tl by
                rw [gridBel_tl, hμ, mul_one, mul_zero, add_zero, div_self hpL.ne', sub_zero]))
          rw [div_eq_div_iff (h1 n) (h2 n)]
          ring
        · simp only [trW_tr, ofT_tr, spPrior_tr, hL, hH, ↓reduceIte, mul_zero, zero_add]
          refine Tendsto.congr (fun n => ?_)
            (post_lim_H (a := fun _ => 1) (b := barEps) tendsto_const_nhds hε hne
              (show D.pH * 0 / (D.pL * 1 + D.pH * 0) = gridBel μ m tr by
                rw [gridBel_tr, hμ, mul_zero, zero_div]))
          rw [div_eq_div_iff (h1 n) (h2 n)]
          ring
  · have hh : h ∈ (sigForm Ed Wg).H := hn.1
    have hone : ∀ n, typePosterior (gridGame D hD ev wv)
        (gridTr (sigPure (fun t => eS (ofT t)) wS) n) 1 h t = 1 := by
      intro n
      have hL : ∀ t', 0 < typeLikelihood (sigForm Ed Wg).toSimultaneous
          (gridTr (sigPure (fun t => eS (ofT t)) wS) n) 1 t' h :=
        fun t' => typeLikelihood_pos _ 1 t'
          (fun h' x hn' hp hx => gridTr_pos _ wS n 1 t' h' x hn' hp hx) h hh
      have hs1 := sum_typePosterior (gridGame D hD ev wv) _ hh
        (sum_typeWeight_pos (gridGame D hD ev wv) _ hL)
      rw [sum_ex1, ← ex1_eq t] at hs1
      exact hs1
    simp only [hone, sigBel_one, spPrior_one]
    exact tendsto_const_nhds

/-- **A pure PBE of the discretised Spence game is a sequential equilibrium** (Definition 225.1
of the associated game) when every education chosen by no type is believed to come from type
`θᴸ` (as in all the equilibria described in Example 237.2). -/
theorem grid_isSE {D : SpenceGame} (hD : D.Valid) (ev : Ed → ℝ) (wv : Wg → ℝ)
    {eS : Bool → Ed} {wS : Ed → Wg} {μ : Ed → ℝ} (hP : D.IsGridPBE ev wv eS wS μ)
    (hoff : ∀ m, (∀ b, eS b ≠ m) → μ m = 0) :
    IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
      (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
      (assocPayoff (gridGame D hD ev wv))
      (assocProfile (gridGame D hD ev wv) (sigPure (fun t => eS (ofT t)) wS))
      (prodBelief (gridGame D hD ev wv) (sigBel (spPrior D) (gridBel μ))) :=
  isSeqEquilibrium_of_isPBE (gridGame D hD ev wv) sigForm_finite
    ((grid_isPBE_iff hD ev wv eS wS μ).mpr hP) (gridTr (sigPure (fun t => eS (ofT t)) wS))
    (fun n j t => gridTr_behav _ wS n j t)
    (fun n j t h x hn hp hx => gridTr_pos _ wS n j t h x hn hp hx)
    (gridTr_conv _) (grid_post_tendsto hD ev wv hP hoff)

/-! ### Exercise 238.1 -/

/-- **Exercise 238.1** (O&R, p. 238), corrected (sequential equilibrium is defined only for
finite games). Let `(eS, wS, µ)` be a PBE of the Spence game in which every education chosen by
no type is attributed to type `θᴸ` (as in all the equilibria of Example 237.2). On every finite
grid of educations (`ev` injective, nonnegative) containing the two educations chosen (`eG`)
and of wages containing the wages paid (`wG`), the restricted profile is a PBE (Definition
232.1) and its assessment is a sequential equilibrium (Definition 225.1) of the associated
extensive game. -/
theorem exercise_238_1 {D : SpenceGame} (hD : D.Valid) {eS : Bool → ℝ} {wS : ℝ → ℝ}
    {μ : ℝ → ℝ} (h : D.IsSpencePBE eS wS μ) (hoff : ∀ e, (∀ b, eS b ≠ e) → μ e = 0)
    {ev : Ed → ℝ} (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m) (hinj : Injective ev) (eG : Bool → Ed)
    (heG : ∀ b, ev (eG b) = eS b) (wG : Ed → Wg) (hwG : ∀ m, wv (wG m) = wS (ev m)) :
    IsPBE (gridGame D hD ev wv) sigForm_finite (sigPure (fun t => eG (ofT t)) wG)
        (sigBel (spPrior D) (gridBel fun m => μ (ev m))) ∧
      IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
        (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
        (assocPayoff (gridGame D hD ev wv))
        (assocProfile (gridGame D hD ev wv) (sigPure (fun t => eG (ofT t)) wG))
        (prodBelief (gridGame D hD ev wv) (sigBel (spPrior D) (gridBel fun m => μ (ev m)))) := by
  have hP := isGridPBE_of_isSpencePBE h wv hev hinj eG heG wG hwG
  have hoff' : ∀ m, (∀ b, eG b ≠ m) → μ (ev m) = 0 := fun m hm =>
    hoff (ev m) fun b e => hm b (hinj (by rw [heG b, e]))
  exact ⟨(grid_isPBE_iff hD ev wv eG wG _).mpr hP, grid_isSE hD ev wv hP hoff'⟩

/-- **Exercise 238.1** (O&R, p. 238), the pooling equilibria: for `0 ≤ e* ≤ θᴸpᴴ(θᴴ − θᴸ)`, on
every finite grid containing `e*` (education `mS`) and the wages `θᴸ` (`wL`) and `w*` (`wW`), the
pooling profile of Example 237.2 (wage `w*` after `e*`, `θᴸ` otherwise) is a sequential
equilibrium of the associated game. -/
theorem exercise_238_1_pooling {D : SpenceGame} (hD : D.Valid) {e : ℝ} (he : 0 ≤ e)
    (hb : e ≤ D.θL * D.pH * (D.θH - D.θL)) {ev : Ed → ℝ} (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m)
    (hinj : Injective ev) (mS : Ed) (hmS : ev mS = e) (wL wW : Wg) (hwL : wv wL = D.θL)
    (hwW : wv wW = D.wStar) :
    IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
      (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
      (assocPayoff (gridGame D hD ev wv))
      (assocProfile (gridGame D hD ev wv)
        (sigPure (fun _ => mS) fun m => if m = mS then wW else wL))
      (prodBelief (gridGame D hD ev wv)
        (sigBel (spPrior D) (gridBel fun m => if ev m = e then D.pH else 0))) := by
  refine (exercise_238_1 hD (example_237_2_pooling_support hD he hb) (fun x hx => ?_) wv hev
    hinj (fun _ => mS) (fun _ => hmS) (fun m => if m = mS then wW else wL) (fun m => ?_)).2
  · have hne : x ≠ e := fun hxe => hx true hxe.symm
    simp only [hne, ↓reduceIte]
  · by_cases hm : m = mS
    · simp only [hm, hmS, hwW, ↓reduceIte]
    · have hne : ev m ≠ e := fun hme => hm (hinj (by rw [hme, hmS]))
      simp only [hm, hne, hwL, ↓reduceIte]

/-- **Exercise 238.1** (O&R, p. 238), the separating equilibria: for
`θᴸ(θᴴ − θᴸ) ≤ eᴴ ≤ θᴴ(θᴴ − θᴸ)`, on every finite grid containing `0` (education `m0`) and `eᴴ`
(`mH`) and the wages `θᴸ` (`wL`) and `θᴴ` (`wH`), the separating profile of Example 237.2 (wage
`θᴴ` after `eᴴ`, `θᴸ` otherwise) is a sequential equilibrium of the associated game. -/
theorem exercise_238_1_separating {D : SpenceGame} (hD : D.Valid) {eH : ℝ}
    (h1 : D.θL * (D.θH - D.θL) ≤ eH) (h2 : eH ≤ D.θH * (D.θH - D.θL)) {ev : Ed → ℝ}
    (wv : Wg → ℝ) (hev : ∀ m, 0 ≤ ev m) (hinj : Injective ev) (m0 mH : Ed) (hm0 : ev m0 = 0)
    (hmH : ev mH = eH) (wL wH : Wg) (hwL : wv wL = D.θL) (hwH : wv wH = D.θH) :
    IsSeqEquilibrium (assocForm (gridGame D hD ev wv))
      (assoc_finite (gridGame D hD ev wv) sigForm_finite) (assoc_h0 (gridGame D hD ev wv))
      (assocPayoff (gridGame D hD ev wv))
      (assocProfile (gridGame D hD ev wv)
        (sigPure (fun t => if ofT t then mH else m0) fun m => if m = mH then wH else wL))
      (prodBelief (gridGame D hD ev wv)
        (sigBel (spPrior D) (gridBel fun m => if ev m = eH then 1 else 0))) := by
  refine (exercise_238_1 hD (example_237_2_separating_support hD h1 h2) (fun x hx => ?_) wv hev
    hinj (fun b => if b then mH else m0) (fun b => ?_) (fun m => if m = mH then wH else wL)
    (fun m => ?_)).2
  · have hne : x ≠ eH := fun hxe => hx true (by simp only [↓reduceIte]; exact hxe.symm)
    simp only [hne, ↓reduceIte]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hm0]
    · simp only [↓reduceIte, hmH]
  · by_cases hm : m = mH
    · simp only [hm, hmH, hwH, ↓reduceIte]
    · have hne : ev m ≠ eH := fun hme => hm (hinj (by rw [hme, hmH]))
      simp only [hm, hne, hwL, ↓reduceIte]

/-- The grid of `exercise_238_1_ex`: educations `{0, 1}` (`false`, `true`) and wages `{1, 2}`
in the game `SpenceGame.ex`. -/
noncomputable def exGrid : BEGOA (sigForm Bool Bool).toSimultaneous exTypes :=
  gridGame ex ex_valid (fun b : Bool => if b then 1 else 0) (fun b : Bool => if b then 2 else 1)

/-- The least-cost separating profile on `exGrid`: type `θᴸ` chooses education `0`, type `θᴴ`
education `1`; the wage is `2` after `1` and `1` after `0`. -/
def exGridσ : (j : Fin 2) → exTypes j → List (Bool ⊕ Bool) → Bool ⊕ Bool → ℝ :=
  sigPure (fun t => if ofT t then true else false) fun m => if m = true then true else false

/-- The beliefs on `exGrid`: type `θᴴ` after education `1`, type `θᴸ` after `0`. -/
noncomputable def exGridμ : (j : Fin 2) → List (Bool ⊕ Bool) → exTypes j → ℝ :=
  sigBel (spPrior ex) (gridBel fun m => if (if m then (1 : ℝ) else 0) = 1 then 1 else 0)

/-- **Exercise 238.1** (O&R, p. 238), an instance: in `SpenceGame.ex` (`θᴸ = 1`, `θᴴ = 2`,
`pᴸ = pᴴ = 1/2`), on the grid of educations `{0, 1}` and wages `{1, 2}`, the least-cost
separating equilibrium (`eᴴ = 1`) is a sequential equilibrium of the associated game. -/
theorem exercise_238_1_ex :
    IsSeqEquilibrium (assocForm exGrid) (assoc_finite exGrid sigForm_finite) (assoc_h0 exGrid)
      (assocPayoff exGrid) (assocProfile exGrid exGridσ) (prodBelief exGrid exGridμ) :=
  exercise_238_1_separating ex_valid (eH := 1) (by norm_num [ex]) (by norm_num [ex])
    (fun b : Bool => if b then 2 else 1) (fun m => by cases m <;> norm_num)
    (fun a b hab => by cases a <;> cases b <;> first | rfl | norm_num at hab) false true
    (by norm_num) (by norm_num) false true (by norm_num [ex]) (by norm_num [ex])

end OR.PerfectBayesian
