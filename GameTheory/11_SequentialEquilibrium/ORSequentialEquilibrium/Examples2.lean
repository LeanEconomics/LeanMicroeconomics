/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORSequentialEquilibrium.Examples
import ORImperfectInformation.EquivalenceExamples

/-!
# Exercise 226.1 and Example 226.2 (O&R §12.2, pp. 226-227)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, §12.2, pp. 226-227.

* **Exercise 226.1** (`w226`, on the game form `triForm` of `Examples`): `exercise_226_1` gives
  the set of sequential equilibria of Figure 226.1: (i) `β₁ = M`, `β₂ = L`, `μ(M) = 1`;
  (ii) `β₁ = L`, `β₂ = R`, `μ(M) ≤ 1/2`; (iii) `β₁ = L`, `0 < β₂(L) ≤ 3/5`, `μ(M) = 1/2`.
* **Example 226.2**, the top game `Γ₁` (`w227` on `triForm`): `example_226_2_gamma1`
  (`β₁ = L`, `β₂ = L`, `μ(R) = 0` is a sequential equilibrium with payoffs `(3, 3)`) and
  `example_226_2_sequence` (the printed sequence `β₁ᵉ = (1 - ε - ε², ε, ε²)`,
  `β₂ᵉ = (1 - ε, ε)` verifies its consistency).
* **Example 226.2**, the bottom game `Γ₂` (`coalG2Form`): `example_226_2_gamma2` (in every
  sequential equilibrium player 1 plays `R` at her second information set, player 2 believes
  `(C, R)`, plays `R`, player 1 plays `C`; the payoffs are `(5, 1)`) and
  `example_226_2_gamma2_exists` (`((C, R), R)` with `μ(C, R) = 1` is one).
* **Coalescing** (§11.2, project 10's `IsCoalescing`): `example_226_2_coalescing` (`Γ₁`,
  written `coalG1Form` on the actions `Fin 2 ⊕ Fin 2`, is `Γ₂` with player 1's moves coalesced)
  and `example_226_2_iso` (`coalG1Form` is `triForm` with payoffs `w227` up to renaming the
  actions). So sequential equilibrium is not invariant to coalescing of moves.
-/

namespace OR.SequentialEquilibrium

open OR.ImperfectInformation OR.PerfectInformation Function Filter Topology

/-! ### Exercise 226.1 (Figure 226.1) -/

theorem fin3_forall_iff {P : Fin 3 → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ a => by fin_cases a <;> assumption⟩

theorem fin3_forall_ne_two_iff {P : Fin 3 → Prop} : (∀ x, x ≠ 2 → P x) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ x hx => by
    fin_cases x
    · exact h0
    · exact h1
    · exact absurd rfl hx⟩

/-- The payoffs of Figure 226.1: `L` gives `(1, 1)`; `(M, L)` `(3, 1)`, `(M, R)` `(-2, 0)`,
`(R, L)` `(2, 0)`, `(R, R)` `(-1, 1)`. -/
def w226 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 1
  | [1, 0] => fun i => if i = 0 then 3 else 1
  | [1, 1] => fun i => if i = 0 then -2 else 0
  | [2, 0] => fun i => if i = 0 then 2 else 0
  | [2, 1] => fun i => if i = 0 then -1 else 1
  | _ => fun _ => 0

/-- **Exercise 226.1** (O&R, p. 226). The sequential equilibria of the game of Figure 226.1 are
exactly: (i) `β₁ = M`, `β₂ = L`, `μ(M) = 1`; (ii) `β₁ = L`, `β₂ = R`, `μ(M) ≤ 1/2`;
(iii) `β₁ = L`, `0 < β₂(L) ≤ 3/5`, `μ(M) = 1/2`. (With `p = β₂(L)`, player 1's payoffs are
`1`, `5p - 2`, `3p - 1` from `L`, `M`, `R`; player 2's are `μ(M)` and `μ(R)` from `L`, `R`.) -/
theorem exercise_226_1 (β : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ)
    (μ : (j : Fin 2) → triForm.InfoSet j → List (Fin 3) → ℝ) :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w226) β μ ↔
      IsAssessment triForm tri_finite β μ ∧
        ((β 0 triS0 1 = 1 ∧ β 1 triS1 0 = 1 ∧ μ 1 triS1 [1] = 1) ∨
          (β 0 triS0 0 = 1 ∧ β 1 triS1 0 = 0 ∧ μ 1 triS1 [1] ≤ 1 / 2) ∨
          (β 0 triS0 0 = 1 ∧ 0 < β 1 triS1 0 ∧ β 1 triS1 0 ≤ 3 / 5 ∧ μ 1 triS1 [1] = 1 / 2)) := by
  rw [tri_isSeqEquilibrium_iff, tri_payoff0_eq, fin3_forall_iff, fin3_forall_ne_two_iff]
  refine and_congr_right fun hA => ?_
  have hs0 := tri_beh0_sum (hA.1 0)
  have hs1 := tri_beh1_sum (hA.1 1)
  have hl := (hA.1 0 triS0).1 0
  have hm := (hA.1 0 triS0).1 1
  have hr := (hA.1 0 triS0).1 2
  have hp := (hA.1 1 triS1).1 0
  have hq := (hA.1 1 triS1).1 1
  have hμs := tri_beliefs_sum hA.2
  have hμn := tri_beliefs_nonneg hA.2
  clear hA
  simp only [triV1, triV2, w226, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
  generalize β 0 triS0 0 = l at *
  generalize β 0 triS0 1 = m at *
  generalize β 0 triS0 2 = r at *
  generalize β 1 triS1 0 = p at *
  generalize β 1 triS1 1 = q at *
  generalize μ 1 triS1 [1] = α at *
  generalize μ 1 triS1 [2] = ν at *
  obtain rfl : q = 1 - p := by linarith
  obtain rfl : ν = 1 - α := by linarith
  obtain rfl : l = 1 - m - r := by linarith
  obtain ⟨hν, -⟩ := hμn
  constructor
  · rintro ⟨⟨⟨a0, a1, a2⟩, x0, x1⟩, hC⟩
    by_cases hmr : 0 < m + r
    · have hc := hC hmr
      rcases eq_or_lt_of_le hp with hp0 | hp0
      · subst hp0
        exfalso
        nlinarith
      rcases eq_or_lt_of_le (show p ≤ 1 by linarith) with hp1 | hp1
      · subst hp1
        have hm1 : m = 1 := by nlinarith
        have hr0 : r = 0 := by linarith
        subst hm1 hr0
        left
        refine ⟨rfl, rfl, by linarith⟩
      · exfalso
        have e1 : 2 * α - 1 ≤ 0 := by nlinarith
        have e2 : 0 ≤ 2 * α - 1 := by nlinarith
        have hα : α = 1 / 2 := by linarith
        subst hα
        have hrm : r = m := by linarith
        subst hrm
        have hmpos : 0 < r := by linarith
        have a0' : 1 ≤ 1 - 5 * r + 8 * r * p := by linarith
        have a1' : 5 * p - 2 ≤ 1 - 5 * r + 8 * r * p := by linarith
        have a2' : 3 * p - 1 ≤ 1 - 5 * r + 8 * r * p := by linarith
        have t1 := mul_nonneg (show 0 ≤ 1 - 2 * r by linarith) (sub_nonneg.mpr a0')
        have t2 := mul_nonneg hmpos.le (sub_nonneg.mpr a1')
        have t3 := mul_nonneg hmpos.le (sub_nonneg.mpr a2')
        have z2 : r * ((1 - 5 * r + 8 * r * p) - (5 * p - 2)) = 0 := by linarith
        have z3 : r * ((1 - 5 * r + 8 * r * p) - (3 * p - 1)) = 0 := by linarith
        rcases mul_eq_zero.mp z2 with h | h2
        · linarith
        rcases mul_eq_zero.mp z3 with h | h3
        · linarith
        linarith
    · have hm0 : m = 0 := by linarith
      have hr0 : r = 0 := by linarith
      subst hm0 hr0
      have hp35 : p ≤ 3 / 5 := by linarith
      right
      rcases eq_or_lt_of_le hp with hp0 | hp0
      · subst hp0
        left
        exact ⟨by ring, rfl, by nlinarith⟩
      · right
        have e1 : 2 * α - 1 ≤ 0 := by nlinarith
        have e2 : 0 ≤ 2 * α - 1 := by nlinarith
        exact ⟨by ring, hp0, hp35, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨h1, rfl, hα⟩ | ⟨h1, hp0, hp35, rfl⟩)
    · have hr0 : r = 0 := by linarith
      subst hr0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num
    · have hr0 : r = 0 := by linarith
      have hm0 : m = 0 := by linarith
      subst hr0 hm0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num
      linarith
    · have hr0 : r = 0 := by linarith
      have hm0 : m = 0 := by linarith
      subst hr0 hm0
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun _ => ?_⟩ <;> norm_num <;> linarith

/-! ### Example 226.2, the top game `Γ₁` of Figure 227.1 -/

/-- The payoffs of `Γ₁` (Figure 227.1, top): `L` gives `(3, 3)`; `(M, L)` `(0, 1)`, `(M, R)`
`(0, 0)`, `(R, L)` `(1, 0)`, `(R, R)` `(5, 1)`. -/
def w227 : List (Fin 3) → Fin 2 → ℝ
  | [0] => fun _ => 3
  | [1, 0] => fun i => if i = 0 then 0 else 1
  | [2, 0] => fun i => if i = 0 then 1 else 0
  | [2, 1] => fun i => if i = 0 then 5 else 1
  | _ => fun _ => 0

/-- The profile `(L, L)` of `Γ₁`. -/
noncomputable abbrev triLL : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (triDirac 0) (triDirac 0)

/-- **Example 226.2** (O&R, p. 226), the game `Γ₁`. The assessment with `β₁ = L`, `β₂ = L` and
`μ({M, R})(R) = 0` is a sequential equilibrium of `Γ₁`, with payoff profile `(3, 3)`. -/
theorem example_226_2_gamma1 :
    IsSeqEquilibrium triForm tri_finite tri_h0 (triPay w227) triLL (triBel 1) ∧
      triBel 1 1 triS1 [2] = 0 ∧
      triForm.behavPayoff tri_finite tri_h0 (triPay w227) triLL 0 = 3 ∧
      triForm.behavPayoff tri_finite tri_h0 (triPay w227) triLL 1 = 3 := by
  refine ⟨(tri_isSeqEquilibrium_iff w227 _ _).mpr ⟨tri_isAssessment_prof (triDirac_nonneg 0)
      (triDirac_sum 0) (triDirac_nonneg 0) (by simp [triDirac]) (by simp [triDirac])
      zero_le_one le_rfl, ⟨fun a => ?_, fun x hx => ?_⟩, fun h => ?_⟩, ?_, ?_, ?_⟩
  · rw [tri_behavPayoff]
    fin_cases a <;> norm_num [triV1, triProf, triDirac, w227]
  · fin_cases x <;> first | exact absurd rfl hx |
      norm_num [triV2, triProf, triDirac, triBel, w227]
  · norm_num [triProf, triDirac] at h
  · norm_num [triBel]
  · rw [tri_behavPayoff]
    norm_num [triProf, triDirac, w227]
  · rw [tri_behavPayoff]
    norm_num [triProf, triDirac, w227]

/-- The book's consistency sequence for `Γ₁` (p. 226): `β₁ᵉ = (1 - ε - ε², ε, ε²)`,
`β₂ᵉ = (1 - ε, ε)`, with `ε = εₙ`. -/
noncomputable def gam1Seq (n : ℕ) : (j : Fin 2) → triForm.InfoSet j → Fin 3 → ℝ :=
  triProf (fun a => if a = 0 then 1 - seqEps n - seqEps n ^ 2 else if a = 1 then seqEps n
      else seqEps n ^ 2)
    (fun a => if a = 0 then 1 - seqEps n else if a = 1 then seqEps n else 0)

/-- **Example 226.2** (O&R, p. 226), the consistency sequence. The printed sequence verifies the
consistency of the sequential equilibrium of `Γ₁`: each `βᵉ` is completely mixed, `βᵉ → β`,
and the Bayes beliefs converge to `μ` (`μᵉ(M) = 1 / (1 + ε) → 1`). -/
theorem example_226_2_sequence :
    (∀ n, IsCompletelyMixed triForm (gam1Seq n)) ∧ Tendsto gam1Seq atTop (𝓝 triLL) ∧
      ∀ j (S : triForm.InfoSet j), ∀ h ∈ S.1,
        Tendsto (fun n => bayesBeliefs triForm tri_finite tri_h0 (triPay w227) (gam1Seq n) j S h)
          atTop (𝓝 (triBel 1 j S h)) := by
  refine ⟨fun n => ?_, ?_, fun j S h hh => ?_⟩
  · have he0 := seqEps_pos n
    have he1 := seqEps_le_half n
    refine tri_isCompletelyMixed_prof (fun a => ?_) ?_ ?_ ?_ (by simp) ?_
    · fin_cases a
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        nlinarith
      · simpa using he0
      · simpa using pow_pos he0 2
    · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
      ring
    · simp only [Fin.isValue, ↓reduceIte]
      linarith
    · simpa using he0
    · simp
  · refine tri_tendsto_prof (fun a => ?_) (fun a => ?_)
    · fin_cases a
      · have := tendsto_comp_seqEps (g := fun e => 1 - e - e ^ 2) (by fun_prop)
        simpa [triDirac] using this
      · simpa [triDirac] using tendsto_seqEps
      · have := tendsto_comp_seqEps (g := fun e => e ^ 2) (by fun_prop)
        simpa [triDirac] using this
    · fin_cases a
      · have := tendsto_comp_seqEps (g := fun e => 1 - e) (by fun_prop)
        simpa [triDirac] using this
      · simpa [triDirac] using tendsto_seqEps
      · simp [triDirac]
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · obtain rfl := tri_infoSet0 S
      rw [tri_S0_eq, Set.mem_singleton_iff] at hh
      subst hh
      simp only [bayesBeliefs_root triForm tri_finite tri_h0 _ _ triS0 tri_S0_eq]
      simp [triBel]
    · obtain rfl := tri_infoSet1 S
      have hlim : Tendsto (fun n => 1 / (1 + seqEps n)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add tendsto_seqEps)
          (by norm_num : (1 : ℝ) + 0 ≠ 0)
        rw [add_zero, div_one] at this
        exact this
      rcases tri_mem_S1.mp hh with rfl | rfl
      · simp only [tri_bayesM]
        refine (show triBel 1 1 triS1 [1] = 1 by simp [triBel]) ▸ hlim.congr fun n => ?_
        have he := (seqEps_pos n).ne'
        simp only [gam1Seq, triProf, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
        field_simp
      · simp only [tri_bayesR]
        have hlim2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
        rw [sub_self] at hlim2
        refine (show triBel 1 1 triS1 [2] = 0 by simp [triBel]) ▸ hlim2.congr fun n => ?_
        have he := (seqEps_pos n).ne'
        have he' : 1 + seqEps n ≠ 0 := by linarith [seqEps_pos n]
        simp only [gam1Seq, triProf, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
        field_simp
        ring

/-! ### Example 226.2, the bottom game `Γ₂` of Figure 227.1

Player 1 (`0`) chooses `S = 0` (ending the game) or `C = 1`; after `C` she chooses `L = 0` or
`R = 1`; then player 2 (`1`), not knowing her second choice, chooses `L = 0` or `R = 1`. -/

/-- The histories of `Γ₂`. -/
def coalG2Hist : List (List (Fin 2)) :=
  [[], [0], [1], [1, 0], [1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

/-- Player 2 (`1`) moves after `(C, L)` and `(C, R)`, player 1 (`0`) otherwise. -/
def coalG2Player : List (Fin 2) → Fin 2
  | [1, _] => 1
  | _ => 0

/-- The histories and player function of `Γ₂` (no chance moves). -/
noncomputable abbrev coalG2Base : ChanceGameForm (Fin 2) (Fin 2) :=
  ofListNoChance coalG2Hist (by decide) (by decide) coalG2Player

/-- The information sets of `Γ₂`: `{∅}`, `{C}` and `{(C, L), (C, R)}`. -/
def coalG2Info : List (Fin 2) → List (List (Fin 2))
  | [] => [[]]
  | [1] => [[1]]
  | [1, _] => [[1, 0], [1, 1]]
  | _ => []

/-- **Figure 227.1, bottom** (O&R, p. 227): the game form `Γ₂`. -/
noncomputable abbrev coalG2Form : ImperfectGameForm (Fin 2) (Fin 2) :=
  ofLists coalG2Base coalG2Hist (fun h => some (coalG2Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) coalG2Info (by decide)

/-- The payoffs of `Γ₂`: `S` gives `(3, 3)`; `(C, L, L)` `(0, 1)`, `(C, L, R)` `(0, 0)`,
`(C, R, L)` `(1, 0)`, `(C, R, R)` `(5, 1)`. -/
def coalG2W : List (Fin 2) → Fin 2 → ℝ
  | [0] => fun _ => 3
  | [1, 0, 0] => fun i => if i = 0 then 0 else 1
  | [1, 1, 0] => fun i => if i = 0 then 1 else 0
  | [1, 1, 1] => fun i => if i = 0 then 5 else 1
  | _ => fun _ => 0

/-- The payoff functions of `Γ₂`. -/
def coalG2Pay : Fin 2 → coalG2Form.base.form.Terminal → ℝ :=
  fun i z => Sum.elim (fun l => coalG2W l i) (fun _ => 0) z.1

theorem coalG2_mem_H {h : List (Fin 2)} : h ∈ coalG2Form.base.form.H ↔ h ∈ coalG2Hist :=
  ExtensiveGameForm.mem_ofList (hL := by decide)

theorem coalG2_finite : coalG2Form.base.form.H.Finite :=
  (ExtensiveGameForm.isFinite_iff _).mp
    (ExtensiveGameForm.ofList_isFinite coalG2Hist (by decide) (by decide) _)

theorem coalG2_movesAt_iff {i : Fin 2} {h : List (Fin 2)} :
    MovesAt coalG2Form.base i h ↔
      ((h = [] ∨ h = [1]) ∧ i = 0) ∨ ((h = [1, 0] ∨ h = [1, 1]) ∧ i = 1) := by
  rw [movesAt_iff_list (L := coalG2Hist) (P := fun h => some (coalG2Player h))
    (fun _ => Iff.rfl) (fun _ => rfl)]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ha, hp⟩
    revert h
    revert i
    decide
  · rintro (⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩) <;> decide

theorem coalG2_hm0 : MovesAt coalG2Form.base 0 [] :=
  coalG2_movesAt_iff.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)

theorem coalG2_hmC : MovesAt coalG2Form.base 0 [1] :=
  coalG2_movesAt_iff.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)

theorem coalG2_hmL : MovesAt coalG2Form.base 1 [1, 0] :=
  coalG2_movesAt_iff.mpr (Or.inr ⟨Or.inl rfl, rfl⟩)

theorem coalG2_hmR : MovesAt coalG2Form.base 1 [1, 1] :=
  coalG2_movesAt_iff.mpr (Or.inr ⟨Or.inr rfl, rfl⟩)

theorem coalG2_h0 : coalG2Form.base.form.IsNonterminal [] := coalG2_hm0.1

/-- Player 1's first information set `{∅}`. -/
noncomputable abbrev coalG2S0 : coalG2Form.InfoSet 0 := coalG2Form.infoOf coalG2_hm0

/-- Player 1's second information set `{C}`. -/
noncomputable abbrev coalG2S1 : coalG2Form.InfoSet 0 := coalG2Form.infoOf coalG2_hmC

/-- Player 2's information set `{(C, L), (C, R)}`. -/
noncomputable abbrev coalG2T : coalG2Form.InfoSet 1 := coalG2Form.infoOf coalG2_hmL

theorem coalG2_infoOfR : coalG2Form.infoOf coalG2_hmR = coalG2T := Subtype.ext rfl

theorem coalG2_infoSet0 (S : coalG2Form.InfoSet 0) : S = coalG2S0 ∨ S = coalG2S1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coalG2_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨-, h1⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h1 (by decide)

theorem coalG2_infoSet1 (S : coalG2Form.InfoSet 1) : S = coalG2T := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rcases coalG2_movesAt_iff.mp hm with ⟨-, h1⟩ | ⟨rfl | rfl, -⟩
  · exact absurd h1 (by decide)
  · rfl
  · exact Subtype.ext rfl

theorem coalG2_S0_eq : coalG2S0.1 = {[]} := by
  ext h
  change h ∈ coalG2Info [] ↔ _
  simp [coalG2Info]

theorem coalG2_S1_eq : coalG2S1.1 = {[1]} := by
  ext h
  change h ∈ coalG2Info [1] ↔ _
  simp [coalG2Info]

theorem coalG2_S0_ne_S1 : coalG2S0 ≠ coalG2S1 := fun h => by
  have : ([] : List (Fin 2)) ∈ coalG2S1.1 := by
    rw [← h, coalG2_S0_eq]
    rfl
  rw [coalG2_S1_eq] at this
  exact absurd this (by simp)

theorem coalG2_mem_T {h : List (Fin 2)} : h ∈ coalG2T.1 ↔ h = [1, 0] ∨ h = [1, 1] := by
  change h ∈ coalG2Info [1, 0] ↔ _
  simp [coalG2Info]

theorem coalG2_infoFinsetS1 : infoFinset coalG2Form coalG2_finite coalG2S1.1 = {[1]} := by
  ext h
  rw [mem_infoFinset, coalG2_S1_eq]
  simp

theorem coalG2_infoFinsetT : infoFinset coalG2Form coalG2_finite coalG2T.1 = {[1, 0], [1, 1]} := by
  ext h
  rw [mem_infoFinset, coalG2_mem_T]
  simp

theorem coalG2_terminal_iff {z : List (Fin 2)} :
    coalG2Form.base.form.IsFiniteTerminal z ↔
      z = [0] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by
  unfold ExtensiveGameForm.IsFiniteTerminal
  simp only [coalG2_mem_H]
  constructor
  · rintro ⟨hz, ht⟩
    have key : ∀ z ∈ coalG2Hist, (∀ a : Fin 2, z ++ [a] ∉ coalG2Hist) →
        z = [0] ∨ z = [1, 0, 0] ∨ z = [1, 0, 1] ∨ z = [1, 1, 0] ∨ z = [1, 1, 1] := by decide
    exact key z hz ht
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem coalG2_termSet : coalG2Form.termSet coalG2_finite =
    {[0], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]} := by
  ext z
  rw [ImperfectGameForm.mem_termSet, coalG2_terminal_iff]
  simp

theorem coalG2_actionsAt {j : Fin 2} (S : coalG2Form.InfoSet j) (a : Fin 2) :
    a ∈ coalG2Form.actionsAt S.1 := by
  obtain ⟨_, h, hm, rfl⟩ := S
  rw [coalG2Form.actionsAt_info hm, ExtensiveGameForm.mem_actionSet, coalG2_mem_H]
  rcases coalG2_movesAt_iff.mp hm with ⟨rfl | rfl, -⟩ | ⟨rfl | rfl, -⟩ <;>
    · revert a
      decide

theorem coalG2_liftPayoff (i : Fin 2) {z : List (Fin 2)}
    (hz : coalG2Form.base.form.IsFiniteTerminal z) :
    coalG2Form.base.liftPayoff (coalG2Pay i) z = coalG2W z i := by
  simp only [ChanceGameForm.liftPayoff, hz, ↓reduceDIte, coalG2Pay, Sum.elim_inl]

theorem coalG2_beh_sum {j : Fin 2} {β : coalG2Form.InfoSet j → Fin 2 → ℝ}
    (hβ : coalG2Form.IsBehavioral j β) (S : coalG2Form.InfoSet j) : β S 0 + β S 1 = 1 := by
  have h := (hβ S).2.2
  rwa [Fin.sum_univ_two] at h

/-- The outcome of `Γ₂` at the terminal histories after `C`. -/
theorem coalG2_bo (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ) :
    coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [0] = β 0 coalG2S0 0 ∧
    coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1] = β 0 coalG2S0 1 ∧
    (∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 x) ∧
    (∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, 0, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 0 * β 1 coalG2T x) ∧
    ∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, 1, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 1 * β 1 coalG2T x := by
  have e1 : ∀ a, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [a] =
      β 0 coalG2S0 a := fun a => by
    have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hm0 a
    simpa only [List.nil_append, ImperfectGameForm.behavOutcome_nil, one_mul,
      ImperfectGameForm.behavAt] using e
  have e2 : ∀ x, coalG2Form.behavOutcome coalG2_finite coalG2_h0 coalG2Pay β [1, x] =
      β 0 coalG2S0 1 * β 0 coalG2S1 x := fun x => by
    have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hmC x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e1]
  refine ⟨e1 0, e1 1, e2, fun x => ?_, fun x => ?_⟩
  · have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hmL x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, e2]
  · have e := coalG2Form.behavOutcome_append_movesAt coalG2_finite coalG2_h0 coalG2Pay β
      coalG2_hmR x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      coalG2_infoOfR] at e
    rw [e, e2]

/-- Player `i`'s value of the continuation after `C`. -/
noncomputable def coalG2Cont (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (i : Fin 2) : ℝ :=
  β 0 coalG2S1 0 * (β 1 coalG2T 0 * coalG2W [1, 0, 0] i + β 1 coalG2T 1 * coalG2W [1, 0, 1] i) +
    β 0 coalG2S1 1 * (β 1 coalG2T 0 * coalG2W [1, 1, 0] i + β 1 coalG2T 1 * coalG2W [1, 1, 1] i)

theorem coalG2_behavPayoff (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ) (i : Fin 2) :
    coalG2Form.behavPayoff coalG2_finite coalG2_h0 coalG2Pay β i =
      β 0 coalG2S0 0 * coalG2W [0] i + β 0 coalG2S0 1 * coalG2Cont β i := by
  obtain ⟨b0, -, -, b3, b4⟩ := coalG2_bo β
  unfold ImperfectGameForm.behavPayoff coalG2Cont
  rw [coalG2_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inl rfl)),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
    b0, b3, b3, b4, b4]
  ring

/-- The expected payoff conditional on `{C}` (with belief `μ({C})(C)`). -/
theorem coalG2_condS1 (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2S1 i =
      μ 0 coalG2S1 [1] * coalG2Cont β i := by
  have p1 : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] [1, x] =
      β 0 coalG2S1 x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (List.prefix_refl [1]) coalG2_hmC x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pL : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] [1, 0, x] =
      β 0 coalG2S1 0 * β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (h := [1]) (by decide) coalG2_hmL x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt] at e
    rw [e, p1]
  have pR : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] [1, 1, x] =
      β 0 coalG2S1 1 * β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (h := [1]) (by decide) coalG2_hmR x
    simp only [List.cons_append, List.nil_append, ImperfectGameForm.behavAt,
      coalG2_infoOfR] at e
    rw [e, p1]
  have hc : ∀ z, condOutcome coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2S1 z =
      if [1] <+: z then μ 0 coalG2S1 [1] *
        pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1] z else 0 := by
    intro z
    unfold condOutcome
    rw [coalG2_infoFinsetS1, Finset.sum_singleton]
  unfold condExpPayoff coalG2Cont
  rw [coalG2_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d0 : ¬ ([1] : List (Fin 2)) <+: [0] := by decide
  have d1 : ([1] : List (Fin 2)) <+: [1, 0, 0] := by decide
  have d2 : ([1] : List (Fin 2)) <+: [1, 0, 1] := by decide
  have d3 : ([1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d4 : ([1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d0, d1, d2, d3, d4, ↓reduceIte, pL, pR]
  rw [coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- The expected payoff conditional on player 2's information set `{(C, L), (C, R)}`. -/
theorem coalG2_condT (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ) (i : Fin 2) :
    condExpPayoff coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2T i =
      μ 1 coalG2T [1, 0] *
          (β 1 coalG2T 0 * coalG2W [1, 0, 0] i + β 1 coalG2T 1 * coalG2W [1, 0, 1] i) +
        μ 1 coalG2T [1, 1] *
          (β 1 coalG2T 0 * coalG2W [1, 1, 0] i + β 1 coalG2T 1 * coalG2W [1, 1, 1] i) := by
  have pL : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 0] [1, 0, x] =
      β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (List.prefix_refl [1, 0]) coalG2_hmL x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt] using e
  have pR : ∀ x, pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 1] [1, 1, x] =
      β 1 coalG2T x := fun x => by
    have e := pathProb_append_movesAt coalG2Form coalG2_finite coalG2_h0 coalG2Pay β
      (List.prefix_refl [1, 1]) coalG2_hmR x
    simpa only [List.cons_append, List.nil_append, pathProb_self, one_mul,
      ImperfectGameForm.behavAt, coalG2_infoOfR] using e
  have hc : ∀ z, condOutcome coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ coalG2T z =
      (if [1, 0] <+: z then μ 1 coalG2T [1, 0] *
          pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 0] z else 0) +
        (if [1, 1] <+: z then μ 1 coalG2T [1, 1] *
          pathProb coalG2Form coalG2_finite coalG2_h0 coalG2Pay β [1, 1] z else 0) := by
    intro z
    unfold condOutcome
    rw [coalG2_infoFinsetT, Finset.sum_pair (by decide)]
  unfold condExpPayoff
  rw [coalG2_termSet, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hc]
  have d1 : ¬ ([1, 0] : List (Fin 2)) <+: [0] := by decide
  have d2 : ¬ ([1, 1] : List (Fin 2)) <+: [0] := by decide
  have d3 : ([1, 0] : List (Fin 2)) <+: [1, 0, 0] := by decide
  have d4 : ¬ ([1, 1] : List (Fin 2)) <+: [1, 0, 0] := by decide
  have d5 : ([1, 0] : List (Fin 2)) <+: [1, 0, 1] := by decide
  have d6 : ¬ ([1, 1] : List (Fin 2)) <+: [1, 0, 1] := by decide
  have d7 : ¬ ([1, 0] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d8 : ([1, 1] : List (Fin 2)) <+: [1, 1, 0] := by decide
  have d9 : ¬ ([1, 0] : List (Fin 2)) <+: [1, 1, 1] := by decide
  have d10 : ([1, 1] : List (Fin 2)) <+: [1, 1, 1] := by decide
  simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, ↓reduceIte, pL, pR]
  rw [coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inl rfl))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    coalG2_liftPayoff i (coalG2_terminal_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
  ring

/-- Bayes' rule at player 2's information set: `μ(C, L) = β₁({C})(L)` when `C` has positive
probability. -/
theorem coalG2_bayesL (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (hβ : coalG2Form.IsBehavioral 0 (β 0)) (hC : β 0 coalG2S0 1 ≠ 0) :
    bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay β 1 coalG2T [1, 0] =
      β 0 coalG2S1 0 := by
  obtain ⟨-, -, b2, -, -⟩ := coalG2_bo β
  simp only [bayesBeliefs, coalG2_infoFinsetT]
  rw [Finset.sum_pair (by decide), b2, b2, ← mul_add, coalG2_beh_sum hβ, mul_one]
  field_simp

/-- Bayes' rule at `{C}`: probability one, when `C` has positive probability. -/
theorem coalG2_bayesS1 (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (hC : β 0 coalG2S0 1 ≠ 0) :
    bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay β 0 coalG2S1 [1] = 1 := by
  obtain ⟨-, b1, -, -, -⟩ := coalG2_bo β
  simp only [bayesBeliefs, coalG2_infoFinsetS1, Finset.sum_singleton, b1]
  exact div_self hC

/-- The pure behavioral strategy taking the action `a` at every information set. -/
def coalG2Pure {j : Fin 2} (a : Fin 2) : coalG2Form.InfoSet j → Fin 2 → ℝ :=
  fun _ b => if b = a then 1 else 0

theorem coalG2Pure_isBehavioral {j : Fin 2} (a : Fin 2) :
    coalG2Form.IsBehavioral j (coalG2Pure a) := by
  intro S
  refine ⟨fun b => ?_, fun b hb => absurd (coalG2_actionsAt S b) hb, ?_⟩
  · unfold coalG2Pure
    split_ifs <;> norm_num
  · simp [coalG2Pure]

/-- **Example 226.2** (O&R, pp. 226-227), the game `Γ₂`. In every sequential equilibrium of
`Γ₂`: player 1 chooses `R` at her second information set (sequential rationality: `R`
dominates `L`); consistency then makes player 2's belief assign probability one to `(C, R)`;
so player 2 chooses `R`; and player 1 chooses `C` at the start. Hence `β₁ = (C, R)` and the
unique sequential equilibrium payoff profile is `(5, 1)` (it is attained:
`example_226_2_gamma2_exists`). -/
theorem example_226_2_gamma2 (β : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ)
    (μ : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ)
    (h : IsSeqEquilibrium coalG2Form coalG2_finite coalG2_h0 coalG2Pay β μ) :
    β 0 coalG2S1 1 = 1 ∧ μ 1 coalG2T [1, 1] = 1 ∧ β 1 coalG2T 1 = 1 ∧ β 0 coalG2S0 1 = 1 ∧
      coalG2Form.behavPayoff coalG2_finite coalG2_h0 coalG2Pay β 0 = 5 ∧
      coalG2Form.behavPayoff coalG2_finite coalG2_h0 coalG2Pay β 1 = 1 := by
  obtain ⟨hA, hSR, βs, hmix, hT, hB⟩ := h
  have hb0 := coalG2_beh_sum (hA.1 0) coalG2S0
  have hb1 := coalG2_beh_sum (hA.1 0) coalG2S1
  have hbT := coalG2_beh_sum (hA.1 1) coalG2T
  have n1 := (hA.1 0 coalG2S1).1
  have nT := (hA.1 1 coalG2T).1
  have n0 := (hA.1 0 coalG2S0).1
  -- belief one at `{C}`
  have hμ1 : μ 0 coalG2S1 [1] = 1 := by
    have := (hA.2 0 coalG2S1).2
    rwa [coalG2_infoFinsetS1, Finset.sum_singleton] at this
  have hμT : μ 1 coalG2T [1, 0] + μ 1 coalG2T [1, 1] = 1 := by
    have := (hA.2 1 coalG2T).2
    rwa [coalG2_infoFinsetT, Finset.sum_pair (by decide)] at this
  have u01 : ∀ β' : coalG2Form.InfoSet 0 → Fin 2 → ℝ, update β 0 β' 1 = β 1 :=
    fun β' => update_of_ne (by decide) _ _
  have u10 : ∀ β' : coalG2Form.InfoSet 1 → Fin 2 → ℝ, update β 1 β' 0 = β 0 :=
    fun β' => update_of_ne (by decide) _ _
  -- (1) `R` at `{C}`
  have hR : β 0 coalG2S1 1 = 1 := by
    have h1 := hSR 0 coalG2S1 _ (coalG2Pure_isBehavioral (j := 0) 1)
    rw [coalG2_condS1, coalG2_condS1, hμ1, one_mul, one_mul] at h1
    simp only [coalG2Cont, update_self, u01, coalG2Pure, coalG2W] at h1
    norm_num at h1
    have hpos : 0 < β 1 coalG2T 0 + β 1 coalG2T 1 * 5 := by linarith [nT 0, nT 1]
    by_contra hne
    have hb : β 0 coalG2S1 1 < 1 := lt_of_le_of_ne (by linarith [n1 0]) hne
    nlinarith [mul_pos (sub_pos.mpr hb) hpos]
  have hL : β 0 coalG2S1 0 = 0 := by linarith
  -- (2) consistency: belief one on `(C, R)`
  have hμR : μ 1 coalG2T [1, 1] = 1 := by
    have hlim := hB 1 coalG2T [1, 0] (coalG2_mem_T.mpr (Or.inl rfl))
    have e : ∀ n, bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay (βs n) 1 coalG2T
        [1, 0] = βs n 0 coalG2S1 0 := fun n =>
      coalG2_bayesL (βs n) ((hmix n).1 0) ((hmix n).2 0 coalG2S0 1 (coalG2_actionsAt _ _)).ne'
    simp only [e] at hlim
    have := tendsto_nhds_unique hlim (tendsto_coord coalG2Form hT 0 coalG2S1 0)
    linarith
  have hμL : μ 1 coalG2T [1, 0] = 0 := by linarith
  -- (3) player 2 chooses `R`
  have hR2 : β 1 coalG2T 1 = 1 := by
    have h1 := hSR 1 coalG2T _ (coalG2Pure_isBehavioral (j := 1) 1)
    rw [coalG2_condT, coalG2_condT, hμL, hμR] at h1
    simp only [update_self, coalG2Pure, coalG2W] at h1
    norm_num at h1
    linarith [nT 0]
  have hL2 : β 1 coalG2T 0 = 0 := by linarith
  -- (4) player 1 chooses `C`
  have hcont : coalG2Cont β 0 = 5 := by
    simp only [coalG2Cont, hL, hR, hL2, hR2, coalG2W]
    norm_num
  have hC : β 0 coalG2S0 1 = 1 := by
    have h1 := hSR 0 coalG2S0 _ (coalG2Pure_isBehavioral (j := 0) 1)
    rw [condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ μ coalG2S0 coalG2_S0_eq,
      condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ μ coalG2S0 coalG2_S0_eq,
      hA.2.root coalG2Form coalG2_finite coalG2S0 coalG2_S0_eq, one_mul, one_mul,
      coalG2_behavPayoff, coalG2_behavPayoff, hcont] at h1
    simp only [coalG2Cont, update_self, u01, coalG2Pure, coalG2W, hL2, hR2] at h1
    norm_num at h1
    linarith [n0 0]
  refine ⟨hR, hμR, hR2, hC, ?_, ?_⟩
  · rw [coalG2_behavPayoff, hcont, hC, show β 0 coalG2S0 0 = 0 by linarith]
    norm_num
  · rw [coalG2_behavPayoff, hC, show β 0 coalG2S0 0 = 0 by linarith]
    simp only [coalG2Cont, hL, hR, hL2, hR2, coalG2W]
    norm_num

/-- The profile `((C, R), R)` of `Γ₂`. -/
noncomputable def coalG2CRR : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ :=
  fun _ _ a => if a = 1 then 1 else 0

/-- The belief system of `Γ₂` with `μ({(C, L), (C, R)})(C, R) = 1`. -/
noncomputable def coalG2Bel : (j : Fin 2) → coalG2Form.InfoSet j → List (Fin 2) → ℝ :=
  fun _ _ h => if h = [1, 0] then 0 else 1

/-- The consistency sequence for `((C, R), R)`: every action other than `C`, `R`, `R` has
probability `εₙ`. -/
noncomputable def coalG2Seq (n : ℕ) : (j : Fin 2) → coalG2Form.InfoSet j → Fin 2 → ℝ :=
  fun _ _ a => if a = 1 then 1 - seqEps n else seqEps n

/-- **Example 226.2** (O&R, p. 226), existence. In `Γ₂` the assessment `((C, R), R)` with
`μ(C, R) = 1` is a sequential equilibrium (so the payoff profile `(5, 1)` of
`example_226_2_gamma2` is attained). -/
theorem example_226_2_gamma2_exists :
    IsSeqEquilibrium coalG2Form coalG2_finite coalG2_h0 coalG2Pay coalG2CRR coalG2Bel := by
  have hβ : ∀ j, coalG2Form.IsBehavioral j (coalG2CRR j) := fun j =>
    coalG2Pure_isBehavioral (j := j) 1
  have hμ : IsBeliefs coalG2Form coalG2_finite coalG2Bel := by
    intro j S
    refine ⟨fun h _ => by unfold coalG2Bel; split_ifs <;> norm_num, ?_⟩
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases coalG2_infoSet0 S with rfl | rfl
      · have e : infoFinset coalG2Form coalG2_finite coalG2S0.1 = {[]} := by
          ext h
          rw [mem_infoFinset, coalG2_S0_eq]
          simp
        rw [e, Finset.sum_singleton]
        simp [coalG2Bel]
      · rw [coalG2_infoFinsetS1, Finset.sum_singleton]
        simp [coalG2Bel]
    · obtain rfl := coalG2_infoSet1 S
      rw [coalG2_infoFinsetT, Finset.sum_pair (by decide)]
      simp [coalG2Bel]
  have u01 : ∀ β' : coalG2Form.InfoSet 0 → Fin 2 → ℝ, update coalG2CRR 0 β' 1 = coalG2CRR 1 :=
    fun β' => update_of_ne (by decide) _ _
  refine ⟨⟨hβ, hμ⟩, fun i S β' hβ' => ?_, coalG2Seq, fun n => ?_, ?_, fun j S h hh => ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have s0 := coalG2_beh_sum hβ' coalG2S0
      have s1 := coalG2_beh_sum hβ' coalG2S1
      have n0 := (hβ' coalG2S0).1
      have n1 := (hβ' coalG2S1).1
      rcases coalG2_infoSet0 S with rfl | rfl
      · rw [condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ _ coalG2S0 coalG2_S0_eq,
          condExpPayoff_root coalG2Form coalG2_finite coalG2_h0 _ _ _ coalG2S0 coalG2_S0_eq,
          coalG2_behavPayoff, coalG2_behavPayoff]
        simp only [coalG2Cont, update_self, u01, coalG2CRR, coalG2W, coalG2Bel]
        norm_num
        nlinarith [n0 0, n0 1, n1 0, n1 1]
      · rw [coalG2_condS1, coalG2_condS1]
        simp only [coalG2Cont, update_self, u01, coalG2CRR, coalG2W, coalG2Bel]
        norm_num
        nlinarith [n1 0, n1 1]
    · obtain rfl := coalG2_infoSet1 S
      have s := coalG2_beh_sum hβ' coalG2T
      have n := (hβ' coalG2T).1
      rw [coalG2_condT, coalG2_condT]
      simp only [update_self, coalG2CRR, coalG2W, coalG2Bel]
      norm_num
      linarith [n 0]
  · have he0 := seqEps_pos n
    have he1 := seqEps_le_half n
    refine ⟨fun j S => ⟨fun a => ?_, fun a ha => absurd (coalG2_actionsAt S a) ha, ?_⟩,
      fun j S a _ => ?_⟩
    · unfold coalG2Seq
      split_ifs <;> linarith
    · simp [coalG2Seq, Fin.sum_univ_two]
    · unfold coalG2Seq
      split_ifs <;> linarith
  · refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun S => tendsto_pi_nhds.mpr
      fun a => ?_
    unfold coalG2Seq coalG2CRR
    split_ifs
    · have := tendsto_comp_seqEps (g := fun e => 1 - e) (by fun_prop)
      simpa using this
    · exact tendsto_seqEps
  · have hC : ∀ n, coalG2Seq n 0 coalG2S0 1 ≠ 0 := fun n => by
      have := seqEps_le_half n
      simp only [coalG2Seq, ↓reduceIte]
      linarith
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rcases coalG2_infoSet0 S with rfl | rfl
      · rw [coalG2_S0_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [bayesBeliefs_root coalG2Form coalG2_finite coalG2_h0 _ _ coalG2S0
          coalG2_S0_eq]
        simp [coalG2Bel]
      · rw [coalG2_S1_eq, Set.mem_singleton_iff] at hh
        subst hh
        simp only [coalG2_bayesS1 _ (hC _)]
        simp [coalG2Bel]
    · obtain rfl := coalG2_infoSet1 S
      have hbeh : ∀ n, coalG2Form.IsBehavioral 0 (coalG2Seq n 0) := fun n S =>
        ⟨fun a => by
          have := seqEps_pos n
          have := seqEps_le_half n
          unfold coalG2Seq
          split_ifs <;> linarith,
          fun a ha => absurd (coalG2_actionsAt S a) ha, by simp [coalG2Seq, Fin.sum_univ_two]⟩
      have hsum : ∀ n, bayesBeliefs coalG2Form coalG2_finite coalG2_h0 coalG2Pay (coalG2Seq n) 1
          coalG2T [1, 1] = 1 - seqEps n := fun n => by
        obtain ⟨-, -, b2, -, -⟩ := coalG2_bo (coalG2Seq n)
        simp only [bayesBeliefs, coalG2_infoFinsetT]
        rw [Finset.sum_pair (by decide), b2, b2, ← mul_add, coalG2_beh_sum (hbeh n), mul_one,
          mul_div_cancel_left₀ _ (hC n)]
        simp [coalG2Seq]
      rcases coalG2_mem_T.mp hh with rfl | rfl
      · simp only [coalG2_bayesL _ (hbeh _) (hC _)]
        simpa [coalG2Seq, coalG2Bel] using tendsto_seqEps
      · simp only [hsum]
        have := tendsto_comp_seqEps (g := fun e => 1 - e) (by fun_prop)
        simpa [coalG2Bel] using this

/-! ### Example 226.2: `Γ₁` is obtained from `Γ₂` by coalescing the moves of player 1 -/

/-- The histories of `Γ₁` as the coalesced game (project 10's `IsCoalescing`, actions
`A ⊕ A`): `Sum.inl 0` is `S` (`L` of Figure 227.1, top), `Sum.inr 0` and `Sum.inr 1` are the
new actions `CL` and `CR` (`M` and `R`), and player 2's actions are `Sum.inl 0`, `Sum.inl 1`. -/
def coalG1Hist : List (List (Fin 2 ⊕ Fin 2)) :=
  [[], [.inl 0], [.inr 0], [.inr 1], [.inr 0, .inl 0], [.inr 0, .inl 1], [.inr 1, .inl 0],
    [.inr 1, .inl 1]]

/-- Player 2 (`1`) moves after `CL` and `CR`. -/
def coalG1Player : List (Fin 2 ⊕ Fin 2) → Fin 2
  | [.inr _] => 1
  | _ => 0

/-- The histories and player function of the coalesced `Γ₁`. -/
noncomputable abbrev coalG1Base : ChanceGameForm (Fin 2) (Fin 2 ⊕ Fin 2) :=
  ofListNoChance coalG1Hist (by decide) (by decide) coalG1Player

/-- The information sets of the coalesced `Γ₁`: `{∅}` and `{CL, CR}`. -/
def coalG1Info : List (Fin 2 ⊕ Fin 2) → List (List (Fin 2 ⊕ Fin 2))
  | [] => [[]]
  | [.inr _] => [[.inr 0], [.inr 1]]
  | _ => []

/-- **Figure 227.1, top** (O&R, p. 227): `Γ₁` as the game obtained from `Γ₂` by coalescing. -/
noncomputable abbrev coalG1Form : ImperfectGameForm (Fin 2) (Fin 2 ⊕ Fin 2) :=
  ofLists coalG1Base coalG1Hist (fun h => some (coalG1Player h)) (fun _ => Iff.rfl)
    (fun _ => rfl) coalG1Info (by let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq; decide)

/-- The outcomes (letters) of `Γ₂`: `S`, `CLL`, `CLR`, `CRL`, `CRR`. -/
def coalG2Lab : List (Fin 2) → Fin 5
  | [0] => 0
  | [1, 0, 0] => 1
  | [1, 0, 1] => 2
  | [1, 1, 0] => 3
  | [1, 1, 1] => 4
  | _ => 0

/-- The outcomes (letters) of the coalesced `Γ₁`. -/
def coalG1Lab : List (Fin 2 ⊕ Fin 2) → Fin 5
  | [.inl 0] => 0
  | [.inr 0, .inl 0] => 1
  | [.inr 0, .inl 1] => 2
  | [.inr 1, .inl 0] => 3
  | [.inr 1, .inl 1] => 4
  | _ => 0

/-- **Example 226.2** (O&R, p. 226). "The top game `Γ₁` is obtained from the bottom one `Γ₂` by
coalescing the moves of player 1": project 10's principle of coalescing of moves (`IsCoalescing`,
§11.2) holds with `I = {∅}`, `i = 1`, `a = C`. -/
theorem example_226_2_coalescing :
    IsCoalescing coalG2Form coalG1Form coalG2Lab coalG1Lab 0 {[]} 1 := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  have hm0 : MovesAt coalG2Base 0 [] := coalG2_hm0
  have hmA : MovesAt coalG2Base 0 [1] := coalG2_hmC
  refine ⟨⟨[], hm0, ?_⟩, fun h hh => ?_, ?_, fun g => ?_, fun g hn => ?_,
    fun j g g' hm => ?_, fun g hc' _ => (not_isChance_ofListNoChance g hc').elim,
    fun g hg => ?_⟩
  · ext x
    simp [mem_info_ofLists, coalG2Info]
  · rw [Set.mem_singleton_iff.mp hh]
    exact ⟨[1], by decide, rfl⟩
  · rw [Set.image_singleton]
    refine ⟨[1], hmA, ?_⟩
    ext x
    simp [mem_info_ofLists, coalG2Info]
  · change (∃ y ∈ coalG1Hist, g = y) ↔ (∃ y ∈ coalG2Hist, coalExp 1 g = y) ∧ _
    simp only [exists_eq_right']
    exact mem_iff_rootDec (by decide) (by decide) g
  · obtain ⟨⟨y, hy, e⟩, -⟩ := hn
    have key : ∀ y ∈ coalG1Hist,
        some (coalG1Player y) = some (coalG2Player (coalExp 1 y)) := by
      decide
    rw [e]
    exact key y hy
  · have hmv : ∀ j g', MovesAt coalG1Form.base j g' ↔ (∃ y ∈ coalG1Hist, g' = y) ∧
        (∃ a, ∃ y ∈ coalG1Hist, g' ++ [a] = y) ∧ some (coalG1Player g') = some j :=
      fun _ _ => movesAt_ofListNoChance
    obtain ⟨⟨y, hy, e⟩, ha, hp⟩ := (hmv j g).mp hm
    rw [e] at ha hp ⊢
    rw [mem_info_ofLists, hmv, mem_info_ofLists]
    constructor
    · intro hg'
      have k1 : ∀ y ∈ coalG1Hist, ∀ g' ∈ coalG1Info y,
          (∃ z ∈ coalG1Hist, g' = z) ∧ (∃ a, ∃ z ∈ coalG1Hist, g' ++ [a] = z) := by decide
      have k2 : ∀ y ∈ coalG1Hist, ∀ g' ∈ coalG1Info y, coalG1Player g' = coalG1Player y := by
        decide
      have k3 : ∀ y ∈ coalG1Hist, ∀ g' ∈ coalG1Info y,
          coalExp 1 g' ∈ coalG2Info (coalExp 1 y) := by
        decide
      exact ⟨⟨(k1 y hy g' hg').1, (k1 y hy g' hg').2, by rw [k2 y hy g' hg']; exact hp⟩,
        k3 y hy g' hg'⟩
    · rintro ⟨⟨⟨z, hz, e'⟩, ha', hp'⟩, hin⟩
      rw [e'] at ha' hp' hin ⊢
      have key : ∀ y ∈ coalG1Hist, ∀ z ∈ coalG1Hist, (∃ a, ∃ w ∈ coalG1Hist, y ++ [a] = w) →
          (∃ a, ∃ w ∈ coalG1Hist, z ++ [a] = w) → coalG1Player z = coalG1Player y →
          coalExp 1 z ∈ coalG2Info (coalExp 1 y) → z ∈ coalG1Info y := by
        decide
      exact key y hy z hz ha ha' (Option.some_injective _ (hp'.trans hp.symm)) hin
  · obtain ⟨⟨y, hy, e⟩, hy'⟩ := hg
    have key : ∀ y ∈ coalG1Hist, (∀ a, ¬ ∃ z ∈ coalG1Hist, y ++ [a] = z) →
        coalG1Lab y = coalG2Lab (coalExp 1 y) := by
      decide
    rw [e] at hy' ⊢
    exact key y hy hy'

/-- The renaming of the actions of the coalesced `Γ₁` into those of `triForm`:
`Sum.inl x ↦ x`, `Sum.inr b ↦ b + 1` (so `S, CL, CR ↦ L, M, R`). -/
def coalG1Act : Fin 2 ⊕ Fin 2 → Fin 3 := Sum.elim Fin.castSucc Fin.succ

/-- **Example 226.2** (O&R, p. 226). The coalesced game `coalG1Form` is `triForm` with the payoffs
`w227` (the game `Γ₁` studied in `example_226_2_gamma1`) up to the renaming `coalG1Act` of
actions: the histories, the player function (at nonterminal histories) and the information
sets correspond, and the
payoffs of `Γ₁` at a terminal history are those of `Γ₂` at the corresponding history
`coalExp C g`. -/
theorem example_226_2_iso :
    coalG1Hist.map (List.map coalG1Act) = triHist ∧
    (∀ g ∈ coalG1Hist, (∃ a, ∃ y ∈ coalG1Hist, g ++ [a] = y) →
      triPlayer (g.map coalG1Act) = coalG1Player g) ∧
    (∀ g ∈ coalG1Hist, (coalG1Info g).map (List.map coalG1Act) = triInfo (g.map coalG1Act)) ∧
    ∀ g ∈ coalG1Hist, ∀ i, w227 (g.map coalG1Act) i = coalG2W (coalExp 1 g) i := by
  let _ : BEq (Fin 2 ⊕ Fin 2) := instBEqOfDecidableEq
  refine ⟨by decide, by decide, by decide, fun g hg i => ?_⟩
  simp only [coalG1Hist, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [w227, coalG2W, coalG1Act, coalExp, coalDec]
end OR.SequentialEquilibrium
