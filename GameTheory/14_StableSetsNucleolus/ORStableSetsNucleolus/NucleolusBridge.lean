/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStableSetsNucleolus.NucleolusExistence
import MWGWelfareBargaining.Nucleolus

/-!
# Bridge: the O&R nucleolus and MWG's three-player nucleolus (O&R, §14.3.3, pp. 285–289)

MWG Exercise 22.F.5 (`MWG.WelfareBargaining.IsNucleolus`, through ORCore's dependency on MWG
Chapter 22) defines the nucleolus of a three-player game `v` (with `v({i}) = 0` and
`0 ≤ v(N \ {k}) ≤ v(N)`, `NucGame`) by lexicographically minimising the largest and the middle
of the three excesses of the TWO-player coalitions only, over the nonnegative profiles summing
to `v(N)`. The O&R game with the same characteristic function on `N = Fin 3` is `ofMWG3`; its
imputations are MWG's exactly feasible profiles (`mem_imputations_ofMWG3`).

* **Bridge** (`isNucleolus_iff_mem_nucleolus`): if `Σ_k v(N \ {k}) ≥ 2 v(N)`, the two notions
  agree; both single out MWG's equal-excess profile `c + t𝟙` (`nucEqual`), whose pair excesses
  `t ≥ 0` dominate every other excess (`nucleolus_ofMWG3_eq`). Instance: the majority game
  (`bridgeMajGame_hyp`, `bridgeMajGame_isNucleolus_iff`).
* **Failure** (`isNucleolus_not_mem_nucleolus`): without that hypothesis the notions can differ,
  because MWG ignores the singleton excesses `-uᵢ`. For `v(N) = 1`, `v({2,3}) = v({1,3}) = 1/2`,
  `v({1,2}) = 1/5` (`bridgeFailGame`) MWG's nucleolus is `(7/30, 7/30, 8/15)`, while the O&R
  nucleolus is `{(1/4, 1/4, 1/2)}` (`bridgeFail_nucleolus`): at MWG's point the singletons
  `{1}`, `{2}` have excess `-7/30 > -1/4`.
-/

namespace OR.StableSetsNucleolus

open OR.Core

/-! ### The O&R game of an MWG three-player game -/

/-- The O&R game with transferable payoff on `N = Fin 3` with MWG's characteristic function
`v` (`v ∅ = 0`). -/
def ofMWG3 (v : MWG.WelfareBargaining.Game 3) (hv : v ∅ = 0) : TUGame (Fin 3) where
  N := Finset.univ
  v := v
  v_empty := hv

/-- Under MWG's standing assumptions the O&R imputations are MWG's exactly feasible profiles. -/
theorem mem_imputations_ofMWG3 {v : MWG.WelfareBargaining.Game 3}
    (hv : MWG.WelfareBargaining.NucGame v) (u : Fin 3 → ℝ) :
    u ∈ imputations (ofMWG3 v hv.1) ↔ MWG.WelfareBargaining.Feas3 v u := by
  constructor
  · rintro ⟨hs, hi⟩
    refine ⟨fun i => ?_, hs⟩
    have := hi i (Finset.mem_univ i)
    rwa [show (ofMWG3 v hv.1).v {i} = 0 from hv.2.1 i] at this
  · rintro ⟨hi, hs⟩
    refine ⟨hs, fun i _ => ?_⟩
    rw [show (ofMWG3 v hv.1).v {i} = 0 from hv.2.1 i]
    exact hi i

/-- The O&R excess of `N \ {k}` is MWG's pair excess. -/
theorem excess_ofMWG3_erase (v : MWG.WelfareBargaining.Game 3) (hv : v ∅ = 0) (u : Fin 3 → ℝ)
    (k : Fin 3) :
    excess (ofMWG3 v hv) (Finset.univ.erase k) u = MWG.WelfareBargaining.pairEx v u k :=
  rfl

/-- `N \ {k}` is a coalition of the three-player game. -/
theorem isCoalition_erase_fin3 (k : Fin 3) :
    IsCoalition (Finset.univ : Finset (Fin 3)) (Finset.univ.erase k) :=
  ⟨by fin_cases k <;> decide, Finset.erase_subset _ _⟩

/-! ### The bridge under `Σ_k v(N \ {k}) ≥ 2 v(N)` -/

/-- Under `Σ_k v(N \ {k}) ≥ 2 v(N)`, MWG's equal-excess profile `c + t𝟙` is nonnegative and its
common pair excess `t` is nonnegative. -/
theorem nucEqual_facts {v : MWG.WelfareBargaining.Game 3} (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) :
    (∀ k, 0 ≤ MWG.WelfareBargaining.nucEqual v k) ∧
      0 ≤ MWG.WelfareBargaining.pairEx v (MWG.WelfareBargaining.nucEqual v) 0 := by
  have hsumC : ∑ l, MWG.WelfareBargaining.nucC v l =
      3 * v Finset.univ - ∑ l, v (Finset.univ.erase l) := by
    simp only [MWG.WelfareBargaining.nucC, MWG.WelfareBargaining.sum3]
    ring
  have hA : ∀ k, 0 ≤ MWG.WelfareBargaining.nucEqual v k := by
    intro k
    have := (MWG.WelfareBargaining.nucC_bounds hv k).1
    simp only [MWG.WelfareBargaining.nucEqual, hsumC]
    have : 0 ≤ (v Finset.univ - (3 * v Finset.univ - ∑ l, v (Finset.univ.erase l))) / 3 := by
      apply div_nonneg _ (by norm_num)
      linarith
    linarith
  refine ⟨hA, ?_⟩
  obtain ⟨hf, -⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  rw [MWG.WelfareBargaining.pairEx_eq hf.2]
  simp only [MWG.WelfareBargaining.nucEqual, hsumC, add_sub_cancel_left]
  apply div_nonneg _ (by norm_num)
  linarith

/-- Under `Σ_k v(N \ {k}) ≥ 2 v(N)`, every other imputation is lexicographically worse than
MWG's equal-excess profile: it has a pair excess above `t`, while every excess at `c + t𝟙` is at
most `t`. -/
theorem lexLt_nucEqual {v : MWG.WelfareBargaining.Game 3} (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) {y : Fin 3 → ℝ}
    (hy : y ∈ imputations (ofMWG3 v hv.1)) (hne : y ≠ MWG.WelfareBargaining.nucEqual v) :
    LexLt (ofMWG3 v hv.1) (MWG.WelfareBargaining.nucEqual v) y := by
  obtain ⟨hA, ht0⟩ := nucEqual_facts hv ht
  obtain ⟨hf, heq⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  set u := MWG.WelfareBargaining.nucEqual v with hu
  set t := MWG.WelfareBargaining.pairEx v u 0 with htdef
  have hyf := (mem_imputations_ofMWG3 hv y).1 hy
  -- every excess at `u` is at most `t`
  have hule : ∀ S, excess (ofMWG3 v hv.1) S u ≤ t := by
    intro S
    rcases MWG.WelfareBargaining.finset_fin3 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [excess, Finset.sum_empty, sub_zero]
      rw [show (ofMWG3 v hv.1).v ∅ = 0 from hv.1]
      exact ht0
    · simp only [excess, Finset.sum_singleton]
      rw [show (ofMWG3 v hv.1).v {0} = 0 from hv.2.1 0]
      linarith [hA 0]
    · simp only [excess, Finset.sum_singleton]
      rw [show (ofMWG3 v hv.1).v {1} = 0 from hv.2.1 1]
      linarith [hA 1]
    · simp only [excess, Finset.sum_singleton]
      rw [show (ofMWG3 v hv.1).v {2} = 0 from hv.2.1 2]
      linarith [hA 2]
    · exact (heq 2).le
    · exact (heq 1).le
    · exact (heq 0).le
    · simp only [excess]
      rw [show (ofMWG3 v hv.1).v Finset.univ = v Finset.univ from rfl, hf.2, sub_self]
      exact ht0
  -- some pair excess at `y` exceeds `t`
  have hsum : ∀ w, MWG.WelfareBargaining.Feas3 v w →
      ∑ k, MWG.WelfareBargaining.pairEx v w k = v Finset.univ -
        ∑ k, MWG.WelfareBargaining.nucC v k := by
    intro w hw
    simp only [MWG.WelfareBargaining.pairEx_eq hw.2, Finset.sum_sub_distrib, hw.2]
  have hk : ∃ k, t < MWG.WelfareBargaining.pairEx v y k := by
    by_contra hno
    push Not at hno
    have hsy := hsum y hyf
    have hsu := hsum u hf
    rw [MWG.WelfareBargaining.sum3] at hsy hsu
    rw [heq 1, heq 2] at hsu
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    refine hne (MWG.WelfareBargaining.eq_of_pairEx_eq hyf hf fun k => ?_)
    rw [heq k]
    fin_cases k
    · change MWG.WelfareBargaining.pairEx v y 0 = t
      linarith
    · change MWG.WelfareBargaining.pairEx v y 1 = t
      linarith
    · change MWG.WelfareBargaining.pairEx v y 2 = t
      linarith
  obtain ⟨k, hkt⟩ := hk
  refine lexLt_of_subset (t := MWG.WelfareBargaining.pairEx v y k) (fun S _ hS => ?_)
    ⟨Finset.univ.erase k, isCoalition_erase_fin3 k, le_rfl, ?_⟩
  · exact absurd (hS.trans (hule S)) (not_le.2 hkt)
  · exact (hule _).trans_lt hkt

/-- Under `Σ_k v(N \ {k}) ≥ 2 v(N)` the O&R nucleolus of the three-player game is MWG's
equal-excess profile `c + t𝟙`. -/
theorem nucleolus_ofMWG3_eq {v : MWG.WelfareBargaining.Game 3}
    (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) :
    nucleolus (ofMWG3 v hv.1) = {MWG.WelfareBargaining.nucEqual v} := by
  obtain ⟨hA, -⟩ := nucEqual_facts hv ht
  obtain ⟨hf, -⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  have hmem : MWG.WelfareBargaining.nucEqual v ∈ nucleolus (ofMWG3 v hv.1) := by
    rw [mem_nucleolus_iff]
    refine ⟨(mem_imputations_ofMWG3 hv _).2 hf, fun y hy hlt => ?_⟩
    by_cases hyu : y = MWG.WelfareBargaining.nucEqual v
    · subst hyu
      exact lexLt_irrefl _ _ hlt
    · exact lexLt_asymm (lexLt_nucEqual hv ht hy hyu) hlt
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => funext fun i => ?_⟩
  exact nucleolus_eq_on_N hy hmem i (Finset.mem_univ i)

/-- **Bridge** (O&R Definition 286.1 / Lemma 286.2 vs MWG Exercise 22.F.5). For a three-player
game satisfying MWG's assumptions and `Σ_k v(N \ {k}) ≥ 2 v(N)`, a profile is in MWG's
nucleolus iff it is in the O&R nucleolus of the same game. -/
theorem isNucleolus_iff_mem_nucleolus {v : MWG.WelfareBargaining.Game 3}
    (hv : MWG.WelfareBargaining.NucGame v)
    (ht : 2 * v Finset.univ ≤ ∑ k, v (Finset.univ.erase k)) (u : Fin 3 → ℝ) :
    MWG.WelfareBargaining.IsNucleolus v u ↔ u ∈ nucleolus (ofMWG3 v hv.1) := by
  obtain ⟨hA, -⟩ := nucEqual_facts hv ht
  obtain ⟨hf, heq⟩ := MWG.WelfareBargaining.nucEqual_spec hA
  obtain ⟨hnuc, huniq⟩ := MWG.WelfareBargaining.nucleolus_of_equal hf heq
  rw [nucleolus_ofMWG3_eq hv ht, Set.mem_singleton_iff]
  constructor
  · exact huniq u
  · rintro rfl
    exact hnuc

/-- The three-player majority game in MWG's form: `v(S) = 1` if `|S| ≥ 2`, else `0`. -/
noncomputable def bridgeMajGame : MWG.WelfareBargaining.Game 3 := fun S =>
  if 2 ≤ S.card then 1 else 0

/-- The hypotheses of the bridge have an instance: the three-player majority game satisfies
MWG's assumptions and `Σ_k v(N \ {k}) = 3 ≥ 2 = 2 v(N)`; so there MWG's nucleolus is the O&R
nucleolus. -/
theorem bridgeMajGame_hyp :
    MWG.WelfareBargaining.NucGame bridgeMajGame ∧
      2 * bridgeMajGame Finset.univ ≤ ∑ k, bridgeMajGame (Finset.univ.erase k) := by
  have hc : ∀ k : Fin 3, (Finset.univ.erase k).card = 2 := by decide
  have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  refine ⟨⟨by simp [bridgeMajGame], fun i => by simp [bridgeMajGame], fun k => ?_⟩, ?_⟩
  · simp [bridgeMajGame, hc, hu]
  · simp [bridgeMajGame, hc, hu]
    norm_num

/-- **Bridge**, instance: in the three-player majority game MWG's nucleolus and the O&R
nucleolus coincide. -/
theorem bridgeMajGame_isNucleolus_iff (u : Fin 3 → ℝ) :
    MWG.WelfareBargaining.IsNucleolus bridgeMajGame u ↔
      u ∈ nucleolus (ofMWG3 bridgeMajGame bridgeMajGame_hyp.1.1) :=
  isNucleolus_iff_mem_nucleolus bridgeMajGame_hyp.1 bridgeMajGame_hyp.2 u

/-! ### The bridge fails without the hypothesis -/

/-- The three-player game of the failure example: `v(N) = 1`, `v({2,3}) = v({1,3}) = 1/2`,
`v({1,2}) = 1/5` (players `0, 1, 2` in Lean), `v = 0` otherwise. -/
noncomputable def bridgeFailGame : MWG.WelfareBargaining.Game 3 := fun S =>
  if S.card = 3 then 1 else if S.card = 2 then (if (2 : Fin 3) ∈ S then 1 / 2 else 1 / 5) else 0

/-- The eight subsets of `Fin 3`, in literal form. -/
theorem nucbr_finset_fin3 (S : Finset (Fin 3)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
    S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
  revert S
  decide

/-- The failure example satisfies MWG's standing assumptions. -/
theorem bridgeFailGame_nucGame : MWG.WelfareBargaining.NucGame bridgeFailGame := by
  refine ⟨by simp [bridgeFailGame], fun i => by simp [bridgeFailGame], fun k => ?_⟩
  have hc : (Finset.univ.erase k).card = 2 := by fin_cases k <;> decide
  have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  simp only [bridgeFailGame, hc, hu, ↓reduceIte]
  split_ifs <;> norm_num

/-- MWG's nucleolus point of the failure example, `(7/30, 7/30, 8/15)`. -/
noncomputable def bridgeFailMWG : Fin 3 → ℝ := ![7 / 30, 7 / 30, 8 / 15]

/-- The O&R nucleolus point of the failure example, `(1/4, 1/4, 1/2)`. -/
noncomputable def bridgeFailOR : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- Values of the failure game on the eight subsets of `Fin 3`. -/
theorem bridgeFailGame_vals :
    bridgeFailGame ∅ = 0 ∧ bridgeFailGame {0} = 0 ∧ bridgeFailGame {1} = 0 ∧
      bridgeFailGame {2} = 0 ∧ bridgeFailGame {0, 1} = 1 / 5 ∧ bridgeFailGame {0, 2} = 1 / 2 ∧
      bridgeFailGame {1, 2} = 1 / 2 ∧ bridgeFailGame {0, 1, 2} = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bridgeFailGame]

/-- MWG's nucleolus of the failure example is `(7/30, 7/30, 8/15)`. -/
theorem bridgeFail_isNucleolus :
    MWG.WelfareBargaining.IsNucleolus bridgeFailGame bridgeFailMWG := by
  obtain ⟨v0, v1, v2, v3, v01, v02, v12, vN⟩ := bridgeFailGame_vals
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have he0 : (Finset.univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  have he1 : (Finset.univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
  have he2 : (Finset.univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
  have hf : MWG.WelfareBargaining.Feas3 bridgeFailGame bridgeFailMWG := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [bridgeFailMWG] <;> norm_num
    · rw [MWG.WelfareBargaining.sum3, huniv, vN]
      simp [bridgeFailMWG]
      norm_num
  refine (MWG.WelfareBargaining.nucleolus_of_equal hf fun k => ?_).1
  fin_cases k <;>
    norm_num [MWG.WelfareBargaining.pairEx, he0, he1, he2, v01, v02, v12, bridgeFailMWG]

/-- Excess values of the failure example used below (coalitions as literal subsets). -/
theorem bridgeFail_excess (y : Fin 3 → ℝ) :
    excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0} y = -y 0 ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {1} y = -y 1 ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {2} y = -y 2 ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0, 1} y = 1 / 5 - (y 0 + y 1) ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0, 2} y = 1 / 2 - (y 0 + y 2) ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {1, 2} y = 1 / 2 - (y 1 + y 2) ∧
      excess (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) {0, 1, 2} y =
        1 - (y 0 + y 1 + y 2) := by
  obtain ⟨-, v0, v1, v2, v01, v02, v12, vN⟩ := bridgeFailGame_vals
  have hG : ∀ S, (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1).v S = bridgeFailGame S :=
    fun _ => rfl
  simp only [excess, hG, v0, v1, v2, v01, v02, v12, vN]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]

/-- The O&R nucleolus of the failure example is `{(1/4, 1/4, 1/2)}`: any other imputation has a
coalition among `{1}`, `{2}`, `{1,3}`, `{2,3}` with excess above `-1/4`, while at
`(1/4, 1/4, 1/2)` every coalition other than `N` has excess at most `-1/4`. -/
theorem bridgeFail_nucleolus :
    nucleolus (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) = {bridgeFailOR} := by
  set G := ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1 with hGdef
  have hN : G.N = Finset.univ := rfl
  have hsum : ∀ y : Fin 3 → ℝ, ∑ i ∈ G.N, y i = y 0 + y 1 + y 2 := fun y => by
    rw [hN, MWG.WelfareBargaining.sum3]
  have hvN : G.v G.N = 1 := by
    rw [hN]
    change bridgeFailGame Finset.univ = 1
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    exact bridgeFailGame_vals.2.2.2.2.2.2.2
  have hfeas : bridgeFailOR ∈ imputations G := by
    refine (mem_imputations_ofMWG3 bridgeFailGame_nucGame _).2 ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [bridgeFailOR]
    · rw [MWG.WelfareBargaining.sum3]
      have : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [this, (bridgeFailGame_vals).2.2.2.2.2.2.2]
      simp [bridgeFailOR]
      norm_num
  -- every coalition other than `N` has excess `≤ -1/4` at `(1/4, 1/4, 1/2)`
  have hORle : ∀ S, IsCoalition G.N S → S ≠ {0, 1, 2} → excess G S bridgeFailOR ≤ -1 / 4 := by
    intro S hS hSN
    obtain ⟨e0, e1, e2, e01, e02, e12, -⟩ := bridgeFail_excess bridgeFailOR
    rcases nucbr_finset_fin3 S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hS.1 Finset.not_nonempty_empty
    · rw [e0]; norm_num [bridgeFailOR]
    · rw [e1]; norm_num [bridgeFailOR]
    · rw [e2]; norm_num [bridgeFailOR]
    · rw [e01]; norm_num [bridgeFailOR]
    · rw [e02]; norm_num [bridgeFailOR]
    · rw [e12]; norm_num [bridgeFailOR]
    · exact absurd rfl hSN
  have hlt : ∀ y ∈ imputations G, y ≠ bridgeFailOR → LexLt G bridgeFailOR y := by
    intro y hy hne
    have hyf := (mem_imputations_ofMWG3 bridgeFailGame_nucGame y).1 hy
    obtain ⟨e0, e1, -, -, e02, e12, eN⟩ := bridgeFail_excess y
    have hs : y 0 + y 1 + y 2 = 1 := by
      have := hy.1
      rw [hsum, hvN] at this
      exact this
    -- a coalition among `{1}`, `{2}`, `{1,3}`, `{2,3}` with excess above `-1/4`
    have hS : ∃ S, IsCoalition G.N S ∧ S ≠ {0, 1, 2} ∧ -1 / 4 < excess G S y := by
      by_contra hno
      push Not at hno
      have c0 := hno {0} ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩ (by decide)
      have c1 := hno {1} ⟨Finset.singleton_nonempty _, Finset.subset_univ _⟩ (by decide)
      have c02 := hno {0, 2} ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩ (by decide)
      have c12 := hno {1, 2} ⟨Finset.insert_nonempty _ _, Finset.subset_univ _⟩ (by decide)
      rw [e0] at c0
      rw [e1] at c1
      rw [e02] at c02
      rw [e12] at c12
      refine hne (funext fun i => ?_)
      fin_cases i <;> simp [bridgeFailOR] <;> linarith
    obtain ⟨S, hSc, hSN, hSy⟩ := hS
    refine lexLt_of_subset (t := excess G S y) (fun R hR hRt => ?_) ⟨S, hSc, le_rfl, ?_⟩
    · by_cases hRN : R = {0, 1, 2}
      · subst hRN
        rw [eN, (bridgeFail_excess bridgeFailOR).2.2.2.2.2.2, hs]
        simp [bridgeFailOR]
        norm_num
      · exact absurd (hRt.trans (hORle R hR hRN)) (not_le.2 hSy)
    · exact (hORle S hSc hSN).trans_lt hSy
  have hmem : bridgeFailOR ∈ nucleolus G := by
    rw [mem_nucleolus_iff]
    refine ⟨hfeas, fun y hy hyl => ?_⟩
    by_cases hyu : y = bridgeFailOR
    · subst hyu
      exact lexLt_irrefl _ _ hyl
    · exact lexLt_asymm (hlt y hy hyu) hyl
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => funext fun i => ?_⟩
  exact nucleolus_eq_on_N hy hmem i (Finset.mem_univ i)

/-- **Bridge failure** (O&R Definition 286.1 vs MWG Exercise 22.F.5). Without
`Σ_k v(N \ {k}) ≥ 2 v(N)` MWG's nucleolus need not be the O&R nucleolus: in `bridgeFailGame`
(which satisfies MWG's assumptions, with `Σ_k v(N \ {k}) = 6/5 < 2 = 2 v(N)`) MWG's nucleolus
`(7/30, 7/30, 8/15)` is not in the O&R nucleolus `{(1/4, 1/4, 1/2)}`. -/
theorem isNucleolus_not_mem_nucleolus :
    MWG.WelfareBargaining.NucGame bridgeFailGame ∧
      MWG.WelfareBargaining.IsNucleolus bridgeFailGame bridgeFailMWG ∧
      bridgeFailMWG ∉ nucleolus (ofMWG3 bridgeFailGame bridgeFailGame_nucGame.1) := by
  refine ⟨bridgeFailGame_nucGame, bridgeFail_isNucleolus, ?_⟩
  rw [bridgeFail_nucleolus, Set.mem_singleton_iff]
  intro h
  have := congrFun h 0
  simp [bridgeFailMWG, bridgeFailOR] at this
  norm_num at this

end OR.StableSetsNucleolus
