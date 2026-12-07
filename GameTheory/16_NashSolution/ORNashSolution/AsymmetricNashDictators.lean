/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.AsymmetricNash

/-!
# Dictatorial bargaining solutions (O&R, Notes to Chapter 15, p. 312)

The Notes (p. 312) cite Kalai (1977) and Roth (1979) for the axiomatisation of the asymmetric
Nash solutions. `AsymmetricNash` proves Roth's characterisation (`claim_15_N_b_roth`: with
*strong* individual rationality the axioms give exactly the asymmetric Nash solutions with
weights `(α, 1 − α)`, `0 < α < 1`) and Kalai's (`claim_15_N_b_kalai`: with weak individual
rationality the unit half-space may also receive a dictatorial point). This module shows, in
MWG 22's model of problems `⟨U, d⟩`, that the dictatorial alternatives really occur, so that
strong individual rationality cannot be dropped from Roth's theorem.

* `dictWeak`, the weak dictatorial solution for player `0`: player `0` gets the largest utility
  `dictB P` among the individually rational points `{u ∈ U | d ≤ u}` (a compact set), player `1`
  gets `d₁`. It is a bargaining solution with IUO, IUU, MWG's (weak) Pareto property, (weak)
  individual rationality and IIA (`dictWeak_kalaiAxioms`), but it is not strongly individually
  rational, not strongly Pareto optimal and no asymmetric Nash solution with `0 < α < 1`
  (`claim_15_N_b_weakIR_dictator`).
* `dictLex`, the lexicographic dictatorial solution for player `0`: player `0` gets `dictB P`,
  and player `1` the largest utility `dictC P` compatible with it. It satisfies the same axioms
  and even strong Pareto optimality, and it is still no asymmetric Nash solution with
  `0 < α < 1` (`claim_15_N_b_strongPareto_dictator`).
* `dictWeak` and `dictLex` both assign `(1, 0)` to the unit half-space but differ on the unit
  box `unitBox` (`u ≤ (1, 1)`, `d = 0`), so with (weak) Pareto the extreme `α = 1` of Kalai's
  theorem does not determine the solution (`claim_15_N_b_dictators_ne`).
-/

namespace OR.NashSolution

open MWG.WelfareBargaining (IUO IUU ParetoBS IndivRational IIA nashSol)

/-! ### The individually rational part and player `0`'s maximal utility -/

/-- The individually rational part `{u ∈ U | d ≤ u}` of a two-player problem is compact
(closed, and bounded by MWG's boundedness assumption). -/
theorem dict_isCompact_ir (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    IsCompact {u ∈ P.U | P.d ≤ u} :=
  Metric.isCompact_of_isClosed_isBounded
    (P.closed.inter (isClosed_le continuous_const continuous_id)) P.isBounded

/-- Player `0`'s largest utility among the individually rational points of `U`
(Kalai 1977; O&R, Notes, p. 312). -/
noncomputable def dictB (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : ℝ :=
  sSup ((fun u : Fin 2 → ℝ => u 0) '' {u ∈ P.U | P.d ≤ u})

/-- `dictB P` is attained on `{u ∈ U | d ≤ u}` and bounds player `0`'s utility there. -/
theorem dictB_spec (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    (∃ u ∈ P.U, P.d ≤ u ∧ u 0 = dictB P) ∧ ∀ u ∈ P.U, P.d ≤ u → u 0 ≤ dictB P := by
  have hK := (dict_isCompact_ir P).image (continuous_apply 0)
  have hne : ((fun u : Fin 2 → ℝ => u 0) '' {u ∈ P.U | P.d ≤ u}).Nonempty :=
    ⟨_, P.d, ⟨P.d_mem, le_rfl⟩, rfl⟩
  obtain ⟨⟨u, ⟨hu, hdu⟩, hu0⟩, hub⟩ := hK.isGreatest_sSup hne
  exact ⟨⟨u, hu, hdu, hu0⟩, fun v hv hdv => hub ⟨v, ⟨hv, hdv⟩, rfl⟩⟩

/-- `dictB P` is the only value attained by player `0` on `{u ∈ U | d ≤ u}` that bounds it. -/
theorem dictB_eq_of (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (x : ℝ)
    (h1 : ∃ u ∈ P.U, P.d ≤ u ∧ u 0 = x) (h2 : ∀ u ∈ P.U, P.d ≤ u → u 0 ≤ x) :
    dictB P = x := by
  obtain ⟨⟨u, hu, hdu, hu0⟩, hb⟩ := dictB_spec P
  obtain ⟨v, hv, hdv, hv0⟩ := h1
  have e1 := h2 u hu hdu
  have e2 := hb v hv hdv
  linarith

/-- Player `0`'s dictatorial utility is at least her disagreement utility. -/
theorem dictB_ge (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : P.d 0 ≤ dictB P :=
  (dictB_spec P).2 _ P.d_mem le_rfl

/-- `dictB` under translation: `dictB (U + a, d + a) = dictB (U, d) + a₀`. -/
theorem dictB_translate (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (a : Fin 2 → ℝ) :
    dictB (P.translate a) = dictB P + a 0 := by
  obtain ⟨⟨u, hu, hdu, hu0⟩, hb⟩ := dictB_spec P
  apply dictB_eq_of
  · refine ⟨u + a, by simpa using hu, fun i => ?_, by simp [hu0]⟩
    simpa using hdu i
  · intro v hv hdv
    have := hb (v - a) hv (fun i => by have := hdv i; simp at this ⊢; linarith)
    simp only [Pi.sub_apply] at this
    linarith

/-- `dictB` under rescaling: `dictB (βU, βd) = β₀ dictB (U, d)`. -/
theorem dictB_scale (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (β : Fin 2 → ℝ)
    (hβ : ∀ i, 0 < β i) : dictB (P.scale β hβ) = β 0 * dictB P := by
  obtain ⟨⟨u, hu, hdu, hu0⟩, hb⟩ := dictB_spec P
  apply dictB_eq_of
  · refine ⟨fun i => β i * u i, P.mem_scale β hβ hu, fun i => ?_, by simp [hu0]⟩
    rw [MWG.WelfareBargaining.BargainingProblem.scale_d]
    exact mul_le_mul_of_nonneg_left (hdu i) (hβ i).le
  · intro v hv hdv
    rw [MWG.WelfareBargaining.BargainingProblem.scale_U] at hv
    have := hb _ hv (fun i => by
      rw [le_div_iff₀ (hβ i), mul_comm]; exact hdv i)
    rw [div_le_iff₀ (hβ 0)] at this
    linarith

/-! ### The weak dictatorial solution -/

/-- **The weak dictatorial solution** for player `0` (Kalai 1977; O&R, Notes, p. 312): player
`0` gets the largest utility `dictB P` among the individually rational points, player `1` gets
the disagreement utility `d₁`. -/
noncomputable def dictWeak (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : Fin 2 → ℝ :=
  ![dictB P, P.d 1]

/-- The weak dictatorial solution is a bargaining solution (free disposal). -/
theorem dictWeak_isBargainingSolution :
    MWG.WelfareBargaining.IsBargainingSolution dictWeak := by
  intro P
  obtain ⟨⟨u, hu, hdu, hu0⟩, -⟩ := dictB_spec P
  refine P.comprehensive u hu _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [dictWeak, hu0]
  · simpa [dictWeak] using hdu 1

/-- The weak dictatorial solution is independent of utility origins. -/
theorem dictWeak_IUO : IUO dictWeak := by
  intro P a
  funext i
  fin_cases i <;> simp [dictWeak, dictB_translate]

/-- The weak dictatorial solution is independent of utility units. -/
theorem dictWeak_IUU : IUU dictWeak := by
  intro P β hβ
  funext i
  fin_cases i <;> simp [dictWeak, dictB_scale, MWG.WelfareBargaining.BargainingProblem.scale_d]

/-- The weak dictatorial solution has MWG's (weak) Pareto property. -/
theorem dictWeak_paretoBS : ParetoBS dictWeak := by
  rintro P ⟨v, hv, hlt⟩
  have h0 := hlt 0
  have h1 := hlt 1
  simp only [dictWeak, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hge := dictB_ge P
  have := (dictB_spec P).2 v hv (Fin.forall_fin_two.2 ⟨by linarith, h1.le⟩)
  linarith

/-- The weak dictatorial solution is (weakly) individually rational. -/
theorem dictWeak_indivRational : IndivRational dictWeak :=
  fun P => Fin.forall_fin_two.2 ⟨by simpa [dictWeak] using dictB_ge P, by simp [dictWeak]⟩

/-- The weak dictatorial solution is independent of irrelevant alternatives. -/
theorem dictWeak_IIA : IIA dictWeak := by
  intro P P' hsub hd hmem
  have hB : dictB P' = dictB P := by
    refine dictB_eq_of P' _ ⟨dictWeak P, hmem, ?_, by simp [dictWeak]⟩
      (fun v hv hdv => (dictB_spec P).2 v (hsub hv) (hd ▸ hdv))
    rw [hd]
    exact dictWeak_indivRational P
  simp [dictWeak, hB, hd]

/-- The weak dictatorial solution satisfies all of Kalai's (1977) axioms: it is a bargaining
solution with IUO, IUU, (weak) Pareto, (weak) individual rationality and IIA. -/
theorem dictWeak_kalaiAxioms :
    MWG.WelfareBargaining.IsBargainingSolution dictWeak ∧ IUO dictWeak ∧ IUU dictWeak ∧
      ParetoBS dictWeak ∧ IndivRational dictWeak ∧ IIA dictWeak :=
  ⟨dictWeak_isBargainingSolution, dictWeak_IUO, dictWeak_IUU, dictWeak_paretoBS,
    dictWeak_indivRational, dictWeak_IIA⟩

/-- On the unit half-space player `0`'s largest individually rational utility is `1`. -/
theorem dictB_unitHalfSpace : dictB unitHalfSpace = 1 := by
  apply dictB_eq_of
  · refine ⟨![1, 0], (unitHalfSpace_U _).2 (by simp), ?_, by simp⟩
    rw [unitHalfSpace_d]
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · intro v hv hdv
    rw [unitHalfSpace_U] at hv
    have := hdv 1
    simp only [unitHalfSpace_d, Pi.zero_apply] at this
    linarith

/-- The weak dictatorial solution assigns the dictatorial point `(1, 0)` to the unit
half-space. -/
theorem dictWeak_unitHalfSpace : dictWeak unitHalfSpace = ![1, 0] := by
  simp [dictWeak, dictB_unitHalfSpace, unitHalfSpace_d]

/-- The weak dictatorial solution is not strongly individually rational. -/
theorem dictWeak_not_strongIR : ¬ StrongIRBS dictWeak := by
  intro h
  have := h unitHalfSpace 1
  rw [dictWeak_unitHalfSpace, unitHalfSpace_d] at this
  simp at this

/-- **The unit box** `{u | u ≤ (1, 1)}` with disagreement point `0`: a two-player bargaining
problem in MWG's sense on which the weak and the lexicographic dictators differ. -/
def unitBox : MWG.WelfareBargaining.BargainingProblem (Fin 2) where
  U := Set.Iic 1
  d := 0
  convex := convex_Iic 1
  closed := isClosed_Iic
  comprehensive := fun _ hu _ hv => le_trans hv hu
  interior_d := mem_interior.2 ⟨Set.pi Set.univ (fun _ => Set.Iio 1),
    fun _ hu i => (hu i (Set.mem_univ i)).le,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio), fun i _ => by simp⟩
  bdd := ⟨1, fun _ hu _ i => hu i⟩

/-- Membership in the unit box: `u ≤ (1, 1)`. -/
theorem unitBox_U (u : Fin 2 → ℝ) : u ∈ unitBox.U ↔ u ≤ 1 :=
  Iff.rfl

/-- The disagreement point of the unit box is `0`. -/
theorem unitBox_d : unitBox.d = 0 :=
  rfl

/-- On the unit box player `0`'s largest individually rational utility is `1`. -/
theorem dictB_unitBox : dictB unitBox = 1 := by
  apply dictB_eq_of
  · exact ⟨1, (unitBox_U _).2 le_rfl, by rw [unitBox_d]; exact zero_le_one, rfl⟩
  · intro v hv _
    exact (unitBox_U v).1 hv 0

/-- The weak dictatorial solution assigns `(1, 0)` to the unit box. -/
theorem dictWeak_unitBox : dictWeak unitBox = ![1, 0] := by
  simp [dictWeak, dictB_unitBox, unitBox_d]

/-- The weak dictatorial solution is not strongly Pareto optimal: on the unit box, `(1, 1)` is
weakly better than `(1, 0)` for both players. -/
theorem dictWeak_not_strongPareto : ¬ StrongParetoBS dictWeak := by
  intro h
  apply h unitBox
  refine ⟨1, (unitBox_U _).2 le_rfl, ?_, ?_⟩
  · rw [dictWeak_unitBox]
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · intro e
    have := congrFun e 1
    rw [dictWeak_unitBox] at this
    simp at this

/-- A solution assigning `(1, 0)` to the unit half-space is no asymmetric Nash solution with
weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem ne_nashSol_asymW_of_unitHalfSpace
    {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hT : f unitHalfSpace = ![1, 0]) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    f ≠ nashSol (asymW α) := by
  intro e
  have h := congrFun e unitHalfSpace
  rw [hT, nashSol_asymW_unitHalfSpace hα0 hα1] at h
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero] at h0
  linarith

/-- The weak dictatorial solution is no asymmetric Nash solution with `0 < α < 1`. -/
theorem dictWeak_ne_nashSol_asymW {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    dictWeak ≠ nashSol (asymW α) :=
  ne_nashSol_asymW_of_unitHalfSpace dictWeak_unitHalfSpace hα0 hα1

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977, Roth 1979). Weak individual rationality does not
suffice for Roth's characterisation (`claim_15_N_b_roth`): the weak dictatorial solution for
player `0` satisfies all of Kalai's axioms (IUO, IUU, Pareto, weak individual rationality, IIA)
but is not strongly individually rational, not strongly Pareto optimal, and no asymmetric Nash
solution with weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem claim_15_N_b_weakIR_dictator :
    (MWG.WelfareBargaining.IsBargainingSolution dictWeak ∧ IUO dictWeak ∧ IUU dictWeak ∧
      ParetoBS dictWeak ∧ IndivRational dictWeak ∧ IIA dictWeak) ∧
      ¬ StrongIRBS dictWeak ∧ ¬ StrongParetoBS dictWeak ∧
      ¬ ∃ α, 0 < α ∧ α < 1 ∧ dictWeak = nashSol (asymW α) := by
  refine ⟨dictWeak_kalaiAxioms, dictWeak_not_strongIR, dictWeak_not_strongPareto, ?_⟩
  rintro ⟨α, hα0, hα1, e⟩
  exact dictWeak_ne_nashSol_asymW hα0 hα1 e


/-! ### The lexicographic dictatorial solution -/

/-- The individually rational points at which player `0` gets `dictB P` form a compact set. -/
theorem dict_isCompact_top (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    IsCompact {u ∈ P.U | P.d ≤ u ∧ u 0 = dictB P} :=
  Metric.isCompact_of_isClosed_isBounded
    (P.closed.inter ((isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_apply 0) continuous_const)))
    (P.isBounded.subset fun _ hu => ⟨hu.1, hu.2.1⟩)

/-- Player `1`'s largest utility among the individually rational points at which player `0`
gets `dictB P` (Kalai 1977; O&R, Notes, p. 312). -/
noncomputable def dictC (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : ℝ :=
  sSup ((fun u : Fin 2 → ℝ => u 1) '' {u ∈ P.U | P.d ≤ u ∧ u 0 = dictB P})

/-- `dictC P` is attained, and it bounds player `1`'s utility at the individually rational
points where player `0` gets `dictB P`. -/
theorem dictC_spec (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) :
    (∃ u ∈ P.U, P.d ≤ u ∧ u 0 = dictB P ∧ u 1 = dictC P) ∧
      ∀ u ∈ P.U, P.d ≤ u → u 0 = dictB P → u 1 ≤ dictC P := by
  have hK := (dict_isCompact_top P).image (continuous_apply 1)
  obtain ⟨⟨w, hw, hdw, hw0⟩, -⟩ := dictB_spec P
  have hne : ((fun u : Fin 2 → ℝ => u 1) '' {u ∈ P.U | P.d ≤ u ∧ u 0 = dictB P}).Nonempty :=
    ⟨_, w, ⟨hw, hdw, hw0⟩, rfl⟩
  obtain ⟨⟨u, ⟨hu, hdu, hu0⟩, hu1⟩, hub⟩ := hK.isGreatest_sSup hne
  exact ⟨⟨u, hu, hdu, hu0, hu1⟩, fun v hv hdv hv0 => hub ⟨v, ⟨hv, hdv, hv0⟩, rfl⟩⟩

/-- `dictC P` is the only value attained and bounding player `1`'s utility at the individually
rational points where player `0` gets `dictB P`. -/
theorem dictC_eq_of (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (x : ℝ)
    (h1 : ∃ u ∈ P.U, P.d ≤ u ∧ u 0 = dictB P ∧ u 1 = x)
    (h2 : ∀ u ∈ P.U, P.d ≤ u → u 0 = dictB P → u 1 ≤ x) : dictC P = x := by
  obtain ⟨⟨u, hu, hdu, hu0, hu1⟩, hc⟩ := dictC_spec P
  obtain ⟨v, hv, hdv, hv0, hv1⟩ := h1
  have e1 := h2 u hu hdu hu0
  have e2 := hc v hv hdv hv0
  linarith

/-- `dictC` under translation: `dictC (U + a, d + a) = dictC (U, d) + a₁`. -/
theorem dictC_translate (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (a : Fin 2 → ℝ) :
    dictC (P.translate a) = dictC P + a 1 := by
  obtain ⟨⟨u, hu, hdu, hu0, hu1⟩, hc⟩ := dictC_spec P
  apply dictC_eq_of
  · refine ⟨u + a, by simpa using hu, fun i => ?_, by simp [hu0, dictB_translate],
      by simp [hu1]⟩
    simpa using hdu i
  · intro v hv hdv hv0
    rw [dictB_translate] at hv0
    have := hc (v - a) hv (fun i => by have := hdv i; simp at this ⊢; linarith)
      (by simp [hv0])
    simp only [Pi.sub_apply] at this
    linarith

/-- `dictC` under rescaling: `dictC (βU, βd) = β₁ dictC (U, d)`. -/
theorem dictC_scale (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) (β : Fin 2 → ℝ)
    (hβ : ∀ i, 0 < β i) : dictC (P.scale β hβ) = β 1 * dictC P := by
  obtain ⟨⟨u, hu, hdu, hu0, hu1⟩, hc⟩ := dictC_spec P
  apply dictC_eq_of
  · refine ⟨fun i => β i * u i, P.mem_scale β hβ hu, fun i => ?_,
      by simp [hu0, dictB_scale], by simp [hu1]⟩
    rw [MWG.WelfareBargaining.BargainingProblem.scale_d]
    exact mul_le_mul_of_nonneg_left (hdu i) (hβ i).le
  · intro v hv hdv hv0
    rw [dictB_scale] at hv0
    rw [MWG.WelfareBargaining.BargainingProblem.scale_U] at hv
    have := hc _ hv (fun i => by rw [le_div_iff₀ (hβ i), mul_comm]; exact hdv i)
      (by rw [hv0]; field_simp [(hβ 0).ne'])
    rw [div_le_iff₀ (hβ 1)] at this
    linarith

/-- **The lexicographic dictatorial solution** for player `0` (Kalai 1977; O&R, Notes,
p. 312): player `0` gets the largest utility `dictB P` among the individually rational points,
and player `1` the largest utility `dictC P` compatible with that. -/
noncomputable def dictLex (P : MWG.WelfareBargaining.BargainingProblem (Fin 2)) : Fin 2 → ℝ :=
  ![dictB P, dictC P]

/-- The lexicographic dictatorial solution is (weakly) individually rational. -/
theorem dictLex_indivRational : IndivRational dictLex := by
  intro P
  obtain ⟨⟨u, -, hdu, -, hu1⟩, -⟩ := dictC_spec P
  refine Fin.forall_fin_two.2 ⟨by simpa [dictLex] using dictB_ge P, ?_⟩
  simpa [dictLex, hu1] using hdu 1

/-- The lexicographic dictatorial solution is a bargaining solution. -/
theorem dictLex_isBargainingSolution :
    MWG.WelfareBargaining.IsBargainingSolution dictLex := by
  intro P
  obtain ⟨⟨u, hu, -, hu0, hu1⟩, -⟩ := dictC_spec P
  refine P.comprehensive u hu _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [dictLex, hu0]
  · simp [dictLex, hu1]

/-- The lexicographic dictatorial solution is independent of utility origins. -/
theorem dictLex_IUO : IUO dictLex := by
  intro P a
  funext i
  fin_cases i <;> simp [dictLex, dictB_translate, dictC_translate]

/-- The lexicographic dictatorial solution is independent of utility units. -/
theorem dictLex_IUU : IUU dictLex := by
  intro P β hβ
  funext i
  fin_cases i <;> simp [dictLex, dictB_scale, dictC_scale]

/-- The lexicographic dictatorial solution is strongly Pareto optimal. -/
theorem dictLex_strongPareto : StrongParetoBS dictLex := by
  rintro P ⟨v, hv, hle, hne⟩
  have hdv : P.d ≤ v := le_trans (dictLex_indivRational P) hle
  have h0 := hle 0
  have h1 := hle 1
  simp only [dictLex, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hb := (dictB_spec P).2 v hv hdv
  have hv0 : v 0 = dictB P := le_antisymm hb h0
  have hc := (dictC_spec P).2 v hv hdv hv0
  apply hne
  funext i
  fin_cases i
  · simp [dictLex, hv0]
  · exact le_antisymm h1 hc

/-- The lexicographic dictatorial solution has MWG's (weak) Pareto property. -/
theorem dictLex_paretoBS : ParetoBS dictLex :=
  dictLex_strongPareto.paretoBS

/-- The lexicographic dictatorial solution is independent of irrelevant alternatives. -/
theorem dictLex_IIA : IIA dictLex := by
  intro P P' hsub hd hmem
  have hdl : P'.d ≤ dictLex P := by rw [hd]; exact dictLex_indivRational P
  have hB : dictB P' = dictB P :=
    dictB_eq_of P' _ ⟨dictLex P, hmem, hdl, by simp [dictLex]⟩
      (fun v hv hdv => (dictB_spec P).2 v (hsub hv) (hd ▸ hdv))
  have hC : dictC P' = dictC P :=
    dictC_eq_of P' _ ⟨dictLex P, hmem, hdl, by simp [dictLex, hB], by simp [dictLex]⟩
      (fun v hv hdv hv0 => (dictC_spec P).2 v (hsub hv) (hd ▸ hdv) (hv0.trans hB))
  simp [dictLex, hB, hC]

/-- The lexicographic dictatorial solution satisfies all of Kalai's (1977) axioms. -/
theorem dictLex_kalaiAxioms :
    MWG.WelfareBargaining.IsBargainingSolution dictLex ∧ IUO dictLex ∧ IUU dictLex ∧
      ParetoBS dictLex ∧ IndivRational dictLex ∧ IIA dictLex :=
  ⟨dictLex_isBargainingSolution, dictLex_IUO, dictLex_IUU, dictLex_paretoBS,
    dictLex_indivRational, dictLex_IIA⟩

/-- On the unit half-space player `1` gets `0` once player `0` gets `1`. -/
theorem dictC_unitHalfSpace : dictC unitHalfSpace = 0 := by
  apply dictC_eq_of
  · refine ⟨![1, 0], (unitHalfSpace_U _).2 (by simp), ?_, by simp [dictB_unitHalfSpace],
      by simp⟩
    rw [unitHalfSpace_d]
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  · intro v hv _ hv0
    rw [unitHalfSpace_U] at hv
    rw [dictB_unitHalfSpace] at hv0
    linarith

/-- The lexicographic dictatorial solution assigns the dictatorial point `(1, 0)` to the unit
half-space. -/
theorem dictLex_unitHalfSpace : dictLex unitHalfSpace = ![1, 0] := by
  simp [dictLex, dictB_unitHalfSpace, dictC_unitHalfSpace]

/-- On the unit box player `1` gets `1` once player `0` gets `1`. -/
theorem dictC_unitBox : dictC unitBox = 1 := by
  apply dictC_eq_of
  · exact ⟨1, (unitBox_U _).2 le_rfl, by rw [unitBox_d]; exact zero_le_one,
      by rw [dictB_unitBox]; rfl, rfl⟩
  · intro v hv _ _
    exact (unitBox_U v).1 hv 1

/-- The lexicographic dictatorial solution assigns `(1, 1)` to the unit box. -/
theorem dictLex_unitBox : dictLex unitBox = ![1, 1] := by
  simp [dictLex, dictB_unitBox, dictC_unitBox]

/-- The lexicographic dictatorial solution is not strongly individually rational. -/
theorem dictLex_not_strongIR : ¬ StrongIRBS dictLex := by
  intro h
  have := h unitHalfSpace 1
  rw [dictLex_unitHalfSpace, unitHalfSpace_d] at this
  simp at this

/-- The lexicographic dictatorial solution is no asymmetric Nash solution with `0 < α < 1`. -/
theorem dictLex_ne_nashSol_asymW {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    dictLex ≠ nashSol (asymW α) :=
  ne_nashSol_asymW_of_unitHalfSpace dictLex_unitHalfSpace hα0 hα1

/-- The weak and the lexicographic dictatorial solutions differ (on the unit box). -/
theorem dictWeak_ne_dictLex : dictWeak ≠ dictLex := by
  intro e
  have h := congrFun (congrFun e unitBox) 1
  rw [dictWeak_unitBox, dictLex_unitBox] at h
  simp at h

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977, Roth 1979). Strong Pareto optimality does not
exclude dictators either: the lexicographic dictatorial solution for player `0` is a bargaining
solution with IUO, IUU, strong Pareto optimality, (weak) individual rationality and IIA, but it
is not strongly individually rational and no asymmetric Nash solution with weights
`(α, 1 − α)`, `0 < α < 1`. So `claim_15_N_b_roth_strongPareto` also needs strong individual
rationality. -/
theorem claim_15_N_b_strongPareto_dictator :
    (MWG.WelfareBargaining.IsBargainingSolution dictLex ∧ IUO dictLex ∧ IUU dictLex ∧
      StrongParetoBS dictLex ∧ IndivRational dictLex ∧ IIA dictLex) ∧
      ¬ StrongIRBS dictLex ∧ ¬ ∃ α, 0 < α ∧ α < 1 ∧ dictLex = nashSol (asymW α) := by
  refine ⟨⟨dictLex_isBargainingSolution, dictLex_IUO, dictLex_IUU, dictLex_strongPareto,
    dictLex_indivRational, dictLex_IIA⟩, dictLex_not_strongIR, ?_⟩
  rintro ⟨α, hα0, hα1, e⟩
  exact dictLex_ne_nashSol_asymW hα0 hα1 e

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977). With (weak) Pareto and (weak) individual
rationality, the dictatorial extreme `α = 1` of `claim_15_N_b_kalai` does not determine the
solution: the weak and the lexicographic dictatorial solutions both satisfy all of Kalai's
axioms and both assign `(1, 0)` to the unit half-space, yet they differ. -/
theorem claim_15_N_b_dictators_ne :
    (MWG.WelfareBargaining.IsBargainingSolution dictWeak ∧ IUO dictWeak ∧ IUU dictWeak ∧
      ParetoBS dictWeak ∧ IndivRational dictWeak ∧ IIA dictWeak) ∧
      (MWG.WelfareBargaining.IsBargainingSolution dictLex ∧ IUO dictLex ∧ IUU dictLex ∧
      ParetoBS dictLex ∧ IndivRational dictLex ∧ IIA dictLex) ∧
      dictWeak unitHalfSpace = ![1, 0] ∧ dictLex unitHalfSpace = ![1, 0] ∧
      dictWeak ≠ dictLex :=
  ⟨dictWeak_kalaiAxioms, dictLex_kalaiAxioms, dictWeak_unitHalfSpace, dictLex_unitHalfSpace,
    dictWeak_ne_dictLex⟩

end OR.NashSolution
