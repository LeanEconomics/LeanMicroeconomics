/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORNashSolution.AxiomIndependence

/-!
# The axiomatisation of the asymmetric Nash solutions (O&R, Notes to Chapter 15, p. 312)

The Notes (p. 312) cite Kalai (1977) and Roth (1979) for the axiomatisation of the asymmetric
Nash solutions. `claim_15_N_b` (`AxiomIndependence`) proves that the weighted Nash solution
`nashSol (asymW α)` (weights `(α, 1 − α)`, `0 < α < 1`) satisfies all of Nash's axioms but
symmetry, in MWG 22's model of problems `⟨U, d⟩` (`U ⊆ ℝ²` convex, closed, comprehensive,
`d ∈ interior U`). This module proves the converse.

* `StrongIRBS` (strong individual rationality, Roth 1979: `dᵢ < fᵢ(U, d)`) and
  `StrongParetoBS` (strong Pareto optimality).
* The unit half-space problem `unitHalfSpace` (`u₀ + u₁ ≤ 1`, `d = 0`): a Paretian,
  individually rational solution assigns it some `(a, 1 − a)`, `0 ≤ a ≤ 1`
  (`exists_unitHalfSpace_eq`); the weighted Nash solution assigns it `(α, 1 − α)`
  (`nashSol_asymW_unitHalfSpace`).
* The key step (`eq_nashSol_asymW_of_unitHalfSpace`): a solution with IUO, IUU and IIA that
  assigns `(α, 1 − α)` to the unit half-space, `0 < α < 1`, is `nashSol (asymW α)`. The proof
  is the asymmetric form of the proof of MWG's Proposition 22.E.1: normalise, rescale the unit
  half-space so that it supports `U` at the weighted Nash point (`nash_foc`), and apply IIA.
* `claim_15_N_b_roth` (Roth 1979): IUO, IUU, Pareto, strong individual rationality and IIA
  characterise the asymmetric Nash solutions with `0 < α < 1`; also with strong Pareto
  (`claim_15_N_b_roth_strongPareto`).
* `claim_15_N_b_kalai` (Kalai 1977): with weak individual rationality, a solution satisfying the
  axioms is an asymmetric Nash solution with `0 < α < 1`, or it assigns a dictatorial point
  `(1, 0)` or `(0, 1)` to the unit half-space; `claim_15_N_b_kalai_iff`: the axioms together
  with a non-dictatorial value on the unit half-space characterise the asymmetric Nash
  solutions.
-/

namespace OR.NashSolution

open MWG.WelfareBargaining (IUO IUU ParetoBS IndivRational IIA nashSol halfSpace IsNashPoint
  nashSol_spec nash_foc normalize_eq nashSol_IUO nashPoint_strong_pareto)

variable {ι : Type*}

/-- **Strong individual rationality** (Roth 1979; cf. O&R, Notes, p. 312): every player gets
strictly more than at the disagreement point, `dᵢ < fᵢ(U, d)`. -/
def StrongIRBS (f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ) : Prop :=
  ∀ P i, P.d i < f P i

/-- **Strong Pareto optimality** (Kalai 1977; cf. O&R, Notes, p. 312): no feasible vector is
weakly better for every player and different from `f(U, d)`. -/
def StrongParetoBS (f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ) : Prop :=
  ∀ P, ¬∃ v ∈ P.U, f P ≤ v ∧ f P ≠ v

/-- Strong individual rationality implies (weak) individual rationality. -/
theorem StrongIRBS.indivRational {f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ}
    (h : StrongIRBS f) : IndivRational f :=
  fun P i => (h P i).le

/-- Strong Pareto optimality implies MWG's (weak) Pareto property. -/
theorem StrongParetoBS.paretoBS [Nonempty ι]
    {f : MWG.WelfareBargaining.BargainingProblem ι → ι → ℝ} (h : StrongParetoBS f) :
    ParetoBS f := by
  rintro P ⟨v, hv, hlt⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact h P ⟨v, hv, fun j => (hlt j).le, fun e => (hlt i).ne (congrFun e i)⟩

/-- The unit half-space problem `u₀ + u₁ ≤ 1` with disagreement point `0` (MWG's `halfSpace`;
the problem `T` of Roth's (1979) and Kalai's (1977) proofs, O&R, Notes, p. 312). -/
def unitHalfSpace : MWG.WelfareBargaining.BargainingProblem (Fin 2) :=
  halfSpace (fun _ => 1) (fun _ => one_pos) 1 one_pos

theorem unitHalfSpace_U (u : Fin 2 → ℝ) : u ∈ unitHalfSpace.U ↔ u 0 + u 1 ≤ 1 := by
  simp [unitHalfSpace, MWG.WelfareBargaining.halfSpace_U, Fin.sum_univ_two]

theorem unitHalfSpace_d : unitHalfSpace.d = 0 :=
  rfl

/-- (Kalai 1977; Roth 1979; O&R, Notes, p. 312.) A Paretian, individually rational bargaining
solution assigns the unit half-space a point `(a, 1 − a)` with `0 ≤ a ≤ 1`. -/
theorem exists_unitHalfSpace_eq {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hB : MWG.WelfareBargaining.IsBargainingSolution f) (hP : ParetoBS f)
    (hR : IndivRational f) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ f unitHalfSpace = ![a, 1 - a] := by
  have hmem := (unitHalfSpace_U _).1 (hB unitHalfSpace)
  have h0 : 0 ≤ f unitHalfSpace 0 := by simpa [unitHalfSpace_d] using hR unitHalfSpace 0
  have h1 : 0 ≤ f unitHalfSpace 1 := by simpa [unitHalfSpace_d] using hR unitHalfSpace 1
  have hsum : f unitHalfSpace 0 + f unitHalfSpace 1 = 1 := by
    by_contra hne
    have hlt : f unitHalfSpace 0 + f unitHalfSpace 1 < 1 := lt_of_le_of_ne hmem hne
    set s := f unitHalfSpace 0 + f unitHalfSpace 1
    apply hP unitHalfSpace
    refine ⟨fun i => f unitHalfSpace i + (1 - s) / 2, ?_, fun i => by linarith⟩
    rw [unitHalfSpace_U]
    linarith
  refine ⟨f unitHalfSpace 0, h0, by linarith, ?_⟩
  funext i
  fin_cases i
  · simp
  · simp; linarith

/-- (Roth 1979; O&R, Notes, p. 312.) The weighted Nash solution with weights `(α, 1 − α)`
assigns the unit half-space the point `(α, 1 − α)`. -/
theorem nashSol_asymW_unitHalfSpace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    nashSol (asymW α) unitHalfSpace = ![α, 1 - α] := by
  have hw := asymW_pos hα0 hα1
  have hspec := nashSol_spec hw unitHalfSpace
  set û := nashSol (asymW α) unitHalfSpace
  have hmem := (unitHalfSpace_U _).1 hspec.1
  have hpos : ∀ i, 0 < û i := fun i => by simpa [unitHalfSpace_d] using hspec.2.1 i
  have hA := nash_foc hspec ((unitHalfSpace_U ![1, 0]).2 (by simp))
  have hB := nash_foc hspec ((unitHalfSpace_U ![0, 1]).2 (by simp))
  simp only [unitHalfSpace_d, Pi.zero_apply, sub_zero, Fin.sum_univ_two, asymW] at hA hB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, mul_zero, add_zero,
    zero_add] at hA hB
  have hp0 := hpos 0
  have hp1 := hpos 1
  have hA' : α ≤ û 0 := by
    have : α * (1 / û 0) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one hp0] at this
    exact this
  have hB' : 1 - α ≤ û 1 := by
    have : (1 - α) * (1 / û 1) ≤ 1 := by linarith
    rw [mul_one_div, div_le_one hp1] at this
    exact this
  funext i
  fin_cases i
  · simp; linarith
  · simp; linarith

/-- (Roth 1979; Kalai 1977; O&R, Notes, p. 312.) **The key step.** A bargaining solution that is
independent of utility origins and units and of irrelevant alternatives, and that assigns the
unit half-space the point `(α, 1 − α)` with `0 < α < 1`, is the weighted Nash solution with
weights `(α, 1 − α)`. (The proof of MWG's Proposition 22.E.1 with weights: normalise; rescale
the unit half-space by `β = (û₀/α, û₁/(1 − α))`, `û` the weighted Nash point, so that it
contains `U` (`nash_foc`) and its solution is `û` (IUU); then IIA.) -/
theorem eq_nashSol_asymW_of_unitHalfSpace
    {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hO : IUO f) (hU : IUU f) (hI : IIA f) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : f unitHalfSpace = ![α, 1 - α]) : f = nashSol (asymW α) := by
  have hw := asymW_pos hα0 hα1
  funext P
  rw [normalize_eq hO P, normalize_eq (nashSol_IUO hw) P]
  congr 1
  set Q := P.normalize
  have hQd : Q.d = 0 := P.normalize_d
  have hspec : IsNashPoint (asymW α) Q (nashSol (asymW α) Q) := nashSol_spec hw Q
  set û := nashSol (asymW α) Q
  have hûpos : ∀ i, 0 < û i := fun i => by have := hspec.2.1 i; rwa [hQd] at this
  have hβ : ∀ i, 0 < û i / asymW α i := fun i => div_pos (hûpos i) (hw i)
  set H := unitHalfSpace.scale (fun i => û i / asymW α i) hβ
  have hHd : H.d = Q.d := by
    rw [hQd]
    funext i
    simp [H, MWG.WelfareBargaining.BargainingProblem.scale_d, unitHalfSpace_d]
  have hsub : Q.U ⊆ H.U := by
    intro u hu
    have hfoc := nash_foc hspec hu
    rw [hQd] at hfoc
    simp only [Pi.zero_apply, sub_zero, Fin.sum_univ_two] at hfoc
    rw [MWG.WelfareBargaining.BargainingProblem.scale_U, unitHalfSpace_U]
    have e : ∀ i, u i / (û i / asymW α i) = asymW α i * (u i / û i) := fun i => by
      field_simp [(hûpos i).ne', (hw i).ne']
    have hs : asymW α 0 + asymW α 1 = 1 := by simp [asymW]
    rw [e 0, e 1]
    linarith
  have hfH : f H = û := by
    rw [hU, hT]
    funext i
    fin_cases i
    · simp [asymW]; field_simp
    · simp [asymW]; field_simp [(sub_pos.2 hα1).ne']
  rw [hI H Q hsub hHd.symm (by rw [hfH]; exact hspec.1), hfH]

/-- (Roth 1979; O&R, Notes, p. 312.) For `0 < α < 1` the weighted Nash solution with weights
`(α, 1 − α)` is strongly individually rational. -/
theorem nashSol_asymW_strongIR {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrongIRBS (nashSol (asymW α)) :=
  fun P i => (nashSol_spec (asymW_pos hα0 hα1) P).2.1 i

/-- (Kalai 1977; O&R, Notes, p. 312.) For `0 < α < 1` the weighted Nash solution with weights
`(α, 1 − α)` is strongly Pareto optimal. -/
theorem nashSol_asymW_strongPareto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrongParetoBS (nashSol (asymW α)) := by
  rintro P ⟨v, hv, hle, hne⟩
  exact hne (nashPoint_strong_pareto (asymW_pos hα0 hα1)
    (nashSol_spec (asymW_pos hα0 hα1) P) hv hle).symm

/-- **Claim** (O&R, Notes, p. 312; Roth 1979). In the `⟨U, d⟩` model (MWG's setting), a
bargaining solution is independent of utility origins and units, Paretian, strongly
individually rational and independent of irrelevant alternatives if and only if it is an
asymmetric Nash solution with weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem claim_15_N_b_roth (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ IUO f ∧ IUU f ∧ ParetoBS f ∧
      StrongIRBS f ∧ IIA f) ↔ ∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α) := by
  constructor
  · rintro ⟨hB, hO, hU, hP, hS, hI⟩
    obtain ⟨a, -, -, ha⟩ := exists_unitHalfSpace_eq hB hP hS.indivRational
    have h0 := hS unitHalfSpace 0
    have h1 := hS unitHalfSpace 1
    simp only [ha, unitHalfSpace_d, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    exact ⟨a, h0, by linarith, eq_nashSol_asymW_of_unitHalfSpace hO hU hI h0 (by linarith) ha⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := claim_15_N_b hα0 hα1
    exact ⟨h1, h2, h3, h4, nashSol_asymW_strongIR hα0 hα1, h6⟩

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977, Roth 1979). The same characterisation with
strong Pareto optimality in place of (weak) Pareto optimality. -/
theorem claim_15_N_b_roth_strongPareto
    (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ IUO f ∧ IUU f ∧ StrongParetoBS f ∧
      StrongIRBS f ∧ IIA f) ↔ ∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α) := by
  constructor
  · rintro ⟨hB, hO, hU, hP, hS, hI⟩
    exact (claim_15_N_b_roth f).1 ⟨hB, hO, hU, hP.paretoBS, hS, hI⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := (claim_15_N_b_roth _).2 ⟨α, hα0, hα1, rfl⟩
    exact ⟨h1, h2, h3, nashSol_asymW_strongPareto hα0 hα1, h5, h6⟩

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977). With (weak) individual rationality, a
bargaining solution that is independent of utility origins and units, Paretian and independent
of irrelevant alternatives is an asymmetric Nash solution with weights `(α, 1 − α)`,
`0 < α < 1`, or assigns a dictatorial point, `(1, 0)` or `(0, 1)`, to the unit half-space. -/
theorem claim_15_N_b_kalai {f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ}
    (hB : MWG.WelfareBargaining.IsBargainingSolution f) (hO : IUO f) (hU : IUU f)
    (hP : ParetoBS f) (hR : IndivRational f) (hI : IIA f) :
    (∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α)) ∨ f unitHalfSpace = ![1, 0] ∨
      f unitHalfSpace = ![0, 1] := by
  obtain ⟨a, ha0, ha1, ha⟩ := exists_unitHalfSpace_eq hB hP hR
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · right; right
    rw [ha, ← h0, sub_zero]
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · right; left
    rw [ha, h1, sub_self]
  exact Or.inl ⟨a, h0, h1, eq_nashSol_asymW_of_unitHalfSpace hO hU hI h0 h1 ha⟩

/-- **Claim** (O&R, Notes, p. 312; Kalai 1977). The axioms with (weak) individual rationality,
together with a non-dictatorial value on the unit half-space (`0 < f₀(T) < 1`), characterise
the asymmetric Nash solutions with weights `(α, 1 − α)`, `0 < α < 1`. -/
theorem claim_15_N_b_kalai_iff
    (f : MWG.WelfareBargaining.BargainingProblem (Fin 2) → Fin 2 → ℝ) :
    (MWG.WelfareBargaining.IsBargainingSolution f ∧ IUO f ∧ IUU f ∧ ParetoBS f ∧
      IndivRational f ∧ IIA f ∧ 0 < f unitHalfSpace 0 ∧ f unitHalfSpace 0 < 1) ↔
      ∃ α, 0 < α ∧ α < 1 ∧ f = nashSol (asymW α) := by
  constructor
  · rintro ⟨hB, hO, hU, hP, hR, hI, h0, h1⟩
    obtain ⟨a, -, -, ha⟩ := exists_unitHalfSpace_eq hB hP hR
    have ea : f unitHalfSpace 0 = a := by rw [ha]; simp
    rw [ea] at h0 h1
    exact ⟨a, h0, h1, eq_nashSol_asymW_of_unitHalfSpace hO hU hI h0 h1 ha⟩
  · rintro ⟨α, hα0, hα1, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := claim_15_N_b hα0 hα1
    have e : nashSol (asymW α) unitHalfSpace 0 = α := by
      rw [nashSol_asymW_unitHalfSpace hα0 hα1]; simp
    exact ⟨h1, h2, h3, h4, h5, h6, by rw [e]; exact hα0, by rw [e]; exact hα1⟩

end OR.NashSolution
