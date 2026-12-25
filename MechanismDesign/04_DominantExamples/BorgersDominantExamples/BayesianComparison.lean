/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersBayesianExamples.PublicGoods
import BorgersBayesianExamples.StandardAuctions
import BorgersDominantExamples.DominantSetup

/-!
# Dominant strategies compared with Bayesian equilibria

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 4.1 (pp. 77-78).

* `isIC_of_isDSIC`, `isIR_of_isExPostIR`: for every distribution of the types, dominant strategy
  incentive compatibility implies incentive compatibility in the sense of Chapter 3, and ex post
  individual rationality implies interim individual rationality.
* `claim_4_1_stricter`: the converses fail. The mechanism of Section 3.2.5 in which the payments
  depend on the own type only maximises expected welfare, but it has neither of the two stronger
  properties.
-/

namespace Borgers.DominantExamples

open MeasureTheory Filter Topology
open Borgers.BayesianExamples (DirectMechanism prior IsProfile)
open MWG.MechanismDesign (TypeDensity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → TypeDensity} {K : DirectMechanism ι}

/-- Börgers, p. 77: dominant strategies form a Bayesian equilibrium, whatever the distribution of
the types. -/
theorem isIC_of_isDSIC (hK : K.IsAdmissible D)
    (h : IsDSIC (fun i => (D i).lo) (fun i => (D i).hi) K) : K.IsIC D :=
  BayesianExamples.isIC_of_expost hK fun i y hy x hx z hz => h i y hy x hx z hz

/-- Börgers, p. 78: ex post individual rationality implies interim individual rationality. -/
theorem isIR_of_isExPostIR (hK : K.IsAdmissible D)
    (h : IsExPostIR (fun i => (D i).lo) (fun i => (D i).hi) K) : K.IsIR D :=
  BayesianExamples.isIR_of_expost hK fun θ hθ i => h θ hθ i

/-- If the lowest type of agent `i` has utility zero at all types of the others, his interim
utility is zero. -/
theorem U_lowest_eq_zero (hK : K.IsAdmissible D) {i : ι}
    (h : ∀ θ, IsProfile D θ → expostUtility K (Function.update θ i (D i).lo) i = 0) :
    K.U D i (D i).lo = 0 := by
  have h1 := DirectMechanism.expectedUtility_eq hK (i := i) (D i).lo
    (BayesianExamples.lo_mem (D i))
  change _ = K.U D i (D i).lo at h1
  rw [← h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [BayesianExamples.ae_isProfile D] with y hy
  have := h y hy
  rwa [expostUtility, Function.update_self] at this

/-- The payment of type `x ∈ [0, 1]` in the welfare-maximising mechanism of Example 3.1 with
payments that depend on the own type only. -/
theorem uniform_canonical_payment (θ : Fin 2 → ℝ) (i : Fin 2) (h : θ i ∈ Set.Icc (0 : ℝ) 1) :
    (BayesianExamples.canonical BayesianExamples.twoUniform BayesianExamples.welfareRule 0).t θ i =
      θ i ^ 2 / 2 := by
  have hQ : ∀ x ∈ Set.Icc (0 : ℝ) 1, BayesianExamples.interimAlloc BayesianExamples.twoUniform
      BayesianExamples.welfareRule i x = x := fun x hx => by
    rw [BayesianExamples.interimAlloc_welfareRule]
    have h1 : ∀ j, (BayesianExamples.twoUniform j).cdf x = x := fun j =>
      MWG.MechanismDesign.uniform01_cdf hx
    simp only [BayesianExamples.rivalsCdf, h1, Finset.prod_const]
    simp
  refine (BayesianExamples.interimPayment_of_mem _ _ (i := i) h).trans ?_
  rw [hQ _ h, intervalIntegral.integral_congr (g := fun s => s) fun s hs => ?_, integral_id]
  · change θ i * θ i - (θ i ^ 2 - 0 ^ 2) / 2 - 0 = _
    ring
  · change s ∈ Set.uIcc 0 (θ i) at hs
    rw [Set.uIcc_of_le h.1] at hs
    exact hQ s ⟨hs.1, hs.2.trans h.2⟩

/-- Börgers, pp. 77-78: the converse implications fail. With two buyers whose values are uniform on
`[0, 1]` there is a feasible auction in the sense of Chapter 3, even one that maximises expected
welfare, which is not dominant strategy incentive-compatible and not ex post individually
rational. -/
theorem claim_4_1_stricter : ∃ K : DirectMechanism (Fin 2),
    BayesianExamples.IsWelfareOptimal BayesianExamples.twoUniform K ∧
      K.IsIC BayesianExamples.twoUniform ∧ K.IsIR BayesianExamples.twoUniform ∧
      ¬IsDSIC (fun _ => 0) (fun _ => 1) K ∧ ¬IsExPostIR (fun _ => 0) (fun _ => 1) K := by
  have hW := BayesianExamples.proposition_3_5_exists (D := BayesianExamples.twoUniform)
    fun _ => le_rfl
  set K := BayesianExamples.canonical BayesianExamples.twoUniform BayesianExamples.welfareRule 0
  have hp : IsTypeProfile (fun _ => (0 : ℝ)) (fun _ => 1) (fun _ : Fin 2 => 1 / 2) := fun _ =>
    ⟨by norm_num, by norm_num⟩
  have h4 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq : ∀ x : ℝ, x < 1 / 2 →
      K.q (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 x) 0 = 0 := fun x hx =>
    BayesianExamples.welfareRule_eq_zero fun h => absurd (h 1 one_ne_zero) (by
      simpa using hx.le)
  have ht : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      K.t (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 x) 0 = x ^ 2 / 2 := fun x hx => by
    have := uniform_canonical_payment (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 x) 0
      (by simpa using hx)
    rwa [Function.update_self] at this
  refine ⟨K, hW, hW.1.ic, hW.1.ir, fun h => ?_, fun h => ?_⟩
  · have := h 0 _ hp _ h4 _ h0
    rw [hq _ (by norm_num), hq _ (by norm_num), ht _ h0, ht _ h4] at this
    norm_num at this
  · have := h _ (isTypeProfile_update hp (i := 0) h4) 0
    rw [expostUtility, hq _ (by norm_num), ht _ h4] at this
    norm_num at this

end Borgers.DominantExamples
