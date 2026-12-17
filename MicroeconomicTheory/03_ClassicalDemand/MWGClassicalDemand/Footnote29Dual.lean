/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import MWGClassicalDemand.Footnote29Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Global duality and expenditure formulas for the Footnote 29 example. -/

namespace MWG.ClassicalDemand

open MWG.ConsumerChoice Kreps.PreferenceProperties Filter Topology Asymptotics


/-- At the critical wealth, the corner indirect utility equals `ū*(p)`. -/
theorem fn29IndirectCorner_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    fn29IndirectCorner α β p (fn29CritWealth α β p) = fn29CritUtil α β p := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have hC := fn29Const_pos hα0 hα1 hp
  have hnum : 0 < 2 * β ^ 2 * p 2 ^ 2 := by positivity
  have hD : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hp1 _)
  have hLHS : 0 < fn29IndirectCorner α β p (fn29CritWealth α β p) :=
    div_pos (mul_pos hKc (Real.rpow_pos_of_pos hw _)) hD
  have hRHS : 0 < fn29CritUtil α β p := by
    unfold fn29CritUtil
    exact mul_pos (div_pos hnum (mul_pos h1 hp1)) hC
  have hwlog : Real.log (fn29CritWealth α β p) =
      Real.log (1 + α) - Real.log (1 - α) + 2 * Real.log β + 2 * Real.log (p 2) -
        Real.log (p 1) := by
    rw [fn29CritWealth, Real.log_mul (div_pos h2 h1).ne'
        (div_pos (mul_pos (pow_pos hβ 2) (pow_pos hp2 2)) hp1).ne',
      Real.log_div h2.ne' h1.ne',
      Real.log_div (mul_pos (pow_pos hβ 2) (pow_pos hp2 2)).ne' hp1.ne',
      Real.log_mul (pow_pos hβ 2).ne' (pow_pos hp2 2).ne', Real.log_pow β 2,
      Real.log_pow (p 2) 2]
    push_cast
    ring
  have hlogL : Real.log (fn29IndirectCorner α β p (fn29CritWealth α β p)) =
      Real.log (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2)) +
        (1 + α) / 2 * (Real.log (1 + α) - Real.log (1 - α) + 2 * Real.log β +
          2 * Real.log (p 2) - Real.log (p 1)) -
        (α * Real.log (p 0) + (1 - α) / 2 * Real.log (p 1)) := by
    rw [fn29IndirectCorner,
      Real.log_div (mul_pos hKc (Real.rpow_pos_of_pos hw _)).ne' hD.ne',
      Real.log_mul hKc.ne' (Real.rpow_pos_of_pos hw _).ne', Real.log_rpow hw, hwlog,
      Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' (Real.rpow_pos_of_pos hp1 _).ne',
      Real.log_rpow hp0, Real.log_rpow hp1]
  have hlogR : Real.log (fn29CritUtil α β p) =
      Real.log 2 + 2 * Real.log β + 2 * Real.log (p 2) - Real.log (1 - α) -
          Real.log (p 1) +
        (α * Real.log α - α * Real.log (p 0) + (1 - α) * Real.log (1 - α) -
          (1 - α) * Real.log (p 2)) := by
    rw [fn29CritUtil, Real.log_mul (div_pos hnum (mul_pos h1 hp1)).ne' hC.ne',
      Real.log_div hnum.ne' (mul_pos h1 hp1).ne',
      Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hβ 2)).ne' (pow_pos hp2 2).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_pos hβ 2).ne', Real.log_pow β 2,
      Real.log_pow (p 2) 2, Real.log_mul h1.ne' hp1.ne', fn29_log_const hα0 hα1 hp]
    push_cast
    ring
  apply Real.log_injOn_pos hLHS hRHS
  rw [hlogL, hlogR, fn29_log_Kc hα0 hα1 hβ]
  ring

/-- At the critical wealth, the interior indirect utility also equals `ū*(p)`. -/
theorem fn29IndirectInterior_critWealth {α β : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (_hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    fn29Const α p * fn29FullIncome β p (fn29CritWealth α β p) = fn29CritUtil α β p := by
  have h1 : 0 < 1 - α := by linarith
  have hp1 := hp 1
  have hW : fn29FullIncome β p (fn29CritWealth α β p) =
      2 * β ^ 2 * p 2 ^ 2 / ((1 - α) * p 1) := by
    unfold fn29FullIncome fn29CritWealth
    field_simp [h1.ne', hp1.ne']
    ring
  rw [hW, fn29CritUtil]
  exact mul_comm _ _

/-- The corner expenditure base raised to `(1+α)/2` recovers the numerator. -/
theorem fn29ExpCorner_rpow {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub) :
    ((ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
        (1 + α) ^ ((1 + α) / 2))) ^ (2 / (1 + α))) ^ ((1 + α) / 2) =
      ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
        (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2)) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hbase : 0 < ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) := by
    positivity
  rw [← Real.rpow_mul hbase.le]
  have hexp : 2 / (1 + α) * ((1 + α) / 2) = 1 := by
    field_simp [h2.ne']
  rw [hexp, Real.rpow_one]

/-- For `0 < ub ≤ ū*(p)`, the expenditure lies in the corner regime `0 < e ≤ w*(p)`. -/
theorem fn29Exp_corner_spec {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub)
    (hub' : ub ≤ fn29CritUtil α β p) :
    0 < fn29Exp α β p ub ∧ fn29Exp α β p ub ≤ fn29CritWealth α β p ∧
      fn29IndirectCorner α β p (fn29Exp α β p ub) = ub := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hKc := fn29Kc_pos hα0 hα1 hβ
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have hD : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hp1 _)
  have hbase : 0 < ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
      (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) := by
    positivity
  rw [fn29Exp, ite_eq_right (not_le.mpr hub), ite_eq_left hub']
  refine ⟨Real.rpow_pos_of_pos hbase _, ?_, ?_⟩
  · have hcorner : fn29IndirectCorner α β p (fn29CritWealth α β p) =
        (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) *
          (fn29CritWealth α β p) ^ ((1 + α) / 2) /
            (p 0 ^ α * p 1 ^ ((1 - α) / 2)) := rfl
    rw [← fn29IndirectCorner_critWealth hα0 hα1 hβ hp, hcorner, le_div_iff₀ hD] at hub'
    have hAle : ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
        (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) / (1 + α) ^ ((1 + α) / 2)) ≤
          (fn29CritWealth α β p) ^ ((1 + α) / 2) := by
      rw [div_le_iff₀ hKc]
      calc ub * p 0 ^ α * p 1 ^ ((1 - α) / 2)
          = ub * (p 0 ^ α * p 1 ^ ((1 - α) / 2)) := by ring
        _ ≤ (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
              (1 + α) ^ ((1 + α) / 2)) * (fn29CritWealth α β p) ^ ((1 + α) / 2) := hub'
        _ = (fn29CritWealth α β p) ^ ((1 + α) / 2) *
              (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
                (1 + α) ^ ((1 + α) / 2)) := by ring
    exact (Real.rpow_le_rpow_iff (Real.rpow_pos_of_pos hbase _).le hw.le
      (by positivity : (0 : ℝ) < (1 + α) / 2)).mp (by
        rw [fn29ExpCorner_rpow hα0 hα1 hβ hp hub]
        exact hAle)
  · rw [fn29IndirectCorner, fn29ExpCorner_rpow hα0 hα1 hβ hp hub]
    field_simp [hKc.ne', hD.ne']

/-- The corner indirect utility is strictly increasing in wealth on `[0, ∞)`. -/
theorem fn29IndirectCorner_strictMono {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (fn29IndirectCorner α β p) (Set.Ici 0) := by
  have h2 : 0 < 1 + α := by linarith
  have hp0 := hp 0
  have hp1 := hp 1
  have hKc := fn29Kc_pos hα0 hα1 hβ
  intro a ha b hb hab
  unfold fn29IndirectCorner
  have hden : 0 < p 0 ^ α * p 1 ^ ((1 - α) / 2) :=
    mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hp1 _)
  apply div_lt_div_of_pos_right _ hden
  apply mul_lt_mul_of_pos_left _ hKc
  exact Real.rpow_lt_rpow ha hab (by positivity)

/-- The interior indirect utility is strictly increasing in wealth. -/
theorem fn29IndirectInterior_strictMono {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (_hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    StrictMono (fun w => fn29Const α p * fn29FullIncome β p w) := by
  have hC := fn29Const_pos hα0 hα1 hp
  intro a b hab
  unfold fn29FullIncome
  exact mul_lt_mul_of_pos_left (by linarith) hC

/-- For `ū*(p) ≤ ub`, the expenditure lies in the interior regime `w*(p) ≤ e`. -/
theorem fn29Exp_interior_spec {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub)
    (hub' : fn29CritUtil α β p ≤ ub) :
    fn29CritWealth α β p ≤ fn29Exp α β p ub ∧
      fn29Const α p * fn29FullIncome β p (fn29Exp α β p ub) = ub := by
  by_cases heq : ub = fn29CritUtil α β p
  · have hle : ub ≤ fn29CritUtil α β p := le_of_eq heq
    obtain ⟨hE0, hEle, hEqu⟩ := fn29Exp_corner_spec hα0 hα1 hβ hp hub hle
    rw [fn29Exp, ite_eq_right (not_le.mpr hub), ite_eq_left hle] at hE0 hEle hEqu ⊢
    have hw := fn29CritWealth_pos hα0 hα1 hβ hp
    have hcorner_w : fn29IndirectCorner α β p (fn29CritWealth α β p) = ub := by
      rw [fn29IndirectCorner_critWealth hα0 hα1 hβ hp, heq]
    have hEinj : (ub * p 0 ^ α * p 1 ^ ((1 - α) / 2) /
        (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2))) ^ (2 / (1 + α)) = fn29CritWealth α β p :=
      (fn29IndirectCorner_strictMono hα0 hα1 hβ hp).injOn hE0.le hw.le
        (hEqu.trans hcorner_w.symm)
    constructor
    · rw [hEinj]
    · rw [hEinj, heq]
      exact fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  · have hlt : fn29CritUtil α β p < ub := lt_of_le_of_ne hub' fun h => heq h.symm
    rw [fn29Exp, ite_eq_right (not_le.mpr hub), ite_eq_right (not_le.mpr hlt)]
    constructor
    · have hC := fn29Const_pos hα0 hα1 hp
      have h1 : fn29FullIncome β p (fn29CritWealth α β p) ≤ ub / fn29Const α p := by
        rw [le_div_iff₀ hC, mul_comm, fn29IndirectInterior_critWealth hα0 hα1 hβ hp]
        exact hub'
      unfold fn29FullIncome at h1
      linarith
    · have hC := fn29Const_pos hα0 hα1 hp
      unfold fn29FullIncome
      field_simp [hC.ne']
      ring

/-- Global strict monotonicity of the closed-form indirect utility on `[0, ∞)`. -/
theorem fn29Indirect_strictMonoOn {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    StrictMonoOn (fn29Indirect α β p) (Set.Ici 0) := by
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have hc := fn29IndirectCorner_strictMono hα0 hα1 hβ hp
  have hi := fn29IndirectInterior_strictMono hα0 hα1 hβ hp
  have heq := fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have heq' := fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  intro a ha b hb hab
  by_cases hac : a ≤ fn29CritWealth α β p
  · by_cases hbc : b ≤ fn29CritWealth α β p
    · rw [fn29Indirect, fn29Indirect, ite_eq_left hac, ite_eq_left hbc]
      exact hc ha hb hab
    · rw [fn29Indirect, fn29Indirect, ite_eq_left hac, ite_eq_right hbc]
      have h1 : fn29IndirectCorner α β p a ≤ fn29CritUtil α β p := by
        rw [← heq]
        exact hc.monotoneOn ha hw.le hac
      have h2 : fn29CritUtil α β p < fn29Const α p * fn29FullIncome β p b := by
        rw [← heq']
        exact hi (lt_of_not_ge hbc)
      linarith
  · have hbc : ¬ b ≤ fn29CritWealth α β p := fun h => hac (hab.le.trans h)
    rw [fn29Indirect, fn29Indirect, ite_eq_right hac, ite_eq_right hbc]
    exact hi hab

/-- For `ub > 0`, `fn29Exp` inverts `fn29Indirect` and is nonnegative. -/
theorem fn29Indirect_exp {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub) :
    0 < fn29Exp α β p ub ∧ fn29Indirect α β p (fn29Exp α β p ub) = ub := by
  by_cases hc : ub ≤ fn29CritUtil α β p
  · obtain ⟨hpos, hle, heq⟩ := fn29Exp_corner_spec hα0 hα1 hβ hp hub hc
    exact ⟨hpos, by rw [fn29Indirect, ite_eq_left hle, heq]⟩
  · obtain ⟨hge, heq⟩ := fn29Exp_interior_spec hα0 hα1 hβ hp hub (le_of_not_ge hc)
    have hw := fn29CritWealth_pos hα0 hα1 hβ hp
    have hne : fn29Exp α β p ub ≠ fn29CritWealth α β p := by
      intro hEq
      have heq' := heq
      rw [hEq] at heq'
      have hcu : fn29CritUtil α β p = ub :=
        (fn29IndirectInterior_critWealth hα0 hα1 hβ hp).symm.trans heq'
      exact hc (le_of_eq hcu.symm)
    have hstrict : fn29CritWealth α β p < fn29Exp α β p ub :=
      lt_of_le_of_ne hge (Ne.symm hne)
    exact ⟨lt_of_lt_of_le hw hge,
      by rw [fn29Indirect, ite_eq_right (not_le.mpr hstrict), heq]⟩

/-- Global single-valuedness of the Hicksian demand for `p ≫ 0`, `ub > 0`. -/
theorem fn29_hicksianDemand_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} (hub : 0 < ub) :
    hicksianDemand (fn29Utility α β) p ub = {fn29Hicks α β p ub} := by
  have hu0 : fn29Utility α β 0 = 0 := by
    simp [fn29Utility, Real.zero_rpow hα0.ne']
  obtain ⟨hW0, hWv⟩ := fn29Indirect_exp hα0 hα1 hβ hp hub
  have hxU : fn29Demand α β p (fn29Exp α β p ub) ∈
      walrasianDemand (fn29Utility α β) p (fn29Exp α β p ub) := by
    rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hW0.le]
    rfl
  have hxval : fn29Utility α β (fn29Demand α β p (fn29Exp α β p ub)) = ub := by
    rw [fn29Utility_demand_eq_indirect hα0 hα1 hβ hp hW0.le, hWv]
  have hxE : fn29Hicks α β p ub ∈ hicksianDemand (fn29Utility α β) p ub := by
    unfold fn29Hicks
    have hxdem := (proposition_3_E_1_i (representsOn_utilityPref _ _)
      (fn29Utility_lns hα0 hα1 hβ) hxU).1
    simpa only [hxval] using hxdem
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have hyU := proposition_3_E_1_ii (fn29Utility_continuousOn hα0.le hα1.le) hp
      (by rw [hu0]; exact hub) hy
    have hynonneg : 0 ≤ p ⬝ᵥ y := by
      rw [fn29_dotProduct]
      have hy0 := hy.1.1 0
      have hy1 := hy.1.1 1
      have hy2 := hy.1.1 2
      have hp0 := hp 0
      have hp1 := hp 1
      have hp2 := hp 2
      positivity
    have hv : fn29Indirect α β p (p ⬝ᵥ y) = ub := by
      rw [← fn29_indirectUtility_eq hα0 hα1 hβ hp hynonneg]
      exact hyU.2
    have hpy_eq : p ⬝ᵥ y = fn29Exp α β p ub :=
      (fn29Indirect_strictMonoOn hα0 hα1 hβ hp).injOn hynonneg hW0.le (hv.trans hWv.symm)
    have hmem : y ∈ walrasianDemand (fn29Utility α β) p (fn29Exp α β p ub) := by
      rw [← hpy_eq]
      exact hyU.1
    rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hW0.le, Set.mem_singleton_iff] at hmem
    exact hmem
  · rintro rfl
    exact hxE

/-- Global closed form of the expenditure function for `p ≫ 0`. -/
theorem fn29_expenditure_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} :
    expenditure (fn29Utility α β) p ub = fn29Exp α β p ub := by
  have hu0 : fn29Utility α β 0 = 0 := by
    simp [fn29Utility, Real.zero_rpow hα0.ne']
  by_cases hub : ub ≤ 0
  · have hz : p ⬝ᵥ (0 : Fin 3 → ℝ) = 0 := by
      rw [fn29_dotProduct]
      simp
    have hzero : (0 : Fin 3 → ℝ) ∈ hicksianDemand (fn29Utility α β) p ub := by
      refine ⟨⟨fun _ => le_rfl, ?_⟩, fun y hy => ?_⟩
      · rw [hu0]
        exact hub
      · rw [hz, fn29_dotProduct]
        have hy0 := hy.1 0
        have hy1 := hy.1 1
        have hy2 := hy.1 2
        have hp0 := hp 0
        have hp1 := hp 1
        have hp2 := hp 2
        positivity
    rw [expenditure_eq_of_mem hzero, hz, fn29Exp, ite_eq_left hub]
  · have hub' : 0 < ub := lt_of_not_ge hub
    have hx : fn29Hicks α β p ub ∈ hicksianDemand (fn29Utility α β) p ub := by
      rw [fn29_hicksianDemand_eq hα0 hα1 hβ hp hub']
      rfl
    have hW0 := (fn29Indirect_exp hα0 hα1 hβ hp hub').1
    have hxU : fn29Hicks α β p ub ∈
        walrasianDemand (fn29Utility α β) p (fn29Exp α β p ub) := by
      unfold fn29Hicks
      rw [fn29_walrasianDemand_eq hα0 hα1 hβ hp hW0.le]
      rfl
    rw [expenditure_eq_of_mem hx]
    exact proposition_3_D_2_ii (representsOn_utilityPref _ _)
      (fn29Utility_lns hα0 hα1 hβ) hxU

/-- Bridge to the project's Hicksian demand induced by a Walrasian demand selection (3.E.4):
`hicksianOf (fn29Utility α β) (fn29Demand α β) p ub = fn29Hicks α β p ub`. -/
theorem fn29_hicksianOf_eq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) {ub : ℝ} :
    hicksianOf (fn29Utility α β) (fn29Demand α β) p ub = fn29Hicks α β p ub := by
  rw [hicksianOf, fn29_expenditure_eq hα0 hα1 hβ hp, fn29Hicks]

/-- The EMP constraint set is convex on `ℝ³_+`. -/
theorem fn29_convex_empConstraintSet {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (ub : ℝ) : Convex ℝ (empConstraintSet (fn29Utility α β) ub) :=
  fn29Utility_quasiconcaveOn hα0 hα1 hβ ub

/-- Shephard's lemma along a price line for the global closed-form expenditure function. -/
theorem fn29_shephard_line {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {pb : Fin 3 → ℝ} (hpb : StrictlyPositive pb) (l : Fin 3) {ub : ℝ} (hub : 0 < ub)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => expenditure (fn29Utility α β) (priceLine pb l s) ub)
      (fn29Hicks α β (priceLine pb l t) ub l) t := by
  have hpt := priceLine_pos hpb l ht
  have hx : fn29Hicks α β (priceLine pb l t) ub ∈
      hicksianDemand (fn29Utility α β) (priceLine pb l t) ub := by
    rw [fn29_hicksianDemand_eq hα0 hα1 hβ hpt hub]
    rfl
  have huniq : ∀ y ∈ hicksianDemand (fn29Utility α β) (priceLine pb l t) ub,
      y = fn29Hicks α β (priceLine pb l t) ub := by
    rw [fn29_hicksianDemand_eq hα0 hα1 hβ hpt hub]
    intro y hy
    exact Set.mem_singleton_iff.mp hy
  have hdiff := (duality_differentiable_of_unique
    (isClosed_empConstraintSet (fn29Utility_continuousOn hα0.le hα1.le) ub)
    (fn29_convex_empConstraintSet hα0 hα1 hβ ub) hx huniq).2
  have hcomp := hdiff.comp_hasDerivAt (x := t) (priceLine_hasDerivAt pb l t)
  rw [dualityDotCLM_apply, dotProduct_single, mul_one] at hcomp
  exact hcomp

/-- Shephard's lemma along a price line stated with the project's `hicksianOf`. -/
theorem fn29_shephard_line_hicksianOf {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {pb : Fin 3 → ℝ} (hpb : StrictlyPositive pb) (l : Fin 3) {ub : ℝ} (hub : 0 < ub)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => expenditure (fn29Utility α β) (priceLine pb l s) ub)
      (hicksianOf (fn29Utility α β) (fn29Demand α β) (priceLine pb l t) ub l) t := by
  rw [fn29_hicksianOf_eq hα0 hα1 hβ (priceLine_pos hpb l ht)]
  exact fn29_shephard_line hα0 hα1 hβ hpb l hub ht

/-- At the critical wealth, the two branches of the demand coincide. -/
theorem fn29Demand_corner_eq_interior {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    (![2 * α * fn29CritWealth α β p / ((1 + α) * p 0),
      (1 - α) * fn29CritWealth α β p / ((1 + α) * p 1), 0] : Fin 3 → ℝ) =
      ![α * fn29FullIncome β p (fn29CritWealth α β p) / p 0,
        β ^ 2 * p 2 ^ 2 / p 1 ^ 2,
        (1 - α) * fn29FullIncome β p (fn29CritWealth α β p) / p 2 -
          2 * β ^ 2 * p 2 / p 1] := by
  have h := fn29Demand_interior hα0 hα1 hβ hp (le_of_eq rfl)
  rw [fn29Demand_corner le_rfl] at h
  exact h

/-- Continuity of the closed-form indirect utility in wealth at the critical wealth. -/
theorem fn29Indirect_continuousAt_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    ContinuousAt (fn29Indirect α β p) (fn29CritWealth α β p) := by
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have heq := fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have heq' := fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  have hp0 := hp 0
  have hp1 := hp 1
  have hleft : ContinuousAt (fn29IndirectCorner α β p) (fn29CritWealth α β p) := by
    unfold fn29IndirectCorner
    exact (continuousAt_const.mul
        ((continuousAt_id' (fn29CritWealth α β p)).rpow_const (Or.inl hw.ne'))).div
      continuousAt_const (by positivity)
  have hright : ContinuousAt (fun w => fn29Const α p * fn29FullIncome β p w)
      (fn29CritWealth α β p) := by
    unfold fn29FullIncome
    exact continuousAt_const.mul (continuousAt_id.add continuousAt_const)
  have hval : fn29Indirect α β p (fn29CritWealth α β p) = fn29CritUtil α β p := by
    rw [fn29Indirect, ite_eq_left le_rfl, heq]
  have h1 : Tendsto (fn29Indirect α β p) (𝓝[≤] (fn29CritWealth α β p))
      (𝓝 (fn29CritUtil α β p)) := by
    have hc : Tendsto (fn29IndirectCorner α β p) (𝓝[≤] (fn29CritWealth α β p))
        (𝓝 (fn29IndirectCorner α β p (fn29CritWealth α β p))) :=
      hleft.tendsto.mono_left nhdsWithin_le_nhds
    rw [heq] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hwm
    have hwle : w ≤ fn29CritWealth α β p := hwm
    rw [fn29Indirect, ite_eq_left hwle]
  have h2 : Tendsto (fn29Indirect α β p) (𝓝[>] (fn29CritWealth α β p))
      (𝓝 (fn29CritUtil α β p)) := by
    have hc : Tendsto (fun w => fn29Const α p * fn29FullIncome β p w)
        (𝓝[>] (fn29CritWealth α β p))
        (𝓝 (fn29Const α p * fn29FullIncome β p (fn29CritWealth α β p))) :=
      hright.tendsto.mono_left nhdsWithin_le_nhds
    rw [heq'] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hwm
    rw [fn29Indirect, ite_eq_right (not_le.mpr hwm)]
  have hlim : Tendsto (fn29Indirect α β p) (𝓝 (fn29CritWealth α β p))
      (𝓝 (fn29CritUtil α β p)) := by
    rw [← nhdsLE_sup_nhdsGT (fn29CritWealth α β p), tendsto_sup]
    exact ⟨h1, h2⟩
  rwa [ContinuousAt, hval]

/-- `C¹` gluing of the closed-form indirect utility in wealth at the critical wealth. -/
theorem fn29Indirect_hasDerivAt_critWealth {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {p : Fin 3 → ℝ} (hp : StrictlyPositive p) :
    HasDerivAt (fn29Indirect α β p) (fn29Const α p) (fn29CritWealth α β p) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 1 + α := by linarith
  have hw := fn29CritWealth_pos hα0 hα1 hβ hp
  have hp1 := hp 1
  have hp2 := hp 2
  have heq := fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have heq' := fn29IndirectInterior_critWealth hα0 hα1 hβ hp
  have hval : fn29Indirect α β p (fn29CritWealth α β p) = fn29CritUtil α β p := by
    rw [fn29Indirect, ite_eq_left le_rfl, heq]
  have hcorner_val : (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
      (1 + α) ^ ((1 + α) / 2)) * (fn29CritWealth α β p) ^ ((1 + α) / 2) /
        (p 0 ^ α * p 1 ^ ((1 - α) / 2)) = fn29CritUtil α β p :=
    fn29IndirectCorner_critWealth hα0 hα1 hβ hp
  have hratio : fn29FullIncome β p (fn29CritWealth α β p) / fn29CritWealth α β p =
      2 / (1 + α) := by
    have hW : fn29FullIncome β p (fn29CritWealth α β p) =
        2 * β ^ 2 * p 2 ^ 2 / ((1 - α) * p 1) := by
      unfold fn29FullIncome fn29CritWealth
      field_simp [h1.ne', hp1.ne']
      ring
    rw [hW, fn29CritWealth]
    field_simp [h1.ne', h2.ne', hp1.ne', hp2.ne']
  have hdeq : (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
      (1 + α) ^ ((1 + α) / 2)) * ((1 + α) / 2 * (fn29CritWealth α β p) ^ ((1 + α) / 2 - 1)) /
        (p 0 ^ α * p 1 ^ ((1 - α) / 2)) = fn29Const α p := by
    rw [Real.rpow_sub hw, Real.rpow_one]
    have hstep : (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
        (1 + α) ^ ((1 + α) / 2)) * ((1 + α) / 2 *
          ((fn29CritWealth α β p) ^ ((1 + α) / 2) / fn29CritWealth α β p)) /
            (p 0 ^ α * p 1 ^ ((1 - α) / 2)) =
        fn29CritUtil α β p * ((1 + α) / 2) / fn29CritWealth α β p := by
      rw [← hcorner_val]
      ring
    have hstep2 : fn29CritUtil α β p * ((1 + α) / 2) / fn29CritWealth α β p =
        fn29Const α p * (fn29FullIncome β p (fn29CritWealth α β p) /
          fn29CritWealth α β p) * ((1 + α) / 2) := by
      rw [← heq']
      ring
    rw [hstep, hstep2, hratio]
    field_simp
  have hleft : HasDerivAt (fn29IndirectCorner α β p) (fn29Const α p) (fn29CritWealth α β p) := by
    have hderiv := ((Real.hasDerivAt_rpow_const (x := fn29CritWealth α β p) (p := (1 + α) / 2)
      (Or.inl hw.ne')).const_mul (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
        (1 + α) ^ ((1 + α) / 2))).div_const (p 0 ^ α * p 1 ^ ((1 - α) / 2))
    have hfun : fn29IndirectCorner α β p =
        fun w => (2 * α ^ α * β ^ (1 - α) * (1 - α) ^ ((1 - α) / 2) /
          (1 + α) ^ ((1 + α) / 2)) * w ^ ((1 + α) / 2) /
            (p 0 ^ α * p 1 ^ ((1 - α) / 2)) := rfl
    rw [hfun, ← hdeq]
    exact hderiv
  have hright : HasDerivAt (fun w => fn29Const α p * fn29FullIncome β p w)
      (fn29Const α p) (fn29CritWealth α β p) := by
    have hderiv := ((hasDerivAt_id' (fn29CritWealth α β p)).add_const
      (β ^ 2 * p 2 ^ 2 / p 1)).const_mul (fn29Const α p)
    simpa [fn29FullIncome] using hderiv
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Tendsto.congr' ?_ ((hasDerivAt_iff_tendsto_slope.mp hleft).mono_left
      (nhdsLT_le_nhdsNE (fn29CritWealth α β p)))
    filter_upwards [self_mem_nhdsWithin] with w hwm
    rw [slope_def_field, slope_def_field, hval, fn29Indirect, ite_eq_left hwm.le, heq]
  · refine Tendsto.congr' ?_ ((hasDerivAt_iff_tendsto_slope.mp hright).mono_left
      (nhdsGT_le_nhdsNE (fn29CritWealth α β p)))
    filter_upwards [self_mem_nhdsWithin] with w hwm
    rw [slope_def_field, slope_def_field, hval, fn29Indirect, ite_eq_right (not_le.mpr hwm), heq']

/-! ## The explicit rational witness and equal-revenue taxes -/

end MWG.ClassicalDemand
