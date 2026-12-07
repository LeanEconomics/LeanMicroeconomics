/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.LocalDemand
import ClassicDemandTheory.AsymmetricCrossEffects

/-!
# Finite Hicks and Slutsky compensation

Kreps I, §11.1 and Figure 11.1, pp. 259–261. The old bundle remains affordable
under Slutsky compensation, and utility increases strictly exactly when that
bundle ceases to be optimal. Hicks compensation costs weakly less, with strict
inequality exactly when Slutsky compensation raises utility. The figure's A,
B and C are actual optimal bundles. A smooth utility witness realizes the
strict configuration after a rise in the second price. The book supplies no
utility formula for the drawing, so the witness is explicitly constructed here.

Despite differing finite compensation, Hicks and Slutsky demand derivatives
agree at the original price-income point, proved directly by the chain rule
and actual demand duality. No global unique demand assumption is added.
-/

namespace Kreps.ClassicDemandTheory
open ClassicalDemand ConsumerChoice Filter Topology

/-- The complete demand correspondence when new income exactly purchases the original bundle. -/
def SlutskyCompensatedDemand {k : ℕ} (u : (Fin k → ℝ) → ℝ)
    (x q : Fin k → ℝ) : Set (Fin k → ℝ) := walrasianDemand u q (q ⬝ᵥ x)

/-- A one-good price change changes the income needed to repurchase the old bundle by price
change times old quantity. -/
theorem slutsky_compensation_wealth {k : ℕ} {p x : Fin k → ℝ} {y t : ℝ}
    (hb : p ⬝ᵥ x = y) (i : Fin k) :
    (p + t • Pi.single i 1) ⬝ᵥ x = y + t * x i := by
  simp [add_dotProduct, smul_dotProduct, hb]

/-- Slutsky compensation weakly improves utility, strictly exactly when the original bundle is
no longer optimal. -/
theorem slutsky_compensation_utility {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {x q s : Fin k → ℝ} (hx : x ∈ nonnegOrthant k)
    (hs : s ∈ SlutskyCompensatedDemand u x q) :
    u x ≤ u s ∧ (u x < u s ↔ x ∉ SlutskyCompensatedDemand u x q) := by
  have hg := hs.2 x ⟨hx, le_rfl⟩
  refine ⟨hg, ?_⟩
  constructor
  · intro h hxopt
    exact not_lt_of_ge (hxopt.2 s hs.1) h
  · intro hn
    by_contra h
    have he := le_antisymm (le_of_not_gt h) hg
    exact hn ⟨⟨hx, le_rfl⟩, fun z hz => (hs.2 z hz).trans he.le⟩

/-- Hicks compensation costs weakly less, strictly exactly when the original bundle does not
minimize the new cost. -/
theorem hicks_compensation_le_slutsky {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    {x q h : Fin k → ℝ} (hx : x ∈ nonnegOrthant k)
    (hh : h ∈ hicksianDemand u q (u x)) :
    expenditure u q (u x) ≤ q ⬝ᵥ x ∧
      (expenditure u q (u x) < q ⬝ᵥ x ↔ x ∉ hicksianDemand u q (u x)) := by
  rw [expenditure_eq_of_mem hh]
  have he := hh.2 x ⟨hx, le_rfl⟩
  refine ⟨he, ?_⟩
  constructor
  · intro ht hxopt
    exact not_lt_of_ge (hxopt.2 h hh.1) ht
  · intro hn
    by_contra ht
    have heq := le_antisymm he (le_of_not_gt ht)
    exact hn ⟨⟨hx, le_rfl⟩, fun z hz => heq ▸ hh.2 z hz⟩

/-- With continuous locally nonsatiated utility, strictly higher Slutsky utility is equivalent
to strictly higher compensation cost. -/
theorem compensation_strict_iff {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {x q h s : Fin k → ℝ} (hq : StrictlyPositive q)
    (hux : u 0 ≤ u x) (hh : h ∈ hicksianDemand u q (u x))
    (hs : s ∈ SlutskyCompensatedDemand u x q) :
    expenditure u q (u x) < q ⬝ᵥ x ↔ u x < u s := by
  rw [expenditure_eq_of_mem hh]
  constructor
  · intro hcost
    obtain ⟨z, hz, hzb, hbetter⟩ := exists_better_affordable hl q hh.1.1 hcost
    have hg : u h < u z := (representsOn_utilityPref _ u).strict_iff hz hh.1.1 |>.mp hbetter
    exact hh.1.2.trans_lt (hg.trans_le (hs.2 z ⟨hz, hzb.le⟩))
  · intro hg
    obtain ⟨a, ha, ha1, hau⟩ := exp_exists_scale_down hu hs.1.1 hg
    have hne : s ≠ 0 := by intro he; rw [he] at hg; linarith
    have hpos := exp_dotProduct_pos hq hs.1.1 hne
    have hc := hh.2 (a • s) ⟨fun i => mul_nonneg ha.le (hs.1.1 i), hau.le⟩
    rw [dotProduct_smul, smul_eq_mul] at hc
    exact (hc.trans_lt (mul_lt_of_lt_one_left hpos ha1)).trans_le hs.1.2

/-- The actual Hicks and Slutsky compensated demand functions have the same derivative at the
original prices. -/
theorem compensated_derivatives_agree {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {d : DemandFunction k} {h : (Fin k → ℝ) → (Fin k → ℝ)}
    (hd : ∀ᶠ q : (Fin k → ℝ) × ℝ in 𝓝 (p, y),
      walrasianDemand u q.1 q.2 = {d q.1 q.2})
    (hh : ∀ᶠ q in 𝓝 p, hicksianDemand u q (indirectUtility u p y) = {h q})
    (hD : DifferentiableAt ℝ (Function.uncurry d) (p, y)) :
    fderiv ℝ (fun q => d q (q ⬝ᵥ d p y)) p = fderiv ℝ h p := by
  have hx : d p y ∈ walrasianDemand u p y := by rw [hd.self_of_nhds]; rfl
  have hb : p ⬝ᵥ d p y = y :=
    proposition_3_D_2_ii (representsOn_utilityPref _ u) hl hx
  have hm : HasFDerivAt (fun q => q ⬝ᵥ d p y) (dualityDotCLM (d p y)) p :=
    by
      convert (dualityDotCLM (d p y)).hasFDerivAt (x := p) using 1
      funext q
      rw [dualityDotCLM_apply]
      exact dotProduct_comm q (d p y)
  have hd' : HasFDerivAt (Function.uncurry d) (fderiv ℝ (Function.uncurry d) (p, y))
      (p, p ⬝ᵥ d p y) := by rw [hb]; exact hD.hasFDerivAt
  exact (hd'.comp p ((hasFDerivAt_id p).prodMk hm)).fderiv.trans
    (slutsky_equation_local hu hl hpy hd hh hD.hasFDerivAt).fderiv.symm

/-- Figure 11.1: actual bundles A and B are indifferent, C is strictly preferred, and the Hicks
budget is strictly smaller. -/
theorem figure_11_1 {k : ℕ} {u : (Fin k → ℝ) → ℝ}
    (hu : ContinuousOn u (nonnegOrthant k))
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p q A B C : Fin k → ℝ} {y : ℝ} (hy : 0 < y) (hq : StrictlyPositive q)
    (hA : A ∈ walrasianDemand u p y) (hB : B ∈ hicksianDemand u q (u A))
    (hC : C ∈ SlutskyCompensatedDemand u A q)
    (hchange : A ∉ SlutskyCompensatedDemand u A q) :
    u B = u A ∧ u A < u C ∧
      expenditure u q (u A) < q ⬝ᵥ A ∧
      B ∈ walrasianDemand u q (expenditure u q (u A)) := by
  obtain ⟨z, hz, hzb, hbetter⟩ := exists_better_affordable hl p
    (show (0 : Fin k → ℝ) ∈ nonnegOrthant k from fun _ => le_rfl)
    (show p ⬝ᵥ 0 < y by simpa using hy)
  have hg : u 0 < u z :=
    (representsOn_utilityPref _ u).strict_iff hz (fun _ => le_rfl) |>.mp hbetter
  have hu0 : u 0 < u A := hg.trans_le (hA.2 z ⟨hz, hzb.le⟩)
  have hgain := (slutsky_compensation_utility hA.1.1 hC).2.mpr hchange
  refine ⟨proposition_3_E_3_ii hu hq hu0.le hB, hgain,
    (compensation_strict_iff hu hl hq hu0.le hB hC).mpr hgain, ?_⟩
  rw [← equation_3_E_4_left (representsOn_utilityPref _ u) hu hl hq]
  · exact hB
  · exact hu0
  · exact ⟨A, hA.1.1, le_rfl⟩

/-- A smooth locally nonsatiated utility realizes the strict A–B–C configuration following a
second-price rise. -/
theorem figure_11_1_witness :
    let p : Fin 2 → ℝ := ![1, Real.exp 2]
    let q : Fin 2 → ℝ := ![1, Real.exp 3]
    let A : Fin 2 → ℝ := ![2, 1]
    A ∈ walrasianDemand asymmetricUtility p (2 + Real.exp 2) ∧
      p 1 < q 1 ∧ ∃ B C : Fin 2 → ℝ,
        B ∈ hicksianDemand asymmetricUtility q (asymmetricUtility A) ∧
        C ∈ SlutskyCompensatedDemand asymmetricUtility A q ∧
        asymmetricUtility B = asymmetricUtility A ∧
        asymmetricUtility A < asymmetricUtility C ∧
        expenditure asymmetricUtility q (asymmetricUtility A) < q ⬝ᵥ A := by
  dsimp only
  have hp : StrictlyPositive (![1, Real.exp 2] : Fin 2 → ℝ) := by
    intro i; fin_cases i <;> simp [Real.exp_pos]
  have hq : StrictlyPositive (![1, Real.exp 3] : Fin 2 → ℝ) := by
    intro i; fin_cases i <;> simp [Real.exp_pos]
  have hA0 : (![2, 1] : Fin 2 → ℝ) ∈ nonnegOrthant 2 := by
    intro i; fin_cases i <;> norm_num
  have hA : (![2, 1] : Fin 2 → ℝ) ∈
      walrasianDemand asymmetricUtility ![1, Real.exp 2] (2 + Real.exp 2) := by
    have h := asymmetricDemand_optimal hp (by rw [asymmetricDemand_base]; exact hA0)
    rw [h, asymmetricDemand_base]
    rfl
  have hcost : (![1, Real.exp 3] : Fin 2 → ℝ) ⬝ᵥ ![2, 1] = 2 + Real.exp 3 := by
    simp [dotProduct, Fin.sum_univ_two]
  let C := asymmetricDemand ![1, Real.exp 3] (2 + Real.exp 3)
  have hC0 : C ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · norm_num [C, asymmetricDemand]
    · change 0 ≤ (2 + Real.exp 3 - 1 * Real.log (Real.exp 3 / 1)) / Real.exp 3
      simp only [div_one, Real.log_exp, one_mul]
      apply div_nonneg _ (Real.exp_pos 3).le
      linarith [Real.one_le_exp (show (0 : ℝ) ≤ 3 by norm_num)]
  have hopt := asymmetricDemand_optimal hq hC0
  have hC : C ∈ SlutskyCompensatedDemand asymmetricUtility ![2, 1] ![1, Real.exp 3] := by
    unfold SlutskyCompensatedDemand
    rw [hcost, hopt]
    rfl
  have hchange : (![2, 1] : Fin 2 → ℝ) ∉
      SlutskyCompensatedDemand asymmetricUtility ![2, 1] ![1, Real.exp 3] := by
    unfold SlutskyCompensatedDemand
    rw [hcost, hopt]
    intro he
    have he0 := congrFun (Set.mem_singleton_iff.mp he) 0
    norm_num [asymmetricDemand] at he0
  have hu := asymmetricUtility_smooth.continuous.continuousOn (s := nonnegOrthant 2)
  obtain ⟨B, hB⟩ := exercise_3_E_3 hu hq ⟨![2, 1], hA0, le_rfl⟩
  have hf := figure_11_1 hu asymmetricUtility_locallyNonsatiated
    (by positivity : 0 < 2 + Real.exp 2) hq hA hB hC hchange
  exact ⟨hA, Real.exp_lt_exp.mpr (by norm_num), B, C, hB, hC, hf.1, hf.2.1, hf.2.2.1⟩

end Kreps.ClassicDemandTheory
