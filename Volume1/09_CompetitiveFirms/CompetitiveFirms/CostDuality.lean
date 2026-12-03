/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import CompetitiveFirms.CandidateProfit
import CompetitiveFirms.InputCosts

/-!
# Cost representation and identification

Kreps, Proposition 9.24h–i, pp. 225–226. Nonnegative concave homogeneous candidates
produce actual minimizing inputs. Nonnegativity of supporting input vectors is derived
from nonnegativity of the candidate on the whole positive price domain.
-/

namespace Kreps.CompetitiveFirms

open ClassicalDemand ConsumerChoice
open scoped Pointwise

variable {k : ℕ}

/-- A supergradient of a nonnegative concave candidate cost has nonnegative coordinates. -/
theorem nonnegative_cost_supergradient {C : (Fin k → ℝ) → ℝ}
    (hC : ∀ p, StrictlyPositive p → 0 ≤ C p) {p g : Fin k → ℝ}
    (hp : StrictlyPositive p)
    (hg : ∀ q, StrictlyPositive q → C q ≤ C p + g ⬝ᵥ (q - p)) : 0 ≤ g := by
  intro i
  by_contra hi
  have hgi : g i < 0 := lt_of_not_ge hi
  let t : ℝ := (|C p| + 1) / (-g i)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hgi)
  have hq : StrictlyPositive (p + t • Pi.single i 1) := by
    intro j
    have hj : 0 ≤ (Pi.single i (1 : ℝ) : Fin k → ℝ) j := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hpj := hp j
    nlinarith
  have hbound := hg _ hq
  have hpos := hC _ hq
  rw [add_sub_cancel_left, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hbound
  have htval : t * g i = -(|C p| + 1) := by
    dsimp [t]
    field_simp [ne_of_lt hgi]
  rw [htval] at hbound
  linarith [le_abs_self (C p)]

/-- Proposition 9.24i: every nonnegative concave homogeneous cost candidate is attained
on its recovered closed convex comprehensive input set. -/
theorem proposition_9_24_i {C : (Fin k → ℝ) → ℝ}
    (hC : ∀ p, StrictlyPositive p → 0 ≤ C p)
    (hc : ConcaveOn ℝ (posPrices k) C) (hh : HD1OnPos C) :
    IsClosed (recoveredSet C) ∧ Convex ℝ (recoveredSet C) ∧
      (∀ x ∈ recoveredSet C, ∀ y, x ≤ y → y ∈ recoveredSet C) ∧
      ∀ p : Fin k → ℝ, StrictlyPositive p →
        (supportArgmin (recoveredSet C) p).Nonempty ∧ supportFn (recoveredSet C) p = C p := by
  refine ⟨isClosed_recoveredSet C, convex_recoveredSet C,
    fun _ hx _ hxy => recoveredSet_upward hx hxy, ?_⟩
  intro p hp
  obtain ⟨g, hg⟩ := integ_exists_supergradient hc
    (hc.continuousOn (relations_isOpen_strictlyPositive k)) hp
  have hneg : HD1OnPos (-C) := by
    intro q hq a ha
    simp only [Pi.neg_apply, hh q hq a ha, mul_neg]
  have hs : ∀ q, StrictlyPositive q → (-C) p + (-g) ⬝ᵥ (q - p) ≤ (-C) q := by
    intro q hq
    have h := hg q hq
    simp only [Pi.neg_apply, neg_dotProduct]
    linarith
  obtain ⟨heq, _⟩ := homogeneous_subgradient_linear hneg hp hs
  simp only [dotProduct_neg, Pi.neg_apply, neg_inj] at heq
  have hmem : g ∈ recoveredSet C := by
    refine ⟨nonnegative_cost_supergradient hC hp hg, fun q hq => ?_⟩
    have h := hg q hq
    rw [dotProduct_sub, dotProduct_comm g p, heq, dotProduct_comm g q] at h
    linarith
  have hmin : g ∈ supportArgmin (recoveredSet C) p :=
    ⟨hmem, fun x hx => heq ▸ hx.2 p hp⟩
  exact ⟨⟨g, hmin⟩, (supportFn_eq_of_mem_argmin hmin).trans heq⟩

/-- The comprehensive convex hull used in Proposition 9.24h. -/
def ComprehensiveHull (V : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {x | ∃ y ∈ convexHull ℝ V, y ≤ x}

/-- Sign reversal relates the input comprehensive hull to the output disposal hull. -/
theorem comprehensiveHull_eq_neg (V : Set (Fin k → ℝ)) :
    ComprehensiveHull V = -FreeDisposalHull (-V) := by
  ext x
  simp only [Set.mem_neg, FreeDisposalHull, ComprehensiveHull, Set.mem_ofPred_eq,
    convexHull_neg, Set.mem_neg]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨-y, by simpa using hy, neg_le_neg hyx⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨-y, hy, by simpa using neg_le_neg hxy⟩

/-- Closing the comprehensive hull commutes with the same sign reversal. -/
theorem closed_comprehensiveHull_eq_neg (V : Set (Fin k → ℝ)) :
    closure (ComprehensiveHull V) = -ClosedFreeDisposalHull (-V) := by
  rw [comprehensiveHull_eq_neg, ← neg_closure]
  rfl

/-- A comprehensive hull of nonnegative inputs and its closure stay nonnegative. -/
theorem nonnegative_closed_comprehensiveHull {V : Set (Fin k → ℝ)}
    (hV : NonnegativeInputs V) : NonnegativeInputs (closure (ComprehensiveHull V)) := by
  apply closure_minimal _ isClosed_Ici
  rintro x ⟨y, hy, hyx⟩
  have hy0 : 0 ≤ y := convexHull_min hV (convex_Ici (0 : Fin k → ℝ)) hy
  exact hy0.trans hyx

/-- Negating a nonnegative input set gives finite profit at positive prices. -/
theorem finitePositiveProfit_neg_inputs {V : Set (Fin k → ℝ)} (hV : NonnegativeInputs V) :
    FinitePositiveProfit (-V) := by
  intro p hp
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : 0 ≤ -z := hV hz
  have hn := dot_nonneg_of_nonneg (fun i => (hp i).le) hz0
  rw [dotProduct_neg] at hn
  linarith

/-- Profit of the sign-reversed input set is the negative of its real cost. -/
theorem profit_neg_inputs (V : Set (Fin k → ℝ)) (p : Fin k → ℝ) :
    profit (-V) p = -supportFn V p := by
  rw [profit_eq_neg_supportFn, neg_neg]

/-- Proposition 9.24h: closing the comprehensive convex hull preserves every positive-price cost. -/
theorem proposition_9_24_h_value {V : Set (Fin k → ℝ)} (hV : NonnegativeInputs V)
    (hne : V.Nonempty) {p : Fin k → ℝ} (hp : StrictlyPositive p) :
    supportFn (closure (ComprehensiveHull V)) p = supportFn V p := by
  have hne' : (-V).Nonempty := hne.neg
  have hHne : (ClosedFreeDisposalHull (-V)).Nonempty :=
    hne'.mono (subset_closedFreeDisposalHull (-V))
  have hb := finitePositiveProfit_neg_inputs hV p hp
  have heq := profitFn_closedFreeDisposalHull (-V) (fun i => (hp i).le)
  have hbH : BddAbove ((fun z => p ⬝ᵥ z) '' ClosedFreeDisposalHull (-V)) := by
    apply profitFn_lt_top_iff.mp
    rw [heq]
    exact profitFn_lt_top_iff.mpr hb
  rw [profitFn_eq_coe hHne hbH, profitFn_eq_coe hne' hb] at heq
  have heqr : profit (ClosedFreeDisposalHull (-V)) p = profit (-V) p := EReal.coe_injective heq
  rw [profit_neg_inputs] at heqr
  rw [closed_comprehensiveHull_eq_neg, ← neg_neg (supportFn (-ClosedFreeDisposalHull (-V)) p),
    ← profit_eq_neg_supportFn, heqr, neg_neg]

/-- Proposition 9.24h: positive-price costs identify the closed comprehensive hull. -/
theorem proposition_9_24_h_identification {V W : Set (Fin k → ℝ)}
    (hV : NonnegativeInputs V) (hW : NonnegativeInputs W) (hneV : V.Nonempty) (hneW : W.Nonempty) :
    closure (ComprehensiveHull V) = closure (ComprehensiveHull W) ↔
      ∀ p : Fin k → ℝ, StrictlyPositive p → supportFn V p = supportFn W p := by
  constructor
  · intro heq p hp
    rw [← proposition_9_24_h_value hV hneV hp, heq, proposition_9_24_h_value hW hneW hp]
  · intro heq
    rw [closed_comprehensiveHull_eq_neg, closed_comprehensiveHull_eq_neg]
    congr 1
    apply closedFreeDisposalHull_eq_of_positive_profit (p₀ := 1)
    · intro p hp
      rw [profitFn_eq_coe hneV.neg (finitePositiveProfit_neg_inputs hV p hp),
        profitFn_eq_coe hneW.neg (finitePositiveProfit_neg_inputs hW p hp),
        profit_neg_inputs, profit_neg_inputs, heq p hp]
    · exact fun _ => one_pos
    · exact profitFn_lt_top_iff.mpr (finitePositiveProfit_neg_inputs hV 1 (fun _ => one_pos))

end Kreps.CompetitiveFirms
