/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ClassicDemandTheory.Slutsky
import ClassicDemandTheory.RevealedPreference.RevealedChains

/-!
# Revealed preference for a demand function

Kreps I, Corollary 11.13 and Section 11.7, pp. 284–286. GARP uses exactly the
Chapter 4 cost-matrix and finite-chain definitions. Demand-system WARP and SARP
include zero income; their positive-income restrictions connect to the existing
compensated law of demand and negative-semidefinite Slutsky theorem.
-/

namespace Kreps.ClassicDemandTheory

open ClassicalDemand ConsumerChoice

variable {k : ℕ}

/-- **Section 11.7:** a chosen bundle reveals strict preference over a distinct affordable one. -/
def DemandRevealed (d : DemandFunction k) (x z : Fin k → ℝ) : Prop :=
  ∃ p y, StrictlyPositive p ∧ 0 ≤ y ∧ d p y = x ∧ z ∈ budgetSet p y ∧ z ≠ x

/-- **Section 11.7:** no two distinct bundles are directly revealed preferred to each other. -/
def DemandWARP (d : DemandFunction k) : Prop :=
  ∀ x z, DemandRevealed d x z → ¬DemandRevealed d z x

/-- **Section 11.7:** no nonempty finite chain of strict revealed comparisons is cyclic. -/
def DemandSARP (d : DemandFunction k) : Prop :=
  ∀ x, ¬Relation.TransGen (DemandRevealed d) x x

/-- Feasibility of a proposed demand function on the full nonnegative-income domain. -/
def DemandFeasible (d : DemandFunction k) : Prop :=
  ∀ p y, StrictlyPositive p → 0 ≤ y → d p y ∈ budgetSet p y

/-- A locally nonsatiated optimum strictly dominates every strictly affordable bundle. -/
theorem utility_strict_of_strict_budget {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    {p x z : Fin k → ℝ} {y : ℝ} (hx : x ∈ walrasianDemand u p y)
    (hz : z ∈ nonnegOrthant k) (hcost : p ⬝ᵥ z < y) : u z < u x := by
  obtain ⟨w, hw, hbw, huw⟩ := exists_better_affordable hl p hz hcost
  exact (lt_of_not_ge huw.2).trans_le (hx.2 w ⟨hw, hbw.le⟩)

/-- **Corollary 11.13:** every selection of utility-maximizing observations satisfies GARP.
The arbitrary index type includes every finite sample; nonsatiation is the only utility
regularity needed for this necessity direction. -/
theorem corollary_11_13 {I : Type*} {u : (Fin k → ℝ) → ℝ}
    (hl : LocallyNonsatiated (nonnegOrthant k) (utilityPref u))
    (p : I → Fin k → ℝ) (y : I → ℝ) (x : I → Fin k → ℝ)
    (hx : ∀ i, x i ∈ walrasianDemand u (p i) (y i)) :
    RevealedPreference.MatrixGARP (fun i j => p i ⬝ᵥ x j - y i) := by
  let C := fun i j => p i ⬝ᵥ x j - y i
  have hweak : ∀ {i j}, RevealedPreference.RevealedWeak C i j → u (x j) ≤ u (x i) := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @tail j l _ hjl ih =>
      exact ((hx j).2 (x l) ⟨(hx l).1.1, sub_nonpos.mp hjl⟩).trans ih
  intro i hi
  obtain ⟨a, b, hia, hab, hbi⟩ := hi
  have hstrict : u (x b) < u (x a) :=
    utility_strict_of_strict_budget hl (hx a) (hx b).1.1 (sub_lt_zero.mp hab)
  exact (lt_irrefl (u (x i))) ((hweak hbi).trans_lt (hstrict.trans_le (hweak hia)))

/-- Unique utility maximization turns a directly revealed comparison into strict utility. -/
theorem demandRevealed_utility_lt {u : (Fin k → ℝ) → ℝ} {d : DemandFunction k}
    (hd : ∀ p y, StrictlyPositive p → 0 ≤ y → walrasianDemand u p y = {d p y})
    {x z : Fin k → ℝ} (hxz : DemandRevealed d x z) : u z < u x := by
  obtain ⟨p, y, hp, hy, rfl, hz, hne⟩ := hxz
  have hchosen : d p y ∈ walrasianDemand u p y := by rw [hd p y hp hy]; rfl
  apply lt_of_le_of_ne (hchosen.2 z hz)
  intro heq
  have hzopt : z ∈ walrasianDemand u p y := ⟨hz, fun w hw => (hchosen.2 w hw).trans heq.ge⟩
  rw [hd p y hp hy] at hzopt
  exact hne hzopt

/-- **Section 11.7:** uniquely utility-maximizing demand satisfies SARP. -/
theorem demandSARP_of_unique_utility {u : (Fin k → ℝ) → ℝ} {d : DemandFunction k}
    (hd : ∀ p y, StrictlyPositive p → 0 ≤ y → walrasianDemand u p y = {d p y}) :
    DemandSARP d := by
  have hchain : ∀ {x z}, Relation.TransGen (DemandRevealed d) x z → u z < u x := by
    intro x z hxz
    induction hxz with
    | single h => exact demandRevealed_utility_lt hd h
    | tail _ h ih => exact (demandRevealed_utility_lt hd h).trans ih
  intro x hx
  exact (lt_irrefl (u x)) (hchain hx)

/-- **Section 11.7:** WARP is the two-step special case of SARP. -/
theorem demandWARP_of_demandSARP {d : DemandFunction k} (h : DemandSARP d) : DemandWARP d :=
  fun x _ hxz hzx => h x ((Relation.TransGen.single hxz).tail hzx)

/-- **Section 11.7:** feasible SARP demand is homogeneous of degree zero, including zero income. -/
theorem demandSARP_homogeneous {d : DemandFunction k} (hf : DemandFeasible d)
    (hs : DemandSARP d) {p : Fin k → ℝ} {y a : ℝ}
    (hp : StrictlyPositive p) (hy : 0 ≤ y) (ha : 0 < a) : d (a • p) (a * y) = d p y := by
  by_contra hn
  have hap : StrictlyPositive (a • p) := fun i => mul_pos ha (hp i)
  have hay := mul_nonneg ha.le hy
  have hb := hf (a • p) (a * y) hap hay
  rw [budgetSet_smul p y ha] at hb
  have h1 : DemandRevealed d (d p y) (d (a • p) (a * y)) :=
    ⟨p, y, hp, hy, rfl, hb, hn⟩
  have h2 : DemandRevealed d (d (a • p) (a * y)) (d p y) := by
    refine ⟨a • p, a * y, hap, hay, rfl, ?_, Ne.symm hn⟩
    rw [budgetSet_smul p y ha]
    exact hf p y hp hy
  exact demandWARP_of_demandSARP hs _ _ h1 h2

/-- The demand-system weak axiom implies its existing positive-income budget formulation. -/
theorem weakAxiom_of_demandWARP {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) : WeakAxiom d := by
  intro p y q z hpy hqz haff hne
  by_contra hn
  have h1 : DemandRevealed d (d p y) (d q z) :=
    ⟨p, y, hpy.1, hpy.2.le, rfl, ⟨(hf q z hqz.1 hqz.2.le).1, haff⟩, hne⟩
  have h2 : DemandRevealed d (d q z) (d p y) :=
    ⟨q, z, hqz.1, hqz.2.le, rfl,
      ⟨(hf p y hpy.1 hpy.2.le).1, le_of_not_gt hn⟩, Ne.symm hne⟩
  exact hw _ _ h1 h2

/-- **Section 11.7, p. 286:** WARP and Walras' law imply the finite compensated law of demand. -/
theorem demandWARP_compensated {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) (hW : WalrasLaw d) : CompensatedLawOfDemand d :=
  proposition_2_F_1_i hW (weakAxiom_of_demandWARP hf hw)

/-- **Section 11.7, p. 286:** the compensated income is positive for every positive new
price, so the finite weak and strict inequalities need no extra income premise. -/
theorem demandWARP_compensated_prices {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) (hW : WalrasLaw d) {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {q : Fin k → ℝ} (hq : StrictlyPositive q) :
    (q - p) ⬝ᵥ (d q (q ⬝ᵥ d p y) - d p y) ≤ 0 ∧
      (d p y ≠ d q (q ⬝ᵥ d p y) →
        (q - p) ⬝ᵥ (d q (q ⬝ᵥ d p y) - d p y) < 0) := by
  have hX : ValuesInOrthant d := fun p y h => (hf p y h.1 h.2.le).1
  exact demandWARP_compensated hf hw hW p y q hpy hq
    (compensatedWealth_pos hW hX hpy hq)

/-- **Section 11.7, p. 285:** the proposed repair also reveals strict preference when a
bundle is strictly affordable, even if it equals the chosen bundle. -/
def BudgetStrictRevealed (d : DemandFunction k) (x z : Fin k → ℝ) : Prop :=
  ∃ p y, StrictlyPositive p ∧ 0 ≤ y ∧ d p y = x ∧ z ∈ budgetSet p y ∧
    (z ≠ x ∨ p ⬝ᵥ z < y)

/-- The book's enlarged revealed relation prevents slack expenditure through its self-loops. -/
theorem budgetStrictRevealed_walras {d : DemandFunction k} (hf : DemandFeasible d)
    (ha : ∀ x, ¬Relation.TransGen (BudgetStrictRevealed d) x x)
    {p : Fin k → ℝ} {y : ℝ} (hp : StrictlyPositive p) (hy : 0 ≤ y) :
    p ⬝ᵥ d p y = y := by
  apply le_antisymm (hf p y hp hy).2
  by_contra hn
  have hlt : p ⬝ᵥ d p y < y := lt_of_not_ge hn
  exact ha (d p y) (Relation.TransGen.single
    ⟨p, y, hp, hy, rfl, hf p y hp hy, Or.inr hlt⟩)

/-- **Section 11.7, p. 286:** WARP and Walras' law imply a negative-semidefinite Slutsky matrix.
Homogeneity is not needed for this implication; no utility rationalization is assumed. -/
theorem demandWARP_slutsky_negSemidef {d : DemandFunction k} (hf : DemandFeasible d)
    (hw : DemandWARP d) (hW : WalrasLaw d) {p : Fin k → ℝ} {y : ℝ} (hpy : PWDomain p y)
    {D : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ)}
    (hD : HasFDerivAt (Function.uncurry d) D (p, y)) :
    NegSemidef (slutskyMatrix D (d p y)) :=
  proposition_2_F_2 hW (weakAxiom_of_demandWARP hf hw) hpy hD

end Kreps.ClassicDemandTheory
