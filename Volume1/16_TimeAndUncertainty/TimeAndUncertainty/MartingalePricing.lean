/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.TreeConditioning
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Equivalent martingale probabilities and completeness

Kreps I, Problem 16.11, pp. 435–436. Positive state prices normalize to a
probability distribution; the unit bond identifies each node's state price with
its terminal subtree mass. Conversely, the one-step martingale equations imply
the present-value pricing identities and hence economic viability. Uniqueness is
equivalent to the existing transfer-space dimension condition under viability.

Full support is explicit, as required by the term equivalent martingale measure.
All securities trade before maturity, matching the exercise's use of their quotes
at every nonterminal contingency. The horizon is nontrivial. The Mathlib PMF
bridge proves total mass one and equality of all real weights. No probability,
spanning, or completeness conclusion is assumed in the primitive wrappers.
-/

namespace Kreps.TimeAndUncertainty

variable {N S : Type*}

/-- Problem 16.11 primitives: a nontrivial finite horizon, trading at all nonterminal nodes,
terminal-only dividends, and a unit-price unit-payoff bond. -/
structure UnitBondMarket (T : EventTree N) (A : Securities N S) (bond : S) : Prop where
  predecessor : A.predecessor = T.predecessor
  nontrivial : ¬ Terminal T T.root
  trades : ∀ n s, A.trades n s ↔ ¬ Terminal T n
  dividends : ∀ n, ¬ Terminal T n → ∀ s, A.dividend n s = 0
  bond_dividend : ∀ s : TerminalState T, A.dividend s.val bond = 1
  bond_price : ∀ n, ¬ Terminal T n → A.price n bond = 1

open Classical in
/-- The security value process is its quote before maturity and its dividend at maturity. -/
noncomputable def securityProcess (T : EventTree N) (A : Securities N S) (s : S) (n : N) : ℝ :=
  if Terminal T n then A.dividend n s else A.price n s

open Classical in
/-- A full-support probability vector whose security processes satisfy the exact one-step
conditional-mean equations. -/
def MartingaleDistribution [Fintype N] (T : EventTree N) (A : Securities N S)
    (μ : TerminalState T → ℝ) : Prop :=
  (∀ s, 0 < μ s) ∧ (∑ s, μ s) = 1 ∧
    ∀ n, ¬ Terminal T n → ∀ s, securityProcess T A s n =
      (∑ q : ImmediateSuccessor T n, terminalSum T μ q.val * securityProcess T A s q.val) /
        terminalSum T μ n

variable [Fintype N] [Fintype S]

/-- The unit bond forces every node state price to equal the total terminal state prices below
it. -/
theorem unitBond_pricing_mass (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) (n : N) :
    π n = terminalSum T (fun s => π s.val) n := by
  classical
  by_cases hn : Terminal T n
  · exact (terminalSum_at_terminal T (fun s => π s.val) ⟨n, hn⟩).symm
  · have he := lemma_16_11a_formula T A hA.predecessor hπ ((hA.trades n bond).mpr hn)
    rw [hA.bond_price n hn, presentValuePrice,
      futureDividendValue_terminal T A hA.dividends π hn bond] at he
    simp only [hA.bond_dividend, mul_one] at he
    simpa only [one_mul] using (eq_div_iff (hπ.1 n).ne').mp he

/-- Normalize positive state prices by their root value to obtain a full-support martingale
distribution. -/
theorem pricing_martingaleDistribution (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) {π : N → ℝ}
    (hπ : π ∈ PricingVectors (transferSpace A)) :
    MartingaleDistribution T A (fun s => π s.val / π T.root) := by
  classical
  let μ : TerminalState T → ℝ := fun s => π s.val / π T.root
  have hp : ∀ s, 0 < μ s := fun s => div_pos (hπ.1 s.val) (hπ.1 T.root)
  have hmass (n : N) : terminalSum T μ n = π n / π T.root := by
    rw [terminalSum_div, ← unitBond_pricing_mass T A hA hπ]
  refine ⟨hp, ?_, ?_⟩
  · rw [← terminalSum_at_root T μ, hmass, div_self (hπ.1 T.root).ne']
  · intro n hn s
    apply (harmonic_iff_terminal_conditional T hp (securityProcess T A s)).mpr ?_ n hn
    intro m
    by_cases hm : Terminal T m
    · rw [terminalSum_at_terminal T _ ⟨m, hm⟩, terminalSum_at_terminal T _ ⟨m, hm⟩]
      exact (mul_div_cancel_left₀ _ (hp ⟨m, hm⟩).ne').symm
    · have he := lemma_16_11a_formula T A hA.predecessor hπ ((hA.trades m s).mpr hm)
      rw [presentValuePrice, futureDividendValue_terminal T A hA.dividends π hm s] at he
      have hsum : terminalSum T (fun t => μ t * securityProcess T A s t.val) m =
          terminalSum T (fun t => π t.val * A.dividend t.val s) m / π T.root := by
        rw [← terminalSum_div]
        congr 1
        funext t
        simp only [μ, securityProcess, ite_eq_left t.property]
        ring
      rw [hsum, hmass, div_div_div_cancel_right₀ (hπ.1 T.root).ne']
      simpa only [securityProcess, ite_eq_right hm] using he

/-- Conditional masses from a martingale distribution are positive state prices annihilating all
legitimate transfers. -/
theorem martingaleDistribution_pricing (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) {μ : TerminalState T → ℝ}
    (hμ : MartingaleDistribution T A μ) :
    (fun n => terminalSum T μ n) ∈ PricingVectors (transferSpace A) := by
  classical
  apply presentValue_pricing T A hA.predecessor (terminalSum_positive T hμ.1)
  intro n s hn
  have hnt := (hA.trades n s).mp hn
  have he := (harmonic_iff_terminal_conditional T hμ.1 (securityProcess T A s)).mp
    (fun m hm => hμ.2.2 m hm s) n
  rw [presentValuePrice, futureDividendValue_terminal T A hA.dividends _ hnt s]
  have hsum : terminalSum T (fun t => terminalSum T μ t.val * A.dividend t.val s) n =
      terminalSum T (fun t => μ t * securityProcess T A s t.val) n := by
    congr 1
    funext t
    rw [terminalSum_at_terminal]
    simp [securityProcess, t.property]
  rw [hsum]
  simpa only [securityProcess, ite_eq_right hnt] using he

/-- Problem 16.11, first assertion (pp. 435–436): economic viability is equivalent to a full-
support martingale distribution. -/
theorem problem_16_11_viability (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) :
    Viable A ↔ ∃ μ : TerminalState T → ℝ, MartingaleDistribution T A μ := by
  constructor
  · intro hv
    obtain ⟨π, hπ⟩ := pricing_exists_of_noArbitrage _ (noArbitrage_of_viable hv)
    exact ⟨_, pricing_martingaleDistribution T A hA hπ⟩
  · rintro ⟨μ, hμ⟩
    let : Nonempty N := ⟨T.root⟩
    exact viable_of_pricing (martingaleDistribution_pricing T A hA hμ)

omit [Fintype S] in
/-- Complete markets force any two positive pricing vectors to be proportional, by attainable
Arrow transfers. -/
theorem complete_pricing_proportional {M : Submodule ℝ (N → ℝ)} {π σ : N → ℝ}
    (hπ : π ∈ PricingVectors M) (hσ : σ ∈ PricingVectors M)
    (hd : Module.finrank ℝ M = Fintype.card N - 1) (root : N) :
    σ = (σ root / π root) • π := by
  classical
  funext n
  have he := hσ.2 _ (lemma_16_10_necessary hπ hd root n)
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    mul_one] at he
  change σ n = (σ root / π root) * π n
  rw [sub_eq_zero] at he
  rw [he]
  ring

omit [Fintype S] in
/-- Proportionality of all positive pricing vectors implies the original transfer-space
completeness condition. -/
theorem complete_of_pricing_proportional {M : Submodule ℝ (N → ℝ)} {π : N → ℝ}
    (hπ : π ∈ PricingVectors M) (root : N)
    (hprop : ∀ σ ∈ PricingVectors M, σ = (σ root / π root) • π) :
    Module.finrank ℝ M = Fintype.card N - 1 := by
  classical
  apply lemma_16_10_sufficient hπ root
  intro n _
  apply (proposition_16_8c_membership ⟨π, hπ⟩ _).mpr
  intro σ hσ
  rw [hprop σ hσ]
  simp only [arrowTransfer, dotProduct_sub, dotProduct_smul, dotProduct_single,
    Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hπ.1 root).ne']
  ring

/-- In complete markets, normalization removes the sole degree of freedom in positive state
prices. -/
theorem complete_martingaleDistribution_unique (T : EventTree N) (A : Securities N S)
    {bond : S} (hA : UnitBondMarket T A bond)
    (hd : Module.finrank ℝ (transferSpace A) = Fintype.card N - 1)
    {μ ν : TerminalState T → ℝ}
    (hμ : MartingaleDistribution T A μ) (hν : MartingaleDistribution T A ν) : μ = ν := by
  classical
  have he := complete_pricing_proportional (martingaleDistribution_pricing T A hA hμ)
    (martingaleDistribution_pricing T A hA hν) hd T.root
  have hm : terminalSum T μ T.root = 1 := (terminalSum_at_root T μ).trans hμ.2.1
  have hn : terminalSum T ν T.root = 1 := (terminalSum_at_root T ν).trans hν.2.1
  rw [hm, hn, div_self one_ne_zero, one_smul] at he
  funext s
  have hs := congrFun he s.val
  simpa only [terminalSum_at_terminal] using hs.symm

/-- Problem 16.11, second assertion: a unique full-support martingale distribution implies
complete markets; viability follows from its existence. -/
theorem unique_martingaleDistribution_complete (T : EventTree N) (A : Securities N S)
    {bond : S} (hA : UnitBondMarket T A bond)
    (hu : ∃! μ : TerminalState T → ℝ, MartingaleDistribution T A μ) :
    Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 := by
  classical
  obtain ⟨μ, hμ, hu⟩ := hu
  let π := fun n => terminalSum T μ n
  have hp := martingaleDistribution_pricing T A hA hμ
  have hroot : π T.root = 1 := (terminalSum_at_root T μ).trans hμ.2.1
  apply complete_of_pricing_proportional hp T.root
  intro σ hσ
  have he := hu _ (pricing_martingaleDistribution T A hA hσ)
  funext n
  have hmass := congrArg (fun f => terminalSum T f n) he
  rw [terminalSum_div, ← unitBond_pricing_mass T A hA hσ] at hmass
  change σ n = (σ T.root / π T.root) * π n
  rw [hroot, div_one]
  change σ n = σ T.root * terminalSum T μ n
  rw [← hmass]
  exact (mul_div_cancel₀ _ (hσ.1 T.root).ne').symm

/-- Under viability, completeness is equivalent to uniqueness of the full-support martingale
distribution. -/
theorem problem_16_11_completeness (T : EventTree N) (A : Securities N S) {bond : S}
    (hA : UnitBondMarket T A bond) (hv : Viable A) :
    Module.finrank ℝ (transferSpace A) = Fintype.card N - 1 ↔
      ∃! μ : TerminalState T → ℝ, MartingaleDistribution T A μ := by
  constructor
  · intro hd
    obtain ⟨μ, hμ⟩ := (problem_16_11_viability T A hA).mp hv
    exact ⟨μ, hμ, fun ν hν => complete_martingaleDistribution_unique T A hA hd hν hμ⟩
  · exact unique_martingaleDistribution_complete T A hA

open Classical in
/-- The real probability vector as a Mathlib probability mass function, with total mass one
proved. -/
noncomputable def martingalePMF (T : EventTree N) (A : Securities N S)
    {μ : TerminalState T → ℝ} (hμ : MartingaleDistribution T A μ) : PMF (TerminalState T) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (μ s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => (hμ.1 s).le), hμ.2.1]
    exact ENNReal.ofReal_one)

omit [Fintype S] in
/-- The Mathlib PMF preserves every real probability exactly. -/
theorem martingalePMF_real (T : EventTree N) (A : Securities N S)
    {μ : TerminalState T → ℝ} (hμ : MartingaleDistribution T A μ) (s : TerminalState T) :
    (martingalePMF T A hμ s).toReal = μ s :=
  ENNReal.toReal_ofReal (hμ.1 s).le

omit [Fintype S] in
/-- Every terminal state belongs to the Mathlib PMF support. -/
theorem martingalePMF_full_support (T : EventTree N) (A : Securities N S)
    {μ : TerminalState T → ℝ} (hμ : MartingaleDistribution T A μ) :
    (martingalePMF T A hμ).support = Set.univ := by
  ext s
  simp [martingalePMF, ne_of_gt (ENNReal.ofReal_pos.mpr (hμ.1 s))]

end Kreps.TimeAndUncertainty
