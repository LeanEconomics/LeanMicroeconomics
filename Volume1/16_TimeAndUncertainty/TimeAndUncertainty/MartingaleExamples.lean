/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import TimeAndUncertainty.MartingalePricing
import TimeAndUncertainty.CallOptions

/-!
# Martingale examples and the full-support boundary

Kreps I, Problem 16.11, pp. 435–436. A viable bond-only market is incomplete
and admits many distributions. Adding an Arrow claim at price a in (0,1) gives
complete markets and the unique probabilities (a,1−a). All primitives, legitimate
portfolios, cash flows and completeness are proved for these concrete markets.

At a=0 the same claim is a free positive payoff, so viability fails. Nevertheless
the probability vector (0,1) satisfies every martingale equation. Thus merely
nonnegative probabilities cannot replace full support in the source assertion.
The boundary market still satisfies every security restriction of Assumption 16.5.
-/

namespace Kreps.TimeAndUncertainty

open Classical in
/-- A unit-price bond paying one at every terminal node of a finite event tree. -/
noncomputable def bondOnlyMarket {N : Type*} (T : EventTree N) : Securities N Unit where
  predecessor := T.predecessor
  trades := fun n _ => ¬ Terminal T n
  price := fun _ _ => 1
  dividend := fun n _ => if Terminal T n then 1 else 0

/-- The bond-only market satisfies every Problem 16.11 market hypothesis on a nontrivial
horizon. -/
theorem bondOnlyMarket_unitBond {N : Type*} (T : EventTree N)
    (hr : ¬ Terminal T T.root) : UnitBondMarket T (bondOnlyMarket T) () := by
  refine ⟨rfl, hr, fun _ _ => Iff.rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro n hn s
    simp [bondOnlyMarket, hn]
  · intro s
    simp [bondOnlyMarket, s.property]

/-- The bond's quote/dividend process is constantly one. -/
theorem bondOnlyMarket_process {N : Type*} (T : EventTree N) (n : N) (s : Unit) :
    securityProcess T (bondOnlyMarket T) s n = 1 := by
  classical
  by_cases hn : Terminal T n <;> simp [securityProcess, bondOnlyMarket, hn]

open Classical in
/-- Every full-support terminal distribution makes the bond process a martingale. -/
theorem bondOnlyMarket_martingale {N : Type*} [Fintype N] (T : EventTree N)
    {μ : TerminalState T → ℝ} (hp : ∀ s, 0 < μ s) (hm : ∑ s, μ s = 1) :
    MartingaleDistribution T (bondOnlyMarket T) μ := by
  refine ⟨hp, hm, ?_⟩
  intro n hn s
  simp only [bondOnlyMarket_process, mul_one]
  rw [terminalSum_successors T μ hn, div_self (terminalSum_positive T hp n).ne']

/-- The two noninitial nodes of the example are exactly its terminal states. -/
theorem twoTerminalTree_terminal (n : Fin 3) : Terminal twoTerminalTree n ↔ n ≠ 0 := by
  constructor
  · intro hn he
    subst n
    exact hn 1 ⟨root_mem_ancestry twoTerminalTree 1, by decide⟩
  · intro hn m hm
    have hd := strictDescendant_date_lt twoTerminalTree hm
    change (if n = 0 then 0 else 1) < (if m = 0 then 0 else 1) at hd
    rw [ite_eq_right hn] at hd
    split_ifs at hd <;> omega

/-- The literal two-state weight vector (a, 1−a), indexed by terminal contingencies. -/
def twoStateWeight (a : ℝ) (s : TerminalState twoTerminalTree) : ℝ :=
  if s.val = 1 then a else 1 - a

open Classical in
/-- The two terminal weights sum exactly to one. -/
theorem twoStateWeight_total (a : ℝ) : ∑ s : TerminalState twoTerminalTree,
    twoStateWeight a s = 1 := by
  unfold twoStateWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (Terminal twoTerminalTree)) (by simp)
    (fun m => if m = 1 then a else 1 - a), Finset.sum_filter]
  simp [twoTerminalTree_terminal, Fin.sum_univ_succ]

/-- Every interior probability parameter gives a bond-only martingale distribution. -/
theorem twoStateWeight_martingale {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    MartingaleDistribution twoTerminalTree (bondOnlyMarket twoTerminalTree) (twoStateWeight a) := by
  apply bondOnlyMarket_martingale twoTerminalTree _ (twoStateWeight_total a)
  intro s
  unfold twoStateWeight
  split_ifs
  · exact ha
  · linarith

/-- A concrete two-state bond-only market is economically viable. -/
theorem bondOnlyMarket_twoStates_viable : Viable (bondOnlyMarket twoTerminalTree) := by
  apply (problem_16_11_viability twoTerminalTree _
    (bondOnlyMarket_unitBond _ (by
      change ¬ Terminal twoTerminalTree 0
      simp [twoTerminalTree_terminal]))).mpr
  exact ⟨_, twoStateWeight_martingale (a := 1 / 2) (by norm_num) (by norm_num)⟩

/-- The viable bond-only market is incomplete, witnessed by two distinct full-support
distributions. -/
theorem bondOnlyMarket_twoStates_incomplete :
    Module.finrank ℝ (transferSpace (bondOnlyMarket twoTerminalTree)) ≠
      Fintype.card (Fin 3) - 1 := by
  intro hd
  have he := complete_martingaleDistribution_unique twoTerminalTree _
    (bondOnlyMarket_unitBond _ (by
      change ¬ Terminal twoTerminalTree 0
      simp [twoTerminalTree_terminal])) hd
    (twoStateWeight_martingale (a := 1 / 3) (by norm_num) (by norm_num))
    (twoStateWeight_martingale (a := 2 / 3) (by norm_num) (by norm_num))
  have hs := congrFun he ⟨1, (twoTerminalTree_terminal 1).mpr (by decide)⟩
  norm_num [twoStateWeight] at hs

/-- A unit bond and a claim paying one in the first terminal state only, quoted at a initially. -/
def twoStateBondArrow (a : ℝ) : Securities (Fin 3) (Fin 2) where
  predecessor := twoTerminalTree.predecessor
  trades := fun n _ => n = 0
  price := fun n s => if n = 0 then if s = 0 then 1 else a else 0
  dividend := fun n s => if n = 0 then 0 else if s = 0 then 1 else if n = 1 then 1 else 0

/-- The bond-plus-state-claim family satisfies all Problem 16.11 market hypotheses. -/
theorem twoStateBondArrow_unitBond (a : ℝ) :
    UnitBondMarket twoTerminalTree (twoStateBondArrow a) 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Terminal twoTerminalTree 0
    simp [twoTerminalTree_terminal]
  · intro n s
    simp [twoStateBondArrow, twoTerminalTree_terminal]
  · intro n hn s
    have he : n = 0 := by simpa [twoTerminalTree_terminal] using hn
    simp [twoStateBondArrow, he]
  · intro s
    have hs := (twoTerminalTree_terminal s.val).mp s.property
    simp [twoStateBondArrow, hs]
  · intro n hn
    have he : n = 0 := by simpa [twoTerminalTree_terminal] using hn
    simp [twoStateBondArrow, he]

/-- Every portfolio has the displayed root cost and two terminal cash flows. -/
theorem twoStateBondArrow_transfer (a : ℝ) (y : Fin 3 → Fin 2 → ℝ) :
    transfer (twoStateBondArrow a) y = ![-y 0 0 - a * y 0 1, y 0 0 + y 0 1, y 0 0] := by
  funext n
  fin_cases n <;> simp [transfer, inherited, twoStateBondArrow, twoTerminalTree,
    Fin.sum_univ_two]
  ring

/-- For 0<a<1, (1,a,1−a) are positive prices annihilating the attainable transfers. -/
theorem twoStateBondArrow_pricing {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ![1, a, 1 - a] ∈ PricingVectors (transferSpace (twoStateBondArrow a)) := by
  refine ⟨?_, ?_⟩
  · intro n
    fin_cases n <;> simp <;> linarith
  · intro x hx
    obtain ⟨y, _, rfl⟩ := (mem_transferSpace _ _).mp hx
    rw [twoStateBondArrow_transfer]
    simp [dotProduct, Fin.sum_univ_succ]
    ring

/-- Keeping each initial holding through maturity respects all trading restrictions. -/
theorem twoStateBondArrow_constant_legitimate (a : ℝ) (v : Fin 2 → ℝ) :
    Legitimate (twoStateBondArrow a) (fun _ => v) := by
  intro n s hn
  have he : n ≠ 0 := hn
  simp [inherited, twoStateBondArrow, twoTerminalTree, he]

/-- Explicit portfolios replicate both root-financed terminal claims, proving completeness. -/
theorem twoStateBondArrow_complete {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Module.finrank ℝ (transferSpace (twoStateBondArrow a)) = Fintype.card (Fin 3) - 1 := by
  apply lemma_16_10_sufficient (twoStateBondArrow_pricing ha hb) 0
  intro n hn
  fin_cases n
  · exact (hn rfl).elim
  · apply (mem_transferSpace _ _).mpr
    refine ⟨fun _ => ![0, 1], twoStateBondArrow_constant_legitimate a _, ?_⟩
    rw [twoStateBondArrow_transfer]
    funext m
    fin_cases m <;> simp [arrowTransfer]
  · apply (mem_transferSpace _ _).mpr
    refine ⟨fun _ => ![1, -1], twoStateBondArrow_constant_legitimate a _, ?_⟩
    rw [twoStateBondArrow_transfer]
    funext m
    fin_cases m <;> simp [arrowTransfer]
    ring

/-- A complete viable concrete market has exactly one full-support martingale distribution. -/
theorem twoStateBondArrow_unique_martingale {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃! μ, MartingaleDistribution twoTerminalTree (twoStateBondArrow a) μ :=
  (problem_16_11_completeness _ _ (twoStateBondArrow_unitBond a)
    (viable_of_pricing (twoStateBondArrow_pricing ha hb))).mp
      (twoStateBondArrow_complete ha hb)

/-- At price zero the first-state claim is an explicit arbitrage, so the market is not viable. -/
theorem twoStateBondArrow_zero_not_viable : ¬ Viable (twoStateBondArrow 0) := by
  intro hv
  have hno := noArbitrage_of_viable hv
  have hx : ![0, 1, 0] ∈ transferSpace (twoStateBondArrow 0) := by
    apply (mem_transferSpace _ _).mpr
    refine ⟨fun _ => ![0, 1], twoStateBondArrow_constant_legitimate 0 _, ?_⟩
    rw [twoStateBondArrow_transfer]
    norm_num
  have he := hno _ hx (by intro n; fin_cases n <;> norm_num)
  have h := congrFun he 1
  norm_num at h

open Classical in
/-- The two immediate successor cells at the root are exactly nodes one and two. -/
theorem twoTerminalTree_successor_sum (f : Fin 3 → ℝ) :
    (∑ q : ImmediateSuccessor twoTerminalTree 0, f q.val) = f 1 + f 2 := by
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun m => twoTerminalTree.predecessor m = some 0)) (by simp) f]
  simp [Finset.sum_filter, twoTerminalTree, Fin.sum_univ_succ]

open Classical in
/-- The conditional-mean equations hold with weights (a,1−a), including the zero-probability
boundary. -/
theorem twoStateBondArrow_martingale_equations (a : ℝ) :
    ∀ n, ¬ Terminal twoTerminalTree n → ∀ s,
      securityProcess twoTerminalTree (twoStateBondArrow a) s n =
        (∑ q : ImmediateSuccessor twoTerminalTree n,
          terminalSum twoTerminalTree (twoStateWeight a) q.val *
            securityProcess twoTerminalTree (twoStateBondArrow a) s q.val) /
          terminalSum twoTerminalTree (twoStateWeight a) n := by
  intro n hn s
  have he : n = 0 := by simpa [twoTerminalTree_terminal] using hn
  subst n
  have hroot : terminalSum twoTerminalTree (twoStateWeight a) 0 = 1 :=
    (terminalSum_at_root twoTerminalTree _).trans (twoStateWeight_total a)
  have h1 := (twoTerminalTree_terminal 1).mpr (by decide)
  have h2 := (twoTerminalTree_terminal 2).mpr (by decide)
  rw [twoTerminalTree_successor_sum (fun m => terminalSum twoTerminalTree (twoStateWeight a) m *
    securityProcess twoTerminalTree (twoStateBondArrow a) s m), hroot,
    terminalSum_at_terminal twoTerminalTree _ ⟨1, h1⟩,
    terminalSum_at_terminal twoTerminalTree _ ⟨2, h2⟩]
  fin_cases s <;> simp [securityProcess, twoTerminalTree_terminal, twoStateBondArrow,
    twoStateWeight]

open Classical in
/-- At a=0 the weights form a probability distribution but assign zero to the first possible
state. -/
theorem twoStateBondArrow_zero_probability :
    (∀ s : TerminalState twoTerminalTree, 0 ≤ twoStateWeight 0 s) ∧
      (∑ s : TerminalState twoTerminalTree, twoStateWeight 0 s) = 1 ∧
      twoStateWeight 0 ⟨1, (twoTerminalTree_terminal 1).mpr (by decide)⟩ = 0 := by
  refine ⟨?_, twoStateWeight_total 0, by norm_num [twoStateWeight]⟩
  intro s
  unfold twoStateWeight
  split_ifs <;> norm_num

/-- For an interior price the explicit weights are a full-support martingale distribution. -/
theorem twoStateBondArrow_distribution {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    MartingaleDistribution twoTerminalTree (twoStateBondArrow a) (twoStateWeight a) := by
  refine ⟨(twoStateWeight_martingale ha hb).1, twoStateWeight_total a, ?_⟩
  intro n hn s
  convert twoStateBondArrow_martingale_equations a n hn s using 1
  congr! 3

/-- The unique martingale probabilities are exactly the state claim's price and its complement. -/
theorem twoStateBondArrow_unique_exact {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (μ : TerminalState twoTerminalTree → ℝ) :
    MartingaleDistribution twoTerminalTree (twoStateBondArrow a) μ ↔ μ = twoStateWeight a := by
  constructor
  · intro hμ
    exact complete_martingaleDistribution_unique _ _ (twoStateBondArrow_unitBond a)
      (twoStateBondArrow_complete ha hb) hμ (twoStateBondArrow_distribution ha hb)
  · rintro rfl
    exact twoStateBondArrow_distribution ha hb

/-- The family, including its nonviable zero-price boundary, satisfies Assumption 16.5. -/
theorem twoStateBondArrow_bookSecurities (a : ℝ) :
    BookSecurities twoTerminalTree (twoStateBondArrow a) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n s
    fin_cases n <;> fin_cases s <;> norm_num [twoStateBondArrow]
  · intro n s hn
    change n = 0 at hn
    subst n
    exact ⟨1, root_mem_ancestry twoTerminalTree 1, by decide⟩
  · intro n s hn
    have hne : n ≠ 0 := by
      intro he
      simp [twoStateBondArrow, he] at hn
    exact ⟨0, ⟨root_mem_ancestry twoTerminalTree n, Ne.symm hne⟩, rfl⟩

end Kreps.TimeAndUncertainty
