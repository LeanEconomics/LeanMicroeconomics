/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.DominanceBets

/-!
# No undominated mechanisms in the quasi-linear case

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.10 (pp. 193-194).

* `proposition_10_10`, `proposition_10_10_empty`: in the single unit auction problem on the space of
  all finite types every mechanism with a Bayesian equilibrium is dominated for the objective
  interim Pareto welfare. The dominating mechanism has the same allocation and the same revenue for
  every type vector. So the set of undominated mechanisms is empty, with and without the
  requirement that participation is voluntary.
* `proposition_10_11`, `proposition_10_11_empty`: the same for the objective revenue. The dominating
  mechanism keeps the allocation, and no type has a lower interim utility.
* `claim_10_10_other_problems`: the results hold for all quasi-linear problems, among them the
  public goods and the bilateral trade problem (p. 194).
* `claim_10_10_utility_unbounded`, `claim_10_10_fees_unbounded`: the interim utility of some types
  and the revenue at some type vectors can be raised by any amount (pp. 193-194).
* `claim_10_10_lump_sum`: without a restriction on the payments Proposition 10.10 is trivial.

**Departures.** The book assumes `N ≥ 3`; two agents suffice. It does not say that some agent
must have at least two payoff types; this is needed, since otherwise there is only one finite type
of each agent. In the auction problem we assume `lo < hi`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {Θ : ι → Type u} {A : Type*}

/-! ## Feasible mechanisms -/

/-- The direct mechanisms with transfers in which truth-telling is a Bayesian equilibrium. -/
def incentiveCompatibleMechanisms {T : ι → Type*} (u : ι → A → ((i : ι) → Θ i) → ℝ)
    (𝒯 : TypeSpace Θ T) : Set (DirectMechanism T (A × (ι → ℝ))) :=
  {G | IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T)}

/-- The direct mechanisms with transfers in which truth-telling is a Bayesian equilibrium and no
type expects a utility below zero. -/
def feasibleMechanisms {T : ι → Type*} (u : ι → A → ((i : ι) → Θ i) → ℝ)
    (𝒯 : TypeSpace Θ T) : Set (DirectMechanism T (A × (ι → ℝ))) :=
  {G | IsBayesianEquilibrium (quasiLinear u) 𝒯 G (truthful T) ∧
    ∀ i x, 0 ≤ interimUtility (quasiLinear u) 𝒯 G (truthful T) i x (dirac x)}

/-! ## All problems with quasi-linear utility -/

/-- Text on p. 194 (Börgers): interim Pareto welfare in any problem with quasi-linear utility, such
as the public goods or the bilateral trade problem. On the space of finite types let there be two
agents, one of them (`j`) with two payoff types. Then every mechanism with a Bayesian equilibrium
is dominated by a direct mechanism with the same lottery over alternatives and the same revenue
for every type vector. -/
theorem claim_10_10_other_problems {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j) {a a' : Θ j}
    (ha : a ≠ a') (u : ι → A → ((i : ι) → Θ i) → ℝ) {S : ι → Type*}
    (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile (FiniteType Θ) S)
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ) :
    ∃ G ∈ incentiveCompatibleMechanisms u (finiteTypes hΘ),
      RanksAbove (interimParetoWelfare (quasiLinear u)) (finiteTypes hΘ) G (truthful _) M σ ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k := by
  obtain ⟨x, y, h⟩ := finiteTypes_bettingCycle (hΘ := hΘ) hij ha
  obtain ⟨G, hG, hle, hx, -, hA, -, hrev, -⟩ :=
    exists_improvement finiteTypes_isLocallyFinite h hσ zero_le_one le_rfl zero_le_one
  have h1 : ∀ τ, interimParetoWelfare (quasiLinear u) _ (finiteTypes hΘ)
      (directOf (finiteTypes hΘ) M σ) τ ≤ interimParetoWelfare (quasiLinear u) _ (finiteTypes hΘ)
        (directOf (finiteTypes hΘ) G (truthful _)) τ := by
    intro τ k
    rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf]
    exact hle k (τ k)
  refine ⟨G, hG, ⟨h1, Function.update (fun k => ((finiteTypes hΘ).nonempty k).some) i (x true),
    Pi.lt_def.2 ⟨h1 _, i, ?_⟩⟩, hA, hrev rfl⟩
  rw [interimParetoWelfare_directOf, interimParetoWelfare_directOf, Function.update_self]
  refine lt_of_lt_of_eq ?_ (hx true).symm
  linarith

/-- Text on pp. 193-194 (Börgers): a designer who evaluates mechanisms by the expectations of the
agents can raise interim expected utility without limit. For every `K` there is a mechanism with the
same allocation and the same revenue in which no type is worse off and some type gains `K`. -/
theorem claim_10_10_utility_unbounded {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {a a' : Θ j} (ha : a ≠ a') (u : ι → A → ((i : ι) → Θ i) → ℝ) {S : ι → Type*}
    (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile (FiniteType Θ) S)
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ G ∈ incentiveCompatibleMechanisms u (finiteTypes hΘ),
      (∀ k z, interimUtility (quasiLinear u) (finiteTypes hΘ) M σ k z (σ k z) ≤
        interimUtility (quasiLinear u) (finiteTypes hΘ) G (truthful _) k z (dirac z)) ∧
      (∃ z, interimUtility (quasiLinear u) (finiteTypes hΘ) G (truthful _) i z (dirac z) =
        interimUtility (quasiLinear u) (finiteTypes hΘ) M σ i z (σ i z) + K) ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k := by
  obtain ⟨x, y, h⟩ := finiteTypes_bettingCycle (hΘ := hΘ) hij ha
  obtain ⟨G, hG, hle, hx, -, hA, -, hrev, -⟩ :=
    exists_improvement finiteTypes_isLocallyFinite h hσ hK le_rfl zero_le_one
  exact ⟨G, hG, hle, ⟨x true, by rw [hx]; ring⟩, hA, hrev rfl⟩

/-- Text on p. 194 (Börgers): the fees for arranging bets can be arbitrarily large. For every `K`
there is a mechanism with the same allocation in which no type has a lower interim utility, revenue
is not lower for any type vector, and revenue is higher by `K` for some type vector. -/
theorem claim_10_10_fees_unbounded {hΘ : ∀ i, Nonempty (Θ i)} {i j : ι} (hij : i ≠ j)
    {a a' : Θ j} (ha : a ≠ a') (u : ι → A → ((i : ι) → Θ i) → ℝ) {S : ι → Type*}
    (M : Mechanism S (A × (ι → ℝ))) (σ : StrategyProfile (FiniteType Θ) S)
    (hσ : IsBayesianEquilibrium (quasiLinear u) (finiteTypes hΘ) M σ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ G ∈ incentiveCompatibleMechanisms u (finiteTypes hΘ),
      (∀ k z, interimUtility (quasiLinear u) (finiteTypes hΘ) M σ k z (σ k z) ≤
        interimUtility (quasiLinear u) (finiteTypes hΘ) G (truthful _) k z (dirac z)) ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      (∀ τ, expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) ≤
        expect (G.outcome τ) fun o => ∑ k, o.2 k) ∧
      ∃ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) (fun o => ∑ k, o.2 k) + K := by
  obtain ⟨x, y, h⟩ := finiteTypes_bettingCycle (hΘ := hΘ) hij ha
  obtain ⟨G, hG, hle, -, -, hA, hrev, -, hτ⟩ := exists_improvement finiteTypes_isLocallyFinite h hσ
    hK (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨G, hG, hle, hA, hrev, Function.update (Function.update
    (fun k => ((finiteTypes hΘ).nonempty k).some) i (x true)) j (y true), ?_⟩
  rw [hτ _ true true (by rw [Function.update_of_ne hij, Function.update_self])
    (Function.update_self ..)]
  ring

/-- Without a restriction on the payments Proposition 10.10 holds for a simple reason, on every type
space and without bets: the designer pays one dollar more to every agent. Therefore the results
above say more: the dominating mechanism has the same revenue for every type vector. -/
theorem claim_10_10_lump_sum [Nonempty ι] {T : ι → Type*} {u : ι → A → ((i : ι) → Θ i) → ℝ}
    {𝒯 : TypeSpace Θ T} {G : DirectMechanism T (A × (ι → ℝ))}
    (hG : G ∈ incentiveCompatibleMechanisms u 𝒯) :
    ∃ G' ∈ incentiveCompatibleMechanisms u 𝒯,
      Dominates (interimParetoWelfare (quasiLinear u)) 𝒯 G' G := by
  let H : DirectMechanism T (ι → ℝ) := ⟨𝒯.nonempty, fun _ => dirac fun _ => -1⟩
  have hH : ∀ i x y, interimUtility (paymentUtility Θ) 𝒯 H (truthful T) i x (dirac y) = 1 := by
    intro i x y
    simp [interimUtility_truthful, H, paymentUtility]
  have h1 : ∀ τ i, interimParetoWelfare (quasiLinear u) _ 𝒯 G τ i <
      interimParetoWelfare (quasiLinear u) _ 𝒯 (withPayments G H) τ i := by
    intro τ i
    rw [interimParetoWelfare_eq, interimParetoWelfare_eq, interimUtility_withPayments, hH]
    linarith
  refine ⟨withPayments G H, withPayments_equilibrium hG ?_, fun τ i => (h1 τ i).le,
    fun i => (𝒯.nonempty i).some, Pi.lt_def.2 ⟨fun i => (h1 _ i).le, Classical.arbitrary ι, h1 _ _⟩⟩
  rw [isBayesianEquilibrium_iff_pure]
  intro i x y
  rw [show truthful T i x = dirac x from rfl, hH, hH]

/-! ## The single unit auction -/

/-- Utility in the single unit auction problem with private values: the alternative `some i` gives
the object to agent `i`, and `none` leaves it with the seller. The payoff type is the value. -/
noncomputable def unitAuctionUtility (V : ι → Set ℝ) (i : ι) (a : Option ι)
    (θ : (i : ι) → V i) : ℝ :=
  if a = some i then (θ i : ℝ) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem unitAuction_nonempty {lo hi : ℝ} (h : lo < hi) :
    ∀ i, Nonempty ((fun _ : ι => Set.Icc lo hi) i) := fun _ => ⟨⟨lo, le_rfl, h.le⟩⟩

/-- **Proposition 10.10** (Börgers, pp. 193-194). In the single unit auction problem with values in
`[lo, hi]` let the type space be the set of all finite types, and let there be at least two agents.
Every mechanism with a Bayesian equilibrium is dominated, for the objective interim Pareto welfare,
by a direct mechanism in which truth-telling is a Bayesian equilibrium, with the same allocation and
the same revenue for every type vector. -/
theorem proposition_10_10 [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) {S : ι → Type*}
    (M : Mechanism S (Option ι × (ι → ℝ)))
    (σ : StrategyProfile (FiniteType fun _ : ι => Set.Icc lo hi) S)
    (hσ : IsBayesianEquilibrium (quasiLinear (unitAuctionUtility _))
      (finiteTypes (unitAuction_nonempty h)) M σ) :
    ∃ G ∈ incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h)),
      RanksAbove (interimParetoWelfare (quasiLinear (unitAuctionUtility _)))
        (finiteTypes (unitAuction_nonempty h)) G (truthful _) M σ ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ τ, expect (G.outcome τ) (fun o => ∑ k, o.2 k) =
        expect (M.outcomeAt σ τ) fun o => ∑ k, o.2 k := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact claim_10_10_other_problems hij (a := ⟨lo, le_rfl, h.le⟩) (a' := ⟨hi, h.le, le_rfl⟩)
    (fun e => h.ne (congrArg Subtype.val e)) _ M σ hσ

/-- **Proposition 10.11** (Börgers, p. 194). In the single unit auction problem with values in
`[lo, hi]` let the type space be the set of all finite types, and let there be at least two agents.
Every mechanism with a Bayesian equilibrium is dominated, for the objective ex post revenue, by a
direct mechanism in which truth-telling is a Bayesian equilibrium, with the same allocation, and
in which no type has a lower interim utility. -/
theorem proposition_10_11 [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) {S : ι → Type*}
    (M : Mechanism S (Option ι × (ι → ℝ)))
    (σ : StrategyProfile (FiniteType fun _ : ι => Set.Icc lo hi) S)
    (hσ : IsBayesianEquilibrium (quasiLinear (unitAuctionUtility _))
      (finiteTypes (unitAuction_nonempty h)) M σ) :
    ∃ G ∈ incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h)),
      RanksAbove revenueWelfare (finiteTypes (unitAuction_nonempty h)) G (truthful _) M σ ∧
      (∀ τ, (G.outcome τ).map Prod.fst = (M.outcomeAt σ τ).map Prod.fst) ∧
      ∀ k z, interimUtility (quasiLinear (unitAuctionUtility _))
          (finiteTypes (unitAuction_nonempty h)) M σ k z (σ k z) ≤
        interimUtility (quasiLinear (unitAuctionUtility _))
          (finiteTypes (unitAuction_nonempty h)) G (truthful _) k z (dirac z) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨G, hG, hle, hA, hrev, τ, hτ⟩ := claim_10_10_fees_unbounded
    (hΘ := unitAuction_nonempty h) hij (a := ⟨lo, le_rfl, h.le⟩) (a' := ⟨hi, h.le, le_rfl⟩)
    (fun e => h.ne (congrArg Subtype.val e)) (unitAuctionUtility _) M σ hσ zero_le_one
  have h1 : ∀ τ, (directOf (finiteTypes (unitAuction_nonempty h)) G (truthful _)).outcome τ =
      G.outcome τ := fun τ => mixedOutcome_dirac G τ
  have h2 : ∀ τ, revenueWelfare _ (finiteTypes (unitAuction_nonempty h))
      (directOf (finiteTypes (unitAuction_nonempty h)) M σ) τ ≤
        revenueWelfare _ (finiteTypes (unitAuction_nonempty h))
          (directOf (finiteTypes (unitAuction_nonempty h)) G (truthful _)) τ := by
    intro τ _
    unfold revenueWelfare
    rw [h1]
    exact hrev τ
  refine ⟨G, hG, ⟨h2, τ, Pi.lt_def.2 ⟨h2 τ, (), ?_⟩⟩, hA, hle⟩
  unfold revenueWelfare
  rw [h1, hτ]
  exact lt_add_one _

/-- The mechanism which never sells the object is feasible, so the two sets of mechanisms in
`proposition_10_10_empty` and `proposition_10_11_empty` are not empty. -/
theorem unitAuction_feasible_nonempty {T : ι → Type*} {V : ι → Set ℝ}
    (𝒯 : TypeSpace (fun i => V i) T) : (feasibleMechanisms (unitAuctionUtility V) 𝒯).Nonempty := by
  refine ⟨⟨𝒯.nonempty, fun _ => dirac (none, 0)⟩, isBayesianEquilibrium_iff_pure.2 fun i x y => ?_,
    fun i x => ?_⟩
  · rw [show truthful T i x = dirac x from rfl, interimUtility_truthful, interimUtility_truthful]
  · rw [interimUtility_truthful]
    simp [quasiLinear, unitAuctionUtility]

/-- If every incentive-compatible mechanism is dominated by an incentive-compatible mechanism in
which no type is worse off, then there are no undominated mechanisms, whether participation is
voluntary or not. -/
theorem undominated_empty {T : ι → Type*} {κ : Type*}
    {u : ι → A → ((i : ι) → Θ i) → ℝ} {𝒯 : TypeSpace Θ T}
    (W : WelfareFunction Θ (A × (ι → ℝ)) κ)
    (h : ∀ G ∈ incentiveCompatibleMechanisms u 𝒯, ∃ G' ∈ incentiveCompatibleMechanisms u 𝒯,
      Dominates W 𝒯 G' G ∧ ∀ k z, interimUtility (quasiLinear u) 𝒯 G (truthful T) k z (dirac z) ≤
        interimUtility (quasiLinear u) 𝒯 G' (truthful T) k z (dirac z)) :
    undominatedMechanisms W 𝒯 (incentiveCompatibleMechanisms u 𝒯) = ∅ ∧
      undominatedMechanisms W 𝒯 (feasibleMechanisms u 𝒯) = ∅ := by
  constructor
  · refine Set.eq_empty_of_forall_notMem fun G hG => ?_
    obtain ⟨G', hG', hd, -⟩ := h G hG.1
    exact hG.2 G' hG' hd
  · refine Set.eq_empty_of_forall_notMem fun G hG => ?_
    obtain ⟨G', hG', hd, hle⟩ := h G hG.1.1
    exact hG.2 G' ⟨hG', fun k z => (hG.1.2 k z).trans (hle k z)⟩ hd

theorem directOf_truthful {T : ι → Type*} (𝒯 : TypeSpace Θ T) (G : DirectMechanism T A) :
    directOf 𝒯 G (truthful T) = G := by
  cases G
  exact congrArg (Mechanism.mk _) (funext fun τ => mixedOutcome_dirac _ τ)

/-- **Proposition 10.10** (Börgers, pp. 193-194) as printed: in the single unit auction problem on
the space of all finite types the set of undominated mechanisms is empty if the objective is interim
Pareto welfare. The first part is about all incentive-compatible direct mechanisms, the second one
about those in which participation is voluntary. By the revelation principle direct mechanisms
suffice; `proposition_10_10` is about all mechanisms. -/
theorem proposition_10_10_empty [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) :
    undominatedMechanisms (interimParetoWelfare (quasiLinear (unitAuctionUtility _)))
      (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h))) = ∅ ∧
    undominatedMechanisms (interimParetoWelfare (quasiLinear (unitAuctionUtility _)))
      (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (feasibleMechanisms (unitAuctionUtility _) (finiteTypes (unitAuction_nonempty h))) = ∅ := by
  refine undominated_empty _ fun G hG => ?_
  obtain ⟨G', hG', hd, -⟩ := proposition_10_10 h G _ hG
  unfold RanksAbove at hd
  rw [directOf_truthful, directOf_truthful] at hd
  refine ⟨G', hG', hd, fun k z => ?_⟩
  have h1 := hd.1 (Function.update (fun k =>
    ((finiteTypes (unitAuction_nonempty h)).nonempty k).some) k z) k
  rwa [interimParetoWelfare_eq, interimParetoWelfare_eq, Function.update_self] at h1

/-- **Proposition 10.11** (Börgers, p. 194) as printed: in the single unit auction problem on the
space of all finite types the set of undominated mechanisms is empty if the objective is ex post
revenue, whether participation has to be voluntary or not. -/
theorem proposition_10_11_empty [Nontrivial ι] {lo hi : ℝ} (h : lo < hi) :
    undominatedMechanisms revenueWelfare (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (incentiveCompatibleMechanisms (unitAuctionUtility _)
        (finiteTypes (unitAuction_nonempty h))) = ∅ ∧
    undominatedMechanisms revenueWelfare (finiteTypes (unitAuction_nonempty (ι := ι) h))
      (feasibleMechanisms (unitAuctionUtility _) (finiteTypes (unitAuction_nonempty h))) = ∅ := by
  refine undominated_empty _ fun G hG => ?_
  obtain ⟨G', hG', hd, -, hle⟩ := proposition_10_11 h G _ hG
  unfold RanksAbove at hd
  rw [directOf_truthful, directOf_truthful] at hd
  exact ⟨G', hG', hd, hle⟩

end Borgers.RobustDesign
