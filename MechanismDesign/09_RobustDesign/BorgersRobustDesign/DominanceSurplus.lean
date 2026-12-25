/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.DominanceUnbounded

/-!
# Undominated mechanisms for the ex post sum of utilities

Börgers, *An Introduction to the Theory of Mechanism Design*, end of Section 10.10 (p. 195): the
betting arguments do not affect a designer whose objective is the ex post sum of utilities.

* `surplusWelfare`: the sum of the utilities of the agents and of the transfers which the designer
  receives. `claim_10_10_surplus_transfers`: it does not depend on the transfers.
* `claim_10_10_surplus`: with private values and finitely many alternatives there is, on every type
  space, an incentive-compatible mechanism which is undominated for this objective. It is the
  mechanism of Groves in which each agent receives the sum of the utilities of the others.
* `claim_10_10_surplus_auction`: so there is no analogue of Propositions 10.10 and 10.11 in the
  single unit auction problem, whether participation has to be voluntary or not.
* `claim_10_10_agents_sum`: the transfers to the designer have to be counted. If welfare is the sum
  of the utilities of the agents alone, every mechanism is dominated, by a lump-sum payment.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)

universe u v w

variable {ι : Type v} [Fintype ι] {Θ : ι → Type u} {A : Type w}

/-- The ex post sum of utilities (Börgers, p. 195): the sum of the utilities of the agents and of
the transfers which the designer receives. The transfers cancel, so only the alternative counts. -/
noncomputable def surplusWelfare (u : ι → A → ((i : ι) → Θ i) → ℝ) :
    WelfareFunction.{w} Θ (A × (ι → ℝ)) Unit :=
  fun _ 𝒯 G τ _ => expect (G.outcome τ) fun o => ∑ i, u i o.1 (𝒯.payoffTypes τ)

variable {T : ι → Type w}

/-- Text on p. 195 (Börgers): the sum of the utilities is not affected by monetary transfers. The
sum of the utilities of the agents, with their payments, and of the revenue is the sum of the
utilities from the alternative. -/
theorem claim_10_10_surplus_transfers (u : ι → A → ((i : ι) → Θ i) → ℝ) (𝒯 : TypeSpace Θ T)
    (G : DirectMechanism T (A × (ι → ℝ))) (τ : (i : ι) → T i) :
    ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G τ i + revenueWelfare _ 𝒯 G τ () =
      surplusWelfare u _ 𝒯 G τ () := by
  simp only [exPostParetoWelfare, revenueWelfare, surplusWelfare]
  rw [← expect_sum, ← expect_add]
  refine congrArg _ (funext fun o => ?_)
  simp only [quasiLinear, Finset.sum_sub_distrib, sub_add_cancel]

variable [DecidableEq ι]

/-- Text on p. 195 (Börgers): the bets do not matter if the objective is the ex post sum of
utilities. With private values and finitely many alternatives there is on every type space an
incentive-compatible direct mechanism `G` which no other direct mechanism dominates. If some
alternative `a₀` gives utility zero to all agents, `G` satisfies the participation constraints. -/
theorem claim_10_10_surplus [Finite A] [Nonempty A] {u : ι → A → ((i : ι) → Θ i) → ℝ}
    (hu : ∀ i a θ θ', θ i = θ' i → u i a θ = u i a θ') (𝒯 : TypeSpace Θ T) :
    ∃ G ∈ incentiveCompatibleMechanisms u 𝒯,
      (∀ G' : DirectMechanism T (A × (ι → ℝ)), ¬ Dominates (surplusWelfare u) 𝒯 G' G) ∧
      ((∃ a₀, ∀ i θ, u i a₀ θ = 0) → G ∈ feasibleMechanisms u 𝒯) := by
  classical
  choose q hq using fun θ : (i : ι) → Θ i => Finite.exists_max fun a => ∑ i, u i a θ
  let G : DirectMechanism T (A × (ι → ℝ)) := ⟨𝒯.nonempty, fun τ => dirac (q (𝒯.payoffTypes τ),
    fun i => -∑ j ∈ Finset.univ.erase i, u j (q (𝒯.payoffTypes τ)) (𝒯.payoffTypes τ))⟩
  -- the utility of an agent who reports `y` is the surplus at the alternative which is chosen
  have hU : ∀ i x y, interimUtility (quasiLinear u) 𝒯 G (truthful T) i x (dirac y) =
      expect (𝒯.belief i x) fun η => ∑ j, u j (q (𝒯.payoffTypes (combine i y η)))
        (𝒯.payoffTypes (combine i x η)) := by
    intro i x y
    rw [interimUtility_truthful]
    refine congrArg _ (funext fun η => ?_)
    simp only [G, expect_dirac, quasiLinear, sub_neg_eq_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => hu j _ _ _ ?_)
    have hji := Finset.ne_of_mem_erase hj
    rw [TypeSpace.payoffTypes_apply, TypeSpace.payoffTypes_apply, combine_ne _ _ _ hji,
      combine_ne _ _ _ hji]
  have hG : G ∈ incentiveCompatibleMechanisms u 𝒯 := by
    refine isBayesianEquilibrium_iff_pure.2 fun i x y => ?_
    rw [show truthful T i x = dirac x from rfl, hU, hU]
    exact expect_mono fun η _ => hq _ _
  refine ⟨G, hG, ?_, fun ⟨a₀, h0⟩ => ⟨hG, fun i x => ?_⟩⟩
  · rintro G' ⟨-, τ, hτ⟩
    obtain ⟨-, ⟨⟩, h⟩ := Pi.lt_def.1 hτ
    refine absurd h (not_lt.2 ?_)
    simp only [surplusWelfare, G, expect_dirac]
    exact (expect_mono fun o _ => hq (𝒯.payoffTypes τ) o.1).trans_eq (expect_const _ _)
  · rw [hU, ← expect_const (𝒯.belief i x) 0]
    refine expect_mono fun η _ => ?_
    refine le_of_eq_of_le ?_ (hq _ a₀)
    simp only [h0, Finset.sum_const_zero]

/-- Text on p. 195 (Börgers): in the single unit auction problem there is no analogue of
Propositions 10.10 and 10.11 for the ex post sum of utilities. On every type space the set of
undominated mechanisms is not empty, whether participation has to be voluntary or not. -/
theorem claim_10_10_surplus_auction {V : ι → Set ℝ} {T : ι → Type v}
    (𝒯 : TypeSpace (fun i => V i) T) :
    (undominatedMechanisms (surplusWelfare (unitAuctionUtility V)) 𝒯
      (incentiveCompatibleMechanisms (unitAuctionUtility V) 𝒯)).Nonempty ∧
    (undominatedMechanisms (surplusWelfare (unitAuctionUtility V)) 𝒯
      (feasibleMechanisms (unitAuctionUtility V) 𝒯)).Nonempty := by
  obtain ⟨G, hG, hd, hf⟩ := claim_10_10_surplus (u := unitAuctionUtility V)
    (fun i a θ θ' h => by simp only [unitAuctionUtility, h]) 𝒯
  exact ⟨⟨G, hG, fun G' _ => hd G'⟩, ⟨G, hf ⟨none, fun i θ => by simp [unitAuctionUtility]⟩,
    fun G' _ => hd G'⟩⟩

/-- The claim on p. 195 (Börgers) that the sum of the utilities is not affected by transfers needs
that the transfers to the designer are counted. If welfare is the sum of the utilities of the agents
alone, then on every type space every incentive-compatible mechanism is dominated by one in which
the designer pays one dollar more to every agent. -/
theorem claim_10_10_agents_sum [Nonempty ι] {u : ι → A → ((i : ι) → Θ i) → ℝ}
    {𝒯 : TypeSpace Θ T} {G : DirectMechanism T (A × (ι → ℝ))}
    (hG : G ∈ incentiveCompatibleMechanisms u 𝒯) :
    ∃ G' ∈ incentiveCompatibleMechanisms u 𝒯,
      Dominates (fun _ 𝒯 G τ (_ : Unit) => ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G τ i)
        𝒯 G' G := by
  let G' : DirectMechanism T (A × (ι → ℝ)) :=
    ⟨𝒯.nonempty, fun τ => (G.outcome τ).map fun o => (o.1, fun i => o.2 i - 1)⟩
  have h1 : ∀ i (θ : (i : ι) → Θ i) τ, expect (G'.outcome τ) (fun o => quasiLinear u i o θ) =
      expect (G.outcome τ) (fun o => quasiLinear u i o θ) + 1 := by
    intro i θ τ
    simp only [G', expect_map]
    rw [← expect_const (G.outcome τ) 1, ← expect_add]
    refine congrArg _ (funext fun o => ?_)
    simp only [quasiLinear, expect_const]
    ring
  have h2 : ∀ τ, ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G τ i <
      ∑ i, exPostParetoWelfare (quasiLinear u) _ 𝒯 G' τ i := fun τ =>
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
      simp only [exPostParetoWelfare, h1]
      linarith
  refine ⟨G', isBayesianEquilibrium_iff_pure.2 fun i x y => ?_, fun τ _ => (h2 τ).le,
    fun i => (𝒯.nonempty i).some, Pi.lt_def.2 ⟨fun _ => (h2 _).le, (), h2 _⟩⟩
  have h3 := isBayesianEquilibrium_iff_pure.1 hG i x y
  rw [show truthful T i x = dirac x from rfl, interimUtility_truthful,
    interimUtility_truthful] at h3 ⊢
  simp only [h1, expect_add, expect_const]
  linarith

end Borgers.RobustDesign
