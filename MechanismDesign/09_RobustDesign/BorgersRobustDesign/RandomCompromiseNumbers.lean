/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobustDesign.RandomCompromiseDominates

/-!
# The example in the proofs of Propositions 10.13 and 10.15

Börgers, *An Introduction to the Theory of Mechanism Design*, pp. 199-201. Candidates `a = 0`,
`b = 1`, `c = 2`. Player 1 has the utilities `1, η, 0` and player 2 the utilities `0, η, 1`; the
payoff types are common certainty. Player 1 accepts `{a, b}` and player 2 accepts `{c, b}`.

* `claim_10_11_agreement_outcome`: the outcome is `b` for sure.
* `claim_10_11_agreement_preferred_iff`, `claim_10_11_agreement_equilibrium_iff`: both players
  prefer `b` to random dictatorship exactly if `η > max p (1 - p)`, and the strategies are an
  equilibrium exactly if `η ≥ max p (1 - p)`. The book asks only for `η > 1 / 2`; this is not enough
  (`claim_10_11_agreement_printed_false`), and for `p = 0` and `p = 1` no `η` is large enough
  (`claim_10_11_agreement_degenerate`).
* `claim_10_11_agreement_equity`: ex post equity is one half for `b`, and zero for random
  dictatorship.
* The cases in the proof of Proposition 10.15: `claim_10_11_common_best`,
  `claim_10_11_common_worst`, `claim_10_11_top_is_bottom`; two printed statements which are false:
  `claim_10_11_half_printed_false`, `claim_10_11_zero_welfare_printed_false`.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb)

/-! ## The payoff types -/

/-- The utility function with the values `x, y, z` for the candidates `a, b, c`. -/
def threeUtility (x y z : ℝ) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) : StrictUtility (Fin 3) :=
  ⟨![x, y, z], by
    intro i j hij
    obtain ⟨h1, h2, h3⟩ := h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- The payoff types `θ₁*(η)` and `θ₂*(η)` (Börgers, p. 199). -/
def agreementPayoffs (η : ℝ) (h0 : 0 < η) (h1 : η < 1) : (_ : Fin 2) → StrictUtility (Fin 3) :=
  ![threeUtility 1 η 0 ⟨h1.ne', one_ne_zero, h0.ne'⟩,
    threeUtility 0 η 1 ⟨h0.ne, zero_ne_one, h1.ne⟩]

/-- A type space in which the payoff types `v` are common certainty. -/
noncomputable abbrev certaintySpace (v : (_ : Fin 2) → StrictUtility (Fin 3)) :
    TypeSpace (fun _ : Fin 2 => StrictUtility (Fin 3)) fun _ => Fin 1 := singletonSpace v

/-- Payoff types are utility functions. -/
def ownUtility : (i : Fin 2) → StrictUtility (Fin 3) → StrictUtility (Fin 3) := fun _ v => v

/-- The strategies with the sets `E i` of acceptable candidates and true rankings. -/
noncomputable def listProfile (v : (_ : Fin 2) → StrictUtility (Fin 3))
    (E : Fin 2 → {D : Finset (Fin 3) // D.Nonempty}) :
    StrategyProfile (fun _ : Fin 2 => Fin 1) fun _ => CompromiseStrategy (Fin 3) :=
  fun i _ => dirac (E i, rankingOf (v i).1 (v i).2)

/-- The sets `{a, b}` and `{c, b}` (Börgers, p. 199). -/
def agreementSets : Fin 2 → {D : Finset (Fin 3) // D.Nonempty} :=
  ![⟨{0, 1}, Finset.insert_nonempty _ _⟩, ⟨{2, 1}, Finset.insert_nonempty _ _⟩]

variable {η p : ℝ}

/-- The best candidate of a utility function on three candidates. -/
theorem bestOf_eq {v : StrictUtility (Fin 3)} {x : Fin 3} (h : ∀ y, v.1 y ≤ v.1 x) :
    bestOf v.1 = x := (eq_bestOf v.2 h).symm

theorem best_first (h0 : 0 < η) (h1 : η < 1) : bestOf (agreementPayoffs η h0 h1 0).1 = 0 := by
  refine bestOf_eq fun y => ?_
  fin_cases y <;> simp [agreementPayoffs, threeUtility, h1.le]

theorem best_second (h0 : 0 < η) (h1 : η < 1) : bestOf (agreementPayoffs η h0 h1 1).1 = 2 := by
  refine bestOf_eq fun y => ?_
  fin_cases y <;> simp [agreementPayoffs, threeUtility, h1.le]

/-- In the example every dictator chooses `b`. -/
theorem pick_agreement (v : (_ : Fin 2) → StrictUtility (Fin 3)) (j : Fin 2) :
    pick (fun i => (agreementSets i, rankingOf (v i).1 (v i).2)) j = 1 := by
  have hag : ∀ x, x ∈ agreed (fun i => (agreementSets i, rankingOf (v i).1 (v i).2)) ↔ x = 1 := by
    intro x
    rw [mem_agreed, Fin.forall_fin_two]
    change x ∈ ({0, 1} : Finset (Fin 3)) ∧ x ∈ ({2, 1} : Finset (Fin 3)) ↔ _
    fin_cases x <;> decide
  exact (hag _).1 (pick_mem_agreed ⟨1, (hag 1).2 rfl⟩ j)

/-- **The outcome of the example** (Börgers, p. 199): `b` is chosen for sure. -/
theorem claim_10_11_agreement_outcome (v : (_ : Fin 2) → StrictUtility (Fin 3))
    (P : Lottery (Fin 2)) (τ : Fin 2 → Fin 1) :
    (compromise P).outcomeAt (listProfile v agreementSets) τ = dirac 1 := by
  rw [outcomeAt_of_dirac (σ := listProfile v agreementSets)
    (s := fun i => (agreementSets i, rankingOf (v i).1 (v i).2)) fun _ => rfl]
  refine lottery_ext_expect fun f => ?_
  rw [expect_compromise, expect_dirac]
  exact (expect_congr fun j _ => by rw [pick_agreement]).trans (expect_const _ _)

/-- Expected utility in the example. -/
theorem agreement_utility (h0 : 0 < η) (h1 : η < 1) (P : Lottery (Fin 2)) (i : Fin 2) :
    interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (compromise P) (listProfile (agreementPayoffs η h0 h1) agreementSets) i 0
      (listProfile (agreementPayoffs η h0 h1) agreementSets i 0) = η := by
  rw [interimUtility_voting_self]
  simp only [claim_10_11_agreement_outcome, expect_dirac, expect_const]
  change (agreementPayoffs η h0 h1 i).1 1 = η
  fin_cases i <;> rfl

/-- Expected utility from random dictatorship in the example: `p` for player 1 and `1 - p` for
player 2. -/
theorem agreement_dictatorship (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 2) :
    interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (dictatorship (bookWeights p hp0 hp1))
      (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) i 0
      (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1)) i 0) =
        ![p, 1 - p] i := by
  rw [interimUtility_dictatorship]
  simp only [expect_bookWeights]
  change expect _ (fun _ => p * (agreementPayoffs η h0 h1 i).1 (bestOf
    (agreementPayoffs η h0 h1 0).1) + (1 - p) * (agreementPayoffs η h0 h1 i).1 (bestOf
    (agreementPayoffs η h0 h1 1).1)) = _
  rw [expect_const, best_first, best_second]
  fin_cases i <;> simp [agreementPayoffs, threeUtility]

/-- **A claim in the proof of Proposition 10.13, corrected** (Börgers, p. 199). Both players
strictly prefer the outcome `b` to `p`-random dictatorship exactly if `η > max p (1 - p)`. -/
theorem claim_10_11_agreement_preferred_iff (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (∀ i, interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
        (dictatorship (bookWeights p hp0 hp1))
        (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) i 0
        (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1)) i 0) <
      interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
        (compromise (bookWeights p hp0 hp1))
        (listProfile (agreementPayoffs η h0 h1) agreementSets) i 0
        (listProfile (agreementPayoffs η h0 h1) agreementSets i 0)) ↔ max p (1 - p) < η := by
  simp only [agreement_utility, agreement_dictatorship, Fin.forall_fin_two, max_lt_iff]
  rfl

/-- **A claim in the proof of Proposition 10.13, corrected** (Börgers, p. 199). The strategies
`{a, b}` and `{c, b}` with true rankings are a Bayesian equilibrium exactly if
`η ≥ max p (1 - p)`. -/
theorem claim_10_11_agreement_equilibrium_iff (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    IsBayesianEquilibrium (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (compromise (bookWeights p hp0 hp1))
      (listProfile (agreementPayoffs η h0 h1) agreementSets) ↔ max p (1 - p) ≤ η := by
  constructor
  · intro h
    have ht : IsTruthfulProfile ownUtility (certaintySpace (agreementPayoffs η h0 h1))
        (listProfile (agreementPayoffs η h0 h1) agreementSets) := by
      intro i x s hs
      rw [listProfile, mem_support_dirac] at hs
      subst hs
      refine ⟨?_, rfl⟩
      change bestOf (agreementPayoffs η h0 h1 i).1 ∈ (agreementSets i).1
      fin_cases i
      · change bestOf (agreementPayoffs η h0 h1 0).1 ∈ ({0, 1} : Finset (Fin 3))
        rw [best_first]; decide
      · change bestOf (agreementPayoffs η h0 h1 1).1 ∈ ({2, 1} : Finset (Fin 3))
        rw [best_second]; decide
    have h2 := fun i => claim_10_11_truthful_interim h ht i 0
    simp only [agreement_utility, agreement_dictatorship] at h2
    exact max_le (h2 0) (h2 1)
  · intro h
    obtain ⟨h2, h3⟩ := max_le_iff.1 h
    rw [isBayesianEquilibrium_iff_pure]
    intro i x s
    obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [agreement_utility, interimUtility_certain (Z := fun _ => 0)
      (t := fun i => (agreementSets i, rankingOf (agreementPayoffs η h0 h1 i).1
        (agreementPayoffs η h0 h1 i).2)) rfl fun _ _ => rfl]
    fin_cases i
    · refine expect_pick_le (agreementPayoffs η h0 h1 1).2 (k := 1) rfl ?_ ?_ ?_ ?_
      · intro x hx
        change x ∈ ({2, 1} : Finset (Fin 3)) at hx
        change (agreementPayoffs η h0 h1 0).1 x ≤ η
        fin_cases x
        · exact absurd hx (by decide)
        · exact le_rfl
        · exact h0.le
      · rw [best_second]; rfl
      · intro x
        change (agreementPayoffs η h0 h1 0).1 x ≤ 1
        fin_cases x <;> simp [agreementPayoffs, threeUtility, h1.le]
      · change 1 - (1 - p) ≤ η
        linarith
    · refine expect_pick_le (agreementPayoffs η h0 h1 0).2 (k := 0) rfl ?_ ?_ ?_ ?_
      · intro x hx
        change x ∈ ({0, 1} : Finset (Fin 3)) at hx
        change (agreementPayoffs η h0 h1 1).1 x ≤ η
        fin_cases x
        · exact h0.le
        · exact le_rfl
        · exact absurd hx (by decide)
      · rw [best_first]; rfl
      · intro x
        change (agreementPayoffs η h0 h1 1).1 x ≤ 1
        fin_cases x <;> simp [agreementPayoffs, threeUtility, h1.le]
      · exact h3

/-- **The printed condition `1/2 < η < 1` is not enough** (Börgers, p. 199). For `p = 9/10` and
`η = 3/5` the strategies of the proof are not an equilibrium, and player 1 prefers random
dictatorship to `b`. -/
theorem claim_10_11_agreement_printed_false :
    ∃ (p η : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 < η) (h1 : η < 1), 1 / 2 < η ∧
      ¬ IsBayesianEquilibrium (votingUtility ownUtility)
        (certaintySpace (agreementPayoffs η h0 h1)) (compromise (bookWeights p hp0.le hp1.le))
        (listProfile (agreementPayoffs η h0 h1) agreementSets) ∧
      interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
          (compromise (bookWeights p hp0.le hp1.le))
          (listProfile (agreementPayoffs η h0 h1) agreementSets) 0 0
          (listProfile (agreementPayoffs η h0 h1) agreementSets 0 0) <
        interimUtility (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
          (dictatorship (bookWeights p hp0.le hp1.le))
          (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) 0 0
          (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1)) 0 0) := by
  refine ⟨9 / 10, 3 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [claim_10_11_agreement_equilibrium_iff]
    norm_num
  · rw [agreement_utility, agreement_dictatorship]
    norm_num

/-- For `p = 0` and `p = 1`, which Proposition 10.15 includes, the strategies of the proof are not
an equilibrium for any `η < 1` (Börgers, p. 200). -/
theorem claim_10_11_agreement_degenerate (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p = 0 ∨ p = 1) :
    ¬ IsBayesianEquilibrium (votingUtility ownUtility) (certaintySpace (agreementPayoffs η h0 h1))
      (compromise (bookWeights p hp0 hp1))
      (listProfile (agreementPayoffs η h0 h1) agreementSets) := by
  rw [claim_10_11_agreement_equilibrium_iff, max_le_iff]
  rintro ⟨h2, h3⟩
  rcases hp with rfl | rfl <;> linarith

/-- **The types of the example in the space of finite types** (Börgers, p. 199): the finite types
with common certainty of the payoff types `v` form a belief-closed subset with one type of each
player. It is minimal: no other belief-closed subset with at least one type is contained in it. -/
theorem claim_10_11_minimal_closed {Θ : Fin 2 → Type*} (hΘ : ∀ i, Nonempty (Θ i))
    (v : (i : Fin 2) → Θ i) :
    (finiteTypes hΘ).IsBeliefClosed (fun i => {toFiniteType (singletonSpace v) i 0}) ∧
      ∀ D : (i : Fin 2) → Set (FiniteType Θ i), (finiteTypes hΘ).IsBeliefClosed D →
        (∀ i, D i ⊆ {toFiniteType (singletonSpace v) i 0}) → (∃ i, (D i).Nonempty) →
          D = fun i => {toFiniteType (singletonSpace v) i 0} := by
  have h1 : (fun i => Set.range (toFiniteType (singletonSpace v) i)) =
      fun i => {toFiniteType (singletonSpace v) i 0} := by
    funext i
    ext y
    rw [Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_one]
    exact eq_comm
  refine ⟨h1 ▸ isBeliefClosed_range (singletonSpace v), fun D hD hsub ⟨i, y, hy⟩ => ?_⟩
  have h2 : ∀ j, toFiniteType (singletonSpace v) j 0 ∈ D j := by
    intro j
    obtain rfl := hsub i hy
    by_cases hj : j = i
    · subst hj; exact hy
    · have h3 := (TypeSpace.isBeliefClosed_iff _).1 hD i _ hy
        (fun k => toFiniteType (singletonSpace v) k 0) (by
          rw [finiteTypes_belief]
          exact mem_support_map.2 ⟨fun _ => 0, mem_support_dirac.2 rfl, rfl⟩) ⟨j, hj⟩
      exact h3
  funext j
  exact Set.Subset.antisymm (hsub j) (Set.singleton_subset_iff.2 (h2 j))

/-- The assumptions of the voting model (Börgers, p. 195) can be satisfied: if the payoff types are
the utility functions without ties, every such utility function belongs to a payoff type. So the
Propositions 10.12-10.15 apply to this model. -/
theorem voting_model_instance :
    (∀ _ : Fin 2, Nonempty (StrictUtility (Fin 3))) ∧
      ∀ i, Function.Surjective (ownUtility i) :=
  ⟨fun _ => ⟨threeUtility 2 1 0 (by norm_num)⟩, fun _ v => ⟨v, rfl⟩⟩

/-! ## Ex post equity in the example -/

/-- **Ex post equity in the example** (Börgers, p. 200): the welfare of the outcome `b` is one half,
and the welfare of random dictatorship is zero. The book prints the value 1 for random
dictatorship. -/
theorem claim_10_11_agreement_equity (h0 : 0 < η) (h1 : η < 1) (P : Lottery (Fin 2))
    (τ : Fin 2 → Fin 1) :
    expect ((compromise P).outcomeAt (listProfile (agreementPayoffs η h0 h1) agreementSets) τ)
        (equityOf fun i => (agreementPayoffs η h0 h1 i).1) = 1 / 2 ∧
      expect ((dictatorship P).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace (agreementPayoffs η h0 h1))) τ)
        (equityOf fun i => (agreementPayoffs η h0 h1 i).1) = 0 := by
  constructor
  · rw [claim_10_11_agreement_outcome, expect_dirac]
    refine equityOf_eq_half (i := 0) (fun h => ?_) fun i h => ?_
    · have h2 : (1 : ℝ) ≤ η := h 0
      linarith
    · fin_cases i
      · have h2 : η ≤ 0 := h 2
        linarith
      · have h2 : η ≤ 0 := h 0
        linarith
  · rw [expect_dictatorship]
    refine (expect_congr fun j _ => ?_).trans (expect_const _ 0)
    change equityOf _ (bestOf (agreementPayoffs η h0 h1 j).1) = 0
    fin_cases j
    · refine equityOf_eq_zero (fun i => (agreementPayoffs η h0 h1 i).2) (i := 1) ?_
      change IsWorstCandidate _ (bestOf (agreementPayoffs η h0 h1 0).1)
      rw [best_first]
      intro y
      fin_cases y <;> simp [agreementPayoffs, threeUtility, h0.le]
    · refine equityOf_eq_zero (fun i => (agreementPayoffs η h0 h1 i).2) (i := 0) ?_
      change IsWorstCandidate _ (bestOf (agreementPayoffs η h0 h1 1).1)
      rw [best_second]
      intro y
      fin_cases y <;> simp [agreementPayoffs, threeUtility, h0.le]

/-- The set `{a, b}` which is printed for player 2 (Börgers, p. 200) is a misprint for `{c, b}`: if
both players accept `{a, b}` and report their true rankings, player 1 as the dictator chooses
`a`. -/
theorem claim_10_11_printed_sets_false (h0 : 0 < η) (h1 : η < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (τ : Fin 2 → Fin 1) :
    (compromise (bookWeights p hp0.le hp1)).outcomeAt (listProfile (agreementPayoffs η h0 h1)
      fun _ => ⟨{0, 1}, Finset.insert_nonempty _ _⟩) τ ≠ dirac 1 := by
  intro h
  have h2 := congrArg (fun μ => expect μ (fun x => if x = (0 : Fin 3) then (1 : ℝ) else 0)) h
  rw [outcomeAt_of_dirac (σ := listProfile (agreementPayoffs η h0 h1)
    fun _ => ⟨{0, 1}, Finset.insert_nonempty _ _⟩) (s := fun i =>
      ((⟨{0, 1}, Finset.insert_nonempty _ _⟩ : {D : Finset (Fin 3) // D.Nonempty}),
        rankingOf (agreementPayoffs η h0 h1 i).1 (agreementPayoffs η h0 h1 i).2))
    fun _ => rfl] at h2
  simp only [expect_compromise, expect_bookWeights, expect_dirac] at h2
  set s : Fin 2 → CompromiseStrategy (Fin 3) := fun i => (⟨{0, 1}, Finset.insert_nonempty _ _⟩,
    rankingOf (agreementPayoffs η h0 h1 i).1 (agreementPayoffs η h0 h1 i).2)
  have h3 : pick s 0 = 0 := by
    have h4 : (0 : Fin 3) ∈ agreed s := mem_agreed.2 fun i => by
      change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); decide
    refine pick_eq (by rwa [choiceSet_of_nonempty ⟨_, h4⟩]) fun y _ => ?_
    change (agreementPayoffs η h0 h1 0).1 y ≤ (agreementPayoffs η h0 h1 0).1 0
    fin_cases y <;> simp [agreementPayoffs, threeUtility, h1.le]
  rw [h3] at h2
  simp only [↓reduceIte, mul_one, one_ne_zero] at h2
  have h5 : 0 ≤ (1 - p) * if pick s 1 = 0 then (1 : ℝ) else 0 :=
    mul_nonneg (by linarith) (by split_ifs <;> norm_num)
  linarith

/-! ## The cases of the proof of Proposition 10.15 -/

variable {ι : Type*} {Θ T : ι → Type*} {C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
  [Nontrivial C] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {σ : StrategyProfile T fun _ => CompromiseStrategy C}

omit [Fintype C] [Nontrivial C] in
/-- A mechanism which satisfies positive unanimity elects a common best candidate for sure. -/
theorem outcomeAt_of_common_best {S : ι → Type*} {M : Mechanism S C} {σ : StrategyProfile T S}
    (h : PositiveUnanimity U 𝒯 M σ) {τ : (i : ι) → T i} {x : C}
    (hx : ∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) : M.outcomeAt σ τ = dirac x := by
  classical
  have h1 := h τ x hx
  rw [← expect_single] at h1
  refine eq_dirac_of_support fun y hy => ?_
  by_contra hne
  have h2 := expect_lt (f := fun y => if y = x then (1 : ℝ) else 0) (g := fun _ => 1)
    (fun z _ => by split_ifs <;> norm_num) hy (by simp [hne])
  rw [h1, expect_const] at h2
  exact lt_irrefl _ h2

/-- **First case** (Börgers, p. 201): if all agents like the same candidate best, both mechanisms
choose him with probability one, and ex post equity is one. -/
theorem claim_10_11_common_best (ht : IsTruthfulProfile U 𝒯 σ) (P : Lottery ι)
    {τ : (i : ι) → T i} {x : C} (hx : ∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) :
    (compromise P).outcomeAt σ τ = dirac x ∧
      (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ = dirac x ∧
      equityOf (fun i => typeUtility U 𝒯 i (τ i)) x = 1 := by
  refine ⟨outcomeAt_of_common_best (truthful_positiveUnanimity ht) hx, ?_, equityOf_eq_one hx⟩
  refine lottery_ext_expect fun f => ?_
  rw [expect_dictatorship, expect_dirac]
  refine (expect_congr fun j _ => ?_).trans (expect_const _ _)
  rw [← eq_bestOf (typeUtility_injective U 𝒯 j (τ j)) (hx j)]

/-- **Second case** (Börgers, p. 201): all agents like the same candidate `w` least, but not the
same candidate best. If the strategies are truthful and nobody lists `w`, both mechanisms choose `w`
with probability zero, and ex post equity is one half for both. -/
theorem claim_10_11_common_worst (ht : IsTruthfulProfile U 𝒯 σ) (ha : AvoidsWorstProfile U 𝒯 σ)
    (P : Lottery ι) {τ : (i : ι) → T i} {w : C}
    (hw : ∀ i, IsWorstCandidate (typeUtility U 𝒯 i (τ i)) w)
    (hne : ¬ ∃ x, ∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) :
    expect ((compromise P).outcomeAt σ τ) (equityOf fun i => typeUtility U 𝒯 i (τ i)) = 1 / 2 ∧
      expect ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ)
        (equityOf fun i => typeUtility U 𝒯 i (τ i)) = 1 / 2 := by
  have hinj := fun i => typeUtility_injective U 𝒯 i (τ i)
  have h1 : ∀ x, x ≠ w → equityOf (fun i => typeUtility U 𝒯 i (τ i)) x = 1 / 2 := by
    intro x hx
    have h2 : ∃ i, ¬ IsBestCandidate (typeUtility U 𝒯 i (τ i)) x := by
      by_contra! h
      exact hne ⟨x, h⟩
    obtain ⟨i, hi⟩ := h2
    exact equityOf_eq_half hi fun j hj =>
      hx ((eq_worstOf (hinj j) hj).trans (eq_worstOf (hinj j) (hw j)).symm)
  constructor
  · rw [expect_outcomeAt_compromise]
    refine (expect_congr fun s hs => ?_).trans (expect_const _ _)
    refine (expect_congr fun j _ => h1 _ ?_).trans (expect_const _ _)
    exact pick_ne_worst hinj (fun i => ht i _ _ (mem_support_independent.1 hs i))
      (fun i => ha i _ _ (mem_support_independent.1 hs i)) hw j
  · rw [expect_dictatorship]
    refine (expect_congr fun j _ => h1 _ ?_).trans (expect_const _ _)
    exact (worst_ne_best (hinj j) (hw j) (bestOf_spec _)).symm

/-- **Third case** (Börgers, p. 201): with three candidates, if two agents differ in the best and in
the worst candidate, then the best candidate of one of them is the worst one of the other. -/
theorem claim_10_11_top_is_bottom {v v' : Fin 3 → ℝ} (hv : Function.Injective v)
    (hv' : Function.Injective v') (h : bestOf v ≠ bestOf v') (h' : worstOf v ≠ worstOf v') :
    bestOf v = worstOf v' ∨ bestOf v' = worstOf v := by
  have h1 := worstOf_ne_bestOf hv
  have h2 := worstOf_ne_bestOf hv'
  generalize bestOf v = x at *
  generalize bestOf v' = y at *
  generalize worstOf v = z at *
  generalize worstOf v' = t at *
  revert x y z t
  decide

/-- **The welfare of random dictatorship need not be zero in the third case** (Börgers, p. 201).
Player 1 ranks `a, c, b` and player 2 ranks `b, a, c`: they differ in the best and in the worst
candidate, and random dictatorship has the ex post equity `p / 2`. -/
theorem claim_10_11_zero_welfare_printed_false (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ v : (_ : Fin 2) → StrictUtility (Fin 3), bestOf (v 0).1 ≠ bestOf (v 1).1 ∧
      worstOf (v 0).1 ≠ worstOf (v 1).1 ∧ ∀ τ,
      expect ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace v)) τ) (equityOf fun i => (v i).1) =
          p / 2 := by
  let v₁ := threeUtility 2 0 1 (by norm_num)
  let v₂ := threeUtility 1 2 0 (by norm_num)
  have hb1 : bestOf v₁.1 = 0 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₁, threeUtility]
  have hb2 : bestOf v₂.1 = 1 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₂, threeUtility]
  have hw1 : IsWorstCandidate v₁.1 1 := fun y => by
    fin_cases y <;> simp [v₁, threeUtility]
  have hw2 : IsWorstCandidate v₂.1 2 := fun y => by
    fin_cases y <;> simp [v₂, threeUtility]
  refine ⟨![v₁, v₂], ?_, ?_, fun τ => ?_⟩
  · change bestOf v₁.1 ≠ bestOf v₂.1
    rw [hb1, hb2]; decide
  · change worstOf v₁.1 ≠ worstOf v₂.1
    rw [← eq_worstOf v₁.2 hw1, ← eq_worstOf v₂.2 hw2]; decide
  · rw [expect_dictatorship, expect_bookWeights]
    change p * equityOf _ (bestOf v₁.1) + (1 - p) * equityOf _ (bestOf v₂.1) = p / 2
    rw [hb1, hb2, equityOf_eq_zero (fun i => (![v₁, v₂] i).2) (i := 0) hw1,
      equityOf_eq_half (i := 1) (fun h => ?_) fun i h => ?_]
    · ring
    · have h2 : (2 : ℝ) ≤ 1 := h 1
      norm_num at h2
    · fin_cases i
      · have h2 : (2 : ℝ) ≤ 0 := h 1
        norm_num at h2
      · have h2 : (1 : ℝ) ≤ 0 := h 2
        norm_num at h2

/-- **The probabilities in the second case** (Börgers, p. 201). Player 1 ranks `a, b, c` and player
2 ranks `b, a, c`: both like `c` least. Random dictatorship chooses `a` with probability `p` and `b`
with probability `1 - p`; the book prints `0.5` for both. -/
theorem claim_10_11_half_printed_false (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ v : (_ : Fin 2) → StrictUtility (Fin 3), (∀ i, IsWorstCandidate (v i).1 2) ∧ ∀ τ,
      ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace v)) τ).weights 0 = p ∧
      ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
        (dictatorStrategy ownUtility (certaintySpace v)) τ).weights 1 = 1 - p := by
  let v₁ := threeUtility 2 1 0 (by norm_num)
  let v₂ := threeUtility 1 2 0 (by norm_num)
  have hb1 : bestOf v₁.1 = 0 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₁, threeUtility]
  have hb2 : bestOf v₂.1 = 1 := bestOf_eq fun y => by
    fin_cases y <;> simp [v₂, threeUtility]
  have key : ∀ (f : Fin 3 → ℝ) τ, expect ((dictatorship (bookWeights p hp0 hp1)).outcomeAt
      (dictatorStrategy ownUtility (certaintySpace ![v₁, v₂])) τ) f = p * f 0 + (1 - p) * f 1 := by
    intro f τ
    rw [expect_dictatorship, expect_bookWeights]
    change p * f (bestOf v₁.1) + (1 - p) * f (bestOf v₂.1) = _
    rw [hb1, hb2]
  refine ⟨![v₁, v₂], fun i y => ?_, fun τ => ⟨?_, ?_⟩⟩
  · fin_cases i <;> fin_cases y <;> simp [v₁, v₂, threeUtility]
  · rw [← expect_single, key]; simp
  · rw [← expect_single, key]; simp

end Borgers.RobustDesign
