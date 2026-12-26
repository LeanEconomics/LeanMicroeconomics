/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandMechanism
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The random dictatorship mechanism

Börgers, Definition 10.19 (p. 197), for any number of agents: every agent names a candidate, and
the candidate named by agent `i` is chosen with probability `p i` (`dictatorshipMechanism`). Naming
the best candidate (`dictatorshipStrategy`) is a belief-independent Bayesian equilibrium on every
type space, and mechanism and equilibrium are a random dictatorship in the sense of
Definition 10.18.

`proposition_10_12_instance` shows that the hypotheses of Proposition 10.12 can be satisfied: two
agents, three candidates, equal weights, and the type space in which the payoff types are common
knowledge.
-/

namespace Borgers.RobertsHylland

variable {I C : Type*} [Fintype I] [Fintype C]

/-- **Definition 10.19 (i), (ii)** (Börgers, p. 197), any number of agents: strategies are
candidates, and the candidate named by agent `i` has the weight `p i`. -/
def dictatorshipMechanism [DecidableEq C] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (s : I → C) : CandidateLottery C :=
  ⟨fun x => ∑ i, p i * (pointLottery (s i)).1 x,
    fun x => Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (lottery_nonneg _ x), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, lottery_sum, mul_one, hs]⟩

/-- Independent mixed strategies: the expected value of a function of the strategy of agent `i`
alone. -/
theorem sum_prod_marginal [DecidableEq I] (m : I → CandidateLottery C) (i : I) (f : C → ℝ) :
    ∑ s : I → C, (∏ j, (m j).1 (s j)) * f (s i) = ∑ c, (m i).1 c * f c := by
  have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset C))
    fun j c => (m j).1 c * if j = i then f c else 1
  rw [Fintype.piFinset_univ] at h
  have h1 : ∏ j, ∑ c, ((m j).1 c * if j = i then f c else 1) = ∑ c, (m i).1 c * f c := by
    rw [Finset.prod_eq_single i]
    · simp only [↓reduceIte]
    · intro j _ hj
      simp only [hj, ↓reduceIte, mul_one, lottery_sum]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  rw [← h1, h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun j => f (s j)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The outcome under mixed strategies: candidate `x` has the probability `∑ i, p i * m i x`. -/
theorem dictatorshipMechanism_outcome [DecidableEq I] [DecidableEq C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (m : I → CandidateLottery C) (x : C) :
    (mechanismOutcome (S := fun _ => C) (dictatorshipMechanism p hp hs) m).1 x =
      ∑ i, p i * (m i).1 x := by
  simp only [mechanismOutcome, dictatorshipMechanism, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_prod_marginal m i fun c => p i * (pointLottery c).1 x
  rw [h]
  simp [pointLottery, mul_comm]

theorem dictatorshipMechanism_utility [DecidableEq I] [DecidableEq C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (m : I → CandidateLottery C) (u : C → ℝ) :
    lotteryUtility u
        (mechanismOutcome (S := fun _ => C) (dictatorshipMechanism p hp hs) m).1 =
      ∑ i, p i * lotteryUtility u (m i).1 := by
  simp only [lotteryUtility, dictatorshipMechanism_outcome, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Definition 10.19 (iii)** (Börgers, p. 197): every type names the best candidate for
certain. -/
noncomputable def dictatorshipStrategy [DecidableEq C] [Nonempty C] {Θ T : I → Type*}
    (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i) (i : I) (τ : T i) :
    CandidateLottery C :=
  pointLottery (exists_bestCandidate (U i (θ i τ)).1).choose

/-- Integrals of two functions that differ by a nonnegative constant are ordered, also if the
functions are not integrable. -/
theorem integral_le_of_sub_const {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] {F G : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, F x = G x - c) : ∫ x, F x ∂μ ≤ ∫ x, G x ∂μ := by
  have hF : F = fun x => G x - c := funext h
  by_cases hG : MeasureTheory.Integrable G μ
  · refine MeasureTheory.integral_mono ?_ hG fun x => ?_
    · rw [hF]
      exact hG.sub (MeasureTheory.integrable_const c)
    · dsimp only
      rw [h x]
      linarith
  · have hF' : ¬ MeasureTheory.Integrable F μ := by
      intro hi
      refine hG ((hi.add (MeasureTheory.integrable_const c)).congr
        (Filter.Eventually.of_forall fun x => ?_))
      simp [h x]
    rw [MeasureTheory.integral_undef hG, MeasureTheory.integral_undef hF']

/-- **Definition 10.19** (Börgers, p. 197): on every type space, naming the best candidate is a
belief-independent Bayesian equilibrium of the random dictatorship mechanism. -/
theorem definition_10_19_equilibrium [DecidableEq I] [DecidableEq C] [Nonempty C] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {Θ T : I → Type*} [∀ i, MeasurableSpace (T i)]
    (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j))
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] :
    IsBayesianMechanismEquilibrium (S := fun _ => C) U θ β (dictatorshipMechanism p hp hs)
        (dictatorshipStrategy U θ) ∧
      IsBeliefIndependent (S := fun _ => C) θ (dictatorshipStrategy U θ) := by
  refine ⟨fun i τ m => ?_, fun i τ τ' h => by simp only [dictatorshipStrategy, h]⟩
  have hb := (exists_bestCandidate (U i (θ i τ)).1).choose_spec
  have hsplit : ∀ (n : CandidateLottery C) (r : {j // j ≠ i} → CandidateLottery C),
      lotteryUtility (U i (θ i τ)).1 (mechanismOutcome (S := fun _ => C)
        (dictatorshipMechanism p hp hs) (joinStrategies (S := fun _ => C) i n r)).1 =
      p i * lotteryUtility (U i (θ i τ)).1 n.1 +
        ∑ j : {j // j ≠ i}, p j * lotteryUtility (U i (θ i τ)).1 (r j).1 := by
    intro n r
    rw [dictatorshipMechanism_utility, Fintype.sum_eq_add_sum_subtype_ne _ i]
    congr 1
    · simp [joinStrategies]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [joinStrategies, j.2]
  refine integral_le_of_sub_const _ (c := p i * ((U i (θ i τ)).1
    (exists_bestCandidate (U i (θ i τ)).1).choose - lotteryUtility (U i (θ i τ)).1 m.1)) ?_
    fun t => ?_
  · refine mul_nonneg (hp i) (sub_nonneg.2 ?_)
    have h1 := lotteryUtility_le (u := (U i (θ i τ)).1) m
      (b := (exists_bestCandidate (U i (θ i τ)).1).choose) fun x _ => hb x
    linarith
  · rw [hsplit, hsplit, dictatorshipStrategy, pointLottery_utility]
    ring

/-- **Definition 10.19** (Börgers, p. 197): mechanism and equilibrium are a random dictatorship in
the sense of Definition 10.18, with the weights `p`. -/
theorem definition_10_19_random_dictatorship [DecidableEq I] [DecidableEq C] [Nonempty C]
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {Θ T : I → Type*}
    (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i) (τ : ∀ i, T i) (x : C) :
    (mechanismOutcome (S := fun _ => C) (dictatorshipMechanism p hp hs)
        fun i => dictatorshipStrategy U θ i (τ i)).1 x =
      dictatorshipProb p (fun i => (U i (θ i (τ i))).1) x := by
  classical
  rw [dictatorshipMechanism_outcome]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := (exists_bestCandidate (U i (θ i (τ i))).1).choose_spec
  have h1 : IsBestCandidate (U i (θ i (τ i))).1 x ↔
      x = (exists_bestCandidate (U i (θ i (τ i))).1).choose :=
    ⟨fun h => bestCandidate_unique (U i (θ i (τ i))).2 h hb, fun h => h ▸ hb⟩
  simp only [dictatorshipStrategy, pointLottery, h1, mul_ite, mul_one, mul_zero]

/-- The hypotheses of Proposition 10.12 can be satisfied. Two agents, three candidates; a type is
the vector of the utility functions of both agents, and it is certain that the other agent has the
same type, so utility functions are common knowledge. This type space has a large variety of
certainties, and the random dictatorship with equal weights has a belief-independent Bayesian
equilibrium with positive and negative unanimity. -/
theorem proposition_10_12_instance :
    ∃ (_ : MeasurableSpace (Fin 2 → StrictUtility (Fin 3)))
      (β : ∀ i : Fin 2, (Fin 2 → StrictUtility (Fin 3)) →
        MeasureTheory.Measure ({j // j ≠ i} → Fin 2 → StrictUtility (Fin 3)))
      (g : (Fin 2 → Fin 3) → CandidateLottery (Fin 3))
      (σ : Fin 2 → (Fin 2 → StrictUtility (Fin 3)) → CandidateLottery (Fin 3)),
      (∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)) ∧
      HasLargeVarietyOfCertainties (Θ := fun _ => StrictUtility (Fin 3))
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun i τ => τ i) β ∧
      IsBayesianMechanismEquilibrium (S := fun _ => Fin 3)
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i) β g σ ∧
      IsBeliefIndependent (S := fun _ => Fin 3) (Θ := fun _ => StrictUtility (Fin 3))
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun i τ => τ i) σ ∧
      MechanismPositiveUnanimity (S := fun _ => Fin 3)
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i) g σ ∧
      MechanismNegativeUnanimity (S := fun _ => Fin 3)
        (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i) g σ := by
  let _ : MeasurableSpace (Fin 2 → StrictUtility (Fin 3)) := ⊤
  have hp : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hs : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num
  have hprob : ∀ (i : Fin 2) (τ : Fin 2 → StrictUtility (Fin 3)),
      MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.dirac fun _ : {j // j ≠ i} => τ) := fun i τ => inferInstance
  have hcert : HasLargeVarietyOfCertainties (Θ := fun _ => StrictUtility (Fin 3))
      (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun i τ => τ i)
      fun i τ => MeasureTheory.Measure.dirac fun _ : {j // j ≠ i} => τ := by
    intro i v
    refine ⟨v, rfl, ?_⟩
    have hm : MeasurableSet {t : {j // j ≠ i} → Fin 2 → StrictUtility (Fin 3) |
        ∀ j : {j // j ≠ i}, t j j = v j} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j => ?_
      have hset : MeasurableSet {τ : Fin 2 → StrictUtility (Fin 3) | τ j = v j} :=
        MeasurableSpace.measurableSet_top
      exact measurable_pi_apply (X := fun _ : {j // j ≠ i} => Fin 2 → StrictUtility (Fin 3)) j hset
    exact (MeasureTheory.ae_dirac_iff hm).2 fun _ => rfl
  have heq := definition_10_19_equilibrium (C := Fin 3) hp hs
    (T := fun _ => Fin 2 → StrictUtility (Fin 3)) (fun _ u => u) (fun i τ => τ i)
    fun i τ => MeasureTheory.Measure.dirac fun _ : {j // j ≠ i} => τ
  have h := (proposition_10_12 (by simp) (fun _ => Function.surjective_id) hcert heq.1 heq.2).2
    ⟨_, hp, hs, definition_10_19_random_dictatorship hp hs _ _⟩
  exact ⟨_, _, _, _, hprob, hcert, heq.1, heq.2, h.1, h.2⟩

end Borgers.RobertsHylland
