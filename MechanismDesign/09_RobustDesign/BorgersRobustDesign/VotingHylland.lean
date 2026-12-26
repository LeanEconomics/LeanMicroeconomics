/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandMechanism
import BorgersRobustDesign.RandomCompromiseDominates

/-!
# Hylland's theorem for type spaces (Proposition 10.12)

Börgers, *An Introduction to the Theory of Mechanism Design*, Proposition 10.12 (p. 196). The
theorem is proved in the project `BorgersRobertsHylland`, where beliefs are probability measures.
Here it is restated for the type spaces, mechanisms and equilibria of this project, in which beliefs
and mixed strategies are lotteries with finite support.

* `beliefMeasure`, `toCandidateLottery`: the translation; `isBayesianMechanismEquilibrium_of`.
* `proposition_10_12`: any number of agents, at least three candidates; `proposition_10_12_book`:
  two agents and three candidates, with one number `p`.
* `claim_10_11_belief_dependent`: a mechanism with a belief-independent equilibrium which satisfies
  the unanimity conditions does not interim Pareto dominate random dictatorship. So Proposition
  10.13 is a consequence of the use of strategies which depend on beliefs (p. 198).
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility CandidateLottery IsBestCandidate IsWorstCandidate
  dictatorshipProb lotteryUtility mechanismOutcome joinStrategies)

universe w

/-! ## Translation -/

/-- A lottery on a finite set as a vector of probabilities. -/
noncomputable def toCandidateLottery {X : Type*} [Fintype X] (μ : Lottery X) : CandidateLottery X :=
  ⟨fun x => μ.weights x, fun _ => Convexity.StdSimplex.weights_nonneg _, by
    have := expect_eq_sum μ fun _ => 1
    rw [expect_const] at this
    simp only [mul_one] at this
    exact this.symm⟩

theorem exists_toCandidateLottery {X : Type*} [Fintype X] (m : CandidateLottery X) :
    ∃ μ : Lottery X, toCandidateLottery μ = m :=
  ⟨lotteryOf m.1 m.2.1 m.2.2, rfl⟩

theorem lotteryUtility_eq {X : Type*} [Fintype X] (μ : Lottery X) (u : X → ℝ) :
    lotteryUtility u (toCandidateLottery μ).1 = expect μ u := by
  rw [expect_eq_sum]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The measure which belongs to a lottery with finite support. -/
noncomputable def beliefMeasure {X : Type*} [MeasurableSpace X] (μ : Lottery X) :
    MeasureTheory.Measure X :=
  ∑ x ∈ μ.weights.support, ENNReal.ofReal (μ.weights x) • MeasureTheory.Measure.dirac x

theorem beliefMeasure_isProbability {X : Type*} [MeasurableSpace X] (μ : Lottery X) :
    MeasureTheory.IsProbabilityMeasure (beliefMeasure μ) := by
  refine ⟨?_⟩
  unfold beliefMeasure
  rw [MeasureTheory.Measure.finsetSum_apply]
  simp only [MeasureTheory.Measure.smul_apply, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => Convexity.StdSimplex.weights_nonneg _]
  have h : ∑ x ∈ μ.weights.support, μ.weights x = 1 := μ.total
  rw [h, ENNReal.ofReal_one]

theorem integral_beliefMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Lottery X) (f : X → ℝ) : ∫ x, f x ∂beliefMeasure μ = expect μ f := by
  unfold beliefMeasure
  rw [MeasureTheory.integral_finsetSum_measure fun x _ =>
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (Convexity.StdSimplex.weights_nonneg _), smul_eq_mul]

theorem ae_beliefMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Lottery X} {q : X → Prop} (h : ∀ x ∈ μ.weights.support, q x) :
    ∀ᵐ x ∂beliefMeasure μ, q x := by
  rw [MeasureTheory.ae_iff]
  unfold beliefMeasure
  rw [MeasureTheory.Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
    Set.indicator_of_notMem (by simpa using h x hx), smul_zero]

variable {ι : Type*} {Θ T S : ι → Type*} {C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
  [∀ i, Fintype (S i)] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {M : Mechanism S C} {σ : StrategyProfile T S}

/-- The lottery over candidates is the same in both formulations. -/
theorem mechanismOutcome_eq (M : Mechanism S C) (m : (i : ι) → Lottery (S i)) :
    mechanismOutcome (fun s => toCandidateLottery (M.outcome s))
      (fun i => toCandidateLottery (m i)) = toCandidateLottery (M.mixedOutcome m) := by
  classical
  refine Subtype.ext (funext fun x => ?_)
  change _ = (M.mixedOutcome m).weights x
  rw [← expect_single, Mechanism.mixedOutcome, expect_bind, expect_eq_sum]
  simp only [expect_single, independent_weights]
  rfl

/-- A Bayesian equilibrium in the sense of this project is one in the sense of
`BorgersRobertsHylland`. -/
theorem isBayesianMechanismEquilibrium_of [∀ i, MeasurableSpace (T i)]
    [∀ i, MeasurableSingletonClass (T i)] (h : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ) :
    RobertsHylland.IsBayesianMechanismEquilibrium U 𝒯.payoffType
      (fun i x => beliefMeasure (𝒯.belief i x)) (fun s => toCandidateLottery (M.outcome s))
      fun i x => toCandidateLottery (σ i x) := by
  have key : ∀ i (x : T i) (ν : Lottery (S i)),
      ∫ t, lotteryUtility (U i (𝒯.payoffType i x)).1
        (mechanismOutcome (fun s => toCandidateLottery (M.outcome s))
          (joinStrategies i (toCandidateLottery ν) fun j => toCandidateLottery (σ j (t j)))).1
        ∂beliefMeasure (𝒯.belief i x) = interimUtility (votingUtility U) 𝒯 M σ i x ν := by
    intro i x ν
    rw [integral_beliefMeasure]
    refine congrArg (expect (𝒯.belief i x)) (funext fun η => ?_)
    have h1 : joinStrategies i (toCandidateLottery ν)
        (fun j : {j // j ≠ i} => toCandidateLottery (σ j (η j))) =
        fun j => toCandidateLottery (combine i ν (σ.atOthers i η) j) :=
      (map_combine (fun j => toCandidateLottery (X := S j)) i ν (σ.atOthers i η)).symm
    rw [h1, mechanismOutcome_eq, lotteryUtility_eq, funext (votingUtility_combine i x η)]
    rfl
  intro i x m
  obtain ⟨ν, rfl⟩ := exists_toCandidateLottery m
  rw [key, key]
  exact h i x ν

omit [∀ i, Fintype (S i)] in
/-- **Proposition 10.12** (Börgers, p. 196; Hylland's theorem) for type spaces (Definition 10.2).
A finite mechanism with a belief-independent Bayesian equilibrium, on a type space with a large
variety of certainties, satisfies positive and negative unanimity if and only if it is a random
dictatorship. Any number of agents, any finite set of at least three candidates; every utility
function without ties belongs to a payoff type. -/
theorem proposition_10_12 [∀ i, Finite (S i)] (hC : 3 ≤ Fintype.card C)
    (hU : ∀ i, Function.Surjective (U i))
    (h𝒯 : 𝒯.LargeVarietyOfCertainties) (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ)
    (hb : IsBeliefIndependent 𝒯 σ) :
    PositiveUnanimity U 𝒯 M σ ∧ NegativeUnanimity U 𝒯 M σ ↔ IsDictatorial U 𝒯 M σ := by
  have := fun i => Fintype.ofFinite (S i)
  let _ : ∀ i, MeasurableSpace (T i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (T i) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ i x, MeasureTheory.IsProbabilityMeasure (beliefMeasure (𝒯.belief i x)) :=
    fun _ _ => beliefMeasure_isProbability _
  have hθ : RobertsHylland.HasLargeVarietyOfCertainties 𝒯.payoffType
      fun i x => beliefMeasure (𝒯.belief i x) := by
    intro i v
    obtain ⟨y, hy, hy'⟩ := h𝒯 i (v i) fun j => v j
    refine ⟨y, hy, ae_beliefMeasure fun η hη j => ?_⟩
    exact congrFun (prob_eq_one_iff.1 hy' η hη) j
  have h := RobertsHylland.proposition_10_12 hC hU hθ (isBayesianMechanismEquilibrium_of hσ)
    fun i x y hxy => congrArg toCandidateLottery (hb i x y hxy)
  have hout : ∀ (τ : (i : ι) → T i) (x : C),
      (mechanismOutcome (fun s => toCandidateLottery (M.outcome s))
        fun i => toCandidateLottery (σ i (τ i))).1 x = (M.outcomeAt σ τ).weights x := by
    intro τ x
    rw [mechanismOutcome_eq M fun i => σ i (τ i)]
    rfl
  unfold RobertsHylland.MechanismPositiveUnanimity RobertsHylland.MechanismNegativeUnanimity
    RobertsHylland.IsMechanismRandomDictatorship at h
  simp only [hout] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨q, hq0, hq1, hq⟩
    exact ⟨lotteryOf q hq0 hq1, hq⟩
  · rintro ⟨P, hP⟩
    exact ⟨P.weights, fun _ => Convexity.StdSimplex.weights_nonneg _,
      (toCandidateLottery P).2.2, hP⟩

omit [Fintype ι] [DecidableEq ι] [Fintype C] [∀ i, Fintype (S i)] in
/-- **Proposition 10.12** (Börgers, p. 196): two agents, three candidates, with **(10.11)**. -/
theorem proposition_10_12_book {Θ T S : Fin 2 → Type*} [∀ i, Finite (S i)]
    {U : (i : Fin 2) → Θ i → StrictUtility (Fin 3)} (hU : ∀ i, Function.Surjective (U i))
    {𝒯 : TypeSpace Θ T} (h𝒯 : 𝒯.LargeVarietyOfCertainties) {M : Mechanism S (Fin 3)}
    {σ : StrategyProfile T S} (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ)
    (hb : IsBeliefIndependent 𝒯 σ) :
    PositiveUnanimity U 𝒯 M σ ∧ NegativeUnanimity U 𝒯 M σ ↔
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (τ : (i : Fin 2) → T i) (x : Fin 3),
        (M.outcomeAt σ τ).weights x =
          dictatorshipProb ![p, 1 - p] (fun i => typeUtility U 𝒯 i (τ i)) x :=
  (proposition_10_12 (by simp) hU h𝒯 hσ hb).trans isDictatorial_two_iff

omit [∀ i, Fintype (S i)] in
/-- The random dictatorship of Definition 10.19 satisfies positive and negative unanimity (Börgers,
p. 196), on the space of finite types. This is also an instance of Proposition 10.12: all its
hypotheses hold. -/
theorem proposition_10_12_instance [Nonempty C] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ : ι → Type*} (hC : 3 ≤ Fintype.card C) (hΘ : ∀ i, Nonempty (Θ i))
    {U : (i : ι) → Θ i → StrictUtility C} (hU : ∀ i, Function.Surjective (U i)) (P : Lottery ι) :
    (finiteTypes hΘ).LargeVarietyOfCertainties ∧
      IsBayesianEquilibrium (votingUtility U) (finiteTypes hΘ) (dictatorship P)
        (dictatorStrategy U (finiteTypes hΘ)) ∧
      IsBeliefIndependent (finiteTypes hΘ) (dictatorStrategy U (finiteTypes hΘ)) ∧
      PositiveUnanimity U (finiteTypes hΘ) (dictatorship P)
        (dictatorStrategy U (finiteTypes hΘ)) ∧
      NegativeUnanimity U (finiteTypes hΘ) (dictatorship P)
        (dictatorStrategy U (finiteTypes hΘ)) :=
  ⟨finiteTypes_largeVariety, randomDictatorship_equilibrium U _ P,
    randomDictatorship_beliefIndependent,
    (proposition_10_12 hC hU finiteTypes_largeVariety (randomDictatorship_equilibrium U _ P)
      randomDictatorship_beliefIndependent).2 (randomDictatorship_isDictatorial P)⟩

omit [∀ i, Fintype (S i)] in
/-- **The improvement of Proposition 10.13 needs strategies which depend on beliefs** (Börgers,
p. 198). On a type space with a large variety of certainties, a finite mechanism with a
belief-independent equilibrium which satisfies positive and negative unanimity is not ranked above
random dictatorship by interim Pareto welfare. -/
theorem claim_10_11_belief_dependent [∀ i, Finite (S i)] {T : ι → Type w} {𝒯 : TypeSpace Θ T}
    {σ : StrategyProfile T S} [Nonempty C]
    (hC : 3 ≤ Fintype.card C) (hU : ∀ i, Function.Surjective (U i))
    (h𝒯 : 𝒯.LargeVarietyOfCertainties) (hσ : IsBayesianEquilibrium (votingUtility U) 𝒯 M σ)
    (hb : IsBeliefIndependent 𝒯 σ) (hpos : PositiveUnanimity U 𝒯 M σ)
    (hneg : NegativeUnanimity U 𝒯 M σ) (P : Lottery ι) :
    ¬ RanksAbove (interimParetoWelfare (votingUtility U)) 𝒯 M σ
      (dictatorship P) (dictatorStrategy U 𝒯) := by
  classical
  rw [ranksAbove_interim_iff]
  rintro ⟨hall, i, x, hlt⟩
  obtain ⟨Q, hQ⟩ := claim_10_11_without_loss
    ((proposition_10_12 hC hU h𝒯 hσ hb).1 ⟨hpos, hneg⟩)
  by_cases hPQ : ∀ i, P.weights i ≤ Q.weights i
  · -- the same weights
    have h1 : Q = P := by
      have h2 : ∀ κ : Lottery ι, ∑ x, κ.weights x = 1 := fun κ => (toCandidateLottery κ).2.2
      have h3 := (Finset.sum_eq_sum_iff_of_le fun x _ => hPQ x).1 ((h2 P).trans (h2 Q).symm)
      exact Convexity.StdSimplex.ext (Finsupp.ext fun x => (h3 x (Finset.mem_univ x)).symm)
    subst h1
    rw [interimUtility_voting_self, interimUtility_voting_self] at hlt
    simp only [hQ] at hlt
    exact lt_irrefl _ hlt
  · -- agent `k` has a smaller weight, and the others like his worst candidate best
    push Not at hPQ
    obtain ⟨k, hk⟩ := hPQ
    obtain ⟨a, b, c, hab, hac, hbc⟩ :=
      Fintype.two_lt_card_iff.1 (show 2 < Fintype.card C by omega)
    obtain ⟨v, hva, -, hvc, hv⟩ := exists_medal_utility hab hac hbc (η := 1 / 2)
      (by norm_num) (by norm_num)
    obtain ⟨v', hvc', -, -, hv'⟩ := exists_medal_utility hbc.symm hac.symm hab.symm (η := 1 / 2)
      (by norm_num) (by norm_num)
    have hbv : bestOf v.1 = a := (eq_bestOf v.2 fun z => by
      by_cases hz : z = a
      · rw [hz]
      · rw [hva]; linarith [(hv z hz).2]).symm
    have hbv' : bestOf v'.1 = c := (eq_bestOf v'.2 fun z => by
      by_cases hz : z = c
      · rw [hz]
      · rw [hvc']; linarith [(hv' z hz).2]).symm
    choose θ hθ using fun i => hU i (if i = k then v else v')
    obtain ⟨y, hy, hy'⟩ := h𝒯 k (θ k) fun j => θ j
    have huy : typeUtility U 𝒯 k y = v.1 :=
      typeUtility_eq hy (by rw [hθ]; simp only [↓reduceIte])
    have key : ∀ R : Lottery ι, (expect (𝒯.belief k y) fun η =>
        expect ((dictatorship R).outcomeAt (dictatorStrategy U 𝒯) (combine k y η))
          (typeUtility U 𝒯 k y)) = R.weights k := by
      intro R
      refine (expect_congr fun η hη => ?_).trans (expect_const _ _)
      have h1 := prob_eq_one_iff.1 hy' η hη
      rw [expect_dictatorship, ← expect_single]
      refine expect_congr fun j _ => ?_
      by_cases hj : j = k
      · subst hj
        rw [combine_same, huy, hbv, hva]; simp
      · have h2 : typeUtility U 𝒯 j (combine k y η j) = v'.1 := by
          rw [combine_ne _ _ _ hj]
          exact typeUtility_eq (congrFun h1 ⟨j, hj⟩) (by rw [hθ]; simp only [hj, ↓reduceIte])
        rw [h2, hbv', huy, hvc]; simp [hj]
    have h1 := hall k y
    rw [interimUtility_voting_self, interimUtility_voting_self] at h1
    simp only [hQ] at h1
    rw [key, key] at h1
    exact absurd h1 (not_le.2 hk)

end Borgers.RobustDesign
