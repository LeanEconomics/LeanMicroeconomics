/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandConsequences
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hylland's theorem for finite mechanisms

Börgers, Proposition 10.12 (p. 196), as the book states it: for a finite mechanism `(S, g)` with
private values, a type space with a large variety of certainties, and a belief-independent Bayesian
equilibrium. Definitions 10.17 and 10.18 (pp. 195-196).

The data of a type space (Definition 10.2 of the book) enter as functions: `θ i : T i → Θ i` gives
the payoff type and `β i : T i → Measure (∀ j : {j // j ≠ i}, T j)` the belief about the types of
the others. `U i : Θ i → StrictUtility C` gives the von Neumann-Morgenstern utility function of a
payoff type of agent `i`; it depends on the own payoff type only (private values).

* `mechanismOutcome g m`: the lottery over candidates when the agents use the mixed strategies `m`.
* `IsExPostMechanismEquilibrium`: every payoff type uses a best reply to the strategies of the
  others at every vector of payoff types. Every equilibrium in dominant strategies has this
  property.
* `hylland_mechanism_ex_post`: with such an equilibrium, positive unanimity, and at least three
  candidates, the outcomes are those of a random dictatorship.
* `proposition_10_12`: the book's statement, for any finite number of agents and any finite set of
  at least three candidates. `proposition_10_12_book`: two agents, three candidates, with the
  formula (10.11).
-/

namespace Borgers.RobertsHylland

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] {S : I → Type*}
  [∀ i, Fintype (S i)]

theorem sum_prod_mixed (m : ∀ i, CandidateLottery (S i)) :
    ∑ s : ∀ i, S i, ∏ i, (m i).1 (s i) = 1 := by
  have h := Finset.prod_univ_sum (fun i => (Finset.univ : Finset (S i))) fun i s => (m i).1 s
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun i _ => lottery_sum (m i)

/-- The lottery over candidates in a finite mechanism with strategy sets `S i` and outcome function
`g`, when agent `i` uses the mixed strategy `m i`: the left side of (10.9)-(10.11). -/
noncomputable def mechanismOutcome (g : (∀ i, S i) → CandidateLottery C)
    (m : ∀ i, CandidateLottery (S i)) : CandidateLottery C :=
  ⟨fun x => ∑ s : ∀ i, S i, (∏ i, (m i).1 (s i)) * (g s).1 x,
    fun x => Finset.sum_nonneg fun s _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => lottery_nonneg (m i) _) (lottery_nonneg (g s) x), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, lottery_sum, mul_one]
    exact sum_prod_mixed m⟩

variable {Θ T : I → Type*}

/-- The strategies `σ`, as functions of the payoff types, form an ex post equilibrium: at every
vector of payoff types the strategy of agent `i` is a best reply to those of the others. An
equilibrium in dominant strategies has this property, `isExPost_of_dominant`. -/
def IsExPostMechanismEquilibrium (U : ∀ i, Θ i → StrictUtility C)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, Θ i → CandidateLottery (S i)) : Prop :=
  ∀ i (t : ∀ j, Θ j) (m : CandidateLottery (S i)),
    lotteryUtility (U i (t i)).1
        (mechanismOutcome g (Function.update (fun j => σ j (t j)) i m)).1 ≤
      lotteryUtility (U i (t i)).1 (mechanismOutcome g fun j => σ j (t j)).1

/-- Equilibria in dominant strategies are ex post equilibria. -/
theorem isExPost_of_dominant {U : ∀ i, Θ i → StrictUtility C}
    {g : (∀ i, S i) → CandidateLottery C} {σ : ∀ i, Θ i → CandidateLottery (S i)}
    (h : ∀ i (t : Θ i) (n : ∀ j, CandidateLottery (S j)) (m : CandidateLottery (S i)),
      lotteryUtility (U i t).1 (mechanismOutcome g (Function.update n i m)).1 ≤
        lotteryUtility (U i t).1 (mechanismOutcome g (Function.update n i (σ i t))).1) :
    IsExPostMechanismEquilibrium U g σ := by
  intro i t m
  have h1 := h i (t i) (fun j => σ j (t j)) m
  rwa [Function.update_eq_self i fun j => σ j (t j)] at h1

/-- **Hylland's theorem for ex post equilibria of finite mechanisms**, in particular for equilibria
in dominant strategies. Every utility function without ties belongs to a payoff type, and there are
at least three candidates. If the equilibrium outcomes satisfy positive unanimity, they are those
of a random dictatorship. -/
theorem hylland_mechanism_ex_post (hC : 3 ≤ Fintype.card C) {U : ∀ i, Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) {g : (∀ i, S i) → CandidateLottery C}
    {σ : ∀ i, Θ i → CandidateLottery (S i)} (hσ : IsExPostMechanismEquilibrium U g σ)
    (hpos : ∀ (t : ∀ j, Θ j) x, (∀ i, IsBestCandidate (U i (t i)).1 x) →
      (mechanismOutcome g fun j => σ j (t j)).1 x = 1) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ (t : ∀ j, Θ j) x,
      (mechanismOutcome g fun j => σ j (t j)).1 x =
        dictatorshipProb p (fun i => (U i (t i)).1) x := by
  refine hylland_payoff_types hC U hU (G := fun t => mechanismOutcome g fun j => σ j (t j))
    (fun i t t' => ?_) hpos
  have h1 := hσ i t (σ i t')
  convert h1 using 4
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- The vector of mixed strategies in which agent `i` uses `m` and the others use `n`. -/
def joinStrategies (i : I) (m : CandidateLottery (S i))
    (n : ∀ j : {j // j ≠ i}, CandidateLottery (S j)) : ∀ j, CandidateLottery (S j) :=
  (Equiv.piSplitAt i fun j => CandidateLottery (S j)).symm (m, n)

omit [Fintype I] in
theorem joinStrategies_eq_update (i : I) (m : CandidateLottery (S i))
    (n : ∀ j, CandidateLottery (S j)) :
    joinStrategies i m (fun j => n j) = Function.update n i m := by
  unfold joinStrategies
  rw [Equiv.symm_apply_eq]
  ext j
  · simp
  · simp [j.2]

variable [∀ i, MeasurableSpace (T i)]

/-- **Definition 10.11** (Börgers, p. 178) for a finite mechanism with private values: for every
type of every agent the mixed strategy `σ i τ` maximises expected utility under the type's belief
`β i τ` about the types of the others. Measurability is not part of the definition; where an
integrand is not integrable, the integral has the value zero. For the beliefs that the proof of
Proposition 10.12 uses this does not happen: they make the integrands constant almost surely. -/
def IsBayesianMechanismEquilibrium (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j))
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ i (τ : T i) (m : CandidateLottery (S i)),
    ∫ t, lotteryUtility (U i (θ i τ)).1
        (mechanismOutcome g (joinStrategies i m fun j => σ j (t j))).1 ∂β i τ ≤
      ∫ t, lotteryUtility (U i (θ i τ)).1
        (mechanismOutcome g (joinStrategies i (σ i τ) fun j => σ j (t j))).1 ∂β i τ

omit [Fintype I] [DecidableEq I] [∀ i, MeasurableSpace (T i)] in
/-- **Definition 10.12** (Börgers, p. 179): the strategies depend only on the payoff types. -/
def IsBeliefIndependent (θ : ∀ i, T i → Θ i) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ i (τ τ' : T i), θ i τ = θ i τ' → σ i τ = σ i τ'

omit [Fintype I] [DecidableEq I] in
/-- **Definition 10.7** (Börgers, p. 177): for every agent and every vector of payoff types some
type of this agent has the own payoff type of the vector and is certain that the others have
theirs. -/
def HasLargeVarietyOfCertainties (θ : ∀ i, T i → Θ i)
    (β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)) : Prop :=
  ∀ i (v : ∀ j, Θ j), ∃ τ : T i, θ i τ = v i ∧
    ∀ᵐ t ∂β i τ, ∀ j : {j // j ≠ i}, θ j (t j) = v j

/-- **Definition 10.17 (i)** (Börgers, p. 196), positive unanimity of a finite mechanism and
strategies on a type space. -/
def MechanismPositiveUnanimity (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ (τ : ∀ i, T i) (x : C), (∀ i, IsBestCandidate (U i (θ i (τ i))).1 x) →
    (mechanismOutcome g fun i => σ i (τ i)).1 x = 1

/-- **Definition 10.17 (ii)** (Börgers, p. 196), negative unanimity of a finite mechanism and
strategies on a type space. -/
def MechanismNegativeUnanimity (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∀ (τ : ∀ i, T i) (x : C), (∀ i, IsWorstCandidate (U i (θ i (τ i))).1 x) →
    (mechanismOutcome g fun i => σ i (τ i)).1 x = 0

/-- **Definition 10.18** (Börgers, p. 196), for any number of agents: a mechanism and strategies on
a type space are a random dictatorship. -/
def IsMechanismRandomDictatorship (U : ∀ i, Θ i → StrictUtility C) (θ : ∀ i, T i → Θ i)
    (g : (∀ i, S i) → CandidateLottery C) (σ : ∀ i, T i → CandidateLottery (S i)) : Prop :=
  ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ (τ : ∀ i, T i) (x : C),
    (mechanismOutcome g fun i => σ i (τ i)).1 x =
      dictatorshipProb p (fun i => (U i (θ i (τ i))).1) x

/-- On a type space with a large variety of certainties a belief-independent Bayesian equilibrium
is an ex post equilibrium in the payoff types (compare Proposition 10.4 of the book, p. 181). -/
theorem exists_exPost_of_beliefIndependent {U : ∀ i, Θ i → StrictUtility C}
    {θ : ∀ i, T i → Θ i} {β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)}
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] (hθ : HasLargeVarietyOfCertainties θ β)
    [∀ i, Nonempty (Θ i)] {g : (∀ i, S i) → CandidateLottery C}
    {σ : ∀ i, T i → CandidateLottery (S i)} (hσ : IsBayesianMechanismEquilibrium U θ β g σ)
    (hb : IsBeliefIndependent θ σ) :
    ∃ σ' : ∀ i, Θ i → CandidateLottery (S i), (∀ i τ, σ i τ = σ' i (θ i τ)) ∧
      IsExPostMechanismEquilibrium U g σ' := by
  have hsurj : ∀ i (v : Θ i), ∃ τ, θ i τ = v := by
    intro i v
    obtain ⟨τ, h, -⟩ := hθ i (Function.update (fun j => Classical.arbitrary (Θ j)) i v)
    exact ⟨τ, by rw [h, Function.update_self]⟩
  choose r hr using hsurj
  have h1 : ∀ i τ, σ i τ = σ i (r i (θ i τ)) := fun i τ => hb i _ _ (hr i _).symm
  refine ⟨fun i v => σ i (r i v), h1, fun i v m => ?_⟩
  obtain ⟨τ, hτ, hae⟩ := hθ i v
  have key : ∀ m' : CandidateLottery (S i), ∫ t, lotteryUtility (U i (θ i τ)).1
      (mechanismOutcome g (joinStrategies i m' fun j => σ j (t j))).1 ∂β i τ =
        lotteryUtility (U i (v i)).1
          (mechanismOutcome g (Function.update (fun j => σ j (r j (v j))) i m')).1 := by
    intro m'
    have h2 : (fun t : ∀ j : {j // j ≠ i}, T j => lotteryUtility (U i (θ i τ)).1
        (mechanismOutcome g (joinStrategies i m' fun j => σ j (t j))).1) =ᵐ[β i τ]
        fun _ => lotteryUtility (U i (v i)).1
          (mechanismOutcome g (Function.update (fun j => σ j (r j (v j))) i m')).1 := by
      filter_upwards [hae] with t ht
      have h3 : (fun j : {j // j ≠ i} => σ j (t j)) = fun j : {j // j ≠ i} =>
          σ j (r j (v j)) := by
        funext j
        rw [h1 j (t j), ht j]
      rw [h3, joinStrategies_eq_update i m' fun j => σ j (r j (v j)), hτ]
    rw [MeasureTheory.integral_congr_ae h2, MeasureTheory.integral_const]
    simp
  have h4 := hσ i τ m
  rw [key, key, h1 i τ, hτ, Function.update_eq_self i fun j => σ j (r j (v j))] at h4
  exact h4

/-- **Proposition 10.12** (Börgers, p. 196; Hylland 1980). A finite mechanism, a type space
with a large variety of certainties on which every utility function without ties belongs to a payoff
type, and a belief-independent Bayesian equilibrium. They satisfy positive and negative unanimity if
and only if they are a random dictatorship. Any finite number of agents, any finite set of at
least three candidates. -/
theorem proposition_10_12 (hC : 3 ≤ Fintype.card C) {U : ∀ i, Θ i → StrictUtility C}
    (hU : ∀ i, Function.Surjective (U i)) {θ : ∀ i, T i → Θ i}
    {β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)}
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] (hθ : HasLargeVarietyOfCertainties θ β)
    {g : (∀ i, S i) → CandidateLottery C} {σ : ∀ i, T i → CandidateLottery (S i)}
    (hσ : IsBayesianMechanismEquilibrium U θ β g σ) (hb : IsBeliefIndependent θ σ) :
    MechanismPositiveUnanimity U θ g σ ∧ MechanismNegativeUnanimity U θ g σ ↔
      IsMechanismRandomDictatorship U θ g σ := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := C) (by omega)
  have : ∀ i, Nonempty (Θ i) := fun i => ⟨(hU i (nearPair a b 1)).choose⟩
  constructor
  · rintro ⟨hpos, -⟩
    obtain ⟨σ', h1, h2⟩ := exists_exPost_of_beliefIndependent hθ hσ hb
    have hsurj : ∀ v : ∀ i, Θ i, ∃ τ : ∀ i, T i, ∀ i, θ i (τ i) = v i := fun v =>
      ⟨fun i => (hθ i v).choose, fun i => (hθ i v).choose_spec.1⟩
    obtain ⟨p, hp0, hp1, hp⟩ := hylland_mechanism_ex_post hC hU h2 (fun v x hx => by
      obtain ⟨τ, hτ⟩ := hsurj v
      have h3 := hpos τ x fun i => by
        rw [hτ]
        exact hx i
      simpa only [h1, hτ] using h3)
    refine ⟨p, hp0, hp1, fun τ x => ?_⟩
    simp only [h1]
    exact hp (fun i => θ i (τ i)) x
  · rintro ⟨p, hp0, hp1, hp⟩
    refine ⟨fun τ x hx => ?_, fun τ x hx => ?_⟩
    · simp only [hp, dictatorshipProb, hx, ↓reduceIte, hp1]
    · have h1 : ∀ i, ¬ IsBestCandidate (U i (θ i (τ i))).1 x := fun i hbest => by
        have h2 : ∀ y, y = x := fun y =>
          (U i (θ i (τ i))).2 (le_antisymm (hbest y) (hx i y))
        exact hab ((h2 a).trans (h2 b).symm)
      simp only [hp, dictatorshipProb, h1, ↓reduceIte, Finset.sum_const_zero]

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- **Proposition 10.12** (Börgers, p. 196) in the setting of the book, two agents and three
candidates, with the formula (10.11): there is `p ∈ [0, 1]` such that at every type vector the best
candidate of agent 1 has the weight `p` and that of agent 2 the weight `1 - p`. -/
theorem proposition_10_12_book {S Θ T : Fin 2 → Type*} [∀ i, Fintype (S i)]
    [∀ i, MeasurableSpace (T i)] {U : ∀ i, Θ i → StrictUtility (Fin 3)}
    (hU : ∀ i, Function.Surjective (U i)) {θ : ∀ i, T i → Θ i}
    {β : ∀ i, T i → MeasureTheory.Measure (∀ j : {j // j ≠ i}, T j)}
    [∀ i τ, MeasureTheory.IsProbabilityMeasure (β i τ)] (hθ : HasLargeVarietyOfCertainties θ β)
    {g : (∀ i, S i) → CandidateLottery (Fin 3)} {σ : ∀ i, T i → CandidateLottery (S i)}
    (hσ : IsBayesianMechanismEquilibrium U θ β g σ) (hb : IsBeliefIndependent θ σ) :
    MechanismPositiveUnanimity U θ g σ ∧ MechanismNegativeUnanimity U θ g σ ↔
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (τ : ∀ i, T i) (x : Fin 3),
        (mechanismOutcome g fun i => σ i (τ i)).1 x =
          dictatorshipProb ![p, 1 - p] (fun i => (U i (θ i (τ i))).1) x := by
  rw [proposition_10_12 (by simp) hU hθ hσ hb]
  constructor
  · rintro ⟨q, hq0, hq1, hq⟩
    rw [Fin.sum_univ_two] at hq1
    have h1 : q = ![q 0, 1 - q 0] := by
      funext i
      fin_cases i
      · rfl
      · exact eq_sub_of_add_eq' hq1
    exact ⟨q 0, hq0 0, by linarith [hq0 1], fun τ x => by rw [hq τ x, ← h1]⟩
  · rintro ⟨p, hp0, hp1, hp⟩
    refine ⟨![p, 1 - p], fun i => ?_, by simp [Fin.sum_univ_two], hp⟩
    fin_cases i
    · exact hp0
    · exact sub_nonneg.2 hp1

end Borgers.RobertsHylland
