/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import BorgersRobertsHylland.HyllandMechanism
import BorgersRobustDesign.TypeSpaces

/-!
# Voting revisited: the model, unanimity and random dictatorship

Börgers, *An Introduction to the Theory of Mechanism Design*, Section 10.11 (pp. 195-197, 200).

Alternatives are candidates `C`; utility is not transferable. Values are private and no agent is
indifferent between two candidates: `U i : Θ i → StrictUtility C` is the von Neumann-Morgenstern
utility function of a payoff type. The book has two agents and three candidates. Here the agents
`ι` are any finite set and `C` is any finite set, as the book says is possible (p. 195). The weight
`p` of the random dictatorship becomes a distribution `P` on the agents, for two agents
`bookWeights p`.

* `PositiveUnanimity`, `NegativeUnanimity`: Definition 10.17, with (10.9), (10.10) in
  `equation_10_9`.
* `IsDictatorial`: Definition 10.18.
* `dictatorship`, `dictatorStrategy`: Definition 10.19; `randomDictatorship_equilibrium`.
* `equityOf`: the welfare of a candidate in Definition 10.21.
-/

namespace Borgers.RobustDesign

open DominantDesign (Others others others_apply others_update)
open RobertsHylland (StrictUtility IsBestCandidate IsWorstCandidate dictatorshipProb
  bestCandidate_unique exists_bestCandidate)

variable {ι : Type*} {Θ T S : ι → Type*} {C : Type*}

/-! ## Preferences -/

/-- The utility functions of the voting model (Börgers, p. 195): agent `i` cares only about the
candidate and his own payoff type. -/
def votingUtility (U : (i : ι) → Θ i → StrictUtility C) : ι → C → ((i : ι) → Θ i) → ℝ :=
  fun i a θ => (U i (θ i)).1 a

/-- The utility function of type `x` of agent `i`. -/
def typeUtility (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T) (i : ι) (x : T i) :
    C → ℝ := (U i (𝒯.payoffType i x)).1

theorem typeUtility_injective (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T) (i : ι)
    (x : T i) : Function.Injective (typeUtility U 𝒯 i x) := (U i (𝒯.payoffType i x)).2

/-- The most preferred candidate. -/
noncomputable def bestOf [Finite C] [Nonempty C] (u : C → ℝ) : C :=
  (exists_bestCandidate u).choose

theorem bestOf_spec [Finite C] [Nonempty C] (u : C → ℝ) (x : C) : u x ≤ u (bestOf u) :=
  (exists_bestCandidate u).choose_spec x

theorem eq_bestOf [Finite C] [Nonempty C] {u : C → ℝ} (hu : Function.Injective u) {x : C}
    (hx : IsBestCandidate u x) : x = bestOf u := bestCandidate_unique hu hx (bestOf_spec u)

/-- The least preferred candidate. -/
noncomputable def worstOf [Finite C] [Nonempty C] (u : C → ℝ) : C := bestOf fun x => -u x

theorem worstOf_spec [Finite C] [Nonempty C] (u : C → ℝ) (x : C) : u (worstOf u) ≤ u x :=
  neg_le_neg_iff.1 (bestOf_spec (fun x => -u x) x)

theorem eq_worstOf [Finite C] [Nonempty C] {u : C → ℝ} (hu : Function.Injective u) {x : C}
    (hx : IsWorstCandidate u x) : x = worstOf u :=
  hu (le_antisymm (hx _) (worstOf_spec u x))

/-- With two candidates the best one is not the worst one. -/
theorem worst_ne_best [Nontrivial C] {u : C → ℝ} (hu : Function.Injective u) {x y : C}
    (hx : IsWorstCandidate u x) (hy : IsBestCandidate u y) : x ≠ y := by
  rintro rfl
  obtain ⟨z, hz⟩ := exists_ne x
  exact hz (hu (le_antisymm (hy z) (hx z)))

theorem worstOf_ne_bestOf [Finite C] [Nontrivial C] {u : C → ℝ} (hu : Function.Injective u) :
    worstOf u ≠ bestOf u := worst_ne_best hu (worstOf_spec u) (bestOf_spec u)

/-! ## Ex post equity of a candidate -/

open Classical in
/-- The welfare of a candidate in **Definition 10.21** (Börgers, p. 200), if the utility functions
are `v i`: one if all agents like him best, zero if some agent likes him least, else one half. -/
noncomputable def equityOf (v : ι → C → ℝ) (x : C) : ℝ :=
  if ∀ i, IsBestCandidate (v i) x then 1
  else if ∃ i, IsWorstCandidate (v i) x then 0 else 1 / 2

theorem equityOf_eq_one {v : ι → C → ℝ} {x : C} (h : ∀ i, IsBestCandidate (v i) x) :
    equityOf v x = 1 := by
  simp only [equityOf, h, implies_true, ↓reduceIte]

theorem equityOf_eq_zero [Nontrivial C] {v : ι → C → ℝ} (hv : ∀ i, Function.Injective (v i))
    {x : C} {i : ι} (h : IsWorstCandidate (v i) x) : equityOf v x = 0 := by
  have h1 : ¬ ∀ i, IsBestCandidate (v i) x := fun h' => worst_ne_best (hv i) h (h' i) rfl
  have h2 : ∃ i, IsWorstCandidate (v i) x := ⟨i, h⟩
  simp only [equityOf, h1, h2, ↓reduceIte]

theorem equityOf_eq_half {v : ι → C → ℝ} {x : C} {i : ι} (h : ¬ IsBestCandidate (v i) x)
    (h' : ∀ i, ¬ IsWorstCandidate (v i) x) : equityOf v x = 1 / 2 := by
  have h1 : ¬ ∀ i, IsBestCandidate (v i) x := fun h' => h (h' i)
  have h2 : ¬ ∃ i, IsWorstCandidate (v i) x := fun ⟨i, hi⟩ => h' i hi
  simp only [equityOf, h1, h2, ↓reduceIte]

/-- A candidate who is not liked best by all has at most the welfare one half. -/
theorem equityOf_le_half {v : ι → C → ℝ} {x : C} {i : ι} (h : ¬ IsBestCandidate (v i) x) :
    equityOf v x ≤ 1 / 2 := by
  have h1 : ¬ ∀ i, IsBestCandidate (v i) x := fun h' => h (h' i)
  simp only [equityOf, h1, ↓reduceIte]
  split_ifs <;> norm_num

/-- A candidate whom nobody likes least has at least the welfare one half. -/
theorem half_le_equityOf {v : ι → C → ℝ} {x : C} (h : ∀ i, ¬ IsWorstCandidate (v i) x) :
    1 / 2 ≤ equityOf v x := by
  have h2 : ¬ ∃ i, IsWorstCandidate (v i) x := fun ⟨i, hi⟩ => h i hi
  simp only [equityOf, h2, ↓reduceIte]
  split_ifs <;> norm_num

/-! ## Expected utility in the voting model -/

variable [Fintype ι] [DecidableEq ι] {U : (i : ι) → Θ i → StrictUtility C} {𝒯 : TypeSpace Θ T}
  {M : Mechanism S C} {σ : StrategyProfile T S}

omit [Fintype ι] in
theorem votingUtility_combine (i : ι) (x : T i) (η : Others T i) (a : C) :
    votingUtility U i a (𝒯.payoffTypes (combine i x η)) = typeUtility U 𝒯 i x a := by
  simp [votingUtility, typeUtility]

/-- Expected utility from a pure strategy: the expected value over the types of the others and
over their mixed strategies. -/
theorem interimUtility_voting (i : ι) (x : T i) (s : S i) :
    interimUtility (votingUtility U) 𝒯 M σ i x (dirac s) = expect (𝒯.belief i x) fun η =>
      expect (independent (σ.atOthers i η)) fun t =>
        expect (M.outcome (combine i s t)) (typeUtility U 𝒯 i x) := by
  unfold interimUtility
  refine congrArg _ (funext fun η => ?_)
  rw [funext (votingUtility_combine (U := U) (𝒯 := 𝒯) i x η), Mechanism.mixedOutcome, expect_bind,
    expect_independent_combine, expect_dirac]

/-- Expected utility of a type which follows the strategy `σ`. -/
theorem interimUtility_voting_self (i : ι) (x : T i) :
    interimUtility (votingUtility U) 𝒯 M σ i x (σ i x) = expect (𝒯.belief i x) fun η =>
      expect (M.outcomeAt σ (combine i x η)) (typeUtility U 𝒯 i x) := by
  simp only [interimUtility, votingUtility_combine, Mechanism.outcomeAt,
    StrategyProfile.at_combine]

/-- The outcome if all agents play pure strategies. -/
theorem outcomeAt_of_dirac {τ : (i : ι) → T i} {s : (i : ι) → S i}
    (h : ∀ i, σ i (τ i) = dirac (s i)) : M.outcomeAt σ τ = M.outcome s := by
  have h1 : σ.at τ = fun i => dirac (s i) := funext h
  unfold Mechanism.outcomeAt
  rw [h1]
  exact mixedOutcome_dirac M s

/-- The expected value of a function of the outcome is the expected value over the strategies. -/
theorem expect_outcomeAt (τ : (i : ι) → T i) (f : C → ℝ) :
    expect (M.outcomeAt σ τ) f = expect (independent (σ.at τ)) fun s => expect (M.outcome s) f :=
  expect_bind _ _ _

/-! ## Unanimity and random dictatorship -/

/-- **Definition 10.17 (i)** (Börgers, p. 196). Positive unanimity: a candidate whom all agents
prefer most is chosen with probability one. -/
def PositiveUnanimity (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S C) (σ : StrategyProfile T S) : Prop :=
  ∀ (τ : (i : ι) → T i) (x : C), (∀ i, IsBestCandidate (typeUtility U 𝒯 i (τ i)) x) →
    (M.outcomeAt σ τ).weights x = 1

/-- **Definition 10.17 (ii)** (Börgers, p. 196). Negative unanimity: a candidate whom all agents
prefer least is chosen with probability zero. -/
def NegativeUnanimity (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S C) (σ : StrategyProfile T S) : Prop :=
  ∀ (τ : (i : ι) → T i) (x : C), (∀ i, IsWorstCandidate (typeUtility U 𝒯 i (τ i)) x) →
    (M.outcomeAt σ τ).weights x = 0

/-- The left side of **(10.9)**, **(10.10)** and **(10.11)** (Börgers, p. 196): in
a finite mechanism the probability of candidate `x` is the sum over the strategy vectors `s` of the
probability of `s` times the probability `g(s)[x]`. -/
theorem equation_10_9 [∀ i, Fintype (S i)] (τ : (i : ι) → T i) (x : C) :
    (M.outcomeAt σ τ).weights x =
      ∑ s : (i : ι) → S i, (∏ i, (σ i (τ i)).weights (s i)) * (M.outcome s).weights x := by
  classical
  rw [← expect_single, expect_outcomeAt, expect_eq_sum]
  simp only [expect_single, independent_weights]
  rfl

/-- **Definition 10.18** (Börgers, p. 196), for any number of agents. A mechanism and a strategy
vector are a random dictatorship if there are fixed weights `P` such that at all type vectors each
candidate has the total weight of the agents who like him best. -/
def IsDictatorial (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (M : Mechanism S C) (σ : StrategyProfile T S) : Prop :=
  ∃ P : Lottery ι, ∀ (τ : (i : ι) → T i) (x : C),
    (M.outcomeAt σ τ).weights x = dictatorshipProb P.weights (fun i => typeUtility U 𝒯 i (τ i)) x

/-- The weights `p` and `1 - p` of the two agents in the book. -/
noncomputable def bookWeights (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Lottery (Fin 2) :=
  lotteryOf ![p, 1 - p] (fun i => by fin_cases i <;> simp [h0, h1]) (by simp)

theorem expect_bookWeights {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Fin 2 → ℝ) :
    expect (bookWeights p h0 h1) f = p * f 0 + (1 - p) * f 1 := by
  simp [bookWeights, expect_lotteryOf]

/-- Two agents: **(10.11)** with one number `p` (Börgers, p. 196). -/
theorem isDictatorial_two_iff {Θ T S : Fin 2 → Type*} {U : (i : Fin 2) → Θ i → StrictUtility C}
    {𝒯 : TypeSpace Θ T} {M : Mechanism S C} {σ : StrategyProfile T S} :
    IsDictatorial U 𝒯 M σ ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (τ : (i : Fin 2) → T i) (x : C),
      (M.outcomeAt σ τ).weights x =
        dictatorshipProb ![p, 1 - p] (fun i => typeUtility U 𝒯 i (τ i)) x := by
  constructor
  · rintro ⟨P, hP⟩
    have h1 : P.weights 0 + P.weights 1 = 1 := by
      have := expect_eq_sum P fun _ => 1
      rw [expect_const, Fin.sum_univ_two] at this
      linarith
    have h0 : ⇑P.weights = ![P.weights 0, 1 - P.weights 0] := by
      funext i
      fin_cases i
      · rfl
      · exact eq_sub_of_add_eq' h1
    have h2 := Convexity.StdSimplex.weights_nonneg (w := P) 1
    exact ⟨P.weights 0, Convexity.StdSimplex.weights_nonneg _, by linarith,
      fun τ x => by rw [hP τ x, ← h0]⟩
  · rintro ⟨p, h0, h1, h⟩
    exact ⟨bookWeights p h0 h1, h⟩

/-! ## The random dictatorship mechanism -/

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 10.19 (i), (ii)** (Börgers, p. 197). Strategies are candidates, and the candidate
named by agent `i` is chosen with probability `P i`. -/
noncomputable def dictatorship [Nonempty C] (P : Lottery ι) : Mechanism (fun _ : ι => C) C where
  nonempty _ := inferInstance
  outcome s := P.map s

omit [Fintype ι] [DecidableEq ι] in
/-- **Definition 10.19 (iii)** (Börgers, p. 197): every type names the candidate whom he likes
best. -/
noncomputable def dictatorStrategy [Finite C] [Nonempty C] (U : (i : ι) → Θ i → StrictUtility C)
    (𝒯 : TypeSpace Θ T) : StrategyProfile T fun _ => C :=
  fun i x => dirac (bestOf (typeUtility U 𝒯 i x))

omit [DecidableEq ι] in
/-- The formula in **Definition 10.19 (ii)**: candidate `x` has the total weight of the agents who
name `x`. -/
theorem definition_10_19_weights [DecidableEq C] [Nonempty C] (P : Lottery ι) (s : ι → C) (x : C) :
    ((dictatorship P).outcome s).weights x = ∑ i, if s i = x then P.weights i else 0 := by
  rw [← expect_single]
  change expect (P.map s) _ = _
  rw [expect_map, expect_eq_sum]
  simp

variable [Finite C] [Nonempty C] {P : Lottery ι}

/-- The outcome of random dictatorship: the best candidate of agent `i` with probability `P i`. -/
theorem dictatorship_outcomeAt (P : Lottery ι) (τ : (i : ι) → T i) :
    (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ =
      P.map fun i => bestOf (typeUtility U 𝒯 i (τ i)) :=
  outcomeAt_of_dirac fun _ => rfl

/-- The expected value of a function of the outcome of random dictatorship. -/
theorem expect_dictatorship (P : Lottery ι) (τ : (i : ι) → T i) (f : C → ℝ) :
    expect ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ) f =
      expect P fun i => f (bestOf (typeUtility U 𝒯 i (τ i))) := by
  rw [dictatorship_outcomeAt, expect_map]

theorem dictatorship_weights (P : Lottery ι) (τ : (i : ι) → T i) (x : C) :
    ((dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ).weights x =
      dictatorshipProb P.weights (fun i => typeUtility U 𝒯 i (τ i)) x := by
  classical
  rw [← expect_single, expect_dictatorship, expect_eq_sum, dictatorshipProb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : bestOf (typeUtility U 𝒯 i (τ i)) = x ↔
      IsBestCandidate (typeUtility U 𝒯 i (τ i)) x :=
    ⟨fun h => h ▸ bestOf_spec _, fun h => (eq_bestOf (typeUtility_injective U 𝒯 i (τ i)) h).symm⟩
  simp only [h, mul_ite, mul_one, mul_zero]

/-- **Definition 10.19** (Börgers, p. 197): mechanism and strategies are a random dictatorship in
the sense of Definition 10.18. -/
theorem randomDictatorship_isDictatorial (P : Lottery ι) :
    IsDictatorial U 𝒯 (dictatorship P) (dictatorStrategy U 𝒯) :=
  ⟨P, dictatorship_weights P⟩

/-- **Definition 10.19** (Börgers, p. 197): to name the best candidate is a Bayesian equilibrium, on
every type space; it is optimal also ex post. -/
theorem randomDictatorship_equilibrium (U : (i : ι) → Θ i → StrictUtility C) (𝒯 : TypeSpace Θ T)
    (P : Lottery ι) : IsBayesianEquilibrium (votingUtility U) 𝒯 (dictatorship P)
      (dictatorStrategy U 𝒯) := by
  rw [isBayesianEquilibrium_iff_pure]
  intro i x s
  rw [dictatorStrategy, interimUtility_voting, interimUtility_voting]
  refine expect_mono fun η _ => expect_mono fun t _ => ?_
  change expect (P.map _) _ ≤ expect (P.map _) _
  rw [expect_map, expect_map]
  refine expect_mono fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [combine_same, combine_same]
    exact bestOf_spec _ s
  · rw [combine_ne _ _ _ hj, combine_ne _ _ _ hj]

omit [Fintype ι] [DecidableEq ι] in
/-- The equilibrium of random dictatorship is belief-independent (Definition 10.12). -/
theorem randomDictatorship_beliefIndependent :
    IsBeliefIndependent 𝒯 (dictatorStrategy U 𝒯) := by
  intro i x y h
  simp only [dictatorStrategy, typeUtility, h]

omit [Fintype ι] [DecidableEq ι] in
/-- In every equilibrium of the form of Definition 10.19 (iii) the strategies are
`dictatorStrategy`: a strategy which puts probability one on the best candidates is unique. -/
theorem dictatorStrategy_unique {σ : StrategyProfile T fun _ => C}
    (h : ∀ i x, prob (σ i x) {c | IsBestCandidate (typeUtility U 𝒯 i x) c} = 1) :
    σ = dictatorStrategy U 𝒯 := by
  funext i x
  exact eq_dirac_of_support fun c hc =>
    eq_bestOf (typeUtility_injective U 𝒯 i x) (prob_eq_one_iff.1 (h i x) c hc)

omit [Nonempty C] [Finite C] in
/-- Any two mechanisms with strategies which are random dictatorships with the same weights lead to
the same lotteries over candidates (Börgers, p. 197: it is enough to consider Definition 10.19). -/
theorem outcomeAt_eq_of_dictatorial {S' : ι → Type*} {M' : Mechanism S' C}
    {σ' : StrategyProfile T S'} {w : ι → ℝ}
    (h : ∀ τ x, (M.outcomeAt σ τ).weights x =
      dictatorshipProb w (fun i => typeUtility U 𝒯 i (τ i)) x)
    (h' : ∀ τ x, (M'.outcomeAt σ' τ).weights x =
      dictatorshipProb w (fun i => typeUtility U 𝒯 i (τ i)) x) (τ : (i : ι) → T i) :
    M.outcomeAt σ τ = M'.outcomeAt σ' τ :=
  Convexity.StdSimplex.ext (Finsupp.ext fun x => (h τ x).trans (h' τ x).symm)

/-- Every random dictatorship in the sense of Definition 10.18 has the outcomes of the mechanism of
Definition 10.19 with some weights `P` (Börgers, p. 197). -/
theorem claim_10_11_without_loss (h : IsDictatorial U 𝒯 M σ) :
    ∃ P : Lottery ι, ∀ τ, M.outcomeAt σ τ =
      (dictatorship P).outcomeAt (dictatorStrategy U 𝒯) τ := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, outcomeAt_eq_of_dictatorial hP (dictatorship_weights P)⟩

end Borgers.RobustDesign
