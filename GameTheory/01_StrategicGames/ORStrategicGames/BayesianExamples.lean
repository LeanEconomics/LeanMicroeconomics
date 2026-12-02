/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORStrategicGames.BayesianGame
import ORStrategicGames.AuctionsAttrition

/-!
# Bayesian games: examples and comments

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 2, §2.6.1-§2.6.3 (pp. 27-29).

* **Only lotteries with the same marginal on `Ω` matter** (`claim_2_6_e`, p. 27): the marginal
  on `Ω` of `Lᵢ(a*, tᵢ)` is the posterior of `tᵢ` for every `a*` (`lottery_map_snd`), so two
  Bayesian games whose preferences agree on such pairs of lotteries have the same equilibria.
* **Finite state spaces** (tools): with expected-payoff preferences the equilibrium conditions
  compare prior-weighted sums over `τᵢ⁻¹(tᵢ)` (`isNashEquilibrium_ofExpectedPayoff_iff`,
  `agentForm_pref_ofExpectedPayoff_iff`, `sum_posterior_mul`).
* **Example 27.1** (second-price auction): `secondPriceBayes` with the product prior `iidPrior`;
  bidding one's valuation is weakly dominant for every type (`example_27_1_weaklyDominant`) and
  the truthful profile is a Nash equilibrium (`example_27_1`). Built on `secondPriceU` and the
  bounds of Exercise 18.3.
* **Exercise 27.2** (BoS with uncertain preferences): `bosBayes` for arbitrary (possibly
  different) priors on the type profiles; the complete list of Nash equilibria as a function of
  the posterior beliefs `bosBelief` (`exercise_27_2_a`: all-Bach, all-Stravinsky, and four
  type-contingent profiles under explicit belief inequalities); with the uniform prior there is
  an equilibrium with miscoordination of positive probability (`exercise_27_2_b`).
* **Exercise 28.1** (exchange game): `exchangeGame` (prizes in a finite `S ⊆ ℝ`, common prior
  `F ⊗ F`); equilibria characterised by the gains from exchanging (`exchangeGain`,
  `exchangeGame_isNashEquilibrium_iff`); the unravelling argument shows that every type that
  chooses Exchange in an equilibrium holds the smallest prize (`exercise_28_1_b`,
  `exercise_28_1_b_exchange`; the bound is attained, `exercise_28_1_b_attained`); under the
  weak reading of "willing" the claim fails (`exercise_28_1_weak_reading_false`,
  `exercise_28_1_instance`).
* **Exercise 28.2** (more information may hurt): `moreInfoGame` (player 1 informed, player 2
  not) has a unique equilibrium giving player 2 the payoff `15/4`; each complete-information
  game `moreInfoComplete ω` has a unique equilibrium giving him `1` (`exercise_28_2`).
* **Uncertainty about knowledge** (§2.6.3, `claim_2_6_h`): knowledge as `BayesianGame.Knows`;
  the three-state example (`knowSignal`, instance `knowGame`).

Not formalised: the common-prior remark of §2.6.3 (forward reference to §5.3) and the
Mertens–Zamir universal type space (the book omits the argument).

Departures (see `docs/corrections.md`): Example 27.1 and Exercise 28.1 need full-support
distributions (positivity in Definition 25.1); Exercise 28.1 is proved for "willing to exchange"
read as "chooses Exchange", and refuted under the weak reading.
-/

namespace OR.StrategicGames

open Kreps.ChoicePreferenceUtility Function
open scoped ENNReal

variable {ι Ω : Type*} {A T : ι → Type*}

/-! ### Only lotteries with the same marginal on `Ω` are compared (§2.6.1, p. 27) -/

/-- The marginal on `Ω` of the lottery `Lᵢ(a*, tᵢ)` is the posterior of `tᵢ`, whatever `a*`. -/
theorem BayesianGame.lottery_map_snd (G : BayesianGame ι Ω A T) (i : ι)
    (a : (k : Σ i, T i) → A k.1) (t : T i) :
    (G.lottery i a t).map Prod.snd = G.posterior i t := by
  rw [BayesianGame.lottery, PMF.map_comp]
  exact PMF.map_id _

/-- **Claim** (O&R, §2.6.1, p. 27). The distribution over `Ω` of the lottery `Lᵢ(a*, tᵢ)` is
player `i`'s posterior after `tᵢ`, the same for every profile `a*`; so to determine the Nash
equilibria one needs to know only how each player compares lotteries over `A × Ω` with the same
distribution over `Ω`: two Bayesian games that differ only in preferences that agree on all such
pairs of lotteries have the same Nash equilibria. -/
theorem claim_2_6_e (G : BayesianGame ι Ω A T)
    (pref' : ι → PMF (Profile A × Ω) → PMF (Profile A × Ω) → Prop)
    (hpref' : ∀ i, IsPreference (pref' i))
    (h : ∀ i (L L' : PMF (Profile A × Ω)), L.map Prod.snd = L'.map Prod.snd →
      (G.pref i L L' ↔ pref' i L L')) :
    (∀ i (a b : (k : Σ i, T i) → A k.1) (t : T i),
      (G.lottery i a t).map Prod.snd = G.posterior i t ∧
        (G.lottery i a t).map Prod.snd = (G.lottery i b t).map Prod.snd) ∧
    ∀ a, ({ G with pref := pref', isPreference := hpref' } :
      BayesianGame ι Ω A T).IsNashEquilibrium a ↔ G.IsNashEquilibrium a := by
  refine ⟨fun i a b t => ⟨G.lottery_map_snd i a t, by
    rw [G.lottery_map_snd, G.lottery_map_snd]⟩, fun a => ?_⟩
  rw [BayesianGame.definition_26_1, BayesianGame.definition_26_1]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun b =>
    forall_congr' fun _ => ?_
  exact (h i (G.lottery i a t) (G.lottery i b t)
    (by rw [G.lottery_map_snd, G.lottery_map_snd])).symm

/-- An instance of the hypotheses of `claim_2_6_e`: replacing the preferences of `coinGame` by
the same preferences gives the same equilibria (and any preference agrees with itself). -/
theorem claim_2_6_e_instance (a : (k : Σ _ : Fin 2, Bool) → Bool) :
    BayesianGame.IsNashEquilibrium { (coinGame (Fin 2)) with
        pref := (coinGame (Fin 2)).pref, isPreference := (coinGame (Fin 2)).isPreference } a ↔
      a = fun _ => true := by
  rw [(claim_2_6_e (coinGame (Fin 2)) _ _ fun _ _ _ _ => Iff.rfl).2 a,
    coinGame_isNashEquilibrium_iff]

/-! ### Expected payoffs over finitely many states -/

/-- With finitely many states, the posterior expectation of `f` is the prior-weighted sum over
the states that send the signal `tᵢ`, divided by `pᵢ(τᵢ⁻¹(tᵢ))`. -/
theorem BayesianGame.sum_posterior_mul [∀ i, DecidableEq (T i)] [Fintype Ω]
    (G : BayesianGame ι Ω A T) (i : ι) (t : T i) (f : Ω → ℝ) :
    ∑ ω, (G.posterior i t ω).toReal * f ω =
      (∑ ω, if G.signal i ω = t then (G.prior i ω).toReal * f ω else 0) /
        (G.typeProb i t).toReal := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : G.signal i ω = t
  · rw [G.posterior_apply_of_eq h, ENNReal.toReal_div]
    simp only [h, ↓reduceIte]
    ring
  · rw [G.posterior_apply_of_ne h]
    simp only [h, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_div]

/-- The probability `pᵢ(τᵢ⁻¹(tᵢ))` of a type, as a positive real number. -/
theorem BayesianGame.typeProb_toReal_pos (G : BayesianGame ι Ω A T) (i : ι) (t : T i) :
    0 < (G.typeProb i t).toReal :=
  ENNReal.toReal_pos (G.typeProb_ne_zero i t) (G.typeProb_ne_top i t)

/-- Nash equilibria of a Bayesian game with expected-payoff preferences and finitely many states:
no type `(i, tᵢ)` gains by a deviation `x`, comparing the prior-weighted sums of `uᵢ` over the
states in `τᵢ⁻¹(tᵢ)` (the posterior expectations multiplied by `pᵢ(τᵢ⁻¹(tᵢ)) > 0`). -/
theorem BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff [DecidableEq ι]
    [∀ i, DecidableEq (T i)] [Fintype Ω] (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → Profile A × Ω → ℝ) (a : (k : Σ i, T i) → A k.1) :
    (ofExpectedPayoff signal prior hpos u).IsNashEquilibrium a ↔ ∀ i (t : T i) (x : A i),
      (∑ ω, if signal i ω = t then
          (prior i ω).toReal * u i (fun j => update a ⟨i, t⟩ x ⟨j, signal j ω⟩, ω) else 0) ≤
        ∑ ω, if signal i ω = t then
          (prior i ω).toReal * u i (fun j => a ⟨j, signal j ω⟩, ω) else 0 := by
  set G := ofExpectedPayoff signal prior hpos u with hG
  rw [BayesianGame.IsNashEquilibrium, StrategicGame.isNashEquilibrium_iff_update, Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun x => ?_
  change pmfExpectation (G.lottery i (update a ⟨i, t⟩ x) t) (u i) ≤
    pmfExpectation (G.lottery i a t) (u i) ↔ _
  rw [G.pmfExpectation_lottery, G.pmfExpectation_lottery, tsum_fintype, tsum_fintype,
    G.sum_posterior_mul, G.sum_posterior_mul, div_le_div_iff_of_pos_right
      (G.typeProb_toReal_pos i t)]
  rfl

/-- The preference of type `(i, tᵢ)` in the agent form of a Bayesian game with expected-payoff
preferences and finitely many states: compare the prior-weighted sums of `uᵢ` over `τᵢ⁻¹(tᵢ)`. -/
theorem BayesianGame.agentForm_pref_ofExpectedPayoff_iff [∀ i, DecidableEq (T i)] [Fintype Ω]
    (signal : (i : ι) → Ω → T i) (prior : ι → PMF Ω)
    (hpos : ∀ i (t : T i), 0 < (prior i).toOuterMeasure (signal i ⁻¹' {t}))
    (u : ι → Profile A × Ω → ℝ) (k : Σ i, T i) (b b' : (k : Σ i, T i) → A k.1) :
    (ofExpectedPayoff signal prior hpos u).agentForm.pref k b b' ↔
      (∑ ω, if signal k.1 ω = k.2 then
          (prior k.1 ω).toReal * u k.1 (fun j => b' ⟨j, signal j ω⟩, ω) else 0) ≤
        ∑ ω, if signal k.1 ω = k.2 then
          (prior k.1 ω).toReal * u k.1 (fun j => b ⟨j, signal j ω⟩, ω) else 0 := by
  set G := ofExpectedPayoff signal prior hpos u with hG
  change pmfExpectation (G.lottery k.1 b' k.2) (u k.1) ≤
    pmfExpectation (G.lottery k.1 b k.2) (u k.1) ↔ _
  rw [G.pmfExpectation_lottery, G.pmfExpectation_lottery, tsum_fintype, tsum_fintype,
    G.sum_posterior_mul, G.sum_posterior_mul, div_le_div_iff_of_pos_right
      (G.typeProb_toReal_pos k.1 k.2)]
  rfl

/-- The prior-weighted sum of `uᵢ` over `τᵢ⁻¹(tᵢ)` is the posterior expectation times the
probability of `tᵢ`: the left-hand sides of `isNashEquilibrium_ofExpectedPayoff_iff` are the
expected payoffs `E[uᵢ | tᵢ] pᵢ(τᵢ⁻¹(tᵢ))`. -/
theorem BayesianGame.pmfExpectation_lottery_fintype [∀ i, DecidableEq (T i)] [Fintype Ω]
    (G : BayesianGame ι Ω A T) (i : ι) (a : (k : Σ i, T i) → A k.1) (t : T i)
    (u : Profile A × Ω → ℝ) :
    pmfExpectation (G.lottery i a t) u * (G.typeProb i t).toReal =
      ∑ ω, if G.signal i ω = t then (G.prior i ω).toReal * u (G.outcome a ω, ω) else 0 := by
  rw [G.pmfExpectation_lottery, tsum_fintype, G.sum_posterior_mul,
    div_mul_cancel₀ _ (G.typeProb_toReal_pos i t).ne']

/-! ### Example 27.1: the second-price auction, each bidder knowing his valuation (p. 27) -/

/-- The product `pᵢ(v₁, …, vₙ) = ∏ⱼ π(vⱼ)` of a distribution `π` on the finite set `V`: the
valuations are independent and identically distributed. -/
noncomputable def iidPrior {n : ℕ} {V : Type*} [Fintype V] (ν : PMF V) : PMF (Fin n → V) :=
  PMF.ofFintype (fun ω => ∏ j, ν (ω j)) (by
    have h1 : ∑ v, ν v = 1 := by rw [← ν.tsum_coe]; exact (tsum_fintype _).symm
    calc ∑ ω : Fin n → V, ∏ j, ν (ω j) = ∏ _j : Fin n, ∑ v, ν v := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = 1 := by rw [h1, Finset.prod_const_one])

theorem iidPrior_apply {n : ℕ} {V : Type*} [Fintype V] (ν : PMF V) (ω : Fin n → V) :
    iidPrior ν ω = ∏ j, ν (ω j) :=
  rfl

/-- If `π(v) > 0` for every `v ∈ V`, every signal `vᵢ` has positive probability under the
product prior (the positivity condition of Definition 25.1). -/
theorem iidPrior_pos {n : ℕ} {V : Type*} [Fintype V] (ν : PMF V) (hν : ∀ v, ν v ≠ 0)
    (i : Fin n) (v : V) :
    0 < (iidPrior ν).toOuterMeasure ((fun ω : Fin n → V => ω i) ⁻¹' {v}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨fun _ => v, ?_, rfl⟩
  rw [PMF.mem_support_iff, iidPrior_apply]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => hν v

/-- **Example 27.1** (O&R, p. 27). The second-price auction in which each bidder knows only his
own valuation, as a Bayesian game: players `Fin n`, states `Ω = Vⁿ` (profiles of valuations,
`V` finite, the valuation of `v ∈ V` being `val v ≥ 0`), actions `Aᵢ = ℝ₊`, signals `Tᵢ = V`
with `τᵢ(v) = vᵢ`, priors `pᵢ(v) = ∏ⱼ π(vⱼ)`, and preferences represented by the expectation
of `secondPriceU`, which in state `v` is `vᵢ - max_{j ≠ i} aⱼ` if `i` is the lowest-indexed
highest bidder and `0` otherwise.
The book does not require `π(v) > 0`; it is needed for the positivity condition of
Definition 25.1. -/
noncomputable def secondPriceBayes {n : ℕ} {V : Type*} [Fintype V] (val : V → NNReal)
    (ν : PMF V) (hν : ∀ v, ν v ≠ 0) :
    BayesianGame (Fin n) (Fin n → V) (fun _ => NNReal) (fun _ => V) :=
  BayesianGame.ofExpectedPayoff (fun i ω => ω i) (fun _ => iidPrior ν)
    (fun i v => iidPrior_pos ν hν i v) fun i y => secondPriceU (fun j => (val (y.2 j) : ℝ)) y.1 i

/-- **Example 27.1** (O&R, p. 27). For every type `(i, vᵢ)` of every player, bidding the
valuation `vᵢ` is a weakly dominant action in the agent form: whatever the type-contingent bids
`a*` of all other types, the expected payoff of `(i, vᵢ)` from bidding `vᵢ` is at least that from
any other bid (as in Exercise 18.3). -/
theorem example_27_1_weaklyDominant {n : ℕ} {V : Type*} [Fintype V] (val : V → NNReal)
    (ν : PMF V) (hν : ∀ v, ν v ≠ 0) (i : Fin n) (v : V) :
    (secondPriceBayes val ν hν).agentForm.IsWeaklyDominantAction ⟨i, v⟩ (val v) := by
  classical
  set G := secondPriceBayes val ν hν with hG
  rw [StrategicGame.isWeaklyDominantAction_iff_update]
  intro a y
  change pmfExpectation (G.lottery i (update a ⟨i, v⟩ y) v) _ ≤
    pmfExpectation (G.lottery i (update a ⟨i, v⟩ (val v)) v) _
  rw [G.pmfExpectation_lottery, G.pmfExpectation_lottery, tsum_fintype, tsum_fintype]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hω : ω i = v
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hout : ∀ x, G.outcome (update a ⟨i, v⟩ x) ω = update (G.outcome a ω) i x := by
      intro x
      funext j
      by_cases hj : j = i
      · subst hj
        change update a ⟨j, v⟩ x ⟨j, ω j⟩ = _
        rw [update_self, hω, update_self]
      · have hne : (⟨j, ω j⟩ : Σ _ : Fin n, V) ≠ ⟨i, v⟩ := fun e => hj (congrArg Sigma.fst e)
        change update a ⟨i, v⟩ x ⟨j, ω j⟩ = _
        rw [update_of_ne hne, update_of_ne hj]
        rfl
    change secondPriceU _ (G.outcome (update a ⟨i, v⟩ y) ω) i ≤
      secondPriceU _ (G.outcome (update a ⟨i, v⟩ (val v)) ω) i
    rw [hout, hout]
    have htv : val v = ((val (ω i) : ℝ)).toNNReal := by rw [Real.toNNReal_coe, hω]
    rw [htv, secondPriceU_update_truthful (NNReal.coe_nonneg _)]
    exact secondPriceU_update_le y
  · have hne : G.signal i ω ≠ v := hω
    rw [G.posterior_apply_of_ne hne, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- **Example 27.1** (O&R, p. 27). The truthful profile `a*(i, vᵢ) = vᵢ` (each type bids his
valuation) is a Nash equilibrium of the Bayesian second-price auction. -/
theorem example_27_1 {n : ℕ} {V : Type*} [Fintype V] (val : V → NNReal) (ν : PMF V)
    (hν : ∀ v, ν v ≠ 0) :
    (secondPriceBayes (n := n) val ν hν).IsNashEquilibrium fun k => val k.2 :=
  fun k _ hb => example_27_1_weaklyDominant val ν hν k.1 k.2 _ _ hb.symm rfl

/-- An instance of the hypotheses of Example 27.1: two bidders, valuations `V = Bool` (`0` or
`1`), and the uniform distribution on `V`, which gives every valuation positive probability. -/
theorem example_27_1_instance :
    (secondPriceBayes (n := 2) (fun b : Bool => if b then 1 else 0) (PMF.uniformOfFintype Bool)
      fun _ => by simp).IsNashEquilibrium fun k => if k.2 then 1 else 0 :=
  example_27_1 _ _ _

/-! ### Exercise 27.2: BoS with uncertainty about preferences (pp. 27-28) -/

/-- The signal functions of Exercise 27.2: the state `ω = (t₁, t₂)` is the pair of types, and
player `0` (O&R's player 1) observes `ω.1`, player `1` observes `ω.2`. A type `true` prefers
Bach, `false` Stravinsky. -/
def bosSignal (i : Fin 2) (ω : Bool × Bool) : Bool := if i = 0 then ω.1 else ω.2

/-- The payoff of a type: `2` from going together to its favourite concert, `1` from going
together to the other one, `0` if the players miscoordinate (the payoffs of Figure 16.1; the
action `true` is Bach). -/
def bosTypePayoff (t x y : Bool) : ℝ := if x = y then (if x = t then 2 else 1) else 0

/-- **Exercise 27.2** (O&R, pp. 27-28), [1], the model. BoS with two-sided uncertainty about
preferences as a Bayesian game: players `Fin 2`, states `Ω = Bool × Bool` (type profiles),
signals `τᵢ(ω) = ωᵢ`, actions `Bool` (`true` = Bach), arbitrary priors `pᵢ` (possibly different
across players) giving each own type positive probability, and preferences represented by the
expected payoff `bosTypePayoff`. -/
noncomputable def bosBayes (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) :
    BayesianGame (Fin 2) (Bool × Bool) (fun _ => Bool) (fun _ => Bool) :=
  BayesianGame.ofExpectedPayoff bosSignal prior hpos
    fun i y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0

/-- The state in which player `i` has type `t` and the other player has type `s`. -/
def bosState (i : Fin 2) (t s : Bool) : Bool × Bool := if i = 0 then (t, s) else (s, t)

/-- The belief of type `t` of player `i`: the posterior probability that the other player
prefers Bach. -/
noncomputable def bosBelief (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) : ℝ :=
  ((bosBayes prior hpos).posterior i t (bosState i t true)).toReal

/-- Beliefs are probabilities: `q ≥ 0`. -/
theorem bosBelief_nonneg (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) : 0 ≤ bosBelief prior hpos i t :=
  ENNReal.toReal_nonneg

/-- The posterior of type `t` of player `i` puts `1 - q` on the other player preferring
Stravinsky. -/
theorem bosBelief_compl (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) :
    ((bosBayes prior hpos).posterior i t (bosState i t false)).toReal =
      1 - bosBelief prior hpos i t := by
  set G := bosBayes prior hpos
  have h1 := (G.posterior i t).tsum_coe
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool] at h1
  have hz : ∀ ω, bosSignal i ω ≠ t → G.posterior i t ω = 0 := fun ω h =>
    G.posterior_apply_of_ne h
  have hsum : G.posterior i t (bosState i t true) + G.posterior i t (bosState i t false) = 1 := by
    rw [← h1]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> cases t <;>
      simp [bosState, hz (true, true), hz (true, false), hz (false, true), hz (false, false),
        bosSignal, add_comm]
  have := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one]
    at this
  rw [bosBelief]
  linarith

/-- Beliefs are probabilities: `q ≤ 1`. -/
theorem bosBelief_le_one (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) : bosBelief prior hpos i t ≤ 1 := by
  have h := bosBelief_compl prior hpos i t
  have : (0 : ℝ) ≤ _ := ENNReal.toReal_nonneg (a := (bosBayes prior hpos).posterior i t
    (bosState i t false))
  linarith

theorem bosBayes_signal (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) :
    (bosBayes prior hpos).signal = bosSignal :=
  rfl

/-- The expected payoff of type `t` of player `i` from the lottery `Lᵢ(b, t)`: with probability
`q` (the belief `bosBelief`) the other player is a Bach type and plays `b(1 - i, true)`, with
probability `1 - q` he plays `b(1 - i, false)`. -/
theorem bosBayes_expectedPayoff (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t})) (i : Fin 2)
    (t : Bool) (b : (k : Σ _ : Fin 2, Bool) → Bool) :
    pmfExpectation ((bosBayes prior hpos).lottery i b t)
      (fun y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0) =
      bosBelief prior hpos i t * bosTypePayoff t (b ⟨i, t⟩) (b ⟨1 - i, true⟩) +
        (1 - bosBelief prior hpos i t) * bosTypePayoff t (b ⟨i, t⟩) (b ⟨1 - i, false⟩) := by
  have hz : ∀ ω, bosSignal i ω ≠ t → (bosBayes prior hpos).posterior i t ω = 0 := fun ω h =>
    (bosBayes prior hpos).posterior_apply_of_ne h
  have h1 := bosBelief_compl prior hpos i t
  have h2 : ((bosBayes prior hpos).posterior i t (bosState i t true)).toReal =
      bosBelief prior hpos i t := rfl
  rw [BayesianGame.pmfExpectation_lottery, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> cases t <;> simp [bosState] at h1 h2 <;>
    simp [hz (true, true), hz (true, false), hz (false, true), hz (false, false), bosSignal,
      BayesianGame.outcome, bosBayes_signal, h1, h2, bosTypePayoff]
  all_goals simp only [eq_comm (a := b ⟨1, false⟩), eq_comm (a := b ⟨1, true⟩)]

/-- Nash equilibria of `bosBayes`: every type `t` of every player `i` chooses an action that
maximises its expected payoff given its belief `q` that the other player is a Bach type. -/
theorem bosBayes_isNashEquilibrium_iff (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t}))
    (a : (k : Σ _ : Fin 2, Bool) → Bool) :
    (bosBayes prior hpos).IsNashEquilibrium a ↔ ∀ (i : Fin 2) (t x : Bool),
      bosBelief prior hpos i t * bosTypePayoff t x (a ⟨1 - i, true⟩) +
          (1 - bosBelief prior hpos i t) * bosTypePayoff t x (a ⟨1 - i, false⟩) ≤
        bosBelief prior hpos i t * bosTypePayoff t (a ⟨i, t⟩) (a ⟨1 - i, true⟩) +
          (1 - bosBelief prior hpos i t) * bosTypePayoff t (a ⟨i, t⟩) (a ⟨1 - i, false⟩) := by
  rw [BayesianGame.IsNashEquilibrium, StrategicGame.isNashEquilibrium_iff_update, Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun t => forall_congr' fun x => ?_
  change pmfExpectation ((bosBayes prior hpos).lottery i (update a ⟨i, t⟩ x) t)
      (fun y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0) ≤
    pmfExpectation ((bosBayes prior hpos).lottery i a t)
      (fun y => if y.1 0 = y.1 1 then (if y.1 i = bosSignal i y.2 then 2 else 1) else 0) ↔ _
  have hne : ∀ s, (⟨1 - i, s⟩ : Σ _ : Fin 2, Bool) ≠ ⟨i, t⟩ := by
    intro s h
    have := congrArg Sigma.fst h
    fin_cases i <;> simp at this
  rw [bosBayes_expectedPayoff, bosBayes_expectedPayoff, update_self, update_of_ne (hne true),
    update_of_ne (hne false)]

/-- **Exercise 27.2** (O&R, pp. 27-28), [1]: all Nash equilibria for all possible beliefs. Write
`qᵢ(t)` for the posterior probability that type `t` of player `i` assigns to the other player
preferring Bach (`bosBelief`). A profile of type-contingent actions is a Nash equilibrium iff it
is one of the following:
* everybody goes to Bach, or everybody goes to Stravinsky (for all beliefs);
* each type goes to its favourite concert, when `q₀(B) ≥ 1/3`, `q₀(S) ≤ 2/3`, `q₁(B) ≥ 1/3`,
  `q₁(S) ≤ 2/3`;
* player 1 (`0`) goes to his favourite and player 2 (`1`) to her less preferred concert, when
  `q₀(B) ≤ 2/3`, `q₀(S) ≥ 1/3`, `q₁(B) ≤ 1/3`, `q₁(S) ≥ 2/3`;
* the same with the roles exchanged;
* each type goes to its less preferred concert, when `q₀(B) ≥ 2/3`, `q₀(S) ≤ 1/3`,
  `q₁(B) ≥ 2/3`, `q₁(S) ≤ 1/3`. -/
theorem exercise_27_2_a (prior : Fin 2 → PMF (Bool × Bool))
    (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t}))
    (a : (k : Σ _ : Fin 2, Bool) → Bool) :
    (bosBayes prior hpos).IsNashEquilibrium a ↔
      (∀ k, a k = true) ∨ (∀ k, a k = false) ∨
      ((∀ k, a k = k.2) ∧ 1 / 3 ≤ bosBelief prior hpos 0 true ∧
        bosBelief prior hpos 0 false ≤ 2 / 3 ∧ 1 / 3 ≤ bosBelief prior hpos 1 true ∧
        bosBelief prior hpos 1 false ≤ 2 / 3) ∨
      ((∀ t, a ⟨0, t⟩ = t) ∧ (∀ t, a ⟨1, t⟩ = !t) ∧ bosBelief prior hpos 0 true ≤ 2 / 3 ∧
        1 / 3 ≤ bosBelief prior hpos 0 false ∧ bosBelief prior hpos 1 true ≤ 1 / 3 ∧
        2 / 3 ≤ bosBelief prior hpos 1 false) ∨
      ((∀ t, a ⟨0, t⟩ = !t) ∧ (∀ t, a ⟨1, t⟩ = t) ∧ bosBelief prior hpos 0 true ≤ 1 / 3 ∧
        2 / 3 ≤ bosBelief prior hpos 0 false ∧ bosBelief prior hpos 1 true ≤ 2 / 3 ∧
        1 / 3 ≤ bosBelief prior hpos 1 false) ∨
      ((∀ k, a k = !k.2) ∧ 2 / 3 ≤ bosBelief prior hpos 0 true ∧
        bosBelief prior hpos 0 false ≤ 1 / 3 ∧ 2 / 3 ≤ bosBelief prior hpos 1 true ∧
        bosBelief prior hpos 1 false ≤ 1 / 3) := by
  rw [bosBayes_isNashEquilibrium_iff]
  have l1 := bosBelief_le_one prior hpos 0 true
  have l2 := bosBelief_le_one prior hpos 0 false
  have l3 := bosBelief_le_one prior hpos 1 true
  have l4 := bosBelief_le_one prior hpos 1 false
  have n1 := bosBelief_nonneg prior hpos 0 true
  have n2 := bosBelief_nonneg prior hpos 0 false
  have n3 := bosBelief_nonneg prior hpos 1 true
  have n4 := bosBelief_nonneg prior hpos 1 false
  simp only [Fin.forall_fin_two, Bool.forall_bool, Sigma.forall, sub_zero, sub_self]
  generalize bosBelief prior hpos 0 true = p1 at *
  generalize bosBelief prior hpos 0 false = p2 at *
  generalize bosBelief prior hpos 1 true = p3 at *
  generalize bosBelief prior hpos 1 false = p4 at *
  cases a ⟨0, true⟩ <;> cases a ⟨0, false⟩ <;> cases a ⟨1, true⟩ <;> cases a ⟨1, false⟩ <;>
    simp only [bosTypePayoff, ↓reduceIte, Std.le_refl, Bool.true_eq_false, mul_zero, add_zero,
      true_and, Bool.false_eq_true, mul_one, add_sub_cancel, zero_le_one, and_self, and_true,
      and_false, one_div, false_and, Bool.not_false, Bool.not_true, or_self, or_false, or_true,
      iff_true, zero_add, tsub_le_iff_right, iff_false, not_and, not_le, and_imp, zero_lt_one,
      implies_true, false_or, isEmpty_Prop, IsEmpty.forall_iff]
  all_goals first
    | (constructor
       · rintro ⟨⟨h1, h2⟩, h3, h4⟩
         exact ⟨by linarith, by linarith, by linarith, by linarith⟩
       · rintro ⟨h1, h2, h3, h4⟩
         exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    | (intro h1 h2; linarith)
    | (constructor <;> linarith)

/-- `τᵢ` takes the value `t` at the state `bosState i t s`. -/
theorem bosSignal_bosState (i : Fin 2) (t s : Bool) : bosSignal i (bosState i t s) = t := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> simp [bosSignal, bosState]

/-- The uniform (common) prior on the type profiles gives every type positive probability. -/
theorem bosUniform_pos (i : Fin 2) (t : Bool) :
    0 < (PMF.uniformOfFintype (Bool × Bool)).toOuterMeasure (bosSignal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
  exact ⟨bosState i t true, bosSignal_bosState i t true⟩

/-- With the uniform common prior (independent types, each equally likely), every type believes
the other player prefers Bach with probability `1/2`. -/
theorem bosBelief_uniform (i : Fin 2) (t : Bool) :
    bosBelief (fun _ => PMF.uniformOfFintype (Bool × Bool)) (fun i t => bosUniform_pos i t) i t =
      1 / 2 := by
  have h := bosBelief_compl (fun _ => PMF.uniformOfFintype (Bool × Bool))
    (fun i t => bosUniform_pos i t) i t
  have heq : ((bosBayes (fun _ => PMF.uniformOfFintype (Bool × Bool))
      (fun i t => bosUniform_pos i t)).posterior i t (bosState i t false)).toReal =
      bosBelief (fun _ => PMF.uniformOfFintype (Bool × Bool)) (fun i t => bosUniform_pos i t)
        i t := by
    rw [bosBelief, BayesianGame.posterior_apply_of_eq _ (bosSignal_bosState i t false),
      BayesianGame.posterior_apply_of_eq _ (bosSignal_bosState i t true)]
    simp only [bosBayes, BayesianGame.ofExpectedPayoff, PMF.uniformOfFintype_apply]
  linarith

/-- **Exercise 27.2** (O&R, p. 28), [2]. There are beliefs and a Nash equilibrium in which the
players go to different concerts with positive probability: with the uniform common prior, the
profile in which each type goes to its favourite concert is a Nash equilibrium, and the players
miscoordinate (in the states in which their preferences differ) with positive probability. -/
theorem exercise_27_2_b :
    ∃ (prior : Fin 2 → PMF (Bool × Bool))
      (hpos : ∀ i (t : Bool), 0 < (prior i).toOuterMeasure (bosSignal i ⁻¹' {t}))
      (a : (k : Σ _ : Fin 2, Bool) → Bool), (bosBayes prior hpos).IsNashEquilibrium a ∧
      ∀ i, 0 < (prior i).toOuterMeasure
        {ω | (bosBayes prior hpos).outcome a ω 0 ≠ (bosBayes prior hpos).outcome a ω 1} := by
  refine ⟨fun _ => PMF.uniformOfFintype (Bool × Bool), fun i t => bosUniform_pos i t,
    fun k => k.2, ?_, fun i => ?_⟩
  · rw [exercise_27_2_a]
    right; right; left
    simp only [bosBelief_uniform]
    norm_num
  · rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
      Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
    exact ⟨(true, false), by simp [BayesianGame.outcome, bosBayes_signal, bosSignal]⟩

/-! ### Exercise 28.1: an exchange game (p. 28) -/

/-- The probabilities of a probability mass function on a finite set, as real numbers, add up
to `1`. -/
theorem pmf_sum_toReal {X : Type*} [Fintype X] (p : PMF X) : ∑ x, (p x).toReal = 1 := by
  have h1 := p.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, h1, ENNReal.toReal_one]

/-- A sum over pairs restricted to first coordinate `s`. -/
theorem sum_ite_fst_eq {X : Type*} [Fintype X] [DecidableEq X] (f : X × X → ℝ) (s : X) :
    (∑ ω : X × X, if ω.1 = s then f ω else 0) = ∑ s', f (s, s') := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- A sum over pairs restricted to second coordinate `s`. -/
theorem sum_ite_snd_eq {X : Type*} [Fintype X] [DecidableEq X] (f : X × X → ℝ) (s : X) :
    (∑ ω : X × X, if ω.2 = s then f ω else 0) = ∑ s', f (s', s) := by
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

variable (S : Finset ℝ)

/-- The signals of the exchange game: the state is the pair of prizes `(s₁, s₂) ∈ S × S`, and
each player observes his own prize. -/
def exchangeSignal (i : Fin 2) (ω : S × S) : S := if i = 0 then ω.1 else ω.2

/-- The common prior `F ⊗ F` of the exchange game: the two prizes are independent, each with
distribution `F`. -/
noncomputable def exchangePrior (F : PMF S) : PMF (S × S) :=
  PMF.ofFintype (fun ω => F ω.1 * F ω.2) (by
    have h1 := F.tsum_coe
    rw [tsum_fintype] at h1
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul])

theorem exchangePrior_apply (F : PMF S) (ω : S × S) : exchangePrior S F ω = F ω.1 * F ω.2 :=
  rfl

/-- If `F` gives every prize positive probability, so does `F ⊗ F` to every type. -/
theorem exchangePrior_pos (F : PMF S) (hF : ∀ s, F s ≠ 0) (i : Fin 2) (s : S) :
    0 < (exchangePrior S F).toOuterMeasure (exchangeSignal S i ⁻¹' {s}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨(s, s), ?_, ?_⟩
  · rw [PMF.mem_support_iff, exchangePrior_apply]
    exact mul_ne_zero (hF s) (hF s)
  · simp [exchangeSignal]

/-- **Exercise 28.1** (O&R, p. 28), [1]. The exchange game as a Bayesian game: two players,
states `Ω = S × S` (the pair of prizes, `S` a finite set of numbers), each player observing his
own prize (`exchangeSignal`), the common prior `F ⊗ F` (we need `F(s) > 0` for every `s ∈ S`,
for the positivity condition of Definition 25.1), actions `Bool` (`true` = Exchange,
`false` = Keep), and preferences represented by the expected prize, the prizes being exchanged
iff both players choose Exchange. -/
noncomputable def exchangeGame (F : PMF S) (hF : ∀ s, F s ≠ 0) :
    BayesianGame (Fin 2) (S × S) (fun _ => Bool) (fun _ => S) :=
  BayesianGame.ofExpectedPayoff (exchangeSignal S) (fun _ => exchangePrior S F)
    (fun i s => exchangePrior_pos S F hF i s)
    fun i y => if y.1 0 = true ∧ y.1 1 = true then ((exchangeSignal S (1 - i) y.2 : S) : ℝ)
      else ((exchangeSignal S i y.2 : S) : ℝ)

/-- The gain `Σ_{s'} F(s') [a(j, s') = Exchange] (s' - s)` of type `s` of player `i` from
choosing Exchange rather than Keep, when the other player `j = 1 - i` follows `a`. -/
noncomputable def exchangeGain (F : PMF S) (a : (k : Σ _ : Fin 2, S) → Bool) (i : Fin 2)
    (s : S) : ℝ :=
  ∑ s', (F s').toReal * ((if a ⟨1 - i, s'⟩ = true then 1 else 0) * ((s' : ℝ) - s))

/-- The prior-weighted payoff of type `s` of player `i`, against the profile `b`. -/
theorem exchangeGame_sum (F : PMF S) [DecidableEq S] (i : Fin 2) (s : S)
    (b : (k : Σ _ : Fin 2, S) → Bool) :
    (∑ ω, if exchangeSignal S i ω = s then (exchangePrior S F ω).toReal *
        (if b ⟨0, exchangeSignal S 0 ω⟩ = true ∧ b ⟨1, exchangeSignal S 1 ω⟩ = true then
          ((exchangeSignal S (1 - i) ω : S) : ℝ) else ((exchangeSignal S i ω : S) : ℝ))
        else 0) =
      (F s).toReal * ∑ s', (F s').toReal *
        (if b ⟨i, s⟩ = true ∧ b ⟨1 - i, s'⟩ = true then (s' : ℝ) else s) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · simp only [exchangeSignal, ↓reduceIte, sub_zero, one_ne_zero]
    rw [sum_ite_fst_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [exchangePrior_apply, ENNReal.toReal_mul]
    by_cases h1 : b ⟨0, s⟩ = true <;> by_cases h2 : b ⟨1, s'⟩ = true <;> simp [h1, h2] <;> ring
  · simp only [exchangeSignal, one_ne_zero, ↓reduceIte, sub_self]
    rw [sum_ite_snd_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [exchangePrior_apply, ENNReal.toReal_mul]
    by_cases h1 : b ⟨0, s'⟩ = true <;> by_cases h2 : b ⟨1, s⟩ = true <;> simp [h1, h2] <;> ring

/-- Nash equilibria of the exchange game: a type chooses Exchange only if its gain from
exchanging is nonnegative, and Keep only if it is nonpositive. -/
theorem exchangeGame_isNashEquilibrium_iff (F : PMF S) (hF : ∀ s, F s ≠ 0)
    (a : (k : Σ _ : Fin 2, S) → Bool) :
    (exchangeGame S F hF).IsNashEquilibrium a ↔ ∀ i (s : S),
      (a ⟨i, s⟩ = true → 0 ≤ exchangeGain S F a i s) ∧
        (a ⟨i, s⟩ = false → exchangeGain S F a i s ≤ 0) := by
  classical
  rw [exchangeGame, BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff]
  refine forall_congr' fun i => forall_congr' fun s => ?_
  have hne : ∀ s', (⟨1 - i, s'⟩ : Σ _ : Fin 2, S) ≠ ⟨i, s⟩ := by
    intro s' h
    have := congrArg Sigma.fst h
    fin_cases i <;> simp at this
  have hpos : 0 < (F s).toReal := ENNReal.toReal_pos (hF s) (F.apply_ne_top s)
  -- the payoff of choosing `x` is `s + [x = Exchange] * gain`
  have hval : ∀ x : Bool, ∑ s' : S, (F s').toReal *
      (if x = true ∧ a ⟨1 - i, s'⟩ = true then (s' : ℝ) else s) =
      s + (if x = true then 1 else 0) * exchangeGain S F a i s := by
    intro x
    calc ∑ s' : S, (F s').toReal * (if x = true ∧ a ⟨1 - i, s'⟩ = true then (s' : ℝ) else s)
        = ∑ s' : S, ((F s').toReal * s + (if x = true then 1 else 0) * ((F s').toReal *
            ((if a ⟨1 - i, s'⟩ = true then 1 else 0) * ((s' : ℝ) - s)))) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          cases x <;> by_cases hc : a ⟨1 - i, s'⟩ = true <;> simp [hc]
          ring
      _ = (∑ s' : S, (F s').toReal) * s + (if x = true then 1 else 0) *
            exchangeGain S F a i s := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, exchangeGain]
      _ = _ := by rw [pmf_sum_toReal, one_mul]
  simp only [exchangeGame_sum S F i s, update_self, update_of_ne (hne _),
    mul_le_mul_iff_of_pos_left hpos, hval, Bool.forall_bool]
  cases a ⟨i, s⟩ <;> simp

/-- **Exercise 28.1** (O&R, p. 28), [2]. In every Nash equilibrium of the exchange game, the
highest prize that either player chooses to exchange is the smallest possible prize: if type `s`
of player `i` chooses Exchange, then `s ≤ s'` for every `s' ∈ S`. (The unravelling argument: a
type above the minimum that exchanges makes the lowest type of the other player exchange, and
then the highest exchanging type of either player would lose from exchanging.) -/
theorem exercise_28_1_b (F : PMF S) (hF : ∀ s, F s ≠ 0) (a : (k : Σ _ : Fin 2, S) → Bool)
    (ha : (exchangeGame S F hF).IsNashEquilibrium a) (i : Fin 2) (s : S)
    (hs : a ⟨i, s⟩ = true) (s' : S) : (s : ℝ) ≤ s' := by
  classical
  rw [exchangeGame_isNashEquilibrium_iff] at ha
  have hFpos : ∀ s, 0 < (F s).toReal := fun s => ENNReal.toReal_pos (hF s) (F.apply_ne_top s)
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun s : S => (s : ℝ))
    ⟨s, Finset.mem_univ _⟩
  suffices hsm : (s : ℝ) ≤ m from hsm.trans (hm s' (Finset.mem_univ _))
  by_contra hlt
  rw [not_le] at hlt
  -- a type above the minimum that exchanges makes the lowest type of the other player exchange
  have step1 : ∀ k (t : S), a ⟨k, t⟩ = true → (m : ℝ) < t → a ⟨1 - k, m⟩ = true := by
    intro k t hkt hmt
    by_contra hf
    rw [Bool.not_eq_true] at hf
    have h0 := (ha (1 - k) m).2 hf
    have hpos : 0 < exchangeGain S F a (1 - k) m := by
      rw [exchangeGain, sub_sub_cancel, ← Finset.sum_const_zero (s := (Finset.univ : Finset S))]
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨t, Finset.mem_univ _, ?_⟩
      · by_cases hr : a ⟨k, r⟩ = true
        · simp only [hr, ↓reduceIte, one_mul]
          exact mul_nonneg (hFpos r).le (by linarith [hm r (Finset.mem_univ _)])
        · simp [hr]
      · simp only [hkt, ↓reduceIte, one_mul]
        exact mul_pos (hFpos t) (by linarith)
    linarith
  -- the highest exchanging type of either player
  obtain ⟨⟨k, M⟩, hkM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun p : (Σ _ : Fin 2, S) => a p = true) (fun p => (p.2 : ℝ))
    ⟨⟨i, s⟩, by simp [hs]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkM
  have hsM : (s : ℝ) ≤ M := hmax ⟨i, s⟩ (by simp [hs])
  have hm' := step1 k M hkM (by linarith)
  have hg := (ha k M).1 hkM
  have hneg : exchangeGain S F a k M < 0 := by
    rw [exchangeGain, ← Finset.sum_const_zero (s := (Finset.univ : Finset S))]
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
    · by_cases hr : a ⟨1 - k, r⟩ = true
      · simp only [hr, ↓reduceIte, one_mul]
        have := hmax ⟨1 - k, r⟩ (by simp [hr])
        exact mul_nonpos_of_nonneg_of_nonpos (hFpos r).le (by linarith)
      · simp [hr]
    · simp only [hm', ↓reduceIte, one_mul]
      exact mul_neg_of_pos_of_neg (hFpos m) (by linarith)
  linarith

/-- **Exercise 28.1** (O&R, p. 28), [2], restated: in every Nash equilibrium an exchange takes
place (both players choose Exchange) only in states in which both prizes are the smallest
possible prize. Since every state has positive probability, an exchange occurs with positive
probability only between two prizes equal to `min S`. -/
theorem exercise_28_1_b_exchange (F : PMF S) (hF : ∀ s, F s ≠ 0)
    (a : (k : Σ _ : Fin 2, S) → Bool) (ha : (exchangeGame S F hF).IsNashEquilibrium a)
    (s₁ s₂ : S) (h₁ : a ⟨0, s₁⟩ = true) (h₂ : a ⟨1, s₂⟩ = true) :
    ∀ s' : S, (s₁ : ℝ) ≤ s' ∧ (s₂ : ℝ) ≤ s' := fun s' =>
  ⟨exercise_28_1_b S F hF a ha 0 s₁ h₁ s', exercise_28_1_b S F hF a ha 1 s₂ h₂ s'⟩

/-- **Exercise 28.1** (O&R, p. 28), [2]: the bound is attained, and the hypotheses of
`exercise_28_1_b` have instances. If `m` is the smallest prize, the profile in which exactly the
types holding `m` choose Exchange (for both players) is a Nash equilibrium. -/
theorem exercise_28_1_b_attained (F : PMF S) (hF : ∀ s, F s ≠ 0) (m : S)
    (hm : ∀ s : S, (m : ℝ) ≤ s) :
    (exchangeGame S F hF).IsNashEquilibrium fun k => decide (k.2 = m) := by
  classical
  rw [exchangeGame_isNashEquilibrium_iff]
  intro i s
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : s = m := of_decide_eq_true h
    rw [exchangeGain]
    refine (Finset.sum_eq_zero fun r _ => ?_).ge
    by_cases hr : r = m
    · simp [hr, hs]
    · simp [hr]
  · have hs : s ≠ m := of_decide_eq_false h
    refine Finset.sum_nonpos fun r _ => ?_
    by_cases hr : r = m
    · simp only [hr, decide_true, ↓reduceIte, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (by linarith [hm s])
    · simp [hr]

/-- **Exercise 28.1** (O&R, p. 28): the printed claim under the weak reading of "willing to
exchange" (Exchange is a best response, possibly with indifference) is false. The profile in
which every type keeps its prize is a Nash equilibrium, and in it Exchange is a best response for
every type of every player (an exchange never happens), in particular for types above `min S`. -/
theorem exercise_28_1_weak_reading_false (F : PMF S) (hF : ∀ s, F s ≠ 0) :
    (exchangeGame S F hF).IsNashEquilibrium (fun _ => false) ∧ ∀ (i : Fin 2) (s : S),
      true ∈ (exchangeGame S F hF).agentForm.bestResponse ⟨i, s⟩
        (others (fun _ => false : (k : Σ _ : Fin 2, S) → Bool) ⟨i, s⟩) := by
  classical
  refine ⟨(exchangeGame_isNashEquilibrium_iff S F hF _).mpr fun i s => ⟨fun h => ?_, fun _ => ?_⟩,
    fun i s => ?_⟩
  · exact absurd h Bool.false_ne_true
  · simp [exchangeGain]
  · rw [StrategicGame.mem_bestResponse_iff_update]
    intro x
    rw [exchangeGame, BayesianGame.agentForm_pref_ofExpectedPayoff_iff]
    have hne : ∀ s', (⟨1 - i, s'⟩ : Σ _ : Fin 2, S) ≠ ⟨i, s⟩ := by
      intro s' h
      have := congrArg Sigma.fst h
      fin_cases i <;> simp at this
    simp only [exchangeGame_sum S F i s, update_self, update_of_ne (hne _)]
    simp

/-- An instance of the hypotheses of Exercise 28.1: prizes `S = {0, 1}`, uniformly distributed.
In the all-Keep equilibrium, Exchange is a best response for the type with prize `1 > 0 = min S`,
so the printed claim fails under the weak reading. -/
theorem exercise_28_1_instance :
    ∃ (F : PMF ({0, 1} : Finset ℝ)) (hF : ∀ s, F s ≠ 0) (s : ({0, 1} : Finset ℝ)),
      (exchangeGame {0, 1} F hF).IsNashEquilibrium (fun _ => false) ∧
      true ∈ (exchangeGame {0, 1} F hF).agentForm.bestResponse ⟨0, s⟩
        (others (fun _ => false : (k : Σ _ : Fin 2, ({0, 1} : Finset ℝ)) → Bool) ⟨0, s⟩) ∧
        ∃ s' : ({0, 1} : Finset ℝ), (s' : ℝ) < s := by
  refine ⟨@PMF.uniformOfFintype _ _ ⟨⟨0, by simp⟩⟩, fun _ => by simp, ⟨1, by simp⟩,
    (exercise_28_1_weak_reading_false _ _ _).1, (exercise_28_1_weak_reading_false _ _ _).2 0 _,
    ⟨0, by simp⟩, by norm_num⟩

/-! ### Exercise 28.2: more information may hurt (p. 28) -/

/-- The types of Exercise 28.2: player `0` (O&R's player 1) has the types `Bool` (he observes
the state), player `1` (O&R's player 2) has the single type `true` (the subtype
`{b | i = 1 → b = true}` of `Bool`). -/
abbrev moreInfoType (i : Fin 2) : Type := {b : Bool // i = 1 → b = true}

/-- The signal functions of Exercise 28.2: `τ₁ = id`, `τ₂` constant. -/
def moreInfoSignal (i : Fin 2) (ω : Bool) : moreInfoType i :=
  ⟨ω || decide (i = 1), fun h => by simp [h]⟩

/-- The state-dependent part of player 2's payoff: in state `true` his action `0` gives `1`,
`1` gives `3/4` and `2` gives `0`; in state `false` the actions `0` and `2` are swapped. -/
noncomputable def moreInfoF (x : Fin 3) (ω : Bool) : ℝ :=
  if x = 1 then 3 / 4 else if x = 0 then (if ω then 1 else 0) else (if ω then 0 else 1)

/-- The payoffs of Exercise 28.2: both players have the actions `Fin 3`; player 1 gets `1` if he
matches player 2's action and `0` otherwise; player 2 gets `moreInfoF(a₂, ω)` plus `3` if player
1 plays the middle action `1`. -/
noncomputable def moreInfoU (i : Fin 2) (y : Profile (fun _ : Fin 2 => Fin 3) × Bool) : ℝ :=
  if i = 0 then (if y.1 0 = y.1 1 then 1 else 0)
  else moreInfoF (y.1 1) y.2 + if y.1 0 = 1 then 3 else 0

/-- Under the uniform prior on the two states, every type has positive probability. -/
theorem moreInfo_pos (i : Fin 2) (t : moreInfoType i) :
    0 < (PMF.uniformOfFintype Bool).toOuterMeasure (moreInfoSignal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
  obtain ⟨b, hb⟩ := t
  fin_cases i
  · exact ⟨b, by simp [moreInfoSignal]⟩
  · exact ⟨true, by simp [moreInfoSignal, hb rfl]⟩

/-- **Exercise 28.2** (O&R, p. 28). The Bayesian game: two equally likely states, player 1 fully
informed (`τ₁ = id`), player 2 uninformed, payoffs `moreInfoU`, preferences represented by
expected payoffs (common uniform prior). -/
noncomputable def moreInfoGame : BayesianGame (Fin 2) Bool (fun _ => Fin 3) moreInfoType :=
  BayesianGame.ofExpectedPayoff moreInfoSignal (fun _ => PMF.uniformOfFintype Bool) moreInfo_pos
    moreInfoU

/-- **Exercise 28.2** (O&R, p. 28). Nash equilibria of `moreInfoGame`: player 2's action `1` is
strictly dominant given his belief (it yields `3/4` for sure, the others `1/2` in expectation),
and every type of player 1 matches it. -/
theorem moreInfoGame_isNashEquilibrium_iff (a : (k : Σ i, moreInfoType i) → Fin 3) :
    moreInfoGame.IsNashEquilibrium a ↔ (∀ t, a ⟨0, t⟩ = 1) ∧ ∀ t, a ⟨1, t⟩ = 1 := by
  classical
  rw [moreInfoGame, BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff]
  simp only [Fin.forall_fin_two]
  simp only [Fin.isValue, Fintype.univ_bool, moreInfoSignal, zero_ne_one, decide_false,
    Bool.or_false, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, moreInfoU, ↓reduceIte, update_apply, Sigma.mk.injEq,
    heq_eq_eq, true_and, decide_true, Bool.or_true, one_ne_zero, false_and,
    not_false_eq_true, mul_ite, mul_one, mul_zero, Finset.mem_singleton,
    Bool.true_eq_false, Finset.sum_insert, Finset.sum_singleton, Subtype.forall,
    IsEmpty.forall_iff, Subtype.mk.injEq, forall_const,
    Bool.forall_bool, Bool.false_eq_true, zero_add, add_zero, forall_eq, forall_true_left]
  generalize a ⟨0, ⟨true, fun _ => rfl⟩⟩ = y₁
  generalize a ⟨0, ⟨false, fun h => absurd h (by decide)⟩⟩ = y₀
  generalize a ⟨1, ⟨true, fun _ => rfl⟩⟩ = z
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    have hz : z = 1 := by
      have := h₂ 1
      fin_cases z <;> simp [moreInfoF] at this ⊢ <;> split_ifs at this <;> linarith
    have := h₀ z
    have := h₁ z
    by_cases e₀ : y₀ = z <;> by_cases e₁ : y₁ = z <;> simp_all <;> linarith
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x => ?_⟩ <;> fin_cases x <;> simp [moreInfoF] <;>
      norm_num

/-- **Exercise 28.2** (O&R, p. 28). The Bayesian game has a unique Nash equilibrium: every type
of both players plays the middle action `1`. -/
theorem moreInfoGame_existsUnique : ∃! a, moreInfoGame.IsNashEquilibrium a := by
  refine ⟨fun _ => 1, (moreInfoGame_isNashEquilibrium_iff _).mpr ⟨fun _ => rfl, fun _ => rfl⟩,
    fun b hb => ?_⟩
  obtain ⟨h0, h1⟩ := (moreInfoGame_isNashEquilibrium_iff b).mp hb
  funext k
  obtain ⟨i, t⟩ := k
  fin_cases i
  · exact h0 t
  · exact h1 t

/-- **Exercise 28.2** (O&R, p. 28). In the Nash equilibrium of the Bayesian game, player 2's
expected payoff is `15/4` (`3/4` from his own action and `3` from player 1's action). -/
theorem moreInfoGame_payoff (a : (k : Σ i, moreInfoType i) → Fin 3)
    (ha : moreInfoGame.IsNashEquilibrium a) (t : moreInfoType 1) :
    pmfExpectation (moreInfoGame.lottery 1 a t) (moreInfoU 1) = 15 / 4 := by
  obtain ⟨h0, h1⟩ := (moreInfoGame_isNashEquilibrium_iff a).mp ha
  have hout : ∀ ω, moreInfoGame.outcome a ω = fun _ => 1 := by
    intro ω
    funext j
    fin_cases j
    · exact h0 _
    · exact h1 _
  have hval : ∀ ω, moreInfoU 1 (fun _ => 1, ω) = 15 / 4 := by
    intro ω
    simp only [moreInfoU, moreInfoF]
    norm_num
  rw [BayesianGame.pmfExpectation_lottery]
  simp only [hout, hval]
  exact pmfExpectation_const _ _

/-- **Exercise 28.2** (O&R, p. 28). The related game with complete information in state `ω`, in
which player 2 knows player 1's type: the strategic game with payoffs `moreInfoU i (·, ω)`. -/
noncomputable def moreInfoComplete (ω : Bool) : StrategicGame (Fin 2) fun _ => Fin 3 :=
  StrategicGame.ofPayoff { payoff := fun i a => moreInfoU i (a, ω) }

/-- **Exercise 28.2** (O&R, p. 28). Each complete-information game has a unique Nash
equilibrium: in state `true` both players play `0`, in state `false` both play `2` (player 2's
best action in that state is strictly dominant and player 1 matches it). -/
theorem moreInfoComplete_isNashEquilibrium_iff (ω : Bool) (b : (i : Fin 2) → Fin 3) :
    (moreInfoComplete ω).IsNashEquilibrium b ↔ b = fun _ => if ω then 0 else 2 := by
  rw [moreInfoComplete, StrategicGame.isNashEquilibrium_ofPayoff_iff_le, funext_iff]
  simp only [moreInfoU, Fin.isValue, update_apply, Fin.forall_fin_two, ↓reduceIte, one_ne_zero,
    zero_ne_one, add_le_add_iff_right]
  have key : ∀ y z : Fin 3, ((∀ x : Fin 3, (if x = z then (1 : ℝ) else 0) ≤
      if y = z then 1 else 0) ∧ ∀ x : Fin 3, moreInfoF x ω ≤ moreInfoF z ω) ↔
      (y = if ω = true then 0 else 2) ∧ z = if ω = true then 0 else 2 := by
    intro y z
    fin_cases y <;> fin_cases z <;> cases ω <;> simp [Fin.forall_fin_succ, moreInfoF] <;> norm_num
  exact key (b 0) (b 1)

/-- **Exercise 28.2** (O&R, p. 28). In the unique equilibrium of each complete-information
game, player 2's payoff is `1`. -/
theorem moreInfoComplete_payoff (ω : Bool) (b : (i : Fin 2) → Fin 3)
    (hb : (moreInfoComplete ω).IsNashEquilibrium b) : moreInfoU 1 (b, ω) = 1 := by
  rw [(moreInfoComplete_isNashEquilibrium_iff ω b).mp hb]
  cases ω <;> simp [moreInfoU, moreInfoF]

/-- **Exercise 28.2** (O&R, p. 28). More information may hurt a player. In the two-player
Bayesian game `moreInfoGame` player 1 is fully informed (`τ₁` is one-to-one) and player 2 is not
(`τ₂` is constant); the game has a unique Nash equilibrium; each related game with complete
information (`moreInfoComplete ω`, in which player 2 knows player 1's type `ω`) has a unique Nash
equilibrium; and player 2's payoff in the equilibrium of the Bayesian game (`15/4`) is strictly
higher than his payoff in the equilibrium of each complete-information game (`1`). -/
theorem exercise_28_2 :
    Injective (moreInfoSignal 0) ∧ ¬Injective (moreInfoSignal 1) ∧
      (∃! a, moreInfoGame.IsNashEquilibrium a) ∧
      (∀ ω, ∃! b, (moreInfoComplete ω).IsNashEquilibrium b) ∧
      ∀ a, moreInfoGame.IsNashEquilibrium a → ∀ (t : moreInfoType 1) ω b,
        (moreInfoComplete ω).IsNashEquilibrium b →
          moreInfoU 1 (b, ω) < pmfExpectation (moreInfoGame.lottery 1 a t) (moreInfoU 1) := by
  refine ⟨fun ω ω' h => ?_, fun h => ?_, moreInfoGame_existsUnique, fun ω => ?_,
    fun a ha t ω b hb => ?_⟩
  · have := congrArg Subtype.val h
    simpa [moreInfoSignal] using this
  · have := @h true false (Subtype.ext (by simp [moreInfoSignal]))
    exact Bool.noConfusion this
  · exact ⟨_, (moreInfoComplete_isNashEquilibrium_iff ω _).mpr rfl,
      fun b hb => (moreInfoComplete_isNashEquilibrium_iff ω b).mp hb⟩
  · rw [moreInfoComplete_payoff ω b hb, moreInfoGame_payoff a ha t]
    norm_num

/-! ### Uncertainty about the other players' knowledge (§2.6.3, p. 29) -/

/-- Player `i` *knows* the event `E ⊆ Ω` at the state `ω` if every state that gives him the same
signal as `ω` is in `E`. -/
def BayesianGame.Knows (G : BayesianGame ι Ω A T) (i : ι) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ ω', G.signal i ω' = G.signal i ω → ω' ∈ E

/-- The signal functions of the three-state example of §2.6.3 (states `ω₁, ω₂, ω₃` are `0, 1,
2`): player `0` (O&R's player 1) receives `t₁′ = false` in `ω₁, ω₂` and `t₁″ = true` in `ω₃`;
player `1` receives `t₂′ = true` in `ω₁` and `t₂″ = false` in `ω₂, ω₃`. -/
def knowSignal (i : Fin 2) (ω : Fin 3) : Bool := if i = 0 then decide (ω = 2) else decide (ω = 0)

/-- **Claim** (O&R, §2.6.3, p. 29). In any Bayesian game with three states and the signal
functions `knowSignal`, in which player 1 (`0`) prefers `(b, ωⱼ)` to `(c, ωⱼ)` for `j = 1, 2` and
`(c, ω₃)` to `(b, ω₃)` (comparing the degenerate lotteries): in state `ω₁` player 2 knows that
player 1 prefers `b` to `c`; in state `ω₂` he knows neither that player 1 prefers `b` to `c` nor
that she prefers `c` to `b`; and in state `ω₁` player 1 knows neither the event "(i) player 2
knows that she prefers `b` to `c`" nor the event "(ii) player 2 is not sure whether she prefers
`b` to `c` or `c` to `b`". (The priors and player 2's preferences play no role.) -/
theorem claim_2_6_h {B : Fin 2 → Type*} (G : BayesianGame (Fin 2) (Fin 3) B fun _ => Bool)
    (hsig : G.signal = knowSignal) (b c : Profile B)
    (hb : ∀ j : Fin 3, j ≠ 2 → Strict (G.pref 0) (PMF.pure (b, j)) (PMF.pure (c, j)))
    (hc : Strict (G.pref 0) (PMF.pure (c, 2)) (PMF.pure (b, 2))) :
    G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} 0 ∧
      ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} 1 ∧
      ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω))} 1 ∧
      ¬G.Knows 0 {ω | G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} ω}
        0 ∧
      ¬G.Knows 0 {ω | ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} ω ∧
        ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω))} ω} 0 := by
  have hP : ∀ ω, Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω)) ↔ ω ≠ 2 := by
    intro ω
    refine ⟨fun h hω => ?_, hb ω⟩
    subst hω
    exact hc.2 h.1
  have hQ : ∀ ω, Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω)) ↔ ω = 2 := by
    intro ω
    refine ⟨fun h => ?_, fun hω => hω ▸ hc⟩
    by_contra hω
    exact (hb ω hω).2 h.1
  have hK1P : ∀ ω, G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} ω ↔
      ω = 0 := by
    intro ω
    simp only [BayesianGame.Knows, Set.mem_ofPred_eq, hP, hsig]
    fin_cases ω <;> simp [knowSignal, Fin.forall_fin_succ]
  have hK1Q : ¬G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (c, ω)) (PMF.pure (b, ω))} 1 := by
    simp only [BayesianGame.Knows, Set.mem_ofPred_eq, hQ, hsig]
    simp [knowSignal, Fin.forall_fin_succ]
  refine ⟨(hK1P 0).mpr rfl, fun h => absurd ((hK1P 1).mp h) (by decide), hK1Q, ?_, ?_⟩
  · intro h
    have h1 : G.Knows 1 {ω | Strict (G.pref 0) (PMF.pure (b, ω)) (PMF.pure (c, ω))} 1 :=
      h 1 (by simp [hsig, knowSignal])
    exact absurd ((hK1P 1).mp h1) (by decide)
  · intro h
    exact (h 0 rfl).1 ((hK1P 0).mpr rfl)

/-- The expected value of a degenerate lottery. -/
theorem pmfExpectation_pure {X : Type*} (x : X) (u : X → ℝ) :
    pmfExpectation (PMF.pure x) u = u x := by
  classical
  unfold pmfExpectation
  rw [tsum_eq_single x fun y hy => by simp [PMF.pure_apply, hy]]
  simp

/-- Under the uniform prior on three states, every signal of `knowSignal` has positive
probability. -/
theorem knowSignal_pos (i : Fin 2) (t : Bool) :
    0 < (PMF.uniformOfFintype (Fin 3)).toOuterMeasure (knowSignal i ⁻¹' {t}) := by
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_uniformOfFintype,
    Set.top_eq_univ, Set.univ_disjoint, ← Ne, ← Set.nonempty_iff_ne_empty]
  fin_cases i <;> cases t
  exacts [⟨0, by simp [knowSignal]⟩, ⟨2, by simp [knowSignal]⟩, ⟨1, by simp [knowSignal]⟩,
    ⟨0, by simp [knowSignal]⟩]

/-- The three-state game of §2.6.3: uniform priors, actions `Bool`; player 1 (`0`) gets `1` if
she plays `true` in `ω₁, ω₂` or `false` in `ω₃` and `0` otherwise; player 2 gets `0` always
(he is indifferent among all pairs `(a, ω)`). -/
noncomputable def knowGame : BayesianGame (Fin 2) (Fin 3) (fun _ => Bool) fun _ => Bool :=
  BayesianGame.ofExpectedPayoff knowSignal (fun _ => PMF.uniformOfFintype (Fin 3)) knowSignal_pos
    fun i y => if i = 0 then (if (y.1 0 = true) = (y.2 ≠ 2) then 1 else 0) else 0

/-- An instance of the hypotheses of `claim_2_6_h` with all the features of the book's example:
uniform priors, the signal functions `knowSignal`, player 1 preferring `b = (true, true)` to
`c = (false, false)` in `ω₁, ω₂` and `c` to `b` in `ω₃`, and player 2 indifferent among all
lotteries. -/
theorem claim_2_6_h_instance :
    knowGame.signal = knowSignal ∧ (∀ i, knowGame.prior i = PMF.uniformOfFintype (Fin 3)) ∧
      (∀ L L', knowGame.pref 1 L L') ∧
      (∀ j : Fin 3, j ≠ 2 → Strict (knowGame.pref 0) (PMF.pure (fun _ => true, j))
        (PMF.pure (fun _ => false, j))) ∧
      Strict (knowGame.pref 0) (PMF.pure (fun _ => false, 2)) (PMF.pure (fun _ => true, 2)) := by
  refine ⟨rfl, fun _ => rfl, fun L L' => ?_, fun j hj => ?_, ?_⟩
  · change pmfExpectation L' _ ≤ pmfExpectation L _
    simp [pmfExpectation]
  · change pmfExpectation _ _ ≤ pmfExpectation _ _ ∧ ¬pmfExpectation _ _ ≤ pmfExpectation _ _
    simp [pmfExpectation_pure, hj]
  · change pmfExpectation _ _ ≤ pmfExpectation _ _ ∧ ¬pmfExpectation _ _ ≤ pmfExpectation _ _
    simp [pmfExpectation_pure]

end OR.StrategicGames
