/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.FiniteExamples
import ORStrategicGames.BayesianGame
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Extended games, perturbed games and purification

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.2.3-3.2.4 (pp. 39-43) and the
Notes (p. 52).

* **Extended games** (§3.2.3). `extendedGame N μ` is the Bayesian game (project 01's
  `BayesianGame`, Definition 25.1) in which each player alone observes an independent,
  payoff-irrelevant type with full-support distribution `μⱼ`. A type-contingent pure profile
  `(fⱼ)` is a Nash equilibrium of it iff the induced profile `αⱼ = (fⱼ)_* μⱼ` is a mixed
  strategy Nash equilibrium (`claim_3_2_d`, through project 01's bridge to MWG Proposition
  8.E.1); BoS with three moods (`claim_3_2_c`).
* **Perturbed games** (§3.2.4). `HarsanyiPerturbation` (distributions of the perturbation
  vectors `εᵢ` on `[-1, 1]^A`), pure strategy profiles of `G(γε)` (`PerturbedProfile`) and their
  associated mixed profiles (`PerturbedProfile.induced`), the payoffs of the types
  (`perturbedTypePayoff`, `claim_3_2_e`), equilibria (`IsPerturbedEq`, `IsStrictPerturbedEq`,
  `IsEveryTypeStrictPerturbedEq`) and approachability (`IsApproachable`).
* **Harsanyi's Theorem 5** (`claim_3_2_g`): limits of equilibria of `G(γₖε)` as `γₖ → 0` are mixed
  strategy Nash equilibria, for every finite game; hence approachable profiles are equilibria
  (`isMixedNE_of_isApproachable`).
* **Statements only (OPEN):** Harsanyi's Theorems 2 and 7 (`HarsanyiTheorems2And7`, with the
  regularity conditions `IsHarsanyiAdmissible`) and Shapley's non-convergence example
  (`ShapleyNonConvergence`, `shapleyGame`). Robinson's theorem on fictitious play
  (`RobinsonTheorem`, with `IsFictitiousPlay` and `empiricalProfile`) is stated here and proved in
  `FictitiousPlay.lean` (`robinson_theorem`).
* **Claim Notes (d)** (`claim_3_notes_d`): outside strictly competitive games fictitious play
  need not approach equilibrium. In `fpGame` (player 1 wants to match, player 2 is indifferent;
  not strictly competitive) player 2 plays `k mod 2` in the periods `[10ᵏ, 10ᵏ⁺¹)` and player 1
  the more frequent of player 2's past actions (`fpPlay`, a fictitious play). Player 1's
  frequencies lag behind player 2's, so at the periods `30 · 10^(2j+1)` player 2 plays `0` with
  frequency at least `3/5` while player 1 plays `1` with frequency at least `1/5`, and a cluster
  point of these frequencies is not a mixed strategy Nash equilibrium. The example uses player
  2's indifference; Shapley's game itself stays a statement.

Departures (see the corrections): the regularity of the perturbations is not imposed in the
definitions (Exercise 42.1 violates it); strict optimality is required of almost every type;
`G(γε)` is formalised in reduced form (interim payoffs computed from the independent
distributions of the others' actions). Exercise 42.1 is in `PerturbedExamples.lean`.
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function MeasureTheory
open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-! ### Images of independent type distributions -/

/-- The expected payoff of a profile of functions of independent types: if the types `θⱼ` have
weights `wⱼ` and player `j` plays `gⱼ(θⱼ)`, then
`Σ_θ (Π_j wⱼ(θⱼ)) uᵢ((gⱼ(θⱼ))ⱼ) = Σ_a (Π_j (gⱼ)_* wⱼ (aⱼ)) uᵢ(a)`, MWG's expected payoff of the
image weights `(gⱼ)_* wⱼ(a) = Σ_{gⱼ(t) = a} wⱼ(t)`. -/
theorem purif_sum_prod_comp [∀ i, DecidableEq (A i)] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]
    (N : NormalForm ι A) (w : (j : ι) → Θ j → ℝ) (g : (j : ι) → Θ j → A j) (i : ι) :
    ∑ θ : (j : ι) → Θ j, (∏ j, w j (θ j)) * N.payoff i (fun j => g j (θ j)) =
      N.mixedPayoff (fun j a => ∑ t ∈ Finset.univ.filter (fun t => g j t = a), w j t) i := by
  unfold NormalForm.mixedPayoff
  simp_rw [Finset.sum_filter, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_eq_single (fun j => g j (θ j))]
  · simp
  · intro a _ ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Ne.symm ha)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Putting the weight `c` on `a` and zero elsewhere scales the expected payoff of `e(a)`:
`Uₖ(σ₋ᵢ, c·e(a)) = c · Uₖ(σ₋ᵢ, e(a))`. -/
theorem purif_mixedPayoff_update_smul_pure [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (σ : (j : ι) → A j → ℝ) (i : ι) (c : ℝ) (a : A i) (k : ι) :
    N.mixedPayoff (update σ i fun b => if b = a then c else 0) k =
      c * N.mixedPayoff (update σ i (pureMixed a)) k := by
  rw [mixedPayoff_update_eq_sum_pure, Finset.sum_eq_single a]
  · simp only [↓reduceIte]
  · intro b _ hb
    simp only [hb, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

variable {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

omit [Fintype ι] [DecidableEq ι] in
/-- Every type space of a profile of mixed strategies is nonempty, so every type `tᵢ` belongs to
some type profile. -/
theorem purif_exists_profile (μ : MixedProfile Θ) (i : ι) (t : Θ i) :
    ∃ θ : (j : ι) → Θ j, θ i = t := by
  classical
  have hne : ∀ j, Nonempty (Θ j) := fun j => ⟨(mixedSupport_nonempty (μ j).2).some⟩
  exact ⟨update (fun j => (hne j).some) i t, update_self _ _ _⟩

/-- With full-support independent type distributions `μⱼ`, every type profile has positive
probability `Π_j μⱼ(θⱼ)`. -/
theorem purif_productLottery_pos (μ : MixedProfile Θ) (hμ : ∀ j t, 0 < (μ j).1 t)
    (θ : (j : ι) → Θ j) : 0 < (productLottery μ θ).toReal := by
  rw [productLottery_apply_toReal]
  exact Finset.prod_pos fun j _ => hμ j (θ j)

/-- With full-support independent type distributions every type `tᵢ` has positive prior
probability. -/
theorem purif_typeProb_pos (μ : MixedProfile Θ) (hμ : ∀ j t, 0 < (μ j).1 t) (i : ι) (t : Θ i) :
    0 < (productLottery μ).toOuterMeasure ((fun θ : (j : ι) → Θ j => θ i) ⁻¹' {t}) := by
  obtain ⟨θ, hθ⟩ := purif_exists_profile μ i t
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  refine ⟨θ, ?_, hθ⟩
  rw [PMF.mem_support_iff]
  intro h
  have := purif_productLottery_pos μ hμ θ
  rw [h, ENNReal.toReal_zero] at this
  exact lt_irrefl _ this

/-- **Claim** (O&R, §3.2.3, p. 40). The *extended game* of a finite game `N`: a Bayesian game
(Definition 25.1, project 01's `BayesianGame`) in which each player `j` alone observes a
type `θⱼ ∈ Θⱼ` (his "mood"), the types are independent with full-support distributions `μⱼ`
(states: type profiles; common prior `Π_j μⱼ(θⱼ)`; signals `τⱼ(θ) = θⱼ`), and the types are
payoff irrelevant: player `i`'s payoff at `(a, θ)` is `uᵢ(a)`. -/
noncomputable def extendedGame (N : NormalForm ι A) (μ : MixedProfile Θ)
    (hμ : ∀ j t, 0 < (μ j).1 t) : BayesianGame ι ((j : ι) → Θ j) A Θ :=
  BayesianGame.ofExpectedPayoff (fun i θ => θ i) (fun _ => productLottery μ)
    (fun i t => purif_typeProb_pos μ hμ i t) fun i y => N.payoff i y.1

/-- **Claim** (O&R, §3.2.3, p. 40). Mixed strategies as pure strategies in an extended game: "we
need the players' own (unshared) information only to be rich enough that they can create the
appropriate random variables". Let the types `θⱼ` be independent with full-support
distributions `μⱼ` and payoff irrelevant, and let player `j` of type `θⱼ` play `fⱼ(θⱼ)`, so that
the induced distribution of `j`'s action is `αⱼ = (fⱼ)_* μⱼ`. Then the pure strategy profile
`(fⱼ)` is a Nash equilibrium of the extended Bayesian game (Definition 26.1) iff `α` is a mixed
strategy Nash equilibrium of the original game. -/
theorem claim_3_2_d [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (μ : MixedProfile Θ) (hμ : ∀ j t, 0 < (μ j).1 t) (f : (j : ι) → Θ j → A j)
    (α : MixedProfile A)
    (hf : ∀ j a, (α j).1 a = ∑ t ∈ Finset.univ.filter (fun t => f j t = a), (μ j).1 t) :
    (extendedGame N μ hμ).IsNashEquilibrium (fun k => f k.1 k.2) ↔ IsMixedNE N α := by
  classical
  set F := productLottery μ with hF
  set M : MWG.SimultaneousMoveGames.BayesianGame ι A Θ :=
    ⟨fun θ => (F θ).toReal, fun i y _ => N.payoff i y⟩ with hM
  have hbr := BayesianGame.isNashEquilibrium_iff_isBNE F
    (fun i t => purif_typeProb_pos μ hμ i t) (fun i y _ => N.payoff i y) (fun k => f k.1 k.2)
  have hprior : M.IsPrior := by
    refine ⟨fun θ => ENNReal.toReal_nonneg, ?_⟩
    simp only [hM, hF, productLottery_apply_toReal]
    exact (NormalForm.sum_prod_mixed fun j => (μ j).2).2
  -- the gain of type `t` from the action `a`
  have hgain : ∀ i (t : Θ i) (a : A i), M.typeGain (fun i t => f i t) i t a =
      (μ i).1 t * expectedPayoff N (update α i (degenerate a)) i := by
    intro i t a
    unfold MWG.SimultaneousMoveGames.BayesianGame.typeGain
    rw [Finset.sum_filter]
    have hc := purif_sum_prod_comp N
      (update (fun j => (μ j).1) i fun s => if s = t then (μ i).1 t else 0)
      (update f i fun _ => a) i
    have himg : (fun j b => ∑ s ∈ Finset.univ.filter
        (fun s => update f i (fun _ => a) j s = b),
          update (fun j => (μ j).1) i (fun s => if s = t then (μ i).1 t else 0) j s) =
        update (mixedVals α) i fun b => if b = a then (μ i).1 t else 0 := by
      funext j b
      by_cases hj : j = i
      · subst hj
        simp only [update_self, Finset.sum_filter]
        by_cases hb : b = a
        · simp [hb]
        · simp [hb, Ne.symm hb]
      · simp only [update_of_ne hj, mixedVals]
        exact (hf j b).symm
    rw [himg, purif_mixedPayoff_update_smul_pure, ← degenerate_val, ← expectedPayoff_update]
      at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun θ _ => ?_
    by_cases hθ : θ i = t
    · simp only [hθ, ↓reduceIte, hM, hF, productLottery_apply_toReal]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          simp [hθ]
        · simp only [update_of_ne hj]
      · congr 1
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [update_self]
        · simp only [update_of_ne hj, MWG.SimultaneousMoveGames.BayesianGame.play]
    · simp only [hθ, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hθ]), zero_mul]
  -- every type has positive probability
  have hprob : ∀ i (t : Θ i), 0 < M.typeProb i t := by
    intro i t
    obtain ⟨θ, hθ⟩ := purif_exists_profile μ i t
    exact Finset.sum_pos' (fun θ _ => ENNReal.toReal_nonneg)
      ⟨θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩, purif_productLottery_pos μ hμ θ⟩
  refine hbr.trans ?_
  rw [MWG.SimultaneousMoveGames.BayesianGame.proposition_8_E_1 M hprior, lemma_33_2_pure]
  simp only [MWG.SimultaneousMoveGames.BayesianGame.condPayoff,
    div_le_div_iff_of_pos_right (hprob _ _), hgain, mul_le_mul_iff_right₀ (hμ _ _)]
  constructor
  · intro h i a ha b
    have hpos : 0 < ∑ t ∈ Finset.univ.filter (fun t => f i t = a), (μ i).1 t := hf i a ▸ ha
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hft : f i t = a := (Finset.mem_filter.mp ht).2
    exact hft ▸ h i t (hprob i t) b
  · intro h i t _ b
    refine h i (f i t) ?_ b
    rw [hf]
    exact lt_of_lt_of_le (hμ i t) (Finset.single_le_sum (fun s _ => (μ i).2.1 s)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))

/-! ### BoS with three moods (§3.2.3, p. 40) -/

/-- Each of three moods occurs one-third of the time. -/
noncomputable def thirdMood : MixedStrategy (Fin 3) :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp only [Fin.sum_univ_three]; norm_num⟩

/-- The moods of the two players are independent, each uniform on three moods. -/
noncomputable def moodsProfile : MixedProfile fun _ : Fin 2 => Fin 3 := fun _ => thirdMood

/-- The behaviour of p. 40: player 1 chooses Bach (`0`) in moods 1 and 2 and Stravinsky (`1`) in
mood 3; player 2 chooses Bach in mood 1 and Stravinsky in moods 2 and 3. -/
def bosMoodPlay : (j : Fin 2) → Fin 3 → Fin 2 :=
  ![fun m => if m = 2 then 1 else 0, fun m => if m = 0 then 0 else 1]

/-- The behaviour of p. 40 induces the mixed strategies `(2/3, 1/3)` and `(1/3, 2/3)`. -/
theorem bosMoodPlay_induces (j : Fin 2) (a : Fin 2) :
    (bosMixedNE j).1 a =
      ∑ t ∈ Finset.univ.filter (fun t => bosMoodPlay j t = a), (moodsProfile j).1 t := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases j <;> fin_cases a <;>
    simp [bosMixedNE, bosMoodPlay, moodsProfile, thirdMood, mix2, prof2] <;> norm_num

/-- **Claim** (O&R, §3.2.3, p. 40). BoS with three independent, equally likely,
payoff-irrelevant moods for each player: if player 1 chooses Bach in moods 1 and 2 and Stravinsky
in mood 3, and player 2 chooses Bach in mood 1 and Stravinsky in moods 2 and 3, this behaviour is
a pure strategy Nash equilibrium of the Bayesian game, and it corresponds exactly to the mixed
strategy Nash equilibrium `((2/3, 1/3), (1/3, 2/3))` of BoS. -/
theorem claim_3_2_c :
    (extendedGame bosPayoff moodsProfile fun _ _ => by
        simp only [moodsProfile, thirdMood]; norm_num).IsNashEquilibrium
      (fun k => bosMoodPlay k.1 k.2) ∧
    ∀ j a, (bosMixedNE j).1 a =
      ∑ t ∈ Finset.univ.filter (fun t => bosMoodPlay j t = a), (moodsProfile j).1 t := by
  refine ⟨(claim_3_2_d bosPayoff moodsProfile _ bosMoodPlay bosMixedNE
    bosMoodPlay_induces).mpr ?_, bosMoodPlay_induces⟩
  rw [example_34_1_iff]
  right; right
  simp [bosMixedNE, mix2, prof2]

/-! ### The perturbed game `G(γε)` (§3.2.4, pp. 41-42) -/

/-- The cube `[-1, 1]^A` of perturbation vectors `(εᵢ(a))_{a ∈ A}`: the range of `εᵢ`. -/
def perturbCube (A : ι → Type*) : Set (Profile A → ℝ) := {t | ∀ a, t a ∈ Set.Icc (-1 : ℝ) 1}

/-- **Claim** (O&R, §3.2.4, pp. 41-42). The random payoff perturbations
`ε = (εᵢ(a))_{i ∈ N, a ∈ A}` of Harsanyi's model: for each player `i` the distribution of the
vector `εᵢ = (εᵢ(a))_{a ∈ A}`, a probability measure on `ℝ^A` concentrated on the cube
`[-1, 1]^A` (the range of the `εᵢ(a)`). The vectors `εᵢ` are independent across players, which
is built into the payoffs of the types (`perturbedTypePayoff`). The regularity conditions of the
book (a continuously differentiable density and an absolutely continuous distribution function)
are not imposed: they are needed only for Harsanyi's Theorems 2 and 7 (claim 3.2 (f), OPEN), and
the perturbation of Exercise 42.1 does not satisfy them (see `PerturbedExamples.lean`). -/
structure HarsanyiPerturbation (ι : Type*) (A : ι → Type*) where
  /-- The distribution of player `i`'s perturbation vector `εᵢ`. -/
  dist : ι → Measure (Profile A → ℝ)
  /-- Each distribution is a probability measure. -/
  isProbabilityMeasure_dist : ∀ i, IsProbabilityMeasure (dist i)
  /-- Almost surely every `εᵢ(a)` lies in `[-1, 1]`. -/
  ae_mem_cube : ∀ i, ∀ᵐ t ∂dist i, t ∈ perturbCube A

/-- A pure strategy profile of the perturbed Bayesian game `G(γε)`: player `i`'s type is the
realisation `t = (εᵢ(a))_{a ∈ A}` of his perturbation, and `act i t` is the action of type `t`.
The strategies are measurable (each action is chosen on a measurable set of types), so that they
induce distributions on actions. -/
structure PerturbedProfile (ι : Type*) (A : ι → Type*) where
  /-- The action `sᵢ(t)` of type `t` of player `i`. -/
  act : (i : ι) → (Profile A → ℝ) → A i
  /-- Each action is chosen on a measurable set of types. -/
  measurableSet_act : ∀ i x, MeasurableSet (act i ⁻¹' {x})

/-- The mixed strategy profile associated with a pure strategy profile of `G(γε)`: player `i`
chooses `x` with probability `αᵢ(x) = Prob(sᵢ(εᵢ) = x)`. -/
noncomputable def PerturbedProfile.induced (E : HarsanyiPerturbation ι A)
    (σ : PerturbedProfile ι A) : MixedProfile A := fun i =>
  ⟨fun x => (E.dist i (σ.act i ⁻¹' {x})).toReal, fun _ => ENNReal.toReal_nonneg, by
    have := E.isProbabilityMeasure_dist i
    rw [← ENNReal.toReal_sum fun x _ => measure_ne_top _ _,
      sum_measure_preimage_singleton _ fun x _ => σ.measurableSet_act i x]
    simp⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The probability `αᵢ(x)` of `x` in the associated profile. -/
theorem PerturbedProfile.induced_apply (E : HarsanyiPerturbation ι A) (σ : PerturbedProfile ι A)
    (i : ι) (x : A i) : (σ.induced E i).1 x = (E.dist i (σ.act i ⁻¹' {x})).toReal := rfl

/-- The game with payoffs `uⱼ(a) + γ t(a)`: player `i`'s payoffs when his perturbation vector is
`t` and the perturbation is scaled by `γ`. -/
def perturbedForm (N : NormalForm ι A) (γ : ℝ) (t : Profile A → ℝ) : NormalForm ι A :=
  ⟨fun j a => N.payoff j a + γ * t a⟩

/-- **Claim** (O&R, §3.2.4, p. 42). The expected payoff in `G(γε)` of type `t` of player `i` from
the action `x` when the others' strategies induce `α₋ᵢ`: the expected value of
`uᵢ(a) + γ t(a)` when `aᵢ = x` and the others' actions are independent with distributions `α₋ᵢ`.
(Since the `εⱼ` are independent, a type's information says nothing about the others' types,
so this is the conditional expected payoff of the type.) -/
noncomputable def perturbedTypePayoff (N : NormalForm ι A) (γ : ℝ) (t : Profile A → ℝ)
    (α : MixedProfile A) (i : ι) [∀ i, DecidableEq (A i)] (x : A i) : ℝ :=
  expectedPayoff (perturbedForm N γ t) (update α i (degenerate x)) i

/-- **Claim** (O&R, §3.2.4, p. 42). A pure strategy equilibrium of the Bayesian game `G(γε)`
(Definition 26.1 with a continuum of types): every type `t ∈ [-1, 1]^A` of every player chooses
an optimal action given the distributions of the others' actions. -/
def IsPerturbedEq [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (E : HarsanyiPerturbation ι A)
    (γ : ℝ) (σ : PerturbedProfile ι A) : Prop :=
  ∀ i, ∀ t ∈ perturbCube A, ∀ x, perturbedTypePayoff N γ t (σ.induced E) i x ≤
    perturbedTypePayoff N γ t (σ.induced E) i (σ.act i t)

/-- **Claim** (O&R, §3.2.4, p. 42). A pure strategy equilibrium of `G(γε)` in which the action of
(almost) every type is strictly optimal. O&R write "the action chosen by each type is strictly
optimal"; with a continuum of types the indifferent types cannot be avoided, but they form a
null set: we require strict optimality for almost every type (see
`IsEveryTypeStrictPerturbedEq` and `exercise_42_1_a_every_type` for the literal reading). -/
def IsStrictPerturbedEq [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (E : HarsanyiPerturbation ι A) (γ : ℝ) (σ : PerturbedProfile ι A) : Prop :=
  IsPerturbedEq N E γ σ ∧ ∀ i, ∀ᵐ t ∂E.dist i, ∀ x, x ≠ σ.act i t →
    perturbedTypePayoff N γ t (σ.induced E) i x <
      perturbedTypePayoff N γ t (σ.induced E) i (σ.act i t)

/-- The literal reading of p. 42: a pure strategy equilibrium of `G(γε)` in which the action of
every type in `[-1, 1]^A` is strictly optimal. -/
def IsEveryTypeStrictPerturbedEq [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    (E : HarsanyiPerturbation ι A) (γ : ℝ) (σ : PerturbedProfile ι A) : Prop :=
  ∀ i, ∀ t ∈ perturbCube A, ∀ x, x ≠ σ.act i t →
    perturbedTypePayoff N γ t (σ.induced E) i x <
      perturbedTypePayoff N γ t (σ.induced E) i (σ.act i t)

/-- **Claim** (O&R, §3.2.4, p. 42). A mixed strategy profile `α` of `G` is *approachable under
`ε`* if it is the limit, as the size `γ` of the perturbation vanishes, of the mixed strategy
profiles associated with pure strategy equilibria of `G(γε)` in which the action of (almost)
every type is strictly optimal: there are `γₖ > 0` with `γₖ → 0` and such equilibria `σₖ` of
`G(γₖε)` whose associated profiles converge to `α`. -/
def IsApproachable [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (E : HarsanyiPerturbation ι A)
    (α : MixedProfile A) : Prop :=
  ∃ (γ : ℕ → ℝ) (σ : ℕ → PerturbedProfile ι A), (∀ k, 0 < γ k) ∧ Tendsto γ atTop (𝓝 0) ∧
    (∀ k, IsStrictPerturbedEq N E (γ k) (σ k)) ∧
    ∀ i x, Tendsto (fun k => ((σ k).induced E i).1 x) atTop (𝓝 ((α i).1 x))

/-- The expected payoff in the perturbed game splits into the expected payoff in `G` and `γ`
times the expected perturbation. -/
theorem expectedPayoff_perturbedForm (N : NormalForm ι A) (γ : ℝ) (t : Profile A → ℝ)
    (β : MixedProfile A) (i : ι) :
    expectedPayoff (perturbedForm N γ t) β i =
      expectedPayoff N β i + γ * ∑ a : Profile A, (∏ j, (β j).1 (a j)) * t a := by
  simp only [expectedPayoff, NormalForm.mixedPayoff, perturbedForm, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mixedVals]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The expected perturbation of a type in `[-1, 1]^A` lies in `[-1, 1]`. -/
theorem abs_expected_perturbation_le (β : MixedProfile A) {t : Profile A → ℝ}
    (ht : t ∈ perturbCube A) : |∑ a : Profile A, (∏ j, (β j).1 (a j)) * t a| ≤ 1 := by
  have hw : IsMixedStrategy fun a : Profile A => ∏ j, (β j).1 (a j) :=
    NormalForm.sum_prod_mixed fun j => (β j).2
  exact abs_le.mpr ⟨le_mixed_wsum hw fun a => (ht a).1, mixed_wsum_le hw fun a => (ht a).2⟩

/-- **Claim** (O&R, §3.2.4, pp. 41-42). In `G(γε)` the payoff of type `t ∈ [-1, 1]^A` of player
`i` from `x` is `Uᵢ(α₋ᵢ, e(x))` plus `γ` times the expected perturbation, so it differs from the
payoff in `G` by at most `|γ|`: the perturbations are small when `γ` is small. -/
theorem claim_3_2_e [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (γ : ℝ)
    {t : Profile A → ℝ} (ht : t ∈ perturbCube A) (α : MixedProfile A) (i : ι) (x : A i) :
    perturbedTypePayoff N γ t α i x = expectedPayoff N (update α i (degenerate x)) i +
        γ * ∑ a : Profile A, (∏ j, (update α i (degenerate x) j).1 (a j)) * t a ∧
      |perturbedTypePayoff N γ t α i x - expectedPayoff N (update α i (degenerate x)) i| ≤
        |γ| := by
  have h := expectedPayoff_perturbedForm N γ t (update α i (degenerate x)) i
  refine ⟨h, ?_⟩
  rw [perturbedTypePayoff, h, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg γ) (abs_expected_perturbation_le _ ht)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- **Claim** (O&R, §3.2.4, p. 42): "each player has infinitely many types": the cube
`[-1, 1]^A` of possible realisations of `εᵢ` is infinite (for nonempty action sets). -/
theorem claim_3_2_e_infinite [Nonempty (Profile A)] : (perturbCube A).Infinite := by
  have hinj : Injective fun c : Set.Icc (-1 : ℝ) 1 => fun _ : Profile A => (c : ℝ) := by
    intro c d h
    exact Subtype.ext (congrFun h (Classical.arbitrary _))
  have : Infinite (Set.Icc (-1 : ℝ) 1) := (Set.Icc_infinite (by norm_num)).to_subtype
  exact Set.infinite_of_injective_forall_mem hinj fun c _ => c.2

/-! ### Harsanyi's Theorem 5 (claim 3.2 (g)) -/

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- A set of positive measure contains a type in `[-1, 1]^A`. -/
theorem exists_mem_perturbCube_of_ne_zero (E : HarsanyiPerturbation ι A) (i : ι)
    {S : Set (Profile A → ℝ)} (hS : E.dist i S ≠ 0) : ∃ t ∈ S, t ∈ perturbCube A := by
  by_contra h
  refine hS (measure_mono_null (fun t ht => ?_) (ae_iff.mp (E.ae_mem_cube i)))
  exact fun hc => h ⟨t, ht, hc⟩

/-- Pure deviations against converging profiles: `Uᵢ(α^k₋ᵢ, e(x)) → Uᵢ(α₋ᵢ, e(x))` when the
profiles `α^k` converge to `α` action by action. -/
theorem tendsto_expectedPayoff_update_degenerate [∀ i, DecidableEq (A i)] (N : NormalForm ι A)
    {β : ℕ → MixedProfile A} {α : MixedProfile A}
    (h : ∀ i x, Tendsto (fun k => (β k i).1 x) atTop (𝓝 ((α i).1 x))) (i : ι) (x : A i) :
    Tendsto (fun k => expectedPayoff N (update (β k) i (degenerate x)) i) atTop
      (𝓝 (expectedPayoff N (update α i (degenerate x)) i)) := by
  simp only [expectedPayoff_update, degenerate_val]
  refine ((continuous_mixedPayoff N i).tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun y => ?_
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    exact tendsto_const_nhds
  · simp only [update_of_ne hj, mixedVals]
    exact h j y

/-- **Claim** (O&R, §3.2.4, p. 42; Harsanyi (1973), Theorem 5). The limit of any convergent
sequence of (mixed strategy profiles associated with) pure strategy equilibria of the perturbed
games `G(γₖε)`, as the size `γₖ` of the perturbation vanishes, is a mixed strategy Nash
equilibrium of `G`. Proved for every finite game and every perturbation with values in
`[-1, 1]` (no regularity of the distributions and no strict optimality are needed): an action
used with positive probability in the limit is, for large `k`, the choice of some type, hence a
`2|γₖ|`-best response to `α^k₋ᵢ` in `G`; let `k → ∞` and apply Lemma 33.2. -/
theorem claim_3_2_g [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (E : HarsanyiPerturbation ι A)
    (γ : ℕ → ℝ) (σ : ℕ → PerturbedProfile ι A) (α : MixedProfile A)
    (hγ : Tendsto γ atTop (𝓝 0)) (heq : ∀ k, IsPerturbedEq N E (γ k) (σ k))
    (hconv : ∀ i x, Tendsto (fun k => ((σ k).induced E i).1 x) atTop (𝓝 ((α i).1 x))) :
    IsMixedNE N α := by
  rw [lemma_33_2_pure]
  intro i a ha b
  have hev : ∀ᶠ k in atTop, 0 < ((σ k).induced E i).1 a := (hconv i a).eventually (lt_mem_nhds ha)
  have hbound : ∀ᶠ k in atTop,
      expectedPayoff N (update ((σ k).induced E) i (degenerate b)) i ≤
        expectedPayoff N (update ((σ k).induced E) i (degenerate a)) i + 2 * |γ k| := by
    filter_upwards [hev] with k hk
    have hne : E.dist i ((σ k).act i ⁻¹' {a}) ≠ 0 := by
      intro h0
      rw [PerturbedProfile.induced_apply, h0, ENNReal.toReal_zero] at hk
      exact lt_irrefl _ hk
    obtain ⟨t, hta, htc⟩ := exists_mem_perturbCube_of_ne_zero E i hne
    have h := heq k i t htc b
    rw [show (σ k).act i t = a from hta] at h
    have hb := claim_3_2_e N (γ k) htc ((σ k).induced E) i b
    have ha' := claim_3_2_e N (γ k) htc ((σ k).induced E) i a
    have hb2 := abs_le.mp hb.2
    have ha2 := abs_le.mp ha'.2
    linarith
  have h2 : Tendsto (fun k => 2 * |γ k|) atTop (𝓝 0) := by
    simpa using hγ.abs.const_mul 2
  have := le_of_tendsto_of_tendsto (tendsto_expectedPayoff_update_degenerate N hconv i b)
    ((tendsto_expectedPayoff_update_degenerate N hconv i a).add h2) hbound
  simpa using this

/-- **Claim** (O&R, §3.2.4, p. 42). Every mixed strategy profile that is approachable under a
perturbation is a mixed strategy Nash equilibrium (from Harsanyi's Theorem 5, `claim_3_2_g`):
"a mixed strategy equilibrium of `G` with this property is approachable". -/
theorem isMixedNE_of_isApproachable [∀ i, DecidableEq (A i)] {N : NormalForm ι A}
    {E : HarsanyiPerturbation ι A} {α : MixedProfile A} (h : IsApproachable N E α) :
    IsMixedNE N α := by
  obtain ⟨γ, σ, -, hγ, heq, hconv⟩ := h
  exact claim_3_2_g N E γ σ α hγ (fun k => (heq k).1) hconv

/-! ### Harsanyi's Theorems 2 and 7 (claim 3.2 (f)): statement only -/

/-- The regularity conditions of p. 42: each `εᵢ` has a continuously differentiable density on
`ℝ^A` (so its distribution function is absolutely continuous). -/
def IsHarsanyiAdmissible (E : HarsanyiPerturbation ι A) : Prop :=
  ∀ i, ∃ ρ : (Profile A → ℝ) → ℝ, ContDiff ℝ 1 ρ ∧ (∀ t, 0 ≤ ρ t) ∧
    E.dist i = volume.withDensity fun t => ENNReal.ofReal (ρ t)

/-- **Claim** (O&R, §3.2.4, p. 42; Harsanyi (1973), Theorems 2 and 7), *statement only* (OPEN,
not proved here): for almost every game `G` (Lebesgue-almost every payoff vector
`u ∈ ℝ^{N × A}`) and every admissible perturbation `ε*`, every mixed strategy Nash equilibrium of
`G` is approachable under `ε*`. ("Almost any" equilibrium of a generic game is every
equilibrium, since generic games have finitely many, all regular.) -/
def HarsanyiTheorems2And7 (ι : Type*) [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] : Prop :=
  ∀ᵐ u ∂(volume : Measure (ι → Profile A → ℝ)), ∀ E : HarsanyiPerturbation ι A,
    IsHarsanyiAdmissible E → ∀ α : MixedProfile A, IsMixedNE ⟨u⟩ α → IsApproachable ⟨u⟩ E α

/-! ### Fictitious play (Notes, p. 52): definitions and statements -/

/-- The empirical frequencies of the actions in the first `n + 1` periods of a sequence of
action profiles: `αⱼ(x) = #{s ≤ n | aˢⱼ = x}/(n + 1)`. -/
noncomputable def empiricalProfile [∀ i, DecidableEq (A i)] (a : ℕ → Profile A) (n : ℕ) :
    MixedProfile A := fun j =>
  ⟨fun x => ((Finset.range (n + 1)).filter (fun s => a s j = x)).card / ((n : ℝ) + 1),
    fun _ => by positivity, by
      rw [← Finset.sum_div, ← Nat.cast_sum,
        ← Finset.card_eq_sum_card_fiberwise fun s _ => Finset.mem_univ (a s j)]
      simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)⟩

/-- **Claim** (O&R, Notes, p. 52). *Fictitious play* (Brown 1951): in every period each player
chooses a best response to the empirical frequencies of the other players' past actions. -/
def IsFictitiousPlay [∀ i, DecidableEq (A i)] (N : NormalForm ι A) (a : ℕ → Profile A) : Prop :=
  ∀ n i (y : A i), expectedPayoff N (update (empiricalProfile a n) i (degenerate y)) i ≤
    expectedPayoff N (update (empiricalProfile a n) i (degenerate (a (n + 1) i))) i

/-- **Claim** (O&R, Notes, p. 52; Robinson 1951), the statement (proved as `robinson_theorem` in
`FictitiousPlay.lean`): in a finite two-player zero-sum game every fictitious play converges in
beliefs to the mixed strategy Nash equilibria: every cluster point of the empirical frequencies
is a mixed strategy Nash equilibrium. -/
def RobinsonTheorem {B : Fin 2 → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (N : NormalForm (Fin 2) B) : Prop :=
  (∀ b, N.payoff 1 b = -N.payoff 0 b) → ∀ a : ℕ → Profile B, IsFictitiousPlay N a →
    ∀ β, MapClusterPt β atTop (empiricalProfile a) → IsMixedNE N β

/-- Shapley's (1964, §5) two-player game with three actions each, in the form `u₁ = I`,
`u₂ = P` (the identity and the cyclic permutation matrix): player 1 gets `1` when the column
matches her row, player 2 gets `1` when his column is one step ahead of the row (cyclically),
all other payoffs `0`. Relabelling player 2's actions `y ↦ y + 1` gives the table of Fudenberg
and Levine (1998, §2.8) (`u₁ = 1` iff `y = x + 1`, `u₂ = 1` iff `y = x - 1`). -/
def shapleyGame : NormalForm (Fin 2) fun _ => Fin 3 :=
  payoffTable (fun x y => if y = x then 1 else 0) fun x y => if y = x + 1 then 1 else 0

/-- **Claim** (O&R, Notes, p. 52; Shapley 1964, §5), *statement only* (OPEN, not proved here):
in games that are not strictly competitive fictitious play need not converge; in Shapley's game
there is a fictitious play whose empirical frequencies do not converge. -/
def ShapleyNonConvergence : Prop :=
  ∃ a : ℕ → Profile fun _ : Fin 2 => Fin 3, IsFictitiousPlay shapleyGame a ∧
    ¬∃ β, Tendsto (empiricalProfile a) atTop (𝓝 β)

/-! ### Claim Notes (d): fictitious play need not approach equilibrium -/

/-- **Claim** (O&R, Notes, p. 52), the game of `claim_3_notes_d`: two actions each; player 1
gets `1` when his action matches player 2's (`u₁(x, y) = [x = y]`), player 2 is indifferent
(`u₂ = 0`). -/
def fpGame : NormalForm (Fin 2) fun _ => Fin 2 :=
  payoffTable (fun x y => if y = x then 1 else 0) fun _ _ => 0

/-- Player 2's actions in `claim_3_notes_d`: in the periods `s ∈ [10ᵏ, 10ᵏ⁺¹)` he plays
`k mod 2` (and `0` in period `0`). -/
def fpB (s : ℕ) : Fin 2 := if Odd (Nat.log 10 s) then 1 else 0

/-- Player 1's actions in `claim_3_notes_d`: `0` in period `0`, and afterwards the more frequent
of player 2's past actions (`0` in a tie). -/
def fpA (n : ℕ) : Fin 2 :=
  match n with
  | 0 => 0
  | m + 1 => if ((Finset.range (m + 1)).filter fun s => fpB s = 1).card ≤
      ((Finset.range (m + 1)).filter fun s => fpB s = 0).card then 0 else 1

/-- The play of `claim_3_notes_d`: `aˢ = (fpA s, fpB s)`. -/
def fpPlay (s : ℕ) : Profile fun _ : Fin 2 => Fin 2 := ![fpA s, fpB s]

/-- Player 1's empirical frequencies in `fpPlay`. -/
theorem fp_emp_zero (n : ℕ) (x : Fin 2) : (empiricalProfile fpPlay n 0).1 x =
    ((Finset.range (n + 1)).filter fun s => fpA s = x).card / ((n : ℝ) + 1) := rfl

/-- Player 2's empirical frequencies in `fpPlay`. -/
theorem fp_emp_one (n : ℕ) (x : Fin 2) : (empiricalProfile fpPlay n 1).1 x =
    ((Finset.range (n + 1)).filter fun s => fpB s = x).card / ((n : ℝ) + 1) := rfl

/-- **Claim** (O&R, Notes, p. 52): `fpPlay` is a fictitious play of `fpGame`. -/
theorem fpPlay_isFictitiousPlay : IsFictitiousPlay fpGame fpPlay := by
  intro n i y
  fin_cases i
  · simp only [fpGame, Fin.zero_eta, Fin.isValue]
    rw [expectedPayoff_payoffTable_dev_zero, expectedPayoff_payoffTable_dev_zero,
      Fin.sum_univ_two, Fin.sum_univ_two, fp_emp_one, fp_emp_one]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hA : fpPlay (n + 1) 0 = fpA (n + 1) := rfl
    rw [hA]
    by_cases h : ((Finset.range (n + 1)).filter fun s => fpB s = 1).card ≤
        ((Finset.range (n + 1)).filter fun s => fpB s = 0).card
    · have ha : fpA (n + 1) = 0 := by simp only [fpA, h, ite_true]
      rw [ha]
      fin_cases y
      · simp
      · simpa using div_le_div_of_nonneg_right (by exact_mod_cast h) hpos.le
    · have ha : fpA (n + 1) = 1 := by simp only [fpA, h, ite_false]
      rw [ha]
      fin_cases y
      · simpa using div_le_div_of_nonneg_right (by exact_mod_cast (not_le.mp h).le) hpos.le
      · simp
  · simp only [fpGame, Fin.mk_one, Fin.isValue]
    rw [expectedPayoff_payoffTable_dev_one, expectedPayoff_payoffTable_dev_one]

/-- In the periods `[10ᵏ, 10ᵏ⁺¹)` player 2 plays `k mod 2`. -/
theorem fpB_of_mem {k s : ℕ} (h1 : 10 ^ k ≤ s) (h2 : s < 10 ^ (k + 1)) :
    fpB s = if Odd k then 1 else 0 := by
  rw [fpB, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- Player 2's two action counts add up to the number of periods. -/
theorem fp_card_add (m : ℕ) : ((Finset.range (m + 1)).filter fun s => fpB s = 0).card +
    ((Finset.range (m + 1)).filter fun s => fpB s = 1).card = m + 1 := by
  conv_rhs => rw [← Finset.card_range (m + 1),
    ← Finset.card_filter_add_card_filter_not (fun s => fpB s = 0)]
  congr 2
  refine Finset.filter_congr fun s _ => ?_
  generalize fpB s = x
  fin_cases x <;> simp

/-- With `K = 10^(2j+1)`, player 2 plays `1` in the periods `[K, 10K)`. -/
theorem fpB_odd_block (j : ℕ) {s : ℕ} (h1 : 10 ^ (2 * j + 1) ≤ s)
    (h2 : s < 10 * 10 ^ (2 * j + 1)) : fpB s = 1 := by
  rw [fpB_of_mem h1 (by rwa [pow_succ, mul_comm])]
  simp [odd_two_mul_add_one j]

/-- With `K = 10^(2j+1)`, player 2 plays `0` in the periods `[10K, 100K)`. -/
theorem fpB_even_block (j : ℕ) {s : ℕ} (h1 : 10 * 10 ^ (2 * j + 1) ≤ s)
    (h2 : s < 100 * 10 ^ (2 * j + 1)) : fpB s = 0 := by
  have e1 : 10 * 10 ^ (2 * j + 1) = 10 ^ (2 * j + 2) := by ring
  have e2 : 100 * 10 ^ (2 * j + 1) = 10 ^ (2 * j + 2 + 1) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hev : ¬Odd (2 * j + 2) := Nat.not_odd_iff_even.mpr ⟨j + 1, by ring⟩
  rw [fpB_of_mem h1 h2]
  simp [hev]

/-- Player 1 lags: with `K = 10^(2j+1)`, in the periods `m + 1` with `10K ≤ m < 17K` action
`1` is still the more frequent of player 2's past actions, so player 1 plays `1`. -/
theorem fpA_lag (j : ℕ) {m : ℕ} (h1 : 10 * 10 ^ (2 * j + 1) ≤ m)
    (h2 : m < 17 * 10 ^ (2 * j + 1)) : fpA (m + 1) = 1 := by
  set K := 10 ^ (2 * j + 1) with hK
  have hc1 : 9 * K ≤ ((Finset.range (m + 1)).filter fun s => fpB s = 1).card := by
    have hsub : Finset.Ico K (10 * K) ⊆ (Finset.range (m + 1)).filter fun s => fpB s = 1 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fpB_odd_block j hs.1 hs.2⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hsum := fp_card_add m
  have hlt : ¬((Finset.range (m + 1)).filter fun s => fpB s = 1).card ≤
      ((Finset.range (m + 1)).filter fun s => fpB s = 0).card := by omega
  simp only [fpA, hlt, ite_false]

/-- At the period `n = 30K` (`K = 10^(2j+1)`) player 2's frequency of `0` is at least `3/5`
while player 1's frequency of `1` is at least `1/5`. -/
theorem fp_mem (j : ℕ) :
    3 / 5 ≤ (empiricalProfile fpPlay (30 * 10 ^ (2 * j + 1)) 1).1 0 ∧
      1 / 5 ≤ (empiricalProfile fpPlay (30 * 10 ^ (2 * j + 1)) 0).1 1 := by
  set K := 10 ^ (2 * j + 1) with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
  have hpos : (0 : ℝ) < ((30 * K : ℕ) : ℝ) + 1 := by positivity
  have hB : 20 * K ≤ ((Finset.range (30 * K + 1)).filter fun s => fpB s = 0).card := by
    have hsub : Finset.Ico (10 * K) (30 * K) ⊆
        (Finset.range (30 * K + 1)).filter fun s => fpB s = 0 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, fpB_even_block j hs.1 (by omega)⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hA : 7 * K ≤ ((Finset.range (30 * K + 1)).filter fun s => fpA s = 1).card := by
    have hsub : Finset.Ico (10 * K + 1) (17 * K + 1) ⊆
        (Finset.range (30 * K + 1)).filter fun s => fpA s = 1 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      exact ⟨by omega, fpA_lag j (by omega) (by omega)⟩
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hBr : (20 * K : ℝ) ≤ (((Finset.range (30 * K + 1)).filter fun s => fpB s = 0).card : ℝ) :=
    by exact_mod_cast hB
  have hAr : (7 * K : ℝ) ≤ (((Finset.range (30 * K + 1)).filter fun s => fpA s = 1).card : ℝ) :=
    by exact_mod_cast hA
  rw [fp_emp_one, fp_emp_zero, le_div_iff₀ hpos, le_div_iff₀ hpos]
  push_cast
  constructor <;> linarith

/-- **Claim** (O&R, Notes, p. 52; the point of Shapley 1964, §5): outside strictly competitive
games fictitious play need not approach the mixed strategy Nash equilibria. In `fpGame`, which
is not strictly competitive, `fpPlay` is a fictitious play whose empirical frequencies have a
cluster point that is not a mixed strategy Nash equilibrium (so Robinson's conclusion
`RobinsonTheorem` fails for it). -/
theorem claim_3_notes_d :
    ¬(StrategicGame.ofPayoff fpGame).IsStrictlyCompetitive ∧ IsFictitiousPlay fpGame fpPlay ∧
      ∃ β, MapClusterPt β atTop (empiricalProfile fpPlay) ∧ ¬IsMixedNE fpGame β := by
  refine ⟨fun h => ?_, fpPlay_isFictitiousPlay, ?_⟩
  · have h1 := (h ![1, 0] ![0, 0]).mpr (le_refl (0 : ℝ))
    change fpGame.payoff 0 ![0, 0] ≤ fpGame.payoff 0 ![1, 0] at h1
    norm_num [fpGame, payoffTable] at h1
  · have hcpt : CompactSpace (MixedStrategy (Fin 2)) :=
      isCompact_iff_compactSpace.mp (isCompact_mixedExtension (Fin 2))
    let C : Set (MixedProfile fun _ : Fin 2 => Fin 2) :=
      {α | 3 / 5 ≤ (α 1).1 0 ∧ 1 / 5 ≤ (α 0).1 1}
    have hC : IsClosed C :=
      IsClosed.inter (isClosed_le (f := fun _ => (3 / 5 : ℝ))
          (g := fun α : MixedProfile (fun _ : Fin 2 => Fin 2) => (α 1).1 0) continuous_const
          ((continuous_apply (0 : Fin 2)).comp
            (continuous_subtype_val.comp (continuous_apply (1 : Fin 2)))))
        (isClosed_le (f := fun _ => (1 / 5 : ℝ))
          (g := fun α : MixedProfile (fun _ : Fin 2 => Fin 2) => (α 0).1 1) continuous_const
          ((continuous_apply (1 : Fin 2)).comp
            (continuous_subtype_val.comp (continuous_apply (0 : Fin 2)))))
    have hfreq : ∃ᶠ n in atTop, empiricalProfile fpPlay n ∈ C := by
      rw [frequently_atTop]
      intro N
      refine ⟨30 * 10 ^ (2 * N + 1), ?_, fp_mem N⟩
      have h := Nat.lt_pow_self (by norm_num : 1 < 10) (n := 2 * N + 1)
      omega
    obtain ⟨β, hβC, hβ⟩ := hC.isCompact.exists_mapClusterPt_of_frequently hfreq
    refine ⟨β, hβ, fun hNE => ?_⟩
    have h := (isMixedNE_iff_degenerate_deviations fpGame β).mp hNE 0 0
    simp only [fpGame] at h
    rw [expectedPayoff_payoffTable_dev_zero, (expectedPayoff_payoffTable _ _ β).1] at h
    simp only [Fin.sum_univ_two, Fin.isValue] at h
    norm_num at h
    have hs0 := (β 0).2.2
    have hs1 := (β 1).2.2
    rw [Fin.sum_univ_two] at hs0 hs1
    have := (β 0).2.1 0
    have := (β 1).2.1 1
    nlinarith [hβC.1, hβC.2]

end OR.MixedCorrelatedEvolutionary
