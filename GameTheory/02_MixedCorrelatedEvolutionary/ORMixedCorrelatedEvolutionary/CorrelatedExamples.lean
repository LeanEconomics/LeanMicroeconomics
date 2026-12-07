/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.CorrelatedEquilibrium
import ORMixedCorrelatedEvolutionary.FiniteExamples
import ORStrategicGames.BayesianExamples

/-!
# Examples of correlated equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.3 (pp. 44-48): the motivating
examples of pp. 44-45, Examples 46.1 and 46.3, the different-priors remark of p. 48 and
Exercise 48.1. The general theory is in `CorrelatedEquilibrium.lean`.

* **Tools.** Full-information partitions (`isPartitionOf_range_singleton`), the trivial
  partition `{Ω}`, the partitions `{{x}, {y, z}}` and `{{x, y}, {z}}` of a three-element set,
  and the correlated equilibrium condition for two-player tables (`isCE_payoffTable_iff`).
* **The public coin in BoS** (p. 44, Example 46.1): `coinStructure` is a correlated equilibrium
  with payoffs `(3/2, 3/2)`, which is not a mixed strategy Nash equilibrium payoff profile
  (`claim_3_3_a`, `example_46_1`).
* **Partitions `{{x}, {y, z}}`, `{{x, y}, {z}}`** (pp. 44-45): strategies are pairs of actions and
  player 1's optimality on `{y, z}` uses the conditional probabilities `η/(η + ζ)`,
  `ζ/(η + ζ)` (`claim_3_3_b`; `η + ζ > 0` is needed and unstated).
* **Example 46.3** (Figure 47.1): the mixed strategy Nash equilibrium payoff profiles are exactly
  `(2, 7)`, `(7, 2)`, `(14/3, 14/3)` (`example_46_3_nash`); the three-state structure is a
  correlated equilibrium with payoffs `(5, 5)` (`example_46_3_ce`), outside the convex hull of
  the Nash equilibrium payoffs (`example_46_3_outside`).
* **Different priors** (p. 48): in BoS, if player 1 is sure that team T1 wins and player 2 that
  T2 wins, playing `(Bach, Bach)` if T1 wins and `(Stravinsky, Stravinsky)` if T2 wins is a Nash
  equilibrium of the Bayesian game (project 01's `BayesianGame`, individual priors) in which each
  player observes the winner, with expected payoff 2 to each (`claim_3_3_f`); `(2, 2)` is not a
  correlated equilibrium payoff profile (`claim_3_3_f_not_common`). With a common prior and
  partitional information it cannot be common knowledge (Definition 73.1) that player 1 is sure
  T1 wins and player 2 is sure T2 wins (`claim_3_3_g`), a case of the agreement result of §5.3
  (Proposition 75.1), proved here for any set of individuals (`claim_3_3_g_agreement`, via the
  law of iterated expectations `condProbFin_tower`); without individual information the two
  beliefs simply coincide (`claim_3_3_g_trivial`).
* **Exercise 48.1** (Figure 48.1): the pure Nash equilibrium payoff profiles are `(1, 0, 0)`,
  `(0, 1, 0)` and `(0, 0, 0)` (`exercise_48_1_a`); a correlated equilibrium in which player 3
  chooses `B` and players 1 and 2 play `(T, L)` and `(B, R)` with equal probabilities
  (`exercise_48_1_b`); if player 3 is told what players 1 and 2 coordinate on, that profile is
  no longer an equilibrium, and the equilibrium of (b) gives player 3 more than any pure Nash
  equilibrium (`exercise_48_1_c`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Partitions used in the examples -/

/-- The full-information partition `{{ω} : ω ∈ Ω}` is a partition. -/
theorem isPartitionOf_range_singleton (Ω : Type*) :
    IsPartitionOf (Set.range fun ω : Ω => ({ω} : Set Ω)) := by
  refine ⟨?_, Set.eq_univ_of_forall fun ω => Set.mem_sUnion.mpr ⟨{ω}, ⟨ω, rfl⟩, rfl⟩⟩
  rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩ hne
  exact Set.disjoint_singleton.mpr fun h => hne (h ▸ rfl)

/-- Every function is measurable for the full-information partition. -/
theorem isInfoMeasurable_range_singleton {Ω X : Type*} (f : Ω → X) :
    IsInfoMeasurable (Set.range fun ω : Ω => ({ω} : Set Ω)) f := by
  rintro _ ⟨ω, rfl⟩ x (hx : x = ω) y (hy : y = ω)
  rw [hx, hy]

/-- The trivial partition `{Ω}` (no information). -/
theorem isPartitionOf_univ (Ω : Type*) : IsPartitionOf ({Set.univ} : Set (Set Ω)) := by
  refine ⟨fun B hB D hD hne => absurd ((Set.mem_singleton_iff.mp hB).trans
    (Set.mem_singleton_iff.mp hD).symm) hne, Set.sUnion_singleton _⟩

/-- A function is measurable for the trivial partition iff it is constant. -/
theorem isInfoMeasurable_univ_iff {Ω X : Type*} (f : Ω → X) :
    IsInfoMeasurable ({Set.univ} : Set (Set Ω)) f ↔ ∀ ω ω', f ω = f ω' :=
  ⟨fun h ω ω' => h Set.univ rfl ω trivial ω' trivial, fun h _ _ ω _ ω' _ => h ω ω'⟩

/-- The partition `{{x}, {y, z}}` of `{x, y, z}` (`x, y, z = 0, 1, 2`). -/
theorem isPartitionOf_split12 : IsPartitionOf ({{0}, {1, 2}} : Set (Set (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · intro B hB D hD hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB hD
    rcases hB with rfl | rfl <;> rcases hD with rfl | rfl <;> simp_all
  · ext x
    fin_cases x <;> simp

/-- The partition `{{x, y}, {z}}` of `{x, y, z}`. -/
theorem isPartitionOf_split01 : IsPartitionOf ({{0, 1}, {2}} : Set (Set (Fin 3))) := by
  refine ⟨?_, ?_⟩
  · intro B hB D hD hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB hD
    rcases hB with rfl | rfl <;> rcases hD with rfl | rfl <;> simp_all
  · ext x
    fin_cases x <;> simp

/-- A function is measurable for `{{x}, {y, z}}` iff it takes the same value at `y` and `z`. -/
theorem isInfoMeasurable_split12_iff {X : Type*} (f : Fin 3 → X) :
    IsInfoMeasurable ({{0}, {1, 2}} : Set (Set (Fin 3))) f ↔ f 1 = f 2 := by
  refine ⟨fun h => h {1, 2} (by simp) 1 (by simp) 2 (by simp), fun h B hB ω hω ω' hω' => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl
  · rw [Set.mem_singleton_iff.mp hω, Set.mem_singleton_iff.mp hω']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω hω'
    rcases hω with rfl | rfl <;> rcases hω' with rfl | rfl <;> simp [h]

/-- A function is measurable for `{{x, y}, {z}}` iff it takes the same value at `x` and `y`. -/
theorem isInfoMeasurable_split01_iff {X : Type*} (f : Fin 3 → X) :
    IsInfoMeasurable ({{0, 1}, {2}} : Set (Set (Fin 3))) f ↔ f 0 = f 1 := by
  refine ⟨fun h => h {0, 1} (by simp) 0 (by simp) 1 (by simp), fun h B hB ω hω ω' hω' => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω hω'
    rcases hω with rfl | rfl <;> rcases hω' with rfl | rfl <;> simp [h]
  · rw [Set.mem_singleton_iff.mp hω, Set.mem_singleton_iff.mp hω']

/-! ### Two-player tables -/

/-- The payoffs of a correlated structure in a two-player table `payoffTable u₁ u₂`. -/
theorem payoff_payoffTable {X Ω : Type*} [Fintype Ω] (u₁ u₂ : X → X → ℝ)
    (S : CorrelatedStructure (Fin 2) Ω fun _ => X) :
    S.payoff (payoffTable u₁ u₂) 0 = ∑ ω, S.prob.1 ω * u₁ (S.strategy 0 ω) (S.strategy 1 ω) ∧
      S.payoff (payoffTable u₁ u₂) 1 = ∑ ω, S.prob.1 ω * u₂ (S.strategy 0 ω) (S.strategy 1 ω) :=
  ⟨rfl, rfl⟩

/-- Definition 45.1 for a two-player table: no measurable deviation `τ` of player 1 raises
`Σ_ω π(ω) u₁(τ(ω), σ₂(ω))`, and none of player 2 raises `Σ_ω π(ω) u₂(σ₁(ω), τ(ω))`. -/
theorem isCE_payoffTable_iff {X Ω : Type*} [Fintype Ω] (u₁ u₂ : X → X → ℝ)
    (S : CorrelatedStructure (Fin 2) Ω fun _ => X) :
    S.IsCE (payoffTable u₁ u₂) ↔
      (∀ τ : Ω → X, IsInfoMeasurable (S.info 0) τ →
        ∑ ω, S.prob.1 ω * u₁ (τ ω) (S.strategy 1 ω) ≤
          ∑ ω, S.prob.1 ω * u₁ (S.strategy 0 ω) (S.strategy 1 ω)) ∧
      ∀ τ : Ω → X, IsInfoMeasurable (S.info 1) τ →
        ∑ ω, S.prob.1 ω * u₂ (S.strategy 0 ω) (τ ω) ≤
          ∑ ω, S.prob.1 ω * u₂ (S.strategy 0 ω) (S.strategy 1 ω) := by
  rw [CorrelatedStructure.IsCE, Fin.forall_fin_two]
  rfl

/-! ### The public coin in BoS (p. 44, Example 46.1) -/

/-- The correlated structure of Example 46.1 (O&R, p. 46): `Ω = {x, y}` (`0, 1`),
`π(x) = π(y) = 1/2`, both players fully informed (`𝒫₁ = 𝒫₂ = {{x}, {y}}`), and both play Bach
(`0`) at `x` and Stravinsky (`1`) at `y`. -/
noncomputable def coinStructure : CorrelatedStructure (Fin 2) (Fin 2) fun _ => Fin 2 where
  prob := mix2 (1 / 2) (by norm_num) (by norm_num)
  info _ := Set.range fun ω => {ω}
  isPartition _ := isPartitionOf_range_singleton _
  strategy _ ω := ω
  measurable _ := isInfoMeasurable_range_singleton _

/-- The partitions of `coinStructure` are `{{x}, {y}}`. -/
theorem coinStructure_info (i : Fin 2) : coinStructure.info i = {{0}, {1}} := by
  ext B
  simp only [coinStructure, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- `coinStructure` is a correlated equilibrium of BoS. -/
theorem coinStructure_isCE : coinStructure.IsCE bosPayoff := by
  rw [bosPayoff, isCE_payoffTable_iff]
  refine ⟨fun τ _ => ?_, fun τ _ => ?_⟩
  · simp only [Fin.sum_univ_two, coinStructure, mix2]
    generalize τ 0 = p
    generalize τ 1 = q
    fin_cases p <;> fin_cases q <;> norm_num [bosU₁]
  · simp only [Fin.sum_univ_two, coinStructure, mix2]
    generalize τ 0 = p
    generalize τ 1 = q
    fin_cases p <;> fin_cases q <;> norm_num [bosU₂]

/-- The payoffs of `coinStructure` in BoS are `(3/2, 3/2)`. -/
theorem coinStructure_payoff : coinStructure.payoff bosPayoff = ![3 / 2, 3 / 2] := by
  funext i
  fin_cases i <;>
    norm_num [bosPayoff, payoff_payoffTable, Fin.sum_univ_two, coinStructure, mix2, bosU₁, bosU₂]

/-- **Claim** (O&R, §3.3, p. 44). In BoS, if both players observe a random variable taking the
values `x` and `y` with probability `1/2` each, both choosing Bach at `x` and Stravinsky at `y` is
an equilibrium: the players have the same (public) information and the structure is a
correlated equilibrium. -/
theorem claim_3_3_a :
    coinStructure.info 0 = coinStructure.info 1 ∧ coinStructure.IsCE bosPayoff ∧
      (∀ ω, coinStructure.outcome ω 0 = coinStructure.outcome ω 1) :=
  ⟨rfl, coinStructure_isCE, fun _ => rfl⟩

/-- **Example 46.1** (O&R, p. 46). The three mixed strategy Nash equilibrium payoff profiles of
BoS are `(2, 1)`, `(1, 2)` and `(2/3, 2/3)` (Example 34.1); the public coin toss gives a
correlated equilibrium with payoff profile `(3/2, 3/2)`, which is a correlated equilibrium
payoff profile but not a mixed strategy Nash equilibrium payoff profile. -/
theorem example_46_1 :
    {v : Fin 2 → ℝ | ∃ α, IsMixedNE bosPayoff α ∧ (fun i => expectedPayoff bosPayoff α i) = v} =
        {![2, 1], ![1, 2], ![2 / 3, 2 / 3]} ∧
      coinStructure.IsCE bosPayoff ∧ coinStructure.payoff bosPayoff = ![3 / 2, 3 / 2] ∧
      IsCEPayoffProfile bosPayoff ![3 / 2, 3 / 2] ∧
      ![3 / 2, 3 / 2] ∉
        {v : Fin 2 → ℝ | ∃ α, IsMixedNE bosPayoff α ∧ (fun i => expectedPayoff bosPayoff α i) = v}
      := by
  refine ⟨bos_mixedNE_payoffs, coinStructure_isCE, coinStructure_payoff,
    coinStructure_payoff ▸ isCEPayoffProfile_of_isCE coinStructure_isCE, ?_⟩
  rw [bos_mixedNE_payoffs]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := congrFun h 0
    norm_num at this

/-! ### Partitions `{{x}, {y, z}}` and `{{x, y}, {z}}` (pp. 44-45) -/

/-- **Claim** (O&R, §3.3, pp. 44-45). With information partitions `{{x}, {y, z}}` for player 1
and `{{x, y}, {z}}` for player 2, a strategy of player 1 is a pair of actions (one for `{x}`,
one for `{y, z}`), and similarly for player 2. If `π(y) = η`, `π(z) = ζ` and player 2 plays `a₂`
on `{x, y}` and `b₂` on `{z}`, then player 1, informed that `y` or `z` occurred, compares her
actions as if player 2 chose `a₂` with probability `η/(η + ζ)` and `b₂` with probability
`ζ/(η + ζ)`: these conditional probabilities sum to one, and the ranking of actions by
`η u₁(·, a₂) + ζ u₁(·, b₂)` (the sum over `{y, z}` in `claim_3_3_d`) is the ranking by the
conditional expected payoff. This needs `η + ζ > 0`, which the book does not state. -/
theorem claim_3_3_b {X : Type*} (u₁ : X → X → ℝ) (prob : MixedStrategy (Fin 3)) {η ζ : ℝ}
    (hη : prob.1 1 = η) (hζ : prob.1 2 = ζ) (hpos : 0 < η + ζ) (a₂ b₂ x x' : X) :
    (∀ f : Fin 3 → X, IsInfoMeasurable ({{0}, {1, 2}} : Set (Set (Fin 3))) f ↔ f 1 = f 2) ∧
      (∀ f : Fin 3 → X, IsInfoMeasurable ({{0, 1}, {2}} : Set (Set (Fin 3))) f ↔ f 0 = f 1) ∧
      η / (η + ζ) + ζ / (η + ζ) = 1 ∧
      (∑ ω ∈ Finset.univ.filter (· ∈ ({1, 2} : Set (Fin 3))), prob.1 ω * u₁ x (![a₂, a₂, b₂] ω)
        = η * u₁ x a₂ + ζ * u₁ x b₂) ∧
      (η * u₁ x' a₂ + ζ * u₁ x' b₂ ≤ η * u₁ x a₂ + ζ * u₁ x b₂ ↔
        η / (η + ζ) * u₁ x' a₂ + ζ / (η + ζ) * u₁ x' b₂ ≤
          η / (η + ζ) * u₁ x a₂ + ζ / (η + ζ) * u₁ x b₂) := by
  subst hη hζ
  refine ⟨isInfoMeasurable_split12_iff, isInfoMeasurable_split01_iff, ?_, ?_, ?_⟩
  · rw [← add_div, div_self hpos.ne']
  · have hfilt : Finset.univ.filter (· ∈ ({1, 2} : Set (Fin 3))) = {1, 2} := by
      ext ω
      fin_cases ω <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]
    rfl
  · simp only [div_mul_eq_mul_div, ← add_div]
    exact (div_le_div_iff_of_pos_right hpos).symm

/-! ### Example 46.3 (Figure 47.1) -/

/-- Player 1's payoffs in the game of Figure 47.1: `u₁(T, L) = 6`, `u₁(T, R) = 2`,
`u₁(B, L) = 7`, `u₁(B, R) = 0` (`T, L = 0`; `B, R = 1`). -/
def fig47U₁ : Fin 2 → Fin 2 → ℝ := ![![6, 2], ![7, 0]]

/-- Player 2's payoffs in the game of Figure 47.1: `u₂(T, L) = 6`, `u₂(T, R) = 7`,
`u₂(B, L) = 2`, `u₂(B, R) = 0`. -/
def fig47U₂ : Fin 2 → Fin 2 → ℝ := ![![6, 7], ![2, 0]]

/-- The game of Figure 47.1 (O&R, p. 47). -/
def fig47 : NormalForm (Fin 2) fun _ => Fin 2 := payoffTable fig47U₁ fig47U₂

/-- The mixed strategy Nash equilibria of the game of Figure 47.1: with `α₁(T)` and `α₂(L)` the
probabilities of the first actions, `(α₁(T), α₂(L))` is `(1, 0)`, `(0, 1)` or `(2/3, 2/3)`. -/
theorem fig47_isMixedNE_iff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    IsMixedNE fig47 α ↔ ((α 0).1 0 = 1 ∧ (α 1).1 0 = 0) ∨ ((α 0).1 0 = 0 ∧ (α 1).1 0 = 1) ∨
      ((α 0).1 0 = 2 / 3 ∧ (α 1).1 0 = 2 / 3) := by
  have hx1 := mixedStrategy_fin_two_one (α 0)
  have hy1 := mixedStrategy_fin_two_one (α 1)
  have hx0 := (α 0).2.1 0
  have hx0' := (α 0).2.1 1
  have hy0 := (α 1).2.1 0
  have hy0' := (α 1).2.1 1
  rw [fig47, isMixedNE_payoffTable_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two, fig47U₁, fig47U₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    add_zero]
  rw [hx1, hy1]
  rw [hx1] at hx0'
  rw [hy1] at hy0'
  generalize (α 0).1 0 = p at *
  generalize (α 1).1 0 = q at *
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have ha : 0 ≤ (1 - p) * (3 * q - 2) := by nlinarith
    have hb : 0 ≤ p * (2 - 3 * q) := by nlinarith
    have hc : 0 ≤ (1 - q) * (3 * p - 2) := by nlinarith
    have hd : 0 ≤ q * (2 - 3 * p) := by nlinarith
    rcases hx0.eq_or_lt with hp | hp
    · subst hp
      exact Or.inr (Or.inl ⟨rfl, by nlinarith⟩)
    rcases (show p ≤ 1 by linarith).eq_or_lt with hp' | hp'
    · subst hp'
      exact Or.inl ⟨rfl, by nlinarith⟩
    have hq1 : 0 ≤ 3 * q - 2 := (mul_nonneg_iff_of_pos_left (by linarith)).mp ha
    have hq2 : 0 ≤ 2 - 3 * q := (mul_nonneg_iff_of_pos_left hp).mp hb
    have hq : q = 2 / 3 := by linarith
    subst hq
    have hp1 : 0 ≤ 3 * p - 2 := (mul_nonneg_iff_of_pos_left (by norm_num)).mp hc
    have hp2 : 0 ≤ 2 - 3 * p := (mul_nonneg_iff_of_pos_left (by norm_num)).mp hd
    exact Or.inr (Or.inr ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Expected payoffs in the game of Figure 47.1 in terms of `p = α₁(T)` and `q = α₂(L)`. -/
theorem fig47_expectedPayoff (α : MixedProfile fun _ : Fin 2 => Fin 2) :
    expectedPayoff fig47 α 0 =
        6 * (α 0).1 0 * (α 1).1 0 + 2 * (α 0).1 0 * (1 - (α 1).1 0) +
          7 * (1 - (α 0).1 0) * (α 1).1 0 ∧
      expectedPayoff fig47 α 1 =
        6 * (α 0).1 0 * (α 1).1 0 + 7 * (α 0).1 0 * (1 - (α 1).1 0) +
          2 * (1 - (α 0).1 0) * (α 1).1 0 := by
  rw [fig47, (expectedPayoff_payoffTable _ _ α).1, (expectedPayoff_payoffTable _ _ α).2]
  simp only [Fin.sum_univ_two, fig47U₁, fig47U₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [mixedStrategy_fin_two_one (α 0), mixedStrategy_fin_two_one (α 1)]
  constructor <;> ring

/-- **Example 46.3** (O&R, pp. 46-47), (i). The mixed strategy Nash equilibrium payoff profiles
of the game of Figure 47.1 are exactly `(2, 7)`, `(7, 2)` (pure) and `(14/3, 14/3)` (mixed). -/
theorem example_46_3_nash :
    {v : Fin 2 → ℝ | ∃ α, IsMixedNE fig47 α ∧ (fun i => expectedPayoff fig47 α i) = v} =
      {![2, 7], ![7, 2], ![14 / 3, 14 / 3]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have he := fig47_expectedPayoff α
    rcases (fig47_isMixedNE_iff α).mp hα with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; left
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb]
    · right; right
      funext i
      fin_cases i <;> simp [he.1, he.2, ha, hb] <;> norm_num
  · rintro (rfl | rfl | rfl)
    · refine ⟨prof2 (B := fun _ => MixedStrategy (Fin 2)) (degenerate 0) (degenerate 1),
        (fig47_isMixedNE_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [fig47_expectedPayoff, degenerate, pureMixed]
    · refine ⟨prof2 (B := fun _ => MixedStrategy (Fin 2)) (degenerate 1) (degenerate 0),
        (fig47_isMixedNE_iff _).mpr (by simp [degenerate, pureMixed]), ?_⟩
      funext i
      fin_cases i <;> simp [fig47_expectedPayoff, degenerate, pureMixed]
    · refine ⟨prof2 (B := fun _ => MixedStrategy (Fin 2))
        (mix2 (2 / 3) (by norm_num) (by norm_num)) (mix2 (2 / 3) (by norm_num) (by norm_num)),
        (fig47_isMixedNE_iff _).mpr (by simp), ?_⟩
      funext i
      fin_cases i <;> simp [fig47_expectedPayoff] <;> norm_num

/-- The correlated structure of Example 46.3 (O&R, p. 47, right of Figure 47.1):
`Ω = {x, y, z}` (`0, 1, 2`) with `π = (1/3, 1/3, 1/3)`, player 1's partition `{{x}, {y, z}}`,
player 2's `{{x, y}, {z}}`, `σ₁ = (B, T, T)` and `σ₂ = (L, L, R)`. -/
noncomputable def fig47Structure : CorrelatedStructure (Fin 2) (Fin 3) fun _ => Fin 2 where
  prob := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  info := ![{{0}, {1, 2}}, {{0, 1}, {2}}]
  isPartition i := by
    fin_cases i
    · exact isPartitionOf_split12
    · exact isPartitionOf_split01
  strategy := ![![1, 0, 0], ![0, 0, 1]]
  measurable i := by
    fin_cases i
    · exact (isInfoMeasurable_split12_iff _).mpr rfl
    · exact (isInfoMeasurable_split01_iff _).mpr rfl

/-- **Example 46.3** (O&R, p. 47), (ii). The three-state structure is a correlated equilibrium
of the game of Figure 47.1 with payoff profile `(5, 5)`. -/
theorem example_46_3_ce :
    fig47Structure.IsCE fig47 ∧ fig47Structure.payoff fig47 = ![5, 5] := by
  refine ⟨?_, ?_⟩
  · rw [fig47, isCE_payoffTable_iff]
    refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have h12 : τ 1 = τ 2 := (isInfoMeasurable_split12_iff τ).mp hτ
      simp only [Fin.sum_univ_three, fig47Structure]
      rw [← h12]
      generalize τ 0 = p
      generalize τ 1 = q
      fin_cases p <;> fin_cases q <;> norm_num [fig47U₁]
    · have h01 : τ 0 = τ 1 := (isInfoMeasurable_split01_iff τ).mp hτ
      simp only [Fin.sum_univ_three, fig47Structure]
      rw [← h01]
      generalize τ 0 = p
      generalize τ 2 = q
      fin_cases p <;> fin_cases q <;> norm_num [fig47U₂]
  · funext i
    fin_cases i <;>
      norm_num [fig47, payoff_payoffTable, Fin.sum_univ_three, fig47Structure, fig47U₁, fig47U₂]

/-- **Example 46.3** (O&R, p. 47), (iii). The correlated equilibrium payoff profile `(5, 5)` is
outside the convex hull of the Nash equilibrium payoff profiles `(2, 7)`, `(7, 2)`,
`(14/3, 14/3)`: on the hull `v₁ + v₂ ≤ 28/3 < 10`. -/
theorem example_46_3_outside :
    IsCEPayoffProfile fig47 ![5, 5] ∧
      ![5, 5] ∉ convexHull ℝ
        {v : Fin 2 → ℝ | ∃ α, IsMixedNE fig47 α ∧ (fun i => expectedPayoff fig47 α i) = v} := by
  refine ⟨example_46_3_ce.2 ▸ isCEPayoffProfile_of_isCE example_46_3_ce.1, fun h => ?_⟩
  rw [example_46_3_nash] at h
  have hlin : IsLinearMap ℝ fun v : Fin 2 → ℝ => v 0 + v 1 :=
    ⟨fun x y => by simp only [Pi.add_apply]; ring, fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  have hsub := convexHull_min (𝕜 := ℝ) (s := ({![2, 7], ![7, 2], ![14 / 3, 14 / 3]} :
      Set (Fin 2 → ℝ))) (t := {v | v 0 + v 1 ≤ 28 / 3}) (fun v hv => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num) (convex_halfSpace_le hlin _)
  have := hsub h
  norm_num at this

/-! ### Different priors (p. 48) -/

/-- The priors of the different-priors story (O&R, p. 48): the state is the winner of the
contest (`0`: team T1, `1`: team T2); player 1 is sure that T1 wins, player 2 that T2 wins. -/
noncomputable def teamPrior : Fin 2 → PMF (Fin 2) := fun i => PMF.pure i

/-- The Bayesian game of the different-priors story: the players of BoS observe the winner of
the contest before acting, so an action is a plan `Fin 2 → Fin 2` (the action as a function of
the winner); types are trivial and the priors are `teamPrior`. -/
noncomputable def teamBayes : BayesianGame (Fin 2) (Fin 2) (fun _ => Fin 2 → Fin 2)
    (fun _ => Unit) :=
  BayesianGame.ofExpectedPayoff (fun _ _ => ()) teamPrior (fun i _ => by
    fin_cases i <;> simp [teamPrior])
    (fun i x => bosPayoff.payoff i fun j => x.1 j x.2)

/-- The plan profile "play Bach if T1 wins and Stravinsky if T2 wins" (for both players). -/
def teamPlan : (k : Σ _ : Fin 2, Unit) → Fin 2 → Fin 2 := fun _ ω => ω

/-- **Claim** (O&R, §3.3, p. 48). If player 1 is sure that team T1 will win and player 2 is sure
that team T2 will win, then in BoS there is an equilibrium in which the outcome is
`(Bach, Bach)` if T1 wins and `(Stravinsky, Stravinsky)` if T2 wins, giving each player an
expected payoff of `2` under his own belief: `teamPlan` is a Nash equilibrium of the Bayesian
game `teamBayes` (Definition 26.1, individual priors), and each player's expected payoff under
his prior is `2`. -/
theorem claim_3_3_f :
    teamBayes.IsNashEquilibrium teamPlan ∧
      ∀ i : Fin 2, ∑ ω, (teamPrior i ω).toReal * bosPayoff.payoff i (fun _ => teamPlan ⟨i, ()⟩ ω)
        = 2 := by
  refine ⟨?_, fun i => ?_⟩
  · rw [teamBayes, BayesianGame.isNashEquilibrium_ofExpectedPayoff_iff]
    intro i t x
    obtain ⟨p, hp⟩ : ∃ p, x 0 = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, x 1 = q := ⟨_, rfl⟩
    fin_cases i <;> fin_cases p <;> fin_cases q <;>
      norm_num [Fin.sum_univ_two, teamPrior, teamPlan, bosPayoff, payoffTable, bosU₁, bosU₂,
        update_apply, hp, hq]
  · fin_cases i <;>
      simp [Fin.sum_univ_two, teamPrior, PMF.pure_apply, teamPlan, bosPayoff, payoffTable,
        bosU₁, bosU₂]

/-- **Claim** (O&R, §3.3, p. 48), the comparison: with a common prior, `(2, 2)` is not a
correlated equilibrium payoff profile of BoS (in every outcome the payoffs sum to at most `3`),
so the different priors give an additional equilibrium payoff profile. -/
theorem claim_3_3_f_not_common : ¬IsCEPayoffProfile bosPayoff ![2, 2] := by
  rintro ⟨Ω, _, S, -, hv⟩
  have h0 := hv 0
  have h1 := hv 1
  rw [bosPayoff] at h0 h1
  have hsum : S.payoff (payoffTable bosU₁ bosU₂) 0 + S.payoff (payoffTable bosU₁ bosU₂) 1 ≤ 3
      := by
    rw [(payoff_payoffTable bosU₁ bosU₂ S).1, (payoff_payoffTable bosU₁ bosU₂ S).2,
      ← Finset.sum_add_distrib]
    calc ∑ ω, (S.prob.1 ω * bosU₁ (S.strategy 0 ω) (S.strategy 1 ω) +
          S.prob.1 ω * bosU₂ (S.strategy 0 ω) (S.strategy 1 ω))
        ≤ ∑ ω, S.prob.1 ω * 3 := Finset.sum_le_sum fun ω _ => by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (S.prob.2.1 ω)
          generalize S.strategy 0 ω = p
          generalize S.strategy 1 ω = q
          fin_cases p <;> fin_cases q <;> norm_num [bosU₁, bosU₂]
      _ = 3 := by rw [← Finset.sum_mul, S.prob.2.2, one_mul]
  rw [h0, h1] at hsum
  norm_num at hsum

/-- **Claim** (O&R, §3.3, p. 48), the special case without individual information of the
parenthetical remark (the general statement is the agreement result of §5.3): if the players
share a common prior `p` and have no information of their own, their beliefs about the winner
coincide, so it cannot be that player 1 is sure that T1 wins while player 2 is sure that T2
wins. -/
theorem claim_3_3_g_trivial (p : PMF (Fin 2)) : ¬(p 0 = 1 ∧ p 1 = 1) := by
  rintro ⟨h0, h1⟩
  have h := p.tsum_coe
  rw [tsum_fintype, Fin.sum_univ_two, h0, h1] at h
  norm_num at h

/-! ### The agreement result behind the remark of p. 48 -/

/-- **Claim** (O&R, §3.3, p. 48), tool (the notion of §5.1, p. 68): an information function
`P : Ω → Finset Ω` is partitional if `ω ∈ P ω` for every `ω` and `ω' ∈ P ω` implies
`P ω' = P ω`. -/
def IsPartitionalInfo {Ω : Type*} (P : Ω → Finset Ω) : Prop :=
  (∀ ω, ω ∈ P ω) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω

/-- **Claim** (O&R, §3.3, p. 48), instance: full information `P ω = {ω}` is partitional. -/
theorem isPartitionalInfo_singleton (Ω : Type*) :
    IsPartitionalInfo fun ω : Ω => ({ω} : Finset Ω) := by
  refine ⟨fun ω => Finset.mem_singleton_self ω, fun ω ω' h => ?_⟩
  rw [Finset.mem_singleton.mp h]

/-- **Claim** (O&R, §3.3, p. 48), tool (the knowledge function of §5.1, p. 69):
`K(E) = {ω : P(ω) ⊆ E}`. -/
def knowsEvent {Ω : Type*} (P : Ω → Finset Ω) (E : Set Ω) : Set Ω :=
  {ω | ∀ ω' ∈ P ω, ω' ∈ E}

/-- **Claim** (O&R, §3.3, p. 48), tool: `K_{i₁}(K_{i₂}(⋯ K_{i_k}(E) ⋯))` for the list
`[i₁, …, i_k]` of individuals. -/
def iteratedKnows {Ω ι : Type*} (P : ι → Ω → Finset Ω) (l : List ι) (E : Set Ω) : Set Ω :=
  l.foldr (fun i S => knowsEvent (P i) S) E

/-- **Claim** (O&R, §3.3, p. 48), tool (Definition 73.1, p. 73): the event `E` is common
knowledge in the state `ω` if `ω` is a member of every set `K_{i₁}(K_{i₂}(⋯ K_{i_k}(E) ⋯))`
with `k ≥ 1`. -/
def IsCommonKnowledgeAt {Ω ι : Type*} (P : ι → Ω → Finset Ω) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ l : List ι, l ≠ [] → ω ∈ iteratedKnows P l E

/-- **Claim** (O&R, §3.3, p. 48), tool: the conditional probability `ρ(E | C) = ρ(E ∩ C)/ρ(C)`
for a (not necessarily normalised) nonnegative weight `ρ` on a finite state space (it is `0`
when `ρ(C) = 0`, by Lean's convention `x / 0 = 0`). -/
noncomputable def condProbFin {Ω : Type*} [DecidableEq Ω] (ρ : Ω → ℝ) (E C : Finset Ω) : ℝ :=
  (∑ ω ∈ C, if ω ∈ E then ρ ω else 0) / ∑ ω ∈ C, ρ ω

/-- **Claim** (O&R, §3.3, p. 48), tool (the law of iterated expectations): on an event `F` that
is a union of cells of a partitional information function `P`, averaging the conditional
probabilities `ρ(E | P(ω))` with the weights `ρ(ω)` gives `ρ(E ∩ F)`. -/
theorem condProbFin_tower {Ω : Type*} [DecidableEq Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (P : Ω → Finset Ω) (hP : IsPartitionalInfo P) (E F : Finset Ω)
    (hF : ∀ ω ∈ F, P ω ⊆ F) :
    ∑ ω ∈ F, ρ ω * condProbFin ρ E (P ω) = ∑ ω ∈ F, if ω ∈ E then ρ ω else 0 := by
  have hexp : ∀ ω, ρ ω * condProbFin ρ E (P ω) =
      ∑ ω' ∈ P ω, (if ω' ∈ E then ρ ω * ρ ω' / ∑ x ∈ P ω, ρ x else 0) := by
    intro ω
    unfold condProbFin
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun ω _ => hexp ω]
  rw [Finset.sum_comm' (t' := F) (s' := fun ω' => P ω') (fun x y => ⟨fun ⟨hx, hy⟩ =>
    ⟨(hP.2 x y hy).symm ▸ hP.1 x, hF x hx hy⟩, fun ⟨hx, hy⟩ =>
    ⟨hF y hy hx, (hP.2 y x hx).symm ▸ hP.1 y⟩⟩)]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  calc ∑ x ∈ P ω', (if ω' ∈ E then ρ x * ρ ω' / ∑ z ∈ P x, ρ z else 0)
      = ∑ x ∈ P ω', (if ω' ∈ E then ρ x * ρ ω' / ∑ z ∈ P ω', ρ z else 0) :=
        Finset.sum_congr rfl fun x hx => by rw [hP.2 ω' x hx]
    _ = if ω' ∈ E then ρ ω' else 0 := by
        split_ifs with hE
        · rw [← Finset.sum_div, ← Finset.sum_mul]
          by_cases hs : ∑ z ∈ P ω', ρ z = 0
          · have h0 : ρ ω' = 0 := le_antisymm
              (hs ▸ Finset.single_le_sum (fun z _ => hρ z) (hP.1 ω')) (hρ ω')
            rw [hs, h0, mul_zero, zero_div]
          · exact mul_div_cancel_left₀ _ hs
        · simp

/-- **Claim** (O&R, §3.3, p. 48), general form (Proposition 75.1 of §5.3, for any set of
individuals): on a finite set of states with a common prior `ρ ≥ 0` and partitional information
functions `Pᵢ`, if it is common knowledge in some state `ω₀` that every individual `i` assigns
probability `ηᵢ` to the event `E` (that is, `ρ(E | Pᵢ(ω)) = ηᵢ`), then all the `ηᵢ` are
equal. The prior need not be normalised or have full support. -/
theorem claim_3_3_g_agreement {Ω ι : Type*} [Finite Ω] [DecidableEq Ω] (ρ : Ω → ℝ)
    (hρ : ∀ ω, 0 ≤ ρ ω) (P : ι → Ω → Finset Ω) (hP : ∀ i, IsPartitionalInfo (P i))
    (E : Finset Ω) (η : ι → ℝ) (ω₀ : Ω)
    (hck : IsCommonKnowledgeAt P {ω | ∀ i, condProbFin ρ E (P i ω) = η i} ω₀) (i j : ι) :
    η i = η j := by
  classical
  cases nonempty_fintype Ω
  set A : Set Ω := {ω | ∀ i, condProbFin ρ E (P i ω) = η i} with hA
  let F : Finset Ω := Finset.univ.filter fun ω => IsCommonKnowledgeAt P A ω
  have hmemF : ∀ ω, ω ∈ F ↔ IsCommonKnowledgeAt P A ω := fun ω => by simp [F]
  have hclosed : ∀ k, ∀ ω ∈ F, P k ω ⊆ F := by
    intro k ω hω ω' hω'
    rw [hmemF] at hω ⊢
    intro l hl
    exact hω (k :: l) (List.cons_ne_nil k l) ω' hω'
  have hFA : ∀ ω ∈ F, ω ∈ A := by
    intro ω hω
    rw [hmemF] at hω
    exact hω [i] (List.cons_ne_nil i []) ω ((hP i).1 ω)
  have h0 : ω₀ ∈ F := (hmemF ω₀).mpr hck
  have hkey : ∀ k, η k * ∑ ω ∈ F, ρ ω = ∑ ω ∈ F, if ω ∈ E then ρ ω else 0 := by
    intro k
    rw [← condProbFin_tower ρ hρ (P k) (hP k) E F (hclosed k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hFA ω hω k, mul_comm]
  by_cases hs : ∑ ω ∈ F, ρ ω = 0
  · have hcell : ∀ k, η k = 0 := by
      intro k
      have hle : ∑ ω ∈ P k ω₀, ρ ω ≤ 0 := hs ▸ Finset.sum_le_sum_of_subset_of_nonneg
        (hclosed k ω₀ h0) fun ω _ _ => hρ ω
      have hz : ∑ ω ∈ P k ω₀, ρ ω = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun ω _ => hρ ω)
      rw [← hFA ω₀ h0 k, condProbFin, hz, div_zero]
    rw [hcell i, hcell j]
  · exact mul_right_cancel₀ hs ((hkey i).trans (hkey j).symm)

/-- **Claim** (O&R, §3.3, p. 48): with a common prior and partitional information it cannot be
common knowledge between two players that player 1 is sure that team T1 wins (he assigns
probability 1 to the event `E`) while player 2 is sure that team T2 wins (she assigns
probability 0 to `E`). -/
theorem claim_3_3_g {Ω : Type*} [Finite Ω] [DecidableEq Ω] (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω)
    (P : Fin 2 → Ω → Finset Ω) (hP : ∀ i, IsPartitionalInfo (P i)) (E : Finset Ω) (ω₀ : Ω) :
    ¬IsCommonKnowledgeAt P
      {ω | condProbFin ρ E (P 0 ω) = 1 ∧ condProbFin ρ E (P 1 ω) = 0} ω₀ := by
  intro hck
  have hset : {ω | condProbFin ρ E (P 0 ω) = 1 ∧ condProbFin ρ E (P 1 ω) = 0} =
      {ω | ∀ i, condProbFin ρ E (P i ω) = (![1, 0] : Fin 2 → ℝ) i} := by
    ext ω
    simp [Fin.forall_fin_two]
  rw [hset] at hck
  have h := claim_3_3_g_agreement ρ hρ P hP E ![1, 0] ω₀ hck 0 1
  norm_num at h

/-- **Claim** (O&R, §3.3, p. 48), non-vacuity of the common knowledge hypothesis: the sure
event is common knowledge in every state, for any information functions. -/
theorem isCommonKnowledgeAt_univ {Ω ι : Type*} (P : ι → Ω → Finset Ω) (ω : Ω) :
    IsCommonKnowledgeAt P Set.univ ω := by
  intro l _
  have h : ∀ l : List ι, iteratedKnows P l Set.univ = Set.univ := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [iteratedKnows, List.foldr_cons] at ih ⊢
      rw [ih]
      exact Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _
  rw [h l]
  exact Set.mem_univ ω

/-- **Claim** (O&R, §3.3, p. 48), a nondegenerate instance of the agreement result: with the
uniform prior on two states, full information for player 1 and none for player 2, the event
"player 1 assigns probability `1/2` to `{0}`" is not common knowledge anywhere, although player 2
assigns probability `1/2` to `{0}` in every state. -/
theorem claim_3_3_g_instance (ω₀ : Fin 2) :
    ¬IsCommonKnowledgeAt ![fun ω : Fin 2 => ({ω} : Finset (Fin 2)), fun _ => Finset.univ]
      {ω | ∀ i, condProbFin (fun _ => (1 : ℝ)) {0}
        ((![fun ω : Fin 2 => ({ω} : Finset (Fin 2)), fun _ => Finset.univ] : Fin 2 → _) i ω) =
          (1 / 2 : ℝ)} ω₀ := by
  intro hck
  have h := hck [0] (List.cons_ne_nil 0 []) ω₀ (by simp)
  simp only [Fin.forall_fin_two] at h
  fin_cases ω₀ <;> simp [condProbFin] at h

/-! ### Exercise 48.1 (Figure 48.1) -/

/-- The action sets of Figure 48.1: rows `T, B` (`0, 1`) for player 1, columns `L, R` (`0, 1`)
for player 2, tables `A, B, C` (`0, 1, 2`) for player 3. -/
abbrev fig48Act : Fin 3 → Type := fun i => Fin (![2, 2, 3] i)

/-- A family indexed by the three players, from its three members. -/
def tuple3 {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) : (i : Fin 3) → β i :=
  Fin.cons x (Fin.cons y (Fin.cons z finZeroElim))

@[simp] theorem tuple3_zero {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) :
    tuple3 x y z 0 = x := rfl

@[simp] theorem tuple3_one {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) :
    tuple3 x y z 1 = y := rfl

@[simp] theorem tuple3_two {β : Fin 3 → Sort*} (x : β 0) (y : β 1) (z : β 2) :
    tuple3 x y z 2 = z := rfl

/-- Every three-player family is a `tuple3`. -/
theorem tuple3_eta {β : Fin 3 → Sort*} (a : (i : Fin 3) → β i) :
    tuple3 (a 0) (a 1) (a 2) = a := by
  funext i
  fin_cases i <;> rfl

/-- The payoffs of Figure 48.1: `fig48Payoff i x y z` is player `i`'s payoff when player 1
chooses row `x`, player 2 column `y` and player 3 table `z`. -/
def fig48Payoff : Fin 3 → Fin 2 → Fin 2 → Fin 3 → ℝ :=
  ![![![![0, 2, 0], ![0, 0, 0]], ![![1, 0, 0], ![0, 2, 0]]],
    ![![![0, 2, 0], ![0, 0, 0]], ![![0, 0, 1], ![0, 2, 0]]],
    ![![![3, 2, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 2, 3]]]]

/-- The three-player game of Figure 48.1 (O&R, p. 48). -/
def fig48 : NormalForm (Fin 3) fig48Act where
  payoff i a := fig48Payoff i (a 0) (a 1) (a 2)

@[simp] theorem fig48_payoff (i : Fin 3) (x y : Fin 2) (z : Fin 3) :
    fig48.payoff i (tuple3 (β := fig48Act) x y z) = fig48Payoff i x y z := rfl

/-- Pure Nash equilibria of the game of Figure 48.1: no player gains by changing his own
component. -/
theorem fig48_isNE_iff (a : Profile fig48Act) :
    (StrategicGame.ofPayoff fig48).IsNashEquilibrium a ↔
      (∀ x' : Fin 2, fig48Payoff 0 x' (a 1) (a 2) ≤ fig48Payoff 0 (a 0) (a 1) (a 2)) ∧
        (∀ y' : Fin 2, fig48Payoff 1 (a 0) y' (a 2) ≤ fig48Payoff 1 (a 0) (a 1) (a 2)) ∧
        ∀ z' : Fin 3, fig48Payoff 2 (a 0) (a 1) z' ≤ fig48Payoff 2 (a 0) (a 1) (a 2) := by
  rw [StrategicGame.isNashEquilibrium_ofPayoff_iff]
  constructor
  · intro h
    exact ⟨fun x' => h 0 x', fun y' => h 1 y', fun z' => h 2 z'⟩
  · rintro ⟨h0, h1, h2⟩ i t
    fin_cases i
    · exact h0 t
    · exact h1 t
    · exact h2 t

/-- Pure Nash equilibria of the game of Figure 48.1 at the profile `(x, y, z)`. -/
theorem fig48_isNE_tuple3_iff (x y : Fin 2) (z : Fin 3) :
    (StrategicGame.ofPayoff fig48).IsNashEquilibrium (tuple3 (β := fig48Act) x y z) ↔
      (∀ x', fig48Payoff 0 x' y z ≤ fig48Payoff 0 x y z) ∧
        (∀ y', fig48Payoff 1 x y' z ≤ fig48Payoff 1 x y z) ∧
        ∀ z', fig48Payoff 2 x y z' ≤ fig48Payoff 2 x y z :=
  fig48_isNE_iff _

/-- **Exercise 48.1** (O&R, p. 48), (a). The pure strategy Nash equilibrium payoff profiles of
the game of Figure 48.1 are `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 0)` (attained at `(B, L, A)`,
`(B, L, C)`, and `(T, R, A)`, `(T, R, C)`). -/
theorem exercise_48_1_a :
    {v : Fin 3 → ℝ | ∃ a, (StrategicGame.ofPayoff fig48).IsNashEquilibrium a ∧
      (fun i => fig48.payoff i a) = v} = {![1, 0, 0], ![0, 1, 0], ![0, 0, 0]} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h0, h1, h2⟩ := (fig48_isNE_iff a).mp ha
    change (fun i => fig48Payoff i (a 0) (a 1) (a 2)) = _ ∨ (fun i => fig48Payoff i (a 0) (a 1)
      (a 2)) = _ ∨ (fun i => fig48Payoff i (a 0) (a 1) (a 2)) = _
    obtain ⟨x, hx⟩ : ∃ x : Fin 2, a 0 = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin 2, a 1 = y := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Fin 3, a 2 = z := ⟨_, rfl⟩
    rw [hx, hy, hz] at h0 h1 h2 ⊢
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact absurd (h0 1) (by norm_num [fig48Payoff])
    · exact absurd (h2 0) (by norm_num [fig48Payoff])
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · left; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; left; funext i; fin_cases i <;> simp [fig48Payoff]
    · right; right; funext i; fin_cases i <;> simp [fig48Payoff]
    · exact absurd (h2 2) (by norm_num [fig48Payoff])
    · exact absurd (h1 0) (by norm_num [fig48Payoff])
  · rintro (rfl | rfl | rfl)
    · refine ⟨tuple3 (β := fig48Act) (1 : Fin 2) (0 : Fin 2) (0 : Fin 3),
        (fig48_isNE_tuple3_iff _ _ _).mpr ?_, ?_⟩
      · refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> simp [fig48Payoff]
      · change (fun i => fig48Payoff i 1 0 0) = _
        funext i
        fin_cases i <;> simp [fig48Payoff]
    · refine ⟨tuple3 (β := fig48Act) (1 : Fin 2) (0 : Fin 2) (2 : Fin 3),
        (fig48_isNE_tuple3_iff _ _ _).mpr ?_, ?_⟩
      · refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> simp [fig48Payoff]
      · change (fun i => fig48Payoff i 1 0 2) = _
        funext i
        fin_cases i <;> simp [fig48Payoff]
    · refine ⟨tuple3 (β := fig48Act) (0 : Fin 2) (1 : Fin 2) (0 : Fin 3),
        (fig48_isNE_tuple3_iff _ _ _).mpr ?_, ?_⟩
      · refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> fin_cases x <;> simp [fig48Payoff]
      · change (fun i => fig48Payoff i 0 1 0) = _
        funext i
        fin_cases i <;> simp [fig48Payoff]

/-- The strategies of Exercise 48.1 (b): with two equally likely states, players 1 and 2 play
`(T, L)` in state `0` and `(B, R)` in state `1`, and player 3 always chooses table `B`. -/
def fig48Strategy : (i : Fin 3) → Fin 2 → fig48Act i :=
  tuple3 (β := fun i => Fin 2 → fig48Act i) (fun ω => ω) (fun ω => ω) fun _ => (1 : Fin 3)

/-- The correlated structure of Exercise 48.1 (b), given player 3's partition `P₃`: the states
`0, 1` are equally likely, players 1 and 2 are fully informed, and the strategies are
`fig48Strategy`. -/
noncomputable def fig48Structure (P₃ : Set (Set (Fin 2))) (hP₃ : IsPartitionOf P₃) :
    CorrelatedStructure (Fin 3) (Fin 2) fig48Act where
  prob := mix2 (1 / 2) (by norm_num) (by norm_num)
  info := tuple3 (β := fun _ => Set (Set (Fin 2))) (Set.range fun ω => {ω})
    (Set.range fun ω => {ω}) P₃
  isPartition i := by
    fin_cases i
    · exact isPartitionOf_range_singleton _
    · exact isPartitionOf_range_singleton _
    · exact hP₃
  strategy := fig48Strategy
  measurable i := by
    fin_cases i
    · exact isInfoMeasurable_range_singleton _
    · exact isInfoMeasurable_range_singleton _
    · intro _ _ _ _ _ _
      rfl

/-- **Exercise 48.1** (O&R, p. 48), (b). There is a correlated equilibrium of the game of
Figure 48.1 in which player 3 chooses `B` and players 1 and 2 play `(T, L)` and `(B, R)` with
equal probabilities: two equally likely states, players 1 and 2 fully informed, player 3
uninformed. Its payoff profile is `(2, 2, 2)`. -/
theorem exercise_48_1_b :
    (fig48Structure {Set.univ} (isPartitionOf_univ _)).IsCE fig48 ∧
      (fig48Structure {Set.univ} (isPartitionOf_univ _)).payoff fig48 = ![2, 2, 2] := by
  refine ⟨?_, ?_⟩
  · intro i τ hτ
    fin_cases i
    · change ∑ ω, _ * fig48Payoff 0 (τ ω) ω 1 ≤ ∑ ω, _ * fig48Payoff 0 ω ω 1
      simp only [Fin.sum_univ_two, fig48Structure, mix2]
      obtain ⟨p, hp⟩ : ∃ p : Fin 2, τ 0 = p := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : Fin 2, τ 1 = q := ⟨_, rfl⟩
      rw [hp, hq]
      fin_cases p <;> fin_cases q <;> norm_num [fig48Payoff]
    · change ∑ ω, _ * fig48Payoff 1 ω (τ ω) 1 ≤ ∑ ω, _ * fig48Payoff 1 ω ω 1
      simp only [Fin.sum_univ_two, fig48Structure, mix2]
      obtain ⟨p, hp⟩ : ∃ p : Fin 2, τ 0 = p := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : Fin 2, τ 1 = q := ⟨_, rfl⟩
      rw [hp, hq]
      fin_cases p <;> fin_cases q <;> norm_num [fig48Payoff]
    · have hc : τ 1 = τ 0 := (isInfoMeasurable_univ_iff τ).mp hτ 1 0
      change ∑ ω, _ * fig48Payoff 2 ω ω (τ ω) ≤ ∑ ω, _ * fig48Payoff 2 ω ω 1
      simp only [Fin.sum_univ_two, fig48Structure, mix2]
      rw [hc]
      obtain ⟨p, hp⟩ : ∃ p : Fin 3, τ 0 = p := ⟨_, rfl⟩
      rw [hp]
      fin_cases p <;> norm_num [fig48Payoff]
  · funext i
    change ∑ ω, (mix2 (1 / 2) (by norm_num) (by norm_num)).1 ω * fig48Payoff i ω ω 1 = _
    simp only [Fin.sum_univ_two, mix2]
    fin_cases i <;> norm_num [fig48Payoff]

/-- **Exercise 48.1** (O&R, p. 48), (c), formal content. Player 3 prefers not to have the
information that players 1 and 2 use to coordinate: if player 3 is also told the state
(partition `{{0}, {1}}`), the strategies of (b) are no longer a correlated equilibrium (choosing
`A` in state `0` and `C` in state `1` gives her `3 > 2`), whereas without the information she
gets `2`, more than her payoff `0` in every pure strategy Nash equilibrium. -/
theorem exercise_48_1_c :
    ¬(fig48Structure (Set.range fun ω => {ω}) (isPartitionOf_range_singleton _)).IsCE fig48 ∧
      (fig48Structure {Set.univ} (isPartitionOf_univ _)).payoff fig48 2 = 2 ∧
      ∀ a, (StrategicGame.ofPayoff fig48).IsNashEquilibrium a → fig48.payoff 2 a = 0 := by
  refine ⟨fun h => ?_, by rw [exercise_48_1_b.2]; rfl, fun a ha => ?_⟩
  · have := h 2 (fun ω => if ω = 0 then (0 : Fin 3) else (2 : Fin 3))
      (isInfoMeasurable_range_singleton _)
    change ∑ ω, _ * fig48Payoff 2 ω ω (if ω = 0 then (0 : Fin 3) else (2 : Fin 3)) ≤
      ∑ ω, _ * fig48Payoff 2 ω ω 1 at this
    simp only [Fin.sum_univ_two, fig48Structure, mix2] at this
    norm_num [fig48Payoff] at this
  · have hv : (fun i => fig48.payoff i a) ∈
        {v : Fin 3 → ℝ | ∃ a, (StrategicGame.ofPayoff fig48).IsNashEquilibrium a ∧
          (fun i => fig48.payoff i a) = v} := ⟨a, ha, rfl⟩
    rw [exercise_48_1_a] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h | h <;> simpa using congrFun h 2

end OR.MixedCorrelatedEvolutionary
