/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORRationalizability.CorrelatedVsIndependent
import ORRationalizability.IteratedStrict
import ORMixedCorrelatedEvolutionary.GuessAverage
import ORStrategicGames.Examples
import MWGSimultaneousMoveGames.Examples8CD

/-!
# Finite examples of rationalizability

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 4, §4.1 (pp. 56-58) and §4.2.2
(p. 62).

* **Lemma 56.2** (`lemma_56_2`, `lemma_56_2_marginal`): every action used with positive
  probability in a correlated equilibrium (O&R 02's `CorrelatedStructure`, `IsCE`) of a finite
  game is rationalizable. The general form `isRationalizable_of_isObedient`: in a distribution
  over outcomes satisfying the obedience constraints (`IsObedient`), every action played with
  positive probability is a best response to the conditional distribution of the others' actions,
  which is supported on the actions played with positive probability.
* **Claim 4.1 (k)** (`claim_4_1_k`): actions in the support of a mixed strategy Nash equilibrium
  are rationalizable (through Proposition 45.3 and Lemma 56.2).
* **Claims 4.1 (l), (m)**: in the Prisoner's Dilemma only Confess is rationalizable
  (`claim_4_1_l`); in BoS, the coordination game, Hawk-Dove and Matching Pennies every action is
  rationalizable (`claim_4_1_m`).
* **Exercise 56.3** (`exercise_56_3`): in the game of Figure 57.1 (MWG's `bernheim`, the same
  table) the rationalizable actions are `a₁, a₂, a₃` and `b₁, b₂, b₃`; obtained from the
  elimination chain `b₄`, then `a₄` (`exr563Chain`) and Proposition 61.2; the answer agrees with
  MWG's rationalizability (`exercise_56_3_iff_mwg`).
* **Exercise 56.5** (`exercise_56_5`): in Guess the average (O&R 02's `gtaGame`) with `n ≥ 2`
  players the unique rationalizable action of each player is announcing `1`. With one player
  every action is rationalizable (`exercise_56_5_one_player`), so the exercise as printed for
  all `n` is false (`exercise_56_5_printed_false`).
* **Figure 58.1**: claims 4.1 (q), (r), (s) and 4.2 (i), (j), from the facts proved in
  `CorrelatedVsIndependent.lean`; for claim 4.2 (j) nothing is eliminated in Figure 58.1, so every
  action survives iterated elimination of strictly dominated actions (`fig58_isIESDATerminal_univ`).

Departures: Exercise 56.5 needs `n ≥ 2` (and `K ≥ 1`); claim 4.1 (m) is proved with degenerate
beliefs (`Zⱼ = Aⱼ`) rather than through mixed equilibria.
-/

namespace OR.Rationalizability

open OR.StrategicGames MWG.NoncooperativeGames Function

variable {ι : Type*} {A : ι → Type*}

/-! ### Tools -/

/-- A family `(Zⱼ)` satisfies Definition 55.1 if every `xⱼ ∈ Zⱼ` is a best response to a
degenerate belief on a profile `a₋ⱼ` with every entry `aₖ ∈ Zₖ`. -/
theorem isRationalizingFamily_of_pure [DecidableEq ι] {N : NormalForm ι A}
    {Z : (j : ι) → Set (A j)}
    (h : ∀ j, ∀ x ∈ Z j, ∃ a : Profile A, (∀ k, k ≠ j → a k ∈ Z k) ∧
      ∀ y, N.payoff j (update a j y) ≤ N.payoff j (update a j x)) :
    IsRationalizingFamily N Z := by
  intro j x hx
  obtain ⟨a, haZ, hbr⟩ := h j x hx
  refine ⟨PMF.pure (others a j), fun b hb k => ?_, fun y => ?_⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hb
    subst hb
    exact haZ k.1 k.2
  · rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
    exact hbr y

/-- In a finite game a family satisfying Definition 55.1 is terminal for iterated elimination
of strictly dominated actions: nothing in it is strictly dominated in the game restricted to it
(Lemma 60.1 in the subgame). -/
theorem isIESDATerminal_of_isRationalizingFamily [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {N : NormalForm ι A} {Z : (j : ι) → Set (A j)} (hZ : IsRationalizingFamily N Z) :
    IsIESDATerminal N Z := fun j x hx =>
  let ⟨μ, hμ, hbr⟩ := hZ j x hx
  (lemma_60_1_in N Z j hx).mp ⟨μ, hμ, fun y _ => hbr y⟩

/-- Summing over the profiles with `aᵢ = xᵢ` is summing over `a₋ᵢ`. -/
theorem sum_filter_eq_sum_combine [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] (i : ι) (x : A i) (g : Profile A → ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = x), g a =
      ∑ b : OthersProfile A i, g (combine b x) := by
  rw [Finset.sum_filter, sum_profile_eq_sum_combine i]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [combine_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Lemma 56.2 and claim 4.1 (k) (p. 56) -/

/-- **Lemma 56.2** (O&R, p. 56), for a distribution over outcomes: if the probability vector `μ`
on `A` satisfies the obedience constraints (O&R 02's `IsObedient`, the canonical form of a
correlated equilibrium) then every action `aᵢ` of an outcome `a` with `μ(a) > 0` is
rationalizable. With `Zⱼ` the set of actions `xⱼ` with `μ(aⱼ = xⱼ) > 0`, each `xⱼ ∈ Zⱼ` is a
best response to the conditional distribution of `a₋ⱼ` given `aⱼ = xⱼ`, whose support lies in
`Z₋ⱼ`. -/
theorem isRationalizable_of_isObedient [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    [∀ j, DecidableEq (A j)] {N : NormalForm ι A}
    {μ : OR.MixedCorrelatedEvolutionary.MixedStrategy (Profile A)}
    (hμ : OR.MixedCorrelatedEvolutionary.IsObedient N μ) {a : Profile A} (ha : 0 < μ.1 a)
    (i : ι) : IsRationalizable N i (a i) := by
  refine ⟨fun j => {x | ∃ a' : Profile A, 0 < μ.1 a' ∧ a' j = x}, fun j x hx => ?_,
    ⟨a, ha, rfl⟩⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := hx
  have hnn : ∀ b : OthersProfile A j, 0 ≤ μ.1 (combine b x) := fun b => μ.2.1 _
  have hmpos : 0 < ∑ b : OthersProfile A j, μ.1 (combine b x) := by
    have h := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ (others a₀ j))
    have e : combine (others a₀ j) x = a₀ := by rw [← hx₀, combine_others_self]
    rw [e] at h
    exact ha₀.trans_le h
  set m : ℝ := ∑ b : OthersProfile A j, μ.1 (combine b x) with hm
  have hsum : ∑ b : OthersProfile A j, ENNReal.ofReal (μ.1 (combine b x) / m) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => div_nonneg (hnn b) hmpos.le,
      ← Finset.sum_div, ← hm, div_self hmpos.ne', ENNReal.ofReal_one]
  set ν : Belief A j := PMF.ofFintype (fun b => ENNReal.ofReal (μ.1 (combine b x) / m)) hsum
    with hνdef
  have hν : ∀ b, (ν b).toReal = μ.1 (combine b x) / m := fun b => by
    rw [hνdef, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hnn b) hmpos.le)]
  have hval : ∀ y, beliefValue N j ν y =
      (∑ b : OthersProfile A j, μ.1 (combine b x) * N.payoff j (combine b y)) / m := fun y => by
    rw [beliefValue_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [hν]; ring
  refine ⟨ν, fun b hb k => ?_, fun y => ?_⟩
  · have h0 : (ν b).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr
      ⟨(PMF.mem_support_iff _ _).mp hb, ν.apply_ne_top b⟩
    rw [hν] at h0
    have hpos : 0 < μ.1 (combine b x) :=
      lt_of_le_of_ne (hnn b) fun h => h0 (by rw [← h, zero_div])
    exact ⟨combine b x, hpos, combine_of_ne _ _ k.2⟩
  · rw [hval, hval]
    refine div_le_div_of_nonneg_right ?_ hmpos.le
    have hob := hμ j x y
    rw [sum_filter_eq_sum_combine, sum_filter_eq_sum_combine] at hob
    simpa only [update_combine] using hob

/-- **Lemma 56.2** (O&R, p. 56). Every action used with positive probability by some player in a
correlated equilibrium of a finite strategic game is rationalizable: if `π(ω) > 0` then
`σᵢ(ω)` is rationalizable. Via Proposition 47.1's obedience constraints
(`obedient_outcomeDist`) and `isRationalizable_of_isObedient`. -/
theorem lemma_56_2 [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : OR.MixedCorrelatedEvolutionary.CorrelatedStructure ι Ω A} (hS : S.IsCE N) (i : ι)
    {ω : Ω} (hω : 0 < S.prob.1 ω) : IsRationalizable N i (S.strategy i ω) := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ j, Fintype (A j) := fun j => Fintype.ofFinite (A j)
  have hpos : 0 < S.outcomeDist.1 (S.outcome ω) := by
    rw [OR.MixedCorrelatedEvolutionary.CorrelatedStructure.outcomeDist_apply]
    exact hω.trans_le (Finset.single_le_sum (fun ω' _ => S.prob.2.1 ω')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  exact isRationalizable_of_isObedient (OR.MixedCorrelatedEvolutionary.obedient_outcomeDist hS)
    hpos i

/-- **Lemma 56.2** (O&R, p. 56), with "used with positive probability" as a positive marginal
probability `π({ω : σᵢ(ω) = xᵢ}) > 0`. -/
theorem lemma_56_2_marginal [Finite ι] [DecidableEq ι] [∀ j, Finite (A j)]
    [∀ j, DecidableEq (A j)] {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : OR.MixedCorrelatedEvolutionary.CorrelatedStructure ι Ω A} (hS : S.IsCE N) (i : ι)
    {x : A i} (hx : 0 < S.marginal i x) : IsRationalizable N i x := by
  obtain ⟨ω, -, hω⟩ : ∃ ω ∈ Finset.univ,
      0 < (if S.strategy i ω = x then S.prob.1 ω else 0) := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd hx (not_lt.mpr (Finset.sum_nonpos fun ω hω => hcon ω hω))
  split_ifs at hω with h
  · rw [← h]
    exact lemma_56_2 hS i hω
  · exact absurd hω (lt_irrefl 0)

/-- **Claim** (O&R, §4.1, p. 56). In a finite game every action used with positive probability in
some mixed strategy Nash equilibrium is rationalizable. The book takes `Zⱼ = supp αⱼ`; here it
follows from Proposition 45.3 (a mixed equilibrium is a correlated equilibrium on `Ω = A`) and
Lemma 56.2. -/
theorem claim_4_1_k [Fintype ι] [DecidableEq ι] [∀ j, Fintype (A j)]
    {N : NormalForm ι A} {α : OR.MixedCorrelatedEvolutionary.MixedProfile A}
    (hα : OR.MixedCorrelatedEvolutionary.IsMixedNE N α) (i : ι) {x : A i}
    (hx : 0 < (α i).1 x) : IsRationalizable N i x := by
  classical
  have hob := (OR.MixedCorrelatedEvolutionary.isCE_canonical_iff N _).mp
    (OR.MixedCorrelatedEvolutionary.proposition_45_3 hα).1
  choose a₀ ha₀ using fun j => OR.MixedCorrelatedEvolutionary.mixedSupport_nonempty (α j).2
  have hpos : 0 < (OR.MixedCorrelatedEvolutionary.productDist α).1 (update a₀ i x) := by
    rw [OR.MixedCorrelatedEvolutionary.productDist_apply]
    refine Finset.prod_pos fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [update_self]
      exact hx
    · rw [update_of_ne hj]
      exact ha₀ j
  simpa using isRationalizable_of_isObedient hob hpos i

/-! ### The games of §2.3: claims 4.1 (l), (m) (p. 56) -/

/-- Player 1's payoff in a two-player payoff table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem payoffTable_payoff_combine_zero {α : Type*} (u₁ u₂ : α → α → ℝ)
    (b : OthersProfile (fun _ : Fin 2 => α) 0) (x : α) :
    (payoffTable u₁ u₂).payoff 0 (combine b x) = u₁ x (b ⟨1, by decide⟩) := by
  change u₁ (combine b x 0) (combine b x 1) = _
  rw [combine_self, combine_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]

/-- Player 2's payoff in a two-player payoff table, in the `(a₋ᵢ, aᵢ)` notation. -/
theorem payoffTable_payoff_combine_one {α : Type*} (u₁ u₂ : α → α → ℝ)
    (b : OthersProfile (fun _ : Fin 2 => α) 1) (y : α) :
    (payoffTable u₁ u₂).payoff 1 (combine b y) = u₂ (b ⟨0, by decide⟩) y := by
  change u₂ (combine b y 0) (combine b y 1) = _
  rw [combine_self, combine_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]

/-- In a two-player payoff table in which every action of each player is a best response to some
action of the other, every action is rationalizable (`Zⱼ = Aⱼ`, degenerate beliefs). -/
theorem rationalizableSet_payoffTable_eq_univ {α : Type*} (u₁ u₂ : α → α → ℝ)
    (h₁ : ∀ x, ∃ y, ∀ x', u₁ x' y ≤ u₁ x y) (h₂ : ∀ y, ∃ x, ∀ y', u₂ x y' ≤ u₂ x y)
    (j : Fin 2) : rationalizableSet (payoffTable u₁ u₂) j = Set.univ := by
  have hZ : IsRationalizingFamily (payoffTable u₁ u₂) fun _ => Set.univ := by
    refine isRationalizingFamily_of_pure (Fin.forall_fin_two.mpr ⟨fun x _ => ?_, fun y _ => ?_⟩)
    · obtain ⟨y, hy⟩ := h₁ x
      refine ⟨prof2 x y, fun _ _ => trivial, fun x' => ?_⟩
      simp only [update_prof2_zero, payoffTable_payoff_zero]
      exact hy x'
    · obtain ⟨x, hx⟩ := h₂ y
      refine ⟨prof2 x y, fun _ _ => trivial, fun y' => ?_⟩
      simp only [update_prof2_one, payoffTable_payoff_one]
      exact hx y'
  exact Set.eq_univ_of_forall fun x => ⟨_, hZ, trivial⟩

/-- **Claim** (O&R, §4.1, p. 56). In the Prisoner's Dilemma (Example 16.2) only the Nash
equilibrium action Confess is rationalizable, for each player: Don't Confess is strictly
dominated by Confess (hence a never-best response, Lemma 60.1), and Confess is a Nash
equilibrium action (claim 4.1 (a)). -/
theorem claim_4_1_l (j : Fin 2) : rationalizableSet prisonersDilemmaPayoff j = {PD.confess} := by
  have hNE : (StrategicGame.ofPayoff prisonersDilemmaPayoff).IsNashEquilibrium
      (prof2 PD.confess PD.confess) := by
    have h := example_16_2
    rw [Set.ext_iff] at h
    exact (h _).mpr rfl
  have hdom : ∀ j : Fin 2, IsStrictlyDominated prisonersDilemmaPayoff j PD.dontConfess := by
    refine Fin.forall_fin_two.mpr ⟨isStrictlyDominated_of_lt PD.confess fun b => ?_,
      isStrictlyDominated_of_lt PD.confess fun b => ?_⟩
    · rw [prisonersDilemmaPayoff, payoffTable_payoff_combine_zero,
        payoffTable_payoff_combine_zero]
      generalize b ⟨1, _⟩ = c
      fin_cases c <;> norm_num [prisonersDilemmaU₁]
    · rw [prisonersDilemmaPayoff, payoffTable_payoff_combine_one,
        payoffTable_payoff_combine_one]
      generalize b ⟨0, _⟩ = c
      fin_cases c <;> norm_num [prisonersDilemmaU₂]
  have hconf : PD.confess ∈ rationalizableSet prisonersDilemmaPayoff j := by
    fin_cases j
    · exact claim_4_1_a _ _ hNE 0
    · exact claim_4_1_a _ _ hNE 1
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.mpr hconf)
  have hx' : x = PD.dontConfess ∨ x = PD.confess := by
    change Fin 2 at x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hx' with rfl | rfl
  · exact absurd hx (claim_4_2_b ((lemma_60_1 _ j _).mpr (hdom j)))
  · rfl

/-- **Claim** (O&R, §4.1, p. 56). In the other games of §2.3, BoS (Example 15.3), the
coordination game (Example 16.1), Hawk-Dove (Example 16.3) and Matching Pennies (Example 17.1),
both actions of each player are rationalizable, so rationalizability puts no restriction on the
outcomes. (The book argues that each action is used in some mixed equilibrium, `claim_4_1_k`;
here each action is a best response to a degenerate belief on an action of the other player.) -/
theorem claim_4_1_m (j : Fin 2) :
    rationalizableSet bosPayoff j = Set.univ ∧ rationalizableSet coordinationPayoff j = Set.univ ∧
      rationalizableSet hawkDovePayoff j = Set.univ ∧
      rationalizableSet matchingPenniesPayoff j = Set.univ := by
  refine ⟨rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => ?_⟩)
      (fun y => ⟨y, fun y' => ?_⟩) j,
    rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => ?_⟩)
      (fun y => ⟨y, fun y' => ?_⟩) j,
    rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨1 - x, fun x' => ?_⟩)
      (fun y => ⟨1 - y, fun y' => ?_⟩) j,
    rationalizableSet_payoffTable_eq_univ _ _ (fun x => ⟨x, fun x' => ?_⟩)
      (fun y => ⟨1 - y, fun y' => ?_⟩) j⟩
  · fin_cases x <;> fin_cases x' <;> norm_num [bosU₁]
  · fin_cases y <;> fin_cases y' <;> norm_num [bosU₂]
  · fin_cases x <;> fin_cases x' <;> norm_num [coordinationU]
  · fin_cases y <;> fin_cases y' <;> norm_num [coordinationU]
  · fin_cases x <;> fin_cases x' <;> norm_num [hawkDoveU₁]
  · fin_cases y <;> fin_cases y' <;> norm_num [hawkDoveU₂]
  · fin_cases x <;> fin_cases x' <;> norm_num [matchingPenniesU₁]
  · fin_cases y <;> fin_cases y' <;> norm_num [matchingPenniesU₂]

/-! ### Exercise 56.3 (Figure 57.1) -/

/-- In a two-player table, the family `(P, Q)` satisfies Definition 55.1 if every row of `P` is a
best response to some column of `Q` and every column of `Q` to some row of `P`. -/
theorem isRationalizingFamily_sets2 {m n : ℕ} (u₁ u₂ : Fin m → Fin n → ℝ) (P : Set (Fin m))
    (Q : Set (Fin n)) (h₁ : ∀ x ∈ P, ∃ y ∈ Q, ∀ x', u₁ x' y ≤ u₁ x y)
    (h₂ : ∀ y ∈ Q, ∃ x ∈ P, ∀ y', u₂ x y' ≤ u₂ x y) :
    IsRationalizingFamily (MWG.SimultaneousMoveGames.bimatrix u₁ u₂) (sets2 P Q) := by
  refine isRationalizingFamily_of_pure (Fin.forall_fin_two.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩)
  · obtain ⟨y, hy, hbr⟩ := h₁ x hx
    refine ⟨MWG.SimultaneousMoveGames.pp x y,
      Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => hy⟩, fun x' => ?_⟩
    exact hbr x'
  · obtain ⟨x, hx, hbr⟩ := h₂ y hy
    refine ⟨MWG.SimultaneousMoveGames.pp x y,
      Fin.forall_fin_two.mpr ⟨fun _ => hx, fun h => absurd rfl h⟩, fun y' => ?_⟩
    exact hbr y'

/-- The family `({a₁, a₂, a₃}, {b₁, b₂, b₃})` of Figure 57.1 satisfies Definition 55.1 with
degenerate beliefs: `a₁` is a best response to `b₃`, `a₂` to `b₂`, `a₃` to `b₁`, and `b₁`,
`b₂`, `b₃` are best responses to `a₁`, `a₂`, `a₃`. -/
theorem exercise_56_3_family :
    IsRationalizingFamily MWG.SimultaneousMoveGames.bernheim (sets2 {0, 1, 2} {0, 1, 2}) := by
  refine isRationalizingFamily_sets2 _ _ _ _ (fun x hx => ?_) (fun y hy => ?_)
  · rcases hx with rfl | rfl | rfl
    · exact ⟨2, by simp, fun x' => by
        fin_cases x' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]⟩
    · exact ⟨1, by simp, fun x' => by
        fin_cases x' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]⟩
    · exact ⟨0, by simp, fun x' => by
        fin_cases x' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]⟩
  · rcases hy with rfl | rfl | rfl
    · exact ⟨0, by simp, fun y' => by
        fin_cases y' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₂]⟩
    · exact ⟨1, by simp, fun y' => by
        fin_cases y' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₂]⟩
    · exact ⟨2, by simp, fun y' => by
        fin_cases y' <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₂]⟩

/-- The elimination in Figure 57.1: `b₄` (strictly dominated by `½b₁ + ½b₃`), then `a₄`
(strictly dominated by `a₂` once `b₄` is gone). -/
def exr563Chain : ℕ → (j : Fin 2) → Set (MWG.SimultaneousMoveGames.S2 4 4 j)
  | 0 => sets2 Set.univ Set.univ
  | 1 => sets2 Set.univ {0, 1, 2}
  | _ => sets2 {0, 1, 2} {0, 1, 2}

/-- The chain of Figure 57.1 satisfies Definition 60.2. -/
theorem isIESDAChain_exr563Chain :
    IsIESDAChain MWG.SimultaneousMoveGames.bernheim 2 exr563Chain where
  start := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  step := by
    intro t ht
    have h4 : ∀ x : Fin 4, x ∉ ({0, 1, 2} : Set (Fin 4)) → x = 3 := by
      intro x hx
      fin_cases x <;> simp_all
    interval_cases t
    · refine ⟨Fin.forall_fin_two.mpr ⟨le_rfl, Set.subset_univ _⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => absurd (Set.mem_univ x) hx', fun y _ hy' => ?_⟩⟩
      -- `b₄` is strictly dominated by `½b₁ + ½b₃`
      obtain rfl := h4 y hy'
      have hX : exr563Chain 0 = fun _ => Set.univ := funext fun j => by fin_cases j <;> rfl
      rw [hX]
      exact (isStrictlyDominatedIn_univ _ _ _).mpr
        ((isStrictlyDominated_iff_mixedStrictlyDominated _ _ _).mpr
          ⟨_, MWG.SimultaneousMoveGames.isMixedStrategy_halfB13,
            MWG.SimultaneousMoveGames.example_8_C_1_dominance.1⟩)
    · refine ⟨Fin.forall_fin_two.mpr ⟨Set.subset_univ _, le_rfl⟩,
        Fin.forall_fin_two.mpr ⟨fun x _ hx' => ?_, fun y hy hy' => absurd hy hy'⟩⟩
      -- `a₄` is strictly dominated by `a₂` once `b₄` is removed
      obtain rfl := h4 x hx'
      refine isStrictlyDominatedIn_bimatrix_zero_pure _ _ _ _ (1 : Fin 4) trivial
        fun c hc => ?_
      rcases hc with rfl | rfl | rfl <;> norm_num [MWG.SimultaneousMoveGames.fig8C1U₁]
  terminal := isIESDATerminal_of_isRationalizingFamily exercise_56_3_family

/-- **Exercise 56.3** (O&R, p. 56). In the two-player game of Figure 57.1 (MWG's `bernheim`, the
same table: rows `a₁, …, a₄` and columns `b₁, …, b₄` are `0, …, 3`) the set of rationalizable
actions of player 1 is `{a₁, a₂, a₃}` and that of player 2 is `{b₁, b₂, b₃}`. -/
theorem exercise_56_3 :
    rationalizableSet MWG.SimultaneousMoveGames.bernheim 0 = ({0, 1, 2} : Set (Fin 4)) ∧
      rationalizableSet MWG.SimultaneousMoveGames.bernheim 1 = ({0, 1, 2} : Set (Fin 4)) := by
  have h : SurvivesIESDAFamily MWG.SimultaneousMoveGames.bernheim (exr563Chain 2) :=
    ⟨2, exr563Chain, isIESDAChain_exr563Chain, rfl⟩
  exact ⟨(proposition_61_2_family h 0).symm, (proposition_61_2_family h 1).symm⟩

/-- **Exercise 56.3** (O&R, p. 56), bridge to MWG Chapter 8: in Figure 57.1 an action is
rationalizable (Definition 55.1) iff its degenerate mixed strategy is rationalizable in MWG's
sense (Example 8.C.1, `example_8_C_1_rationalizable`, `example_8_C_1_not_rationalizable`). -/
theorem exercise_56_3_iff_mwg (x : Fin 4) :
    (x ∈ rationalizableSet MWG.SimultaneousMoveGames.bernheim 0 ↔
        MWG.SimultaneousMoveGames.Rationalizable MWG.SimultaneousMoveGames.bernheim 0
          (pureMixed x)) ∧
      (x ∈ rationalizableSet MWG.SimultaneousMoveGames.bernheim 1 ↔
        MWG.SimultaneousMoveGames.Rationalizable MWG.SimultaneousMoveGames.bernheim 1
          (pureMixed x)) := by
  rw [exercise_56_3.1, exercise_56_3.2]
  have h3 : (3 : Fin 4) ∉ ({0, 1, 2} : Set (Fin 4)) := by
    rintro (h | h | h) <;> exact absurd h (by decide)
  fin_cases x
  · exact ⟨iff_of_true (Or.inl rfl)
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 0).1,
      iff_of_true (Or.inl rfl) (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 0).2⟩
  · exact ⟨iff_of_true (Or.inr (Or.inl rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 1).1,
      iff_of_true (Or.inr (Or.inl rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 1).2⟩
  · exact ⟨iff_of_true (Or.inr (Or.inr rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 2).1,
      iff_of_true (Or.inr (Or.inr rfl))
        (MWG.SimultaneousMoveGames.example_8_C_1_rationalizable 2).2⟩
  · exact ⟨iff_of_false h3 MWG.SimultaneousMoveGames.example_8_C_1_not_rationalizable.2,
      iff_of_false h3 MWG.SimultaneousMoveGames.example_8_C_1_not_rationalizable.1⟩

/-! ### Exercise 56.5 (Guess the average) -/

/-- **Exercise 56.5** (O&R, p. 56), the hard half: in Guess the average (Exercise 35.1, O&R 02's
`gtaGame n K`, the action `k` announcing `k + 1`) with `n ≥ 2` players, no action other than
announcing `1` is rationalizable. Let `M` be the largest action in a family `(Zⱼ)` satisfying
Definition 55.1, played by player `i`, and suppose `M` announces at least `2`. Against every
profile in the support of `i`'s belief nobody announces more than `M`, so announcing one less is
weakly better, and strictly better where `M` wins (`gta_lower_gains`); as `M` is a best response,
`M` wins with probability `0`. But copying a suitable other player wins (`gta_copy_wins`), so some
action has a positive expected payoff, and `M` is not a best response. -/
theorem exercise_56_5_subset {n K : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (i : Fin n) :
    rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame n K) i ⊆ {⟨0, hK⟩} := by
  classical
  rintro x ⟨Z, hZ, hx⟩
  obtain ⟨p, hp, hpmax⟩ :=
    (Finset.univ.filter fun q : Fin n × Fin K => q.2 ∈ Z q.1).exists_max_image (fun q => (q.2 : ℕ))
      ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hmax : ∀ (k : Fin n) (z : Fin K), z ∈ Z k → (z : ℕ) ≤ p.2 := fun k z hz =>
    hpmax (k, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have hp' : p.2 ∈ Z p.1 := (Finset.mem_filter.mp hp).2
  suffices hM : (p.2 : ℕ) = 0 by
    have := hmax i x hx
    exact Fin.ext (by simp only at *; omega)
  by_contra hM
  obtain ⟨j, y⟩ := p
  simp only at hM hp' hmax
  obtain ⟨μ, hμ, hbr⟩ := hZ j y hp'
  let m' : Fin K := ⟨(y : ℕ) - 1, by omega⟩
  -- the payoff of `j` against `a₋ⱼ`
  let u : OthersProfile (fun _ : Fin n => Fin K) j → Fin K → ℝ :=
    fun b z => OR.MixedCorrelatedEvolutionary.gtaPayoff j (combine b z)
  have hval : ∀ z, beliefValue (OR.MixedCorrelatedEvolutionary.gtaGame n K) j μ z =
      ∑ b, (μ b).toReal * u b z := fun z => beliefValue_eq_sum _ _ _ _
  have hlow : ∀ b ∈ μ.support, u b y ≤ u b m' ∧ (0 < u b y → u b y < u b m') := by
    intro b hb
    have hm : (combine b y j : ℕ) = (m' : ℕ) + 1 := by
      simp only [combine_self, m']
      omega
    have hle : ∀ k, (combine b y k : ℕ) ≤ combine b y j := by
      intro k
      rw [combine_self]
      by_cases hk : k = j
      · subst hk
        rw [combine_self]
      · rw [combine_of_ne _ _ hk]
        exact hmax k _ (hμ hb ⟨k, hk⟩)
    have h := OR.MixedCorrelatedEvolutionary.gta_lower_gains hn (combine b y) j m' hm hle
    simp only [update_combine] at h
    exact h
  -- `y` wins with probability `0`
  have hzero : ∀ b ∈ μ.support, u b y = 0 := by
    intro b hb
    by_contra hne
    have hpos : 0 < u b y :=
      lt_of_le_of_ne (OR.MixedCorrelatedEvolutionary.gtaPayoff_nonneg _ _) (Ne.symm hne)
    have hμb : 0 < (μ b).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb) (μ.apply_ne_top b)
    have hlt : ∑ b, (μ b).toReal * u b y < ∑ b, (μ b).toReal * u b m' := by
      refine Finset.sum_lt_sum (fun b' _ => ?_) ⟨b, Finset.mem_univ _,
        mul_lt_mul_of_pos_left ((hlow b hb).2 hpos) hμb⟩
      by_cases hb' : b' ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hlow b' hb').1 ENNReal.toReal_nonneg
      · rw [PMF.mem_support_iff, not_not] at hb'
        simp [hb']
    have := hbr m'
    rw [hval, hval] at this
    exact absurd hlt (not_lt.mpr this)
  have hy0 : beliefValue (OR.MixedCorrelatedEvolutionary.gtaGame n K) j μ y = 0 := by
    rw [hval]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b ∈ μ.support
    · rw [hzero b hb, mul_zero]
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  -- copying a suitable opponent wins with positive probability
  obtain ⟨b₀, hb₀⟩ := μ.support_nonempty
  obtain ⟨k, -, hwin⟩ := OR.MixedCorrelatedEvolutionary.gta_copy_wins hn (combine b₀ y) j
  rw [update_combine] at hwin
  have hpos : 0 < u b₀ (combine b₀ y k) :=
    (OR.MixedCorrelatedEvolutionary.gtaPayoff_pos_iff _ _).mpr hwin
  have hμb₀ : 0 < (μ b₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb₀) (μ.apply_ne_top b₀)
  have hgt : 0 < beliefValue (OR.MixedCorrelatedEvolutionary.gtaGame n K) j μ
      (combine b₀ y k) := by
    have hnn : ∀ b, 0 ≤ (μ b).toReal * u b (combine b₀ y k) := fun b =>
      mul_nonneg ENNReal.toReal_nonneg (OR.MixedCorrelatedEvolutionary.gtaPayoff_nonneg j _)
    rw [hval]
    exact (mul_pos hμb₀ hpos).trans_le
      (Finset.single_le_sum (f := fun b => (μ b).toReal * u b (combine b₀ y k))
        (fun b _ => hnn b) (Finset.mem_univ b₀))
  have := hbr (combine b₀ y k)
  rw [hy0] at this
  exact absurd hgt (not_lt.mpr this)

/-- **Exercise 56.5** (O&R, p. 56). In Guess the average (Exercise 35.1) with `n ≥ 2` players and
`K ≥ 1`, each player's unique rationalizable action is his equilibrium action, announcing `1`
(the action `0`): it is a Nash equilibrium action (`exercise_35_1_pure`, claim 4.1 (a)), and no
other action is rationalizable (`exercise_56_5_subset`). -/
theorem exercise_56_5 {n K : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (i : Fin n) :
    rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame n K) i = {⟨0, hK⟩} :=
  Set.Subset.antisymm (exercise_56_5_subset hn hK i) (Set.singleton_subset_iff.mpr
    (claim_4_1_a _ _ ((OR.MixedCorrelatedEvolutionary.exercise_35_1_pure hn hK _).mpr rfl) i))

/-- With one player, Guess the average gives the whole prize to the single player whatever she
announces, so every action is rationalizable. -/
theorem exercise_56_5_one_player {K : ℕ} (x : Fin K) :
    IsRationalizable (OR.MixedCorrelatedEvolutionary.gtaGame 1 K) 0 x := by
  have hpay : ∀ s : Fin 1 → Fin K, OR.MixedCorrelatedEvolutionary.gtaPayoff 0 s = 1 := fun s =>
    OR.MixedCorrelatedEvolutionary.gtaPayoff_eq_one fun j hj => absurd (Subsingleton.elim j 0) hj
  refine ⟨fun _ => Set.univ, isRationalizingFamily_of_pure fun j z _ => ?_, trivial⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  exact ⟨fun _ => z, fun _ _ => trivial, fun y => (hpay _).trans_le (hpay _).ge⟩

/-- **Exercise 56.5** (O&R, p. 56), as printed for all `n`: false for `n = 1` (and `K = 2`), where
both actions are rationalizable. The exercise needs `n ≥ 2`, as Exercise 35.1 does. -/
theorem exercise_56_5_printed_false :
    ¬∀ (n K : ℕ) (hK : 0 < K) (i : Fin n),
      rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame n K) i = {⟨0, hK⟩} := by
  intro h
  have h1 : (1 : Fin 2) ∈ rationalizableSet (OR.MixedCorrelatedEvolutionary.gtaGame 1 2) 0 :=
    exercise_56_5_one_player 1
  rw [h 1 2 (by norm_num) 0, Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

/-! ### Figure 58.1: claims 4.1 (q)-(s) and 4.2 (i), (j) -/

/-- In Figure 58.1, the action `x` of player 1 (`U` or `D`) is a best response to the degenerate
belief on `(x', M2)` with `x'` the matching column (`(L, M2)` for `U`, `(R, M2)` for `D`). -/
theorem fig58_isBRToBelief_zero (x : fig58Actions 0) :
    IsBRToBelief fig58Game 0 (PMF.pure (others (fig58Prof x x 1) 0)) x := by
  have hrow : ∀ x y : Fin 2, fig58Table 1 y x ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro y
  rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
  exact hrow x y

/-- In Figure 58.1, the action `x` of player 2 (`L` or `R`) is a best response to the degenerate
belief on `(x', M2)` with `x'` the matching row (`(U, M2)` for `L`, `(D, M2)` for `R`). -/
theorem fig58_isBRToBelief_one (x : fig58Actions 1) :
    IsBRToBelief fig58Game 1 (PMF.pure (others (fig58Prof x x 1) 1)) x := by
  have hcol : ∀ x y : Fin 2, fig58Table 1 x y ≤ fig58Table 1 x x := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fig58Table]
  intro y
  rw [beliefValue_pure, beliefValue_pure, combine_others, combine_others]
  exact hcol x y

/-- **Claim** (O&R, §4.1, pp. 57-58). In the game of Figure 58.1, `U` is a best response to the
belief that assigns probability one to `(L, M2)` and `D` to `(R, M2)`; `L` and `R` are best
responses to beliefs on `(U, M2)` and `(D, M2)`; `M2` is a best response to the belief in which
players 1 and 2 play `(U, L)` and `(D, R)` with equal probabilities; hence, with `Z₁ = {U, D}`,
`Z₂ = {L, R}`, `Z₃ = {M2}`, Definition 55.1 holds and `M2` is rationalizable. -/
theorem claim_4_1_q :
    IsBRToBelief fig58Game 0 (PMF.pure (others (fig58Prof 0 0 1) 0)) (0 : Fin 2) ∧
      IsBRToBelief fig58Game 0 (PMF.pure (others (fig58Prof 1 1 1) 0)) (1 : Fin 2) ∧
      IsBRToBelief fig58Game 1 (PMF.pure (others (fig58Prof 0 0 1) 1)) (0 : Fin 2) ∧
      IsBRToBelief fig58Game 1 (PMF.pure (others (fig58Prof 1 1 1) 1)) (1 : Fin 2) ∧
      IsBRToBelief fig58Game 2 fig58CorrBelief (1 : Fin 4) ∧
      IsRationalizingFamily fig58Game fig58Z ∧ IsRationalizable fig58Game 2 (1 : Fin 4) := by
  refine ⟨fig58_isBRToBelief_zero (0 : Fin 2), fig58_isBRToBelief_zero (1 : Fin 2),
    fig58_isBRToBelief_one (0 : Fin 2), fig58_isBRToBelief_one (1 : Fin 2),
    fig58_isBRToBelief_corr, fun j => ?_, fig58_isRationalizable_M2⟩
  fin_cases j
  · exact fig58_br_zero
  · exact fig58_br_one
  · exact fig58_br_two

/-- **Claim** (O&R, §4.1, p. 58). `M2` is not a best response to any pair of independent mixed
strategies: the book's inequality `4pq + 4(1 - p)(1 - q) ≥ max {8pq, 8(1 - p)(1 - q), 3}` has no
solution `(p, q)` (the first two comparisons force `p + q = 1`, and then `8pq ≤ 2 < 3`); in the
game, `M2` is a best response to no product belief of player 3
(`fig58_not_isBRToBelief_of_isProductBelief`). -/
theorem claim_4_1_r :
    (∀ p q : ℝ, ¬max (8 * p * q) (max (8 * (1 - p) * (1 - q)) 3) ≤
      4 * p * q + 4 * (1 - p) * (1 - q)) ∧
      ∀ μ : Belief fig58Actions 2, IsProductBelief μ → ¬IsBRToBelief fig58Game 2 μ (1 : Fin 4) := by
  refine ⟨fun p q h => ?_, fig58_not_isBRToBelief_of_isProductBelief⟩
  rw [max_le_iff, max_le_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hq : q = 1 - p := by linarith
  subst hq
  nlinarith [sq_nonneg (2 * p - 1)]

/-- **Claim** (O&R, §4.1, p. 58). Hence `M2` is not rationalizable under the modified definition
in which each player's belief is a product of independent beliefs (claim 4.1 (p)). -/
theorem claim_4_1_s : ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) :=
  fig58_not_isRationalizableIndep_M2

/-- **Claim** (O&R, §4.2.2, p. 62). Lemma 60.1 fails for independent beliefs: in Figure 58.1 the
action `M2` is not strictly dominated (it is a best response to the correlated belief
`½(U, L) + ½(D, R)`), yet it is a best response to no product belief. -/
theorem claim_4_2_i :
    ¬IsStrictlyDominated fig58Game 2 (1 : Fin 4) ∧
      ∀ μ : Belief fig58Actions 2, IsProductBelief μ → ¬IsBRToBelief fig58Game 2 μ (1 : Fin 4) :=
  ⟨(lemma_60_1_exists_belief fig58Game 2 _).mp ⟨_, fig58_isBRToBelief_corr⟩,
    fig58_not_isBRToBelief_of_isProductBelief⟩

/-- In Figure 58.1 every action is a best response to some belief: `U`, `D`, `L`, `R` as in
claim 4.1 (q), `M1` to `(U, L)`, `M2` to `½(U, L) + ½(D, R)`, `M3` to `(D, R)` and `M4` to
`(U, R)`. So `Zⱼ = Aⱼ` satisfies Definition 55.1. -/
theorem fig58_isRationalizingFamily_univ :
    IsRationalizingFamily fig58Game fun _ => Set.univ := by
  have hpure : ∀ (u l : Fin 2) (x : fig58Actions 2),
      (∀ y : Fin 4, fig58Table y u l ≤ fig58Table x u l) →
      IsBRToBelief fig58Game 2 (PMF.pure (fig58Others u l)) x := by
    intro u l x h y
    rw [beliefValue_pure, beliefValue_pure, fig58Game_payoff_two, fig58Game_payoff_two]
    exact h y
  intro j x _
  fin_cases j
  · exact ⟨_, fun _ _ _ => trivial, fig58_isBRToBelief_zero x⟩
  · exact ⟨_, fun _ _ _ => trivial, fig58_isBRToBelief_one x⟩
  · change Fin 4 at x
    fin_cases x
    · exact ⟨_, fun _ _ _ => trivial, hpure 0 0 (0 : Fin 4) fun y => by
        fin_cases y <;> norm_num [fig58Table]⟩
    · exact ⟨_, fun _ _ _ => trivial, fig58_isBRToBelief_corr⟩
    · exact ⟨_, fun _ _ _ => trivial, hpure 1 1 (2 : Fin 4) fun y => by
        fin_cases y <;> norm_num [fig58Table]⟩
    · exact ⟨_, fun _ _ _ => trivial, hpure 0 1 (3 : Fin 4) fun y => by
        fin_cases y <;> norm_num [fig58Table]⟩

/-- In Figure 58.1 no action is strictly dominated, so iterated elimination of strictly dominated
actions eliminates nothing. -/
theorem fig58_isIESDATerminal_univ : IsIESDATerminal fig58Game fun _ => Set.univ :=
  isIESDATerminal_of_isRationalizingFamily fig58_isRationalizingFamily_univ

/-- **Claim** (O&R, §4.2.2, p. 62). The equivalence of iterated elimination of strictly dominated
actions and rationalizability (Proposition 61.2) fails for independent beliefs: in Figure 58.1
nothing is eliminated, so the whole set of outcomes survives and every action (in particular
`M2`) is rationalizable, yet `M2` is not rationalizable with independent beliefs. -/
theorem claim_4_2_j :
    SurvivesIESDA fig58Game Set.univ ∧ (∀ j, rationalizableSet fig58Game j = Set.univ) ∧
      ¬IsRationalizableIndep fig58Game 2 (1 : Fin 4) := by
  have hfam : SurvivesIESDAFamily fig58Game fun _ => Set.univ :=
    ⟨0, fun _ _ => Set.univ, ⟨fun _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t),
      fig58_isIESDATerminal_univ⟩, rfl⟩
  exact ⟨⟨_, Set.pi_univ _ |>.symm, hfam⟩, fun j => (proposition_61_2_family hfam j).symm,
    fig58_not_isRationalizableIndep_M2⟩

end OR.Rationalizability
