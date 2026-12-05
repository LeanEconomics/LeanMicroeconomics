/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.FiniteExamples
import ORRationalizability.WeakDominance
import MWGSimultaneousMoveGames.TwoPlayerConverse
import MWGSimultaneousMoveGames.ExercisesCF
import TIOGameTheoryManual.ExistenceRefinements

/-!
# Trembling hand perfect equilibrium of strategic games (O&R, §12.5.1, pp. 246-250)

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 12, opening of §12.5 (pp. 246-247)
and §12.5.1 "Strategic Games" (pp. 247-250). Finite strategic games are MWG's `NormalForm ι A`
with O&R's mixed strategies of project 02 (`MixedStrategy`, `MixedProfile`, `mixedVals`,
`expectedPayoff`, `IsMixedNE`, best responses in the mixed extension `mixedExtGame`).

* **Claim 12.5.b** (`IsCompletelyMixedStrategy`, `claim_12_5_b`): a completely mixed strategy
  gives every action positive probability; it is MWG's `IsTotallyMixed`.
* **Definition 248.1** (`IsTHPE`, `definition_248_1`): `α` is a trembling hand perfect
  equilibrium if some sequence `αᵏ → α` of completely mixed profiles has `αᵢ` a best response to
  `αᵏ₋ᵢ` for every `i` and every `k`. This is the primary definition. Bridges: to MWG's
  perturbed-game Definition 8.F.1 (`isTHPE_iff_isTHP`, through MWG Proposition 8.F.1 after
  claim 12.5.c), to Tirole's limit of `ε`-perfect equilibria (`isTHPE_iff_isTTHP`), and in the
  subspace topology of `MixedProfile A` (`isTHPE_iff_tendsto`).
* **Claim 12.5.c** (`claim_12_5_c`): every trembling hand perfect equilibrium is a mixed strategy
  Nash equilibrium (continuity of expected payoffs).
* **Claim 12.5.d** (`claim_12_5_d`): a game of our own (`thpDGame`) with a trembling hand perfect
  equilibrium that is not a best response to some completely mixed sequence converging to it.
* **Claims 12.5.e-f** (Figure 248.1, `fig248Game`): `(A, A)` and `(C, C)` are Nash equilibria but
  not trembling hand perfect, `(B, B)` is the only trembling hand perfect equilibrium; `A` and
  `C` are weakly dominated (Definition 62.1).
* **Claim 12.5.g** (`claim_12_5_g_not_bestResponse`, `claim_12_5_g`, `claim_12_5_g_pmf`,
  `claim_12_5_g_action`): a weakly dominated strategy is not a best response to a profile of
  completely mixed strategies, so no strategy of a trembling hand perfect equilibrium is weakly
  dominated (MWG's `MixedWeaklyDominated`, O&R's `IsMixedWeaklyDominated` of Exercise 64.2 through
  `mixedWeaklyDominated_iff_isMixedWeaklyDominated`, and actions of Definition 62.1).
* **Proposition 248.2** (`proposition_248_2`, `proposition_248_2_pmf`): in a two-player game a
  profile is trembling hand perfect iff it is a mixed strategy Nash equilibrium in which neither
  player's strategy is weakly dominated (⇒ claims 12.5.c, g; ⇐ MWG's
  `isTHP_of_not_weaklyDominated_two`, the Stiemke step being O&R's Exercise 64.2).
* **Claim 12.5.h** (Figure 249.1, `fig249Game`, equal to MWG's van Damme game `vanDamme`):
  `(B, L, ℓ)` is a Nash equilibrium, none of its actions is weakly dominated, and it is not
  trembling hand perfect; `T` beats `B` by `q + r - 3qr` (`fig249_payoff_diff`).
* **Proposition 249.1** (`proposition_249_1` through MWG Exercise 8.F.3, and
  `proposition_249_1_book` by the book's proof): every finite strategic game has a trembling hand
  perfect equilibrium. **Claim 12.5.i** (`claim_12_5_i`): the limit of Nash equilibria of
  perturbed games whose minimum probabilities tend to zero is trembling hand perfect. Correction:
  the limit is a best response only to the later terms of the sequence; Definition 248.1 asks for
  all `k`, so one passes to a tail (`isTHPE_of_eventually`).
* Claim 12.5.a (the idea of trembles, p. 246-247) is verbal.
-/

namespace OR.SequentialEquilibrium

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames
  OR.MixedCorrelatedEvolutionary OR.Rationalizability Function Filter Topology

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-! ### Completely mixed strategies (claim 12.5.b) -/

/-- **Claim** (O&R, §12.5.1, p. 247). A mixed strategy is *completely mixed* if it assigns
positive probability to each of the player's actions. -/
def IsCompletelyMixedStrategy {T : Type*} [Fintype T] (σ : MixedStrategy T) : Prop := ∀ a, 0 < σ.1 a

/-- **Claim** (O&R, §12.5.1, p. 247). A completely mixed strategy is MWG's totally mixed
strategy (Section 8.F). -/
theorem claim_12_5_b {T : Type*} [Fintype T] (σ : MixedStrategy T) :
    IsCompletelyMixedStrategy σ ↔ IsTotallyMixed σ.1 :=
  ⟨fun h => ⟨σ.2, h⟩, fun h => h.2⟩

/-! ### Definition 248.1 -/

/-- **Definition 248.1** (O&R, p. 248). A *trembling hand perfect equilibrium* of a finite
strategic game is a mixed strategy profile `α` for which some sequence `(αᵏ)` of completely mixed
strategy profiles converges to `α` and, for each player `i`, `αᵢ` is a best response to `αᵏ₋ᵢ`
for all `k`. Convergence is that of the probability vectors (`mixedVals`), i.e. in the subspace
topology (`isTHPE_iff_tendsto`). -/
def IsTHPE (N : NormalForm ι A) (α : MixedProfile A) : Prop :=
  ∃ αs : ℕ → MixedProfile A, (∀ k i, IsCompletelyMixedStrategy (αs k i)) ∧
    Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)) ∧
    ∀ i k, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i)

/-- **Definition 248.1** (O&R, p. 248), unfolded. -/
theorem definition_248_1 (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ ∃ αs : ℕ → MixedProfile A, (∀ k i, IsCompletelyMixedStrategy (αs k i)) ∧
      Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)) ∧
      ∀ i k, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i) :=
  Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Convergence of mixed profiles in the topology of `×ᵢ Δ(Aᵢ)` is convergence of their
probability vectors. -/
theorem tendsto_mixedVals_iff (αs : ℕ → MixedProfile A) (α : MixedProfile A) :
    Tendsto αs atTop (𝓝 α) ↔ Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)) := by
  rw [tendsto_pi_nhds, tendsto_pi_nhds]
  exact forall_congr' fun i => tendsto_subtype_rng

/-- **Definition 248.1** (O&R, p. 248), with convergence in the topology of the set of mixed
strategy profiles. -/
theorem isTHPE_iff_tendsto (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ ∃ αs : ℕ → MixedProfile A, (∀ k i, IsCompletelyMixedStrategy (αs k i)) ∧
      Tendsto αs atTop (𝓝 α) ∧
      ∀ i k, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i) := by
  simp only [IsTHPE, tendsto_mixedVals_iff]

/-- Definition 248.1 in MWG's vectors: the right-hand side of MWG Proposition 8.F.1. -/
theorem isTHPE_iff_seq (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ ∃ ρ : ℕ → (i : ι) → A i → ℝ, (∀ k i, IsTotallyMixed (ρ k i)) ∧
      Tendsto ρ atTop (𝓝 (mixedVals α)) ∧ ∀ k i, IsBestResponse N i (mixedVals α i) (ρ k) := by
  constructor
  · rintro ⟨αs, hcm, hlim, hbr⟩
    refine ⟨fun k => mixedVals (αs k), fun k i => ⟨(αs k i).2, hcm k i⟩, hlim, fun k i => ?_⟩
    exact (mem_bestResponse_mixedExtGame_iff_isBestResponse N (αs k) i (α i)).1 (hbr i k)
  · rintro ⟨ρ, hρ, hlim, hbr⟩
    refine ⟨fun k i => ⟨ρ k i, (hρ k i).1⟩, fun k i => (hρ k i).2, hlim, fun i k => ?_⟩
    exact (mem_bestResponse_mixedExtGame_iff_isBestResponse N _ i (α i)).2 (hbr k i)

/-! ### Claim 12.5.c: trembling hand perfect equilibria are Nash equilibria -/

/-- **Claim** (O&R, §12.5.1, p. 248). Since each player's expected payoff is continuous in the
other players' mixed strategies, `αᵢ` is a best response to `α₋ᵢ`: every trembling hand perfect
equilibrium is a mixed strategy Nash equilibrium. -/
theorem claim_12_5_c (N : NormalForm ι A) {α : MixedProfile A} (h : IsTHPE N α) :
    IsMixedNE N α := by
  obtain ⟨ρ, -, hlim, hbr⟩ := (isTHPE_iff_seq N α).1 h
  rw [isMixedNE_iff_isMixedNash]
  refine ⟨isMixedProfile_mixedVals α, fun i τ hτ => ?_⟩
  have h1 := tendsto_mixedPayoff_update N i hlim (tendsto_const_nhds (x := τ))
  have h2 := tendsto_mixedPayoff_update N i hlim (tendsto_const_nhds (x := mixedVals α i))
  rw [update_eq_self] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun k => (hbr k i).2 τ hτ

/-! ### Bridges to MWG and Tirole -/

/-- **Definition 248.1** (O&R, p. 248) is MWG's normal-form trembling-hand perfection
(Definition 8.F.1, perturbed games): ⇒ by claim 12.5.c and MWG Proposition 8.F.1, ⇐ by MWG
Proposition 8.F.1. -/
theorem isTHPE_iff_isTHP (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ IsTHP N (mixedVals α) := by
  constructor
  · intro h
    have hNE := (isMixedNE_iff_isMixedNash N α).1 (claim_12_5_c N h)
    exact (proposition_8_F_1 N hNE).2 ((isTHPE_iff_seq N α).1 h)
  · intro h
    exact (isTHPE_iff_seq N α).2 ((proposition_8_F_1 N h.1).1 h)

/-- An MWG trembling-hand perfect equilibrium is a profile of probability vectors that is an
O&R trembling hand perfect equilibrium. -/
theorem isTHP_iff_exists_isTHPE (N : NormalForm ι A) (σ : (i : ι) → A i → ℝ) :
    IsTHP N σ ↔ ∃ hσ : IsMixedProfile σ, IsTHPE N fun i => ⟨σ i, hσ i⟩ :=
  ⟨fun h => ⟨h.1.1, (isTHPE_iff_isTHP N _).2 h⟩, fun ⟨_, h⟩ => (isTHPE_iff_isTHP N _).1 h⟩

/-- **Definition 248.1** (O&R, p. 248) is Tirole's "trembling hand" perfect equilibrium, a limit
of `ε`-perfect equilibria (Tirole, p. 445), through MWG Definition 8.F.1. -/
theorem isTHPE_iff_isTTHP (N : NormalForm ι A) (α : MixedProfile A) :
    IsTHPE N α ↔ TIO.GameTheoryManual.IsTTHP N (mixedVals α) :=
  (isTHPE_iff_isTHP N α).trans (TIO.GameTheoryManual.isTTHP_iff_isTHP N _).symm

/-- The tail of a sequence: a completely mixed sequence converging to `α` against whose later
terms every `αᵢ` is a best response witnesses Definition 248.1 (pass to the tail). -/
theorem isTHPE_of_eventually (N : NormalForm ι A) {α : MixedProfile A}
    (αs : ℕ → MixedProfile A) (hcm : ∀ k i, IsCompletelyMixedStrategy (αs k i))
    (hlim : Tendsto (fun k => mixedVals (αs k)) atTop (𝓝 (mixedVals α)))
    (hbr : ∀ᶠ k in atTop, ∀ i, α i ∈ (mixedExtGame N).bestResponse i (others (αs k) i)) :
    IsTHPE N α := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hbr
  exact ⟨fun k => αs (k + K), fun k i => hcm _ i, hlim.comp (tendsto_add_atTop_nat K),
    fun i k => hK (k + K) (Nat.le_add_left K k) i⟩

/-! ### Claim 12.5.g: weakly dominated strategies -/

/-- O&R's weak domination of mixed strategies (Exercise 64.2, probability mass functions) is
MWG's `MixedWeaklyDominated` (probability vectors). -/
theorem mixedWeaklyDominated_iff_isMixedWeaklyDominated (N : NormalForm ι A) (i : ι)
    (β : MixedStrategy (A i)) :
    MixedWeaklyDominated N i β.1 ↔ IsMixedWeaklyDominated N i (vecToPMF β.1 β.2) := by
  classical
  obtain ⟨y₀, -⟩ := mixed_exists_pos β.2
  unfold MixedWeaklyDominated IsMixedWeaklyDominated
  simp only [mixedWeaklyDominates_iff_pure, mixedPayoff_pureProfile_update_mixed,
    mixedValue_eq_sum, vecToPMF_apply_toReal]
  constructor
  · rintro ⟨τ', hτ', h1, s, hs⟩
    refine ⟨vecToPMF τ' hτ', fun b => ?_, others s i, ?_⟩
    · simp only [vecToPMF_apply_toReal]
      simpa only [update_combine] using h1 (combine b y₀)
    · simp only [vecToPMF_apply_toReal, combine_others]
      exact hs
  · rintro ⟨m, h1, b, hb⟩
    refine ⟨pmfToVec m, isMixedStrategy_pmfToVec m, fun s => ?_, combine b y₀, ?_⟩
    · simpa only [combine_others, pmfToVec] using h1 (others s i)
    · simpa only [update_combine, pmfToVec] using hb

/-- **Claim** (O&R, §12.5.1, p. 248). A weakly dominated strategy is not a best response to a
vector of completely mixed strategies. -/
theorem claim_12_5_g_not_bestResponse (N : NormalForm ι A) (α : MixedProfile A)
    (hcm : ∀ j, IsCompletelyMixedStrategy (α j)) (i : ι) (β : MixedStrategy (A i))
    (hβ : MixedWeaklyDominated N i β.1) :
    β ∉ (mixedExtGame N).bestResponse i (others α i) := by
  intro hbr
  obtain ⟨τ', hτ', hdom⟩ := hβ
  have hlt := hdom.lt_of_totallyMixed (ρ := mixedVals α) fun j => ⟨(α j).2, hcm j⟩
  have hle := ((mem_bestResponse_mixedExtGame_iff_isBestResponse N α i β).1 hbr).2 τ' hτ'
  linarith

/-- **Claim** (O&R, §12.5.1, p. 248). Trembling hand perfect equilibrium rules out weakly
dominated strategies: no player's strategy in a trembling hand perfect equilibrium is weakly
dominated. -/
theorem claim_12_5_g (N : NormalForm ι A) {α : MixedProfile A} (h : IsTHPE N α) (i : ι) :
    ¬MixedWeaklyDominated N i (α i).1 := by
  obtain ⟨αs, hcm, -, hbr⟩ := h
  exact fun hd => claim_12_5_g_not_bestResponse N (αs 0) (hcm 0) i (α i) hd (hbr i 0)

/-- **Claim** (O&R, §12.5.1, p. 248), with O&R's weak domination of mixed strategies
(Exercise 64.2). -/
theorem claim_12_5_g_pmf (N : NormalForm ι A) {α : MixedProfile A} (h : IsTHPE N α) (i : ι) :
    ¬IsMixedWeaklyDominated N i (vecToPMF (α i).1 (α i).2) := by
  rw [← mixedWeaklyDominated_iff_isMixedWeaklyDominated]
  exact claim_12_5_g N h i

/-- **Claim** (O&R, §12.5.1, p. 248), for actions: in a trembling hand perfect equilibrium no
weakly dominated action (Definition 62.1) is used with positive probability. -/
theorem claim_12_5_g_action (N : NormalForm ι A) {α : MixedProfile A}
    (h : IsTHPE N α) (i : ι) (x : A i) (hx : IsWeaklyDominated N i x) : (α i).1 x = 0 := by
  classical
  exact proposition_8_F_2_pure N ((isTHPE_iff_isTHP N α).1 h) i x
    ((isWeaklyDominated_iff_mixedWeaklyDominated N i x).1 hx)

/-! ### Proposition 248.2 -/

/-- **Proposition 248.2** (O&R, pp. 248-249). A strategy profile in a finite two-player
strategic game is a trembling hand perfect equilibrium iff it is a mixed strategy Nash
equilibrium and the strategy of neither player is weakly dominated. ⇒ is claims 12.5.c and
12.5.g; ⇐ is MWG's two-player converse of Proposition 8.F.2 (whose key step, that an undominated
`αᵢ` is a best response to a completely mixed strategy of the opponent, is Exercise 64.2). -/
theorem proposition_248_2 (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (α : MixedProfile A) :
    IsTHPE N α ↔ IsMixedNE N α ∧ ∀ k, ¬MixedWeaklyDominated N k (α k).1 := by
  constructor
  · intro h
    exact ⟨claim_12_5_c N h, claim_12_5_g N h⟩
  · rintro ⟨hNE, hnd⟩
    exact (isTHPE_iff_isTHP N α).2 (isTHP_of_not_weaklyDominated_two N hij htwo
      ((isMixedNE_iff_isMixedNash N α).1 hNE) hnd)

/-- **Proposition 248.2** (O&R, pp. 248-249), with O&R's weak domination of mixed strategies
(Exercise 64.2). -/
theorem proposition_248_2_pmf (N : NormalForm ι A) {i j : ι} (hij : i ≠ j)
    (htwo : ∀ k, k = i ∨ k = j) (α : MixedProfile A) :
    IsTHPE N α ↔
      IsMixedNE N α ∧ ∀ k, ¬IsMixedWeaklyDominated N k (vecToPMF (α k).1 (α k).2) := by
  simp only [proposition_248_2 N hij htwo α, mixedWeaklyDominated_iff_isMixedWeaklyDominated]

/-! ### Proposition 249.1 and its proof (claim 12.5.i) -/

/-- **Proposition 249.1** (O&R, p. 249). Every finite strategic game (nonempty action sets) has
a trembling hand perfect equilibrium; through MWG Exercise 8.F.3 (Selten's theorem). -/
theorem proposition_249_1 [∀ i, Nonempty (A i)] (N : NormalForm ι A) : ∃ α, IsTHPE N α := by
  obtain ⟨σ, hσ⟩ := exercise_8_F_3 N
  obtain ⟨_, h⟩ := (isTHP_iff_exists_isTHPE N σ).1 hσ
  exact ⟨_, h⟩

/-- **Claim** (O&R, §12.5.1, pp. 249-250), the proof of Proposition 249.1: let `εᵏ` be
perturbations (each action `a` of `i` played with probability at least `εᵏᵢ(a) > 0`) with
`εᵏ → 0`, and `σᵏ` a Nash equilibrium of the `k`-th perturbed game. If `σᵏ → α`, then `α` is
trembling hand perfect. (Each action in the support of `αᵢ` is eventually played with more than
its minimum probability, hence is a best response to `σᵏ`; so `αᵢ` is a best response to `σᵏ`
only for all large `k`, and the witnessing sequence is a tail of `(σᵏ)`.) -/
theorem claim_12_5_i (N : NormalForm ι A) {ε : ℕ → (i : ι) → A i → ℝ}
    {σs : ℕ → (i : ι) → A i → ℝ} {α : MixedProfile A} (hε : ∀ k, IsPerturbation (ε k))
    (hε0 : ∀ i a, Tendsto (fun k => ε k i a) atTop (𝓝 0))
    (hNE : ∀ k, IsPerturbedNash N (ε k) (σs k)) (hlim : Tendsto σs atTop (𝓝 (mixedVals α))) :
    IsTHPE N α := by
  classical
  have hev : ∀ᶠ k in atTop, ∀ i a, 0 < (α i).1 a → ε k i a < σs k i a := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro a
    by_cases ha : 0 < (α i).1 a
    · have h1 : Tendsto (fun k => σs k i a - ε k i a) atTop (𝓝 ((α i).1 a - 0)) :=
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) a).sub (hε0 i a)
      rw [sub_zero] at h1
      filter_upwards [h1.eventually (lt_mem_nhds ha)] with k hk _
      linarith
    · exact Eventually.of_forall fun k h => absurd h ha
  refine isTHPE_of_eventually N
    (fun k i => ⟨σs k i, isMixedStrategy_of_mem_perturbedSet (hε k) ((hNE k).1 i)⟩)
    (fun k i => (isTotallyMixed_of_perturbedNash (hε k) (hNE k) i).2) hlim ?_
  filter_upwards [hev] with k hk i
  rw [mem_bestResponse_mixedExtGame_iff_isBestResponse, isBestResponse_iff_support N i (α i).2]
  intro a ha b
  by_contra hlt
  push Not at hlt
  have := perturbedNash_eq_of_not_best (hNE k) i hlt
  linarith [hk i a ha]

/-- **Proposition 249.1** (O&R, p. 249), by the book's proof: the uniformly perturbed games have
Nash equilibria (Proposition 20.3, here through MWG's `exists_perturbedNash`), a subsequence
converges by compactness, and its limit is trembling hand perfect (claim 12.5.i). -/
theorem proposition_249_1_book [∀ i, Nonempty (A i)] (N : NormalForm ι A) :
    ∃ α, IsTHPE N α := by
  choose σs hσs using fun n => exists_perturbedNash N (isPerturbation_uniformTremble (S := A) n)
  have hK : IsCompact (Set.pi Set.univ fun i => mixedExtension (A i)) :=
    isCompact_univ_pi fun i => isCompact_mixedExtension (A i)
  have hmem : ∀ n, σs n ∈ Set.pi Set.univ fun i => mixedExtension (A i) := fun n i _ =>
    isMixedStrategy_of_mem_perturbedSet (isPerturbation_uniformTremble n) ((hσs n).1 i)
  obtain ⟨σ, hσK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨fun i => ⟨σ i, hσK i (Set.mem_univ i)⟩,
    claim_12_5_i N (ε := fun n => uniformTremble A (φ n)) (σs := σs ∘ φ)
      (fun n => isPerturbation_uniformTremble _)
      (fun i a => (tendsto_uniformTremble i a).comp hφ.tendsto_atTop) (fun n => hσs (φ n)) hlim⟩

/-! ### Figure 248.1 (claims 12.5.e and 12.5.f) -/

/-- Player 1's payoffs in Figure 248.1 (rows and columns `A, B, C` are `0, 1, 2`). -/
def fig248U₁ : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 1, 2], ![0, 0, 2]]

/-- Player 2's payoffs in Figure 248.1. -/
def fig248U₂ : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 1, 0], ![0, 2, 2]]

/-- **Figure 248.1** (O&R, p. 248). A two-player game with actions `A, B, C` (`0, 1, 2`). -/
def fig248Game : NormalForm (Fin 2) (S2 3 3) := bimatrix fig248U₁ fig248U₂

/-- The pure profile `(a, b)` of Figure 248.1 as a profile of degenerate mixed strategies. -/
def fig248Pure (a b : Fin 3) : MixedProfile (S2 3 3) := fun i => degenerate (pp a b i)

/-- In Figure 248.1, `B` weakly dominates `A` and `C` for player 1. -/
theorem fig248_dom_zero : WeaklyDominates fig248Game 0 (1 : Fin 3) (0 : Fin 3) ∧
    WeaklyDominates fig248Game 0 (1 : Fin 3) (2 : Fin 3) := by
  refine ⟨(bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => ?_, 1, ?_⟩,
    (bimatrix_weaklyDominates_zero_iff _ _ _ _).2 ⟨fun b => ?_, 1, ?_⟩⟩ <;>
    first | (fin_cases b <;> norm_num [fig248U₁]) | norm_num [fig248U₁]

/-- In Figure 248.1, `B` weakly dominates `A` and `C` for player 2. -/
theorem fig248_dom_one : WeaklyDominates fig248Game 1 (1 : Fin 3) (0 : Fin 3) ∧
    WeaklyDominates fig248Game 1 (1 : Fin 3) (2 : Fin 3) := by
  refine ⟨(bimatrix_weaklyDominates_one_iff _ _ _ _).2 ⟨fun a => ?_, 1, ?_⟩,
    (bimatrix_weaklyDominates_one_iff _ _ _ _).2 ⟨fun a => ?_, 1, ?_⟩⟩ <;>
    first | (fin_cases a <;> norm_num [fig248U₂]) | norm_num [fig248U₂]

/-- **Claim** (O&R, §12.5.1, p. 248). In Figure 248.1 the actions `A` and `C` of each player are
weakly dominated (Definition 62.1, by `B`), yet `(A, A)` and `(C, C)` are Nash equilibria: the
notion of Nash equilibrium does not rule out weakly dominated actions. -/
theorem claim_12_5_f :
    IsWeaklyDominated fig248Game 0 (0 : Fin 3) ∧ IsWeaklyDominated fig248Game 0 (2 : Fin 3) ∧
      IsWeaklyDominated fig248Game 1 (0 : Fin 3) ∧ IsWeaklyDominated fig248Game 1 (2 : Fin 3) ∧
      IsMixedNE fig248Game (fig248Pure 0 0) ∧ IsMixedNE fig248Game (fig248Pure 2 2) := by
  obtain ⟨h0A, h0C⟩ := fig248_dom_zero
  obtain ⟨h1A, h1C⟩ := fig248_dom_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h0A⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h0C⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h1A⟩
  · exact (isWeaklyDominated_iff_mixedWeaklyDominated _ _ _).2
      ⟨_, isMixedStrategy_pureMixed _, mixedWeaklyDominates_pureMixed h1C⟩
  · refine (claim_3_1_e _ _).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
      ((bimatrix_isNash_iff _ _ _ _).2 ⟨fun a => ?_, fun b => ?_⟩))
    · fin_cases a <;> norm_num [fig248U₁]
    · fin_cases b <;> norm_num [fig248U₂]
  · refine (claim_3_1_e _ _).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
      ((bimatrix_isNash_iff _ _ _ _).2 ⟨fun a => ?_, fun b => ?_⟩))
    · fin_cases a <;> norm_num [fig248U₁]
    · fin_cases b <;> norm_num [fig248U₂]

/-- Figure 248.1: every trembling hand perfect equilibrium is `(B, B)` (it uses no weakly
dominated action, claim 12.5.g). -/
theorem fig248_eq_of_isTHPE {α : MixedProfile (S2 3 3)} (h : IsTHPE fig248Game α) :
    α = fig248Pure 1 1 := by
  obtain ⟨h0A, h0C, h1A, h1C, -⟩ := claim_12_5_f
  have a0 := claim_12_5_g_action fig248Game h 0 _ h0A
  have c0 := claim_12_5_g_action fig248Game h 0 _ h0C
  have a1 := claim_12_5_g_action fig248Game h 1 _ h1A
  have c1 := claim_12_5_g_action fig248Game h 1 _ h1C
  have s0 : (α 0).1 (0 : Fin 3) + (α 0).1 (1 : Fin 3) + (α 0).1 (2 : Fin 3) = 1 :=
    (Fin.sum_univ_three (fun x : Fin 3 => (α 0).1 x)).symm.trans (α 0).2.2
  have s1 : (α 1).1 (0 : Fin 3) + (α 1).1 (1 : Fin 3) + (α 1).1 (2 : Fin 3) = 1 :=
    (Fin.sum_univ_three (fun x : Fin 3 => (α 1).1 x)).symm.trans (α 1).2.2
  have e0 : α 0 = degenerate (1 : Fin 3) := by
    apply Subtype.ext
    funext x
    change Fin 3 at x
    fin_cases x <;> simp [degenerate, pureMixed] at a0 c0 s0 ⊢ <;> linarith
  have e1 : α 1 = degenerate (1 : Fin 3) := by
    apply Subtype.ext
    funext x
    change Fin 3 at x
    fin_cases x <;> simp [degenerate, pureMixed] at a1 c1 s1 ⊢ <;> linarith
  funext i
  fin_cases i
  · exact e0
  · exact e1

/-- **Claim** (O&R, §12.5.1, p. 248). Not all Nash equilibria are trembling hand perfect: in
Figure 248.1, `(A, A)` and `(C, C)` are Nash equilibria but not trembling hand perfect, and
`(B, B)` is the only trembling hand perfect equilibrium. -/
theorem claim_12_5_e :
    IsMixedNE fig248Game (fig248Pure 0 0) ∧ IsMixedNE fig248Game (fig248Pure 2 2) ∧
      ¬IsTHPE fig248Game (fig248Pure 0 0) ∧ ¬IsTHPE fig248Game (fig248Pure 2 2) ∧
      ∀ α, IsTHPE fig248Game α ↔ α = fig248Pure 1 1 := by
  obtain ⟨-, -, -, -, hA, hC⟩ := claim_12_5_f
  have hne : ∀ i, Nonempty (S2 3 3 i) := fun i => by fin_cases i <;> exact ⟨(0 : Fin 3)⟩
  have hB : IsTHPE fig248Game (fig248Pure 1 1) := by
    obtain ⟨β, hβ⟩ := proposition_249_1 fig248Game
    rwa [fig248_eq_of_isTHPE hβ] at hβ
  have hdiff : ∀ a : Fin 3, a ≠ 1 → fig248Pure a a ≠ fig248Pure 1 1 := by
    intro a ha he
    exact ha (degenerate_injective (congrFun he 0))
  refine ⟨hA, hC, fun h => hdiff 0 (by decide) (fig248_eq_of_isTHPE h),
    fun h => hdiff 2 (by decide) (fig248_eq_of_isTHPE h), fun α => ⟨fig248_eq_of_isTHPE, ?_⟩⟩
  rintro rfl
  exact hB

/-! ### Claim 12.5.d: one sequence, not all sequences -/

/-- Player 1's payoffs in our example for claim 12.5.d (rows `T, B, X` are `0, 1, 2`; columns
`L, M, R` are `0, 1, 2`): `T` pays `1` against `M`, `B` pays `1` against `R`, `X` pays `-1`. -/
def thpDU₁ : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]

/-- Player 2's payoffs in the example for claim 12.5.d: identically `0`. -/
def thpDU₂ : Fin 3 → Fin 3 → ℝ := fun _ _ => 0

/-- The game of our example for claim 12.5.d (project 01's two-player table). -/
def thpDGame : NormalForm (Fin 2) (fun _ => Fin 3) := payoffTable thpDU₁ thpDU₂

/-- The profile `(T, L)` of the example for claim 12.5.d. -/
def thpDEq : MixedProfile (fun _ : Fin 2 => Fin 3) := fun _ => degenerate 0

/-- The trembles `εₖ = 1 / (4 (k + 1))`. -/
noncomputable def thpDTremble (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))

theorem thpDTremble_pos (k : ℕ) : 0 < thpDTremble k := by
  unfold thpDTremble
  positivity

theorem thpDTremble_le (k : ℕ) : thpDTremble k ≤ 1 / 4 := by
  unfold thpDTremble
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [k.cast_nonneg (α := ℝ)]

theorem tendsto_thpDTremble : Tendsto thpDTremble atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  unfold thpDTremble
  rw [one_div_mul_one_div]

/-- The completely mixed profiles `((1 - 2εₖ, εₖ, εₖ), (1 - 3εₖ, εₖ, 2εₖ))`. -/
noncomputable def thpDVec (k : ℕ) : Fin 2 → Fin 3 → ℝ :=
  ![![1 - 2 * thpDTremble k, thpDTremble k, thpDTremble k],
    ![1 - 3 * thpDTremble k, thpDTremble k, 2 * thpDTremble k]]

theorem isMixedProfile_thpDVec (k : ℕ) : IsMixedProfile (thpDVec k) := by
  have h := thpDTremble_pos k
  have h' := thpDTremble_le k
  intro i
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases i <;> fin_cases a <;> simp [thpDVec] <;> linarith
  · fin_cases i <;> simp [thpDVec, Fin.sum_univ_three] <;> ring

/-- The sequence `thpDVec` as O&R mixed profiles. -/
noncomputable def thpDSeq (k : ℕ) : MixedProfile (fun _ : Fin 2 => Fin 3) :=
  fun i => ⟨thpDVec k i, isMixedProfile_thpDVec k i⟩

/-- **Claim** (O&R, §12.5.1, p. 248). Definition 248.1 requires each `αᵢ` to be a best response
to *some* sequence of completely mixed profiles converging to `α` (the same sequence for all
players), not to all of them. In our example `thpDGame` (player 1 gets `1` from `(T, M)` and from
`(B, R)`, `-1` from `X`, `0` otherwise; player 2 is indifferent), `(T, L)` is trembling hand
perfect, but `T` is not a best response to any term of the completely mixed sequence
`((1 - 2εₖ, εₖ, εₖ), (1 - 3εₖ, εₖ, 2εₖ)) → (T, L)`. -/
theorem claim_12_5_d :
    IsTHPE thpDGame thpDEq ∧ (∀ k i, IsCompletelyMixedStrategy (thpDSeq k i)) ∧
      Tendsto (fun k => mixedVals (thpDSeq k)) atTop (𝓝 (mixedVals thpDEq)) ∧
      ∀ k, thpDEq 0 ∉ (mixedExtGame thpDGame).bestResponse 0 (others (thpDSeq k) 0) := by
  refine ⟨?_, fun k i a => ?_, ?_, fun k hbr => ?_⟩
  · have htwo : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    refine (proposition_248_2 thpDGame (by decide : (0 : Fin 2) ≠ 1) htwo thpDEq).2
      ⟨(claim_3_1_e _ (fun _ => 0)).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
        fun i t => ?_), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · fin_cases i <;> fin_cases t <;> simp [thpDGame, payoffTable, thpDU₁, thpDU₂, Function.update]
    · rintro ⟨τ, hτ, hdom⟩
      obtain ⟨hle, s, hs⟩ := (mixedWeaklyDominates_iff_pure _ _ _ _).1 hdom
      have hM := hle fun _ => 1
      simp only [mixedPayoff_pureProfile_update_mixed] at hM hs
      have hs3 : τ 0 + τ 1 + τ 2 = 1 := (Fin.sum_univ_three τ).symm.trans hτ.2
      have h1 := hτ.1 1
      have h2 := hτ.1 2
      simp [Fin.sum_univ_three, thpDGame, payoffTable, thpDU₁, thpDEq, pureMixed,
        Function.update] at hM
      have hs' : s = Function.update (fun _ => s 1) 0 (s 0) := by
        funext j
        fin_cases j <;> rfl
      rw [hs'] at hs
      generalize s 1 = b at hs
      fin_cases b <;>
        simp [Fin.sum_univ_three, thpDGame, payoffTable, thpDU₁, thpDEq, pureMixed, Function.update]
          at hs <;> linarith
    · rintro ⟨τ, -, hdom⟩
      obtain ⟨-, s, hs⟩ := (mixedWeaklyDominates_iff_pure _ _ _ _).1 hdom
      simp [mixedPayoff_pureProfile_update_mixed, thpDGame, payoffTable, thpDU₂] at hs
  · have h := thpDTremble_pos k
    have h' := thpDTremble_le k
    fin_cases i <;> fin_cases a <;> simp [thpDSeq, thpDVec] <;> linarith
  · change Tendsto thpDVec atTop (𝓝 fun _ => pureMixed 0)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro a
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_thpDTremble.const_mul 3)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_thpDTremble.const_mul 2)
    fin_cases i <;> fin_cases a <;>
      first
      | simpa [thpDVec, pureMixed] using tendsto_thpDTremble
      | simpa [thpDVec, pureMixed] using h2
      | simpa [thpDVec, pureMixed] using h3
      | simpa [thpDVec, pureMixed] using tendsto_thpDTremble.const_mul 2
  · have h :=
      (mem_bestResponse_mixedExtGame_iff thpDGame (thpDSeq k) 0 (thpDEq 0)).1 hbr (degenerate 1)
    change expectedPayoff (payoffTable thpDU₁ thpDU₂) (update (thpDSeq k) 0 (degenerate 1)) 0 ≤
      expectedPayoff (payoffTable thpDU₁ thpDU₂) (update (thpDSeq k) 0 (degenerate 0)) 0 at h
    rw [expectedPayoff_payoffTable_dev_zero, expectedPayoff_payoffTable_dev_zero] at h
    simp [Fin.sum_univ_three, thpDU₁, thpDSeq, thpDVec] at h
    linarith [thpDTremble_pos k]

/-! ### Figure 249.1 (claim 12.5.h) -/

/-- The payoffs of Figure 249.1, `fig249U i x y z` for player `i` when player 1 chooses row
`x ∈ {T, B}`, player 2 column `y ∈ {L, R}` and player 3 matrix `z ∈ {ℓ, r}` (each `0, 1`). -/
def fig249U : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![![1, 1], ![1, 0]], ![![1, 0], ![0, 1]]],
    ![![![1, 1], ![0, 0]], ![![1, 1], ![0, 0]]],
    ![![![1, 0], ![1, 0]], ![![1, 0], ![1, 0]]]]

/-- **Figure 249.1** (O&R, p. 249). A three-player game. -/
def fig249Game : NormalForm (Fin 3) (fun _ => Fin 2) where
  payoff i s := fig249U i (s 0) (s 1) (s 2)

/-- Figure 249.1 is van Damme's game of MWG Exercise 8.F.2 (`T, B` = `U, D`; `ℓ, r` =
`B₁, B₂`). -/
theorem fig249Game_eq_vanDamme : fig249Game = vanDamme := by
  unfold fig249Game vanDamme
  congr 1
  funext i s
  generalize s 0 = x
  generalize s 1 = y
  generalize s 2 = z
  fin_cases i <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [fig249U, vdU₁]

/-- The profile `(B, L, ℓ)` of Figure 249.1. -/
def fig249BLl : MixedProfile (fun _ : Fin 3 => Fin 2) := fun i => degenerate (p3 1 0 0 i)

/-- Figure 249.1: player 1's payoff to `T` minus her payoff to `B` is `q + r - 3qr`, where `q`
and `r` are the probabilities that players 2 and 3 assign to `R` and `r`. -/
theorem fig249_payoff_diff (α : MixedProfile (fun _ : Fin 3 => Fin 2)) :
    expectedPayoff fig249Game (update α 0 (degenerate 0)) 0 -
        expectedPayoff fig249Game (update α 0 (degenerate 1)) 0 =
      (α 1).1 1 + (α 2).1 1 - 3 * ((α 1).1 1 * (α 2).1 1) := by
  have h1 : (α 1).1 0 + (α 1).1 1 = 1 := (Fin.sum_univ_two _).symm.trans (α 1).2.2
  have h2 : (α 2).1 0 + (α 2).1 1 = 1 := (Fin.sum_univ_two _).symm.trans (α 2).2.2
  rw [expectedPayoff_update, expectedPayoff_update, fig249Game_eq_vanDamme, degenerate_val,
    degenerate_val, mixedPayoff_three, mixedPayoff_three]
  simp [Fin.sum_univ_two, vanDamme, p3, vdU₁, mixedVals]
  linear_combination (α 2).1 1 * h1 + (α 1).1 1 * h2

/-- **Claim** (O&R, §12.5.1, p. 249). Proposition 248.2 fails for three players: in Figure 249.1,
`(B, L, ℓ)` is a Nash equilibrium in which no player's action is weakly dominated
(Definition 62.1), but it is not trembling hand perfect: player 1's payoff to `T` exceeds her
payoff to `B` whenever players 2 and 3 assign small enough positive probabilities `q`, `r` to `R`
and `r` (`0 < q, r < 1/3`). -/
theorem claim_12_5_h :
    IsMixedNE fig249Game fig249BLl ∧ ¬IsWeaklyDominated fig249Game 0 (1 : Fin 2) ∧
      ¬IsWeaklyDominated fig249Game 1 (0 : Fin 2) ∧ ¬IsWeaklyDominated fig249Game 2 (0 : Fin 2) ∧
      ¬IsTHPE fig249Game fig249BLl ∧
      ∀ α : MixedProfile (fun _ : Fin 3 => Fin 2), 0 < (α 1).1 1 → (α 1).1 1 < 1 / 3 →
        0 < (α 2).1 1 → (α 2).1 1 < 1 / 3 →
        expectedPayoff fig249Game (update α 0 (degenerate 1)) 0 <
          expectedPayoff fig249Game (update α 0 (degenerate 0)) 0 := by
  obtain ⟨u0, u1, u2⟩ := exercise_8_F_2_undominated
  refine ⟨?_, ?_, ?_, ?_, ?_, fun α hq hq' hr hr' => ?_⟩
  · rw [fig249Game_eq_vanDamme]
    exact (claim_3_1_e _ _).1 ((StrategicGame.isNashEquilibrium_ofPayoff_iff _ _).2
      exercise_8_F_2_nash.1)
  · rwa [fig249Game_eq_vanDamme, isWeaklyDominated_iff_mixedWeaklyDominated]
  · rwa [fig249Game_eq_vanDamme, isWeaklyDominated_iff_mixedWeaklyDominated]
  · rwa [fig249Game_eq_vanDamme, isWeaklyDominated_iff_mixedWeaklyDominated]
  · rw [isTHPE_iff_isTHP, fig249Game_eq_vanDamme]
    unfold fig249BLl
    rw [mixedVals_degenerate]
    exact exercise_8_F_2
  · have h := fig249_payoff_diff α
    nlinarith [mul_pos hq hr]

end OR.SequentialEquilibrium
