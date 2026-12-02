/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import ORMixedCorrelatedEvolutionary.MixedExtension

/-!
# Correlated equilibrium

Osborne and Rubinstein, *A Course in Game Theory*, Chapter 3, §3.3 (pp. 44-48): Definition 45.1,
Propositions 45.3, 46.2 and 47.1, and the claims of pp. 45-47. The examples (Examples 46.1 and
46.3, Exercise 48.1, the claims of pp. 44-45 and 48) are in `CorrelatedExamples.lean`.

* **Information partitions.** Partitions are project 01's `IsPartitionOf` (O&R's partitions,
  §1.7), used literally as in Definition 45.1; a function `f : Ω → X` is measurable for the
  partition `P` (`IsInfoMeasurable P f`) iff it is constant on every cell of `P`.
* **Definition 45.1.** `CorrelatedStructure ι Ω A` is the data `⟨(Ω, π), (𝒫ᵢ), (σᵢ)⟩`: a finite
  set `Ω` of states (`[Fintype Ω]`), a probability vector `π` on `Ω` (`MixedStrategy Ω`, as for
  mixed strategies), a partition `𝒫ᵢ` of `Ω` for each player and a strategy `σᵢ : Ω → Aᵢ` that is
  `𝒫ᵢ`-measurable. `S.IsCE N` is inequality (45.2) for every `𝒫ᵢ`-measurable `τᵢ`. The game
  `N : NormalForm ι A` is arbitrary (any players, any action sets). `IsCEPayoffProfile N v`: `v`
  is the payoff profile of some correlated equilibrium (with `Ω : Type`; correlated equilibria
  can be moved along bijections of the state space, `isCE_comap`, so this loses nothing:
  `isCEPayoffProfile_of_isCE`).
* **Claims of p. 45.** (45.2) is equivalent to optimality of `σᵢ(ω)` given player `i`'s
  information at every state of positive probability (`claim_3_3_d`).
* **Proposition 45.3.** A mixed strategy Nash equilibrium `α` of a finite game gives the
  correlated equilibrium on `Ω = A` with `π(a) = Πⱼ αⱼ(aⱼ)`, `𝒫ᵢ = {{a : aᵢ = bᵢ}}` and
  `σᵢ(a) = aᵢ`, whose marginal distributions are the `αᵢ` (`proposition_45_3`).
* **Proposition 46.2.** A convex combination of correlated equilibrium payoff profiles is a
  correlated equilibrium payoff profile (`proposition_46_2`, via the mixture structure
  `CorrelatedStructure.mixture` on `Σ k, Ωₖ`; any game).
* **Proposition 47.1.** The canonical structure `canonical (S.outcomeDist)` on `Ω' = A`, with
  `π' = σ_*π`, is a correlated equilibrium with the same outcome distribution
  (`proposition_47_1`). The book's proof only defines the structure; the incentive argument is
  supplied here: the outcome distribution of a correlated equilibrium satisfies the *obedience
  constraints* (`obedient_outcomeDist`), and the canonical structure on `μ` is a correlated
  equilibrium iff `μ` is obedient (`isCE_canonical_iff`).
* **Claim of p. 47.** The correlated equilibrium payoff profiles of a finite game are the payoff
  profiles of the obedient distributions on `A` (`claim_3_3_e`).
-/

namespace OR.MixedCorrelatedEvolutionary

open MWG.NoncooperativeGames MWG.SimultaneousMoveGames OR.StrategicGames Function

/-! ### Information partitions (Definition 45.1) -/

/-- A function `f : Ω → X` is *measurable with respect to the partition* `P` of `Ω` if it is
constant on every cell: `f(ω) = f(ω')` whenever `ω, ω' ∈ P` for some `P ∈ 𝒫` (O&R,
Definition 45.1, p. 45). -/
def IsInfoMeasurable {Ω X : Type*} (P : Set (Set Ω)) (f : Ω → X) : Prop :=
  ∀ B ∈ P, ∀ ω ∈ B, ∀ ω' ∈ B, f ω = f ω'

/-- Every state lies in a cell of a partition. -/
theorem partition_exists_mem {Ω : Type*} {P : Set (Set Ω)} (hP : IsPartitionOf P) (ω : Ω) :
    ∃ B ∈ P, ω ∈ B :=
  Set.mem_sUnion.mp (hP.2 ▸ Set.mem_univ ω)

/-- Two cells of a partition that share a state are equal. -/
theorem partition_eq_of_mem {Ω : Type*} {P : Set (Set Ω)} (hP : IsPartitionOf P) {B D : Set Ω}
    (hB : B ∈ P) (hD : D ∈ P) {ω : Ω} (hωB : ω ∈ B) (hωD : ω ∈ D) : B = D := by
  by_contra hne
  exact Set.disjoint_left.mp (hP.1 B hB D hD hne) hωB hωD

/-- A function composed with a measurable function is measurable. -/
theorem IsInfoMeasurable.comp {Ω X Y : Type*} {P : Set (Set Ω)} {f : Ω → X}
    (hf : IsInfoMeasurable P f) (g : X → Y) : IsInfoMeasurable P (g ∘ f) :=
  fun B hB ω hω ω' hω' => congrArg g (hf B hB ω hω ω' hω')

/-! ### Definition 45.1 -/

/-- **Definition 45.1** (O&R, p. 45), the data. A *correlated structure* for a strategic game
`⟨N, (Aᵢ), (uᵢ)⟩` consists of a finite probability space `(Ω, π)` (`π` a probability vector on
the finite set `Ω`), for each player `i` a partition `𝒫ᵢ` of `Ω` (player `i`'s information
partition) and for each player `i` a function `σᵢ : Ω → Aᵢ` (player `i`'s strategy) with
`σᵢ(ω) = σᵢ(ω')` whenever `ω, ω'` lie in the same cell of `𝒫ᵢ`. -/
structure CorrelatedStructure (ι Ω : Type*) [Fintype Ω] (A : ι → Type*) where
  /-- The probability `π` on the finite set of states. -/
  prob : MixedStrategy Ω
  /-- Player `i`'s information partition `𝒫ᵢ`. -/
  info : ι → Set (Set Ω)
  /-- Each `𝒫ᵢ` is a partition of `Ω`. -/
  isPartition : ∀ i, IsPartitionOf (info i)
  /-- Player `i`'s strategy `σᵢ : Ω → Aᵢ`. -/
  strategy : (i : ι) → Ω → A i
  /-- `σᵢ` is constant on every cell of `𝒫ᵢ`. -/
  measurable : ∀ i, IsInfoMeasurable (info i) (strategy i)

namespace CorrelatedStructure

variable {ι Ω : Type*} [Fintype Ω] {A : ι → Type*}

/-- The action profile `σ(ω) = (σⱼ(ω))_{j ∈ N}` in state `ω`. -/
def outcome (S : CorrelatedStructure ι Ω A) (ω : Ω) : Profile A := fun j => S.strategy j ω

/-- Player `i`'s expected payoff `Σ_ω π(ω) uᵢ(σ(ω))` (the left-hand side of (45.2)). -/
noncomputable def payoff (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι) : ℝ :=
  ∑ ω, S.prob.1 ω * N.payoff i (S.outcome ω)

variable [DecidableEq ι]

/-- Player `i`'s expected payoff `Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), τᵢ(ω))` when he uses `τᵢ` and the others
use `σ₋ᵢ` (the right-hand side of (45.2)). -/
noncomputable def devPayoff (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι)
    (τ : Ω → A i) : ℝ :=
  ∑ ω, S.prob.1 ω * N.payoff i (update (S.outcome ω) i (τ ω))

/-- **Definition 45.1** (O&R, p. 45). A *correlated equilibrium*: for every player `i` and every
strategy `τᵢ : Ω → Aᵢ` of player `i` (a `𝒫ᵢ`-measurable function), inequality (45.2)
`Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), σᵢ(ω)) ≥ Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), τᵢ(ω))` holds. -/
def IsCE (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) : Prop :=
  ∀ i (τ : Ω → A i), IsInfoMeasurable (S.info i) τ → S.devPayoff N i τ ≤ S.payoff N i

/-- `(σ₋ᵢ(ω), σᵢ(ω)) = σ(ω)`. -/
theorem update_outcome_self (S : CorrelatedStructure ι Ω A) (i : ι) (ω : Ω) :
    update (S.outcome ω) i (S.strategy i ω) = S.outcome ω :=
  update_eq_self i (S.outcome ω)

/-- Using `σᵢ` itself gives the equilibrium payoff. -/
theorem devPayoff_self (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι) :
    S.devPayoff N i (S.strategy i) = S.payoff N i := by
  simp only [devPayoff, payoff, update_outcome_self]

/-- **Definition 45.1** (O&R, p. 45), inequality (45.2) as printed: for every player `i` and
every `𝒫ᵢ`-measurable `τᵢ`,
`Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), σᵢ(ω)) ≥ Σ_ω π(ω) uᵢ(σ₋ᵢ(ω), τᵢ(ω))`. -/
theorem definition_45_1 (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) :
    S.IsCE N ↔ ∀ i (τ : Ω → A i), IsInfoMeasurable (S.info i) τ →
      ∑ ω, S.prob.1 ω * N.payoff i (update (S.outcome ω) i (τ ω)) ≤
        ∑ ω, S.prob.1 ω * N.payoff i (update (S.outcome ω) i (S.strategy i ω)) := by
  simp only [update_outcome_self]
  rfl

end CorrelatedStructure

/-- A *correlated equilibrium payoff profile* of `N`: the payoff profile
`(Σ_ω π(ω) uᵢ(σ(ω)))_{i ∈ N}` of some correlated equilibrium (O&R, p. 46). -/
def IsCEPayoffProfile {ι : Type*} {A : ι → Type*} [DecidableEq ι] (N : NormalForm ι A)
    (v : ι → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (S : CorrelatedStructure ι Ω A), S.IsCE N ∧ ∀ i, S.payoff N i = v i

namespace CorrelatedStructure

variable {ι Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {A : ι → Type*}

/-! ### Relabelling the states -/

/-- The structure `S` with its states relabelled along a bijection `e : Ω' ≃ Ω`. -/
def comap (S : CorrelatedStructure ι Ω A) (e : Ω' ≃ Ω) : CorrelatedStructure ι Ω' A where
  prob := ⟨fun ω => S.prob.1 (e ω), fun ω => S.prob.2.1 (e ω), by
    rw [e.sum_comp (fun ω => S.prob.1 ω)]
    exact S.prob.2.2⟩
  info i := {B | ∃ C ∈ S.info i, B = e ⁻¹' C}
  isPartition i := by
    refine ⟨?_, Set.eq_univ_of_forall fun ω => ?_⟩
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
      exact ((S.isPartition i).1 C hC D hD fun h => hne (h ▸ rfl)).preimage e
    · obtain ⟨C, hC, hω⟩ := partition_exists_mem (S.isPartition i) (e ω)
      exact Set.mem_sUnion.mpr ⟨e ⁻¹' C, ⟨C, hC, rfl⟩, hω⟩
  strategy i ω := S.strategy i (e ω)
  measurable i := by
    rintro _ ⟨C, hC, rfl⟩ ω hω ω' hω'
    exact S.measurable i C hC _ hω _ hω'

/-- Relabelling the states does not change the payoffs. -/
theorem payoff_comap (S : CorrelatedStructure ι Ω A) (e : Ω' ≃ Ω) (N : NormalForm ι A)
    (i : ι) : (S.comap e).payoff N i = S.payoff N i :=
  e.sum_comp (fun ω => S.prob.1 ω * N.payoff i (S.outcome ω))

/-- Relabelling the states of a correlated equilibrium gives a correlated equilibrium. -/
theorem isCE_comap [DecidableEq ι] {S : CorrelatedStructure ι Ω A} {N : NormalForm ι A}
    (h : S.IsCE N) (e : Ω' ≃ Ω) : (S.comap e).IsCE N := by
  intro i τ hτ
  have hτ' : IsInfoMeasurable (S.info i) (τ ∘ e.symm) := by
    intro C hC ω hω ω' hω'
    refine hτ (e ⁻¹' C) ⟨C, hC, rfl⟩ (e.symm ω) ?_ (e.symm ω') ?_ <;>
      simpa only [Set.mem_preimage, Equiv.apply_symm_apply]
  have hle := h i (τ ∘ e.symm) hτ'
  rw [payoff_comap]
  refine le_of_eq_of_le ?_ hle
  rw [devPayoff, devPayoff, ← e.sum_comp]
  simp only [comp_apply, Equiv.symm_apply_apply]
  rfl

end CorrelatedStructure

/-- Every correlated equilibrium (on any finite set of states) yields a correlated equilibrium
payoff profile (relabel the states by `Fin n`). -/
theorem isCEPayoffProfile_of_isCE {ι Ω : Type*} [Fintype Ω] {A : ι → Type*} [DecidableEq ι]
    {N : NormalForm ι A} {S : CorrelatedStructure ι Ω A} (h : S.IsCE N) :
    IsCEPayoffProfile N (S.payoff N) :=
  ⟨Fin (Fintype.card Ω), inferInstance, S.comap (Fintype.equivFin Ω).symm,
    CorrelatedStructure.isCE_comap h _, fun i => CorrelatedStructure.payoff_comap _ _ N i⟩

/-! ### Optimality given the information (p. 45) -/

open Classical in
/-- **Claim** (O&R, §3.3, p. 45). Inequality (45.2) for player `i` is equivalent to the
requirement that for every state `ω` with `π(ω) > 0` the action `σᵢ(ω)` is optimal given the
other players' strategies and player `i`'s knowledge `Pᵢ(ω)` (the cell `B ∋ ω`): it maximizes
`x ↦ Σ_{ω' ∈ Pᵢ(ω)} π(ω') uᵢ(σ₋ᵢ(ω'), x)`, the expected payoff conditional on `Pᵢ(ω)` times the
positive number `π(Pᵢ(ω))`. -/
theorem claim_3_3_d {ι Ω : Type*} [Fintype Ω] {A : ι → Type*} [DecidableEq ι]
    (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A) (i : ι) :
    (∀ τ : Ω → A i, IsInfoMeasurable (S.info i) τ → S.devPayoff N i τ ≤ S.payoff N i) ↔
      ∀ B ∈ S.info i, ∀ ω ∈ B, 0 < S.prob.1 ω → ∀ x : A i,
        ∑ ω' ∈ Finset.univ.filter (· ∈ B), S.prob.1 ω' * N.payoff i (update (S.outcome ω') i x) ≤
          ∑ ω' ∈ Finset.univ.filter (· ∈ B),
            S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (S.strategy i ω)) := by
  have hP := S.isPartition i
  -- on the cell `B ∋ ω`, `(σ₋ᵢ(ω'), σᵢ(ω)) = σ(ω')`
  have hcell : ∀ B ∈ S.info i, ∀ ω ∈ B, ∀ ω' ∈ Finset.univ.filter (· ∈ B),
      update (S.outcome ω') i (S.strategy i ω) = S.outcome ω' := by
    intro B hB ω hω ω' hω'
    rw [S.measurable i B hB ω hω ω' (Finset.mem_filter.mp hω').2]
    exact S.update_outcome_self i ω'
  constructor
  · intro h B hB ω hω _ x
    have hR : ∑ ω' ∈ Finset.univ.filter (· ∈ B),
        S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (S.strategy i ω)) =
          ∑ ω' ∈ Finset.univ.filter (· ∈ B), S.prob.1 ω' * N.payoff i (S.outcome ω') :=
      Finset.sum_congr rfl fun ω' hω' => by rw [hcell B hB ω hω ω' hω']
    rw [hR]
    set τ : Ω → A i := fun ω' => if ω' ∈ B then x else S.strategy i ω' with hτdef
    have hτ : IsInfoMeasurable (S.info i) τ := by
      intro C hC ω₁ h₁ ω₂ h₂
      by_cases hCB : C = B
      · subst hCB
        simp only [hτdef, h₁, h₂, ↓reduceIte]
      · have n₁ : ω₁ ∉ B := fun hm => hCB (partition_eq_of_mem hP hC hB h₁ hm)
        have n₂ : ω₂ ∉ B := fun hm => hCB (partition_eq_of_mem hP hC hB h₂ hm)
        simp only [hτdef, n₁, n₂, ↓reduceIte]
        exact S.measurable i C hC ω₁ h₁ ω₂ h₂
    have hle := h τ hτ
    rw [CorrelatedStructure.devPayoff, CorrelatedStructure.payoff,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)] at hle
    have h1 : ∑ ω' ∈ Finset.univ.filter (· ∈ B),
        S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (τ ω')) =
          ∑ ω' ∈ Finset.univ.filter (· ∈ B),
            S.prob.1 ω' * N.payoff i (update (S.outcome ω') i x) :=
      Finset.sum_congr rfl fun ω' hω' => by
        simp only [hτdef, (Finset.mem_filter.mp hω').2, ↓reduceIte]
    have h2 : ∑ ω' ∈ Finset.univ.filter (fun ω' => ¬ω' ∈ B),
        S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (τ ω')) =
          ∑ ω' ∈ Finset.univ.filter (fun ω' => ¬ω' ∈ B),
            S.prob.1 ω' * N.payoff i (S.outcome ω') :=
      Finset.sum_congr rfl fun ω' hω' => by
        simp only [hτdef, (Finset.mem_filter.mp hω').2, ↓reduceIte, S.update_outcome_self]
    rw [h1, h2] at hle
    linarith
  · intro h τ hτ
    choose c hcP hcmem using partition_exists_mem hP
    have hiff : ∀ ω ω', ω' ∈ c ω ↔ c ω' = c ω := fun ω ω' =>
      ⟨fun hm => partition_eq_of_mem hP (hcP ω') (hcP ω) (hcmem ω') hm,
        fun he => he ▸ hcmem ω'⟩
    rw [← sub_nonneg, CorrelatedStructure.devPayoff, CorrelatedStructure.payoff,
      ← Finset.sum_sub_distrib,
      ← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ.image c)
        (fun ω _ => Finset.mem_image_of_mem c (Finset.mem_univ ω))]
    refine Finset.sum_nonneg fun B hB => ?_
    obtain ⟨ω₁, -, rfl⟩ := Finset.mem_image.mp hB
    have hfilt : Finset.univ.filter (fun ω => c ω = c ω₁) = Finset.univ.filter (· ∈ c ω₁) :=
      Finset.filter_congr fun ω _ => (hiff ω₁ ω).symm
    rw [hfilt]
    by_cases hpos : ∃ ω₀ ∈ c ω₁, 0 < S.prob.1 ω₀
    · obtain ⟨ω₀, hω₀, hπ⟩ := hpos
      have hle := h (c ω₁) (hcP ω₁) ω₀ hω₀ hπ (τ ω₁)
      have hR : ∑ ω' ∈ Finset.univ.filter (· ∈ c ω₁),
          S.prob.1 ω' * N.payoff i (update (S.outcome ω') i (S.strategy i ω₀)) =
            ∑ ω' ∈ Finset.univ.filter (· ∈ c ω₁), S.prob.1 ω' * N.payoff i (S.outcome ω') :=
        Finset.sum_congr rfl fun ω' hω' => by rw [hcell (c ω₁) (hcP ω₁) ω₀ hω₀ ω' hω']
      rw [hR] at hle
      rw [Finset.sum_sub_distrib, sub_nonneg]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun ω' hω' => ?_) hle
      rw [hτ (c ω₁) (hcP ω₁) ω' (Finset.mem_filter.mp hω').2 ω₁ (hcmem ω₁)]
    · simp only [not_exists, not_and, not_lt] at hpos
      refine Finset.sum_nonneg fun ω' hω' => ?_
      have h0 : S.prob.1 ω' = 0 :=
        le_antisymm (hpos ω' (Finset.mem_filter.mp hω').2) (S.prob.2.1 ω')
      simp [h0]

/-! ### Proposition 46.2: convex combinations -/

namespace CorrelatedStructure

variable {ι κ : Type*} [Fintype κ] {Ω : κ → Type*} [∀ k, Fintype (Ω k)] {A : ι → Type*}

/-- The correlated structure of the proof of Proposition 46.2 (O&R, p. 46): the states are the
disjoint union `Ω = ⊔ₖ Ωᵏ` (`Σ k, Ωₖ`), `π(ω) = λₖ πᵏ(ω)` for `ω ∈ Ωᵏ`, `𝒫ᵢ = ∪ₖ 𝒫ᵢᵏ` and
`σᵢ = σᵢᵏ` on `Ωᵏ`. -/
def mixture (lam : MixedStrategy κ) (S : ∀ k, CorrelatedStructure ι (Ω k) A) :
    CorrelatedStructure ι (Σ k, Ω k) A where
  prob := ⟨fun x => lam.1 x.1 * (S x.1).prob.1 x.2,
    fun x => mul_nonneg (lam.2.1 x.1) ((S x.1).prob.2.1 x.2), by
      rw [Fintype.sum_sigma]
      simp only [← Finset.mul_sum, (S _).prob.2.2, mul_one]
      exact lam.2.2⟩
  info i := {B | ∃ k, ∃ C ∈ (S k).info i, B = Sigma.mk k '' C}
  isPartition i := by
    refine ⟨?_, Set.eq_univ_of_forall fun x => ?_⟩
    · rintro _ ⟨k, C, hC, rfl⟩ _ ⟨k', C', hC', rfl⟩ hne
      rw [Set.disjoint_left]
      rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := eq_of_heq h2
      have hCC : C ≠ C' := fun h => hne (h ▸ rfl)
      exact Set.disjoint_left.mp (((S _).isPartition i).1 C hC C' hC' hCC) hc hc'
    · obtain ⟨C, hC, hx⟩ := partition_exists_mem ((S x.1).isPartition i) x.2
      exact Set.mem_sUnion.mpr ⟨Sigma.mk x.1 '' C, ⟨x.1, C, hC, rfl⟩, x.2, hx, rfl⟩
  strategy i x := (S x.1).strategy i x.2
  measurable i := by
    rintro _ ⟨k, C, hC, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    exact (S k).measurable i C hC c hc c' hc'

/-- The payoff of the mixture is `Σₖ λₖ uᵏ`. -/
theorem payoff_mixture (lam : MixedStrategy κ) (S : ∀ k, CorrelatedStructure ι (Ω k) A)
    (N : NormalForm ι A) (i : ι) :
    (mixture lam S).payoff N i = ∑ k, lam.1 k * (S k).payoff N i := by
  simp only [payoff, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
  exact mul_assoc _ _ _

/-- The mixture of correlated equilibria is a correlated equilibrium. -/
theorem isCE_mixture [DecidableEq ι] {N : NormalForm ι A} (lam : MixedStrategy κ)
    {S : ∀ k, CorrelatedStructure ι (Ω k) A} (h : ∀ k, (S k).IsCE N) :
    (mixture lam S).IsCE N := by
  intro i τ hτ
  have hτk : ∀ k, IsInfoMeasurable ((S k).info i) fun ω => τ ⟨k, ω⟩ := by
    intro k C hC ω hω ω' hω'
    exact hτ _ ⟨k, C, hC, rfl⟩ _ ⟨ω, hω, rfl⟩ _ ⟨ω', hω', rfl⟩
  have hdev : (mixture lam S).devPayoff N i τ =
      ∑ k, lam.1 k * (S k).devPayoff N i fun ω => τ ⟨k, ω⟩ := by
    simp only [devPayoff, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω _ => ?_
    exact mul_assoc _ _ _
  rw [hdev, payoff_mixture]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h k i _ (hτk k)) (lam.2.1 k)

end CorrelatedStructure

/-- **Proposition 46.2** (O&R, p. 46). Let `G = ⟨N, (Aᵢ), (uᵢ)⟩` be a strategic game (arbitrary
players and actions). Any convex combination `Σₖ λₖ uᵏ` (`λ` a probability vector on a finite
index set) of correlated equilibrium payoff profiles `uᵏ` of `G` is a correlated equilibrium
payoff profile of `G`. -/
theorem proposition_46_2 {ι : Type*} {A : ι → Type*} [DecidableEq ι] {N : NormalForm ι A}
    {κ : Type} [Fintype κ] (lam : MixedStrategy κ) (v : κ → ι → ℝ)
    (hv : ∀ k, IsCEPayoffProfile N (v k)) :
    IsCEPayoffProfile N fun i => ∑ k, lam.1 k * v k i := by
  choose Ω hΩ S hS hpay using hv
  refine ⟨Σ k, Ω k, inferInstance, CorrelatedStructure.mixture lam S,
    CorrelatedStructure.isCE_mixture lam hS, fun i => ?_⟩
  rw [CorrelatedStructure.payoff_mixture]
  simp only [hpay]

/-- **Proposition 46.2** (O&R, p. 46), geometric form: the set of correlated equilibrium payoff
profiles of a strategic game is convex. -/
theorem proposition_46_2_convex {ι : Type*} {A : ι → Type*} [DecidableEq ι]
    (N : NormalForm ι A) : Convex ℝ {v | IsCEPayoffProfile N v} := by
  intro x hx y hy a b ha hb hab
  have h := proposition_46_2 (N := N)
    ⟨![a, b], fun k => by fin_cases k <;> simpa, by simp [Fin.sum_univ_two, hab]⟩ ![x, y]
    (fun k => by fin_cases k <;> assumption)
  change IsCEPayoffProfile N (a • x + b • y)
  convert h using 1
  funext i
  simp [Fin.sum_univ_two]

/-! ### Finite games: outcome distributions, the canonical structure, obedience -/

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

namespace CorrelatedStructure

variable {Ω : Type*} [Fintype Ω]

/-- The distribution `σ_*π` over outcomes induced by a correlated structure:
`a ↦ π({ω ∈ Ω : σ(ω) = a})` (O&R, p. 47). -/
noncomputable def outcomeDist (S : CorrelatedStructure ι Ω A) : MixedStrategy (Profile A) :=
  ⟨fun a => ∑ ω, if S.outcome ω = a then S.prob.1 ω else 0,
    fun a => Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact S.prob.2.1 ω
      · exact le_rfl, by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact S.prob.2.2⟩

/-- `σ_*π(a) = π({ω : σ(ω) = a})`. -/
theorem outcomeDist_apply (S : CorrelatedStructure ι Ω A) (a : Profile A) :
    S.outcomeDist.1 a = ∑ ω ∈ Finset.univ.filter (fun ω => S.outcome ω = a), S.prob.1 ω := by
  rw [Finset.sum_filter]
  rfl

/-- Change of variables: `Σ_a σ_*π(a) F(a) = Σ_ω π(ω) F(σ(ω))`. -/
theorem sum_outcomeDist_mul (S : CorrelatedStructure ι Ω A) (F : Profile A → ℝ) :
    ∑ a, S.outcomeDist.1 a * F a = ∑ ω, S.prob.1 ω * F (S.outcome ω) := by
  simp only [outcomeDist, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The payoffs of a correlated structure depend only on its outcome distribution. -/
theorem payoff_eq_sum_outcomeDist (S : CorrelatedStructure ι Ω A) (N : NormalForm ι A)
    (i : ι) : S.payoff N i = ∑ a, S.outcomeDist.1 a * N.payoff i a :=
  (S.sum_outcomeDist_mul (N.payoff i)).symm

/-- Player `i`'s marginal distribution `bᵢ ↦ π({ω : σᵢ(ω) = bᵢ})` (the distribution on `Aᵢ`
induced by `σᵢ`, O&R, p. 45). -/
noncomputable def marginal (S : CorrelatedStructure ι Ω A) (i : ι) (b : A i) : ℝ :=
  ∑ ω, if S.strategy i ω = b then S.prob.1 ω else 0

end CorrelatedStructure

/-- The canonical correlated structure on `Ω = A` (O&R, Propositions 45.3 and 47.1): the
probability `μ` on outcomes, player `i`'s partition `{{a ∈ A : aᵢ = bᵢ} : bᵢ ∈ Aᵢ}` (he is told
his own component) and `σᵢ(a) = aᵢ`. -/
def canonical (μ : MixedStrategy (Profile A)) : CorrelatedStructure ι (Profile A) A where
  prob := μ
  info i := Set.range fun b : A i => {a : Profile A | a i = b}
  isPartition i := by
    refine ⟨?_, Set.eq_univ_of_forall fun a => Set.mem_sUnion.mpr ⟨_, ⟨a i, rfl⟩, rfl⟩⟩
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne
    rw [Set.disjoint_left]
    intro a (ha : a i = b) (ha' : a i = b')
    exact hne (by rw [← ha, ← ha'])
  strategy i a := a i
  measurable i := by
    rintro _ ⟨b, rfl⟩ x (hx : x i = b) y (hy : y i = b)
    exact hx.trans hy.symm

omit [∀ i, DecidableEq (A i)] in
@[simp] theorem canonical_prob (μ : MixedStrategy (Profile A)) : (canonical μ).prob = μ := rfl

omit [∀ i, DecidableEq (A i)] in
@[simp] theorem canonical_outcome (μ : MixedStrategy (Profile A)) (a : Profile A) :
    (canonical μ).outcome a = a := rfl

/-- The canonical structure on `μ` induces the outcome distribution `μ`. -/
theorem outcomeDist_canonical (μ : MixedStrategy (Profile A)) :
    (canonical μ).outcomeDist = μ := by
  refine Subtype.ext (funext fun a => ?_)
  change (∑ ω, if ω = a then μ.1 ω else 0) = μ.1 a
  simp

/-- The *obedience constraints* on a distribution `μ` over outcomes: for every player `i` and
actions `bᵢ, cᵢ`, `Σ_{a : aᵢ = bᵢ} μ(a) uᵢ(a₋ᵢ, cᵢ) ≤ Σ_{a : aᵢ = bᵢ} μ(a) uᵢ(a)`: a player
told to play `bᵢ` does not gain by playing `cᵢ` instead (the standard form of correlated
equilibrium on `Ω = A`; not printed in O&R). -/
def IsObedient (N : NormalForm ι A) (μ : MixedStrategy (Profile A)) : Prop :=
  ∀ i (b c : A i),
    ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), μ.1 a * N.payoff i (update a i c) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), μ.1 a * N.payoff i a

/-- The canonical structure on `μ` is a correlated equilibrium iff `μ` satisfies the obedience
constraints. -/
theorem isCE_canonical_iff (N : NormalForm ι A) (μ : MixedStrategy (Profile A)) :
    (canonical μ).IsCE N ↔ IsObedient N μ := by
  constructor
  · intro h i b c
    set τ : Profile A → A i := fun a => if a i = b then c else a i with hτdef
    have hτ : IsInfoMeasurable ((canonical μ).info i) τ := by
      rintro _ ⟨b', rfl⟩ x (hx : x i = b') y (hy : y i = b')
      simp only [hτdef, hx, hy]
    have hle := h i τ hτ
    simp only [CorrelatedStructure.devPayoff, CorrelatedStructure.payoff, canonical_outcome]
      at hle
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Profile A => a i = b),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Profile A => a i = b)] at hle
    have h1 : ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b),
        (canonical μ).prob.1 a * N.payoff i (update a i (τ a)) =
          ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b),
            μ.1 a * N.payoff i (update a i c) :=
      Finset.sum_congr rfl fun a ha => by
        simp only [hτdef, (Finset.mem_filter.mp ha).2, ↓reduceIte]
        rfl
    have h2 : ∑ a ∈ Finset.univ.filter (fun a : Profile A => ¬a i = b),
        (canonical μ).prob.1 a * N.payoff i (update a i (τ a)) =
          ∑ a ∈ Finset.univ.filter (fun a : Profile A => ¬a i = b),
            (canonical μ).prob.1 a * N.payoff i a :=
      Finset.sum_congr rfl fun a ha => by
        simp only [hτdef, (Finset.mem_filter.mp ha).2, ↓reduceIte, update_eq_self]
    rw [h1, h2] at hle
    simp only [canonical_prob] at hle
    linarith
  · intro h i τ hτ
    simp only [CorrelatedStructure.devPayoff, CorrelatedStructure.payoff, canonical_outcome]
    rw [← Finset.sum_fiberwise Finset.univ (fun a : Profile A => a i),
      ← Finset.sum_fiberwise Finset.univ (fun a : Profile A => a i)]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : ∃ a₀ : Profile A, a₀ i = b
    · obtain ⟨a₀, ha₀⟩ := hb
      refine le_of_eq_of_le (Finset.sum_congr rfl fun a ha => ?_) (h i b (τ a₀))
      rw [hτ _ ⟨b, rfl⟩ a (Finset.mem_filter.mp ha).2 a₀ ha₀]
      rfl
    · simp only [not_exists] at hb
      rw [Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hb a),
        Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (hb a)]

/-- The outcome distribution of a correlated equilibrium satisfies the obedience constraints:
sum (45.2) for the deviation "play `cᵢ` whenever `σᵢ` says `bᵢ`", which is `𝒫ᵢ`-measurable
because `σᵢ` is. -/
theorem obedient_outcomeDist {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : CorrelatedStructure ι Ω A} (h : S.IsCE N) : IsObedient N S.outcomeDist := by
  intro i b c
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [← mul_ite_zero]
  rw [S.sum_outcomeDist_mul, S.sum_outcomeDist_mul]
  set τ : Ω → A i := fun ω => if S.strategy i ω = b then c else S.strategy i ω with hτdef
  have hτ : IsInfoMeasurable (S.info i) τ := by
    intro B hB ω hω ω' hω'
    simp only [hτdef, S.measurable i B hB ω hω ω' hω']
  have hle := h i τ hτ
  have hdev : S.devPayoff N i τ =
      (∑ ω, S.prob.1 ω * if S.outcome ω i = b then N.payoff i (update (S.outcome ω) i c) else 0)
        + ∑ ω, S.prob.1 ω * if S.outcome ω i = b then 0 else N.payoff i (S.outcome ω) := by
    rw [CorrelatedStructure.devPayoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change _ = _ * (if S.strategy i ω = b then _ else _) + _ * (if S.strategy i ω = b then _ else _)
    by_cases hω : S.strategy i ω = b
    · simp only [hτdef, hω, ↓reduceIte, mul_zero, add_zero]
    · simp only [hτdef, hω, ↓reduceIte, zero_add, mul_zero, S.update_outcome_self]
  have hpay : S.payoff N i =
      (∑ ω, S.prob.1 ω * if S.outcome ω i = b then N.payoff i (S.outcome ω) else 0)
        + ∑ ω, S.prob.1 ω * if S.outcome ω i = b then 0 else N.payoff i (S.outcome ω) := by
    rw [CorrelatedStructure.payoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  rw [hdev, hpay] at hle
  linarith

/-- **Proposition 47.1** (O&R, p. 47). Let `G` be a finite strategic game. For every correlated
equilibrium `⟨(Ω, π), (𝒫ᵢ), (σᵢ)⟩` of `G`, the canonical structure with `Ω' = A`,
`π'(a) = π({ω : σ(ω) = a})`, `𝒫'ᵢ = {{a ∈ A : aᵢ = bᵢ} : bᵢ ∈ Aᵢ}` and `σ'ᵢ(a) = aᵢ` is a
correlated equilibrium with the same distribution over outcomes (and hence the same payoffs).
The book's proof only defines the structure; the incentive argument is
`obedient_outcomeDist` + `isCE_canonical_iff`. -/
theorem proposition_47_1 {Ω : Type*} [Fintype Ω] {N : NormalForm ι A}
    {S : CorrelatedStructure ι Ω A} (h : S.IsCE N) :
    (canonical S.outcomeDist).IsCE N ∧ (canonical S.outcomeDist).outcomeDist = S.outcomeDist ∧
      ∀ i, (canonical S.outcomeDist).payoff N i = S.payoff N i := by
  refine ⟨(isCE_canonical_iff N _).mpr (obedient_outcomeDist h), outcomeDist_canonical _,
    fun i => ?_⟩
  rw [CorrelatedStructure.payoff_eq_sum_outcomeDist, outcomeDist_canonical,
    ← CorrelatedStructure.payoff_eq_sum_outcomeDist]

/-- **Claim** (O&R, §3.3, p. 47). When calculating correlated equilibrium payoffs one may confine
attention to equilibria in which the set of states is the set of outcomes: the canonical
structure on `μ` is a correlated equilibrium iff `μ` satisfies the obedience constraints, every
correlated equilibrium has an obedient outcome distribution, and the correlated equilibrium
payoff profiles of a finite game are exactly the payoff profiles
`(Σ_a μ(a) uᵢ(a))ᵢ` of the obedient distributions `μ` on `A`. -/
theorem claim_3_3_e (N : NormalForm ι A) :
    (∀ μ, (canonical μ).IsCE N ↔ IsObedient N μ) ∧
      (∀ (Ω : Type*) [Fintype Ω] (S : CorrelatedStructure ι Ω A), S.IsCE N →
        IsObedient N S.outcomeDist) ∧
      ∀ v, IsCEPayoffProfile N v ↔
        ∃ μ, IsObedient N μ ∧ ∀ i, ∑ a, μ.1 a * N.payoff i a = v i := by
  refine ⟨isCE_canonical_iff N, fun Ω _ S h => obedient_outcomeDist h, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨Ω, _, S, hS, hv⟩
    exact ⟨S.outcomeDist, obedient_outcomeDist hS, fun i => by
      rw [← S.payoff_eq_sum_outcomeDist, hv]⟩
  · rintro ⟨μ, hμ, hv⟩
    have h := isCEPayoffProfile_of_isCE ((isCE_canonical_iff N μ).mpr hμ)
    convert h using 1
    funext i
    rw [← hv i, CorrelatedStructure.payoff_eq_sum_outcomeDist, outcomeDist_canonical]

/-! ### Proposition 45.3: mixed strategy Nash equilibria are correlated equilibria -/

/-- The product distribution `a ↦ Πⱼ αⱼ(aⱼ)` on `A` of a mixed profile, as a probability
vector. -/
def productDist (α : MixedProfile A) : MixedStrategy (Profile A) :=
  ⟨fun a => ∏ j, (α j).1 (a j), NormalForm.sum_prod_mixed fun j => (α j).2⟩

omit [∀ i, DecidableEq (A i)] in
/-- The probability of `a` under the product distribution is `Πⱼ αⱼ(aⱼ)`. -/
theorem productDist_apply (α : MixedProfile A) (a : Profile A) :
    (productDist α).1 a = ∏ j, (α j).1 (a j) := rfl

/-- Conditioning the product distribution on `aᵢ = bᵢ`:
`Σ_{a : aᵢ = bᵢ} (Πⱼ αⱼ(aⱼ)) f(a) = αᵢ(bᵢ) Σ_a (Πⱼ αⱼ(aⱼ)) f(a₋ᵢ, bᵢ)`. -/
theorem sum_filter_prod_mul (α : MixedProfile A) (i : ι) (b : A i) (f : Profile A → ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), (∏ j, (α j).1 (a j)) * f a =
      (α i).1 b * ∑ a, (∏ j, (α j).1 (a j)) * f (update a i b) := by
  set N' : NormalForm ι A := ⟨fun _ => f⟩
  set τ : A i → ℝ := fun x => if x = b then (α i).1 b else 0 with hτdef
  have h1 : N'.mixedPayoff (update (mixedVals α) i τ) i =
      ∑ a ∈ Finset.univ.filter (fun a : Profile A => a i = b), (∏ j, (α j).1 (a j)) * f a := by
    rw [mixedPayoff_update, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hab : a i = b
    · simp only [hτdef, hab, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (α j).1 (a j)) (Finset.mem_univ i), hab]
      exact (mul_assoc _ _ _).symm
    · simp [hτdef, hab]
  have h2 : N'.mixedPayoff (update (mixedVals α) i τ) i =
      (α i).1 b * N'.mixedPayoff (update (mixedVals α) i (pureMixed b)) i := by
    rw [mixedPayoff_update_eq_sum_pure]
    simp [hτdef]
  have h3 : N'.mixedPayoff (update (mixedVals α) i (pureMixed b)) i =
      ∑ a, (∏ j, (α j).1 (a j)) * f (update a i b) := by
    rw [mixedPayoff_update_eq_expect N' _ i (α i).2.2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mixedPayoff_pureProfile_update]
    rfl
  rw [← h1, h2, h3]

/-- `Uᵢ(α₋ᵢ, e(cᵢ)) = Σ_a (Πⱼ αⱼ(aⱼ)) uᵢ(a₋ᵢ, cᵢ)`. -/
theorem expectedPayoff_update_degenerate_eq_sum (N : NormalForm ι A) (α : MixedProfile A)
    (i : ι) (c : A i) :
    expectedPayoff N (update α i (degenerate c)) i =
      ∑ a, (∏ j, (α j).1 (a j)) * N.payoff i (update a i c) := by
  rw [expectedPayoff_update, degenerate_val, mixedPayoff_update_eq_expect N _ i (α i).2.2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mixedPayoff_pureProfile_update]
  rfl

/-- **Proposition 45.3** (O&R, pp. 45-46). For every mixed strategy Nash equilibrium `α` of a
finite strategic game, the structure with `Ω = A`, `π(a) = Πⱼ αⱼ(aⱼ)`,
`𝒫ᵢ = {{a ∈ A : aᵢ = bᵢ} : bᵢ ∈ Aᵢ}` and `σᵢ(a) = aᵢ` (`canonical (productDist α)`) is a
correlated equilibrium in which, for each player `i`, the distribution on `Aᵢ` induced by `σᵢ`
is `αᵢ`; its payoffs are the equilibrium payoffs `Uᵢ(α)`. -/
theorem proposition_45_3 {N : NormalForm ι A} {α : MixedProfile A} (h : IsMixedNE N α) :
    (canonical (productDist α)).IsCE N ∧
      (∀ i (b : A i), (canonical (productDist α)).marginal i b = (α i).1 b) ∧
      ∀ i, (canonical (productDist α)).payoff N i = expectedPayoff N α i := by
  have hpure := (lemma_33_2_pure N α).mp h
  refine ⟨(isCE_canonical_iff N _).mpr fun i b c => ?_, fun i b => ?_, fun i => rfl⟩
  · simp only [productDist_apply]
    rw [sum_filter_prod_mul, sum_filter_prod_mul]
    simp only [update_idem]
    rw [← expectedPayoff_update_degenerate_eq_sum, ← expectedPayoff_update_degenerate_eq_sum]
    rcases ((α i).2.1 b).eq_or_lt with hb | hb
    · rw [← hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hpure i b hb c) hb.le
  · have h1 := sum_filter_prod_mul α i b fun _ => 1
    simp only [mul_one] at h1
    rw [(NormalForm.sum_prod_mixed fun j => (α j).2).2, mul_one, Finset.sum_filter] at h1
    exact h1

omit [∀ i, DecidableEq (A i)] in
/-- **Proposition 45.3** (O&R, p. 45), payoff form: "the set of correlated equilibria contains
the set of mixed strategy Nash equilibria": the payoff profile `(Uᵢ(α))ᵢ` of a mixed strategy
Nash equilibrium of a finite game is a correlated equilibrium payoff profile. -/
theorem isCEPayoffProfile_of_isMixedNE {N : NormalForm ι A} {α : MixedProfile A}
    (h : IsMixedNE N α) : IsCEPayoffProfile N fun i => expectedPayoff N α i := by
  classical
  have h' := isCEPayoffProfile_of_isCE (proposition_45_3 h).1
  convert h' using 1
  funext i
  exact ((proposition_45_3 h).2.2 i).symm

end OR.MixedCorrelatedEvolutionary
